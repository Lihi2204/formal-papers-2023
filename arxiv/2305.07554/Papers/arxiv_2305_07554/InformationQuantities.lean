module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keenan J. A. Down, Pedro A. M. Mediano, "A
   Logarithmic Decomposition for Information", arXiv:2305.07554 (v1),
   https://arxiv.org/abs/2305.07554v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Papers.arxiv_2305_07554.InteriorLoss

import Mathlib.Order.Setoid.Basic

/-!
# Variable Content, Mutual and Co-Information, and Consistency with Yeung's $I$-Measure

Formalizes Section IV.A of *A Logarithmic Decomposition for Information* (`arXiv:2305.07554v1`):
the boundary-crossing content $\content(X) \subseteq \Delta(\Omega)$ of a discrete random variable
or partition on $\Omega$, the 4-outcome Venn-diagram decomposition of $\content(X)$ and
$\content(Y)$, the correspondence $H(X) = \Lint(\content(X))$, $H(X, Y) = \Lint(\content(X) \cup
\content(Y))$, $H(X \mid Y) = \Lint(\content(X) \setminus \content(Y))$, $I(X; Y) =
\Lint(\content(X) \cap \content(Y))$, multivariate co-information
$I(X_1; \dots; X_r) = \Lint(\bigcap_{i=1}^r \content(X_i))$, and the consistency theorem
$I(R) = \sum_{B \in \content(R)} \Lint(B)$ for any region $R$ on an $I$-diagram with Yeung's
$I$-measure.

## Main declarations

- `Papers.arxiv_2305_07554.varContent`, `Papers.arxiv_2305_07554.setoidContent`:
  the boundary-crossing content $\content(X) \subseteq \Delta(\Omega)$ of a random variable
  $X : \Omega \to \alpha$ or an equivalence relation $r : \mathrm{Setoid}\,\Omega$.
- `Papers.arxiv_2305_07554.varContent_eq_sdiff_biUnion_closedSimplex_fiber`,
  `Papers.arxiv_2305_07554.varContent_prod`,
  `Papers.arxiv_2305_07554.varContent_restrict`:
  characterization of $\content(X)$ as $\Delta(\Omega) \setminus \bigcup_y B(X^{-1}(\{y\}))$ and
  union identities $\content((X, Y)) = \content(X) \cup \content(Y)$ and
  $\content(X_J) = \bigcup_{i \in J} \content(X_i)$.
- `Papers.arxiv_2305_07554.example14VarX`, `Papers.arxiv_2305_07554.example14VarY`,
  `Papers.arxiv_2305_07554.example14_content_sdiff_left`,
  `Papers.arxiv_2305_07554.example14_content_sdiff_right`,
  `Papers.arxiv_2305_07554.example14_content_inter`:
  the 4-outcome example and its 7 mutual logarithmic atoms.
- `Papers.arxiv_2305_07554.pmfShannonEntropyReal_map_eq_interiorLossSet_varContent`,
  `Papers.arxiv_2305_07554.shannonEntropyRVReal_eq_interiorLossSet_varContent`,
  `Papers.arxiv_2305_07554.pmfMutualInfoReal_eq_interiorLossSet_inter`,
  `Papers.arxiv_2305_07554.toReal_mutualInfoRV_eq_interiorLossSet_inter`,
  `Papers.arxiv_2305_07554.pmfCondEntropyReal_eq_interiorLossSet_sdiff`,
  `Papers.arxiv_2305_07554.condEntropyRVReal_eq_interiorLossSet_sdiff`:
  Shannon entropy, mutual information, and conditional entropy as the $\Lint$-measures of
  $\content(X)$, $\content(X) \cap \content(Y)$, and $\content(X) \setminus \content(Y)$.
- `Papers.arxiv_2305_07554.interVarContent`, `Papers.arxiv_2305_07554.coInformation`,
  `Papers.arxiv_2305_07554.condCoInformation`,
  `Papers.arxiv_2305_07554.coInformation_insert_eq_sub_condCoInformation`,
  `Papers.arxiv_2305_07554.coInformation_eq_interiorLossSet_interVarContent`,
  `Papers.arxiv_2305_07554.condCoInformation_eq_interiorLossSet`:
  multivariate co-information, its recursive conditioning identity, and its realization as the
  $\Lint$-measure of $\bigcap_{i \in K} \content(X_i)$.
- `Papers.arxiv_2305_07554.iDiagramAtomContent`,
  `Papers.arxiv_2305_07554.iDiagramRegionContent`,
  `Papers.arxiv_2305_07554.yeungIMeasure`,
  `Papers.arxiv_2305_07554.yeungIMeasure_eq_interiorLossSet_iDiagramRegionContent`:
  consistency of $\Lint$ with Yeung's $I$-measure across all regions $R$ of an $I$-diagram.

## Source correspondence

In `main.tex` (`arXiv:2305.07554v1`):
- Equation (17) (line 434): `coInformation`, `condCoInformation`,
  `coInformation_insert_eq_sub_condCoInformation`.
- Definition 13 (`\label{DEFINITION_content}`, lines 440–450, eq. 18): `varContent`,
  `varContent_def`, `mem_varContent_iff`, `setoidContent`, `setoidContent_def`,
  `varContent_eq_setoidContent_ker`, `varContent_prod`, `varContent_restrict`.
- Example 14 & Figures 2–3 (`\label{FIG_two_random_vars}`,
  lines 452–550): `example14VarX`, `example14VarY`, `example14_content_sdiff_left`,
  `example14_content_sdiff_right`, `example14_content_inter`.
- Theorem 15 (`\label{THM_yeung_correspondence}`, lines 554–561, proof lines 1072–1104,
  eqs. 19, 41–44):
  `varContent_eq_sdiff_biUnion_closedSimplex_fiber`,
  `pmfShannonEntropyReal_map_eq_interiorLossSet_varContent`,
  `shannonEntropyRVReal_eq_interiorLossSet_varContent`,
  `jointSubsetEntropy_eq_interiorLossSet_biUnion`,
  `pmfMutualInfoReal_eq_interiorLossSet_inter`,
  `toReal_mutualInfoRV_eq_interiorLossSet_inter`,
  `pmfCondEntropyReal_eq_interiorLossSet_sdiff`,
  `condEntropyRVReal_eq_interiorLossSet_sdiff`,
  `coInformation_eq_interiorLossSet_interVarContent`,
  `condCoInformation_eq_interiorLossSet`,
  `yeungIMeasure_eq_interiorLossSet_iDiagramRegionContent`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_07554

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory

/-! ### Section IV.A (Part 1): Boundary-Crossing Content $\content(X)$ -/

section VariableContent

variable {Ω α β : Type*}

/-- The **content** $\content(X) \subseteq \Delta(\Omega)$ of a random variable $X : \Omega \to
\alpha$, defined as the set of nonempty subsets $S \subseteq \Omega$ that cross a partition
boundary of $X$ (contain $\omega_1, \omega_2 \in S$ with $X(\omega_1) \neq X(\omega_2)$). -/
def varContent [Fintype Ω] [DecidableEq Ω] [DecidableEq α] (X : Ω → α) : Finset (Finset Ω) :=
  (outcomeComplex Ω).filter fun S ↦ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, X ω₁ ≠ X ω₂

/-- Definitional unfolding of `varContent`. -/
lemma varContent_def [Fintype Ω] [DecidableEq Ω] [DecidableEq α] (X : Ω → α) :
    varContent X = (outcomeComplex Ω).filter fun S ↦ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, X ω₁ ≠ X ω₂ := rfl

/-- Membership in $\content(X)$ holds iff $S$ contains two elements mapped to distinct values by
$X$. -/
@[simp, grind =]
lemma mem_varContent_iff [Fintype Ω] [DecidableEq Ω] [DecidableEq α] {X : Ω → α}
    {S : Finset Ω} :
    S ∈ varContent X ↔ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, X ω₁ ≠ X ω₂ := by
  rw [varContent_def, Finset.mem_filter, mem_outcomeComplex_iff, and_iff_right_iff_imp]
  rintro ⟨ω₁, hω₁, _⟩
  exact ⟨ω₁, hω₁⟩

/-- Every variable content $\content(X)$ is a subset of $\Delta(\Omega)$. -/
lemma varContent_subset_outcomeComplex [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (X : Ω → α) :
    varContent X ⊆ outcomeComplex Ω :=
  Finset.filter_subset _ _

/-- The **content** $\content(r) \subseteq \Delta(\Omega)$ of a partition / equivalence relation
$r : \mathrm{Setoid}\,\Omega$. -/
def setoidContent [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω) [DecidableRel r.r] :
    Finset (Finset Ω) :=
  (outcomeComplex Ω).filter fun S ↦ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, ¬ r.r ω₁ ω₂

/-- Definitional unfolding of `setoidContent`. -/
lemma setoidContent_def [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω) [DecidableRel r.r] :
    setoidContent r = (outcomeComplex Ω).filter fun S ↦ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, ¬ r.r ω₁ ω₂ := rfl

/-- Membership in $\content(r)$ holds iff $S$ contains two $r$-inequivalent outcomes. -/
@[simp, grind =]
lemma mem_setoidContent_iff [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω) [DecidableRel r.r]
    {S : Finset Ω} :
    S ∈ setoidContent r ↔ ∃ ω₁ ∈ S, ∃ ω₂ ∈ S, ¬ r.r ω₁ ω₂ := by
  rw [setoidContent_def, Finset.mem_filter, mem_outcomeComplex_iff, and_iff_right_iff_imp]
  rintro ⟨ω₁, hω₁, _⟩
  exact ⟨ω₁, hω₁⟩

/-- Every partition content $\content(r)$ is a subset of $\Delta(\Omega)$. -/
lemma setoidContent_subset_outcomeComplex [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω)
    [DecidableRel r.r] :
    setoidContent r ⊆ outcomeComplex Ω :=
  Finset.filter_subset _ _

/-- The content of a random variable $X$ coincides with the content of its kernel equivalence
relation $\mathrm{Setoid.ker}\,X$. -/
theorem varContent_eq_setoidContent_ker [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (X : Ω → α) :
    varContent X = setoidContent (Setoid.ker X) := rfl

/-- The content of an equivalence relation $r$ coincides with the content of its quotient map
$\mathrm{Quotient.mk}\,r$. -/
theorem setoidContent_eq_varContent_quotient [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω)
    [DecidableRel r.r] :
    setoidContent r = varContent (Quotient.mk r) := by
  ext S
  simp [Quotient.eq]

/-- The content of a constant random variable is empty: $\content(\mathrm{const}) = \varnothing$. -/
@[simp]
theorem varContent_const [Fintype Ω] [DecidableEq Ω] [DecidableEq α] (c : α) :
    varContent (fun _ : Ω ↦ c) = ∅ := by
  ext S
  simp

/-- Singleton subsets never belong to $\content(X)$. -/
theorem singleton_notMem_varContent [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (X : Ω → α) (ω : Ω) :
    ({ω} : Finset Ω) ∉ varContent X := by
  simp

/-- A 2-element simplex $\{\omega_1, \omega_2\}$ belongs to $\content(X)$ iff
$X(\omega_1) \neq X(\omega_2)$. -/
@[grind =]
theorem pair_mem_varContent_iff [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    (X : Ω → α) (ω₁ ω₂ : Ω) :
    ({ω₁, ω₂} : Finset Ω) ∈ varContent X ↔ X ω₁ ≠ X ω₂ := by
  rw [mem_varContent_iff]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hab rfl).elim
  · intro hne
    exact ⟨ω₁, by simp, ω₂, by simp, hne⟩

/-- A 2-element simplex $\{\omega_1, \omega_2\}$ belongs to $\content(r)$ iff
$\neg r(\omega_1, \omega_2)$. -/
@[grind =]
theorem pair_mem_setoidContent_iff [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω)
    [DecidableRel r.r] (ω₁ ω₂ : Ω) :
    ({ω₁, ω₂} : Finset Ω) ∈ setoidContent r ↔ ¬ r.r ω₁ ω₂ := by
  rw [setoidContent_eq_varContent_quotient, pair_mem_varContent_iff, ne_eq, Quotient.eq]

/-- **Fiber-complement characterization of $\content(X)$**:
$\content(X) = \Delta(\Omega) \setminus \bigcup_{y \in \alpha} B(X^{-1}(\{y\}))$. -/
theorem varContent_eq_sdiff_biUnion_closedSimplex_fiber [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] (X : Ω → α) :
    varContent X =
      outcomeComplex Ω \
        (Finset.univ : Finset α).biUnion
          (fun y ↦ closedSimplex (Finset.univ.filter fun ω ↦ X ω = y)) := by
  ext S
  rw [mem_varContent_iff, Finset.mem_sdiff, mem_outcomeComplex_iff, Finset.mem_biUnion]
  simp only [Finset.mem_univ, mem_closedSimplex_iff, Finset.subset_iff, Finset.mem_filter,
    true_and]
  constructor
  · rintro ⟨ω₁, hω₁, ω₂, hω₂, hne⟩
    refine ⟨⟨ω₁, hω₁⟩, ?_⟩
    rintro ⟨y, _, hyS⟩
    exact hne ((hyS hω₁).trans (hyS hω₂).symm)
  · rintro ⟨⟨ω₀, hω₀⟩, hnot⟩
    by_contra! hall
    exact hnot ⟨X ω₀, ⟨ω₀, hω₀⟩, fun ω hω ↦ hall ω hω ω₀ hω₀⟩

/-- **Content of a joint pair of random variables**:
$\content((X, Y)) = \content(X) \cup \content(Y)$. -/
@[simp]
theorem varContent_prod [Fintype Ω] [DecidableEq Ω] [DecidableEq α] [DecidableEq β]
    (X : Ω → α) (Y : Ω → β) :
    varContent (fun ω ↦ (X ω, Y ω)) = varContent X ∪ varContent Y := by
  ext S
  simp only [Finset.mem_union, mem_varContent_iff, ne_eq, Prod.mk.injEq, not_and_or]
  constructor
  · rintro ⟨ω₁, hω₁, ω₂, hω₂, hX | hY⟩
    · exact Or.inl ⟨ω₁, hω₁, ω₂, hω₂, hX⟩
    · exact Or.inr ⟨ω₁, hω₁, ω₂, hω₂, hY⟩
  · rintro (⟨ω₁, hω₁, ω₂, hω₂, hX⟩ | ⟨ω₁, hω₁, ω₂, hω₂, hY⟩)
    · exact ⟨ω₁, hω₁, ω₂, hω₂, Or.inl hX⟩
    · exact ⟨ω₁, hω₁, ω₂, hω₂, Or.inr hY⟩

/-- **Content of a joint subset of an indexed family of random variables**:
for $X : \forall i : I, \Omega \to \alpha_i$ and $J \subseteq I$,
$\content(X_J) = \bigcup_{i \in J} \content(X_i)$. -/
theorem varContent_restrict [Fintype Ω] [DecidableEq Ω] {I : Type*}
    {α : I → Type*} [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (J : Finset I) :
    varContent (fun ω (i : ↥J) ↦ X i.1 ω) = J.biUnion fun i ↦ varContent (X i) := by
  ext S
  simp only [Finset.mem_biUnion, mem_varContent_iff, ne_eq, funext_iff, not_forall,
    Subtype.exists]
  constructor
  · rintro ⟨ω₁, hω₁, ω₂, hω₂, i, hiJ, hne⟩
    exact ⟨i, hiJ, ω₁, hω₁, ω₂, hω₂, hne⟩
  · rintro ⟨i, hiJ, ω₁, hω₁, ω₂, hω₂, hne⟩
    exact ⟨ω₁, hω₁, ω₂, hω₂, i, hiJ, hne⟩

/-! ### Example 14 and Figures 2–3: 4-Outcome Logarithmic Atom Decomposition -/

/-- The random variable $X$ on $\Omega = \mathrm{Fin}\,4$ with partition
$\{\{1, 3\}, \{2, 4\}\}$ (represented on $\{0, 1, 2, 3\}$ as $\{\{0, 2\}, \{1, 3\}\}$). -/
def example14VarX : Fin 4 → Bool :=
  ![false, true, false, true]

/-- Definitional unfolding of `example14VarX`. -/
lemma example14VarX_def : example14VarX = ![false, true, false, true] := rfl

/-- The random variable $Y$ on $\Omega = \mathrm{Fin}\,4$ with partition
$\{\{1, 2\}, \{3, 4\}\}$ (represented on $\{0, 1, 2, 3\}$ as $\{\{0, 1\}, \{2, 3\}\}$). -/
def example14VarY : Fin 4 → Bool :=
  ![false, false, true, true]

/-- Definitional unfolding of `example14VarY`. -/
lemma example14VarY_def : example14VarY = ![false, false, true, true] := rfl

/-- The atoms in $\content(X) \setminus \content(Y)$ are $\{\Bint(1, 2), \Bint(3, 4)\}$
($\{\{0, 1\}, \{2, 3\}\}$). -/
theorem example14_content_sdiff_left :
    varContent example14VarX \ varContent example14VarY = {{0, 1}, {2, 3}} := by
  decide

/-- The atoms in $\content(Y) \setminus \content(X)$ are $\{\Bint(1, 3), \Bint(2, 4)\}$
($\{\{0, 2\}, \{1, 3\}\}$). -/
theorem example14_content_sdiff_right :
    varContent example14VarY \ varContent example14VarX = {{0, 2}, {1, 3}} := by
  decide

/-- The mutual logarithmic atoms in $\content(X) \cap \content(Y)$ are the 7 simplices
$\{\Bint(1,4), \Bint(2,3), \Bint(1,2,3), \Bint(1,2,4), \Bint(1,3,4), \Bint(2,3,4),
\Bint(1,2,3,4)\}$. -/
theorem example14_content_inter :
    varContent example14VarX ∩ varContent example14VarY =
      {{0, 3}, {1, 2}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by
  decide

end VariableContent

/-! ### Section IV.A (Part 2): Theorem 15 — Entropy, Mutual Information, and Yeung's $I$-Measure -/

section YeungCorrespondence

variable {Ω α β γ : Type*}

/-- **Logarithmic decomposition of Shannon entropy (`PMF` form)**:
for any probability mass function $p$ on a finite outcome space $\Omega$ and any random variable
$X : \Omega \to \alpha$,
$H(X) = \sum_{B \in \content(X)} \Lint(B) = \Lint(\content(X))$. -/
theorem pmfShannonEntropyReal_map_eq_interiorLossSet_varContent [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] (p : PMF Ω) (X : Ω → α) :
    pmfShannonEntropyReal (p.map X) =
      interiorLossSet (fun ω ↦ (p ω).toReal) (varContent X) := by
  let w : Ω → ℝ := fun ω ↦ (p ω).toReal
  let P : α → Finset Ω := fun y ↦ Finset.univ.filter fun ω ↦ X ω = y
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint P := by
    intro y₁ _ y₂ _ hne
    change Disjoint (P y₁) (P y₂)
    rw [Finset.disjoint_left]
    intro ω h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hcover : (Finset.univ : Finset α).biUnion P = Finset.univ := by
    ext ω
    simp [P]
  have hmap_apply : ∀ y : α, ((p.map X) y).toReal = ∑ ω ∈ P y, w ω := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by
        split_ifs
        · exact p.apply_ne_top ω
        · exact ENNReal.zero_ne_top]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hX : X ω = y
    · simp [hX, w]
    · have hne : y ≠ X ω := Ne.symm hX
      simp [hX, hne]
  rw [← totalLoss_univ_eq_pmfShannonEntropyReal (p.map X)]
  have hcongr : totalLoss (fun y ↦ ((p.map X) y).toReal) Finset.univ =
      totalLoss (fun y ↦ ∑ ω ∈ P y, w ω) Finset.univ :=
    totalLoss_congr fun y _ ↦ hmap_apply y
  rw [hcongr, totalLoss_partition_eq_interiorLossSet_sdiff w P hdisj hcover,
    ← varContent_eq_sdiff_biUnion_closedSimplex_fiber X]

/-- **Logarithmic decomposition of Shannon entropy (`shannonEntropyRVReal` form)**:
for any probability mass function $p$ on a finite outcome space $\Omega$ and any random variable
$X : \Omega \to \alpha$, $H_{p,\mathbb{R}}(X) = \Lint(\content(X))$. -/
theorem shannonEntropyRVReal_eq_interiorLossSet_varContent [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF Ω) (X : Ω → α) :
    shannonEntropyRVReal X p.toMeasure =
      interiorLossSet (fun ω ↦ (p ω).toReal) (varContent X) := by
  have hmap : p.toMeasure.map X = (p.map X).toMeasure :=
    PMF.toMeasure_map X p (measurable_of_finite X)
  rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_map_eq_interiorLossSet_varContent]

/-- **Logarithmic decomposition of Shannon entropy (`SignedMeasure` form)**:
$H(X) = \mu_{\Lint}(\content(X))$. -/
theorem pmfShannonEntropyReal_map_eq_interiorLossSignedMeasure_varContent
    [Fintype Ω] [DecidableEq Ω] [MeasurableSpace (Finset Ω)]
    [MeasurableSingletonClass (Finset Ω)] [Fintype α] [DecidableEq α] (p : PMF Ω) (X : Ω → α) :
    pmfShannonEntropyReal (p.map X) =
      interiorLossSignedMeasure (fun ω ↦ (p ω).toReal)
        (varContent X : Set (Finset Ω)) := by
  rw [interiorLossSignedMeasure_apply _ (varContent_subset_outcomeComplex X),
    pmfShannonEntropyReal_map_eq_interiorLossSet_varContent]

/-- **Logarithmic decomposition of joint Shannon entropy of two variables**:
$H(X, Y) = \Lint(\content(X) \cup \content(Y))$. -/
theorem pmfShannonEntropyReal_prod_eq_interiorLossSet_union [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (p : PMF Ω)
    (X : Ω → α) (Y : Ω → β) :
    pmfShannonEntropyReal (p.map fun ω ↦ (X ω, Y ω)) =
      interiorLossSet (fun ω ↦ (p ω).toReal) (varContent X ∪ varContent Y) := by
  rw [pmfShannonEntropyReal_map_eq_interiorLossSet_varContent, varContent_prod]

/-- **Logarithmic decomposition of subset joint Shannon entropy (`subsetEntropyRVReal`)**:
for an indexed family $X : \forall i : I, \Omega \to \alpha_i$ and $J \subseteq I$,
$H(X_J) = \Lint\left(\bigcup_{i \in J} \content(X_i)\right)$. -/
theorem subsetEntropyRVReal_eq_interiorLossSet_biUnion [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {I : Type*}
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (J : Finset I) :
    subsetEntropyRVReal X p.toMeasure J =
      interiorLossSet (fun ω ↦ (p ω).toReal) (J.biUnion fun i ↦ varContent (X i)) := by
  classical
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal,
    shannonEntropyRVReal_eq_interiorLossSet_varContent, varContent_restrict]

/-- Real-valued mutual information $I(X; Y) = H(X) + H(Y) - H(X, Y)$ of two discrete random
variables under $p : \mathrm{PMF}\,\Omega$. -/
def pmfMutualInfoReal [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  pmfShannonEntropyReal (p.map X) + pmfShannonEntropyReal (p.map Y) -
    pmfShannonEntropyReal (p.map fun ω ↦ (X ω, Y ω))

/-- Definitional unfolding of `pmfMutualInfoReal`. -/
lemma pmfMutualInfoReal_def [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfoReal p X Y =
      pmfShannonEntropyReal (p.map X) + pmfShannonEntropyReal (p.map Y) -
        pmfShannonEntropyReal (p.map fun ω ↦ (X ω, Y ω)) := rfl

/-- Real-valued conditional entropy $H(X \mid Y) = H(X, Y) - H(Y)$ of $X$ given $Y$ under
$p : \mathrm{PMF}\,\Omega$. -/
def pmfCondEntropyReal [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  pmfShannonEntropyReal (p.map fun ω ↦ (X ω, Y ω)) - pmfShannonEntropyReal (p.map Y)

/-- Definitional unfolding of `pmfCondEntropyReal`. -/
lemma pmfCondEntropyReal_def [Fintype α] [Fintype β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfCondEntropyReal p X Y =
      pmfShannonEntropyReal (p.map fun ω ↦ (X ω, Y ω)) - pmfShannonEntropyReal (p.map Y) := rfl

/-- **Logarithmic decomposition of mutual information**:
$I(X; Y) = \sum_{B \in \content(X) \cap \content(Y)} \Lint(B) = \Lint(\content(X) \cap
\content(Y))$. -/
theorem pmfMutualInfoReal_eq_interiorLossSet_inter [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfMutualInfoReal p X Y =
      interiorLossSet (fun ω ↦ (p ω).toReal) (varContent X ∩ varContent Y) := by
  rw [pmfMutualInfoReal_def,
    pmfShannonEntropyReal_map_eq_interiorLossSet_varContent p X,
    pmfShannonEntropyReal_map_eq_interiorLossSet_varContent p Y,
    pmfShannonEntropyReal_prod_eq_interiorLossSet_union p X Y,
    interiorLossSet_union]
  ring

/-- **Logarithmic decomposition of canonical `InformationTheory.mutualInfoRV`**:
$(I_{p.\mathrm{toMeasure}}(X; Y)).\mathrm{toReal} = \Lint(\content(X) \cap \content(Y))$. -/
theorem toReal_mutualInfoRV_eq_interiorLossSet_inter [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    (mutualInfoRV X Y p.toMeasure).toReal =
      interiorLossSet (fun ω ↦ (p ω).toReal) (varContent X ∩ varContent Y) := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  have hX : AEMeasurable X p.toMeasure := (measurable_of_finite X).aemeasurable
  have hY : AEMeasurable Y p.toMeasure := (measurable_of_finite Y).aemeasurable
  rw [toReal_mutualInfoRV_eq_add_sub_joint hX hY,
    shannonEntropyRVReal_eq_interiorLossSet_varContent p X,
    shannonEntropyRVReal_eq_interiorLossSet_varContent p Y,
    shannonEntropyRVReal_eq_interiorLossSet_varContent p (fun ω ↦ (X ω, Y ω)),
    varContent_prod, interiorLossSet_union]
  ring

/-- **Logarithmic decomposition of conditional entropy**:
$H(X \mid Y) = \Lint(\content(X) \setminus \content(Y))$. -/
theorem pmfCondEntropyReal_eq_interiorLossSet_sdiff [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    pmfCondEntropyReal p X Y =
      interiorLossSet (fun ω ↦ (p ω).toReal) (varContent X \ varContent Y) := by
  rw [pmfCondEntropyReal_def,
    pmfShannonEntropyReal_prod_eq_interiorLossSet_union p X Y,
    pmfShannonEntropyReal_map_eq_interiorLossSet_varContent p Y]
  have hunion : varContent X ∪ varContent Y = (varContent X \ varContent Y) ∪ varContent Y :=
    (Finset.sdiff_union_self_eq_union).symm
  rw [hunion, interiorLossSet_union_disjoint _ Finset.sdiff_disjoint, add_sub_cancel_right]

/-- **Logarithmic decomposition of canonical `InformationTheory.condEntropyRVReal`**:
$H_{p.\mathrm{toMeasure},\mathbb{R}}(X \mid Y) = \Lint(\content(X) \setminus \content(Y))$. -/
theorem condEntropyRVReal_eq_interiorLossSet_sdiff [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyRVReal X Y p.toMeasure =
      interiorLossSet (fun ω ↦ (p ω).toReal) (varContent X \ varContent Y) := by
  have hX : AEMeasurable X p.toMeasure := (measurable_of_finite X).aemeasurable
  have hY : AEMeasurable Y p.toMeasure := (measurable_of_finite Y).aemeasurable
  have hchain := shannonEntropyRVReal_prod_eq_right hX hY
  rw [shannonEntropyRVReal_eq_interiorLossSet_varContent p (fun ω ↦ (X ω, Y ω)),
    shannonEntropyRVReal_eq_interiorLossSet_varContent p Y, varContent_prod] at hchain
  rw [← pmfCondEntropyReal_eq_interiorLossSet_sdiff p X Y, pmfCondEntropyReal_def,
    pmfShannonEntropyReal_prod_eq_interiorLossSet_union,
    pmfShannonEntropyReal_map_eq_interiorLossSet_varContent]
  linarith

/-- **Logarithmic decomposition of canonical `InformationTheory.condMutualInfoRVReal`**:
$I_{p.\mathrm{toMeasure},\mathbb{R}}(X; Y \mid Z) =
\Lint((\content(X) \cap \content(Y)) \setminus \content(Z))$. -/
theorem condMutualInfoRVReal_eq_interiorLossSet [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [DecidableEq γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (p : PMF Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condMutualInfoRVReal X Y Z p.toMeasure =
      interiorLossSet (fun ω ↦ (p ω).toReal) ((varContent X ∩ varContent Y) \ varContent Z) := by
  rw [condMutualInfoRVReal_def,
    condEntropyRVReal_eq_interiorLossSet_sdiff p X Z,
    condEntropyRVReal_eq_interiorLossSet_sdiff p Y Z,
    condEntropyRVReal_eq_interiorLossSet_sdiff p (fun ω ↦ (X ω, Y ω)) Z,
    varContent_prod]
  have hunion : (varContent X ∪ varContent Y) \ varContent Z =
      (varContent X \ varContent Z) ∪ (varContent Y \ varContent Z) :=
    Finset.union_sdiff_distrib (varContent X) (varContent Y) (varContent Z)
  have hinter : (varContent X \ varContent Z) ∩ (varContent Y \ varContent Z) =
      (varContent X ∩ varContent Y) \ varContent Z := by
    ext S
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [hunion, interiorLossSet_union, hinter]
  ring

end YeungCorrespondence

/-! ### Section IV.A (Part 3): Multivariate Co-Information and General $I$-Diagram Regions -/

section CoInformationAndIDiagram

variable {Ω I : Type*} {α : I → Type*}

/-- Intersection of variable contents $\bigcap_{i \in K} \content(X_i)$ inside $\Delta(\Omega)$. -/
def interVarContent [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (X : ∀ i : I, Ω → α i) (K : Finset I) : Finset (Finset Ω) :=
  (outcomeComplex Ω).filter fun S ↦ ∀ i ∈ K, S ∈ varContent (X i)

/-- Definitional unfolding of `interVarContent`. -/
lemma interVarContent_def [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (X : ∀ i : I, Ω → α i) (K : Finset I) :
    interVarContent X K = (outcomeComplex Ω).filter fun S ↦ ∀ i ∈ K, S ∈ varContent (X i) := rfl

/-- Membership in `interVarContent X K` holds iff $S \in \Delta(\Omega)$ and $S \in \content(X_i)$
for all $i \in K$. -/
@[simp, grind =]
lemma mem_interVarContent_iff [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (X : ∀ i : I, Ω → α i) (K : Finset I) {S : Finset Ω} :
    S ∈ interVarContent X K ↔ S ∈ outcomeComplex Ω ∧ ∀ i ∈ K, S ∈ varContent (X i) :=
  Finset.mem_filter

/-- On a singleton $\{i\}$, `interVarContent X {i} = varContent (X i)`. -/
@[simp]
theorem interVarContent_singleton [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (X : ∀ i : I, Ω → α i) (i : I) :
    interVarContent X {i} = varContent (X i) := by
  ext S
  simp only [mem_interVarContent_iff, Finset.mem_singleton, forall_eq, and_iff_right_iff_imp]
  exact fun h ↦ varContent_subset_outcomeComplex (X i) h

/-- Inserting $r$ into $K$ intersects `interVarContent X K` with $\content(X_r)$. -/
@[simp]
theorem interVarContent_insert [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (r : I) (K : Finset I) :
    interVarContent X (insert r K) = varContent (X r) ∩ interVarContent X K := by
  ext S
  simp only [mem_interVarContent_iff, Finset.mem_inter, Finset.forall_mem_insert]
  exact ⟨fun ⟨hS, hr, hK⟩ ↦ ⟨hr, hS, hK⟩, fun ⟨hr, hS, hK⟩ ↦ ⟨hS, hr, hK⟩⟩

/-- Joint Shannon entropy $H(X_J)$ of a subset $J \subseteq I$ of discrete random variables
$X_i : \Omega \to \alpha_i$ under $p : \mathrm{PMF}\,\Omega$, defined via
`InformationTheory.pmfShannonEntropyReal` on the finite image of the joint tuple
$\omega \mapsto (X_i(\omega))_{i \in J}$. -/
def jointSubsetEntropy [Fintype Ω] (p : PMF Ω) (X : ∀ i : I, Ω → α i) (J : Finset I) : ℝ := by
  classical
  exact pmfShannonEntropyReal
    (p.map fun ω ↦ (⟨fun i : ↥J ↦ X i.1 ω, ⟨ω, rfl⟩⟩ : Set.range fun ω (i : ↥J) ↦ X i.1 ω))

/-- Definitional unfolding of `jointSubsetEntropy`. -/
lemma jointSubsetEntropy_def [Fintype Ω] (p : PMF Ω) (X : ∀ i : I, Ω → α i) (J : Finset I) :
    jointSubsetEntropy p X J =
      (by
        classical
        exact pmfShannonEntropyReal
          (p.map fun ω ↦ (⟨fun i : ↥J ↦ X i.1 ω, ⟨ω, rfl⟩⟩ :
            Set.range fun ω (i : ↥J) ↦ X i.1 ω))) := rfl

private lemma pmfShannonEntropyReal_congr_fintype {β : Type*} (h₁ h₂ : Fintype β) (q : PMF β) :
    @pmfShannonEntropyReal β h₁ q = @pmfShannonEntropyReal β h₂ q := by
  cases Subsingleton.elim h₁ h₂
  rfl

/-- **Logarithmic decomposition of joint subset Shannon entropy**:
for an indexed family $X : \forall i : I, \Omega \to \alpha_i$ and $J \subseteq I$,
$H(X_J) = L^\circ\left(\bigcup_{i \in J} \mathcal{C}(X_i)\right)$. -/
theorem jointSubsetEntropy_eq_interiorLossSet_biUnion [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) (X : ∀ i : I, Ω → α i) (J : Finset I) :
    jointSubsetEntropy p X J =
      interiorLossSet (fun ω ↦ (p ω).toReal) (J.biUnion fun i ↦ varContent (X i)) := by
  let f : Ω → Set.range (fun ω (i : ↥J) ↦ X i.1 ω) :=
    fun ω ↦ ⟨fun i : ↥J ↦ X i.1 ω, ⟨ω, rfl⟩⟩
  have h1 : jointSubsetEntropy p X J = pmfShannonEntropyReal (p.map f) := by
    rw [jointSubsetEntropy_def]
    exact pmfShannonEntropyReal_congr_fintype _ _ (p.map f)
  rw [h1, pmfShannonEntropyReal_map_eq_interiorLossSet_varContent]
  congr 1
  ext S
  simp only [Finset.mem_biUnion, mem_varContent_iff, ne_eq]
  constructor
  · rintro ⟨ω₁, h₁, ω₂, h₂, hne⟩
    have hne' : (fun i : ↥J ↦ X i.1 ω₁) ≠ (fun i : ↥J ↦ X i.1 ω₂) :=
      fun heq ↦ hne (Subtype.ext heq)
    obtain ⟨⟨i, hi⟩, hxi⟩ := Function.ne_iff.mp hne'
    exact ⟨i, hi, ω₁, h₁, ω₂, h₂, hxi⟩
  · rintro ⟨i, hi, ω₁, h₁, ω₂, h₂, hne⟩
    exact ⟨ω₁, h₁, ω₂, h₂, fun heq ↦ hne (congr_fun (congr_arg Subtype.val heq) ⟨i, hi⟩)⟩

/-- The joint Shannon entropy of the empty subset of variables is zero: $H(X_\varnothing) = 0$. -/
@[simp, grind =]
theorem jointSubsetEntropy_empty [Fintype Ω] (p : PMF Ω) (X : ∀ i : I, Ω → α i) :
    jointSubsetEntropy p X ∅ = 0 := by
  classical
  rw [jointSubsetEntropy_eq_interiorLossSet_biUnion]
  simp

/-- Agreement between `jointSubsetEntropy` and `InformationTheory.subsetEntropyRVReal`. -/
theorem jointSubsetEntropy_eq_subsetEntropyRVReal [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (J : Finset I) :
    jointSubsetEntropy p X J = subsetEntropyRVReal X p.toMeasure J := by
  classical
  rw [jointSubsetEntropy_eq_interiorLossSet_biUnion, subsetEntropyRVReal_eq_interiorLossSet_biUnion]

/-- Multivariate **co-information** (interaction information)
$I(X_K) = \sum_{\varnothing \neq J \subseteq K} (-1)^{|J| - 1} H(X_J)$ of a collection $K$ of
random variables. -/
def coInformation [Fintype Ω] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) : ℝ :=
  ∑ J ∈ K.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) * jointSubsetEntropy p X J

/-- Definitional unfolding of `coInformation`. -/
lemma coInformation_def [Fintype Ω] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) :
    coInformation p X K =
      ∑ J ∈ K.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) * jointSubsetEntropy p X J := rfl

/-- Conditional multivariate **co-information**
$I(X_K \mid X_M) = \sum_{\varnothing \neq J \subseteq K} (-1)^{|J| - 1} (H(X_{J \cup M}) - H(X_M))$
of variables $K$ given variables $M$. -/
def condCoInformation [Fintype Ω] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K M : Finset I) : ℝ :=
  ∑ J ∈ K.powerset.erase ∅,
    (-1 : ℝ) ^ (J.card - 1) * (jointSubsetEntropy p X (J ∪ M) - jointSubsetEntropy p X M)

/-- Definitional unfolding of `condCoInformation`. -/
lemma condCoInformation_def [Fintype Ω] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K M : Finset I) :
    condCoInformation p X K M =
      ∑ J ∈ K.powerset.erase ∅,
        (-1 : ℝ) ^ (J.card - 1) * (jointSubsetEntropy p X (J ∪ M) - jointSubsetEntropy p X M) := rfl

/-- Conditioning on the empty set of variables reduces conditional co-information to unconditional
co-information: $I(X_K \mid X_\varnothing) = I(X_K)$. -/
@[simp, grind =]
theorem condCoInformation_empty_right [Fintype Ω] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) :
    condCoInformation p X K ∅ = coInformation p X K := by
  simp [condCoInformation_def, coInformation_def]

private lemma sum_alternating_powerset_erase_empty [DecidableEq I] (U : Finset I) :
    ∑ J ∈ U.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) = if U = ∅ then 0 else 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha _ =>
    rw [ite_eq_right (Finset.insert_ne_empty a U)]
    have hpow : (insert a U).powerset.erase ∅ =
        (U.powerset.erase ∅) ∪
          insert ({a} : Finset I) ((U.powerset.erase ∅).image (insert a)) := by
      ext J
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_union, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · rintro ⟨hne, hJ⟩
        by_cases haJ : a ∈ J
        · refine Or.inr ?_
          by_cases hJa : J = {a}
          · exact Or.inl hJa
          · refine Or.inr ⟨J.erase a, ⟨?_, ?_⟩, Finset.insert_erase haJ⟩
            · intro hempty
              apply hJa
              rw [← Finset.insert_erase haJ, hempty]
              rfl
            · intro x hx
              rcases Finset.mem_insert.mp (hJ (Finset.mem_of_mem_erase hx)) with rfl | hxU
              · exact (Finset.notMem_erase x J hx).elim
              · exact hxU
        · exact Or.inl ⟨hne, fun x hx ↦ (Finset.mem_insert.mp (hJ hx)).resolve_left
            (fun hxa ↦ haJ (hxa ▸ hx))⟩
      · rintro (⟨hne, hJU⟩ | (rfl | ⟨D, ⟨hDne, hDU⟩, rfl⟩))
        · exact ⟨hne, hJU.trans (Finset.subset_insert a U)⟩
        · exact ⟨Finset.singleton_ne_empty a,
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a U)⟩
        · exact ⟨Finset.insert_ne_empty a D, Finset.insert_subset_insert a hDU⟩
    have hdisj : Disjoint (U.powerset.erase ∅)
        (insert ({a} : Finset I) ((U.powerset.erase ∅).image (insert a))) := by
      rw [Finset.disjoint_left]
      intro J hJ₁ hJ₂
      rw [Finset.mem_erase, Finset.mem_powerset] at hJ₁
      rw [Finset.mem_insert, Finset.mem_image] at hJ₂
      rcases hJ₂ with rfl | ⟨D, _, rfl⟩
      · exact ha (hJ₁.2 (Finset.mem_singleton_self a))
      · exact ha (hJ₁.2 (Finset.mem_insert_self a D))
    have ha_notMem : ({a} : Finset I) ∉ (U.powerset.erase ∅).image (insert a) := by
      rw [Finset.mem_image]
      rintro ⟨D, hD, hEq⟩
      rw [Finset.mem_erase, Finset.mem_powerset] at hD
      have haD : a ∉ D := fun h ↦ ha (hD.2 h)
      have hD_eq : D = ∅ := by
        rw [← Finset.erase_insert haD, hEq, Finset.erase_singleton]
      exact hD.1 hD_eq
    rw [hpow, Finset.sum_union hdisj, Finset.sum_insert ha_notMem,
      Finset.sum_image (fun D₁ hD₁ D₂ hD₂ hEq ↦ by
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hD₁ hD₂
        have ha₁ : a ∉ D₁ := fun h ↦ ha (hD₁.2 h)
        have ha₂ : a ∉ D₂ := fun h ↦ ha (hD₂.2 h)
        rw [← Finset.erase_insert ha₁, hEq, Finset.erase_insert ha₂])]
    have himg : (∑ D ∈ U.powerset.erase ∅, (-1 : ℝ) ^ ((insert a D).card - 1)) =
        -(∑ D ∈ U.powerset.erase ∅, (-1 : ℝ) ^ (D.card - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      rw [Finset.mem_erase, Finset.mem_powerset] at hD
      have haD : a ∉ D := fun h ↦ ha (hD.2 h)
      have h1 : 1 ≤ D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD.1)
      have hcard : (insert a D).card - 1 = (D.card - 1) + 1 := by
        rw [Finset.card_insert_of_notMem haD]
        omega
      rw [hcard, pow_succ]
      ring
    rw [himg, Finset.card_singleton]
    ring

/-- **Logarithmic decomposition of conditional co-information**: for any nonempty set of variables
$K \subseteq I$ and any conditioning set $M \subseteq I$,
$I(X_K \mid X_M) = \Lint\left(\left(\bigcap_{i \in K} \content(X_i)\right) \setminus
\left(\bigcup_{j \in M} \content(X_j)\right)\right)$. -/
theorem condCoInformation_eq_interiorLossSet [Fintype Ω] [DecidableEq Ω] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) (X : ∀ i : I, Ω → α i)
    {K : Finset I} (hK : K.Nonempty) (M : Finset I) :
    condCoInformation p X K M =
      interiorLossSet (fun ω ↦ (p ω).toReal)
        (interVarContent X K \ M.biUnion fun j ↦ varContent (X j)) := by
  let w : Ω → ℝ := fun ω ↦ (p ω).toReal
  let CM : Finset (Finset Ω) := M.biUnion fun j ↦ varContent (X j)
  have hdiff : ∀ J : Finset I,
      jointSubsetEntropy p X (J ∪ M) - jointSubsetEntropy p X M =
        ∑ b ∈ outcomeComplex Ω,
          if b ∈ (J.biUnion fun i ↦ varContent (X i)) \ CM then interiorLoss w b else 0 :=
    fun J ↦ by
      rw [jointSubsetEntropy_eq_interiorLossSet_biUnion,
        jointSubsetEntropy_eq_interiorLossSet_biUnion]
      have hbi : ((J ∪ M).biUnion fun i ↦ varContent (X i)) =
          ((J.biUnion fun i ↦ varContent (X i)) \ CM) ∪ CM := by
        ext b
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, CM]
        constructor
        · rintro ⟨i, hiJ | hiM, hbi⟩
          · by_cases hbM : ∃ j ∈ M, b ∈ varContent (X j)
            · exact Or.inr hbM
            · exact Or.inl ⟨⟨i, hiJ, hbi⟩, hbM⟩
          · exact Or.inr ⟨i, hiM, hbi⟩
        · rintro (⟨⟨i, hiJ, hbi⟩, _⟩ | ⟨i, hiM, hbi⟩)
          · exact ⟨i, Or.inl hiJ, hbi⟩
          · exact ⟨i, Or.inr hiM, hbi⟩
      rw [hbi, interiorLossSet_union_disjoint w Finset.sdiff_disjoint, add_sub_cancel_right,
        interiorLossSet_def, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      rw [Finset.mem_filter]
      refine ⟨fun hb ↦ ⟨?_, hb⟩, And.right⟩
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at hb
      rcases hb.1 with ⟨i, _, hbi⟩
      exact varContent_subset_outcomeComplex (X i) hbi
  rw [condCoInformation_def]
  simp_rw [hdiff, Finset.mul_sum]
  have hRHS : interiorLossSet w (interVarContent X K \ CM) =
      ∑ b ∈ outcomeComplex Ω,
        if b ∈ interVarContent X K \ CM then interiorLoss w b else 0 := by
    rw [interiorLossSet_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b
    simp only [Finset.mem_sdiff, mem_interVarContent_iff, Finset.mem_filter]
    tauto
  rw [Finset.sum_comm, hRHS]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hfactor : (∑ y ∈ K.powerset.erase ∅,
      (-1 : ℝ) ^ (y.card - 1) *
        if b ∈ (y.biUnion fun i ↦ varContent (X i)) \ CM then interiorLoss w b else 0) =
      (∑ y ∈ K.powerset.erase ∅,
        if b ∈ (y.biUnion fun i ↦ varContent (X i)) \ CM then (-1 : ℝ) ^ (y.card - 1) else 0) *
        interiorLoss w b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs <;> ring
  rw [hfactor]
  by_cases hbM : b ∈ CM
  · have hnot : b ∉ interVarContent X K \ CM := by simp [hbM]
    rw [ite_eq_right hnot]
    have h0 : (∑ y ∈ K.powerset.erase ∅,
        if b ∈ (y.biUnion fun i ↦ varContent (X i)) \ CM then (-1 : ℝ) ^ (y.card - 1) else 0) =
        0 := Finset.sum_eq_zero fun J _ ↦ by simp [hbM]
    rw [h0, zero_mul]
  · let W : Finset I := K.filter fun i ↦ b ∉ varContent (X i)
    have hW_sub : W.powerset.erase ∅ ⊆ K.powerset.erase ∅ := by
      intro J hJ
      rw [Finset.mem_erase, Finset.mem_powerset] at hJ ⊢
      exact ⟨hJ.1, hJ.2.trans (Finset.filter_subset _ K)⟩
    have hcond : ∀ J ∈ K.powerset.erase ∅,
        (b ∈ (J.biUnion fun i ↦ varContent (X i)) \ CM) ↔ J ∉ W.powerset.erase ∅ :=
      fun J hJ ↦ by
        rw [Finset.mem_erase, Finset.mem_powerset] at hJ
        simp only [Finset.mem_sdiff, hbM, not_false_eq_true, and_true, Finset.mem_biUnion,
          Finset.mem_erase, hJ.1, ne_eq, true_and, Finset.mem_powerset, Finset.subset_iff,
          Finset.mem_filter, W]
        push Not
        exact ⟨fun ⟨i, hiJ, hbi⟩ ↦ ⟨i, hiJ, fun _ ↦ hbi⟩,
          fun ⟨i, hiJ, hbi⟩ ↦ ⟨i, hiJ, hbi (hJ.2 hiJ)⟩⟩
    have hsum_split : (∑ J ∈ K.powerset.erase ∅,
        if b ∈ (J.biUnion fun i ↦ varContent (X i)) \ CM then (-1 : ℝ) ^ (J.card - 1) else 0) =
        (∑ J ∈ K.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1)) -
          ∑ J ∈ W.powerset.erase ∅, (-1 : ℝ) ^ (J.card - 1) := by
      rw [← Finset.sum_sdiff_eq_sub hW_sub, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext J
      rw [Finset.mem_filter]
      exact ⟨fun ⟨hJ, hbJ⟩ ↦ Finset.mem_sdiff.mpr ⟨hJ, (hcond J hJ).mp hbJ⟩,
        fun hJ ↦ ⟨(Finset.mem_sdiff.mp hJ).1,
          (hcond J (Finset.mem_sdiff.mp hJ).1).mpr (Finset.mem_sdiff.mp hJ).2⟩⟩
    rw [hsum_split, sum_alternating_powerset_erase_empty K,
      ite_eq_right (Finset.nonempty_iff_ne_empty.mp hK),
      sum_alternating_powerset_erase_empty W]
    have hW_empty_iff : W = ∅ ↔ b ∈ interVarContent X K := by
      simp only [Finset.filter_eq_empty_iff, not_not, mem_interVarContent_iff, hb, true_and, W]
    by_cases hbK : b ∈ interVarContent X K
    · have hW0 : W = ∅ := hW_empty_iff.mpr hbK
      have hmem : b ∈ interVarContent X K \ CM := Finset.mem_sdiff.mpr ⟨hbK, hbM⟩
      simp [hW0, hmem]
    · have hWne : W ≠ ∅ := hW_empty_iff.not.mpr hbK
      have hnot : b ∉ interVarContent X K \ CM := by simp [hbK]
      simp [hWne, hnot]

/-- **Logarithmic decomposition of multivariate co-information**: for any nonempty set of variables
$K \subseteq I$,
$I(X_K) = \sum_{B \in \bigcap_{i \in K} \content(X_i)} \Lint(B) =
\Lint\left(\bigcap_{i \in K} \content(X_i)\right)$. -/
theorem coInformation_eq_interiorLossSet_interVarContent [Fintype Ω] [DecidableEq Ω]
    [DecidableEq I] [∀ i, DecidableEq (α i)] (p : PMF Ω) (X : ∀ i : I, Ω → α i)
    {K : Finset I} (hK : K.Nonempty) :
    coInformation p X K =
      interiorLossSet (fun ω ↦ (p ω).toReal) (interVarContent X K) := by
  simpa using condCoInformation_eq_interiorLossSet p X hK ∅

/-- **Recursive co-information conditioning identity**: for any nonempty $K \subseteq I$ and any
$r \in I$, $I(X_{K \cup \{r\}}) = I(X_K) - I(X_K \mid X_{\{r\}})$. -/
theorem coInformation_insert_eq_sub_condCoInformation [Fintype Ω] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) {K : Finset I} (hK : K.Nonempty) (r : I) :
    coInformation p X (insert r K) =
      coInformation p X K - condCoInformation p X K {r} := by
  classical
  rw [coInformation_eq_interiorLossSet_interVarContent p X (Finset.insert_nonempty r K),
    coInformation_eq_interiorLossSet_interVarContent p X hK,
    condCoInformation_eq_interiorLossSet p X hK {r},
    interVarContent_insert, Finset.singleton_biUnion,
    ← interiorLossSet_sdiff _ Finset.sdiff_subset]
  congr 1
  ext b
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- The logarithmic content $\content(A_K) = \left(\bigcap_{i \in K} \content(X_i)\right) \setminus
\left(\bigcup_{j \notin K} \content(X_j)\right)$ of the minimal atom $A_K$ ($\varnothing \neq K
\subseteq I$) on an $I$-diagram of variables $\{X_i : i \in I\}$. -/
def iDiagramAtomContent [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (K : Finset I) : Finset (Finset Ω) :=
  interVarContent X K \ Kᶜ.biUnion fun j ↦ varContent (X j)

/-- Definitional unfolding of `iDiagramAtomContent`. -/
lemma iDiagramAtomContent_def [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (K : Finset I) :
    iDiagramAtomContent X K =
      interVarContent X K \ Kᶜ.biUnion fun j ↦ varContent (X j) := rfl

/-- Membership in `iDiagramAtomContent X K` holds iff $S \in \Delta(\Omega)$ and for every $i \in
I$, $S \in \content(X_i) \leftrightarrow i \in K$. -/
theorem mem_iDiagramAtomContent_iff [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (K : Finset I) {S : Finset Ω} :
    S ∈ iDiagramAtomContent X K ↔
      S ∈ outcomeComplex Ω ∧ ∀ i : I, S ∈ varContent (X i) ↔ i ∈ K := by
  rw [iDiagramAtomContent_def, Finset.mem_sdiff, mem_interVarContent_iff, Finset.mem_biUnion]
  simp only [Finset.mem_compl, not_exists, not_and]
  constructor
  · rintro ⟨⟨hS, hin⟩, hout⟩
    refine ⟨hS, fun i ↦ ⟨fun hiS ↦ ?_, hin i⟩⟩
    by_contra hiK
    exact hout i hiK hiS
  · rintro ⟨hS, hiff⟩
    exact ⟨⟨hS, fun i hiK ↦ (hiff i).mpr hiK⟩, fun i hiK hiS ↦ hiK ((hiff i).mp hiS)⟩

/-- Distinct $I$-diagram atoms $A_{K_1}$ and $A_{K_2}$ ($K_1 \neq K_2$) have disjoint logarithmic
contents in $\Delta(\Omega)$. -/
theorem disjoint_iDiagramAtomContent [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) {K₁ K₂ : Finset I} (hne : K₁ ≠ K₂) :
    Disjoint (iDiagramAtomContent X K₁) (iDiagramAtomContent X K₂) := by
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  rw [mem_iDiagramAtomContent_iff] at hS₁ hS₂
  apply hne
  ext i
  rw [← hS₁.2 i, hS₂.2 i]

/-- The logarithmic content $\content(R) = \bigcup_{K \in R} \content(A_K)$ of a region
$R \subseteq \mathcal{P}(I) \setminus \{\varnothing\}$ on an $I$-diagram. -/
def iDiagramRegionContent [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (R : Finset (Finset I)) :
    Finset (Finset Ω) :=
  R.biUnion (iDiagramAtomContent X)

/-- Definitional unfolding of `iDiagramRegionContent`. -/
lemma iDiagramRegionContent_def [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (R : Finset (Finset I)) :
    iDiagramRegionContent X R = R.biUnion (iDiagramAtomContent X) := rfl

/-- Yeung's $I$-measure $I(R) = \sum_{K \in R} I(X_K \mid X_{I \setminus K})$ of a region
$R \subseteq \mathcal{P}(I) \setminus \{\varnothing\}$ on an $I$-diagram of variables
$\{X_i : i \in I\}$. -/
def yeungIMeasure [Fintype Ω] [Fintype I] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (R : Finset (Finset I)) : ℝ :=
  ∑ K ∈ R, condCoInformation p X K Kᶜ

/-- Definitional unfolding of `yeungIMeasure`. -/
lemma yeungIMeasure_def [Fintype Ω] [Fintype I] [DecidableEq I]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (R : Finset (Finset I)) :
    yeungIMeasure p X R = ∑ K ∈ R, condCoInformation p X K Kᶜ := rfl

/-- **Consistency of the interior loss measure $\Lint$ with Yeung's $I$-measure**:
for any region $R \subseteq \mathcal{P}(I) \setminus \{\varnothing\}$ on an $I$-diagram of
variables $X_1, \dots, X_r$,
$I(R) = \sum_{B \in \content(R)} \Lint(B) = \Lint(\content(R))$. -/
theorem yeungIMeasure_eq_interiorLossSet_iDiagramRegionContent [Fintype Ω] [DecidableEq Ω]
    [Fintype I] [DecidableEq I] [∀ i, DecidableEq (α i)] (p : PMF Ω)
    (X : ∀ i : I, Ω → α i) {R : Finset (Finset I)}
    (hR : R ⊆ (Finset.univ : Finset I).powerset.erase ∅) :
    yeungIMeasure p X R =
      interiorLossSet (fun ω ↦ (p ω).toReal) (iDiagramRegionContent X R) := by
  have hdisj : (R : Set (Finset I)).PairwiseDisjoint (iDiagramAtomContent X) :=
    fun K₁ _ K₂ _ hne ↦ disjoint_iDiagramAtomContent X hne
  rw [yeungIMeasure_def, iDiagramRegionContent_def, interiorLossSet_def,
    Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun K hKR ↦ ?_
  have hKne : K.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (hR hKR)).1
  rw [condCoInformation_eq_interiorLossSet p X hKne Kᶜ, ← iDiagramAtomContent_def,
    interiorLossSet_def]

end CoInformationAndIDiagram

end Papers.arxiv_2305_07554
