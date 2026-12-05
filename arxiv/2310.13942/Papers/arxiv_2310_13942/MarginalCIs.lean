module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication for
   Probabilistic Graphical Models", arXiv:2310.13942 (v1), https://arxiv.org/abs/2310.13942v1,
   DOI: https://doi.org/10.1613/jair.1.16467. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13942.Defs

import Papers.arxiv_2310_13942.ExactImplication

/-!
# Approximate Implication for Marginal CIs (`arXiv:2310.13942v1`, Sections 4 & 9)

Formalization of the $\min\{|A|, |B|\}$-relaxation (and hence $\frac{n}{2}$-relaxation for
disjoint consequents) for exact implication from marginal conditional independence (CI)
statements over the polymatroid cone $\Gamma_n$, together with the variable-projection
characterization $\Sigma(U)$ and the Geiger–Paz–Pearl semi-graphoid completeness theorem for
marginal CIs, under standard Lean axioms.

## Main declarations

- Nontrivial variable projection and concrete example:
  `Papers.arxiv_2310_13942.nontrivialProjectCIs`,
  `Papers.arxiv_2310_13942.nontrivialProjectCIs_def`,
  `Papers.arxiv_2310_13942.mem_nontrivialProjectCIs_iff`,
  `Papers.arxiv_2310_13942.ciSetEval_nontrivialProjectCIs_eq`,
  `Papers.arxiv_2310_13942.exactImplies_nontrivialProjectCIs_iff`,
  `Papers.arxiv_2310_13942.example_marginal_projectCIs`.
- Restriction polymatroid and projection characterization:
  `Papers.arxiv_2310_13942.restrictPolymatroid`,
  `Papers.arxiv_2310_13942.restrictPolymatroid_mem_polymatroidCone`,
  `Papers.arxiv_2310_13942.ciEval_restrictPolymatroid`,
  `Papers.arxiv_2310_13942.ciEval_restrictPolymatroid_of_ciVars_subset`,
  `Papers.arxiv_2310_13942.marginal_elemental_chain_step`,
  `Papers.arxiv_2310_13942.marginal_exactImplies_projectCIs_of_subset`,
  `Papers.arxiv_2310_13942.marginal_exactImplies_projectCIs_iff`,
  `Papers.arxiv_2310_13942.marginal_elemental_exactImplies_projectCIs_iff`,
  `Papers.arxiv_2310_13942.marginal_elemental_singleton_exactImplies_projectCIs_iff`.
- Singleton $1$-relaxation and 4-term chain-rule partition:
  `Papers.arxiv_2310_13942.ciEval_marginal_four_partition`,
  `Papers.arxiv_2310_13942.singleton_marginal_exactImplies_iff_approxImpliesWith`.
- General $\min\{|A|, |B|\}$-relaxation and $\frac{n}{2}$-relaxation:
  `Papers.arxiv_2310_13942.marginal_exactImplies_iff`,
  `Papers.arxiv_2310_13942.marginal_approxImpliesWith_half_card`,
  `Papers.arxiv_2310_13942.marginal_admitsRelaxation_half_card`.
- Geiger–Paz–Pearl semi-graphoid completeness for marginal CIs and non-vacuity witness:
  `Papers.arxiv_2310_13942.exactImplies_polymatroid_iff_semiGraphoidClosure_of_marginal`,
  `Papers.arxiv_2310_13942.marginal_tfae_of_pairwiseDisjoint`,
  `Papers.arxiv_2310_13942.exists_marginal_implication_witness`.

## Source correspondence

From Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`):
- `FormalStatementOfResults.tex`:
  `marginal_exactImplies_iff`, `marginal_approxImpliesWith_half_card`,
  `marginal_admitsRelaxation_half_card`,
  `exactImplies_polymatroid_iff_semiGraphoidClosure_of_marginal`,
  `marginal_tfae_of_pairwiseDisjoint`.
- `ApproximateImplicationMarginalCIs.tex`:
  - Variable projection and concrete example (lines 10–16):
    `nontrivialProjectCIs`, `ciSetEval_nontrivialProjectCIs_eq`,
    `exactImplies_nontrivialProjectCIs_iff`, `example_marginal_projectCIs`.
  - `\label{lem:marginalimplieselemental}` and `\label{eq:exactMarginal}`:
    `marginal_elemental_chain_step`, `marginal_elemental_exactImplies_projectCIs_iff`,
    `marginal_elemental_singleton_exactImplies_projectCIs_iff`.
  - `\label{corr:marginalimplies}`:
    `restrictPolymatroid`, `marginal_exactImplies_projectCIs_of_subset`,
    `marginal_exactImplies_projectCIs_iff`.
  - `\label{thm:marginalmain}` and `\label{eq:partitionsigmamarginal}`:
    `ciEval_marginal_four_partition`,
    `singleton_marginal_exactImplies_iff_approxImpliesWith`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory

namespace Papers.arxiv_2310_13942

/-! ### Nontrivial variable projection and concrete example -/

section NontrivialProjection

variable {V : Type*}

/-- Projection of a finite set `S` of CI triples onto a variable subset `U`, retaining only
projected triples whose first two components are both nonempty. -/
def nontrivialProjectCIs [DecidableEq V] (U : Finset V)
    (S : Finset (CITriple V)) : Finset (CITriple V) :=
  (projectCIs U S).filter fun τ ↦ τ.1.Nonempty ∧ τ.2.1.Nonempty

/-- Definitional unfolding of `nontrivialProjectCIs`. -/
lemma nontrivialProjectCIs_def [DecidableEq V] (U : Finset V) (S : Finset (CITriple V)) :
    nontrivialProjectCIs U S =
      (projectCIs U S).filter fun τ ↦ τ.1.Nonempty ∧ τ.2.1.Nonempty := by
  rfl

/-- Membership characterization for `nontrivialProjectCIs U S`. -/
@[simp, grind =]
lemma mem_nontrivialProjectCIs_iff [DecidableEq V] {U : Finset V}
    {S : Finset (CITriple V)} {τ : CITriple V} :
    τ ∈ nontrivialProjectCIs U S ↔ τ ∈ projectCIs U S ∧ τ.1.Nonempty ∧ τ.2.1.Nonempty := by
  rw [nontrivialProjectCIs_def, Finset.mem_filter]

/-- Filtering out trivial empty-side triples from `projectCIs U S` preserves `ciSetEval`. -/
theorem ciSetEval_nontrivialProjectCIs_eq [DecidableEq V] (h : Finset V → ℝ)
    (U : Finset V) (S : Finset (CITriple V)) :
    ciSetEval h (nontrivialProjectCIs U S) = ciSetEval h (projectCIs U S) := by
  rw [ciSetEval_def, ciSetEval_def, nontrivialProjectCIs_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨X, Y, Z⟩ hτ hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  dsimp only at hnot
  by_cases hX : X.Nonempty
  · rw [Finset.not_nonempty_iff_eq_empty.mp (fun hY ↦ hnot ⟨hτ, hX, hY⟩), ciEval_empty_right]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hX, ciEval_empty_left]

/-- Exact implication from `nontrivialProjectCIs U S` coincides with exact implication from
`projectCIs U S` over any set function cone `K`. -/
theorem exactImplies_nontrivialProjectCIs_iff [DecidableEq V] (K : Set (Finset V → ℝ))
    (U : Finset V) (S : Finset (CITriple V)) (τ : CITriple V) :
    ExactImplies K (nontrivialProjectCIs U S) τ ↔ ExactImplies K (projectCIs U S) τ := by
  simp only [exactImplies_iff, ciSetEval_nontrivialProjectCIs_eq]

/-- Concrete projection calculation on `Fin 6` (identifying `0=a, 1=b, 2=c, 3=d, 4=e, 5=f`):
for `S = {({0, 1, 2}, {4}, ∅), ({3, 4, 5}, {0, 2}, ∅)}`, projecting onto `{4, 0, 2}` yields the
single unordered marginal pair `{{0, 2}, {4}}` (and `{({0, 2}, {4}, ∅)}` when the second triple
is oriented as `({0, 2}, {3, 4, 5}, ∅)`), while projecting onto `{3, 4, 5}` yields `∅`. -/
theorem example_marginal_projectCIs :
    let S : Finset (CITriple (Fin 6)) := {({0, 1, 2}, {4}, ∅), ({3, 4, 5}, {0, 2}, ∅)}
    let S_oriented : Finset (CITriple (Fin 6)) := {({0, 1, 2}, {4}, ∅), ({0, 2}, {3, 4, 5}, ∅)}
    nontrivialProjectCIs ({4, 0, 2} : Finset (Fin 6)) S_oriented = {({0, 2}, {4}, ∅)} ∧
      (nontrivialProjectCIs ({4, 0, 2} : Finset (Fin 6)) S).image
          (fun τ ↦ ({τ.1, τ.2.1} : Finset (Finset (Fin 6)))) =
        {{({0, 2} : Finset (Fin 6)), {4}}} ∧
      nontrivialProjectCIs ({3, 4, 5} : Finset (Fin 6)) S = ∅ ∧
      nontrivialProjectCIs ({3, 4, 5} : Finset (Fin 6)) S_oriented = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

end NontrivialProjection

/-! ### Restriction polymatroid and variable-projection characterization -/

section ProjectionCharacterization

variable {V : Type*}

/-- Restriction `fun A ↦ h (A ∩ U)` of a set function `h : Finset V → ℝ` to a subset `U`. -/
def restrictPolymatroid [DecidableEq V] (U : Finset V) (h : Finset V → ℝ) : Finset V → ℝ :=
  fun A ↦ h (A ∩ U)

/-- Definitional unfolding of `restrictPolymatroid`. -/
lemma restrictPolymatroid_def [DecidableEq V] (U : Finset V) (h : Finset V → ℝ) :
    restrictPolymatroid U h = fun A ↦ h (A ∩ U) := by
  rfl

/-- Pointwise evaluation of `restrictPolymatroid`. -/
@[simp, grind =]
lemma restrictPolymatroid_apply [DecidableEq V] (U : Finset V) (h : Finset V → ℝ)
    (A : Finset V) :
    restrictPolymatroid U h A = h (A ∩ U) := by
  rfl

/-- Restricting any polymatroid `h ∈ polymatroidCone V` to `U` yields a polymatroid in
`polymatroidCone V`. -/
theorem restrictPolymatroid_mem_polymatroidCone [DecidableEq V] (U : Finset V)
    {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V) :
    restrictPolymatroid U h ∈ polymatroidCone V := by
  rw [mem_polymatroidCone_iff] at hh ⊢
  refine ⟨by simp [hh.1], fun A B hAB ↦ hh.2.1 (Finset.inter_subset_inter_right hAB), fun A B ↦ ?_⟩
  simp only [restrictPolymatroid_apply]
  have hin : (A ∩ B) ∩ U = (A ∩ U) ∩ (B ∩ U) := by ext x; simp only [Finset.mem_inter]; tauto
  rw [Finset.union_inter_distrib_right, hin]
  exact hh.2.2 (A ∩ U) (B ∩ U)

/-- Evaluating `restrictPolymatroid U h` at any CI triple `σ` equals evaluating `h` at
`projectCI U σ`. -/
theorem ciEval_restrictPolymatroid [DecidableEq V] (U : Finset V) (h : Finset V → ℝ)
    (σ : CITriple V) :
    ciEval (restrictPolymatroid U h) σ = ciEval h (projectCI U σ) := by
  rcases σ with ⟨X, Y, Z⟩
  simp only [ciEval_apply, restrictPolymatroid_apply, projectCI_mk,
    Finset.union_inter_distrib_right]

/-- Evaluating `restrictPolymatroid U h` at any CI triple `τ` with `ciVars τ ⊆ U` equals
`ciEval h τ`. -/
theorem ciEval_restrictPolymatroid_of_ciVars_subset [DecidableEq V] {U : Finset V}
    (h : Finset V → ℝ) {τ : CITriple V} (hU : ciVars τ ⊆ U) :
    ciEval (restrictPolymatroid U h) τ = ciEval h τ := by
  rw [ciEval_restrictPolymatroid, projectCI_eq_self_of_ciVars_subset hU]

/-- Explicit chain-rule reduction step for elemental implication from marginal CIs:
when `σ = (X, Y, ∅)` has `a ∈ X`, `b ∈ X`, and `C ⊆ X ∪ Y`, setting `C_X = X ∩ C` and
`C_Y = Y ∩ C` yields `ciEval h ({a}, C_Y, C_X) ≤ ciEval h σ`,
`ciEval h ({a}, C_Y, insert b C_X) ≤ ciEval h (projectCI (ciVars ({a}, {b}, C)) σ)`, and exact
implications `{({a}, C_Y, C_X), ({a}, {b}, C)} ⟹ ({a}, {b}, C_X)` and
`{({a}, {b}, C_X), ({a}, C_Y, insert b C_X)} ⟹ ({a}, {b}, C)`. -/
theorem marginal_elemental_chain_step [DecidableEq V] {X Y C : Finset V} {a b : V}
    (haX : a ∈ X) (hbX : b ∈ X) (hC : C ⊆ X ∪ Y) :
    let C_X : Finset V := X ∩ C
    let C_Y : Finset V := Y ∩ C
    let σ : CITriple V := (X, Y, ∅)
    (∀ h ∈ polymatroidCone V, ciEval h ({a}, C_Y, C_X) ≤ ciEval h σ) ∧
      (∀ h ∈ polymatroidCone V,
        ciEval h ({a}, C_Y, insert b C_X) ≤
          ciEval h (projectCI (ciVars ({a}, {b}, C)) σ)) ∧
      ExactImplies (polymatroidCone V) {({a}, C_Y, C_X), ({a}, {b}, C)} ({a}, {b}, C_X) ∧
      ExactImplies (polymatroidCone V)
        {({a}, {b}, C_X), ({a}, C_Y, insert b C_X)} ({a}, {b}, C) := by
  intro C_X C_Y σ
  have hC_eq : C_X ∪ C_Y = C := by
    rw [← Finset.union_inter_distrib_right]; exact Finset.inter_eq_right.mpr hC
  refine ⟨fun h hh ↦ ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr haX)
    Finset.inter_subset_left (Finset.empty_subset _)
    (Finset.inter_subset_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
    ?_, ?_, ?_⟩
  · intro h hh
    let U : Finset V := ciVars ({a}, {b}, C)
    have haU : a ∈ U := subset_ciVars_left ({a}, {b}, C) (Finset.mem_singleton_self a)
    have hbU : b ∈ U := subset_ciVars_right ({a}, {b}, C) (Finset.mem_singleton_self b)
    have hCU : C ⊆ U := subset_ciVars_cond ({a}, {b}, C)
    dsimp only [σ]
    rw [projectCI_mk, Finset.empty_inter]
    refine ciEval_le_of_subset hh
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨haX, haU⟩))
      (Finset.inter_subset_inter Finset.Subset.rfl hCU) (Finset.empty_subset _) ?_
    exact (Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hbX, hbU⟩,
      Finset.inter_subset_inter Finset.Subset.rfl hCU⟩).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  · intro h hh hS0
    have h0 := (ciSetEval_eq_zero_iff hh _).mp hS0
    have hsum : ciEval h ({a}, C_Y ∪ {b}, C_X) = 0 := by
      rw [ciEval_union_right, Finset.union_comm C_Y C_X, hC_eq, h0 _ (by simp), h0 _ (by simp),
        add_zero]
    exact le_antisymm ((ciEval_le_of_subset hh Finset.Subset.rfl Finset.subset_union_right
      Finset.Subset.rfl Finset.subset_union_right).trans_eq hsum) (ciEval_nonneg hh _)
  · intro h hh hS0
    have h0 := (ciSetEval_eq_zero_iff hh _).mp hS0
    have hsum : ciEval h ({a}, insert b C_Y, C_X) = 0 := by
      rw [ciEval_insert_right, h0 _ (by simp), h0 _ (by simp), add_zero]
    have hle : ciEval h ({a}, {b}, C) ≤ ciEval h ({a}, insert b C_Y, C_X) := by
      refine ciEval_le_of_subset hh Finset.Subset.rfl
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b C_Y))
        Finset.inter_subset_right ?_
      rw [← hC_eq]
      intro x hx
      rcases Finset.mem_union.mp hx with hxX | hxY
      · exact Finset.mem_union_right _ hxX
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hxY))
    exact le_antisymm (hle.trans_eq hsum) (ciEval_nonneg hh _)

/-- **Variable-projection equivalence on any superset `U ⊇ ciVars τ`**: for any set `S` of
marginal CIs and any CI triple `τ` with `ciVars τ ⊆ U`, `ExactImplies (polymatroidCone V) S τ`
holds if and only if `ExactImplies (polymatroidCone V) (projectCIs U S) τ`. -/
theorem marginal_exactImplies_projectCIs_of_subset [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ)
    {τ : CITriple V} {U : Finset V} (hU : ciVars τ ⊆ U) :
    ExactImplies (polymatroidCone V) S τ ↔
      ExactImplies (polymatroidCone V) (projectCIs U S) τ := by
  refine ⟨fun himp h hh hproj0 ↦ ?_, fun himp h hh hS0 ↦ ?_⟩
  · have hh' := restrictPolymatroid_mem_polymatroidCone U hh
    have hS'0 : ciSetEval (restrictPolymatroid U h) S = 0 := by
      rw [ciSetEval_eq_zero_iff hh' S]
      intro σ hσ
      rw [ciEval_restrictPolymatroid]
      exact (ciSetEval_eq_zero_iff hh (projectCIs U S)).mp hproj0 (projectCI U σ)
        (mem_projectCIs_iff.mpr ⟨σ, hσ, rfl⟩)
    rw [← ciEval_restrictPolymatroid_of_ciVars_subset h hU]
    exact himp (restrictPolymatroid U h) hh' hS'0
  · exact himp h hh (le_antisymm ((ciSetEval_projectCIs_le hh U hS).trans_eq hS0)
      (ciSetEval_nonneg hh _))

/-- **Variable-projection characterization for marginal CIs**: for any set `S` of marginal CIs
and any CI triple `τ`, `ExactImplies (polymatroidCone V) S τ` holds if and only if
`ExactImplies (polymatroidCone V) (projectCIs (ciVars τ) S) τ`. -/
theorem marginal_exactImplies_projectCIs_iff [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ) (τ : CITriple V) :
    ExactImplies (polymatroidCone V) S τ ↔
      ExactImplies (polymatroidCone V) (projectCIs (ciVars τ) S) τ :=
  marginal_exactImplies_projectCIs_of_subset hS Finset.Subset.rfl

/-- **Elemental singleton projection characterization**: for any set `S` of marginal CIs,
`a b : V`, and `C : Finset V`, `ExactImplies (polymatroidCone V) S ({a}, {b}, C)` holds if and
only if `ExactImplies (polymatroidCone V) (projectCIs (ciVars ({a}, {b}, C)) S) ({a}, {b}, C)`. -/
theorem marginal_elemental_singleton_exactImplies_projectCIs_iff [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ) (a b : V) (C : Finset V) :
    ExactImplies (polymatroidCone V) S ({a}, {b}, C) ↔
      ExactImplies (polymatroidCone V) (projectCIs (ciVars ({a}, {b}, C)) S) ({a}, {b}, C) :=
  marginal_exactImplies_projectCIs_iff hS ({a}, {b}, C)

/-- **Elemental projection characterization**: for any set `S` of marginal CIs and any elemental
CI triple `τ`, `ExactImplies (polymatroidCone V) S τ` holds if and only if
`ExactImplies (polymatroidCone V) (projectCIs (ciVars τ) S) τ`. -/
theorem marginal_elemental_exactImplies_projectCIs_iff [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ)
    {τ : CITriple V} (hτ : IsElementalCI τ) :
    ExactImplies (polymatroidCone V) S τ ↔
      ExactImplies (polymatroidCone V) (projectCIs (ciVars τ) S) τ := by
  obtain ⟨a, b, hτ_eq⟩ := isElementalCI_iff_exists_singleton.mp hτ
  rw [hτ_eq]
  exact marginal_elemental_singleton_exactImplies_projectCIs_iff hS a b τ.2.2

end ProjectionCharacterization

/-! ### Singleton $1$-relaxation for marginal CIs -/

section SingletonRelaxation

variable {V : Type*}

/-- **Four-term chain-rule partition** of a marginal mutual information term
`(insert a (B_X ∪ C_X), B_Y ∪ C_Y, ∅)` into `(C_Y, insert a (B_X ∪ C_X), ∅)`,
`(B_Y, C_X, C_Y)`, `(B_Y, B_X, C_X ∪ C_Y)`, and `({a}, B_Y, (C_X ∪ C_Y) ∪ B_X)`. -/
theorem ciEval_marginal_four_partition [DecidableEq V] (h : Finset V → ℝ) (a : V)
    (B_X C_X B_Y C_Y : Finset V) :
    let X : Finset V := insert a (B_X ∪ C_X)
    let Y : Finset V := B_Y ∪ C_Y
    let C : Finset V := C_X ∪ C_Y
    ciEval h (X, Y, ∅) =
      ciEval h (C_Y, X, ∅) + ciEval h (B_Y, C_X, C_Y) +
        ciEval h (B_Y, B_X, C) + ciEval h ({a}, B_Y, C ∪ B_X) := by
  intro X Y C
  have hX : X = C_X ∪ (B_X ∪ {a}) := by
    ext x; simp only [X, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  have h1 : ciEval h (X, Y, ∅) = ciEval h (C_Y, X, ∅) + ciEval h (B_Y, X, C_Y) := by
    rw [show Y = C_Y ∪ B_Y from Finset.union_comm B_Y C_Y, ciEval_union_right, Finset.union_empty,
      ciEval_comm h X C_Y ∅, ciEval_comm h X B_Y C_Y]
  have h2 : ciEval h (B_Y, X, C_Y) =
      ciEval h (B_Y, C_X, C_Y) + ciEval h (B_Y, B_X ∪ {a}, C) := by
    conv_lhs => rw [hX]
    rw [ciEval_union_right]
  have h3 : ciEval h (B_Y, B_X ∪ {a}, C) =
      ciEval h (B_Y, B_X, C) + ciEval h ({a}, B_Y, C ∪ B_X) := by
    rw [ciEval_union_right, ciEval_comm h B_Y {a} (B_X ∪ C), Finset.union_comm B_X C]
  linarith

private def indicatorPolymatroid [DecidableEq V] (a : V) (T : Finset V) : ℝ :=
  if a ∈ T then 1 else 0

private lemma indicatorPolymatroid_mem_polymatroidCone [DecidableEq V] (a : V) :
    indicatorPolymatroid a ∈ polymatroidCone V := by
  rw [mem_polymatroidCone_iff]
  refine ⟨by simp [indicatorPolymatroid], fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
  · dsimp only [indicatorPolymatroid]
    split_ifs with hA hB hB
    · linarith
    · exact absurd (hAB hA) hB
    · linarith
    · linarith
  · dsimp only [indicatorPolymatroid]
    by_cases hA : a ∈ A <;> by_cases hB : a ∈ B <;> simp [hA, hB]

private lemma ciEval_indicatorPolymatroid [DecidableEq V] (a : V) (X Y Z : Finset V) :
    ciEval (indicatorPolymatroid a) (X, Y, Z) =
      if a ∈ X ∧ a ∈ Y ∧ a ∉ Z then 1 else 0 := by
  rw [ciEval_apply]
  dsimp only [indicatorPolymatroid]
  by_cases haX : a ∈ X <;> by_cases haY : a ∈ Y <;> by_cases haZ : a ∈ Z <;>
    simp [haX, haY, haZ]

private lemma polymatroid_apply_nonneg [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) (T : Finset V) : 0 ≤ h T := by
  rw [← hh.1]; exact hh.2.1 (Finset.empty_subset T)

private lemma ciEval_singleton_left_le_apply [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) (a : V) (B C : Finset V) :
    ciEval h ({a}, B, C) ≤ h {a} := by
  rw [ciEval_apply]
  have hmono : h (B ∪ C) ≤ h ({a} ∪ B ∪ C) :=
    hh.2.1 (Finset.union_subset
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
  linarith [hh.2.2 {a} C, polymatroid_apply_nonneg hh ({a} ∩ C)]

private lemma apply_singleton_le_ciEval_of_mem [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) {a : V} {X Y : Finset V} (haX : a ∈ X) (haY : a ∈ Y) :
    h {a} ≤ ciEval h (X, Y, ∅) := by
  have hself : ciEval h ({a}, {a}, ∅) = h {a} := by
    rw [ciEval_self_eq, Finset.union_empty, hh.1, sub_zero]
  rw [← hself]
  exact ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr haX)
    (Finset.singleton_subset_iff.mpr haY) Finset.Subset.rfl (Finset.empty_subset _)

private def sdiffPolymatroid [DecidableEq V] (D : Finset V) (h : Finset V → ℝ) : Finset V → ℝ :=
  fun T ↦ h (T \ D)

private lemma sdiffPolymatroid_mem_polymatroidCone [DecidableEq V] (D : Finset V)
    {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V) :
    sdiffPolymatroid D h ∈ polymatroidCone V := by
  rw [mem_polymatroidCone_iff] at hh ⊢
  refine ⟨by simp [sdiffPolymatroid, hh.1],
    fun A B hAB ↦ hh.2.1 (Finset.sdiff_subset_sdiff hAB Finset.Subset.rfl), fun A B ↦ ?_⟩
  dsimp only [sdiffPolymatroid]
  have hin : (A ∩ B) \ D = (A \ D) ∩ (B \ D) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [Finset.union_sdiff_distrib, hin]
  exact hh.2.2 (A \ D) (B \ D)

private lemma ciEval_sdiffPolymatroid [DecidableEq V] (D : Finset V) (h : Finset V → ℝ)
    (X Y Z : Finset V) :
    ciEval (sdiffPolymatroid D h) (X, Y, Z) = ciEval h (X \ D, Y \ D, Z \ D) := by
  simp only [ciEval_apply, sdiffPolymatroid, Finset.union_sdiff_distrib]

private lemma ciEval_sdiffPolymatroid_le_of_isMarginalCI [DecidableEq V] (D : Finset V)
    {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V) {σ : CITriple V} (hσ : IsMarginalCI σ) :
    ciEval (sdiffPolymatroid D h) σ ≤ ciEval h σ := by
  rcases σ with ⟨X, Y, Z⟩
  rw [isMarginalCI_iff] at hσ; dsimp only at hσ; subst hσ
  rw [ciEval_sdiffPolymatroid, Finset.empty_sdiff]
  exact ciEval_le_of_subset hh Finset.sdiff_subset Finset.sdiff_subset Finset.Subset.rfl
    (Finset.empty_subset _)

private lemma ciSetEval_swap_insert_le [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) {S : Finset (CITriple V)} {X Y Z : Finset V}
    (hσ : (X, Y, Z) ∈ S) :
    ciSetEval h (insert (Y, X, Z) (S.erase (X, Y, Z))) ≤ ciSetEval h S := by
  by_cases hmem : (Y, X, Z) ∈ S.erase (X, Y, Z)
  · rw [Finset.insert_eq_of_mem hmem]
    exact ciSetEval_le_ciSetEval_of_subset hh (Finset.erase_subset _ _)
  · rw [ciSetEval_insert h hmem, ciEval_comm h Y X Z, ciSetEval_def, ciSetEval_def,
      Finset.add_sum_erase _ _ hσ]

private lemma exactImplies_swap_insert_iff [DecidableEq V] {S : Finset (CITriple V)}
    {X Y Z : Finset V} (hσ : (X, Y, Z) ∈ S) (τ : CITriple V) :
    ExactImplies (polymatroidCone V) (insert (Y, X, Z) (S.erase (X, Y, Z))) τ ↔
      ExactImplies (polymatroidCone V) S τ := by
  have hzero : ∀ h ∈ polymatroidCone V,
      ciSetEval h (insert (Y, X, Z) (S.erase (X, Y, Z))) = 0 ↔ ciSetEval h S = 0 := by
    intro h hh
    rw [ciSetEval_eq_zero_iff hh, ciSetEval_eq_zero_iff hh]
    refine ⟨fun hall ρ hρ ↦ ?_, fun hall ρ hρ ↦ ?_⟩
    · by_cases heq : ρ = (X, Y, Z)
      · subst heq; rw [ciEval_comm]; exact hall (Y, X, Z) (Finset.mem_insert_self _ _)
      · exact hall ρ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hρ⟩))
    · rcases Finset.mem_insert.mp hρ with rfl | hρ'
      · rw [ciEval_comm]; exact hall (X, Y, Z) hσ
      · exact hall ρ (Finset.mem_of_mem_erase hρ')
  exact ⟨fun himp h hh hS0 ↦ himp h hh ((hzero h hh).mpr hS0),
    fun himp h hh hS0 ↦ himp h hh ((hzero h hh).mp hS0)⟩

private lemma ciSetEval_insert_erase_le [DecidableEq V] {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) (σ' σ : CITriple V) (S : Finset (CITriple V)) :
    ciSetEval h (insert σ' (S.erase σ)) ≤ ciEval h σ' + ciSetEval h (S.erase σ) := by
  by_cases hmem : σ' ∈ S.erase σ
  · rw [Finset.insert_eq_of_mem hmem]; linarith [ciEval_nonneg hh σ']
  · rw [ciSetEval_insert h hmem]

private lemma union_insert_erase_eq [DecidableEq V] {B C : Finset V} {c : V} (hc : c ∈ C) :
    insert c B ∪ C.erase c = B ∪ C := by
  ext x; by_cases hxc : x = c <;> simp [hxc, hc]

private lemma cover_partition_props [DecidableEq V] {a : V} {B C X Y : Finset V}
    (hXY_disj : Disjoint X Y) (hXY_eq : X ∪ Y = {a} ∪ B ∪ C) (haX : a ∈ X) :
    X = insert a ((B ∩ X) ∪ (C ∩ X)) ∧
      Y = (B ∩ Y) ∪ (C ∩ Y) ∧
      (B ∩ X) ∪ (B ∩ Y) = B ∧
      (C ∩ X) ∪ (C ∩ Y) = C := by
  have haY : a ∉ Y := Finset.disjoint_left.mp hXY_disj haX
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hxX ↦ ?_, ?_⟩
    · have hxU : x ∈ {a} ∪ B ∪ C := hXY_eq ▸ Finset.mem_union_left Y hxX
      simp only [Finset.mem_union, Finset.mem_singleton] at hxU
      rcases hxU with (rfl | hxB) | hxC
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hxB, hxX⟩)
      · exact Or.inr (Or.inr ⟨hxC, hxX⟩)
    · rintro (rfl | ⟨_, hxX⟩ | ⟨_, hxX⟩)
      · exact haX
      · exact hxX
      · exact hxX
  · ext y
    simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hyY ↦ ?_, ?_⟩
    · have hyU : y ∈ {a} ∪ B ∪ C := hXY_eq ▸ Finset.mem_union_right X hyY
      simp only [Finset.mem_union, Finset.mem_singleton] at hyU
      rcases hyU with (rfl | hyB) | hyC
      · exact absurd hyY haY
      · exact Or.inl ⟨hyB, hyY⟩
      · exact Or.inr ⟨hyC, hyY⟩
    · rintro (⟨_, hyY⟩ | ⟨_, hyY⟩) <;> exact hyY
  · rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr
      (hXY_eq ▸ Finset.subset_union_right.trans Finset.subset_union_left)
  · rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (hXY_eq ▸ Finset.subset_union_right)

private lemma card_BX_union_C_lt [DecidableEq V] {B C X Y : Finset V}
    (hXY_disj : Disjoint X Y) (hBC : Disjoint B C) (hBY : (B ∩ Y).Nonempty) :
    ((B ∩ X) ∪ C).card < (B ∪ C).card := by
  obtain ⟨y, hy⟩ := hBY
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.union_subset_union_left Finset.inter_subset_left, fun heq ↦ ?_⟩)
  have hyU : y ∈ (B ∩ X) ∪ C := heq ▸ Finset.mem_union_left C (Finset.inter_subset_left hy)
  rcases Finset.mem_union.mp hyU with hyBX | hyC
  · exact Finset.disjoint_left.mp hXY_disj (Finset.inter_subset_right hyBX)
      (Finset.inter_subset_right hy)
  · exact Finset.disjoint_left.mp hBC (Finset.inter_subset_left hy) hyC

private lemma extract_marginal_cover [DecidableEq V] {S' : Finset (CITriple V)}
    {a : V} {B C : Finset V}
    (hS'_marg : ∀ σ ∈ S', IsMarginalCI σ) (hS'_vars : ciSetVars S' ⊆ {a} ∪ B ∪ C)
    (hdisj_all : ∀ σ ∈ S', Disjoint σ.1 σ.2.1)
    (haC : a ∉ C) (hBne : B.Nonempty) (hBC : Disjoint B C)
    (himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C)) :
    ∃ X Y : Finset V, (X, Y, ∅) ∈ S' ∧ Disjoint X Y ∧ X ∪ Y = {a} ∪ B ∪ C ∧
      X.Nonempty ∧ Y.Nonempty ∧ (a ∈ X ∨ a ∈ Y) := by
  have h1 : ¬ ({a} : Finset V) ⊆ C := fun hsub ↦ haC (hsub (Finset.mem_singleton_self a))
  have h2 : ¬ B ⊆ C := fun hsub ↦ by
    obtain ⟨b, hb⟩ := hBne; exact Finset.disjoint_left.mp hBC hb (hsub hb)
  obtain ⟨⟨X, Y, Z⟩, hσS', hcov, hXne, hYne⟩ :=
    exists_cover_of_exactImplies_polymatroidCone himp' h1 h2 hdisj_all
  have hZ : Z = ∅ := isMarginalCI_iff.mp (hS'_marg (X, Y, Z) hσS')
  subst hZ
  have hXY_sub : X ∪ Y ⊆ {a} ∪ B ∪ C := by
    have hsub := (ciVars_subset_ciSetVars hσS').trans hS'_vars
    rwa [ciVars_mk, Finset.union_empty] at hsub
  have hU_sub : {a} ∪ B ∪ C ⊆ X ∪ Y := by rwa [ciVars_mk, ciVars_mk, Finset.union_empty] at hcov
  have hXY_eq : X ∪ Y = {a} ∪ B ∪ C := Finset.Subset.antisymm hXY_sub hU_sub
  refine ⟨X, Y, hσS', hdisj_all _ hσS', hXY_eq, hXne.mono Finset.inter_subset_right,
    hYne.mono Finset.inter_subset_right, ?_⟩
  exact Finset.mem_union.mp (hXY_eq.symm ▸
    Finset.mem_union_left C (Finset.mem_union_left B (Finset.mem_singleton_self a)))

private lemma overlap_elim_w_mem_B [DecidableEq V]
    {S' : Finset (CITriple V)} (hS' : ∀ σ ∈ S', IsMarginalCI σ)
    {a w : V} {B C X Y : Finset V}
    (haB : a ∉ B) (haC : a ∉ C) (hBC : Disjoint B C)
    (himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C))
    (hσ : (X, Y, ∅) ∈ S') (hYU : Y ⊆ {a} ∪ B ∪ C)
    (hwX : w ∈ X) (hwY : w ∈ Y) (hwB : w ∈ B) (haY : a ∉ Y)
    (ih_k : ∀ k' < (B ∪ C).card, ∀ m' : ℕ, ∀ {T : Finset (CITriple V)},
      (∀ ρ ∈ T, IsMarginalCI ρ) → ∀ (a' : V) (B' C' : Finset V),
      (B' ∪ C').card = k' → C'.card = m' →
      a' ∉ B' → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
      ExactImplies (polymatroidCone V) T ({a'}, B', C') →
      ApproxImpliesWith (polymatroidCone V) 1 T ({a'}, B', C')) :
    ApproxImpliesWith (polymatroidCone V) 1 S' ({a}, B, C) := by
  let D : Finset V := B.erase w ∪ C
  have hwC : w ∉ C := Finset.disjoint_left.mp hBC hwB
  have hwD : w ∉ D := Finset.notMem_union.mpr ⟨Finset.notMem_erase w B, hwC⟩
  have hwa : w ≠ a := fun heq ↦ haB (heq ▸ hwB)
  have hY_sub : Y.erase w ⊆ D := by
    intro y hy
    rcases Finset.mem_erase.mp hy with ⟨hyw, hyY⟩
    have hyU := hYU hyY
    simp only [Finset.mem_union, Finset.mem_singleton] at hyU
    rcases hyU with (rfl | hyB) | hyC
    · exact absurd hyY haY
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyw, hyB⟩)
    · exact Finset.mem_union_right _ hyC
  let σ' : CITriple V := (X.erase w, Y.erase w, ∅)
  let S'' : Finset (CITriple V) := insert σ' (S'.erase (X, Y, ∅))
  have hS''_marg : ∀ ρ ∈ S'', IsMarginalCI ρ := fun ρ hρ ↦ by
    rcases Finset.mem_insert.mp hρ with rfl | hρ'
    · rfl
    · exact hS' ρ (Finset.mem_of_mem_erase hρ')
  have himp'' : ExactImplies (polymatroidCone V) S'' ({a}, B.erase w, C) := by
    intro h hh hS''0
    let g := sdiffPolymatroid {w} h
    have hg : g ∈ polymatroidCone V := sdiffPolymatroid_mem_polymatroidCone {w} hh
    have hgS' : ciSetEval g S' = 0 := by
      rw [ciSetEval_eq_zero_iff hg S']
      intro ρ hρ
      by_cases heq : ρ = (X, Y, ∅)
      · subst heq; dsimp only [g]
        rw [ciEval_sdiffPolymatroid, Finset.sdiff_singleton_eq_erase,
          Finset.sdiff_singleton_eq_erase, Finset.empty_sdiff]
        exact (ciSetEval_eq_zero_iff hh S'').mp hS''0 σ' (Finset.mem_insert_self _ _)
      · have hρ0 := (ciSetEval_eq_zero_iff hh S'').mp hS''0 ρ
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hρ⟩))
        exact le_antisymm
          ((ciEval_sdiffPolymatroid_le_of_isMarginalCI {w} hh (hS' ρ hρ)).trans_eq hρ0)
          (ciEval_nonneg hg ρ)
    have hgτ := himp' g hg hgS'
    dsimp only [g] at hgτ
    rw [ciEval_sdiffPolymatroid] at hgτ
    have ha_sdiff : ({a} : Finset V) \ {w} = {a} := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem]
      exact Finset.notMem_singleton.mpr hwa
    have hB_sdiff : B \ {w} = B.erase w := Finset.sdiff_singleton_eq_erase w B
    have hC_sdiff : C \ {w} = C := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hwC]
    rwa [ha_sdiff, hB_sdiff, hC_sdiff] at hgτ
  have hS''_bound : ∀ h ∈ polymatroidCone V,
      ciEval h ({a}, B.erase w, C) ≤ ciSetEval h S'' := by
    by_cases hB'ne : (B.erase w).Nonempty
    · have hD_eq : D = (B ∪ C).erase w := by
        ext x; by_cases hxw : x = w <;> simp [D, hxw, hwC]
      have hlt : D.card < (B ∪ C).card := by
        rw [hD_eq]; exact Finset.card_erase_lt_of_mem (Finset.mem_union_left C hwB)
      have haB' : a ∉ B.erase w := fun h ↦ haB (Finset.erase_subset w B h)
      have hBC' : Disjoint (B.erase w) C := hBC.mono_left (Finset.erase_subset w B)
      have hih := ih_k D.card hlt C.card hS''_marg a (B.erase w) C rfl rfl haB' haC hB'ne hBC'
        himp''
      exact fun h hh ↦ by simpa only [one_mul] using hih h hh
    · intro h hh
      rw [Finset.not_nonempty_iff_eq_empty.mp hB'ne, ciEval_empty_right]
      exact ciSetEval_nonneg hh S''
  intro h hh
  rw [one_mul]
  have hB_eq : B.erase w ∪ {w} = B := by
    rw [Finset.union_comm, Finset.singleton_union, Finset.insert_erase hwB]
  have hchain : ciEval h ({a}, B, C) =
      ciEval h ({a}, B.erase w, C) + ciEval h ({a}, {w}, D) := by
    conv_lhs => rw [← hB_eq]
    rw [ciEval_union_right]
  have hsub1 : h (X ∪ Y) + h (X.erase w) ≤ h X + h ((X ∪ Y).erase w) := by
    have hun : X ∪ (X ∪ Y).erase w = X ∪ Y := by
      ext x; by_cases hxw : x = w <;> simp [hxw, hwX]
    have hin : X ∩ (X ∪ Y).erase w = X.erase w := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_union]; tauto
    simpa only [hun, hin] using hh.2.2 X ((X ∪ Y).erase w)
  have hsub2 : h (insert w D) + h (Y.erase w) ≤ h Y + h D := by
    have hun : Y ∪ D = insert w D := by
      ext x
      by_cases hxw : x = w
      · simp [hxw, hwY]
      · simp only [Finset.mem_union, Finset.mem_insert, hxw, false_or]
        exact ⟨fun hx ↦ hx.elim (fun hy ↦ hY_sub (Finset.mem_erase.mpr ⟨hxw, hy⟩)) id, Or.inr⟩
    have hin : Y ∩ D = Y.erase w := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hxY, hxD⟩ ↦ ⟨fun hxw ↦ hwD (hxw ▸ hxD), hxY⟩,
        fun ⟨hxw, hxY⟩ ↦ ⟨hxY, hY_sub (Finset.mem_erase.mpr ⟨hxw, hxY⟩)⟩⟩
    simpa only [hun, hin] using hh.2.2 Y D
  have hmono_aD : h ({a} ∪ D) ≤ h ({a} ∪ {w} ∪ D) :=
    hh.2.1 (Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
  have hstep_w : ciEval h ({a}, {w}, D) ≤ h (insert w D) - h D := by
    rw [ciEval_apply, Finset.singleton_union w D]; linarith
  have herase_union : X.erase w ∪ Y.erase w = (X ∪ Y).erase w := by
    ext x; simp only [Finset.mem_union, Finset.mem_erase]; tauto
  have hdiff_σ : ciEval h σ' + ciEval h ({a}, {w}, D) ≤ ciEval h (X, Y, ∅) := by
    have he1 : ciEval h σ' = h (X.erase w) + h (Y.erase w) - h ((X ∪ Y).erase w) := by
      simp only [σ', ciEval_apply, Finset.union_empty, hh.1, herase_union, sub_zero]
    have he2 : ciEval h (X, Y, ∅) = h X + h Y - h (X ∪ Y) := by
      simp only [ciEval_apply, Finset.union_empty, hh.1, sub_zero]
    linarith
  have h3 : ciEval h (X, Y, ∅) + ciSetEval h (S'.erase (X, Y, ∅)) = ciSetEval h S' := by
    rw [ciSetEval_def, ciSetEval_def, Finset.add_sum_erase _ _ hσ]
  linarith [hS''_bound h hh, ciSetEval_insert_erase_le hh σ' (X, Y, ∅) S']

private lemma exactImplies_contradiction_empty_BY [DecidableEq V]
    {S' : Finset (CITriple V)} {a : V} {B C X Y : Finset V}
    (himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C))
    (hCmin' : ∀ c ∈ C, ¬ ExactImplies (polymatroidCone V) S' ({a}, insert c B, C.erase c))
    (hσ : (X, Y, ∅) ∈ S') (hXY_disj : Disjoint X Y) (hXY_eq : X ∪ Y = {a} ∪ B ∪ C)
    (hYne : Y.Nonempty) (haX : a ∈ X) (hBY_empty : B ∩ Y = ∅) : False := by
  obtain ⟨_, hY_eq, _, hC_eq⟩ := cover_partition_props hXY_disj hXY_eq haX
  rw [hBY_empty, Finset.empty_union] at hY_eq
  obtain ⟨c, hcY⟩ := hYne
  have hcCY : c ∈ C ∩ Y := hY_eq ▸ hcY
  have hcC : c ∈ C := (Finset.mem_inter.mp hcCY).1
  apply hCmin' c hcC
  intro h hh hS'0
  have hσ0 := (ciSetEval_eq_zero_iff hh S').mp hS'0 (X, Y, ∅) hσ
  have hτ0 := himp' h hh hS'0
  have hα1_0 : ciEval h ({a}, C ∩ Y, C ∩ X) = 0 :=
    le_antisymm ((ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr haX)
      Finset.inter_subset_right (Finset.empty_subset _)
      (Finset.inter_subset_right.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))).trans_eq hσ0)
      (ciEval_nonneg hh _)
  have hcomb_0 : ciEval h ({a}, (C ∩ Y) ∪ B, C ∩ X) = 0 := by
    rw [ciEval_union_right, Finset.union_comm (C ∩ Y) (C ∩ X), hC_eq, hα1_0, hτ0, add_zero]
  have hcCX : c ∉ C ∩ X := fun hmem ↦
    Finset.disjoint_left.mp hXY_disj (Finset.mem_inter.mp hmem).2 hcY
  have hCX_sub : C ∩ X ⊆ C.erase c := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hcCX (heq ▸ hx), (Finset.mem_inter.mp hx).1⟩
  have hle : ciEval h ({a}, insert c B, C.erase c) ≤ ciEval h ({a}, (C ∩ Y) ∪ B, C ∩ X) := by
    refine ciEval_le_of_subset hh Finset.Subset.rfl
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left B hcCY, Finset.subset_union_right⟩)
      hCX_sub fun x hx ↦ ?_
    rcases Finset.mem_union.mp (hC_eq.symm ▸ Finset.erase_subset c C hx) with hxX | hxY
    · exact Finset.mem_union_right _ hxX
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left B hxY))
  exact le_antisymm (hle.trans_eq hcomb_0) (ciEval_nonneg hh _)

private lemma exactImplies_marginal_S1_step [DecidableEq V]
    {S' : Finset (CITriple V)} (hS' : ∀ σ ∈ S', IsMarginalCI σ)
    {a : V} {B C X Y : Finset V}
    (haB : a ∉ B) (hBC : Disjoint B C)
    (himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C))
    (hXY_disj : Disjoint X Y) (hXY_eq : X ∪ Y = {a} ∪ B ∪ C) (haX : a ∈ X) :
    ExactImplies (polymatroidCone V)
      (insert (C ∩ Y, X, ∅) (S'.erase (X, Y, ∅))) ({a}, B ∩ X, C) := by
  obtain ⟨_, hY_eq, hB_eq, _⟩ := cover_partition_props hXY_disj hXY_eq haX
  let B_Y : Finset V := B ∩ Y
  let S₁ : Finset (CITriple V) := insert (C ∩ Y, X, ∅) (S'.erase (X, Y, ∅))
  intro h hh hS₁0
  let g := sdiffPolymatroid B_Y h
  have hg : g ∈ polymatroidCone V := sdiffPolymatroid_mem_polymatroidCone B_Y hh
  have hX_sdiff : X \ B_Y = X :=
    Finset.sdiff_eq_self_of_disjoint (hXY_disj.mono_right Finset.inter_subset_right)
  have hY_sdiff : Y \ B_Y = C ∩ Y := by
    conv_lhs => rw [hY_eq, Finset.union_comm]
    exact Finset.union_sdiff_cancel_right
      (hBC.symm.mono Finset.inter_subset_left Finset.inter_subset_left)
  have hgS' : ciSetEval g S' = 0 := by
    rw [ciSetEval_eq_zero_iff hg S']
    intro ρ hρ
    by_cases heq : ρ = (X, Y, ∅)
    · subst heq; dsimp only [g]
      rw [ciEval_sdiffPolymatroid, hX_sdiff, hY_sdiff, Finset.empty_sdiff, ciEval_comm]
      exact (ciSetEval_eq_zero_iff hh S₁).mp hS₁0 (C ∩ Y, X, ∅) (Finset.mem_insert_self _ _)
    · have hρ0 := (ciSetEval_eq_zero_iff hh S₁).mp hS₁0 ρ
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hρ⟩))
      exact le_antisymm
        ((ciEval_sdiffPolymatroid_le_of_isMarginalCI B_Y hh (hS' ρ hρ)).trans_eq hρ0)
        (ciEval_nonneg hg ρ)
  have hgτ := himp' g hg hgS'
  dsimp only [g] at hgτ
  rw [ciEval_sdiffPolymatroid] at hgτ
  have ha_sdiff : ({a} : Finset V) \ B_Y = {a} :=
    Finset.sdiff_eq_self_of_disjoint
      (Finset.disjoint_singleton_left.mpr fun h ↦ haB (Finset.inter_subset_left h))
  have hB_sdiff : B \ B_Y = B ∩ X := by
    conv_lhs => rw [← hB_eq]
    exact Finset.union_sdiff_cancel_right
      (hXY_disj.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hC_sdiff : C \ B_Y = C :=
    Finset.sdiff_eq_self_of_disjoint (hBC.symm.mono_right Finset.inter_subset_left)
  rwa [ha_sdiff, hB_sdiff, hC_sdiff] at hgτ

private lemma disjoint_cover_case_approxImpliesWith [DecidableEq V]
    {S' : Finset (CITriple V)} (hS' : ∀ σ ∈ S', IsMarginalCI σ)
    {a : V} {B C X Y : Finset V}
    (haB : a ∉ B) (haC : a ∉ C) (hBC : Disjoint B C)
    (himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C))
    (hCmin' : ∀ c ∈ C, ¬ ExactImplies (polymatroidCone V) S' ({a}, insert c B, C.erase c))
    (hσ : (X, Y, ∅) ∈ S') (hXY_disj : Disjoint X Y) (hXY_eq : X ∪ Y = {a} ∪ B ∪ C)
    (hYne : Y.Nonempty) (haX : a ∈ X)
    (ih_k : ∀ k' < (B ∪ C).card, ∀ m' : ℕ, ∀ {T : Finset (CITriple V)},
      (∀ ρ ∈ T, IsMarginalCI ρ) → ∀ (a' : V) (B' C' : Finset V),
      (B' ∪ C').card = k' → C'.card = m' →
      a' ∉ B' → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
      ExactImplies (polymatroidCone V) T ({a'}, B', C') →
      ApproxImpliesWith (polymatroidCone V) 1 T ({a'}, B', C')) :
    ApproxImpliesWith (polymatroidCone V) 1 S' ({a}, B, C) := by
  obtain ⟨hX_eq, hY_eq, hB_eq, hC_eq⟩ := cover_partition_props hXY_disj hXY_eq haX
  let B_X : Finset V := B ∩ X
  let C_X : Finset V := C ∩ X
  let B_Y : Finset V := B ∩ Y
  let C_Y : Finset V := C ∩ Y
  by_cases hBY : B_Y.Nonempty
  · by_cases hBX : B_X.Nonempty
    · let σ₁ : CITriple V := (C_Y, X, ∅)
      let S₁ : Finset (CITriple V) := insert σ₁ (S'.erase (X, Y, ∅))
      have hS₁_marg : ∀ ρ ∈ S₁, IsMarginalCI ρ := fun ρ hρ ↦ by
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · rfl
        · exact hS' ρ (Finset.mem_of_mem_erase hρ')
      have himp_S₁ := exactImplies_marginal_S1_step hS' haB hBC himp' hXY_disj hXY_eq haX
      have hlt := card_BX_union_C_lt hXY_disj hBC hBY
      have hih := ih_k (B_X ∪ C).card hlt C.card hS₁_marg a B_X C rfl rfl
        (fun h ↦ haB (Finset.inter_subset_left h)) haC hBX
        (hBC.mono_left Finset.inter_subset_left) himp_S₁
      intro h hh
      rw [one_mul]
      have h1 : ciEval h ({a}, B_X, C) ≤ ciSetEval h S₁ := by simpa only [one_mul] using hih h hh
      have h2 := ciSetEval_insert_erase_le hh σ₁ (X, Y, ∅) S'
      have h3 : ciEval h (X, Y, ∅) + ciSetEval h (S'.erase (X, Y, ∅)) = ciSetEval h S' := by
        rw [ciSetEval_def, ciSetEval_def, Finset.add_sum_erase _ _ hσ]
      have hpart := ciEval_marginal_four_partition h a B_X C_X B_Y C_Y
      dsimp only at hpart
      rw [← hX_eq, ← hY_eq, hC_eq] at hpart
      have hchain : ciEval h ({a}, B, C) =
          ciEval h ({a}, B_X, C) + ciEval h ({a}, B_Y, C ∪ B_X) := by
        conv_lhs => rw [← hB_eq]
        rw [ciEval_union_right, Finset.union_comm B_X C]
      dsimp only [σ₁] at h2
      linarith [ciEval_nonneg hh (B_Y, C_X, C_Y), ciEval_nonneg hh (B_Y, B_X, C)]
    · dsimp only [B_X] at hBX
      have hBY_sub : B ⊆ Y := by
        rw [← hB_eq, Finset.not_nonempty_iff_eq_empty.mp hBX, Finset.empty_union]
        exact Finset.inter_subset_right
      intro h hh
      rw [one_mul]
      refine (ciEval_le_of_subset hh (Finset.singleton_subset_iff.mpr haX) hBY_sub
        (Finset.empty_subset _) ?_).trans (ciEval_le_ciSetEval_of_mem hh hσ)
      rw [Finset.union_empty, hXY_eq]; exact Finset.subset_union_right
  · exact False.elim (exactImplies_contradiction_empty_BY himp' hCmin' hσ hXY_disj hXY_eq hYne
      haX (Finset.not_nonempty_iff_eq_empty.mp hBY))

private lemma singleton_marginal_approxImpliesWith_aux [DecidableEq V] :
    ∀ k : ℕ, ∀ m : ℕ, ∀ {S : Finset (CITriple V)}, (∀ σ ∈ S, IsMarginalCI σ) →
      ∀ (a : V) (B C : Finset V),
      (B ∪ C).card = k → C.card = m →
      a ∉ B → a ∉ C → B.Nonempty → Disjoint B C →
      ExactImplies (polymatroidCone V) S ({a}, B, C) →
      ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B, C) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih_k =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih_m =>
      intro S hS a B C hk hm haB haC hBne hBC himp
      have ih_k' : ∀ k' < (B ∪ C).card, ∀ m' : ℕ, ∀ {T : Finset (CITriple V)},
          (∀ ρ ∈ T, IsMarginalCI ρ) → ∀ (a' : V) (B' C' : Finset V),
          (B' ∪ C').card = k' → C'.card = m' →
          a' ∉ B' → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
          ExactImplies (polymatroidCone V) T ({a'}, B', C') →
          ApproxImpliesWith (polymatroidCone V) 1 T ({a'}, B', C') :=
        fun k' hk' ↦ ih_k k' (hk ▸ hk')
      by_cases hCmin : ∃ c ∈ C,
          ExactImplies (polymatroidCone V) S ({a}, insert c B, C.erase c)
      · obtain ⟨c, hcC, himp_c⟩ := hCmin
        have haB' : a ∉ insert c B := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hB
          · exact haC hcC
          · exact haB hB
        have hBC' : Disjoint (insert c B) (C.erase c) :=
          Finset.disjoint_insert_left.mpr
            ⟨Finset.notMem_erase c C, hBC.mono_right (Finset.erase_subset c C)⟩
        have hih := ih_m (C.erase c).card (hm ▸ Finset.card_erase_lt_of_mem hcC) hS a
          (insert c B) (C.erase c) ((union_insert_erase_eq hcC).symm ▸ hk) rfl haB'
          (fun h ↦ haC (Finset.erase_subset c C h)) (Finset.insert_nonempty c B) hBC' himp_c
        intro h hh
        refine (ciEval_le_of_subset hh Finset.Subset.rfl (Finset.subset_insert c B)
          (Finset.erase_subset c C) fun x hx ↦ ?_).trans (hih h hh)
        by_cases hxc : x = c
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (hxc ▸ Finset.mem_insert_self c B))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxc, hx⟩)
      · push Not at hCmin
        let U : Finset V := {a} ∪ B ∪ C
        let S' : Finset (CITriple V) := projectCIs U S
        have hS'_marg : ∀ σ ∈ S', IsMarginalCI σ := fun σ hσ ↦ by
          obtain ⟨ρ, hρ, rfl⟩ := mem_projectCIs_iff.mp hσ
          exact isMarginalCI_projectCI U (hS ρ hρ)
        have himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C) :=
          (marginal_exactImplies_projectCIs_iff hS ({a}, B, C)).mp himp
        have hCmin' : ∀ c ∈ C,
            ¬ ExactImplies (polymatroidCone V) S' ({a}, insert c B, C.erase c) :=
          fun c hcC hc_imp ↦ hCmin c hcC <|
            (marginal_exactImplies_projectCIs_of_subset hS (by
              rw [ciVars_mk, Finset.union_assoc, union_insert_erase_eq hcC,
                ← Finset.union_assoc])).mpr hc_imp
        suffices hS'_approx : ApproxImpliesWith (polymatroidCone V) 1 S' ({a}, B, C) by
          intro h hh
          refine (hS'_approx h hh).trans ?_
          rw [one_mul, one_mul]; exact ciSetEval_projectCIs_le hh U hS
        by_cases hdisj_all : ∀ σ ∈ S', Disjoint σ.1 σ.2.1
        · obtain ⟨X, Y, hσS', hXY_disj, hXY_eq, hXne, hYne, haXY⟩ :=
            extract_marginal_cover hS'_marg (ciSetVars_projectCIs_subset U S) hdisj_all haC hBne
              hBC himp'
          by_cases haX : a ∈ X
          · exact disjoint_cover_case_approxImpliesWith hS'_marg haB haC hBC himp' hCmin'
              hσS' hXY_disj hXY_eq hYne haX ih_k'
          · have haY : a ∈ Y := haXY.resolve_left haX
            let S'_swap : Finset (CITriple V) := insert (Y, X, ∅) (S'.erase (X, Y, ∅))
            have hS'_swap_marg : ∀ ρ ∈ S'_swap, IsMarginalCI ρ := fun ρ hρ ↦ by
              rcases Finset.mem_insert.mp hρ with rfl | hρ'
              · rfl
              · exact hS'_marg ρ (Finset.mem_of_mem_erase hρ')
            have hres := disjoint_cover_case_approxImpliesWith hS'_swap_marg haB haC hBC
              ((exactImplies_swap_insert_iff hσS' _).mpr himp')
              (fun c hc h_imp ↦ hCmin' c hc ((exactImplies_swap_insert_iff hσS' _).mp h_imp))
              (Finset.mem_insert_self _ _) hXY_disj.symm (Finset.union_comm Y X ▸ hXY_eq)
              hXne haY ih_k'
            intro h hh
            refine (hres h hh).trans ?_
            rw [one_mul, one_mul]; exact ciSetEval_swap_insert_le hh hσS'
        · push Not at hdisj_all
          obtain ⟨⟨X, Y, Z⟩, hσS', hnot_disj⟩ := hdisj_all
          have hZ : Z = ∅ := isMarginalCI_iff.mp (hS'_marg (X, Y, Z) hσS')
          subst hZ
          have hXY_sub : X ∪ Y ⊆ U := by
            have hsub := (ciVars_subset_ciSetVars hσS').trans (ciSetVars_projectCIs_subset U S)
            rwa [ciVars_mk, Finset.union_empty] at hsub
          by_cases haXY_both : a ∈ X ∧ a ∈ Y
          · intro h hh
            rw [one_mul]
            exact (ciEval_singleton_left_le_apply hh a B C).trans
              ((apply_singleton_le_ciEval_of_mem hh haXY_both.1 haXY_both.2).trans
                (ciEval_le_ciSetEval_of_mem hh hσS'))
          · obtain ⟨w, hwX, hwY⟩ := Finset.not_disjoint_iff.mp hnot_disj
            have hwU : w ∈ {a} ∪ B ∪ C := hXY_sub (Finset.mem_union_left Y hwX)
            simp only [Finset.mem_union, Finset.mem_singleton] at hwU
            rcases hwU with (rfl | hwB) | hwC
            · exact absurd ⟨hwX, hwY⟩ haXY_both
            · by_cases haY : a ∈ Y
              · let S'_swap : Finset (CITriple V) := insert (Y, X, ∅) (S'.erase (X, Y, ∅))
                have hS'_swap_marg : ∀ ρ ∈ S'_swap, IsMarginalCI ρ := fun ρ hρ ↦ by
                  rcases Finset.mem_insert.mp hρ with rfl | hρ'
                  · rfl
                  · exact hS'_marg ρ (Finset.mem_of_mem_erase hρ')
                have hres := overlap_elim_w_mem_B hS'_swap_marg haB haC hBC
                  ((exactImplies_swap_insert_iff hσS' _).mpr himp')
                  (Finset.mem_insert_self _ _) (Finset.subset_union_left.trans hXY_sub)
                  hwY hwX hwB (fun haX ↦ haXY_both ⟨haX, haY⟩) ih_k'
                intro h hh
                refine (hres h hh).trans ?_
                rw [one_mul, one_mul]; exact ciSetEval_swap_insert_le hh hσS'
              · exact overlap_elim_w_mem_B hS'_marg haB haC hBC himp' hσS'
                  (Finset.subset_union_right.trans hXY_sub) hwX hwY hwB haY ih_k'
            · exfalso
              apply hCmin' w hwC
              intro h hh hS'0
              have hσ0 := (ciSetEval_eq_zero_iff hh S').mp hS'0 (X, Y, ∅) hσS'
              have hw0 : h {w} = 0 :=
                le_antisymm ((apply_singleton_le_ciEval_of_mem hh hwX hwY).trans_eq hσ0)
                  (polymatroid_apply_nonneg hh {w})
              have haw0 : ciEval h ({a}, {w}, C.erase w) = 0 := by
                rw [ciEval_comm]
                exact le_antisymm
                  ((ciEval_singleton_left_le_apply hh w {a} (C.erase w)).trans_eq hw0)
                  (ciEval_nonneg hh _)
              rw [ciEval_insert_right, Finset.insert_erase hwC, haw0, himp' h hh hS'0, add_zero]

/-- **Singleton $1$-relaxation for marginal CIs**: for any finite set `S` of marginal CIs, any
element `a : V`, and any subsets `B C : Finset V`, `ExactImplies (polymatroidCone V) S ({a}, B, C)`
holds if and only if `ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B, C)`. -/
theorem singleton_marginal_exactImplies_iff_approxImpliesWith [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ) (a : V) (B C : Finset V) :
    ExactImplies (polymatroidCone V) S ({a}, B, C) ↔
      ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B, C) := by
  refine ⟨fun himp ↦ ?_, approxImpliesWith_imp_exactImplies (Set.Subset.refl _)⟩
  by_cases haC : a ∈ C
  · intro h hh
    rw [ciEval_of_subset_left hh (Finset.singleton_subset_iff.mpr haC), one_mul]
    exact ciSetEval_nonneg hh S
  · let B' : Finset V := B \ C
    have himp' : ExactImplies (polymatroidCone V) S ({a}, B', C) := fun h hh hS0 ↦ by
      rw [ciEval_sdiff_right]; exact himp h hh hS0
    suffices hB' : ApproxImpliesWith (polymatroidCone V) 1 S ({a}, B', C) by
      intro h hh; rw [← ciEval_sdiff_right]; exact hB' h hh
    by_cases hB'ne : B'.Nonempty
    · by_cases haB' : a ∈ B'
      · have hex_mem : ∃ σ ∈ S, a ∈ σ.1 ∧ a ∈ σ.2.1 := by
          by_contra hnone; push Not at hnone
          let h_a := indicatorPolymatroid a
          have hh_a : h_a ∈ polymatroidCone V := indicatorPolymatroid_mem_polymatroidCone a
          have hS0 : ciSetEval h_a S = 0 := by
            rw [ciSetEval_eq_zero_iff hh_a S]
            intro ⟨X, Y, Z⟩ hσ
            have hZ : Z = ∅ := isMarginalCI_iff.mp (hS (X, Y, Z) hσ)
            subst hZ; dsimp only [h_a]
            rw [ciEval_indicatorPolymatroid]
            exact ite_eq_right_iff.mpr fun ⟨haX, haY, _⟩ ↦ absurd haY (hnone (X, Y, ∅) hσ haX)
          have hτ1 : ciEval h_a ({a}, B', C) = 1 := by
            dsimp only [h_a]; rw [ciEval_indicatorPolymatroid]
            exact ite_eq_left_iff.mpr fun hnot ↦
              absurd ⟨Finset.mem_singleton_self a, haB', haC⟩ hnot
          linarith [himp' h_a hh_a hS0]
        obtain ⟨⟨X, Y, Z⟩, hσ, haX, haY⟩ := hex_mem
        have hZ : Z = ∅ := isMarginalCI_iff.mp (hS (X, Y, Z) hσ)
        subst hZ
        intro h hh; rw [one_mul]
        exact (ciEval_singleton_left_le_apply hh a B' C).trans
          ((apply_singleton_le_ciEval_of_mem hh haX haY).trans
            (ciEval_le_ciSetEval_of_mem hh hσ))
      · exact singleton_marginal_approxImpliesWith_aux (B' ∪ C).card C.card hS a B' C rfl rfl
          haB' haC hB'ne Finset.sdiff_disjoint himp'
    · intro h hh
      rw [Finset.not_nonempty_iff_eq_empty.mp hB'ne, ciEval_empty_right, one_mul]
      exact ciSetEval_nonneg hh S

end SingletonRelaxation

/-! ### General $\min\{|A|, |B|\}$-relaxation and $\frac{n}{2}$-relaxation -/

section MarginalRelaxation

variable {V : Type*}

private lemma exactImplies_split_add [DecidableEq V] {S : Finset (CITriple V)}
    {τ τ₁ τ₂ : CITriple V} (himp : ExactImplies (polymatroidCone V) S τ)
    (hadd : ∀ h ∈ polymatroidCone V, ciEval h τ = ciEval h τ₁ + ciEval h τ₂) :
    ExactImplies (polymatroidCone V) S τ₁ ∧ ExactImplies (polymatroidCone V) S τ₂ := by
  refine ⟨fun h hh hS0 ↦ ?_, fun h hh hS0 ↦ ?_⟩ <;>
  · have h0 := himp h hh hS0; rw [hadd h hh] at h0
    linarith [ciEval_nonneg hh τ₁, ciEval_nonneg hh τ₂]

private lemma marginal_exactImplies_imp_approxImpliesWith_card_left [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ) (A B C : Finset V)
    (himp : ExactImplies (polymatroidCone V) S (A, B, C)) :
    ApproxImpliesWith (polymatroidCone V) (A.card : ℝ) S (A, B, C) := by
  induction A using Finset.induction_on generalizing C with
  | empty =>
    intro h hh; rw [Finset.card_empty, Nat.cast_zero, zero_mul, ciEval_empty_left]
  | @insert a A' haA' ih =>
    have hsplit := exactImplies_split_add himp fun h _ ↦ ciEval_insert_left h a A' B C
    have h1 := (singleton_marginal_exactImplies_iff_approxImpliesWith hS a B C).mp hsplit.1
    have h2 := ih (insert a C) hsplit.2
    intro h hh
    rw [ciEval_insert_left, Finset.card_insert_of_notMem haA', Nat.cast_add, Nat.cast_one, add_mul]
    linarith [h1 h hh, h2 h hh]

/-- **$\min\{|A|, |B|\}$-relaxation for marginal CIs**: if every triple in `S` is marginal, then
for any CI triple `τ`, `ExactImplies (polymatroidCone V) S τ` holds if and only if
`ApproxImpliesWith (polymatroidCone V) ((min τ.1.card τ.2.1.card : ℕ) : ℝ) S τ`. -/
theorem marginal_exactImplies_iff [DecidableEq V] {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsMarginalCI σ) (τ : CITriple V) :
    ExactImplies (polymatroidCone V) S τ ↔
      ApproxImpliesWith (polymatroidCone V) ((min τ.1.card τ.2.1.card : ℕ) : ℝ) S τ := by
  refine ⟨fun himp ↦ ?_, approxImpliesWith_imp_exactImplies (Set.Subset.refl _)⟩
  rcases τ with ⟨A, B, C⟩; dsimp only
  have hA := marginal_exactImplies_imp_approxImpliesWith_card_left hS A B C himp
  have hB := marginal_exactImplies_imp_approxImpliesWith_card_left hS B A C fun h hh hS0 ↦ by
    rw [ciEval_comm]; exact himp h hh hS0
  intro h hh
  have hleA : ciEval h (A, B, C) ≤ (A.card : ℝ) * ciSetEval h S := hA h hh
  have hleB : ciEval h (A, B, C) ≤ (B.card : ℝ) * ciSetEval h S := by
    rw [ciEval_comm]; exact hB h hh
  rcases le_total A.card B.card with hAB | hBA
  · rwa [min_eq_left hAB]
  · rwa [min_eq_right hBA]

/-- **$\frac{n}{2}$-relaxation for disjoint consequents from marginal CIs**: on a finite variable
type `V`, if every triple in `S` is marginal and `Disjoint τ.1 τ.2.1`, then
`ExactImplies (polymatroidCone V) S τ` holds if and only if
`ApproxImpliesWith (polymatroidCone V) ((Fintype.card V : ℝ) / 2) S τ`. -/
theorem marginal_approxImpliesWith_half_card [Fintype V] [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ)
    {τ : CITriple V} (hdisj : Disjoint τ.1 τ.2.1) :
    ExactImplies (polymatroidCone V) S τ ↔
      ApproxImpliesWith (polymatroidCone V) ((Fintype.card V : ℝ) / 2) S τ := by
  refine ⟨fun himp ↦ ?_, approxImpliesWith_imp_exactImplies (Set.Subset.refl _)⟩
  have hcard_sum : τ.1.card + τ.2.1.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have h2 : 2 * min τ.1.card τ.2.1.card ≤ Fintype.card V := by omega
  have h2R : (2 : ℝ) * ((min τ.1.card τ.2.1.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast h2
  exact approxImpliesWith_mono_lam (Set.Subset.refl _) (by linarith)
    ((marginal_exactImplies_iff hS τ).mp himp)

/-- **$\frac{n}{2}$-relaxation class statement for marginal CIs**: on a finite variable type `V`,
the class of queries `(S, τ)` where every antecedent in `S` is marginal and `Disjoint τ.1 τ.2.1`
admits a `(Fintype.card V : ℝ) / 2`-relaxation over `polymatroidCone V`. -/
theorem marginal_admitsRelaxation_half_card [Fintype V] [DecidableEq V] :
    AdmitsRelaxation (polymatroidCone V)
      {p : Finset (CITriple V) × CITriple V |
        (∀ σ ∈ p.1, IsMarginalCI σ) ∧ Disjoint p.2.1 p.2.2.1}
      ((Fintype.card V : ℝ) / 2) :=
  fun _ ⟨hS, hdisj⟩ ↦ marginal_approxImpliesWith_half_card hS hdisj

end MarginalRelaxation

/-! ### Geiger–Paz–Pearl semi-graphoid completeness for marginal CIs -/

section SemiGraphoidCompleteness

variable {V : Type*}

private lemma semiGraphoidClosure_of_marginal_subset [DecidableEq V]
    {S : Finset (CITriple V)} {X Y : Finset V} (A B C_X C_Y : Finset V)
    (hσ : (X, Y, ∅) ∈ S) (hAX : A ⊆ X) (hBY : B ⊆ Y) (hCX : C_X ⊆ X) (hCY : C_Y ⊆ Y) :
    SemiGraphoidClosure S (A, B, C_X ∪ C_Y) := by
  have h1 : SemiGraphoidClosure S (X, B, C_Y) := by
    simpa only [Finset.empty_union] using
      SemiGraphoidClosure.weak_union (.mono_right (Finset.union_subset hBY hCY) (.mem hσ))
  have h2 : SemiGraphoidClosure S (B, A, C_Y ∪ C_X) :=
    .weak_union (.mono_right (Finset.union_subset hAX hCX) (.symm h1))
  rw [Finset.union_comm C_Y C_X] at h2
  exact .symm h2

private lemma disjoint_cover_case_semiGraphoidClosure [DecidableEq V]
    {S' : Finset (CITriple V)} (hS' : ∀ σ ∈ S', IsMarginalCI σ)
    (hS'disj : ∀ σ ∈ S', Disjoint σ.1 σ.2.1)
    {a : V} {B C X Y : Finset V}
    (haB : a ∉ B) (haC : a ∉ C) (hBC : Disjoint B C)
    (himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C))
    (hCmin' : ∀ c ∈ C, ¬ ExactImplies (polymatroidCone V) S' ({a}, insert c B, C.erase c))
    (hσ : (X, Y, ∅) ∈ S') (hXY_disj : Disjoint X Y) (hXY_eq : X ∪ Y = {a} ∪ B ∪ C)
    (hYne : Y.Nonempty) (haX : a ∈ X)
    (ih_k : ∀ k' < (B ∪ C).card, ∀ m' : ℕ, ∀ {T : Finset (CITriple V)},
      (∀ ρ ∈ T, IsMarginalCI ρ) → (∀ ρ ∈ T, Disjoint ρ.1 ρ.2.1) →
      ∀ (a' : V) (B' C' : Finset V),
      (B' ∪ C').card = k' → C'.card = m' →
      a' ∉ B' → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
      ExactImplies (polymatroidCone V) T ({a'}, B', C') →
      SemiGraphoidClosure T ({a'}, B', C')) :
    SemiGraphoidClosure S' ({a}, B, C) := by
  obtain ⟨_, _, hB_eq, hC_eq⟩ := cover_partition_props hXY_disj hXY_eq haX
  let B_X : Finset V := B ∩ X
  let C_X : Finset V := C ∩ X
  let B_Y : Finset V := B ∩ Y
  let C_Y : Finset V := C ∩ Y
  by_cases hBY : B_Y.Nonempty
  · by_cases hBX : B_X.Nonempty
    · let S₁ : Finset (CITriple V) := insert (C_Y, X, ∅) (S'.erase (X, Y, ∅))
      have hS₁_marg : ∀ ρ ∈ S₁, IsMarginalCI ρ := fun ρ hρ ↦ by
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · rfl
        · exact hS' ρ (Finset.mem_of_mem_erase hρ')
      have hS₁_disj : ∀ ρ ∈ S₁, Disjoint ρ.1 ρ.2.1 := fun ρ hρ ↦ by
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · exact hXY_disj.symm.mono_left Finset.inter_subset_right
        · exact hS'disj ρ (Finset.mem_of_mem_erase hρ')
      have himp_S₁ := exactImplies_marginal_S1_step hS' haB hBC himp' hXY_disj hXY_eq haX
      have hlt := card_BX_union_C_lt hXY_disj hBC hBY
      have hih := ih_k (B_X ∪ C).card hlt C.card hS₁_marg hS₁_disj a B_X C rfl rfl
        (fun h ↦ haB (Finset.inter_subset_left h)) haC hBX
        (hBC.mono_left Finset.inter_subset_left) himp_S₁
      have hτ₁ : SemiGraphoidClosure S' ({a}, B_X, C) :=
        hih.sound (isFinsetSemiGraphoid_semiGraphoidClosure S') fun ρ hρ ↦ by
          rcases Finset.mem_insert.mp hρ with rfl | hρ'
          · exact .symm (.mono_right Finset.inter_subset_right (.mem hσ))
          · exact .mem (Finset.mem_of_mem_erase hρ')
      have hσ₄ : SemiGraphoidClosure S' ({a}, B_Y, B_X ∪ C) := by
        have hraw := semiGraphoidClosure_of_marginal_subset {a} B_Y (B_X ∪ C_X) C_Y hσ
          (Finset.singleton_subset_iff.mpr haX) Finset.inter_subset_right
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
          Finset.inter_subset_right
        rwa [Finset.union_assoc, hC_eq] at hraw
      rw [← hB_eq]; exact .contraction hτ₁ hσ₄
    · dsimp only [B_X] at hBX
      have hBY_eq : B = B_Y := by
        rw [← hB_eq, Finset.not_nonempty_iff_eq_empty.mp hBX, Finset.empty_union]
      rw [hBY_eq, ← hC_eq]
      exact semiGraphoidClosure_of_marginal_subset {a} B_Y C_X C_Y hσ
        (Finset.singleton_subset_iff.mpr haX) Finset.inter_subset_right
        Finset.inter_subset_right Finset.inter_subset_right
  · exact False.elim (exactImplies_contradiction_empty_BY himp' hCmin' hσ hXY_disj hXY_eq hYne
      haX (Finset.not_nonempty_iff_eq_empty.mp hBY))

private lemma singleton_marginal_semiGraphoidClosure_aux [DecidableEq V] :
    ∀ k : ℕ, ∀ m : ℕ, ∀ {S : Finset (CITriple V)},
      (∀ σ ∈ S, IsMarginalCI σ) → (∀ σ ∈ S, Disjoint σ.1 σ.2.1) →
      ∀ (a : V) (B C : Finset V),
      (B ∪ C).card = k → C.card = m →
      a ∉ B → a ∉ C → B.Nonempty → Disjoint B C →
      ExactImplies (polymatroidCone V) S ({a}, B, C) →
      SemiGraphoidClosure S ({a}, B, C) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih_k =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih_m =>
      intro S hS hSdisj a B C hk hm haB haC hBne hBC himp
      have ih_k' : ∀ k' < (B ∪ C).card, ∀ m' : ℕ, ∀ {T : Finset (CITriple V)},
          (∀ ρ ∈ T, IsMarginalCI ρ) → (∀ ρ ∈ T, Disjoint ρ.1 ρ.2.1) →
          ∀ (a' : V) (B' C' : Finset V),
          (B' ∪ C').card = k' → C'.card = m' →
          a' ∉ B' → a' ∉ C' → B'.Nonempty → Disjoint B' C' →
          ExactImplies (polymatroidCone V) T ({a'}, B', C') →
          SemiGraphoidClosure T ({a'}, B', C') :=
        fun k' hk' ↦ ih_k k' (hk ▸ hk')
      by_cases hCmin : ∃ c ∈ C,
          ExactImplies (polymatroidCone V) S ({a}, insert c B, C.erase c)
      · obtain ⟨c, hcC, himp_c⟩ := hCmin
        have haB' : a ∉ insert c B := fun h ↦ by
          rcases Finset.mem_insert.mp h with rfl | hB
          · exact haC hcC
          · exact haB hB
        have hBC' : Disjoint (insert c B) (C.erase c) :=
          Finset.disjoint_insert_left.mpr
            ⟨Finset.notMem_erase c C, hBC.mono_right (Finset.erase_subset c C)⟩
        have hih := ih_m (C.erase c).card (hm ▸ Finset.card_erase_lt_of_mem hcC) hS hSdisj a
          (insert c B) (C.erase c) ((union_insert_erase_eq hcC).symm ▸ hk) rfl haB'
          (fun h ↦ haC (Finset.erase_subset c C h)) (Finset.insert_nonempty c B) hBC' himp_c
        have hih' : SemiGraphoidClosure S ({a}, B ∪ {c}, C.erase c) := by
          rwa [Finset.union_comm, Finset.singleton_union]
        have hw := SemiGraphoidClosure.weak_union hih'
        rwa [Finset.union_comm (C.erase c) {c}, Finset.singleton_union,
          Finset.insert_erase hcC] at hw
      · push Not at hCmin
        let U : Finset V := {a} ∪ B ∪ C
        let S' : Finset (CITriple V) := projectCIs U S
        have hS'_marg : ∀ σ ∈ S', IsMarginalCI σ := fun σ hσ ↦ by
          obtain ⟨ρ, hρ, rfl⟩ := mem_projectCIs_iff.mp hσ
          exact isMarginalCI_projectCI U (hS ρ hρ)
        have hS'_disj : ∀ σ ∈ S', Disjoint σ.1 σ.2.1 := fun σ hσ ↦ by
          obtain ⟨ρ, hρ, rfl⟩ := mem_projectCIs_iff.mp hσ
          exact (hSdisj ρ hρ).mono Finset.inter_subset_left Finset.inter_subset_left
        have himp' : ExactImplies (polymatroidCone V) S' ({a}, B, C) :=
          (marginal_exactImplies_projectCIs_iff hS ({a}, B, C)).mp himp
        have hCmin' : ∀ c ∈ C,
            ¬ ExactImplies (polymatroidCone V) S' ({a}, insert c B, C.erase c) :=
          fun c hcC hc_imp ↦ hCmin c hcC <|
            (marginal_exactImplies_projectCIs_of_subset hS (by
              rw [ciVars_mk, Finset.union_assoc, union_insert_erase_eq hcC,
                ← Finset.union_assoc])).mpr hc_imp
        have hS'_in_S : ∀ σ ∈ S', SemiGraphoidClosure S σ := fun σ hσ ↦ by
          obtain ⟨⟨X₀, Y₀, Z₀⟩, hρ, rfl⟩ := mem_projectCIs_iff.mp hσ
          have hZ₀ : Z₀ = ∅ := isMarginalCI_iff.mp (hS (X₀, Y₀, Z₀) hρ)
          subst hZ₀; simp only [projectCI_mk, Finset.empty_inter]
          exact .mono_left Finset.inter_subset_left
            (.mono_right Finset.inter_subset_left (.mem hρ))
        suffices hcl' : SemiGraphoidClosure S' ({a}, B, C) from
          hcl'.sound (isFinsetSemiGraphoid_semiGraphoidClosure S) hS'_in_S
        obtain ⟨X, Y, hσS', hXY_disj, hXY_eq, hXne, hYne, haXY⟩ :=
          extract_marginal_cover hS'_marg (ciSetVars_projectCIs_subset U S) hS'_disj haC hBne
            hBC himp'
        by_cases haX : a ∈ X
        · exact disjoint_cover_case_semiGraphoidClosure hS'_marg hS'_disj haB haC hBC himp'
            hCmin' hσS' hXY_disj hXY_eq hYne haX ih_k'
        · have haY : a ∈ Y := haXY.resolve_left haX
          let S'_swap : Finset (CITriple V) := insert (Y, X, ∅) (S'.erase (X, Y, ∅))
          have hS'_swap_marg : ∀ ρ ∈ S'_swap, IsMarginalCI ρ := fun ρ hρ ↦ by
            rcases Finset.mem_insert.mp hρ with rfl | hρ'
            · rfl
            · exact hS'_marg ρ (Finset.mem_of_mem_erase hρ')
          have hS'_swap_disj : ∀ ρ ∈ S'_swap, Disjoint ρ.1 ρ.2.1 := fun ρ hρ ↦ by
            rcases Finset.mem_insert.mp hρ with rfl | hρ'
            · exact hXY_disj.symm
            · exact hS'_disj ρ (Finset.mem_of_mem_erase hρ')
          have hres := disjoint_cover_case_semiGraphoidClosure hS'_swap_marg hS'_swap_disj haB haC
            hBC ((exactImplies_swap_insert_iff hσS' _).mpr himp')
            (fun c hc h_imp ↦ hCmin' c hc ((exactImplies_swap_insert_iff hσS' _).mp h_imp))
            (Finset.mem_insert_self _ _) hXY_disj.symm (Finset.union_comm Y X ▸ hXY_eq)
            hXne haY ih_k'
          exact hres.sound (isFinsetSemiGraphoid_semiGraphoidClosure S') fun ρ hρ ↦ by
            rcases Finset.mem_insert.mp hρ with rfl | hρ'
            · exact .symm (.mem hσS')
            · exact .mem (Finset.mem_of_mem_erase hρ')

/-- **Geiger–Paz–Pearl semi-graphoid completeness for marginal CIs**: if every triple in `S` is a
disjoint marginal CI and `A, B, C : Finset V` are pairwise disjoint, then
`ExactImplies (polymatroidCone V) S (A, B, C)` holds if and only if
`SemiGraphoidClosure S (A, B, C)`. -/
theorem exactImplies_polymatroid_iff_semiGraphoidClosure_of_marginal [DecidableEq V]
    {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ)
    (hSdisj : ∀ σ ∈ S, Disjoint σ.1 σ.2.1) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ExactImplies (polymatroidCone V) S (A, B, C) ↔
      SemiGraphoidClosure S (A, B, C) := by
  refine ⟨fun himp ↦ ?_, fun hcl h hh hS0 ↦ ?_⟩
  · induction A using Finset.induction_on generalizing C with
    | empty => exact .trivial_left B C
    | @insert a A' haA' ih =>
      have haB : a ∉ B := Finset.disjoint_left.mp hAB (Finset.mem_insert_self a A')
      have haC : a ∉ C := Finset.disjoint_left.mp hAC (Finset.mem_insert_self a A')
      have hA'B : Disjoint A' B := hAB.mono_left (Finset.subset_insert a A')
      have hA'C : Disjoint A' (insert a C) := Finset.disjoint_insert_right.mpr
        ⟨haA', hAC.mono_left (Finset.subset_insert a A')⟩
      have hBC' : Disjoint B (insert a C) := Finset.disjoint_insert_right.mpr ⟨haB, hBC⟩
      have hsplit := exactImplies_split_add himp fun h _ ↦ ciEval_insert_left h a A' B C
      by_cases hBe : B = ∅
      · subst hBe; exact semiGraphoidClosure_empty_right S (insert a A') C
      · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBe
        have h1 : SemiGraphoidClosure S (B, {a}, C) :=
          .symm (singleton_marginal_semiGraphoidClosure_aux (B ∪ C).card C.card hS hSdisj
            a B C rfl rfl haB haC hBne hBC hsplit.1)
        have h2 : SemiGraphoidClosure S (B, A', {a} ∪ C) := by
          rw [Finset.singleton_union]; exact .symm (ih hA'B hA'C hBC' hsplit.2)
        rw [← Finset.singleton_union]
        exact .symm (.contraction h1 h2)
  · rw [ciEval_mk]
    exact InformationTheory.IsPolymatroidRank.condMutualInfo_eq_zero_of_semiGraphoidClosure
      hh (fun t ht ↦ (ciSetEval_eq_zero_iff hh S).mp hS0 t ht) hcl

/-- **Three-way equivalence for marginal CIs on pairwise disjoint consequents**: when every triple
in `S` is a disjoint marginal CI and `A, B, C : Finset V` are pairwise disjoint, the following are
equivalent:
1. `SemiGraphoidClosure S (A, B, C)`
2. `ExactImplies (polymatroidCone V) S (A, B, C)`
3. `ApproxImpliesWith (polymatroidCone V) ((min A.card B.card : ℕ) : ℝ) S (A, B, C)`. -/
theorem marginal_tfae_of_pairwiseDisjoint [DecidableEq V] {S : Finset (CITriple V)}
    (hS : ∀ σ ∈ S, IsMarginalCI σ) (hSdisj : ∀ σ ∈ S, Disjoint σ.1 σ.2.1)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    List.TFAE
      [ SemiGraphoidClosure S (A, B, C),
        ExactImplies (polymatroidCone V) S (A, B, C),
        ApproxImpliesWith (polymatroidCone V) ((min A.card B.card : ℕ) : ℝ) S (A, B, C) ] := by
  tfae_have 1 ↔ 2 :=
    (exactImplies_polymatroid_iff_semiGraphoidClosure_of_marginal hS hSdisj hAB hAC hBC).symm
  tfae_have 2 ↔ 3 := marginal_exactImplies_iff hS (A, B, C)
  tfae_finish

end SemiGraphoidCompleteness

/-! ### Non-vacuity and sharpness witness -/

section Witnesses

/-- **Non-vacuity witness for marginal CIs**: on `Fin 4`, there exist a set `S` of two disjoint
marginal CIs and a non-marginal pairwise-disjoint consequent `τ` (`τ.2.2 ≠ ∅`) such that
`ExactImplies (polymatroidCone (Fin 4)) S τ` and `ApproxImpliesWith (polymatroidCone (Fin 4)) 1 S τ`
hold, together with a polymatroid `h₁ ∈ polymatroidCone (Fin 4)` where `0 < ciEval h₁ τ` and a
nonzero polymatroid `h₂ ∈ polymatroidCone (Fin 4)` where `ciSetEval h₂ S = 0`. -/
theorem exists_marginal_implication_witness :
    ∃ (S : Finset (CITriple (Fin 4))) (τ : CITriple (Fin 4)),
      (∀ σ ∈ S, IsMarginalCI σ ∧ Disjoint σ.1 σ.2.1) ∧
      τ.2.2 ≠ ∅ ∧
      Disjoint τ.1 τ.2.1 ∧ Disjoint τ.1 τ.2.2 ∧ Disjoint τ.2.1 τ.2.2 ∧
      ExactImplies (polymatroidCone (Fin 4)) S τ ∧
      ApproxImpliesWith (polymatroidCone (Fin 4)) 1 S τ ∧
      (∃ h₁ ∈ polymatroidCone (Fin 4), 0 < ciEval h₁ τ) ∧
      (∃ h₂ ∈ polymatroidCone (Fin 4), h₂ ≠ 0 ∧ ciSetEval h₂ S = 0) := by
  let σ₁ : CITriple (Fin 4) := ({0, 1}, {2}, ∅)
  let σ₂ : CITriple (Fin 4) := ({0, 1, 2}, {3}, ∅)
  let S : Finset (CITriple (Fin 4)) := {σ₁, σ₂}
  let τ : CITriple (Fin 4) := ({0}, {2, 3}, {1})
  have hS_marg : ∀ σ ∈ S, IsMarginalCI σ := fun σ hσ ↦ by
    rcases Finset.mem_insert.mp hσ with rfl | hσ'
    · rfl
    · rw [Finset.mem_singleton.mp hσ']; rfl
  have hS_disj : ∀ σ ∈ S, Disjoint σ.1 σ.2.1 := fun σ hσ ↦ by
    rcases Finset.mem_insert.mp hσ with rfl | hσ'
    · decide
    · rw [Finset.mem_singleton.mp hσ']; decide
  have hcl : SemiGraphoidClosure S τ := by
    have h1 : SemiGraphoidClosure S ({0}, {2}, {1}) := by
      have hw : SemiGraphoidClosure S ({2}, {0} ∪ {1}, ∅) := .symm (.mem (by simp [S, σ₁]))
      simpa only [Finset.empty_union] using (SemiGraphoidClosure.weak_union hw).symm
    have h2 : SemiGraphoidClosure S ({0}, {3}, {2} ∪ {1}) := by
      have hw : SemiGraphoidClosure S ({3}, {0} ∪ ({2} ∪ {1}), ∅) := by
        rw [show ({0} : Finset (Fin 4)) ∪ ({2} ∪ {1}) = {0, 1, 2} by decide]
        exact .symm (.mem (by simp [S, σ₂]))
      simpa only [Finset.empty_union] using (SemiGraphoidClosure.weak_union hw).symm
    exact .contraction h1 h2
  have hex : ExactImplies (polymatroidCone (Fin 4)) S τ :=
    (exactImplies_polymatroid_iff_semiGraphoidClosure_of_marginal hS_marg hS_disj
      (by decide) (by decide) (by decide)).mpr hcl
  have hapx : ApproxImpliesWith (polymatroidCone (Fin 4)) 1 S τ := by
    have hmin := (marginal_exactImplies_iff hS_marg τ).mp hex
    have hcard : ((min τ.1.card τ.2.1.card : ℕ) : ℝ) = 1 := by dsimp only [τ]; norm_num
    rwa [hcard] at hmin
  let h₁ : Finset (Fin 4) → ℝ := fun T ↦ if (0 : Fin 4) ∈ T ∨ (2 : Fin 4) ∈ T then 1 else 0
  have hh₁ : h₁ ∈ polymatroidCone (Fin 4) := by
    rw [mem_polymatroidCone_iff]
    refine ⟨by simp [h₁], fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
    · dsimp only [h₁]
      split_ifs with hA hB hB
      · linarith
      · exact hA.elim (fun h0 ↦ absurd (Or.inl (hAB h0)) hB)
          (fun h2 ↦ absurd (Or.inr (hAB h2)) hB)
      · linarith
      · linarith
    · dsimp only [h₁]
      by_cases h0A : (0 : Fin 4) ∈ A <;> by_cases h2A : (2 : Fin 4) ∈ A <;>
        by_cases h0B : (0 : Fin 4) ∈ B <;> by_cases h2B : (2 : Fin 4) ∈ B <;>
        simp [h0A, h2A, h0B, h2B]
  have hh₁_pos : 0 < ciEval h₁ τ := by
    dsimp only [τ, h₁]; rw [ciEval_apply]
    have e1 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) ∪ {1} ∨
        (2 : Fin 4) ∈ ({0} : Finset (Fin 4)) ∪ {1} := by decide
    have e2 : (0 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) ∪ {1} ∨
        (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) ∪ {1} := by decide
    have e3 : (0 : Fin 4) ∈ ({0} : Finset (Fin 4)) ∪ {2, 3} ∪ {1} ∨
        (2 : Fin 4) ∈ ({0} : Finset (Fin 4)) ∪ {2, 3} ∪ {1} := by decide
    have e4 : ¬ ((0 : Fin 4) ∈ ({1} : Finset (Fin 4)) ∨
        (2 : Fin 4) ∈ ({1} : Finset (Fin 4))) := by decide
    simp only [e1, e2, e3, e4, ↓reduceIte]; norm_num
  let h₂ : Finset (Fin 4) → ℝ := indicatorPolymatroid (0 : Fin 4)
  have hh₂ : h₂ ∈ polymatroidCone (Fin 4) := indicatorPolymatroid_mem_polymatroidCone 0
  have hh₂_ne : h₂ ≠ 0 := fun heq ↦ by
    have hval : h₂ {0} = 0 := congrFun heq {0}
    simp [h₂, indicatorPolymatroid] at hval
  have hh₂_S0 : ciSetEval h₂ S = 0 := by
    rw [ciSetEval_eq_zero_iff hh₂ S]
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ'
    · dsimp only [h₂, σ₁]; rw [ciEval_indicatorPolymatroid]
      have hc1 : ¬ ((0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
          0 ∈ ({2} : Finset (Fin 4)) ∧ 0 ∉ (∅ : Finset (Fin 4))) := by decide
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hc1
    · rw [Finset.mem_singleton.mp hσ']
      dsimp only [h₂, σ₂]; rw [ciEval_indicatorPolymatroid]
      have hc2 : ¬ ((0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) ∧
          0 ∈ ({3} : Finset (Fin 4)) ∧ 0 ∉ (∅ : Finset (Fin 4))) := by decide
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hc2
  exact ⟨S, τ, fun σ hσ ↦ ⟨hS_marg σ hσ, hS_disj σ hσ⟩, by decide, by decide, by decide,
    by decide, hex, hapx, ⟨h₁, hh₁, hh₁_pos⟩, ⟨h₂, hh₂, hh₂_ne, hh₂_S0⟩⟩

end Witnesses

end Papers.arxiv_2310_13942

end
