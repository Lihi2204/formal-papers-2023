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

public import PaperLib.InformationTheory.Entropy.IMeasure
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Probability.GraphicalModel.RecursiveBasis

/-!
# Core Conditional Independence and Polymatroid Definitions (`arXiv:2310.13942v1`)

Foundational definitions and calculus for exact and $\lambda$-approximate implication of
conditional independence (CI) statements over polymatroid cones $\Gamma_n$, positive polymatroid
cones $\Delta_n$, Yeung's $I$-measure atom sets $\mathrm{m}(\sigma)$ and $\mathrm{m}(\Sigma)$,
syntactic CI classes (saturated, conditional, marginal, and elemental CIs), variable-subset
projections $\Sigma(U)$, and discrete subset joint Shannon entropies (in nats and bits), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_13942.CITriple`, `Papers.arxiv_2310_13942.ciVars`,
  `Papers.arxiv_2310_13942.ciSetVars`, `Papers.arxiv_2310_13942.ciEval`,
  `Papers.arxiv_2310_13942.ciSetEval`, `Papers.arxiv_2310_13942.polymatroidCone`,
  `Papers.arxiv_2310_13942.positivePolymatroidCone`,
  `Papers.arxiv_2310_13942.positivePolymatroidCone_subset_polymatroidCone`.
- `Papers.arxiv_2310_13942.ciEval_nonneg`, `Papers.arxiv_2310_13942.ciSetEval_nonneg`,
  `Papers.arxiv_2310_13942.ciEval_comm`, `Papers.arxiv_2310_13942.ciEval_sdiff`,
  `Papers.arxiv_2310_13942.ciEval_union_left`, `Papers.arxiv_2310_13942.ciEval_union_right`,
  `Papers.arxiv_2310_13942.ciEval_insert_left`, `Papers.arxiv_2310_13942.ciEval_insert_right`,
  `Papers.arxiv_2310_13942.ciEval_self_eq`, `Papers.arxiv_2310_13942.ciEval_of_subset_left`,
  `Papers.arxiv_2310_13942.ciEval_of_subset_right`,
  `Papers.arxiv_2310_13942.ciEval_le_of_subset`.
- `Papers.arxiv_2310_13942.ExactImplies`, `Papers.arxiv_2310_13942.ApproxImpliesWith`,
  `Papers.arxiv_2310_13942.ApproxImplies`, `Papers.arxiv_2310_13942.AdmitsRelaxation`,
  `Papers.arxiv_2310_13942.exactImplies_mono`,
  `Papers.arxiv_2310_13942.approxImpliesWith_mono`,
  `Papers.arxiv_2310_13942.approxImplies_mono`,
  `Papers.arxiv_2310_13942.approxImpliesWith_imp_exactImplies`,
  `Papers.arxiv_2310_13942.approxImplies_imp_exactImplies`.
- `Papers.arxiv_2310_13942.IsSaturatedCI`, `Papers.arxiv_2310_13942.IsConditionalCI`,
  `Papers.arxiv_2310_13942.IsSaturatedOrConditional`, `Papers.arxiv_2310_13942.IsMarginalCI`,
  `Papers.arxiv_2310_13942.IsElementalCI`, `Papers.arxiv_2310_13942.projectCI`,
  `Papers.arxiv_2310_13942.projectCIs`, `Papers.arxiv_2310_13942.ciSetEval_projectCIs_le`.
- `Papers.arxiv_2310_13942.ciIMeasureSet`, `Papers.arxiv_2310_13942.ciSetIMeasureSet`,
  `Papers.arxiv_2310_13942.ciEval_eq_sum_iMeasureAtom`,
  `Papers.arxiv_2310_13942.ciSetEval_eq_sum_ciIMeasureSet`,
  `Papers.arxiv_2310_13942.sum_iMeasureAtom_ciSetIMeasureSet_le_ciSetEval`.
- `Papers.arxiv_2310_13942.pmfSubsetEntropyReal`,
  `Papers.arxiv_2310_13942.pmfSubsetEntropyBase`,
  `Papers.arxiv_2310_13942.pmfSubsetEntropyReal_mem_polymatroidCone`,
  `Papers.arxiv_2310_13942.pmfSubsetEntropyBase_mem_polymatroidCone`,
  `Papers.arxiv_2310_13942.pmfCondMutualInfoReal`,
  `Papers.arxiv_2310_13942.pmfCondMutualInfoBase`.
- `Papers.arxiv_2310_13942.exists_polymatroidCone_witness`,
  `Papers.arxiv_2310_13942.exists_positivePolymatroidCone_witness`,
  `Papers.arxiv_2310_13942.exists_exactImplies_and_approxImplies`.

## Source correspondence

From Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*
(`arXiv:2310.13942v1`):
- `Preliminaries.tex`: `CITriple`, `ciVars`, `ciSetVars`, `ciEval`, `ciSetEval`,
  `polymatroidCone`, `IsSaturatedCI`, `IsConditionalCI`, `IsSaturatedOrConditional`,
  `IsMarginalCI`, `IsElementalCI`, `pmfSubsetEntropyReal`, `pmfSubsetEntropyBase`,
  `pmfSubsetEntropyReal_mem_polymatroidCone`, `pmfSubsetEntropyBase_mem_polymatroidCone`,
  `pmfCondMutualInfoReal`, `pmfCondMutualInfoBase`, `ciEval_nonneg`, `ciSetEval_nonneg`,
  `ciEval_comm`, `ciEval_sdiff`, `ciEval_union_left`, `ciEval_union_right`,
  `ciEval_insert_left`, `ciEval_insert_right`, `ciEval_self_eq`, `ciEval_of_subset_left`,
  `ciEval_of_subset_right`, `ciEval_le_of_subset`.
- `Preliminaries.tex`:
  `ExactImplies`, `ApproxImpliesWith`, `ApproxImplies`, `AdmitsRelaxation`,
  `exactImplies_mono`, `approxImpliesWith_mono`, `approxImplies_mono`,
  `approxImpliesWith_imp_exactImplies`, `approxImplies_imp_exactImplies`,
  `semigraphoid_contraction_approxImpliesWith`, `exists_exactImplies_and_approxImplies`.
- `IMeasureBackround.tex`: `positivePolymatroidCone`,
  `positivePolymatroidCone_subset_polymatroidCone`, `ciIMeasureSet`, `ciSetIMeasureSet`,
  `ciEval_eq_sum_iMeasureAtom`, `ciSetEval_eq_sum_ciIMeasureSet`,
  `ciSetEval_eq_sum_ciSetIMeasureSet_weighted`, `sum_iMeasureAtom_ciSetIMeasureSet_le_ciSetEval`,
  `ciSetEval_eq_zero_iff_forall_mem_ciSetIMeasureSet`.
- `FormalStatementOfResults.tex`: `IsSaturatedOrConditional`,
  `IsMarginalCI`, `AdmitsRelaxation`.
- `ApproximateImplicationMarginalCIs.tex`: `projectCI`, `projectCIs`, `ciVars_projectCI`,
  `ciSetVars_projectCIs_subset`, `isMarginalCI_projectCI`, `ciEval_projectCI_le`,
  `ciSetEval_projectCIs_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2310_13942

/-! ### Conditional independence triples, evaluation, and polymatroid cones -/

section CoreDefs

variable {V : Type*}

/-- A conditional independence (CI) triple $\sigma = (X; Y \mid Z)$ over a variable type `V`,
represented as `(X, Y, Z) : Finset V × Finset V × Finset V`. -/
abbrev CITriple (V : Type*) := Finset V × Finset V × Finset V

/-- The finite set of variables $\mathrm{vars}(\sigma) = X \cup Y \cup Z$ mentioned in a CI
triple $\sigma = (X; Y \mid Z)$. -/
def ciVars [DecidableEq V] (σ : CITriple V) : Finset V :=
  σ.1 ∪ σ.2.1 ∪ σ.2.2

/-- Definitional unfolding of `ciVars`. -/
lemma ciVars_def [DecidableEq V] (σ : CITriple V) :
    ciVars σ = σ.1 ∪ σ.2.1 ∪ σ.2.2 := rfl

/-- Component evaluation of `ciVars` on an explicit triple `(X, Y, Z)`. -/
@[simp, grind =]
lemma ciVars_mk [DecidableEq V] (X Y Z : Finset V) :
    ciVars (X, Y, Z) = X ∪ Y ∪ Z := rfl

/-- Membership characterization for `ciVars σ`. -/
lemma mem_ciVars_iff [DecidableEq V] {σ : CITriple V} {x : V} :
    x ∈ ciVars σ ↔ x ∈ σ.1 ∨ x ∈ σ.2.1 ∨ x ∈ σ.2.2 := by
  simp only [ciVars_def, Finset.mem_union]
  tauto

/-- The first component of `σ` is contained in `ciVars σ`. -/
lemma subset_ciVars_left [DecidableEq V] (σ : CITriple V) : σ.1 ⊆ ciVars σ :=
  Finset.subset_union_left.trans Finset.subset_union_left

/-- The second component of `σ` is contained in `ciVars σ`. -/
lemma subset_ciVars_right [DecidableEq V] (σ : CITriple V) : σ.2.1 ⊆ ciVars σ :=
  Finset.subset_union_right.trans Finset.subset_union_left

/-- The conditioning component of `σ` is contained in `ciVars σ`. -/
lemma subset_ciVars_cond [DecidableEq V] (σ : CITriple V) : σ.2.2 ⊆ ciVars σ :=
  Finset.subset_union_right

/-- The set of variables $\mathrm{vars}(\Sigma) = \bigcup_{\sigma \in \Sigma} \mathrm{vars}(\sigma)$
mentioned in a finite set `S` of CI triples. -/
def ciSetVars [DecidableEq V] (S : Finset (CITriple V)) : Finset V :=
  S.biUnion ciVars

/-- Definitional unfolding of `ciSetVars`. -/
lemma ciSetVars_def [DecidableEq V] (S : Finset (CITriple V)) :
    ciSetVars S = S.biUnion ciVars := rfl

/-- Membership characterization for `ciSetVars S`. -/
@[simp, grind =]
lemma mem_ciSetVars_iff [DecidableEq V] {S : Finset (CITriple V)} {x : V} :
    x ∈ ciSetVars S ↔ ∃ σ ∈ S, x ∈ ciVars σ :=
  Finset.mem_biUnion

/-- The empty CI set mentions no variables. -/
@[simp, grind =]
lemma ciSetVars_empty [DecidableEq V] :
    ciSetVars (∅ : Finset (CITriple V)) = ∅ :=
  Finset.biUnion_empty

/-- A singleton CI set mentions the same variables as its unique triple. -/
@[simp, grind =]
lemma ciSetVars_singleton [DecidableEq V] (σ : CITriple V) :
    ciSetVars {σ} = ciVars σ :=
  Finset.singleton_biUnion

/-- Every triple `σ ∈ S` has `ciVars σ ⊆ ciSetVars S`. -/
lemma ciVars_subset_ciSetVars [DecidableEq V] {S : Finset (CITriple V)} {σ : CITriple V}
    (hσ : σ ∈ S) : ciVars σ ⊆ ciSetVars S :=
  Finset.subset_biUnion_of_mem ciVars hσ

/-- Evaluation $h(\sigma) = I_h(X; Y \mid Z)$ of a set function `h : Finset V → ℝ` at a CI
triple $\sigma = (X; Y \mid Z)$. -/
def ciEval [DecidableEq V] (h : Finset V → ℝ) (σ : CITriple V) : ℝ :=
  InformationTheory.condMutualInfo h σ.1 σ.2.1 σ.2.2

/-- Definitional unfolding of `ciEval` in terms of `InformationTheory.condMutualInfo`. -/
lemma ciEval_def [DecidableEq V] (h : Finset V → ℝ) (σ : CITriple V) :
    ciEval h σ = InformationTheory.condMutualInfo h σ.1 σ.2.1 σ.2.2 := rfl

/-- Expanded evaluation formula for `ciEval h σ`. -/
@[simp, grind =]
lemma ciEval_apply [DecidableEq V] (h : Finset V → ℝ) (σ : CITriple V) :
    ciEval h σ = h (σ.1 ∪ σ.2.2) + h (σ.2.1 ∪ σ.2.2) - h (σ.1 ∪ σ.2.1 ∪ σ.2.2) - h σ.2.2 := rfl

/-- Component evaluation of `ciEval` on an explicit triple `(A, B, C)`. -/
lemma ciEval_mk [DecidableEq V] (h : Finset V → ℝ) (A B C : Finset V) :
    ciEval h (A, B, C) = InformationTheory.condMutualInfo h A B C := rfl

/-- Sum evaluation $h(\Sigma) = \sum_{\sigma \in \Sigma} h(\sigma)$ of a set function
`h : Finset V → ℝ` on a finite set `S` of CI triples. -/
def ciSetEval [DecidableEq V] (h : Finset V → ℝ) (S : Finset (CITriple V)) : ℝ :=
  ∑ σ ∈ S, ciEval h σ

/-- Definitional unfolding of `ciSetEval`. -/
lemma ciSetEval_def [DecidableEq V] (h : Finset V → ℝ) (S : Finset (CITriple V)) :
    ciSetEval h S = ∑ σ ∈ S, ciEval h σ := rfl

/-- Evaluation of `ciSetEval` on the empty CI set vanishes. -/
@[simp, grind =]
lemma ciSetEval_empty [DecidableEq V] (h : Finset V → ℝ) :
    ciSetEval h ∅ = 0 := by
  simp [ciSetEval_def]

/-- Evaluation of `ciSetEval` on a singleton `{σ}` equals `ciEval h σ`. -/
@[simp, grind =]
lemma ciSetEval_singleton [DecidableEq V] (h : Finset V → ℝ) (σ : CITriple V) :
    ciSetEval h {σ} = ciEval h σ := by
  simp [ciSetEval_def]

/-- Insertion formula for `ciSetEval`. -/
lemma ciSetEval_insert [DecidableEq V] (h : Finset V → ℝ) {σ : CITriple V}
    {S : Finset (CITriple V)} (hσ : σ ∉ S) :
    ciSetEval h (insert σ S) = ciEval h σ + ciSetEval h S := by
  rw [ciSetEval_def, Finset.sum_insert hσ, ← ciSetEval_def]

/-- Disjoint union additivity for `ciSetEval`. -/
lemma ciSetEval_union [DecidableEq V] (h : Finset V → ℝ) {S₁ S₂ : Finset (CITriple V)}
    (hdisj : Disjoint S₁ S₂) :
    ciSetEval h (S₁ ∪ S₂) = ciSetEval h S₁ + ciSetEval h S₂ := by
  rw [ciSetEval_def, Finset.sum_union hdisj, ← ciSetEval_def, ← ciSetEval_def]

/-- Pairwise-disjoint `biUnion` additivity for `ciSetEval`. -/
lemma ciSetEval_biUnion [DecidableEq V] {α : Type*} (h : Finset V → ℝ) (s : Finset α)
    (f : α → Finset (CITriple V)) (hdisj : (s : Set α).PairwiseDisjoint f) :
    ciSetEval h (s.biUnion f) = ∑ a ∈ s, ciSetEval h (f a) := by
  rw [ciSetEval_def, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- The polymatroid cone $\Gamma_n$ of all polymatroid rank functions on `Finset V`. -/
def polymatroidCone (V : Type*) [DecidableEq V] : Set (Finset V → ℝ) :=
  {h | InformationTheory.IsPolymatroidRank h}

/-- Definitional unfolding of `polymatroidCone`. -/
lemma polymatroidCone_def (V : Type*) [DecidableEq V] :
    polymatroidCone V = {h | InformationTheory.IsPolymatroidRank h} := rfl

/-- Membership characterization for `polymatroidCone V`. -/
@[simp, grind =]
lemma mem_polymatroidCone_iff [DecidableEq V] {h : Finset V → ℝ} :
    h ∈ polymatroidCone V ↔ InformationTheory.IsPolymatroidRank h := Iff.rfl

/-- The zero set function lies in `polymatroidCone V`. -/
theorem zero_mem_polymatroidCone (V : Type*) [DecidableEq V] :
    (fun _ : Finset V ↦ (0 : ℝ)) ∈ polymatroidCone V :=
  InformationTheory.IsPolymatroidRank.zero

/-- The positive polymatroid cone $\Delta_n$ of all set functions on `Finset V` whose nonempty
$I$-measure atoms are nonnegative. -/
def positivePolymatroidCone (V : Type*) [Fintype V] [DecidableEq V] : Set (Finset V → ℝ) :=
  {h | InformationTheory.IsPositivePolymatroid h}

/-- Definitional unfolding of `positivePolymatroidCone`. -/
lemma positivePolymatroidCone_def (V : Type*) [Fintype V] [DecidableEq V] :
    positivePolymatroidCone V = {h | InformationTheory.IsPositivePolymatroid h} := rfl

/-- Membership characterization for `positivePolymatroidCone V`. -/
@[simp, grind =]
lemma mem_positivePolymatroidCone_iff [Fintype V] [DecidableEq V] {h : Finset V → ℝ} :
    h ∈ positivePolymatroidCone V ↔ InformationTheory.IsPositivePolymatroid h := Iff.rfl

/-- Every positive polymatroid is a polymatroid ($\Delta_n \subseteq \Gamma_n$). -/
theorem positivePolymatroidCone_subset_polymatroidCone (V : Type*) [Fintype V] [DecidableEq V] :
    positivePolymatroidCone V ⊆ polymatroidCone V :=
  fun _ hh ↦ hh.isPolymatroidRank

end CoreDefs

/-! ### Polymatroid conditional mutual information identities and inequalities -/

section CIEvalCalculus

variable {V : Type*} [DecidableEq V]

/-- Nonnegativity of `ciEval h σ` for any polymatroid `h ∈ polymatroidCone V`. -/
theorem ciEval_nonneg {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V) (σ : CITriple V) :
    0 ≤ ciEval h σ :=
  InformationTheory.condMutualInfo_nonneg hh σ.1 σ.2.1 σ.2.2

/-- Nonnegativity of `ciSetEval h S` for any polymatroid `h ∈ polymatroidCone V`. -/
theorem ciSetEval_nonneg {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (S : Finset (CITriple V)) :
    0 ≤ ciSetEval h S :=
  Finset.sum_nonneg fun σ _ ↦ ciEval_nonneg hh σ

/-- For any polymatroid `h ∈ polymatroidCone V` and `σ ∈ S`, `ciEval h σ ≤ ciSetEval h S`. -/
theorem ciEval_le_ciSetEval_of_mem {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    {σ : CITriple V} {S : Finset (CITriple V)} (hσ : σ ∈ S) :
    ciEval h σ ≤ ciSetEval h S :=
  Finset.single_le_sum (fun τ _ ↦ ciEval_nonneg hh τ) hσ

/-- Monotonicity of `ciSetEval h` in the CI set `S` for any `h ∈ polymatroidCone V`. -/
theorem ciSetEval_le_ciSetEval_of_subset {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    {S₁ S₂ : Finset (CITriple V)} (hsub : S₁ ⊆ S₂) :
    ciSetEval h S₁ ≤ ciSetEval h S₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ ↦ ciEval_nonneg hh τ

/-- For `h ∈ polymatroidCone V`, `ciSetEval h S = 0` iff `ciEval h σ = 0` for all `σ ∈ S`. -/
theorem ciSetEval_eq_zero_iff {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (S : Finset (CITriple V)) :
    ciSetEval h S = 0 ↔ ∀ σ ∈ S, ciEval h σ = 0 :=
  Finset.sum_eq_zero_iff_of_nonneg fun σ _ ↦ ciEval_nonneg hh σ

/-- Symmetry of `ciEval` in its first two arguments: `ciEval h (A, B, C) = ciEval h (B, A, C)`. -/
theorem ciEval_comm (h : Finset V → ℝ) (A B C : Finset V) :
    ciEval h (A, B, C) = ciEval h (B, A, C) :=
  InformationTheory.condMutualInfo_comm h A B C

/-- Symmetry of `ciEval` on an arbitrary triple `σ`. -/
theorem ciEval_swap (h : Finset V → ℝ) (σ : CITriple V) :
    ciEval h (σ.2.1, σ.1, σ.2.2) = ciEval h σ :=
  InformationTheory.condMutualInfo_comm h σ.2.1 σ.1 σ.2.2

/-- `ciEval` vanishes when the first argument is empty. -/
@[simp 1100, grind =]
theorem ciEval_empty_left (h : Finset V → ℝ) (B C : Finset V) :
    ciEval h (∅, B, C) = 0 :=
  InformationTheory.condMutualInfo_empty_left h B C

/-- `ciEval` vanishes when the second argument is empty. -/
@[simp 1100, grind =]
theorem ciEval_empty_right (h : Finset V → ℝ) (A C : Finset V) :
    ciEval h (A, ∅, C) = 0 :=
  InformationTheory.condMutualInfo_empty_right h A C

/-- For `h ∈ polymatroidCone V`, `ciEval h (A, B, C) = 0` whenever `A ⊆ C`. -/
theorem ciEval_of_subset_left {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    {A B C : Finset V} (hAC : A ⊆ C) :
    ciEval h (A, B, C) = 0 :=
  InformationTheory.condMutualInfo_of_subset_left hh hAC

/-- For `h ∈ polymatroidCone V`, `ciEval h (A, B, C) = 0` whenever `B ⊆ C`. -/
theorem ciEval_of_subset_right {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    {A B C : Finset V} (hBC : B ⊆ C) :
    ciEval h (A, B, C) = 0 :=
  InformationTheory.condMutualInfo_of_subset_right hh hBC

/-- Removing elements of `C` from the first argument preserves `ciEval`. -/
theorem ciEval_sdiff_left (h : Finset V → ℝ) (A B C : Finset V) :
    ciEval h (A \ C, B, C) = ciEval h (A, B, C) :=
  InformationTheory.condMutualInfo_sdiff_left h A B C

/-- Removing elements of `C` from the second argument preserves `ciEval`. -/
theorem ciEval_sdiff_right (h : Finset V → ℝ) (A B C : Finset V) :
    ciEval h (A, B \ C, C) = ciEval h (A, B, C) :=
  InformationTheory.condMutualInfo_sdiff_right h A B C

/-- Removing elements of `C` from both the first and second arguments preserves `ciEval`. -/
theorem ciEval_sdiff (h : Finset V → ℝ) (A B C : Finset V) :
    ciEval h (A \ C, B \ C, C) = ciEval h (A, B, C) := by
  rw [ciEval_sdiff_left, ciEval_sdiff_right]

/-- Self-evaluation `ciEval h (B, B, C)` equals the conditional increment `h (B ∪ C) - h C`. -/
theorem ciEval_self_eq (h : Finset V → ℝ) (B C : Finset V) :
    ciEval h (B, B, C) = h (B ∪ C) - h C :=
  InformationTheory.condMutualInfo_self_eq h B C

/-- Unconditional left chain rule for `ciEval`. -/
theorem ciEval_union_left (h : Finset V → ℝ) (A₁ A₂ B C : Finset V) :
    ciEval h (A₁ ∪ A₂, B, C) = ciEval h (A₁, B, C) + ciEval h (A₂, B, A₁ ∪ C) :=
  InformationTheory.condMutualInfo_union_left h A₁ A₂ B C

/-- Unconditional right chain rule for `ciEval`. -/
theorem ciEval_union_right (h : Finset V → ℝ) (A B₁ B₂ C : Finset V) :
    ciEval h (A, B₁ ∪ B₂, C) = ciEval h (A, B₁, C) + ciEval h (A, B₂, B₁ ∪ C) :=
  InformationTheory.condMutualInfo_union_right h A B₁ B₂ C

/-- Single-element left chain rule for `ciEval`. -/
theorem ciEval_insert_left (h : Finset V → ℝ) (a : V) (A B C : Finset V) :
    ciEval h (insert a A, B, C) = ciEval h ({a}, B, C) + ciEval h (A, B, insert a C) :=
  InformationTheory.condMutualInfo_insert_left h a A B C

/-- Single-element right chain rule for `ciEval`. -/
theorem ciEval_insert_right (h : Finset V → ℝ) (A : Finset V) (b : V) (B C : Finset V) :
    ciEval h (A, insert b B, C) = ciEval h (A, {b}, C) + ciEval h (A, B, insert b C) :=
  InformationTheory.condMutualInfo_insert_right h A b B C

/-- Monotonicity of `ciEval` under nested conditioning for any `h ∈ polymatroidCone V`:
if `A ⊆ X`, `B ⊆ Y`, and `Z ⊆ C ⊆ X ∪ Y ∪ Z`, then `ciEval h (A, B, C) ≤ ciEval h (X, Y, Z)`. -/
theorem ciEval_le_of_subset {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    {A B C X Y Z : Finset V} (hAX : A ⊆ X) (hBY : B ⊆ Y) (hZC : Z ⊆ C)
    (hCXYZ : C ⊆ X ∪ Y ∪ Z) :
    ciEval h (A, B, C) ≤ ciEval h (X, Y, Z) :=
  InformationTheory.condMutualInfo_le_of_subset hh hAX hBY hZC hCXYZ

end CIEvalCalculus

/-! ### Exact implication, approximate implication, and relaxation -/

section ImplicationDefs

variable {V : Type*} [DecidableEq V]

/-- Exact implication $K \models_{\mathrm{EI}} S \implies \tau$: for every `h ∈ K`,
`ciSetEval h S = 0 → ciEval h τ = 0`. -/
def ExactImplies (K : Set (Finset V → ℝ)) (S : Finset (CITriple V)) (τ : CITriple V) : Prop :=
  ∀ h ∈ K, ciSetEval h S = 0 → ciEval h τ = 0

/-- Definitional unfolding of `ExactImplies`. -/
lemma exactImplies_def (K : Set (Finset V → ℝ)) (S : Finset (CITriple V)) (τ : CITriple V) :
    ExactImplies K S τ = (∀ h ∈ K, ciSetEval h S = 0 → ciEval h τ = 0) := rfl

/-- Equivalence characterization of `ExactImplies`. -/
@[grind =]
lemma exactImplies_iff {K : Set (Finset V → ℝ)} {S : Finset (CITriple V)} {τ : CITriple V} :
    ExactImplies K S τ ↔ ∀ h ∈ K, ciSetEval h S = 0 → ciEval h τ = 0 := Iff.rfl

/-- Applying an `ExactImplies` hypothesis to `h ∈ K`. -/
lemma ExactImplies.apply {K : Set (Finset V → ℝ)} {S : Finset (CITriple V)} {τ : CITriple V}
    (himp : ExactImplies K S τ) {h : Finset V → ℝ} (hh : h ∈ K) (hS : ciSetEval h S = 0) :
    ciEval h τ = 0 :=
  himp h hh hS

/-- Exact implication is preserved under passing to subsets `K₁ ⊆ K₂`. -/
theorem exactImplies_mono {K₁ K₂ : Set (Finset V → ℝ)} (hK : K₁ ⊆ K₂)
    {S : Finset (CITriple V)} {τ : CITriple V} (himp : ExactImplies K₂ S τ) :
    ExactImplies K₁ S τ :=
  fun h hh ↦ himp h (hK hh)

/-- Any element `τ ∈ S` is exactly implied by `S` over `K ⊆ polymatroidCone V`. -/
theorem exactImplies_of_mem {K : Set (Finset V → ℝ)} (hK : K ⊆ polymatroidCone V)
    {S : Finset (CITriple V)} {τ : CITriple V} (hτ : τ ∈ S) :
    ExactImplies K S τ :=
  fun _ hh hS ↦ (ciSetEval_eq_zero_iff (hK hh) S).mp hS τ hτ

/-- Enlarging the antecedent set `S₁ ⊆ S₂` preserves exact implication over
`K ⊆ polymatroidCone V`. -/
theorem exactImplies_of_subset {K : Set (Finset V → ℝ)} (hK : K ⊆ polymatroidCone V)
    {S₁ S₂ : Finset (CITriple V)} (hsub : S₁ ⊆ S₂) {τ : CITriple V}
    (himp : ExactImplies K S₁ τ) :
    ExactImplies K S₂ τ := by
  intro h hh hS₂
  have hS₁ : ciSetEval h S₁ = 0 :=
    le_antisymm ((ciSetEval_le_ciSetEval_of_subset (hK hh) hsub).trans_eq hS₂)
      (ciSetEval_nonneg (hK hh) S₁)
  exact himp h hh hS₁

/-- $\lambda$-approximate implication $K \models \lambda \cdot h(S) \ge h(\tau)$: for every
`h ∈ K`, `ciEval h τ ≤ lam * ciSetEval h S`. -/
def ApproxImpliesWith (K : Set (Finset V → ℝ)) (lam : ℝ) (S : Finset (CITriple V))
    (τ : CITriple V) : Prop :=
  ∀ h ∈ K, ciEval h τ ≤ lam * ciSetEval h S

/-- Definitional unfolding of `ApproxImpliesWith`. -/
lemma approxImpliesWith_def (K : Set (Finset V → ℝ)) (lam : ℝ) (S : Finset (CITriple V))
    (τ : CITriple V) :
    ApproxImpliesWith K lam S τ = (∀ h ∈ K, ciEval h τ ≤ lam * ciSetEval h S) := rfl

/-- Equivalence characterization of `ApproxImpliesWith`. -/
@[grind =]
lemma approxImpliesWith_iff {K : Set (Finset V → ℝ)} {lam : ℝ} {S : Finset (CITriple V)}
    {τ : CITriple V} :
    ApproxImpliesWith K lam S τ ↔ ∀ h ∈ K, ciEval h τ ≤ lam * ciSetEval h S := Iff.rfl

/-- Applying an `ApproxImpliesWith` hypothesis to `h ∈ K`. -/
lemma ApproxImpliesWith.apply {K : Set (Finset V → ℝ)} {lam : ℝ} {S : Finset (CITriple V)}
    {τ : CITriple V} (himp : ApproxImpliesWith K lam S τ) {h : Finset V → ℝ} (hh : h ∈ K) :
    ciEval h τ ≤ lam * ciSetEval h S :=
  himp h hh

/-- $\lambda$-approximate implication is preserved under passing to subsets `K₁ ⊆ K₂`. -/
theorem approxImpliesWith_mono {K₁ K₂ : Set (Finset V → ℝ)} (hK : K₁ ⊆ K₂) {lam : ℝ}
    {S : Finset (CITriple V)} {τ : CITriple V} (himp : ApproxImpliesWith K₂ lam S τ) :
    ApproxImpliesWith K₁ lam S τ :=
  fun h hh ↦ himp h (hK hh)

/-- Increasing the approximation factor `lam₁ ≤ lam₂` preserves `ApproxImpliesWith` over
`K ⊆ polymatroidCone V`. -/
theorem approxImpliesWith_mono_lam {K : Set (Finset V → ℝ)} (hK : K ⊆ polymatroidCone V)
    {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {S : Finset (CITriple V)} {τ : CITriple V}
    (himp : ApproxImpliesWith K lam₁ S τ) :
    ApproxImpliesWith K lam₂ S τ :=
  fun h hh ↦ (himp h hh).trans <| mul_le_mul_of_nonneg_right hlam (ciSetEval_nonneg (hK hh) S)

/-- Over any cone `K ⊆ polymatroidCone V`, $\lambda$-approximate implication implies exact
implication. -/
theorem approxImpliesWith_imp_exactImplies {K : Set (Finset V → ℝ)} (hK : K ⊆ polymatroidCone V)
    {lam : ℝ} {S : Finset (CITriple V)} {τ : CITriple V}
    (himp : ApproxImpliesWith K lam S τ) :
    ExactImplies K S τ := by
  intro h hh hS
  have hle := himp h hh
  rw [hS, mul_zero] at hle
  exact le_antisymm hle (ciEval_nonneg (hK hh) τ)

/-- Approximate implication $K \models_{\mathrm{AI}} (S \implies \tau)$: there exists a finite
nonnegative constant `lam ≥ 0` such that `ApproxImpliesWith K lam S τ` holds. -/
def ApproxImplies (K : Set (Finset V → ℝ)) (S : Finset (CITriple V)) (τ : CITriple V) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ ApproxImpliesWith K lam S τ

/-- Definitional unfolding of `ApproxImplies`. -/
lemma approxImplies_def (K : Set (Finset V → ℝ)) (S : Finset (CITriple V)) (τ : CITriple V) :
    ApproxImplies K S τ = (∃ lam : ℝ, 0 ≤ lam ∧ ApproxImpliesWith K lam S τ) := rfl

/-- Equivalence characterization of `ApproxImplies`. -/
@[grind =]
lemma approxImplies_iff {K : Set (Finset V → ℝ)} {S : Finset (CITriple V)} {τ : CITriple V} :
    ApproxImplies K S τ ↔ ∃ lam : ℝ, 0 ≤ lam ∧ ApproxImpliesWith K lam S τ := Iff.rfl

/-- Constructing `ApproxImplies` from `ApproxImpliesWith` with `0 ≤ lam`. -/
theorem approxImplies_of_approxImpliesWith {K : Set (Finset V → ℝ)} {lam : ℝ} (hlam : 0 ≤ lam)
    {S : Finset (CITriple V)} {τ : CITriple V} (himp : ApproxImpliesWith K lam S τ) :
    ApproxImplies K S τ :=
  ⟨lam, hlam, himp⟩

/-- Approximate implication is preserved under passing to subsets `K₁ ⊆ K₂`. -/
theorem approxImplies_mono {K₁ K₂ : Set (Finset V → ℝ)} (hK : K₁ ⊆ K₂)
    {S : Finset (CITriple V)} {τ : CITriple V} (himp : ApproxImplies K₂ S τ) :
    ApproxImplies K₁ S τ := by
  obtain ⟨lam, hlam, himp⟩ := himp
  exact ⟨lam, hlam, approxImpliesWith_mono hK himp⟩

/-- Over any cone `K ⊆ polymatroidCone V`, approximate implication implies exact implication. -/
theorem approxImplies_imp_exactImplies {K : Set (Finset V → ℝ)} (hK : K ⊆ polymatroidCone V)
    {S : Finset (CITriple V)} {τ : CITriple V} (himp : ApproxImplies K S τ) :
    ExactImplies K S τ := by
  obtain ⟨_, _, himp⟩ := himp
  exact approxImpliesWith_imp_exactImplies hK himp

/-- A class `L` of implication queries `(S, τ)` admits a $\lambda$-relaxation in `K` if exact
implication and $\lambda$-approximate implication coincide on every `(S, τ) ∈ L`. -/
def AdmitsRelaxation (K : Set (Finset V → ℝ)) (L : Set (Finset (CITriple V) × CITriple V))
    (lam : ℝ) : Prop :=
  ∀ p ∈ L, (ExactImplies K p.1 p.2 ↔ ApproxImpliesWith K lam p.1 p.2)

/-- Definitional unfolding of `AdmitsRelaxation`. -/
lemma admitsRelaxation_def (K : Set (Finset V → ℝ)) (L : Set (Finset (CITriple V) × CITriple V))
    (lam : ℝ) :
    AdmitsRelaxation K L lam =
      (∀ p ∈ L, (ExactImplies K p.1 p.2 ↔ ApproxImpliesWith K lam p.1 p.2)) := rfl

/-- Equivalence characterization of `AdmitsRelaxation`. -/
@[grind =]
lemma admitsRelaxation_iff {K : Set (Finset V → ℝ)}
    {L : Set (Finset (CITriple V) × CITriple V)} {lam : ℝ} :
    AdmitsRelaxation K L lam ↔
      ∀ p ∈ L, (ExactImplies K p.1 p.2 ↔ ApproxImpliesWith K lam p.1 p.2) := Iff.rfl

/-- Over `K ⊆ polymatroidCone V`, `AdmitsRelaxation K L lam` reduces to the forward implication
`ExactImplies K p.1 p.2 → ApproxImpliesWith K lam p.1 p.2` for all `p ∈ L`. -/
theorem admitsRelaxation_iff_of_subset_polymatroidCone {K : Set (Finset V → ℝ)}
    (hK : K ⊆ polymatroidCone V) {L : Set (Finset (CITriple V) × CITriple V)} {lam : ℝ} :
    AdmitsRelaxation K L lam ↔
      ∀ p ∈ L, ExactImplies K p.1 p.2 → ApproxImpliesWith K lam p.1 p.2 :=
  ⟨fun h p hp ↦ (h p hp).mp,
    fun h p hp ↦ ⟨h p hp, approxImpliesWith_imp_exactImplies hK⟩⟩

end ImplicationDefs

/-! ### Syntactic classes of CI triples and variable projections -/

section SyntacticClasses

variable {V : Type*}

/-- A CI triple $\sigma = (X; Y \mid Z)$ is *saturated* if $\mathrm{vars}(\sigma) = V$. -/
def IsSaturatedCI [Fintype V] [DecidableEq V] (σ : CITriple V) : Prop :=
  ciVars σ = Finset.univ

/-- Definitional unfolding of `IsSaturatedCI`. -/
lemma isSaturatedCI_def [Fintype V] [DecidableEq V] (σ : CITriple V) :
    IsSaturatedCI σ = (ciVars σ = Finset.univ) := rfl

/-- Equivalence characterization of `IsSaturatedCI`. -/
@[simp, grind =]
lemma isSaturatedCI_iff [Fintype V] [DecidableEq V] {σ : CITriple V} :
    IsSaturatedCI σ ↔ ciVars σ = Finset.univ := Iff.rfl

/-- A CI triple $\sigma = (X; Y \mid Z)$ is a *conditional* (functional dependency $Z \to X$)
when its first two components coincide (`σ.1 = σ.2.1`). -/
def IsConditionalCI (σ : CITriple V) : Prop :=
  σ.1 = σ.2.1

/-- Definitional unfolding of `IsConditionalCI`. -/
lemma isConditionalCI_def (σ : CITriple V) :
    IsConditionalCI σ = (σ.1 = σ.2.1) := rfl

/-- Equivalence characterization of `IsConditionalCI`. -/
@[simp, grind =]
lemma isConditionalCI_iff {σ : CITriple V} :
    IsConditionalCI σ ↔ σ.1 = σ.2.1 := Iff.rfl

/-- A CI triple $\sigma$ is either saturated or a conditional. -/
def IsSaturatedOrConditional [Fintype V] [DecidableEq V] (σ : CITriple V) : Prop :=
  IsSaturatedCI σ ∨ IsConditionalCI σ

/-- Definitional unfolding of `IsSaturatedOrConditional`. -/
lemma isSaturatedOrConditional_def [Fintype V] [DecidableEq V] (σ : CITriple V) :
    IsSaturatedOrConditional σ = (IsSaturatedCI σ ∨ IsConditionalCI σ) := rfl

/-- Equivalence characterization of `IsSaturatedOrConditional`. -/
@[grind =]
lemma isSaturatedOrConditional_iff [Fintype V] [DecidableEq V] {σ : CITriple V} :
    IsSaturatedOrConditional σ ↔ IsSaturatedCI σ ∨ IsConditionalCI σ := Iff.rfl

/-- Every saturated CI satisfies `IsSaturatedOrConditional`. -/
lemma IsSaturatedCI.isSaturatedOrConditional [Fintype V] [DecidableEq V] {σ : CITriple V}
    (h : IsSaturatedCI σ) : IsSaturatedOrConditional σ :=
  Or.inl h

/-- Every conditional CI satisfies `IsSaturatedOrConditional`. -/
lemma IsConditionalCI.isSaturatedOrConditional [Fintype V] [DecidableEq V] {σ : CITriple V}
    (h : IsConditionalCI σ) : IsSaturatedOrConditional σ :=
  Or.inr h

/-- A CI triple $\sigma = (X; Y \mid Z)$ is *marginal* if its conditioning set is empty
(`Z = ∅`). -/
def IsMarginalCI (σ : CITriple V) : Prop :=
  σ.2.2 = ∅

/-- Definitional unfolding of `IsMarginalCI`. -/
lemma isMarginalCI_def (σ : CITriple V) :
    IsMarginalCI σ = (σ.2.2 = ∅) := rfl

/-- Equivalence characterization of `IsMarginalCI`. -/
@[simp, grind =]
lemma isMarginalCI_iff {σ : CITriple V} :
    IsMarginalCI σ ↔ σ.2.2 = ∅ := Iff.rfl

/-- A CI triple $\sigma = (X; Y \mid Z)$ is *elemental* if $|X| = 1$ and $|Y| = 1$. -/
def IsElementalCI (σ : CITriple V) : Prop :=
  σ.1.card = 1 ∧ σ.2.1.card = 1

/-- Definitional unfolding of `IsElementalCI`. -/
lemma isElementalCI_def (σ : CITriple V) :
    IsElementalCI σ = (σ.1.card = 1 ∧ σ.2.1.card = 1) := rfl

/-- Equivalence characterization of `IsElementalCI`. -/
@[simp, grind =]
lemma isElementalCI_iff {σ : CITriple V} :
    IsElementalCI σ ↔ σ.1.card = 1 ∧ σ.2.1.card = 1 := Iff.rfl

/-- Singleton decomposition of an elemental CI triple. -/
theorem isElementalCI_iff_exists_singleton {σ : CITriple V} :
    IsElementalCI σ ↔ ∃ a b : V, σ = ({a}, {b}, σ.2.2) := by
  rcases σ with ⟨X, Y, Z⟩
  simp only [isElementalCI_iff, Finset.card_eq_one, Prod.mk.injEq, and_true]
  exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩, fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩⟩

/-- Projection `(X ∩ U, Y ∩ U, Z ∩ U)` of a CI triple `σ = (X, Y, Z)` onto a subset `U`. -/
def projectCI [DecidableEq V] (U : Finset V) (σ : CITriple V) : CITriple V :=
  (σ.1 ∩ U, σ.2.1 ∩ U, σ.2.2 ∩ U)

/-- Definitional unfolding of `projectCI`. -/
lemma projectCI_def [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    projectCI U σ = (σ.1 ∩ U, σ.2.1 ∩ U, σ.2.2 ∩ U) := rfl

/-- Component evaluation of `projectCI` on an explicit triple `(X, Y, Z)`. -/
@[simp, grind =]
lemma projectCI_mk [DecidableEq V] (U X Y Z : Finset V) :
    projectCI U (X, Y, Z) = (X ∩ U, Y ∩ U, Z ∩ U) := rfl

/-- First component of `projectCI U σ`. -/
@[simp, grind =]
lemma projectCI_fst [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    (projectCI U σ).1 = σ.1 ∩ U := rfl

/-- Second component of `projectCI U σ`. -/
@[simp, grind =]
lemma projectCI_snd_fst [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    (projectCI U σ).2.1 = σ.2.1 ∩ U := rfl

/-- Conditioning component of `projectCI U σ`. -/
@[simp, grind =]
lemma projectCI_snd_snd [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    (projectCI U σ).2.2 = σ.2.2 ∩ U := rfl

/-- Variable set of a projected CI triple: `ciVars (projectCI U σ) = ciVars σ ∩ U`. -/
theorem ciVars_projectCI [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    ciVars (projectCI U σ) = ciVars σ ∩ U := by
  simp only [ciVars_def, projectCI_fst, projectCI_snd_fst, projectCI_snd_snd,
    Finset.union_inter_distrib_right]

/-- The variables of `projectCI U σ` always lie inside `U`. -/
theorem ciVars_projectCI_subset [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    ciVars (projectCI U σ) ⊆ U := by
  rw [ciVars_projectCI]
  exact Finset.inter_subset_right

/-- Projecting `σ` onto a superset `U ⊇ ciVars σ` leaves `σ` unchanged. -/
theorem projectCI_eq_self_of_ciVars_subset [DecidableEq V] {U : Finset V} {σ : CITriple V}
    (h : ciVars σ ⊆ U) : projectCI U σ = σ := by
  rcases σ with ⟨X, Y, Z⟩
  simp only [ciVars_mk] at h
  have hX : X ⊆ U := (Finset.subset_union_left.trans Finset.subset_union_left).trans h
  have hY : Y ⊆ U := (Finset.subset_union_right.trans Finset.subset_union_left).trans h
  have hZ : Z ⊆ U := Finset.subset_union_right.trans h
  simp only [projectCI_mk, Finset.inter_eq_left.mpr hX, Finset.inter_eq_left.mpr hY,
    Finset.inter_eq_left.mpr hZ]

/-- Projection of a CI triple onto `U` is idempotent. -/
theorem projectCI_idempotent [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    projectCI U (projectCI U σ) = projectCI U σ := by
  rcases σ with ⟨X, Y, Z⟩
  simp only [projectCI_mk, Finset.inter_assoc, Finset.inter_self]

/-- Projecting a marginal CI triple onto `U` yields a marginal CI triple. -/
theorem isMarginalCI_projectCI [DecidableEq V] (U : Finset V) {σ : CITriple V}
    (hσ : IsMarginalCI σ) : IsMarginalCI (projectCI U σ) := by
  simp only [isMarginalCI_iff, projectCI_snd_snd] at hσ ⊢
  rw [hσ, Finset.empty_inter]

/-- Projecting a marginal CI triple onto `U` cannot increase its polymatroid evaluation. -/
theorem ciEval_projectCI_le [DecidableEq V] {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (U : Finset V) {σ : CITriple V} (hσ : IsMarginalCI σ) :
    ciEval h (projectCI U σ) ≤ ciEval h σ := by
  rcases σ with ⟨X, Y, Z⟩
  rw [isMarginalCI_iff] at hσ
  dsimp only at hσ
  subst hσ
  simp only [projectCI_mk, Finset.empty_inter]
  exact ciEval_le_of_subset hh Finset.inter_subset_left Finset.inter_subset_left
    Finset.Subset.rfl (Finset.empty_subset _)

/-- Projection $\Sigma(U) = \{\sigma(U) \mid \sigma \in \Sigma\}$ of a finite set `S` of CI triples
onto a variable subset `U`. -/
def projectCIs [DecidableEq V] (U : Finset V) (S : Finset (CITriple V)) : Finset (CITriple V) :=
  S.image (projectCI U)

/-- Definitional unfolding of `projectCIs`. -/
lemma projectCIs_def [DecidableEq V] (U : Finset V) (S : Finset (CITriple V)) :
    projectCIs U S = S.image (projectCI U) := rfl

/-- Membership characterization for `projectCIs U S`. -/
@[simp, grind =]
lemma mem_projectCIs_iff [DecidableEq V] {U : Finset V} {S : Finset (CITriple V)}
    {τ : CITriple V} :
    τ ∈ projectCIs U S ↔ ∃ σ ∈ S, projectCI U σ = τ :=
  Finset.mem_image

/-- Projecting the empty CI set yields the empty CI set. -/
@[simp, grind =]
lemma projectCIs_empty [DecidableEq V] (U : Finset V) :
    projectCIs U ∅ = ∅ :=
  Finset.image_empty _

/-- Projecting a singleton CI set `{σ}` onto `U` yields `{projectCI U σ}`. -/
@[simp, grind =]
lemma projectCIs_singleton [DecidableEq V] (U : Finset V) (σ : CITriple V) :
    projectCIs U {σ} = {projectCI U σ} :=
  Finset.image_singleton _ _

/-- Projection distributes over union of CI sets. -/
theorem projectCIs_union [DecidableEq V] (U : Finset V) (S₁ S₂ : Finset (CITriple V)) :
    projectCIs U (S₁ ∪ S₂) = projectCIs U S₁ ∪ projectCIs U S₂ :=
  Finset.image_union S₁ S₂

/-- Projection distributes over insertion into a CI set. -/
theorem projectCIs_insert [DecidableEq V] (U : Finset V) (σ : CITriple V)
    (S : Finset (CITriple V)) :
    projectCIs U (insert σ S) = insert (projectCI U σ) (projectCIs U S) :=
  Finset.image_insert _ _ _

/-- All variables mentioned in `projectCIs U S` lie inside `U`. -/
theorem ciSetVars_projectCIs_subset [DecidableEq V] (U : Finset V) (S : Finset (CITriple V)) :
    ciSetVars (projectCIs U S) ⊆ U := by
  intro x hx
  obtain ⟨τ, hτ, hxτ⟩ := mem_ciSetVars_iff.mp hx
  obtain ⟨σ, _, rfl⟩ := mem_projectCIs_iff.mp hτ
  exact ciVars_projectCI_subset U σ hxτ

/-- Projection of a CI set onto `U` is idempotent. -/
theorem projectCIs_idempotent [DecidableEq V] (U : Finset V) (S : Finset (CITriple V)) :
    projectCIs U (projectCIs U S) = projectCIs U S := by
  ext τ
  simp only [mem_projectCIs_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ, hσ, (projectCI_idempotent U σ).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨projectCI U σ, ⟨σ, hσ, rfl⟩, projectCI_idempotent U σ⟩

/-- For any set `S` of marginal CIs and any polymatroid `h ∈ polymatroidCone V`, projecting `S`
onto `U` cannot increase total evaluation: `ciSetEval h (projectCIs U S) ≤ ciSetEval h S`. -/
theorem ciSetEval_projectCIs_le [DecidableEq V] {h : Finset V → ℝ} (hh : h ∈ polymatroidCone V)
    (U : Finset V) {S : Finset (CITriple V)} (hS : ∀ σ ∈ S, IsMarginalCI σ) :
    ciSetEval h (projectCIs U S) ≤ ciSetEval h S := by
  have h1 : ciSetEval h (projectCIs U S) ≤ ∑ σ ∈ S, ciEval h (projectCI U σ) := by
    rw [ciSetEval_def, projectCIs_def,
      ← Finset.sum_fiberwise_of_maps_to (t := S.image (projectCI U))
        (g := projectCI U) (fun _ hσ ↦ Finset.mem_image_of_mem _ hσ)]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp hτ
    have hmem : σ₀ ∈ S.filter (fun σ ↦ projectCI U σ = projectCI U σ₀) :=
      Finset.mem_filter.mpr ⟨hσ₀, rfl⟩
    exact Finset.single_le_sum (fun σ _ ↦ ciEval_nonneg hh (projectCI U σ)) hmem
  exact h1.trans <| Finset.sum_le_sum fun σ hσ ↦ ciEval_projectCI_le hh U (hS σ hσ)

end SyntacticClasses

/-! ### Yeung's I-measure sets and representations for CIs -/

section IMeasureCIs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The family of $I$-measure atoms $\mathrm{m}(\sigma) = \mathcal{A}(X; Y \mid Z)$ associated to a
CI triple $\sigma = (X; Y \mid Z)$. -/
def ciIMeasureSet (σ : CITriple V) : Finset (Finset V) :=
  InformationTheory.iMeasureSet σ.1 σ.2.1 σ.2.2

/-- Definitional unfolding of `ciIMeasureSet`. -/
lemma ciIMeasureSet_def (σ : CITriple V) :
    ciIMeasureSet σ = InformationTheory.iMeasureSet σ.1 σ.2.1 σ.2.2 := rfl

/-- Membership characterization for `ciIMeasureSet σ`. -/
@[simp, grind =]
lemma mem_ciIMeasureSet_iff {σ : CITriple V} {A : Finset V} :
    A ∈ ciIMeasureSet σ ↔ (A ∩ σ.1).Nonempty ∧ (A ∩ σ.2.1).Nonempty ∧ Disjoint A σ.2.2 :=
  InformationTheory.mem_iMeasureSet_iff

/-- Every atom `A ∈ ciIMeasureSet σ` is nonempty. -/
theorem nonempty_of_mem_ciIMeasureSet {σ : CITriple V} {A : Finset V}
    (hA : A ∈ ciIMeasureSet σ) : A.Nonempty := by
  obtain ⟨x, hx⟩ := (mem_ciIMeasureSet_iff.mp hA).1
  exact ⟨x, (Finset.mem_inter.mp hx).1⟩

/-- Yeung's $I$-measure atom representation of `ciEval h σ` when `h ∅ = 0`. -/
theorem ciEval_eq_sum_iMeasureAtom {h : Finset V → ℝ} (hh : h ∅ = 0) (σ : CITriple V) :
    ciEval h σ = ∑ A ∈ ciIMeasureSet σ, InformationTheory.iMeasureAtom h A := by
  rw [ciEval_def, ciIMeasureSet_def, InformationTheory.sum_iMeasureAtom_iMeasureSet hh]

/-- Yeung's $I$-measure atom representation of `ciEval h σ` for any `h ∈ polymatroidCone V`. -/
theorem ciEval_eq_sum_iMeasureAtom_of_mem_polymatroidCone {h : Finset V → ℝ}
    (hh : h ∈ polymatroidCone V) (σ : CITriple V) :
    ciEval h σ = ∑ A ∈ ciIMeasureSet σ, InformationTheory.iMeasureAtom h A :=
  ciEval_eq_sum_iMeasureAtom hh.map_empty σ

/-- Evaluation of `InformationTheory.polymatroidOfAtoms w` on a CI triple `σ`. -/
theorem ciEval_polymatroidOfAtoms (w : Finset V → ℝ) (σ : CITriple V) :
    ciEval (InformationTheory.polymatroidOfAtoms w) σ = ∑ A ∈ ciIMeasureSet σ, w A := by
  rw [ciEval_eq_sum_iMeasureAtom (InformationTheory.polymatroidOfAtoms_empty w)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  exact InformationTheory.iMeasureAtom_polymatroidOfAtoms w (nonempty_of_mem_ciIMeasureSet hA)

/-- Any nonnegative atom weight function `w` generates a positive polymatroid in
`positivePolymatroidCone V`. -/
theorem polymatroidOfAtoms_mem_positivePolymatroidCone {w : Finset V → ℝ}
    (hw : ∀ A : Finset V, A.Nonempty → 0 ≤ w A) :
    InformationTheory.polymatroidOfAtoms w ∈ positivePolymatroidCone V :=
  InformationTheory.isPositivePolymatroid_polymatroidOfAtoms hw

/-- The union $\mathrm{m}(\Sigma) = \bigcup_{\sigma \in \Sigma} \mathrm{m}(\sigma)$ of $I$-measure
atom sets across a finite set `S` of CI triples. -/
def ciSetIMeasureSet (S : Finset (CITriple V)) : Finset (Finset V) :=
  S.biUnion ciIMeasureSet

/-- Definitional unfolding of `ciSetIMeasureSet`. -/
lemma ciSetIMeasureSet_def (S : Finset (CITriple V)) :
    ciSetIMeasureSet S = S.biUnion ciIMeasureSet := rfl

/-- Membership characterization for `ciSetIMeasureSet S`. -/
@[simp, grind =]
lemma mem_ciSetIMeasureSet_iff {S : Finset (CITriple V)} {A : Finset V} :
    A ∈ ciSetIMeasureSet S ↔ ∃ σ ∈ S, A ∈ ciIMeasureSet σ :=
  Finset.mem_biUnion

/-- The $I$-measure set of the empty CI set is empty. -/
@[simp, grind =]
lemma ciSetIMeasureSet_empty :
    ciSetIMeasureSet (∅ : Finset (CITriple V)) = ∅ :=
  Finset.biUnion_empty

/-- The $I$-measure set of a singleton `{σ}` equals `ciIMeasureSet σ`. -/
@[simp, grind =]
lemma ciSetIMeasureSet_singleton (σ : CITriple V) :
    ciSetIMeasureSet {σ} = ciIMeasureSet σ :=
  Finset.singleton_biUnion

/-- `ciSetIMeasureSet` distributes over union. -/
theorem ciSetIMeasureSet_union (S₁ S₂ : Finset (CITriple V)) :
    ciSetIMeasureSet (S₁ ∪ S₂) = ciSetIMeasureSet S₁ ∪ ciSetIMeasureSet S₂ :=
  Finset.union_biUnion

/-- `ciSetIMeasureSet` distributes over insertion. -/
theorem ciSetIMeasureSet_insert (σ : CITriple V) (S : Finset (CITriple V)) :
    ciSetIMeasureSet (insert σ S) = ciIMeasureSet σ ∪ ciSetIMeasureSet S :=
  Finset.biUnion_insert

/-- For every `σ ∈ S`, `ciIMeasureSet σ ⊆ ciSetIMeasureSet S`. -/
theorem ciIMeasureSet_subset_ciSetIMeasureSet {S : Finset (CITriple V)} {σ : CITriple V}
    (hσ : σ ∈ S) : ciIMeasureSet σ ⊆ ciSetIMeasureSet S :=
  Finset.subset_biUnion_of_mem ciIMeasureSet hσ

/-- Every atom `A ∈ ciSetIMeasureSet S` is nonempty. -/
theorem nonempty_of_mem_ciSetIMeasureSet {S : Finset (CITriple V)} {A : Finset V}
    (hA : A ∈ ciSetIMeasureSet S) : A.Nonempty := by
  obtain ⟨σ, _, hAσ⟩ := mem_ciSetIMeasureSet_iff.mp hA
  exact nonempty_of_mem_ciIMeasureSet hAσ

/-- Multiplicity-weighted $I$-measure atom expansion of `ciSetEval h S` over `ciSetIMeasureSet S`
for any set function `h` with `h ∅ = 0`. -/
theorem ciSetEval_eq_sum_ciSetIMeasureSet_weighted {h : Finset V → ℝ} (hh : h ∅ = 0)
    (S : Finset (CITriple V)) :
    ciSetEval h S = ∑ A ∈ ciSetIMeasureSet S,
      ((S.filter fun σ ↦ A ∈ ciIMeasureSet σ).card : ℝ) *
        InformationTheory.iMeasureAtom h A := by
  rw [ciSetEval_def]
  have hstep : ∀ σ ∈ S,
      ciEval h σ = ∑ A ∈ ciSetIMeasureSet S,
        if A ∈ ciIMeasureSet σ then InformationTheory.iMeasureAtom h A else 0 := by
    intro σ hσ
    rw [ciEval_eq_sum_iMeasureAtom hh σ, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext A
    simp only [Finset.mem_filter, mem_ciSetIMeasureSet_iff]
    exact ⟨fun hA ↦ ⟨⟨σ, hσ, hA⟩, hA⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- When the $I$-measure atom sets `(ciIMeasureSet σ)_{σ ∈ S}` are pairwise disjoint and `h ∅ = 0`,
`ciSetEval h S` equals the unweighted sum of `iMeasureAtom h` over `ciSetIMeasureSet S`. -/
theorem ciSetEval_eq_sum_ciIMeasureSet {h : Finset V → ℝ} (hh : h ∅ = 0)
    {S : Finset (CITriple V)} (hdisj : (S : Set (CITriple V)).PairwiseDisjoint ciIMeasureSet) :
    ciSetEval h S = ∑ A ∈ ciSetIMeasureSet S, InformationTheory.iMeasureAtom h A := by
  rw [ciSetEval_def, ciSetIMeasureSet_def, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun σ _ ↦ ciEval_eq_sum_iMeasureAtom hh σ

/-- For any positive polymatroid `h ∈ positivePolymatroidCone V`, the $I$-measure mass of
`ciSetIMeasureSet S` is at most `ciSetEval h S`. -/
theorem sum_iMeasureAtom_ciSetIMeasureSet_le_ciSetEval {h : Finset V → ℝ}
    (hh : h ∈ positivePolymatroidCone V) (S : Finset (CITriple V)) :
    ∑ A ∈ ciSetIMeasureSet S, InformationTheory.iMeasureAtom h A ≤ ciSetEval h S := by
  rw [ciSetEval_eq_sum_ciSetIMeasureSet_weighted hh.map_empty S]
  refine Finset.sum_le_sum fun A hA ↦ ?_
  obtain ⟨σ, hσ, hAσ⟩ := mem_ciSetIMeasureSet_iff.mp hA
  have hcard : (1 : ℝ) ≤ (S.filter fun τ ↦ A ∈ ciIMeasureSet τ).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨hσ, hAσ⟩⟩
  have hatom_nn : 0 ≤ InformationTheory.iMeasureAtom h A :=
    hh.atom_nonneg (nonempty_of_mem_ciIMeasureSet hAσ)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard hatom_nn

/-- For any positive polymatroid `h ∈ positivePolymatroidCone V`, `ciSetEval h S = 0` holds if
and only if `iMeasureAtom h A = 0` for every atom `A ∈ ciSetIMeasureSet S`. -/
theorem ciSetEval_eq_zero_iff_forall_mem_ciSetIMeasureSet {h : Finset V → ℝ}
    (hh : h ∈ positivePolymatroidCone V) (S : Finset (CITriple V)) :
    ciSetEval h S = 0 ↔ ∀ A ∈ ciSetIMeasureSet S, InformationTheory.iMeasureAtom h A = 0 := by
  rw [ciSetEval_eq_zero_iff hh.isPolymatroidRank S]
  refine ⟨fun hzero A hA ↦ ?_, fun hzero σ hσ ↦ ?_⟩
  · obtain ⟨σ, hσ, hAσ⟩ := mem_ciSetIMeasureSet_iff.mp hA
    have hsum := hzero σ hσ
    rw [ciEval_eq_sum_iMeasureAtom hh.map_empty σ] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun B hB ↦
      hh.atom_nonneg (nonempty_of_mem_ciIMeasureSet hB)).mp hsum A hAσ
  · rw [ciEval_eq_sum_iMeasureAtom hh.map_empty σ]
    exact Finset.sum_eq_zero fun A hA ↦ hzero A (ciIMeasureSet_subset_ciSetIMeasureSet hσ hA)

end IMeasureCIs

/-! ### Discrete subset joint Shannon entropy and conditional mutual information -/

section DiscretePMFEntropy

/-- Natural-log subset joint Shannon entropy $H(X_U) = \sum_{x} -p_U(x) \log p_U(x)$ of a finite
discrete joint probability mass function `p : PMF (∀ i : V, X i)` on a subset `U : Finset V`. -/
def pmfSubsetEntropyReal {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (U : Finset V) : ℝ := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  exact InformationTheory.subsetEntropyReal p.toMeasure U

/-- Definitional unfolding of `pmfSubsetEntropyReal`. -/
lemma pmfSubsetEntropyReal_def {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (U : Finset V) :
    pmfSubsetEntropyReal p U = by
      let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
      exact InformationTheory.subsetEntropyReal p.toMeasure U := rfl

/-- `pmfSubsetEntropyReal p U` equals
`InformationTheory.pmfShannonEntropyReal (p.map U.restrict)`. -/
theorem pmfSubsetEntropyReal_eq_pmfShannonEntropyReal {V : Type*} [DecidableEq V]
    {X : V → Type*} [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (U : Finset V) :
    pmfSubsetEntropyReal p U = InformationTheory.pmfShannonEntropyReal (p.map U.restrict) := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (U.restrict : (∀ i : V, X i) → (∀ i : U, X i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [pmfSubsetEntropyReal_def, InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map U.restrict p hmeas, InformationTheory.shannonEntropyReal_toMeasure]

/-- Bridge between `pmfSubsetEntropyReal` and `InformationTheory.subsetEntropyReal` when
measurable singleton instances are present on `X`. -/
theorem pmfSubsetEntropyReal_eq_subsetEntropyReal {V : Type*} {X : V → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : PMF (∀ i : V, X i)) (U : Finset V) :
    pmfSubsetEntropyReal p U = InformationTheory.subsetEntropyReal p.toMeasure U := by
  classical
  have hmeas : Measurable (U.restrict : (∀ i : V, X i) → (∀ i : U, X i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [pmfSubsetEntropyReal_eq_pmfShannonEntropyReal,
    InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map U.restrict p hmeas, InformationTheory.shannonEntropyReal_toMeasure]

/-- Subset joint Shannon entropy of the empty coordinate set vanishes. -/
@[simp, grind =]
theorem pmfSubsetEntropyReal_empty {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) :
    pmfSubsetEntropyReal p ∅ = 0 := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  exact InformationTheory.subsetEntropyReal_empty p.toMeasure

/-- Subset joint Shannon entropy is nonnegative. -/
theorem pmfSubsetEntropyReal_nonneg {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (U : Finset V) :
    0 ≤ pmfSubsetEntropyReal p U := by
  classical
  rw [pmfSubsetEntropyReal_eq_pmfShannonEntropyReal]
  exact InformationTheory.pmfShannonEntropyReal_nonneg (p.map U.restrict)

/-- Subset joint Shannon entropy is monotone under subset inclusion. -/
theorem pmfSubsetEntropyReal_mono {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) {U W : Finset V} (hUW : U ⊆ W) :
    pmfSubsetEntropyReal p U ≤ pmfSubsetEntropyReal p W := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  exact InformationTheory.subsetEntropyReal_mono p.toMeasure hUW

/-- Subset joint Shannon entropy satisfies submodularity (strong subadditivity). -/
theorem pmfSubsetEntropyReal_submodular {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (U W : Finset V) :
    pmfSubsetEntropyReal p (U ∪ W) + pmfSubsetEntropyReal p (U ∩ W) ≤
      pmfSubsetEntropyReal p U + pmfSubsetEntropyReal p W := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  exact InformationTheory.subsetEntropyReal_submodular p.toMeasure U W

/-- Natural-log subset joint Shannon entropy of any finite discrete joint `PMF` is a polymatroid
rank function. -/
theorem isPolymatroidRank_pmfSubsetEntropyReal {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) :
    InformationTheory.IsPolymatroidRank (pmfSubsetEntropyReal p) :=
  ⟨pmfSubsetEntropyReal_empty p, fun _ _ hUW ↦ pmfSubsetEntropyReal_mono p hUW,
    pmfSubsetEntropyReal_submodular p⟩

/-- Natural-log subset joint Shannon entropy of any finite discrete joint `PMF` lies in
`polymatroidCone V`. -/
theorem pmfSubsetEntropyReal_mem_polymatroidCone {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) :
    pmfSubsetEntropyReal p ∈ polymatroidCone V :=
  isPolymatroidRank_pmfSubsetEntropyReal p

/-- Base-$2$ subset joint Shannon entropy $H_2(X_U) = H_{\mathbb{R}}(X_U) / \log 2$ (in bits) of a
finite discrete joint probability mass function `p : PMF (∀ i : V, X i)`. -/
def pmfSubsetEntropyBase {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (U : Finset V) : ℝ :=
  pmfSubsetEntropyReal p U / Real.log 2

/-- Definitional unfolding of `pmfSubsetEntropyBase`. -/
lemma pmfSubsetEntropyBase_def {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (U : Finset V) :
    pmfSubsetEntropyBase p U = pmfSubsetEntropyReal p U / Real.log 2 := rfl

/-- `pmfSubsetEntropyBase p U` equals `InformationTheory.pmfEntropyBase 2 (p.map U.restrict)`. -/
theorem pmfSubsetEntropyBase_eq_pmfEntropyBase {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (U : Finset V) :
    pmfSubsetEntropyBase p U = InformationTheory.pmfEntropyBase 2 (p.map U.restrict) := by
  rw [pmfSubsetEntropyBase_def, pmfSubsetEntropyReal_eq_pmfShannonEntropyReal,
    InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfEntropyBase_def]
  simp only [Nat.cast_ofNat]

/-- Base-$2$ subset joint Shannon entropy of the empty coordinate set vanishes. -/
@[simp, grind =]
theorem pmfSubsetEntropyBase_empty {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) :
    pmfSubsetEntropyBase p ∅ = 0 := by
  rw [pmfSubsetEntropyBase_def, pmfSubsetEntropyReal_empty, zero_div]

/-- Base-$2$ subset joint Shannon entropy is nonnegative. -/
theorem pmfSubsetEntropyBase_nonneg {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (U : Finset V) :
    0 ≤ pmfSubsetEntropyBase p U :=
  div_nonneg (pmfSubsetEntropyReal_nonneg p U) (Real.log_nonneg (by norm_num))

/-- Base-$2$ subset joint Shannon entropy is monotone under subset inclusion. -/
theorem pmfSubsetEntropyBase_mono {V : Type*} {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) {U W : Finset V} (hUW : U ⊆ W) :
    pmfSubsetEntropyBase p U ≤ pmfSubsetEntropyBase p W :=
  div_le_div_of_nonneg_right (pmfSubsetEntropyReal_mono p hUW) (Real.log_nonneg (by norm_num))

/-- Base-$2$ subset joint Shannon entropy satisfies submodularity. -/
theorem pmfSubsetEntropyBase_submodular {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (U W : Finset V) :
    pmfSubsetEntropyBase p (U ∪ W) + pmfSubsetEntropyBase p (U ∩ W) ≤
      pmfSubsetEntropyBase p U + pmfSubsetEntropyBase p W := by
  simp only [pmfSubsetEntropyBase_def, ← add_div]
  exact div_le_div_of_nonneg_right (pmfSubsetEntropyReal_submodular p U W)
    (Real.log_nonneg (by norm_num))

/-- Base-$2$ subset joint Shannon entropy of any finite discrete joint `PMF` is a polymatroid
rank function. -/
theorem isPolymatroidRank_pmfSubsetEntropyBase {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) :
    InformationTheory.IsPolymatroidRank (pmfSubsetEntropyBase p) := by
  have hinv : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  convert (isPolymatroidRank_pmfSubsetEntropyReal p).const_mul hinv using 1
  ext U
  rw [pmfSubsetEntropyBase_def, div_eq_inv_mul]

/-- Base-$2$ subset joint Shannon entropy of any finite discrete joint `PMF` lies in
`polymatroidCone V`. -/
theorem pmfSubsetEntropyBase_mem_polymatroidCone {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) :
    pmfSubsetEntropyBase p ∈ polymatroidCone V :=
  isPolymatroidRank_pmfSubsetEntropyBase p

/-- Natural-log conditional mutual information $I_p(A; B \mid C)$ of a finite discrete joint
probability mass function `p : PMF (∀ i : V, X i)`. -/
def pmfCondMutualInfoReal {V : Type*} [DecidableEq V] {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (A B C : Finset V) : ℝ :=
  InformationTheory.condMutualInfo (pmfSubsetEntropyReal p) A B C

/-- Definitional unfolding of `pmfCondMutualInfoReal`. -/
lemma pmfCondMutualInfoReal_def {V : Type*} [DecidableEq V] {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    pmfCondMutualInfoReal p A B C =
      InformationTheory.condMutualInfo (pmfSubsetEntropyReal p) A B C := rfl

/-- `pmfCondMutualInfoReal p A B C` coincides with `ciEval (pmfSubsetEntropyReal p) (A, B, C)`. -/
lemma pmfCondMutualInfoReal_eq_ciEval {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    pmfCondMutualInfoReal p A B C = ciEval (pmfSubsetEntropyReal p) (A, B, C) := rfl

/-- Nonnegativity of `pmfCondMutualInfoReal` (strong subadditivity). -/
theorem pmfCondMutualInfoReal_nonneg {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    0 ≤ pmfCondMutualInfoReal p A B C :=
  InformationTheory.condMutualInfo_nonneg (isPolymatroidRank_pmfSubsetEntropyReal p) A B C

/-- Bridge between `pmfCondMutualInfoReal` and random-variable conditional mutual information
`InformationTheory.condMutualInfoRVReal`. -/
theorem pmfCondMutualInfoReal_eq_condMutualInfoRVReal {V : Type*} [DecidableEq V]
    {X : V → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    pmfCondMutualInfoReal p A B C =
      InformationTheory.condMutualInfoRVReal
        (fun ω (i : A) ↦ ω i.1) (fun ω (i : B) ↦ ω i.1) (fun ω (i : C) ↦ ω i.1) p.toMeasure := by
  have heq : pmfSubsetEntropyReal p =
      InformationTheory.subsetEntropyRVReal (fun i (ω : ∀ j : V, X j) ↦ ω i) p.toMeasure := by
    funext U
    rw [pmfSubsetEntropyReal_eq_subsetEntropyReal,
      InformationTheory.subsetEntropyRVReal_eq_subsetEntropyReal_map
        (fun i ↦ measurable_pi_apply i)]
    change InformationTheory.subsetEntropyReal p.toMeasure U =
      InformationTheory.subsetEntropyReal (p.toMeasure.map id) U
    rw [Measure.map_id]
  rw [pmfCondMutualInfoReal_def, heq]
  exact InformationTheory.condMutualInfo_subsetEntropyRVReal
    (fun i ↦ (measurable_pi_apply i).aemeasurable) A B C

/-- Base-$2$ conditional mutual information $I_{p,2}(A; B \mid C)$ (in bits) of a finite discrete
joint probability mass function `p : PMF (∀ i : V, X i)`. -/
def pmfCondMutualInfoBase {V : Type*} [DecidableEq V] {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (A B C : Finset V) : ℝ :=
  InformationTheory.condMutualInfo (pmfSubsetEntropyBase p) A B C

/-- Definitional unfolding of `pmfCondMutualInfoBase`. -/
lemma pmfCondMutualInfoBase_def {V : Type*} [DecidableEq V] {X : V → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    pmfCondMutualInfoBase p A B C =
      InformationTheory.condMutualInfo (pmfSubsetEntropyBase p) A B C := rfl

/-- `pmfCondMutualInfoBase p A B C` coincides with `ciEval (pmfSubsetEntropyBase p) (A, B, C)`. -/
lemma pmfCondMutualInfoBase_eq_ciEval {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    pmfCondMutualInfoBase p A B C = ciEval (pmfSubsetEntropyBase p) (A, B, C) := rfl

/-- `pmfCondMutualInfoBase` equals `pmfCondMutualInfoReal` divided by `Real.log 2`. -/
theorem pmfCondMutualInfoBase_eq_div_log_two {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    pmfCondMutualInfoBase p A B C = pmfCondMutualInfoReal p A B C / Real.log 2 := by
  simp only [pmfCondMutualInfoBase_def, pmfCondMutualInfoReal_def,
    InformationTheory.condMutualInfo_apply, pmfSubsetEntropyBase_def]
  ring

/-- Nonnegativity of `pmfCondMutualInfoBase`. -/
theorem pmfCondMutualInfoBase_nonneg {V : Type*} [DecidableEq V] {X : V → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : V, X i)) (A B C : Finset V) :
    0 ≤ pmfCondMutualInfoBase p A B C :=
  InformationTheory.condMutualInfo_nonneg (isPolymatroidRank_pmfSubsetEntropyBase p) A B C

private lemma map_restrict_pmf_pi {V : Type*} [Fintype V] {X : V → Type*}
    (q : ∀ i, PMF (X i)) (U : Finset V) :
    (PMF.pi q).map U.restrict = PMF.pi (fun i : U ↦ q i.1) := by
  classical
  ext f
  let e : (∀ i : V, X i) ≃ (∀ i : U, X i) × (∀ i : {i : V // i ∉ U}, X i.1) :=
    { toFun := fun g ↦ (U.restrict g, fun i ↦ g i.1)
      invFun := fun fg i ↦ if hi : i ∈ U then fg.1 ⟨i, hi⟩ else fg.2 ⟨i, hi⟩
      left_inv := fun g ↦ by ext i; by_cases hi : i ∈ U <;> simp [hi]
      right_inv := fun ⟨f₁, f₂⟩ ↦ by
        ext1
        · ext ⟨i, hi⟩; simp [hi]
        · ext ⟨i, hi⟩; simp [hi] }
  rw [PMF.map_apply, PMF.pi_apply]
  refine (e.symm.tsum_eq _).symm.trans ?_
  rw [_root_.tsum_prod']
  have hprod : ∀ (f₁ : ∀ i : U, X i) (f₂ : ∀ i : {i : V // i ∉ U}, X i.1),
      PMF.pi q (e.symm (f₁, f₂)) =
        (∏ i : U, q i.1 (f₁ i)) * ∏ i : {i : V // i ∉ U}, q i.1 (f₂ i) := by
    intro f₁ f₂
    rw [PMF.pi_apply]
    have hsplit : (∏ i : V, q i (e.symm (f₁, f₂) i)) =
        (∏ i ∈ U, q i (e.symm (f₁, f₂) i)) *
          ∏ i ∈ Finset.univ.filter (fun i : V ↦ i ∉ U), q i (e.symm (f₁, f₂) i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : V ↦ i ∈ U)]
      congr 1
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext i; simp
    rw [hsplit]
    congr 1
    · rw [← Finset.prod_coe_sort U]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.2]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter (fun i : V ↦ i ∉ U))]
      let esub : ↥(Finset.univ.filter (fun i : V ↦ i ∉ U)) ≃ {i : V // i ∉ U} :=
        { toFun := fun i ↦ ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
          invFun := fun i ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      exact Finset.prod_congr rfl fun i _ ↦ by
        have hi : i.1 ∉ U := i.2
        simp [e, esub, hi]
  have houter : ∀ f₁ : ∀ i : U, X i,
      (∑' f₂ : ∀ i : {i : V // i ∉ U}, X i.1,
        if f = U.restrict (e.symm (f₁, f₂)) then PMF.pi q (e.symm (f₁, f₂)) else 0) =
      if f = f₁ then ∏ i : U, q i.1 (f₁ i) else 0 := by
    intro f₁
    have hres : ∀ f₂ : ∀ i : {i : V // i ∉ U}, X i.1,
        U.restrict (e.symm (f₁, f₂)) = f₁ := fun f₂ ↦ by
      ext ⟨i, hi⟩; simp [e, hi]
    simp_rw [hres]
    by_cases hf : f = f₁
    · subst hf
      simp only [↓reduceIte, hprod, ENNReal.tsum_mul_left]
      have hsum1 : (∑' f₂ : ∀ i : {i : V // i ∉ U}, X i.1,
          ∏ i : {i : V // i ∉ U}, q i.1 (f₂ i)) = 1 := by
        simpa only [PMF.pi_apply] using (PMF.pi (fun i : {i : V // i ∉ U} ↦ q i.1)).tsum_coe
      rw [hsum1, mul_one]
    · split_ifs
      exact tsum_zero
  have hite_eq :
      (∑' (f₁ : ∀ i : U, X i) (f₂ : ∀ i : {i : V // i ∉ U}, X i.1),
        @ite ℝ≥0∞ (f = U.restrict (e.symm (f₁, f₂))) (Classical.propDecidable _)
          (PMF.pi q (e.symm (f₁, f₂))) 0) =
      ∑' (f₁ : ∀ i : U, X i) (f₂ : ∀ i : {i : V // i ∉ U}, X i.1),
        if f = U.restrict (e.symm (f₁, f₂)) then PMF.pi q (e.symm (f₁, f₂)) else 0 :=
    tsum_congr fun f₁ ↦ tsum_congr fun f₂ ↦ by split_ifs <;> rfl
  exact hite_eq.trans <|
    (tsum_congr houter).trans (tsum_ite_eq' f fun f₁ ↦ ∏ i : U, q i.1 (f₁ i))

/-- Base-$2$ subset joint entropy of an independent product distribution `PMF.pi q` equals the
sum of marginal base-$2$ entropies over `U`. -/
theorem pmfSubsetEntropyBase_pi {V : Type*} [Fintype V] {X : V → Type*} [∀ i, Fintype (X i)]
    (q : ∀ i, PMF (X i)) (U : Finset V) :
    pmfSubsetEntropyBase (PMF.pi q) U =
      ∑ i ∈ U, InformationTheory.pmfEntropyBase 2 (q i) := by
  classical
  rw [pmfSubsetEntropyBase_eq_pmfEntropyBase, map_restrict_pmf_pi,
    InformationTheory.pmfEntropyBase_pi,
    Finset.sum_coe_sort U (fun i ↦ InformationTheory.pmfEntropyBase 2 (q i))]

/-- Natural-log subset joint entropy of an independent product distribution `PMF.pi q` equals the
sum of marginal natural-log entropies over `U`. -/
theorem pmfSubsetEntropyReal_pi {V : Type*} [Fintype V] {X : V → Type*} [∀ i, Fintype (X i)]
    (q : ∀ i, PMF (X i)) (U : Finset V) :
    pmfSubsetEntropyReal (PMF.pi q) U =
      ∑ i ∈ U, InformationTheory.pmfShannonEntropyReal (q i) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hbase := congrArg (· * Real.log 2) (pmfSubsetEntropyBase_pi q U)
  rw [pmfSubsetEntropyBase_def, div_mul_cancel₀ _ hlog2, Finset.sum_mul] at hbase
  refine hbase.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [InformationTheory.pmfEntropyBase_def, InformationTheory.pmfShannonEntropyReal_def]
  simp only [Nat.cast_ofNat, div_mul_cancel₀ _ hlog2]

end DiscretePMFEntropy

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- **Non-vacuity of `polymatroidCone` and strict cone separation**: on `Fin 3`, there exists a
polymatroid rank function `h ∈ polymatroidCone (Fin 3)` with `0 < h Finset.univ` lying outside
`positivePolymatroidCone (Fin 3)`, as well as a joint probability mass function on `Fin 3 → Bool`
with strictly positive subset entropy in nats and bits. -/
theorem exists_polymatroidCone_witness :
    (∃ h ∈ polymatroidCone (Fin 3), 0 < h Finset.univ ∧ h ∉ positivePolymatroidCone (Fin 3)) ∧
      (∃ p : PMF (∀ _ : Fin 3, Bool),
        0 < pmfSubsetEntropyReal p Finset.univ ∧ 0 < pmfSubsetEntropyBase p Finset.univ) := by
  refine ⟨?_, ?_⟩
  · let w : Finset (Fin 3) → ℝ :=
      fun S ↦ if S = Finset.univ then -1 else if S.card = 2 then 1 else 0
    let h : Finset (Fin 3) → ℝ := InformationTheory.polymatroidOfAtoms w
    let g : Finset (Fin 3) → ℝ :=
      fun A ↦ if A = ∅ then 0 else if A.card = 1 then 1 else 2
    have h_eq_g : ∀ A : Finset (Fin 3), h A = g A := by
      let wZ : Finset (Fin 3) → ℤ :=
        fun S ↦ if S = Finset.univ then -1 else if S.card = 2 then 1 else 0
      let gZ : Finset (Fin 3) → ℤ :=
        fun A ↦ if A = ∅ then 0 else if A.card = 1 then 1 else 2
      have hZ : ∀ A : Finset (Fin 3),
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (S ∩ A).Nonempty), wZ S) = gZ A := by
        decide
      intro A
      have hcast :
          ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ (S ∩ A).Nonempty), wZ S : ℤ) : ℝ) =
            (gZ A : ℝ) := by
        exact_mod_cast hZ A
      dsimp only [h]
      rw [InformationTheory.polymatroidOfAtoms_def, InformationTheory.entropyAtoms_def]
      convert hcast using 1
      · push_cast
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        dsimp only [w, wZ]
        split_ifs <;> norm_num
      · dsimp only [g, gZ]
        split_ifs <;> norm_num
    let φ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else 2
    have hg_card : ∀ A : Finset (Fin 3), g A = φ A.card := fun A ↦ by
      simp [g, φ, Finset.card_eq_zero]
    have hcard_le : ∀ A : Finset (Fin 3), A.card ≤ 3 := fun A ↦
      (Finset.card_le_univ A).trans_eq (Fintype.card_fin 3)
    have hrank_g : InformationTheory.IsPolymatroidRank g := by
      refine ⟨by simp [g], fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
      · rw [hg_card A, hg_card B]
        have hle := Finset.card_le_card hAB
        have hB := hcard_le B
        dsimp only [φ]
        split_ifs <;> first | linarith | (exfalso; omega)
      · have hsum : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
          Finset.card_union_add_card_inter A B
        have hA := hcard_le A
        have hB := hcard_le B
        have hU := hcard_le (A ∪ B)
        have hiA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
        have hiB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
        rw [hg_card (A ∪ B), hg_card (A ∩ B), hg_card A, hg_card B]
        dsimp only [φ]
        split_ifs <;> first | linarith | (exfalso; omega)
    have hrank_h : h ∈ polymatroidCone (Fin 3) := by
      have heq : h = g := funext h_eq_g
      rwa [mem_polymatroidCone_iff, heq]
    have hpos_val : 0 < h Finset.univ := by
      rw [h_eq_g]
      have hgu : g Finset.univ = 2 := by
        dsimp only [g]
        split_ifs with h1 h2
        · exact absurd h1 (by decide)
        · exact absurd h2 (by decide)
        · rfl
      linarith
    have hatom : InformationTheory.iMeasureAtom h Finset.univ = -1 := by
      simpa only [h, w, ↓reduceIte] using
        InformationTheory.iMeasureAtom_polymatroidOfAtoms w (Finset.univ_nonempty (α := Fin 3))
    refine ⟨h, hrank_h, hpos_val, fun hpos ↦ ?_⟩
    linarith [hpos.atom_nonneg (Finset.univ_nonempty (α := Fin 3))]
  · let p : PMF (∀ _ : Fin 3, Bool) := PMF.pi (fun _ : Fin 3 ↦ PMF.uniformFintype Bool)
    have hbase : pmfSubsetEntropyBase p Finset.univ = 3 := by
      rw [pmfSubsetEntropyBase_pi]
      have hbit : InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
        rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
          (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
          Fintype.card_bool]
        simp only [Nat.cast_ofNat]
        exact div_self (Real.log_pos (by norm_num)).ne'
      simp only [hbit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      norm_num
    have hreal : pmfSubsetEntropyReal p Finset.univ = 3 * Real.log 2 := by
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have h := congrArg (· * Real.log 2) hbase
      rwa [pmfSubsetEntropyBase_def, div_mul_cancel₀ _ hlog2] at h
    refine ⟨p, ?_, ?_⟩
    · rw [hreal]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    · rw [hbase]
      norm_num

/-- **Non-vacuity of `positivePolymatroidCone`**: on `Fin 3`, there exists a positive polymatroid
`h ∈ positivePolymatroidCone (Fin 3)` with strictly positive total value `0 < h Finset.univ`. -/
theorem exists_positivePolymatroidCone_witness :
    ∃ h ∈ positivePolymatroidCone (Fin 3), 0 < h Finset.univ :=
  InformationTheory.exists_fin_three_positive_and_nonpositive_polymatroid.1

/-- **Semi-graphoid contraction $1$-approximation**: over `polymatroidCone V`, the antecedent set
`{(A, B, ∅), (A, C, B)}` $1$-approximately implies `(A, C, ∅)`. -/
theorem semigraphoid_contraction_approxImpliesWith {V : Type*} [DecidableEq V]
    (A B C : Finset V) :
    ApproxImpliesWith (polymatroidCone V) 1 {(A, B, ∅), (A, C, B)} (A, C, ∅) := by
  intro h hh
  rw [one_mul]
  by_cases heq : (A, B, (∅ : Finset V)) = (A, C, B)
  · have hBC : B = C := (Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp heq).2 |>.1
    have hB0 : B = ∅ :=
      ((Prod.mk.injEq _ _ _ _).mp ((Prod.mk.injEq _ _ _ _).mp heq).2 |>.2).symm
    subst hBC
    subst hB0
    simp
  · rw [ciSetEval_insert h (by simp [heq]), ciSetEval_singleton]
    have hchain : ciEval h (A, B, ∅) + ciEval h (A, C, B) = ciEval h (A, B ∪ C, ∅) := by
      have hu : B ∪ (∅ : Finset V) = B := Finset.union_empty B
      rw [ciEval_union_right h A B C ∅, hu]
    rw [hchain]
    exact ciEval_le_of_subset hh Finset.Subset.rfl Finset.subset_union_right
      Finset.Subset.rfl (Finset.empty_subset _)

/-- **Non-vacuity of exact and approximate implication**: on `Fin 3`, there exist a finite CI set
`S` and target triple `τ` admitting both exact implication and $1$-approximate implication over
`polymatroidCone (Fin 3)`, together with polymatroids where `ciEval h τ > 0` and where
`ciSetEval h S = 0`. -/
theorem exists_exactImplies_and_approxImplies :
    ∃ (S : Finset (CITriple (Fin 3))) (τ : CITriple (Fin 3)),
      ExactImplies (polymatroidCone (Fin 3)) S τ ∧
      ApproxImpliesWith (polymatroidCone (Fin 3)) 1 S τ ∧
      ApproxImplies (polymatroidCone (Fin 3)) S τ ∧
      (∃ h ∈ polymatroidCone (Fin 3), 0 < ciEval h τ) ∧
      (∃ h ∈ polymatroidCone (Fin 3), ciSetEval h S = 0 ∧ ciEval h τ = 0) := by
  let S : Finset (CITriple (Fin 3)) := {({0}, {1}, ∅), ({0}, {2}, {1})}
  let τ : CITriple (Fin 3) := ({0}, {2}, ∅)
  have h1 : ApproxImpliesWith (polymatroidCone (Fin 3)) 1 S τ :=
    semigraphoid_contraction_approxImpliesWith {0} {1} {2}
  have hex : ExactImplies (polymatroidCone (Fin 3)) S τ :=
    approxImpliesWith_imp_exactImplies (Set.Subset.refl _) h1
  have hai : ApproxImplies (polymatroidCone (Fin 3)) S τ :=
    approxImplies_of_approxImpliesWith zero_le_one h1
  let w : Finset (Fin 3) → ℝ := fun U ↦ if U = Finset.univ then 1 else 0
  let hcopy : Finset (Fin 3) → ℝ := InformationTheory.polymatroidOfAtoms w
  have hhcopy_mem : hcopy ∈ polymatroidCone (Fin 3) :=
    positivePolymatroidCone_subset_polymatroidCone (Fin 3)
      (polymatroidOfAtoms_mem_positivePolymatroidCone fun _ _ ↦ by
        dsimp only [w]; split_ifs <;> norm_num)
  have hhcopy_pos : 0 < ciEval hcopy τ := by
    rw [ciEval_polymatroidOfAtoms]
    have hmem : (Finset.univ : Finset (Fin 3)) ∈ ciIMeasureSet τ := by
      rw [mem_ciIMeasureSet_iff]
      refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, Finset.disjoint_empty_right _⟩
    have hle : (1 : ℝ) ≤ ∑ A ∈ ciIMeasureSet τ, w A := by
      have hterm : w Finset.univ = 1 := by simp [w]
      rw [← hterm]
      exact Finset.single_le_sum (f := w) (fun _ _ ↦ by dsimp only [w]; split_ifs <;> norm_num) hmem
    linarith
  have hzero_mem : (fun _ : Finset (Fin 3) ↦ (0 : ℝ)) ∈ polymatroidCone (Fin 3) :=
    zero_mem_polymatroidCone (Fin 3)
  have hzero_S : ciSetEval (fun _ : Finset (Fin 3) ↦ (0 : ℝ)) S = 0 := by
    simp [ciSetEval_def, ciEval_apply]
  refine ⟨S, τ, hex, h1, hai, ⟨hcopy, hhcopy_mem, hhcopy_pos⟩,
    ⟨fun _ ↦ 0, hzero_mem, hzero_S, hex _ hzero_mem hzero_S⟩⟩

end Witnesses

end Papers.arxiv_2310_13942

end
