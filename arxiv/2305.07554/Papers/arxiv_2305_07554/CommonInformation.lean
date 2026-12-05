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

public import PaperLib.InformationTheory.MutualInformation.PartialInformation.CommonInfo
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2305_07554.InformationQuantities

/-!
# Gács–Körner Common Information, Discernible Subsets, and Logarithmically Decomposable Quantities

Formalizes Sections IV.B and IV.C of *A Logarithmic Decomposition for Information*
(`arXiv:2305.07554v1`):
- Partition lattice embedding of `Setoid Ω` into $\mathcal{P}(\Delta(\Omega))$, discernible
  subsets (`IsDiscernible`), `discernibleSetoid`, and `maxDiscernible` (Definition 18).
- Support-restricted content and discernibility (`supportPMF`, `supportVarContent`,
  `supportInterVarContent`, `restrictToSupport`, `IsSupportDiscernible`, `supportMaxDiscernible`).
- Gács–Körner common information $C_{\mathrm{GK}}(X_K)$ for nonempty $K$ on `p.support`
  (Definition 16), Theorem 17 and Remark 19 (support-restricted and full-support forms),
  equivalence with `InformationTheory.gacsKornerCommonInfo`, `diagonalBoolPMF` counterexample,
  and Figure 4.
- Logarithmically decomposable variable quantities (`VariableQuantity`, `IsLogDecomposable`,
  Definitions 20 & 21) for joint entropy, co-information, and Gács–Körner common information
  (with a single $p$-independent $f^*$ across all full-support distributions).

## Main declarations

- Partition lattice & discernibility: `setoidContent_subset_iff_le`, `setoidContent_inf`,
  `exists_comp_eq_iff_varContent_subset`, `IsDiscernible`, `discernibleSetoid`, `maxDiscernible`,
  `maxDiscernible_unique`.
- Support restriction: `supportPMF`, `supportVarContent`, `supportInterVarContent`,
  `restrictToSupport`, `IsSupportDiscernible`, `supportMaxDiscernible`,
  `supportMaxDiscernible_eq_maxDiscernible_of_pos`, `interiorLossSet_map_subtype_support`.
- Gács–Körner common information: `gacsKornerSetoid`, `gacsKornerVar`, `gacsKornerCommonInfo`,
  `supportVarContent_gacsKornerVar_eq_supportMaxDiscernible`,
  `varContent_gacsKornerVar_eq_maxDiscernible`,
  `gacsKornerCommonInfo_eq_interiorLossSet_supportMaxDiscernible`,
  `gacsKornerCommonInfo_eq_interiorLossSet_maxDiscernible`,
  `pmfShannonEntropyReal_le_gacsKornerCommonInfo`,
  `gacsKornerCommonInfo_eq_informationTheory_gacsKornerCommonInfo`,
  `gacsKornerCommonInfo_le_pmfMutualInfoReal`.
- Counterexample, Figure 4 & Section IV.C: `diagonalBoolPMF`,
  `counterexample_theorem17_diagonalBoolPMF`, `fig4VarX`, `fig4VarY`, `fig4VarZ`,
  `fig4_gacsKornerCommonInfo_eq`, `VariableQuantity`, `IsLogDecomposable`,
  `isLogDecomposable_jointSubsetEntropy`, `isLogDecomposable_coInformation`,
  `isLogDecomposable_gacsKornerCommonInfo`, `isLogDecomposable_gacsKornerCommonInfo_of_pos`,
  `gacsKornerCommonInfo_logDecomposable_formula_of_pos`.

## Source correspondence (`main.tex`, `arXiv:2305.07554v1`)

- Definition 16 (lines 576–582, eq. 20): `gacsKornerSetoid`, `gacsKornerVar`,
  `gacsKornerCommonInfo`, `pmfShannonEntropyReal_le_gacsKornerCommonInfo`,
  `gacsKornerCommonInfo_eq_informationTheory_gacsKornerCommonInfo`.
- Theorem 17 (`\label{THM_gacs_korner}`, lines 586–589, proof lines 1106–1124, eq. 45):
  `setoidContent_subset_iff_le`, `discernibleSetoid_support_interVarContent_eq_gacsKornerSetoid`,
  `discernibleSetoid_interVarContent_eq_ker_gacsKornerVar`,
  `supportVarContent_gacsKornerVar_eq_supportMaxDiscernible`,
  `varContent_gacsKornerVar_eq_maxDiscernible`,
  `supportVarContent_subset_supportMaxDiscernible_of_commonCoarsening`,
  `varContent_subset_maxDiscernible_of_commonCoarsening`.
- Definition 18 (lines 594–598): `IsDiscernible`, `discernibleSetoid`, `maxDiscernible`,
  `IsSupportDiscernible`, `supportMaxDiscernible`.
- Remark 19 (lines 602–604): `gacsKornerCommonInfo_eq_interiorLossSet_supportMaxDiscernible`,
  `gacsKornerCommonInfo_eq_interiorLossSet_maxDiscernible`,
  `counterexample_theorem17_diagonalBoolPMF`.
- Figure 4 (`\label{FIGURE_triangles_intersect}`, lines 612–700): `fig4VarX`, `fig4VarY`,
  `fig4_content_inter`, `fig4_maxDiscernible_inter`, `fig4_maxDiscernible_ssubset_inter`,
  `fig4_gacsKornerCommonInfo_eq`.
- Definitions 20 & 21 (lines 706–736, eq. 21): `VariableQuantity`, `contentFamilyMap`,
  `IsLogDecomposable`, `isLogDecomposable_jointSubsetEntropy`, `isLogDecomposable_coInformation`,
  `isLogDecomposable_gacsKornerCommonInfo`, `isLogDecomposable_gacsKornerCommonInfo_of_pos`,
  `gacsKornerCommonInfo_logDecomposable_formula_of_pos`.

## Formalization notes

In `arXiv:2305.07554v1` Section IV.B (lines 576–604, proof lines 1106–1124):
- Definition 16 assumes $K \neq \varnothing$ and almost-sure equality $f_i(X_i) = Z$ on
  `p.support`, whereas Theorem 17 and Remark 19 omit explicit full-support
  ($\forall \omega,\, 0 < p(\omega)$) and nonemptiness ($K \neq \varnothing$) hypotheses.
- On `diagonalBoolPMF` (`p(0,0) = p(1,1) = 1/2`, `p(0,1) = p(1,0) = 0`) with `![fst, snd]`,
  $C_{\mathrm{GK}} = \log 2$ (`diagonalBoolPMF_gacsKornerCommonInfo`) whereas
  $\Dis(\content(\mathrm{fst}) \cap \content(\mathrm{snd})) = \varnothing$
  (`diagonalBoolPMF_maxDiscernible_interVarContent_eq_empty`), refuting unguarded Theorem 17 /
  Remark 19 (`counterexample_theorem17_diagonalBoolPMF`).
- Accordingly, `gacsKornerSetoid`, `gacsKornerVar`, and `gacsKornerCommonInfo` are defined on
  `p.support` with `hK : K.Nonempty` (matching `InformationTheory.gacsKornerCommonInfo`),
  Theorem 17 / Remark 19 hold unconditionally via `supportMaxDiscernible` and under full support
  via `maxDiscernible`, and Section IV.C establishes both unconditional and $p$-independent
  full-support logarithmic decomposability.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_07554

open scoped BigOperators ENNReal NNReal
open MeasureTheory InformationTheory PaperLib
open PaperLib.InformationTheory (detRefines detRefines_iff le_gacsKornerCommonInfo_of_detRefines)

/-! ### Section IV.B (Part 1): Partition Lattice Embedding and Coarsenings -/

section PartitionLattice

variable {Ω α β γ : Type*}

private lemma setoidContent_congr_decidable [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω)
    (inst₁ inst₂ : DecidableRel r.r) :
    @setoidContent Ω _ _ r inst₁ = @setoidContent Ω _ _ r inst₂ := by
  ext S; rw [@mem_setoidContent_iff Ω _ _ r inst₁, @mem_setoidContent_iff Ω _ _ r inst₂]

/-- **Order-reversing embedding of the partition lattice into $\mathcal{P}(\Delta(\Omega))$**:
for $r_1, r_2 : \mathrm{Setoid}\,\Omega$,
  $\content(r_2) \subseteq \content(r_1) \iff r_1 \le r_2$. -/
theorem setoidContent_subset_iff_le [Fintype Ω] [DecidableEq Ω]
    (r₁ r₂ : Setoid Ω) [DecidableRel r₁.r] [DecidableRel r₂.r] :
    setoidContent r₂ ⊆ setoidContent r₁ ↔ r₁ ≤ r₂ := by
  constructor
  · intro hsub ω₁ ω₂ h₁; by_contra h₂
    exact (pair_mem_setoidContent_iff r₁ ω₁ ω₂).mp
      (hsub ((pair_mem_setoidContent_iff r₂ ω₁ ω₂).mpr h₂)) h₁
  · intro hle S hS
    rcases (mem_setoidContent_iff r₂).mp hS with ⟨ω₁, hω₁, ω₂, hω₂, hnot₂⟩
    exact (mem_setoidContent_iff r₁).mpr ⟨ω₁, hω₁, ω₂, hω₂, fun h₁ ↦ hnot₂ (hle h₁)⟩

/-- Two partitions $r_1, r_2 : \mathrm{Setoid}\,\Omega$ have equal content iff $r_1 = r_2$. -/
theorem setoidContent_eq_iff [Fintype Ω] [DecidableEq Ω]
    (r₁ r₂ : Setoid Ω) [DecidableRel r₁.r] [DecidableRel r₂.r] :
    setoidContent r₁ = setoidContent r₂ ↔ r₁ = r₂ := by
  constructor
  · intro hEq
    exact le_antisymm ((setoidContent_subset_iff_le r₁ r₂).mp hEq.symm.subset)
      ((setoidContent_subset_iff_le r₂ r₁).mp hEq.subset)
  · rintro rfl; exact setoidContent_congr_decidable r₁ _ _

/-- The content of the trivial (coarsest) partition $\top : \mathrm{Setoid}\,\Omega$ is empty. -/
@[simp]
theorem setoidContent_top [Fintype Ω] [DecidableEq Ω] [DecidableRel (⊤ : Setoid Ω).r] :
    setoidContent (⊤ : Setoid Ω) = ∅ := by
  ext S; simp [mem_setoidContent_iff]

/-- **Content of a meet of partitions**: $\content(r_1 \sqcap r_2) = \content(r_1) \cup
\content(r_2)$. -/
@[simp]
theorem setoidContent_inf [Fintype Ω] [DecidableEq Ω]
    (r₁ r₂ : Setoid Ω) [DecidableRel r₁.r] [DecidableRel r₂.r]
    [DecidableRel (r₁ ⊓ r₂).r] :
    setoidContent (r₁ ⊓ r₂) = setoidContent r₁ ∪ setoidContent r₂ := by
  ext S; simp only [Finset.mem_union, mem_setoidContent_iff]
  constructor
  · rintro ⟨ω₁, hω₁, ω₂, hω₂, hnot⟩
    by_cases h₁ : r₁.r ω₁ ω₂
    · exact Or.inr ⟨ω₁, hω₁, ω₂, hω₂, fun h₂ ↦ hnot ⟨h₁, h₂⟩⟩
    · exact Or.inl ⟨ω₁, hω₁, ω₂, hω₂, h₁⟩
  · rintro (⟨ω₁, hω₁, ω₂, hω₂, h₁⟩ | ⟨ω₁, hω₁, ω₂, hω₂, h₂⟩)
    · exact ⟨ω₁, hω₁, ω₂, hω₂, fun h ↦ h₁ h.1⟩
    · exact ⟨ω₁, hω₁, ω₂, hω₂, fun h ↦ h₂ h.2⟩

/-- **Content of an arbitrary infimum of partitions**: $S \in \content(\inf A)$ iff
$\exists r \in A,\, S \in \content(r)$. -/
theorem mem_setoidContent_sInf_iff [Fintype Ω] [DecidableEq Ω]
    (A : Set (Setoid Ω)) [DecidableRel (sInf A).r] {S : Finset Ω} :
    S ∈ setoidContent (sInf A) ↔
      ∃ r ∈ A, S ∈ @setoidContent Ω _ _ r (Classical.decRel r.r) := by
  rw [mem_setoidContent_iff]
  simp only [Setoid.sInf_iff, not_forall, @mem_setoidContent_iff Ω _ _ _ (Classical.decRel _)]
  exact ⟨fun ⟨ω₁, h₁, ω₂, h₂, r, hrA, hnot⟩ ↦ ⟨r, hrA, ω₁, h₁, ω₂, h₂, hnot⟩,
    fun ⟨r, hrA, ω₁, h₁, ω₂, h₂, hnot⟩ ↦ ⟨ω₁, h₁, ω₂, h₂, r, hrA, hnot⟩⟩

/-- $\content(Z) \subseteq \content(X) \iff \mathrm{Setoid.ker}\,X \le \mathrm{Setoid.ker}\,Z$. -/
theorem varContent_subset_iff_ker_le [Fintype Ω] [DecidableEq Ω] [DecidableEq α] [DecidableEq γ]
    (X : Ω → α) (Z : Ω → γ) :
    varContent Z ⊆ varContent X ↔ Setoid.ker X ≤ Setoid.ker Z :=
  setoidContent_subset_iff_le (Setoid.ker X) (Setoid.ker Z)

/-- Post-composition by any function $f : \alpha \to \gamma$ shrinks variable content:
$\content(f \circ X) \subseteq \content(X)$. -/
theorem varContent_comp_subset [Fintype Ω] [DecidableEq Ω] [DecidableEq α] [DecidableEq γ]
    (X : Ω → α) (f : α → γ) :
    varContent (f ∘ X) ⊆ varContent X := by
  rw [varContent_subset_iff_ker_le]; exact fun _ _ hX ↦ congrArg f hX

/-- **Functional coarsening characterization of content inclusion**: on a nonempty finite outcome
space $\Omega$, $(\exists f,\, f \circ X = Z) \iff \content(Z) \subseteq \content(X)$. -/
theorem exists_comp_eq_iff_varContent_subset [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    [DecidableEq α] [DecidableEq γ] (X : Ω → α) (Z : Ω → γ) :
    (∃ f : α → γ, f ∘ X = Z) ↔ varContent Z ⊆ varContent X := by
  constructor
  · rintro ⟨f, rfl⟩; exact varContent_comp_subset X f
  · intro hsub
    have hker : Setoid.ker X ≤ Setoid.ker Z := (varContent_subset_iff_ker_le X Z).mp hsub
    let ω₀ : Ω := Classical.arbitrary Ω
    classical
    refine ⟨fun y ↦ if h : ∃ ω, X ω = y then Z (Classical.choose h) else Z ω₀, ?_⟩
    ext ω
    have hex : ∃ ω', X ω' = X ω := ⟨ω, rfl⟩
    dsimp [Function.comp]
    rw [dite_eq_left hex]
    exact hker (Classical.choose_spec hex)

/-- **Entropy monotonicity under content inclusion**: if $\content(Z) \subseteq \content(X)$, then
$H(Z) \le H(X)$ for every $p : \mathrm{PMF}\,\Omega$. -/
theorem pmfShannonEntropyReal_le_of_varContent_subset [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (p : PMF Ω) (X : Ω → α) (Z : Ω → γ) (hsub : varContent Z ⊆ varContent X) :
    pmfShannonEntropyReal (p.map Z) ≤ pmfShannonEntropyReal (p.map X) := by
  have : Nonempty Ω := p.support_nonempty.nonempty
  obtain ⟨f, rfl⟩ := (exists_comp_eq_iff_varContent_subset X Z).mpr hsub
  rw [← p.map_comp X f]
  exact pmfShannonEntropyReal_map_le (p.map X) f

end PartitionLattice

/-! ### Section IV.B (Part 2): Definition 18 — Discernible and Maximally Discernible Subsets -/

section DiscernibleSubsets

universe u
variable {Ω : Type u} {α : Type*}

/-- A subset $R \subseteq \Delta(\Omega)$ is **discernible** (Definition 18) if it is the content
$\content(r)$ of some partition $r : \mathrm{Setoid}\,\Omega$. -/
def IsDiscernible [Fintype Ω] [DecidableEq Ω] (R : Finset (Finset Ω)) : Prop :=
  ∃ r : Setoid Ω, @setoidContent Ω _ _ r (Classical.decRel r.r) = R

/-- Definitional unfolding of `IsDiscernible`. -/
lemma isDiscernible_def [Fintype Ω] [DecidableEq Ω] (R : Finset (Finset Ω)) :
    IsDiscernible R = (∃ r : Setoid Ω, @setoidContent Ω _ _ r (Classical.decRel r.r) = R) := rfl

/-- For any random variable $Z : \Omega \to \alpha$, $\content(Z)$ is discernible. -/
theorem isDiscernible_varContent [Fintype Ω] [DecidableEq Ω] [DecidableEq α] (Z : Ω → α) :
    IsDiscernible (varContent Z) :=
  ⟨Setoid.ker Z, setoidContent_congr_decidable (Setoid.ker Z) _ _⟩

/-- For any partition $r : \mathrm{Setoid}\,\Omega$, $\content(r)$ is discernible. -/
theorem isDiscernible_setoidContent [Fintype Ω] [DecidableEq Ω] (r : Setoid Ω)
    [DecidableRel r.r] :
    IsDiscernible (setoidContent r) :=
  ⟨r, setoidContent_congr_decidable r _ _⟩

/-- Characterization of discernible subsets via random variables $Z : \Omega \to \beta$. -/
theorem isDiscernible_iff_exists_varContent [Fintype Ω] [DecidableEq Ω]
    {R : Finset (Finset Ω)} :
    IsDiscernible R ↔ ∃ (β : Type u) (_ : DecidableEq β) (Z : Ω → β), varContent Z = R := by
  constructor
  · rintro ⟨r, rfl⟩
    let inst : DecidableRel r.r := Classical.decRel r.r
    exact ⟨Quotient r, inferInstance, Quotient.mk r,
      (@setoidContent_eq_varContent_quotient Ω _ _ r inst).symm⟩
  · rintro ⟨β, _, Z, rfl⟩; exact isDiscernible_varContent Z

/-- Every discernible subset is contained in $\Delta(\Omega)$. -/
theorem IsDiscernible.subset_outcomeComplex [Fintype Ω] [DecidableEq Ω]
    {R : Finset (Finset Ω)} (hR : IsDiscernible R) :
    R ⊆ outcomeComplex Ω := by
  rcases hR with ⟨r, rfl⟩
  exact @setoidContent_subset_outcomeComplex Ω _ _ r (Classical.decRel r.r)

/-- The empty subset $\varnothing \subseteq \Delta(\Omega)$ is discernible. -/
@[simp]
theorem IsDiscernible.empty [Fintype Ω] [DecidableEq Ω] :
    IsDiscernible (∅ : Finset (Finset Ω)) :=
  ⟨⊤, @setoidContent_top Ω _ _ (Classical.decRel _)⟩

/-- The union of two discernible subsets $R_1, R_2 \subseteq \Delta(\Omega)$ is discernible. -/
theorem IsDiscernible.union [Fintype Ω] [DecidableEq Ω]
    {R₁ R₂ : Finset (Finset Ω)} (h₁ : IsDiscernible R₁) (h₂ : IsDiscernible R₂) :
    IsDiscernible (R₁ ∪ R₂) := by
  rcases h₁ with ⟨r₁, rfl⟩; rcases h₂ with ⟨r₂, rfl⟩
  exact ⟨r₁ ⊓ r₂, @setoidContent_inf Ω _ _ r₁ r₂ (Classical.decRel r₁.r)
    (Classical.decRel r₂.r) (Classical.decRel (r₁ ⊓ r₂).r)⟩

/-- The **discernible partition** associated to $S \subseteq \Delta(\Omega)$: the meet of all
partitions $r : \mathrm{Setoid}\,\Omega$ with $\content(r) \subseteq S$. -/
def discernibleSetoid [Fintype Ω] [DecidableEq Ω] (S : Finset (Finset Ω)) : Setoid Ω :=
  sInf {r : Setoid Ω | @setoidContent Ω _ _ r (Classical.decRel r.r) ⊆ S}

/-- Definitional unfolding of `discernibleSetoid`. -/
lemma discernibleSetoid_def [Fintype Ω] [DecidableEq Ω] (S : Finset (Finset Ω)) :
    discernibleSetoid S =
      sInf {r : Setoid Ω | @setoidContent Ω _ _ r (Classical.decRel r.r) ⊆ S} := rfl

/-- The **maximally discernible subset** $\Dis(S) \subseteq S$ (Definition 18). -/
def maxDiscernible [Fintype Ω] [DecidableEq Ω] (S : Finset (Finset Ω)) : Finset (Finset Ω) :=
  @setoidContent Ω _ _ (discernibleSetoid S) (Classical.decRel (discernibleSetoid S).r)

/-- Definitional unfolding of `maxDiscernible`. -/
lemma maxDiscernible_def [Fintype Ω] [DecidableEq Ω] (S : Finset (Finset Ω)) :
    maxDiscernible S =
      @setoidContent Ω _ _ (discernibleSetoid S) (Classical.decRel (discernibleSetoid S).r) := rfl

/-- $B \in \Dis(S)$ if and only if $B \in R$ for some discernible subset $R \subseteq S$. -/
theorem mem_maxDiscernible_iff [Fintype Ω] [DecidableEq Ω] {S : Finset (Finset Ω)}
    {B : Finset Ω} :
    B ∈ maxDiscernible S ↔ ∃ R : Finset (Finset Ω), IsDiscernible R ∧ R ⊆ S ∧ B ∈ R := by
  let A : Set (Setoid Ω) := {r : Setoid Ω | @setoidContent Ω _ _ r (Classical.decRel r.r) ⊆ S}
  have hmem := @mem_setoidContent_sInf_iff Ω _ _ A (Classical.decRel (sInf A).r) B
  rw [maxDiscernible_def, discernibleSetoid_def, hmem]
  exact ⟨fun ⟨r, hrS, hBr⟩ ↦ ⟨@setoidContent Ω _ _ r (Classical.decRel r.r), ⟨r, rfl⟩, hrS, hBr⟩,
    fun ⟨_, ⟨r, rfl⟩, hrS, hBr⟩ ↦ ⟨r, hrS, hBr⟩⟩

/-- $\Dis(S)$ is discernible for every $S \subseteq \Delta(\Omega)$. -/
theorem isDiscernible_maxDiscernible [Fintype Ω] [DecidableEq Ω] (S : Finset (Finset Ω)) :
    IsDiscernible (maxDiscernible S) :=
  ⟨discernibleSetoid S, rfl⟩

/-- $\Dis(S) \subseteq S$ for every $S \subseteq \Delta(\Omega)$. -/
theorem maxDiscernible_subset [Fintype Ω] [DecidableEq Ω] (S : Finset (Finset Ω)) :
    maxDiscernible S ⊆ S := fun _ hB ↦
  let ⟨_, _, hRS, hBR⟩ := mem_maxDiscernible_iff.mp hB; hRS hBR

/-- **Maximality of $\Dis(S)$**: every discernible $R \subseteq S$ satisfies
$R \subseteq \Dis(S)$. -/
theorem subset_maxDiscernible_of_isDiscernible [Fintype Ω] [DecidableEq Ω]
    {R S : Finset (Finset Ω)} (hR : IsDiscernible R) (hRS : R ⊆ S) :
    R ⊆ maxDiscernible S :=
  fun _ hB ↦ mem_maxDiscernible_iff.mpr ⟨R, hR, hRS, hB⟩

/-- **Uniqueness of $\Dis(S)$**: any discernible $R \subseteq S$ containing all discernible
subsets of $S$ equals $\Dis(S)$. -/
theorem maxDiscernible_unique [Fintype Ω] [DecidableEq Ω]
    {R S : Finset (Finset Ω)} (hR : IsDiscernible R) (hRS : R ⊆ S)
    (hmax : ∀ R' : Finset (Finset Ω), IsDiscernible R' → R' ⊆ S → R' ⊆ R) :
    R = maxDiscernible S :=
  le_antisymm (subset_maxDiscernible_of_isDiscernible hR hRS)
    (hmax (maxDiscernible S) (isDiscernible_maxDiscernible S) (maxDiscernible_subset S))

/-- A subset $S \subseteq \Delta(\Omega)$ is discernible if and only if $\Dis(S) = S$. -/
@[simp]
theorem maxDiscernible_eq_self_iff [Fintype Ω] [DecidableEq Ω] {S : Finset (Finset Ω)} :
    maxDiscernible S = S ↔ IsDiscernible S :=
  ⟨fun h ↦ h ▸ isDiscernible_maxDiscernible S, fun hS ↦ le_antisymm (maxDiscernible_subset S)
    (subset_maxDiscernible_of_isDiscernible hS Finset.Subset.rfl)⟩

/-- $\Dis$ is monotone: if $S_1 \subseteq S_2$, then $\Dis(S_1) \subseteq \Dis(S_2)$. -/
theorem maxDiscernible_mono [Fintype Ω] [DecidableEq Ω] {S₁ S₂ : Finset (Finset Ω)}
    (h : S₁ ⊆ S₂) :
    maxDiscernible S₁ ⊆ maxDiscernible S₂ :=
  subset_maxDiscernible_of_isDiscernible (isDiscernible_maxDiscernible S₁)
    ((maxDiscernible_subset S₁).trans h)

/-- $\Dis$ is idempotent: $\Dis(\Dis(S)) = \Dis(S)$. -/
@[simp]
theorem maxDiscernible_idem [Fintype Ω] [DecidableEq Ω] (S : Finset (Finset Ω)) :
    maxDiscernible (maxDiscernible S) = maxDiscernible S :=
  maxDiscernible_eq_self_iff.mpr (isDiscernible_maxDiscernible S)

end DiscernibleSubsets

/-! ### Section IV.B (Part 2b): Support-Restriction Infrastructure on `p.support` -/

section SupportRestriction

universe u
variable {Ω : Type u} {I : Type*} {α : I → Type*} {β γ : Type*}

private lemma varContent_congr_decidable [Fintype Ω] [DecidableEq Ω] (X : Ω → γ)
    (inst₁ inst₂ : DecidableEq γ) :
    @varContent Ω γ _ _ inst₁ X = @varContent Ω γ _ _ inst₂ X := by
  ext S; rw [@mem_varContent_iff Ω γ _ _ inst₁ X, @mem_varContent_iff Ω γ _ _ inst₂ X]

private lemma pmfShannonEntropyReal_congr_fintype (h₁ h₂ : Fintype γ) (q : PMF γ) :
    @pmfShannonEntropyReal γ h₁ q = @pmfShannonEntropyReal γ h₂ q := by
  cases Subsingleton.elim h₁ h₂; rfl

private lemma setoidContent_congr_all (inst₁ inst₂ : Fintype Ω) (de₁ de₂ : DecidableEq Ω)
    (r : Setoid Ω) (d₁ d₂ : DecidableRel r.r) :
    @setoidContent Ω inst₁ de₁ r d₁ = @setoidContent Ω inst₂ de₂ r d₂ := by
  cases Subsingleton.elim inst₁ inst₂; cases Subsingleton.elim de₁ de₂
  exact setoidContent_congr_decidable r d₁ d₂

/-- Restriction of $p : \mathrm{PMF}\,\Omega$ to `p.support`. -/
def supportPMF (p : PMF Ω) : PMF p.support :=
  ⟨fun ω ↦ p ω.1, CompleteLattice.summable.hasSum_iff.2 <| by
    rw [tsum_subtype_eq_of_support_subset (f := p) (s := p.support) Set.Subset.rfl, p.tsum_coe]⟩

/-- Pointwise evaluation of `supportPMF p`. -/
@[simp] lemma supportPMF_apply (p : PMF Ω) (ω : p.support) : supportPMF p ω = p ω.1 := rfl

/-- Every element of `p.support` has strictly positive probability under `supportPMF p`. -/
lemma supportPMF_pos (p : PMF Ω) (ω : p.support) : 0 < supportPMF p ω :=
  (p.apply_pos_iff ω.1).2 ω.2

/-- Membership in `p.support` is equivalent to $0 < p(\omega)$. -/
lemma mem_support_iff_pos (p : PMF Ω) (ω : Ω) : ω ∈ p.support ↔ 0 < p ω :=
  (p.apply_pos_iff ω).symm

/-- Pushing forward $p$ along $Z$ equals pushing forward `supportPMF p` along `Z ∘ Subtype.val`. -/
theorem map_eq_supportPMF_map (p : PMF Ω) (Z : Ω → γ) :
    p.map Z = (supportPMF p).map (fun ω : p.support ↦ Z ω.1) := by
  classical
  ext z; rw [PMF.map_apply, PMF.map_apply]; simp_rw [supportPMF_apply]
  exact (tsum_subtype_eq_of_support_subset (f := fun ω : Ω ↦ if z = Z ω then p ω else 0)
    (s := p.support) fun ω hω hp0 ↦ hω (by simp [hp0])).symm

/-- Support-restricted variable content $\content_p(X) = \{S \in \content(X) : S \subseteq
\mathrm{supp}(p)\}$. -/
def supportVarContent [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    (p : PMF Ω) (X : Ω → γ) : Finset (Finset Ω) := by
  classical exact (varContent X).filter fun S ↦ ∀ ω ∈ S, ω ∈ p.support

/-- Definitional unfolding of `supportVarContent`. -/
lemma supportVarContent_def [Fintype Ω] [DecidableEq Ω] [DecidableEq γ] (p : PMF Ω) (X : Ω → γ) :
    supportVarContent p X =
      by classical exact (varContent X).filter fun S ↦ ∀ ω ∈ S, ω ∈ p.support := rfl

/-- Membership in `supportVarContent p X`. -/
@[simp, grind =]
lemma mem_supportVarContent_iff [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    (p : PMF Ω) (X : Ω → γ) {S : Finset Ω} :
    S ∈ supportVarContent p X ↔ S ∈ varContent X ∧ ∀ ω ∈ S, ω ∈ p.support := by
  classical
  rw [supportVarContent_def, Finset.mem_filter]

/-- Under full support ($\forall \omega,\, 0 < p(\omega)$), `supportVarContent p X =
varContent X`. -/
theorem supportVarContent_eq_varContent_of_pos [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    (p : PMF Ω) (hp : ∀ ω, 0 < p ω) (X : Ω → γ) :
    supportVarContent p X = varContent X := by
  ext S; rw [mem_supportVarContent_iff, and_iff_left_iff_imp]
  exact fun _ ω _ ↦ (mem_support_iff_pos p ω).mpr (hp ω)

/-- Support-restricted variable content as the subtype-inclusion image of `varContent` on
`p.support`. -/
theorem supportVarContent_eq_map_varContent_subtype [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    (p : PMF Ω) [Fintype p.support] [DecidableEq p.support] (X : Ω → γ) :
    supportVarContent p X =
      (varContent (fun ω : p.support ↦ X ω.1)).map
        ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩ := by
  classical
  ext S; rw [mem_supportVarContent_iff, Finset.mem_map]
  constructor
  · rintro ⟨hSX, hsupp⟩
    refine ⟨S.subtype (· ∈ p.support), ?_, Finset.subtype_map_of_mem hsupp⟩
    rcases mem_varContent_iff.mp hSX with ⟨ω₁, h₁, ω₂, h₂, hne⟩
    exact mem_varContent_iff.mpr ⟨⟨ω₁, hsupp ω₁ h₁⟩, Finset.mem_subtype.mpr h₁,
      ⟨ω₂, hsupp ω₂ h₂⟩, Finset.mem_subtype.mpr h₂, hne⟩
  · rintro ⟨T, hT, rfl⟩
    rcases mem_varContent_iff.mp hT with ⟨x₁, h₁, x₂, h₂, hne⟩
    refine ⟨mem_varContent_iff.mpr
        ⟨x₁.1, Finset.mem_map.mpr ⟨x₁, h₁, rfl⟩, x₂.1, Finset.mem_map.mpr ⟨x₂, h₂, rfl⟩, hne⟩,
      fun ω hω ↦ let ⟨x, _, hx⟩ := Finset.mem_map.mp hω; hx ▸ x.2⟩

/-- Support-restricted intersection content $\bigcap_{i \in K} \content_p(X_i)$. -/
def supportInterVarContent [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) : Finset (Finset Ω) := by
  classical exact (interVarContent X K).filter fun S ↦ ∀ ω ∈ S, ω ∈ p.support

/-- Definitional unfolding of `supportInterVarContent`. -/
lemma supportInterVarContent_def [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) :
    supportInterVarContent p X K =
      by classical exact (interVarContent X K).filter fun S ↦ ∀ ω ∈ S, ω ∈ p.support := rfl

/-- Membership in `supportInterVarContent p X K`. -/
@[simp, grind =]
lemma mem_supportInterVarContent_iff [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) {S : Finset Ω} :
    S ∈ supportInterVarContent p X K ↔ S ∈ interVarContent X K ∧ ∀ ω ∈ S, ω ∈ p.support := by
  classical
  rw [supportInterVarContent_def, Finset.mem_filter]

/-- Under full support ($\forall \omega,\, 0 < p(\omega)$), `supportInterVarContent p X K =
interVarContent X K`. -/
theorem supportInterVarContent_eq_interVarContent_of_pos [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) (hp : ∀ ω, 0 < p ω)
    (X : ∀ i : I, Ω → α i) (K : Finset I) :
    supportInterVarContent p X K = interVarContent X K := by
  ext S; rw [mem_supportInterVarContent_iff, and_iff_left_iff_imp]
  exact fun _ ω _ ↦ (mem_support_iff_pos p ω).mpr (hp ω)

/-- Restriction of $S \subseteq \Delta(\Omega)$ to simplices supported on `p.support`. -/
def restrictToSupport [Fintype Ω] [DecidableEq Ω] (p : PMF Ω)
    (S : Finset (Finset Ω)) : Finset (Finset p.support) := by
  classical
  exact (outcomeComplex p.support).filter fun T ↦
    T.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ S

/-- Definitional unfolding of `restrictToSupport`. -/
lemma restrictToSupport_def [Fintype Ω] [DecidableEq Ω] (p : PMF Ω) (S : Finset (Finset Ω)) :
    restrictToSupport p S = (by
      classical
      exact (outcomeComplex p.support).filter fun T ↦
        T.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ S) := rfl

/-- Membership in `restrictToSupport p S`. -/
@[simp, grind =]
lemma mem_restrictToSupport_iff [Fintype Ω] [DecidableEq Ω] (p : PMF Ω)
    (S : Finset (Finset Ω)) {T : Finset p.support} :
    T ∈ restrictToSupport p S ↔
      T.Nonempty ∧ T.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ S := by
  classical
  rw [restrictToSupport_def, Finset.mem_filter, mem_outcomeComplex_iff]

private lemma restrictToSupport_interVarContent_eq [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) [Fintype p.support] [DecidableEq p.support]
    (X : ∀ i : I, Ω → α i) (K : Finset I) :
    restrictToSupport p (interVarContent X K) =
      interVarContent (fun i (ω : p.support) ↦ X i ω.1) K := by
  ext T
  rw [mem_restrictToSupport_iff, mem_interVarContent_iff, mem_interVarContent_iff,
    mem_outcomeComplex_iff, mem_outcomeComplex_iff]
  simp only [mem_varContent_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hT, _, h⟩
    refine ⟨hT, fun i hi ↦ ?_⟩
    rcases h i hi with ⟨_, ⟨x₁, h₁, rfl⟩, _, ⟨x₂, h₂, rfl⟩, hne⟩; exact ⟨x₁, h₁, x₂, h₂, hne⟩
  · rintro ⟨hT, h⟩
    refine ⟨hT, Finset.Nonempty.map (f := ⟨Subtype.val, Subtype.val_injective⟩) hT, fun i hi ↦ ?_⟩
    rcases h i hi with ⟨x₁, h₁, x₂, h₂, hne⟩
    exact ⟨x₁.1, ⟨x₁, h₁, rfl⟩, x₂.1, ⟨x₂, h₂, rfl⟩, hne⟩

/-- A collection $R \subseteq \Delta(\Omega)$ is **support-discernible** with respect to $p$ if
it is the image of $\content(r)$ for some $r : \mathrm{Setoid}\,p.\mathrm{support}$. -/
def IsSupportDiscernible [Fintype Ω] [DecidableEq Ω] (p : PMF Ω)
    (R : Finset (Finset Ω)) : Prop := by
  classical
  exact ∃ r : Setoid p.support,
    (@setoidContent p.support _ _ r (Classical.decRel r.r)).map
      ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩ = R

/-- Definitional unfolding of `IsSupportDiscernible`. -/
lemma isSupportDiscernible_def [Fintype Ω] [DecidableEq Ω] (p : PMF Ω) (R : Finset (Finset Ω)) :
    IsSupportDiscernible p R = (by
      classical
      exact ∃ r : Setoid p.support,
        (@setoidContent p.support _ _ r (Classical.decRel r.r)).map
          ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩ = R) := rfl

/-- For every $Z : \Omega \to \gamma$, `supportVarContent p Z` is support-discernible. -/
theorem isSupportDiscernible_supportVarContent [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    (p : PMF Ω) (Z : Ω → γ) :
    IsSupportDiscernible p (supportVarContent p Z) := by
  classical
  refine ⟨Setoid.ker (fun ω : p.support ↦ Z ω.1), ?_⟩
  rw [supportVarContent_eq_map_varContent_subtype p Z]
  congr 1; exact setoidContent_congr_decidable _ _ _

/-- Characterization of `IsSupportDiscernible p R` via support-restricted contents of random
variables $Z : \Omega \to \beta$. -/
theorem isSupportDiscernible_iff_exists_supportVarContent [Fintype Ω] [DecidableEq Ω]
    (p : PMF Ω) {R : Finset (Finset Ω)} :
    IsSupportDiscernible p R ↔
      ∃ (β : Type u) (_ : DecidableEq β) (Z : Ω → β), supportVarContent p Z = R := by
  classical
  constructor
  · rintro ⟨r, rfl⟩
    let ω₀ : p.support := ⟨p.support_nonempty.some, p.support_nonempty.some_mem⟩
    let Z : Ω → Quotient r := fun ω ↦
      if h : ω ∈ p.support then Quotient.mk r ⟨ω, h⟩ else Quotient.mk r ω₀
    refine ⟨Quotient r, inferInstance, Z, ?_⟩
    rw [supportVarContent_eq_map_varContent_subtype p Z]; congr 1
    have hZeq : (fun ω : p.support ↦ Z ω.1) = Quotient.mk r := by
      ext ω; dsimp [Z]; split_ifs with h <;> [rfl; exact (h ω.2).elim]
    rw [hZeq, ← setoidContent_eq_varContent_quotient r]
  · rintro ⟨β, _, Z, rfl⟩; exact isSupportDiscernible_supportVarContent p Z

/-- The **support-restricted maximally discernible subset** $\Dis_p(S) \subseteq S$. -/
def supportMaxDiscernible [Fintype Ω] [DecidableEq Ω] (p : PMF Ω)
    (S : Finset (Finset Ω)) : Finset (Finset Ω) := by
  classical
  exact (maxDiscernible (restrictToSupport p S)).map
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩

/-- Definitional unfolding of `supportMaxDiscernible`. -/
lemma supportMaxDiscernible_def [Fintype Ω] [DecidableEq Ω] (p : PMF Ω) (S : Finset (Finset Ω)) :
    supportMaxDiscernible p S = (by
      classical
      exact (maxDiscernible (restrictToSupport p S)).map
        ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩) := rfl

/-- `supportMaxDiscernible p S` is support-discernible. -/
theorem isSupportDiscernible_supportMaxDiscernible [Fintype Ω] [DecidableEq Ω]
    (p : PMF Ω) (S : Finset (Finset Ω)) :
    IsSupportDiscernible p (supportMaxDiscernible p S) := by
  classical
  rw [isSupportDiscernible_def, supportMaxDiscernible_def]
  refine ⟨discernibleSetoid (restrictToSupport p S), ?_⟩
  rw [maxDiscernible_def]

/-- `supportMaxDiscernible p S` is a subset of $S$. -/
theorem supportMaxDiscernible_subset [Fintype Ω] [DecidableEq Ω]
    (p : PMF Ω) (S : Finset (Finset Ω)) :
    supportMaxDiscernible p S ⊆ S := by
  classical
  intro B hB
  rcases (by rwa [supportMaxDiscernible_def, Finset.mem_map] at hB :
    ∃ T ∈ maxDiscernible (restrictToSupport p S), _) with ⟨T, hT, rfl⟩
  exact (mem_restrictToSupport_iff p S).mp (maxDiscernible_subset _ hT) |>.2

/-- Every support-discernible subset $R \subseteq S$ is contained in `supportMaxDiscernible p S`. -/
theorem subset_supportMaxDiscernible_of_isSupportDiscernible [Fintype Ω] [DecidableEq Ω]
    (p : PMF Ω) {R S : Finset (Finset Ω)} (hR : IsSupportDiscernible p R) (hRS : R ⊆ S) :
    R ⊆ supportMaxDiscernible p S := by
  classical
  rw [isSupportDiscernible_def] at hR; rcases hR with ⟨r, rfl⟩
  have hmax := subset_maxDiscernible_of_isDiscernible (isDiscernible_setoidContent r)
    (fun T hT ↦ (mem_restrictToSupport_iff p S).mpr
      ⟨mem_outcomeComplex_iff.mp (setoidContent_subset_outcomeComplex r hT),
        hRS (Finset.mem_map.mpr ⟨T, hT, rfl⟩)⟩)
  intro B hB; rcases Finset.mem_map.mp hB with ⟨T, hT, rfl⟩
  rw [supportMaxDiscernible_def, Finset.mem_map]; exact ⟨T, hmax hT, rfl⟩

/-- Uniqueness of `supportMaxDiscernible p S` as the largest support-discernible subset of $S$. -/
theorem supportMaxDiscernible_unique [Fintype Ω] [DecidableEq Ω]
    (p : PMF Ω) {R S : Finset (Finset Ω)} (hR : IsSupportDiscernible p R) (hRS : R ⊆ S)
    (hmax : ∀ R' : Finset (Finset Ω), IsSupportDiscernible p R' → R' ⊆ S → R' ⊆ R) :
    R = supportMaxDiscernible p S :=
  le_antisymm (subset_supportMaxDiscernible_of_isSupportDiscernible p hR hRS)
    (hmax _ (isSupportDiscernible_supportMaxDiscernible p S) (supportMaxDiscernible_subset p S))

private lemma setoidContent_comap_val_of_pos [Fintype Ω] [DecidableEq Ω]
    (p : PMF Ω) (hp : ∀ ω, 0 < p ω) [Fintype p.support] [DecidableEq p.support]
    (r : Setoid p.support) [DecidableRel r.r] (s : Setoid Ω) [DecidableRel s.r]
    (hs : ∀ x y : p.support, r.r x y ↔ s.r x.1 y.1) :
    (@setoidContent p.support _ _ r _).map
        ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩ =
      setoidContent s := by
  classical
  ext B; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_setoidContent_iff]
  constructor
  · rintro ⟨T, ⟨x₁, hx₁, x₂, hx₂, hnot⟩, rfl⟩
    exact ⟨x₁.1, Finset.mem_map.mpr ⟨x₁, hx₁, rfl⟩,
      x₂.1, Finset.mem_map.mpr ⟨x₂, hx₂, rfl⟩, fun h ↦ hnot ((hs x₁ x₂).mpr h)⟩
  · rintro ⟨ω₁, hω₁, ω₂, hω₂, hnot⟩
    have hm : ∀ ω : Ω, ω ∈ p.support := fun ω ↦ (mem_support_iff_pos p ω).mpr (hp ω)
    exact ⟨B.subtype (· ∈ p.support),
      ⟨⟨ω₁, hm ω₁⟩, Finset.mem_subtype.mpr hω₁, ⟨ω₂, hm ω₂⟩, Finset.mem_subtype.mpr hω₂,
        fun h ↦ hnot ((hs _ _).mp h)⟩, Finset.subtype_map_of_mem fun ω _ ↦ hm ω⟩

/-- Under full support ($\forall \omega,\, 0 < p(\omega)$), `supportMaxDiscernible p S =
maxDiscernible S`. -/
theorem supportMaxDiscernible_eq_maxDiscernible_of_pos [Fintype Ω] [DecidableEq Ω]
    (p : PMF Ω) (hp : ∀ ω, 0 < p ω) (S : Finset (Finset Ω)) :
    supportMaxDiscernible p S = maxDiscernible S := by
  classical
  let g : Ω → p.support := fun ω ↦ ⟨ω, (mem_support_iff_pos p ω).mpr (hp ω)⟩
  have hIso : ∀ R : Finset (Finset Ω), IsSupportDiscernible p R ↔ IsDiscernible R := fun R ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨r.comap g,
        hr ▸ (setoidContent_comap_val_of_pos p hp r (r.comap g) fun _ _ ↦ Iff.rfl).symm⟩,
      fun ⟨s, hs⟩ ↦ ⟨s.comap Subtype.val,
        hs ▸ setoidContent_comap_val_of_pos p hp (s.comap Subtype.val) s fun _ _ ↦ Iff.rfl⟩⟩
  exact (supportMaxDiscernible_unique p ((hIso _).mpr (isDiscernible_maxDiscernible S))
    (maxDiscernible_subset S) fun R' hR' hR'S ↦
      subset_maxDiscernible_of_isDiscernible ((hIso R').mp hR') hR'S).symm

private lemma interiorLoss_map {ι ι' : Type*} (w : ι → ℝ) (e : ι' ↪ ι) (B : Finset ι') :
    interiorLoss w (B.map e) = interiorLoss (w ∘ e) B := by
  classical
  rw [interiorLoss_def, interiorLoss_def]; symm
  refine Finset.sum_bij (fun S _ ↦ S.map e)
    (fun S hS ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hS)))
    (fun _ _ _ _ hEq ↦ Finset.map_injective e hEq) (fun U hU ↦ ?_) (fun S _ ↦ ?_)
  · refine ⟨B.filter fun y ↦ e y ∈ U, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext x; simp only [Finset.mem_map, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hy⟩, h⟩ ↦ h ▸ hy, fun hx ↦
      let ⟨y, hyB, hy⟩ := Finset.mem_map.mp ((Finset.mem_powerset.mp hU) hx)
      ⟨y, ⟨hyB, hy ▸ hx⟩, hy⟩⟩
  · rw [Finset.card_map, Finset.card_map]
    simp only [totalLoss_def, Finset.sum_map, Function.comp_apply]

/-- Mapping simplices from `p.support` into $\Omega$ preserves the interior loss measure $\Lint$. -/
theorem interiorLossSet_map_subtype_support (p : PMF Ω) (T : Finset (Finset p.support)) :
    interiorLossSet (fun ω ↦ (p ω).toReal)
        (T.map ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩) =
      interiorLossSet (fun ω : p.support ↦ (supportPMF p ω).toReal) T := by
  rw [interiorLossSet_def, interiorLossSet_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun B _ ↦ by
    simpa [Function.comp_def, supportPMF_apply] using
      interiorLoss_map (fun ω ↦ (p ω).toReal) ⟨Subtype.val, Subtype.val_injective⟩ B

end SupportRestriction

/-! ### Section IV.B (Part 3): Definition 16, Theorem 17, Remark 19, and Figure 4 -/

section GacsKornerCommonInformation

variable {Ω I : Type*} {α : I → Type*}

/-- The **Gács–Körner common information partition**
$\bigsqcup_{i \in K} \mathrm{ker}(X_i|_{p.\mathrm{support}})$ in
$\mathrm{Setoid}\,p.\mathrm{support}$ for a nonempty finite family $K \neq \varnothing$. -/
def gacsKornerSetoid (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I)
    (_hK : K.Nonempty) : Setoid p.support :=
  K.sup fun i ↦ Setoid.ker (fun ω : p.support ↦ X i ω.1)

/-- Definitional unfolding of `gacsKornerSetoid`. -/
lemma gacsKornerSetoid_def (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) (hK : K.Nonempty) :
    gacsKornerSetoid p X K hK = K.sup fun i ↦ Setoid.ker (fun ω : p.support ↦ X i ω.1) := rfl

/-- For every $i \in K$, $\mathrm{ker}(X_i|_{p.\mathrm{support}}) \le
\mathrm{gacsKornerSetoid}\,p\,X\,K\,h_K$. -/
theorem ker_le_gacsKornerSetoid (p : PMF Ω) (X : ∀ i : I, Ω → α i) {K : Finset I}
    (hK : K.Nonempty) {i : I} (hi : i ∈ K) :
    Setoid.ker (fun ω : p.support ↦ X i ω.1) ≤ gacsKornerSetoid p X K hK :=
  Finset.le_sup (f := fun j ↦ Setoid.ker (fun ω : p.support ↦ X j ω.1)) hi

private lemma setoidContent_subset_interVarContent_iff [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (K : Finset I)
    (r : Setoid Ω) [DecidableRel r.r] :
    setoidContent r ⊆ interVarContent X K ↔ (K.sup fun i ↦ Setoid.ker (X i)) ≤ r := by
  rw [Finset.sup_le_iff]; constructor
  · intro hsub i hi; rw [← setoidContent_subset_iff_le (Setoid.ker (X i)) r]
    exact fun S hSr ↦ ((mem_interVarContent_iff X K).mp (hsub hSr)).2 i hi
  · intro hle S hSr
    exact (mem_interVarContent_iff X K).mpr ⟨setoidContent_subset_outcomeComplex r hSr,
      fun i hi ↦ (setoidContent_subset_iff_le (Setoid.ker (X i)) r).mpr (hle i hi) hSr⟩

private lemma discernibleSetoid_interVarContent_eq_sup_ker [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (X : ∀ i : I, Ω → α i) (K : Finset I) :
    discernibleSetoid (interVarContent X K) = K.sup fun i ↦ Setoid.ker (X i) := by
  rw [discernibleSetoid_def]
  exact le_antisymm
    (sInf_le ((@setoidContent_subset_interVarContent_iff Ω I α _ _ _ X K
      (K.sup fun i ↦ Setoid.ker (X i)) (Classical.decRel _)).mpr le_rfl))
    (le_sInf fun r hr ↦ (@setoidContent_subset_interVarContent_iff Ω I α _ _ _ X K r
      (Classical.decRel r.r)).mp hr)

/-- **Support-restricted lattice identity for Theorem 17**: on `p.support`, the discernible
partition of $\bigcap_{i \in K} \content(X_i|_{p.\mathrm{support}})$ equals
`gacsKornerSetoid p X K hK`. -/
theorem discernibleSetoid_support_interVarContent_eq_gacsKornerSetoid
    (p : PMF Ω) [Fintype p.support] [DecidableEq p.support] [∀ i, DecidableEq (α i)]
    (X : ∀ i : I, Ω → α i) (K : Finset I) (hK : K.Nonempty) :
    discernibleSetoid (interVarContent (fun i (ω : p.support) ↦ X i ω.1) K) =
      gacsKornerSetoid p X K hK :=
  discernibleSetoid_interVarContent_eq_sup_ker (fun i (ω : p.support) ↦ X i ω.1) K

/-- The canonical **Gács–Körner common information random variable** $Z_{\mathrm{GK}}$ of the
nonempty family $\{X_i : i \in K\}$ under $p$. -/
def gacsKornerVar (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) (hK : K.Nonempty) :
    Ω → Quotient (gacsKornerSetoid p X K hK) := by
  classical
  exact fun ω ↦
    if h : ω ∈ p.support then Quotient.mk (gacsKornerSetoid p X K hK) ⟨ω, h⟩
    else Quotient.mk (gacsKornerSetoid p X K hK)
      ⟨p.support_nonempty.some, p.support_nonempty.some_mem⟩

/-- Definitional unfolding of `gacsKornerVar`. -/
lemma gacsKornerVar_def (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I) (hK : K.Nonempty) :
    gacsKornerVar p X K hK = (by
      classical
      exact fun ω ↦
        if h : ω ∈ p.support then Quotient.mk (gacsKornerSetoid p X K hK) ⟨ω, h⟩
        else Quotient.mk (gacsKornerSetoid p X K hK)
          ⟨p.support_nonempty.some, p.support_nonempty.some_mem⟩) := rfl

/-- On `p.support`, `gacsKornerVar p X K hK ω` reduces to the quotient class of `⟨ω, hω⟩`. -/
@[simp]
lemma gacsKornerVar_of_mem_support (p : PMF Ω) (X : ∀ i : I, Ω → α i) (K : Finset I)
    (hK : K.Nonempty) {ω : Ω} (hω : ω ∈ p.support) :
    gacsKornerVar p X K hK ω = Quotient.mk (gacsKornerSetoid p X K hK) ⟨ω, hω⟩ := by
  classical
  rw [gacsKornerVar_def]; dsimp only; split_ifs; rfl

/-- **Full-support lattice identity for Theorem 17**: when $\forall \omega,\, 0 < p(\omega)$ and
$K \neq \varnothing$, `discernibleSetoid (interVarContent X K) = Setoid.ker (gacsKornerVar ...)`. -/
theorem discernibleSetoid_interVarContent_eq_ker_gacsKornerVar [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) (hp : ∀ ω, 0 < p ω) (X : ∀ i : I, Ω → α i)
    {K : Finset I} (hK : K.Nonempty) :
    discernibleSetoid (interVarContent X K) = Setoid.ker (gacsKornerVar p X K hK) := by
  rw [discernibleSetoid_interVarContent_eq_sup_ker]
  let g : Ω → p.support := fun ω ↦ ⟨ω, (mem_support_iff_pos p ω).mpr (hp ω)⟩
  let o : Setoid p.support ≃o Setoid Ω :=
    { toFun := fun r ↦ r.comap g, invFun := fun s ↦ s.comap Subtype.val
      left_inv := fun _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl
      right_inv := fun _ ↦ Setoid.ext fun _ _ ↦ Iff.rfl
      map_rel_iff' := @fun _ _ ↦ ⟨fun h _ _ hxy ↦ @h _ _ hxy, fun h _ _ hω ↦ @h _ _ hω⟩ }
  have hsup : ∀ f : I → Setoid p.support, o (K.sup f) = K.sup (fun i ↦ o (f i)) := fun f ↦
    le_antisymm
      ((o.monotone (Finset.sup_le fun i hi ↦
        (o.symm_apply_apply (f i)).symm.le.trans
          (o.symm.monotone (Finset.le_sup (f := fun j ↦ o (f j)) hi)))).trans_eq
        (o.apply_symm_apply (K.sup fun i ↦ o (f i))))
      (Finset.sup_le fun _ hi ↦ o.monotone (Finset.le_sup hi))
  have hker_eq : o (gacsKornerSetoid p X K hK) = Setoid.ker (gacsKornerVar p X K hK) := by
    ext ω₁ ω₂
    change (gacsKornerSetoid p X K hK).r (g ω₁) (g ω₂) ↔
      gacsKornerVar p X K hK ω₁ = gacsKornerVar p X K hK ω₂
    rw [gacsKornerVar_of_mem_support p X K hK (g ω₁).2,
      gacsKornerVar_of_mem_support p X K hK (g ω₂).2, Quotient.eq]
  rw [← hker_eq, gacsKornerSetoid_def, hsup]; rfl

/-- For every $i \in K$, $Z_{\mathrm{GK}}$ agrees on `p.support` with $f_i(X_i)$ for some $f_i$. -/
theorem exists_comp_eq_on_support_gacsKornerVar (p : PMF Ω) (X : ∀ i : I, Ω → α i)
    {K : Finset I} (hK : K.Nonempty) {i : I} (hi : i ∈ K) :
    ∃ f : α i → Quotient (gacsKornerSetoid p X K hK),
      ∀ ω, 0 < p ω → f (X i ω) = gacsKornerVar p X K hK ω := by
  classical
  let ω₀ : p.support := ⟨p.support_nonempty.some, p.support_nonempty.some_mem⟩
  refine ⟨fun y ↦ if h : ∃ ω : p.support, X i ω.1 = y then
    Quotient.mk (gacsKornerSetoid p X K hK) (Classical.choose h) else
    Quotient.mk (gacsKornerSetoid p X K hK) ω₀, fun ω hωpos ↦ ?_⟩
  have hω : ω ∈ p.support := (mem_support_iff_pos p ω).mpr hωpos
  rw [gacsKornerVar_of_mem_support p X K hK hω]; dsimp only; split_ifs with h
  · exact Quotient.eq.mpr (ker_le_gacsKornerSetoid p X hK hi (Classical.choose_spec h))
  · exact (h ⟨⟨ω, hω⟩, rfl⟩).elim

/-- Under full support ($\forall \omega,\, 0 < p(\omega)$), $Z_{\mathrm{GK}} = f_i \circ X_i$
everywhere on $\Omega$ for every $i \in K$. -/
theorem exists_comp_eq_gacsKornerVar_of_pos (p : PMF Ω) (hp : ∀ ω, 0 < p ω)
    (X : ∀ i : I, Ω → α i) {K : Finset I} (hK : K.Nonempty) {i : I} (hi : i ∈ K) :
    ∃ f : α i → Quotient (gacsKornerSetoid p X K hK), f ∘ X i = gacsKornerVar p X K hK :=
  let ⟨f, hf⟩ := exists_comp_eq_on_support_gacsKornerVar p X hK hi
  ⟨f, funext fun ω ↦ hf ω (hp ω)⟩

/-- **Theorem 17 (`\label{THM_gacs_korner}`, support-restricted form)**: for any $p$ and
nonempty $K$, $\content_p(Z_{\mathrm{GK}}) = \Dis_p\left(\bigcap_{i \in K} \content(X_i)\right)$. -/
theorem supportVarContent_gacsKornerVar_eq_supportMaxDiscernible [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) (X : ∀ i : I, Ω → α i)
    {K : Finset I} (hK : K.Nonempty) [DecidableRel (gacsKornerSetoid p X K hK).r] :
    supportVarContent p (gacsKornerVar p X K hK) =
      supportMaxDiscernible p (interVarContent X K) := by
  classical
  rw [supportVarContent_eq_map_varContent_subtype p (gacsKornerVar p X K hK),
    supportMaxDiscernible_def, maxDiscernible_def, restrictToSupport_interVarContent_eq,
    discernibleSetoid_support_interVarContent_eq_gacsKornerSetoid p X K hK]
  have hvar : (fun ω : p.support ↦ gacsKornerVar p X K hK ω.1) =
      Quotient.mk (gacsKornerSetoid p X K hK) :=
    funext fun ω ↦ gacsKornerVar_of_mem_support p X K hK ω.2
  rw [hvar, ← setoidContent_eq_varContent_quotient (gacsKornerSetoid p X K hK)]
  congr 1; exact setoidContent_congr_all _ _ _ _ (gacsKornerSetoid p X K hK) _ _

/-- **Theorem 17 (`\label{THM_gacs_korner}`, full-support form)**: when $\forall \omega,\, 0 <
p(\omega)$ and $K \neq \varnothing$, $\content(Z_{\mathrm{GK}}) =
\Dis\left(\bigcap_{i \in K} \content(X_i)\right)$. -/
theorem varContent_gacsKornerVar_eq_maxDiscernible [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) (hp : ∀ ω, 0 < p ω) (X : ∀ i : I, Ω → α i)
    {K : Finset I} (hK : K.Nonempty) [DecidableRel (gacsKornerSetoid p X K hK).r] :
    varContent (gacsKornerVar p X K hK) = maxDiscernible (interVarContent X K) := by
  rw [← supportVarContent_eq_varContent_of_pos p hp,
    supportVarContent_gacsKornerVar_eq_supportMaxDiscernible p X hK,
    supportMaxDiscernible_eq_maxDiscernible_of_pos p hp]

/-- **Theorem 17 — Support-restricted content maximality**: for any $Z$ with
$\forall i \in K,\, \exists f_i,\, \forall \omega,\, 0 < p(\omega) \to f_i(X_i(\omega)) =
Z(\omega)$, $\content_p(Z) \subseteq \Dis_p\left(\bigcap_{i \in K} \content(X_i)\right)$. -/
theorem supportVarContent_subset_supportMaxDiscernible_of_commonCoarsening
    [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)] {γ : Type*} [DecidableEq γ]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) {K : Finset I} (_hK : K.Nonempty) (Z : Ω → γ)
    (hZ : ∀ i ∈ K, ∃ f : α i → γ, ∀ ω, 0 < p ω → f (X i ω) = Z ω) :
    supportVarContent p Z ⊆ supportMaxDiscernible p (interVarContent X K) := by
  refine subset_supportMaxDiscernible_of_isSupportDiscernible p
    (isSupportDiscernible_supportVarContent p Z) fun S hSZ ↦ ?_
  rw [mem_supportVarContent_iff] at hSZ
  refine (mem_interVarContent_iff X K).mpr ⟨varContent_subset_outcomeComplex Z hSZ.1, fun i hi ↦ ?_⟩
  rcases hZ i hi with ⟨f, hf⟩
  rcases mem_varContent_iff.mp hSZ.1 with ⟨ω₁, h₁, ω₂, h₂, hne⟩
  refine mem_varContent_iff.mpr ⟨ω₁, h₁, ω₂, h₂, fun hX ↦ hne ?_⟩
  rw [← hf ω₁ ((mem_support_iff_pos p ω₁).mp (hSZ.2 ω₁ h₁)),
    ← hf ω₂ ((mem_support_iff_pos p ω₂).mp (hSZ.2 ω₂ h₂)), hX]

/-- **Theorem 17 — Full-support content maximality**: when $\forall \omega,\, 0 < p(\omega)$ and
$K \neq \varnothing$, any almost-sure common coarsening $Z$ satisfies
$\content(Z) \subseteq \Dis\left(\bigcap_{i \in K} \content(X_i)\right)$. -/
theorem varContent_subset_maxDiscernible_of_commonCoarsening [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] {γ : Type*} [DecidableEq γ]
    (p : PMF Ω) (hp : ∀ ω, 0 < p ω) (X : ∀ i : I, Ω → α i)
    {K : Finset I} (hK : K.Nonempty) (Z : Ω → γ)
    (hZ : ∀ i ∈ K, ∃ f : α i → γ, ∀ ω, 0 < p ω → f (X i ω) = Z ω) :
    varContent Z ⊆ maxDiscernible (interVarContent X K) := by
  rw [← supportVarContent_eq_varContent_of_pos p hp,
    ← supportMaxDiscernible_eq_maxDiscernible_of_pos p hp]
  exact supportVarContent_subset_supportMaxDiscernible_of_commonCoarsening p X hK Z hZ

/-- **Gács–Körner common information** $C_{\mathrm{GK}}(X_K)$ (Definition 16) of a nonempty finite
family $\{X_i : i \in K\}$ ($K \neq \varnothing$) under $p : \mathrm{PMF}\,\Omega$. -/
def gacsKornerCommonInfo [Fintype Ω] (p : PMF Ω) (X : ∀ i : I, Ω → α i)
    (K : Finset I) (hK : K.Nonempty) : ℝ := by
  classical exact pmfShannonEntropyReal (p.map (gacsKornerVar p X K hK))

/-- Definitional unfolding of `gacsKornerCommonInfo`. -/
lemma gacsKornerCommonInfo_def [Fintype Ω] (p : PMF Ω) (X : ∀ i : I, Ω → α i)
    (K : Finset I) (hK : K.Nonempty) :
    gacsKornerCommonInfo p X K hK =
      by classical exact pmfShannonEntropyReal (p.map (gacsKornerVar p X K hK)) := rfl

/-- **Remark 19 (support-restricted form)**: for every $p$ and nonempty $K$,
$C_{\mathrm{GK}}(X_K) = \Lint\left[\Dis_p\left(\bigcap_{i \in K} \content(X_i)\right)\right]$. -/
theorem gacsKornerCommonInfo_eq_interiorLossSet_supportMaxDiscernible
    [Fintype Ω] [DecidableEq Ω] [∀ i, DecidableEq (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) {K : Finset I} (hK : K.Nonempty) :
    gacsKornerCommonInfo p X K hK =
      interiorLossSet (fun ω ↦ (p ω).toReal) (supportMaxDiscernible p (interVarContent X K)) := by
  classical
  rw [gacsKornerCommonInfo_def,
    pmfShannonEntropyReal_congr_fintype _ _ (p.map (gacsKornerVar p X K hK)),
    map_eq_supportPMF_map p (gacsKornerVar p X K hK),
    pmfShannonEntropyReal_map_eq_interiorLossSet_varContent
      (supportPMF p) (fun ω : p.support ↦ gacsKornerVar p X K hK ω.1),
    ← interiorLossSet_map_subtype_support p,
    ← supportVarContent_eq_map_varContent_subtype p (gacsKornerVar p X K hK),
    supportVarContent_gacsKornerVar_eq_supportMaxDiscernible p X hK]

/-- **Remark 19 (full-support form)**: when $\forall \omega,\, 0 < p(\omega)$ and $K \neq
\varnothing$, $C_{\mathrm{GK}}(X_K) = \Lint\left[\Dis\left(\bigcap_{i \in K}
\content(X_i)\right)\right]$. -/
theorem gacsKornerCommonInfo_eq_interiorLossSet_maxDiscernible [Fintype Ω] [DecidableEq Ω]
    [∀ i, DecidableEq (α i)] (p : PMF Ω) (hp : ∀ ω, 0 < p ω)
    (X : ∀ i : I, Ω → α i) {K : Finset I} (hK : K.Nonempty) :
    gacsKornerCommonInfo p X K hK =
      interiorLossSet (fun ω ↦ (p ω).toReal) (maxDiscernible (interVarContent X K)) := by
  rw [gacsKornerCommonInfo_eq_interiorLossSet_supportMaxDiscernible p X hK,
    supportMaxDiscernible_eq_maxDiscernible_of_pos p hp]

/-- **Variational optimality of Gács–Körner common information (Definition 16 & Theorem 17)**:
every almost-sure common coarsening $Z$ has $H(Z) \le C_{\mathrm{GK}}(X_K)$. -/
theorem pmfShannonEntropyReal_le_gacsKornerCommonInfo [Fintype Ω] {γ : Type*} [Fintype γ]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) {K : Finset I} (hK : K.Nonempty) (Z : Ω → γ)
    (hZ : ∀ i ∈ K, ∃ f : α i → γ, ∀ ω, 0 < p ω → f (X i ω) = Z ω) :
    pmfShannonEntropyReal (p.map Z) ≤ gacsKornerCommonInfo p X K hK := by
  classical
  let _ : DecidableEq Ω := Classical.decEq Ω
  let _ : DecidableEq γ := Classical.decEq γ
  let _ : ∀ i, DecidableEq (α i) := fun i ↦ Classical.decEq (α i)
  let Z' : p.support → γ := fun ω ↦ Z ω.1
  let G' : p.support → Quotient (gacsKornerSetoid p X K hK) := fun ω ↦ gacsKornerVar p X K hK ω.1
  have hsub : varContent Z' ⊆ varContent G' := by
    have hsupSub : supportVarContent p Z ⊆ supportVarContent p (gacsKornerVar p X K hK) := by
      rw [supportVarContent_gacsKornerVar_eq_supportMaxDiscernible p X hK]
      exact supportVarContent_subset_supportMaxDiscernible_of_commonCoarsening p X hK Z hZ
    rw [supportVarContent_eq_map_varContent_subtype p Z,
      supportVarContent_eq_map_varContent_subtype p (gacsKornerVar p X K hK)] at hsupSub
    intro T hT
    rcases Finset.mem_map.mp (hsupSub (Finset.mem_map.mpr ⟨T, hT, rfl⟩)) with ⟨T', hT', hEq⟩
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq ▸
      varContent_congr_decidable G' _ _ ▸ hT'
  rw [gacsKornerCommonInfo_def,
    pmfShannonEntropyReal_congr_fintype _ _ (p.map (gacsKornerVar p X K hK)),
    map_eq_supportPMF_map p Z, map_eq_supportPMF_map p (gacsKornerVar p X K hK)]
  exact pmfShannonEntropyReal_le_of_varContent_subset (supportPMF p) G' Z' hsub

private lemma detRefines_of_eq_on_support [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {β γ : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (p : PMF Ω) (X : Ω → β) (Z : Ω → γ) (f : β → γ) (hf : ∀ ω, 0 < p ω → f (X ω) = Z ω) :
    detRefines p.toMeasure Z X := by
  classical
  rw [detRefines_iff, condEntropyRVReal_eq_zero_iff
    (measurable_of_finite Z).aemeasurable (measurable_of_finite X).aemeasurable]
  intro y _; refine ⟨f y, ?_⟩
  rw [PMF.toMeasure_map _ p (measurable_of_finite _),
    PMF.toMeasure_map _ p (measurable_of_finite _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hp0 : p ω = 0
  · simp [hp0]
  · have hfx := hf ω (pos_iff_ne_zero.mpr hp0)
    exact ite_congr (propext ⟨fun h ↦ (Prod.ext_iff.mp h).2, fun h ↦ Prod.ext (h ▸ hfx) h⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma exists_comp_on_support_of_detRefines [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {β γ : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (p : PMF Ω) (X : Ω → β) (Z : Ω → γ) (hdet : detRefines p.toMeasure Z X) :
    ∃ f : β → γ, ∀ ω, 0 < p ω → f (X ω) = Z ω := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [detRefines_iff, condEntropyRVReal_eq_zero_iff
    (measurable_of_finite Z).aemeasurable (measurable_of_finite X).aemeasurable] at hdet
  have hmap_ne : ∀ ω, 0 < p ω → p.toMeasure.map X {X ω} ≠ 0 := fun ω hω ↦ by
    rw [PMF.toMeasure_map _ p (measurable_of_finite _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply, tsum_fintype]
    exact (lt_of_lt_of_le hω ((Finset.single_le_sum
      (f := fun ω' : Ω ↦ if X ω = X ω' then p ω' else 0)
      (fun _ _ ↦ zero_le) (Finset.mem_univ ω)).trans_eq' (by simp))).ne'
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  refine ⟨fun y ↦ if hy : p.toMeasure.map X {y} ≠ 0 then (hdet y hy).choose else Z ω₀,
    fun ω hωpos ↦ ?_⟩
  have hspec := (hdet (X ω) (hmap_ne ω hωpos)).choose_spec
  set z₀ : γ := (hdet (X ω) (hmap_ne ω hωpos)).choose
  dsimp only
  rw [show (if hy' : p.toMeasure.map X {X ω} ≠ 0 then (hdet (X ω) hy').choose else Z ω₀) = z₀ by
    split_ifs with hy' <;> [rfl; exact (hy' (hmap_ne ω hωpos)).elim]]
  by_contra hne
  rw [PMF.toMeasure_map _ p (measurable_of_finite _),
    PMF.toMeasure_map _ p (measurable_of_finite _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype] at hspec
  have hreal := congrArg ENNReal.toReal hspec
  let a : Ω → ℝ := fun ω' ↦ (if (z₀, X ω) = (Z ω', X ω') then p ω' else 0).toReal
  let b : Ω → ℝ := fun ω' ↦ (if X ω = X ω' then p ω' else 0).toReal
  rw [ENNReal.toReal_sum fun ω' _ ↦
        by split_ifs <;> [exact p.apply_ne_top ω'; exact ENNReal.zero_ne_top],
      ENNReal.toReal_sum fun ω' _ ↦
        by split_ifs <;> [exact p.apply_ne_top ω'; exact ENNReal.zero_ne_top]] at hreal
  have hω_pos : 0 < (p ω).toReal := ENNReal.toReal_pos hωpos.ne' (p.apply_ne_top ω)
  have hle_erase : ∑ ω' ∈ Finset.univ.erase ω, a ω' ≤ ∑ ω' ∈ Finset.univ.erase ω, b ω' :=
    Finset.sum_le_sum fun ω' _ ↦ by
      dsimp [a, b]; split_ifs with h₁ h₂
      · exact le_rfl
      · exact (h₂ (Prod.ext_iff.mp h₁).2).elim
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have ha0 : a ω = 0 := by simp [a, hne]
  have hb0 : b ω = (p ω).toReal := by simp [b]
  have hsplit_a := (Finset.add_sum_erase Finset.univ a (Finset.mem_univ ω)).symm
  have hsplit_b := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ ω)).symm
  have hreal' : ∑ ω' : Ω, a ω' = ∑ ω' : Ω, b ω' := by convert hreal
  linarith

/-- **Equivalence with canonical `InformationTheory.gacsKornerCommonInfo`**:
`gacsKornerCommonInfo p X K hK = InformationTheory.gacsKornerCommonInfo p.toMeasure
(fun i : ↥K ↦ X i.1)`. -/
theorem gacsKornerCommonInfo_eq_informationTheory_gacsKornerCommonInfo
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) {K : Finset I} (hK : K.Nonempty) :
    gacsKornerCommonInfo p X K hK =
      InformationTheory.gacsKornerCommonInfo p.toMeasure (fun i : ↥K ↦ X i.1) := by
  classical
  have : Nonempty ↥K := hK.coe_sort; refine le_antisymm ?_ ?_
  · let γ := Quotient (gacsKornerSetoid p X K hK)
    let _ : MeasurableSpace γ := ⊤; have _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
    have hle := le_gacsKornerCommonInfo_of_detRefines p.toMeasure
      (X := fun i : ↥K ↦ X i.1) (Q := gacsKornerVar p X K hK)
      (fun i ↦ measurable_of_finite _) (measurable_of_finite _) fun i ↦
        let ⟨f, hf⟩ := exists_comp_eq_on_support_gacsKornerVar p X hK i.2
        detRefines_of_eq_on_support p (X i.1) (gacsKornerVar p X K hK) f hf
    have hQ : shannonEntropyRVReal (gacsKornerVar p X K hK) p.toMeasure =
        gacsKornerCommonInfo p X K hK := by
      rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ p (measurable_of_finite _),
        shannonEntropyReal_toMeasure, gacsKornerCommonInfo_def]
    exact hQ ▸ hle
  · rw [InformationTheory.gacsKornerCommonInfo_def]
    refine Real.sSup_le ?_ (by rw [gacsKornerCommonInfo_def]; exact pmfShannonEntropyReal_nonneg _)
    rintro r ⟨k, Q, _, hQX, rfl⟩
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ p (measurable_of_finite _),
      shannonEntropyReal_toMeasure]
    exact pmfShannonEntropyReal_le_gacsKornerCommonInfo p X hK Q fun i hi ↦
      exists_comp_on_support_of_detRefines p (X i) Q (hQX ⟨i, hi⟩)

/-- **Difference between mutual information and a common coarsening's entropy**: for any common
coarsening $Z : \Omega \to \gamma$ with $\content(Z) \subseteq \content(X_0) \cap \content(X_1)$,
$H(Z) \le I(X_0; X_1)$. -/
theorem pmfShannonEntropyReal_le_pmfMutualInfoReal_of_varContent_subset_inter
    [Fintype Ω] [DecidableEq Ω] {α₀ α₁ γ : Type*}
    [Fintype α₀] [DecidableEq α₀] [Fintype α₁] [DecidableEq α₁] [Fintype γ] [DecidableEq γ]
    (p : PMF Ω) (X₀ : Ω → α₀) (X₁ : Ω → α₁) (Z : Ω → γ)
    (hZ : varContent Z ⊆ varContent X₀ ∩ varContent X₁) :
    pmfShannonEntropyReal (p.map Z) ≤ pmfMutualInfoReal p X₀ X₁ := by
  let _ : MeasurableSpace Ω := ⊤; have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α₀ := ⊤; have _ : MeasurableSingletonClass α₀ := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α₁ := ⊤; have _ : MeasurableSingletonClass α₁ := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤; have _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
  have hnonneg : 0 ≤ condMutualInfoRVReal X₀ X₁ Z p.toMeasure :=
    condMutualInfoRVReal_nonneg (measurable_of_finite X₀).aemeasurable
      (measurable_of_finite X₁).aemeasurable (measurable_of_finite Z).aemeasurable
  rw [condMutualInfoRVReal_eq_interiorLossSet p X₀ X₁ Z, interiorLossSet_sdiff _ hZ,
    ← pmfMutualInfoReal_eq_interiorLossSet_inter p X₀ X₁,
    ← pmfShannonEntropyReal_map_eq_interiorLossSet_varContent p Z] at hnonneg
  linarith

/-- **Gács–Körner common information is bounded above by mutual information**:
for $i_0, i_1 \in K$, $C_{\mathrm{GK}}(X_K) \le I(X_{i_0}; X_{i_1})$. -/
theorem gacsKornerCommonInfo_le_pmfMutualInfoReal [Fintype Ω] [∀ i, Fintype (α i)]
    (p : PMF Ω) (X : ∀ i : I, Ω → α i) {K : Finset I} {i₀ i₁ : I}
    (hi₀ : i₀ ∈ K) (hi₁ : i₁ ∈ K) :
    gacsKornerCommonInfo p X K ⟨i₀, hi₀⟩ ≤ pmfMutualInfoReal p (X i₀) (X i₁) := by
  classical
  let _ : DecidableEq Ω := Classical.decEq Ω
  let _ : ∀ i, DecidableEq (α i) := fun i ↦ Classical.decEq (α i)
  let Z' : p.support → Quotient (gacsKornerSetoid p X K ⟨i₀, hi₀⟩) :=
    fun ω ↦ gacsKornerVar p X K ⟨i₀, hi₀⟩ ω.1
  have hZ' : Z' = Quotient.mk (gacsKornerSetoid p X K ⟨i₀, hi₀⟩) :=
    funext fun ω ↦ gacsKornerVar_of_mem_support p X K ⟨i₀, hi₀⟩ ω.2
  have hsub : varContent Z' ⊆
      varContent (fun ω : p.support ↦ X i₀ ω.1) ∩ varContent (fun ω : p.support ↦ X i₁ ω.1) := by
    rw [hZ', ← setoidContent_eq_varContent_quotient (gacsKornerSetoid p X K ⟨i₀, hi₀⟩)]
    intro S hS
    have hS' : S ∈ maxDiscernible (interVarContent (fun i (ω : p.support) ↦ X i ω.1) K) := by
      rw [maxDiscernible_def, discernibleSetoid_support_interVarContent_eq_gacsKornerSetoid
        p X K ⟨i₀, hi₀⟩]
      rwa [setoidContent_congr_decidable]
    have hmem := (mem_interVarContent_iff _ K).mp (maxDiscernible_subset _ hS')
    exact Finset.mem_inter.mpr ⟨hmem.2 i₀ hi₀, hmem.2 i₁ hi₁⟩
  have hmi : pmfMutualInfoReal p (X i₀) (X i₁) =
      pmfMutualInfoReal (supportPMF p) (fun ω : p.support ↦ X i₀ ω.1)
        (fun ω : p.support ↦ X i₁ ω.1) := by
    simp only [pmfMutualInfoReal_def]
    rw [map_eq_supportPMF_map p (X i₀), map_eq_supportPMF_map p (X i₁),
      map_eq_supportPMF_map p (fun ω ↦ (X i₀ ω, X i₁ ω))]
  let hK : K.Nonempty := ⟨i₀, hi₀⟩
  change gacsKornerCommonInfo p X K hK ≤ _
  rw [gacsKornerCommonInfo_def,
    pmfShannonEntropyReal_congr_fintype _ _ (p.map (gacsKornerVar p X K hK)),
    map_eq_supportPMF_map p (gacsKornerVar p X K hK), hmi]
  exact pmfShannonEntropyReal_le_pmfMutualInfoReal_of_varContent_subset_inter
    (supportPMF p) (fun ω : p.support ↦ X i₀ ω.1) (fun ω : p.support ↦ X i₁ ω.1) Z' hsub

/-! ### Counterexample to Unguarded Theorem 17 / Remark 19 (`diagonalBoolPMF`) -/

/-- The diagonal distribution on `Bool × Bool` with $p(0,0) = p(1,1) = 1/2$ and
$p(0,1) = p(1,0) = 0$. -/
def diagonalBoolPMF : PMF (Bool × Bool) :=
  PMF.ofFintype (fun z : Bool × Bool ↦ if z.1 = z.2 then (2⁻¹ : ℝ≥0∞) else 0) (by
    rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte,
      Bool.false_eq_true, zero_add, add_zero, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Definitional unfolding of `diagonalBoolPMF`. -/
lemma diagonalBoolPMF_def :
    diagonalBoolPMF =
      PMF.ofFintype (fun z : Bool × Bool ↦ if z.1 = z.2 then (2⁻¹ : ℝ≥0∞) else 0) (by
        rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte,
          Bool.false_eq_true, zero_add, add_zero, ← two_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)) := rfl

/-- Pointwise evaluation of `diagonalBoolPMF`. -/
@[simp]
lemma diagonalBoolPMF_apply (z : Bool × Bool) :
    diagonalBoolPMF z = if z.1 = z.2 then (2⁻¹ : ℝ≥0∞) else 0 := rfl

private lemma diagonalBoolPMF_mem_support_iff (z : Bool × Bool) :
    z ∈ diagonalBoolPMF.support ↔ z.1 = z.2 := by
  rw [PMF.mem_support_iff, diagonalBoolPMF_apply]; split_ifs with h <;> simp [h]

/-- On `diagonalBoolPMF`, `gacsKornerVar` separates `(false, false)` and `(true, true)`. -/
theorem diagonalBoolPMF_gacsKornerVar_ne :
    gacsKornerVar diagonalBoolPMF ![Prod.fst, Prod.snd] Finset.univ Finset.univ_nonempty
        (false, false) ≠
      gacsKornerVar diagonalBoolPMF ![Prod.fst, Prod.snd] Finset.univ Finset.univ_nonempty
        (true, true) := by
  have hff : (false, false) ∈ diagonalBoolPMF.support :=
    (diagonalBoolPMF_mem_support_iff (false, false)).mpr rfl
  have htt : (true, true) ∈ diagonalBoolPMF.support :=
    (diagonalBoolPMF_mem_support_iff (true, true)).mpr rfl
  rw [gacsKornerVar_of_mem_support _ _ _ _ hff, gacsKornerVar_of_mem_support _ _ _ _ htt]
  intro hEq
  let r : Setoid diagonalBoolPMF.support := Setoid.ker (fun ω : diagonalBoolPMF.support ↦ ω.1.1)
  have hle : gacsKornerSetoid diagonalBoolPMF ![Prod.fst, Prod.snd] Finset.univ
      Finset.univ_nonempty ≤ r := by
    rw [gacsKornerSetoid_def, Finset.sup_le_iff]; intro i _; fin_cases i
    · exact fun _ _ h ↦ h
    · exact fun ω₁ ω₂ h ↦ ((diagonalBoolPMF_mem_support_iff ω₁.1).mp ω₁.2).trans
        (h.trans ((diagonalBoolPMF_mem_support_iff ω₂.1).mp ω₂.2).symm)
  exact Bool.false_ne_true (hle (Quotient.eq.mp hEq))

/-- On `diagonalBoolPMF`, $C_{\mathrm{GK}}(\mathrm{fst}; \mathrm{snd}) = \log 2$. -/
theorem diagonalBoolPMF_gacsKornerCommonInfo :
    gacsKornerCommonInfo diagonalBoolPMF ![Prod.fst, Prod.snd] Finset.univ
      Finset.univ_nonempty = Real.log 2 := by
  classical
  have hfst : diagonalBoolPMF.map Prod.fst = PMF.uniformFintype Bool := by
    ext b; rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    cases b <;> simp [PMF.uniformFintype_apply]
  have hunif : pmfShannonEntropyReal (diagonalBoolPMF.map Prod.fst) = Real.log 2 := by
    rw [hfst, (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
      Fintype.card_bool, Nat.cast_ofNat]
  refine le_antisymm ?_ ?_
  · rw [← hunif]
    obtain ⟨f, hf⟩ := exists_comp_eq_on_support_gacsKornerVar diagonalBoolPMF
      ![Prod.fst, Prod.snd] Finset.univ_nonempty (Finset.mem_univ 0)
    have hmap : diagonalBoolPMF.map (gacsKornerVar diagonalBoolPMF ![Prod.fst, Prod.snd]
        Finset.univ Finset.univ_nonempty) = (diagonalBoolPMF.map Prod.fst).map f := by
      rw [PMF.map_comp]; ext q; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hp0 : diagonalBoolPMF ω = 0
      · simp [hp0]
      · have hfx := hf ω (pos_iff_ne_zero.mpr hp0)
        have hiff : q = gacsKornerVar diagonalBoolPMF ![Prod.fst, Prod.snd] Finset.univ
            Finset.univ_nonempty ω ↔ q = f ω.1 := by rw [← hfx]; rfl
        by_cases hq : q = f ω.1
        · have hq' := hiff.mpr hq
          simp only [Function.comp_apply, eq_true hq', eq_true hq, ↓reduceIte]
        · have hq' : q ≠ gacsKornerVar diagonalBoolPMF ![Prod.fst, Prod.snd] Finset.univ
              Finset.univ_nonempty ω := mt hiff.mp hq
          simp only [Function.comp_apply, eq_false hq', eq_false hq, ↓reduceIte]
    rw [gacsKornerCommonInfo_def,
      pmfShannonEntropyReal_congr_fintype _ _ (diagonalBoolPMF.map _), hmap]
    exact pmfShannonEntropyReal_map_le (diagonalBoolPMF.map Prod.fst) f
  · rw [← hunif]
    refine pmfShannonEntropyReal_le_gacsKornerCommonInfo diagonalBoolPMF
      ![Prod.fst, Prod.snd] Finset.univ_nonempty Prod.fst fun i _ ↦ ⟨id, fun ω hpos ↦ ?_⟩
    have hdiag := (diagonalBoolPMF_mem_support_iff ω).mp
      ((mem_support_iff_pos diagonalBoolPMF ω).mpr hpos)
    fin_cases i <;> [rfl; exact hdiag.symm]

/-- On `Bool × Bool`, $\Dis(\content(\mathrm{fst}) \cap \content(\mathrm{snd})) = \varnothing$. -/
theorem diagonalBoolPMF_maxDiscernible_interVarContent_eq_empty :
    maxDiscernible (interVarContent (![Prod.fst, Prod.snd] : Fin 2 → Bool × Bool → Bool)
      Finset.univ) = ∅ := by
  classical
  let F : Fin 2 → Setoid (Bool × Bool) :=
    fun i ↦ Setoid.ker ((![Prod.fst, Prod.snd] : Fin 2 → Bool × Bool → Bool) i)
  have htop : Finset.univ.sup F = ⊤ := Setoid.eq_top_iff.mpr fun a b ↦
    Setoid.trans' (Finset.univ.sup F)
      (Finset.le_sup (f := F) (Finset.mem_univ 0) (show (F 0) a (a.1, b.2) from rfl))
      (Finset.le_sup (f := F) (Finset.mem_univ 1) (show (F 1) (a.1, b.2) b from rfl))
  rw [maxDiscernible_def, discernibleSetoid_interVarContent_eq_sup_ker]
  change @setoidContent (Bool × Bool) _ _ (Finset.univ.sup F) _ = ∅
  rw [htop]; exact @setoidContent_top (Bool × Bool) _ _ (Classical.decRel _)

/-- **Counterexample to unguarded Theorem 17 / Remark 19**: on `diagonalBoolPMF`,
$C_{\mathrm{GK}}(\mathrm{fst}; \mathrm{snd}) = \log 2 \neq 0 =
\Lint[\Dis(\content(\mathrm{fst}) \cap \content(\mathrm{snd}))]$. -/
theorem counterexample_theorem17_diagonalBoolPMF :
    gacsKornerCommonInfo diagonalBoolPMF ![Prod.fst, Prod.snd] Finset.univ
        Finset.univ_nonempty ≠
      interiorLossSet (fun ω ↦ (diagonalBoolPMF ω).toReal)
        (maxDiscernible (interVarContent (![Prod.fst, Prod.snd] : Fin 2 → Bool × Bool → Bool)
          Finset.univ)) := by
  rw [diagonalBoolPMF_gacsKornerCommonInfo,
    diagonalBoolPMF_maxDiscernible_interVarContent_eq_empty, interiorLossSet_empty]
  exact (Real.log_pos (by norm_num)).ne'

/-! ### Figure 4: Concrete 4-Outcome Verification -/

/-- Variable $X$ from Figure 4 on $\Omega = \mathrm{Fin}\,4$ with partition
$\{\{0\}, \{2\}, \{1, 3\}\}$. -/
def fig4VarX : Fin 4 → Fin 3 := ![0, 1, 2, 1]

/-- Definitional unfolding of `fig4VarX`. -/
lemma fig4VarX_def : fig4VarX = ![0, 1, 2, 1] := rfl

/-- Variable $Y$ from Figure 4 on $\Omega = \mathrm{Fin}\,4$ with partition
$\{\{0\}, \{1\}, \{2, 3\}\}$. -/
def fig4VarY : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- Definitional unfolding of `fig4VarY`. -/
lemma fig4VarY_def : fig4VarY = ![0, 1, 2, 2] := rfl

/-- The common information variable $Z_{\mathrm{GK}}$ of Figure 4 has partition
$\{\{0\}, \{1, 2, 3\}\}$. -/
def fig4VarZ : Fin 4 → Bool := ![false, true, true, true]

/-- Definitional unfolding of `fig4VarZ`. -/
lemma fig4VarZ_def : fig4VarZ = ![false, true, true, true] := rfl

/-- In Figure 4(c), $\content(X) \cap \content(Y)$ consists of $9$ simplices. -/
theorem fig4_content_inter :
    varContent fig4VarX ∩ varContent fig4VarY =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by
  decide

/-- In Figure 4(d), $\Dis(\content(X) \cap \content(Y)) = \content(Z_{\mathrm{GK}})$ ($7$
simplices, omitting $\{1, 2\}$ and $\{1, 2, 3\}$). -/
theorem fig4_maxDiscernible_inter :
    maxDiscernible (varContent fig4VarX ∩ varContent fig4VarY) = varContent fig4VarZ := by
  refine (maxDiscernible_unique (isDiscernible_varContent fig4VarZ) (by decide) ?_).symm
  intro R' hR' hR'_sub
  rcases isDiscernible_iff_exists_varContent.mp hR' with ⟨β, _, W, rfl⟩
  rw [Finset.subset_inter_iff, varContent_subset_iff_ker_le,
    varContent_subset_iff_ker_le] at hR'_sub
  rw [varContent_subset_iff_ker_le]; intro ω₁ ω₂ hZ
  have hW13 : W 1 = W 3 := hR'_sub.1 (by decide : fig4VarX 1 = fig4VarX 3)
  have hW23 : W 2 = W 3 := hR'_sub.2 (by decide : fig4VarY 2 = fig4VarY 3)
  fin_cases ω₁ <;> fin_cases ω₂ <;> first
    | rfl | exact (Bool.noConfusion hZ) | exact hW13.trans hW23.symm | exact hW13
    | exact (hW13.trans hW23.symm).symm | exact hW23 | exact hW13.symm | exact hW23.symm

/-- In Figure 4, $\Dis(\content(X) \cap \content(Y)) \subsetneq \content(X) \cap \content(Y)$. -/
theorem fig4_maxDiscernible_ssubset_inter :
    maxDiscernible (varContent fig4VarX ∩ varContent fig4VarY) ⊂
      varContent fig4VarX ∩ varContent fig4VarY := by
  rw [fig4_maxDiscernible_inter]; decide

/-- Under the uniform distribution on $\mathrm{Fin}\,4$, the Gács–Körner common information of
Figure 4's variables `(fig4VarX, fig4VarY)` equals the Shannon entropy of `fig4VarZ`. -/
theorem fig4_gacsKornerCommonInfo_eq :
    gacsKornerCommonInfo (PMF.uniformFintype (Fin 4)) ![fig4VarX, fig4VarY] Finset.univ
        Finset.univ_nonempty =
      pmfShannonEntropyReal ((PMF.uniformFintype (Fin 4)).map fig4VarZ) := by
  have hp : ∀ ω : Fin 4, 0 < PMF.uniformFintype (Fin 4) ω := fun ω ↦ by
    simp [PMF.uniformFintype_apply]
  have hinter : interVarContent (![fig4VarX, fig4VarY] : Fin 2 → Fin 4 → Fin 3) Finset.univ =
      varContent fig4VarX ∩ varContent fig4VarY := by
    ext S; rw [mem_interVarContent_iff, Finset.mem_inter, Fin.forall_fin_two]
    simp only [Finset.mem_univ, forall_true_left]
    exact ⟨fun ⟨_, h0, h1⟩ ↦ ⟨h0, h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨varContent_subset_outcomeComplex fig4VarX h0, h0, h1⟩⟩
  rw [gacsKornerCommonInfo_eq_interiorLossSet_maxDiscernible
      (PMF.uniformFintype (Fin 4)) hp ![fig4VarX, fig4VarY] Finset.univ_nonempty,
    hinter, fig4_maxDiscernible_inter, ← pmfShannonEntropyReal_map_eq_interiorLossSet_varContent]

end GacsKornerCommonInformation

/-! ### Section IV.C: Definitions 20 & 21 — Logarithmically Decomposable Variable Quantities -/

section LogarithmicallyDecomposable

variable {Ω A : Type*} {α : A → Type*}

/-- **Definition 20**: A **variable quantity** is a map $f : \mathcal{P}_{\mathrm{fin}}(A) \to
\mathbb{C}$ on finite subsets of $A$. -/
abbrev VariableQuantity (A : Type*) : Type _ := Finset A → ℂ

/-- The content map $\content : \mathcal{P}_{\mathrm{fin}}(A) \to
\mathcal{P}_{\mathrm{fin}}(\mathcal{P}(\Delta(\Omega)))$ sending $B \mapsto
\{\content(X_a) : a \in B\}$. -/
def contentFamilyMap [Fintype Ω] [DecidableEq Ω] [∀ a, DecidableEq (α a)]
    (X : ∀ a : A, Ω → α a) (B : Finset A) : Finset (Finset (Finset Ω)) :=
  B.image fun a ↦ varContent (X a)

/-- Definitional unfolding of `contentFamilyMap`. -/
lemma contentFamilyMap_def [Fintype Ω] [DecidableEq Ω] [∀ a, DecidableEq (α a)]
    (X : ∀ a : A, Ω → α a) (B : Finset A) :
    contentFamilyMap X B = B.image fun a ↦ varContent (X a) := rfl

/-- **Definition 21 (eq. 21)**: $f : \mathcal{P}_{\mathrm{fin}}(A) \to \mathbb{C}$ is
**logarithmically decomposable** under $p$ and $X$ if there exists
$f^* : \mathcal{P}_{\mathrm{fin}}(\mathcal{P}(\Delta(\Omega))) \to \mathcal{P}(\Delta(\Omega))$
with $f(B) = \Lint(f^*(\content(B)))$ for all $B \subseteq A$. -/
def IsLogDecomposable [Fintype Ω] [DecidableEq Ω] [∀ a, DecidableEq (α a)]
    (p : PMF Ω) (X : ∀ a : A, Ω → α a) (f : VariableQuantity A) : Prop :=
  ∃ fStar : Finset (Finset (Finset Ω)) → Finset (Finset Ω),
    (∀ C, fStar C ⊆ outcomeComplex Ω) ∧
      ∀ B : Finset A,
        f B = (interiorLossSet (fun ω ↦ (p ω).toReal) (fStar (contentFamilyMap X B)) : ℂ)

/-- Definitional unfolding of `IsLogDecomposable`. -/
lemma isLogDecomposable_def [Fintype Ω] [DecidableEq Ω] [∀ a, DecidableEq (α a)]
    (p : PMF Ω) (X : ∀ a : A, Ω → α a) (f : VariableQuantity A) :
    IsLogDecomposable p X f =
      (∃ fStar : Finset (Finset (Finset Ω)) → Finset (Finset Ω),
        (∀ C, fStar C ⊆ outcomeComplex Ω) ∧
          ∀ B : Finset A,
            f B = (interiorLossSet (fun ω ↦ (p ω).toReal)
              (fStar (contentFamilyMap X B)) : ℂ)) := rfl

private lemma interVarContent_eq_filter_contentFamilyMap [Fintype Ω] [DecidableEq Ω]
    [∀ a, DecidableEq (α a)] (X : ∀ a : A, Ω → α a) (B : Finset A) :
    interVarContent X B =
      (outcomeComplex Ω).filter fun S ↦ ∀ U ∈ contentFamilyMap X B, S ∈ U := by
  ext S; simp [mem_interVarContent_iff, contentFamilyMap_def]

/-- **Joint Shannon entropy is logarithmically decomposable**, with $f^*(C) = \bigcup_{U \in C} U
\cap \Delta(\Omega)$. -/
theorem isLogDecomposable_jointSubsetEntropy [Fintype Ω] [DecidableEq Ω]
    [∀ a, DecidableEq (α a)] (p : PMF Ω) (X : ∀ a : A, Ω → α a) :
    IsLogDecomposable p X (fun B ↦ (jointSubsetEntropy p X B : ℂ)) := by
  refine ⟨fun C ↦ (C.biUnion id) ∩ outcomeComplex Ω, fun _ ↦ Finset.inter_subset_right, fun B ↦ ?_⟩
  dsimp only; rw [jointSubsetEntropy_eq_interiorLossSet_biUnion]
  have hEq : (B.biUnion fun i ↦ varContent (X i)) =
      (contentFamilyMap X B).biUnion id ∩ outcomeComplex Ω := by
    ext S; simp only [contentFamilyMap_def, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_image,
      id_eq, exists_exists_and_eq_and]
    exact ⟨fun ⟨a, haB, hSa⟩ ↦ ⟨⟨a, haB, hSa⟩, varContent_subset_outcomeComplex (X a) hSa⟩,
      fun ⟨h, _⟩ ↦ h⟩
  rw [hEq]

/-- **Multivariate co-information is logarithmically decomposable**, with $f^*(C) =
\bigcap_{U \in C} U$ for nonempty $C$ and $f^*(\varnothing) = \varnothing$. -/
theorem isLogDecomposable_coInformation [Fintype Ω] [DecidableEq Ω] [DecidableEq A]
    [∀ a, DecidableEq (α a)] (p : PMF Ω) (X : ∀ a : A, Ω → α a) :
    IsLogDecomposable p X (fun B ↦ (coInformation p X B : ℂ)) := by
  refine ⟨fun C ↦ if C.Nonempty then (outcomeComplex Ω).filter (fun S ↦ ∀ U ∈ C, S ∈ U) else ∅,
    fun C ↦ by
      dsimp only; split_ifs <;> [exact Finset.filter_subset _ _; exact Finset.empty_subset _],
    fun B ↦ ?_⟩
  dsimp only
  by_cases hB : B.Nonempty
  · have hC : (contentFamilyMap X B).Nonempty := by
      simpa [contentFamilyMap_def] using hB.image fun a ↦ varContent (X a)
    split_ifs
    rw [coInformation_eq_interiorLossSet_interVarContent p X hB,
      interVarContent_eq_filter_contentFamilyMap]
  · rw [Finset.not_nonempty_iff_eq_empty] at hB; subst hB
    simp [coInformation_def, contentFamilyMap_def]

/-- **Gács–Körner common information is logarithmically decomposable** for any distribution $p$
via $f^*(C) = \Dis_p\left(\bigcap_{U \in C} U\right)$ on nonempty $C$ and $\varnothing$ on
$\varnothing$. -/
theorem isLogDecomposable_gacsKornerCommonInfo [Fintype Ω] [DecidableEq Ω]
    [∀ a, DecidableEq (α a)] (p : PMF Ω) (X : ∀ a : A, Ω → α a) :
    IsLogDecomposable p X
      (fun B ↦ if hB : B.Nonempty then (gacsKornerCommonInfo p X B hB : ℂ) else 0) := by
  refine ⟨fun C ↦ if C.Nonempty then
      supportMaxDiscernible p ((outcomeComplex Ω).filter fun S ↦ ∀ U ∈ C, S ∈ U) else ∅,
    fun C ↦ by dsimp only; split_ifs <;>
      [exact (supportMaxDiscernible_subset p _).trans (Finset.filter_subset _ _);
       exact Finset.empty_subset _],
    fun B ↦ ?_⟩
  dsimp only
  by_cases hB : B.Nonempty
  · have hC : (contentFamilyMap X B).Nonempty := by
      simpa [contentFamilyMap_def] using hB.image fun a ↦ varContent (X a)
    split_ifs
    rw [gacsKornerCommonInfo_eq_interiorLossSet_supportMaxDiscernible p X ‹_›,
      interVarContent_eq_filter_contentFamilyMap]
  · rw [Finset.not_nonempty_iff_eq_empty] at hB; subst hB; simp [contentFamilyMap_def]

/-- **Uniform $p$-independent logarithmic decomposition of Gács–Körner common information across all
full-support distributions**: the single map $f^*(C) = \Dis\left(\bigcap_{U \in C} U\right)$
(for $C \neq \varnothing$, and $\varnothing$ for $C = \varnothing$) satisfies
$C_{\mathrm{GK}}(X_B; p) = \Lint(f^*(\content(B)))$ simultaneously for every full-support $p$. -/
theorem gacsKornerCommonInfo_logDecomposable_formula_of_pos [Fintype Ω] [DecidableEq Ω]
    [∀ a, DecidableEq (α a)] (X : ∀ a : A, Ω → α a) :
    let fStar : Finset (Finset (Finset Ω)) → Finset (Finset Ω) := fun C ↦
      if C.Nonempty then maxDiscernible ((outcomeComplex Ω).filter fun S ↦ ∀ U ∈ C, S ∈ U)
      else ∅
    (∀ C, fStar C ⊆ outcomeComplex Ω) ∧
      ∀ (p : PMF Ω), (∀ ω, 0 < p ω) → ∀ B : Finset A,
        (if hB : B.Nonempty then (gacsKornerCommonInfo p X B hB : ℂ) else 0) =
          (interiorLossSet (fun ω ↦ (p ω).toReal) (fStar (contentFamilyMap X B)) : ℂ) := by
  intro fStar
  refine ⟨fun C ↦ by dsimp only [fStar]; split_ifs <;>
      [exact (isDiscernible_maxDiscernible _).subset_outcomeComplex; exact Finset.empty_subset _],
    fun p hp B ↦ ?_⟩
  by_cases hB : B.Nonempty
  · have hC : (contentFamilyMap X B).Nonempty := by
      simpa [contentFamilyMap_def] using hB.image fun a ↦ varContent (X a)
    dsimp only [fStar]
    split_ifs
    rw [gacsKornerCommonInfo_eq_interiorLossSet_maxDiscernible p hp X ‹_›,
      interVarContent_eq_filter_contentFamilyMap]
  · rw [Finset.not_nonempty_iff_eq_empty] at hB; subst hB; simp [fStar, contentFamilyMap_def]

/-- **Gács–Körner common information is logarithmically decomposable under full support** with
the $p$-independent operation $f^*(C) = \Dis\left(\bigcap_{U \in C} U\right)$ (and $\varnothing$
at $C = \varnothing$). -/
theorem isLogDecomposable_gacsKornerCommonInfo_of_pos [Fintype Ω] [DecidableEq Ω]
    [∀ a, DecidableEq (α a)] (p : PMF Ω) (hp : ∀ ω, 0 < p ω) (X : ∀ a : A, Ω → α a) :
    IsLogDecomposable p X
      (fun B ↦ if hB : B.Nonempty then (gacsKornerCommonInfo p X B hB : ℂ) else 0) :=
  let h := gacsKornerCommonInfo_logDecomposable_formula_of_pos X
  ⟨_, h.1, h.2 p hp⟩

end LogarithmicallyDecomposable

end Papers.arxiv_2305_07554
