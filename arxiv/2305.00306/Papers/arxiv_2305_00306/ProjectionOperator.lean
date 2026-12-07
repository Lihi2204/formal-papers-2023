module

/- Source paper attribution (adapted work):
   Adapted from: Dmitrii A. Serkov, "On a construction of a partially
   non-anticipative multiselector and its applications to dynamic optimization
   problems", arXiv:2305.00306 (v2), https://arxiv.org/abs/2305.00306.
   Copyright (c) 2023 Dmitrii A. Serkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_2305_00306.Basic

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.Set.Finite.Range

/-!
# Projection Operators for Partially Non-Anticipative Multiselectors

Explicit single-set, family, and finite-step iterated non-anticipative projection operators on
multifunctions between disturbance and trajectory spaces, formalizing Section 4 of Dmitrii A.
Serkov, *On a construction of a partially non-anticipative multiselector and its applications to
dynamic optimization problems* (`arXiv:2305.00306v2`).

All results are developed at full generality over arbitrary time, state, and disturbance carriers
`T X Y : Type*` and arbitrary observation families, together with concrete specializations to
the prefix filtration `Papers.arxiv_2305_00306.intervalFiltration t₀ ϑ` on the compact real
interval `[t₀, ϑ]`.

## Main declarations

- **Single-set projection operator $\langle \alpha \rangle_A$**:
  - `Papers.arxiv_2305_00306.singleProj`,
    `Papers.arxiv_2305_00306.singleProj_def`,
    `Papers.arxiv_2305_00306.singleProj_apply`,
    `Papers.arxiv_2305_00306.mem_singleProj`,
    `Papers.arxiv_2305_00306.singleProj_bot`,
    `Papers.arxiv_2305_00306.singleProj_top`,
    `Papers.arxiv_2305_00306.singleProj_univ`,
    `Papers.arxiv_2305_00306.singleProj_le`,
    `Papers.arxiv_2305_00306.singleProj_mono`,
    `Papers.arxiv_2305_00306.restrictFunctions_singleProj`.
- **Fixed points, greatest multiselector property, and idempotence**:
  - `Papers.arxiv_2305_00306.isSingleNonAnticipative_singleProj`,
    `Papers.arxiv_2305_00306.singleProj_mem_multiselectors`,
    `Papers.arxiv_2305_00306.le_singleProj_of_isSingleNonAnticipative`,
    `Papers.arxiv_2305_00306.singleProj_eq_self_iff`,
    `Papers.arxiv_2305_00306.range_singleProj_eq_nonAnticipativeSet`,
    `Papers.arxiv_2305_00306.fixedPoints_singleProj_eq_nonAnticipativeSet`,
    `Papers.arxiv_2305_00306.range_singleProj_eq_fixedPoints`,
    `Papers.arxiv_2305_00306.isGreatest_multiselectors_singleProj`,
    `Papers.arxiv_2305_00306.singleProj_eq_sSup_multiselectors`,
    `Papers.arxiv_2305_00306.singleProj_idem`.
- **Infimum upper bound and filtering criteria**:
  - `Papers.arxiv_2305_00306.le_biInf_singleProj_of_mem_multiselectors`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_eq_empty_of_effectiveDom_biInf_ne_univ`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_eq_empty_of_subset`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_filter_criteria`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_intervalFiltration_filter_criteria`.
- **Family projection $\langle \alpha \rangle_{\mathcal{H}}$ and joint fixed points**:
  - `Papers.arxiv_2305_00306.familyProj`,
    `Papers.arxiv_2305_00306.familyProj_def`,
    `Papers.arxiv_2305_00306.isGreatest_multiselectors_familyProj`,
    `Papers.arxiv_2305_00306.familyProj_mem_multiselectors`,
    `Papers.arxiv_2305_00306.isNonAnticipativeOn_familyProj`,
    `Papers.arxiv_2305_00306.familyProj_le`,
    `Papers.arxiv_2305_00306.le_familyProj_of_mem_multiselectors`,
    `Papers.arxiv_2305_00306.familyProj_mono`,
    `Papers.arxiv_2305_00306.familyProj_anti_left`,
    `Papers.arxiv_2305_00306.familyProj_eq_self_iff`,
    `Papers.arxiv_2305_00306.familyProj_empty`,
    `Papers.arxiv_2305_00306.familyProj_bot`,
    `Papers.arxiv_2305_00306.familyProj_top`,
    `Papers.arxiv_2305_00306.familyProj_idem`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_nonempty_iff_effectiveDom_familyProj`,
    `Papers.arxiv_2305_00306.nonemptyMultiselectors_eq_empty_iff_exists_familyProj_eq_empty`,
    `Papers.arxiv_2305_00306.projOperatorFamily`,
    `Papers.arxiv_2305_00306.projOperatorFamily_def`,
    `Papers.arxiv_2305_00306.mem_projOperatorFamily`,
    `Papers.arxiv_2305_00306.jointFixedPoints`,
    `Papers.arxiv_2305_00306.jointFixedPoints_def`,
    `Papers.arxiv_2305_00306.mem_jointFixedPoints`,
    `Papers.arxiv_2305_00306.jointFixedPoints_eq_biInter_projOperatorFamily`,
    `Papers.arxiv_2305_00306.jointFixedPoints_eq_nonAnticipativeSet`,
    `Papers.arxiv_2305_00306.familyProj_singleton`,
    `Papers.arxiv_2305_00306.familyProj_singleton_eq_singleProj`.
- **Piecewise trajectory filtering**:
  - `Papers.arxiv_2305_00306.piecewiseFilter`,
    `Papers.arxiv_2305_00306.piecewiseFilter_def`,
    `Papers.arxiv_2305_00306.piecewiseFilter_of_mem`,
    `Papers.arxiv_2305_00306.piecewiseFilter_of_notMem`,
    `Papers.arxiv_2305_00306.mem_piecewiseFilter`,
    `Papers.arxiv_2305_00306.piecewiseFilter_le`,
    `Papers.arxiv_2305_00306.restrictFunctions_piecewiseFilter_eq`,
    `Papers.arxiv_2305_00306.IsSingleNonAnticipative.singleProj_of_subset`,
    `Papers.arxiv_2305_00306.IsSingleNonAnticipative.singleProj_prefixInterval`.
- **Iterated projections along finite chains**:
  - `Papers.arxiv_2305_00306.iteratedProj`,
    `Papers.arxiv_2305_00306.iteratedProj_def`,
    `Papers.arxiv_2305_00306.iteratedProj_nil`,
    `Papers.arxiv_2305_00306.iteratedProj_cons`,
    `Papers.arxiv_2305_00306.iteratedProj_singleton`,
    `Papers.arxiv_2305_00306.iteratedProj_append`,
    `Papers.arxiv_2305_00306.iteratedProj_le`,
    `Papers.arxiv_2305_00306.iteratedProj_mono`,
    `Papers.arxiv_2305_00306.iteratedProj_eq_familyProj_of_isChain`,
    `Papers.arxiv_2305_00306.iteratedProj_ofFn_eq_familyProj`,
    `Papers.arxiv_2305_00306.iteratedProj_prefixInterval_eq_familyProj`,
    `Papers.arxiv_2305_00306.finsetChainTuple`,
    `Papers.arxiv_2305_00306.strictMono_finsetChainTuple`,
    `Papers.arxiv_2305_00306.le_iff_subset_finsetChainTuple`,
    `Papers.arxiv_2305_00306.monotone_finsetChainTuple`,
    `Papers.arxiv_2305_00306.range_finsetChainTuple`,
    `Papers.arxiv_2305_00306.finsetChainProj`,
    `Papers.arxiv_2305_00306.finsetChainProj_def`,
    `Papers.arxiv_2305_00306.finsetChainProj_eq_familyProj`.
- **Maximal common stems and finite disturbance sets**:
  - `Papers.arxiv_2305_00306.commonStems`,
    `Papers.arxiv_2305_00306.commonStems_def`,
    `Papers.arxiv_2305_00306.mem_commonStems`,
    `Papers.arxiv_2305_00306.commonStems_symm`,
    `Papers.arxiv_2305_00306.commonStems_self`,
    `Papers.arxiv_2305_00306.maxStem`,
    `Papers.arxiv_2305_00306.maxStem_def`,
    `Papers.arxiv_2305_00306.mem_maxStem`,
    `Papers.arxiv_2305_00306.subset_maxStem_of_mem_commonStems`,
    `Papers.arxiv_2305_00306.maxStem_symm`,
    `Papers.arxiv_2305_00306.domRestrict_maxStem_eq`,
    `Papers.arxiv_2305_00306.eqOn_maxStem`,
    `Papers.arxiv_2305_00306.maxStem_mem_commonStems_iff`,
    `Papers.arxiv_2305_00306.stemFiltration`,
    `Papers.arxiv_2305_00306.stemFiltration_def`,
    `Papers.arxiv_2305_00306.mem_stemFiltration`,
    `Papers.arxiv_2305_00306.maxStem_mem_stemFiltration`,
    `Papers.arxiv_2305_00306.stemFiltration_subset`,
    `Papers.arxiv_2305_00306.stemFiltration_finite`,
    `Papers.arxiv_2305_00306.stemFiltration_nonempty`,
    `Papers.arxiv_2305_00306.isChain_stemFiltration`,
    `Papers.arxiv_2305_00306.multiselectors_stemFiltration_eq`,
    `Papers.arxiv_2305_00306.familyProj_eq_familyProj_stemFiltration`,
    `Papers.arxiv_2305_00306.sSup_multiselectors_eq_familyProj_stemFiltration`,
    `Papers.arxiv_2305_00306.exists_stemFiltration_chain_iteratedProj`,
    `Papers.arxiv_2305_00306.sSup_multiselectors_intervalFiltration_eq_stemFiltration`.

## Source correspondence

Anchored to `SerkovDA-DGA-2023.tex` (`arXiv:2305.00306v2`),
Section 4 (`\label{Ana-oper}`, lines 750–1137):

- Eqs. `\label{def-Ana}`, `\label{Ana-isot}`: `singleProj`, `singleProj_le`,
  `singleProj_mono`.
- Lemma 2, Eqs. `\label{Ana-fix}`, `\label{Ana-idemp}`:
  `isSingleNonAnticipative_singleProj`, `singleProj_mem_multiselectors`,
  `le_singleProj_of_isSingleNonAnticipative`, `singleProj_eq_self_iff`,
  `range_singleProj_eq_nonAnticipativeSet`, `fixedPoints_singleProj_eq_nonAnticipativeSet`,
  `range_singleProj_eq_fixedPoints`, `isGreatest_multiselectors_singleProj`,
  `singleProj_eq_sSup_multiselectors`, `singleProj_idem`.
- Corollary 1, Eqs. `\label{Ana-max-est}`, `\label{AnaH-na-Om}`:
  `le_biInf_singleProj_of_mem_multiselectors`,
  `nonemptyMultiselectors_eq_empty_of_effectiveDom_biInf_ne_univ`,
  `nonemptyMultiselectors_eq_empty_of_subset`, `nonemptyMultiselectors_filter_criteria`,
  `nonemptyMultiselectors_intervalFiltration_filter_criteria`.
- Eq. `\label{Ana-max-H}`, Remark 1, and step-by-step criteria
  (lines 916–928, 1131–1137): `familyProj`, `isGreatest_multiselectors_familyProj`,
  `projOperatorFamily`, `jointFixedPoints`, `jointFixedPoints_eq_nonAnticipativeSet`,
  `familyProj_singleton`, `familyProj_singleton_eq_singleProj`,
  `nonemptyMultiselectors_nonempty_iff_effectiveDom_familyProj`,
  `nonemptyMultiselectors_eq_empty_iff_exists_familyProj_eq_empty`.
- Lemma 3, Eqs. `\label{utv-e0}`,
  `\label{utv-e2}`: `piecewiseFilter`, `restrictFunctions_piecewiseFilter_eq`.
- Corollary 2, Eq. `\label{zam1-eq}`:
  `IsSingleNonAnticipative.singleProj_of_subset`,
  `IsSingleNonAnticipative.singleProj_prefixInterval`.
- Theorem 2, Eq. `\label{fix-to-fin}`, and Remark 2
  (lines 1016–1079): `iteratedProj`, `iteratedProj_eq_familyProj_of_isChain`,
  `iteratedProj_ofFn_eq_familyProj`, `iteratedProj_prefixInterval_eq_familyProj`,
  `finsetChainTuple`, `finsetChainProj`, `finsetChainProj_eq_familyProj`.
- Corollary 3, Eqs. `\label{stnb-in-stm}`, `\label{tAA}`:
  `commonStems`, `maxStem`, `stemFiltration`, `stemFiltration_subset`, `stemFiltration_finite`,
  `stemFiltration_nonempty`, `isChain_stemFiltration`, `multiselectors_stemFiltration_eq`,
  `familyProj_eq_familyProj_stemFiltration`, `sSup_multiselectors_eq_familyProj_stemFiltration`,
  `exists_stemFiltration_chain_iteratedProj`,
  `sSup_multiselectors_intervalFiltration_eq_stemFiltration`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_00306

/-! ### 1. Single-set non-anticipative projection operator -/

section SingleProj

variable {T X Y : Type*} {Ω : Set (T → Y)} {Z : Set (T → X)}

/-- Single-set non-anticipative projection operator
$\langle \alpha \rangle_A(\omega) = \{h \in \alpha(\omega) \mid
h|_A \in \bigcap_{\omega' \in \Omega(\omega \mid A)}
\llparenthesis \alpha(\omega') \mid A \rrparenthesis\}$
of a multifunction $\alpha : \Omega \to \mathcal{P}(Z)$ at an observation set $A \subseteq T$. -/
def singleProj (A : Set T) (α : ↥Ω → Set ↥Z) (ω : ↥Ω) : Set ↥Z :=
  {h ∈ α ω | A.domRestrict h.1 ∈ ⋂ ω' ∈ disturbanceGerm A ω, restrictFunctions A (α ω')}

/-- Definitional unfolding of `singleProj` as a multifunction. -/
theorem singleProj_def (A : Set T) (α : ↥Ω → Set ↥Z) :
    singleProj A α = fun ω ↦
      {h ∈ α ω | A.domRestrict h.1 ∈ ⋂ ω' ∈ disturbanceGerm A ω, restrictFunctions A (α ω')} := by
  rfl

/-- Pointwise evaluation of `singleProj`. -/
theorem singleProj_apply (A : Set T) (α : ↥Ω → Set ↥Z) (ω : ↥Ω) :
    singleProj A α ω =
      {h ∈ α ω | A.domRestrict h.1 ∈ ⋂ ω' ∈ disturbanceGerm A ω, restrictFunctions A (α ω')} := by
  rfl

@[simp, grind =]
theorem mem_singleProj {A : Set T} {α : ↥Ω → Set ↥Z} {ω : ↥Ω} {h : ↥Z} :
    h ∈ singleProj A α ω ↔
      h ∈ α ω ∧ ∀ ω' ∈ disturbanceGerm A ω, A.domRestrict h.1 ∈ restrictFunctions A (α ω') := by
  simp only [singleProj_apply, Set.mem_ofPred_eq, Set.mem_iInter]

@[simp]
theorem singleProj_bot (A : Set T) :
    singleProj A (⊥ : ↥Ω → Set ↥Z) = ⊥ := by
  ext ω h
  simp only [mem_singleProj, Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, false_and]

@[simp]
theorem singleProj_top (A : Set T) :
    singleProj A (⊤ : ↥Ω → Set ↥Z) = ⊤ := by
  ext ω h
  simp only [mem_singleProj, Pi.top_apply, Set.top_eq_univ, Set.mem_univ, true_and, iff_true]
  intro _ _
  exact restrict_mem_restrictFunctions (Set.mem_univ h)

@[simp]
theorem singleProj_univ (α : ↥Ω → Set ↥Z) :
    singleProj (Set.univ : Set T) α = α := by
  ext ω h
  simp only [mem_singleProj, disturbanceGerm_univ, Set.mem_singleton_iff, forall_eq,
    and_iff_left_iff_imp]
  exact restrict_mem_restrictFunctions

/-- Non-expansiveness $\langle \alpha \rangle_A \sqsubseteq \alpha$ of the single-set projection
operator. -/
theorem singleProj_le (A : Set T) (α : ↥Ω → Set ↥Z) :
    singleProj A α ≤ α :=
  fun _ _ hh ↦ (mem_singleProj.mp hh).1

/-- Isotonicity $\alpha \sqsubseteq \beta \Rightarrow \langle \alpha \rangle_A \sqsubseteq
\langle \beta \rangle_A$ of the single-set projection operator. -/
theorem singleProj_mono (A : Set T) {α β : ↥Ω → Set ↥Z} (h : α ≤ β) :
    singleProj A α ≤ singleProj A β := by
  rw [multifunction_le_iff] at h ⊢
  intro ω z hz
  rw [mem_singleProj] at hz ⊢
  exact ⟨h ω hz.1, fun ω' hω' ↦ restrictFunctions_mono (h ω') (hz.2 ω' hω')⟩

/-- The $A$-restriction of $\langle \alpha \rangle_A(\omega)$ is the intersection of the
$A$-restrictions of $\alpha(\omega')$ over all $\omega' \in \Omega(\omega \mid A)$. -/
theorem restrictFunctions_singleProj (A : Set T) (α : ↥Ω → Set ↥Z) (ω : ↥Ω) :
    restrictFunctions A (singleProj A α ω) =
      ⋂ ω' ∈ disturbanceGerm A ω, restrictFunctions A (α ω') := by
  ext ξ
  simp only [mem_restrictFunctions, mem_singleProj, Set.mem_iInter]
  constructor
  · rintro ⟨h, ⟨_, hmem⟩, rfl⟩ ω' hω'
    exact hmem ω' hω'
  · intro hξ
    obtain ⟨h, hh, rfl⟩ := hξ ω (self_mem_disturbanceGerm A ω)
    exact ⟨h, ⟨hh, hξ⟩, rfl⟩

/-! ### 2. Fixed points, greatest multiselector property, and idempotence -/

/-- For every observation set $A \subseteq T$ and multifunction $\alpha$, the projection
$\langle \alpha \rangle_A$ is $A$-non-anticipative. -/
theorem isSingleNonAnticipative_singleProj (A : Set T) (α : ↥Ω → Set ↥Z) :
    IsSingleNonAnticipative A (singleProj A α) := by
  rw [isSingleNonAnticipative_def]
  intro ω₁ ω₂ hω
  rw [restrictFunctions_singleProj, restrictFunctions_singleProj,
    disturbanceGerm_eq_of_mem (mem_disturbanceGerm.mpr hω)]

/-- The projection $\langle \alpha \rangle_A$ belongs to the set $\mathbf{N}_{(\{A\})}[\alpha]$ of
$\{A\}$-non-anticipative multiselectors of $\alpha$. -/
theorem singleProj_mem_multiselectors (A : Set T) (α : ↥Ω → Set ↥Z) :
    singleProj A α ∈ multiselectors {A} α := by
  rw [mem_multiselectors, isNonAnticipativeOn_singleton]
  exact ⟨isSingleNonAnticipative_singleProj A α, singleProj_le A α⟩

/-- Every $A$-non-anticipative multifunction $\beta \sqsubseteq \alpha$ satisfies
$\beta \sqsubseteq \langle \alpha \rangle_A$. -/
theorem le_singleProj_of_isSingleNonAnticipative {A : Set T} {β α : ↥Ω → Set ↥Z}
    (hβ : IsSingleNonAnticipative A β) (hle : β ≤ α) :
    β ≤ singleProj A α := by
  rw [multifunction_le_iff] at hle ⊢
  intro ω z hz
  rw [mem_singleProj]
  refine ⟨hle ω hz, fun ω' hω' ↦ ?_⟩
  have heq : restrictFunctions A (β ω) = restrictFunctions A (β ω') :=
    hβ.restrictFunctions_eq (mem_disturbanceGerm.mp hω').symm
  exact restrictFunctions_mono (hle ω') (heq ▸ restrict_mem_restrictFunctions hz)

/-- A multifunction $\beta$ is a fixed point of $\langle \cdot \rangle_A$ if and only if $\beta$ is
$A$-non-anticipative. -/
theorem singleProj_eq_self_iff {A : Set T} {β : ↥Ω → Set ↥Z} :
    singleProj A β = β ↔ IsSingleNonAnticipative A β :=
  ⟨fun h ↦ h ▸ isSingleNonAnticipative_singleProj A β,
    fun h ↦ le_antisymm (singleProj_le A β) (le_singleProj_of_isSingleNonAnticipative h le_rfl)⟩

/-- The range of $\langle \cdot \rangle_A$ equals the set $\mathbf{N}_{(\{A\})}$ of all
$A$-non-anticipative multifunctions. -/
theorem range_singleProj_eq_nonAnticipativeSet (A : Set T) :
    Set.range (singleProj (Ω := Ω) (Z := Z) A) = nonAnticipativeSet Ω Z {A} := by
  ext β
  simp only [Set.mem_range, mem_nonAnticipativeSet, isNonAnticipativeOn_singleton]
  exact ⟨fun ⟨α, hα⟩ ↦ hα ▸ isSingleNonAnticipative_singleProj A α,
    fun hβ ↦ ⟨β, singleProj_eq_self_iff.mpr hβ⟩⟩

/-- The fixed-point set $\mathbf{Fix}(\langle \cdot \rangle_A)$ equals the set
$\mathbf{N}_{(\{A\})}$ of all $A$-non-anticipative multifunctions. -/
theorem fixedPoints_singleProj_eq_nonAnticipativeSet (A : Set T) :
    Function.fixedPoints (singleProj (Ω := Ω) (Z := Z) A) = nonAnticipativeSet Ω Z {A} := by
  ext β
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, singleProj_eq_self_iff,
    mem_nonAnticipativeSet, isNonAnticipativeOn_singleton]

/-- The range of $\langle \cdot \rangle_A$ coincides with its set of fixed points
$\mathbf{Fix}(\langle \cdot \rangle_A)$. -/
theorem range_singleProj_eq_fixedPoints (A : Set T) :
    Set.range (singleProj (Ω := Ω) (Z := Z) A) =
      Function.fixedPoints (singleProj (Ω := Ω) (Z := Z) A) :=
  (range_singleProj_eq_nonAnticipativeSet A).trans
    (fixedPoints_singleProj_eq_nonAnticipativeSet A).symm

/-- For every multifunction $\alpha$, the projection $\langle \alpha \rangle_A$ is the
$\sqsubseteq$-greatest element $\top_{\mathbf{N}_{(\{A\})}[\alpha]}$ of
$\mathbf{N}_{(\{A\})}[\alpha]$. -/
theorem isGreatest_multiselectors_singleProj (A : Set T) (α : ↥Ω → Set ↥Z) :
    IsGreatest (multiselectors {A} α) (singleProj A α) := by
  refine ⟨singleProj_mem_multiselectors A α, fun β hβ ↦ ?_⟩
  rw [mem_multiselectors, isNonAnticipativeOn_singleton] at hβ
  exact le_singleProj_of_isSingleNonAnticipative hβ.1 hβ.2

/-- Representation $\langle \alpha \rangle_A = \bigvee_{\beta \in \mathbf{N}_{(\{A\})}[\alpha]}
\beta$ of the single-set projection as the pointwise supremum of all $\{A\}$-non-anticipative
multiselectors of $\alpha$. -/
theorem singleProj_eq_sSup_multiselectors (A : Set T) (α : ↥Ω → Set ↥Z) :
    singleProj A α = sSup (multiselectors {A} α) :=
  (isGreatest_multiselectors_singleProj A α).unique (isGreatest_multiselectors_sSup {A} α)

/-- Idempotence $\langle \langle \alpha \rangle_A \rangle_A = \langle \alpha \rangle_A$ of the
single-set projection operator. -/
@[simp]
theorem singleProj_idem (A : Set T) (α : ↥Ω → Set ↥Z) :
    singleProj A (singleProj A α) = singleProj A α :=
  singleProj_eq_self_iff.mpr (isSingleNonAnticipative_singleProj A α)

/-! ### 3. Infimum upper bound and filtering criteria for nonempty-valued multiselectors -/

/-- Pointwise infimum upper bound $\beta \sqsubseteq \bigwedge_{A \in \mathcal{H}}
\langle \alpha \rangle_A$ for every $\mathcal{H}$-non-anticipative multiselector
$\beta \in \mathbf{N}_{(\mathcal{H})}[\alpha]$. -/
theorem le_biInf_singleProj_of_mem_multiselectors {ℋ : Set (Set T)} {α β : ↥Ω → Set ↥Z}
    (hβ : β ∈ multiselectors ℋ α) :
    β ≤ ⨅ A ∈ ℋ, singleProj A α := by
  rw [mem_multiselectors] at hβ
  exact le_iInf₂ fun A hA ↦
    le_singleProj_of_isSingleNonAnticipative (hβ.1.isSingleNonAnticipative hA) hβ.2

/-- If the effective domain of $\bigwedge_{A \in \mathcal{H}} \langle \alpha \rangle_A$ is not all
of $\Omega$, then $\alpha$ admits no nonempty-valued $\mathcal{H}$-non-anticipative
multiselector. -/
theorem nonemptyMultiselectors_eq_empty_of_effectiveDom_biInf_ne_univ {ℋ : Set (Set T)}
    {α : ↥Ω → Set ↥Z} (h : effectiveDom (⨅ A ∈ ℋ, singleProj A α) ≠ Set.univ) :
    nonemptyMultiselectors ℋ α = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro β hβ
  have hsub : β ∈ multiselectors ℋ α := nonemptyMultiselectors_subset_multiselectors ℋ α hβ
  have hdom : effectiveDom β = Set.univ := (mem_nonemptyMultiselectors.mp hβ).2.1
  have hle : effectiveDom β ⊆ effectiveDom (⨅ A ∈ ℋ, singleProj A α) :=
    effectiveDom_mono (le_biInf_singleProj_of_mem_multiselectors hsub)
  exact h (Set.eq_univ_of_univ_subset (hdom ▸ hle))

/-- If $\mathcal{H} \subseteq \mathcal{T}$ and $\mathbf{N}^0_{(\mathcal{H})}[\alpha] = \varnothing$,
then $\mathbf{N}^0_{(\mathcal{T})}[\alpha] = \varnothing$. -/
theorem nonemptyMultiselectors_eq_empty_of_subset {ℋ 𝒯 : Set (Set T)} (hℋ : ℋ ⊆ 𝒯)
    {α : ↥Ω → Set ↥Z} (h : nonemptyMultiselectors ℋ α = ∅) :
    nonemptyMultiselectors 𝒯 α = ∅ :=
  Set.eq_empty_of_subset (nonemptyMultiselectors_anti_left hℋ α) h

/-- Chained filtering criteria
$(\mathrm{(DOM)}[\bigwedge_{A \in \mathcal{H}} \langle \alpha \rangle_A] \neq \Omega \Rightarrow
\mathbf{N}^0_{(\mathcal{H})}[\alpha] = \varnothing) \wedge
(\mathbf{N}^0_{(\mathcal{H})}[\alpha] = \varnothing \Rightarrow
\mathbf{N}^0_{(\mathcal{T})}[\alpha] = \varnothing)$ when $\mathcal{H} \subseteq \mathcal{T}$. -/
theorem nonemptyMultiselectors_filter_criteria {ℋ 𝒯 : Set (Set T)} (hℋ : ℋ ⊆ 𝒯)
    (α : ↥Ω → Set ↥Z) :
    (effectiveDom (⨅ A ∈ ℋ, singleProj A α) ≠ Set.univ → nonemptyMultiselectors ℋ α = ∅) ∧
      (nonemptyMultiselectors ℋ α = ∅ → nonemptyMultiselectors 𝒯 α = ∅) :=
  ⟨nonemptyMultiselectors_eq_empty_of_effectiveDom_biInf_ne_univ,
    nonemptyMultiselectors_eq_empty_of_subset hℋ⟩

/-! ### 4. Family projection operator and joint fixed points -/

/-- Family non-anticipative projection operator
$\langle \alpha \rangle_{\mathcal{H}} = \top_{\mathbf{N}_{(\mathcal{H})}[\alpha]}$ sending a
multifunction $\alpha : \Omega \to \mathcal{P}(Z)$ to its $\sqsubseteq$-greatest
$\mathcal{H}$-non-anticipative multiselector. -/
def familyProj (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) : ↥Ω → Set ↥Z :=
  sSup (multiselectors ℋ α)

/-- Definitional unfolding of `familyProj`. -/
theorem familyProj_def (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    familyProj ℋ α = sSup (multiselectors ℋ α) := by rfl

/-- For every family $\mathcal{H}$ and multifunction $\alpha$,
$\langle \alpha \rangle_{\mathcal{H}}$ is the $\sqsubseteq$-greatest element of
$\mathbf{N}_{(\mathcal{H})}[\alpha]$. -/
theorem isGreatest_multiselectors_familyProj (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    IsGreatest (multiselectors ℋ α) (familyProj ℋ α) :=
  isGreatest_multiselectors_sSup ℋ α

/-- The family projection $\langle \alpha \rangle_{\mathcal{H}}$ belongs to
$\mathbf{N}_{(\mathcal{H})}[\alpha]$. -/
theorem familyProj_mem_multiselectors (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    familyProj ℋ α ∈ multiselectors ℋ α :=
  (isGreatest_multiselectors_familyProj ℋ α).1

/-- The family projection $\langle \alpha \rangle_{\mathcal{H}}$ is
$\mathcal{H}$-non-anticipative. -/
theorem isNonAnticipativeOn_familyProj (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn ℋ (familyProj ℋ α) :=
  (mem_multiselectors.mp (familyProj_mem_multiselectors ℋ α)).1

/-- Non-expansiveness $\langle \alpha \rangle_{\mathcal{H}} \sqsubseteq \alpha$ of the family
projection operator. -/
theorem familyProj_le (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    familyProj ℋ α ≤ α :=
  (mem_multiselectors.mp (familyProj_mem_multiselectors ℋ α)).2

/-- Every $\mathcal{H}$-non-anticipative multiselector
$\beta \in \mathbf{N}_{(\mathcal{H})}[\alpha]$ satisfies
$\beta \sqsubseteq \langle \alpha \rangle_{\mathcal{H}}$. -/
theorem le_familyProj_of_mem_multiselectors {ℋ : Set (Set T)} {α β : ↥Ω → Set ↥Z}
    (hβ : β ∈ multiselectors ℋ α) :
    β ≤ familyProj ℋ α :=
  (isGreatest_multiselectors_familyProj ℋ α).2 hβ

/-- Isotonicity $\alpha \sqsubseteq \beta \Rightarrow \langle \alpha \rangle_{\mathcal{H}}
\sqsubseteq \langle \beta \rangle_{\mathcal{H}}$ of the family projection operator. -/
theorem familyProj_mono (ℋ : Set (Set T)) {α β : ↥Ω → Set ↥Z} (h : α ≤ β) :
    familyProj ℋ α ≤ familyProj ℋ β :=
  sSup_le_sSup (multiselectors_mono_right ℋ h)

/-- Antitonicity $\mathcal{H} \subseteq \mathcal{H}' \Rightarrow
\langle \alpha \rangle_{\mathcal{H}'} \sqsubseteq \langle \alpha \rangle_{\mathcal{H}}$ of the
family projection in the observation family. -/
theorem familyProj_anti_left {ℋ ℋ' : Set (Set T)} (h : ℋ ⊆ ℋ') (α : ↥Ω → Set ↥Z) :
    familyProj ℋ' α ≤ familyProj ℋ α :=
  sSup_le_sSup (multiselectors_anti_left h α)

/-- A multifunction $\beta$ is fixed by $\langle \cdot \rangle_{\mathcal{H}}$ if and only if
$\beta$ is $\mathcal{H}$-non-anticipative. -/
theorem familyProj_eq_self_iff {ℋ : Set (Set T)} {β : ↥Ω → Set ↥Z} :
    familyProj ℋ β = β ↔ IsNonAnticipativeOn ℋ β :=
  ⟨fun h ↦ h ▸ isNonAnticipativeOn_familyProj ℋ β, fun h ↦
    le_antisymm (familyProj_le ℋ β)
      (le_familyProj_of_mem_multiselectors (mem_multiselectors.mpr ⟨h, le_rfl⟩))⟩

@[simp]
theorem familyProj_empty (α : ↥Ω → Set ↥Z) : familyProj (∅ : Set (Set T)) α = α :=
  familyProj_eq_self_iff.mpr (isNonAnticipativeOn_empty α)

@[simp]
theorem familyProj_bot (ℋ : Set (Set T)) : familyProj ℋ (⊥ : ↥Ω → Set ↥Z) = ⊥ :=
  le_bot_iff.mp (familyProj_le ℋ ⊥)

@[simp]
theorem familyProj_top (ℋ : Set (Set T)) : familyProj ℋ (⊤ : ↥Ω → Set ↥Z) = ⊤ :=
  familyProj_eq_self_iff.mpr (isNonAnticipativeOn_const ℋ Set.univ)

/-- Idempotence $\langle \langle \alpha \rangle_{\mathcal{H}} \rangle_{\mathcal{H}} =
\langle \alpha \rangle_{\mathcal{H}}$ of the family projection operator. -/
@[simp]
theorem familyProj_idem (ℋ : Set (Set T)) (α : ↥Ω → Set ↥Z) :
    familyProj ℋ (familyProj ℋ α) = familyProj ℋ α :=
  familyProj_eq_self_iff.mpr (isNonAnticipativeOn_familyProj ℋ α)

/-- A multifunction $\alpha$ admits a nonempty-valued $\mathcal{H}$-non-anticipative multiselector
if and only if its family projection $\langle \alpha \rangle_{\mathcal{H}}$ has full effective
domain $\Omega$. -/
theorem nonemptyMultiselectors_nonempty_iff_effectiveDom_familyProj {ℋ : Set (Set T)}
    {α : ↥Ω → Set ↥Z} :
    (nonemptyMultiselectors ℋ α).Nonempty ↔ effectiveDom (familyProj ℋ α) = Set.univ := by
  constructor
  · rintro ⟨β, hβ⟩
    have hdom : effectiveDom β = Set.univ := (mem_nonemptyMultiselectors.mp hβ).2.1
    have hle : β ≤ familyProj ℋ α :=
      le_familyProj_of_mem_multiselectors (nonemptyMultiselectors_subset_multiselectors ℋ α hβ)
    exact Set.eq_univ_of_univ_subset (hdom ▸ effectiveDom_mono hle)
  · intro hdom
    have hmem := mem_multiselectors.mp (familyProj_mem_multiselectors ℋ α)
    exact ⟨familyProj ℋ α, mem_nonemptyMultiselectors.mpr ⟨hmem.1, hdom, hmem.2⟩⟩

/-- Absence $\mathbf{N}^0_{(\mathcal{H})}[\alpha] = \varnothing$ of nonempty-valued
$\mathcal{H}$-non-anticipative multiselectors is equivalent to
$\langle \alpha \rangle_{\mathcal{H}}(\omega) = \varnothing$ for some disturbance
$\omega \in \Omega$. -/
theorem nonemptyMultiselectors_eq_empty_iff_exists_familyProj_eq_empty {ℋ : Set (Set T)}
    {α : ↥Ω → Set ↥Z} :
    nonemptyMultiselectors ℋ α = ∅ ↔ ∃ ω : ↥Ω, familyProj ℋ α ω = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, nonemptyMultiselectors_nonempty_iff_effectiveDom_familyProj,
    effectiveDom_eq_univ_iff]
  push Not
  rfl

/-- Family $\mathbf{F}_{\mathcal{H}} = \{\langle \cdot \rangle_A \mid A \in \mathcal{H}\}$ of
single-set non-anticipative projection operators indexed by $\mathcal{H}$. -/
def projOperatorFamily (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    Set ((↥Ω → Set ↥Z) → (↥Ω → Set ↥Z)) :=
  singleProj '' ℋ

/-- Definitional unfolding of `projOperatorFamily`. -/
theorem projOperatorFamily_def (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    projOperatorFamily Ω Z ℋ = singleProj '' ℋ := by rfl

@[simp, grind =]
theorem mem_projOperatorFamily {ℋ : Set (Set T)} {F : (↥Ω → Set ↥Z) → (↥Ω → Set ↥Z)} :
    F ∈ projOperatorFamily Ω Z ℋ ↔ ∃ A ∈ ℋ, singleProj A = F := Iff.rfl

/-- Set $\mathbf{Fix}(\mathbf{F}_{\mathcal{H}}) = \bigcap_{A \in \mathcal{H}}
\mathbf{Fix}(\langle \cdot \rangle_A)$ of joint fixed points of the projection operator family
$\mathbf{F}_{\mathcal{H}}$. -/
def jointFixedPoints (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    Set (↥Ω → Set ↥Z) :=
  ⋂ A ∈ ℋ, Function.fixedPoints (singleProj (Ω := Ω) (Z := Z) A)

/-- Definitional unfolding of `jointFixedPoints`. -/
theorem jointFixedPoints_def (Ω : Set (T → Y)) (Z : Set (T → X)) (ℋ : Set (Set T)) :
    jointFixedPoints Ω Z ℋ =
      ⋂ A ∈ ℋ, Function.fixedPoints (singleProj (Ω := Ω) (Z := Z) A) := by
  rfl

@[simp, grind =]
theorem mem_jointFixedPoints {ℋ : Set (Set T)} {β : ↥Ω → Set ↥Z} :
    β ∈ jointFixedPoints Ω Z ℋ ↔ ∀ A ∈ ℋ, singleProj A β = β := by
  simp only [jointFixedPoints_def, Set.mem_iInter, Function.mem_fixedPoints, Function.IsFixedPt]

/-- `jointFixedPoints` is the intersection of fixed-point sets over `projOperatorFamily`. -/
theorem jointFixedPoints_eq_biInter_projOperatorFamily (Ω : Set (T → Y)) (Z : Set (T → X))
    (ℋ : Set (Set T)) :
    jointFixedPoints Ω Z ℋ =
      ⋂ F ∈ projOperatorFamily Ω Z ℋ, Function.fixedPoints F :=
  Set.biInter_image.symm

/-- The joint fixed points $\mathbf{Fix}(\mathbf{F}_{\mathcal{H}})$ coincide with the set
$\mathbf{N}_{(\mathcal{H})}$ of all $\mathcal{H}$-non-anticipative multifunctions. -/
theorem jointFixedPoints_eq_nonAnticipativeSet (Ω : Set (T → Y)) (Z : Set (T → X))
    (ℋ : Set (Set T)) :
    jointFixedPoints Ω Z ℋ = nonAnticipativeSet Ω Z ℋ := by
  rw [jointFixedPoints_def, nonAnticipativeSet_eq_biInter]
  exact Set.iInter₂_congr fun A _ ↦ fixedPoints_singleProj_eq_nonAnticipativeSet A

/-- For a singleton observation family $\{A\}$, the family projection
$\langle \alpha \rangle_{\{A\}}$ reduces to the single-set projection
$\langle \alpha \rangle_A$. -/
@[simp]
theorem familyProj_singleton (A : Set T) (α : ↥Ω → Set ↥Z) :
    familyProj {A} α = singleProj A α :=
  (singleProj_eq_sSup_multiselectors A α).symm

/-- Operator-level equality $\langle \cdot \rangle_{\{A\}} = \langle \cdot \rangle_A$ for a
singleton observation family. -/
theorem familyProj_singleton_eq_singleProj (A : Set T) :
    familyProj (Ω := Ω) (Z := Z) {A} = singleProj A :=
  funext (familyProj_singleton A)

/-! ### 5. Piecewise trajectory filtering and preservation of non-anticipativity -/

/-- Auxiliary piecewise-filtered multifunction $\beta$ given by
$\beta(\omega) = \{h \in \alpha(\omega) \mid h|_{H_1} \in K\}$ for $\omega \in \Upsilon$ and
$\beta(\omega) = \alpha(\omega)$ for $\omega \in \Omega \setminus \Upsilon$. -/
noncomputable def piecewiseFilter (H₁ : Set T) (α : ↥Ω → Set ↥Z) (Υ : Set ↥Ω)
    (K : Set (H₁ → X)) (ω : ↥Ω) : Set ↥Z := by
  classical exact if ω ∈ Υ then {h ∈ α ω | H₁.domRestrict h.1 ∈ K} else α ω

/-- Definitional unfolding of `piecewiseFilter`. -/
theorem piecewiseFilter_def (H₁ : Set T) (α : ↥Ω → Set ↥Z) (Υ : Set ↥Ω)
    (K : Set (H₁ → X)) (ω : ↥Ω) :
    piecewiseFilter H₁ α Υ K ω =
      (let _ := Classical.propDecidable (ω ∈ Υ)
       if ω ∈ Υ then {h ∈ α ω | H₁.domRestrict h.1 ∈ K} else α ω) := by
  rfl

/-- Evaluation of `piecewiseFilter` on $\Upsilon$. -/
theorem piecewiseFilter_of_mem {H₁ : Set T} {α : ↥Ω → Set ↥Z} {Υ : Set ↥Ω}
    {K : Set (H₁ → X)} {ω : ↥Ω} (hω : ω ∈ Υ) :
    piecewiseFilter H₁ α Υ K ω = {h ∈ α ω | H₁.domRestrict h.1 ∈ K} := by
  rw [piecewiseFilter_def]
  simp only [hω, ↓reduceIte]

/-- Evaluation of `piecewiseFilter` outside $\Upsilon$. -/
theorem piecewiseFilter_of_notMem {H₁ : Set T} {α : ↥Ω → Set ↥Z} {Υ : Set ↥Ω}
    {K : Set (H₁ → X)} {ω : ↥Ω} (hω : ω ∉ Υ) :
    piecewiseFilter H₁ α Υ K ω = α ω := by
  rw [piecewiseFilter_def]
  simp only [hω, ↓reduceIte]

@[simp, grind =]
theorem mem_piecewiseFilter {H₁ : Set T} {α : ↥Ω → Set ↥Z} {Υ : Set ↥Ω}
    {K : Set (H₁ → X)} {ω : ↥Ω} {h : ↥Z} :
    h ∈ piecewiseFilter H₁ α Υ K ω ↔ h ∈ α ω ∧ (ω ∈ Υ → H₁.domRestrict h.1 ∈ K) := by
  by_cases hω : ω ∈ Υ
  · rw [piecewiseFilter_of_mem hω]
    simp only [Set.mem_ofPred_eq, hω, forall_const]
  · rw [piecewiseFilter_of_notMem hω]
    exact ⟨fun hh ↦ ⟨hh, fun hmem ↦ False.elim (hω hmem)⟩, fun hh ↦ hh.1⟩

/-- Non-expansiveness $\beta \sqsubseteq \alpha$ of `piecewiseFilter`. -/
theorem piecewiseFilter_le (H₁ : Set T) (α : ↥Ω → Set ↥Z) (Υ : Set ↥Ω) (K : Set (H₁ → X)) :
    piecewiseFilter H₁ α Υ K ≤ α :=
  fun _ _ hh ↦ (mem_piecewiseFilter.mp hh).1

private lemma restrictFunctions_piecewiseFilter_subset {H₁ H₂ : Set T} (hsub : H₁ ⊆ H₂)
    {α : ↥Ω → Set ↥Z} {Υ : Set ↥Ω} (K : Set (H₁ → X)) {ω ω' : ↥Ω}
    (hα : restrictFunctions H₂ (α ω) = restrictFunctions H₂ (α ω')) (hω : ω ∈ Υ) :
    restrictFunctions H₂ (piecewiseFilter H₁ α Υ K ω) ⊆
      restrictFunctions H₂ (piecewiseFilter H₁ α Υ K ω') := by
  intro γ hγ
  obtain ⟨h, hh, rfl⟩ := mem_restrictFunctions.mp hγ
  obtain ⟨hhα, hhK_imp⟩ := mem_piecewiseFilter.mp hh
  have hhK : H₁.domRestrict h.1 ∈ K := hhK_imp hω
  have hmem' : H₂.domRestrict h.1 ∈ restrictFunctions H₂ (α ω') :=
    hα ▸ restrict_mem_restrictFunctions hhα
  obtain ⟨h', hh'α, heq⟩ := mem_restrictFunctions.mp hmem'
  have hh'K : H₁.domRestrict h'.1 ∈ K := restrict_eq_of_subset hsub heq ▸ hhK
  exact mem_restrictFunctions.mpr ⟨h', mem_piecewiseFilter.mpr ⟨hh'α, fun _ ↦ hh'K⟩, heq⟩

/-- If $H_1 \subseteq H_2$ and $\alpha$ has identical $H_2$-restrictions across $\Upsilon \subseteq
\Omega$, then filtering trajectories on $\Upsilon$ by a condition $h|_{H_1} \in K$ preserves
equality of $H_2$-restrictions across $\Upsilon$. -/
theorem restrictFunctions_piecewiseFilter_eq {H₁ H₂ : Set T} (hsub : H₁ ⊆ H₂)
    {α : ↥Ω → Set ↥Z} {Υ : Set ↥Ω} (K : Set (H₁ → X))
    (hα : ∀ ω ∈ Υ, ∀ ω' ∈ Υ, restrictFunctions H₂ (α ω) = restrictFunctions H₂ (α ω'))
    {ω ω' : ↥Ω} (hω : ω ∈ Υ) (hω' : ω' ∈ Υ) :
    restrictFunctions H₂ (piecewiseFilter H₁ α Υ K ω) =
      restrictFunctions H₂ (piecewiseFilter H₁ α Υ K ω') :=
  Set.Subset.antisymm
    (restrictFunctions_piecewiseFilter_subset hsub K (hα ω hω ω' hω') hω)
    (restrictFunctions_piecewiseFilter_subset hsub K (hα ω' hω' ω hω) hω')

/-- If $H_1 \subseteq H_2$, applying $\langle \cdot \rangle_{H_1}$ to an $H_2$-non-anticipative
multifunction $\alpha$ preserves $H_2$-non-anticipativity. -/
theorem IsSingleNonAnticipative.singleProj_of_subset {H₁ H₂ : Set T} (hsub : H₁ ⊆ H₂)
    {α : ↥Ω → Set ↥Z} (hα : IsSingleNonAnticipative H₂ α) :
    IsSingleNonAnticipative H₂ (singleProj H₁ α) := by
  rw [isSingleNonAnticipative_def]
  intro ω₁ ω₂ h₁₂
  let Υ : Set ↥Ω := disturbanceGerm H₂ ω₁
  let K : Set (H₁ → X) := ⋂ η ∈ disturbanceGerm H₁ ω₁, restrictFunctions H₁ (α η)
  have hω₁ : ω₁ ∈ Υ := self_mem_disturbanceGerm H₂ ω₁
  have hω₂ : ω₂ ∈ Υ := mem_disturbanceGerm.mpr h₁₂.symm
  have hβ_eq : ∀ η ∈ Υ, piecewiseFilter H₁ α Υ K η = singleProj H₁ α η := by
    intro η hη
    have hη₁ : η ∈ disturbanceGerm H₁ ω₁ := disturbanceGerm_anti hsub ω₁ hη
    rw [piecewiseFilter_of_mem hη, singleProj_apply, disturbanceGerm_eq_of_mem hη₁]
  have hαΥ : ∀ η ∈ Υ, ∀ η' ∈ Υ, restrictFunctions H₂ (α η) = restrictFunctions H₂ (α η') := by
    intro η hη η' hη'
    exact hα.restrictFunctions_eq ((mem_disturbanceGerm.mp hη).trans
      (mem_disturbanceGerm.mp hη').symm)
  rw [← hβ_eq ω₁ hω₁, ← hβ_eq ω₂ hω₂]
  exact restrictFunctions_piecewiseFilter_eq hsub K hαΥ hω₁ hω₂

/-! ### 6. Iterated projections along finite inclusion chains -/

/-- Iterated non-anticipative projection
$\langle \ldots \langle \alpha \rangle_{H_k} \ldots \rangle_{H_1}$ along a list
$[H_1, \ldots, H_k]$ of observation sets, applying projections from right to left. -/
def iteratedProj (L : List (Set T)) (α : ↥Ω → Set ↥Z) : ↥Ω → Set ↥Z := L.foldr singleProj α

/-- Definitional unfolding of `iteratedProj`. -/
theorem iteratedProj_def (L : List (Set T)) (α : ↥Ω → Set ↥Z) :
    iteratedProj L α = L.foldr singleProj α := by rfl

@[simp]
theorem iteratedProj_nil (α : ↥Ω → Set ↥Z) : iteratedProj ([] : List (Set T)) α = α := by rfl

@[simp]
theorem iteratedProj_cons (A : Set T) (L : List (Set T)) (α : ↥Ω → Set ↥Z) :
    iteratedProj (A :: L) α = singleProj A (iteratedProj L α) := by rfl

/-- On a singleton list $[A]$, `iteratedProj` agrees with `singleProj A`. -/
theorem iteratedProj_singleton (A : Set T) (α : ↥Ω → Set ↥Z) :
    iteratedProj [A] α = singleProj A α := by rfl

/-- `iteratedProj` converts list concatenation into composition of iterated projections. -/
theorem iteratedProj_append (L₁ L₂ : List (Set T)) (α : ↥Ω → Set ↥Z) :
    iteratedProj (L₁ ++ L₂) α = iteratedProj L₁ (iteratedProj L₂ α) := List.foldr_append

/-- Non-expansiveness `iteratedProj L α ≤ α` of iterated projection. -/
theorem iteratedProj_le (L : List (Set T)) (α : ↥Ω → Set ↥Z) : iteratedProj L α ≤ α := by
  induction L with
  | nil => exact le_rfl
  | cons A L ih => exact (singleProj_le A (iteratedProj L α)).trans ih

/-- Isotonicity of `iteratedProj` in the multifunction $\alpha$. -/
theorem iteratedProj_mono (L : List (Set T)) {α β : ↥Ω → Set ↥Z} (h : α ≤ β) :
    iteratedProj L α ≤ iteratedProj L β := by
  induction L with
  | nil => exact h
  | cons A L ih => exact singleProj_mono A ih

private lemma le_iteratedProj_of_isNonAnticipativeOn {L : List (Set T)} {β α : ↥Ω → Set ↥Z}
    (hβ : IsNonAnticipativeOn {A | A ∈ L} β) (hle : β ≤ α) :
    β ≤ iteratedProj L α := by
  induction L with
  | nil => exact hle
  | cons A L ih =>
    have hA : IsSingleNonAnticipative A β := hβ.isSingleNonAnticipative List.mem_cons_self
    have hL : IsNonAnticipativeOn {B | B ∈ L} β :=
      hβ.mono fun _ hB ↦ List.mem_cons_of_mem A hB
    exact le_singleProj_of_isSingleNonAnticipative hA (ih hL)

private lemma isNonAnticipativeOn_iteratedProj_of_pairwise {L : List (Set T)}
    (hL : L.Pairwise (· ⊆ ·)) (α : ↥Ω → Set ↥Z) :
    IsNonAnticipativeOn {A | A ∈ L} (iteratedProj L α) := by
  induction L with
  | nil =>
    rw [isNonAnticipativeOn_def]
    exact fun _ hA ↦ False.elim (List.not_mem_nil hA)
  | cons A L ih =>
    obtain ⟨hAL, hL'⟩ := List.pairwise_cons.mp hL
    rw [isNonAnticipativeOn_def]
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hBL
    · exact isSingleNonAnticipative_singleProj B (iteratedProj L α)
    · exact ((ih hL').isSingleNonAnticipative hBL).singleProj_of_subset (hAL B hBL)

/-- For any list $L$ of observation sets forming an inclusion chain
$H_1 \subseteq \cdots \subseteq H_k$, the iterated projection `iteratedProj L α` equals the family
projection $\langle \alpha \rangle_{\{A \mid A \in L\}}$. -/
theorem iteratedProj_eq_familyProj_of_isChain {L : List (Set T)} (hL : L.IsChain (· ⊆ ·))
    (α : ↥Ω → Set ↥Z) :
    iteratedProj L α = familyProj {A | A ∈ L} α := by
  have hpair : L.Pairwise (· ⊆ ·) := List.isChain_iff_pairwise.mp hL
  apply le_antisymm
  · exact le_familyProj_of_mem_multiselectors
      (mem_multiselectors.mpr ⟨isNonAnticipativeOn_iteratedProj_of_pairwise hpair α,
        iteratedProj_le L α⟩)
  · exact le_iteratedProj_of_isNonAnticipativeOn
      (isNonAnticipativeOn_familyProj {A | A ∈ L} α) (familyProj_le {A | A ∈ L} α)

/-- For any monotone tuple $H : \mathrm{Fin}\,k \to \mathcal{P}(T)$ of observation sets
($i \le j \Rightarrow H_i \subseteq H_j$), the iterated projection
$\langle \ldots \langle \alpha \rangle_{H_k} \ldots \rangle_{H_1}$ coincides with the family
projection $\langle \alpha \rangle_{\{H_1, \ldots, H_k\}}$. -/
theorem iteratedProj_ofFn_eq_familyProj {k : ℕ} {H : Fin k → Set T} (hH : Monotone H)
    (α : ↥Ω → Set ↥Z) :
    iteratedProj (List.ofFn H) α = familyProj (Set.range H) α := by
  have hchain : (List.ofFn H).IsChain (· ⊆ ·) :=
    List.isChain_ofFn.mpr fun i hi ↦ hH (Fin.mk_le_mk.mpr (Nat.le_succ i))
  have hset : {A | A ∈ List.ofFn H} = Set.range H := by
    ext A
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]
  rw [iteratedProj_eq_familyProj_of_isChain hchain α, hset]

/-- Canonical strictly increasing enumeration $H : \mathrm{Fin}\,|\mathcal{S}| \to \mathcal{P}(T)$
of a finite inclusion chain $\mathcal{S}$ of subsets of $T$. -/
noncomputable def finsetChainTuple (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) : Fin 𝒮.card → Set T :=
  let _ : DecidableLE (Set T) := Classical.decRel _
  let _ : LinearOrder ↥(𝒮 : Set (Set T)) := h𝒮.lt_of_le.linearOrder
  fun i ↦ ((Finset.univ : Finset ↥(𝒮 : Set (Set T))).orderEmbOfFin (Fintype.card_coe 𝒮) i).1

/-- Strict monotonicity ($i < j \Rightarrow H_i \subset H_j$) of `finsetChainTuple`. -/
theorem strictMono_finsetChainTuple (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) :
    StrictMono (finsetChainTuple 𝒮 h𝒮) := by
  let _ : DecidableLE (Set T) := Classical.decRel _
  let _ : LinearOrder ↥(𝒮 : Set (Set T)) := h𝒮.lt_of_le.linearOrder
  intro i j hij
  exact ((Finset.univ : Finset ↥(𝒮 : Set (Set T))).orderEmbOfFin
    (Fintype.card_coe 𝒮)).strictMono hij

/-- Order-embedding property $i \le j \Leftrightarrow H_i \subseteq H_j$ of `finsetChainTuple`. -/
theorem le_iff_subset_finsetChainTuple (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) (i j : Fin 𝒮.card) :
    i ≤ j ↔ finsetChainTuple 𝒮 h𝒮 i ⊆ finsetChainTuple 𝒮 h𝒮 j := by
  let _ : DecidableLE (Set T) := Classical.decRel _
  let _ : LinearOrder ↥(𝒮 : Set (Set T)) := h𝒮.lt_of_le.linearOrder
  exact (((Finset.univ : Finset ↥(𝒮 : Set (Set T))).orderEmbOfFin
    (Fintype.card_coe 𝒮)).le_iff_le).symm

/-- Monotonicity of `finsetChainTuple`. -/
theorem monotone_finsetChainTuple (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) :
    Monotone (finsetChainTuple 𝒮 h𝒮) :=
  (strictMono_finsetChainTuple 𝒮 h𝒮).monotone

/-- The range of `finsetChainTuple 𝒮 h𝒮` is the underlying set of $\mathcal{S}$. -/
@[simp]
theorem range_finsetChainTuple (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) :
    Set.range (finsetChainTuple 𝒮 h𝒮) = (𝒮 : Set (Set T)) := by
  let _ : DecidableLE (Set T) := Classical.decRel _
  let _ : LinearOrder ↥(𝒮 : Set (Set T)) := h𝒮.lt_of_le.linearOrder
  let e := (Finset.univ : Finset ↥(𝒮 : Set (Set T))).orderEmbOfFin (Fintype.card_coe 𝒮)
  have hrange : Set.range e = Set.univ := by
    simpa only [Finset.coe_univ] using
      Finset.range_orderEmbOfFin (Finset.univ : Finset ↥(𝒮 : Set (Set T))) (Fintype.card_coe 𝒮)
  ext A
  simp only [finsetChainTuple, Set.mem_range, Finset.mem_coe]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hA ↦ ?_⟩
  have hmem : (⟨A, hA⟩ : ↥(𝒮 : Set (Set T))) ∈ Set.range e := hrange.symm ▸ Set.mem_univ _
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, congr_arg Subtype.val hi⟩

/-- Iterated non-anticipative projection along the canonical increasing enumeration of a finite
inclusion chain $\mathcal{S}$. -/
noncomputable def finsetChainProj (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) (α : ↥Ω → Set ↥Z) : ↥Ω → Set ↥Z :=
  iteratedProj (List.ofFn (finsetChainTuple 𝒮 h𝒮)) α

/-- Definitional unfolding of `finsetChainProj`. -/
theorem finsetChainProj_def (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) (α : ↥Ω → Set ↥Z) :
    finsetChainProj 𝒮 h𝒮 α = iteratedProj (List.ofFn (finsetChainTuple 𝒮 h𝒮)) α := by
  rfl

/-- For any finite inclusion chain $\mathcal{S}$, the canonical iterated projection
`finsetChainProj 𝒮 h𝒮 α` equals $\langle \alpha \rangle_{\mathcal{S}}$. -/
theorem finsetChainProj_eq_familyProj (𝒮 : Finset (Set T))
    (h𝒮 : IsChain (· ⊆ ·) (𝒮 : Set (Set T))) (α : ↥Ω → Set ↥Z) :
    finsetChainProj 𝒮 h𝒮 α = familyProj (𝒮 : Set (Set T)) α := by
  rw [finsetChainProj_def, iteratedProj_ofFn_eq_familyProj (monotone_finsetChainTuple 𝒮 h𝒮),
    range_finsetChainTuple]

end SingleProj

/-! ### 7. Maximal common stems and finite disturbance sets -/

section CommonStems

variable {T X Y : Type*} {𝒯 : Set (Set T)} {Ω : Set (T → Y)} {Z : Set (T → X)}

/-- Set $\mathbf{s}(\omega, \omega') = \{H \in \mathcal{T} \mid \omega|_H = \omega'|_H\}$ of
observation sets in $\mathcal{T}$ on which two disturbances $\omega, \omega' \in \Omega$ agree. -/
def commonStems (𝒯 : Set (Set T)) (ω ω' : ↥Ω) : Set (Set T) :=
  {H ∈ 𝒯 | H.domRestrict ω.1 = H.domRestrict ω'.1}

/-- Definitional unfolding of `commonStems`. -/
theorem commonStems_def (𝒯 : Set (Set T)) (ω ω' : ↥Ω) :
    commonStems 𝒯 ω ω' = {H ∈ 𝒯 | H.domRestrict ω.1 = H.domRestrict ω'.1} := by rfl

@[simp, grind =]
theorem mem_commonStems {𝒯 : Set (Set T)} {ω ω' : ↥Ω} {H : Set T} :
    H ∈ commonStems 𝒯 ω ω' ↔ H ∈ 𝒯 ∧ H.domRestrict ω.1 = H.domRestrict ω'.1 := Iff.rfl

/-- Symmetry $\mathbf{s}(\omega, \omega') = \mathbf{s}(\omega', \omega)$ of common stems. -/
theorem commonStems_symm (𝒯 : Set (Set T)) (ω ω' : ↥Ω) :
    commonStems 𝒯 ω ω' = commonStems 𝒯 ω' ω := by
  ext H
  simp only [mem_commonStems, eq_comm]

@[simp]
theorem commonStems_self (𝒯 : Set (Set T)) (ω : ↥Ω) :
    commonStems 𝒯 ω ω = 𝒯 := by
  ext H
  simp only [mem_commonStems, and_true]

/-- Maximal common stem $\mathbf{\overline{s}}(\omega, \omega') =
\bigcup_{H \in \mathbf{s}(\omega, \omega')} H$ of two disturbances $\omega, \omega' \in \Omega$
with respect to an observation family $\mathcal{T}$. -/
def maxStem (𝒯 : Set (Set T)) (ω ω' : ↥Ω) : Set T :=
  ⋃₀ commonStems 𝒯 ω ω'

/-- Definitional unfolding of `maxStem`. -/
theorem maxStem_def (𝒯 : Set (Set T)) (ω ω' : ↥Ω) :
    maxStem 𝒯 ω ω' = ⋃₀ commonStems 𝒯 ω ω' := by rfl

@[simp, grind =]
theorem mem_maxStem {𝒯 : Set (Set T)} {ω ω' : ↥Ω} {t : T} :
    t ∈ maxStem 𝒯 ω ω' ↔ ∃ H ∈ commonStems 𝒯 ω ω', t ∈ H :=
  Set.mem_sUnion

/-- Every common stem $H \in \mathbf{s}(\omega, \omega')$ is contained in
$\mathbf{\overline{s}}(\omega, \omega')$. -/
theorem subset_maxStem_of_mem_commonStems {𝒯 : Set (Set T)} {ω ω' : ↥Ω} {H : Set T}
    (hH : H ∈ commonStems 𝒯 ω ω') :
    H ⊆ maxStem 𝒯 ω ω' :=
  Set.subset_sUnion_of_mem hH

/-- Symmetry $\mathbf{\overline{s}}(\omega, \omega') = \mathbf{\overline{s}}(\omega', \omega)$ of
the maximal common stem. -/
theorem maxStem_symm (𝒯 : Set (Set T)) (ω ω' : ↥Ω) :
    maxStem 𝒯 ω ω' = maxStem 𝒯 ω' ω := by
  rw [maxStem_def, maxStem_def, commonStems_symm]

/-- Any two disturbances $\omega, \omega' \in \Omega$ agree on their maximal common stem
$\mathbf{\overline{s}}(\omega, \omega')$. -/
theorem domRestrict_maxStem_eq (𝒯 : Set (Set T)) (ω ω' : ↥Ω) :
    (maxStem 𝒯 ω ω').domRestrict ω.1 = (maxStem 𝒯 ω ω').domRestrict ω'.1 := by
  ext ⟨t, ht⟩
  obtain ⟨H, hH, htH⟩ := mem_maxStem.mp ht
  exact congr_fun hH.2 ⟨t, htH⟩

@[simp]
theorem eqOn_maxStem (𝒯 : Set (Set T)) (ω ω' : ↥Ω) :
    Set.EqOn ω.1 ω'.1 (maxStem 𝒯 ω ω') :=
  Set.domRestrict_eq_domRestrict_iff.mp (domRestrict_maxStem_eq 𝒯 ω ω')

/-- Membership $\mathbf{\overline{s}}(\omega, \omega') \in \mathbf{s}(\omega, \omega')$ holds if
and only if $\mathbf{\overline{s}}(\omega, \omega') \in \mathcal{T}$. -/
theorem maxStem_mem_commonStems_iff {𝒯 : Set (Set T)} {ω ω' : ↥Ω} :
    maxStem 𝒯 ω ω' ∈ commonStems 𝒯 ω ω' ↔ maxStem 𝒯 ω ω' ∈ 𝒯 := by
  simp only [mem_commonStems, Set.domRestrict_eq_domRestrict_iff, eqOn_maxStem, and_true]

/-- Stem filtration $\mathcal{T}_\Omega = \{\mathbf{\overline{s}}(\omega, \omega') \mid
\omega, \omega' \in \Omega\}$ generated by maximal common stems of pairs of disturbances in
$\Omega$. -/
def stemFiltration (𝒯 : Set (Set T)) (Ω : Set (T → Y)) : Set (Set T) :=
  {A | ∃ ω ω' : ↥Ω, A = maxStem 𝒯 ω ω'}

/-- Definitional unfolding of `stemFiltration`. -/
theorem stemFiltration_def (𝒯 : Set (Set T)) (Ω : Set (T → Y)) :
    stemFiltration 𝒯 Ω = {A | ∃ ω ω' : ↥Ω, A = maxStem 𝒯 ω ω'} := by rfl

@[simp, grind =]
theorem mem_stemFiltration {𝒯 : Set (Set T)} {Ω : Set (T → Y)} {A : Set T} :
    A ∈ stemFiltration 𝒯 Ω ↔ ∃ ω ω' : ↥Ω, A = maxStem 𝒯 ω ω' := Iff.rfl

/-- Every maximal common stem $\mathbf{\overline{s}}(\omega, \omega')$ belongs to
`stemFiltration 𝒯 Ω`. -/
theorem maxStem_mem_stemFiltration (𝒯 : Set (Set T)) (ω ω' : ↥Ω) :
    maxStem 𝒯 ω ω' ∈ stemFiltration 𝒯 Ω :=
  ⟨ω, ω', rfl⟩

/-- Under condition $\mathbf{\overline{s}}(\omega, \omega') \in \mathbf{s}(\omega, \omega')$ for
all $\omega, \omega' \in \Omega$, the stem filtration satisfies
$\mathcal{T}_\Omega \subseteq \mathcal{T}$. -/
theorem stemFiltration_subset {𝒯 : Set (Set T)}
    (hstem : ∀ ω ω' : ↥Ω, maxStem 𝒯 ω ω' ∈ commonStems 𝒯 ω ω') :
    stemFiltration 𝒯 Ω ⊆ 𝒯 := by
  rintro _ ⟨ω, ω', rfl⟩
  exact (mem_commonStems.mp (hstem ω ω')).1

/-- For a finite disturbance set $\Omega$, the stem filtration $\mathcal{T}_\Omega$ is finite. -/
theorem stemFiltration_finite (𝒯 : Set (Set T)) (Ω : Set (T → Y)) [Finite ↥Ω] :
    (stemFiltration 𝒯 Ω).Finite := by
  have heq : stemFiltration 𝒯 Ω = Set.range (fun p : ↥Ω × ↥Ω ↦ maxStem 𝒯 p.1 p.2) := by
    ext A
    simp only [mem_stemFiltration, Set.mem_range, Prod.exists, eq_comm]
  rw [heq]
  exact Set.finite_range _

/-- For a nonempty disturbance set $\Omega$, the stem filtration $\mathcal{T}_\Omega$ is
nonempty. -/
theorem stemFiltration_nonempty (𝒯 : Set (Set T)) {Ω : Set (T → Y)} (hΩ : Ω.Nonempty) :
    (stemFiltration 𝒯 Ω).Nonempty := by
  obtain ⟨ω, hω⟩ := hΩ
  exact ⟨maxStem 𝒯 ⟨ω, hω⟩ ⟨ω, hω⟩, maxStem_mem_stemFiltration 𝒯 ⟨ω, hω⟩ ⟨ω, hω⟩⟩

/-- If $\mathcal{T}$ is an inclusion chain and every maximal common stem belongs to
$\mathbf{s}(\omega, \omega')$, then $\mathcal{T}_\Omega$ is an inclusion chain. -/
theorem isChain_stemFiltration {𝒯 : Set (Set T)} (h𝒯 : IsChain (· ⊆ ·) 𝒯)
    (hstem : ∀ ω ω' : ↥Ω, maxStem 𝒯 ω ω' ∈ commonStems 𝒯 ω ω') :
    IsChain (· ⊆ ·) (stemFiltration 𝒯 Ω) :=
  h𝒯.mono (stemFiltration_subset hstem)

/-- Under condition $\mathbf{\overline{s}}(\omega, \omega') \in \mathbf{s}(\omega, \omega')$ for
all $\omega, \omega' \in \Omega$, $\mathcal{T}_\Omega$-non-anticipativity is equivalent to
$\mathcal{T}$-non-anticipativity, so $\mathbf{N}_{(\mathcal{T}_\Omega)}[\alpha] =
\mathbf{N}_{(\mathcal{T})}[\alpha]$. -/
theorem multiselectors_stemFiltration_eq {𝒯 : Set (Set T)}
    (hstem : ∀ ω ω' : ↥Ω, maxStem 𝒯 ω ω' ∈ commonStems 𝒯 ω ω')
    (α : ↥Ω → Set ↥Z) :
    multiselectors (stemFiltration 𝒯 Ω) α = multiselectors 𝒯 α := by
  apply Set.Subset.antisymm
  · intro β hβ
    rw [mem_multiselectors] at hβ ⊢
    refine ⟨?_, hβ.2⟩
    rw [isNonAnticipativeOn_def]
    intro H hH
    rw [isSingleNonAnticipative_def]
    intro ω ω' hω
    have hmem : H ∈ commonStems 𝒯 ω ω' := mem_commonStems.mpr ⟨hH, hω⟩
    have hmax_eq : (maxStem 𝒯 ω ω').domRestrict ω.1 = (maxStem 𝒯 ω ω').domRestrict ω'.1 :=
      (mem_commonStems.mp (hstem ω ω')).2
    have hmax_na :=
      (hβ.1.isSingleNonAnticipative (maxStem_mem_stemFiltration 𝒯 ω ω')).restrictFunctions_eq
        hmax_eq
    exact restrictFunctions_eq_of_subset (subset_maxStem_of_mem_commonStems hmem) hmax_na
  · exact multiselectors_anti_left (stemFiltration_subset hstem) α

/-- Under condition $\mathbf{\overline{s}}(\omega, \omega') \in \mathbf{s}(\omega, \omega')$ for
all $\omega, \omega' \in \Omega$, the family projection $\langle \alpha \rangle_{\mathcal{T}}$
coincides with $\langle \alpha \rangle_{\mathcal{T}_\Omega}$. -/
theorem familyProj_eq_familyProj_stemFiltration {𝒯 : Set (Set T)}
    (hstem : ∀ ω ω' : ↥Ω, maxStem 𝒯 ω ω' ∈ commonStems 𝒯 ω ω')
    (α : ↥Ω → Set ↥Z) :
    familyProj 𝒯 α = familyProj (stemFiltration 𝒯 Ω) α := by
  rw [familyProj_def, familyProj_def, multiselectors_stemFiltration_eq hstem α]

/-- Under condition $\mathbf{\overline{s}}(\omega, \omega') \in \mathbf{s}(\omega, \omega')$ for
all $\omega, \omega' \in \Omega$, the greatest $\mathcal{T}$-non-anticipative multiselector
$\top_{\mathbf{N}_{(\mathcal{T})}[\alpha]}$ equals $\langle \alpha \rangle_{\mathcal{T}_\Omega}$. -/
theorem sSup_multiselectors_eq_familyProj_stemFiltration {𝒯 : Set (Set T)}
    (hstem : ∀ ω ω' : ↥Ω, maxStem 𝒯 ω ω' ∈ commonStems 𝒯 ω ω')
    (α : ↥Ω → Set ↥Z) :
    sSup (multiselectors 𝒯 α) = familyProj (stemFiltration 𝒯 Ω) α := by
  rw [← familyProj_def, familyProj_eq_familyProj_stemFiltration hstem α]

/-- For a nonempty finite disturbance set $\Omega$ and an inclusion chain $\mathcal{T}$ whose
maximal common stems satisfy $\mathbf{\overline{s}}(\omega, \omega') \in \mathbf{s}(\omega,
\omega')$, the stem filtration $\mathcal{T}_\Omega$ admits a strictly increasing enumeration
$\bar H_1 \subset \cdots \subset \bar H_k$ ($k \ge 1$) such that
$\top_{\mathbf{N}_{(\mathcal{T})}[\alpha]} = \langle \alpha \rangle_{\mathcal{T}_\Omega} =
\langle \ldots \langle \alpha \rangle_{\bar H_k} \ldots \rangle_{\bar H_1}$. -/
theorem exists_stemFiltration_chain_iteratedProj {𝒯 : Set (Set T)} [Finite ↥Ω]
    (hΩ : Ω.Nonempty) (h𝒯 : IsChain (· ⊆ ·) 𝒯)
    (hstem : ∀ ω ω' : ↥Ω, maxStem 𝒯 ω ω' ∈ commonStems 𝒯 ω ω')
    (α : ↥Ω → Set ↥Z) :
    ∃ (k : ℕ) (H : Fin k → Set T),
      0 < k ∧
      Set.range H = stemFiltration 𝒯 Ω ∧
      (∀ i j : Fin k, i ≤ j ↔ H i ⊆ H j) ∧
      sSup (multiselectors 𝒯 α) = familyProj (stemFiltration 𝒯 Ω) α ∧
      familyProj (stemFiltration 𝒯 Ω) α = iteratedProj (List.ofFn H) α := by
  let hfin := stemFiltration_finite 𝒯 Ω
  let 𝒮 : Finset (Set T) := hfin.toFinset
  have hcoe : (𝒮 : Set (Set T)) = stemFiltration 𝒯 Ω := hfin.coe_toFinset
  have hchain : IsChain (· ⊆ ·) (𝒮 : Set (Set T)) := by
    rw [hcoe]
    exact isChain_stemFiltration h𝒯 hstem
  refine ⟨𝒮.card, finsetChainTuple 𝒮 hchain, ?_, ?_, le_iff_subset_finsetChainTuple 𝒮 hchain,
    sSup_multiselectors_eq_familyProj_stemFiltration hstem α, ?_⟩
  · exact Finset.card_pos.mpr (hfin.toFinset_nonempty.mpr (stemFiltration_nonempty 𝒯 hΩ))
  · rw [range_finsetChainTuple, hcoe]
  · rw [← hcoe, ← finsetChainProj_eq_familyProj 𝒮 hchain α, finsetChainProj_def]

end CommonStems

/-! ### 8. Specializations to the compact real interval filtration -/

section IntervalFiltration

variable {X Y : Type*} {t₀ ϑ : ℝ}
  {Ω : Set (Set.Icc t₀ ϑ → Y)} {Z : Set (Set.Icc t₀ ϑ → X)}

/-- Filtering criteria for nonempty-valued multiselectors with respect to a subfamily
$\mathcal{H} \subseteq \mathcal{T}$ of the prefix filtration `intervalFiltration t₀ ϑ` on
$[t_0, \vartheta]$. -/
theorem nonemptyMultiselectors_intervalFiltration_filter_criteria
    {ℋ : Set (Set (Set.Icc t₀ ϑ))} (hℋ : ℋ ⊆ intervalFiltration t₀ ϑ)
    (α : ↥Ω → Set ↥Z) :
    (effectiveDom (⨅ A ∈ ℋ, singleProj A α) ≠ Set.univ → nonemptyMultiselectors ℋ α = ∅) ∧
      (nonemptyMultiselectors ℋ α = ∅ →
        nonemptyMultiselectors (intervalFiltration t₀ ϑ) α = ∅) :=
  nonemptyMultiselectors_filter_criteria hℋ α

/-- For instants $\tau_1 \le \tau_2$, applying `singleProj (prefixInterval t₀ ϑ τ₁)` preserves
`prefixInterval t₀ ϑ τ₂`-non-anticipativity. -/
theorem IsSingleNonAnticipative.singleProj_prefixInterval {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂)
    {α : ↥Ω → Set ↥Z} (hα : IsSingleNonAnticipative (prefixInterval t₀ ϑ τ₂) α) :
    IsSingleNonAnticipative (prefixInterval t₀ ϑ τ₂)
      (singleProj (prefixInterval t₀ ϑ τ₁) α) :=
  hα.singleProj_of_subset (prefixInterval_mono hτ)

/-- For any monotone sequence $\tau : \mathrm{Fin}\,k \to \mathbb{R}$ of partition instants,
iterating single-set projections along the prefix subintervals $[t_0, \tau_i]$ yields the family
projection on $\{[t_0, \tau_i] \mid i \in \mathrm{Fin}\,k\}$. -/
theorem iteratedProj_prefixInterval_eq_familyProj {k : ℕ} {τ : Fin k → ℝ} (hτ : Monotone τ)
    (α : ↥Ω → Set ↥Z) :
    iteratedProj (List.ofFn fun i ↦ prefixInterval t₀ ϑ (τ i)) α =
      familyProj (Set.range fun i ↦ prefixInterval t₀ ϑ (τ i)) α :=
  iteratedProj_ofFn_eq_familyProj (fun _ _ hij ↦ prefixInterval_mono (hτ hij)) α

/-- Finite-step iterated projection representation of the greatest non-anticipative multiselector
for the prefix filtration `intervalFiltration t₀ ϑ` on $[t_0, \vartheta]$ when $\Omega$ is
nonempty and finite and maximal common stems belong to $\mathbf{s}(\omega, \omega')$. -/
theorem sSup_multiselectors_intervalFiltration_eq_stemFiltration [Finite ↥Ω]
    (hΩ : Ω.Nonempty)
    (hstem : ∀ ω ω' : ↥Ω,
      maxStem (intervalFiltration t₀ ϑ) ω ω' ∈
        commonStems (intervalFiltration t₀ ϑ) ω ω')
    (α : ↥Ω → Set ↥Z) :
    ∃ (k : ℕ) (H : Fin k → Set (Set.Icc t₀ ϑ)),
      0 < k ∧
      Set.range H = stemFiltration (intervalFiltration t₀ ϑ) Ω ∧
      (∀ i j : Fin k, i ≤ j ↔ H i ⊆ H j) ∧
      sSup (multiselectors (intervalFiltration t₀ ϑ) α) =
        familyProj (stemFiltration (intervalFiltration t₀ ϑ) Ω) α ∧
      familyProj (stemFiltration (intervalFiltration t₀ ϑ) Ω) α =
        iteratedProj (List.ofFn H) α :=
  exists_stemFiltration_chain_iteratedProj hΩ (isChain_intervalFiltration t₀ ϑ) hstem α

end IntervalFiltration

end Papers.arxiv_2305_00306

end
