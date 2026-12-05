module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Kumar, Sumit Mittal, Brij K. Tyagi,
   "On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological spaces", arXiv:2307.00487,
   https://arxiv.org/abs/2307.00487v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00487.Defs
public import Mathlib.Topology.ExtremallyDisconnected

/-!
# $\Omega$-Cover Selection Principles and Finite Powers of $\theta$- and $\alpha$-Hurewicz Spaces

Formalization of Section 2 (part 2, Theorems 2.10--2.13, Lemma 2.12, and Corollary 2.14) of
Kumar, Mittal, and Tyagi (`arXiv:2307.00487v1`), establishing $\omega$-cover selection-principle
characterizations of $\theta$-Hurewicz and $\alpha$-Hurewicz spaces and characterizing when all
finite powers $X^n$ of an extremally disconnected space $X$ are $\theta$-Hurewicz.

## Main declarations

- `Papers.arxiv_2307_00487.omegaCoversOf`,
  `Papers.arxiv_2307_00487.openSeqCoversOf`,
  `Papers.arxiv_2307_00487.omegaSeqCoversOf`,
  `Papers.arxiv_2307_00487.gammaSeqCoversOf_subset_omegaSeqCoversOf`,
  `Papers.arxiv_2307_00487.HasOmegaFinSelection` — $\omega$-covers, sequential covers,
  sequential $\omega$-covers, and the finite-subfamily $\Omega$-Hurewicz selection principle.
- `Papers.arxiv_2307_00487.isThetaHurewiczSpace_iff_hasUnionFinSelection_thetaOmega_gamma`,
  `Papers.arxiv_2307_00487.isThetaHurewiczSpace_iff_hasUFinSelection_thetaOmega`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace.hasUnionFinSelection_thetaOmega_proper`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace.hasUFinSelection_thetaOmega_openSeq`,
  `Papers.arxiv_2307_00487.isAlphaHurewiczSpace_iff_hasUnionFinSelection_alphaOmega_gamma`,
  `Papers.arxiv_2307_00487.isAlphaHurewiczSpace_iff_hasUFinSelection_alphaOmega`,
  `Papers.arxiv_2307_00487.IsAlphaHurewiczSpace.hasUnionFinSelection_alphaOmega_proper`,
  `Papers.arxiv_2307_00487.IsAlphaHurewiczSpace.hasUFinSelection_alphaOmega_openSeq` —
  Theorem 2.10 and its $\alpha$-Hurewicz analogue.
- `Papers.arxiv_2307_00487.hasOmegaFinSelection_isThetaOpen_of_forall_pi_isThetaHurewiczSpace`,
  `Papers.arxiv_2307_00487.hasUnionFinSelection_thetaOmega_of_forall_pi_isThetaHurewiczSpace`,
  `Papers.arxiv_2307_00487.hasUFinSelection_thetaOmega_of_forall_pi_isThetaHurewiczSpace`,
  `Papers.arxiv_2307_00487.hasOmegaFinSelection_isAlphaOpen_of_forall_pi_isAlphaHurewiczSpace`,
  `Papers.arxiv_2307_00487.hasUnionFinSelection_alphaOmega_of_forall_pi_isAlphaHurewiczSpace`,
  `Papers.arxiv_2307_00487.hasUFinSelection_alphaOmega_of_forall_pi_isAlphaHurewiczSpace` —
  Theorem 2.11 and its $\alpha$-Hurewicz analogue.
- `Papers.arxiv_2307_00487.exists_thetaOmegaCover_pi_refinement`,
  `Papers.arxiv_2307_00487.exists_properThetaOmegaCover_pi_refinement` — Lemma 2.12, refining any
  $\theta$-$\omega$-cover of $X^k$ for an extremally disconnected space $X$ by a family
  $\{B^k \mid B \in \mathcal{B}\}$ arising from a $\theta$-$\omega$-cover $\mathcal{B}$ of $X$.
- `Papers.arxiv_2307_00487.HasOmegaFinSelection.pi_of_extremallyDisconnected`,
  `Papers.arxiv_2307_00487.hasFinSelection_thetaOmega_pi_of_extremallyDisconnected`,
  `Papers.arxiv_2307_00487.exists_finset_union_pi_not_subset_iUnion_pi` — Theorem 2.13, finite
  productivity of the finite-subfamily $\theta$-$\Omega$ selection principle and of
  $S_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$ for extremally disconnected
  spaces, together with a finite-family box-union counterexample on `Bool`.
- `Papers.arxiv_2307_00487.forall_pi_isThetaHurewiczSpace_iff_hasOmegaFinSelection`,
  `Papers.arxiv_2307_00487.nonvacuity_extremallyDisconnected_hasOmegaFinSelection_nat` —
  Corollary 2.14, equivalence between every finite power $X^n$ being
  $\theta$-Hurewicz and $X$ satisfying the finite-subfamily $\theta$-$\Omega$ selection principle
  for extremally disconnected spaces, with an unconditional non-vacuity witness on discrete
  $\mathbb{N}$.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`)
- Section 2 Theorem 2.10 and $\alpha$-Hurewicz analogue (lines 206--221) —
  `isThetaHurewiczSpace_iff_hasUnionFinSelection_thetaOmega_gamma`,
  `isThetaHurewiczSpace_iff_hasUFinSelection_thetaOmega`,
  `IsThetaHurewiczSpace.hasUnionFinSelection_thetaOmega_proper`,
  `IsThetaHurewiczSpace.hasUFinSelection_thetaOmega_openSeq`,
  `isAlphaHurewiczSpace_iff_hasUnionFinSelection_alphaOmega_gamma`,
  `isAlphaHurewiczSpace_iff_hasUFinSelection_alphaOmega`,
  `IsAlphaHurewiczSpace.hasUnionFinSelection_alphaOmega_proper`,
  `IsAlphaHurewiczSpace.hasUFinSelection_alphaOmega_openSeq`.
- Section 2 Theorem 2.11 and $\alpha$-Hurewicz analogue (lines 224--233) —
  `hasOmegaFinSelection_isThetaOpen_of_forall_pi_isThetaHurewiczSpace`,
  `hasUnionFinSelection_thetaOmega_of_forall_pi_isThetaHurewiczSpace`,
  `hasUFinSelection_thetaOmega_of_forall_pi_isThetaHurewiczSpace`,
  `hasOmegaFinSelection_isAlphaOpen_of_forall_pi_isAlphaHurewiczSpace`,
  `hasUnionFinSelection_alphaOmega_of_forall_pi_isAlphaHurewiczSpace`,
  `hasUFinSelection_alphaOmega_of_forall_pi_isAlphaHurewiczSpace`.
- Section 2 Lemma 2.12 (lines 245--248) — `exists_thetaOmegaCover_pi_refinement`,
  `exists_properThetaOmegaCover_pi_refinement`.
- Section 2 Theorem 2.13 (lines 253--260) —
  `HasOmegaFinSelection.pi_of_extremallyDisconnected`,
  `hasFinSelection_thetaOmega_pi_of_extremallyDisconnected`,
  `exists_finset_union_pi_not_subset_iUnion_pi`.
- Section 2 Corollary 2.14 (lines 262--264) —
  `forall_pi_isThetaHurewiczSpace_iff_hasOmegaFinSelection`,
  `nonvacuity_extremallyDisconnected_hasOmegaFinSelection_nat`.

## Formalization notes

- In Theorem 2.10 (`\label{AD}`, lines 206--221), item (2) is printed as
  $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\mathcal{O})$ ($\theta$-Menger), whereas
  line 218 of the proof explicitly uses the $\theta$-$\Gamma$ condition that each $x \in X$ belongs
  to $\bigcup \mathcal{C}_k$ for all but finitely many $k$. A ZFC counterexample to the literal
  printed equivalence (a regular zero-dimensional subspace of $2^\omega$ satisfying
  $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\mathcal{O})$ that is not
  $\theta$-Hurewicz) is proved in `Papers/arxiv_2307_00487/MengerCounterexample.lean`
  (`exists_thetaMenger_not_isThetaHurewiczSpace`), while the sharp equivalences with
  $\theta$-$\Gamma$ and $\alpha$-$\Gamma$ targets (and the valid forward implications) are proved
  below.
- In Theorem 2.11, Theorem 2.13, and Corollary 2.14,
  the proof argument for finite powers uses the finite-subfamily selection principle
  `HasOmegaFinSelection` in which each finite $F \subseteq X$ is eventually contained in a single
  member of the selected finite subfamily $\mathcal{B}_k$, whereas in general
  $(\bigcup \mathcal{C}_k)^n \not\subseteq \bigcup_{C \in \mathcal{C}_k} C^n$ (witnessed on
  `Bool` by `exists_finset_union_pi_not_subset_iUnion_pi`). Moreover,
  `Papers/arxiv_2307_00487/MengerCounterexample.lean` proves
  `exists_extremallyDisconnected_thetaOmegaUFin_not_isThetaHurewiczSpace_of_lt`, refuting the
  literal printed Corollary 2.14 under `Cardinal.boundingNumber < Cardinal.dominatingNumber` (an
  inequality noted at line 364 of `arXiv:2307.00487v1`). Theorem 2.11 is proved below for both
  `HasOmegaFinSelection` and $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$,
  Theorem 2.13 and Corollary 2.14 are proved for `HasOmegaFinSelection IsThetaOpen` (with the
  unconditional witness `nonvacuity_extremallyDisconnected_hasOmegaFinSelection_nat`), and finite
  productivity of $S_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$ is proved in
  `hasFinSelection_thetaOmega_pi_of_extremallyDisconnected`.
-/

public section

namespace Papers.arxiv_2307_00487

open Filter PaperLib.TopologicalSpace Set TopologicalSpace

/-! ### $\omega$-covers, sequential covers, and $\Omega$-selection principles -/

section OmegaCovers

variable {X : Type*}

/-- The collection of all $\omega$-covers of $X$ whose members satisfy predicate $P$
(every member satisfies $P$, and every finite subset $F \subseteq X$ is contained in some member
of the cover). -/
def omegaCoversOf (P : Set X → Prop) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, P U) ∧ ∀ F : Finset X, ∃ U ∈ 𝒰, (F : Set X) ⊆ U}

theorem omegaCoversOf_def (P : Set X → Prop) :
    omegaCoversOf P = {𝒰 | (∀ U ∈ 𝒰, P U) ∧ ∀ F : Finset X, ∃ U ∈ 𝒰, (F : Set X) ⊆ U} := by
  rfl

@[simp, grind =]
theorem mem_omegaCoversOf_iff {P : Set X → Prop} {𝒰 : Set (Set X)} :
    𝒰 ∈ omegaCoversOf P ↔ (∀ U ∈ 𝒰, P U) ∧ ∀ F : Finset X, ∃ U ∈ 𝒰, (F : Set X) ⊆ U :=
  Iff.rfl

/-- Every $\omega$-cover of $X$ with predicate $P$ is a cover of $X$ with predicate $P$. -/
theorem omegaCoversOf_subset_coversOf {P : Set X → Prop} :
    omegaCoversOf P ⊆ coversOf P := by
  intro 𝒰 ⟨hP, hF⟩
  rw [mem_coversOf_iff]
  refine ⟨hP, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU⟩ := hF {x}
  exact mem_sUnion.mpr ⟨U, hU, hxU (by simp)⟩

/-- The collection of all sequential covers $(C_k)_{k \in \mathbb{N}}$ of $X$ whose members
satisfy predicate $P$. -/
def openSeqCoversOf (P : Set X → Prop) : Set (ℕ → Set X) :=
  {C | (∀ k, P (C k)) ∧ ⋃ k, C k = univ}

theorem openSeqCoversOf_def (P : Set X → Prop) :
    openSeqCoversOf P = {C | (∀ k, P (C k)) ∧ ⋃ k, C k = univ} := by
  rfl

@[simp, grind =]
theorem mem_openSeqCoversOf_iff {P : Set X → Prop} {C : ℕ → Set X} :
    C ∈ openSeqCoversOf P ↔ (∀ k, P (C k)) ∧ ⋃ k, C k = univ :=
  Iff.rfl

/-- The collection of all sequential $\omega$-covers $(C_k)_{k \in \mathbb{N}}$ of $X$ whose
members satisfy predicate $P$ (for every finite subset $F \subseteq X$, there exists
$k \in \mathbb{N}$ such that $F \subseteq C_k$). -/
def omegaSeqCoversOf (P : Set X → Prop) : Set (ℕ → Set X) :=
  {C | (∀ k, P (C k)) ∧ ∀ F : Finset X, ∃ k : ℕ, (F : Set X) ⊆ C k}

theorem omegaSeqCoversOf_def (P : Set X → Prop) :
    omegaSeqCoversOf P =
      {C | (∀ k, P (C k)) ∧ ∀ F : Finset X, ∃ k : ℕ, (F : Set X) ⊆ C k} := by
  rfl

@[simp, grind =]
theorem mem_omegaSeqCoversOf_iff {P : Set X → Prop} {C : ℕ → Set X} :
    C ∈ omegaSeqCoversOf P ↔
      (∀ k, P (C k)) ∧ ∀ F : Finset X, ∃ k : ℕ, (F : Set X) ⊆ C k :=
  Iff.rfl

private lemma finite_notMem_iff_eventually_mem' {C : ℕ → Set X} {x : X} :
    {k : ℕ | x ∉ C k}.Finite ↔ ∀ᶠ k in atTop, x ∈ C k := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]

/-- Every sequential $\gamma$-cover with predicate $P$ is a sequential $\omega$-cover with
predicate $P$. -/
theorem gammaSeqCoversOf_subset_omegaSeqCoversOf {P : Set X → Prop} :
    gammaSeqCoversOf P ⊆ omegaSeqCoversOf P := by
  intro C hC
  obtain ⟨hP, hC⟩ := mem_gammaSeqCoversOf_iff.mp hC
  refine ⟨hP, fun F ↦ ?_⟩
  have hAll : ∀ᶠ k in atTop, ∀ x ∈ F, x ∈ C k :=
    (eventually_all_finset F).mpr fun x _ ↦ finite_notMem_iff_eventually_mem'.mp (hC x)
  obtain ⟨k, hk⟩ := hAll.exists
  exact ⟨k, fun x hx ↦ hk x hx⟩

/-- Every sequential $\omega$-cover with predicate $P$ is a sequential cover with predicate $P$. -/
theorem omegaSeqCoversOf_subset_openSeqCoversOf {P : Set X → Prop} :
    omegaSeqCoversOf P ⊆ openSeqCoversOf P := by
  intro C hC
  obtain ⟨hP, hF⟩ := mem_omegaSeqCoversOf_iff.mp hC
  refine ⟨hP, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := hF {x}
  exact mem_iUnion.mpr ⟨k, hk (by simp)⟩

/-- Every sequential $\gamma$-cover with predicate $P$ is a sequential cover with predicate $P$. -/
theorem gammaSeqCoversOf_subset_openSeqCoversOf {P : Set X → Prop} :
    gammaSeqCoversOf P ⊆ openSeqCoversOf P :=
  gammaSeqCoversOf_subset_omegaSeqCoversOf.trans omegaSeqCoversOf_subset_openSeqCoversOf

/-- Finite-subfamily $\Omega$-Hurewicz selection principle for predicate $P$: for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ of $P$-$\omega$-covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that for every finite subset $F \subseteq X$, for all but finitely many $k \in \mathbb{N}$
there exists $B \in \mathcal{B}_k$ with $F \subseteq B$. -/
def HasOmegaFinSelection (P : Set X → Prop) : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, 𝒜 k ∈ omegaCoversOf P) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ F : Finset X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, (F : Set X) ⊆ B

theorem hasOmegaFinSelection_def (P : Set X → Prop) :
    HasOmegaFinSelection P =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, 𝒜 k ∈ omegaCoversOf P) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ F : Finset X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, (F : Set X) ⊆ B) := by
  rfl

@[simp, grind =]
theorem hasOmegaFinSelection_iff {P : Set X → Prop} :
    HasOmegaFinSelection P ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, 𝒜 k ∈ omegaCoversOf P) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ F : Finset X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, (F : Set X) ⊆ B :=
  Iff.rfl

/-- If $P$ is closed under arbitrary unions, then `HasOmegaFinSelection P` implies
`HasUFinSelection (omegaCoversOf P) (gammaSeqCoversOf P)`. -/
theorem HasOmegaFinSelection.hasUFinSelection_gammaSeqCoversOf {P : Set X → Prop}
    (hU : ∀ {ℱ : Set (Set X)}, (∀ U ∈ ℱ, P U) → P (⋃₀ ℱ))
    (h : HasOmegaFinSelection P) :
    HasUFinSelection (omegaCoversOf P) (gammaSeqCoversOf P) := by
  rw [hasUFinSelection_iff]
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬ, hevt⟩ := h 𝒜 h𝒜
  refine ⟨ℬ, hℬ, mem_gammaSeqCoversOf_iff.mpr ⟨fun k ↦ hU fun B hB ↦ (h𝒜 k).1 B ((hℬ k).1 hB),
    fun x ↦ ?_⟩⟩
  rw [finite_notMem_iff_eventually_mem']
  exact (hevt {x}).mono fun k ⟨B, hBℬ, hxB⟩ ↦ mem_sUnion.mpr ⟨B, hBℬ, hxB (by simp)⟩

/-- If $P$ is closed under arbitrary unions, then `HasOmegaFinSelection P` implies
`HasUFinSelection (omegaCoversOf P) (omegaSeqCoversOf P)`. -/
theorem HasOmegaFinSelection.hasUFinSelection_omegaSeqCoversOf {P : Set X → Prop}
    (hU : ∀ {ℱ : Set (Set X)}, (∀ U ∈ ℱ, P U) → P (⋃₀ ℱ))
    (h : HasOmegaFinSelection P) :
    HasUFinSelection (omegaCoversOf P) (omegaSeqCoversOf P) := by
  rw [hasUFinSelection_iff]
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬ, hℬγ⟩ := hasUFinSelection_iff.mp (h.hasUFinSelection_gammaSeqCoversOf hU) 𝒜 h𝒜
  exact ⟨ℬ, hℬ, gammaSeqCoversOf_subset_omegaSeqCoversOf hℬγ⟩

/-- If $P$ is closed under arbitrary unions, then `HasOmegaFinSelection P` implies the canonical
selection principle $U_{\mathrm{fin}}(P\text{-}\Omega, P\text{-}\Omega)$ via
`Topology.HasUnionFinSelection`. -/
theorem HasOmegaFinSelection.hasUnionFinSelection_omegaCoversIn {P : Set X → Prop}
    (hU : ∀ {ℱ : Set (Set X)}, (∀ U ∈ ℱ, P U) → P (⋃₀ ℱ))
    (h : HasOmegaFinSelection P) :
    Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | P U})
      (Topology.omegaCoversIn {U : Set X | P U}) := by
  rw [Topology.hasUnionFinSelection_iff]
  intro 𝒜 h𝒜
  have h𝒜' : ∀ k, 𝒜 k ∈ omegaCoversOf P := fun k ↦ by
    have hk := Topology.mem_omegaCoversIn_iff.mp (h𝒜 k)
    exact ⟨fun U hU' ↦ hk.1 hU', (Topology.isOmegaCover_iff.mp hk.2).2⟩
  obtain ⟨ℬ, hℬ, hevt⟩ := h 𝒜 h𝒜'
  refine ⟨ℬ, hℬ, ?_⟩
  by_cases huniv : ∃ n, ⋃₀ ℬ n = univ
  · exact Or.inr huniv
  · refine Or.inl (Topology.mem_omegaCoversIn_iff.mpr ⟨?_,
      Topology.isOmegaCover_iff.mpr ⟨Topology.isProperCover_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩)
    · rintro _ ⟨n, rfl⟩
      exact hU fun B hB ↦ (h𝒜' n).1 B ((hℬ n).1 hB)
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨k, B, hBℬ, hxB⟩ := (hevt {x}).exists
      exact mem_sUnion.mpr ⟨⋃₀ ℬ k, ⟨k, rfl⟩, mem_sUnion.mpr ⟨B, hBℬ, hxB (by simp)⟩⟩
    · rintro ⟨n, hn⟩
      exact huniv ⟨n, hn⟩
    · intro F
      obtain ⟨k, B, hBℬ, hFB⟩ := (hevt F).exists
      exact ⟨⋃₀ ℬ k, ⟨k, rfl⟩, hFB.trans (subset_sUnion_of_mem hBℬ)⟩

end OmegaCovers

/-! ### Theorem 2.10 and $\alpha$-Hurewicz analogue -/

section Theorem2_10

variable {X : Type*}

private lemma hasUFinSelection_coversOf_iff_omegaCoversOf {P : Set X → Prop}
    (hU : ∀ {ℱ : Set (Set X)}, (∀ U ∈ ℱ, P U) → P (⋃₀ ℱ)) :
    HasUFinSelection (coversOf P) (gammaSeqCoversOf P) ↔
      HasUFinSelection (omegaCoversOf P) (gammaSeqCoversOf P) := by
  classical
  rw [hasUFinSelection_iff, hasUFinSelection_iff]
  constructor
  · intro h 𝒜 h𝒜
    exact h 𝒜 fun k ↦ omegaCoversOf_subset_coversOf (h𝒜 k)
  · intro h 𝒜 h𝒜
    let ℬ : ℕ → Set (Set X) := fun k ↦
      {U : Set X | ∃ ℱ : Set (Set X), ℱ ⊆ 𝒜 k ∧ ℱ.Finite ∧ U = ⋃₀ ℱ}
    have hℬ : ∀ k, ℬ k ∈ omegaCoversOf P := fun k ↦ by
      obtain ⟨hP, hcov⟩ := mem_coversOf_iff.mp (h𝒜 k)
      refine ⟨?_, fun F ↦ ?_⟩
      · rintro _ ⟨ℱ, hℱsub, _, rfl⟩
        exact hU fun V hV ↦ hP V (hℱsub hV)
      · choose A hA𝒜 hxA using fun x : X ↦ mem_sUnion.mp (hcov.symm ▸ mem_univ x)
        refine ⟨⋃₀ (A '' (F : Set X)), ⟨A '' (F : Set X), ?_, (F.finite_toSet).image A, rfl⟩,
          fun x hxF ↦ mem_sUnion.mpr ⟨A x, mem_image_of_mem A hxF, hxA x⟩⟩
        rintro _ ⟨x, _, rfl⟩
        exact hA𝒜 x
    obtain ⟨𝒞, h𝒞, h𝒞γ⟩ := h ℬ hℬ
    choose ℱ hℱsub hℱfin hℱeq using fun (k : ℕ) (U : 𝒞 k) ↦ (h𝒞 k).1 U.2
    let 𝒜' : ℕ → Set (Set X) := fun k ↦ ⋃ U : 𝒞 k, ℱ k U
    refine ⟨𝒜', fun k ↦ ⟨iUnion_subset fun U ↦ hℱsub k U, ?_⟩, ?_⟩
    · have : Finite (𝒞 k) := (h𝒞 k).2.to_subtype
      exact finite_iUnion fun U ↦ hℱfin k U
    · convert h𝒞γ using 1
      ext k x
      simp only [𝒜', mem_sUnion, mem_iUnion]
      constructor
      · rintro ⟨V, ⟨U, hVℱ⟩, hxV⟩
        refine ⟨U.1, U.2, ?_⟩
        rw [hℱeq k U]
        exact mem_sUnion.mpr ⟨V, hVℱ, hxV⟩
      · rintro ⟨U, hU𝒞, hxU⟩
        have hxU' : x ∈ ⋃₀ ℱ k ⟨U, hU𝒞⟩ := hℱeq k ⟨U, hU𝒞⟩ ▸ hxU
        obtain ⟨V, hVℱ, hxV⟩ := mem_sUnion.mp hxU'
        exact ⟨V, ⟨⟨U, hU𝒞⟩, hVℱ⟩, hxV⟩

variable [TopologicalSpace X]

/-- Theorem 2.10 (`\label{AD}`, canonical `Topology.HasUnionFinSelection` repaired equivalence):
A topological space $X$ has the $\theta$-Hurewicz property if and only if $X$ satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Gamma)$. -/
theorem isThetaHurewiczSpace_iff_hasUnionFinSelection_thetaOmega_gamma :
    IsThetaHurewiczSpace X ↔
      Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | IsThetaOpen U})
        (Topology.gammaCoversIn {U : Set X | IsThetaOpen U}) :=
  isThetaHurewiczSpace_iff_hasUnionFinSelection.trans
    (Topology.hasUnionFinSelection_properCoversIn_iff_omegaCoversIn
      (fun _ hU _ hV ↦ isThetaOpen_union hU hV) _)

/-- Theorem 2.10 (`\label{AD}`, sequential repaired equivalence): A topological space $X$ has the
$\theta$-Hurewicz property if and only if $X$ satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Gamma)$. -/
theorem isThetaHurewiczSpace_iff_hasUFinSelection_thetaOmega :
    IsThetaHurewiczSpace X ↔
      HasUFinSelection (omegaCoversOf (IsThetaOpen : Set X → Prop))
        (gammaSeqCoversOf (IsThetaOpen : Set X → Prop)) :=
  isThetaHurewiczSpace_iff_hasUFinSelection.trans
    (hasUFinSelection_coversOf_iff_omegaCoversOf fun h ↦ isThetaOpen_sUnion h)

/-- Forward implication of Theorem 2.10 in canonical `Topology.HasUnionFinSelection`:
every $\theta$-Hurewicz space satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\mathcal{O})$. -/
theorem IsThetaHurewiczSpace.hasUnionFinSelection_thetaOmega_proper
    (hX : IsThetaHurewiczSpace X) :
    Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | IsThetaOpen U})
      (Topology.properCoversIn {U : Set X | IsThetaOpen U}) :=
  (isThetaHurewiczSpace_iff_hasUnionFinSelection_thetaOmega_gamma.mp hX).mono Subset.rfl
    ((Topology.gammaCoversIn_subset_omegaCoversIn _).trans
      ((Topology.omegaCoversIn_subset_largeCoversIn _).trans
        (Topology.largeCoversIn_subset_properCoversIn _)))

/-- Forward implication of Theorem 2.10 for sequential $\theta$-open covers:
every $\theta$-Hurewicz space satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\mathcal{O})$. -/
theorem IsThetaHurewiczSpace.hasUFinSelection_thetaOmega_openSeq
    (hX : IsThetaHurewiczSpace X) :
    HasUFinSelection (omegaCoversOf (IsThetaOpen : Set X → Prop))
      (openSeqCoversOf (IsThetaOpen : Set X → Prop)) := by
  rw [hasUFinSelection_iff]
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬ, hℬγ⟩ :=
    hasUFinSelection_iff.mp (isThetaHurewiczSpace_iff_hasUFinSelection_thetaOmega.mp hX) 𝒜 h𝒜
  exact ⟨ℬ, hℬ, gammaSeqCoversOf_subset_openSeqCoversOf hℬγ⟩

/-- Every space satisfying `HasOmegaFinSelection IsThetaOpen` is $\theta$-Hurewicz. -/
theorem HasOmegaFinSelection.isThetaHurewiczSpace
    (hX : HasOmegaFinSelection (IsThetaOpen : Set X → Prop)) :
    IsThetaHurewiczSpace X :=
  isThetaHurewiczSpace_iff_hasUFinSelection_thetaOmega.mpr
    (hX.hasUFinSelection_gammaSeqCoversOf fun h ↦ isThetaOpen_sUnion h)

/-- $\alpha$-Hurewicz analogue of Theorem 2.10 (lines 220--221, canonical
`Topology.HasUnionFinSelection` repaired equivalence): A topological space $X$ has the
$\alpha$-Hurewicz property if and only if $X$ satisfies
$U_{\mathrm{fin}}(\alpha\text{-}\Omega, \alpha\text{-}\Gamma)$. -/
theorem isAlphaHurewiczSpace_iff_hasUnionFinSelection_alphaOmega_gamma :
    IsAlphaHurewiczSpace X ↔
      Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | IsAlphaOpen U})
        (Topology.gammaCoversIn {U : Set X | IsAlphaOpen U}) :=
  isAlphaHurewiczSpace_iff_hasUnionFinSelection.trans
    (Topology.hasUnionFinSelection_properCoversIn_iff_omegaCoversIn
      (fun _ hU _ hV ↦ isAlphaOpen_union hU hV) _)

/-- $\alpha$-Hurewicz analogue of Theorem 2.10 (lines 220--221, sequential repaired equivalence):
A topological space $X$ has the $\alpha$-Hurewicz property if and only if $X$ satisfies
$U_{\mathrm{fin}}(\alpha\text{-}\Omega, \alpha\text{-}\Gamma)$. -/
theorem isAlphaHurewiczSpace_iff_hasUFinSelection_alphaOmega :
    IsAlphaHurewiczSpace X ↔
      HasUFinSelection (omegaCoversOf (IsAlphaOpen : Set X → Prop))
        (gammaSeqCoversOf (IsAlphaOpen : Set X → Prop)) :=
  isAlphaHurewiczSpace_iff_hasUFinSelection.trans
    (hasUFinSelection_coversOf_iff_omegaCoversOf fun h ↦ IsAlphaOpen.sUnion h)

/-- Every $\alpha$-Hurewicz space satisfies canonical
$U_{\mathrm{fin}}(\alpha\text{-}\Omega, \alpha\text{-}\mathcal{O})$. -/
theorem IsAlphaHurewiczSpace.hasUnionFinSelection_alphaOmega_proper
    (hX : IsAlphaHurewiczSpace X) :
    Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | IsAlphaOpen U})
      (Topology.properCoversIn {U : Set X | IsAlphaOpen U}) :=
  (isAlphaHurewiczSpace_iff_hasUnionFinSelection_alphaOmega_gamma.mp hX).mono Subset.rfl
    ((Topology.gammaCoversIn_subset_omegaCoversIn _).trans
      ((Topology.omegaCoversIn_subset_largeCoversIn _).trans
        (Topology.largeCoversIn_subset_properCoversIn _)))

/-- Every $\alpha$-Hurewicz space satisfies
$U_{\mathrm{fin}}(\alpha\text{-}\Omega, \alpha\text{-}\mathcal{O})$. -/
theorem IsAlphaHurewiczSpace.hasUFinSelection_alphaOmega_openSeq
    (hX : IsAlphaHurewiczSpace X) :
    HasUFinSelection (omegaCoversOf (IsAlphaOpen : Set X → Prop))
      (openSeqCoversOf (IsAlphaOpen : Set X → Prop)) := by
  rw [hasUFinSelection_iff]
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬ, hℬγ⟩ :=
    hasUFinSelection_iff.mp (isAlphaHurewiczSpace_iff_hasUFinSelection_alphaOmega.mp hX) 𝒜 h𝒜
  exact ⟨ℬ, hℬ, gammaSeqCoversOf_subset_openSeqCoversOf hℬγ⟩

/-- Every space satisfying `HasOmegaFinSelection IsAlphaOpen` is $\alpha$-Hurewicz. -/
theorem HasOmegaFinSelection.isAlphaHurewiczSpace
    (hX : HasOmegaFinSelection (IsAlphaOpen : Set X → Prop)) :
    IsAlphaHurewiczSpace X :=
  isAlphaHurewiczSpace_iff_hasUFinSelection_alphaOmega.mpr
    (hX.hasUFinSelection_gammaSeqCoversOf fun h ↦ IsAlphaOpen.sUnion h)

end Theorem2_10

/-! ### Theorem 2.11 and $\alpha$-Hurewicz analogue -/

section Theorem2_11

variable {X : Type*} [TopologicalSpace X]

/-- If $A \subseteq X$ is $\theta$-open and $\iota$ is a finite index type, then the product box
$A^\iota = \mathrm{Set.pi}\ \mathrm{univ}\ (\mathrm{fun}\ \_ : \iota \mapsto A)$ is $\theta$-open
in $\iota \to X$. -/
theorem isThetaOpen_pi_univ {ι : Type*} [Finite ι] {A : Set X} (hA : IsThetaOpen A) :
    IsThetaOpen (Set.pi univ fun _ : ι ↦ A) := by
  classical
  rw [isThetaOpen_iff]
  intro x hx
  choose V hVo hxV hVA using fun i : ι ↦ isThetaOpen_iff.mp hA (x i) (hx i trivial)
  refine ⟨Set.pi univ V, isOpen_set_pi finite_univ fun i _ ↦ hVo i, fun i _ ↦ hxV i, ?_⟩
  exact (closure_minimal (pi_mono fun i _ ↦ subset_closure)
    (isClosed_set_pi fun i _ ↦ isClosed_closure)).trans (pi_mono fun i _ ↦ hVA i)

/-- If $A \subseteq X$ is $\alpha$-open and $\iota$ is a finite index type, then the product box
$A^\iota = \mathrm{Set.pi}\ \mathrm{univ}\ (\mathrm{fun}\ \_ : \iota \mapsto A)$ is $\alpha$-open
in $\iota \to X$. -/
theorem isAlphaOpen_pi_univ {ι : Type*} [Finite ι] {A : Set X} (hA : IsAlphaOpen A) :
    IsAlphaOpen (Set.pi univ fun _ : ι ↦ A) := by
  obtain ⟨B, hBo, hBA, hAB⟩ := isAlphaOpen_iff_exists_isOpen.mp hA
  refine isAlphaOpen_iff_exists_isOpen.mpr
    ⟨Set.pi univ fun _ : ι ↦ B, isOpen_set_pi finite_univ fun _ _ ↦ hBo,
      pi_mono fun _ _ ↦ hBA, (pi_mono fun _ _ ↦ hAB).trans ?_⟩
  refine interior_maximal ?_ (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_interior)
  rw [closure_pi_set]
  exact pi_mono fun _ _ ↦ interior_subset

/-- Theorem 2.11: If every finite power $X^l = (\mathrm{Fin}\ l \to X)$ of $X$ is
$\theta$-Hurewicz, then $X$ satisfies the finite-subfamily $\theta$-$\Omega$ selection principle
`HasOmegaFinSelection IsThetaOpen`. -/
theorem hasOmegaFinSelection_isThetaOpen_of_forall_pi_isThetaHurewiczSpace
    (h : ∀ l : ℕ, IsThetaHurewiczSpace (Fin l → X)) :
    HasOmegaFinSelection (IsThetaOpen : Set X → Prop) := by
  classical
  intro 𝒜 h𝒜
  let box : ∀ l : ℕ, Set X → Set (Fin l → X) := fun l A ↦ Set.pi univ fun _ : Fin l ↦ A
  let ℬ : ∀ l : ℕ, ℕ → Set (Set (Fin l → X)) := fun l k ↦ box l '' 𝒜 k
  have hℬ_cov : ∀ l k, (∀ W ∈ ℬ l k, IsThetaOpen W) ∧ ⋃₀ ℬ l k = univ := fun l k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact isThetaOpen_pi_univ ((h𝒜 k).1 A hA)
    · obtain ⟨A, hA𝒜, hxA⟩ := (h𝒜 k).2 (Finset.univ.image x)
      refine mem_sUnion.mpr ⟨box l A, mem_image_of_mem (box l) hA𝒜, fun i _ ↦ hxA ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
  choose 𝒞 h𝒞 hevt using fun l ↦ (isThetaHurewiczSpace_iff (Fin l → X)).mp (h l) (ℬ l) (hℬ_cov l)
  choose D hD𝒜 hDbox using fun (l k : ℕ) (W : 𝒞 l k) ↦ (h𝒞 l k).1 W.2
  let 𝒜' : ℕ → Set (Set X) := fun k ↦ ⋃ l ≤ k, range (D l k)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, fun F ↦ ?_⟩
  · refine iUnion₂_subset fun l _ ↦ ?_
    rintro _ ⟨W, rfl⟩
    exact hD𝒜 l k W
  · refine (finite_le_nat k).biUnion fun l _ ↦ ?_
    have : Finite (𝒞 l k) := (h𝒞 l k).2.to_subtype
    exact finite_range (D l k)
  · let l : ℕ := F.card
    let e : Fin l ≃ F := F.equivFin.symm
    let x : Fin l → X := fun i ↦ (e i : X)
    refine ((hevt l x).and (eventually_ge_atTop l)).mono fun k ⟨hxk, hlk⟩ ↦ ?_
    obtain ⟨W, hW𝒞, hxW⟩ := mem_sUnion.mp hxk
    refine ⟨D l k ⟨W, hW𝒞⟩, mem_iUnion₂.mpr ⟨l, hlk, ⟨⟨W, hW𝒞⟩, rfl⟩⟩,
      fun y hyF ↦ ?_⟩
    have hye : x (e.symm ⟨y, hyF⟩) = y := by
      simp [x]
    rw [← hye]
    have hxBox : x ∈ box l (D l k ⟨W, hW𝒞⟩) := by
      rwa [hDbox l k ⟨W, hW𝒞⟩]
    exact hxBox (e.symm ⟨y, hyF⟩) trivial

/-- Theorem 2.11 (`\label{BC}`, union-sequence selection formulation): If every finite power
$X^l = (\mathrm{Fin}\ l \to X)$ of $X$ is $\theta$-Hurewicz, then $X$ satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$. -/
theorem hasUFinSelection_thetaOmega_of_forall_pi_isThetaHurewiczSpace
    (h : ∀ l : ℕ, IsThetaHurewiczSpace (Fin l → X)) :
    HasUFinSelection (omegaCoversOf (IsThetaOpen : Set X → Prop))
      (omegaSeqCoversOf (IsThetaOpen : Set X → Prop)) :=
  (hasOmegaFinSelection_isThetaOpen_of_forall_pi_isThetaHurewiczSpace h)
    |>.hasUFinSelection_omegaSeqCoversOf fun hS ↦ isThetaOpen_sUnion hS

/-- Theorem 2.11 (`\label{BC}`, canonical `Topology.HasUnionFinSelection` formulation): If every
finite power $X^l = (\mathrm{Fin}\ l \to X)$ of $X$ is $\theta$-Hurewicz, then $X$ satisfies
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$. -/
theorem hasUnionFinSelection_thetaOmega_of_forall_pi_isThetaHurewiczSpace
    (h : ∀ l : ℕ, IsThetaHurewiczSpace (Fin l → X)) :
    Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | IsThetaOpen U})
      (Topology.omegaCoversIn {U : Set X | IsThetaOpen U}) :=
  (hasOmegaFinSelection_isThetaOpen_of_forall_pi_isThetaHurewiczSpace h)
    |>.hasUnionFinSelection_omegaCoversIn fun hS ↦ isThetaOpen_sUnion hS

/-- $\alpha$-Hurewicz analogue of Theorem 2.11 (line 233): If every finite power
$X^l = (\mathrm{Fin}\ l \to X)$ of $X$ is $\alpha$-Hurewicz, then $X$ satisfies the
finite-subfamily $\alpha$-$\Omega$ selection principle `HasOmegaFinSelection IsAlphaOpen`. -/
theorem hasOmegaFinSelection_isAlphaOpen_of_forall_pi_isAlphaHurewiczSpace
    (h : ∀ l : ℕ, IsAlphaHurewiczSpace (Fin l → X)) :
    HasOmegaFinSelection (IsAlphaOpen : Set X → Prop) := by
  classical
  intro 𝒜 h𝒜
  let box : ∀ l : ℕ, Set X → Set (Fin l → X) := fun l A ↦ Set.pi univ fun _ : Fin l ↦ A
  let ℬ : ∀ l : ℕ, ℕ → Set (Set (Fin l → X)) := fun l k ↦ box l '' 𝒜 k
  have hℬ_cov : ∀ l k, (∀ W ∈ ℬ l k, IsAlphaOpen W) ∧ ⋃₀ ℬ l k = univ := fun l k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact isAlphaOpen_pi_univ ((h𝒜 k).1 A hA)
    · obtain ⟨A, hA𝒜, hxA⟩ := (h𝒜 k).2 (Finset.univ.image x)
      refine mem_sUnion.mpr ⟨box l A, mem_image_of_mem (box l) hA𝒜, fun i _ ↦ hxA ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ i))
  choose 𝒞 h𝒞 hevt using fun l ↦ (isAlphaHurewiczSpace_iff (Fin l → X)).mp (h l) (ℬ l) (hℬ_cov l)
  choose D hD𝒜 hDbox using fun (l k : ℕ) (W : 𝒞 l k) ↦ (h𝒞 l k).1 W.2
  let 𝒜' : ℕ → Set (Set X) := fun k ↦ ⋃ l ≤ k, range (D l k)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, fun F ↦ ?_⟩
  · refine iUnion₂_subset fun l _ ↦ ?_
    rintro _ ⟨W, rfl⟩
    exact hD𝒜 l k W
  · refine (finite_le_nat k).biUnion fun l _ ↦ ?_
    have : Finite (𝒞 l k) := (h𝒞 l k).2.to_subtype
    exact finite_range (D l k)
  · let l : ℕ := F.card
    let e : Fin l ≃ F := F.equivFin.symm
    let x : Fin l → X := fun i ↦ (e i : X)
    refine ((hevt l x).and (eventually_ge_atTop l)).mono fun k ⟨hxk, hlk⟩ ↦ ?_
    obtain ⟨W, hW𝒞, hxW⟩ := mem_sUnion.mp hxk
    refine ⟨D l k ⟨W, hW𝒞⟩, mem_iUnion₂.mpr ⟨l, hlk, ⟨⟨W, hW𝒞⟩, rfl⟩⟩,
      fun y hyF ↦ ?_⟩
    have hye : x (e.symm ⟨y, hyF⟩) = y := by
      simp [x]
    rw [← hye]
    have hxBox : x ∈ box l (D l k ⟨W, hW𝒞⟩) := by
      rwa [hDbox l k ⟨W, hW𝒞⟩]
    exact hxBox (e.symm ⟨y, hyF⟩) trivial

/-- $\alpha$-Hurewicz analogue of Theorem 2.11 (union-sequence selection formulation): If every
finite power $X^l = (\mathrm{Fin}\ l \to X)$ of $X$ is $\alpha$-Hurewicz, then $X$ satisfies
$U_{\mathrm{fin}}(\alpha\text{-}\Omega, \alpha\text{-}\Omega)$. -/
theorem hasUFinSelection_alphaOmega_of_forall_pi_isAlphaHurewiczSpace
    (h : ∀ l : ℕ, IsAlphaHurewiczSpace (Fin l → X)) :
    HasUFinSelection (omegaCoversOf (IsAlphaOpen : Set X → Prop))
      (omegaSeqCoversOf (IsAlphaOpen : Set X → Prop)) :=
  (hasOmegaFinSelection_isAlphaOpen_of_forall_pi_isAlphaHurewiczSpace h)
    |>.hasUFinSelection_omegaSeqCoversOf fun hS ↦ IsAlphaOpen.sUnion hS

/-- $\alpha$-Hurewicz analogue of Theorem 2.11 (canonical `Topology.HasUnionFinSelection`
formulation): If every finite power $X^l = (\mathrm{Fin}\ l \to X)$ of $X$ is $\alpha$-Hurewicz,
then $X$ satisfies $U_{\mathrm{fin}}(\alpha\text{-}\Omega, \alpha\text{-}\Omega)$. -/
theorem hasUnionFinSelection_alphaOmega_of_forall_pi_isAlphaHurewiczSpace
    (h : ∀ l : ℕ, IsAlphaHurewiczSpace (Fin l → X)) :
    Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | IsAlphaOpen U})
      (Topology.omegaCoversIn {U : Set X | IsAlphaOpen U}) :=
  (hasOmegaFinSelection_isAlphaOpen_of_forall_pi_isAlphaHurewiczSpace h)
    |>.hasUnionFinSelection_omegaCoversIn fun hS ↦ IsAlphaOpen.sUnion hS

end Theorem2_11

/-! ### Lemma 2.12, Theorem 2.13, and Corollary 2.14 -/

section ExtremallyDisconnectedPowers

variable {X : Type*} [TopologicalSpace X]

private lemma exists_open_pi_univ_subset {k : ℕ} {W : Set (Fin k → X)} (hW : IsOpen W)
    {z : Fin k → X} (hz : z ∈ W) :
    ∃ U : Fin k → Set X, (∀ i, IsOpen (U i) ∧ z i ∈ U i) ∧ Set.pi univ U ⊆ W := by
  obtain ⟨I, u, hu, huW⟩ := isOpen_pi_iff.mp hW z hz
  refine ⟨fun i ↦ if i ∈ I then u i else univ, fun i ↦ ?_, fun y hy ↦ huW fun i hi ↦ ?_⟩
  · by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      exact hu i hi
    · simp only [hi, ↓reduceIte, isOpen_univ, mem_univ, and_self]
  · have hi' : i ∈ I := Finset.mem_coe.mp hi
    simpa only [hi', ↓reduceIte] using hy i trivial

private lemma exists_open_pi_closure_subset_of_isThetaOpen {k : ℕ} {A : Set (Fin k → X)}
    (hA : IsThetaOpen A) {z : Fin k → X} (hz : z ∈ A) :
    ∃ U : Fin k → Set X, (∀ i, IsOpen (U i) ∧ z i ∈ U i) ∧
      (Set.pi univ fun i ↦ closure (U i)) ⊆ A := by
  obtain ⟨W, hWo, hzW, hWA⟩ := isThetaOpen_iff.mp hA z hz
  obtain ⟨U, hU, hUW⟩ := exists_open_pi_univ_subset hWo hzW
  refine ⟨U, hU, ?_⟩
  rw [← closure_pi_set]
  exact (closure_mono hUW).trans hWA

/-- Lemma 2.12: Let $X$ be an extremally disconnected topological space and
$k \in \mathbb{N}$. For every $\theta$-$\omega$-cover $\mathcal{A}$ of
$X^k = (\mathrm{Fin}\ k \to X)$, there exists a $\theta$-$\omega$-cover $\mathcal{B}$ of $X$ such
that $\{B^k \mid B \in \mathcal{B}\}$ refines $\mathcal{A}$ (i.e., for every $B \in \mathcal{B}$
there exists $A \in \mathcal{A}$ with $B^k \subseteq A$). -/
theorem exists_thetaOmegaCover_pi_refinement [ExtremallyDisconnected X] (k : ℕ)
    {𝒜 : Set (Set (Fin k → X))}
    (h𝒜 : 𝒜 ∈ omegaCoversOf (IsThetaOpen : Set (Fin k → X) → Prop)) :
    ∃ ℬ ∈ omegaCoversOf (IsThetaOpen : Set X → Prop),
      ∀ B ∈ ℬ, ∃ A ∈ 𝒜, (Set.pi univ fun _ : Fin k ↦ B) ⊆ A := by
  classical
  let Fk : Finset X → Finset (Fin k → X) := fun F ↦ Fintype.piFinset fun _ : Fin k ↦ F
  choose A hA𝒜 hFkA using fun F : Finset X ↦ h𝒜.2 (Fk F)
  have hexU : ∀ (F : Finset X) (z : Fk F),
      ∃ U : Fin k → Set X, (∀ i, IsOpen (U i) ∧ z.1 i ∈ U i) ∧
        (Set.pi univ fun i ↦ closure (U i)) ⊆ A F := fun F z ↦
    exists_open_pi_closure_subset_of_isThetaOpen (h𝒜.1 (A F) (hA𝒜 F)) (hFkA F z.2)
  choose U hUo hUA using hexU
  let V : Finset X → X → Set X := fun F x ↦
    ⋂ (z : Fk F) (i : Fin k) (_ : z.1 i = x), U F z i
  have hVo : ∀ (F : Finset X) (x : X), IsOpen (V F x) := fun F x ↦
    isOpen_iInter_of_finite fun z ↦ isOpen_iInter_of_finite fun i ↦
      isOpen_iInter_of_finite fun _ ↦ (hUo F z i).1
  have hxV : ∀ (F : Finset X) (x : X), x ∈ V F x := fun F x ↦
    mem_iInter.mpr fun z ↦ mem_iInter.mpr fun i ↦ mem_iInter.mpr fun hzi ↦
      hzi ▸ (hUo F z i).2
  have hV_sub : ∀ (F : Finset X) (z : Fk F) (i : Fin k), V F (z.1 i) ⊆ U F z i :=
    fun F z i y hy ↦ by
      have hy1 := mem_iInter.mp hy z
      have hy2 := mem_iInter.mp hy1 i
      exact mem_iInter.mp hy2 rfl
  let B : Finset X → Set X := fun F ↦ ⋃ x ∈ F, closure (V F x)
  have hB_theta : ∀ F : Finset X, IsThetaOpen (B F) := fun F ↦
    isThetaOpen_iUnion fun x ↦ isThetaOpen_iUnion fun _ ↦
      isThetaOpen_of_isClopen ⟨isClosed_closure,
        ExtremallyDisconnected.open_closure (V F x) (hVo F x)⟩
  have hFB : ∀ F : Finset X, (F : Set X) ⊆ B F := fun F x hxF ↦
    mem_biUnion hxF (subset_closure (hxV F x))
  have hBA : ∀ F : Finset X, (Set.pi univ fun _ : Fin k ↦ B F) ⊆ A F := fun F y hy ↦ by
    have hexz : ∀ i : Fin k, ∃ x ∈ F, y i ∈ closure (V F x) := fun i ↦ by
      simpa only [B, mem_iUnion, exists_prop] using hy i trivial
    choose z hzF hyz using hexz
    let z' : Fk F := ⟨z, Fintype.mem_piFinset.mpr hzF⟩
    exact hUA F z' fun i _ ↦ closure_mono (hV_sub F z' i) (hyz i)
  refine ⟨range B, ⟨?_, fun F ↦ ⟨B F, mem_range_self F, hFB F⟩⟩, ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact hB_theta F
  · rintro _ ⟨F, rfl⟩
    exact ⟨A F, hA𝒜 F, hBA F⟩

/-- Lemma 2.12 (`\label{ZA}`, canonical `Topology.omegaCoversIn` proper $\omega$-cover version):
For an extremally disconnected space $X$, every proper $\theta$-$\omega$-cover $\mathcal{A}$ of
$X^k$ admits a proper $\theta$-$\omega$-cover $\mathcal{B}$ of $X$ whose $k$-th powers refine
$\mathcal{A}$. -/
theorem exists_properThetaOmegaCover_pi_refinement [ExtremallyDisconnected X] (k : ℕ)
    {𝒜 : Set (Set (Fin k → X))}
    (h𝒜 : 𝒜 ∈ Topology.omegaCoversIn {U : Set (Fin k → X) | IsThetaOpen U}) :
    ∃ ℬ ∈ Topology.omegaCoversIn {U : Set X | IsThetaOpen U},
      ∀ B ∈ ℬ, ∃ A ∈ 𝒜, (Set.pi univ fun _ : Fin k ↦ B) ⊆ A := by
  have h𝒜mem := Topology.mem_omegaCoversIn_iff.mp h𝒜
  have h𝒜om := Topology.isOmegaCover_iff.mp h𝒜mem.2
  have h𝒜prop := Topology.isProperCover_iff.mp h𝒜om.1
  have h𝒜' : 𝒜 ∈ omegaCoversOf (IsThetaOpen : Set (Fin k → X) → Prop) :=
    ⟨fun U hU ↦ h𝒜mem.1 hU, h𝒜om.2⟩
  obtain ⟨ℬ, hℬ, href⟩ := exists_thetaOmegaCover_pi_refinement k h𝒜'
  refine ⟨ℬ, Topology.mem_omegaCoversIn_iff.mpr ⟨fun B hB ↦ hℬ.1 B hB,
    Topology.isOmegaCover_iff.mpr ⟨Topology.isProperCover_iff.mpr ⟨?_, ?_⟩, hℬ.2⟩⟩, href⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨B, hBℬ, hxB⟩ := hℬ.2 {x}
    exact mem_sUnion.mpr ⟨B, hBℬ, hxB (by simp)⟩
  · intro huniv
    obtain ⟨A, hA𝒜, hsub⟩ := href univ huniv
    have hAuniv : A = univ := eq_univ_iff_forall.mpr fun y ↦ hsub fun _ _ ↦ trivial
    exact h𝒜prop.2 (hAuniv ▸ hA𝒜)

/-- Theorem 2.13: Let $X$ be an extremally disconnected space. If $X$ satisfies the
finite-subfamily $\theta$-$\Omega$ selection principle `HasOmegaFinSelection IsThetaOpen`, then
for each $n \in \mathbb{N}$ the finite power $X^n = (\mathrm{Fin}\ n \to X)$ also satisfies
`HasOmegaFinSelection IsThetaOpen`. -/
theorem HasOmegaFinSelection.pi_of_extremallyDisconnected [ExtremallyDisconnected X]
    (hX : HasOmegaFinSelection (IsThetaOpen : Set X → Prop)) (n : ℕ) :
    HasOmegaFinSelection (IsThetaOpen : Set (Fin n → X) → Prop) := by
  classical
  intro 𝒜 h𝒜
  choose ℬ hℬ hℬref using fun k ↦ exists_thetaOmegaCover_pi_refinement n (h𝒜 k)
  obtain ⟨𝒞, h𝒞, hevt⟩ := hX ℬ hℬ
  choose A hA𝒜 hCA using fun (k : ℕ) (C : 𝒞 k) ↦ hℬref k C.1 ((h𝒞 k).1 C.2)
  let 𝒜' : ℕ → Set (Set (Fin n → X)) := fun k ↦ range (A k)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, fun E ↦ ?_⟩
  · rintro _ ⟨C, rfl⟩
    exact hA𝒜 k C
  · have : Finite (𝒞 k) := (h𝒞 k).2.to_subtype
    exact finite_range (A k)
  · let F : Finset X := E.biUnion fun z ↦ Finset.univ.image z
    refine (hevt F).mono fun k h ↦ ?_
    obtain ⟨C, hC𝒞, hFC⟩ := h
    refine ⟨A k ⟨C, hC𝒞⟩, ⟨⟨C, hC𝒞⟩, rfl⟩, fun z hzE ↦ hCA k ⟨C, hC𝒞⟩ fun i _ ↦ ?_⟩
    apply hFC
    exact Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨z, hzE, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩)

/-- Corollary 2.14: Let $X$ be an extremally disconnected space. Then every
finite power $X^n = (\mathrm{Fin}\ n \to X)$ of $X$ is $\theta$-Hurewicz if and only if $X$
satisfies the finite-subfamily $\theta$-$\Omega$ selection principle
`HasOmegaFinSelection IsThetaOpen`. -/
theorem forall_pi_isThetaHurewiczSpace_iff_hasOmegaFinSelection [ExtremallyDisconnected X] :
    (∀ n : ℕ, IsThetaHurewiczSpace (Fin n → X)) ↔
      HasOmegaFinSelection (IsThetaOpen : Set X → Prop) :=
  ⟨hasOmegaFinSelection_isThetaOpen_of_forall_pi_isThetaHurewiczSpace,
    fun hX n ↦ (hX.pi_of_extremallyDisconnected n).isThetaHurewiczSpace⟩

/-- Finite productivity of $S_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$ for
extremally disconnected spaces: if $X$ is extremally disconnected and satisfies
`Topology.HasFinSelection` for proper $\theta$-$\omega$-covers, then so does every finite power
$X^n = (\mathrm{Fin}\ n \to X)$. -/
theorem hasFinSelection_thetaOmega_pi_of_extremallyDisconnected [ExtremallyDisconnected X]
    (hX : Topology.HasFinSelection (Topology.omegaCoversIn {U : Set X | IsThetaOpen U})
      (Topology.omegaCoversIn {U : Set X | IsThetaOpen U})) (n : ℕ) :
    Topology.HasFinSelection (Topology.omegaCoversIn {U : Set (Fin n → X) | IsThetaOpen U})
      (Topology.omegaCoversIn {U : Set (Fin n → X) | IsThetaOpen U}) := by
  classical
  rw [Topology.hasFinSelection_iff] at hX ⊢
  intro 𝒜 h𝒜
  choose ℬ hℬ hℬref using fun k ↦ exists_properThetaOmegaCover_pi_refinement n (h𝒜 k)
  obtain ⟨𝒞, h𝒞, h𝒞om⟩ := hX ℬ hℬ
  choose A hA𝒜 hCA using fun (k : ℕ) (C : 𝒞 k) ↦ hℬref k C.1 ((h𝒞 k).1 C.2)
  let 𝒜' : ℕ → Set (Set (Fin n → X)) := fun k ↦ range (A k)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨C, rfl⟩
    exact hA𝒜 k C
  · have : Finite (𝒞 k) := (h𝒞 k).2.to_subtype
    exact finite_range (A k)
  · have h𝒞mem := Topology.mem_omegaCoversIn_iff.mp h𝒞om
    have h𝒞cov := Topology.isOmegaCover_iff.mp h𝒞mem.2
    have h𝒞prop := Topology.isProperCover_iff.mp h𝒞cov.1
    have hsub𝒜 : ∀ k, 𝒜' k ⊆ 𝒜 k := fun k _ ⟨C, hCeq⟩ ↦ hCeq ▸ hA𝒜 k C
    have huniv : univ ∉ ⋃ k, 𝒜' k := by
      intro hmem
      obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
      have hk𝒜 : univ ∈ 𝒜 k := hsub𝒜 k hk
      exact (Topology.isProperCover_iff.mp
        (Topology.isOmegaCover_iff.mp (Topology.mem_omegaCoversIn_iff.mp (h𝒜 k)).2).1).2 hk𝒜
    have hfin_cov : ∀ E : Finset (Fin n → X), ∃ U ∈ ⋃ k, 𝒜' k, (E : Set (Fin n → X)) ⊆ U := by
      intro E
      let F : Finset X := E.biUnion fun z ↦ Finset.univ.image z
      obtain ⟨C, hC_iUnion, hFC⟩ := h𝒞cov.2 F
      obtain ⟨k, hCk⟩ := mem_iUnion.mp hC_iUnion
      refine ⟨A k ⟨C, hCk⟩, mem_iUnion.mpr ⟨k, ⟨⟨C, hCk⟩, rfl⟩⟩, fun z hzE ↦ ?_⟩
      refine hCA k ⟨C, hCk⟩ fun i _ ↦ hFC ?_
      exact Finset.mem_coe.mpr
        (Finset.mem_biUnion.mpr ⟨z, hzE, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩)
    refine Topology.mem_omegaCoversIn_iff.mpr ⟨?_,
      Topology.isOmegaCover_iff.mpr ⟨Topology.isProperCover_iff.mpr ⟨?_, huniv⟩, hfin_cov⟩⟩
    · intro U hU
      obtain ⟨k, hk⟩ := mem_iUnion.mp hU
      exact (Topology.mem_omegaCoversIn_iff.mp (h𝒜 k)).1 (hsub𝒜 k hk)
    · refine eq_univ_iff_forall.mpr fun z ↦ ?_
      obtain ⟨U, hU, hzU⟩ := hfin_cov {z}
      exact mem_sUnion.mpr ⟨U, hU, hzU (by simp)⟩

/-- Counterexample on `Bool` showing why finite-cover unions do not preserve box containment in
Theorem 2.13: $(\bigcup \mathcal{C})^2 \not\subseteq \bigcup_{C \in \mathcal{C}}
C^2$ for the two-element cover $\mathcal{C} = \{\{\mathrm{false}\}, \{\mathrm{true}\}\}$. -/
theorem exists_finset_union_pi_not_subset_iUnion_pi :
    ∃ 𝒞 : Set (Set Bool), 𝒞.Finite ∧
      ¬ (Set.pi univ (fun _ : Fin 2 ↦ ⋃₀ 𝒞) ⊆
        ⋃ C ∈ 𝒞, Set.pi univ (fun _ : Fin 2 ↦ C)) := by
  refine ⟨{{false}, {true}}, (finite_singleton _).insert _, fun hsub ↦ ?_⟩
  let z : Fin 2 → Bool := fun i ↦ decide (i.1 = 1)
  have hz : z ∈ Set.pi univ (fun _ : Fin 2 ↦ ⋃₀ ({({false} : Set Bool), {true}})) := by
    intro i _
    cases h : z i
    · exact mem_sUnion.mpr ⟨{false}, Or.inl rfl, rfl⟩
    · exact mem_sUnion.mpr ⟨{true}, Or.inr rfl, rfl⟩
  obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.mp (hsub hz)
  have h0 : z 0 ∈ C := hzC 0 trivial
  have h1 : z 1 ∈ C := hzC 1 trivial
  rcases hC with rfl | rfl
  · simp [z] at h1
  · simp [z] at h0

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.13 and
Corollary 2.14 on discrete $\mathbb{N}$: $\mathbb{N}$ is infinite, extremally
disconnected, and satisfies `HasOmegaFinSelection IsThetaOpen`. -/
theorem nonvacuity_extremallyDisconnected_hasOmegaFinSelection_nat :
    Infinite ℕ ∧ ExtremallyDisconnected ℕ ∧
      HasOmegaFinSelection (IsThetaOpen : Set ℕ → Prop) :=
  ⟨inferInstance, ⟨fun U _ ↦ isOpen_discrete (closure U)⟩,
    hasOmegaFinSelection_isThetaOpen_of_forall_pi_isThetaHurewiczSpace fun _ ↦
      isThetaHurewiczSpace_of_countable⟩

end ExtremallyDisconnectedPowers

end Papers.arxiv_2307_00487
