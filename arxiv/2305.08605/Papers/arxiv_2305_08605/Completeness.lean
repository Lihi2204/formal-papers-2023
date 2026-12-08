module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Kirill
Kopnev, "The Finite Model Property of Some Non-normal Modal Logics with the Transitivity Axiom",
arXiv:2305.08605 (arXiv:2305.08605v1), https://arxiv.org/abs/2305.08605. Original paper copyright
(c) 2023 Kirill Kopnev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Logic.NeighborhoodModal.Canonical
public import PaperLib.Logic.NeighborhoodModal.Defs
public import Papers.arxiv_2305_08605.Prerequisites.Logic.NeighborhoodModal.Filtration

/-!
# Strong Completeness of $\mathrm{E4}$, $\mathrm{EMC4}$, and $\mathrm{S04}$ (`arXiv:2305.08605`)

Formalization of Sections 1–4 of Kirill Kopnev, *The Finite Model Property of Some Non-normal Modal
Logics with the Transitivity Axiom* (`main.tex`,
`arXiv:2305.08605v1`):

- **Language and Logics (Section 1)**: classical modal syntax, substitutions, logics $\mathrm{E4}$,
  $\mathrm{EMC4}$, and $\mathrm{S04}$, together with soundness and consistency of $\mathrm{E4}$,
  $\mathrm{EMC4}$, and $\mathrm{S04}$ on concrete nontrivial neighborhood frames, and the exact
  syntactic relationship between $\mathrm{EMC4}$ and $\mathrm{EK4}$ (see
  `README.md#formalization-notes`).
- **Neighborhood Semantics and Canonical Models (Sections 2–3)**: imported from
  `PaperLib.Logic.NeighborhoodModal`.
- **Strong Completeness (Section 4)**: reflexivity, regularity, monotonicity, and transitivity
  correspondence, transitivity/regularity/reflexivity of minimal canonical frames, preservation
  under supplementation, canonicity of $(F^-_L)^{\#}$ for $L \supseteq \mathrm{EM}$, and strong
  completeness of $\mathrm{E4}$, $\mathrm{EMC4}$, and $\mathrm{S04}$ with respect to their intended
  classes of neighborhood frames.

## Main declarations

- `Papers.«arxiv-2305.08605».isConsistentLogic_logicE4`,
  `Papers.«arxiv-2305.08605».isConsistentLogic_logicEMC4`,
  `Papers.«arxiv-2305.08605».isConsistentLogic_logicS04`: consistency of $\mathrm{E4}$,
  $\mathrm{EMC4}$, and $\mathrm{S04}$.
- `Papers.«arxiv-2305.08605».isCanonical_logicE4`,
  `Papers.«arxiv-2305.08605».isCanonical_logicEMC4`,
  `Papers.«arxiv-2305.08605».isCanonical_logicS04`: canonicity of $\mathrm{E4}$,
  $\mathrm{EMC4}$, and $\mathrm{S04}$ via minimal canonical frames and their supplementations.
- `Papers.«arxiv-2305.08605».stronglyComplete_logicE4`,
  `Papers.«arxiv-2305.08605».stronglyComplete_logicEMC4`,
  `Papers.«arxiv-2305.08605».stronglyComplete_logicS04`: strong completeness of $\mathrm{E4}$,
  $\mathrm{EMC4}$, and $\mathrm{S04}$ with respect to transitive, transitive-monotonic-regular,
  and transitive-monotonic-reflexive neighborhood frames respectively.
- `Papers.«arxiv-2305.08605».ek4_subset_emc4_and_strict`,
  `Papers.«arxiv-2305.08605».ek4_ne_emc4`: verified discrepancy between $\mathrm{EMC4}$ and
  $\mathrm{EK4}$ in classical modal logic without necessitation (`README.md#formalization-notes`).

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 73–130`): `ModalLogic.logicE4`, `ModalLogic.logicEMC4`, `ModalLogic.logicS04`,
    `ek4_subset_emc4_and_strict`, `ek4_ne_emc4`.
  - Section 2 (`lines 132–201`): `PaperLib.Logic.NeighborhoodModal.Defs`.
  - Section 3 (`lines 204–258`): `PaperLib.Logic.NeighborhoodModal.Canonical`.
  - Section 4 (`lines 260–434`): `isCanonical_logicE4`, `isCanonical_logicEMC4`,
    `isCanonical_logicS04`, `stronglyComplete_logicE4`, `stronglyComplete_logicEMC4`,
    `stronglyComplete_logicS04`.
-/

public section

namespace Papers.arxiv_2305_08605

open ModalLogic NeighborhoodFrame

/-- The identity neighborhood frame on `Bool`, `⟨fun X ↦ X⟩`, is reflexive, monotonic,
regular, and transitive, and validates all axioms of `logicE4`, `logicEMC4`, and `logicS04`. -/
private theorem validOnFrame_idBool :
    let F : NeighborhoodFrame Bool := ⟨fun X ↦ X⟩
    (∀ ψ ∈ logicE4, ψ.NbhdValidOnFrame F) ∧
      (∀ ψ ∈ logicEMC4, ψ.NbhdValidOnFrame F) ∧
      (∀ ψ ∈ logicS04, ψ.NbhdValidOnFrame F) := by
  let F : NeighborhoodFrame Bool := ⟨fun X ↦ X⟩
  have hrefl : F.IsReflexive := fun _ _ h ↦ h
  have hmon : F.IsMonotonic := fun _ _ hXY _ h ↦ hXY h
  have hreg : F.IsRegular := fun _ _ _ h ↦ h
  have htrans : F.IsTransitive := fun _ _ h ↦ h
  have h4 : (axFour 0).NbhdValidOnFrame F :=
    (NeighborhoodFrame.isTransitive_iff_valid_axiomFour 0 F).mpr htrans
  have hT : (axT 0).NbhdValidOnFrame F :=
    (NeighborhoodFrame.isReflexive_iff_valid_axiomT 0 F).mpr hrefl
  have hM : (axM 0 1).NbhdValidOnFrame F :=
    (NeighborhoodFrame.isMonotonic_iff_valid_axiomM (by decide : (0 : ℕ) ≠ 1) F).mpr hmon
  have hC : (axC 0 1).NbhdValidOnFrame F :=
    (NeighborhoodFrame.isRegular_iff_valid_axiomC (by decide : (0 : ℕ) ≠ 1) F).mpr hreg
  exact ⟨fun _ hψ ↦ nbhdValidOnFrame_of_mem_logicE4 h4 hψ,
    fun _ hψ ↦ nbhdValidOnFrame_of_mem_logicEMC4 h4 hM hC hψ,
    fun _ hψ ↦ nbhdValidOnFrame_of_mem_logicS04 h4 hT hM hψ⟩

/-- Non-vacuity witness for the intended frame classes of $\mathrm{E4}$, $\mathrm{EMC4}$, and
$\mathrm{S04}$: the discrete identity frame on `Bool` is nontrivial, finite, reflexive, monotonic,
regular, and transitive. -/
theorem exists_nontrivial_s04_emc4_frame :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Finite W) (F : NeighborhoodFrame W),
      F.IsReflexive ∧ F.IsMonotonic ∧ F.IsRegular ∧ F.IsTransitive :=
  ⟨Bool, inferInstance, inferInstance, ⟨fun X ↦ X⟩,
    fun _ _ h ↦ h, fun _ _ hXY _ h ↦ hXY h, fun _ _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- $\mathrm{E4}$ is consistent. -/
theorem isConsistentLogic_logicE4 : IsConsistentLogic logicE4 := by
  intro hbot
  have hval := validOnFrame_idBool.1 _ hbot (fun _ ↦ ∅) true
  exact hval

/-- $\mathrm{EMC4}$ is consistent. -/
theorem isConsistentLogic_logicEMC4 : IsConsistentLogic logicEMC4 := by
  intro hbot
  have hval := validOnFrame_idBool.2.1 _ hbot (fun _ ↦ ∅) true
  exact hval

/-- $\mathrm{S04}$ is consistent. -/
theorem isConsistentLogic_logicS04 : IsConsistentLogic logicS04 := by
  intro hbot
  have hval := validOnFrame_idBool.2.2 _ hbot (fun _ ↦ ∅) true
  exact hval

/-- Soundness of $\mathrm{E4}$ on all transitive neighborhood frames. -/
theorem sound_logicE4 {W : Type*} (F : NeighborhoodFrame W) (htrans : F.IsTransitive)
    {φ : ModalFormula ℕ} (hφ : φ ∈ logicE4) : φ.NbhdValidOnFrame F :=
  nbhdValidOnFrame_of_mem_logicE4
    ((NeighborhoodFrame.isTransitive_iff_valid_axiomFour 0 F).mpr htrans) hφ

/-- Soundness of $\mathrm{EMC4}$ on all monotonic, regular, transitive neighborhood frames. -/
theorem sound_logicEMC4 {W : Type*} (F : NeighborhoodFrame W)
    (hmon : F.IsMonotonic) (hreg : F.IsRegular) (htrans : F.IsTransitive)
    {φ : ModalFormula ℕ} (hφ : φ ∈ logicEMC4) : φ.NbhdValidOnFrame F :=
  nbhdValidOnFrame_of_mem_logicEMC4
    ((NeighborhoodFrame.isTransitive_iff_valid_axiomFour 0 F).mpr htrans)
    ((NeighborhoodFrame.isMonotonic_iff_valid_axiomM (by decide : (0 : ℕ) ≠ 1) F).mpr hmon)
    ((NeighborhoodFrame.isRegular_iff_valid_axiomC (by decide : (0 : ℕ) ≠ 1) F).mpr hreg) hφ

/-- Soundness of $\mathrm{S04}$ on all reflexive, monotonic, transitive neighborhood frames. -/
theorem sound_logicS04 {W : Type*} (F : NeighborhoodFrame W)
    (hrefl : F.IsReflexive) (hmon : F.IsMonotonic) (htrans : F.IsTransitive)
    {φ : ModalFormula ℕ} (hφ : φ ∈ logicS04) : φ.NbhdValidOnFrame F :=
  nbhdValidOnFrame_of_mem_logicS04
    ((NeighborhoodFrame.isTransitive_iff_valid_axiomFour 0 F).mpr htrans)
    ((NeighborhoodFrame.isReflexive_iff_valid_axiomT 0 F).mpr hrefl)
    ((NeighborhoodFrame.isMonotonic_iff_valid_axiomM (by decide : (0 : ℕ) ≠ 1) F).mpr hmon) hφ

/-- The minimal canonical frame $F^-_{\mathrm{E4}}$ is transitive, canonical, and validates
$\mathrm{E4}$. -/
theorem isCanonical_logicE4 : IsCanonical logicE4 := by
  refine ⟨minCanonicalFrame logicE4, isCanonicalFrame_minCanonicalFrame isClosed_logicE4, ?_⟩
  exact fun _ hφ ↦ sound_logicE4 _
    (isTransitive_minCanonicalFrame isClosed_logicE4 Set.Subset.rfl) hφ

/-- The supplemented minimal canonical frame $(F^-_{\mathrm{EMC4}})^{\#}$ is monotonic, regular,
transitive, canonical, and validates $\mathrm{EMC4}$. -/
theorem isCanonical_logicEMC4 : IsCanonical logicEMC4 := by
  let F := (minCanonicalFrame logicEMC4).supplement
  have hmon : F.IsMonotonic := (minCanonicalFrame logicEMC4).isMonotonic_supplement
  have hreg : F.IsRegular :=
    (isRegular_minCanonicalFrame isClosed_logicEMC4 logicEC_subset_logicEMC4).supplement
  have htrans : F.IsTransitive :=
    (isTransitive_minCanonicalFrame isClosed_logicEMC4 logicE4_subset_logicEMC4).supplement
  refine ⟨F, isCanonicalFrame_supplement_minCanonicalFrame isClosed_logicEMC4
    logicEM_subset_logicEMC4, fun _ hφ ↦ sound_logicEMC4 F hmon hreg htrans hφ⟩

/-- The supplemented minimal canonical frame $(F^-_{\mathrm{S04}})^{\#}$ is reflexive, monotonic,
transitive, canonical, and validates $\mathrm{S04}$. -/
theorem isCanonical_logicS04 : IsCanonical logicS04 := by
  let F := (minCanonicalFrame logicS04).supplement
  have hrefl : F.IsReflexive :=
    (isReflexive_minCanonicalFrame isClosed_logicS04 logicET_subset_logicS04).supplement
  have hmon : F.IsMonotonic := (minCanonicalFrame logicS04).isMonotonic_supplement
  have htrans : F.IsTransitive :=
    (isTransitive_minCanonicalFrame isClosed_logicS04 logicE4_subset_logicS04).supplement
  refine ⟨F, isCanonicalFrame_supplement_minCanonicalFrame isClosed_logicS04
    logicEM_subset_logicS04, fun _ hφ ↦ sound_logicS04 F hrefl hmon htrans hφ⟩

/-- Strong completeness of $\mathrm{E4}$ with respect to the class of transitive nonempty
neighborhood frames. -/
theorem stronglyComplete_logicE4 :
    IsStronglyComplete logicE4
      (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦ F.IsTransitive) :=
  isStronglyComplete_of_canonical_mem isClosed_logicE4 isConsistentLogic_logicE4
    (minCanonicalFrame logicE4) (isCanonicalFrame_minCanonicalFrame isClosed_logicE4)
    (isTransitive_minCanonicalFrame isClosed_logicE4 Set.Subset.rfl)

/-- Strong completeness of $\mathrm{EMC4}$ with respect to the class of monotonic, regular, and
transitive nonempty neighborhood frames. -/
theorem stronglyComplete_logicEMC4 :
    IsStronglyComplete logicEMC4
      (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦
        F.IsMonotonic ∧ F.IsRegular ∧ F.IsTransitive) := by
  let F := (minCanonicalFrame logicEMC4).supplement
  refine isStronglyComplete_of_canonical_mem isClosed_logicEMC4 isConsistentLogic_logicEMC4
    F (isCanonicalFrame_supplement_minCanonicalFrame isClosed_logicEMC4 logicEM_subset_logicEMC4) ?_
  exact ⟨(minCanonicalFrame logicEMC4).isMonotonic_supplement,
    (isRegular_minCanonicalFrame isClosed_logicEMC4 logicEC_subset_logicEMC4).supplement,
    (isTransitive_minCanonicalFrame isClosed_logicEMC4 logicE4_subset_logicEMC4).supplement⟩

/-- Strong completeness of $\mathrm{S04}$ with respect to the class of reflexive, monotonic, and
transitive nonempty neighborhood frames. -/
theorem stronglyComplete_logicS04 :
    IsStronglyComplete logicS04
      (fun (W : Type) [Nonempty W] (F : NeighborhoodFrame W) ↦
        F.IsReflexive ∧ F.IsMonotonic ∧ F.IsTransitive) := by
  let F := (minCanonicalFrame logicS04).supplement
  refine isStronglyComplete_of_canonical_mem isClosed_logicS04 isConsistentLogic_logicS04
    F (isCanonicalFrame_supplement_minCanonicalFrame isClosed_logicS04 logicEM_subset_logicS04) ?_
  exact ⟨(isReflexive_minCanonicalFrame isClosed_logicS04 logicET_subset_logicS04).supplement,
    (minCanonicalFrame logicS04).isMonotonic_supplement,
    (isTransitive_minCanonicalFrame isClosed_logicS04 logicE4_subset_logicS04).supplement⟩

/-- Strict separation between $\mathrm{EK4}$ and $\mathrm{EMC4}$ in classical modal logic
(`README.md#formalization-notes`): $\mathrm{EK4} \subseteq \mathrm{EMC4}$, while neither
$(\mathrm{M})$ nor
$(\mathrm{C})$ is provable in $\mathrm{EK4}$. -/
theorem ek4_subset_emc4_and_strict :
    logicEK4 ⊆ logicEMC4 ∧ axM 0 1 ∉ logicEK4 ∧ axC 0 1 ∉ logicEK4 :=
  ⟨logicEK4_subset_logicEMC4, not_axM_mem_logicEK4, not_axC_mem_logicEK4⟩

/-- Refutation of the Section 1 equality $\mathrm{EMC4} = \mathrm{EK4}$
(`README.md#formalization-notes` §1):
$\mathrm{EK4} \neq \mathrm{EMC4}$ because $(\mathrm{M}) \in \mathrm{EMC4} \setminus
\mathrm{EK4}$. -/
theorem ek4_ne_emc4 : logicEK4 ≠ logicEMC4 := by
  intro heq
  have hM : axM 0 1 ∈ logicEMC4 := by
    rw [logicEMC4_def, mem_ofAxioms_iff]
    exact Generated.ax (by simp)
  rw [← heq] at hM
  exact not_axM_mem_logicEK4 hM

end Papers.arxiv_2305_08605
