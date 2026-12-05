module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zanyar A. Ameen, "A note on somewhat fuzzy
   continuity", arXiv:2305.05376 (v1), https://arxiv.org/abs/2305.05376, DOI:
   https://doi.org/10.22105/jfea.2022.356442.1230. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.SoftTopology.Generation
public import PaperLib.Topology.SoftTopology.Maps
public import Papers.arxiv_2305_05376.GeneralTopology
public import Papers.arxiv_2305_05376.SoftOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Soft Continuity, Soft Openness, and Separation Witnesses (`arXiv:2305.05376v1`)

This module establishes the map-level equivalences and multi-parameter separation witnesses for the
soft-topology counterpart stated in the concluding remark at the end of Section 2 of Zanyar A.
Ameen, *A note on somewhat fuzzy continuity* (`arXiv:2305.05376v1`), built directly on the canonical
`_root_.SoftTopology` and `SoftMap` carriers (`SoftMap.IsContinuous`, `SoftMap.IsOpenMap`,
`SoftMap.preimage`, `SoftMap.image`):

1. **Soft continuity and soft openness equivalences**:
   `SoftTopology.IsSoftSemicontinuous`, `SoftTopology.IsSomewhatSoftContinuous`,
   `SoftTopology.IsSomewhatSoftSemicontinuous`, `SoftTopology.IsSoftSemiopenMap`,
   `SoftTopology.IsSomewhatSoftOpenMap`, `SoftTopology.IsSomewhatSoftSemiopenMap`, Diagram 2
   implications, and the main equivalences
   `SoftTopology.isSomewhatSoftContinuous_iff_isSomewhatSoftSemicontinuous` and
   `SoftTopology.isSomewhatSoftOpenMap_iff_isSomewhatSoftSemiopenMap`.
2. **Multi-parameter separation witnesses on `SoftSet ℝ Bool`**:
   non-constant soft sets on `euclideanBoolSoftTopology` separating soft semiopenness from soft
   openness (`SoftTopology.softSliceIco_isSoftSemiopen_not_isSoftOpen`) and somewhat soft openness
   from soft semiopenness (`SoftTopology.softTwoSlice_isSomewhatSoftOpen_not_isSoftSemiopen`).

## Main declarations

- `Papers.arxiv_2305_05376.SoftTopology.IsSoftSemicontinuous`,
  `Papers.arxiv_2305_05376.SoftTopology.IsSomewhatSoftContinuous`,
  `Papers.arxiv_2305_05376.SoftTopology.IsSomewhatSoftSemicontinuous`: soft semicontinuity,
  somewhat soft continuity, and somewhat soft semicontinuity on `SoftMap`.
- `Papers.arxiv_2305_05376.SoftTopology.IsSoftSemiopenMap`,
  `Papers.arxiv_2305_05376.SoftTopology.IsSomewhatSoftOpenMap`,
  `Papers.arxiv_2305_05376.SoftTopology.IsSomewhatSoftSemiopenMap`: soft semiopenness, somewhat
  soft openness, and somewhat soft semiopenness on `SoftMap`.
- `Papers.arxiv_2305_05376.SoftTopology.isSomewhatSoftContinuous_iff_isSomewhatSoftSemicontinuous`
  and `Papers.arxiv_2305_05376.SoftTopology.isSomewhatSoftOpenMap_iff_isSomewhatSoftSemiopenMap`:
  soft-topology counterparts of the main equivalences.
- `Papers.arxiv_2305_05376.SoftTopology.euclideanBoolSoftTopology`,
  `Papers.arxiv_2305_05376.SoftTopology.softSliceIco`,
  `Papers.arxiv_2305_05376.SoftTopology.softTwoSlice`,
  `Papers.arxiv_2305_05376.SoftTopology.softSliceIco_isSoftSemiopen_not_isSoftOpen`,
  `Papers.arxiv_2305_05376.SoftTopology.softTwoSlice_isSomewhatSoftOpen_not_isSoftSemiopen`:
  multi-parameter soft separation witnesses on `SoftSet ℝ Bool`.

## Source correspondence

All references point to
`A_note_on_somewhat_continuous_functions_Final.tex`
(`arXiv:2305.05376v1`):

- Section 2 concluding remark on soft topology (line 240, citing Ameen, Asaad, and Al-shami
  `\cite{z2}`): `SoftTopology.IsSoftSemicontinuous`, `SoftTopology.IsSomewhatSoftContinuous`,
  `SoftTopology.IsSomewhatSoftSemicontinuous`, `SoftTopology.IsSoftSemiopenMap`,
  `SoftTopology.IsSomewhatSoftOpenMap`, `SoftTopology.IsSomewhatSoftSemiopenMap`,
  `SoftTopology.isSoftContinuous_isSoftSemicontinuous`,
  `SoftTopology.isSoftSemicontinuous_isSomewhatSoftContinuous`,
  `SoftTopology.isSoftContinuous_isSomewhatSoftContinuous`,
  `SoftTopology.isSoftOpenMap_isSoftSemiopenMap`,
  `SoftTopology.isSoftSemiopenMap_isSomewhatSoftOpenMap`,
  `SoftTopology.isSoftOpenMap_isSomewhatSoftOpenMap`,
  `SoftTopology.isSomewhatSoftContinuous_iff_isSomewhatSoftSemicontinuous`,
  `SoftTopology.isSomewhatSoftOpenMap_iff_isSomewhatSoftSemiopenMap`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05376

namespace SoftTopology

section SoftContinuityAndOpenness

variable {X Y E K : Type*} (τ : _root_.SoftTopology X E) (σ : _root_.SoftTopology Y K)

private lemma softMap_image_eq_bot_iff (f : SoftMap X E Y K) (F : SoftSet X E) :
    f.image F = ⊥ ↔ F = ⊥ := by
  constructor
  · intro hbot
    by_contra hne
    obtain ⟨p, hp⟩ := SoftSet.ne_bot_iff_exists_mem.mp hne
    have him : f.toPointMap p ∈ f.image F :=
      (SoftMap.mem_image_iff f).mpr ⟨p, hp, rfl⟩
    rw [hbot] at him
    exact (SoftSet.mem_bot.mp him)
  · rintro rfl
    exact SoftMap.image_bot f

/-- A soft mapping `f` is soft semicontinuous if soft preimages of soft open sets are soft
semiopen. -/
def IsSoftSemicontinuous (f : SoftMap X E Y K) : Prop :=
  ∀ G : SoftSet Y K, σ.IsOpen G → IsSoftSemiopen τ (f.preimage G)

/-- Definitional unfolding of `SoftTopology.IsSoftSemicontinuous`. -/
lemma isSoftSemicontinuous_def (f : SoftMap X E Y K) :
    IsSoftSemicontinuous τ σ f =
      ∀ G : SoftSet Y K, σ.IsOpen G → IsSoftSemiopen τ (f.preimage G) := by rfl

/-- Characterization of `SoftTopology.IsSoftSemicontinuous`. -/
@[simp, grind =]
lemma isSoftSemicontinuous_iff {f : SoftMap X E Y K} :
    IsSoftSemicontinuous τ σ f ↔
      ∀ G : SoftSet Y K, σ.IsOpen G → IsSoftSemiopen τ (f.preimage G) := Iff.rfl

/-- A soft mapping `f` is somewhat soft continuous (Ameen–Asaad–Al-shami) if soft preimages of
soft open sets are somewhat soft open. -/
def IsSomewhatSoftContinuous (f : SoftMap X E Y K) : Prop :=
  ∀ G : SoftSet Y K, σ.IsOpen G → IsSomewhatSoftOpen τ (f.preimage G)

/-- Definitional unfolding of `SoftTopology.IsSomewhatSoftContinuous`. -/
lemma isSomewhatSoftContinuous_def (f : SoftMap X E Y K) :
    IsSomewhatSoftContinuous τ σ f =
      ∀ G : SoftSet Y K, σ.IsOpen G → IsSomewhatSoftOpen τ (f.preimage G) := by rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftContinuous`. -/
@[simp, grind =]
lemma isSomewhatSoftContinuous_iff {f : SoftMap X E Y K} :
    IsSomewhatSoftContinuous τ σ f ↔
      ∀ G : SoftSet Y K, σ.IsOpen G → IsSomewhatSoftOpen τ (f.preimage G) := Iff.rfl

/-- A soft mapping `f` is somewhat soft semicontinuous if soft preimages of soft open sets are
somewhat soft semiopen. -/
def IsSomewhatSoftSemicontinuous (f : SoftMap X E Y K) : Prop :=
  ∀ G : SoftSet Y K, σ.IsOpen G → IsSomewhatSoftSemiopen τ (f.preimage G)

/-- Definitional unfolding of `SoftTopology.IsSomewhatSoftSemicontinuous`. -/
lemma isSomewhatSoftSemicontinuous_def (f : SoftMap X E Y K) :
    IsSomewhatSoftSemicontinuous τ σ f =
      ∀ G : SoftSet Y K, σ.IsOpen G → IsSomewhatSoftSemiopen τ (f.preimage G) := by rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftSemicontinuous`. -/
@[simp, grind =]
lemma isSomewhatSoftSemicontinuous_iff {f : SoftMap X E Y K} :
    IsSomewhatSoftSemicontinuous τ σ f ↔
      ∀ G : SoftSet Y K, σ.IsOpen G → IsSomewhatSoftSemiopen τ (f.preimage G) := Iff.rfl

/-- A soft mapping `f` is soft semiopen if soft images of soft open sets are soft semiopen. -/
def IsSoftSemiopenMap (f : SoftMap X E Y K) : Prop :=
  ∀ F : SoftSet X E, τ.IsOpen F → IsSoftSemiopen σ (f.image F)

/-- Definitional unfolding of `SoftTopology.IsSoftSemiopenMap`. -/
lemma isSoftSemiopenMap_def (f : SoftMap X E Y K) :
    IsSoftSemiopenMap τ σ f =
      ∀ F : SoftSet X E, τ.IsOpen F → IsSoftSemiopen σ (f.image F) := by rfl

/-- Characterization of `SoftTopology.IsSoftSemiopenMap`. -/
@[simp, grind =]
lemma isSoftSemiopenMap_iff {f : SoftMap X E Y K} :
    IsSoftSemiopenMap τ σ f ↔
      ∀ F : SoftSet X E, τ.IsOpen F → IsSoftSemiopen σ (f.image F) := Iff.rfl

/-- A soft mapping `f` is somewhat soft open (Ameen–Asaad–Al-shami) if soft images of soft open
sets are somewhat soft open. -/
def IsSomewhatSoftOpenMap (f : SoftMap X E Y K) : Prop :=
  ∀ F : SoftSet X E, τ.IsOpen F → IsSomewhatSoftOpen σ (f.image F)

/-- Definitional unfolding of `SoftTopology.IsSomewhatSoftOpenMap`. -/
lemma isSomewhatSoftOpenMap_def (f : SoftMap X E Y K) :
    IsSomewhatSoftOpenMap τ σ f =
      ∀ F : SoftSet X E, τ.IsOpen F → IsSomewhatSoftOpen σ (f.image F) := by rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftOpenMap`. -/
@[simp, grind =]
lemma isSomewhatSoftOpenMap_iff {f : SoftMap X E Y K} :
    IsSomewhatSoftOpenMap τ σ f ↔
      ∀ F : SoftSet X E, τ.IsOpen F → IsSomewhatSoftOpen σ (f.image F) := Iff.rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftOpenMap` via non-null soft open subsets of
images of non-null soft open sets. -/
lemma isSomewhatSoftOpenMap_iff_exists_softOpen {f : SoftMap X E Y K} :
    IsSomewhatSoftOpenMap τ σ f ↔
      ∀ F : SoftSet X E, τ.IsOpen F → F ≠ ⊥ →
        ∃ V : SoftSet Y K, σ.IsOpen V ∧ V ≠ ⊥ ∧ V ≤ f.image F := by
  simp only [isSomewhatSoftOpenMap_iff, isSomewhatSoftOpen_iff_exists_softOpen, ne_eq,
    softMap_image_eq_bot_iff]

/-- A soft mapping `f` is somewhat soft semiopen if soft images of soft open sets are somewhat
soft semiopen. -/
def IsSomewhatSoftSemiopenMap (f : SoftMap X E Y K) : Prop :=
  ∀ F : SoftSet X E, τ.IsOpen F → IsSomewhatSoftSemiopen σ (f.image F)

/-- Definitional unfolding of `SoftTopology.IsSomewhatSoftSemiopenMap`. -/
lemma isSomewhatSoftSemiopenMap_def (f : SoftMap X E Y K) :
    IsSomewhatSoftSemiopenMap τ σ f =
      ∀ F : SoftSet X E, τ.IsOpen F → IsSomewhatSoftSemiopen σ (f.image F) := by rfl

/-- Characterization of `SoftTopology.IsSomewhatSoftSemiopenMap`. -/
@[simp, grind =]
lemma isSomewhatSoftSemiopenMap_iff {f : SoftMap X E Y K} :
    IsSomewhatSoftSemiopenMap τ σ f ↔
      ∀ F : SoftSet X E, τ.IsOpen F → IsSomewhatSoftSemiopen σ (f.image F) := Iff.rfl

/-- Every soft continuous mapping is soft semicontinuous. -/
theorem isSoftContinuous_isSoftSemicontinuous {f : SoftMap X E Y K}
    (h : f.IsContinuous τ σ) : IsSoftSemicontinuous τ σ f :=
  fun _G hG ↦ isSoftOpen_isSoftSemiopen τ (h.isOpen_preimage hG)

/-- Every soft semicontinuous mapping is somewhat soft continuous. -/
theorem isSoftSemicontinuous_isSomewhatSoftContinuous {f : SoftMap X E Y K}
    (h : IsSoftSemicontinuous τ σ f) : IsSomewhatSoftContinuous τ σ f :=
  fun G hG ↦ isSoftSemiopen_isSomewhatSoftOpen τ ((isSoftSemicontinuous_iff τ σ).mp h G hG)

/-- Every soft continuous mapping is somewhat soft continuous. -/
theorem isSoftContinuous_isSomewhatSoftContinuous {f : SoftMap X E Y K}
    (h : f.IsContinuous τ σ) : IsSomewhatSoftContinuous τ σ f :=
  isSoftSemicontinuous_isSomewhatSoftContinuous τ σ (isSoftContinuous_isSoftSemicontinuous τ σ h)

/-- Every soft open mapping is soft semiopen. -/
theorem isSoftOpenMap_isSoftSemiopenMap {f : SoftMap X E Y K}
    (h : f.IsOpenMap τ σ) : IsSoftSemiopenMap τ σ f :=
  fun _F hF ↦ isSoftOpen_isSoftSemiopen σ (h.isOpen_image hF)

/-- Every soft semiopen mapping is somewhat soft open. -/
theorem isSoftSemiopenMap_isSomewhatSoftOpenMap {f : SoftMap X E Y K}
    (h : IsSoftSemiopenMap τ σ f) : IsSomewhatSoftOpenMap τ σ f :=
  fun F hF ↦ isSoftSemiopen_isSomewhatSoftOpen σ ((isSoftSemiopenMap_iff τ σ).mp h F hF)

/-- Every soft open mapping is somewhat soft open. -/
theorem isSoftOpenMap_isSomewhatSoftOpenMap {f : SoftMap X E Y K}
    (h : f.IsOpenMap τ σ) : IsSomewhatSoftOpenMap τ σ f :=
  isSoftSemiopenMap_isSomewhatSoftOpenMap τ σ (isSoftOpenMap_isSoftSemiopenMap τ σ h)

/-- A soft mapping `f` is somewhat soft continuous if and only if it is somewhat soft
semicontinuous. -/
theorem isSomewhatSoftContinuous_iff_isSomewhatSoftSemicontinuous (f : SoftMap X E Y K) :
    IsSomewhatSoftContinuous τ σ f ↔ IsSomewhatSoftSemicontinuous τ σ f := by
  simp only [isSomewhatSoftContinuous_iff, isSomewhatSoftSemicontinuous_iff,
    isSomewhatSoftOpen_iff_isSomewhatSoftSemiopen]

/-- A soft mapping `f` is somewhat soft open if and only if it is somewhat soft semiopen. -/
theorem isSomewhatSoftOpenMap_iff_isSomewhatSoftSemiopenMap (f : SoftMap X E Y K) :
    IsSomewhatSoftOpenMap τ σ f ↔ IsSomewhatSoftSemiopenMap τ σ f := by
  simp only [isSomewhatSoftOpenMap_iff, isSomewhatSoftSemiopenMap_iff,
    isSomewhatSoftOpen_iff_isSomewhatSoftSemiopen]

end SoftContinuityAndOpenness

section EuclideanBoolSeparation

private lemma softInterior_of_constFormula1_apply {X E : Type*} [tX : TopologicalSpace X]
    (F : SoftSet X E) (e : E) :
    (_root_.SoftTopology.ofSoftTopologicalSpace
      (SoftTopologicalSpace.constFormula1 tX)).interior F e = interior (F e) := by
  let τ : _root_.SoftTopology X E :=
    _root_.SoftTopology.ofSoftTopologicalSpace (SoftTopologicalSpace.constFormula1 tX)
  apply Set.Subset.antisymm
  · rw [τ.interior_def, SoftSet.sSup_apply]
    refine Set.iUnion₂_subset fun U hU ↦ ?_
    exact interior_maximal (hU.2 e)
      ((SoftTopologicalSpace.isSoftOpen_constFormula1_iff.mp hU.1) e)
  · have hopen : τ.IsOpen (SoftSet.singleAt e (interior (F e))) := by
      change (SoftTopologicalSpace.constFormula1 (E := E) tX).IsSoftOpen
        (SoftSet.singleAt e (interior (F e)))
      rw [SoftTopologicalSpace.constFormula1_def]
      exact SoftTopologicalSpace.isSoftOpen_formula1_singleAt isOpen_interior
    have hsub : SoftSet.singleAt e (interior (F e)) ≤ F := by
      rw [SoftSet.le_iff]
      intro e'
      by_cases he : e' = e
      · subst he
        simpa using interior_subset
      · simp [he]
    have hle := τ.interior_maximal hsub hopen
    simpa using (SoftSet.le_iff.mp hle) e

private lemma softClosure_of_constFormula1_apply {X E : Type*} [tX : TopologicalSpace X]
    (F : SoftSet X E) (e : E) :
    (_root_.SoftTopology.ofSoftTopologicalSpace
      (SoftTopologicalSpace.constFormula1 tX)).closure F e = closure (F e) := by
  have h := congrArg (fun G : SoftSet X E ↦ (G e)ᶜ)
    ((_root_.SoftTopology.ofSoftTopologicalSpace
      (SoftTopologicalSpace.constFormula1 tX)).interior_compl F)
  simp only [SoftSet.compl_apply, compl_compl] at h
  rw [← h, softInterior_of_constFormula1_apply, SoftSet.compl_apply,
    closure_eq_compl_interior_compl]

/-- The parameterized Euclidean soft topology on `ℝ` over parameter set `Bool`. -/
def euclideanBoolSoftTopology : _root_.SoftTopology ℝ Bool :=
  _root_.SoftTopology.ofSoftTopologicalSpace (SoftTopologicalSpace.constFormula1 inferInstance)

/-- Definitional unfolding of `SoftTopology.euclideanBoolSoftTopology`. -/
lemma euclideanBoolSoftTopology_def :
    euclideanBoolSoftTopology =
      _root_.SoftTopology.ofSoftTopologicalSpace
        (SoftTopologicalSpace.constFormula1 inferInstance) := by rfl

/-- Non-constant soft set on `ℝ` over parameter space `Bool` assigning `[0, 1)` to `true` and `∅`
to `false`. -/
def softSliceIco : SoftSet ℝ Bool :=
  SoftSet.singleAt true (Set.Ico (0 : ℝ) 1)

/-- Definitional unfolding of `SoftTopology.softSliceIco`. -/
lemma softSliceIco_def : softSliceIco = SoftSet.singleAt true (Set.Ico (0 : ℝ) 1) := by rfl

/-- Non-constant soft set on `ℝ` over parameter space `Bool` assigning `(0, 1)` to `true` and
`{0}` to `false`. -/
def softTwoSlice : SoftSet ℝ Bool :=
  SoftSet.singleAt true (Set.Ioo (0 : ℝ) 1) ⊔ SoftSet.singleAt false {(0 : ℝ)}

/-- Definitional unfolding of `SoftTopology.softTwoSlice`. -/
lemma softTwoSlice_def :
    softTwoSlice =
      SoftSet.singleAt true (Set.Ioo (0 : ℝ) 1) ⊔ SoftSet.singleAt false {(0 : ℝ)} := by rfl

/-- In `euclideanBoolSoftTopology`, `softSliceIco` is soft semiopen without being soft open. -/
theorem softSliceIco_isSoftSemiopen_not_isSoftOpen :
    IsSoftSemiopen euclideanBoolSoftTopology softSliceIco ∧
      ¬ euclideanBoolSoftTopology.IsOpen softSliceIco := by
  rw [euclideanBoolSoftTopology_def]
  constructor
  · rw [isSoftSemiopen_iff, SoftSet.le_iff]
    intro b
    rw [softClosure_of_constFormula1_apply, softInterior_of_constFormula1_apply]
    cases b
    · simp [softSliceIco_def]
    · simpa [softSliceIco_def] using
        TopologicalSpace.isSemiOpen_iff.mp GeneralTopology.ico_zero_one_isSemiOpen_not_isOpen.1
  · intro hopen
    have hopen' :
        (SoftTopologicalSpace.constFormula1 (E := Bool) inferInstance).IsSoftOpen
          softSliceIco := hopen
    have htrue : IsOpen (softSliceIco true) :=
      (SoftTopologicalSpace.isSoftOpen_constFormula1_iff.mp hopen') true
    rw [softSliceIco_def, SoftSet.singleAt_self] at htrue
    exact GeneralTopology.ico_zero_one_isSemiOpen_not_isOpen.2 htrue

/-- In `euclideanBoolSoftTopology`, `softTwoSlice` is somewhat soft open without being soft
semiopen. -/
theorem softTwoSlice_isSomewhatSoftOpen_not_isSoftSemiopen :
    IsSomewhatSoftOpen euclideanBoolSoftTopology softTwoSlice ∧
      ¬ IsSoftSemiopen euclideanBoolSoftTopology softTwoSlice := by
  rw [euclideanBoolSoftTopology_def]
  constructor
  · rw [isSomewhatSoftOpen_iff]
    refine Or.inr fun hbot ↦ ?_
    have htrue := congrArg (fun G : SoftSet ℝ Bool ↦ (1 / 2 : ℝ) ∈ G true) hbot
    rw [softInterior_of_constFormula1_apply, SoftSet.bot_apply] at htrue
    have htwo : softTwoSlice true = Set.Ioo (0 : ℝ) 1 := by
      simp [softTwoSlice_def]
    have hmem : (1 / 2 : ℝ) ∈ interior (softTwoSlice true) := by
      rw [htwo, isOpen_Ioo.interior_eq]
      exact ⟨by norm_num, by norm_num⟩
    exact Eq.mp htrue hmem
  · rw [isSoftSemiopen_iff]
    intro hsemi
    have hfalse := (SoftSet.le_iff.mp hsemi) false
    rw [softClosure_of_constFormula1_apply, softInterior_of_constFormula1_apply] at hfalse
    have htwo : softTwoSlice false = {(0 : ℝ)} := by
      simp [softTwoSlice_def]
    rw [htwo] at hfalse
    have hint : interior ({(0 : ℝ)} : Set ℝ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx0 : x = 0 := interior_subset hx
      subst hx0
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
      obtain ⟨ε, hε, hball⟩ := hx
      have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      have h0 : ε / 2 = 0 := hball hmem
      linarith
    rw [hint, closure_empty] at hfalse
    exact hfalse rfl

end EuclideanBoolSeparation

end SoftTopology

end Papers.arxiv_2305_05376
