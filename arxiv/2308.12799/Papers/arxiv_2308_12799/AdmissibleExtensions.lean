module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko, "On $\pi$-compatible
   topologies and their special cases", arXiv:2308.12799, https://arxiv.org/abs/2308.12799v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.PiCompatible
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Regular

/-!
# Admissible Extensions of Topologies (`arXiv:2308.12799`, Section 4)

This module formalizes Section 4 of Vitalij A. Chatyrko's paper *"On $\pi$-compatible topologies
and their special cases"* (`arXiv:2308.12799v1`), establishing the basic characterization,
semi-openness theorem, separation-axiom preservation, and concrete counterexamples for admissible
extensions of topologies on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2308_12799.admissibleExtension_iff`,
  `Papers.arxiv_2308_12799.admissibleExtension_piCompatible`:
  Definition 4.1 and immediate $\pi$-compatibility (`main.tex:330`).
- `Papers.arxiv_2308_12799.admissibleExtension_semiOpen`,
  `Papers.arxiv_2308_12799.admissibleExtension_subset_closure_interior`:
  Theorem 4.2, showing every nonempty open set of an
  admissible extension is semi-open in the base topology.
- `Papers.arxiv_2308_12799.lowerLimitRealTopology`,
  `Papers.arxiv_2308_12799.upperLimitRealTopology`,
  `Papers.arxiv_2308_12799.piCompatible_lowerLimitReal_upperLimitReal`,
  `Papers.arxiv_2308_12799.interior_lowerLimitReal_Ioc`,
  `Papers.arxiv_2308_12799.closure_lowerLimitReal_Ioo`,
  `Papers.arxiv_2308_12799.not_semiOpen_lowerLimitReal_Ioc`:
  Remark 4.3 (`main.tex:340-345`), contrasting $\pi$-compatible lower- and upper-limit topologies
  on $\mathbb{R}$.
- `Papers.arxiv_2308_12799.admissibleExtension_t0Space`,
  `Papers.arxiv_2308_12799.admissibleExtension_t1Space`,
  `Papers.arxiv_2308_12799.admissibleExtension_t2Space`,
  `Papers.arxiv_2308_12799.admissibleExtension_isFunctionallyHausdorff`:
  Proposition 4.4, preservation of $T_0$, $T_1$, $T_2$, and functional
  Hausdorffness under admissible extensions.
- `Papers.arxiv_2308_12799.DoubleArrowCarrier`,
  `Papers.arxiv_2308_12799.doubleArrowToProdReal`,
  `Papers.arxiv_2308_12799.doubleArrowTau`,
  `Papers.arxiv_2308_12799.doubleArrowSigma`,
  `Papers.arxiv_2308_12799.doubleArrowNu`,
  `Papers.arxiv_2308_12799.isAdmissibleExtension_doubleArrowSigma_doubleArrowTau`,
  `Papers.arxiv_2308_12799.t1Space_doubleArrowSigma`,
  `Papers.arxiv_2308_12799.regularSpace_doubleArrowSigma`,
  `Papers.arxiv_2308_12799.lindelofSpace_subtype_doubleArrowSigma`,
  `Papers.arxiv_2308_12799.separableSpace_subtype_doubleArrowSigma`,
  `Papers.arxiv_2308_12799.not_t0Space_doubleArrowTau`,
  `Papers.arxiv_2308_12799.isAdmissibleExtension_doubleArrowNu_doubleArrowTau`,
  `Papers.arxiv_2308_12799.doubleArrowSigma_sup_doubleArrowNu`,
  `Papers.arxiv_2308_12799.doubleArrowHomeomorphSigmaNu`:
  Example 4.5 and Remark 4.7 (`main.tex:385-396`) on the double arrow
  space.
- `Papers.arxiv_2308_12799.smirnovSequence`,
  `Papers.arxiv_2308_12799.smirnovTopology`,
  `Papers.arxiv_2308_12799.isAdmissibleExtension_smirnovTopology`,
  `Papers.arxiv_2308_12799.not_regularSpace_smirnovTopology`:
  Example 4.6, showing an admissible extension of Euclidean $\mathbb{R}$ need
  not be regular.
- `Papers.arxiv_2308_12799.piCompatible_and_sup_le_of_admissibleExtension`,
  `Papers.arxiv_2308_12799.admissibleExtension_of_le`,
  `Papers.arxiv_2308_12799.admissibleExtension_mono_right`:
  Remark (`main.tex:382-383`) and Proposition 4.8.

## Formalization Notes

- Remark 4.7 (`main.tex`, Section 4, line 394) states that $\sigma \cap \nu = \tau$ for the
  double arrow topologies `doubleArrowSigma` and `doubleArrowNu`. Only the inclusion
  $\tau \subseteq \sigma \cap \nu$ (`doubleArrowSigma_sup_doubleArrowNu_le_doubleArrowTau`)
  holds; `not_doubleArrowTau_le_doubleArrowSigma_sup_doubleArrowNu` shows that
  `{(0, 1)}ᶜ` belongs to $\sigma \cap \nu$ (as both topologies are $T_1$) but not to $\tau$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2308_12799

section AdmissibleBasics

variable {X : Type*}

/-- **Definition 4.1**: A topology `σ` on `X` is an *admissible extension*
of a topology `τ` on `X` if every `τ`-open set is `σ`-open (`σ ≤ τ`) and `τ` is a $\pi$-base
(or $\pi$-network) for `σ`. -/
theorem admissibleExtension_iff {σ τ : TopologicalSpace X} :
    TopologicalSpace.IsAdmissibleExtension σ τ ↔
      (∀ U : Set X, IsOpen[τ] U → IsOpen[σ] U) ∧ TopologicalSpace.IsPiNetwork τ σ :=
  ⟨fun h ↦ ⟨fun U hU ↦ h.1 U hU, h.2⟩, fun ⟨hle, hp⟩ ↦ ⟨hle, hp⟩⟩

/-- **Section 4 Note (`main.tex:330`)**: If `σ` is an admissible extension of `τ`, then `τ` and
`σ` are $\pi$-compatible. -/
theorem admissibleExtension_piCompatible {σ τ : TopologicalSpace X}
    (h : TopologicalSpace.IsAdmissibleExtension σ τ) : TopologicalSpace.PiCompatible τ σ :=
  h.piCompatible

/-- **Theorem 4.2**: If `σ` is an admissible extension of
`τ` and `O` is a nonempty `σ`-open set, then `O` is semi-open in `(X, τ)`: there exists a
nonempty `τ`-open set `V` with `V ⊆ O ⊆ closure[τ] V`. -/
theorem admissibleExtension_semiOpen {σ τ : TopologicalSpace X}
    (h : TopologicalSpace.IsAdmissibleExtension σ τ) {O : Set X} (hO : IsOpen[σ] O)
    (hne : O.Nonempty) :
    ∃ V : Set X, IsOpen[τ] V ∧ V.Nonempty ∧ V ⊆ O ∧ O ⊆ @closure X τ V :=
  h.exists_isOpen_subset_closure hO hne

/-- Quantitative form of Theorem 4.2: for every nonempty `σ`-open set `O`, the `τ`-interior
`interior[τ] O` is nonempty and `O ⊆ closure[τ] (interior[τ] O)`. -/
theorem admissibleExtension_subset_closure_interior {σ τ : TopologicalSpace X}
    (h : TopologicalSpace.IsAdmissibleExtension σ τ) {O : Set X} (hO : IsOpen[σ] O)
    (hne : O.Nonempty) :
    (@interior X τ O).Nonempty ∧ O ⊆ @closure X τ (@interior X τ O) := by
  obtain ⟨V, hV, hVne, hVO, hOcl⟩ := h.exists_isOpen_subset_closure hO hne
  have hsub : V ⊆ @interior X τ O := @interior_maximal X τ O V hVO hV
  exact ⟨hVne.mono hsub, hOcl.trans (@closure_mono X τ V _ hsub)⟩

end AdmissibleBasics

section SorgenfreyRemark

/-- The Sorgenfrey (lower-limit) topology $\tau_S$ on `ℝ`, generated by half-open intervals
`[a, b)` for `a, b : ℝ`. -/
@[expose, instance_reducible]
def lowerLimitRealTopology : TopologicalSpace ℝ :=
  TopologicalSpace.generateFrom {U : Set ℝ | ∃ a b : ℝ, U = Set.Ico a b}

/-- Definitional equation for `lowerLimitRealTopology`. -/
theorem lowerLimitRealTopology_def :
    lowerLimitRealTopology =
      TopologicalSpace.generateFrom {U : Set ℝ | ∃ a b : ℝ, U = Set.Ico a b} :=
  rfl

/-- The upper-limit topology $\tau_{-S}$ on `ℝ`, generated by half-open intervals `(a, b]` for
`a, b : ℝ`. -/
@[expose, instance_reducible]
def upperLimitRealTopology : TopologicalSpace ℝ :=
  TopologicalSpace.generateFrom {U : Set ℝ | ∃ a b : ℝ, U = Set.Ioc a b}

/-- Definitional equation for `upperLimitRealTopology`. -/
theorem upperLimitRealTopology_def :
    upperLimitRealTopology =
      TopologicalSpace.generateFrom {U : Set ℝ | ∃ a b : ℝ, U = Set.Ioc a b} :=
  rfl

/-- Every half-open interval `[a, b)` is open in `lowerLimitRealTopology`. -/
theorem isOpen_lowerLimitReal_Ico (a b : ℝ) : IsOpen[lowerLimitRealTopology] (Set.Ico a b) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨a, b, rfl⟩

/-- Every half-open interval `(a, b]` is open in `upperLimitRealTopology`. -/
theorem isOpen_upperLimitReal_Ioc (a b : ℝ) : IsOpen[upperLimitRealTopology] (Set.Ioc a b) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨a, b, rfl⟩

/-- The family `{Set.Ico a b | a < b}` is a topological basis for `lowerLimitRealTopology`. -/
theorem isTopologicalBasis_lowerLimitReal :
    @TopologicalSpace.IsTopologicalBasis ℝ lowerLimitRealTopology
      {U : Set ℝ | ∃ a b : ℝ, a < b ∧ U = Set.Ico a b} := by
  let _ := lowerLimitRealTopology
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact isOpen_lowerLimitReal_Ico a b
  · intro x U hx hU
    induction hU with
    | basic V hV =>
      rcases hV with ⟨a, b, rfl⟩
      exact ⟨Set.Ico a b, ⟨a, b, lt_of_le_of_lt hx.1 hx.2, rfl⟩, hx, Subset.rfl⟩
    | univ =>
      refine ⟨Set.Ico x (x + 1), ⟨x, x + 1, by linarith, rfl⟩, ?_, subset_univ _⟩
      exact ⟨le_rfl, by linarith⟩
    | inter V₁ V₂ _ _ ih₁ ih₂ =>
      obtain ⟨W₁, ⟨a₁, b₁, _, rfl⟩, hx₁, hW₁⟩ := ih₁ hx.1
      obtain ⟨W₂, ⟨a₂, b₂, _, rfl⟩, hx₂, hW₂⟩ := ih₂ hx.2
      have hlt : max a₁ a₂ < min b₁ b₂ :=
        lt_of_le_of_lt (max_le hx₁.1 hx₂.1) (lt_min hx₁.2 hx₂.2)
      refine ⟨Set.Ico (max a₁ a₂) (min b₁ b₂), ⟨max a₁ a₂, min b₁ b₂, hlt, rfl⟩,
        ⟨max_le hx₁.1 hx₂.1, lt_min hx₁.2 hx₂.2⟩, ?_⟩
      rw [← Set.Ico_inter_Ico]
      exact inter_subset_inter hW₁ hW₂
    | sUnion S _ ih =>
      obtain ⟨V, hVS, hxV⟩ := hx
      obtain ⟨W, hW, hxW, hWV⟩ := ih V hVS hxV
      exact ⟨W, hW, hxW, hWV.trans (subset_sUnion_of_mem hVS)⟩

/-- The family `{Set.Ioc a b | a < b}` is a topological basis for `upperLimitRealTopology`. -/
theorem isTopologicalBasis_upperLimitReal :
    @TopologicalSpace.IsTopologicalBasis ℝ upperLimitRealTopology
      {U : Set ℝ | ∃ a b : ℝ, a < b ∧ U = Set.Ioc a b} := by
  let _ := upperLimitRealTopology
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact isOpen_upperLimitReal_Ioc a b
  · intro x U hx hU
    induction hU with
    | basic V hV =>
      rcases hV with ⟨a, b, rfl⟩
      exact ⟨Set.Ioc a b, ⟨a, b, lt_of_lt_of_le hx.1 hx.2, rfl⟩, hx, Subset.rfl⟩
    | univ =>
      refine ⟨Set.Ioc (x - 1) x, ⟨x - 1, x, by linarith, rfl⟩, ?_, subset_univ _⟩
      exact ⟨by linarith, le_rfl⟩
    | inter V₁ V₂ _ _ ih₁ ih₂ =>
      obtain ⟨W₁, ⟨a₁, b₁, _, rfl⟩, hx₁, hW₁⟩ := ih₁ hx.1
      obtain ⟨W₂, ⟨a₂, b₂, _, rfl⟩, hx₂, hW₂⟩ := ih₂ hx.2
      have hlt : max a₁ a₂ < min b₁ b₂ :=
        lt_of_lt_of_le (max_lt hx₁.1 hx₂.1) (le_min hx₁.2 hx₂.2)
      refine ⟨Set.Ioc (max a₁ a₂) (min b₁ b₂), ⟨max a₁ a₂, min b₁ b₂, hlt, rfl⟩,
        ⟨max_lt hx₁.1 hx₂.1, le_min hx₁.2 hx₂.2⟩, ?_⟩
      rw [← Set.Ioc_inter_Ioc]
      exact inter_subset_inter hW₁ hW₂
    | sUnion S _ ih =>
      obtain ⟨V, hVS, hxV⟩ := hx
      obtain ⟨W, hW, hxW, hWV⟩ := ih V hVS hxV
      exact ⟨W, hW, hxW, hWV.trans (subset_sUnion_of_mem hVS)⟩

/-- Open characterization for `lowerLimitRealTopology`: `U` is open iff every `x ∈ U` admits
`b > x` with `[x, b) ⊆ U`. -/
theorem isOpen_lowerLimitReal_iff {U : Set ℝ} :
    IsOpen[lowerLimitRealTopology] U ↔ ∀ x ∈ U, ∃ b > x, Set.Ico x b ⊆ U := by
  constructor
  · intro hU x hx
    obtain ⟨_, ⟨a, b, _, rfl⟩, hxab, habU⟩ :=
      (isTopologicalBasis_lowerLimitReal.isOpen_iff (t := lowerLimitRealTopology)).mp hU x hx
    exact ⟨b, hxab.2, (Set.Ico_subset_Ico_left hxab.1).trans habU⟩
  · intro h
    rw [@isOpen_iff_forall_mem_open ℝ lowerLimitRealTopology]
    intro x hx
    obtain ⟨b, hxb, hsub⟩ := h x hx
    exact ⟨Set.Ico x b, hsub, isOpen_lowerLimitReal_Ico x b, Set.left_mem_Ico.mpr hxb⟩

/-- Open characterization for `upperLimitRealTopology`: `U` is open iff every `x ∈ U` admits
`a < x` with `(a, x] ⊆ U`. -/
theorem isOpen_upperLimitReal_iff {U : Set ℝ} :
    IsOpen[upperLimitRealTopology] U ↔ ∀ x ∈ U, ∃ a < x, Set.Ioc a x ⊆ U := by
  constructor
  · intro hU x hx
    obtain ⟨_, ⟨a, b, _, rfl⟩, hxab, habU⟩ :=
      (isTopologicalBasis_upperLimitReal.isOpen_iff (t := upperLimitRealTopology)).mp hU x hx
    exact ⟨a, hxab.1, (Set.Ioc_subset_Ioc_right hxab.2).trans habU⟩
  · intro h
    rw [@isOpen_iff_forall_mem_open ℝ upperLimitRealTopology]
    intro x hx
    obtain ⟨a, hax, hsub⟩ := h x hx
    exact ⟨Set.Ioc a x, hsub, isOpen_upperLimitReal_Ioc a x, Set.right_mem_Ioc.mpr hax⟩

/-- The lower-limit topology $\tau_S$ is an admissible extension of Euclidean `ℝ`. -/
theorem isAdmissibleExtension_lowerLimitReal :
    TopologicalSpace.IsAdmissibleExtension lowerLimitRealTopology inferInstance := by
  refine ⟨?_, ?_⟩
  · intro U hU
    rw [isOpen_lowerLimitReal_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff (α := ℝ)).mp hU x hx
    refine ⟨x + ε, by linarith, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    linarith [hy.2]
  · intro O hO hne
    obtain ⟨x, hxO⟩ := hne
    obtain ⟨b, hxb, hsub⟩ := isOpen_lowerLimitReal_iff.mp hO x hxO
    exact ⟨Set.Ioo x b, isOpen_Ioo, Set.nonempty_Ioo.mpr hxb, Set.Ioo_subset_Ico_self.trans hsub⟩

/-- The upper-limit topology $\tau_{-S}$ is an admissible extension of Euclidean `ℝ`. -/
theorem isAdmissibleExtension_upperLimitReal :
    TopologicalSpace.IsAdmissibleExtension upperLimitRealTopology inferInstance := by
  refine ⟨?_, ?_⟩
  · intro U hU
    rw [isOpen_upperLimitReal_iff]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff (α := ℝ)).mp hU x hx
    refine ⟨x - ε, by linarith, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
    linarith [hy.1]
  · intro O hO hne
    obtain ⟨x, hxO⟩ := hne
    obtain ⟨a, hax, hsub⟩ := isOpen_upperLimitReal_iff.mp hO x hxO
    exact ⟨Set.Ioo a x, isOpen_Ioo, Set.nonempty_Ioo.mpr hax, Set.Ioo_subset_Ioc_self.trans hsub⟩

/-- **Remark 4.3 (`main.tex:342-343`)**: The lower-limit topology $\tau_S$ and upper-limit
topology $\tau_{-S}$ on `ℝ` are $\pi$-compatible. -/
theorem piCompatible_lowerLimitReal_upperLimitReal :
    TopologicalSpace.PiCompatible lowerLimitRealTopology upperLimitRealTopology :=
  TopologicalSpace.PiCompatible.trans (τ₂ := inferInstance)
    isAdmissibleExtension_lowerLimitReal.piCompatible.symm
    isAdmissibleExtension_upperLimitReal.piCompatible

/-- In `lowerLimitRealTopology`, every half-open interval `[a, b)` is closed. -/
theorem isClosed_lowerLimitReal_Ico (a b : ℝ) :
    IsClosed[lowerLimitRealTopology] (Set.Ico a b) := by
  rw [← @isOpen_compl_iff ℝ (Set.Ico a b) lowerLimitRealTopology, isOpen_lowerLimitReal_iff]
  intro x hx
  simp only [mem_compl_iff, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
  rcases hx with hxa | hbx
  · exact ⟨a, hxa, fun y hy hya ↦ not_lt.mpr hya.1 hy.2⟩
  · exact ⟨x + 1, by linarith, fun y hy hyab ↦ not_le.mpr hyab.2 (le_trans hbx hy.1)⟩

/-- **Remark 4.3 (`main.tex:344`)**: For `a < b`, the $\tau_S$-interior of `(a, b]` is `(a, b)`. -/
theorem interior_lowerLimitReal_Ioc {a b : ℝ} (hab : a < b) :
    @interior ℝ lowerLimitRealTopology (Set.Ioc a b) = Set.Ioo a b := by
  apply Subset.antisymm
  · intro x hx
    have hx_mem : x ∈ Set.Ioc a b := (@interior_subset ℝ lowerLimitRealTopology _) hx
    refine ⟨hx_mem.1, ?_⟩
    by_contra hxb
    have hxeq : x = b := le_antisymm hx_mem.2 (not_lt.mp hxb)
    subst hxeq
    obtain ⟨c, hxc, hsub⟩ :=
      isOpen_lowerLimitReal_iff.mp (@isOpen_interior ℝ lowerLimitRealTopology _) x hx
    have hmid : (x + c) / 2 ∈ Set.Ico x c := ⟨by linarith, by linarith⟩
    have hle : (x + c) / 2 ≤ x :=
      ((@interior_subset ℝ lowerLimitRealTopology _) (hsub hmid)).2
    linarith
  · exact @interior_maximal ℝ lowerLimitRealTopology (Set.Ioc a b) (Set.Ioo a b)
      Set.Ioo_subset_Ioc_self (isAdmissibleExtension_lowerLimitReal.le _ isOpen_Ioo)

/-- **Remark 4.3 (`main.tex:344`)**: For `a, b : ℝ`, the $\tau_S$-closure of `(a, b)` is
`[a, b)`. -/
theorem closure_lowerLimitReal_Ioo (a b : ℝ) :
    @closure ℝ lowerLimitRealTopology (Set.Ioo a b) = Set.Ico a b := by
  apply Subset.antisymm
  · exact @closure_minimal ℝ lowerLimitRealTopology (Set.Ioo a b) (Set.Ico a b)
      Set.Ioo_subset_Ico_self (isClosed_lowerLimitReal_Ico a b)
  · intro x hx
    rw [@mem_closure_iff ℝ lowerLimitRealTopology]
    intro U hU hxU
    obtain ⟨c, hxc, hsub⟩ := isOpen_lowerLimitReal_iff.mp hU x hxU
    let z : ℝ := (x + min b c) / 2
    have hlt : x < min b c := lt_min hx.2 hxc
    have hz_mem : z ∈ Set.Ico x c := by
      dsimp only [z]
      exact ⟨by linarith, by linarith [min_le_right b c]⟩
    refine ⟨z, hsub hz_mem, ?_⟩
    dsimp only [z]
    exact ⟨lt_of_le_of_lt hx.1 (by linarith), lt_of_lt_of_le (by linarith) (min_le_left b c)⟩

/-- **Remark 4.3 (`main.tex:343-344`)**: For `a < b`, `(a, b]` is open in $\tau_{-S}$ yet fails to
be semi-open in $\tau_S$, showing Theorem 4.2 does not extend to arbitrary $\pi$-compatible
topologies. -/
theorem not_semiOpen_lowerLimitReal_Ioc {a b : ℝ} (hab : a < b) :
    IsOpen[upperLimitRealTopology] (Set.Ioc a b) ∧
      ¬∃ V : Set ℝ, IsOpen[lowerLimitRealTopology] V ∧
        V ⊆ Set.Ioc a b ∧ Set.Ioc a b ⊆ @closure ℝ lowerLimitRealTopology V := by
  refine ⟨isOpen_upperLimitReal_Ioc a b, ?_⟩
  rintro ⟨V, hV, hVsub, hcl⟩
  have hV_int : V ⊆ @interior ℝ lowerLimitRealTopology (Set.Ioc a b) :=
    @interior_maximal ℝ lowerLimitRealTopology (Set.Ioc a b) V hVsub hV
  rw [interior_lowerLimitReal_Ioc hab] at hV_int
  have hb_cl : b ∈ @closure ℝ lowerLimitRealTopology (Set.Ioo a b) :=
    (@closure_mono ℝ lowerLimitRealTopology V (Set.Ioo a b) hV_int)
      (hcl (Set.right_mem_Ioc.mpr hab))
  rw [closure_lowerLimitReal_Ioo a b] at hb_cl
  exact lt_irrefl b hb_cl.2

end SorgenfreyRemark

section SeparationPreservation

variable {X : Type*}

/-- **Proposition 4.4 (`\label{axioms}`, $T_0$)**: Every admissible extension of a $T_0$ space is
$T_0$. -/
theorem admissibleExtension_t0Space {σ τ : TopologicalSpace X}
    (h : TopologicalSpace.IsAdmissibleExtension σ τ) (hT0 : @T0Space X τ) : @T0Space X σ :=
  h.t0Space hT0

/-- **Proposition 4.4 (`\label{axioms}`, $T_1$)**: Every admissible extension of a $T_1$ space is
$T_1$. -/
theorem admissibleExtension_t1Space {σ τ : TopologicalSpace X}
    (h : TopologicalSpace.IsAdmissibleExtension σ τ) (hT1 : @T1Space X τ) : @T1Space X σ :=
  h.t1Space hT1

/-- **Proposition 4.4 (`\label{axioms}`, $T_2$)**: Every admissible extension of a Hausdorff space
is Hausdorff. -/
theorem admissibleExtension_t2Space {σ τ : TopologicalSpace X}
    (h : TopologicalSpace.IsAdmissibleExtension σ τ) (hT2 : @T2Space X τ) : @T2Space X σ :=
  h.t2Space hT2

/-- **Proposition 4.4 (`\label{axioms}`, functionally Hausdorff)**: Every admissible extension of
a functionally Hausdorff space is functionally Hausdorff. -/
theorem admissibleExtension_isFunctionallyHausdorff {σ τ : TopologicalSpace X}
    (h : TopologicalSpace.IsAdmissibleExtension σ τ)
    (hFH : @TopologicalSpace.IsFunctionallyHausdorff X τ) :
    @TopologicalSpace.IsFunctionallyHausdorff X σ :=
  h.isFunctionallyHausdorff hFH

end SeparationPreservation

section DoubleArrow

/-- Carrier `ℝ × Fin 2` for the double arrow space in Example 4.5,
modeling $X = (\mathbb{R} \times \{0\}) \cup (\mathbb{R} \times \{1\}) \subset \mathbb{R}^2$. -/
abbrev DoubleArrowCarrier := ℝ × Fin 2

/-- Canonical embedding of `DoubleArrowCarrier` into `ℝ × ℝ`, mapping `(x, 0) ↦ (x, 0)` and
`(x, 1) ↦ (x, 1)`. -/
@[expose]
def doubleArrowToProdReal (p : DoubleArrowCarrier) : ℝ × ℝ :=
  (p.1, (p.2 : ℝ))

@[simp]
theorem doubleArrowToProdReal_apply (p : DoubleArrowCarrier) :
    doubleArrowToProdReal p = (p.1, (p.2 : ℝ)) :=
  rfl

/-- `doubleArrowToProdReal` is injective. -/
theorem injective_doubleArrowToProdReal : Function.Injective doubleArrowToProdReal := by
  rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ h
  simp only [doubleArrowToProdReal_apply, Prod.mk.injEq, Nat.cast_inj, Fin.val_inj] at h
  exact Prod.ext h.1 h.2

/-- The image of `doubleArrowToProdReal` is
$(\mathbb{R} \times \{0\}) \cup (\mathbb{R} \times \{1\})$. -/
theorem range_doubleArrowToProdReal :
    Set.range doubleArrowToProdReal =
      (Set.univ ×ˢ ({(0 : ℝ)} : Set ℝ)) ∪ (Set.univ ×ˢ ({(1 : ℝ)} : Set ℝ)) := by
  ext ⟨x, y⟩
  simp only [mem_range, doubleArrowToProdReal_apply, Prod.mk.injEq, mem_union, mem_prod, mem_univ,
    true_and, mem_singleton_iff]
  constructor
  · rintro ⟨⟨x', i⟩, rfl, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨(x, 0), rfl, by simp⟩
    · exact ⟨(x, 1), rfl, by simp⟩

/-- Basic neighborhood $B_\sigma((x, 1), y) = ([x, y) \times \{1\}) \cup ((x, y) \times \{0\})$ for
$y > x$. -/
def doubleArrowSigmaUpper (x y : ℝ) : Set DoubleArrowCarrier :=
  {q | (q.2 = 1 ∧ x ≤ q.1 ∧ q.1 < y) ∨ (q.2 = 0 ∧ x < q.1 ∧ q.1 < y)}

/-- Basic neighborhood $B_\sigma((x, 0), y) = ((y, x) \times \{1\}) \cup ((y, x] \times \{0\})$ for
$y < x$. -/
def doubleArrowSigmaLower (x y : ℝ) : Set DoubleArrowCarrier :=
  {q | (q.2 = 1 ∧ y < q.1 ∧ q.1 < x) ∨ (q.2 = 0 ∧ y < q.1 ∧ q.1 ≤ x)}

/-- Clopen order interval $[(x, 1), (y, 0)]_{\mathrm{lex}} = ([x, y) \times \{1\}) \cup
((x, y] \times \{0\})$ in `DoubleArrowCarrier`. -/
def doubleArrowClopenInterval (x y : ℝ) : Set DoubleArrowCarrier :=
  {q | (q.2 = 1 ∧ x ≤ q.1 ∧ q.1 < y) ∨ (q.2 = 0 ∧ x < q.1 ∧ q.1 ≤ y)}

@[simp]
theorem mem_doubleArrowSigmaUpper_iff {x y : ℝ} {q : DoubleArrowCarrier} :
    q ∈ doubleArrowSigmaUpper x y ↔
      (q.2 = 1 ∧ x ≤ q.1 ∧ q.1 < y) ∨ (q.2 = 0 ∧ x < q.1 ∧ q.1 < y) :=
  Iff.rfl

@[simp]
theorem mem_doubleArrowSigmaLower_iff {x y : ℝ} {q : DoubleArrowCarrier} :
    q ∈ doubleArrowSigmaLower x y ↔
      (q.2 = 1 ∧ y < q.1 ∧ q.1 < x) ∨ (q.2 = 0 ∧ y < q.1 ∧ q.1 ≤ x) :=
  Iff.rfl

@[simp]
theorem mem_doubleArrowClopenInterval_iff {x y : ℝ} {q : DoubleArrowCarrier} :
    q ∈ doubleArrowClopenInterval x y ↔
      (q.2 = 1 ∧ x ≤ q.1 ∧ q.1 < y) ∨ (q.2 = 0 ∧ x < q.1 ∧ q.1 ≤ y) :=
  Iff.rfl

/-- The coarse topology $\tau$ on `DoubleArrowCarrier` from Example 4.5, induced by the first
coordinate projection `Prod.fst : DoubleArrowCarrier → ℝ` (with basic neighborhoods
$(y, z) \times \{0\} \cup (y, z) \times \{1\}$ for $y < x < z$). -/
@[expose, instance_reducible]
def doubleArrowTau : TopologicalSpace DoubleArrowCarrier :=
  TopologicalSpace.induced Prod.fst inferInstance

theorem doubleArrowTau_def :
    doubleArrowTau = TopologicalSpace.induced Prod.fst inferInstance :=
  rfl

/-- Openness characterization in `doubleArrowTau`. -/
theorem isOpen_doubleArrowTau_iff {U : Set DoubleArrowCarrier} :
    IsOpen[doubleArrowTau] U ↔ ∀ p ∈ U, ∃ y z : ℝ, y < p.1 ∧ p.1 < z ∧
      {q : DoubleArrowCarrier | y < q.1 ∧ q.1 < z} ⊆ U := by
  rw [doubleArrowTau, @isOpen_induced_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩ p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV p.1 hp
    refine ⟨p.1 - ε, p.1 + ε, by linarith, by linarith, fun q hq ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · intro h
    choose y z hy hz hsub using h
    let V : Set ℝ := ⋃ p : U, Set.Ioo (y p.1 p.2) (z p.1 p.2)
    refine ⟨V, isOpen_iUnion fun _ ↦ isOpen_Ioo, ?_⟩
    ext q
    simp only [V, mem_preimage, mem_iUnion, Set.mem_Ioo, Subtype.exists]
    refine ⟨?_, fun hq ↦ ⟨q, hq, hy q hq, hz q hq⟩⟩
    rintro ⟨p, hp, hyq, hzq⟩
    exact hsub p hp ⟨hyq, hzq⟩

/-- The double arrow topology $\sigma$ on `DoubleArrowCarrier` from Example 4.5, generated by the
pointwise neighborhood bases $\mathcal{B}_\sigma(p)$. -/
@[instance_reducible]
def doubleArrowSigma : TopologicalSpace DoubleArrowCarrier where
  IsOpen U := ∀ p ∈ U,
    (p.2 = 1 → ∃ y > p.1, doubleArrowSigmaUpper p.1 y ⊆ U) ∧
    (p.2 = 0 → ∃ y < p.1, doubleArrowSigmaLower p.1 y ⊆ U)
  isOpen_univ := fun p _ ↦
    ⟨fun _ ↦ ⟨p.1 + 1, by linarith, subset_univ _⟩,
     fun _ ↦ ⟨p.1 - 1, by linarith, subset_univ _⟩⟩
  isOpen_inter U₁ U₂ h₁ h₂ := fun p ⟨hp₁, hp₂⟩ ↦
    ⟨fun hp2 ↦ by
      obtain ⟨y₁, hy₁, hsub₁⟩ := (h₁ p hp₁).1 hp2
      obtain ⟨y₂, hy₂, hsub₂⟩ := (h₂ p hp₂).1 hp2
      refine ⟨min y₁ y₂, lt_min hy₁ hy₂, fun q hq ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
      · rcases hq with ⟨h2, hx, hlt⟩ | ⟨h2, hx, hlt⟩
        · exact Or.inl ⟨h2, hx, lt_of_lt_of_le hlt (min_le_left _ _)⟩
        · exact Or.inr ⟨h2, hx, lt_of_lt_of_le hlt (min_le_left _ _)⟩
      · rcases hq with ⟨h2, hx, hlt⟩ | ⟨h2, hx, hlt⟩
        · exact Or.inl ⟨h2, hx, lt_of_lt_of_le hlt (min_le_right _ _)⟩
        · exact Or.inr ⟨h2, hx, lt_of_lt_of_le hlt (min_le_right _ _)⟩,
     fun hp2 ↦ by
      obtain ⟨y₁, hy₁, hsub₁⟩ := (h₁ p hp₁).2 hp2
      obtain ⟨y₂, hy₂, hsub₂⟩ := (h₂ p hp₂).2 hp2
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, fun q hq ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
      · rcases hq with ⟨h2, hlt, hx⟩ | ⟨h2, hlt, hx⟩
        · exact Or.inl ⟨h2, lt_of_le_of_lt (le_max_left _ _) hlt, hx⟩
        · exact Or.inr ⟨h2, lt_of_le_of_lt (le_max_left _ _) hlt, hx⟩
      · rcases hq with ⟨h2, hlt, hx⟩ | ⟨h2, hlt, hx⟩
        · exact Or.inl ⟨h2, lt_of_le_of_lt (le_max_right _ _) hlt, hx⟩
        · exact Or.inr ⟨h2, lt_of_le_of_lt (le_max_right _ _) hlt, hx⟩⟩
  isOpen_sUnion S hS := fun p ⟨U, hUS, hpU⟩ ↦
    ⟨fun hp2 ↦ by
      obtain ⟨y, hy, hsub⟩ := (hS U hUS p hpU).1 hp2
      exact ⟨y, hy, hsub.trans (subset_sUnion_of_mem hUS)⟩,
     fun hp2 ↦ by
      obtain ⟨y, hy, hsub⟩ := (hS U hUS p hpU).2 hp2
      exact ⟨y, hy, hsub.trans (subset_sUnion_of_mem hUS)⟩⟩

@[simp]
theorem isOpen_doubleArrowSigma_iff {U : Set DoubleArrowCarrier} :
    IsOpen[doubleArrowSigma] U ↔ ∀ p ∈ U,
      (p.2 = 1 → ∃ y > p.1, doubleArrowSigmaUpper p.1 y ⊆ U) ∧
      (p.2 = 0 → ∃ y < p.1, doubleArrowSigmaLower p.1 y ⊆ U) :=
  Iff.rfl

/-- Every upper basic neighborhood `doubleArrowSigmaUpper x y` is open in `doubleArrowSigma`. -/
theorem isOpen_doubleArrowSigmaUpper (x y : ℝ) :
    IsOpen[doubleArrowSigma] (doubleArrowSigmaUpper x y) := by
  rw [isOpen_doubleArrowSigma_iff]
  intro q hq
  rcases hq with ⟨hq2, hxq, hqy⟩ | ⟨hq2, hxq, hqy⟩
  · refine ⟨fun _ ↦ ⟨y, hqy, fun r hr ↦ ?_⟩, fun h0 ↦ by simp [hq2] at h0⟩
    rcases hr with ⟨hr2, hqr, hry⟩ | ⟨hr2, hqr, hry⟩
    · exact Or.inl ⟨hr2, le_trans hxq hqr, hry⟩
    · exact Or.inr ⟨hr2, lt_of_le_of_lt hxq hqr, hry⟩
  · refine ⟨fun h1 ↦ by simp [hq2] at h1, fun _ ↦ ⟨x, hxq, fun r hr ↦ ?_⟩⟩
    rcases hr with ⟨hr2, hxr, hrq⟩ | ⟨hr2, hxr, hrq⟩
    · exact Or.inl ⟨hr2, le_of_lt hxr, lt_trans hrq hqy⟩
    · exact Or.inr ⟨hr2, hxr, lt_of_le_of_lt hrq hqy⟩

/-- Every lower basic neighborhood `doubleArrowSigmaLower x y` is open in `doubleArrowSigma`. -/
theorem isOpen_doubleArrowSigmaLower (x y : ℝ) :
    IsOpen[doubleArrowSigma] (doubleArrowSigmaLower x y) := by
  rw [isOpen_doubleArrowSigma_iff]
  intro q hq
  rcases hq with ⟨hq2, hyq, hqx⟩ | ⟨hq2, hyq, hqx⟩
  · refine ⟨fun _ ↦ ⟨x, hqx, fun r hr ↦ ?_⟩, fun h0 ↦ by simp [hq2] at h0⟩
    rcases hr with ⟨hr2, hqr, hrx⟩ | ⟨hr2, hqr, hrx⟩
    · exact Or.inl ⟨hr2, lt_of_lt_of_le hyq hqr, hrx⟩
    · exact Or.inr ⟨hr2, lt_trans hyq hqr, le_of_lt hrx⟩
  · refine ⟨fun h1 ↦ by simp [hq2] at h1, fun _ ↦ ⟨y, hyq, fun r hr ↦ ?_⟩⟩
    rcases hr with ⟨hr2, hyr, hrq⟩ | ⟨hr2, hyr, hrq⟩
    · exact Or.inl ⟨hr2, hyr, lt_of_lt_of_le hrq hqx⟩
    · exact Or.inr ⟨hr2, hyr, le_trans hrq hqx⟩

/-- Every lexicographic interval `doubleArrowClopenInterval x y` is open in `doubleArrowSigma`. -/
theorem isOpen_doubleArrowClopenInterval (x y : ℝ) :
    IsOpen[doubleArrowSigma] (doubleArrowClopenInterval x y) := by
  rw [isOpen_doubleArrowSigma_iff]
  intro q hq
  rcases hq with ⟨hq2, hxq, hqy⟩ | ⟨hq2, hxq, hqy⟩
  · refine ⟨fun _ ↦ ⟨y, hqy, fun r hr ↦ ?_⟩, fun h0 ↦ by simp [hq2] at h0⟩
    rcases hr with ⟨hr2, hqr, hry⟩ | ⟨hr2, hqr, hry⟩
    · exact Or.inl ⟨hr2, le_trans hxq hqr, hry⟩
    · exact Or.inr ⟨hr2, lt_of_le_of_lt hxq hqr, le_of_lt hry⟩
  · refine ⟨fun h1 ↦ by simp [hq2] at h1, fun _ ↦ ⟨x, hxq, fun r hr ↦ ?_⟩⟩
    rcases hr with ⟨hr2, hxr, hrq⟩ | ⟨hr2, hxr, hrq⟩
    · exact Or.inl ⟨hr2, le_of_lt hxr, lt_of_lt_of_le hrq hqy⟩
    · exact Or.inr ⟨hr2, hxr, le_trans hrq hqy⟩

/-- Every lexicographic interval `doubleArrowClopenInterval x y` is closed in
`doubleArrowSigma`. -/
theorem isClosed_doubleArrowClopenInterval (x y : ℝ) :
    IsClosed[doubleArrowSigma] (doubleArrowClopenInterval x y) := by
  rw [← @isOpen_compl_iff DoubleArrowCarrier (doubleArrowClopenInterval x y) doubleArrowSigma,
    isOpen_doubleArrowSigma_iff]
  rintro ⟨qx, qi⟩ hq
  simp only [mem_compl_iff, mem_doubleArrowClopenInterval_iff, not_or, not_and_or, not_le,
    not_lt] at hq
  fin_cases qi
  · refine ⟨fun h1 ↦ by simp at h1, fun _ ↦ ?_⟩
    have hcases : qx ≤ x ∨ y < qx := by
      rcases hq.2 with hne | hle | hlt
      · exact absurd rfl hne
      · exact Or.inl hle
      · exact Or.inr hlt
    rcases hcases with hqx | hyq
    · refine ⟨qx - 1, by dsimp only; linarith, fun r hr hru ↦ ?_⟩
      dsimp only at *
      rcases hr with ⟨hr2, _, hrq⟩ | ⟨hr2, _, hrq⟩ <;>
        rcases hru with ⟨hu2, hxr, _⟩ | ⟨hu2, hxr, _⟩
      · linarith
      · simp [hr2] at hu2
      · simp [hr2] at hu2
      · linarith
    · refine ⟨y, hyq, fun r hr hru ↦ ?_⟩
      dsimp only at *
      rcases hr with ⟨hr2, hyr, _⟩ | ⟨hr2, hyr, _⟩ <;>
        rcases hru with ⟨hu2, _, hry⟩ | ⟨hu2, _, hry⟩
      · linarith
      · simp [hr2] at hu2
      · simp [hr2] at hu2
      · linarith
  · refine ⟨fun _ ↦ ?_, fun h0 ↦ by simp at h0⟩
    have hcases : qx < x ∨ y ≤ qx := by
      rcases hq.1 with hne | hlt | hle
      · exact absurd rfl hne
      · exact Or.inl hlt
      · exact Or.inr hle
    rcases hcases with hqx | hyq
    · refine ⟨x, hqx, fun r hr hru ↦ ?_⟩
      dsimp only at *
      rcases hr with ⟨hr2, _, hrx⟩ | ⟨hr2, _, hrx⟩ <;>
        rcases hru with ⟨hu2, hxr, _⟩ | ⟨hu2, hxr, _⟩
      · linarith
      · simp [hr2] at hu2
      · simp [hr2] at hu2
      · linarith
    · refine ⟨qx + 1, by dsimp only; linarith, fun r hr hru ↦ ?_⟩
      dsimp only at *
      rcases hr with ⟨hr2, hqr, _⟩ | ⟨hr2, hqr, _⟩ <;>
        rcases hru with ⟨hu2, _, hry⟩ | ⟨hu2, _, hry⟩
      · linarith
      · simp [hr2] at hu2
      · simp [hr2] at hu2
      · linarith

/-- **Example 4.5**: `doubleArrowSigma` is an admissible extension of
`doubleArrowTau`. -/
theorem isAdmissibleExtension_doubleArrowSigma_doubleArrowTau :
    TopologicalSpace.IsAdmissibleExtension doubleArrowSigma doubleArrowTau := by
  refine ⟨?_, ?_⟩
  · intro U hU
    rw [isOpen_doubleArrowSigma_iff]
    intro p hp
    obtain ⟨y, z, hy, hz, hsub⟩ := isOpen_doubleArrowTau_iff.mp hU p hp
    refine ⟨fun _ ↦ ⟨z, hz, fun q hq ↦ hsub ?_⟩, fun _ ↦ ⟨y, hy, fun q hq ↦ hsub ?_⟩⟩
    · rcases hq with ⟨_, hxq, hqz⟩ | ⟨_, hxq, hqz⟩
      · exact ⟨lt_of_lt_of_le hy hxq, hqz⟩
      · exact ⟨lt_trans hy hxq, hqz⟩
    · rcases hq with ⟨_, hyq, hqx⟩ | ⟨_, hyq, hqx⟩
      · exact ⟨hyq, lt_trans hqx hz⟩
      · exact ⟨hyq, lt_of_le_of_lt hqx hz⟩
  · intro O hO hne
    obtain ⟨⟨px, pi⟩, hpO⟩ := hne
    fin_cases pi
    · obtain ⟨y, hyp, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp hO (px, 0) hpO).2 rfl
      refine ⟨Prod.fst ⁻¹' Set.Ioo y px, ?_, ?_, ?_⟩
      · rw [doubleArrowTau]
        exact @isOpen_induced DoubleArrowCarrier ℝ inferInstance Prod.fst (Set.Ioo y px) isOpen_Ioo
      · exact ⟨((y + px) / 2, 0), by dsimp; linarith, by dsimp; linarith⟩
      · rintro ⟨qx, qi⟩ hq
        simp only [mem_preimage, Set.mem_Ioo] at hq
        fin_cases qi
        · exact hsub (Or.inr ⟨rfl, hq.1, le_of_lt hq.2⟩)
        · exact hsub (Or.inl ⟨rfl, hq.1, hq.2⟩)
    · obtain ⟨y, hyp, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp hO (px, 1) hpO).1 rfl
      refine ⟨Prod.fst ⁻¹' Set.Ioo px y, ?_, ?_, ?_⟩
      · rw [doubleArrowTau]
        exact @isOpen_induced DoubleArrowCarrier ℝ inferInstance Prod.fst (Set.Ioo px y) isOpen_Ioo
      · exact ⟨((px + y) / 2, 0), by dsimp; linarith, by dsimp; linarith⟩
      · rintro ⟨qx, qi⟩ hq
        simp only [mem_preimage, Set.mem_Ioo] at hq
        fin_cases qi
        · exact hsub (Or.inr ⟨rfl, hq.1, hq.2⟩)
        · exact hsub (Or.inl ⟨rfl, le_of_lt hq.1, hq.2⟩)

/-- `(DoubleArrowCarrier, doubleArrowSigma)` is Hausdorff (`T2Space`). -/
theorem t2Space_doubleArrowSigma : @T2Space DoubleArrowCarrier doubleArrowSigma := by
  rw [@t2Space_iff_disjoint_nhds DoubleArrowCarrier doubleArrowSigma]
  rintro ⟨x₁, i₁⟩ ⟨x₂, i₂⟩ hne
  by_cases hx : x₁ = x₂
  · subst hx
    have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg _ h)
    fin_cases i₁ <;> fin_cases i₂ <;> simp at hi
    · refine disjoint_of_disjoint_of_mem (s := doubleArrowSigmaLower x₁ (x₁ - 1))
        (t := doubleArrowSigmaUpper x₁ (x₁ + 1)) ?_ ?_ ?_
      · rw [disjoint_left]
        rintro ⟨qx, qi⟩ hqL hqU
        rcases hqL with ⟨hq0, _, hqx⟩ | ⟨hq0, _, hqx⟩ <;>
          rcases hqU with ⟨hq1, hxq, _⟩ | ⟨hq1, hxq, _⟩
        · dsimp only at hqx hxq; linarith
        · dsimp only at hq0 hq1; rw [hq0] at hq1; cases hq1
        · dsimp only at hq0 hq1; rw [hq0] at hq1; cases hq1
        · dsimp only at hqx hxq; linarith
      · exact @IsOpen.mem_nhds DoubleArrowCarrier doubleArrowSigma (x₁, 0) _
          (isOpen_doubleArrowSigmaLower x₁ (x₁ - 1)) (Or.inr ⟨rfl, by linarith, le_rfl⟩)
      · exact @IsOpen.mem_nhds DoubleArrowCarrier doubleArrowSigma (x₁, 1) _
          (isOpen_doubleArrowSigmaUpper x₁ (x₁ + 1)) (Or.inl ⟨rfl, le_rfl, by linarith⟩)
    · refine disjoint_of_disjoint_of_mem (s := doubleArrowSigmaUpper x₁ (x₁ + 1))
        (t := doubleArrowSigmaLower x₁ (x₁ - 1)) ?_ ?_ ?_
      · rw [disjoint_left]
        rintro ⟨qx, qi⟩ hqU hqL
        rcases hqU with ⟨hq1, hxq, _⟩ | ⟨hq1, hxq, _⟩ <;>
          rcases hqL with ⟨hq0, _, hqx⟩ | ⟨hq0, _, hqx⟩
        · dsimp only at hqx hxq; linarith
        · dsimp only at hq0 hq1; rw [hq0] at hq1; cases hq1
        · dsimp only at hq0 hq1; rw [hq0] at hq1; cases hq1
        · dsimp only at hqx hxq; linarith
      · exact @IsOpen.mem_nhds DoubleArrowCarrier doubleArrowSigma (x₁, 1) _
          (isOpen_doubleArrowSigmaUpper x₁ (x₁ + 1)) (Or.inl ⟨rfl, le_rfl, by linarith⟩)
      · exact @IsOpen.mem_nhds DoubleArrowCarrier doubleArrowSigma (x₁, 0) _
          (isOpen_doubleArrowSigmaLower x₁ (x₁ - 1)) (Or.inr ⟨rfl, by linarith, le_rfl⟩)
  · obtain ⟨U, V, hU, hV, hxU, hxV, hdisj⟩ := t2_separation hx
    refine disjoint_of_disjoint_of_mem (s := Prod.fst ⁻¹' U) (t := Prod.fst ⁻¹' V)
      (hdisj.preimage Prod.fst) ?_ ?_
    · exact @IsOpen.mem_nhds DoubleArrowCarrier doubleArrowSigma _ _
        (isAdmissibleExtension_doubleArrowSigma_doubleArrowTau.le _
          (@isOpen_induced DoubleArrowCarrier ℝ inferInstance Prod.fst U hU)) hxU
    · exact @IsOpen.mem_nhds DoubleArrowCarrier doubleArrowSigma _ _
        (isAdmissibleExtension_doubleArrowSigma_doubleArrowTau.le _
          (@isOpen_induced DoubleArrowCarrier ℝ inferInstance Prod.fst V hV)) hxV

/-- **Example 4.5 (`\label{double arrow}`, $T_1$)**: `(DoubleArrowCarrier, doubleArrowSigma)` is a
$T_1$ space. -/
theorem t1Space_doubleArrowSigma : @T1Space DoubleArrowCarrier doubleArrowSigma :=
  @T2Space.t1Space DoubleArrowCarrier doubleArrowSigma t2Space_doubleArrowSigma

/-- **Example 4.5 (`\label{double arrow}`, regular)**: `(DoubleArrowCarrier, doubleArrowSigma)` is
a regular space (having a neighborhood basis of clopen sets at every point). -/
theorem regularSpace_doubleArrowSigma : @RegularSpace DoubleArrowCarrier doubleArrowSigma := by
  let _ := doubleArrowSigma
  rw [regularSpace_iff]
  rintro F ⟨px, pi⟩ hF hpF
  have hpFc : (px, pi) ∈ Fᶜ := hpF
  fin_cases pi
  · obtain ⟨y, hyp, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp hF.isOpen_compl (px, 0) hpFc).2 rfl
    dsimp only at hyp
    let mid : ℝ := (y + px) / 2
    have hmid_lt : mid < px := by dsimp only [mid]; linarith
    have hsub_cl : doubleArrowClopenInterval mid px ⊆ doubleArrowSigmaLower px y := by
      intro q hq
      rcases hq with ⟨hq2, hmq, hqp⟩ | ⟨hq2, hmq, hqp⟩
      · exact Or.inl ⟨hq2, by dsimp only [mid] at hmq; linarith, hqp⟩
      · exact Or.inr ⟨hq2, by dsimp only [mid] at hmq; linarith, hqp⟩
    refine disjoint_of_disjoint_of_mem (s := (doubleArrowClopenInterval mid px)ᶜ)
      (t := doubleArrowClopenInterval mid px) disjoint_compl_left ?_ ?_
    · refine (isClosed_doubleArrowClopenInterval mid px).isOpen_compl.mem_nhdsSet.mpr ?_
      intro q hqF hqU
      exact (hsub (hsub_cl hqU)) hqF
    · exact (isOpen_doubleArrowClopenInterval mid px).mem_nhds (Or.inr ⟨rfl, hmid_lt, le_rfl⟩)
  · obtain ⟨y, hyp, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp hF.isOpen_compl (px, 1) hpFc).1 rfl
    dsimp only at hyp
    let mid : ℝ := (px + y) / 2
    have hlt_mid : px < mid := by dsimp only [mid]; linarith
    have hsub_cl : doubleArrowClopenInterval px mid ⊆ doubleArrowSigmaUpper px y := by
      intro q hq
      rcases hq with ⟨hq2, hpq, hqm⟩ | ⟨hq2, hpq, hqm⟩
      · exact Or.inl ⟨hq2, hpq, by dsimp only [mid] at hqm; linarith⟩
      · exact Or.inr ⟨hq2, hpq, by dsimp only [mid] at hqm; linarith⟩
    refine disjoint_of_disjoint_of_mem (s := (doubleArrowClopenInterval px mid)ᶜ)
      (t := doubleArrowClopenInterval px mid) disjoint_compl_left ?_ ?_
    · refine (isClosed_doubleArrowClopenInterval px mid).isOpen_compl.mem_nhdsSet.mpr ?_
      intro q hqF hqU
      exact (hsub (hsub_cl hqU)) hqF
    · exact (isOpen_doubleArrowClopenInterval px mid).mem_nhds (Or.inl ⟨rfl, le_rfl, hlt_mid⟩)

/-- **Example 4.5 (`\label{double arrow}`, hereditarily Lindelöf)**: Every subspace `S` of
`(DoubleArrowCarrier, doubleArrowSigma)` is a Lindelöf space. -/
theorem lindelofSpace_subtype_doubleArrowSigma (S : Set DoubleArrowCarrier) :
    @LindelofSpace S
      (@instTopologicalSpaceSubtype DoubleArrowCarrier (· ∈ S) doubleArrowSigma) := by
  let _ := doubleArrowSigma
  rw [← isLindelof_iff_lindelofSpace]
  apply isLindelof_of_countable_subcover
  intro ι U hUo hSU
  have hchoice : ∀ p ∈ S, ∃ i : ι, p ∈ U i ∧
      ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ {x : ℝ | (x, 0) ∈ U i ∧ (x, 1) ∈ U i} ∧
        (p.2 = 1 → a = p.1 ∧ b > p.1) ∧ (p.2 = 0 → b = p.1 ∧ a < p.1) := by
    rintro ⟨px, pi⟩ hp
    obtain ⟨i, hpi⟩ := mem_iUnion.mp (hSU hp)
    fin_cases pi
    · obtain ⟨y, hyp, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp (hUo i) (px, 0) hpi).2 rfl
      refine ⟨i, hpi, y, px, hyp, ?_, fun h1 ↦ by simp at h1, fun _ ↦ ⟨rfl, hyp⟩⟩
      intro x hx
      exact ⟨hsub (Or.inr ⟨rfl, hx.1, le_of_lt hx.2⟩), hsub (Or.inl ⟨rfl, hx.1, hx.2⟩)⟩
    · obtain ⟨y, hyp, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp (hUo i) (px, 1) hpi).1 rfl
      refine ⟨i, hpi, px, y, hyp, ?_, fun _ ↦ ⟨rfl, hyp⟩, fun h0 ↦ by simp at h0⟩
      intro x hx
      exact ⟨hsub (Or.inr ⟨rfl, hx.1, hx.2⟩), hsub (Or.inl ⟨rfl, le_of_lt hx.1, hx.2⟩)⟩
  choose idx hidx a b hab hIoo ha1 hb0 using hchoice
  let V : ↥S → Set ℝ := fun p ↦ Set.Ioo (a p.1 p.2) (b p.1 p.2)
  obtain ⟨T₁, hT₁_cnt, hT₁_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable V fun _ ↦ isOpen_Ioo
  let W : Set ℝ := ⋃ p : ↥S, V p
  let S₁ : Set ℝ := {x : ℝ | (x, (1 : Fin 2)) ∈ S ∧ x ∉ W}
  let S₀ : Set ℝ := {x : ℝ | (x, (0 : Fin 2)) ∈ S ∧ x ∉ W}
  have hS₁_cnt : S₁.Countable := by
    classical
    let I₁ : ℝ → Set ℝ := fun x ↦
      if hx : (x, (1 : Fin 2)) ∈ S then Set.Ioo x (b (x, 1) hx) else ∅
    have hdisj : S₁.PairwiseDisjoint I₁ := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Function.onFun, disjoint_left]
      intro z hz₁ hz₂
      simp only [I₁, dite_eq_left hx₁.1, dite_eq_left hx₂.1, Set.mem_Ioo] at hz₁ hz₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have h_not_in : x₂ ∉ Set.Ioo x₁ (b (x₁, 1) hx₁.1) := by
          intro hmem
          apply hx₂.2
          refine mem_iUnion.mpr ⟨⟨(x₁, 1), hx₁.1⟩, ?_⟩
          have ha_eq : a (x₁, 1) hx₁.1 = x₁ := (ha1 (x₁, 1) hx₁.1 rfl).1
          simp only [V, ha_eq]
          exact hmem
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h_not_in
        rcases h_not_in with hle | hge <;> linarith
      · have h_not_in : x₁ ∉ Set.Ioo x₂ (b (x₂, 1) hx₂.1) := by
          intro hmem
          apply hx₁.2
          refine mem_iUnion.mpr ⟨⟨(x₂, 1), hx₂.1⟩, ?_⟩
          have ha_eq : a (x₂, 1) hx₂.1 = x₂ := (ha1 (x₂, 1) hx₂.1 rfl).1
          simp only [V, ha_eq]
          exact hmem
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h_not_in
        rcases h_not_in with hle | hge <;> linarith
    refine hdisj.countable_of_isOpen (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [I₁, dite_eq_left hx.1]
      exact isOpen_Ioo
    · simp only [I₁, dite_eq_left hx.1]
      exact Set.nonempty_Ioo.mpr (ha1 (x, 1) hx.1 rfl).2
  have hS₀_cnt : S₀.Countable := by
    classical
    let I₀ : ℝ → Set ℝ := fun x ↦
      if hx : (x, (0 : Fin 2)) ∈ S then Set.Ioo (a (x, 0) hx) x else ∅
    have hdisj : S₀.PairwiseDisjoint I₀ := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Function.onFun, disjoint_left]
      intro z hz₁ hz₂
      simp only [I₀, dite_eq_left hx₁.1, dite_eq_left hx₂.1, Set.mem_Ioo] at hz₁ hz₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have h_not_in : x₁ ∉ Set.Ioo (a (x₂, 0) hx₂.1) x₂ := by
          intro hmem
          apply hx₁.2
          refine mem_iUnion.mpr ⟨⟨(x₂, 0), hx₂.1⟩, ?_⟩
          have hb_eq : b (x₂, 0) hx₂.1 = x₂ := (hb0 (x₂, 0) hx₂.1 rfl).1
          simp only [V, hb_eq]
          exact hmem
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h_not_in
        rcases h_not_in with hle | hge <;> linarith
      · have h_not_in : x₂ ∉ Set.Ioo (a (x₁, 0) hx₁.1) x₁ := by
          intro hmem
          apply hx₂.2
          refine mem_iUnion.mpr ⟨⟨(x₁, 0), hx₁.1⟩, ?_⟩
          have hb_eq : b (x₁, 0) hx₁.1 = x₁ := (hb0 (x₁, 0) hx₁.1 rfl).1
          simp only [V, hb_eq]
          exact hmem
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h_not_in
        rcases h_not_in with hle | hge <;> linarith
    refine hdisj.countable_of_isOpen (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [I₀, dite_eq_left hx.1]
      exact isOpen_Ioo
    · simp only [I₀, dite_eq_left hx.1]
      exact Set.nonempty_Ioo.mpr (hb0 (x, 0) hx.1 rfl).2
  let C : Set DoubleArrowCarrier :=
    (Subtype.val '' T₁) ∪ ((fun x ↦ (x, (1 : Fin 2))) '' S₁) ∪ ((fun x ↦ (x, (0 : Fin 2))) '' S₀)
  have hC_cnt : C.Countable :=
    ((hT₁_cnt.image Subtype.val).union (hS₁_cnt.image _)).union (hS₀_cnt.image _)
  have hC_sub : C ⊆ S := by
    rintro q ((⟨p, _, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact p.2
    · exact hx.1
    · exact hx.1
  let T : Set ι := {i : ι | ∃ (q : DoubleArrowCarrier) (hq : q ∈ S), q ∈ C ∧ idx q hq = i}
  have hT_cnt : T.Countable := by
    have hsurj : T ⊆ (fun q : ↥C ↦ idx q.1 (hC_sub q.2)) '' Set.univ := by
      rintro i ⟨q, hqS, hqC, rfl⟩
      exact ⟨⟨q, hqC⟩, trivial, rfl⟩
    have := hC_cnt.to_subtype
    exact (Set.countable_univ.image _).mono hsurj
  refine ⟨T, hT_cnt, fun q hqS ↦ ?_⟩
  by_cases hqW : q.1 ∈ W
  · dsimp only [W] at hqW
    rw [← hT₁_eq, mem_iUnion] at hqW
    obtain ⟨p, hpW⟩ := hqW
    rw [mem_iUnion] at hpW
    obtain ⟨hpT₁, hqVp⟩ := hpW
    have hpC : (p : DoubleArrowCarrier) ∈ C := Or.inl (Or.inl ⟨p, hpT₁, rfl⟩)
    refine mem_iUnion.mpr ⟨idx p.1 p.2, mem_iUnion.mpr ⟨⟨p.1, p.2, hpC, rfl⟩, ?_⟩⟩
    have hpair := hIoo p.1 p.2 hqVp
    rcases q with ⟨x, i⟩
    fin_cases i
    · exact hpair.1
    · exact hpair.2
  · rcases q with ⟨x, i⟩
    fin_cases i
    · have hxS₀ : x ∈ S₀ := ⟨hqS, hqW⟩
      have hpC : (x, (0 : Fin 2)) ∈ C := Or.inr ⟨x, hxS₀, rfl⟩
      exact mem_iUnion.mpr ⟨idx (x, 0) hqS,
        mem_iUnion.mpr ⟨⟨(x, 0), hqS, hpC, rfl⟩, hidx (x, 0) hqS⟩⟩
    · have hxS₁ : x ∈ S₁ := ⟨hqS, hqW⟩
      have hpC : (x, (1 : Fin 2)) ∈ C := Or.inl (Or.inr ⟨x, hxS₁, rfl⟩)
      exact mem_iUnion.mpr ⟨idx (x, 1) hqS,
        mem_iUnion.mpr ⟨⟨(x, 1), hqS, hpC, rfl⟩, hidx (x, 1) hqS⟩⟩

/-- **Example 4.5 (`\label{double arrow}`, hereditarily separable)**: Every subspace `S` of
`(DoubleArrowCarrier, doubleArrowSigma)` is a separable space. -/
theorem separableSpace_subtype_doubleArrowSigma (S : Set DoubleArrowCarrier) :
    @TopologicalSpace.SeparableSpace S
      (@instTopologicalSpaceSubtype DoubleArrowCarrier (· ∈ S) doubleArrowSigma) := by
  let _ := doubleArrowSigma
  let S₁ : Set ℝ := {x : ℝ | (x, (1 : Fin 2)) ∈ S}
  let S₀ : Set ℝ := {x : ℝ | (x, (0 : Fin 2)) ∈ S}
  obtain ⟨D₁, hD₁_cnt, hD₁_dense⟩ := TopologicalSpace.exists_countable_dense (↥S₁)
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense (↥S₀)
  let R₁ : Set ℝ := {x ∈ S₁ | ∃ y > x, Set.Ioo x y ∩ S₁ = ∅}
  let L₀ : Set ℝ := {x ∈ S₀ | ∃ y < x, Set.Ioo y x ∩ S₀ = ∅}
  have hR₁_cnt : R₁.Countable := by
    classical
    choose y₁ hy₁ hdisj₁ using fun x : R₁ ↦ x.2.2
    let I₁ : ℝ → Set ℝ := fun x ↦ if hx : x ∈ R₁ then Set.Ioo x (y₁ ⟨x, hx⟩) else ∅
    have hpd : R₁.PairwiseDisjoint I₁ := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Function.onFun, disjoint_left]
      intro z hz₁ hz₂
      simp only [I₁, dite_eq_left hx₁, dite_eq_left hx₂, Set.mem_Ioo] at hz₁ hz₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hnot : x₂ ∉ Set.Ioo x₁ (y₁ ⟨x₁, hx₁⟩) := by
          intro hmem
          have : x₂ ∈ Set.Ioo x₁ (y₁ ⟨x₁, hx₁⟩) ∩ S₁ := ⟨hmem, hx₂.1⟩
          rw [hdisj₁ ⟨x₁, hx₁⟩] at this
          exact this
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge <;> linarith
      · have hnot : x₁ ∉ Set.Ioo x₂ (y₁ ⟨x₂, hx₂⟩) := by
          intro hmem
          have : x₁ ∈ Set.Ioo x₂ (y₁ ⟨x₂, hx₂⟩) ∩ S₁ := ⟨hmem, hx₁.1⟩
          rw [hdisj₁ ⟨x₂, hx₂⟩] at this
          exact this
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge <;> linarith
    refine hpd.countable_of_isOpen (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [I₁, dite_eq_left hx]
      exact isOpen_Ioo
    · simp only [I₁, dite_eq_left hx]
      exact Set.nonempty_Ioo.mpr (hy₁ ⟨x, hx⟩)
  have hL₀_cnt : L₀.Countable := by
    classical
    choose y₀ hy₀ hdisj₀ using fun x : L₀ ↦ x.2.2
    let I₀ : ℝ → Set ℝ := fun x ↦ if hx : x ∈ L₀ then Set.Ioo (y₀ ⟨x, hx⟩) x else ∅
    have hpd : L₀.PairwiseDisjoint I₀ := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Function.onFun, disjoint_left]
      intro z hz₁ hz₂
      simp only [I₀, dite_eq_left hx₁, dite_eq_left hx₂, Set.mem_Ioo] at hz₁ hz₂
      rcases lt_or_gt_of_ne hne with h12 | h21
      · have hnot : x₁ ∉ Set.Ioo (y₀ ⟨x₂, hx₂⟩) x₂ := by
          intro hmem
          have : x₁ ∈ Set.Ioo (y₀ ⟨x₂, hx₂⟩) x₂ ∩ S₀ := ⟨hmem, hx₁.1⟩
          rw [hdisj₀ ⟨x₂, hx₂⟩] at this
          exact this
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge <;> linarith
      · have hnot : x₂ ∉ Set.Ioo (y₀ ⟨x₁, hx₁⟩) x₁ := by
          intro hmem
          have : x₂ ∈ Set.Ioo (y₀ ⟨x₁, hx₁⟩) x₁ ∩ S₀ := ⟨hmem, hx₂.1⟩
          rw [hdisj₀ ⟨x₁, hx₁⟩] at this
          exact this
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge <;> linarith
    refine hpd.countable_of_isOpen (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp only [I₀, dite_eq_left hx]
      exact isOpen_Ioo
    · simp only [I₀, dite_eq_left hx]
      exact Set.nonempty_Ioo.mpr (hy₀ ⟨x, hx⟩)
  let C : Set DoubleArrowCarrier :=
    ((fun x ↦ (x, (1 : Fin 2))) '' ((Subtype.val '' D₁) ∪ R₁)) ∪
      ((fun x ↦ (x, (0 : Fin 2))) '' ((Subtype.val '' D₀) ∪ L₀))
  have hC_cnt : C.Countable :=
    (((hD₁_cnt.image Subtype.val).union hR₁_cnt).image _).union
      (((hD₀_cnt.image Subtype.val).union hL₀_cnt).image _)
  let C_sub : Set S := Subtype.val ⁻¹' C
  refine ⟨⟨C_sub, hC_cnt.preimage Subtype.val_injective, ?_⟩⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨⟨p, hpS⟩, hpU⟩
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  rcases p with ⟨x, i⟩
  fin_cases i
  · obtain ⟨y, hyx, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp hV (x, 0) hpU).2 rfl
    by_cases hxL : x ∈ L₀
    · refine ⟨⟨(x, 0), hpS⟩, hpU, ?_⟩
      exact Or.inr ⟨x, Or.inr hxL, rfl⟩
    · have hne_inter : (Set.Ioo y x ∩ S₀).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hxL ⟨hpS, y, hyx, hemp⟩
      obtain ⟨z, hz_Ioo, hzS₀⟩ := hne_inter
      have hopen_sub₀ : IsOpen (Subtype.val ⁻¹' Set.Ioo y x : Set ↥S₀) :=
        isOpen_Ioo.preimage continuous_subtype_val
      obtain ⟨d, hdD₀, hd_Ioo⟩ :=
        hD₀_dense.exists_mem_open hopen_sub₀ ⟨⟨z, hzS₀⟩, hz_Ioo⟩
      refine ⟨⟨(d.1, 0), d.2⟩, hsub (Or.inr ⟨rfl, hd_Ioo.1, le_of_lt hd_Ioo.2⟩), ?_⟩
      exact Or.inr ⟨d.1, Or.inl ⟨d, hdD₀, rfl⟩, rfl⟩
  · obtain ⟨y, hxy, hsub⟩ := (isOpen_doubleArrowSigma_iff.mp hV (x, 1) hpU).1 rfl
    by_cases hxR : x ∈ R₁
    · refine ⟨⟨(x, 1), hpS⟩, hpU, ?_⟩
      exact Or.inl ⟨x, Or.inr hxR, rfl⟩
    · have hne_inter : (Set.Ioo x y ∩ S₁).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hxR ⟨hpS, y, hxy, hemp⟩
      obtain ⟨z, hz_Ioo, hzS₁⟩ := hne_inter
      have hopen_sub : IsOpen (Subtype.val ⁻¹' Set.Ioo x y : Set ↥S₁) :=
        isOpen_Ioo.preimage continuous_subtype_val
      obtain ⟨d, hdD₁, hd_Ioo⟩ :=
        hD₁_dense.exists_mem_open hopen_sub ⟨⟨z, hzS₁⟩, hz_Ioo⟩
      refine ⟨⟨(d.1, 1), d.2⟩, hsub (Or.inl ⟨rfl, le_of_lt hd_Ioo.1, hd_Ioo.2⟩), ?_⟩
      exact Or.inl ⟨d.1, Or.inl ⟨d, hdD₁, rfl⟩, rfl⟩

/-- **Example 4.5 (`\label{double arrow}`, non-$T_0$)**: `(DoubleArrowCarrier, doubleArrowTau)` is
not $T_0$. -/
theorem not_t0Space_doubleArrowTau : ¬@T0Space DoubleArrowCarrier doubleArrowTau := by
  intro hT0
  have hinsep : @Inseparable DoubleArrowCarrier doubleArrowTau (0, 0) (0, 1) := by
    rw [@inseparable_iff_forall_isOpen DoubleArrowCarrier doubleArrowTau]
    intro U hU
    rw [doubleArrowTau, @isOpen_induced_iff] at hU
    obtain ⟨V, _, rfl⟩ := hU
    rfl
  have heq : ((0 : ℝ), (0 : Fin 2)) = (0, 1) :=
    (@t0Space_iff_inseparable DoubleArrowCarrier doubleArrowTau).mp hT0 _ _ hinsep
  exact zero_ne_one (congrArg Prod.snd heq)

/-- Reflection involution `(x, i) ↦ (-x, i + 1)` on `DoubleArrowCarrier`, exchanging the two
copies of `ℝ` while reversing orientation. -/
@[expose]
def doubleArrowReflect (p : DoubleArrowCarrier) : DoubleArrowCarrier :=
  (p.1, p.2 + 1)

@[simp]
theorem doubleArrowReflect_apply (p : DoubleArrowCarrier) :
    doubleArrowReflect p = (p.1, p.2 + 1) :=
  rfl

theorem doubleArrowReflect_involutive (p : DoubleArrowCarrier) :
    doubleArrowReflect (doubleArrowReflect p) = p := by
  rcases p with ⟨x, i⟩
  fin_cases i <;> simp [doubleArrowReflect]

/-- **Remark 4.7 (`main.tex:387-392`)**: The twin double arrow topology $\nu$ on
`DoubleArrowCarrier`, obtained by transporting `doubleArrowSigma` along `doubleArrowReflect`. -/
@[expose, instance_reducible]
def doubleArrowNu : TopologicalSpace DoubleArrowCarrier :=
  TopologicalSpace.coinduced doubleArrowReflect doubleArrowSigma

theorem doubleArrowNu_def :
    doubleArrowNu = TopologicalSpace.coinduced doubleArrowReflect doubleArrowSigma :=
  rfl

/-- Basic neighborhood $B_\nu((x, 1), y) = ((y, x) \times \{0\}) \cup ((y, x] \times \{1\})$ for
$y < x$. -/
def doubleArrowNuUpper (x y : ℝ) : Set DoubleArrowCarrier :=
  {q | (q.2 = 0 ∧ y < q.1 ∧ q.1 < x) ∨ (q.2 = 1 ∧ y < q.1 ∧ q.1 ≤ x)}

/-- Basic neighborhood $B_\nu((x, 0), y) = ([x, y) \times \{0\}) \cup ((x, y) \times \{1\})$ for
$y > x$. -/
def doubleArrowNuLower (x y : ℝ) : Set DoubleArrowCarrier :=
  {q | (q.2 = 0 ∧ x ≤ q.1 ∧ q.1 < y) ∨ (q.2 = 1 ∧ x < q.1 ∧ q.1 < y)}

/-- Openness characterization in `doubleArrowNu` matching Remark 4.7 (`main.tex:390-392`). -/
theorem isOpen_doubleArrowNu_iff {U : Set DoubleArrowCarrier} :
    IsOpen[doubleArrowNu] U ↔ ∀ p ∈ U,
      (p.2 = 1 → ∃ y < p.1, doubleArrowNuUpper p.1 y ⊆ U) ∧
      (p.2 = 0 → ∃ y > p.1, doubleArrowNuLower p.1 y ⊆ U) := by
  change IsOpen[doubleArrowSigma] (doubleArrowReflect ⁻¹' U) ↔ _
  rw [isOpen_doubleArrowSigma_iff]
  constructor
  · rintro h ⟨x, i⟩ hp
    have hp_ref : doubleArrowReflect (x, i) ∈ doubleArrowReflect ⁻¹' U := by
      rw [mem_preimage, doubleArrowReflect_involutive]
      exact hp
    fin_cases i
    · refine ⟨fun h1 ↦ by simp at h1, fun _ ↦ ?_⟩
      obtain ⟨y, hy, hsub⟩ := (h (x, 1) hp_ref).1 rfl
      refine ⟨y, hy, fun q hq ↦ ?_⟩
      have hq' : doubleArrowReflect q ∈ doubleArrowSigmaUpper x y := by
        rcases hq with ⟨hq2, hxq, hqy⟩ | ⟨hq2, hxq, hqy⟩
        · exact Or.inl ⟨by simp [hq2], hxq, hqy⟩
        · exact Or.inr ⟨by simp [hq2], hxq, hqy⟩
      have hmem : doubleArrowReflect (doubleArrowReflect q) ∈ U := hsub hq'
      rwa [doubleArrowReflect_involutive] at hmem
    · refine ⟨fun _ ↦ ?_, fun h0 ↦ by simp at h0⟩
      obtain ⟨y, hy, hsub⟩ := (h (x, 0) hp_ref).2 rfl
      refine ⟨y, hy, fun q hq ↦ ?_⟩
      have hq' : doubleArrowReflect q ∈ doubleArrowSigmaLower x y := by
        rcases hq with ⟨hq2, hyq, hqx⟩ | ⟨hq2, hyq, hqx⟩
        · exact Or.inl ⟨by simp [hq2], hyq, hqx⟩
        · exact Or.inr ⟨by simp [hq2], hyq, hqx⟩
      have hmem : doubleArrowReflect (doubleArrowReflect q) ∈ U := hsub hq'
      rwa [doubleArrowReflect_involutive] at hmem
  · rintro h ⟨x, i⟩ hq
    fin_cases i
    · refine ⟨fun h1 ↦ by simp at h1, fun _ ↦ ?_⟩
      obtain ⟨y, hy, hsub⟩ := (h (x, 1) hq).1 rfl
      refine ⟨y, hy, fun r hr ↦ ?_⟩
      have hr' : doubleArrowReflect r ∈ doubleArrowNuUpper x y := by
        rcases hr with ⟨hr2, hyr, hrx⟩ | ⟨hr2, hyr, hrx⟩
        · exact Or.inl ⟨by simp [hr2], hyr, hrx⟩
        · exact Or.inr ⟨by simp [hr2], hyr, hrx⟩
      exact hsub hr'
    · refine ⟨fun _ ↦ ?_, fun h0 ↦ by simp at h0⟩
      obtain ⟨y, hy, hsub⟩ := (h (x, 0) hq).2 rfl
      refine ⟨y, hy, fun r hr ↦ ?_⟩
      have hr' : doubleArrowReflect r ∈ doubleArrowNuLower x y := by
        rcases hr with ⟨hr2, hxr, hrq⟩ | ⟨hr2, hxr, hrq⟩
        · exact Or.inl ⟨by simp [hr2], hxr, hrq⟩
        · exact Or.inr ⟨by simp [hr2], hxr, hrq⟩
      exact hsub hr'

/-- **Remark 4.7 (`main.tex:395`)**: The spaces `(DoubleArrowCarrier, doubleArrowSigma)` and
`(DoubleArrowCarrier, doubleArrowNu)` are homeomorphic via `doubleArrowReflect`. -/
def doubleArrowHomeomorphSigmaNu :
    @Homeomorph DoubleArrowCarrier DoubleArrowCarrier doubleArrowSigma doubleArrowNu :=
  @Homeomorph.mk DoubleArrowCarrier DoubleArrowCarrier doubleArrowSigma doubleArrowNu
    { toFun := doubleArrowReflect
      invFun := doubleArrowReflect
      left_inv := doubleArrowReflect_involutive
      right_inv := doubleArrowReflect_involutive }
    ((@continuous_def DoubleArrowCarrier DoubleArrowCarrier
      doubleArrowSigma doubleArrowNu doubleArrowReflect).mpr fun _ hU ↦ hU)
    ((@continuous_def DoubleArrowCarrier DoubleArrowCarrier
      doubleArrowNu doubleArrowSigma doubleArrowReflect).mpr fun U hU ↦ by
      change IsOpen[doubleArrowSigma] (doubleArrowReflect ⁻¹' (doubleArrowReflect ⁻¹' U))
      have hpre : doubleArrowReflect ⁻¹' (doubleArrowReflect ⁻¹' U) = U := by
        ext p
        simp only [mem_preimage, doubleArrowReflect_involutive]
      rw [hpre]
      exact hU)

/-- **Remark 4.7 (`main.tex:394`)**: `doubleArrowNu` is an admissible extension of
`doubleArrowTau`. -/
theorem isAdmissibleExtension_doubleArrowNu_doubleArrowTau :
    TopologicalSpace.IsAdmissibleExtension doubleArrowNu doubleArrowTau := by
  have href_tau : ∀ U : Set DoubleArrowCarrier,
      IsOpen[doubleArrowTau] U → doubleArrowReflect ⁻¹' U = U := by
    intro U hU
    rw [doubleArrowTau, @isOpen_induced_iff] at hU
    obtain ⟨V, _, rfl⟩ := hU
    ext p
    rfl
  refine ⟨?_, ?_⟩
  · intro U hU
    change IsOpen[doubleArrowSigma] (doubleArrowReflect ⁻¹' U)
    rw [href_tau U hU]
    exact isAdmissibleExtension_doubleArrowSigma_doubleArrowTau.1 U hU
  · intro O hO hne
    change IsOpen[doubleArrowSigma] (doubleArrowReflect ⁻¹' O) at hO
    obtain ⟨p, hp⟩ := hne
    have hne' : (doubleArrowReflect ⁻¹' O).Nonempty := by
      refine ⟨doubleArrowReflect p, ?_⟩
      rw [mem_preimage, doubleArrowReflect_involutive]
      exact hp
    obtain ⟨V, hV, hVne, hVO⟩ :=
      isAdmissibleExtension_doubleArrowSigma_doubleArrowTau.2 _ hO hne'
    refine ⟨V, hV, hVne, ?_⟩
    rw [← href_tau V hV]
    intro q hq
    have hmem : doubleArrowReflect (doubleArrowReflect q) ∈ O := hVO hq
    rwa [doubleArrowReflect_involutive] at hmem

/-- **Remark 4.7 (`main.tex:394`, inclusion $\tau \subseteq \sigma \cap \nu$)**: Every
`doubleArrowTau`-open set is open in both `doubleArrowSigma` and `doubleArrowNu`. -/
theorem doubleArrowSigma_sup_doubleArrowNu_le_doubleArrowTau :
    doubleArrowSigma ⊔ doubleArrowNu ≤ doubleArrowTau :=
  sup_le isAdmissibleExtension_doubleArrowSigma_doubleArrowTau.1
    isAdmissibleExtension_doubleArrowNu_doubleArrowTau.1

/-- **Remark 4.7 (`main.tex:394`, counterexample to $\sigma \cap \nu = \tau$)**: The open-set
intersection $\sigma \cap \nu$ (`doubleArrowSigma ⊔ doubleArrowNu`) is strictly finer than
`doubleArrowTau`: the complement of `{(0, 1)}` is open in both `doubleArrowSigma` and
`doubleArrowNu` (as both are $T_1$) but not in `doubleArrowTau`. -/
theorem not_doubleArrowTau_le_doubleArrowSigma_sup_doubleArrowNu :
    ¬(doubleArrowTau ≤ doubleArrowSigma ⊔ doubleArrowNu) := by
  intro hle
  let U : Set DoubleArrowCarrier := ({((0 : ℝ), (1 : Fin 2))} : Set DoubleArrowCarrier)ᶜ
  have hUσ : IsOpen[doubleArrowSigma] U :=
    (@isClosed_singleton DoubleArrowCarrier doubleArrowSigma t1Space_doubleArrowSigma
      ((0 : ℝ), (1 : Fin 2))).isOpen_compl
  have hUν : IsOpen[doubleArrowNu] U := by
    change IsOpen[doubleArrowSigma] (doubleArrowReflect ⁻¹' U)
    have hpre : doubleArrowReflect ⁻¹' U =
        ({((0 : ℝ), (0 : Fin 2))} : Set DoubleArrowCarrier)ᶜ := by
      ext ⟨x, i⟩
      simp only [U, mem_preimage, mem_compl_iff, mem_singleton_iff, doubleArrowReflect,
        Prod.mk.injEq]
      fin_cases i <;> simp
    rw [hpre]
    exact (@isClosed_singleton DoubleArrowCarrier doubleArrowSigma t1Space_doubleArrowSigma
      ((0 : ℝ), (0 : Fin 2))).isOpen_compl
  have hUτ : IsOpen[doubleArrowTau] U := hle U ⟨hUσ, hUν⟩
  have h00U : ((0 : ℝ), (0 : Fin 2)) ∈ U := by
    simp [U]
  obtain ⟨y, z, hy, hz, hsub⟩ := isOpen_doubleArrowTau_iff.mp hUτ ((0 : ℝ), (0 : Fin 2)) h00U
  have h01_mem : ((0 : ℝ), (1 : Fin 2)) ∈ U := hsub ⟨hy, hz⟩
  simp [U] at h01_mem

end DoubleArrow

section SmirnovExample

/-- The harmonic sequence $A = \{1 / (n + 1) \mid n \in \mathbb{N}\} \subset \mathbb{R}$ used in
Example 4.6. -/
@[expose]
noncomputable def smirnovSequence : Set ℝ :=
  Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))

theorem smirnovSequence_def :
    smirnovSequence = Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
  rfl

@[simp]
theorem mem_smirnovSequence_iff {x : ℝ} :
    x ∈ smirnovSequence ↔ ∃ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) = x :=
  Iff.rfl

/-- `smirnovSequence` is countable. -/
theorem countable_smirnovSequence : smirnovSequence.Countable :=
  Set.countable_range _

/-- `0 ∉ smirnovSequence`. -/
theorem zero_notMem_smirnovSequence : (0 : ℝ) ∉ smirnovSequence := by
  rintro ⟨n, hn⟩
  have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  linarith

/-- **Example 4.6**: The Smirnov topology on `ℝ`, whose open sets are of the
form `U \ B` with `U` Euclidean open and `B ⊆ smirnovSequence`. -/
@[instance_reducible]
def smirnovTopology : TopologicalSpace ℝ where
  IsOpen O := ∃ U : Set ℝ, IsOpen U ∧ ∃ B ⊆ smirnovSequence, O = U \ B
  isOpen_univ := ⟨Set.univ, isOpen_univ, ∅, empty_subset _, by simp⟩
  isOpen_inter O₁ O₂ := by
    rintro ⟨U₁, hU₁, B₁, hB₁, rfl⟩ ⟨U₂, hU₂, B₂, hB₂, rfl⟩
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, B₁ ∪ B₂, union_subset hB₁ hB₂, ?_⟩
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff, mem_union]
    tauto
  isOpen_sUnion S hS := by
    choose U hU B hB hO using fun O : S ↦ hS O.1 O.2
    refine ⟨⋃ O : S, U O, isOpen_iUnion hU, smirnovSequence \ ⋃₀ S, Set.sdiff_subset, ?_⟩
    ext x
    simp only [mem_sUnion, Set.mem_sdiff, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨O, hOS, hxO⟩
      have hx_eq : O = U ⟨O, hOS⟩ \ B ⟨O, hOS⟩ := hO ⟨O, hOS⟩
      rw [hx_eq] at hxO
      exact ⟨⟨O, hOS, hxO.1⟩, fun h ↦ h.2 ⟨O, hOS, hx_eq ▸ hxO⟩⟩
    · rintro ⟨⟨O, hOS, hxU⟩, hnot⟩
      by_cases hxA : x ∈ smirnovSequence
      · by_contra hnotS
        exact hnot ⟨hxA, hnotS⟩
      · refine ⟨O, hOS, ?_⟩
        have hx_eq : O = U ⟨O, hOS⟩ \ B ⟨O, hOS⟩ := hO ⟨O, hOS⟩
        rw [hx_eq]
        exact ⟨hxU, fun hxB ↦ hxA (hB ⟨O, hOS⟩ hxB)⟩

@[simp]
theorem isOpen_smirnovTopology_iff {O : Set ℝ} :
    IsOpen[smirnovTopology] O ↔ ∃ U : Set ℝ, IsOpen U ∧ ∃ B ⊆ smirnovSequence, O = U \ B :=
  Iff.rfl

/-- **Example 4.6 (`\label{Smirnov}`, admissibility)**: `smirnovTopology` is an admissible
extension of Euclidean `ℝ`. -/
theorem isAdmissibleExtension_smirnovTopology :
    TopologicalSpace.IsAdmissibleExtension smirnovTopology inferInstance := by
  refine ⟨?_, ?_⟩
  · intro U hU
    exact ⟨U, hU, ∅, empty_subset _, by simp⟩
  · intro O hO hne
    obtain ⟨U, hU, B, hB, rfl⟩ := isOpen_smirnovTopology_iff.mp hO
    obtain ⟨x, hxU, _⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    let y : ℝ := if x + ε / 2 = 0 then x + ε / 3 else x + ε / 2
    have hy_ne : y ≠ 0 := by
      dsimp only [y]
      split_ifs with h0
      · linarith
      · exact h0
    have hyU : y ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp only [y]
      split_ifs <;> constructor <;> linarith
    obtain ⟨δ, hδ, hball_y⟩ := Metric.isOpen_iff.mp hU y hyU
    let r : ℝ := min δ (|y| / 2)
    have hr : 0 < r := lt_min hδ (half_pos (abs_pos.mpr hy_ne))
    have hfin : (smirnovSequence ∩ Set.Ioo (y - r) (y + r)).Finite := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |y|)
      refine ((Set.finite_Iio N).image (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))).subset ?_
      rintro _ ⟨⟨n, rfl⟩, hyr⟩
      refine ⟨n, ?_, rfl⟩
      rw [Set.mem_Iio]
      by_contra hle
      rw [not_lt] at hle
      have hn_cast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle
      have hpos_y : 0 < |y| := abs_pos.mpr hy_ne
      have hpos_n : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hsmall : (1 : ℝ) / ((n : ℝ) + 1) < |y| / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        have h2 : 2 < (N : ℝ) * |y| := (div_lt_iff₀ hpos_y).mp hN
        nlinarith
      have hr_le : r ≤ |y| / 2 := min_le_right _ _
      rcases le_or_gt 0 y with hy_nonneg | hy_neg
      · rw [abs_of_nonneg hy_nonneg] at hsmall hr_le
        linarith [hyr.1]
      · rw [abs_of_neg hy_neg] at hr_le
        linarith [hyr.2]
    refine ⟨Set.Ioo (y - r) (y + r) \ (smirnovSequence ∩ Set.Ioo (y - r) (y + r)),
      isOpen_Ioo.sdiff hfin.isClosed, ?_, ?_⟩
    · have hunc : ¬(Set.Ioo (y - r) (y + r)).Countable := by
        intro hcnt
        have hle := hcnt.le_aleph0
        rw [Cardinal.mk_Ioo_real (by linarith)] at hle
        exact not_le.mpr Cardinal.aleph0_lt_continuum hle
      rw [nonempty_iff_ne_empty]
      intro hemp
      rw [Set.sdiff_eq_empty] at hemp
      exact hunc (hfin.countable.mono hemp)
    · intro w hw
      refine ⟨hball_y ?_, fun hwB ↦ hw.2 ⟨hB hwB, hw.1⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hr_le : r ≤ δ := min_le_left _ _
      exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩

/-- **Example 4.6 (`\label{Smirnov}`, non-regularity)**: `(ℝ, smirnovTopology)` is not regular. -/
theorem not_regularSpace_smirnovTopology : ¬@RegularSpace ℝ smirnovTopology := by
  intro hreg
  have hclosed : IsClosed[smirnovTopology] smirnovSequence := by
    rw [← @isOpen_compl_iff ℝ smirnovSequence smirnovTopology, isOpen_smirnovTopology_iff]
    exact ⟨Set.univ, isOpen_univ, smirnovSequence, Subset.rfl, by rw [Set.compl_eq_univ_sdiff]⟩
  have hdisj_nhds : Disjoint (@nhdsSet ℝ smirnovTopology smirnovSequence)
      (@nhds ℝ smirnovTopology 0) :=
    (@regularSpace_iff ℝ smirnovTopology).mp hreg hclosed zero_notMem_smirnovSequence
  rw [Filter.disjoint_iff] at hdisj_nhds
  obtain ⟨W₂, hW₂, W₁, hW₁, hdisjW⟩ := hdisj_nhds
  obtain ⟨V₂, hV₂, hAV₂, hV₂W₂⟩ := (@mem_nhdsSet_iff_exists ℝ smirnovTopology _ _).mp hW₂
  obtain ⟨V₁, hV₁W₁, hV₁, h0V₁⟩ := (@mem_nhds_iff ℝ smirnovTopology _ _).mp hW₁
  have hdisj : Disjoint V₁ V₂ := hdisjW.symm.mono hV₁W₁ hV₂W₂
  obtain ⟨U₁, hU₁, B₁, hB₁, rfl⟩ := isOpen_smirnovTopology_iff.mp hV₁
  obtain ⟨U₂, hU₂, B₂, hB₂, rfl⟩ := isOpen_smirnovTopology_iff.mp hV₂
  obtain ⟨δ, hδ, hball₁⟩ := Metric.isOpen_iff.mp hU₁ 0 h0V₁.1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let a : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have haA : a ∈ smirnovSequence := ⟨n, rfl⟩
  have haU₁ : a ∈ U₁ := by
    apply hball₁
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact hn
  have haU₂ : a ∈ U₂ := (hAV₂ haA).1
  obtain ⟨ε, hε, hball₁₂⟩ := Metric.isOpen_iff.mp (hU₁.inter hU₂) a ⟨haU₁, haU₂⟩
  have hlt : a - ε < a + ε := by linarith
  have hunc : ¬(Set.Ioo (a - ε) (a + ε)).Countable := by
    intro hcnt
    have hle := hcnt.le_aleph0
    rw [Cardinal.mk_Ioo_real hlt] at hle
    exact not_le.mpr Cardinal.aleph0_lt_continuum hle
  have hex : (Set.Ioo (a - ε) (a + ε) \ smirnovSequence).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    rw [Set.sdiff_eq_empty] at hemp
    exact hunc (countable_smirnovSequence.mono hemp)
  obtain ⟨z, hz_Ioo, hz_notA⟩ := hex
  have hzU₁₂ : z ∈ U₁ ∩ U₂ := by
    apply hball₁₂
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz_Ioo.1], by linarith [hz_Ioo.2]⟩
  exact disjoint_left.mp hdisj
    ⟨hzU₁₂.1, fun hzB₁ ↦ hz_notA (hB₁ hzB₁)⟩
    ⟨hzU₁₂.2, fun hzB₂ ↦ hz_notA (hB₂ hzB₂)⟩

end SmirnovExample

section RemarkAndProp48

variable {X : Type*}

/-- **Section 4 Remark (`main.tex:382-383`)**: If `σ` and `ν` are both admissible extensions of `τ`,
then `ν` and `σ` are $\pi$-compatible and their common coarsening `σ ⊔ ν` is finer than `τ`
(`σ ⊔ ν ≤ τ`). -/
theorem piCompatible_and_sup_le_of_admissibleExtension {τ σ ν : TopologicalSpace X}
    (hσ : TopologicalSpace.IsAdmissibleExtension σ τ)
    (hν : TopologicalSpace.IsAdmissibleExtension ν τ) :
    TopologicalSpace.PiCompatible ν σ ∧ σ ⊔ ν ≤ τ :=
  hσ.piCompatible_of_common hν

/-- **Proposition 4.8(a)**: If `ν` is finer than `σ` (`ν ≤ σ`) and both
`σ` and `ν` are admissible extensions of `τ`, then `ν` is an admissible extension of `σ`. -/
theorem admissibleExtension_of_le {τ σ ν : TopologicalSpace X}
    (hνσ : ν ≤ σ) (hσ : TopologicalSpace.IsAdmissibleExtension σ τ)
    (hν : TopologicalSpace.IsAdmissibleExtension ν τ) :
    TopologicalSpace.IsAdmissibleExtension ν σ :=
  TopologicalSpace.IsAdmissibleExtension.of_le hνσ hσ hν

/-- **Proposition 4.8(b)**: Any intermediate topology `σ` between `τ` and
an admissible extension `ν` of `τ` (`ν ≤ σ` and `σ ≤ τ`) is also an admissible extension of `τ`. -/
theorem admissibleExtension_mono_right {τ σ ν : TopologicalSpace X}
    (hνσ : ν ≤ σ) (hστ : σ ≤ τ) (hν : TopologicalSpace.IsAdmissibleExtension ν τ) :
    TopologicalSpace.IsAdmissibleExtension σ τ :=
  TopologicalSpace.IsAdmissibleExtension.mono_right hνσ hστ hν

end RemarkAndProp48

end Papers.arxiv_2308_12799
