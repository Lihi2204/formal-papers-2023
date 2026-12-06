module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Ciszewski, Jakob Söhl, Ton Leenen,
   Bart van Trigt, Geurt Jongbloed, "Testing for no effect in regression problems: a permutation
   approach", arXiv:2305.02685 (v1), https://arxiv.org/abs/2305.02685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Regression Model and Null Hypothesis of No Effect

Formalizes the regression setup and null hypothesis of Section 2.1–2.2 (`main.tex`,
lines 139–276, Eq. (1)) of Ciszewski, Söhl, Leenen, van Trigt, and
Jongbloed (`arXiv:2305.02685v1`):

- For a predictor space $\mathcal{X}$, response $Y : \Omega \to \mathbb{R}$, and function class
  $\mathcal{F} \subseteq (\mathcal{X} \to \mathbb{R})$, `evalFamily` packages the family
  $(f(x))_{f \in \mathcal{F}} \in \mathbb{R}^{\mathcal{F}}$, and `RegressionNullHypothesis`
  formalizes Eq. (1):
  $$H_0 : Y \perp (f(X))_{f \in \mathcal{F}}.$$
- `regressionNullHypothesis_iff_forall_finTuple`: equivalence between $H_0$ and independence of
  $Y$ from all finite tuples $(f_1(X), \dots, f_k(X))$ via Dynkin's $\pi$-$\lambda$ theorem.
- `regressionNullHypothesis_union_const`: adjoining all constant functions to $\mathcal{F}$
  preserves $H_0$.
- `RegressionNullHypothesis.of_indepFun` and
  `regressionNullHypothesis_iff_indepFun_of_comap_eq`: relation between full independence
  $Y \perp X$ and model-relative independence $H_0$.
- `indepFun_evalFamily_of_indepFun` and `condExp_regression_eq_ae`: regression decomposition
  $Y = f(X) + \epsilon$ with centered noise $\epsilon \perp X$ and conditional expectation
  $\mathbb{E}[Y \mid X] = f(X)$.

## Source correspondence

- `main.tex` (`arXiv:2305.02685v1`):
  - Section 2.1: `indepFun_evalFamily_of_indepFun`,
    `condExp_regression_eq_ae`, `regressionNullHypothesis_of_const_add_noise`.
  - Section 2.2, Eq. (1): `evalFamily`, `RegressionNullHypothesis`,
    `regressionNullHypothesis_iff_forall_finTuple`, `regressionNullHypothesis_union_const`,
    `RegressionNullHypothesis.of_indepFun`,
    `regressionNullHypothesis_iff_indepFun_of_comap_eq`.

## Formalization Notes

None for the definitions and statements in this module. See `README.md#formalization-notes` for
the conditioning discrepancy in Propositions 1 and 2 (`PermutationInvariance.lean`).
-/

public section

namespace Papers.arxiv_2305_02685

open MeasureTheory ProbabilityTheory

section FamilyEvaluation

variable {𝒳 : Type*}

/-- Evaluation map sending a predictor point $x \in \mathcal{X}$ to the indexed family
$(f(x))_{f \in \mathcal{F}} \in \mathbb{R}^{\mathcal{F}}$. -/
@[expose, nolint defsWithUnderscore] def evalFamily (ℱ : Set (𝒳 → ℝ)) (x : 𝒳) (f : ℱ) : ℝ :=
  f.1 x

lemma evalFamily_def (ℱ : Set (𝒳 → ℝ)) (x : 𝒳) :
    evalFamily ℱ x = fun f : ℱ ↦ f.1 x :=
  rfl

@[simp, grind =]
lemma evalFamily_apply (ℱ : Set (𝒳 → ℝ)) (x : 𝒳) (f : ℱ) :
    evalFamily ℱ x f = f.1 x :=
  rfl

/-- Finite-tuple evaluation sending $x \in \mathcal{X}$ to $(f_1(x), \dots, f_k(x)) \in
\mathbb{R}^k$ for a $k$-tuple $f : \mathrm{Fin}\,k \to \mathcal{F}$. -/
@[expose, nolint defsWithUnderscore]
def evalFinTuple (ℱ : Set (𝒳 → ℝ)) {k : ℕ} (fs : Fin k → ℱ) (x : 𝒳) (i : Fin k) : ℝ :=
  (fs i).1 x

lemma evalFinTuple_def (ℱ : Set (𝒳 → ℝ)) {k : ℕ} (fs : Fin k → ℱ) (x : 𝒳) :
    evalFinTuple ℱ fs x = fun i : Fin k ↦ (fs i).1 x :=
  rfl

@[simp, grind =]
lemma evalFinTuple_apply (ℱ : Set (𝒳 → ℝ)) {k : ℕ} (fs : Fin k → ℱ) (x : 𝒳) (i : Fin k) :
    evalFinTuple ℱ fs x i = (fs i).1 x :=
  rfl

/-- Set of all constant functions $\mathcal{X} \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] def constFunctions (𝒳 : Type*) : Set (𝒳 → ℝ) :=
  {g | ∃ c : ℝ, g = fun _ ↦ c}

lemma constFunctions_def :
    constFunctions 𝒳 = {g : 𝒳 → ℝ | ∃ c : ℝ, g = fun _ ↦ c} :=
  rfl

@[simp, grind =]
lemma mem_constFunctions_iff {g : 𝒳 → ℝ} :
    g ∈ constFunctions 𝒳 ↔ ∃ c : ℝ, g = fun _ ↦ c :=
  Iff.rfl

/-- Measurability of $\omega \mapsto (f(X(\omega)))_{f \in \mathcal{F}}$ when each $f \circ X$
is measurable. -/
theorem measurable_evalFamily_comp {Ω : Type*} [MeasurableSpace Ω] (ℱ : Set (𝒳 → ℝ))
    (X : Ω → 𝒳) (hX : ∀ f ∈ ℱ, Measurable (fun ω ↦ f (X ω))) :
    Measurable (fun ω ↦ evalFamily ℱ (X ω)) :=
  measurable_pi_iff.2 fun f : ℱ ↦ hX f.1 f.2

/-- Measurability of $\omega \mapsto (f_1(X(\omega)), \dots, f_k(X(\omega)))$ when each
$f \circ X$ is measurable. -/
theorem measurable_evalFinTuple_comp {Ω : Type*} [MeasurableSpace Ω] (ℱ : Set (𝒳 → ℝ))
    {k : ℕ} (fs : Fin k → ℱ) (X : Ω → 𝒳) (hX : ∀ f ∈ ℱ, Measurable (fun ω ↦ f (X ω))) :
    Measurable (fun ω ↦ evalFinTuple ℱ fs (X ω)) :=
  measurable_pi_iff.2 fun i : Fin k ↦ hX (fs i).1 (fs i).2

end FamilyEvaluation

section NullHypothesis

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- Null hypothesis $H_0$ of no effect for function class $\mathcal{F}$ (Eq. (1)
of `arXiv:2305.02685v1`): $Y$ is independent of the indexed family $(f(X))_{f \in \mathcal{F}}$. -/
@[expose, nolint defsWithUnderscore]
def RegressionNullHypothesis (ℱ : Set (𝒳 → ℝ)) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  IndepFun Y (fun ω ↦ evalFamily ℱ (X ω)) μ

lemma regressionNullHypothesis_def (ℱ : Set (𝒳 → ℝ)) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    RegressionNullHypothesis ℱ X Y μ =
      IndepFun Y (fun ω ↦ evalFamily ℱ (X ω)) μ :=
  rfl

@[simp, grind =]
lemma regressionNullHypothesis_iff (ℱ : Set (𝒳 → ℝ)) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (μ : Measure Ω) :
    RegressionNullHypothesis ℱ X Y μ ↔
      IndepFun Y (fun ω ↦ evalFamily ℱ (X ω)) μ :=
  Iff.rfl

/-- Symmetry of $H_0$: $(f(X))_{f \in \mathcal{F}}$ is independent of $Y$. -/
theorem RegressionNullHypothesis.symm {ℱ : Set (𝒳 → ℝ)} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {μ : Measure Ω} (h : RegressionNullHypothesis ℱ X Y μ) :
    IndepFun (fun ω ↦ evalFamily ℱ (X ω)) Y μ :=
  IndepFun.symm h

/-- Under $H_0$, $Y$ is independent of $f(X)$ for every individual function $f \in \mathcal{F}$. -/
theorem RegressionNullHypothesis.indepFun_eval {ℱ : Set (𝒳 → ℝ)} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {μ : Measure Ω} (h : RegressionNullHypothesis ℱ X Y μ) {f : 𝒳 → ℝ} (hf : f ∈ ℱ) :
    IndepFun Y (fun ω ↦ f (X ω)) μ :=
  h.comp measurable_id (measurable_pi_apply (⟨f, hf⟩ : ℱ))

/-- Under $H_0$, $Y$ is independent of every finite tuple $(f_1(X), \dots, f_k(X))$ with
$f_1, \dots, f_k \in \mathcal{F}$. -/
theorem RegressionNullHypothesis.indepFun_finTuple {ℱ : Set (𝒳 → ℝ)} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {μ : Measure Ω} (h : RegressionNullHypothesis ℱ X Y μ) {k : ℕ} (fs : Fin k → ℱ) :
    IndepFun Y (fun ω ↦ evalFinTuple ℱ fs (X ω)) μ := by
  have hproj : Measurable (fun (z : ℱ → ℝ) (i : Fin k) ↦ z (fs i)) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (fs i)
  exact h.comp measurable_id hproj

/-- Antitonicity of $H_0$ in the function class: if $\mathcal{H} \subseteq \mathcal{F}$ and $H_0$
holds for $\mathcal{F}$, then $H_0$ holds for $\mathcal{H}$. -/
theorem RegressionNullHypothesis.mono {ℋ ℱ : Set (𝒳 → ℝ)} (hsub : ℋ ⊆ ℱ) {X : Ω → 𝒳}
    {Y : Ω → ℝ} {μ : Measure Ω} (h : RegressionNullHypothesis ℱ X Y μ) :
    RegressionNullHypothesis ℋ X Y μ := by
  have hproj : Measurable (fun (z : ℱ → ℝ) (f : ℋ) ↦ z ⟨f.1, hsub f.2⟩) :=
    measurable_pi_iff.2 fun f : ℋ ↦ measurable_pi_apply (⟨f.1, hsub f.2⟩ : ℱ)
  exact h.comp measurable_id hproj

/-- Full independence $Y \perp X$ implies $H_0$ for any class $\mathcal{F}$ of measurable
functions. -/
theorem RegressionNullHypothesis.of_indepFun [MeasurableSpace 𝒳] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {X : Ω → 𝒳} {Y : Ω → ℝ} {μ : Measure Ω}
    (hXY : IndepFun Y X μ) :
    RegressionNullHypothesis ℱ X Y μ := by
  have heval : Measurable (fun x : 𝒳 ↦ evalFamily ℱ x) :=
    measurable_pi_iff.2 fun f : ℱ ↦ hℱ f.1 f.2
  exact hXY.comp measurable_id heval

/-- When $(f(X))_{f \in \mathcal{F}}$ generates the same $\sigma$-algebra as $X$, the null
hypothesis $H_0$ is equivalent to full independence $Y \perp X$. -/
theorem regressionNullHypothesis_iff_indepFun_of_comap_eq [MeasurableSpace 𝒳] {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ f ∈ ℱ, Measurable f) {X : Ω → 𝒳} {Y : Ω → ℝ} {μ : Measure Ω}
    (hcomap : MeasurableSpace.comap (fun ω ↦ evalFamily ℱ (X ω)) inferInstance =
      MeasurableSpace.comap X inferInstance) :
    RegressionNullHypothesis ℱ X Y μ ↔ IndepFun Y X μ := by
  refine ⟨fun h ↦ ?_, RegressionNullHypothesis.of_indepFun hℱ⟩
  rw [IndepFun_iff_Indep, ← hcomap]
  exact h

omit [MeasurableSpace Ω] in
private lemma comap_evalFinset_le_comap_evalFinTuple (ℱ : Set (𝒳 → ℝ)) (X : Ω → 𝒳)
    (s : Finset ℱ) :
    MeasurableSpace.comap (fun ω (f : s) ↦ f.1.1 (X ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω (i : Fin s.card) ↦ (s.equivFin.symm i).1.1 (X ω))
        inferInstance := by
  let g : (Fin s.card → ℝ) → (s → ℝ) := fun z f ↦ z (s.equivFin f)
  have hg : Measurable g := measurable_pi_iff.2 fun f ↦ measurable_pi_apply (s.equivFin f)
  have hcomp : (fun ω (f : s) ↦ f.1.1 (X ω)) =
      g ∘ (fun ω (i : Fin s.card) ↦ (s.equivFin.symm i).1.1 (X ω)) := by
    ext ω f
    simp [g]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

omit [MeasurableSpace Ω] in
private lemma comap_evalFamily_eq_iSup_finset (ℱ : Set (𝒳 → ℝ)) (X : Ω → 𝒳) :
    MeasurableSpace.comap (fun ω ↦ evalFamily ℱ (X ω)) inferInstance =
      ⨆ s : Finset ℱ, MeasurableSpace.comap (fun ω (f : s) ↦ f.1.1 (X ω)) inferInstance := by
  apply le_antisymm
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun f ↦ ?_
    rw [MeasurableSpace.comap_comp]
    let πf : (({f} : Finset ℱ) → ℝ) → ℝ := fun z ↦ z ⟨f, Finset.mem_singleton_self f⟩
    have hπf : Measurable πf := measurable_pi_apply _
    have hcomp : (Function.eval f ∘ fun ω ↦ evalFamily ℱ (X ω)) =
        πf ∘ (fun ω (g : ({f} : Finset ℱ)) ↦ g.1.1 (X ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hπf.comap_le).trans
      (le_iSup (fun s : Finset ℱ ↦
        MeasurableSpace.comap (fun ω (g : s) ↦ g.1.1 (X ω)) inferInstance) {f})
  · refine iSup_le fun s ↦ ?_
    let ρ : (ℱ → ℝ) → (s → ℝ) := fun z f ↦ z f.1
    have hρ : Measurable ρ := measurable_pi_iff.2 fun f ↦ measurable_pi_apply f.1
    have hcomp : (fun ω (f : s) ↦ f.1.1 (X ω)) = ρ ∘ (fun ω ↦ evalFamily ℱ (X ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hρ.comap_le

/-- Finite-dimensional characterization of $H_0$: $Y$ is independent of $(f(X))_{f \in \mathcal{F}}$
if and only if $Y$ is independent of every finite tuple $(f_1(X), \dots, f_k(X))$ with
$f_1, \dots, f_k \in \mathcal{F}$. -/
theorem regressionNullHypothesis_iff_forall_finTuple {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Set (𝒳 → ℝ)} {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hX : ∀ f ∈ ℱ, Measurable (fun ω ↦ f (X ω))) (hY : Measurable Y) :
    RegressionNullHypothesis ℱ X Y μ ↔
      ∀ (k : ℕ) (fs : Fin k → ℱ), IndepFun Y (fun ω ↦ evalFinTuple ℱ fs (X ω)) μ := by
  classical
  refine ⟨fun h _ fs ↦ h.indepFun_finTuple fs, fun hfin ↦ ?_⟩
  rw [regressionNullHypothesis_iff, IndepFun_iff_Indep]
  refine Indep.symm ?_
  rw [comap_evalFamily_eq_iSup_finset]
  let m : Finset ℱ → MeasurableSpace Ω :=
    fun s ↦ MeasurableSpace.comap (fun ω (f : s) ↦ f.1.1 (X ω)) inferInstance
  have hm_le : ∀ s : Finset ℱ, m s ≤ ‹MeasurableSpace Ω› := fun s ↦
    (measurable_pi_iff.2 fun f : s ↦ hX f.1.1 f.1.2).comap_le
  have hm_dir : Directed (· ≤ ·) m := by
    intro s₁ s₂
    refine ⟨s₁ ∪ s₂, ?_, ?_⟩
    · let r₁ : ((s₁ ∪ s₂ : Finset ℱ) → ℝ) → (s₁ → ℝ) :=
        fun z f ↦ z ⟨f.1, Finset.mem_union_left s₂ f.2⟩
      have hr₁ : Measurable r₁ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
      have hcomp : (fun ω (f : s₁) ↦ f.1.1 (X ω)) =
          r₁ ∘ (fun ω (f : (s₁ ∪ s₂ : Finset ℱ)) ↦ f.1.1 (X ω)) := rfl
      dsimp [m]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hr₁.comap_le
    · let r₂ : ((s₁ ∪ s₂ : Finset ℱ) → ℝ) → (s₂ → ℝ) :=
        fun z f ↦ z ⟨f.1, Finset.mem_union_right s₁ f.2⟩
      have hr₂ : Measurable r₂ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
      have hcomp : (fun ω (f : s₂) ↦ f.1.1 (X ω)) =
          r₂ ∘ (fun ω (f : (s₁ ∪ s₂ : Finset ℱ)) ↦ f.1.1 (X ω)) := rfl
      dsimp [m]
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hr₂.comap_le
  refine indep_iSup_of_directed_le (fun s : Finset ℱ ↦ ?_) hm_le hY.comap_le hm_dir
  exact Indep.symm (indep_of_indep_of_le_right (hfin s.card (fun i ↦ s.equivFin.symm i))
    (comap_evalFinset_le_comap_evalFinTuple ℱ X s))

/-- Adjoining all constant functions to $\mathcal{F}$ does not affect the null hypothesis $H_0$
(Section 2.2 of `arXiv:2305.02685v1`). -/
theorem regressionNullHypothesis_union_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Set (𝒳 → ℝ)} {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hX : ∀ f ∈ ℱ, Measurable (fun ω ↦ f (X ω))) (hY : Measurable Y) :
    RegressionNullHypothesis (ℱ ∪ constFunctions 𝒳) X Y μ ↔
      RegressionNullHypothesis ℱ X Y μ := by
  classical
  have hX' : ∀ f ∈ ℱ ∪ constFunctions 𝒳, Measurable (fun ω ↦ f (X ω)) := by
    rintro f (hf | ⟨c, rfl⟩)
    · exact hX f hf
    · exact measurable_const
  refine ⟨fun h ↦ h.mono Set.subset_union_left, fun h ↦ ?_⟩
  rw [regressionNullHypothesis_iff_forall_finTuple hX' hY]
  intro k fs
  let idx := {i : Fin k // (fs i).1 ∈ ℱ}
  let fsℱ : Fin (Fintype.card idx) → ℱ := fun j ↦
    let i := (Fintype.equivFin idx).symm j
    ⟨(fs i.1).1, i.2⟩
  have hbase : IndepFun Y (fun ω ↦ evalFinTuple ℱ fsℱ (X ω)) μ :=
    h.indepFun_finTuple fsℱ
  have hconst : ∀ i : Fin k, (fs i).1 ∉ ℱ → ∃ c : ℝ, (fs i).1 = fun _ ↦ c := fun i hi ↦ by
    rcases (fs i).2 with hmem | ⟨c, hc⟩
    · exact absurd hmem hi
    · exact ⟨c, hc⟩
  choose c_of hc_of using hconst
  let lift : (Fin (Fintype.card idx) → ℝ) → (Fin k → ℝ) := fun z i ↦
    if hi : (fs i).1 ∈ ℱ then z (Fintype.equivFin idx ⟨i, hi⟩) else c_of i hi
  have hlift : Measurable lift := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    dsimp [lift]
    split_ifs with hi
    · exact measurable_pi_apply _
    · exact measurable_const
  have hcomp : (fun ω ↦ evalFinTuple (ℱ ∪ constFunctions 𝒳) fs (X ω)) =
      lift ∘ (fun ω ↦ evalFinTuple ℱ fsℱ (X ω)) := by
    ext ω i
    simp only [evalFinTuple_apply, Function.comp_apply, lift]
    split_ifs with hi
    · simp [fsℱ]
    · exact congrFun (hc_of i hi) (X ω)
  rw [hcomp]
  exact hbase.comp measurable_id hlift

/-- Adjoining a single constant function $x \mapsto c$ to $\mathcal{F}$ does not affect $H_0$. -/
theorem regressionNullHypothesis_insert_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Set (𝒳 → ℝ)} {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hX : ∀ f ∈ ℱ, Measurable (fun ω ↦ f (X ω))) (hY : Measurable Y) (c : ℝ) :
    RegressionNullHypothesis (insert (fun _ : 𝒳 ↦ c) ℱ) X Y μ ↔
      RegressionNullHypothesis ℱ X Y μ := by
  refine ⟨fun h ↦ h.mono (Set.subset_insert _ _), fun h ↦ ?_⟩
  have hunion : insert (fun _ : 𝒳 ↦ c) ℱ ⊆ ℱ ∪ constFunctions 𝒳 := by
    intro g hg
    rcases hg with rfl | hg
    · exact Or.inr ⟨c, rfl⟩
    · exact Or.inl hg
  exact ((regressionNullHypothesis_union_const hX hY).mpr h).mono hunion

end NullHypothesis

section RegressionModel

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- In the regression model $Y = f(X) + \epsilon$ (Section 2.1 of `arXiv:2305.02685v1`), if the
noise $\epsilon$ is independent of $X$, then $\epsilon$ is also independent of $(g(X))_{g \in
\mathcal{F}}$ for any class $\mathcal{F}$ of measurable functions. -/
theorem indepFun_evalFamily_of_indepFun {ℱ : Set (𝒳 → ℝ)} (hℱ : ∀ g ∈ ℱ, Measurable g)
    {X : Ω → 𝒳} {ε : Ω → ℝ} {μ : Measure Ω} (hεX : IndepFun ε X μ) :
    IndepFun ε (fun ω ↦ evalFamily ℱ (X ω)) μ := by
  have heval : Measurable (fun x : 𝒳 ↦ evalFamily ℱ x) :=
    measurable_pi_iff.2 fun g : ℱ ↦ hℱ g.1 g.2
  exact hεX.comp measurable_id heval

/-- In the regression model $Y = f(X) + \epsilon$ with centered integrable measurable noise
$\epsilon$ ($\mathbb{E}[\epsilon] = 0$) independent of $X$, the conditional expectation
$\mathbb{E}[Y \mid X]$ equals $f(X)$ almost surely. -/
theorem condExp_regression_eq_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {f : 𝒳 → ℝ} (hf : Measurable f)
    (hfX_int : Integrable (fun ω ↦ f (X ω)) μ) {ε : Ω → ℝ} (hε : Measurable ε)
    (hε_int : Integrable ε μ) (hε_mean : ∫ ω, ε ω ∂μ = 0) (hεX : IndepFun ε X μ) :
    μ[(fun ω ↦ f (X ω) + ε ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      (fun ω ↦ f (X ω)) := by
  have hm : MeasurableSpace.comap X inferInstance ≤ ‹MeasurableSpace Ω› := hX.comap_le
  have hfX_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω ↦ f (X ω)) :=
    (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hε_sm : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] ε :=
    (Measurable.of_comap_le le_rfl).stronglyMeasurable
  have hε_ce : μ[ε | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    have hind := condExp_indep_eq hε.comap_le hm hε_sm hεX
    simpa [hε_mean] using hind
  refine (condExp_add hfX_int hε_int (MeasurableSpace.comap X inferInstance)).trans ?_
  rw [condExp_of_stronglyMeasurable hm hfX_sm hfX_int]
  filter_upwards [hε_ce] with ω hω
  simp [hω]

/-- When the true regression function is constant ($Y = c + \epsilon$ with $\epsilon \perp X$),
$H_0$ holds for every measurable class $\mathcal{F}$. -/
theorem regressionNullHypothesis_of_const_add_noise {ℱ : Set (𝒳 → ℝ)}
    (hℱ : ∀ g ∈ ℱ, Measurable g) {X : Ω → 𝒳} {ε : Ω → ℝ} {μ : Measure Ω}
    (c : ℝ) (hεX : IndepFun ε X μ) :
    RegressionNullHypothesis ℱ X (fun ω ↦ c + ε ω) μ := by
  have hY : (fun ω ↦ c + ε ω) = (fun t : ℝ ↦ c + t) ∘ ε := rfl
  have heval : Measurable (fun x : 𝒳 ↦ evalFamily ℱ x) :=
    measurable_pi_iff.2 fun g : ℱ ↦ hℱ g.1 g.2
  rw [regressionNullHypothesis_iff, hY]
  exact hεX.comp (measurable_const.add measurable_id) heval

end RegressionModel

end Papers.arxiv_2305_02685
