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
public import PaperLib.Topology.Order.SorgenfreyLine
public import PaperLib.Topology.Sets.IdealTopology
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Almost Topological Groups (`arXiv:2308.12799`, Section 5.3)

This module formalizes Section 5.3 of Vitalij A. Chatyrko, *"On $\pi$-compatible topologies and
their special cases"* (`arXiv:2308.12799v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_12799.IsParatopologicalGroup`,
  `Papers.arxiv_2308_12799.IsSemitopologicalGroup`,
  `Papers.arxiv_2308_12799.IsParatopologicalGroup.isSemitopologicalGroup`:
  paratopological and semitopological groups and the implication from paratopological to
  semitopological.
- `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure`,
  `Papers.arxiv_2308_12799.IsAlmostTopologicalGroup`,
  `Papers.arxiv_2308_12799.AlmostTopologicalAddGroupStructure`:
  Definition 5.11 and its additive/multiplicative bridge.
- `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.isAdmissibleExtension_of_not_discrete`,
  `Papers.arxiv_2308_12799.discrete_almostTopologicalGroup_not_admissible_counterexample`:
  admissible extension property in the non-discrete case and an explicit discrete counterexample.
- `Papers.arxiv_2308_12799.AlmostTopologicalGroupStructure.gamma_finest_t2_group`:
  Proposition 5.12 showing that $\gamma$ is the finest Hausdorff topological group topology
  weaker than $\tau$ when $(G, \tau)$ is non-discrete.
- `Papers.arxiv_2308_12799.sorgenfreyAlmostTopologicalGroupStructure`,
  `Papers.arxiv_2308_12799.sorgenfrey_euclidean_finest_t2_group`:
  Remark 5.13 on the Sorgenfrey line and the Euclidean topology.
- `Papers.arxiv_2308_12799.hattoriTopologyOnReal`,
  `Papers.arxiv_2308_12799.not_isSemitopologicalGroup_hattoriTopologyOnReal`,
  `Papers.arxiv_2308_12799.alphaTopologyOnReal`,
  `Papers.arxiv_2308_12799.alphaTopologyOnReal_isSemitopologicalGroup`,
  `Papers.arxiv_2308_12799.alphaTopologyOnReal_not_isParatopologicalGroup`:
  Remark 5.14(a)–(b) separating Hattori spaces, semitopological groups, and paratopological
  groups on $\mathbb{R}$.
- `Papers.arxiv_2308_12799.halfDisk`, `Papers.arxiv_2308_12799.halfDiskTopology`,
  `Papers.arxiv_2308_12799.halfDiskAlmostTopologicalGroupStructure`,
  `Papers.arxiv_2308_12799.t2Space_halfDiskTopology`,
  `Papers.arxiv_2308_12799.not_regularSpace_halfDiskTopology`:
  Example 5.15 constructing a Hausdorff non-regular almost topological group
  on $\mathbb{R}^2$.

## Source correspondence

- Paper: Vitalij A. Chatyrko, *"On $\pi$-compatible topologies and their special cases"*,
  `arXiv:2308.12799v1`, Section 5.3.
- Section 5.3 group definitions (`main.tex:527-529`): `IsParatopologicalGroup`,
  `IsSemitopologicalGroup`, `IsParatopologicalGroup.isSemitopologicalGroup`.
- Definition 5.11 (`\label{def_almost}`, `main.tex:534-540`) & admissibility note
  (`main.tex:545`): `AlmostTopologicalGroupStructure`, `IsAlmostTopologicalGroup`,
  `AlmostTopologicalAddGroupStructure`,
  `AlmostTopologicalGroupStructure.isAdmissibleExtension_of_not_discrete`,
  `discrete_almostTopologicalGroup_not_admissible_counterexample`.
- Proposition 5.12 (`main.tex:548-549`):
  `AlmostTopologicalGroupStructure.gamma_finest_t2_group`.
- Remark 5.13 (`main.tex:552-554`): `sorgenfreyAlmostTopologicalGroupStructure`,
  `sorgenfrey_euclidean_finest_t2_group`.
- Remark 5.14(a)–(b) (`main.tex:556-574`): `hattoriTopologyOnReal`,
  `not_isSemitopologicalGroup_hattoriTopologyOnReal`, `alphaTopologyOnReal`,
  `alphaTopologyOnReal_isSemitopologicalGroup`,
  `alphaTopologyOnReal_not_isParatopologicalGroup`.
- Example 5.15 (`\label{example}`, `main.tex:576-579`): `halfDisk`, `halfDiskTopology`,
  `halfDiskAlmostTopologicalGroupStructure`, `t2Space_halfDiskTopology`,
  `not_regularSpace_halfDiskTopology`.

## Formalization Notes

- `main.tex:545` omits the non-discreteness condition on $(G, \tau)$ needed for $\tau$ to be an
  admissible extension of $\gamma$ (witnessed by
  `discrete_almostTopologicalGroup_not_admissible_counterexample` and repaired by
  `AlmostTopologicalGroupStructure.isAdmissibleExtension_of_not_discrete`; see
  `README.md#formalization-notes`).
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2308_12799

section Helpers

private lemma cont_mul {α M : Type*} (tα : TopologicalSpace α) (tM : TopologicalSpace M)
    [Mul M] (hm : @ContinuousMul M tM _) {f g : α → M} (hf : @Continuous α M tα tM f)
    (hg : @Continuous α M tα tM g) :
    @Continuous α M tα tM (fun x ↦ f x * g x) := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace M := tM
  exact hf.mul hg

private lemma cont_inv {α G : Type*} (tα : TopologicalSpace α) (tG : TopologicalSpace G)
    [Group G] (hg : @IsTopologicalGroup G tG _) {f : α → G} (hf : @Continuous α G tα tG f) :
    @Continuous α G tα tG (fun x ↦ (f x)⁻¹) := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace G := tG
  exact hf.inv

private lemma isOpen_preimage {α β : Type*} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    {f : α → β} (hf : @Continuous α β tα tβ f) {s : Set β} (hs : @IsOpen β tβ s) :
    @IsOpen α tα (f ⁻¹' s) := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace β := tβ
  exact hs.preimage hf

private lemma isOpen_mem_nhds {α : Type*} (tα : TopologicalSpace α) {s : Set α}
    (hs : @IsOpen α tα s) {a : α} (ha : a ∈ s) :
    s ∈ @nhds α tα a := by
  let _ : TopologicalSpace α := tα
  exact hs.mem_nhds ha

private lemma cont_preimage_mem_nhds {α β : Type*} (tα : TopologicalSpace α)
    (tβ : TopologicalSpace β) {f : α → β} (hf : @Continuous α β tα tβ f) {a : α} {s : Set β}
    (hs : s ∈ @nhds β tβ (f a)) :
    f ⁻¹' s ∈ @nhds α tα a := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace β := tβ
  exact hf.continuousAt.preimage_mem_nhds hs

private lemma cont_induced_dom_of {α β : Type*} (tβ : TopologicalSpace β) (f : α → β) :
    @Continuous α β (TopologicalSpace.induced f tβ) tβ f := by
  let _ : TopologicalSpace β := tβ
  exact continuous_induced_dom

private lemma cont_induced_rng_of {α β γ : Type*} (tα : TopologicalSpace α)
    (tγ : TopologicalSpace γ) {g : β → γ} {f : α → β}
    (h : @Continuous α γ tα tγ (g ∘ f)) :
    @Continuous α β tα (TopologicalSpace.induced g tγ) f := by
  let _ : TopologicalSpace α := tα
  let _ : TopologicalSpace γ := tγ
  exact continuous_induced_rng.mpr h

end Helpers

/-! ### Paratopological, semitopological, and almost topological groups (Section 5.3) -/

section Definitions

/-- A group `(G, τ)` is a *paratopological group* if multiplication is jointly continuous. -/
abbrev IsParatopologicalGroup (G : Type*) [Group G] (τ : TopologicalSpace G) : Prop :=
  @ContinuousMul G τ _

/-- A group `(G, τ)` is a *semitopological group* if left and right translations are continuous. -/
@[expose] def IsSemitopologicalGroup (G : Type*) [Group G] (τ : TopologicalSpace G) : Prop :=
  (∀ a : G, @Continuous G G τ τ (fun x ↦ a * x)) ∧
    (∀ a : G, @Continuous G G τ τ (fun x ↦ x * a))

/-- Definitional unfolding of `IsSemitopologicalGroup`. -/
theorem isSemitopologicalGroup_def (G : Type*) [Group G] (τ : TopologicalSpace G) :
    IsSemitopologicalGroup G τ =
      ((∀ a : G, @Continuous G G τ τ (fun x ↦ a * x)) ∧
        (∀ a : G, @Continuous G G τ τ (fun x ↦ x * a))) := rfl

/-- Characterization of `IsSemitopologicalGroup`. -/
theorem isSemitopologicalGroup_iff {G : Type*} [Group G] {τ : TopologicalSpace G} :
    IsSemitopologicalGroup G τ ↔
      (∀ a : G, @Continuous G G τ τ (fun x ↦ a * x)) ∧
        (∀ a : G, @Continuous G G τ τ (fun x ↦ x * a)) := Iff.rfl

/-- Every paratopological group is a semitopological group. -/
theorem IsParatopologicalGroup.isSemitopologicalGroup {G : Type*} [Group G]
    {τ : TopologicalSpace G} (h : IsParatopologicalGroup G τ) :
    IsSemitopologicalGroup G τ :=
  ⟨fun a ↦ cont_mul τ τ h (@continuous_const G G τ τ a) (@continuous_id G τ),
    fun a ↦ cont_mul τ τ h (@continuous_id G τ) (@continuous_const G G τ τ a)⟩

/-- Every topological group is a paratopological group. -/
theorem isParatopologicalGroup_of_isTopologicalGroup {G : Type*} [Group G]
    {τ : TopologicalSpace G} (h : @IsTopologicalGroup G τ _) :
    IsParatopologicalGroup G τ :=
  @IsTopologicalGroup.toContinuousMul G τ _ h

/-- An *almost topological group structure* `(τ, γ, β₁)` on a group `G` (Definition 5.11):
`τ` is a paratopological group topology, `γ` is a Hausdorff topological group topology weaker than
`τ` (`τ ≤ γ`), and `β₁` is a neighborhood basis at `1` in `(G, τ)` such that `U \ {1}` is
`γ`-open for every `U ∈ β₁`. -/
structure AlmostTopologicalGroupStructure (G : Type*) [Group G] where
  /-- The finer paratopological group topology `τ`. -/
  tau : TopologicalSpace G
  /-- The coarser Hausdorff topological group topology `γ`. -/
  gamma : TopologicalSpace G
  /-- The local neighborhood basis at `1` in `(G, τ)`. -/
  betaOne : Set (Set G)
  /-- `(G, τ)` is a paratopological group. -/
  continuousMul_tau : @ContinuousMul G tau _
  /-- `(G, γ)` is a topological group. -/
  isTopologicalGroup_gamma : @IsTopologicalGroup G gamma _
  /-- `(G, γ)` is Hausdorff. -/
  t2Space_gamma : @T2Space G gamma
  /-- `γ` is weaker than `τ` (every `γ`-open set is `τ`-open). -/
  tau_le_gamma : tau ≤ gamma
  /-- `betaOne` is a neighborhood basis at `1` for `τ`. -/
  hasBasis_nhds_one : (@nhds G tau 1).HasBasis (· ∈ betaOne) id
  /-- Removing `1` from any basic neighborhood `U ∈ betaOne` yields a `γ`-open set. -/
  isOpen_gamma_sdiff_one : ∀ U ∈ betaOne, @IsOpen G gamma (U \ {1})

/-- Typeclass asserting that `(G, t)` admits an almost topological group structure `(t, γ, β₁)`. -/
class IsAlmostTopologicalGroup (G : Type*) [Group G] [t : TopologicalSpace G] : Prop where
  /-- Witnessing almost topological group structure whose `tau` field equals `t`. -/
  exists_structure : ∃ s : AlmostTopologicalGroupStructure G, s.tau = t

/-- Characterization of `IsAlmostTopologicalGroup`. -/
theorem isAlmostTopologicalGroup_iff (G : Type*) [Group G] [t : TopologicalSpace G] :
    IsAlmostTopologicalGroup G ↔ ∃ s : AlmostTopologicalGroupStructure G, s.tau = t :=
  ⟨fun h ↦ h.exists_structure, fun h ↦ ⟨h⟩⟩

/-- Every `AlmostTopologicalGroupStructure G` makes `(G, s.tau)` an almost topological group. -/
theorem AlmostTopologicalGroupStructure.isAlmostTopologicalGroup {G : Type*} [Group G]
    (s : AlmostTopologicalGroupStructure G) : @IsAlmostTopologicalGroup G _ s.tau :=
  @IsAlmostTopologicalGroup.mk G _ s.tau ⟨s, rfl⟩

/-- `(G, s.tau)` is a paratopological group. -/
theorem AlmostTopologicalGroupStructure.isParatopologicalGroup {G : Type*} [Group G]
    (s : AlmostTopologicalGroupStructure G) : IsParatopologicalGroup G s.tau :=
  s.continuousMul_tau

/-- `(G, s.tau)` is a semitopological group. -/
theorem AlmostTopologicalGroupStructure.isSemitopologicalGroup {G : Type*} [Group G]
    (s : AlmostTopologicalGroupStructure G) : IsSemitopologicalGroup G s.tau :=
  s.isParatopologicalGroup.isSemitopologicalGroup

/-- `(G, s.tau)` is Hausdorff since `s.tau ≤ s.gamma` and `(G, s.gamma)` is Hausdorff. -/
theorem AlmostTopologicalGroupStructure.t2Space_tau {G : Type*} [Group G]
    (s : AlmostTopologicalGroupStructure G) :
    @T2Space G s.tau := by
  rw [@t2Space_iff_disjoint_nhds G s.tau]
  intro x y hxy
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := @t2_separation G s.gamma s.t2Space_gamma x y hxy
  exact disjoint_of_disjoint_of_mem hdisj
    (isOpen_mem_nhds s.tau (s.tau_le_gamma U hU) hxU)
    (isOpen_mem_nhds s.tau (s.tau_le_gamma V hV) hyV)

/-- Additive counterpart of `AlmostTopologicalGroupStructure` on an `AddGroup G`, used to bridge
additive examples like `(ℝ, +)` and `(ℝ × ℝ, +)` into `Multiplicative G`. -/
structure AlmostTopologicalAddGroupStructure (G : Type*) [AddGroup G] where
  /-- The finer paratopological additive group topology `τ`. -/
  tau : TopologicalSpace G
  /-- The coarser Hausdorff topological additive group topology `γ`. -/
  gamma : TopologicalSpace G
  /-- The local neighborhood basis at `0` in `(G, τ)`. -/
  betaZero : Set (Set G)
  /-- `(G, τ)` has continuous addition. -/
  continuousAdd_tau : @ContinuousAdd G tau _
  /-- `(G, γ)` is a topological additive group. -/
  isTopologicalAddGroup_gamma : @IsTopologicalAddGroup G gamma _
  /-- `(G, γ)` is Hausdorff. -/
  t2Space_gamma : @T2Space G gamma
  /-- `γ` is weaker than `τ`. -/
  tau_le_gamma : tau ≤ gamma
  /-- `betaZero` is a neighborhood basis at `0` for `τ`. -/
  hasBasis_nhds_zero : (@nhds G tau 0).HasBasis (· ∈ betaZero) id
  /-- Removing `0` from any basic neighborhood `U ∈ betaZero` yields a `γ`-open set. -/
  isOpen_gamma_sdiff_zero : ∀ U ∈ betaZero, @IsOpen G gamma (U \ {0})

/-- Transport an `AlmostTopologicalAddGroupStructure G` along `Multiplicative` to an
`AlmostTopologicalGroupStructure (Multiplicative G)`. -/
def AlmostTopologicalAddGroupStructure.toMultiplicative {G : Type*} [AddGroup G]
    (s : AlmostTopologicalAddGroupStructure G) :
    AlmostTopologicalGroupStructure (Multiplicative G) where
  tau := s.tau
  gamma := s.gamma
  betaOne := s.betaZero
  continuousMul_tau :=
    @ContinuousMul.mk (Multiplicative G) s.tau _ s.continuousAdd_tau.continuous_add
  isTopologicalGroup_gamma :=
    @IsTopologicalGroup.mk (Multiplicative G) s.gamma _
      (@ContinuousMul.mk (Multiplicative G) s.gamma _
        s.isTopologicalAddGroup_gamma.toContinuousAdd.continuous_add)
      (@ContinuousInv.mk (Multiplicative G) s.gamma _
        s.isTopologicalAddGroup_gamma.toContinuousNeg.continuous_neg)
  t2Space_gamma := s.t2Space_gamma
  tau_le_gamma := s.tau_le_gamma
  hasBasis_nhds_one := s.hasBasis_nhds_zero
  isOpen_gamma_sdiff_one := s.isOpen_gamma_sdiff_zero

end Definitions

/-! ### Admissible extension property and Proposition 5.12 -/

section AdmissibilityAndFinest

variable {G : Type*} [Group G]

private lemma sepMul_of_continuousMul {τ : TopologicalSpace G} (h : @ContinuousMul G τ _) :
    @SeparatelyContinuousMul G τ _ := by
  let _ : TopologicalSpace G := τ
  infer_instance

/-- In a non-discrete almost topological group `(G, τ, γ, β₁)`, every basic neighborhood
`U ∈ β₁` contains a point distinct from `1`. -/
theorem AlmostTopologicalGroupStructure.sdiff_one_nonempty
    (s : AlmostTopologicalGroupStructure G) (hnd : ¬@DiscreteTopology G s.tau)
    {U : Set G} (hU : U ∈ s.betaOne) :
    (U \ {1}).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  have hU_nhds : U ∈ @nhds G s.tau 1 := s.hasBasis_nhds_one.mem_of_mem hU
  have h1_mem : (1 : G) ∈ U := @mem_of_mem_nhds G s.tau 1 U hU_nhds
  have hU_eq : U = {1} := Subset.antisymm hemp (singleton_subset_iff.mpr h1_mem)
  rw [hU_eq, @mem_nhds_iff G s.tau] at hU_nhds
  obtain ⟨V, hV_sub, hV_open, h1_V⟩ := hU_nhds
  have hV_eq : V = {1} := Subset.antisymm hV_sub (singleton_subset_iff.mpr h1_V)
  have h1_open : @IsOpen G s.tau ({1} : Set G) := hV_eq ▸ hV_open
  exact hnd (@discreteTopology_of_isOpen_singleton_one G s.tau _
    (sepMul_of_continuousMul s.continuousMul_tau) h1_open)

/-- For any non-discrete almost topological group `(G, τ, γ, β₁)`, `τ` is an admissible extension
of `γ` (`main.tex`, line 545). -/
theorem AlmostTopologicalGroupStructure.isAdmissibleExtension_of_not_discrete
    (s : AlmostTopologicalGroupStructure G) (hnd : ¬@DiscreteTopology G s.tau) :
    TopologicalSpace.IsAdmissibleExtension s.tau s.gamma := by
  refine ⟨s.tau_le_gamma, fun O hO ⟨x, hxO⟩ ↦ ?_⟩
  have hL_cont : @Continuous G G s.tau s.tau (fun y ↦ x * y) :=
    cont_mul s.tau s.tau s.continuousMul_tau
      (@continuous_const G G s.tau s.tau x) (@continuous_id G s.tau)
  have hpre_open : @IsOpen G s.tau ((fun y ↦ x * y) ⁻¹' O) :=
    isOpen_preimage s.tau s.tau hL_cont hO
  have hpre_nhds : (fun y ↦ x * y) ⁻¹' O ∈ @nhds G s.tau 1 :=
    isOpen_mem_nhds s.tau hpre_open (by simpa using hxO)
  obtain ⟨U, hU_beta, hU_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp hpre_nhds
  have hU_ne : (U \ {1}).Nonempty := s.sdiff_one_nonempty hnd hU_beta
  have hU_gamma_open : @IsOpen G s.gamma (U \ {1}) := s.isOpen_gamma_sdiff_one U hU_beta
  have hL_gamma_open : @IsOpenMap G G s.gamma s.gamma (fun y ↦ x * y) :=
    @isOpenMap_mul_left G s.gamma _
      (sepMul_of_continuousMul s.isTopologicalGroup_gamma.toContinuousMul) x
  refine ⟨(fun y ↦ x * y) '' (U \ {1}), hL_gamma_open _ hU_gamma_open, hU_ne.image _, ?_⟩
  rintro _ ⟨y, ⟨hyU, _⟩, rfl⟩
  exact hU_sub hyU

/-- Counterexample showing that non-discreteness is necessary in
`AlmostTopologicalGroupStructure.isAdmissibleExtension_of_not_discrete`: on `Multiplicative ℝ` with
discrete `τ = ⊥`, Euclidean `γ`, and `β₁ = {{1}}`, `(τ, γ, β₁)` is an almost topological group
structure yet `τ` is not an admissible extension of `γ`. -/
theorem discrete_almostTopologicalGroup_not_admissible_counterexample :
    ∃ s : AlmostTopologicalGroupStructure (Multiplicative ℝ),
      @DiscreteTopology (Multiplicative ℝ) s.tau ∧
        ¬TopologicalSpace.IsAdmissibleExtension s.tau s.gamma := by
  let s : AlmostTopologicalGroupStructure (Multiplicative ℝ) :=
    { tau := ⊥
      gamma := inferInstance
      betaOne := {({1} : Set (Multiplicative ℝ))}
      continuousMul_tau := by
        let _ : TopologicalSpace (Multiplicative ℝ) := ⊥
        have : DiscreteTopology (Multiplicative ℝ) := @discreteTopology_bot _
        infer_instance
      isTopologicalGroup_gamma := inferInstance
      t2Space_gamma := inferInstance
      tau_le_gamma := bot_le
      hasBasis_nhds_one := by
        rw [Filter.hasBasis_iff]
        intro U
        constructor
        · intro hU
          exact ⟨{1}, rfl, singleton_subset_iff.mpr
            (@mem_of_mem_nhds (Multiplicative ℝ) ⊥ 1 U hU)⟩
        · rintro ⟨_, rfl, hsub⟩
          exact (@mem_nhds_iff (Multiplicative ℝ) ⊥ 1 U).mpr ⟨{1}, hsub, trivial, rfl⟩
      isOpen_gamma_sdiff_one := by
        rintro U rfl
        simp }
  refine ⟨s, @discreteTopology_bot (Multiplicative ℝ), fun hadm ↦ ?_⟩
  obtain ⟨V, hV_open, ⟨v, hvV⟩, hV_sub⟩ :=
    hadm.2 ({1} : Set (Multiplicative ℝ)) trivial ⟨1, rfl⟩
  have hv_eq : v = 1 := hV_sub hvV
  have hV_eq : V = {1} := Subset.antisymm hV_sub (singleton_subset_iff.mpr (hv_eq ▸ hvV))
  have hsing_open : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    change @IsOpen (Multiplicative ℝ) s.gamma ({(1 : Multiplicative ℝ)} : Set _)
    exact hV_eq ▸ hV_open
  rcases Metric.isOpen_iff.mp hsing_open 0 rfl with ⟨ε, hε, hball⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hzero : ε / 2 = 0 := hball hmem
  linarith

/-- **Proposition 5.12** (`\cite[Proposition 2.5]{F}`): if `(G, τ, γ, β₁)` is a non-discrete
almost topological group, then `γ` is the finest Hausdorff topological group topology on `G`
weaker than `τ` (`s.gamma ≤ gamma'`). -/
theorem AlmostTopologicalGroupStructure.gamma_finest_t2_group
    (s : AlmostTopologicalGroupStructure G) (hnd : ¬@DiscreteTopology G s.tau)
    (gamma' : TopologicalSpace G) (hgrp' : @IsTopologicalGroup G gamma' _)
    (_ht2' : @T2Space G gamma') (hle : s.tau ≤ gamma') :
    s.gamma ≤ gamma' := by
  intro W hW
  rw [@isOpen_iff_mem_nhds G s.gamma]
  intro x hxW
  let tprod' : TopologicalSpace (G × G) := @instTopologicalSpaceProd G G gamma' gamma'
  have hL_cont' : @Continuous G G gamma' gamma' (fun y ↦ x * y) :=
    cont_mul gamma' gamma' hgrp'.toContinuousMul
      (@continuous_const G G gamma' gamma' x) (@continuous_id G gamma')
  have hW₀_open : @IsOpen G gamma' ((fun y ↦ x * y) ⁻¹' W) :=
    isOpen_preimage gamma' gamma' hL_cont' hW
  have hW₀_nhds : (fun y ↦ x * y) ⁻¹' W ∈ @nhds G gamma' 1 :=
    isOpen_mem_nhds gamma' hW₀_open (by simpa using hxW)
  have hdiv_cont' : @Continuous (G × G) G tprod' gamma' (fun p ↦ p.1⁻¹ * p.2) :=
    cont_mul tprod' gamma' hgrp'.toContinuousMul
      (cont_inv tprod' gamma' hgrp' (@continuous_fst G G gamma' gamma'))
      (@continuous_snd G G gamma' gamma')
  have hdiv_nhds :
      (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' ((fun y ↦ x * y) ⁻¹' W) ∈
        @nhds (G × G) tprod' (1, 1) :=
    cont_preimage_mem_nhds tprod' gamma' hdiv_cont' (by simpa using hW₀_nhds)
  rw [@nhds_prod_eq G G gamma' gamma', Filter.mem_prod_iff] at hdiv_nhds
  obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hdiv_nhds
  have hV_tau : V₁ ∩ V₂ ∈ @nhds G s.tau 1 :=
    (@nhds_mono G s.tau gamma' 1 hle) (Filter.inter_mem hV₁ hV₂)
  obtain ⟨U, hU_beta, hU_sub⟩ := s.hasBasis_nhds_one.mem_iff.mp hV_tau
  obtain ⟨a, haU, ha1⟩ := s.sdiff_one_nonempty hnd hU_beta
  have hL_gamma_open : @IsOpenMap G G s.gamma s.gamma (fun u ↦ (x * a⁻¹) * u) :=
    @isOpenMap_mul_left G s.gamma _
      (sepMul_of_continuousMul s.isTopologicalGroup_gamma.toContinuousMul) (x * a⁻¹)
  let N : Set G := (fun u ↦ (x * a⁻¹) * u) '' (U \ {1})
  have hN_open : @IsOpen G s.gamma N :=
    hL_gamma_open _ (s.isOpen_gamma_sdiff_one U hU_beta)
  have hxN : x ∈ N := ⟨a, ⟨haU, ha1⟩, by simp [mul_assoc]⟩
  have hNW : N ⊆ W := by
    rintro _ ⟨u, ⟨huU, _⟩, rfl⟩
    have hmem : a⁻¹ * u ∈ (fun y ↦ x * y) ⁻¹' W :=
      hV_sub (Set.mk_mem_prod (hU_sub haU).1 (hU_sub huU).2)
    rw [Set.mem_preimage] at hmem
    simpa [mul_assoc] using hmem
  exact @Filter.mem_of_superset G (@nhds G s.gamma x) N W
    (isOpen_mem_nhds s.gamma hN_open hxN) hNW

end AdmissibilityAndFinest

/-! ### Remark 5.13: Sorgenfrey line and Euclidean topology -/

section SorgenfreyRemark

/-- Additive almost topological group structure on `TopologicalSpace.SorgenfreyLine` with
Euclidean topology `γ` induced by `SorgenfreyLine.toReal` and basic intervals `[0, ofReal r)`. -/
def sorgenfreyAlmostTopologicalAddGroupStructure :
    AlmostTopologicalAddGroupStructure TopologicalSpace.SorgenfreyLine where
  tau := TopologicalSpace.SorgenfreyLine.instTopologicalSpace
  gamma := TopologicalSpace.induced TopologicalSpace.SorgenfreyLine.toReal inferInstance
  betaZero := {Set.Ico (0 : TopologicalSpace.SorgenfreyLine)
    (TopologicalSpace.SorgenfreyLine.ofReal r) | r > (0 : ℝ)}
  continuousAdd_tau := TopologicalSpace.SorgenfreyLine.instContinuousAdd
  isTopologicalAddGroup_gamma := by
    let γ : TopologicalSpace TopologicalSpace.SorgenfreyLine :=
      TopologicalSpace.induced TopologicalSpace.SorgenfreyLine.toReal inferInstance
    let tprod : TopologicalSpace
        (TopologicalSpace.SorgenfreyLine × TopologicalSpace.SorgenfreyLine) :=
      @instTopologicalSpaceProd _ _ γ γ
    have htoReal : @Continuous TopologicalSpace.SorgenfreyLine ℝ γ inferInstance
        TopologicalSpace.SorgenfreyLine.toReal :=
      cont_induced_dom_of inferInstance TopologicalSpace.SorgenfreyLine.toReal
    refine @IsTopologicalAddGroup.mk TopologicalSpace.SorgenfreyLine γ _
      (@ContinuousAdd.mk TopologicalSpace.SorgenfreyLine γ _ ?_)
      (@ContinuousNeg.mk TopologicalSpace.SorgenfreyLine γ _ ?_)
    · exact cont_induced_rng_of tprod inferInstance
        ((htoReal.comp (@continuous_fst _ _ γ γ)).add (htoReal.comp (@continuous_snd _ _ γ γ)))
    · exact cont_induced_rng_of γ inferInstance htoReal.neg
  t2Space_gamma :=
    @T2Space.of_injective_continuous TopologicalSpace.SorgenfreyLine ℝ
      (TopologicalSpace.induced TopologicalSpace.SorgenfreyLine.toReal inferInstance)
      inferInstance inferInstance TopologicalSpace.SorgenfreyLine.toReal
      TopologicalSpace.SorgenfreyLine.toReal_injective
      (cont_induced_dom_of inferInstance TopologicalSpace.SorgenfreyLine.toReal)
  tau_le_gamma :=
    continuous_iff_le_induced.mp TopologicalSpace.SorgenfreyLine.continuous_toReal
  hasBasis_nhds_zero := by
    rw [Filter.hasBasis_iff]
    intro s
    rw [TopologicalSpace.SorgenfreyLine.mem_nhds_iff_exists_Ico]
    constructor
    · rintro ⟨b, hb0, hsub⟩
      have hb_pos : (0 : ℝ) < b.toReal := hb0
      refine ⟨Set.Ico 0 (TopologicalSpace.SorgenfreyLine.ofReal b.toReal),
        ⟨b.toReal, hb_pos, rfl⟩, ?_⟩
      simpa using hsub
    · rintro ⟨_, ⟨r, hr, rfl⟩, hsub⟩
      exact ⟨TopologicalSpace.SorgenfreyLine.ofReal r, hr, hsub⟩
  isOpen_gamma_sdiff_zero := by
    rintro _ ⟨r, hr, rfl⟩
    have heq :
        Set.Ico (0 : TopologicalSpace.SorgenfreyLine) (TopologicalSpace.SorgenfreyLine.ofReal r) \
          {(0 : TopologicalSpace.SorgenfreyLine)} =
        TopologicalSpace.SorgenfreyLine.toReal ⁻¹' Set.Ioo (0 : ℝ) r := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ioo,
        ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_zero,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      constructor
      · rintro ⟨⟨h0, hlt⟩, hne⟩
        have hne' : x.toReal ≠ 0 := fun h ↦ hne (TopologicalSpace.SorgenfreyLine.ext h)
        exact ⟨lt_of_le_of_ne h0 (Ne.symm hne'), hlt⟩
      · rintro ⟨h0, hlt⟩
        exact ⟨⟨le_of_lt h0, hlt⟩, fun h ↦ ne_of_gt h0 (congrArg _ h)⟩
    rw [heq]
    exact isOpen_preimage
      (TopologicalSpace.induced TopologicalSpace.SorgenfreyLine.toReal inferInstance)
      inferInstance (cont_induced_dom_of inferInstance TopologicalSpace.SorgenfreyLine.toReal)
      isOpen_Ioo

/-- Multiplicative almost topological group structure on
`Multiplicative TopologicalSpace.SorgenfreyLine` (`Remark 5.13`). -/
def sorgenfreyAlmostTopologicalGroupStructure :
    AlmostTopologicalGroupStructure (Multiplicative TopologicalSpace.SorgenfreyLine) :=
  sorgenfreyAlmostTopologicalAddGroupStructure.toMultiplicative

/-- The Sorgenfrey topology is not discrete. -/
theorem not_discreteTopology_sorgenfreyLine :
    ¬DiscreteTopology TopologicalSpace.SorgenfreyLine := by
  intro hdisc
  have hopen : IsOpen ({(0 : TopologicalSpace.SorgenfreyLine)} : Set _) := isOpen_discrete _
  obtain ⟨b, hb0, hsub⟩ :=
    TopologicalSpace.SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hopen 0 rfl
  let x : TopologicalSpace.SorgenfreyLine :=
    TopologicalSpace.SorgenfreyLine.ofReal (b.toReal / 2)
  have hb_pos : (0 : ℝ) < b.toReal := hb0
  have hx_mem : x ∈ Set.Ico (0 : TopologicalSpace.SorgenfreyLine) b := by
    simp only [Set.mem_Ico, ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
      ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
      TopologicalSpace.SorgenfreyLine.toReal_zero, x,
      TopologicalSpace.SorgenfreyLine.toReal_ofReal]
    constructor <;> linarith
  have hx0 : x = 0 := hsub hx_mem
  have hx_val : b.toReal / 2 = 0 := congrArg TopologicalSpace.SorgenfreyLine.toReal hx0
  linarith

/-- **Remark 5.13**: on `Multiplicative TopologicalSpace.SorgenfreyLine`, the Euclidean topology
is the finest Hausdorff topological group topology weaker than the Sorgenfrey topology. -/
theorem sorgenfrey_euclidean_finest_t2_group
    (gamma' : TopologicalSpace (Multiplicative TopologicalSpace.SorgenfreyLine))
    (hgrp' : @IsTopologicalGroup (Multiplicative TopologicalSpace.SorgenfreyLine) gamma' _)
    (ht2' : @T2Space (Multiplicative TopologicalSpace.SorgenfreyLine) gamma')
    (hle : sorgenfreyAlmostTopologicalGroupStructure.tau ≤ gamma') :
    sorgenfreyAlmostTopologicalGroupStructure.gamma ≤ gamma' :=
  sorgenfreyAlmostTopologicalGroupStructure.gamma_finest_t2_group
    not_discreteTopology_sorgenfreyLine gamma' hgrp' ht2' hle

end SorgenfreyRemark

/-! ### Remark 5.14: Hattori spaces and $\alpha$-topology on $\mathbb{R}$ -/

section Remark514

/-- Basic neighborhood of radius `ε > 0` at `x ∈ ℝ` in the Hattori space `(ℝ, τ(A))`:
`(x - ε, x + ε)` if `x ∈ A`, and `[x, x + ε)` if `x ∉ A`. -/
noncomputable def hattoriBasisOnReal (A : Set ℝ) (x ε : ℝ) : Set ℝ :=
  by classical exact if x ∈ A then Set.Ioo (x - ε) (x + ε) else Set.Ico x (x + ε)

/-- Candidate neighborhood filter at `x ∈ ℝ` for the Hattori topology `τ(A)`. -/
noncomputable def hattoriNhdsOnReal (A : Set ℝ) (x : ℝ) : Filter ℝ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), 𝓟 (hattoriBasisOnReal A x ε)

private lemma hattoriBasisOnReal_of_mem {A : Set ℝ} {x : ℝ} (hx : x ∈ A) (ε : ℝ) :
    hattoriBasisOnReal A x ε = Set.Ioo (x - ε) (x + ε) := by
  classical simp only [hattoriBasisOnReal, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

private lemma hattoriBasisOnReal_of_notMem {A : Set ℝ} {x : ℝ} (hx : x ∉ A) (ε : ℝ) :
    hattoriBasisOnReal A x ε = Set.Ico x (x + ε) := by
  classical simp only [hattoriBasisOnReal, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

private lemma hattoriBasisOnReal_mono (A : Set ℝ) (x : ℝ) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) :
    hattoriBasisOnReal A x ε₁ ⊆ hattoriBasisOnReal A x ε₂ := by
  intro z hz
  by_cases hxA : x ∈ A
  · rw [hattoriBasisOnReal_of_mem hxA] at hz ⊢
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rw [hattoriBasisOnReal_of_notMem hxA] at hz ⊢
    exact ⟨hz.1, by linarith [hz.2]⟩

private lemma hattoriNhdsOnReal_hasBasis (A : Set ℝ) (x : ℝ) :
    (hattoriNhdsOnReal A x).HasBasis (fun ε : ℝ ↦ 0 < ε) (hattoriBasisOnReal A x) :=
  Filter.hasBasis_biInf_principal'
    (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      hattoriBasisOnReal_mono A x (min_le_left ε₁ ε₂),
      hattoriBasisOnReal_mono A x (min_le_right ε₁ ε₂)⟩)
    ⟨1, zero_lt_one⟩

private lemma self_mem_hattoriBasisOnReal (A : Set ℝ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    x ∈ hattoriBasisOnReal A x ε := by
  by_cases hxA : x ∈ A
  · rw [hattoriBasisOnReal_of_mem hxA]; exact ⟨by linarith, by linarith⟩
  · rw [hattoriBasisOnReal_of_notMem hxA]; exact ⟨le_rfl, by linarith⟩

/-- The Hattori topology `τ(A)` on `ℝ` (`Definition 5.8`, `Remark 5.14(a)`). -/
@[instance_reducible] noncomputable def hattoriTopologyOnReal (A : Set ℝ) : TopologicalSpace ℝ :=
  TopologicalSpace.mkOfNhds (hattoriNhdsOnReal A)

/-- At every `x ∈ ℝ`, `@nhds ℝ (hattoriTopologyOnReal A) x` has the standard Hattori basis. -/
theorem hattoriTopologyOnReal_hasBasis_nhds (A : Set ℝ) (x : ℝ) :
    (@nhds ℝ (hattoriTopologyOnReal A) x).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (hattoriBasisOnReal A x) := by
  have hnhds : @nhds ℝ (hattoriTopologyOnReal A) x = hattoriNhdsOnReal A x := by
    refine TopologicalSpace.nhds_mkOfNhds_of_hasBasis
      (hattoriNhdsOnReal_hasBasis A)
      (fun z _ hε ↦ self_mem_hattoriBasisOnReal A z hε)
      (fun z ε hε ↦ ?_) x
    rw [(hattoriNhdsOnReal_hasBasis A z).eventually_iff]
    refine ⟨ε / 2, half_pos hε, fun y hy ↦ ?_⟩
    rw [(hattoriNhdsOnReal_hasBasis A y).mem_iff]
    by_cases hzA : z ∈ A
    · rw [hattoriBasisOnReal_of_mem hzA] at hy
      let δ : ℝ := min (y - (z - ε)) ((z + ε) - y)
      refine ⟨δ, lt_min (by linarith [hy.1]) (by linarith [hy.2]), fun w hw ↦ ?_⟩
      rw [hattoriBasisOnReal_of_mem hzA]
      by_cases hyA : y ∈ A
      · rw [hattoriBasisOnReal_of_mem hyA] at hw
        exact ⟨by linarith [hw.1, min_le_left (y - (z - ε)) ((z + ε) - y)],
          by linarith [hw.2, min_le_right (y - (z - ε)) ((z + ε) - y)]⟩
      · rw [hattoriBasisOnReal_of_notMem hyA] at hw
        exact ⟨by linarith [hy.1, hw.1],
          by linarith [hw.2, min_le_right (y - (z - ε)) ((z + ε) - y)]⟩
    · rw [hattoriBasisOnReal_of_notMem hzA] at hy
      rcases eq_or_lt_of_le hy.1 with rfl | hzy
      · refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩
        rw [hattoriBasisOnReal_of_notMem hzA] at hw ⊢
        exact ⟨hw.1, by linarith [hw.2]⟩
      · let δ : ℝ := min (y - z) ((z + ε) - y)
        refine ⟨δ, lt_min (by linarith) (by linarith [hy.2]), fun w hw ↦ ?_⟩
        rw [hattoriBasisOnReal_of_notMem hzA]
        by_cases hyA : y ∈ A
        · rw [hattoriBasisOnReal_of_mem hyA] at hw
          exact ⟨by linarith [hw.1, min_le_left (y - z) ((z + ε) - y)],
            by linarith [hw.2, min_le_right (y - z) ((z + ε) - y)]⟩
        · rw [hattoriBasisOnReal_of_notMem hyA] at hw
          exact ⟨by linarith [hzy, hw.1],
            by linarith [hw.2, min_le_right (y - z) ((z + ε) - y)]⟩
  rw [hnhds]
  exact hattoriNhdsOnReal_hasBasis A x

/-- **Remark 5.14(a)**: if `y ∈ A` and `x ∉ A`, the translation `z ↦ z + (x - y)` on
`(ℝ, hattoriTopologyOnReal A)` is not continuous at `y`. -/
theorem not_continuousAt_add_const_hattoriTopologyOnReal {A : Set ℝ} {y x : ℝ}
    (hy : y ∈ A) (hx : x ∉ A) :
    ¬@ContinuousAt ℝ ℝ (hattoriTopologyOnReal A) (hattoriTopologyOnReal A)
      (fun z ↦ z + (x - y)) y := by
  intro hcont
  have hx_nhds :
      Set.Ico x (x + 1) ∈ @nhds ℝ (hattoriTopologyOnReal A) (y + (x - y)) := by
    have heq : y + (x - y) = x := by ring
    rw [heq, (hattoriTopologyOnReal_hasBasis_nhds A x).mem_iff]
    refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    rwa [hattoriBasisOnReal_of_notMem hx] at hz
  have hpre :
      (fun z ↦ z + (x - y)) ⁻¹' Set.Ico x (x + 1) ∈ @nhds ℝ (hattoriTopologyOnReal A) y :=
    hcont hx_nhds
  rw [(hattoriTopologyOnReal_hasBasis_nhds A y).mem_iff] at hpre
  obtain ⟨ε, hε, hsub⟩ := hpre
  have hmem : y - ε / 2 ∈ hattoriBasisOnReal A y ε := by
    rw [hattoriBasisOnReal_of_mem hy]
    exact ⟨by linarith, by linarith⟩
  have himg : (y - ε / 2) + (x - y) ∈ Set.Ico x (x + 1) := hsub hmem
  have hle : x ≤ (y - ε / 2) + (x - y) := himg.1
  linarith

/-- **Remark 5.14(a)**: for any nonempty proper subset `A ⊂ ℝ`, `(ℝ, hattoriTopologyOnReal A)`
is not a semitopological group. -/
theorem not_isSemitopologicalGroup_hattoriTopologyOnReal {A : Set ℝ}
    (hne : A.Nonempty) (huniv : A ≠ Set.univ) :
    ¬IsSemitopologicalGroup (Multiplicative ℝ) (hattoriTopologyOnReal A) := by
  intro hsemi
  obtain ⟨y, hy⟩ := hne
  have hex : ∃ x : ℝ, x ∉ A := by
    by_contra hall
    push Not at hall
    exact huniv (Set.eq_univ_of_forall hall)
  obtain ⟨x, hx⟩ := hex
  have hcont :
      @Continuous ℝ ℝ (hattoriTopologyOnReal A) (hattoriTopologyOnReal A)
        (fun z ↦ z + (x - y)) :=
    hsemi.2 (Multiplicative.ofAdd (x - y))
  exact not_continuousAt_add_const_hattoriTopologyOnReal hy hx
    (@Continuous.continuousAt ℝ ℝ (hattoriTopologyOnReal A) (hattoriTopologyOnReal A)
      (fun z ↦ z + (x - y)) y hcont)

/-- Njåstad's `α`-topology `τ_E*(ℐ_n(τ_E))` on `ℝ` (`Remark 5.14(b)`). -/
abbrev alphaTopologyOnReal : TopologicalSpace ℝ :=
  @PaperLib.TopologicalSpace.idealTopology ℝ inferInstance TopologicalSpace.nowhereDenseIdeal

private lemma homeomorph_real_isOpen_alphaTopology (e : ℝ ≃ₜ ℝ) {O : Set ℝ}
    (hO : @IsOpen ℝ alphaTopologyOnReal O) :
    @IsOpen ℝ alphaTopologyOnReal (e ⁻¹' O) := by
  rw [TopologicalSpace.isOpen_idealTopology_iff_forall_mem] at hO ⊢
  intro x hx
  obtain ⟨U, hU, hxU, J, hJ, hsub⟩ := hO (e x) hx
  refine ⟨e ⁻¹' U, hU.preimage e.continuous, hxU, e ⁻¹' J, ?_, ?_⟩
  · rw [TopologicalSpace.mem_nowhereDenseIdeal_iff, IsNowhereDense] at hJ ⊢
    rw [← e.preimage_closure, ← e.preimage_interior, hJ, Set.preimage_empty]
  · intro y hy
    exact hsub ⟨hy.1, hy.2⟩

/-- Left translation on `(ℝ, alphaTopologyOnReal)` is continuous (`Remark 5.14(b)`). -/
theorem alphaTopologyOnReal_continuous_add_left (a : ℝ) :
    @Continuous ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal (fun z ↦ a + z) := by
  rw [@continuous_def ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal]
  intro O hO
  exact homeomorph_real_isOpen_alphaTopology (Homeomorph.addLeft a) hO

/-- Right translation on `(ℝ, alphaTopologyOnReal)` is continuous (`Remark 5.14(b)`). -/
theorem alphaTopologyOnReal_continuous_add_right (a : ℝ) :
    @Continuous ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal (fun z ↦ z + a) := by
  rw [@continuous_def ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal]
  intro O hO
  exact homeomorph_real_isOpen_alphaTopology (Homeomorph.addRight a) hO

/-- Left translation on `(ℝ, alphaTopologyOnReal)` is an open map (`Remark 5.14(b)`). -/
theorem alphaTopologyOnReal_isOpenMap_add_left (a : ℝ) :
    @IsOpenMap ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal (fun z ↦ a + z) := by
  intro O hO
  have heq : (fun z ↦ a + z) '' O = (Homeomorph.addLeft (-a)) ⁻¹' O := by
    ext z
    simp [add_comm]
  rw [heq]
  exact homeomorph_real_isOpen_alphaTopology (Homeomorph.addLeft (-a)) hO

/-- Right translation on `(ℝ, alphaTopologyOnReal)` is an open map (`Remark 5.14(b)`). -/
theorem alphaTopologyOnReal_isOpenMap_add_right (a : ℝ) :
    @IsOpenMap ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal (fun z ↦ z + a) := by
  intro O hO
  have heq : (fun z ↦ z + a) '' O = (Homeomorph.addRight (-a)) ⁻¹' O := by
    ext z
    simp
  rw [heq]
  exact homeomorph_real_isOpen_alphaTopology (Homeomorph.addRight (-a)) hO

/-- Negation on `(ℝ, alphaTopologyOnReal)` is continuous (`Remark 5.14(b)`). -/
theorem alphaTopologyOnReal_continuousNeg :
    @ContinuousNeg ℝ alphaTopologyOnReal _ := by
  refine @ContinuousNeg.mk ℝ alphaTopologyOnReal _ ?_
  rw [@continuous_def ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal]
  intro O hO
  exact homeomorph_real_isOpen_alphaTopology (Homeomorph.neg ℝ) hO

/-- `(Multiplicative ℝ, alphaTopologyOnReal)` is a semitopological group (`Remark 5.14(b)`). -/
theorem alphaTopologyOnReal_isSemitopologicalGroup :
    IsSemitopologicalGroup (Multiplicative ℝ) alphaTopologyOnReal :=
  ⟨fun a ↦ alphaTopologyOnReal_continuous_add_left (Multiplicative.toAdd a),
    fun a ↦ alphaTopologyOnReal_continuous_add_right (Multiplicative.toAdd a)⟩

private lemma isNowhereDense_range_one_div_nat :
    IsNowhereDense (Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))) := by
  set S : Set ℝ := Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
  have hcl : closure S ⊆ S ∪ {0} := by
    intro x hx
    by_contra hx_not
    simp only [mem_union, mem_singleton_iff, not_or] at hx_not
    by_cases hx0 : x < 0
    · rw [mem_closure_iff] at hx
      obtain ⟨_, hy_lt, n, rfl⟩ := hx (Set.Iio 0) isOpen_Iio hx0
      have hy_neg : (1 : ℝ) / ((n : ℝ) + 1) < 0 := Set.mem_Iio.mp hy_lt
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · push Not at hx0
      have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_not.2)
      let F : Set ℝ := Set.image (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
        (Finset.range (Nat.floor (2 / x) + 2))
      have hF_fin : F.Finite := (Finset.finite_toSet _).image _
      have hU_open : IsOpen (Set.Ioi (x / 2) \ F) := isOpen_Ioi.sdiff hF_fin.isClosed
      have hxU : x ∈ Set.Ioi (x / 2) \ F := by
        refine ⟨by simp; linarith, ?_⟩
        rintro ⟨n, _, rfl⟩
        exact hx_not.1 ⟨n, rfl⟩
      rw [mem_closure_iff] at hx
      obtain ⟨_, hyU, n, rfl⟩ := hx _ hU_open hxU
      have hgt : x / 2 < 1 / ((n : ℝ) + 1) := hyU.1
      have hle_n : (n : ℝ) ≤ 2 / x := by
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [lt_div_iff₀ hpos1] at hgt
        have hmul : (n : ℝ) + 1 < 2 / x := by
          rw [lt_div_iff₀ hx_pos]
          linarith
        linarith
      have hn_lt : n < Nat.floor (2 / x) + 2 :=
        Nat.lt_succ_of_le (Nat.le_succ_of_le (Nat.le_floor hle_n))
      exact hyU.2 ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn_lt), rfl⟩
  have hcnt : (closure S).Countable :=
    ((Set.countable_range _).union (Set.countable_singleton 0)).mono hcl
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub_cnt : (Set.Ioo (x - ε) (x + ε)).Countable := by
    refine hcnt.mono (fun y hy ↦ hball.trans interior_subset ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hle : Cardinal.mk (Set.Ioo (x - ε) (x + ε)) ≤ Cardinal.aleph0 := hsub_cnt.le_aleph0
  rw [Cardinal.mk_Ioo_real (by linarith)] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-- **Remark 5.14(b)**: addition on `(ℝ, alphaTopologyOnReal)` is not jointly continuous, witnessed
by `W = (-1, 1) \ {1 / (n + 1) : n ∈ ℕ}`. -/
theorem alphaTopologyOnReal_not_continuousAdd :
    ¬@ContinuousAdd ℝ alphaTopologyOnReal _ := by
  intro hadd
  have hadm : TopologicalSpace.IsAdmissibleExtension alphaTopologyOnReal inferInstance :=
    (TopologicalSpace.isAdmissibleExtension_idealTopology_iff_le_nowhereDenseIdeal
      (fun x ↦ not_isOpen_singleton x) _).mpr le_rfl
  let S : Set ℝ := Set.range (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
  let W : Set ℝ := Set.Ioo (-1 : ℝ) 1 \ S
  have hS_closed : @IsClosed ℝ alphaTopologyOnReal S := by
    rw [← @isOpen_compl_iff ℝ S alphaTopologyOnReal,
      TopologicalSpace.isOpen_idealTopology_iff_forall_mem]
    intro _ _
    exact ⟨Set.univ, isOpen_univ, trivial, S,
      TopologicalSpace.mem_nowhereDenseIdeal_iff.mpr isNowhereDense_range_one_div_nat,
      fun _ hy ↦ hy.2⟩
  have hW_open : @IsOpen ℝ alphaTopologyOnReal W :=
    @IsOpen.sdiff ℝ (Set.Ioo (-1 : ℝ) 1) S alphaTopologyOnReal
      (hadm.le _ isOpen_Ioo) hS_closed
  have h0W : (0 : ℝ) ∈ W := by
    refine ⟨by norm_num, ?_⟩
    rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hW_nhds : W ∈ @nhds ℝ alphaTopologyOnReal ((0 : ℝ) + 0) :=
    isOpen_mem_nhds alphaTopologyOnReal hW_open (by simpa using h0W)
  let tprod : TopologicalSpace (ℝ × ℝ) :=
    @instTopologicalSpaceProd ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal
  have hpre : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' W ∈ @nhds (ℝ × ℝ) tprod (0, 0) :=
    cont_preimage_mem_nhds tprod alphaTopologyOnReal hadd.continuous_add hW_nhds
  rw [@nhds_prod_eq ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal, Filter.mem_prod_iff] at hpre
  obtain ⟨V₁, hV₁, V₂, hV₂, hV_sub⟩ := hpre
  let V : Set ℝ := V₁ ∩ V₂ ∩ (Neg.neg ⁻¹' V₁) ∩ (Neg.neg ⁻¹' V₂)
  have hneg_cont : @Continuous ℝ ℝ alphaTopologyOnReal alphaTopologyOnReal Neg.neg :=
    alphaTopologyOnReal_continuousNeg.continuous_neg
  have hV_nhds : V ∈ @nhds ℝ alphaTopologyOnReal 0 := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hV₁ hV₂) ?_) ?_
    · exact cont_preimage_mem_nhds alphaTopologyOnReal alphaTopologyOnReal hneg_cont
        (by simpa using hV₁)
    · exact cont_preimage_mem_nhds alphaTopologyOnReal alphaTopologyOnReal hneg_cont
        (by simpa using hV₂)
  rw [@mem_nhds_iff ℝ alphaTopologyOnReal] at hV_nhds
  obtain ⟨O, hO_sub, hO_open, h0O⟩ := hV_nhds
  obtain ⟨U, hU_open, ⟨c, hcU⟩, hUO⟩ := hadm.2 O hO_open ⟨0, h0O⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open c hcU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let t : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have hc1 : c + t / 2 ∈ Metric.ball c δ := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos ht_pos)]
    linarith
  have hc2 : c - t / 2 ∈ Metric.ball c δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos ht_pos)]
    linarith
  have h1_V₁ : c + t / 2 ∈ V₁ := ((hO_sub (hUO (hball hc1))).1.1).1
  have h2_V₂ : -(c - t / 2) ∈ V₂ := (hO_sub (hUO (hball hc2))).2
  have ht_W : (c + t / 2) + (-(c - t / 2)) ∈ W :=
    hV_sub (Set.mk_mem_prod h1_V₁ h2_V₂)
  have ht_eq : (c + t / 2) + (-(c - t / 2)) = t := by ring
  rw [ht_eq] at ht_W
  exact ht_W.2 ⟨n, rfl⟩

/-- `(Multiplicative ℝ, alphaTopologyOnReal)` is not a paratopological group (`Remark 5.14(b)`). -/
theorem alphaTopologyOnReal_not_isParatopologicalGroup :
    ¬IsParatopologicalGroup (Multiplicative ℝ) alphaTopologyOnReal := fun h ↦
  alphaTopologyOnReal_not_continuousAdd
    (@ContinuousAdd.mk ℝ alphaTopologyOnReal _ h.continuous_mul)

end Remark514

/-! ### Example 5.15: Non-regular Hausdorff almost topological group on $\mathbb{R}^2$ -/

section Example515

/-- Open right half-disk of radius `r > 0` adjoined with the identity `1 = (0, 0)` in
`Multiplicative (ℝ × ℝ)` (`Example 5.15`). -/
def halfDisk (r : ℝ) : Set (Multiplicative (ℝ × ℝ)) :=
  {1} ∪ {p : Multiplicative (ℝ × ℝ) |
    (Multiplicative.toAdd p).1 ^ 2 + (Multiplicative.toAdd p).2 ^ 2 < r ^ 2 ∧
      0 < (Multiplicative.toAdd p).1}

/-- Basic neighborhoods at `1` for `halfDiskTopology`. -/
def halfDiskBasisAtOne : Set (Set (Multiplicative (ℝ × ℝ))) :=
  {halfDisk r | r > (0 : ℝ)}

/-- Translated half-disk basis on `Multiplicative (ℝ × ℝ)`. -/
def halfDiskBasis : Set (Set (Multiplicative (ℝ × ℝ))) :=
  {B | ∃ (x : Multiplicative (ℝ × ℝ)) (r : ℝ), 0 < r ∧ B = (fun y ↦ x * y) '' halfDisk r}

/-- The topology on `Multiplicative (ℝ × ℝ)` generated by translates of `halfDisk r` (`r > 0`). -/
@[instance_reducible] def halfDiskTopology : TopologicalSpace (Multiplicative (ℝ × ℝ)) :=
  TopologicalSpace.generateFrom halfDiskBasis

private lemma one_mem_halfDisk (r : ℝ) : (1 : Multiplicative (ℝ × ℝ)) ∈ halfDisk r :=
  Or.inl rfl

private lemma halfDisk_mono {r₁ r₂ : ℝ} (_hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    halfDisk r₁ ⊆ halfDisk r₂ := by
  rintro p (rfl | ⟨hsq, hpos⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨lt_of_lt_of_le hsq ?_, hpos⟩
    nlinarith

private lemma prod_dist_add_lt_of_sq_lt {a b : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hsq : b.1 ^ 2 + b.2 ^ 2 < r ^ 2) :
    dist (a + b) a < r := by
  rw [Prod.dist_eq, max_lt_iff]
  simp only [Prod.fst_add, Prod.snd_add, Real.dist_eq, add_sub_cancel_left]
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg b.1, sq_nonneg b.2, sq_nonneg (b.1 + r), sq_nonneg (b.1 - r),
      sq_nonneg (b.2 + r), sq_nonneg (b.2 - r)]

private lemma exists_halfDisk_subset_translate {x z : Multiplicative (ℝ × ℝ)} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ (fun y ↦ x * y) '' halfDisk r) :
    ∃ δ : ℝ, 0 < δ ∧ (fun y ↦ z * y) '' halfDisk δ ⊆ (fun y ↦ x * y) '' halfDisk r := by
  rcases hz with ⟨p, rfl | ⟨hsq, hpos⟩, rfl⟩
  · refine ⟨r, hr, ?_⟩
    simp
  · let a : ℝ × ℝ := Multiplicative.toAdd p
    have ha_sq : a.1 ^ 2 + a.2 ^ 2 < r ^ 2 := hsq
    have ha_pos : 0 < a.1 := hpos
    let U : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < r ^ 2 ∧ 0 < q.1}
    have hU_open : IsOpen U :=
      (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
        (isOpen_lt continuous_const continuous_fst)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open a ⟨ha_sq, ha_pos⟩
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨w, rfl | ⟨hw_sq, _⟩, rfl⟩
    · exact ⟨p, Or.inr ⟨ha_sq, ha_pos⟩, by simp⟩
    · let b : ℝ × ℝ := Multiplicative.toAdd w
      obtain ⟨hsum_sq, hsum_pos⟩ := hball (prod_dist_add_lt_of_sq_lt hδ hw_sq)
      refine ⟨p * w, Or.inr ⟨hsum_sq, hsum_pos⟩, ?_⟩
      simp [mul_assoc]

/-- The translated half-disks form a topological basis for `halfDiskTopology`. -/
theorem isTopologicalBasis_halfDisk :
    @TopologicalSpace.IsTopologicalBasis (Multiplicative (ℝ × ℝ))
      halfDiskTopology halfDiskBasis := by
  refine @TopologicalSpace.IsTopologicalBasis.mk (Multiplicative (ℝ × ℝ))
    halfDiskTopology halfDiskBasis ?_ ?_ rfl
  · rintro _ ⟨x₁, r₁, hr₁, rfl⟩ _ ⟨x₂, r₂, hr₂, rfl⟩ z ⟨hz₁, hz₂⟩
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := exists_halfDisk_subset_translate hr₁ hz₁
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := exists_halfDisk_subset_translate hr₂ hz₂
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨(fun y ↦ z * y) '' halfDisk δ, ⟨z, δ, hδ, rfl⟩,
      ⟨1, one_mem_halfDisk δ, mul_one z⟩, fun w hw ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
    · rcases hw with ⟨p, hp, rfl⟩
      exact ⟨p, halfDisk_mono hδ (min_le_left δ₁ δ₂) hp, rfl⟩
    · rcases hw with ⟨p, hp, rfl⟩
      exact ⟨p, halfDisk_mono hδ (min_le_right δ₁ δ₂) hp, rfl⟩
  · ext x
    simp only [Set.mem_sUnion, halfDiskBasis, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨(fun y ↦ x * y) '' halfDisk 1, ⟨x, 1, zero_lt_one, rfl⟩,
      ⟨1, one_mem_halfDisk 1, mul_one x⟩⟩

private lemma halfDiskTopology_nhds_hasBasis (x : Multiplicative (ℝ × ℝ)) :
    (@nhds (Multiplicative (ℝ × ℝ)) halfDiskTopology x).HasBasis
      (fun r : ℝ ↦ 0 < r) (fun r ↦ (fun y ↦ x * y) '' halfDisk r) := by
  let _ : TopologicalSpace (Multiplicative (ℝ × ℝ)) := halfDiskTopology
  rw [Filter.hasBasis_iff]
  intro s
  rw [isTopologicalBasis_halfDisk.nhds_hasBasis.mem_iff]
  constructor
  · rintro ⟨_, ⟨⟨z, r, hr, rfl⟩, hx⟩, hsub⟩
    obtain ⟨δ, hδ, hsub_δ⟩ := exists_halfDisk_subset_translate hr hx
    exact ⟨δ, hδ, hsub_δ.trans hsub⟩
  · rintro ⟨r, hr, hsub⟩
    exact ⟨(fun y ↦ x * y) '' halfDisk r,
      ⟨⟨x, r, hr, rfl⟩, ⟨1, one_mem_halfDisk r, mul_one x⟩⟩, hsub⟩

/-- At `1`, `{halfDisk r | r > 0}` is a neighborhood basis for `halfDiskTopology`. -/
theorem halfDiskTopology_hasBasis_nhds_one :
    (@nhds (Multiplicative (ℝ × ℝ)) halfDiskTopology 1).HasBasis
      (· ∈ halfDiskBasisAtOne) id := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [(halfDiskTopology_nhds_hasBasis 1).mem_iff]
  constructor
  · rintro ⟨r, hr, hsub⟩
    refine ⟨halfDisk r, ⟨r, hr, rfl⟩, ?_⟩
    have h1_mul : (fun y ↦ (1 : Multiplicative (ℝ × ℝ)) * y) '' halfDisk r = halfDisk r := by
      ext y; simp
    rwa [← h1_mul]
  · rintro ⟨_, ⟨r, hr, rfl⟩, hsub⟩
    refine ⟨r, hr, ?_⟩
    have h1_mul : (fun y ↦ (1 : Multiplicative (ℝ × ℝ)) * y) '' halfDisk r = halfDisk r := by
      ext y; simp
    rwa [h1_mul]

private lemma halfDisk_mul_subset {r : ℝ} (hr : 0 < r) :
    halfDisk (r / 2) * halfDisk (r / 2) ⊆ halfDisk r := by
  rintro _ ⟨u, rfl | ⟨hu_sq, hu_pos⟩, v, rfl | ⟨hv_sq, hv_pos⟩, rfl⟩
  · exact Or.inl (mul_one 1)
  · dsimp only
    rw [one_mul]
    exact halfDisk_mono (half_pos hr) (by linarith) (Or.inr ⟨hv_sq, hv_pos⟩)
  · dsimp only
    rw [mul_one]
    exact halfDisk_mono (half_pos hr) (by linarith) (Or.inr ⟨hu_sq, hu_pos⟩)
  · refine Or.inr ⟨?_, add_pos hu_pos hv_pos⟩
    have h1 : ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1) ^ 2 ≤
        2 * (Multiplicative.toAdd u).1 ^ 2 + 2 * (Multiplicative.toAdd v).1 ^ 2 := by
      nlinarith [sq_nonneg ((Multiplicative.toAdd u).1 - (Multiplicative.toAdd v).1)]
    have h2 : ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2) ^ 2 ≤
        2 * (Multiplicative.toAdd u).2 ^ 2 + 2 * (Multiplicative.toAdd v).2 ^ 2 := by
      nlinarith [sq_nonneg ((Multiplicative.toAdd u).2 - (Multiplicative.toAdd v).2)]
    change ((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1) ^ 2 +
      ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2) ^ 2 < r ^ 2
    nlinarith

/-- **Example 5.15** (`\cite[Example 2.2]{F}`): `(Multiplicative (ℝ × ℝ), halfDiskTopology)`
carries an almost topological group structure with the Euclidean topology `γ`. -/
def halfDiskAlmostTopologicalGroupStructure :
    AlmostTopologicalGroupStructure (Multiplicative (ℝ × ℝ)) where
  tau := halfDiskTopology
  gamma := inferInstance
  betaOne := halfDiskBasisAtOne
  continuousMul_tau := by
    refine @ContinuousMul.mk (Multiplicative (ℝ × ℝ)) halfDiskTopology _ ?_
    rw [@continuous_iff_continuousAt (Multiplicative (ℝ × ℝ) × Multiplicative (ℝ × ℝ))
      (Multiplicative (ℝ × ℝ)) (@instTopologicalSpaceProd _ _ halfDiskTopology halfDiskTopology)
      halfDiskTopology]
    rintro ⟨x₀, y₀⟩
    change Tendsto (fun p : Multiplicative (ℝ × ℝ) × Multiplicative (ℝ × ℝ) ↦ p.1 * p.2)
      (@nhds _ (@instTopologicalSpaceProd _ _ halfDiskTopology halfDiskTopology) (x₀, y₀))
      (@nhds _ halfDiskTopology (x₀ * y₀))
    rw [@nhds_prod_eq _ _ halfDiskTopology halfDiskTopology]
    rw [((halfDiskTopology_nhds_hasBasis x₀).prod
      (halfDiskTopology_nhds_hasBasis y₀)).tendsto_iff
      (halfDiskTopology_nhds_hasBasis (x₀ * y₀))]
    intro r hr
    refine ⟨(r / 2, r / 2), ⟨half_pos hr, half_pos hr⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    refine ⟨u * v, halfDisk_mul_subset hr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    dsimp only
    ac_rfl
  isTopologicalGroup_gamma := inferInstance
  t2Space_gamma := inferInstance
  tau_le_gamma := by
    intro O hO
    have hbasis := isTopologicalBasis_halfDisk
    rw [(by
      let _ : TopologicalSpace (Multiplicative (ℝ × ℝ)) := halfDiskTopology
      exact hbasis.isOpen_iff : @IsOpen _ halfDiskTopology O ↔ _)]
    intro x hxO
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (Multiplicative.toAdd x) hxO
    refine ⟨(fun y ↦ x * y) '' halfDisk r, ⟨x, r, hr, rfl⟩,
      ⟨1, one_mem_halfDisk r, mul_one x⟩, ?_⟩
    rintro _ ⟨w, rfl | ⟨hw_sq, _⟩, rfl⟩
    · simpa using hxO
    · apply hball
      rw [Metric.mem_ball]
      exact prod_dist_add_lt_of_sq_lt hr hw_sq
  hasBasis_nhds_one := halfDiskTopology_hasBasis_nhds_one
  isOpen_gamma_sdiff_one := by
    rintro _ ⟨r, hr, rfl⟩
    have heq :
        halfDisk r \ {(1 : Multiplicative (ℝ × ℝ))} =
          {p : Multiplicative (ℝ × ℝ) |
            (Multiplicative.toAdd p).1 ^ 2 + (Multiplicative.toAdd p).2 ^ 2 < r ^ 2 ∧
              0 < (Multiplicative.toAdd p).1} := by
      ext p
      simp only [halfDisk, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl | h, hne⟩
        · exact False.elim (hne rfl)
        · exact h
      · rintro ⟨hsq, hpos⟩
        refine ⟨Or.inr ⟨hsq, hpos⟩, fun hp ↦ ?_⟩
        rw [hp] at hpos
        simp at hpos
    rw [heq]
    exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isOpen_lt continuous_const continuous_fst)

/-- **Example 5.15**: `(Multiplicative (ℝ × ℝ), halfDiskTopology)` is Hausdorff. -/
theorem t2Space_halfDiskTopology :
    @T2Space (Multiplicative (ℝ × ℝ)) halfDiskTopology :=
  halfDiskAlmostTopologicalGroupStructure.t2Space_tau

/-- **Example 5.15**: `(Multiplicative (ℝ × ℝ), halfDiskTopology)` is not regular. -/
theorem not_regularSpace_halfDiskTopology :
    ¬@RegularSpace (Multiplicative (ℝ × ℝ)) halfDiskTopology := by
  let _ : TopologicalSpace (Multiplicative (ℝ × ℝ)) := halfDiskTopology
  intro hreg
  have h1_open : IsOpen (halfDisk 1) := by
    have heq : (fun y ↦ (1 : Multiplicative (ℝ × ℝ)) * y) '' halfDisk 1 = halfDisk 1 := by
      ext y; simp
    rw [← heq]
    exact isTopologicalBasis_halfDisk.isOpen ⟨1, 1, zero_lt_one, rfl⟩
  let F : Set (Multiplicative (ℝ × ℝ)) := (halfDisk 1)ᶜ
  have hF_closed : IsClosed F := h1_open.isClosed_compl
  have h1_not_F : (1 : Multiplicative (ℝ × ℝ)) ∉ F :=
    notMem_compl_iff.mpr (one_mem_halfDisk 1)
  have hdisj_nhds : Disjoint (𝓝ˢ F) (𝓝 (1 : Multiplicative (ℝ × ℝ))) :=
    hreg.regular hF_closed h1_not_F
  rw [Filter.disjoint_iff] at hdisj_nhds
  obtain ⟨V, hVF, U, hU_nhds, hdisj⟩ := hdisj_nhds
  rw [halfDiskTopology_hasBasis_nhds_one.mem_iff] at hU_nhds
  obtain ⟨_, ⟨r, hr, rfl⟩, hU_sub⟩ := hU_nhds
  let δ : ℝ := min r 1
  have hδ : 0 < δ := lt_min hr zero_lt_one
  have hδ_U : halfDisk δ ⊆ U := (halfDisk_mono hδ (min_le_left r 1)).trans hU_sub
  let y : Multiplicative (ℝ × ℝ) := Multiplicative.ofAdd (0, δ / 2)
  have hyF : y ∈ F := by
    rintro (hy1 | ⟨_, hy_pos⟩)
    · have h0 : δ / 2 = 0 :=
        congrArg (fun p : Multiplicative (ℝ × ℝ) ↦ (Multiplicative.toAdd p).2) hy1
      linarith
    · simp [y] at hy_pos
  have hyV : V ∈ 𝓝 y := mem_nhdsSet_iff_forall.mp hVF y hyF
  rw [(halfDiskTopology_nhds_hasBasis y).mem_iff] at hyV
  obtain ⟨ε, hε, hV_sub⟩ := hyV
  let η : ℝ := min (δ / 2) (ε / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε)
  let z : Multiplicative (ℝ × ℝ) := Multiplicative.ofAdd (η, δ / 2)
  have hzU : z ∈ U := by
    apply hδ_U
    refine Or.inr ⟨?_, hη⟩
    simp only [z, toAdd_ofAdd]
    have hη_le : η ≤ δ / 2 := min_le_left (δ / 2) (ε / 2)
    nlinarith
  have hzV : z ∈ V := by
    apply hV_sub
    refine ⟨Multiplicative.ofAdd (η, 0), Or.inr ⟨?_, hη⟩, ?_⟩
    · simp only [toAdd_ofAdd]
      have hη_le : η ≤ ε / 2 := min_le_right (δ / 2) (ε / 2)
      nlinarith
    · ext <;> simp [y, z]
  exact Set.disjoint_left.mp hdisj hzV hzU

end Example515

end Papers.arxiv_2308_12799
