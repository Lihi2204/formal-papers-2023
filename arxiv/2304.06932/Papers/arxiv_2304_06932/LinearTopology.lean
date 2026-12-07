module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gallup, "The Grothendieck Ring of
   Certain Non-Noetherian Group-Graded Algebras via $K$-Series", arXiv:2304.06932 (v2),
   https://arxiv.org/abs/2304.06932. Original paper copyright (c) 2023 Nathaniel Gallup, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Linear Topological Modules and Directed Filtrations

This module formalizes the theory of directed filtrations of `R`-modules, their associated
`F`-adic topologies, linear topological modules, net and series convergence, Hausdorff criteria,
continuity of scalar multiplication, and filtered group homomorphism transport from
`arXiv:2304.06932v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.06932».DirectedFiltration`: a nonempty directed preorder `D` equipped with an
  antitone family `D → Submodule R M` of `R`-submodules of `M`.
* `Papers.«arxiv-2304.06932».DirectedFiltration.moduleFilterBasis` and
  `Papers.«arxiv-2304.06932».DirectedFiltration.adicTopology`: the `ModuleFilterBasis` (over `R`
  with the discrete topology) and induced `F`-adic topology on `M`.
* `Papers.«arxiv-2304.06932».isTopologicalBasis_cosets`,
  `Papers.«arxiv-2304.06932».isTopologicalAddGroup_adicTopology`, and
  `Papers.«arxiv-2304.06932».continuousSMul_adicTopology`: coset topological basis and topological
  `R`-module structure for the `F`-adic topology.
* `Papers.«arxiv-2304.06932».IsLinearTopologicalModule`: linear topological `R`-modules, together
  with net (`tendsto_adicTopology_iff`) and series (`hasSum_adicTopology_iff`) convergence criteria.
* `Papers.«arxiv-2304.06932».t2Space_adicTopology_iff_tendsto_unique` and
  `Papers.«arxiv-2304.06932».t2Space_adicTopology_iff_iInf_eq_bot`: Hausdorff characterizations via
  uniqueness of net limits and vanishing submodule intersection `⨅ d, F.submod d = ⊥`.
* `Papers.«arxiv-2304.06932».continuous_smul_const_adicTopology`,
  `Papers.«arxiv-2304.06932».hasSum_smul_adicTopology`, and filtered `AddMonoidHom` / `AddEquiv`
  transport theorems (`continuous_addMonoidHom_adicTopology`,
  `hasSum_map_addMonoidHom_adicTopology`, `DirectedFiltration.homeomorphOfAddEquiv`,
  `hasSum_map_addEquiv_adicTopology_iff`, `t2Space_adicTopology_iff_of_addEquiv`).

## Source correspondence

* Section 10.2, Definition of directed filtration and filtered `R`-module: `DirectedFiltration`.
* Section 10.2, Proposition 24 (`\label{prop: filtered modules give topological modules}`):
  `isTopologicalBasis_cosets`, `mem_nhds_adicTopology_iff`, `isOpen_adicTopology_iff`,
  `isTopologicalAddGroup_adicTopology`, `continuousSMul_adicTopology`.
* Section 10.2, Definition 14 and convergence of nets/series: `IsLinearTopologicalModule`,
  `DirectedFiltration.isLinearTopologicalModule`, `tendsto_adicTopology_iff`,
  `hasSum_adicTopology_iff`.
* Section 10.2, Proposition 25 (`\label{prop: hausdorff if and only if all nets converge}`):
  `t2Space_adicTopology_iff_tendsto_unique`.
* Section 10.2, Proposition 26
  (`\label{prop: hausdorff if and only if intersection of subspaces is zero}`):
  `t2Space_adicTopology_iff_iInf_eq_bot`, `DirectedFiltration.hasSum_unique`.
* Section 10.3, Lemma 19 (`\label{lem: multiplication by r is continuous}`):
  `continuous_smul_const_adicTopology`.
* Section 10.3, Lemma 20 (`\label{lem: multiply a convergent series by an element}`):
  `hasSum_smul_adicTopology`.
-/

public section

namespace Papers.arxiv_2304_06932

open Set Filter
open scoped Pointwise Topology

/-! ### Directed filtrations and the `F`-adic topology -/

/-- A directed filtration of an `R`-module `M` indexed by a nonempty directed preorder `D`: an
order-reversing map `D → Submodule R M`. -/
structure DirectedFiltration (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M]
    (D : Type*) [Preorder D] where
  /-- The indexing preorder is nonempty. -/
  nonempty : Nonempty D
  /-- Every pair of indices admits a common upper bound. -/
  directed : IsDirected D (· ≤ ·)
  /-- The order-reversing family of `R`-submodules of `M`. -/
  submod : D → Submodule R M
  /-- Larger indices give smaller submodules. -/
  antitone : Antitone submod

namespace DirectedFiltration

section General

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {D : Type*} [Preorder D]

/-- Coercion from a directed filtration to its underlying family of submodules. -/
instance instCoeFun : CoeFun (DirectedFiltration R M D) (fun _ ↦ D → Submodule R M) where
  coe := DirectedFiltration.submod

@[simp]
theorem coe_mk (hne : Nonempty D) (hdir : IsDirected D (· ≤ ·)) (s : D → Submodule R M)
    (hant : Antitone s) :
    ((DirectedFiltration.mk hne hdir s hant : DirectedFiltration R M D) : D → Submodule R M) = s :=
  rfl

/-- Two directed filtrations on the same indexing preorder agree iff they assign the same submodule
to every index. -/
@[ext]
theorem ext {F₁ F₂ : DirectedFiltration R M D} (h : ∀ d : D, F₁.submod d = F₂.submod d) :
    F₁ = F₂ := by
  cases F₁
  cases F₂
  congr
  exact funext h

/-- Monotonicity of a directed filtration in reverse order: if `d ≤ e`, then
`F.submod e ≤ F.submod d`. -/
theorem submod_le_of_le (F : DirectedFiltration R M D) {d e : D} (h : d ≤ e) :
    F.submod e ≤ F.submod d :=
  F.antitone h

/-- Any two indices in a directed filtration admit a common upper bound. -/
theorem exists_ge (F : DirectedFiltration R M D) (d e : D) : ∃ t : D, d ≤ t ∧ e ≤ t :=
  F.directed.directed d e

/-- Any two filtration submodules contain a common filtration submodule in their intersection. -/
theorem exists_submod_le_inf (F : DirectedFiltration R M D) (d e : D) :
    ∃ t : D, F.submod t ≤ F.submod d ⊓ F.submod e := by
  obtain ⟨t, hdt, het⟩ := F.exists_ge d e
  exact ⟨t, le_inf (F.antitone hdt) (F.antitone het)⟩

/-- The `AddGroupFilterBasis` on `M` whose filter basis sets at `0` are the carrier sets of
`F.submod d` for `d : D`. -/
@[instance_reducible]
def addGroupFilterBasis (F : DirectedFiltration R M D) : AddGroupFilterBasis M where
  sets := Set.range fun d : D ↦ (F.submod d : Set M)
  nonempty := let ⟨d₀⟩ := F.nonempty; ⟨F.submod d₀, d₀, rfl⟩
  inter_sets := by
    rintro _ _ ⟨d, rfl⟩ ⟨e, rfl⟩
    obtain ⟨t, ht⟩ := F.exists_submod_le_inf d e
    exact ⟨F.submod t, ⟨t, rfl⟩, ht⟩
  zero' := by rintro _ ⟨d, rfl⟩; exact (F.submod d).zero_mem
  add' := by
    rintro _ ⟨d, rfl⟩
    refine ⟨F.submod d, ⟨d, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact (F.submod d).add_mem hy hz
  neg' := by rintro _ ⟨d, rfl⟩; exact ⟨F.submod d, ⟨d, rfl⟩, fun x hx ↦ (F.submod d).neg_mem hx⟩
  conj' := by
    rintro x₀ _ ⟨d, rfl⟩
    exact ⟨F.submod d, ⟨d, rfl⟩, fun x hx ↦ by simpa [add_neg_cancel_comm] using hx⟩

theorem addGroupFilterBasis_sets (F : DirectedFiltration R M D) :
    F.addGroupFilterBasis.sets = Set.range (fun d : D ↦ (F.submod d : Set M)) := by rfl

/-- The `ModuleFilterBasis` on `M` (over `R` equipped with the discrete topology `⊥`) whose filter
basis sets at `0` are the carrier sets of `F.submod d` for `d : D`. -/
def moduleFilterBasis (F : DirectedFiltration R M D) :
    @ModuleFilterBasis R M _ (⊥ : TopologicalSpace R) _ _ := by
  let _ : TopologicalSpace R := ⊥
  have hdisc : DiscreteTopology R := ⟨rfl⟩
  refine { F.addGroupFilterBasis with smul' := ?_, smul_left' := ?_, smul_right' := ?_ }
  · rintro _ ⟨d, rfl⟩
    refine ⟨Set.univ, Filter.univ_mem, F.submod d, ⟨d, rfl⟩, ?_⟩
    rintro _ ⟨r, -, m, hm, rfl⟩
    exact (F.submod d).smul_mem r hm
  · rintro r _ ⟨d, rfl⟩
    exact ⟨F.submod d, ⟨d, rfl⟩, fun m hm ↦ (F.submod d).smul_mem r hm⟩
  · rintro m₀ _ ⟨d, rfl⟩
    rw [nhds_discrete, Filter.eventually_pure]
    simp

theorem moduleFilterBasis_sets (F : DirectedFiltration R M D) :
    F.moduleFilterBasis.sets = Set.range (fun d : D ↦ (F.submod d : Set M)) := by rfl

@[simp]
theorem mem_moduleFilterBasis_iff (F : DirectedFiltration R M D) {U : Set M} :
    @Membership.mem _ (@ModuleFilterBasis R M _ (⊥ : TopologicalSpace R) _ _) _
      F.moduleFilterBasis U ↔ ∃ d : D, (F.submod d : Set M) = U := by rfl

/-- The `F`-adic topology on `M` associated to a directed filtration `F`. -/
@[instance_reducible]
def adicTopology (F : DirectedFiltration R M D) : TopologicalSpace M :=
  F.moduleFilterBasis.topology'

theorem adicTopology_def (F : DirectedFiltration R M D) :
    F.adicTopology = F.moduleFilterBasis.topology' := by
  rfl

/-- The collection of all additive cosets `a + F.submod d` (`a : M`, `d : D`), forming a
topological basis for the `F`-adic topology on `M`. -/
def cosetBasis (F : DirectedFiltration R M D) : Set (Set M) :=
  {U | ∃ (a : M) (d : D), U = (a + ·) '' (F.submod d : Set M)}

theorem cosetBasis_def (F : DirectedFiltration R M D) :
    F.cosetBasis = {U | ∃ (a : M) (d : D), U = (a + ·) '' (F.submod d : Set M)} := by
  rfl

@[simp]
theorem mem_cosetBasis_iff (F : DirectedFiltration R M D) {U : Set M} :
    U ∈ F.cosetBasis ↔ ∃ (a : M) (d : D), U = (a + ·) '' (F.submod d : Set M) := by
  rfl

/-- Membership in the coset `a + F.submod d` is equivalent to `x - a ∈ F.submod d`. -/
theorem mem_coset_iff (F : DirectedFiltration R M D) (a : M) (d : D) (x : M) :
    x ∈ (a + ·) '' (F.submod d : Set M) ↔ x - a ∈ F.submod d := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    simpa using hm
  · intro hx
    exact ⟨x - a, hx, add_sub_cancel a x⟩

/-- If `z` lies in the coset `a + F.submod d`, then `z + F.submod d = a + F.submod d`. -/
theorem coset_eq_of_mem (F : DirectedFiltration R M D) {a z : M} {d : D}
    (hz : z ∈ (a + ·) '' (F.submod d : Set M)) :
    (z + ·) '' (F.submod d : Set M) = (a + ·) '' (F.submod d : Set M) := by
  rw [F.mem_coset_iff] at hz
  ext y
  simp only [F.mem_coset_iff]
  constructor <;> intro hy
  · have h := (F.submod d).add_mem hy hz
    simpa [sub_add_sub_cancel] using h
  · have h := (F.submod d).sub_mem hy hz
    simpa [sub_sub_sub_cancel_right] using h

/-- The neighborhoods of `x` in the `F`-adic topology have basis `x + F.submod d` for `d : D`. -/
theorem nhds_hasBasis (F : DirectedFiltration R M D) (x : M) :
    (@nhds M F.adicTopology x).HasBasis (fun _ : D ↦ True)
      (fun d ↦ (x + ·) '' (F.submod d : Set M)) := by
  have hB := F.addGroupFilterBasis.nhds_hasBasis x
  refine ⟨fun s ↦ ?_⟩
  change s ∈ @nhds M F.addGroupFilterBasis.topology x ↔ _
  rw [hB.mem_iff]
  constructor
  · rintro ⟨V, ⟨d, rfl⟩, hVs⟩
    exact ⟨d, trivial, hVs⟩
  · rintro ⟨d, -, hds⟩
    exact ⟨F.submod d, ⟨d, rfl⟩, hds⟩

/-- The neighborhoods of `0` in the `F`-adic topology have basis `F.submod d` for `d : D`. -/
theorem nhds_zero_hasBasis (F : DirectedFiltration R M D) :
    (@nhds M F.adicTopology 0).HasBasis (fun _ : D ↦ True)
      (fun d ↦ (F.submod d : Set M)) := by
  simpa using F.nhds_hasBasis 0

end General

end DirectedFiltration

section TopologicalModule

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {D : Type*} [Preorder D]

/-- Neighborhood characterization in the `F`-adic topology: `s` is a neighborhood of `x` if and
only if it contains a coset `x + F.submod d` for some `d : D`. -/
theorem mem_nhds_adicTopology_iff (F : DirectedFiltration R M D) {x : M} {s : Set M} :
    s ∈ @nhds M F.adicTopology x ↔ ∃ d : D, ∀ y : M, y - x ∈ F.submod d → y ∈ s := by
  rw [(F.nhds_hasBasis x).mem_iff]
  simp only [true_and]
  refine exists_congr fun d ↦ ?_
  constructor
  · intro h y hy
    exact h ((F.mem_coset_iff x d y).mpr hy)
  · intro h y hy
    exact h y ((F.mem_coset_iff x d y).mp hy)

/-- Open-set characterization in the `F`-adic topology: `s` is open if and only if around every
point `x ∈ s` there is an index `d : D` such that `x + F.submod d ⊆ s`. -/
theorem isOpen_adicTopology_iff (F : DirectedFiltration R M D) {s : Set M} :
    @IsOpen M F.adicTopology s ↔ ∀ x ∈ s, ∃ d : D, ∀ y : M, y - x ∈ F.submod d → y ∈ s := by
  let _ : TopologicalSpace M := F.adicTopology
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun x _ ↦ mem_nhds_adicTopology_iff F

/-- Every coset `a + F.submod d` is open in the `F`-adic topology. -/
theorem isOpen_coset_adicTopology (F : DirectedFiltration R M D) (a : M) (d : D) :
    @IsOpen M F.adicTopology ((a + ·) '' (F.submod d : Set M)) := by
  rw [isOpen_adicTopology_iff]
  intro x hx
  rw [F.mem_coset_iff] at hx
  refine ⟨d, fun y hy ↦ ?_⟩
  rw [F.mem_coset_iff]
  have h := (F.submod d).add_mem hy hx
  simpa [sub_add_sub_cancel] using h

/-- Every submodule `F.submod d` in the filtration is open in the `F`-adic topology. -/
theorem isOpen_submod_adicTopology (F : DirectedFiltration R M D) (d : D) :
    @IsOpen M F.adicTopology (F.submod d : Set M) := by
  simpa using isOpen_coset_adicTopology F 0 d

/-- The family of cosets `{a + F.submod d | a ∈ M, d ∈ D}` forms a topological basis for the
`F`-adic topology on `M`. -/
theorem isTopologicalBasis_cosets (F : DirectedFiltration R M D) :
    @TopologicalSpace.IsTopologicalBasis M F.adicTopology F.cosetBasis := by
  let _ : TopologicalSpace M := F.adicTopology
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨a, d, rfl⟩
    exact isOpen_coset_adicTopology F a d
  · intro a u hau hu
    have hu_nhds : u ∈ @nhds M F.adicTopology a := hu.mem_nhds hau
    obtain ⟨d, hd⟩ := (mem_nhds_adicTopology_iff F).mp hu_nhds
    refine ⟨(a + ·) '' (F.submod d : Set M), ⟨a, d, rfl⟩, ?_, ?_⟩
    · exact ⟨0, (F.submod d).zero_mem, add_zero a⟩
    · intro y hy
      exact hd y ((F.mem_coset_iff a d y).mp hy)

/-- Equipped with the `F`-adic topology, `M` is a topological additive group. -/
theorem isTopologicalAddGroup_adicTopology (F : DirectedFiltration R M D) :
    @IsTopologicalAddGroup M F.adicTopology _ :=
  F.addGroupFilterBasis.isTopologicalAddGroup

/-- Equipped with the `F`-adic topology and the discrete topology on `R`, scalar multiplication
`R × M → M` is continuous. -/
theorem continuousSMul_adicTopology (F : DirectedFiltration R M D) :
    @ContinuousSMul R M _ (⊥ : TopologicalSpace R) F.adicTopology := by
  let _ : TopologicalSpace R := ⊥
  let _ : TopologicalSpace M := F.adicTopology
  have hdisc : DiscreteTopology R := ⟨rfl⟩
  refine ContinuousSMul.mk ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨r, m⟩ s hs
  rw [Filter.mem_map]
  obtain ⟨d, hd⟩ := (mem_nhds_adicTopology_iff F).mp hs
  have hr : ({r} : Set R) ∈ nhds r := isOpen_discrete {r} |>.mem_nhds rfl
  have hm : (m + ·) '' (F.submod d : Set M) ∈ @nhds M F.adicTopology m :=
    (F.nhds_hasBasis m).mem_of_mem trivial
  refine Filter.mem_of_superset (prod_mem_nhds hr hm) ?_
  rintro ⟨r', m'⟩ ⟨hr', hm'⟩
  rcases Set.mem_singleton_iff.mp hr' with rfl
  rw [F.mem_coset_iff] at hm'
  apply hd (r' • m')
  rw [← smul_sub]
  exact (F.submod d).smul_mem r' hm'

end TopologicalModule

/-! ### Linear topological modules and convergence of nets and series -/

/-- A topological `R`-module `(M, tM)` is a linear topological `R`-module if its topology agrees
with the `F`-adic topology of some directed filtration of `M`. -/
def IsLinearTopologicalModule.{u, v} (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] [tM : TopologicalSpace M] : Prop :=
  ∃ (D : Type v) (_ : Preorder D) (F : DirectedFiltration R M D), F.adicTopology = tM

theorem isLinearTopologicalModule_def.{u, v} (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] [tM : TopologicalSpace M] :
    IsLinearTopologicalModule R M =
      ∃ (D : Type v) (_ : Preorder D) (F : DirectedFiltration R M D), F.adicTopology = tM := by rfl

@[simp]
theorem isLinearTopologicalModule_iff.{u, v} (R : Type u) [Ring R] (M : Type v) [AddCommGroup M]
    [Module R M] [tM : TopologicalSpace M] :
    IsLinearTopologicalModule R M ↔
      ∃ (D : Type v) (_ : Preorder D) (F : DirectedFiltration R M D), F.adicTopology = tM := by rfl

section TopologicalModule

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {D : Type*} [Preorder D]

/-- Reindexing any directed filtration `F : DirectedFiltration R M D` along its image in
`OrderDual (Set.range F.submod)` produces a directed filtration in `M`'s universe with the exact
same `F`-adic topology. -/
private def DirectedFiltration.reindexRange (F : DirectedFiltration R M D) :
    DirectedFiltration R M (OrderDual ↥(Set.range F.submod)) where
  nonempty := let ⟨d₀⟩ := F.nonempty; ⟨OrderDual.toDual ⟨F.submod d₀, d₀, rfl⟩⟩
  directed :=
    { directed := by
        rintro ⟨S₁, d₁, rfl⟩ ⟨S₂, d₂, rfl⟩
        obtain ⟨t, h₁, h₂⟩ := F.exists_ge d₁ d₂
        exact ⟨OrderDual.toDual ⟨F.submod t, t, rfl⟩, F.antitone h₁, F.antitone h₂⟩ }
  submod s := (OrderDual.ofDual s).1
  antitone _ _ h := h

private theorem DirectedFiltration.adicTopology_reindexRange (F : DirectedFiltration R M D) :
    F.reindexRange.adicTopology = F.adicTopology := by
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun s ↦ ?_
  rw [mem_nhds_adicTopology_iff, mem_nhds_adicTopology_iff]
  exact ⟨fun ⟨⟨_, d, rfl⟩, hd⟩ ↦ ⟨d, hd⟩, fun ⟨d, hd⟩ ↦ ⟨OrderDual.toDual ⟨_, d, rfl⟩, hd⟩⟩

/-- Every directed filtration `F` makes `(M, F.adicTopology)` a linear topological `R`-module. -/
theorem DirectedFiltration.isLinearTopologicalModule (F : DirectedFiltration R M D) :
    @IsLinearTopologicalModule R _ M _ _ F.adicTopology :=
  ⟨OrderDual ↥(Set.range F.submod), inferInstance, F.reindexRange, F.adicTopology_reindexRange⟩

/-- Filter convergence to `a` in the `F`-adic topology holds iff for every `d : D`, `x j - a`
eventually lies in `F.submod d`. -/
theorem tendsto_nhds_adicTopology_iff (F : DirectedFiltration R M D) {ι : Type*} {l : Filter ι}
    {x : ι → M} {a : M} :
    Filter.Tendsto x l (@nhds M F.adicTopology a) ↔
      ∀ d : D, ∀ᶠ j in l, x j - a ∈ F.submod d := by
  rw [(F.nhds_hasBasis a).tendsto_right_iff]
  simp only [Set.mem_image, true_imp_iff]
  refine forall_congr' fun d ↦ Filter.eventually_congr (Filter.Eventually.of_forall fun j ↦ ?_)
  exact F.mem_coset_iff a d (x j)

/-- Net convergence characterization in the `F`-adic topology: a net `x : I → M` indexed by a
nonempty directed set `I` converges to `a` if and only if for every `d : D` there exists `i : I`
such that `x j - a ∈ F.submod d` for all `j ≥ i`. -/
theorem tendsto_adicTopology_iff (F : DirectedFiltration R M D) {I : Type*} [Preorder I]
    [Nonempty I] [IsDirected I (· ≤ ·)] {x : I → M} {a : M} :
    Filter.Tendsto x Filter.atTop (@nhds M F.adicTopology a) ↔
      ∀ d : D, ∃ i : I, ∀ j : I, i ≤ j → x j - a ∈ F.submod d := by
  rw [tendsto_nhds_adicTopology_iff]
  exact forall_congr' fun _ ↦ Filter.eventually_atTop

/-- Series convergence characterization in the `F`-adic topology: the unconditional series
`∑ a, f a` converges to `x` if and only if for every `d : D` there exists a finite subset
`B : Finset A` such that `x - ∑ c ∈ C, f c ∈ F.submod d` whenever `B ⊆ C`. -/
theorem hasSum_adicTopology_iff (F : DirectedFiltration R M D) {A : Type*} {f : A → M} {x : M} :
    @HasSum M A _ F.adicTopology f x (SummationFilter.unconditional A) ↔
      ∀ d : D, ∃ B : Finset A, ∀ C : Finset A, B ⊆ C → x - (∑ c ∈ C, f c) ∈ F.submod d := by
  change Filter.Tendsto (fun C : Finset A ↦ ∑ c ∈ C, f c) Filter.atTop
      (@nhds M F.adicTopology x) ↔ _
  rw [tendsto_adicTopology_iff]
  refine forall_congr' fun d ↦ exists_congr fun B ↦ forall₂_congr fun C _ ↦ ?_
  exact ⟨fun h ↦ by simpa using (F.submod d).neg_mem h,
    fun h ↦ by simpa using (F.submod d).neg_mem h⟩

/-! ### Hausdorff criteria and uniqueness of limits -/

/-- The `F`-adic topology on `M` is Hausdorff if and only if the intersection of all submodules in
the filtration is zero (`⨅ d, F.submod d = ⊥`). -/
theorem t2Space_adicTopology_iff_iInf_eq_bot (F : DirectedFiltration R M D) :
    @T2Space M F.adicTopology ↔ (⨅ d : D, F.submod d) = ⊥ := by
  have hT2 := @AddGroupFilterBasis.t2Space_iff M _ F.adicTopology F.addGroupFilterBasis rfl
  rw [hT2, F.addGroupFilterBasis_sets]
  constructor
  · intro hInter
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hx0 : x ∈ ⋂₀ Set.range (fun d : D ↦ (F.submod d : Set M)) := by
      rintro U ⟨d, rfl⟩
      exact hx d
    rw [hInter, Set.mem_singleton_iff] at hx0
    exact (Submodule.mem_bot (R := R)).mpr hx0
  · intro hBot
    ext x
    simp only [Set.mem_sInter, Set.mem_singleton_iff]
    constructor
    · intro h
      have hx : x ∈ (⨅ d : D, F.submod d) :=
        (Submodule.mem_iInf F.submod).mpr fun d ↦ h (F.submod d) ⟨d, rfl⟩
      rw [hBot] at hx
      exact (Submodule.mem_bot (R := R)).mp hx
    · rintro rfl _ ⟨d, rfl⟩
      exact (F.submod d).zero_mem

/-- The `F`-adic topology on `M` is Hausdorff if and only if every net in `M` indexed by a nonempty
directed set converges to at most one point. -/
theorem t2Space_adicTopology_iff_tendsto_unique.{w} (F : DirectedFiltration R M D) :
    @T2Space M F.adicTopology ↔
      ∀ (I : Type w) [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] (x : I → M) (a b : M),
        Filter.Tendsto x Filter.atTop (@nhds M F.adicTopology a) →
        Filter.Tendsto x Filter.atTop (@nhds M F.adicTopology b) → a = b := by
  constructor
  · intro hT2 I _ _ _ x a b ha hb
    let _ : TopologicalSpace M := F.adicTopology
    exact tendsto_nhds_unique ha hb
  · intro hUnique
    rw [t2Space_adicTopology_iff_iInf_eq_bot, eq_bot_iff]
    intro z hz
    rw [Submodule.mem_iInf] at hz
    rw [Submodule.mem_bot]
    have h0 : Filter.Tendsto (fun _ : PUnit.{w + 1} ↦ (0 : M)) Filter.atTop
        (@nhds M F.adicTopology 0) := by
      rw [tendsto_adicTopology_iff]
      exact fun d ↦ ⟨PUnit.unit, fun _ _ ↦ by simp⟩
    have hz' : Filter.Tendsto (fun _ : PUnit.{w + 1} ↦ (0 : M)) Filter.atTop
        (@nhds M F.adicTopology z) := by
      rw [tendsto_adicTopology_iff]
      refine fun d ↦ ⟨PUnit.unit, fun _ _ ↦ ?_⟩
      simpa using (F.submod d).neg_mem (hz d)
    exact hUnique PUnit.{w + 1} (fun _ ↦ 0) z 0 hz' h0

/-- When `⨅ d, F.submod d = ⊥`, any net in `M` converges to at most one limit in the `F`-adic
topology. -/
theorem DirectedFiltration.tendsto_unique (F : DirectedFiltration R M D)
    (hF : (⨅ d : D, F.submod d) = ⊥) {I : Type*} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {x : I → M} {a b : M}
    (ha : Filter.Tendsto x Filter.atTop (@nhds M F.adicTopology a))
    (hb : Filter.Tendsto x Filter.atTop (@nhds M F.adicTopology b)) : a = b :=
  ((t2Space_adicTopology_iff_tendsto_unique F).mp
    ((t2Space_adicTopology_iff_iInf_eq_bot F).mpr hF)) I x a b ha hb

/-- When `⨅ d, F.submod d = ⊥`, any convergent series in `M` has a unique sum in the `F`-adic
topology. -/
theorem DirectedFiltration.hasSum_unique (F : DirectedFiltration R M D)
    (hF : (⨅ d : D, F.submod d) = ⊥) {A : Type*} {f : A → M} {x y : M}
    (hx : @HasSum M A _ F.adicTopology f x (SummationFilter.unconditional A))
    (hy : @HasSum M A _ F.adicTopology f y (SummationFilter.unconditional A)) : x = y := by
  let _ : TopologicalSpace M := F.adicTopology
  have hT2 : T2Space M := (t2Space_adicTopology_iff_iInf_eq_bot F).mpr hF
  exact hx.unique hy

/-! ### Continuity of scalar multiplication and series multiplication -/

/-- Left scalar multiplication `m ↦ r • m` by any fixed `r : R` is continuous on `M` in the
`F`-adic topology. -/
theorem continuous_smul_const_adicTopology (F : DirectedFiltration R M D) (r : R) :
    @Continuous M M F.adicTopology F.adicTopology (fun m ↦ r • m) := by
  let _ : TopologicalSpace R := ⊥
  let _ : TopologicalSpace M := F.adicTopology
  have _ : ContinuousSMul R M := continuousSMul_adicTopology F
  exact continuous_smul.comp (continuous_const.prodMk continuous_id)

/-- If a series `∑ a, f a` converges to `x` in the `F`-adic topology on `M`, then for any `r : R`
the scalar-multiplied series `∑ a, r • f a` converges to `r • x`. -/
theorem hasSum_smul_adicTopology (F : DirectedFiltration R M D) (r : R) {A : Type*}
    {f : A → M} {x : M}
    (hf : @HasSum M A _ F.adicTopology f x (SummationFilter.unconditional A)) :
    @HasSum M A _ F.adicTopology (fun a ↦ r • f a) (r • x) (SummationFilter.unconditional A) := by
  let _ : TopologicalSpace M := F.adicTopology
  have hcont : Continuous (fun m : M ↦ r • m) := continuous_smul_const_adicTopology F r
  have htend : Filter.Tendsto (fun B : Finset A ↦ r • ∑ b ∈ B, f b)
      (SummationFilter.unconditional A).filter (nhds (r • x)) :=
    (hcont.tendsto x).comp hf
  rw [HasSum]
  simpa only [Finset.smul_sum] using htend

end TopologicalModule

/-! ### Filtered additive homomorphisms, equivalences, and scalar restriction -/

section Transport

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
  {D : Type*} [Preorder D]
  {R' : Type*} [Ring R'] {M' : Type*} [AddCommGroup M'] [Module R' M']
  {D' : Type*} [Preorder D']

/-- Viewing an `R`-submodule filtration on `M` as a `ℤ`-submodule filtration preserves all
carrier sets and induces the identical `F`-adic topology. -/
def DirectedFiltration.toIntFiltration (F : DirectedFiltration R M D) :
    DirectedFiltration ℤ M D where
  nonempty := F.nonempty
  directed := F.directed
  submod d := (F.submod d).toAddSubgroup.toIntSubmodule
  antitone _ _ h := F.antitone h

theorem DirectedFiltration.toIntFiltration_def (F : DirectedFiltration R M D) :
    F.toIntFiltration.submod = fun d ↦ (F.submod d).toAddSubgroup.toIntSubmodule := by
  rfl

@[simp]
theorem DirectedFiltration.mem_toIntFiltration_submod (F : DirectedFiltration R M D) (d : D)
    (x : M) : x ∈ F.toIntFiltration.submod d ↔ x ∈ F.submod d := by
  rfl

@[simp]
theorem DirectedFiltration.coe_toIntFiltration_submod (F : DirectedFiltration R M D) (d : D) :
    (F.toIntFiltration.submod d : Set M) = (F.submod d : Set M) := by
  rfl

@[simp]
theorem DirectedFiltration.adicTopology_toIntFiltration (F : DirectedFiltration R M D) :
    F.toIntFiltration.adicTopology = F.adicTopology := by
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun s ↦ ?_
  simp only [mem_nhds_adicTopology_iff, mem_toIntFiltration_submod]

/-- Pulling back a filtration `F'` on `M'` along an additive group homomorphism `φ : M →+ M'`
produces a `ℤ`-filtration on `M` with submodules `φ⁻¹(F'.submod d')`. -/
def DirectedFiltration.comapAddMonoidHom {G : Type*} [AddCommGroup G]
    (F' : DirectedFiltration R' M' D') (φ : G →+ M') :
    DirectedFiltration ℤ G D' where
  nonempty := F'.nonempty
  directed := F'.directed
  submod d' := ((F'.submod d').toAddSubgroup.comap φ).toIntSubmodule
  antitone _ _ h _ hx := F'.antitone h hx

theorem DirectedFiltration.comapAddMonoidHom_def {G : Type*} [AddCommGroup G]
    (F' : DirectedFiltration R' M' D') (φ : G →+ M') :
    (F'.comapAddMonoidHom φ).submod =
      fun d' ↦ ((F'.submod d').toAddSubgroup.comap φ).toIntSubmodule := by
  rfl

@[simp]
theorem DirectedFiltration.mem_comapAddMonoidHom_submod {G : Type*} [AddCommGroup G]
    (F' : DirectedFiltration R' M' D') (φ : G →+ M') (d' : D') (x : G) :
    x ∈ (F'.comapAddMonoidHom φ).submod d' ↔ φ x ∈ F'.submod d' := by
  rfl

/-- An additive group homomorphism `φ : M →+ M'` that is compatible with directed filtrations `F`
and `F'` (for every `d' : D'` there exists `d : D` mapping `F.submod d` into `F'.submod d'`) is
continuous with respect to the `F`-adic and `F'`-adic topologies. -/
theorem continuous_addMonoidHom_adicTopology (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D') (φ : M →+ M')
    (hφ : ∀ d' : D', ∃ d : D, ∀ x ∈ F.submod d, φ x ∈ F'.submod d') :
    @Continuous M M' F.adicTopology F'.adicTopology φ := by
  let _ : TopologicalSpace M := F.adicTopology
  let _ : TopologicalSpace M' := F'.adicTopology
  rw [continuous_iff_continuousAt]
  intro a s hs
  rw [Filter.mem_map]
  obtain ⟨d', hd'⟩ := (mem_nhds_adicTopology_iff F').mp hs
  obtain ⟨d, hd⟩ := hφ d'
  refine (mem_nhds_adicTopology_iff F).mpr ⟨d, fun y hy ↦ ?_⟩
  apply hd' (φ y)
  rw [← map_sub]
  exact hd (y - a) hy

/-- A filtration-compatible additive group homomorphism `φ : M →+ M'` maps convergent unconditional
series in the `F`-adic topology to convergent unconditional series in the `F'`-adic topology. -/
theorem hasSum_map_addMonoidHom_adicTopology (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D') (φ : M →+ M')
    (hφ : ∀ d' : D', ∃ d : D, ∀ x ∈ F.submod d, φ x ∈ F'.submod d')
    {A : Type*} {f : A → M} {x : M}
    (hf : @HasSum M A _ F.adicTopology f x (SummationFilter.unconditional A)) :
    @HasSum M' A _ F'.adicTopology (fun a ↦ φ (f a)) (φ x) (SummationFilter.unconditional A) := by
  let _ : TopologicalSpace M := F.adicTopology
  let _ : TopologicalSpace M' := F'.adicTopology
  have hcont : Continuous φ := continuous_addMonoidHom_adicTopology F F' φ hφ
  have htend : Filter.Tendsto (fun B : Finset A ↦ φ (∑ b ∈ B, f b))
      (SummationFilter.unconditional A).filter (nhds (φ x)) :=
    (hcont.tendsto x).comp hf
  rw [HasSum]
  simpa only [map_sum] using htend

/-- An additive equivalence `e : M ≃+ M'` that identifies `F.submod d` with `F'.submod d` for all
`d : D` induces a homeomorphism between `(M, F.adicTopology)` and `(M', F'.adicTopology)`. -/
def DirectedFiltration.homeomorphOfAddEquiv (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D) (e : M ≃+ M')
    (he : ∀ (d : D) (x : M), e x ∈ F'.submod d ↔ x ∈ F.submod d) :
    @Homeomorph M M' F.adicTopology F'.adicTopology := by
  let _ : TopologicalSpace M := F.adicTopology
  let _ : TopologicalSpace M' := F'.adicTopology
  refine
    { toEquiv := e.toEquiv
      continuous_toFun := continuous_addMonoidHom_adicTopology F F' e.toAddMonoidHom
        fun d ↦ ⟨d, fun x hx ↦ (he d x).mpr hx⟩
      continuous_invFun := continuous_addMonoidHom_adicTopology F' F e.symm.toAddMonoidHom
        fun d ↦ ⟨d, fun y hy ↦ (he d (e.symm y)).mp (by simpa using hy)⟩ }

theorem DirectedFiltration.homeomorphOfAddEquiv_toEquiv (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D) (e : M ≃+ M')
    (he : ∀ (d : D) (x : M), e x ∈ F'.submod d ↔ x ∈ F.submod d) :
    @Homeomorph.toEquiv M M' F.adicTopology F'.adicTopology
      (F.homeomorphOfAddEquiv F' e he) = e.toEquiv := by
  rfl

@[simp]
theorem DirectedFiltration.homeomorphOfAddEquiv_apply (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D) (e : M ≃+ M')
    (he : ∀ (d : D) (x : M), e x ∈ F'.submod d ↔ x ∈ F.submod d) (x : M) :
    F.homeomorphOfAddEquiv F' e he x = e x := by
  rfl

@[simp]
theorem DirectedFiltration.homeomorphOfAddEquiv_symm_apply (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D) (e : M ≃+ M')
    (he : ∀ (d : D) (x : M), e x ∈ F'.submod d ↔ x ∈ F.submod d) (y : M') :
    @Homeomorph.symm M M' F.adicTopology F'.adicTopology
      (F.homeomorphOfAddEquiv F' e he) y = e.symm y := by
  rfl

/-- An additive equivalence `e : M ≃+ M'` preserving and reflecting filtration membership preserves
and reflects unconditional series convergence (`HasSum`). -/
theorem hasSum_map_addEquiv_adicTopology_iff (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D) (e : M ≃+ M')
    (he : ∀ (d : D) (x : M), e x ∈ F'.submod d ↔ x ∈ F.submod d)
    {A : Type*} {f : A → M} {x : M} :
    @HasSum M' A _ F'.adicTopology (fun a ↦ e (f a)) (e x) (SummationFilter.unconditional A) ↔
      @HasSum M A _ F.adicTopology f x (SummationFilter.unconditional A) := by
  constructor
  · intro hf'
    have h := hasSum_map_addMonoidHom_adicTopology F' F e.symm.toAddMonoidHom
      (fun d ↦ ⟨d, fun y hy ↦ (he d (e.symm y)).mp (by simpa using hy)⟩) hf'
    simpa using h
  · exact hasSum_map_addMonoidHom_adicTopology F F' e.toAddMonoidHom
      fun d ↦ ⟨d, fun y hy ↦ (he d y).mpr hy⟩

/-- An additive equivalence `e : M ≃+ M'` preserving and reflecting filtration membership preserves
and reflects the Hausdorff (`T2Space`) property of the `F`-adic topology. -/
theorem t2Space_adicTopology_iff_of_addEquiv (F : DirectedFiltration R M D)
    (F' : DirectedFiltration R' M' D) (e : M ≃+ M')
    (he : ∀ (d : D) (x : M), e x ∈ F'.submod d ↔ x ∈ F.submod d) :
    @T2Space M F.adicTopology ↔ @T2Space M' F'.adicTopology := by
  let _ : TopologicalSpace M := F.adicTopology
  let _ : TopologicalSpace M' := F'.adicTopology
  let hHomeo := F.homeomorphOfAddEquiv F' e he
  exact ⟨fun _ ↦ hHomeo.t2Space, fun _ ↦ hHomeo.symm.t2Space⟩

end Transport

end Papers.arxiv_2304_06932
