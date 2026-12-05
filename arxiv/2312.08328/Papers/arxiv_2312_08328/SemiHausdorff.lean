module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Clontz, "Non-Hausdorff $T_1$
   Properties", arXiv:2312.08328 (v1), https://arxiv.org/abs/2312.08328. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08328.Defs
public import Papers.arxiv_2312_08328.KHausdorff

import PaperLib.SetTheory.Ordinal.Compactification

/-!
# Semi-Hausdorff Spaces and Counterexamples

This module formalizes Section 5 (Semi-Hausdorff spaces) of Steven Clontz, *Non-Hausdorff $T_1$
Properties* (`arXiv:2312.08328v1`), proved under standard Lean axioms.

All general properties are stated on their canonical `Mathlib` and `PaperLib` carriers
(`TopologicalSpace.IsRegularOpen`, `TopologicalSpace.IsSemiregularSpace`,
`TopologicalSpace.IsSemiHausdorffSpace`, `TopologicalSpace.IsRCSpace`,
`TopologicalSpace.IsHyperconnectedSpace`, and `TopologicalSpace.IsNowhereLocallyCompactSpace`),
while faithfully proving every step of the paper's reasoning:

1. Regular open, semiregular (P10), and semi-Hausdorff (P169) characterizations, showing that all
   $T_1$ semiregular spaces are semi-Hausdorff and proving $T_2 \Rightarrow sH \Rightarrow T_1$.
2. Verification that `SpaceS97` is $RC$, semiregular (via regular open grid singletons, regular
   open neighborhoods of `inftyY` omitting row $0$, and regular open neighborhoods of `inftyX`
   omitting column $0$), and therefore semi-Hausdorff without being $T_2$.
3. Analysis of the point-doubling construction `DoublePoint X x₀` at a non-isolated point $x_0$:
   preservation of $T_1$, failure of $T_2$ and $sH$ (every regular open neighborhood of `orig x₀`
   contains `dup`), and failure of $RC$ (retracting `dup` to `orig x₀` onto the non-closed copy of
   $X$), specialized to `SpaceS37` via non-isolation of $\omega_1$ in `OmegaOneSucc`.
4. Proof that every nonempty hyperconnected semi-Hausdorff space is a singleton, deducing that
   `CocountableSpace α` on uncountable $\alpha$ (`SpaceS17`) fails to be semi-Hausdorff.
5. Characterization of nowhere locally compact spaces, proof that the one-point compactification
   `OnePoint X` of a nonempty nowhere locally compact space is not semi-Hausdorff, and deduction
   that `SpaceS29` (`OnePoint ℚ`) is compact and $RC$ yet not semi-Hausdorff.
6. Verification of Counterexample `SpaceS185`: compactness, $T_1$, semiregularity, semi-Hausdorff,
   failure of $US$ (the diagonal sequence $(n, n)$ converges to both `inftyX` and `inftyY`), and
   failure of $RC$ via the continuous coordinatewise-maximum retraction onto the non-closed
   diagonal $\{(n, n) : n < \omega\} \cup \{\infty_y\}$.

## Main declarations

- `Papers.arxiv_2312_08328.isRegularOpen_iff_isOpen_and_eq_interior_closure`,
  `Papers.arxiv_2312_08328.isSemiregularSpace_iff_basis_regularOpen`,
  `Papers.arxiv_2312_08328.isSemiHausdorffSpace_iff_regularOpen_sep`.
- `Papers.arxiv_2312_08328.semiregular_t1_isSemiHausdorffSpace`,
  `Papers.arxiv_2312_08328.t2_semiHausdorff_t1_chain`.
- `Papers.arxiv_2312_08328.SpaceS97.instIsRCSpace`,
  `Papers.arxiv_2312_08328.SpaceS97.instIsSemiregularSpace`,
  `Papers.arxiv_2312_08328.SpaceS97.instIsSemiHausdorffSpace`.
- `Papers.arxiv_2312_08328.DoublePoint.instT1Space`,
  `Papers.arxiv_2312_08328.DoublePoint.not_isSemiHausdorffSpace`,
  `Papers.arxiv_2312_08328.DoublePoint.not_isRCSpace`,
  `Papers.arxiv_2312_08328.OmegaOneSucc.not_isOpen_singleton_topPt`,
  `Papers.arxiv_2312_08328.SpaceS37.not_isSemiHausdorffSpace`,
  `Papers.arxiv_2312_08328.SpaceS37.not_isRCSpace`.
- `Papers.arxiv_2312_08328.subsingleton_of_isHyperconnectedSpace_isSemiHausdorffSpace`,
  `Papers.arxiv_2312_08328.uniqueOfNonemptyHyperconnectedSemiHausdorff`,
  `Papers.arxiv_2312_08328.SpaceS17.not_isSemiHausdorffSpace`.
- `Papers.arxiv_2312_08328.not_isSemiHausdorffSpace_onePoint_of_isNowhereLocallyCompact`,
  `Papers.arxiv_2312_08328.SpaceS29.instIsRCSpace`,
  `Papers.arxiv_2312_08328.SpaceS29.not_isSemiHausdorffSpace`.
- `Papers.arxiv_2312_08328.SpaceS185.instCompactSpace`,
  `Papers.arxiv_2312_08328.SpaceS185.instT1Space`,
  `Papers.arxiv_2312_08328.SpaceS185.instIsSemiregularSpace`,
  `Papers.arxiv_2312_08328.SpaceS185.instIsSemiHausdorffSpace`,
  `Papers.arxiv_2312_08328.SpaceS185.not_usSpace`,
  `Papers.arxiv_2312_08328.SpaceS185.not_isRCSpace`.

## Source correspondence

- `content.tex:622-636` (P10, P169): `isRegularOpen_iff_isOpen_and_eq_interior_closure`,
  `isSemiregularSpace_iff_basis_regularOpen`, `isSemiHausdorffSpace_iff_regularOpen_sep`.
- `content.tex:638-655`: `semiregular_t1_isSemiHausdorffSpace`,
  `isSemiHausdorffSpace_of_t2Space`, `t1Space_of_isSemiHausdorffSpace`,
  `t2_semiHausdorff_t1_chain`.
- `content.tex:657-684` (`SpaceS97`): `SpaceS97.instIsRCSpace`,
  `SpaceS97.isRegularOpen_singleton_grid`, `SpaceS97.isRegularOpen_of_inftyY_notMem_row_zero`,
  `SpaceS97.isRegularOpen_of_inftyX_notMem_col_zero`, `SpaceS97.instIsSemiregularSpace`,
  `SpaceS97.instIsSemiHausdorffSpace`, `exists_isSemiHausdorffSpace_not_t2Space`.
- `content.tex:686-702` (`DoublePoint`, `SpaceS37`): `DoublePoint.instT1Space`,
  `DoublePoint.not_t2Space`, `DoublePoint.not_isSemiHausdorffSpace`, `DoublePoint.not_isRCSpace`,
  `doublePoint_t1_not_t2_not_semiHausdorff_not_rc`, `OmegaOneSucc.not_isOpen_singleton_topPt`,
  `SpaceS37.not_isSemiHausdorffSpace`, `SpaceS37.not_isRCSpace`.
- `content.tex:709-726` (`SpaceS17`):
  `subsingleton_of_isHyperconnectedSpace_isSemiHausdorffSpace`,
  `uniqueOfNonemptyHyperconnectedSemiHausdorff`, `CocountableSpace.not_isSemiHausdorffSpace`,
  `SpaceS17.not_isSemiHausdorffSpace`.
- `content.tex:742-768` (`SpaceS29`): `isNowhereLocallyCompactSpace_iff_no_compact_nhds`,
  `not_isSemiHausdorffSpace_onePoint_of_isNowhereLocallyCompact`,
  `isNowhereLocallyCompactSpace_rat`, `SpaceS29.instIsRCSpace`,
  `SpaceS29.not_isSemiHausdorffSpace`.
- `content.tex:773-801`: `SpaceS185.instCompactSpace`, `SpaceS185.instT1Space`,
  `SpaceS185.instIsSemiregularSpace`, `SpaceS185.instIsSemiHausdorffSpace`,
  `SpaceS185.not_usSpace`, `SpaceS185.not_isRCSpace`,
  `spaceS185_compact_semiHausdorff_not_us_not_rc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08328

open Filter Set TopologicalSpace Topology
open scoped OnePoint

/-! ### 1. Regular Open Sets, Semiregular Spaces, and Semi-Hausdorff Spaces -/

/-- A subset of a topological space is regular open if and only if it is open and equal to the
interior of its closure. -/
theorem isRegularOpen_iff_isOpen_and_eq_interior_closure {X : Type*} [TopologicalSpace X]
    {U : Set X} :
    IsRegularOpen U ↔ IsOpen U ∧ interior (closure U) = U :=
  ⟨fun h ↦ ⟨h.isOpen, h.interior_closure⟩, fun h ↦ isRegularOpen_iff.mpr h.2⟩

/-- A topological space is semiregular if and only if its regular open sets form a topological
basis. -/
theorem isSemiregularSpace_iff_basis_regularOpen (X : Type*) [TopologicalSpace X] :
    IsSemiregularSpace X ↔ IsTopologicalBasis {U : Set X | IsRegularOpen U} :=
  isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen

/-- A topological space is semi-Hausdorff (`sH`) if and only if for every pair of distinct points
$x \neq y$, there exists a regular open neighborhood of $x$ omitting $y$. -/
theorem isSemiHausdorffSpace_iff_regularOpen_sep (X : Type*) [TopologicalSpace X] :
    IsSemiHausdorffSpace X ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ y ∉ U :=
  isSemiHausdorffSpace_iff_exists_isRegularOpen

/-- Every $T_1$ semiregular space is semi-Hausdorff: for $x \neq y$, the open neighborhood
$\{y\}^c$ of $x$ contains a regular open neighborhood of $x$ missing $y$. -/
theorem semiregular_t1_isSemiHausdorffSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [IsSemiregularSpace X] : IsSemiHausdorffSpace X := by
  refine isSemiHausdorffSpace_iff_exists_isRegularOpen.mpr fun x y hxy ↦ ?_
  have hcompl : ({y} : Set X)ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hxy
  obtain ⟨V, hVreg, hxV, hVsub⟩ :=
    isSemiregularSpace_iff_exists_isRegularOpen.mp ‹_› x ({y} : Set X)ᶜ hcompl
  exact ⟨V, hVreg, hxV, fun hyV ↦ hVsub hyV rfl⟩

/-- Every $T_2$ space is semi-Hausdorff: if $U$ and $V$ are disjoint open neighborhoods of $x$ and
$y$, then $\mathrm{cl}(U) \cap V = \emptyset$, so $\mathrm{int}(\mathrm{cl}(U))$ is a regular open
neighborhood of $x$ missing $y$. -/
theorem isSemiHausdorffSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    IsSemiHausdorffSpace X := by
  refine isSemiHausdorffSpace_iff_exists_isRegularOpen.mpr fun x y hxy ↦ ?_
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hxy
  refine ⟨interior (closure U), isRegularOpen_interior_closure U,
    interior_maximal subset_closure hUo hxU, fun hyInt ↦ ?_⟩
  exact Set.disjoint_left.mp (hdisj.closure_left hVo) (interior_subset hyInt) hyV

/-- Every semi-Hausdorff space is $T_1$, since distinct points are separated by regular open (hence
open) neighborhoods. -/
theorem t1Space_of_isSemiHausdorffSpace (X : Type*) [TopologicalSpace X] [IsSemiHausdorffSpace X] :
    T1Space X := by
  refine ⟨fun y ↦ isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)⟩
  obtain ⟨U, hUreg, hxU, hyU⟩ :=
    isSemiHausdorffSpace_iff_exists_isRegularOpen.mp ‹_› hx
  exact ⟨U, fun z hzU hzy ↦ hyU (hzy ▸ hzU), hUreg.isOpen, hxU⟩

/-- Combined implication chain $T_2 \Rightarrow sH \Rightarrow T_1$. -/
theorem t2_semiHausdorff_t1_chain (X : Type*) [TopologicalSpace X] :
    (T2Space X → IsSemiHausdorffSpace X) ∧ (IsSemiHausdorffSpace X → T1Space X) :=
  ⟨fun _ ↦ isSemiHausdorffSpace_of_t2Space X, fun _ ↦ t1Space_of_isSemiHausdorffSpace X⟩

/-! ### 2. Steen--Seebach Counterexample #99 (`SpaceS97`) Is `RC`, Semiregular, and `sH` -/

/-- `SpaceS97` is an $RC$ space because it is both compact and $KC$. -/
instance SpaceS97.instIsRCSpace : IsRCSpace SpaceS97 :=
  isRCSpace_of_compactSpace_kcSpace

/-- Every discrete grid singleton `{grid c r}` in `SpaceS97` is clopen and hence regular open. -/
theorem SpaceS97.isRegularOpen_singleton_grid (c r : ℕ) :
    IsRegularOpen ({SpaceS97.grid c r} : Set SpaceS97) :=
  IsClopen.isRegularOpen ⟨isClosed_singleton, SpaceS97.isOpen_singleton_grid c r⟩

/-- Any open neighborhood of `inftyY` in `SpaceS97` missing at least row $0$ is regular open:
`inftyX` cannot belong to the interior of its closure because every open neighborhood of `inftyX`
meets row $0$, where singletons are isolated. -/
theorem SpaceS97.isRegularOpen_of_inftyY_notMem_row_zero {U : Set SpaceS97} (hUo : IsOpen U)
    (hy : SpaceS97.inftyY ∈ U) (hrow0 : ∀ c : ℕ, SpaceS97.grid c 0 ∉ U) :
    IsRegularOpen U := by
  refine isRegularOpen_iff_isOpen_and_interior_closure_subset.mpr ⟨hUo, fun z hz ↦ ?_⟩
  cases z with
  | inftyY => exact hy
  | grid c r =>
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp (interior_subset hz) {SpaceS97.grid c r}
        (SpaceS97.isOpen_singleton_grid c r) rfl
    rwa [Set.mem_singleton_iff.mp hw_sing] at hwU
  | inftyX =>
    have hC_fin : {c : ℕ | SpaceS97.grid c 0 ∉ interior (closure U)}.Finite :=
      (SpaceS97.isOpen_iff.mp isOpen_interior).1 hz 0
    obtain ⟨c₀, hc₀⟩ := hC_fin.exists_notMem
    have hc₀_cl : SpaceS97.grid c₀ 0 ∈ closure U := interior_subset (not_not.mp hc₀)
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp hc₀_cl {SpaceS97.grid c₀ 0}
        (SpaceS97.isOpen_singleton_grid c₀ 0) rfl
    rw [Set.mem_singleton_iff.mp hw_sing] at hwU
    exact False.elim (hrow0 c₀ hwU)

/-- Any open neighborhood of `inftyX` in `SpaceS97` missing at least column $0$ is regular open:
`inftyY` cannot belong to the interior of its closure because every open neighborhood of `inftyY`
contains an entire row, including its column-$0$ entry. -/
theorem SpaceS97.isRegularOpen_of_inftyX_notMem_col_zero {U : Set SpaceS97} (hUo : IsOpen U)
    (hx : SpaceS97.inftyX ∈ U) (hcol0 : ∀ r : ℕ, SpaceS97.grid 0 r ∉ U) :
    IsRegularOpen U := by
  refine isRegularOpen_iff_isOpen_and_interior_closure_subset.mpr ⟨hUo, fun z hz ↦ ?_⟩
  cases z with
  | inftyX => exact hx
  | grid c r =>
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp (interior_subset hz) {SpaceS97.grid c r}
        (SpaceS97.isOpen_singleton_grid c r) rfl
    rwa [Set.mem_singleton_iff.mp hw_sing] at hwU
  | inftyY =>
    have hR_fin : {r : ℕ | ∃ c : ℕ, SpaceS97.grid c r ∉ interior (closure U)}.Finite :=
      (SpaceS97.isOpen_iff.mp isOpen_interior).2 hz
    obtain ⟨r₀, hr₀⟩ := hR_fin.exists_notMem
    have h0r₀ : SpaceS97.grid 0 r₀ ∈ interior (closure U) := by
      by_contra hnot
      exact hr₀ ⟨0, hnot⟩
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp (interior_subset h0r₀) {SpaceS97.grid 0 r₀}
        (SpaceS97.isOpen_singleton_grid 0 r₀) rfl
    rw [Set.mem_singleton_iff.mp hw_sing] at hwU
    exact False.elim (hcol0 r₀ hwU)

/-- `SpaceS97` is semiregular. -/
instance SpaceS97.instIsSemiregularSpace : IsSemiregularSpace SpaceS97 := by
  refine isSemiregularSpace_iff_exists_isRegularOpen.mpr fun x O hO ↦ ?_
  obtain ⟨V, hVO, hVo, hxV⟩ := mem_nhds_iff.mp hO
  cases x with
  | grid c r =>
    exact ⟨{SpaceS97.grid c r}, SpaceS97.isRegularOpen_singleton_grid c r, rfl,
      Set.singleton_subset_iff.mpr (hVO hxV)⟩
  | inftyY =>
    let U : Set SpaceS97 :=
      {z ∈ V | z ≠ SpaceS97.inftyX ∧ ∀ c : ℕ, z ≠ SpaceS97.grid c 0}
    have hUo : IsOpen U := by
      rw [SpaceS97.isOpen_iff]
      refine ⟨fun hxU ↦ False.elim (hxU.2.1 rfl), fun hyU ↦ ?_⟩
      refine ((SpaceS97.isOpen_iff.mp hVo).2 hyU.1 |>.insert 0).subset fun r ⟨c, hc⟩ ↦ ?_
      by_cases hr0 : r = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hr0)
      · refine Set.mem_insert_of_mem 0 ⟨c, fun hcV ↦ hc ⟨hcV, (fun h ↦ by cases h), ?_⟩⟩
        intro c' hEq
        exact hr0 (SpaceS97.grid.inj hEq).2
    have hyU : SpaceS97.inftyY ∈ U := ⟨hxV, (fun h ↦ by cases h), fun _ h ↦ by cases h⟩
    have hrow0 : ∀ c : ℕ, SpaceS97.grid c 0 ∉ U := fun c hc ↦ hc.2.2 c rfl
    exact ⟨U, SpaceS97.isRegularOpen_of_inftyY_notMem_row_zero hUo hyU hrow0, hyU,
      fun _ hz ↦ hVO hz.1⟩
  | inftyX =>
    let U : Set SpaceS97 :=
      {z ∈ V | z ≠ SpaceS97.inftyY ∧ ∀ r : ℕ, z ≠ SpaceS97.grid 0 r}
    have hUo : IsOpen U := by
      rw [SpaceS97.isOpen_iff]
      refine ⟨fun hxU r ↦ ?_, fun hyU ↦ False.elim (hyU.2.1 rfl)⟩
      refine ((SpaceS97.isOpen_iff.mp hVo).1 hxU.1 r |>.insert 0).subset fun c hc ↦ ?_
      by_cases hc0 : c = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hc0)
      · refine Set.mem_insert_of_mem 0 fun hcV ↦ hc ⟨hcV, (fun h ↦ by cases h), ?_⟩
        intro r' hEq
        exact hc0 (SpaceS97.grid.inj hEq).1
    have hxU : SpaceS97.inftyX ∈ U := ⟨hxV, (fun h ↦ by cases h), fun _ h ↦ by cases h⟩
    have hcol0 : ∀ r : ℕ, SpaceS97.grid 0 r ∉ U := fun r hr ↦ hr.2.2 r rfl
    exact ⟨U, SpaceS97.isRegularOpen_of_inftyX_notMem_col_zero hUo hxU hcol0, hxU,
      fun _ hz ↦ hVO hz.1⟩

/-- `SpaceS97` is semi-Hausdorff because it is both semiregular and $T_1$. -/
instance SpaceS97.instIsSemiHausdorffSpace : IsSemiHausdorffSpace SpaceS97 :=
  semiregular_t1_isSemiHausdorffSpace SpaceS97

/-- There exists a nontrivial compact topological space (`SpaceS97`) that is $RC$, semiregular, and
semi-Hausdorff, yet not $T_2$. -/
theorem exists_isSemiHausdorffSpace_not_t2Space :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ CompactSpace X ∧ IsRCSpace X ∧ IsSemiregularSpace X ∧
        IsSemiHausdorffSpace X ∧ ¬ T2Space X :=
  ⟨SpaceS97, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, SpaceS97.not_t2Space⟩

/-! ### 3. Doubling a Non-Isolated Point (`DoublePoint` and `SpaceS37`) -/

/-- Doubling any point of a $T_1$ space preserves the $T_1$ separation property. -/
instance DoublePoint.instT1Space {X : Type*} [TopologicalSpace X] [T1Space X] {x₀ : X} :
    T1Space (DoublePoint X x₀) := by
  refine ⟨fun z ↦ isOpen_compl_iff.mp ?_⟩
  rw [DoublePoint.isOpen_iff]
  cases z with
  | dup =>
    have hpre :
        (DoublePoint.orig (X := X) (x₀ := x₀)) ⁻¹' ({DoublePoint.dup} : Set _)ᶜ = Set.univ := by
      ext y
      exact ⟨fun _ ↦ trivial, fun _ h ↦ by cases h⟩
    rw [hpre]
    exact ⟨isOpen_univ.sdiff isClosed_singleton,
      fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, Set.subset_univ _⟩,
      fun hd ↦ False.elim (hd rfl)⟩
  | orig y =>
    have hpre :
        (DoublePoint.orig (X := X) (x₀ := x₀)) ⁻¹' ({DoublePoint.orig y} : Set _)ᶜ = {y}ᶜ := by
      ext w
      simp [DoublePoint.orig_injective.eq_iff]
    rw [hpre]
    refine ⟨isClosed_singleton.isOpen_compl.sdiff isClosed_singleton, fun hx ↦ ?_, fun _ ↦ ?_⟩
    · have hxy : x₀ ≠ y := fun h ↦ hx (congrArg DoublePoint.orig h)
      exact ⟨{y}ᶜ, isClosed_singleton.isOpen_compl, hxy, Set.Subset.rfl⟩
    · by_cases hxy : x₀ = y
      · subst hxy
        exact ⟨Set.univ, isOpen_univ, trivial, fun _ hw ↦ hw.2⟩
      · exact ⟨{y}ᶜ, isClosed_singleton.isOpen_compl, hxy, Set.sdiff_subset⟩

/-- The canonical inclusion `DoublePoint.orig : X → DoublePoint X x₀` is continuous. -/
private theorem DoublePoint.continuous_orig {X : Type*} [TopologicalSpace X] [T1Space X]
    {x₀ : X} : Continuous (DoublePoint.orig (X := X) (x₀ := x₀)) := by
  refine continuous_generateFrom_iff.mpr ?_
  rintro W (⟨V, hVo, rfl⟩ | ⟨U, hUo, _, rfl⟩)
  · rwa [Set.preimage_image_eq V DoublePoint.orig_injective]
  · have hpre :
        DoublePoint.orig (x₀ := x₀) ⁻¹'
          insert (DoublePoint.dup (x₀ := x₀)) (DoublePoint.orig (x₀ := x₀) '' (U \ {x₀})) =
          U \ {x₀} := by
      ext y
      simp [DoublePoint.orig_injective.eq_iff]
    rw [hpre]
    exact hUo.sdiff isClosed_singleton

/-- When $x_0$ is non-isolated in a $T_1$ space $X$, the closure of any neighborhood $W$ of
`orig x₀` in `DoublePoint X x₀` contains an open neighborhood of `dup` of the form
`{dup} ∪ orig '' V`, so `dup ∈ interior (closure W)`. -/
theorem DoublePoint.dup_mem_interior_closure_nhds_orig {X : Type*} [TopologicalSpace X]
    [T1Space X] {x₀ : X} (hx₀ : ¬ IsOpen ({x₀} : Set X))
    {W : Set (DoublePoint X x₀)} (hW : W ∈ 𝓝 (DoublePoint.orig x₀)) :
    DoublePoint.dup ∈ interior (closure W) := by
  obtain ⟨W₀, hW₀W, hW₀o, hxW₀⟩ := mem_nhds_iff.mp hW
  obtain ⟨V, hVo, hx₀V, hVW₀⟩ := (DoublePoint.isOpen_iff.mp hW₀o).2.1 hxW₀
  let G : Set (DoublePoint X x₀) := insert DoublePoint.dup (DoublePoint.orig '' V)
  have hGo : IsOpen G := by
    rw [DoublePoint.isOpen_iff]
    have hpre : DoublePoint.orig ⁻¹' G = V := by
      ext y
      simp [G, DoublePoint.orig_injective.eq_iff]
    rw [hpre]
    exact ⟨hVo.sdiff isClosed_singleton,
      fun _ ↦ ⟨V, hVo, hx₀V, Set.Subset.rfl⟩,
      fun _ ↦ ⟨V, hVo, hx₀V, Set.sdiff_subset⟩⟩
  have hG_sub : G ⊆ closure W := by
    rintro z (rfl | ⟨y, hyV, rfl⟩)
    · refine mem_closure_iff.mpr fun O hOo hdO ↦ ?_
      obtain ⟨U, hUo, hx₀U, hUO⟩ := (DoublePoint.isOpen_iff.mp hOo).2.2 hdO
      have hne : ((U ∩ V) \ {x₀}).Nonempty := by
        by_contra hemp
        have hsub : U ∩ V ⊆ {x₀} := fun y hy ↦ by
          by_contra hyx
          exact hemp ⟨y, hy, hyx⟩
        have heq : U ∩ V = {x₀} :=
          Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨hx₀U, hx₀V⟩)
        exact hx₀ (heq ▸ hUo.inter hVo)
      obtain ⟨y, ⟨hyU, hyV⟩, hyx⟩ := hne
      exact ⟨DoublePoint.orig y, hUO ⟨hyU, hyx⟩, hW₀W (hVW₀ hyV)⟩
    · exact subset_closure (hW₀W (hVW₀ hyV))
  exact interior_maximal hG_sub hGo (Set.mem_insert _ _)

/-- If $x_0$ is a non-isolated point of a $T_1$ space $X$, then `DoublePoint X x₀` is not
semi-Hausdorff, because every regular open neighborhood of `orig x₀` contains `dup`. -/
theorem DoublePoint.not_isSemiHausdorffSpace {X : Type*} [TopologicalSpace X] [T1Space X]
    {x₀ : X} (hx₀ : ¬ IsOpen ({x₀} : Set X)) :
    ¬ IsSemiHausdorffSpace (DoublePoint X x₀) := by
  intro hsH
  have hne : (DoublePoint.orig x₀ : DoublePoint X x₀) ≠ DoublePoint.dup := fun h ↦ by cases h
  obtain ⟨U, hU, hnot⟩ := isSemiHausdorffSpace_iff.mp hsH hne
  exact hnot (DoublePoint.dup_mem_interior_closure_nhds_orig hx₀ hU)

/-- If $x_0$ is a non-isolated point of a $T_1$ space $X$, then `DoublePoint X x₀` is not $T_2$. -/
theorem DoublePoint.not_t2Space {X : Type*} [TopologicalSpace X] [T1Space X] {x₀ : X}
    (hx₀ : ¬ IsOpen ({x₀} : Set X)) :
    ¬ T2Space (DoublePoint X x₀) := fun _ ↦
  DoublePoint.not_isSemiHausdorffSpace hx₀ (isSemiHausdorffSpace_of_t2Space _)

/-- If $x_0$ is a non-isolated point of a $T_1$ space $X$, then `DoublePoint X x₀` is not an $RC$
space: collapsing `dup` to `orig x₀` retracts the space onto `Set.range DoublePoint.orig`, which
is not closed. -/
theorem DoublePoint.not_isRCSpace {X : Type*} [TopologicalSpace X] [T1Space X] {x₀ : X}
    (hx₀ : ¬ IsOpen ({x₀} : Set X)) :
    ¬ IsRCSpace (DoublePoint X x₀) := by
  intro hRC
  let R : Set (DoublePoint X x₀) := Set.range DoublePoint.orig
  let fold : DoublePoint X x₀ → X
    | DoublePoint.orig y => y
    | DoublePoint.dup => x₀
  have hfold_cont : Continuous fold := by
    refine continuous_def.mpr fun S hSo ↦ ?_
    rw [DoublePoint.isOpen_iff]
    have hpre : DoublePoint.orig ⁻¹' (fold ⁻¹' S) = S := rfl
    rw [hpre]
    exact ⟨hSo.sdiff isClosed_singleton,
      fun hxS ↦ ⟨S, hSo, hxS, Set.Subset.rfl⟩,
      fun hxS ↦ ⟨S, hSo, hxS, Set.sdiff_subset⟩⟩
  let retr : C(DoublePoint X x₀, R) :=
    ⟨fun z ↦ ⟨DoublePoint.orig (fold z), ⟨fold z, rfl⟩⟩,
      (DoublePoint.continuous_orig.comp hfold_cont).subtype_mk _⟩
  have hR_retract : IsSubsetRetract R := by
    refine isSubsetRetract_iff.mpr ⟨retr, ?_⟩
    rintro ⟨_, ⟨y, rfl⟩⟩
    rfl
  have hR_closed : IsClosed R := hRC.isClosed_of_isSubsetRetract hR_retract
  have hdup_eq : Rᶜ = ({DoublePoint.dup} : Set (DoublePoint X x₀)) := by
    ext z
    cases z with
    | orig y =>
      simp only [R, Set.mem_compl_iff, Set.mem_range, exists_apply_eq_apply, not_true_eq_false,
        Set.mem_singleton_iff, reduceCtorEq]
    | dup =>
      simp only [R, Set.mem_compl_iff, Set.mem_range, reduceCtorEq, exists_false,
        not_false_eq_true, Set.mem_singleton_iff]
  have hdup_open : IsOpen ({DoublePoint.dup} : Set (DoublePoint X x₀)) :=
    hdup_eq ▸ hR_closed.isOpen_compl
  obtain ⟨U, hUo, hx₀U, hU_sub⟩ :=
    (DoublePoint.isOpen_iff.mp hdup_open).2.2 (Set.mem_singleton _)
  have hU_eq : U = {x₀} := by
    refine Set.Subset.antisymm (fun y hyU ↦ ?_) (Set.singleton_subset_iff.mpr hx₀U)
    by_contra hyx
    have hmem : DoublePoint.orig y ∈ ({DoublePoint.dup} : Set _) := hU_sub ⟨hyU, hyx⟩
    cases Set.mem_singleton_iff.mp hmem
  exact hx₀ (hU_eq ▸ hUo)

/-- Summary for doubling a non-isolated point $x_0$ of a $T_2$ space $X$: the resulting space
`DoublePoint X x₀` is $T_1$, yet fails to be $T_2$, semi-Hausdorff, or $RC$. -/
theorem doublePoint_t1_not_t2_not_semiHausdorff_not_rc {X : Type*} [TopologicalSpace X]
    [T2Space X] {x₀ : X} (hx₀ : ¬ IsOpen ({x₀} : Set X)) :
    T1Space (DoublePoint X x₀) ∧ ¬ T2Space (DoublePoint X x₀) ∧
      ¬ IsSemiHausdorffSpace (DoublePoint X x₀) ∧ ¬ IsRCSpace (DoublePoint X x₀) :=
  ⟨inferInstance, DoublePoint.not_t2Space hx₀, DoublePoint.not_isSemiHausdorffSpace hx₀,
    DoublePoint.not_isRCSpace hx₀⟩

/-- The top point $\omega_1$ of `OmegaOneSucc` is not isolated, since $[0, \omega_1)$ is not
compact (nor even $\sigma$-compact). -/
theorem OmegaOneSucc.not_isOpen_singleton_topPt :
    ¬ IsOpen ({OmegaOneSucc.topPt} : Set OmegaOneSucc) := by
  intro hopen
  let topIic : Set.Iic (Ordinal.omega.{0} 1) := ⟨Ordinal.omega.{0} 1, Set.self_mem_Iic⟩
  have htop_eq : OmegaOneSucc.orderIsoIic OmegaOneSucc.topPt = topIic := by
    apply Subtype.ext
    refine le_antisymm (Set.mem_Iic.mp (OmegaOneSucc.orderIsoIic OmegaOneSucc.topPt).2) ?_
    have hle : topIic ≤ OmegaOneSucc.orderIsoIic OmegaOneSucc.topPt := by
      simpa using OmegaOneSucc.orderIsoIic.le_iff_le.mpr
        (OmegaOneSucc.le_topPt (OmegaOneSucc.orderIsoIic.symm topIic))
    exact Subtype.mk_le_mk.mp hle
  let e : OnePoint (Set.Iio (Ordinal.omega.{0} 1)) ≃ₜ OmegaOneSucc :=
    (Ordinal.onePointIioHomeomorphIic (Ordinal.omega.{0} 1)).trans
      OmegaOneSucc.orderIsoIic.toHomeomorph.symm
  have hpre : e ⁻¹' ({OmegaOneSucc.topPt} : Set OmegaOneSucc) = {∞} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hz' : Ordinal.onePointIioHomeomorphIic (Ordinal.omega.{0} 1) z = topIic := by
        have h1 := congrArg OmegaOneSucc.orderIsoIic.toHomeomorph hz
        simpa [e, htop_eq] using h1
      exact (Ordinal.onePointIioHomeomorphIic (Ordinal.omega.{0} 1)).injective
        (hz'.trans (Ordinal.onePointIioHomeomorphIic_apply_infty _).symm)
    · rintro rfl
      apply OmegaOneSucc.orderIsoIic.injective
      change OmegaOneSucc.orderIsoIic.toHomeomorph (e ∞) =
        OmegaOneSucc.orderIsoIic OmegaOneSucc.topPt
      simp [e, htop_eq, Ordinal.onePointIioHomeomorphIic_apply_infty]
      rfl
  have hinf_open : IsOpen ({∞} : Set (OnePoint (Set.Iio (Ordinal.omega.{0} 1)))) :=
    hpre ▸ hopen.preimage e.continuous
  have huniv_comp : IsCompact (Set.univ : Set (Set.Iio (Ordinal.omega.{0} 1))) := by
    have hcomp := ((OnePoint.isOpen_iff_of_mem (Set.mem_singleton ∞)).mp hinf_open).2
    have heq :
        (((↑) : Set.Iio (Ordinal.omega.{0} 1) →
          OnePoint (Set.Iio (Ordinal.omega.{0} 1))) ⁻¹' {∞})ᶜ = Set.univ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ hx ↦ OnePoint.coe_ne_infty x hx⟩
    rwa [heq] at hcomp
  exact Ordinal.not_sigmaCompactSpace_Iio_omega_one ⟨huniv_comp.isSigmaCompact⟩

/-- `SpaceS37` is not Hausdorff (`T2Space`). -/
theorem SpaceS37.not_t2Space : ¬ T2Space SpaceS37 :=
  DoublePoint.not_t2Space OmegaOneSucc.not_isOpen_singleton_topPt

/-- `SpaceS37` is not semi-Hausdorff (`IsSemiHausdorffSpace`). -/
theorem SpaceS37.not_isSemiHausdorffSpace : ¬ IsSemiHausdorffSpace SpaceS37 :=
  DoublePoint.not_isSemiHausdorffSpace OmegaOneSucc.not_isOpen_singleton_topPt

/-- `SpaceS37` is not an $RC$ space (`IsRCSpace`). -/
theorem SpaceS37.not_isRCSpace : ¬ IsRCSpace SpaceS37 :=
  DoublePoint.not_isRCSpace OmegaOneSucc.not_isOpen_singleton_topPt

/-! ### 4. Hyperconnected Semi-Hausdorff Spaces and Counterexample S17 -/

/-- Every hyperconnected semi-Hausdorff space has at most one point: any nonempty regular open
subset is dense and hence equals the whole space, so distinct points cannot be separated. -/
theorem subsingleton_of_isHyperconnectedSpace_isSemiHausdorffSpace (X : Type*)
    [TopologicalSpace X] [IsHyperconnectedSpace X] [IsSemiHausdorffSpace X] :
    Subsingleton X := by
  refine ⟨fun x y ↦ ?_⟩
  by_contra hxy
  obtain ⟨U, hUreg, hxU, hyU⟩ :=
    isSemiHausdorffSpace_iff_exists_isRegularOpen.mp ‹_› hxy
  have hdense : Dense U :=
    IsHyperconnectedSpace.dense_of_isOpen_nonempty hUreg.isOpen ⟨x, hxU⟩
  have hU_univ : U = Set.univ := by
    rw [← hUreg.interior_closure, hdense.closure_eq, interior_univ]
  exact hyU (hU_univ ▸ Set.mem_univ y)

/-- Every nonempty hyperconnected semi-Hausdorff space is a singleton (`∃! x : X, True`). -/
theorem existsUnique_of_nonempty_isHyperconnectedSpace_isSemiHausdorffSpace (X : Type*)
    [TopologicalSpace X] [Nonempty X] [IsHyperconnectedSpace X] [IsSemiHausdorffSpace X] :
    ∃! _ : X, True := by
  have _ : Subsingleton X := subsingleton_of_isHyperconnectedSpace_isSemiHausdorffSpace X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨x₀, trivial, fun y _ ↦ Subsingleton.elim y x₀⟩

/-- Canonical `Unique` structure on any nonempty hyperconnected semi-Hausdorff space. -/
@[instance_reducible]
noncomputable def uniqueOfNonemptyHyperconnectedSemiHausdorff (X : Type*) [TopologicalSpace X]
    [Nonempty X] [IsHyperconnectedSpace X] [IsSemiHausdorffSpace X] : Unique X :=
  have _ : Subsingleton X := subsingleton_of_isHyperconnectedSpace_isSemiHausdorffSpace X
  uniqueOfSubsingleton (Classical.arbitrary X)

/-- On an uncountable type $\alpha$, `CocountableSpace α` fails to be semi-Hausdorff because it is
nontrivial and hyperconnected. -/
theorem CocountableSpace.not_isSemiHausdorffSpace (α : Type*) [Uncountable α] :
    ¬ IsSemiHausdorffSpace (CocountableSpace α) := by
  intro _
  have _ : IsHyperconnectedSpace (CocountableSpace α) := CocountableSpace.isHyperconnectedSpace α
  have _ : Subsingleton (CocountableSpace α) :=
    subsingleton_of_isHyperconnectedSpace_isSemiHausdorffSpace (CocountableSpace α)
  exact not_subsingleton (CocountableSpace α) ‹_›

/-- Counterexample S17 (`SpaceS17 = CocountableSpace ℝ`) is not semi-Hausdorff. -/
theorem SpaceS17.not_isSemiHausdorffSpace : ¬ IsSemiHausdorffSpace SpaceS17 :=
  CocountableSpace.not_isSemiHausdorffSpace ℝ

/-- Counterexample S17 is $k_1$-Hausdorff yet neither semi-Hausdorff nor $RC$. -/
theorem spaceS17_k1Hausdorff_not_semiHausdorff_not_rc :
    K1HausdorffSpace SpaceS17 ∧ ¬ IsSemiHausdorffSpace SpaceS17 ∧ ¬ IsRCSpace SpaceS17 :=
  ⟨CocountableSpace.k1HausdorffSpace ℝ, SpaceS17.not_isSemiHausdorffSpace,
    not_isRCSpace_cocountable ℝ⟩

/-! ### 5. Nowhere Locally Compact Spaces and Counterexample S29 -/

/-- A topological space is nowhere locally compact if and only if no point of the space has a
compact neighborhood. -/
theorem isNowhereLocallyCompactSpace_iff_no_compact_nhds (X : Type*) [TopologicalSpace X] :
    IsNowhereLocallyCompactSpace X ↔ ∀ x : X, ∀ s ∈ 𝓝 x, ¬ IsCompact s :=
  isNowhereLocallyCompactSpace_iff X

/-- In the one-point compactification `OnePoint X` of a nowhere locally compact space $X$, every
regular open neighborhood of $\infty$ is the entire space `Set.univ`. -/
theorem isRegularOpen_infty_eq_univ_of_isNowhereLocallyCompact {X : Type*} [TopologicalSpace X]
    [IsNowhereLocallyCompactSpace X] {U : Set (OnePoint X)} (hU : IsRegularOpen U)
    (hinf : (∞ : OnePoint X) ∈ U) : U = Set.univ := by
  have hK_comp : IsCompact (((↑) : X → OnePoint X) ⁻¹' U)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hinf).mp hU.isOpen).2
  have hcl : closure U = Set.univ := by
    refine Set.eq_univ_of_forall fun z ↦ ?_
    cases z using OnePoint.rec with
    | infty => exact subset_closure hinf
    | coe x =>
      refine mem_closure_iff.mpr fun W hWo hxW ↦ ?_
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hV_nhds : ((↑) : X → OnePoint X) ⁻¹' W ∈ 𝓝 x :=
        (hWo.preimage OnePoint.continuous_coe).mem_nhds hxW
      have hsub : ((↑) : X → OnePoint X) ⁻¹' W ⊆ (((↑) : X → OnePoint X) ⁻¹' U)ᶜ := by
        intro y hyW hyU
        exact Set.eq_empty_iff_forall_notMem.mp hemp (y : OnePoint X) ⟨hyW, hyU⟩
      exact IsNowhereLocallyCompactSpace.not_isCompact_nhds x _
        (Filter.mem_of_superset hV_nhds hsub) hK_comp
  rw [← hU.interior_closure, hcl, interior_univ]

/-- The one-point compactification `OnePoint X` of any nonempty nowhere locally compact space $X$
is not semi-Hausdorff, as $\infty$ cannot be separated from any point of $X$ by a regular open
neighborhood. -/
theorem not_isSemiHausdorffSpace_onePoint_of_isNowhereLocallyCompact (X : Type*)
    [TopologicalSpace X] [Nonempty X] [IsNowhereLocallyCompactSpace X] :
    ¬ IsSemiHausdorffSpace (OnePoint X) := by
  intro hsH
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨U, hUreg, hinfU, hx₀U⟩ :=
    isSemiHausdorffSpace_iff_exists_isRegularOpen.mp hsH (OnePoint.infty_ne_coe x₀)
  have hU_univ := isRegularOpen_infty_eq_univ_of_isNowhereLocallyCompact hUreg hinfU
  exact hx₀U (hU_univ ▸ Set.mem_univ _)

/-- Compact subsets of $\mathbb{Q}$ have empty interior, so $\mathbb{Q}$ is nowhere locally
compact. -/
theorem isNowhereLocallyCompactSpace_rat : IsNowhereLocallyCompactSpace ℚ :=
  inferInstance

/-- `SpaceS29` (`OnePoint ℚ`) is an $RC$ space because it is compact and $KC$. -/
instance SpaceS29.instIsRCSpace : IsRCSpace SpaceS29 :=
  isRCSpace_of_compactSpace_kcSpace

/-- `SpaceS29` (`OnePoint ℚ`) is not semi-Hausdorff because $\mathbb{Q}$ is nonempty and nowhere
locally compact. -/
theorem SpaceS29.not_isSemiHausdorffSpace : ¬ IsSemiHausdorffSpace SpaceS29 :=
  not_isSemiHausdorffSpace_onePoint_of_isNowhereLocallyCompact ℚ

/-- Counterexample S29 (`OnePoint ℚ`) is compact, $KC$, and $RC$, yet fails to be
semi-Hausdorff. -/
theorem spaceS29_compact_rc_not_semiHausdorff :
    CompactSpace SpaceS29 ∧ KCSpace SpaceS29 ∧ IsRCSpace SpaceS29 ∧
      ¬ IsSemiHausdorffSpace SpaceS29 :=
  ⟨inferInstance, inferInstance, inferInstance, SpaceS29.not_isSemiHausdorffSpace⟩

/-! ### 6. Coarsened Grid Space `SpaceS185`: Compact `sH`, Neither `US` Nor `RC` -/

/-- `SpaceS185` is compact: an open cover's member around `inftyX` omits only finitely many
columns, and its member around `inftyY` omits only finitely many rows, leaving at most finitely
many grid points uncovered. -/
instance SpaceS185.instCompactSpace : CompactSpace SpaceS185 := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
  obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ SpaceS185.inftyX))
  obtain ⟨iy, hiy⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ SpaceS185.inftyY))
  let C : Set ℕ := {c : ℕ | ∃ r : ℕ, SpaceS185.grid c r ∉ U ix}
  let R : Set ℕ := {r : ℕ | ∃ c : ℕ, SpaceS185.grid c r ∉ U iy}
  have hC : C.Finite := (SpaceS185.isOpen_iff.mp (hUo ix)).1 hix
  have hR : R.Finite := (SpaceS185.isOpen_iff.mp (hUo iy)).2 hiy
  let G : Set SpaceS185 := (fun p : ℕ × ℕ ↦ SpaceS185.grid p.1 p.2) '' (C ×ˢ R)
  have hG : G.Finite := (hC.prod hR).image _
  have hG_cov : ∀ z : G, ∃ i : ι, z.1 ∈ U i := fun z ↦
    Set.mem_iUnion.mp (hcov (Set.mem_univ z.1))
  choose g hg using hG_cov
  let _ : Fintype G := hG.fintype
  refine ⟨insert ix (insert iy (Finset.univ.image g)), fun z _ ↦ ?_⟩
  cases z with
  | inftyX =>
    exact Set.mem_iUnion₂.mpr ⟨ix, Finset.mem_insert_self _ _, hix⟩
  | inftyY =>
    exact Set.mem_iUnion₂.mpr
      ⟨iy, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hiy⟩
  | grid c r =>
    by_cases hcU : SpaceS185.grid c r ∈ U ix
    · exact Set.mem_iUnion₂.mpr ⟨ix, Finset.mem_insert_self _ _, hcU⟩
    · by_cases hrU : SpaceS185.grid c r ∈ U iy
      · exact Set.mem_iUnion₂.mpr
          ⟨iy, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hrU⟩
      · have hzG : SpaceS185.grid c r ∈ G := ⟨(c, r), ⟨⟨r, hcU⟩, ⟨c, hrU⟩⟩, rfl⟩
        let zg : G := ⟨SpaceS185.grid c r, hzG⟩
        exact Set.mem_iUnion₂.mpr
          ⟨g zg, Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ zg))), hg zg⟩

/-- `SpaceS185` is a $T_1$ space. -/
instance SpaceS185.instT1Space : T1Space SpaceS185 := by
  refine ⟨fun z ↦ isOpen_compl_iff.mp ?_⟩
  rw [SpaceS185.isOpen_iff]
  cases z with
  | inftyX =>
    exact ⟨fun h ↦ False.elim (h rfl), fun _ ↦ Set.finite_empty.subset fun _ ⟨_, hc⟩ ↦
      hc (fun h ↦ by cases h)⟩
  | inftyY =>
    exact ⟨fun _ ↦ Set.finite_empty.subset fun _ ⟨_, hc⟩ ↦ hc (fun h ↦ by cases h),
      fun h ↦ False.elim (h rfl)⟩
  | grid c₀ r₀ =>
    refine ⟨fun _ ↦ (Set.finite_singleton c₀).subset fun c ⟨r, hc⟩ ↦ ?_,
      fun _ ↦ (Set.finite_singleton r₀).subset fun r ⟨c, hc⟩ ↦ ?_⟩
    · exact (SpaceS185.grid.inj (not_not.mp hc)).1
    · exact (SpaceS185.grid.inj (not_not.mp hc)).2

/-- Every discrete grid singleton `{grid c r}` in `SpaceS185` is clopen and hence regular open. -/
theorem SpaceS185.isRegularOpen_singleton_grid (c r : ℕ) :
    IsRegularOpen ({SpaceS185.grid c r} : Set SpaceS185) :=
  IsClopen.isRegularOpen ⟨isClosed_singleton, SpaceS185.isOpen_singleton_grid c r⟩

/-- Any open neighborhood of `inftyY` in `SpaceS185` missing row $0$ is regular open. -/
theorem SpaceS185.isRegularOpen_of_inftyY_notMem_row_zero {U : Set SpaceS185} (hUo : IsOpen U)
    (hy : SpaceS185.inftyY ∈ U) (hrow0 : ∀ c : ℕ, SpaceS185.grid c 0 ∉ U) :
    IsRegularOpen U := by
  refine isRegularOpen_iff_isOpen_and_interior_closure_subset.mpr ⟨hUo, fun z hz ↦ ?_⟩
  cases z with
  | inftyY => exact hy
  | grid c r =>
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp (interior_subset hz) {SpaceS185.grid c r}
        (SpaceS185.isOpen_singleton_grid c r) rfl
    rwa [Set.mem_singleton_iff.mp hw_sing] at hwU
  | inftyX =>
    have hC_fin : {c : ℕ | ∃ r : ℕ, SpaceS185.grid c r ∉ interior (closure U)}.Finite :=
      (SpaceS185.isOpen_iff.mp isOpen_interior).1 hz
    obtain ⟨c₀, hc₀⟩ := hC_fin.exists_notMem
    have hc₀0 : SpaceS185.grid c₀ 0 ∈ interior (closure U) := by
      by_contra hnot
      exact hc₀ ⟨0, hnot⟩
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp (interior_subset hc₀0) {SpaceS185.grid c₀ 0}
        (SpaceS185.isOpen_singleton_grid c₀ 0) rfl
    rw [Set.mem_singleton_iff.mp hw_sing] at hwU
    exact False.elim (hrow0 c₀ hwU)

/-- Any open neighborhood of `inftyX` in `SpaceS185` missing column $0$ is regular open. -/
theorem SpaceS185.isRegularOpen_of_inftyX_notMem_col_zero {U : Set SpaceS185} (hUo : IsOpen U)
    (hx : SpaceS185.inftyX ∈ U) (hcol0 : ∀ r : ℕ, SpaceS185.grid 0 r ∉ U) :
    IsRegularOpen U := by
  refine isRegularOpen_iff_isOpen_and_interior_closure_subset.mpr ⟨hUo, fun z hz ↦ ?_⟩
  cases z with
  | inftyX => exact hx
  | grid c r =>
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp (interior_subset hz) {SpaceS185.grid c r}
        (SpaceS185.isOpen_singleton_grid c r) rfl
    rwa [Set.mem_singleton_iff.mp hw_sing] at hwU
  | inftyY =>
    have hR_fin : {r : ℕ | ∃ c : ℕ, SpaceS185.grid c r ∉ interior (closure U)}.Finite :=
      (SpaceS185.isOpen_iff.mp isOpen_interior).2 hz
    obtain ⟨r₀, hr₀⟩ := hR_fin.exists_notMem
    have h0r₀ : SpaceS185.grid 0 r₀ ∈ interior (closure U) := by
      by_contra hnot
      exact hr₀ ⟨0, hnot⟩
    obtain ⟨w, hw_sing, hwU⟩ :=
      mem_closure_iff.mp (interior_subset h0r₀) {SpaceS185.grid 0 r₀}
        (SpaceS185.isOpen_singleton_grid 0 r₀) rfl
    rw [Set.mem_singleton_iff.mp hw_sing] at hwU
    exact False.elim (hcol0 r₀ hwU)

/-- `SpaceS185` is semiregular. -/
instance SpaceS185.instIsSemiregularSpace : IsSemiregularSpace SpaceS185 := by
  refine isSemiregularSpace_iff_exists_isRegularOpen.mpr fun x O hO ↦ ?_
  obtain ⟨V, hVO, hVo, hxV⟩ := mem_nhds_iff.mp hO
  cases x with
  | grid c r =>
    exact ⟨{SpaceS185.grid c r}, SpaceS185.isRegularOpen_singleton_grid c r, rfl,
      Set.singleton_subset_iff.mpr (hVO hxV)⟩
  | inftyY =>
    let U : Set SpaceS185 :=
      {z ∈ V | z ≠ SpaceS185.inftyX ∧ ∀ c : ℕ, z ≠ SpaceS185.grid c 0}
    have hUo : IsOpen U := by
      rw [SpaceS185.isOpen_iff]
      refine ⟨fun hxU ↦ False.elim (hxU.2.1 rfl), fun hyU ↦ ?_⟩
      refine ((SpaceS185.isOpen_iff.mp hVo).2 hyU.1 |>.insert 0).subset fun r ⟨c, hc⟩ ↦ ?_
      by_cases hr0 : r = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hr0)
      · refine Set.mem_insert_of_mem 0 ⟨c, fun hcV ↦ hc ⟨hcV, (fun h ↦ by cases h), ?_⟩⟩
        intro c' hEq
        exact hr0 (SpaceS185.grid.inj hEq).2
    have hyU : SpaceS185.inftyY ∈ U := ⟨hxV, (fun h ↦ by cases h), fun _ h ↦ by cases h⟩
    have hrow0 : ∀ c : ℕ, SpaceS185.grid c 0 ∉ U := fun c hc ↦ hc.2.2 c rfl
    exact ⟨U, SpaceS185.isRegularOpen_of_inftyY_notMem_row_zero hUo hyU hrow0, hyU,
      fun _ hz ↦ hVO hz.1⟩
  | inftyX =>
    let U : Set SpaceS185 :=
      {z ∈ V | z ≠ SpaceS185.inftyY ∧ ∀ r : ℕ, z ≠ SpaceS185.grid 0 r}
    have hUo : IsOpen U := by
      rw [SpaceS185.isOpen_iff]
      refine ⟨fun hxU ↦ ?_, fun hyU ↦ False.elim (hyU.2.1 rfl)⟩
      refine ((SpaceS185.isOpen_iff.mp hVo).1 hxU.1 |>.insert 0).subset fun c ⟨r, hc⟩ ↦ ?_
      by_cases hc0 : c = 0
      · exact Set.mem_insert_iff.mpr (Or.inl hc0)
      · refine Set.mem_insert_of_mem 0 ⟨r, fun hcV ↦ hc ⟨hcV, (fun h ↦ by cases h), ?_⟩⟩
        intro r' hEq
        exact hc0 (SpaceS185.grid.inj hEq).1
    have hxU : SpaceS185.inftyX ∈ U := ⟨hxV, (fun h ↦ by cases h), fun _ h ↦ by cases h⟩
    have hcol0 : ∀ r : ℕ, SpaceS185.grid 0 r ∉ U := fun r hr ↦ hr.2.2 r rfl
    exact ⟨U, SpaceS185.isRegularOpen_of_inftyX_notMem_col_zero hUo hxU hcol0, hxU,
      fun _ hz ↦ hVO hz.1⟩

/-- `SpaceS185` is semi-Hausdorff because it is both semiregular and $T_1$. -/
instance SpaceS185.instIsSemiHausdorffSpace : IsSemiHausdorffSpace SpaceS185 :=
  semiregular_t1_isSemiHausdorffSpace SpaceS185

/-- `SpaceS185` is not $US$: the diagonal sequence $n \mapsto \mathrm{grid}(n, n)$ converges to
both `inftyX` and `inftyY`. -/
theorem SpaceS185.not_usSpace : ¬ USSpace SpaceS185 := by
  intro hUS
  let diagSeq : ℕ → SpaceS185 := fun n ↦ SpaceS185.grid n n
  have htendX : Tendsto diagSeq atTop (𝓝 SpaceS185.inftyX) := by
    refine tendsto_def.mpr fun s hs ↦ ?_
    obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.mp hs
    have hC_fin : {c : ℕ | ∃ r : ℕ, SpaceS185.grid c r ∉ V}.Finite :=
      (SpaceS185.isOpen_iff.mp hVo).1 hxV
    have hfin : (diagSeq ⁻¹' s)ᶜ.Finite :=
      hC_fin.subset fun n hn ↦ ⟨n, fun hnV ↦ hn (hVs hnV)⟩
    rwa [← Nat.cofinite_eq_atTop]
  have htendY : Tendsto diagSeq atTop (𝓝 SpaceS185.inftyY) := by
    refine tendsto_def.mpr fun s hs ↦ ?_
    obtain ⟨V, hVs, hVo, hyV⟩ := mem_nhds_iff.mp hs
    have hR_fin : {r : ℕ | ∃ c : ℕ, SpaceS185.grid c r ∉ V}.Finite :=
      (SpaceS185.isOpen_iff.mp hVo).2 hyV
    have hfin : (diagSeq ⁻¹' s)ᶜ.Finite :=
      hR_fin.subset fun n hn ↦ ⟨n, fun hnV ↦ hn (hVs hnV)⟩
    rwa [← Nat.cofinite_eq_atTop]
  have heq : SpaceS185.inftyX = SpaceS185.inftyY := hUS.eq_of_tendsto htendX htendY
  cases heq

/-- `SpaceS185` is not an $RC$ space: the map sending `(a, b)` to `(max a b, max a b)` and both
points at infinity to `inftyY` is a continuous retraction onto the non-closed diagonal subset
`{grid n n | n : ℕ} ∪ {inftyY}`. -/
theorem SpaceS185.not_isRCSpace : ¬ IsRCSpace SpaceS185 := by
  intro hRC
  let D : Set SpaceS185 :=
    {z : SpaceS185 | (∃ n : ℕ, z = SpaceS185.grid n n) ∨ z = SpaceS185.inftyY}
  let diagMap : SpaceS185 → SpaceS185
    | SpaceS185.grid a b => SpaceS185.grid (max a b) (max a b)
    | SpaceS185.inftyX => SpaceS185.inftyY
    | SpaceS185.inftyY => SpaceS185.inftyY
  have hdiag_cont : Continuous diagMap := by
    refine continuous_def.mpr fun U hUo ↦ ?_
    rw [SpaceS185.isOpen_iff]
    refine ⟨fun hxU ↦ ?_, fun hyU ↦ ?_⟩
    · have hyU : SpaceS185.inftyY ∈ U := hxU
      let B : Set ℕ := {n : ℕ | SpaceS185.grid n n ∉ U}
      have hB_fin : B.Finite :=
        ((SpaceS185.isOpen_iff.mp hUo).2 hyU).subset fun n hn ↦ ⟨n, hn⟩
      refine (hB_fin.biUnion fun n _ ↦ Set.finite_Iic n).subset fun c ⟨r, hcr⟩ ↦ ?_
      exact Set.mem_biUnion (show max c r ∈ B from hcr) (le_max_left c r)
    · have hyU' : SpaceS185.inftyY ∈ U := hyU
      let B : Set ℕ := {n : ℕ | SpaceS185.grid n n ∉ U}
      have hB_fin : B.Finite :=
        ((SpaceS185.isOpen_iff.mp hUo).2 hyU').subset fun n hn ↦ ⟨n, hn⟩
      refine (hB_fin.biUnion fun n _ ↦ Set.finite_Iic n).subset fun r ⟨c, hcr⟩ ↦ ?_
      exact Set.mem_biUnion (show max c r ∈ B from hcr) (le_max_right c r)
  have hdiag_mem : ∀ z : SpaceS185, diagMap z ∈ D := by
    rintro (⟨a, b⟩ | _ | _)
    · exact Or.inl ⟨max a b, rfl⟩
    · exact Or.inr rfl
    · exact Or.inr rfl
  let retr : C(SpaceS185, D) := ⟨fun z ↦ ⟨diagMap z, hdiag_mem z⟩, hdiag_cont.subtype_mk _⟩
  have hD_retract : IsSubsetRetract D := by
    refine isSubsetRetract_iff.mpr ⟨retr, ?_⟩
    rintro ⟨z, ⟨n, rfl⟩ | rfl⟩
    · exact Subtype.ext (congrArg (fun k ↦ SpaceS185.grid k k) (max_self n))
    · rfl
  have hD_closed : IsClosed D := hRC.isClosed_of_isSubsetRetract hD_retract
  have hxDc : SpaceS185.inftyX ∈ Dᶜ := by
    rintro (⟨n, h⟩ | h) <;> cases h
  have hC_fin : {c : ℕ | ∃ r : ℕ, SpaceS185.grid c r ∉ Dᶜ}.Finite :=
    (SpaceS185.isOpen_iff.mp hD_closed.isOpen_compl).1 hxDc
  have huniv_fin : (Set.univ : Set ℕ).Finite :=
    hC_fin.subset fun c _ ↦ ⟨c, fun hc ↦ hc (Or.inl ⟨c, rfl⟩)⟩
  exact Set.infinite_univ huniv_fin

/-- Summary of Counterexample `SpaceS185`: compact, $T_1$, semiregular, and semi-Hausdorff, yet
neither $US$ nor $RC$. -/
theorem spaceS185_compact_semiHausdorff_not_us_not_rc :
    CompactSpace SpaceS185 ∧ T1Space SpaceS185 ∧ IsSemiregularSpace SpaceS185 ∧
      IsSemiHausdorffSpace SpaceS185 ∧ ¬ USSpace SpaceS185 ∧ ¬ IsRCSpace SpaceS185 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    SpaceS185.not_usSpace, SpaceS185.not_isRCSpace⟩

/-- There exists a nontrivial compact topological space (`SpaceS185`) that is semi-Hausdorff yet
neither $US$ nor $RC$. -/
theorem exists_compact_semiHausdorff_not_us_not_rc :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ CompactSpace X ∧ IsSemiHausdorffSpace X ∧ ¬ USSpace X ∧ ¬ IsRCSpace X :=
  ⟨SpaceS185, inferInstance, inferInstance, inferInstance, inferInstance,
    SpaceS185.not_usSpace, SpaceS185.not_isRCSpace⟩

end Papers.arxiv_2312_08328
