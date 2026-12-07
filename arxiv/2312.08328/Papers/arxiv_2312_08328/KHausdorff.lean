module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Clontz, "Non-Hausdorff $T_1$
   Properties", arXiv:2312.08328 (v2), https://arxiv.org/abs/2312.08328. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08328.Defs
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace

/-!
# $k_1$-Hausdorff Spaces and Introductory Separation Chain

This module formalizes the introductory separation hierarchy (`T₂ ⇒ KC ⇒ US ⇒ T₁`) and Section 1
($k$-Hausdorff spaces) of Steven Clontz, *Non-Hausdorff $T_1$ Properties* (`arXiv:2312.08328v2`),
proved under standard Lean axioms.

All separation properties are stated directly on their canonical `Mathlib` and `PaperLib`
typeclasses (`T2Space`, `TopologicalSpace.K1HausdorffSpace`, `TopologicalSpace.KCSpace`,
`TopologicalSpace.USSpace`, `T1Space`, `TopologicalSpace.IsAnticompactSpace`, and
`TopologicalSpace.IsHyperconnectedSpace`), while proving every implication and counterexample step
faithfully along the paper's arguments:

1. Characterizations of `US` (unique sequential limits) and `KC` (compact subsets are closed),
   together with Wilansky's strict chain $T_2 \Rightarrow KC \Rightarrow US \Rightarrow T_1$ and
   nontrivial `Type 0` counterexamples refuting each converse implication.
2. Characterization of $k_1$-Hausdorff spaces (`K1HausdorffSpace`) by compact subspaces being
   $T_2$, and the chain $T_2 \Rightarrow k_1H \Rightarrow KC$ proved via the compact subspace
   $Y = K \cup \{x\}$.
3. Anticompact and hyperconnected characterizations, proving that anticompact $T_1$ spaces are
   $k_1H$ and verifying that the cocountable topology on an uncountable set (`CocountableSpace α`,
   `SpaceS17`) is hyperconnected, anticompact, $T_1$, $k_1H$, and not $T_2$.
4. Open-neighborhood characterizations of the one-point compactification `OnePoint X`, Wilansky's
   criterion for `OnePoint X` to be $KC$ without being $T_2$, and `SpaceS29` (`OnePoint ℚ`) as a
   compact $KC$ space that is not $k_1H$.
5. Steen--Seebach Counterexample #99 (`SpaceS97`): compactness, failure of $T_2$, the two-case
   row/infinitely-many-rows open-cover proof of `KCSpace SpaceS97`, $T_1$, and failure of $k_1H$.

## Main declarations

- `Papers.arxiv_2312_08328.usSpace_iff_unique_seq_limits`,
  `Papers.arxiv_2312_08328.kcSpace_iff_isClosed_of_isCompact`,
  `Papers.arxiv_2312_08328.t2_kc_us_t1_strict_chain`.
- `Papers.arxiv_2312_08328.k1HausdorffSpace_iff_compact_t2`,
  `Papers.arxiv_2312_08328.kcSpace_of_k1HausdorffSpace`,
  `Papers.arxiv_2312_08328.t2_k1Hausdorff_kc_chain`.
- `Papers.arxiv_2312_08328.isAnticompactSpace_iff_compact_finite`,
  `Papers.arxiv_2312_08328.anticompact_t1_k1HausdorffSpace`,
  `Papers.arxiv_2312_08328.isHyperconnectedSpace_iff_open_nonempty_dense`,
  `Papers.arxiv_2312_08328.spaceS17_k1Hausdorff_not_t2`.
- `Papers.arxiv_2312_08328.onePoint_isOpen_iff_of_notMem`,
  `Papers.arxiv_2312_08328.onePoint_isOpen_iff_of_mem`,
  `Papers.arxiv_2312_08328.onePoint_kcSpace_not_t2Space_of_not_weaklyLocallyCompact`,
  `Papers.arxiv_2312_08328.spaceS29_kc_not_k1Hausdorff`.
- `Papers.arxiv_2312_08328.SpaceS97.instCompactSpace`,
  `Papers.arxiv_2312_08328.SpaceS97.not_t2Space`,
  `Papers.arxiv_2312_08328.SpaceS97.instKCSpace`,
  `Papers.arxiv_2312_08328.SpaceS97.instT1Space`,
  `Papers.arxiv_2312_08328.SpaceS97.not_k1HausdorffSpace`.

## Source correspondence

- `content.tex:19-24` (P99): `usSpace_iff_unique_seq_limits`.
- `content.tex:26-31` (P100): `kcSpace_iff_isClosed_of_isCompact`.
- `content.tex:35-38`: `kcSpace_of_t2Space`, `usSpace_of_kcSpace`, `t1Space_of_usSpace`,
  `exists_kcSpace_not_t2Space`, `exists_usSpace_not_kcSpace`, `exists_t1Space_not_usSpace`,
  `t2_kc_us_t1_strict_chain`.
- `content.tex:66-70` (`\label{k1H}`, P170): `k1HausdorffSpace_iff_compact_t2`.
- `content.tex:76-90`: `k1HausdorffSpace_of_t2Space`, `kcSpace_of_k1HausdorffSpace`,
  `t2_k1Hausdorff_kc_chain`.
- `content.tex:102-115` (P136): `isAnticompactSpace_iff_compact_finite`,
  `anticompact_t1_k1HausdorffSpace`.
- `content.tex:117-131` (P39): `isHyperconnectedSpace_iff_open_nonempty_dense`,
  `CocountableSpace.isHyperconnectedSpace`, `CocountableSpace.not_t2Space`,
  `CocountableSpace.k1HausdorffSpace`, `spaceS17_k1Hausdorff_not_t2`.
- `content.tex:133-154`: `not_k1HausdorffSpace_of_compactSpace_not_t2Space`,
  `onePoint_isOpen_iff_of_notMem`, `onePoint_isOpen_iff_of_mem`,
  `onePoint_kcSpace_not_t2Space_of_not_weaklyLocallyCompact`, `spaceS29_kc_not_k1Hausdorff`.
- `content.tex:156-179`: `SpaceS97.instCompactSpace`, `SpaceS97.not_t2Space`,
  `SpaceS97.instKCSpace`, `SpaceS97.instT1Space`, `SpaceS97.not_k1HausdorffSpace`,
  `spaceS97_compact_kc_not_k1Hausdorff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08328

open Filter Set TopologicalSpace Topology
open scoped OnePoint

/-! ### 1. Introductory Definitions and Forward Chain (`T₂ ⇒ KC ⇒ US ⇒ T₁`) -/

/-- A topological space is `US` (has unique sequential limits) if and only if every convergent
sequence in the space has at most one limit. -/
theorem usSpace_iff_unique_seq_limits (X : Type*) [TopologicalSpace X] :
    USSpace X ↔
      ∀ (u : ℕ → X) (x y : X), Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y :=
  usSpace_iff X

/-- A topological space is `KC` if and only if every compact subset of the space is closed. -/
theorem kcSpace_iff_isClosed_of_isCompact (X : Type*) [TopologicalSpace X] :
    KCSpace X ↔ ∀ K : Set X, IsCompact K → IsClosed K :=
  kcSpace_iff X

/-- Every $T_2$ space is $KC$, since compact subsets of Hausdorff spaces are closed. -/
theorem kcSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] : KCSpace X :=
  ⟨fun _ hK ↦ hK.isClosed⟩

/-- Every $KC$ space is $US$: if a sequence converges to two distinct points $x \neq y$, then
discarding the finitely many terms equal to $y$ yields a tail $v$ such that
$\{x\} \cup \mathrm{range}(v)$ is compact, hence closed, forcing
$y \in \{x\} \cup \mathrm{range}(v)$. -/
theorem usSpace_of_kcSpace (X : Type*) [TopologicalSpace X] [KCSpace X] : USSpace X := by
  refine ⟨fun u x y hux huy ↦ ?_⟩
  by_contra hxy
  have hy_closed : IsClosed ({y} : Set X) :=
    KCSpace.isClosed_of_isCompact isCompact_singleton
  have hev : ∀ᶠ n in atTop, u n ≠ y :=
    hux (hy_closed.isOpen_compl.mem_nhds hxy)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let v : ℕ → X := fun n ↦ u (n + N)
  have hvx : Tendsto v atTop (𝓝 x) := hux.comp (tendsto_add_atTop_nat N)
  have hvy : Tendsto v atTop (𝓝 y) := huy.comp (tendsto_add_atTop_nat N)
  have hK_closed : IsClosed (insert x (Set.range v)) :=
    KCSpace.isClosed_of_isCompact hvx.isCompact_insert_range
  have hy_mem : y ∈ insert x (Set.range v) :=
    hK_closed.mem_of_tendsto hvy (Eventually.of_forall fun n ↦ Set.mem_insert_of_mem x ⟨n, rfl⟩)
  rcases hy_mem with rfl | ⟨n, hn⟩
  · exact hxy rfl
  · exact hN (n + N) (Nat.le_add_left N n) hn

/-- Every $US$ space is $T_1$: if $y$ lies in the closure of $\{x\}$, the constant sequence at $x$
converges to both $x$ and $y$, so uniqueness of sequential limits gives $y = x$. -/
theorem t1Space_of_usSpace (X : Type*) [TopologicalSpace X] [USSpace X] : T1Space X := by
  refine ⟨fun x ↦ closure_subset_iff_isClosed.mp fun y hy ↦ ?_⟩
  have hy_lim : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 y) := by
    refine tendsto_def.mpr fun U hU ↦ ?_
    obtain ⟨z, hzU, hzx⟩ := mem_closure_iff_nhds.mp hy U hU
    rw [Set.mem_singleton_iff] at hzx
    subst hzx
    exact Filter.univ_mem' fun _ ↦ hzU
  have hx_lim : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
  exact Set.mem_singleton_iff.mpr (USSpace.eq_of_tendsto hy_lim hx_lim)

/-- `CofiniteTopology ℕ` is a $T_1$ space that fails to be $US$, since the enumeration
$n \mapsto n$ converges to every point. -/
theorem not_usSpace_cofiniteTopology_nat : ¬ USSpace (CofiniteTopology ℕ) := by
  intro hUS
  let u : ℕ → CofiniteTopology ℕ := CofiniteTopology.of
  have htend : ∀ z : CofiniteTopology ℕ, Tendsto u atTop (𝓝 z) := by
    intro z
    refine tendsto_def.mpr fun s hs ↦ ?_
    have hfin : (u ⁻¹' s)ᶜ.Finite :=
      ((CofiniteTopology.mem_nhds_iff.mp hs).2).preimage CofiniteTopology.of.injective.injOn
    rwa [← Nat.cofinite_eq_atTop]
  have h01 : CofiniteTopology.of (0 : ℕ) = CofiniteTopology.of 1 :=
    hUS.eq_of_tendsto (htend (CofiniteTopology.of 0)) (htend (CofiniteTopology.of 1))
  exact Nat.zero_ne_one (CofiniteTopology.of.injective h01)

/-! ### 2. $k_1$-Hausdorff Spaces and `T₂ ⇒ k₁H ⇒ KC` -/

/-- A topological space is $k_1$-Hausdorff (`K1HausdorffSpace`) if and only if every compact
subspace is Hausdorff (`T2Space`). -/
theorem k1HausdorffSpace_iff_compact_t2 (X : Type*) [TopologicalSpace X] :
    K1HausdorffSpace X ↔ ∀ K : Set X, IsCompact K → T2Space K :=
  k1HausdorffSpace_iff X

/-- Every $T_2$ space is $k_1$-Hausdorff, because the Hausdorff property is hereditary. -/
theorem k1HausdorffSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    K1HausdorffSpace X :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- Every $k_1$-Hausdorff space is $KC$: for any compact $K \subseteq X$ and $x \notin K$, the
compact subspace $Y = K \cup \{x\}$ is $T_2$, making $K$ closed in $Y$ and $\{x\}$ open in $Y$, so
$x$ is not a limit point of $K$ in $X$. -/
theorem kcSpace_of_k1HausdorffSpace (X : Type*) [TopologicalSpace X] [K1HausdorffSpace X] :
    KCSpace X := by
  refine ⟨fun K hK ↦ isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hxK ↦ ?_)⟩
  let Y : Set X := insert x K
  have hY_compact : IsCompact Y := hK.insert x
  have _ : T2Space Y := K1HausdorffSpace.t2Space_of_isCompact hY_compact
  let K' : Set Y := ((↑) : Y → X) ⁻¹' K
  have hK'_img : ((↑) : Y → X) '' K' = K := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (Set.subset_insert x K)]
  have hK'_compact : IsCompact K' :=
    Topology.IsInducing.subtypeVal.isCompact_iff.mpr (hK'_img ▸ hK)
  have hK'_closed : IsClosed K' := hK'_compact.isClosed
  obtain ⟨U, hUo, hU_pre⟩ := isOpen_induced_iff.mp hK'_closed.isOpen_compl
  refine ⟨U, fun z hzU hzK ↦ ?_, hUo, ?_⟩
  · have hz_mem : (⟨z, Set.mem_insert_of_mem x hzK⟩ : Y) ∈ ((↑) : Y → X) ⁻¹' U := hzU
    rw [hU_pre] at hz_mem
    exact hz_mem hzK
  · have hx_compl : (⟨x, Set.mem_insert x K⟩ : Y) ∈ K'ᶜ := hxK
    rw [← hU_pre] at hx_compl
    exact hx_compl

/-- Combined implication chain $T_2 \Rightarrow k_1H \Rightarrow KC$. -/
theorem t2_k1Hausdorff_kc_chain (X : Type*) [TopologicalSpace X] :
    (T2Space X → K1HausdorffSpace X) ∧ (K1HausdorffSpace X → KCSpace X) :=
  ⟨fun _ ↦ k1HausdorffSpace_of_t2Space X, fun _ ↦ kcSpace_of_k1HausdorffSpace X⟩

/-! ### 3. Anticompact and Hyperconnected Spaces, and Counterexample S17 -/

/-- A topological space is anticompact if and only if all of its compact subsets are finite. -/
theorem isAnticompactSpace_iff_compact_finite (X : Type*) [TopologicalSpace X] :
    IsAnticompactSpace X ↔ ∀ K : Set X, IsCompact K → K.Finite :=
  isAnticompactSpace_iff X

/-- Every anticompact $T_1$ space is $k_1$-Hausdorff: every compact subset is a finite $T_1$
subspace, hence discrete, and therefore $T_2$. -/
theorem anticompact_t1_k1HausdorffSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [IsAnticompactSpace X] : K1HausdorffSpace X := by
  refine ⟨fun K hK ↦ ?_⟩
  have _ : Finite K := (IsAnticompactSpace.finite_of_isCompact hK).to_subtype
  have _ : DiscreteTopology K := Finite.instDiscreteTopology
  infer_instance

/-- A topological space is hyperconnected if and only if every nonempty open subset is dense. -/
theorem isHyperconnectedSpace_iff_open_nonempty_dense (X : Type*) [TopologicalSpace X] :
    IsHyperconnectedSpace X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → Dense U :=
  isHyperconnectedSpace_iff X

/-- `CocountableSpace α` is nontrivial whenever $\alpha$ is uncountable. -/
instance CocountableSpace.instNontrivial {α : Type*} [Uncountable α] :
    Nontrivial (CocountableSpace α) :=
  (WithTopology.equiv α (cocountableTopology α)).nontrivial

/-- `CocountableSpace α` is a $T_1$ space, as singletons are countable and therefore closed. -/
theorem CocountableSpace.t1Space (α : Type*) : T1Space (CocountableSpace α) :=
  ⟨fun x ↦ CocountableSpace.isClosed_iff.mpr (Or.inr (Set.countable_singleton x))⟩

/-- `CocountableSpace α` is anticompact. -/
theorem CocountableSpace.isAnticompactSpace (α : Type*) :
    IsAnticompactSpace (CocountableSpace α) :=
  inferInstance

/-- On an uncountable type $\alpha$, `CocountableSpace α` is hyperconnected: any two nonempty open
subsets have countable complements, so their intersection has countable complement and cannot be
empty. -/
theorem CocountableSpace.isHyperconnectedSpace (α : Type*) [Uncountable α] :
    IsHyperconnectedSpace (CocountableSpace α) := by
  refine ⟨fun U hUo hUne ↦ dense_iff_inter_open.mpr fun V hVo hVne ↦ ?_⟩
  have hUc : Uᶜ.Countable :=
    (CocountableSpace.isOpen_iff.mp hUo).resolve_left hUne.ne_empty
  have hVc : Vᶜ.Countable :=
    (CocountableSpace.isOpen_iff.mp hVo).resolve_left hVne.ne_empty
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have huniv : (Set.univ : Set (CocountableSpace α)) = Vᶜ ∪ Uᶜ := by
    rw [← Set.compl_inter, hemp, Set.compl_empty]
  have _ : Countable (CocountableSpace α) :=
    Set.countable_univ_iff.mp (huniv ▸ hVc.union hUc)
  have hcntα : Countable α :=
    (WithTopology.equiv α (cocountableTopology α)).symm.injective.countable
  exact not_countable hcntα

/-- On an uncountable type $\alpha$, `CocountableSpace α` is not $T_2$ because it is nontrivial and
hyperconnected. -/
theorem CocountableSpace.not_t2Space (α : Type*) [Uncountable α] :
    ¬ T2Space (CocountableSpace α) := by
  have _ : IsHyperconnectedSpace (CocountableSpace α) := CocountableSpace.isHyperconnectedSpace α
  exact IsHyperconnectedSpace.not_t2Space

/-- `CocountableSpace α` is $k_1$-Hausdorff because it is anticompact and $T_1$. -/
theorem CocountableSpace.k1HausdorffSpace (α : Type*) :
    K1HausdorffSpace (CocountableSpace α) :=
  anticompact_t1_k1HausdorffSpace (CocountableSpace α)

/-- Counterexample S17 (`SpaceS17 = CocountableSpace ℝ`) is nontrivial, $T_1$, anticompact,
hyperconnected, and $k_1$-Hausdorff, yet not $T_2$. -/
theorem spaceS17_k1Hausdorff_not_t2 :
    Nontrivial SpaceS17 ∧ T1Space SpaceS17 ∧ IsAnticompactSpace SpaceS17 ∧
      IsHyperconnectedSpace SpaceS17 ∧ K1HausdorffSpace SpaceS17 ∧ ¬ T2Space SpaceS17 :=
  ⟨inferInstance, CocountableSpace.t1Space ℝ, CocountableSpace.isAnticompactSpace ℝ,
    CocountableSpace.isHyperconnectedSpace ℝ, CocountableSpace.k1HausdorffSpace ℝ,
    CocountableSpace.not_t2Space ℝ⟩

/-- For uncountable $\alpha$, the one-point compactification `OnePoint (CocountableSpace α)` is
$US$ (since `CocountableSpace α` is $KC$) yet not $KC$, as the complement of any singleton from
`CocountableSpace α` is compact without being closed. -/
theorem not_kcSpace_onePoint_cocountableSpace (α : Type*) [Uncountable α] :
    ¬ KCSpace (OnePoint (CocountableSpace α)) := by
  classical
  intro hKC
  obtain ⟨x₀⟩ : Nonempty (CocountableSpace α) := inferInstance
  let K : Set (OnePoint (CocountableSpace α)) := {(x₀ : OnePoint (CocountableSpace α))}ᶜ
  have hK_compact : IsCompact K := by
    refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
    have hinfK : (∞ : OnePoint (CocountableSpace α)) ∈ K := OnePoint.infty_ne_coe x₀
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hinfK)
    have hC_comp :
        IsCompact (((↑) : CocountableSpace α → OnePoint (CocountableSpace α)) ⁻¹' U i₀)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hi₀).mp (hUo i₀)).2
    have hC_fin :
        (((↑) : CocountableSpace α → OnePoint (CocountableSpace α)) ⁻¹' U i₀)ᶜ.Finite :=
      IsAnticompactSpace.finite_of_isCompact hC_comp
    let B : Set (CocountableSpace α) :=
      {y | (y : OnePoint (CocountableSpace α)) ∉ U i₀ ∧ y ≠ x₀}
    have hB_fin : B.Finite := hC_fin.subset fun _ hy ↦ hy.1
    have hB_cov : ∀ y : B, ∃ i : ι, (y.1 : OnePoint (CocountableSpace α)) ∈ U i := fun y ↦
      Set.mem_iUnion.mp (hcov (OnePoint.coe_injective.ne y.2.2))
    choose g hg using hB_cov
    let _ : Fintype B := hB_fin.fintype
    refine ⟨insert i₀ (Finset.univ.image g), fun z hzK ↦ ?_⟩
    cases z using OnePoint.rec with
    | infty =>
      exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
    | coe y =>
      by_cases hyU : (y : OnePoint (CocountableSpace α)) ∈ U i₀
      · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hyU⟩
      · have hyx : y ≠ x₀ := fun h ↦ hzK (congrArg _ h)
        let yb : B := ⟨y, hyU, hyx⟩
        exact Set.mem_iUnion₂.mpr
          ⟨g yb, Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ yb)), hg yb⟩
  have hK_closed : IsClosed K := hKC.isClosed_of_isCompact hK_compact
  have hx₀_open_onePoint : IsOpen ({(x₀ : OnePoint (CocountableSpace α))} : Set _) := by
    simpa [K] using hK_closed.isOpen_compl
  have hx₀_open : IsOpen ({x₀} : Set (CocountableSpace α)) := by
    rw [← OnePoint.isOpen_image_coe, Set.image_singleton]
    exact hx₀_open_onePoint
  rcases CocountableSpace.isOpen_iff.mp hx₀_open with hemp | hcnt
  · exact Set.singleton_ne_empty x₀ hemp
  · have huniv : (Set.univ : Set (CocountableSpace α)) = {x₀} ∪ {x₀}ᶜ :=
      (Set.union_compl_self {x₀}).symm
    have _ : Countable (CocountableSpace α) :=
      Set.countable_univ_iff.mp (huniv ▸ (Set.countable_singleton x₀).union hcnt)
    have hcntα : Countable α :=
      (WithTopology.equiv α (cocountableTopology α)).symm.injective.countable
    exact not_countable hcntα

/-! ### 4. One-Point Compactifications and Counterexample S29 -/

/-- Any compact space that fails to be $T_2$ also fails to be $k_1$-Hausdorff, since the whole
space is itself a compact subspace. -/
theorem not_k1HausdorffSpace_of_compactSpace_not_t2Space {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (h : ¬ T2Space X) : ¬ K1HausdorffSpace X := by
  intro hk1
  have _ : T2Space (Set.univ : Set X) := hk1.t2Space_of_isCompact isCompact_univ
  exact h (Homeomorph.Set.univ X).t2Space

/-- Open subsets of `OnePoint X` missing $\infty$ are precisely the open subsets of $X$. -/
theorem onePoint_isOpen_iff_of_notMem {X : Type*} [TopologicalSpace X] {U : Set (OnePoint X)}
    (h : (∞ : OnePoint X) ∉ U) :
    IsOpen U ↔ IsOpen (((↑) : X → OnePoint X) ⁻¹' U) :=
  OnePoint.isOpen_iff_of_notMem h

/-- Open neighborhoods of $\infty$ in `OnePoint X` are precisely the complements of closed and
compact subsets of $X$. -/
theorem onePoint_isOpen_iff_of_mem {X : Type*} [TopologicalSpace X] {U : Set (OnePoint X)}
    (h : (∞ : OnePoint X) ∈ U) :
    IsOpen U ↔
      IsClosed (((↑) : X → OnePoint X) ⁻¹' U)ᶜ ∧ IsCompact (((↑) : X → OnePoint X) ⁻¹' U)ᶜ :=
  OnePoint.isOpen_iff_of_mem h

/-- Wilansky's criterion: the one-point compactification of a compactly coherent (e.g.
compactly-generated / sequential) $KC$ space that is not weakly locally compact is $KC$ yet not
$T_2$ (and hence not $k_1$-Hausdorff). -/
theorem onePoint_kcSpace_not_t2Space_of_not_weaklyLocallyCompact {X : Type*} [TopologicalSpace X]
    [CompactlyCoherentSpace X] [KCSpace X] (h : ¬ WeaklyLocallyCompactSpace X) :
    KCSpace (OnePoint X) ∧ ¬ T2Space (OnePoint X) ∧ ¬ K1HausdorffSpace (OnePoint X) := by
  have hpair := KCSpace.onePoint_kcSpace_and_not_t2Space h
  exact ⟨hpair.1, hpair.2, not_k1HausdorffSpace_of_compactSpace_not_t2Space hpair.2⟩

/-- `SpaceS29` (`OnePoint ℚ`) is a $KC$ space. -/
instance SpaceS29.instKCSpace : KCSpace SpaceS29 :=
  KCSpace.onePoint_kcSpace_of_compactlyCoherentSpace

/-- `SpaceS29` (`OnePoint ℚ`) is not Hausdorff (`T2Space`). -/
theorem SpaceS29.not_t2Space : ¬ T2Space SpaceS29 :=
  not_t2Space_onePoint_of_not_weaklyLocallyCompactSpace
    IsNowhereLocallyCompactSpace.not_weaklyLocallyCompactSpace

/-- `SpaceS29` (`OnePoint ℚ`) is not $k_1$-Hausdorff. -/
theorem SpaceS29.not_k1HausdorffSpace : ¬ K1HausdorffSpace SpaceS29 :=
  not_k1HausdorffSpace_of_compactSpace_not_t2Space SpaceS29.not_t2Space

/-- Counterexample S29 (`OnePoint ℚ`) is $KC$ yet neither $k_1$-Hausdorff nor $T_2$. -/
theorem spaceS29_kc_not_k1Hausdorff :
    KCSpace SpaceS29 ∧ ¬ K1HausdorffSpace SpaceS29 ∧ ¬ T2Space SpaceS29 :=
  ⟨inferInstance, SpaceS29.not_k1HausdorffSpace, SpaceS29.not_t2Space⟩

/-! ### 5. Non-Reversibility of Wilansky's Introductory Chain -/

/-- There exists a nontrivial `Type 0` topological space that is $KC$ but not $T_2$. -/
theorem exists_kcSpace_not_t2Space :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ KCSpace X ∧ ¬ T2Space X :=
  ⟨SpaceS29, inferInstance, inferInstance, inferInstance, SpaceS29.not_t2Space⟩

/-- There exists a nontrivial `Type 0` topological space that is $US$ but not $KC$. -/
theorem exists_usSpace_not_kcSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ USSpace X ∧ ¬ KCSpace X :=
  let z₀ : SpaceS17 := (WithTopology.equiv ℝ (cocountableTopology ℝ)).symm 0
  ⟨OnePoint SpaceS17, inferInstance, ⟨⟨∞, (z₀ : OnePoint SpaceS17), OnePoint.infty_ne_coe z₀⟩⟩,
    KCSpace.onePoint_usSpace, not_kcSpace_onePoint_cocountableSpace ℝ⟩

/-- There exists a nontrivial `Type 0` topological space that is $T_1$ but not $US$. -/
theorem exists_t1Space_not_usSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ T1Space X ∧ ¬ USSpace X :=
  ⟨CofiniteTopology ℕ, inferInstance,
    ⟨⟨CofiniteTopology.of 0, CofiniteTopology.of 1,
      fun h ↦ Nat.zero_ne_one (CofiniteTopology.of.injective h)⟩⟩,
    inferInstance, not_usSpace_cofiniteTopology_nat⟩

/-- Wilansky's complete introductory proposition: $T_2 \Rightarrow KC \Rightarrow US \Rightarrow
T_1$, with no implication reversing. -/
theorem t2_kc_us_t1_strict_chain :
    (∀ (X : Type*) [TopologicalSpace X], T2Space X → KCSpace X) ∧
      (∀ (X : Type*) [TopologicalSpace X], KCSpace X → USSpace X) ∧
      (∀ (X : Type*) [TopologicalSpace X], USSpace X → T1Space X) ∧
      (∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ KCSpace X ∧ ¬ T2Space X) ∧
      (∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ USSpace X ∧ ¬ KCSpace X) ∧
      (∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ T1Space X ∧ ¬ USSpace X) :=
  ⟨fun X _ _ ↦ kcSpace_of_t2Space X,
    fun X _ _ ↦ usSpace_of_kcSpace X,
    fun X _ _ ↦ t1Space_of_usSpace X,
    exists_kcSpace_not_t2Space,
    exists_usSpace_not_kcSpace,
    exists_t1Space_not_usSpace⟩

/-! ### 6. Steen--Seebach Counterexample #99 (`SpaceS97`) -/

/-- `SpaceS97` is compact: an open cover's member around `inftyY` leaves only finitely many rows
uncovered, and its member around `inftyX` leaves only finitely many points uncovered in each of
those finitely many rows. -/
instance SpaceS97.instCompactSpace : CompactSpace SpaceS97 := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_⟩
  obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ SpaceS97.inftyX))
  obtain ⟨iy, hiy⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ SpaceS97.inftyY))
  let R : Set ℕ := {r : ℕ | ∃ c : ℕ, SpaceS97.grid c r ∉ U iy}
  have hR : R.Finite := ((SpaceS97.isOpen_iff.mp (hUo iy)).2 hiy)
  let C : ℕ → Set ℕ := fun r ↦ {c : ℕ | SpaceS97.grid c r ∉ U ix}
  have hC : ∀ r : ℕ, (C r).Finite := (SpaceS97.isOpen_iff.mp (hUo ix)).1 hix
  let G : Set SpaceS97 := ⋃ r ∈ R, (fun c ↦ SpaceS97.grid c r) '' C r
  have hG : G.Finite := hR.biUnion fun r _ ↦ (hC r).image _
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
    by_cases hrU : SpaceS97.grid c r ∈ U iy
    · exact Set.mem_iUnion₂.mpr
        ⟨iy, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hrU⟩
    · by_cases hcU : SpaceS97.grid c r ∈ U ix
      · exact Set.mem_iUnion₂.mpr ⟨ix, Finset.mem_insert_self _ _, hcU⟩
      · have hzG : SpaceS97.grid c r ∈ G :=
          Set.mem_iUnion₂.mpr ⟨r, ⟨c, hrU⟩, ⟨c, hcU, rfl⟩⟩
        let zg : G := ⟨SpaceS97.grid c r, hzG⟩
        exact Set.mem_iUnion₂.mpr
          ⟨g zg, Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ zg))), hg zg⟩

/-- `SpaceS97` is not Hausdorff (`T2Space`), since every open neighborhood of `inftyY` contains an
entire row and every open neighborhood of `inftyX` contains cofinitely many points of that row. -/
theorem SpaceS97.not_t2Space : ¬ T2Space SpaceS97 := by
  intro hT2
  have hne : SpaceS97.inftyX ≠ SpaceS97.inftyY := fun h ↦ by cases h
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation hne
  have hR_fin : {r : ℕ | ∃ c : ℕ, SpaceS97.grid c r ∉ V}.Finite :=
    (SpaceS97.isOpen_iff.mp hVo).2 hyV
  obtain ⟨r₀, hr₀⟩ := hR_fin.exists_notMem
  have hC_fin : {c : ℕ | SpaceS97.grid c r₀ ∉ U}.Finite :=
    (SpaceS97.isOpen_iff.mp hUo).1 hxU r₀
  obtain ⟨c₀, hc₀⟩ := hC_fin.exists_notMem
  have hmemU : SpaceS97.grid c₀ r₀ ∈ U := not_not.mp hc₀
  have hmemV : SpaceS97.grid c₀ r₀ ∈ V := by
    by_contra hnotV
    exact hr₀ ⟨c₀, hnotV⟩
  exact Set.disjoint_left.mp hdisj hmemU hmemV

/-- `SpaceS97` is a $KC$ space: if a subset $K$ is not closed, either `inftyX` is missing while $K$
hits some row $r_0$ infinitely often (refuted by covering $K$ with a neighborhood of `inftyY`
missing row $r_0$ plus singletons in row $r_0$), or `inftyY` is missing while $K$ hits infinitely
many rows (refuted by covering $K$ with a neighborhood of `inftyX` missing one chosen point of $K$
per row plus those singletons). -/
instance SpaceS97.instKCSpace : KCSpace SpaceS97 := by
  classical
  refine ⟨fun K hK ↦ ?_⟩
  rw [← isOpen_compl_iff, SpaceS97.isOpen_iff]
  refine ⟨fun hx r₀ ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hinf_col
    have hinf : {c : ℕ | SpaceS97.grid c r₀ ∈ K}.Infinite :=
      fun hfin ↦ hinf_col (hfin.subset fun c hc ↦ not_not.mp hc)
    let Vy : Set SpaceS97 :=
      {z : SpaceS97 | z ≠ SpaceS97.inftyX ∧ ∀ c : ℕ, z ≠ SpaceS97.grid c r₀}
    have hVy_open : IsOpen Vy := by
      rw [SpaceS97.isOpen_iff]
      refine ⟨fun hxVy ↦ False.elim (hxVy.1 rfl), fun _ ↦ ?_⟩
      refine (Set.finite_singleton r₀).subset fun r ⟨c, hc⟩ ↦ ?_
      by_contra hrr₀
      exact hc ⟨(fun h ↦ by cases h), fun c' hEq ↦ hrr₀ (SpaceS97.grid.inj hEq).2⟩
    let U : Option ℕ → Set SpaceS97
      | none => Vy
      | some c => {SpaceS97.grid c r₀}
    have hUo : ∀ o : Option ℕ, IsOpen (U o) := by
      rintro (_ | c)
      · exact hVy_open
      · exact SpaceS97.isOpen_singleton_grid c r₀
    have hcov : K ⊆ ⋃ o : Option ℕ, U o := by
      intro z hzK
      cases z with
      | inftyX => exact False.elim (hx hzK)
      | inftyY =>
        exact Set.mem_iUnion.mpr ⟨none, ⟨(fun h ↦ by cases h), fun _ h ↦ by cases h⟩⟩
      | grid c r =>
        by_cases hrr₀ : r = r₀
        · subst hrr₀
          exact Set.mem_iUnion.mpr ⟨some c, rfl⟩
        · exact Set.mem_iUnion.mpr
            ⟨none, ⟨(fun h ↦ by cases h), fun c' hEq ↦ hrr₀ (SpaceS97.grid.inj hEq).2⟩⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
    have hsub : {c : ℕ | SpaceS97.grid c r₀ ∈ K} ⊆ Option.some ⁻¹' (t : Set (Option ℕ)) := by
      intro c hcK
      obtain ⟨o, hot, hmem⟩ := Set.mem_iUnion₂.mp (ht hcK)
      cases o with
      | none => exact False.elim (hmem.2 c rfl)
      | some c' =>
        have hcc' : c = c' := (SpaceS97.grid.inj hmem).1
        exact hcc' ▸ hot
    exact hinf ((t.finite_toSet.preimage (Option.some_injective ℕ).injOn).subset hsub)
  · by_contra hinf_row
    let R : Set ℕ := {r : ℕ | ∃ c : ℕ, SpaceS97.grid c r ∈ K}
    have hR_inf : R.Infinite :=
      fun hfin ↦ hinf_row (hfin.subset fun r ⟨c, hc⟩ ↦ ⟨c, not_not.mp hc⟩)
    let cSel : ℕ → ℕ := fun r ↦ if hr : r ∈ R then Classical.choose hr else 0
    have hcSel_mem : ∀ r ∈ R, SpaceS97.grid (cSel r) r ∈ K := by
      intro r hr
      dsimp only [cSel]
      split_ifs
      exact Classical.choose_spec hr
    let Vx : Set SpaceS97 :=
      {z : SpaceS97 | z ≠ SpaceS97.inftyY ∧ ∀ r ∈ R, z ≠ SpaceS97.grid (cSel r) r}
    have hVx_open : IsOpen Vx := by
      rw [SpaceS97.isOpen_iff]
      refine ⟨fun _ r ↦ ?_, fun hyVx ↦ False.elim (hyVx.1 rfl)⟩
      refine (Set.finite_singleton (cSel r)).subset fun c hc ↦ ?_
      by_contra hcc
      refine hc ⟨(fun h ↦ by cases h), fun r' _ hEq ↦ ?_⟩
      rcases SpaceS97.grid.inj hEq with ⟨h1, h2⟩
      exact hcc (h2 ▸ h1)
    let U : Option ℕ → Set SpaceS97
      | none => Vx
      | some r => {SpaceS97.grid (cSel r) r}
    have hUo : ∀ o : Option ℕ, IsOpen (U o) := by
      rintro (_ | r)
      · exact hVx_open
      · exact SpaceS97.isOpen_singleton_grid (cSel r) r
    have hcov : K ⊆ ⋃ o : Option ℕ, U o := by
      intro z hzK
      cases z with
      | inftyY => exact False.elim (hy hzK)
      | inftyX =>
        exact Set.mem_iUnion.mpr ⟨none, ⟨(fun h ↦ by cases h), fun _ _ h ↦ by cases h⟩⟩
      | grid c r =>
        by_cases hhit : r ∈ R ∧ c = cSel r
        · rw [hhit.2]
          exact Set.mem_iUnion.mpr ⟨some r, rfl⟩
        · refine Set.mem_iUnion.mpr ⟨none, ⟨(fun h ↦ by cases h), fun r' hr' hEq ↦ ?_⟩⟩
          rcases SpaceS97.grid.inj hEq with ⟨hcEq, hrEq⟩
          exact hhit ⟨hrEq ▸ hr', hrEq ▸ hcEq⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
    have hsub : R ⊆ Option.some ⁻¹' (t : Set (Option ℕ)) := by
      intro r hr
      obtain ⟨o, hot, hmem⟩ := Set.mem_iUnion₂.mp (ht (hcSel_mem r hr))
      cases o with
      | none => exact False.elim (hmem.2 r hr rfl)
      | some r' =>
        have hrr' : r = r' := (SpaceS97.grid.inj hmem).2
        exact hrr' ▸ hot
    exact hR_inf ((t.finite_toSet.preimage (Option.some_injective ℕ).injOn).subset hsub)

/-- `SpaceS97` is a $T_1$ space (since it is $KC$). -/
instance SpaceS97.instT1Space : T1Space SpaceS97 :=
  inferInstance

/-- `SpaceS97` is not $k_1$-Hausdorff because it is compact yet not $T_2$. -/
theorem SpaceS97.not_k1HausdorffSpace : ¬ K1HausdorffSpace SpaceS97 :=
  not_k1HausdorffSpace_of_compactSpace_not_t2Space SpaceS97.not_t2Space

/-- Summary of Steen--Seebach Counterexample #99 (`SpaceS97`): compact, $KC$, $T_1$, not
$k_1$-Hausdorff, and not $T_2$. -/
theorem spaceS97_compact_kc_not_k1Hausdorff :
    CompactSpace SpaceS97 ∧ KCSpace SpaceS97 ∧ T1Space SpaceS97 ∧
      ¬ K1HausdorffSpace SpaceS97 ∧ ¬ T2Space SpaceS97 :=
  ⟨inferInstance, inferInstance, inferInstance,
    SpaceS97.not_k1HausdorffSpace, SpaceS97.not_t2Space⟩

end Papers.arxiv_2312_08328
