module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Hong Xie, Hai-Hua Lin, Piyu Li, "The
   quotient spaces of topological groups with a $q$-point", arXiv:2311.08814 (v1),
   https://arxiv.org/abs/2311.08814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08814.DoubleCosetMetrization
public import Papers.arxiv_2311_08814.PointSetMappings

/-!
# Quotient Spaces of Feathered and Generalized $q$-Space Groups

Formalization of Section 1 and Section 4 main quotient theorems of Li-Hong Xie, Hai-Hua Lin, and
Piyu Li, *The quotient spaces of topological groups with a $q$-point* (`arXiv:2311.08814v1`),
proved under standard Lean axioms, without assuming `T2Space` on the ambient topological group
$G$ in the quotient theorems.

## Main declarations

* `exists_shrinking_openSymmNhdsOne`, `shrinkingSeqSubgroup`, `isClosed_shrinkingSeqSubgroup`:
  inductive construction of shrinking sequences of symmetric open neighborhoods of $1$ with
  $V_{n+1}^2 \subseteq V_n$ and the closed subgroup $K = \bigcap_n V_n$.
* `IsCountableNhdsBaseAt.isStronglyNeutralSubgroup_of_mul_subset`,
  `IsCountableNhdsBaseAt.isClosedMap_rightCosetMk_of_mul_subset`,
  `IsCountableNhdsBaseAt.metrizableSpace_rightCosetSpace_of_mul_subset`,
  `IsCountableNhdsBaseAt.metrizableSpace_rightCosetSpace_of_mul_subset_t2`:
  Lemma 4.1.
* `isOpenPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup`,
  `isPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup`: Theorem 1.1.
* `isOpenQuasiPerfectPreimageOfMetrizable_quotientGroup_of_exists_isQPoint`,
  `isMSpace_quotientGroup_of_exists_isQPoint`: Theorem 4.3.
* `isQSpace_iff_isOpenQuasiPerfectPreimageOfMetrizable`: Corollary 4.4 / Theorem 1.2.
* `isOpenSeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrictQPoint`:
  Theorem 4.5.
* `isStrictQSpace_iff_isOpenSeqPerfectPreimageOfMetrizable`: Corollary 4.7 / Theorem 1.4.
* `isOpenStronglySeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrongQPoint`:
  Theorem 4.9.
* `isStrongQSpace_iff_isOpenStronglySeqPerfectPreimageOfMetrizable`:
  Corollary 4.11 / Theorem 1.3.
* `circleQuotient_satisfies_qSpaceQuotientTheorems`: non-vacuity instantiation on
  $\mathbb{R} / \mathbb{Z}$ (`Multiplicative ℝ` modulo `Subgroup.zpowers (Multiplicative.ofAdd 1)`).

## Source correspondence

* `main.tex`, Sections 1 and 4:
  - Theorem 1.1 (`\label{the1.1}`, lines 129–131):
    `isOpenPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup`,
    `isPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup`.
  - Theorem 1.2 / Corollary 4.4 (`\label{PY}`, lines 135–137, 397–399):
    `isQSpace_iff_isOpenQuasiPerfectPreimageOfMetrizable`.
  - Theorem 1.3 / Corollary 4.11 (lines 145–147, 495–497):
    `isStrongQSpace_iff_isOpenStronglySeqPerfectPreimageOfMetrizable`.
  - Theorem 1.4 / Corollary 4.7 (lines 152–154, 438–440):
    `isStrictQSpace_iff_isOpenSeqPerfectPreimageOfMetrizable`.
  - Lemma 4.1 (`\label{Lema1}`, lines 354–357):
    `IsCountableNhdsBaseAt.isStronglyNeutralSubgroup_of_mul_subset`,
    `IsCountableNhdsBaseAt.isClosedMap_rightCosetMk_of_mul_subset`,
    `IsCountableNhdsBaseAt.metrizableSpace_rightCosetSpace_of_mul_subset`,
    `IsCountableNhdsBaseAt.metrizableSpace_rightCosetSpace_of_mul_subset_t2`.
  - Theorem 4.3 (`\label{th}`, lines 371–393):
    `isOpenQuasiPerfectPreimageOfMetrizable_quotientGroup_of_exists_isQPoint`,
    `isMSpace_quotientGroup_of_exists_isQPoint`.
  - Theorem 4.5 (`\label{th2}`, lines 403–425):
    `isOpenSeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrictQPoint`.
  - Theorem 4.9 (`\label{th3}`, lines 456–480):
    `isOpenStronglySeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrongQPoint`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2311_08814

universe u

/-! ### 1. Shrinking symmetric open neighborhood sequences and closed subgroups -/

section ShrinkingSequences

variable {G : Type*} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- If `V : ℕ → Set G` contains `1` at every index and satisfies `V (n + 1) * V (n + 1) ⊆ V n`,
then `V` is antitone. -/
theorem antitone_of_mul_self_subset {V : ℕ → Set G} (hV1 : ∀ n, (1 : G) ∈ V n)
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) : Antitone V :=
  antitone_nat_of_succ_le fun n x hx ↦ by
    simpa using hVmul n ⟨x, hx, 1, hV1 (n + 1), mul_one x⟩

/-- If `V : ℕ → Set G` consists of symmetric open neighborhoods of `1` with
`V (n + 1) * V (n + 1) ⊆ V n`, then `closure (V (n + 1)) ⊆ V n` for every `n`. -/
theorem closure_succ_subset_of_openSymmNhdsOne_mul [IsTopologicalGroup G] {V : ℕ → Set G}
    (hV : ∀ n, V n ∈ openSymmNhdsOne G) (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) (n : ℕ) :
    closure (V (n + 1)) ⊆ V n := by
  intro x hx
  have hopen : IsOpen (V (n + 1) * {x}) := (hV (n + 1)).1.mul_right
  have hxmem : x ∈ V (n + 1) * {x} := ⟨1, (hV (n + 1)).2.1, x, rfl, one_mul x⟩
  obtain ⟨y, ⟨v, hv, u, hu, rfl⟩, hyV⟩ := mem_closure_iff.mp hx _ hopen hxmem
  rw [Set.mem_singleton_iff.mp hu] at hyV
  have hv_inv : v⁻¹ ∈ V (n + 1) := inv_mem_of_mem_openSymmNhdsOne (hV (n + 1)) hv
  simpa [mul_assoc] using hVmul n ⟨v⁻¹, hv_inv, v * x, hyV, rfl⟩

omit [Group G] in
private lemma iInter_eq_iInter_closure_of_closure_succ_subset {V : ℕ → Set G}
    (hcl : ∀ n, closure (V (n + 1)) ⊆ V n) : (⋂ n, V n) = ⋂ n, closure (V n) :=
  Set.Subset.antisymm (Set.iInter_mono fun _ ↦ subset_closure) fun _ hx ↦
    Set.mem_iInter.mpr fun n ↦ hcl n (Set.mem_iInter.mp hx (n + 1))

/-- Given a sequence `U : ℕ → Set G` of open neighborhoods of `1` in a topological group `G`,
there exists a sequence `V : ℕ → Set G` in `openSymmNhdsOne G` with `V 0 ⊆ U 0`,
`V (n + 1) * V (n + 1) ⊆ V n`, and `V (n + 1) ⊆ U (n + 1)` for all `n`. -/
theorem exists_shrinking_openSymmNhdsOne [IsTopologicalGroup G] {U : ℕ → Set G}
    (hU : ∀ n, IsOpen (U n) ∧ (1 : G) ∈ U n) :
    ∃ V : ℕ → Set G, (∀ n, V n ∈ openSymmNhdsOne G) ∧ V 0 ⊆ U 0 ∧
      (∀ n, V (n + 1) * V (n + 1) ⊆ V n) ∧ (∀ n, V (n + 1) ⊆ U (n + 1)) := by
  have hex₀ : ∃ W ∈ openSymmNhdsOne G, W ⊆ U 0 :=
    exists_openSymmNhdsOne_subset (hU 0).1 (hU 0).2
  let Vrec : ℕ → {W : Set G // W ∈ openSymmNhdsOne G} :=
    Nat.rec ⟨Classical.choose hex₀, (Classical.choose_spec hex₀).1⟩ fun n W ↦
      let hW := exists_openSymmNhdsOne_mul_self_subset
        (W.2.1.inter (hU (n + 1)).1) ⟨W.2.2.1, (hU (n + 1)).2⟩
      ⟨Classical.choose hW, (Classical.choose_spec hW).1⟩
  refine ⟨fun n ↦ (Vrec n).1, fun n ↦ (Vrec n).2, (Classical.choose_spec hex₀).2,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · have hspec := (Classical.choose_spec (exists_openSymmNhdsOne_mul_self_subset
      ((Vrec n).2.1.inter (hU (n + 1)).1) ⟨(Vrec n).2.2.1, (hU (n + 1)).2⟩)).2.1
    exact hspec.trans Set.inter_subset_left
  · have hspec := (Classical.choose_spec (exists_openSymmNhdsOne_mul_self_subset
      ((Vrec n).2.1.inter (hU (n + 1)).1) ⟨(Vrec n).2.2.1, (hU (n + 1)).2⟩)).2.2
    exact hspec.trans Set.inter_subset_right

/-- The subgroup `⋂ n, V n` associated to a shrinking sequence `V : ℕ → Set G` in
`openSymmNhdsOne G` satisfying `V (n + 1) * V (n + 1) ⊆ V n`. -/
def shrinkingSeqSubgroup (V : ℕ → Set G) (hV : ∀ n, V n ∈ openSymmNhdsOne G)
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) : Subgroup G where
  carrier := ⋂ n, V n
  one_mem' := Set.mem_iInter.mpr fun n ↦ (hV n).2.1
  mul_mem' {a b} ha hb := Set.mem_iInter.mpr fun n ↦
    hVmul n ⟨a, Set.mem_iInter.mp ha (n + 1), b, Set.mem_iInter.mp hb (n + 1), rfl⟩
  inv_mem' ha := Set.mem_iInter.mpr fun n ↦
    inv_mem_of_mem_openSymmNhdsOne (hV n) (Set.mem_iInter.mp ha n)

lemma coe_shrinkingSeqSubgroup (V : ℕ → Set G) (hV : ∀ n, V n ∈ openSymmNhdsOne G)
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) :
    (shrinkingSeqSubgroup V hV hVmul : Set G) = ⋂ n, V n := by rfl

@[simp, grind =] lemma mem_shrinkingSeqSubgroup {V : ℕ → Set G}
    {hV : ∀ n, V n ∈ openSymmNhdsOne G} {hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n} {x : G} :
    x ∈ shrinkingSeqSubgroup V hV hVmul ↔ x ∈ ⋂ n, V n := by rfl

/-- The subgroup `shrinkingSeqSubgroup V` is closed in a topological group `G`. -/
theorem isClosed_shrinkingSeqSubgroup [IsTopologicalGroup G] (V : ℕ → Set G)
    (hV : ∀ n, V n ∈ openSymmNhdsOne G) (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) :
    IsClosed ((shrinkingSeqSubgroup V hV hVmul : Subgroup G) : Set G) := by
  rw [coe_shrinkingSeqSubgroup,
    iInter_eq_iInter_closure_of_closure_succ_subset
      (closure_succ_subset_of_openSymmNhdsOne_mul hV hVmul)]
  exact isClosed_iInter fun _ ↦ isClosed_closure

end ShrinkingSequences

/-! ### 2. Lemma 4.1: Strong neutrality and right-coset metrization -/

section Lemma41

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **Lemma 4.1 (`\label{Lema1}`, part 1)**: If a subgroup `H ≤ G` admits a countable open
neighborhood base `V : ℕ → Set G` satisfying `V (n + 1) * V (n + 1) ⊆ V n` for all `n`, then `H`
is strongly neutral. -/
theorem IsCountableNhdsBaseAt.isStronglyNeutralSubgroup_of_mul_subset {H : Subgroup G}
    {V : ℕ → Set G} (hV : IsCountableNhdsBaseAt V (H : Set G))
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) : IsStronglyNeutralSubgroup H := by
  intro O hO hHO
  obtain ⟨n, hn⟩ := hV.2 O hO hHO
  refine ⟨V (n + 1), (hV.1 (n + 1)).1, (hV.1 (n + 1)).2 H.one_mem, ?_⟩
  rintro _ ⟨h, hh, v, hv, rfl⟩
  exact hn (hVmul n ⟨h, (hV.1 (n + 1)).2 hh, v, hv, rfl⟩)

variable [IsTopologicalGroup G]

private lemma firstCountableTopology_rightCosetSpace_of_hasCountableCharacter
    {H : Subgroup G} (hH : HasCountableCharacter (H : Set G)) :
    FirstCountableTopology (RightCosetSpace H) := by
  obtain ⟨V, hV⟩ := hH
  have hW := hV.image_of_continuous_isOpenMap (continuous_rightCosetMk H) (isOpenMap_rightCosetMk H)
  have himg : rightCosetMk H '' (H : Set G) = {rightCosetMk H (1 : G)} := by
    ext q; simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hh, hq⟩ ↦
        ((rightCosetMk_eq_iff.mpr ⟨h, hh, 1, Set.mem_singleton (1 : G), mul_one h⟩).trans hq).symm,
      fun hq ↦ ⟨1, H.one_mem, hq.symm⟩⟩
  rw [himg] at hW
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := rightCosetMk_surjective H z
  let e := rightCosetMulRightHomeomorph H x
  have hbasis : (𝓝 (rightCosetMk H x)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ e '' (rightCosetMk H '' V n)) := by
    refine Filter.hasBasis_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hnS⟩ ↦ ?_⟩
    · have he1 : e (rightCosetMk H (1 : G)) = rightCosetMk H x := by simp [e]
      obtain ⟨O, hOS, hOopen, h1O⟩ := mem_nhds_iff.mp
        (e.continuous.continuousAt.preimage_mem_nhds (he1 ▸ hS))
      obtain ⟨n, hn⟩ := hW.2 O hOopen (Set.singleton_subset_iff.mpr h1O)
      exact ⟨n, trivial, Set.image_subset_iff.mpr (hn.trans hOS)⟩
    · refine Filter.mem_of_superset ((e.isOpenMap _ (hW.1 n).1).mem_nhds ?_) hnS
      exact ⟨rightCosetMk H (1 : G), (hW.1 n).2 rfl, by simp [e]⟩
  exact hbasis.isCountablyGenerated

/-- **Lemma 4.1 (`\label{Lema1}`, part 2)**: Under the hypotheses of Lemma 4.1, the canonical
quotient map `G → H \ G` is closed (as well as open by `isOpenMap_rightCosetMk`). -/
theorem IsCountableNhdsBaseAt.isClosedMap_rightCosetMk_of_mul_subset {H : Subgroup G}
    {V : ℕ → Set G} (hV : IsCountableNhdsBaseAt V (H : Set G))
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) : IsClosedMap (rightCosetMk H) :=
  (hV.isStronglyNeutralSubgroup_of_mul_subset hVmul).isClosedMap_rightCosetMk

/-- **Lemma 4.1 (`\label{Lema1}`, part 3)**: If `H ≤ G` is a closed subgroup with a countable
open neighborhood base `V : ℕ → Set G` satisfying `V (n + 1) * V (n + 1) ⊆ V n`, then the right
coset space `H \ G` is metrizable. -/
theorem IsCountableNhdsBaseAt.metrizableSpace_rightCosetSpace_of_mul_subset {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) {V : ℕ → Set G} (hV : IsCountableNhdsBaseAt V (H : Set G))
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) :
    TopologicalSpace.MetrizableSpace (RightCosetSpace H) := by
  have _ : FirstCountableTopology (RightCosetSpace H) :=
    firstCountableTopology_rightCosetSpace_of_hasCountableCharacter ⟨V, hV⟩
  exact metrizableSpace_rightCosetSpace_of_isNeutralSubgroup hHcl
    (hV.isStronglyNeutralSubgroup_of_mul_subset hVmul).isNeutralSubgroup

/-- **Lemma 4.1 (`\label{Lema1}`, Hausdorff corollary)**: In a `T2Space` topological group `G`,
any subgroup `H ≤ G` with a countable open neighborhood base `V` satisfying
`V (n + 1) * V (n + 1) ⊆ V n` is closed and has metrizable right coset space `H \ G`. -/
theorem IsCountableNhdsBaseAt.metrizableSpace_rightCosetSpace_of_mul_subset_t2 [T2Space G]
    {H : Subgroup G} {V : ℕ → Set G} (hV : IsCountableNhdsBaseAt V (H : Set G))
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) :
    TopologicalSpace.MetrizableSpace (RightCosetSpace H) := by
  have hHcl : IsClosed (H : Set G) := by
    have heq : (H : Set G) * ({(1 : G)} : Set G) = (H : Set G) := by simp
    exact heq ▸ (hV.isStronglyNeutralSubgroup_of_mul_subset hVmul).isClosed_mul_right
      isClosed_singleton
  exact hV.metrizableSpace_rightCosetSpace_of_mul_subset hHcl hVmul

end Lemma41

/-! ### 3. Shared helpers for feathered and generalized $q$-space quotient theorems -/

section SharedHelpers

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma exists_openSymmNhdsOne_mul_subset_of_isCompact {C O : Set G}
    (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ W ∈ openSymmNhdsOne G, C * W ⊆ O := by
  have hsub : C ×ˢ ({(1 : G)} : Set G) ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' O := by
    rintro ⟨c, x⟩ ⟨hc, hx⟩; obtain rfl : x = 1 := hx; simpa using hCO hc
  obtain ⟨A, W₀, -, hW₀o, hCA, h1W₀, hAW₀⟩ :=
    generalized_tube_lemma hC isCompact_singleton (hO.preimage continuous_mul) hsub
  obtain ⟨W, hW_mem, hWW₀⟩ := exists_openSymmNhdsOne_subset hW₀o (h1W₀ rfl)
  refine ⟨W, hW_mem, fun _ ⟨c, hc, w, hw, heq⟩ ↦ ?_⟩
  exact heq ▸ (hAW₀ (Set.mk_mem_prod (hCA hc) (hWW₀ hw)) : c * w ∈ O)

private lemma exists_shrinking_openSymmNhdsOne_compact_mul {C : Set G} {U : ℕ → Set G}
    (hC : IsCompact C) (hU : IsCountableNhdsBaseAt U C) :
    ∃ V : ℕ → Set G, (∀ n, V n ∈ openSymmNhdsOne G) ∧
      (∀ n, C * V n ⊆ U n) ∧ (∀ n, V (n + 1) * V (n + 1) ⊆ V n) := by
  have hex₀ := exists_openSymmNhdsOne_mul_subset_of_isCompact hC (hU.1 0).1 (hU.1 0).2
  let Vrec : ℕ → {W : Set G // W ∈ openSymmNhdsOne G} :=
    Nat.rec ⟨Classical.choose hex₀, (Classical.choose_spec hex₀).1⟩ fun n W ↦
      let hW₁ := exists_openSymmNhdsOne_mul_self_subset W.2.1 W.2.2.1
      let hW₂ := exists_openSymmNhdsOne_mul_subset_of_isCompact hC (hU.1 (n + 1)).1 (hU.1 (n + 1)).2
      ⟨Classical.choose hW₁ ∩ Classical.choose hW₂,
        inter_mem_openSymmNhdsOne (Classical.choose_spec hW₁).1 (Classical.choose_spec hW₂).1⟩
  refine ⟨fun n ↦ (Vrec n).1, fun n ↦ (Vrec n).2, fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero => exact (Classical.choose_spec hex₀).2
    | succ n =>
      have hspec₂ := (Classical.choose_spec (exists_openSymmNhdsOne_mul_subset_of_isCompact
        hC (hU.1 (n + 1)).1 (hU.1 (n + 1)).2)).2
      exact (Set.mul_subset_mul_left Set.inter_subset_right).trans hspec₂
  · have hspec₁ := (Classical.choose_spec (exists_openSymmNhdsOne_mul_self_subset
      (Vrec n).2.1 (Vrec n).2.2.1)).2.1
    exact (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_left).trans hspec₁

omit [Group G] [IsTopologicalGroup G] in
private lemma clusterPt_of_antitone_nhdsBase_countablyCompact {U : ℕ → Set G} {C : Set G}
    (hanti : Antitone U) (hbase : IsCountableNhdsBaseAt U C) (hC : IsCountablyCompact C)
    {s : ℕ → G} (hs : ∀ n, s n ∈ U n) : ∃ a : G, MapClusterPt a Filter.atTop s := by
  by_contra hno; push Not at hno
  let W : ℕ → Set G := fun m ↦ (closure (s '' Set.Ici m))ᶜ
  have hW_open : ∀ m, IsOpen (W m) := fun _ ↦ isClosed_closure.isOpen_compl
  have hW_dir : Directed (· ⊆ ·) W := Monotone.directed_le fun _ _ hij ↦
    Set.compl_subset_compl.mpr (closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hij)))
  have hCW : C ⊆ ⋃ m, W m := fun a _ ↦ by
    have hnot := mt mapClusterPt_atTop_iff_forall_mem_closure.mpr (hno a)
    push Not at hnot; obtain ⟨m, hm⟩ := hnot; exact Set.mem_iUnion.mpr ⟨m, hm⟩
  obtain ⟨m, hm⟩ := hC.elim_directed_cover W hW_open hCW hW_dir
  obtain ⟨n, hn⟩ := hbase.2 (W m) (hW_open m) hm
  exact hn (hanti (le_max_left n m) (hs (max n m)))
    (subset_closure ⟨max n m, le_max_right n m, rfl⟩)

private lemma iInter_subset_closure_of_mul_subset {C : Set G} {U V : ℕ → Set G}
    (h1C : (1 : G) ∈ C) (hU : IsCountableNhdsBaseAt U C) (hCV : ∀ n, C * V n ⊆ U n) :
    (⋂ n, V n) ⊆ closure C := by
  intro x hx
  rw [mem_closure_iff]
  intro O hO hxO
  let W : Set G := (fun w : G ↦ x * w⁻¹) ⁻¹' O
  have hWo : IsOpen W := hO.preimage (continuous_const.mul continuous_inv)
  have h1W : (1 : G) ∈ W := by simpa [W] using hxO
  obtain ⟨n, hn⟩ := hU.2 (C * W) hWo.mul_left fun c hc ↦ ⟨c, hc, 1, h1W, mul_one c⟩
  obtain ⟨c, hc, w, hw, hcw⟩ := hn (hCV n ⟨1, h1C, x, Set.mem_iInter.mp hx n, one_mul x⟩)
  refine ⟨c, ?_, hc⟩
  have hceq : c = x * w⁻¹ := by rw [← hcw, mul_inv_cancel_right]
  rw [hceq]; exact hw

private lemma mem_of_mem_bot_topologicalClosure_of_isOpen {W : Set G} (hW : IsOpen W)
    (h1W : (1 : G) ∈ W) {h : G}
    (hh : h ∈ (((⊥ : Subgroup G).topologicalClosure : Subgroup G) : Set G)) : h ∈ W := by
  obtain ⟨V, hV, hVW⟩ := exists_openSymmNhdsOne_subset hW h1W
  have hcl : h ∈ closure ({(1 : G)} : Set G) := by simpa using hh
  obtain ⟨y, ⟨v, hv, u, hu, hy⟩, hy1⟩ := mem_closure_iff.mp hcl (V * {h}) hV.1.mul_right
    ⟨1, hV.2.1, h, rfl, one_mul h⟩
  rw [Set.mem_singleton_iff.mp hu] at hy
  rw [Set.mem_singleton_iff.mp hy1] at hy
  have hvinv : h = v⁻¹ := eq_inv_of_mul_eq_one_right hy
  exact hVW (hvinv ▸ inv_mem_of_mem_openSymmNhdsOne hV hv)

private lemma mul_bot_topologicalClosure_eq_of_isOpen {U : Set G} (hU : IsOpen U) :
    U * (((⊥ : Subgroup G).topologicalClosure : Subgroup G) : Set G) = U := by
  let H₀ := (⊥ : Subgroup G).topologicalClosure
  refine Set.Subset.antisymm ?_ fun u hu ↦ ⟨u, hu, 1, H₀.one_mem, mul_one u⟩
  rintro _ ⟨u, hu, h, hh, rfl⟩
  exact mem_of_mem_bot_topologicalClosure_of_isOpen (hU.preimage (continuous_const_mul u))
    (by simpa using hu) hh

private lemma mul_bot_topologicalClosure_eq_of_isClosed {F : Set G} (hF : IsClosed F) :
    F * (((⊥ : Subgroup G).topologicalClosure : Subgroup G) : Set G) = F := by
  let H₀ := (⊥ : Subgroup G).topologicalClosure
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, H₀.one_mem, mul_one x⟩
  rintro _ ⟨x, hx, h, hh, rfl⟩
  by_contra hxh
  have hmem : x * h * h⁻¹ ∈ Fᶜ * (H₀ : Set G) := ⟨x * h, hxh, h⁻¹, H₀.inv_mem hh, rfl⟩
  rw [mul_bot_topologicalClosure_eq_of_isOpen hF.isOpen_compl, mul_inv_cancel_right] at hmem
  exact hmem hx

private lemma isCountablyCompact_preimage_quotientMk_bot_topologicalClosure
    {S : Set (G ⧸ (⊥ : Subgroup G).topologicalClosure)} (hS : IsCountablyCompact S) :
    IsCountablyCompact (QuotientGroup.mk ⁻¹' S) := by
  refine IsCountablyCompact.of_seq_clusterPt fun u hu ↦ ?_
  obtain ⟨q₀, hq₀S, hq₀cl⟩ := hS.seq_clusterPt (QuotientGroup.mk ∘ u) hu
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q₀
  refine ⟨x₀, hq₀S, mapClusterPt_iff_frequently.mpr fun W hW ↦ ?_⟩
  obtain ⟨O, hOW, hOopen, hx₀O⟩ := mem_nhds_iff.mp hW
  have hfreq := mapClusterPt_iff_frequently.mp hq₀cl (QuotientGroup.mk '' O)
    ((QuotientGroup.isOpenMap_coe O hOopen).mem_nhds ⟨x₀, hx₀O, rfl⟩)
  refine hfreq.mono fun n hn ↦ hOW ?_
  have hpre : u n ∈ QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' O) := hn
  rw [QuotientGroup.preimage_image_mk_eq_mul,
    mul_bot_topologicalClosure_eq_of_isOpen hOopen] at hpre
  exact hpre

private lemma isSeqCompact_preimage_quotientMk_bot_topologicalClosure
    {S : Set (G ⧸ (⊥ : Subgroup G).topologicalClosure)} (hS : IsSeqCompact S) :
    IsSeqCompact (QuotientGroup.mk ⁻¹' S) := by
  intro u hu
  obtain ⟨q₀, hq₀S, φ, hφ, hlim⟩ := hS (x := QuotientGroup.mk ∘ u) fun n ↦ hu n
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q₀
  refine ⟨x₀, hq₀S, φ, hφ, Filter.tendsto_iff_forall_eventually_mem.mpr fun W hW ↦ ?_⟩
  obtain ⟨O, hOW, hOopen, hx₀O⟩ := mem_nhds_iff.mp hW
  refine (hlim.eventually ((QuotientGroup.isOpenMap_coe O hOopen).mem_nhds
    ⟨x₀, hx₀O, rfl⟩)).mono fun k hk ↦ hOW ?_
  have hpre : u (φ k) ∈ QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' O) := hk
  rw [QuotientGroup.preimage_image_mk_eq_mul,
    mul_bot_topologicalClosure_eq_of_isOpen hOopen] at hpre
  exact hpre

private lemma isClosedMap_quotientMk_bot_topologicalClosure :
    IsClosedMap (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G).topologicalClosure) := by
  intro F hF
  rw [← (QuotientGroup.isQuotientMap_mk _).isClosed_preimage,
    QuotientGroup.preimage_image_mk_eq_mul, mul_bot_topologicalClosure_eq_of_isClosed hF]
  exact hF

private lemma exists_metrizable_quotientMap_of_shrinking_base {K H : Subgroup G}
    (hK_closed : IsClosed (K : Set G)) {V : ℕ → Set G}
    (hV_base : IsCountableNhdsBaseAt V (K : Set G))
    (hVmul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n) (hH : IsClosed (H : Set G)) :
    ∃ (M : Type u) (_ : TopologicalSpace M),
      TopologicalSpace.MetrizableSpace M ∧
      ∃ f : G ⧸ H → M, Function.Surjective f ∧ IsOpenMap f ∧ Continuous f ∧ IsClosedMap f ∧
        ∀ z : M, ∃ x : G, f ⁻¹' {z} = QuotientGroup.mk '' ((· * x) '' (K : Set G)) := by
  have hK_str : IsStronglyNeutralSubgroup K :=
    hV_base.isStronglyNeutralSubgroup_of_mul_subset hVmul
  have _ : TopologicalSpace.MetrizableSpace (RightCosetSpace K) :=
    hV_base.metrizableSpace_rightCosetSpace_of_mul_subset hK_closed hVmul
  refine ⟨DoubleCosetSpace K H, inferInstance,
    metrizableSpace_doubleCosetSpace_of_stronglyNeutral hH hK_str,
    quotientToDoubleCoset K H, quotientToDoubleCoset_surjective K H,
    isOpenMap_quotientToDoubleCoset K H, continuous_quotientToDoubleCoset K H,
    hK_str.isClosedMap_quotientToDoubleCoset H, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z
  refine ⟨x, ?_⟩
  rw [preimage_quotientToDoubleCoset_singleton]
  have hKx : (K : Set G) * {x} = (· * x) '' (K : Set G) := by
    ext y; simp
  rw [hKx]

end SharedHelpers

/-! ### 4. Theorem 1.1: Quotients of feathered topological groups -/

section Theorem11

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Theorem 1.1**: If `G` is a feathered topological group and `H ≤ G` is a
closed subgroup, then the quotient space `G / H` is an open perfect preimage of a metrizable
space. -/
theorem isOpenPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup
    (hG : IsFeatheredGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsOpenPerfectPreimageOfMetrizable (G ⧸ H) := by
  obtain ⟨C₀, ⟨c₀, hc₀⟩, hC₀_cpt, U₀, hU₀_base⟩ := hG
  let tr := Homeomorph.mulLeft c₀⁻¹
  let C : Set G := tr '' C₀
  let U : ℕ → Set G := fun n ↦ tr '' U₀ n
  have h1C : (1 : G) ∈ C := ⟨c₀, hc₀, by simp [tr]⟩
  have hC_cpt : IsCompact C := hC₀_cpt.image tr.continuous
  have hU_base : IsCountableNhdsBaseAt U C :=
    hU₀_base.image_of_continuous_isOpenMap tr.continuous tr.isOpenMap
  obtain ⟨V, hV_mem, hCV, hVmul⟩ := exists_shrinking_openSymmNhdsOne_compact_mul hC_cpt hU_base
  let K : Subgroup G := shrinkingSeqSubgroup V hV_mem hVmul
  have hK_closed : IsClosed (K : Set G) := isClosed_shrinkingSeqSubgroup V hV_mem hVmul
  have hK_cpt : IsCompact (K : Set G) := hC_cpt.closure.of_isClosed_subset hK_closed
    (iInter_subset_closure_of_mul_subset h1C hU_base hCV)
  have hV_anti : Antitone V := antitone_of_mul_self_subset (fun n ↦ (hV_mem n).2.1) hVmul
  have hV_inter : (⋂ n, V n) = ⋂ n, closure (V n) :=
    iInter_eq_iInter_closure_of_closure_succ_subset
      (closure_succ_subset_of_openSymmNhdsOne_mul hV_mem hVmul)
  obtain ⟨hU'_anti, hU'_base⟩ := hU_base.antitone_biInter
  have hV_base : IsCountableNhdsBaseAt V (K : Set G) := by
    refine ((lemma_decreasing_open_seq_clusterPt_iff
      (fun n ↦ (hV_mem n).1) hV_anti hV_inter).mp fun s hs ↦ ?_).1
    refine clusterPt_of_antitone_nhdsBase_countablyCompact
      hU'_anti hU'_base hC_cpt.isCountablyCompact fun n ↦ Set.mem_iInter₂.mpr fun k hk ↦ ?_
    exact hCV k ⟨1, h1C, s n, hV_anti hk (hs n), one_mul (s n)⟩
  obtain ⟨M, tM, hM, f, hsurj, hopen, hcont, hclosed, hfib⟩ :=
    exists_metrizable_quotientMap_of_shrinking_base hK_closed hV_base hVmul hH
  refine ⟨M, tM, hM, f, hsurj, hopen, hcont, hclosed, fun z ↦ ?_⟩
  obtain ⟨x, hfz⟩ := hfib z
  rw [hfz]
  exact (hK_cpt.image (continuous_mul_const x)).image QuotientGroup.continuous_mk

/-- **Theorem 1.1 (`\label{the1.1}`, perfect preimage form)**: If `G` is a feathered topological
group and `H ≤ G` is a closed subgroup, then `G / H` is a perfect preimage of a metrizable
space. -/
theorem isPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup
    (hG : IsFeatheredGroup G) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsPerfectPreimageOfMetrizable (G ⧸ H) :=
  (isOpenPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup hG hH
    ).isPerfectPreimageOfMetrizable

end Theorem11

/-! ### 5. Theorem 4.3 and Corollary 4.4 / Theorem 1.2: $q$-spaces -/

section Theorem43AndCorollary44

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Theorem 4.3**: If `G` is a topological group with a $q$-point and `H ≤ G` is a
closed subgroup, then the quotient space `G / H` is an open quasi-perfect preimage of a metrizable
space. -/
theorem isOpenQuasiPerfectPreimageOfMetrizable_quotientGroup_of_exists_isQPoint
    (hG : ∃ x : G, IsQPoint x) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsOpenQuasiPerfectPreimageOfMetrizable (G ⧸ H) := by
  obtain ⟨x₀, hx₀⟩ := hG
  have h1q : IsQPoint (1 : G) := by
    have heq : Homeomorph.mulLeft x₀⁻¹ x₀ = (1 : G) := by simp
    exact heq ▸ (Homeomorph.isQPoint_iff (Homeomorph.mulLeft x₀⁻¹)).mpr hx₀
  obtain ⟨U, hU_open, hU_q⟩ := h1q
  obtain ⟨V, hV_mem, hV0, hVmul, hVsucc⟩ := exists_shrinking_openSymmNhdsOne hU_open
  have hVU : ∀ n, V n ⊆ U n := fun n ↦ Nat.casesOn n hV0 hVsucc
  let K : Subgroup G := shrinkingSeqSubgroup V hV_mem hVmul
  have hK_closed : IsClosed (K : Set G) := isClosed_shrinkingSeqSubgroup V hV_mem hVmul
  have hV_anti : Antitone V := antitone_of_mul_self_subset (fun n ↦ (hV_mem n).2.1) hVmul
  have hV_inter : (⋂ n, V n) = ⋂ n, closure (V n) :=
    iInter_eq_iInter_closure_of_closure_succ_subset
      (closure_succ_subset_of_openSymmNhdsOne_mul hV_mem hVmul)
  obtain ⟨hV_base, hK_ccpt⟩ := (lemma_decreasing_open_seq_clusterPt_iff
    (fun n ↦ (hV_mem n).1) hV_anti hV_inter).mp fun s hs ↦ hU_q s fun n ↦ hVU n (hs n)
  obtain ⟨M, tM, hM, f, hsurj, hopen, hcont, hclosed, hfib⟩ :=
    exists_metrizable_quotientMap_of_shrinking_base hK_closed hV_base hVmul hH
  refine ⟨M, tM, hM, f, hsurj, hopen, hcont, hclosed, fun z ↦ ?_⟩
  obtain ⟨x, hfz⟩ := hfib z
  rw [hfz]
  exact (hK_ccpt.image (continuous_mul_const x)).image QuotientGroup.continuous_mk

/-- **Theorem 4.3 (`\label{th}`, $M$-space corollary)**: If `G` is a topological group with a
$q$-point and `H ≤ G` is a closed subgroup, then `G / H` is an $M$-space. -/
theorem isMSpace_quotientGroup_of_exists_isQPoint
    (hG : ∃ x : G, IsQPoint x) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsMSpace (G ⧸ H) :=
  (isOpenQuasiPerfectPreimageOfMetrizable_quotientGroup_of_exists_isQPoint hG hH).isMSpace

/-- **Corollary 4.4 / Theorem 1.2**: A topological group `G` is a $q$-space if and
only if `G` is an open quasi-perfect preimage of a metrizable space. -/
theorem isQSpace_iff_isOpenQuasiPerfectPreimageOfMetrizable :
    IsQSpace G ↔ IsOpenQuasiPerfectPreimageOfMetrizable G := by
  refine ⟨fun hG ↦ ?_, IsOpenQuasiPerfectPreimageOfMetrizable.isQSpace⟩
  let H₀ := (⊥ : Subgroup G).topologicalClosure
  obtain ⟨M, tM, hM, f, hfsurj, hfopen, hfcont, hfclosed, hffib⟩ :=
    isOpenQuasiPerfectPreimageOfMetrizable_quotientGroup_of_exists_isQPoint
      ⟨1, hG 1⟩ (⊥ : Subgroup G).isClosed_topologicalClosure
  refine ⟨M, tM, hM, f ∘ QuotientGroup.mk, hfsurj.comp QuotientGroup.mk_surjective,
    hfopen.comp QuotientGroup.isOpenMap_coe, hfcont.comp QuotientGroup.continuous_mk,
    hfclosed.comp isClosedMap_quotientMk_bot_topologicalClosure, fun y ↦ ?_⟩
  rw [Set.preimage_comp]
  exact isCountablyCompact_preimage_quotientMk_bot_topologicalClosure (hffib y)

end Theorem43AndCorollary44

/-! ### 6. Theorem 4.5 and Corollary 4.7 / Theorem 1.4: Strict $q$-spaces -/

section Theorem45AndCorollary47

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Theorem 4.5**: If `G` is a topological group with a strict $q$-point and
`H ≤ G` is a closed subgroup, then the quotient space `G / H` is an open sequentially perfect
preimage of a metrizable space. -/
theorem isOpenSeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrictQPoint
    (hG : ∃ x : G, IsStrictQPoint x) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsOpenSeqPerfectPreimageOfMetrizable (G ⧸ H) := by
  obtain ⟨x₀, hx₀⟩ := hG
  have h1sq : IsStrictQPoint (1 : G) := by
    have heq : Homeomorph.mulLeft x₀⁻¹ x₀ = (1 : G) := by simp
    exact heq ▸ (Homeomorph.isStrictQPoint_iff (Homeomorph.mulLeft x₀⁻¹)).mpr hx₀
  obtain ⟨U, ⟨hU_open, hU_q⟩, hU_seqcpt⟩ := h1sq
  obtain ⟨V, hV_mem, hV0, hVmul, hVsucc⟩ := exists_shrinking_openSymmNhdsOne hU_open
  have hVU : ∀ n, V n ⊆ U n := fun n ↦ Nat.casesOn n hV0 hVsucc
  let K : Subgroup G := shrinkingSeqSubgroup V hV_mem hVmul
  have hK_closed : IsClosed (K : Set G) := isClosed_shrinkingSeqSubgroup V hV_mem hVmul
  have hK_seqcpt : IsSeqCompact (K : Set G) := by
    intro u hu
    obtain ⟨a, _, φ, hφ, hlim⟩ := hU_seqcpt fun n ↦
      Set.mem_iInter.mpr fun m ↦ hVU m (Set.mem_iInter.mp (hu n) m)
    exact ⟨a, hK_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hu (φ k)),
      φ, hφ, hlim⟩
  have hV_anti : Antitone V := antitone_of_mul_self_subset (fun n ↦ (hV_mem n).2.1) hVmul
  have hV_inter : (⋂ n, V n) = ⋂ n, closure (V n) :=
    iInter_eq_iInter_closure_of_closure_succ_subset
      (closure_succ_subset_of_openSymmNhdsOne_mul hV_mem hVmul)
  obtain ⟨hV_base, _⟩ := (lemma_decreasing_open_seq_clusterPt_iff
    (fun n ↦ (hV_mem n).1) hV_anti hV_inter).mp fun s hs ↦ hU_q s fun n ↦ hVU n (hs n)
  obtain ⟨M, tM, hM, f, hsurj, hopen, hcont, hclosed, hfib⟩ :=
    exists_metrizable_quotientMap_of_shrinking_base hK_closed hV_base hVmul hH
  refine ⟨M, tM, hM, f, hsurj, hopen, hcont, hclosed, fun z ↦ ?_⟩
  obtain ⟨x, hfz⟩ := hfib z
  rw [hfz]
  exact (hK_seqcpt.image (continuous_mul_const x).seqContinuous).image
    QuotientGroup.continuous_mk.seqContinuous

/-- **Corollary 4.7 / Theorem 1.4**: A topological group `G` is a strict $q$-space if and only if
`G` is an open sequentially perfect preimage of a metrizable space. -/
theorem isStrictQSpace_iff_isOpenSeqPerfectPreimageOfMetrizable :
    IsStrictQSpace G ↔ IsOpenSeqPerfectPreimageOfMetrizable G := by
  refine ⟨fun hG ↦ ?_, IsOpenSeqPerfectPreimageOfMetrizable.isStrictQSpace⟩
  let H₀ := (⊥ : Subgroup G).topologicalClosure
  obtain ⟨M, tM, hM, f, hfsurj, hfopen, hfcont, hfclosed, hffib⟩ :=
    isOpenSeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrictQPoint
      ⟨1, hG 1⟩ (⊥ : Subgroup G).isClosed_topologicalClosure
  refine ⟨M, tM, hM, f ∘ QuotientGroup.mk, hfsurj.comp QuotientGroup.mk_surjective,
    hfopen.comp QuotientGroup.isOpenMap_coe, hfcont.comp QuotientGroup.continuous_mk,
    hfclosed.comp isClosedMap_quotientMk_bot_topologicalClosure, fun y ↦ ?_⟩
  rw [Set.preimage_comp]
  exact isSeqCompact_preimage_quotientMk_bot_topologicalClosure (hffib y)

end Theorem45AndCorollary47

/-! ### 7. Theorem 4.9 and Corollary 4.11 / Theorem 1.3: Strong $q$-spaces -/

section Theorem49AndCorollary411

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Theorem 4.9**: If `G` is a topological group with a strong $q$-point and
`H ≤ G` is a closed subgroup, then the quotient space `G / H` is an open and strongly
sequentially perfect preimage of a metrizable space. -/
theorem isOpenStronglySeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrongQPoint
    (hG : ∃ x : G, IsStrongQPoint x) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsOpenStronglySeqPerfectPreimageOfMetrizable (G ⧸ H) := by
  obtain ⟨x₀, hx₀⟩ := hG
  have h1sq : IsStrongQPoint (1 : G) := by
    have heq : Homeomorph.mulLeft x₀⁻¹ x₀ = (1 : G) := by simp
    exact heq ▸ (Homeomorph.isStrongQPoint_iff (Homeomorph.mulLeft x₀⁻¹)).mpr hx₀
  obtain ⟨U, hU_open, hU_seq⟩ := h1sq
  obtain ⟨V, hV_mem, hV0, hVmul, hVsucc⟩ := exists_shrinking_openSymmNhdsOne hU_open
  have hVU : ∀ n, V n ⊆ U n := fun n ↦ Nat.casesOn n hV0 hVsucc
  let K : Subgroup G := shrinkingSeqSubgroup V hV_mem hVmul
  have hK_closed : IsClosed (K : Set G) := isClosed_shrinkingSeqSubgroup V hV_mem hVmul
  have hV_anti : Antitone V := antitone_of_mul_self_subset (fun n ↦ (hV_mem n).2.1) hVmul
  have hV_inter : (⋂ n, V n) = ⋂ n, closure (V n) :=
    iInter_eq_iInter_closure_of_closure_succ_subset
      (closure_succ_subset_of_openSymmNhdsOne_mul hV_mem hVmul)
  have hV_q : IsStrongQSequence V (1 : G) :=
    ⟨fun n ↦ ⟨(hV_mem n).1, (hV_mem n).2.1⟩, fun s hs ↦ hU_seq s fun n ↦ hVU n (hs n)⟩
  obtain ⟨hV_base, _⟩ := (lemma_decreasing_open_seq_clusterPt_iff
    (fun n ↦ (hV_mem n).1) hV_anti hV_inter).mp hV_q.isQSequence.2
  have hK_str : IsStronglyNeutralSubgroup K :=
    hV_base.isStronglyNeutralSubgroup_of_mul_subset hVmul
  have _ : TopologicalSpace.MetrizableSpace (RightCosetSpace K) :=
    hV_base.metrizableSpace_rightCosetSpace_of_mul_subset hK_closed hVmul
  have _ : T2Space (DoubleCosetSpace K H) :=
    t2Space_doubleCosetSpace_of_stronglyNeutral_left hK_str hH
  let f := quotientToDoubleCoset K H
  have hf_cont : Continuous f := continuous_quotientToDoubleCoset K H
  have hf_closed : IsClosedMap f := hK_str.isClosedMap_quotientToDoubleCoset H
  refine ⟨DoubleCosetSpace K H, inferInstance,
    metrizableSpace_doubleCosetSpace_of_stronglyNeutral hH hK_str,
    f, quotientToDoubleCoset_surjective K H,
    isOpenMap_quotientToDoubleCoset K H, hf_cont, hf_closed, fun F hF u hu ↦ ?_⟩
  obtain ⟨z₀, hz₀F, φ, hφ, hflim⟩ := hF (x := f ∘ u) fun n ↦ hu n
  obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z₀
  have hK_sbase : HasStronglyCountableNhdsBase (K : Set G) :=
    ⟨V, hV_base, fun s hs ↦ hU_seq s fun n ↦ hVU n (hs n)⟩
  have hKy_sbase : HasStronglyCountableNhdsBase ((K : Set G) * {y}) := by
    have hmul : (K : Set G) * {y} = Homeomorph.mulRight y '' (K : Set G) := by
      ext g; simp
    rw [hmul]
    exact hK_sbase.image_of_continuous_isOpenMap
      (Homeomorph.mulRight y).continuous (Homeomorph.mulRight y).isOpenMap
  have hfib_sbase : HasStronglyCountableNhdsBase (f ⁻¹' {doubleCosetMk K H y}) := by
    rw [preimage_quotientToDoubleCoset_singleton]
    exact hKy_sbase.image_of_continuous_isOpenMap
      QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe
  obtain ⟨W, hW_base, hW_seq⟩ := hfib_sbase
  have hev : ∀ i : ℕ, ∀ᶠ k in Filter.atTop, u (φ k) ∈ W i := fun i ↦ by
    let O : Set (DoubleCosetSpace K H) := (f '' (W i)ᶜ)ᶜ
    have hO_open : IsOpen O := (hf_closed _ (hW_base.1 i).1.isClosed_compl).isOpen_compl
    have hz₀O : doubleCosetMk K H y ∈ O := by
      rintro ⟨q, hqW, hfq⟩
      exact hqW ((hW_base.1 i).2 hfq)
    refine (hflim.eventually (hO_open.mem_nhds hz₀O)).mono fun k hk ↦ ?_
    by_contra hnot
    exact hk ⟨u (φ k), hnot, rfl⟩
  choose N hN using fun i ↦ Filter.eventually_atTop.mp (hev i)
  let α : ℕ → ℕ := Nat.rec (N 0) fun i prev ↦ max (prev + 1) (N (i + 1))
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun i ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hα_mem : ∀ i : ℕ, u (φ (α i)) ∈ W i := fun i ↦ by
    cases i with
    | zero => exact hN 0 (N 0) le_rfl
    | succ i => exact hN (i + 1) _ (le_max_right _ _)
  obtain ⟨x₀, ψ, hψ_mono, hx₀_lim⟩ := hW_seq (fun i ↦ u (φ (α i))) hα_mem
  have hθ_mono : StrictMono (φ ∘ α ∘ ψ) := hφ.comp (hα_mono.comp hψ_mono)
  have hflim₁ : Filter.Tendsto (fun j ↦ f (u (φ (α (ψ j))))) Filter.atTop (nhds (f x₀)) :=
    (hf_cont.tendsto x₀).comp hx₀_lim
  have hflim₂ : Filter.Tendsto (fun j ↦ f (u (φ (α (ψ j))))) Filter.atTop
      (nhds (doubleCosetMk K H y)) :=
    hflim.comp (hα_mono.comp hψ_mono).tendsto_atTop
  have hfx₀ : f x₀ = doubleCosetMk K H y := tendsto_nhds_unique hflim₁ hflim₂
  exact ⟨x₀, show f x₀ ∈ F from hfx₀ ▸ hz₀F, φ ∘ α ∘ ψ, hθ_mono, hx₀_lim⟩

/-- **Corollary 4.11 / Theorem 1.3**: A topological group `G` is a strong $q$-space if and only
if `G` is an open and strongly sequentially perfect preimage of a metrizable space. -/
theorem isStrongQSpace_iff_isOpenStronglySeqPerfectPreimageOfMetrizable :
    IsStrongQSpace G ↔ IsOpenStronglySeqPerfectPreimageOfMetrizable G := by
  refine ⟨fun hG ↦ ?_, IsOpenStronglySeqPerfectPreimageOfMetrizable.isStrongQSpace⟩
  let H₀ := (⊥ : Subgroup G).topologicalClosure
  obtain ⟨M, tM, hM, f, hfsurj, hfopen, hfcont, hfclosed, hffib⟩ :=
    isOpenStronglySeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrongQPoint
      ⟨1, hG 1⟩ (⊥ : Subgroup G).isClosed_topologicalClosure
  refine ⟨M, tM, hM, f ∘ QuotientGroup.mk, hfsurj.comp QuotientGroup.mk_surjective,
    hfopen.comp QuotientGroup.isOpenMap_coe, hfcont.comp QuotientGroup.continuous_mk,
    hfclosed.comp isClosedMap_quotientMk_bot_topologicalClosure, fun F hF ↦ ?_⟩
  rw [Set.preimage_comp]
  exact isSeqCompact_preimage_quotientMk_bot_topologicalClosure (hffib F hF)

end Theorem49AndCorollary411

/-! ### 8. Non-vacuity instantiation on $\mathbb{R} / \mathbb{Z}$ -/

section NonVacuity

private lemma isClosed_zpowers_one_multiplicative_real :
    IsClosed ((Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) :
      Subgroup (Multiplicative ℝ)) : Set (Multiplicative ℝ)) := by
  let H := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  have hrange : (H : Set (Multiplicative ℝ)) =
      Multiplicative.toAdd ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    rw [Subgroup.coe_zpowers]
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, Multiplicative.toAdd.injective (by simpa using hn)⟩
  have hcont : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ) := by fun_prop
  rw [hrange]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage hcont

/-- Non-vacuity check: on `G = Multiplicative ℝ` with the nontrivial closed subgroup
`H = Subgroup.zpowers (Multiplicative.ofAdd 1)` (so `G ⧸ H ≃ₜ ℝ / ℤ`), all hypotheses and
conclusions of Theorems 1.1, 4.3, 4.5, and 4.9 hold simultaneously. -/
theorem circleQuotient_satisfies_qSpaceQuotientTheorems :
    let G := Multiplicative ℝ
    let H := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
    H ≠ ⊥ ∧
      IsClosed (H : Set G) ∧
      IsOpenPerfectPreimageOfMetrizable (G ⧸ H) ∧
      IsOpenQuasiPerfectPreimageOfMetrizable (G ⧸ H) ∧
      IsOpenSeqPerfectPreimageOfMetrizable (G ⧸ H) ∧
      IsOpenStronglySeqPerfectPreimageOfMetrizable (G ⧸ H) ∧
      IsMSpace (G ⧸ H) := by
  intro G H
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    have hmem : Multiplicative.ofAdd (1 : ℝ) ∈ (⊥ : Subgroup G) :=
      hbot ▸ Subgroup.mem_zpowers (Multiplicative.ofAdd (1 : ℝ))
    rw [Subgroup.mem_bot] at hmem
    exact one_ne_zero (congrArg Multiplicative.toAdd hmem)
  have hH_cl : IsClosed (H : Set G) := isClosed_zpowers_one_multiplicative_real
  have hG_feat : IsFeatheredGroup G := by
    obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens (1 : G)).exists_antitone_subbasis
    refine ⟨{(1 : G)}, ⟨1, rfl⟩, isCompact_singleton, U,
      fun n ↦ ⟨(hU_mem n).2, Set.singleton_subset_iff.mpr (hU_mem n).1⟩, fun O hO h1O ↦ ?_⟩
    obtain ⟨n, -, hn⟩ := hU_basis.toHasBasis.mem_iff.mp (hO.mem_nhds (h1O rfl))
    exact ⟨n, hn⟩
  have hG_strong : ∃ x : G, IsStrongQPoint x :=
    ⟨1, FirstCountableTopology.isStrongQSpace (1 : G)⟩
  have hG_strict : ∃ x : G, IsStrictQPoint x := by
    obtain ⟨U, hU_mem, hU_basis⟩ := (nhds_basis_opens (1 : G)).exists_antitone_subbasis
    refine ⟨1, U, ⟨fun n ↦ ⟨(hU_mem n).2, (hU_mem n).1⟩, fun s hs ↦ ?_⟩, ?_⟩
    · refine ⟨1, (hU_basis.toHasBasis.tendsto_right_iff.mpr fun n _ ↦
        Filter.eventually_atTop.mpr ⟨n, fun m hmn ↦ hU_basis.antitone hmn (hs m)⟩).mapClusterPt⟩
    · have heq : (⋂ n, U n) = {(1 : G)} := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_)
          (Set.subset_iInter fun n ↦ Set.singleton_subset_iff.mpr (hU_mem n).1)
        by_contra hx1
        have h1_mem : (1 : G) ∈ ({x} : Set G)ᶜ := fun h ↦ hx1 h.symm
        obtain ⟨n, -, hn⟩ := show ∃ n, True ∧ U n ⊆ ({x} : Set G)ᶜ from
          hU_basis.toHasBasis.mem_iff.mp
            ((isClosed_singleton (x := x)).isOpen_compl.mem_nhds h1_mem)
        exact hn (Set.mem_iInter.mp hx n) rfl
      rw [heq]; exact isCompact_singleton.isSeqCompact
  exact ⟨hH_ne, hH_cl,
    isOpenPerfectPreimageOfMetrizable_quotientGroup_of_isFeatheredGroup hG_feat hH_cl,
    isOpenQuasiPerfectPreimageOfMetrizable_quotientGroup_of_exists_isQPoint
      ⟨1, (FirstCountableTopology.isStrongQSpace (1 : G)).isQPoint⟩ hH_cl,
    isOpenSeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrictQPoint hG_strict hH_cl,
    isOpenStronglySeqPerfectPreimageOfMetrizable_quotientGroup_of_exists_isStrongQPoint
      hG_strong hH_cl,
    isMSpace_quotientGroup_of_exists_isQPoint
      ⟨1, (FirstCountableTopology.isStrongQSpace (1 : G)).isQPoint⟩ hH_cl⟩

end NonVacuity

end Papers.arxiv_2311_08814
