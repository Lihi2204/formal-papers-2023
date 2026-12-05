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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2311_08814.UniformityPrelims

import Mathlib.Topology.Connected.PathConnected

/-!
# Double Coset Uniformities and Neutrality

Formalization of Section 3 uniformities, separation, and one-sided coset
remarks of arXiv:2311.08814 (v1) under standard Lean axioms, without assuming `T2Space` on the
ambient topological group $G$.

## Main declarations

* `IsNeutralSubgroup`, `IsStronglyNeutralSubgroup`: neutral and strongly neutral subgroups,
  left/right equivalences, and strong neutrality of compact subgroups.
* `IsStronglyNeutralSubgroup.isClosed_mul_right`, `IsStronglyNeutralSubgroup.isClosed_mul_left`,
  `isOpenMap_rightCosetMk`, `IsStronglyNeutralSubgroup.isClosedMap_quotientGroupMk`,
  `IsStronglyNeutralSubgroup.isClosedMap_rightCosetMk`: closed products and open/closed coset maps.
* `isOpenMap_doubleCosetMk`, `regularSpace_doubleCosetSpace_of_stronglyNeutral_left`,
  `t3Space_doubleCosetSpace_of_stronglyNeutral_left`: openness and $T_1$/regular/$T_3$/$T_2$
  separation on $K \backslash G / H$ and $H \backslash G / K$.
* `rightDoubleCosetUniformity`, `leftDoubleCosetUniformity`, `quotientGroupRightUniformity`,
  `quotientGroupLeftUniformity`, `rightCosetRightUniformity`, `rightCosetLeftUniformity`:
  double coset and transported one-sided coset uniformities.
* `Aff1Real`, `aff1ScaleSubgroup`: connected metrizable Hausdorff affine group
  $\mathbb{R} \rtimes \mathbb{R}$ and its closed non-neutral scaling subgroup.

## Source correspondence

* `main.tex`, Section 3: neutral/strongly neutral
  subgroups; Proposition `\label{pro}`; Corollary `\label{cor}`; Proposition `\label{pro1}`;
  Theorems `\label{th1}`, `\label{th11}` and Remarks `\label{r}`, `\label{R}` (repaired with
  `IsNeutralSubgroup`).

## Formalization Notes

* In `main.tex` (arXiv:2311.08814v1), Remark `\label{r}`(2) and
  Remark `\label{R}`(1) omit neutrality of the closed subgroup ($K$ and $H$ respectively). On
  `Aff1Real` ($\mathbb{R} \rtimes \mathbb{R}$) with closed scaling subgroup `aff1ScaleSubgroup`,
  $KVK = G$ for every $V \in \mathscr{N}_s(e)$, so
  `rightDoubleCosetBase aff1ScaleSubgroup ⊥ = {Set.univ}` and
  `leftDoubleCosetBase ⊥ aff1ScaleSubgroup = {Set.univ}`. Adding `IsNeutralSubgroup` repairs both.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2311_08814

/-! ### Neutral and strongly neutral subgroups -/

section NeutralSubgroups

section General

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A subgroup $H \le G$ is *neutral* if for every open neighborhood $U$ of $1$ there exists an
open neighborhood $V$ of $1$ such that $H V \subseteq U H$. -/
def IsNeutralSubgroup (H : Subgroup G) : Prop :=
  ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (H : Set G) * V ⊆ U * (H : Set G)

lemma isNeutralSubgroup_def (H : Subgroup G) : IsNeutralSubgroup H ↔ ∀ U : Set G,
    IsOpen U → (1 : G) ∈ U → ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      (H : Set G) * V ⊆ U * (H : Set G) := Iff.rfl

@[simp, grind =] lemma isNeutralSubgroup_iff (H : Subgroup G) : IsNeutralSubgroup H ↔
    ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      (H : Set G) * V ⊆ U * (H : Set G) := Iff.rfl

/-- A subgroup $H \le G$ is *strongly neutral* if for every open set $O$ containing $H$ there exists
an open neighborhood $V$ of $1$ such that $H V \subseteq O$. -/
def IsStronglyNeutralSubgroup (H : Subgroup G) : Prop :=
  ∀ O : Set G, IsOpen O → (H : Set G) ⊆ O →
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (H : Set G) * V ⊆ O

lemma isStronglyNeutralSubgroup_def (H : Subgroup G) : IsStronglyNeutralSubgroup H ↔
    ∀ O : Set G, IsOpen O → (H : Set G) ⊆ O →
      ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (H : Set G) * V ⊆ O := Iff.rfl

@[simp, grind =] lemma isStronglyNeutralSubgroup_iff (H : Subgroup G) :
    IsStronglyNeutralSubgroup H ↔ ∀ O : Set G, IsOpen O → (H : Set G) ⊆ O →
      ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ (H : Set G) * V ⊆ O := Iff.rfl

/-- The trivial subgroup $\{1\}$ is strongly neutral. -/
theorem isStronglyNeutralSubgroup_bot : IsStronglyNeutralSubgroup (⊥ : Subgroup G) :=
  fun O hO hbot ↦ ⟨O, hO, hbot (by simp), by
    rintro _ ⟨k, hk, v, hv, rfl⟩
    rw [Subgroup.coe_bot, Set.mem_singleton_iff] at hk; simpa [hk] using hv⟩

/-- The trivial subgroup $\{1\}$ is neutral. -/
theorem isNeutralSubgroup_bot : IsNeutralSubgroup (⊥ : Subgroup G) :=
  fun U hU h1 ↦ ⟨U, hU, h1, by
    rintro _ ⟨k, hk, v, hv, rfl⟩
    rw [Subgroup.coe_bot, Set.mem_singleton_iff] at hk; exact ⟨v, hv, 1, by simp, by simp [hk]⟩⟩

end General

section TopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a topological group, neutrality of $H$ is equivalent to the left-handed condition: for
every open neighborhood $U$ of $1$ there exists an open neighborhood $V$ of $1$ with
$V H \subseteq H U$. -/
theorem isNeutralSubgroup_iff_left (H : Subgroup G) :
    IsNeutralSubgroup H ↔
      ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
        ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V * (H : Set G) ⊆ (H : Set G) * U := by
  refine ⟨fun hH U hU h1 ↦ ?_, fun hH U hU h1 ↦ ?_⟩
  · obtain ⟨V, hVo, hV1, hHV⟩ := hH U⁻¹ hU.inv (by simpa using h1)
    refine ⟨V⁻¹, hVo.inv, by simpa using hV1, fun _ ⟨v, hv, h, hh, heq⟩ ↦ ?_⟩
    obtain ⟨u, hu, h', hh', hu'⟩ := hHV ⟨h⁻¹, H.inv_mem hh, v⁻¹, by simpa using hv, rfl⟩
    exact ⟨h'⁻¹, H.inv_mem hh', u⁻¹, by simpa using hu,
      heq ▸ by simpa [mul_assoc] using congr_arg Inv.inv hu'⟩
  · obtain ⟨V, hVo, hV1, hVH⟩ := hH U⁻¹ hU.inv (by simpa using h1)
    refine ⟨V⁻¹, hVo.inv, by simpa using hV1, fun _ ⟨h, hh, v, hv, heq⟩ ↦ ?_⟩
    obtain ⟨h', hh', u, hu, hu'⟩ := hVH ⟨v⁻¹, by simpa using hv, h⁻¹, H.inv_mem hh, rfl⟩
    exact ⟨u⁻¹, by simpa using hu, h'⁻¹, H.inv_mem hh',
      heq ▸ by simpa [mul_assoc] using congr_arg Inv.inv hu'⟩

/-- In a topological group, strong neutrality of $H$ is equivalent to the left-handed condition:
for every open set $O$ containing $H$ there exists an open neighborhood $V$ of $1$ with
$V H \subseteq O$. -/
theorem isStronglyNeutralSubgroup_iff_left (H : Subgroup G) :
    IsStronglyNeutralSubgroup H ↔
      ∀ O : Set G, IsOpen O → (H : Set G) ⊆ O →
        ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ V * (H : Set G) ⊆ O := by
  refine ⟨fun hH O hO hHO ↦ ?_, fun hH O hO hHO ↦ ?_⟩
  · obtain ⟨V, hVo, hV1, hHV⟩ := hH O⁻¹ hO.inv fun h hh ↦ Set.mem_inv.mpr (hHO (H.inv_mem hh))
    refine ⟨V⁻¹, hVo.inv, by simpa using hV1, fun _ ⟨v, hv, h, hh, heq⟩ ↦ ?_⟩
    have hmem : (v * h)⁻¹ ∈ O⁻¹ := by
      simpa [mul_inv_rev] using hHV ⟨h⁻¹, H.inv_mem hh, v⁻¹, by simpa using hv, rfl⟩
    exact heq ▸ by simpa using Set.mem_inv.mp hmem
  · obtain ⟨V, hVo, hV1, hVH⟩ := hH O⁻¹ hO.inv fun h hh ↦ Set.mem_inv.mpr (hHO (H.inv_mem hh))
    refine ⟨V⁻¹, hVo.inv, by simpa using hV1, fun _ ⟨h, hh, v, hv, heq⟩ ↦ ?_⟩
    have hmem : (h * v)⁻¹ ∈ O⁻¹ := by
      simpa [mul_inv_rev] using hVH ⟨v⁻¹, by simpa using hv, h⁻¹, H.inv_mem hh, rfl⟩
    exact heq ▸ by simpa using Set.mem_inv.mp hmem

/-- Every strongly neutral subgroup of a topological group is neutral. -/
theorem IsStronglyNeutralSubgroup.isNeutralSubgroup {H : Subgroup G}
    (hH : IsStronglyNeutralSubgroup H) : IsNeutralSubgroup H := fun _ hU h1 ↦
  hH _ hU.mul_right fun h hh ↦ ⟨1, h1, h, hh, one_mul h⟩

/-- Every compact subgroup of a topological group is strongly neutral. -/
theorem IsCompact.isStronglyNeutralSubgroup {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsStronglyNeutralSubgroup H := by
  intro O hO hHO
  have hsub : (H : Set G) ×ˢ ({(1 : G)} : Set G) ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' O := by
    rintro ⟨h, x⟩ ⟨hh, hx⟩; obtain rfl : x = 1 := hx; simpa using hHO hh
  obtain ⟨U, V, -, hVo, hHU, h1V, hUV⟩ :=
    generalized_tube_lemma hH isCompact_singleton (hO.preimage continuous_mul) hsub
  exact ⟨V, hVo, h1V rfl, fun _ ⟨h, hh, v, hv, heq⟩ ↦
    heq ▸ (hUV (Set.mk_mem_prod (hHU hh) hv) : h * v ∈ O)⟩

private lemma exists_symm_mul_subset_of_neutral {H : Subgroup G} (hH : IsNeutralSubgroup H)
    {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) :
    ∃ V ∈ openSymmNhdsOne G, V ⊆ U ∧ (H : Set G) * V ⊆ U * (H : Set G) := by
  obtain ⟨V₀, hV₀o, hV₀1, hHV₀⟩ := hH U hUo hU1
  obtain ⟨V, hV, hVU⟩ := exists_openSymmNhdsOne_subset (hUo.inter hV₀o) ⟨hU1, hV₀1⟩
  exact ⟨V, hV, hVU.trans Set.inter_subset_left,
    (Set.mul_subset_mul_left (hVU.trans Set.inter_subset_right)).trans hHV₀⟩

private lemma exists_symm_left_mul_subset_of_neutral {H : Subgroup G} (hH : IsNeutralSubgroup H)
    {U : Set G} (hUo : IsOpen U) (hU1 : (1 : G) ∈ U) :
    ∃ V ∈ openSymmNhdsOne G, V ⊆ U ∧ V * (H : Set G) ⊆ (H : Set G) * U := by
  obtain ⟨V₀, hV₀o, hV₀1, hV₀H⟩ := (isNeutralSubgroup_iff_left H).mp hH U hUo hU1
  obtain ⟨V, hV, hVU⟩ := exists_openSymmNhdsOne_subset (hUo.inter hV₀o) ⟨hU1, hV₀1⟩
  exact ⟨V, hV, hVU.trans Set.inter_subset_left,
    (Set.mul_subset_mul_right (hVU.trans Set.inter_subset_right)).trans hV₀H⟩

end TopologicalGroup

end NeutralSubgroups

/-! ### Closedness of products and coset projections -/

section ClosedProductsAndOpenMaps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If $K$ is a strongly neutral subgroup of a topological group $G$ and $F \subseteq G$ is
closed, then $K F$ is closed in $G$. -/
theorem IsStronglyNeutralSubgroup.isClosed_mul_right {K : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) {F : Set G} (hF : IsClosed F) :
    IsClosed ((K : Set G) * F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  let O : Set G := ((· * x) ⁻¹' F)ᶜ
  have hKo : (K : Set G) ⊆ O := fun k hk hkx ↦ hx ⟨k⁻¹, K.inv_mem hk, k * x, hkx, by simp⟩
  obtain ⟨V, hVo, hV1, hKV⟩ := hK O (hF.preimage (continuous_mul_const x)).isOpen_compl hKo
  refine ⟨V * {x}, ?_, hVo.mul_right, ⟨1, hV1, x, rfl, one_mul x⟩⟩
  rintro _ ⟨v, hv, u, hu, rfl⟩ ⟨k, hk, f, hf, hy⟩
  rw [Set.mem_singleton_iff.mp hu] at hy
  have hfx : (k⁻¹ * v) * x = f := by simpa [mul_assoc] using congrArg (k⁻¹ * ·) hy.symm
  exact hKV ⟨k⁻¹, K.inv_mem hk, v, hv, rfl⟩ (by simpa [O, hfx] using hf)

/-- If $K$ is a strongly neutral subgroup of a topological group $G$ and $F \subseteq G$ is
closed, then $F K$ is closed in $G$. -/
theorem IsStronglyNeutralSubgroup.isClosed_mul_left {K : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) {F : Set G} (hF : IsClosed F) :
    IsClosed (F * (K : Set G)) := by
  have heq : F * (K : Set G) = ((K : Set G) * F⁻¹)⁻¹ := by
    ext x; simp only [Set.mem_mul, Set.mem_inv]
    exact ⟨fun ⟨f, hf, k, hk, hfx⟩ ↦ ⟨k⁻¹, K.inv_mem hk, f⁻¹, by simpa using hf,
        by simpa using congrArg Inv.inv hfx⟩,
      fun ⟨k, hk, f, hf, hkf⟩ ↦ ⟨f⁻¹, by simpa using hf, k⁻¹, K.inv_mem hk,
        by simpa using congrArg Inv.inv hkf⟩⟩
  exact heq ▸ (hK.isClosed_mul_right hF.inv).inv

/-- For every subgroup $K \le G$, the canonical projection $G \to K \backslash G$ is an open
map. -/
theorem isOpenMap_rightCosetMk (K : Subgroup G) : IsOpenMap (rightCosetMk K) := fun U hU ↦ by
  rw [← (isQuotientMap_rightCosetMk K).isOpen_preimage, preimage_rightCosetMk_image]
  exact hU.mul_left

/-- If $K$ is strongly neutral, then $G \to G / K$ is an open map. -/
theorem IsStronglyNeutralSubgroup.isOpenMap_quotientGroupMk {K : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) : IsOpenMap (QuotientGroup.mk : G → G ⧸ K) := by
  have _ := hK; exact QuotientGroup.isOpenMap_coe

/-- If $K$ is strongly neutral, then $G \to G / K$ is a closed map. -/
theorem IsStronglyNeutralSubgroup.isClosedMap_quotientGroupMk {K : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) : IsClosedMap (QuotientGroup.mk : G → G ⧸ K) :=
  fun F hF ↦ by
    rw [← (QuotientGroup.isQuotientMap_mk K).isClosed_preimage,
      QuotientGroup.preimage_image_mk_eq_mul]
    exact hK.isClosed_mul_left hF

/-- If $K$ is strongly neutral, then $G \to K \backslash G$ is an open map. -/
theorem IsStronglyNeutralSubgroup.isOpenMap_rightCosetMk {K : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) : IsOpenMap (rightCosetMk K) := by
  have _ := hK; exact Papers.arxiv_2311_08814.isOpenMap_rightCosetMk K

/-- If $K$ is strongly neutral, then $G \to K \backslash G$ is a closed map. -/
theorem IsStronglyNeutralSubgroup.isClosedMap_rightCosetMk {K : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) : IsClosedMap (rightCosetMk K) := fun F hF ↦ by
  rw [← (isQuotientMap_rightCosetMk K).isClosed_preimage, preimage_rightCosetMk_image]
  exact hK.isClosed_mul_right hF

end ClosedProductsAndOpenMaps

/-! ### Openness and separation properties of double coset spaces -/

section DoubleCosetSeparation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma isClosed_singleton_mul_subgroup {H : Subgroup G} (hH : IsClosed (H : Set G))
    (x : G) : IsClosed ({x} * (H : Set G)) := by
  have heq : {x} * (H : Set G) = (x⁻¹ * ·) ⁻¹' (H : Set G) := by
    ext y; simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun ⟨_, ha, h, hh, hy⟩ ↦ by simpa [ha, ← hy] using hh,
      fun hy ↦ ⟨x, rfl, x⁻¹ * y, hy, by simp⟩⟩
  exact heq ▸ hH.preimage (continuous_const_mul x⁻¹)

/-- For arbitrary subgroups $K, H \le G$, the canonical double coset projection
$G \to K \backslash G / H$ is an open map. -/
theorem isOpenMap_doubleCosetMk (K H : Subgroup G) : IsOpenMap (doubleCosetMk K H) :=
  fun U hU ↦ by
    rw [← (isQuotientMap_doubleCosetMk K H).isOpen_preimage, preimage_doubleCosetMk_image]
    exact hU.mul_left.mul_right

/-- If $K$ is strongly neutral and $H$ is closed, then $K \backslash G / H$ is a $T_1$ space. -/
theorem t1Space_doubleCosetSpace_of_stronglyNeutral_left {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    T1Space (DoubleCosetSpace K H) := ⟨fun z ↦ by
  obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z
  rw [← (isQuotientMap_doubleCosetMk K H).isClosed_preimage, preimage_doubleCosetMk_singleton,
    mul_assoc]
  exact hK.isClosed_mul_right (isClosed_singleton_mul_subgroup hH x)⟩

/-- If $K$ is strongly neutral and $H$ is closed, then $K \backslash G / H$ is regular. -/
theorem regularSpace_doubleCosetSpace_of_stronglyNeutral_left {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    RegularSpace (DoubleCosetSpace K H) := by
  have _ := hH; refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun z S hS ↦ ?_
  obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z
  let O : Set G := (· * x) ⁻¹' (doubleCosetMk K H ⁻¹' interior S)
  have hOo : IsOpen O :=
    (isOpen_interior.preimage (continuous_doubleCosetMk K H)).preimage (continuous_mul_const x)
  obtain ⟨V, hV, hVV, -⟩ :=
    exists_openSymmNhdsOne_mul_self_subset hOo (by simpa [O] using mem_interior_iff_mem_nhds.mpr hS)
  obtain ⟨W₀, hW₀o, hW₀1, hW₀K⟩ := (isStronglyNeutralSubgroup_iff_left K).mp hK _ hV.1.mul_left
    fun k hk ↦ ⟨k, hk, 1, hV.2.1, mul_one k⟩
  obtain ⟨W, hW, hWsub⟩ := exists_openSymmNhdsOne_subset (hV.1.inter hW₀o) ⟨hV.2.1, hW₀1⟩
  let N : Set (DoubleCosetSpace K H) := doubleCosetMk K H '' (W * {x})
  have hxN : doubleCosetMk K H x ∈ N := ⟨1 * x, ⟨1, hW.2.1, x, rfl, rfl⟩, by simp⟩
  refine ⟨closure N, mem_of_superset ((isOpenMap_doubleCosetMk K H _ hW.1.mul_right).mem_nhds hxN)
    subset_closure, isClosed_closure, fun z' hz' ↦ ?_⟩
  obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z'
  have hyN : doubleCosetMk K H y ∈ doubleCosetMk K H '' (W * {y}) :=
    ⟨1 * y, ⟨1, hW.2.1, y, rfl, rfl⟩, by simp⟩
  obtain ⟨_, ⟨⟨_, ⟨w₁, hw₁, u₁, hu₁, rfl⟩, hyeq⟩, ⟨_, ⟨w₂, hw₂, u₂, hu₂, rfl⟩, hxeq⟩⟩⟩ :=
    mem_closure_iff.mp hz' _ (isOpenMap_doubleCosetMk K H _ hW.1.mul_right) hyN
  rw [Set.mem_singleton_iff.mp hu₁] at hyeq; rw [Set.mem_singleton_iff.mp hu₂] at hxeq
  obtain ⟨_, ⟨k₁, hk₁, _, hu₃, rfl⟩, h, hh, hwy⟩ := doubleCosetMk_eq_iff.mp (hxeq.trans hyeq.symm)
  rw [Set.mem_singleton_iff.mp hu₃] at hwy
  obtain ⟨k₂, hk₂, v₁, hv₁, hwk⟩ := hW₀K ⟨w₁⁻¹, (hWsub (inv_mem_of_mem_openSymmNhdsOne hW hw₁)).2,
    k₁, hk₁, rfl⟩
  have hwk' : k₂ * v₁ = w₁⁻¹ * k₁ := hwk; have hwy' : k₁ * (w₂ * x) * h = w₁ * y := hwy
  have hy_eq : k₂ * (v₁ * w₂ * x) * h = y := by
    calc k₂ * (v₁ * w₂ * x) * h = (k₂ * v₁) * w₂ * x * h := by simp [mul_assoc]
      _ = w₁⁻¹ * (k₁ * (w₂ * x) * h) := by rw [hwk']; simp [mul_assoc]
      _ = y := by rw [hwy']; simp
  have hmk : doubleCosetMk K H y = doubleCosetMk K H (v₁ * w₂ * x) :=
    (doubleCosetMk_eq_iff.mpr ⟨k₂ * (v₁ * w₂ * x), ⟨k₂, hk₂, v₁ * w₂ * x, rfl, rfl⟩,
      h, hh, hy_eq⟩).symm
  exact hmk ▸ interior_subset (hVV ⟨v₁, hv₁, w₂, (hWsub hw₂).1, rfl⟩)

/-- If $K$ is strongly neutral and $H$ is closed, then $K \backslash G / H$ is a $T_3$ space. -/
theorem t3Space_doubleCosetSpace_of_stronglyNeutral_left {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    T3Space (DoubleCosetSpace K H) :=
  let _ := t1Space_doubleCosetSpace_of_stronglyNeutral_left hK hH
  let _ := regularSpace_doubleCosetSpace_of_stronglyNeutral_left hK hH; inferInstance

/-- If $K$ is strongly neutral and $H$ is closed, then $K \backslash G / H$ is Hausdorff. -/
theorem t2Space_doubleCosetSpace_of_stronglyNeutral_left {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    T2Space (DoubleCosetSpace K H) :=
  let _ := t3Space_doubleCosetSpace_of_stronglyNeutral_left hK hH; inferInstance

/-- If $K$ is strongly neutral and $H$ is closed, then $H \backslash G / K$ is a $T_1$ space. -/
theorem t1Space_doubleCosetSpace_of_stronglyNeutral_right {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    T1Space (DoubleCosetSpace H K) :=
  let _ := t1Space_doubleCosetSpace_of_stronglyNeutral_left hK hH
  (doubleCosetInvHomeomorph K H).t1Space

/-- If $K$ is strongly neutral and $H$ is closed, then $H \backslash G / K$ is regular. -/
theorem regularSpace_doubleCosetSpace_of_stronglyNeutral_right {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    RegularSpace (DoubleCosetSpace H K) :=
  let _ := regularSpace_doubleCosetSpace_of_stronglyNeutral_left hK hH
  (doubleCosetInvHomeomorph H K).isEmbedding.isInducing.regularSpace

/-- If $K$ is strongly neutral and $H$ is closed, then $H \backslash G / K$ is a $T_3$ space. -/
theorem t3Space_doubleCosetSpace_of_stronglyNeutral_right {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    T3Space (DoubleCosetSpace H K) :=
  let _ := t3Space_doubleCosetSpace_of_stronglyNeutral_left hK hH
  (doubleCosetInvHomeomorph K H).t3Space

/-- If $K$ is strongly neutral and $H$ is closed, then $H \backslash G / K$ is Hausdorff. -/
theorem t2Space_doubleCosetSpace_of_stronglyNeutral_right {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    T2Space (DoubleCosetSpace H K) :=
  let _ := t3Space_doubleCosetSpace_of_stronglyNeutral_right hK hH; inferInstance

end DoubleCosetSeparation

/-! ### Right and left diagonal uniformities on double coset spaces -/

section DoubleCosetUniformities

section Defs

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The right uniformity $\mathcal{U}_Z^r$ generated by $\mathscr{B}_Z^r$ on
$Z = K \backslash G / H$. -/
def rightDoubleCosetUniformity (K H : Subgroup G) :
    Set (Set (DoubleCosetSpace K H × DoubleCosetSpace K H)) :=
  diagUniformityOfBase (DoubleCosetSpace K H) (rightDoubleCosetBase K H)

lemma rightDoubleCosetUniformity_def (K H : Subgroup G) : rightDoubleCosetUniformity K H =
    diagUniformityOfBase (DoubleCosetSpace K H) (rightDoubleCosetBase K H) := rfl

@[simp, grind =] lemma mem_rightDoubleCosetUniformity {K H : Subgroup G}
    {W : Set (DoubleCosetSpace K H × DoubleCosetSpace K H)} :
    W ∈ rightDoubleCosetUniformity K H ↔
      W ∈ diagEntourages (DoubleCosetSpace K H) ∧ ∃ E ∈ rightDoubleCosetBase K H, E ⊆ W := Iff.rfl

/-- The left uniformity $\mathcal{U}_Z^l$ generated by $\mathscr{B}_Z^l$ on
$Z = K \backslash G / H$. -/
def leftDoubleCosetUniformity (K H : Subgroup G) :
    Set (Set (DoubleCosetSpace K H × DoubleCosetSpace K H)) :=
  diagUniformityOfBase (DoubleCosetSpace K H) (leftDoubleCosetBase K H)

lemma leftDoubleCosetUniformity_def (K H : Subgroup G) : leftDoubleCosetUniformity K H =
    diagUniformityOfBase (DoubleCosetSpace K H) (leftDoubleCosetBase K H) := rfl

@[simp, grind =] lemma mem_leftDoubleCosetUniformity {K H : Subgroup G}
    {W : Set (DoubleCosetSpace K H × DoubleCosetSpace K H)} :
    W ∈ leftDoubleCosetUniformity K H ↔
      W ∈ diagEntourages (DoubleCosetSpace K H) ∧ ∃ E ∈ leftDoubleCosetBase K H, E ⊆ W := Iff.rfl

end Defs

section HomeomorphTransfer

private def prodMapEquiv {X Y : Type*} (e : X ≃ Y) (p : X × X) : Y × Y := (e p.1, e p.2)

private lemma prodMapEquiv_bijective {X Y : Type*} (e : X ≃ Y) :
    Function.Bijective (prodMapEquiv e) := e.bijective.prodMap e.bijective

private lemma prodMapEquiv_image_diagonal {X Y : Type*} (e : X ≃ Y) :
    prodMapEquiv e '' Set.diagonal X = Set.diagonal Y := by
  ext ⟨y₁, y₂⟩; simp only [Set.mem_image, Set.mem_diagonal_iff, prodMapEquiv, Prod.mk.injEq]
  exact ⟨fun ⟨⟨x₁, x₂⟩, h, hx₁, hx₂⟩ ↦ hx₁.symm.trans ((congrArg e h).trans hx₂),
    fun h ↦ ⟨(e.symm y₁, e.symm y₁), rfl, e.apply_symm_apply y₁, h ▸ e.apply_symm_apply y₁⟩⟩

private lemma prodMapEquiv_image_relInv {X Y : Type*} (e : X ≃ Y) (A : Set (X × X)) :
    prodMapEquiv e '' relInv A = relInv (prodMapEquiv e '' A) := by
  ext ⟨y₁, y₂⟩; simp only [Set.mem_image, mem_relInv, prodMapEquiv, Prod.mk.injEq]
  exact ⟨fun ⟨⟨x₁, x₂⟩, hA, hy₁, hy₂⟩ ↦ ⟨(x₂, x₁), hA, hy₂, hy₁⟩,
    fun ⟨⟨x₁, x₂⟩, hA, hy₂, hy₁⟩ ↦ ⟨(x₂, x₁), hA, hy₁, hy₂⟩⟩

private lemma prodMapEquiv_mem_diagEntourages_iff {X Y : Type*} (e : X ≃ Y) (A : Set (X × X)) :
    prodMapEquiv e '' A ∈ diagEntourages Y ↔ A ∈ diagEntourages X := by
  have hinj := (prodMapEquiv_bijective e).injective
  simp only [mem_diagEntourages]
  refine ⟨fun ⟨hdiag, hsymm⟩ ↦ ⟨?_, ?_⟩, fun ⟨hdiag, hsymm⟩ ↦ ⟨?_, ?_⟩⟩
  · exact (Set.image_subset_image_iff hinj).mp (prodMapEquiv_image_diagonal e ▸ hdiag)
  · exact Set.image_injective.mpr hinj (hsymm.trans (prodMapEquiv_image_relInv e A).symm)
  · exact prodMapEquiv_image_diagonal e ▸ Set.image_mono hdiag
  · rw [← prodMapEquiv_image_relInv]; exact congr_arg (prodMapEquiv e '' ·) hsymm

private lemma prodMapEquiv_image_twoRel {X Y : Type*} (e : X ≃ Y) (A : Set (X × X)) :
    prodMapEquiv e '' twoRel A = twoRel (prodMapEquiv e '' A) := by
  ext ⟨y₁, y₂⟩; simp only [Set.mem_image, mem_twoRel]
  refine ⟨fun ⟨⟨x₁, x₂⟩, ⟨z, h₁, h₂⟩, hp⟩ ↦ ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact ⟨e z, ⟨(x₁, z), h₁, rfl⟩, ⟨(z, x₂), h₂, rfl⟩⟩
  · rintro ⟨_, ⟨⟨x₁, a⟩, h₁, hp₁⟩, ⟨⟨b, x₂⟩, h₂, hp₂⟩⟩
    obtain ⟨rfl, ha⟩ := Prod.mk.inj hp₁; obtain ⟨hb, rfl⟩ := Prod.mk.inj hp₂
    obtain rfl : a = b := e.injective (ha.trans hb.symm)
    exact ⟨(x₁, x₂), ⟨a, h₁, h₂⟩, rfl⟩

private lemma entourageBall_prodMapEquiv_image {X Y : Type*} (e : X ≃ Y) (A : Set (X × X))
    (x : X) : entourageBall (prodMapEquiv e '' A) (e x) = e '' entourageBall A x := by
  ext y; simp only [mem_entourageBall, Set.mem_image]
  refine ⟨fun ⟨⟨x₁, x₂⟩, hxA, hp⟩ ↦ ?_, fun ⟨x₂, hxA, hy⟩ ↦
    ⟨(x, x₂), hxA, by simp [prodMapEquiv, hy]⟩⟩
  obtain ⟨hx₁, hy⟩ := Prod.mk.inj hp
  obtain rfl : x₁ = x := e.injective hx₁; exact ⟨x₂, hxA, hy⟩

private lemma isDiagBaseCandidate_map_equiv {X Y : Type*} (e : X ≃ Y) {ℬ : Set (Set (X × X))}
    {ℬ' : Set (Set (Y × Y))} (hℬ' : ℬ' = (fun E ↦ prodMapEquiv e '' E) '' ℬ)
    (hℬ : IsDiagBaseCandidate ℬ) : IsDiagBaseCandidate ℬ' := by
  subst hℬ'; obtain ⟨⟨V₀, hV₀⟩, hsub, hinter, htwo⟩ := hℬ
  refine ⟨⟨_, V₀, hV₀, rfl⟩, fun _ ⟨E, hE, heq⟩ ↦
      heq ▸ (prodMapEquiv_mem_diagEntourages_iff e E).mpr (hsub hE),
    fun _ ⟨E₁, hE₁, h₁⟩ _ ⟨E₂, hE₂, h₂⟩ ↦ let ⟨E, hE, hEE⟩ := hinter E₁ hE₁ E₂ hE₂
      ⟨_, ⟨E, hE, rfl⟩, h₁ ▸ h₂ ▸ (Set.image_mono hEE).trans (Set.image_inter_subset _ _ _)⟩,
    fun _ ⟨E, hE, heq⟩ ↦ let ⟨W, hW, hWE⟩ := htwo E hE
      ⟨_, ⟨W, hW, rfl⟩, heq ▸ prodMapEquiv_image_twoRel e W ▸ Set.image_mono hWE⟩⟩

private lemma diagUniformityOfBase_map_equiv {X Y : Type*} (e : X ≃ Y) {ℬ : Set (Set (X × X))}
    {ℬ' : Set (Set (Y × Y))} (hℬ' : ℬ' = (fun E ↦ prodMapEquiv e '' E) '' ℬ) :
    diagUniformityOfBase Y ℬ' = (fun E ↦ prodMapEquiv e '' E) '' diagUniformityOfBase X ℬ := by
  subst hℬ'; ext W'; simp only [mem_diagUniformityOfBase, Set.mem_image]
  constructor
  · rintro ⟨hW', _, ⟨E, hE, rfl⟩, hEW'⟩
    let W := prodMapEquiv e ⁻¹' W'
    have hWW' : prodMapEquiv e '' W = W' :=
      Set.image_preimage_eq W' (prodMapEquiv_bijective e).surjective
    have hW : W ∈ diagEntourages X := (prodMapEquiv_mem_diagEntourages_iff e W).mp (hWW' ▸ hW')
    exact ⟨W, ⟨hW, E, hE, Set.image_subset_iff.mp hEW'⟩, hWW'⟩
  · rintro ⟨W, ⟨hWdiag, E, hE, hEW⟩, rfl⟩
    exact ⟨(prodMapEquiv_mem_diagEntourages_iff e W).mpr hWdiag,
      _, ⟨E, hE, rfl⟩, Set.image_mono hEW⟩

private lemma inducedTopOfDiagUniformity_map_homeomorph {X Y : Type*} [tX : TopologicalSpace X]
    [tY : TopologicalSpace Y] (e : X ≃ₜ Y) {𝒰 : Set (Set (X × X))} {𝒰' : Set (Set (Y × Y))}
    (h𝒰 : IsDiagUniformity 𝒰) (h𝒰' : IsDiagUniformity 𝒰')
    (heq : 𝒰' = (fun E ↦ prodMapEquiv e.toEquiv '' E) '' 𝒰)
    (htop : inducedTopOfDiagUniformity 𝒰 h𝒰 = tX) :
    inducedTopOfDiagUniformity 𝒰' h𝒰' = tY := by
  ext U'
  have hpre : @IsOpen X (inducedTopOfDiagUniformity 𝒰 h𝒰) (e ⁻¹' U') ↔ IsOpen U' := by
    rw [htop, e.isOpen_preimage]
  rw [isOpen_inducedTopOfDiagUniformity_iff, ← hpre, isOpen_inducedTopOfDiagUniformity_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨W', hW', hsub⟩ := h (e x) hx; rw [heq] at hW'; obtain ⟨W, hW, rfl⟩ := hW'
    exact ⟨W, hW, Set.image_subset_iff.mp (entourageBall_prodMapEquiv_image e.toEquiv W x ▸ hsub)⟩
  · obtain ⟨x, rfl⟩ := e.surjective y; obtain ⟨W, hW, hsub⟩ := h x hy
    exact ⟨_, heq ▸ ⟨W, hW, rfl⟩,
      entourageBall_prodMapEquiv_image e.toEquiv W x ▸ Set.image_subset_iff.mpr hsub⟩

private lemma sInter_map_equiv {X Y : Type*} (e : X ≃ Y) {ℬ : Set (Set (X × X))}
    {ℬ' : Set (Set (Y × Y))} (hℬ' : ℬ' = (fun E ↦ prodMapEquiv e '' E) '' ℬ) :
    ⋂₀ ℬ' = prodMapEquiv e '' (⋂₀ ℬ) := by
  subst hℬ'; ext ⟨y₁, y₂⟩
  obtain ⟨x₁, rfl⟩ := e.surjective y₁; obtain ⟨x₂, rfl⟩ := e.surjective y₂
  simp only [Set.mem_sInter, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hinj := (prodMapEquiv_bijective e).injective
  exact ⟨fun h ↦ ⟨(x₁, x₂), fun E hE ↦ hinj.mem_set_image.mp (h E hE), rfl⟩,
    fun ⟨_, hp, hpq⟩ E hE ↦ hpq ▸ Set.mem_image_of_mem _ (hp E hE)⟩

private lemma isDiagUniformity_map_equiv {X Y : Type*} (e : X ≃ Y) {ℬ : Set (Set (X × X))}
    {ℬ' : Set (Set (Y × Y))} (hℬ' : ℬ' = (fun E ↦ prodMapEquiv e '' E) '' ℬ)
    (hcand : IsDiagBaseCandidate ℬ) : IsDiagUniformity (diagUniformityOfBase Y ℬ') :=
  isDiagUniformity_diagUniformityOfBase (isDiagBaseCandidate_map_equiv e hℬ' hcand)

private lemma isDiagUniformityBase_map_equiv {X Y : Type*} (e : X ≃ Y) {ℬ : Set (Set (X × X))}
    {ℬ' : Set (Set (Y × Y))} (hℬ' : ℬ' = (fun E ↦ prodMapEquiv e '' E) '' ℬ)
    (hcand : IsDiagBaseCandidate ℬ) : IsDiagUniformityBase ℬ' (diagUniformityOfBase Y ℬ') :=
  isDiagUniformityBase_diagUniformityOfBase (isDiagBaseCandidate_map_equiv e hℬ' hcand)

private lemma isSeparatedDiagUniformity_map_equiv {X Y : Type*} (e : X ≃ Y)
    {ℬ : Set (Set (X × X))} {ℬ' : Set (Set (Y × Y))}
    (hℬ' : ℬ' = (fun E ↦ prodMapEquiv e '' E) '' ℬ) (hcand : IsDiagBaseCandidate ℬ)
    (hsInter : ⋂₀ ℬ = Set.diagonal X) :
    IsSeparatedDiagUniformity (diagUniformityOfBase Y ℬ') :=
  isSeparatedDiagUniformity_diagUniformityOfBase (isDiagBaseCandidate_map_equiv e hℬ' hcand)
    (by rw [sInter_map_equiv e hℬ', hsInter, prodMapEquiv_image_diagonal])

end HomeomorphTransfer

section Theorems34And36

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Under neutrality of $K$, the right double coset family $\mathscr{B}_Z^r$ satisfies the base
candidate axioms on $K \backslash G / H$. -/
theorem isDiagBaseCandidate_rightDoubleCosetBase {K H : Subgroup G} (hK : IsNeutralSubgroup K) :
    IsDiagBaseCandidate (rightDoubleCosetBase K H) := by
  refine ⟨rightDoubleCosetBase_nonempty K H, rightDoubleCosetBase_subset_diagEntourages K H, ?_, ?_⟩
  · rintro _ ⟨V₁, hV₁, rfl⟩ _ ⟨V₂, hV₂, rfl⟩
    exact ⟨_, ⟨V₁ ∩ V₂, inter_mem_openSymmNhdsOne hV₁ hV₂, rfl⟩, Set.subset_inter
      (rightDoubleCosetEntourage_mono K H Set.inter_subset_left)
      (rightDoubleCosetEntourage_mono K H Set.inter_subset_right)⟩
  · rintro _ ⟨V, hV, rfl⟩
    obtain ⟨O, hO, hOO, -⟩ := exists_openSymmNhdsOne_mul_self_subset hV.1 hV.2.1
    obtain ⟨W, hW, hWO, hWK⟩ := exists_symm_left_mul_subset_of_neutral hK hO.1 hO.2.1
    refine ⟨rightDoubleCosetEntourage K H W, ⟨W, hW, rfl⟩, ?_⟩
    rintro ⟨p₁, p₂⟩ ⟨pmid, h₁, h₂⟩
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H p₁
    obtain ⟨z, rfl⟩ := doubleCosetMk_surjective K H pmid
    obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H p₂
    rw [mem_rightDoubleCosetEntourage_mk_iff] at h₁ h₂ ⊢
    obtain ⟨_, ⟨_, ⟨_, ⟨k₂, hk₂, w₁, hw₁, rfl⟩, k₁, hk₁, rfl⟩, u₁, hu₁, rfl⟩, h₁', hh₁', hzeq⟩ := h₁
    obtain ⟨_, ⟨_, ⟨_, ⟨k₄, hk₄, w₂, hw₂, rfl⟩, k₃, hk₃, rfl⟩, u₂, hu₂, rfl⟩, h₂', hh₂', hyeq⟩ := h₂
    rw [Set.mem_singleton_iff.mp hu₁] at hzeq; rw [Set.mem_singleton_iff.mp hu₂] at hyeq
    obtain ⟨k₅, hk₅, o, ho, hwk⟩ := hWK ⟨w₂, hw₂, k₃ * k₂, K.mul_mem hk₃ hk₂, rfl⟩
    have hwk' : k₅ * o = w₂ * (k₃ * k₂) := hwk
    have hzeq' : k₂ * w₁ * k₁ * x * h₁' = z := hzeq; have hyeq' : k₄ * w₂ * k₃ * z * h₂' = y := hyeq
    refine ⟨(k₄ * k₅) * (o * w₁) * k₁ * x, ⟨(k₄ * k₅) * (o * w₁) * k₁,
      ⟨(k₄ * k₅) * (o * w₁), ⟨k₄ * k₅, K.mul_mem hk₄ hk₅, o * w₁,
        hOO ⟨o, ho, w₁, hWO hw₁, rfl⟩, rfl⟩, k₁, hk₁, rfl⟩, x, rfl, rfl⟩,
      h₁' * h₂', H.mul_mem hh₁' hh₂', ?_⟩
    calc (k₄ * k₅) * (o * w₁) * k₁ * x * (h₁' * h₂')
        = k₄ * (k₅ * o) * w₁ * k₁ * x * h₁' * h₂' := by simp [mul_assoc]
      _ = k₄ * w₂ * k₃ * (k₂ * w₁ * k₁ * x * h₁') * h₂' := by rw [hwk']; simp [mul_assoc]
      _ = y := by rw [hzeq', hyeq']

/-- Under neutrality of $K$, $\mathcal{U}_Z^r$ is a diagonal uniformity on
$K \backslash G / H$. -/
theorem isDiagUniformity_rightDoubleCosetUniformity {K H : Subgroup G}
    (hK : IsNeutralSubgroup K) : IsDiagUniformity (rightDoubleCosetUniformity K H) :=
  isDiagUniformity_diagUniformityOfBase (isDiagBaseCandidate_rightDoubleCosetBase hK)

/-- Under neutrality of $K$, $\mathscr{B}_Z^r$ is a base for $\mathcal{U}_Z^r$ on
$K \backslash G / H$. -/
theorem isDiagUniformityBase_rightDoubleCosetBase {K H : Subgroup G} (hK : IsNeutralSubgroup K) :
    IsDiagUniformityBase (rightDoubleCosetBase K H) (rightDoubleCosetUniformity K H) :=
  isDiagUniformityBase_diagUniformityOfBase (isDiagBaseCandidate_rightDoubleCosetBase hK)

/-- Under neutrality of $K$, the uniformity $\mathcal{U}_Z^r$ induces the quotient topology on
$Z = K \backslash G / H$. -/
theorem inducedTopOfDiagUniformity_rightDoubleCosetUniformity_eq {K H : Subgroup G}
    (hK : IsNeutralSubgroup K) :
    inducedTopOfDiagUniformity (rightDoubleCosetUniformity K H)
      (isDiagUniformity_rightDoubleCosetUniformity hK) =
      (inferInstance : TopologicalSpace (DoubleCosetSpace K H)) := by
  ext O; rw [isOpen_inducedTopOfDiagUniformity_iff]; constructor
  · intro hO; rw [isOpen_iff_forall_mem_open]; intro z hzO
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z
    obtain ⟨E, ⟨-, _, ⟨V, hV, rfl⟩, hVE⟩, hEO⟩ := hO (doubleCosetMk K H x) hzO
    exact ⟨doubleCosetMk K H '' (V * (K : Set G) * {x}),
      (entourageBall_rightDoubleCosetEntourage_mk K H V x).symm ▸
        (entourageBall_mono hVE _).trans hEO,
      isOpenMap_doubleCosetMk K H _ hV.1.mul_right.mul_right,
      ⟨1 * 1 * x, ⟨1 * 1, ⟨1, hV.2.1, 1, K.one_mem, rfl⟩, x, rfl, rfl⟩, by simp⟩⟩
  · intro hO z hzO; obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z
    let S : Set G := (· * x) ⁻¹' (doubleCosetMk K H ⁻¹' O)
    have hSo : IsOpen S :=
      (hO.preimage (continuous_doubleCosetMk K H)).preimage (continuous_mul_const x)
    obtain ⟨U, hU, hUS⟩ := exists_openSymmNhdsOne_subset hSo (by simpa [S] using hzO)
    obtain ⟨W, hW, -, hWK⟩ := exists_symm_left_mul_subset_of_neutral hK hU.1 hU.2.1
    refine ⟨rightDoubleCosetEntourage K H W,
      ⟨rightDoubleCosetEntourage_mem_diagEntourages K H hW, _, ⟨W, hW, rfl⟩, Subset.rfl⟩, ?_⟩
    rw [entourageBall_rightDoubleCosetEntourage_mk]
    rintro _ ⟨_, ⟨_, ⟨w, hw, k, hk, rfl⟩, u, hu, rfl⟩, rfl⟩; rw [Set.mem_singleton_iff.mp hu]
    obtain ⟨k', hk', u', hu', hwk⟩ := hWK ⟨w, hw, k, hk, rfl⟩
    have hwk' : k' * u' = w * k := hwk
    have hmk : doubleCosetMk K H (w * k * x) = doubleCosetMk K H (u' * x) := by
      rw [← hwk', mul_assoc]
      exact (doubleCosetMk_eq_iff.mpr ⟨k' * (u' * x), ⟨k', hk', u' * x, rfl, rfl⟩,
        1, H.one_mem, by simp⟩).symm
    exact hmk ▸ hUS hu'

private lemma sInter_rightDoubleCosetBase_eq_diagonal_of_closed {K H : Subgroup G}
    (hKneut : IsNeutralSubgroup K) (hcl : ∀ y : G, IsClosed ((K : Set G) * ({y} * (H : Set G)))) :
    ⋂₀ rightDoubleCosetBase K H = Set.diagonal (DoubleCosetSpace K H) := by
  refine Subset.antisymm ?_ fun p hp _ hE ↦ (rightDoubleCosetBase_subset_diagEntourages K H hE).1 hp
  rintro ⟨z₁, z₂⟩ hp; by_contra hne
  obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z₁
  obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z₂
  have hxnot : x ∉ (K : Set G) * ({y} * (H : Set G)) := fun hx ↦ hne <| by
    rw [← mul_assoc] at hx; exact doubleCosetMk_eq_iff.mpr hx
  let S : Set G := (· * x) ⁻¹' ((K : Set G) * ({y} * (H : Set G)))ᶜ
  obtain ⟨U, hU, hUS⟩ := exists_openSymmNhdsOne_subset
    ((hcl y).isOpen_compl.preimage (continuous_mul_const x)) (by simpa [S] using hxnot)
  obtain ⟨V, hV, -, hKV⟩ := exists_symm_mul_subset_of_neutral hKneut hU.1 hU.2.1
  obtain ⟨W, hW, -, hWK⟩ := exists_symm_left_mul_subset_of_neutral hKneut hV.1 hV.2.1
  have hmem := hp (rightDoubleCosetEntourage K H W) ⟨W, hW, rfl⟩
  rw [mem_rightDoubleCosetEntourage_mk_iff] at hmem
  obtain ⟨_, ⟨_, ⟨_, ⟨k₁, hk₁, w, hw, rfl⟩, k₂, hk₂, rfl⟩, u, hu, rfl⟩, h, hh, hxeq⟩ := hmem
  rw [Set.mem_singleton_iff.mp hu] at hxeq
  obtain ⟨k₃, hk₃, v, hv, hwk⟩ := hWK ⟨w, hw, k₂, hk₂, rfl⟩
  obtain ⟨u', hu', k₄, hk₄, hkv⟩ := hKV ⟨k₁ * k₃, K.mul_mem hk₁ hk₃, v, hv, rfl⟩
  have hwk' : k₃ * v = w * k₂ := hwk; have hkv' : u' * k₄ = k₁ * k₃ * v := hkv
  have hxeq' : k₁ * w * k₂ * y * h = x := hxeq
  refine hUS (inv_mem_of_mem_openSymmNhdsOne hU hu') ⟨k₄, hk₄, y * h, ⟨y, rfl, h, hh, rfl⟩, ?_⟩
  calc k₄ * (y * h) = u'⁻¹ * ((u' * k₄) * (y * h)) := by simp [mul_assoc]
    _ = u'⁻¹ * (k₁ * (k₃ * v) * y * h) := by rw [hkv']; simp [mul_assoc]
    _ = u'⁻¹ * x := by rw [hwk']; simp only [mul_assoc] at hxeq' ⊢; rw [← hxeq']

/-- If $K$ is strongly neutral and $H$ is closed, then the intersection of the right double coset
base $\mathscr{B}_Z^r$ is the diagonal $\Delta_Z$. -/
theorem sInter_rightDoubleCosetBase_eq_diagonal {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    ⋂₀ rightDoubleCosetBase K H = Set.diagonal (DoubleCosetSpace K H) :=
  sInter_rightDoubleCosetBase_eq_diagonal_of_closed hK.isNeutralSubgroup fun y ↦
    hK.isClosed_mul_right (isClosed_singleton_mul_subgroup hH y)

/-- If $K$ is strongly neutral and $H$ is closed, then $\mathcal{U}_Z^r$ is a separated
diagonal uniformity on $K \backslash G / H$. -/
theorem isSeparatedDiagUniformity_rightDoubleCosetUniformity {K H : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (hH : IsClosed (H : Set G)) :
    IsSeparatedDiagUniformity (rightDoubleCosetUniformity K H) :=
  isSeparatedDiagUniformity_diagUniformityOfBase
    (isDiagBaseCandidate_rightDoubleCosetBase hK.isNeutralSubgroup)
    (sInter_rightDoubleCosetBase_eq_diagonal hK hH)

private lemma leftDoubleCosetBase_eq_map_rightDoubleCosetBase (K H : Subgroup G) :
    leftDoubleCosetBase K H = (fun E ↦ prodMapEquiv (doubleCosetInvHomeomorph H K).toEquiv '' E) ''
      rightDoubleCosetBase H K := by
  let e : DoubleCosetSpace H K ≃ DoubleCosetSpace K H := (doubleCosetInvHomeomorph H K).toEquiv
  suffices hVeq : ∀ V ∈ openSymmNhdsOne G,
      prodMapEquiv e '' rightDoubleCosetEntourage H K V = leftDoubleCosetEntourage K H V by
    ext E'; simp only [mem_leftDoubleCosetBase, Set.mem_image, mem_rightDoubleCosetBase]
    exact ⟨fun ⟨V, hV, hE'⟩ ↦ ⟨_, ⟨V, hV, rfl⟩, hE' ▸ hVeq V hV⟩,
      fun ⟨_, ⟨V, hV, rfl⟩, hE'⟩ ↦ ⟨V, hV, hE'.symm.trans (hVeq V hV)⟩⟩
  intro V hV; ext ⟨z₁, z₂⟩
  obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H z₁
  obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H z₂
  constructor
  · rintro ⟨⟨p₁, p₂⟩, hp, hpq⟩
    obtain ⟨a, rfl⟩ := doubleCosetMk_surjective H K p₁
    obtain ⟨b, rfl⟩ := doubleCosetMk_surjective H K p₂
    obtain ⟨ha, hb⟩ := Prod.ext_iff.mp hpq
    change doubleCosetMk K H a⁻¹ = doubleCosetMk K H x at ha
    change doubleCosetMk K H b⁻¹ = doubleCosetMk K H y at hb
    rw [← ha, ← hb, mem_leftDoubleCosetEntourage_mk_iff]
    rw [mem_rightDoubleCosetEntourage_mk_iff] at hp
    obtain ⟨_, ⟨_, ⟨_, ⟨h₂, hh₂, v, hv, rfl⟩, h₁, hh₁, rfl⟩, u, hu, rfl⟩, k, hk, hbeq⟩ := hp
    rw [Set.mem_singleton_iff.mp hu] at hbeq
    refine ⟨k⁻¹ * a⁻¹ * h₁⁻¹ * v⁻¹, ⟨k⁻¹ * a⁻¹ * h₁⁻¹,
      ⟨k⁻¹ * a⁻¹, ⟨k⁻¹, K.inv_mem hk, a⁻¹, rfl, rfl⟩, h₁⁻¹, H.inv_mem hh₁, rfl⟩,
      v⁻¹, inv_mem_of_mem_openSymmNhdsOne hV hv, rfl⟩, h₂⁻¹, H.inv_mem hh₂, ?_⟩
    simpa [mul_assoc] using congr_arg Inv.inv hbeq
  · intro hmem; rw [mem_leftDoubleCosetEntourage_mk_iff] at hmem
    obtain ⟨_, ⟨_, ⟨_, ⟨k, hk, u, hu, rfl⟩, h₁, hh₁, rfl⟩, v, hv, rfl⟩, h₂, hh₂, hyeq⟩ := hmem
    rw [Set.mem_singleton_iff.mp hu] at hyeq
    refine ⟨(doubleCosetMk H K x⁻¹, doubleCosetMk H K y⁻¹), ?_,
      Prod.ext (by simp [prodMapEquiv, e]) (by simp [prodMapEquiv, e])⟩
    rw [mem_rightDoubleCosetEntourage_mk_iff]
    refine ⟨h₂⁻¹ * v⁻¹ * h₁⁻¹ * x⁻¹, ⟨h₂⁻¹ * v⁻¹ * h₁⁻¹,
      ⟨h₂⁻¹ * v⁻¹, ⟨h₂⁻¹, H.inv_mem hh₂, v⁻¹, inv_mem_of_mem_openSymmNhdsOne hV hv, rfl⟩,
        h₁⁻¹, H.inv_mem hh₁, rfl⟩, x⁻¹, rfl, rfl⟩, k⁻¹, K.inv_mem hk, ?_⟩
    simpa [mul_assoc] using congr_arg Inv.inv hyeq

/-- Under neutrality of $H$, the left double coset family $\mathscr{B}_Z^l$ satisfies the base
candidate axioms on $K \backslash G / H$. -/
theorem isDiagBaseCandidate_leftDoubleCosetBase {K H : Subgroup G} (hH : IsNeutralSubgroup H) :
    IsDiagBaseCandidate (leftDoubleCosetBase K H) :=
  isDiagBaseCandidate_map_equiv (doubleCosetInvHomeomorph H K).toEquiv
    (leftDoubleCosetBase_eq_map_rightDoubleCosetBase K H)
    (isDiagBaseCandidate_rightDoubleCosetBase hH)

/-- Under neutrality of $H$, $\mathcal{U}_Z^l$ is a diagonal uniformity on
$K \backslash G / H$. -/
theorem isDiagUniformity_leftDoubleCosetUniformity {K H : Subgroup G}
    (hH : IsNeutralSubgroup H) : IsDiagUniformity (leftDoubleCosetUniformity K H) :=
  isDiagUniformity_diagUniformityOfBase (isDiagBaseCandidate_leftDoubleCosetBase hH)

/-- Under neutrality of $H$, $\mathscr{B}_Z^l$ is a base for $\mathcal{U}_Z^l$ on
$K \backslash G / H$. -/
theorem isDiagUniformityBase_leftDoubleCosetBase {K H : Subgroup G} (hH : IsNeutralSubgroup H) :
    IsDiagUniformityBase (leftDoubleCosetBase K H) (leftDoubleCosetUniformity K H) :=
  isDiagUniformityBase_diagUniformityOfBase (isDiagBaseCandidate_leftDoubleCosetBase hH)

/-- Under neutrality of $H$, the uniformity $\mathcal{U}_Z^l$ induces the quotient topology on
$Z = K \backslash G / H$. -/
theorem inducedTopOfDiagUniformity_leftDoubleCosetUniformity_eq {K H : Subgroup G}
    (hH : IsNeutralSubgroup H) :
    inducedTopOfDiagUniformity (leftDoubleCosetUniformity K H)
      (isDiagUniformity_leftDoubleCosetUniformity hH) =
      (inferInstance : TopologicalSpace (DoubleCosetSpace K H)) :=
  inducedTopOfDiagUniformity_map_homeomorph (doubleCosetInvHomeomorph H K)
    (isDiagUniformity_rightDoubleCosetUniformity hH) _
    (diagUniformityOfBase_map_equiv _ (leftDoubleCosetBase_eq_map_rightDoubleCosetBase K H))
    (inducedTopOfDiagUniformity_rightDoubleCosetUniformity_eq hH)

/-- If $K$ is closed and $H$ is strongly neutral, then the intersection of the left double coset
base $\mathscr{B}_Z^l$ is the diagonal $\Delta_Z$. -/
theorem sInter_leftDoubleCosetBase_eq_diagonal {K H : Subgroup G}
    (hK : IsClosed (K : Set G)) (hH : IsStronglyNeutralSubgroup H) :
    ⋂₀ leftDoubleCosetBase K H = Set.diagonal (DoubleCosetSpace K H) := by
  rw [sInter_map_equiv (doubleCosetInvHomeomorph H K).toEquiv
    (leftDoubleCosetBase_eq_map_rightDoubleCosetBase K H),
    sInter_rightDoubleCosetBase_eq_diagonal hH hK, prodMapEquiv_image_diagonal]

/-- If $K$ is closed and $H$ is strongly neutral, then $\mathcal{U}_Z^l$ is a separated
diagonal uniformity on $K \backslash G / H$. -/
theorem isSeparatedDiagUniformity_leftDoubleCosetUniformity {K H : Subgroup G}
    (hK : IsClosed (K : Set G)) (hH : IsStronglyNeutralSubgroup H) :
    IsSeparatedDiagUniformity (leftDoubleCosetUniformity K H) :=
  isSeparatedDiagUniformity_diagUniformityOfBase
    (isDiagBaseCandidate_leftDoubleCosetBase hH.isNeutralSubgroup)
    (sInter_leftDoubleCosetBase_eq_diagonal hK hH)

end Theorems34And36

end DoubleCosetUniformities

/-! ### One-sided coset uniformities and the `Aff1Real` counterexample -/

section CosetUniformitiesAndErrata

section CosetDefs

variable {G : Type*} [Group G]

/-- The right entourage on $G / H$ induced by $V \subseteq G$. -/
def quotientGroupRightEntourage (H : Subgroup G) (V : Set G) : Set ((G ⧸ H) × (G ⧸ H)) :=
  {p | ∃ x y : G, QuotientGroup.mk x = p.1 ∧ QuotientGroup.mk y = p.2 ∧
    (QuotientGroup.mk : G → G ⧸ H) y ∈ (QuotientGroup.mk : G → G ⧸ H) '' (V * {x})}

/-- The left entourage on $G / H$ induced by $V \subseteq G$. -/
def quotientGroupLeftEntourage (H : Subgroup G) (V : Set G) : Set ((G ⧸ H) × (G ⧸ H)) :=
  {p | ∃ x y : G, QuotientGroup.mk x = p.1 ∧ QuotientGroup.mk y = p.2 ∧
    (QuotientGroup.mk : G → G ⧸ H) y ∈ (QuotientGroup.mk : G → G ⧸ H) '' ({x} * V)}

/-- The right entourage base $\mathscr{B}_{G/H}^r$ on $G / H$. -/
def quotientGroupRightBase [TopologicalSpace G] (H : Subgroup G) : Set (Set ((G ⧸ H) × (G ⧸ H))) :=
  {E | ∃ V ∈ openSymmNhdsOne G, E = quotientGroupRightEntourage H V}

/-- The left entourage base $\mathscr{B}_{G/H}^l$ on $G / H$. -/
def quotientGroupLeftBase [TopologicalSpace G] (H : Subgroup G) : Set (Set ((G ⧸ H) × (G ⧸ H))) :=
  {E | ∃ V ∈ openSymmNhdsOne G, E = quotientGroupLeftEntourage H V}

/-- The right uniformity $\mathcal{U}_{G/H}^r$ on $G / H$. -/
def quotientGroupRightUniformity [TopologicalSpace G] (H : Subgroup G) :
    Set (Set ((G ⧸ H) × (G ⧸ H))) := diagUniformityOfBase (G ⧸ H) (quotientGroupRightBase H)

/-- The left uniformity $\mathcal{U}_{G/H}^l$ on $G / H$. -/
def quotientGroupLeftUniformity [TopologicalSpace G] (H : Subgroup G) :
    Set (Set ((G ⧸ H) × (G ⧸ H))) := diagUniformityOfBase (G ⧸ H) (quotientGroupLeftBase H)

/-- The right entourage on $K \backslash G$ induced by $V \subseteq G$. -/
def rightCosetRightEntourage (K : Subgroup G) (V : Set G) :
    Set (RightCosetSpace K × RightCosetSpace K) :=
  {p | ∃ x y : G, rightCosetMk K x = p.1 ∧ rightCosetMk K y = p.2 ∧
    rightCosetMk K y ∈ rightCosetMk K '' (V * {x})}

/-- The left entourage on $K \backslash G$ induced by $V \subseteq G$. -/
def rightCosetLeftEntourage (K : Subgroup G) (V : Set G) :
    Set (RightCosetSpace K × RightCosetSpace K) :=
  {p | ∃ x y : G, rightCosetMk K x = p.1 ∧ rightCosetMk K y = p.2 ∧
    rightCosetMk K y ∈ rightCosetMk K '' ({x} * V)}

/-- The right entourage base $\mathscr{B}_{K \backslash G}^r$ on $K \backslash G$. -/
def rightCosetRightBase [TopologicalSpace G] (K : Subgroup G) :
    Set (Set (RightCosetSpace K × RightCosetSpace K)) :=
  {E | ∃ V ∈ openSymmNhdsOne G, E = rightCosetRightEntourage K V}

/-- The left entourage base $\mathscr{B}_{K \backslash G}^l$ on $K \backslash G$. -/
def rightCosetLeftBase [TopologicalSpace G] (K : Subgroup G) :
    Set (Set (RightCosetSpace K × RightCosetSpace K)) :=
  {E | ∃ V ∈ openSymmNhdsOne G, E = rightCosetLeftEntourage K V}

/-- The right uniformity $\mathcal{U}_{K \backslash G}^r$ on $K \backslash G$. -/
def rightCosetRightUniformity [TopologicalSpace G] (K : Subgroup G) :
    Set (Set (RightCosetSpace K × RightCosetSpace K)) :=
  diagUniformityOfBase (RightCosetSpace K) (rightCosetRightBase K)

/-- The left uniformity $\mathcal{U}_{K \backslash G}^l$ on $K \backslash G$. -/
def rightCosetLeftUniformity [TopologicalSpace G] (K : Subgroup G) :
    Set (Set (RightCosetSpace K × RightCosetSpace K)) :=
  diagUniformityOfBase (RightCosetSpace K) (rightCosetLeftBase K)

private lemma cosetBase_eq_map [TopologicalSpace G] {K H : Subgroup G} {Q : Type*} (π : G → Q)
    (e : DoubleCosetSpace K H ≃ Q) (he : ∀ x, e (doubleCosetMk K H x) = π x)
    (hπ : Function.Surjective π) (S : Set G → G → Set G)
    (F : Set G → Set (Q × Q)) (F₀ : Set G → Set (DoubleCosetSpace K H × DoubleCosetSpace K H))
    (hF : ∀ V, F V = {p | ∃ x y : G, π x = p.1 ∧ π y = p.2 ∧ π y ∈ π '' S V x})
    (hF₀ : ∀ V, F₀ V = {p | ∃ x y : G, doubleCosetMk K H x = p.1 ∧ doubleCosetMk K H y = p.2 ∧
      doubleCosetMk K H y ∈ doubleCosetMk K H '' S V x}) :
    {E | ∃ V ∈ openSymmNhdsOne G, E = F V} =
      (fun E ↦ prodMapEquiv e '' E) '' {E | ∃ V ∈ openSymmNhdsOne G, E = F₀ V} := by
  have hmap : ∀ V, F V = prodMapEquiv e '' F₀ V := fun V ↦ by
    rw [hF V, hF₀ V]; ext ⟨q₁, q₂⟩; obtain ⟨x, rfl⟩ := hπ q₁; obtain ⟨y, rfl⟩ := hπ q₂
    simp only [Set.mem_ofPred_eq, Set.mem_image]; constructor
    · rintro ⟨x', y', hx', hy', u, hu, hxy'⟩
      exact ⟨(doubleCosetMk K H x', doubleCosetMk K H y'),
        ⟨x', y', rfl, rfl, ⟨u, hu, e.injective (by simpa [he] using hxy')⟩⟩,
        Prod.ext (hx'.symm ▸ he x') (hy'.symm ▸ he y')⟩
    · rintro ⟨⟨p₁, p₂⟩, ⟨x', y', rfl, rfl, u, hu, hxy'⟩, hpq⟩
      exact ⟨x', y', by simpa [prodMapEquiv, he] using congrArg Prod.fst hpq,
        by simpa [prodMapEquiv, he] using congrArg Prod.snd hpq,
        u, hu, by simpa [he] using congrArg e hxy'⟩
  ext E; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨V, hV, hE⟩ ↦ ⟨F₀ V, ⟨V, hV, rfl⟩, (hE ▸ hmap V).symm⟩,
    fun ⟨_, ⟨V, hV, rfl⟩, hE⟩ ↦ ⟨V, hV, hE.symm.trans (hmap V).symm⟩⟩

variable [TopologicalSpace G]

private lemma quotientGroupRightBase_eq_map (H : Subgroup G) : quotientGroupRightBase H =
    (fun E ↦ prodMapEquiv (doubleCosetBotLeftHomeomorph H).toEquiv '' E) ''
      rightDoubleCosetBase ⊥ H :=
  cosetBase_eq_map QuotientGroup.mk (doubleCosetBotLeftHomeomorph H).toEquiv (fun _ ↦ rfl)
    QuotientGroup.mk_surjective (fun V x ↦ V * {x}) _ _ (fun _ ↦ rfl) fun _ ↦ rfl

private lemma quotientGroupLeftBase_eq_map (H : Subgroup G) : quotientGroupLeftBase H =
    (fun E ↦ prodMapEquiv (doubleCosetBotLeftHomeomorph H).toEquiv '' E) ''
      leftDoubleCosetBase ⊥ H :=
  cosetBase_eq_map QuotientGroup.mk (doubleCosetBotLeftHomeomorph H).toEquiv (fun _ ↦ rfl)
    QuotientGroup.mk_surjective (fun V x ↦ {x} * V) _ _ (fun _ ↦ rfl) fun _ ↦ rfl

private lemma rightCosetRightBase_eq_map (K : Subgroup G) : rightCosetRightBase K =
    (fun E ↦ prodMapEquiv (doubleCosetBotRightHomeomorph K).toEquiv '' E) ''
      rightDoubleCosetBase K ⊥ :=
  cosetBase_eq_map (rightCosetMk K) (doubleCosetBotRightHomeomorph K).toEquiv (fun _ ↦ rfl)
    (rightCosetMk_surjective K) (fun V x ↦ V * {x}) _ _ (fun _ ↦ rfl) fun _ ↦ rfl

private lemma rightCosetLeftBase_eq_map (K : Subgroup G) : rightCosetLeftBase K =
    (fun E ↦ prodMapEquiv (doubleCosetBotRightHomeomorph K).toEquiv '' E) ''
      leftDoubleCosetBase K ⊥ :=
  cosetBase_eq_map (rightCosetMk K) (doubleCosetBotRightHomeomorph K).toEquiv (fun _ ↦ rfl)
    (rightCosetMk_surjective K) (fun V x ↦ {x} * V) _ _ (fun _ ↦ rfl) fun _ ↦ rfl

end CosetDefs

section Remarks35And37

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Unconditionally, `rightDoubleCosetUniformity ⊥ H` is a diagonal uniformity on
`{1} \ G / H` inducing the quotient topology, and is separated when `H` is closed. -/
theorem isDiagUniformity_rightDoubleCosetUniformity_bot_left (H : Subgroup G) :
    IsDiagUniformity (rightDoubleCosetUniformity (⊥ : Subgroup G) H) :=
  isDiagUniformity_rightDoubleCosetUniformity isNeutralSubgroup_bot

theorem inducedTopOfDiagUniformity_rightDoubleCosetUniformity_bot_left_eq (H : Subgroup G) :
    inducedTopOfDiagUniformity (rightDoubleCosetUniformity (⊥ : Subgroup G) H)
      (isDiagUniformity_rightDoubleCosetUniformity_bot_left H) =
      (inferInstance : TopologicalSpace (DoubleCosetSpace (⊥ : Subgroup G) H)) :=
  inducedTopOfDiagUniformity_rightDoubleCosetUniformity_eq isNeutralSubgroup_bot

theorem isSeparatedDiagUniformity_rightDoubleCosetUniformity_bot_left {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    IsSeparatedDiagUniformity (rightDoubleCosetUniformity (⊥ : Subgroup G) H) :=
  isSeparatedDiagUniformity_rightDoubleCosetUniformity isStronglyNeutralSubgroup_bot hH

/-- The right coset uniformity $\mathcal{U}_{G/H}^r$ on $G / H$ is a diagonal uniformity
inducing the quotient topology, with base $\mathscr{B}_{G/H}^r$, and is separated when $H$ is
closed. -/
theorem isDiagUniformity_quotientGroupRightUniformity (H : Subgroup G) :
    IsDiagUniformity (quotientGroupRightUniformity H) :=
  isDiagUniformity_map_equiv (doubleCosetBotLeftHomeomorph H).toEquiv
    (quotientGroupRightBase_eq_map H)
    (isDiagBaseCandidate_rightDoubleCosetBase isNeutralSubgroup_bot)

theorem isDiagUniformityBase_quotientGroupRightBase (H : Subgroup G) :
    IsDiagUniformityBase (quotientGroupRightBase H) (quotientGroupRightUniformity H) :=
  isDiagUniformityBase_map_equiv (doubleCosetBotLeftHomeomorph H).toEquiv
    (quotientGroupRightBase_eq_map H)
    (isDiagBaseCandidate_rightDoubleCosetBase isNeutralSubgroup_bot)

theorem inducedTopOfDiagUniformity_quotientGroupRightUniformity_eq (H : Subgroup G) :
    inducedTopOfDiagUniformity (quotientGroupRightUniformity H)
      (isDiagUniformity_quotientGroupRightUniformity H) =
      (inferInstance : TopologicalSpace (G ⧸ H)) :=
  inducedTopOfDiagUniformity_map_homeomorph (doubleCosetBotLeftHomeomorph H)
    (isDiagUniformity_rightDoubleCosetUniformity_bot_left H) _
    (diagUniformityOfBase_map_equiv _ (quotientGroupRightBase_eq_map H))
    (inducedTopOfDiagUniformity_rightDoubleCosetUniformity_bot_left_eq H)

theorem isSeparatedDiagUniformity_quotientGroupRightUniformity {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsSeparatedDiagUniformity (quotientGroupRightUniformity H) :=
  isSeparatedDiagUniformity_map_equiv (doubleCosetBotLeftHomeomorph H).toEquiv
    (quotientGroupRightBase_eq_map H)
    (isDiagBaseCandidate_rightDoubleCosetBase isNeutralSubgroup_bot)
    (sInter_rightDoubleCosetBase_eq_diagonal isStronglyNeutralSubgroup_bot hH)

/-- When $K$ is closed and neutral (not necessarily strongly neutral), the intersection of
`rightDoubleCosetBase K ⊥` is the diagonal, so `rightDoubleCosetUniformity K ⊥` is separated. -/
theorem sInter_rightDoubleCosetBase_bot_right_eq_diagonal {K : Subgroup G}
    (hKcl : IsClosed (K : Set G)) (hKneut : IsNeutralSubgroup K) :
    ⋂₀ rightDoubleCosetBase K (⊥ : Subgroup G) =
      Set.diagonal (DoubleCosetSpace K (⊥ : Subgroup G)) :=
  sInter_rightDoubleCosetBase_eq_diagonal_of_closed hKneut fun y ↦ by
    have hbot : ({y} * ((⊥ : Subgroup G) : Set G)) = {y} := by simp
    have heq : (K : Set G) * ({y} * ((⊥ : Subgroup G) : Set G)) = (· * y⁻¹) ⁻¹' (K : Set G) := by
      rw [hbot]; ext a; simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun ⟨k, hk, _, rfl, ha⟩ ↦ by simpa [← ha] using hk,
        fun ha ↦ ⟨a * y⁻¹, ha, y, rfl, by simp⟩⟩
    exact heq ▸ hKcl.preimage (continuous_mul_const y⁻¹)

theorem isSeparatedDiagUniformity_rightDoubleCosetUniformity_bot_right {K : Subgroup G}
    (hKcl : IsClosed (K : Set G)) (hKneut : IsNeutralSubgroup K) :
    IsSeparatedDiagUniformity (rightDoubleCosetUniformity K (⊥ : Subgroup G)) :=
  isSeparatedDiagUniformity_diagUniformityOfBase (isDiagBaseCandidate_rightDoubleCosetBase hKneut)
    (sInter_rightDoubleCosetBase_bot_right_eq_diagonal hKcl hKneut)

/-- Transported to $K \backslash G$, under neutrality of $K$ the right uniformity
$\mathcal{U}_{K \backslash G}^r$ induces the quotient topology and is separated when $K$ is
closed. -/
theorem isDiagUniformity_rightCosetRightUniformity {K : Subgroup G} (hK : IsNeutralSubgroup K) :
    IsDiagUniformity (rightCosetRightUniformity K) :=
  isDiagUniformity_map_equiv (doubleCosetBotRightHomeomorph K).toEquiv
    (rightCosetRightBase_eq_map K) (isDiagBaseCandidate_rightDoubleCosetBase hK)

theorem isDiagUniformityBase_rightCosetRightBase {K : Subgroup G} (hK : IsNeutralSubgroup K) :
    IsDiagUniformityBase (rightCosetRightBase K) (rightCosetRightUniformity K) :=
  isDiagUniformityBase_map_equiv (doubleCosetBotRightHomeomorph K).toEquiv
    (rightCosetRightBase_eq_map K) (isDiagBaseCandidate_rightDoubleCosetBase hK)

theorem inducedTopOfDiagUniformity_rightCosetRightUniformity_eq {K : Subgroup G}
    (hK : IsNeutralSubgroup K) :
    inducedTopOfDiagUniformity (rightCosetRightUniformity K)
      (isDiagUniformity_rightCosetRightUniformity hK) =
      (inferInstance : TopologicalSpace (RightCosetSpace K)) :=
  inducedTopOfDiagUniformity_map_homeomorph (doubleCosetBotRightHomeomorph K)
    (isDiagUniformity_rightDoubleCosetUniformity hK) _
    (diagUniformityOfBase_map_equiv _ (rightCosetRightBase_eq_map K))
    (inducedTopOfDiagUniformity_rightDoubleCosetUniformity_eq hK)

theorem isSeparatedDiagUniformity_rightCosetRightUniformity {K : Subgroup G}
    (hKcl : IsClosed (K : Set G)) (hKneut : IsNeutralSubgroup K) :
    IsSeparatedDiagUniformity (rightCosetRightUniformity K) :=
  isSeparatedDiagUniformity_map_equiv (doubleCosetBotRightHomeomorph K).toEquiv
    (rightCosetRightBase_eq_map K) (isDiagBaseCandidate_rightDoubleCosetBase hKneut)
    (sInter_rightDoubleCosetBase_bot_right_eq_diagonal hKcl hKneut)

/-- Unconditionally, `leftDoubleCosetUniformity K ⊥` is a diagonal uniformity on
`K \ G / {1}` inducing the quotient topology, and is separated when `K` is closed. -/
theorem isDiagUniformity_leftDoubleCosetUniformity_bot_right (K : Subgroup G) :
    IsDiagUniformity (leftDoubleCosetUniformity K (⊥ : Subgroup G)) :=
  isDiagUniformity_leftDoubleCosetUniformity isNeutralSubgroup_bot

theorem inducedTopOfDiagUniformity_leftDoubleCosetUniformity_bot_right_eq (K : Subgroup G) :
    inducedTopOfDiagUniformity (leftDoubleCosetUniformity K (⊥ : Subgroup G))
      (isDiagUniformity_leftDoubleCosetUniformity_bot_right K) =
      (inferInstance : TopologicalSpace (DoubleCosetSpace K (⊥ : Subgroup G))) :=
  inducedTopOfDiagUniformity_leftDoubleCosetUniformity_eq isNeutralSubgroup_bot

theorem isSeparatedDiagUniformity_leftDoubleCosetUniformity_bot_right {K : Subgroup G}
    (hK : IsClosed (K : Set G)) :
    IsSeparatedDiagUniformity (leftDoubleCosetUniformity K (⊥ : Subgroup G)) :=
  isSeparatedDiagUniformity_leftDoubleCosetUniformity hK isStronglyNeutralSubgroup_bot

/-- Unconditionally, the left uniformity $\mathcal{U}_{K \backslash G}^l$ on $K \backslash G$ is
a diagonal uniformity inducing the quotient topology, and is separated when $K$ is closed. -/
theorem isDiagUniformity_rightCosetLeftUniformity (K : Subgroup G) :
    IsDiagUniformity (rightCosetLeftUniformity K) :=
  isDiagUniformity_map_equiv (doubleCosetBotRightHomeomorph K).toEquiv
    (rightCosetLeftBase_eq_map K) (isDiagBaseCandidate_leftDoubleCosetBase isNeutralSubgroup_bot)

theorem isDiagUniformityBase_rightCosetLeftBase (K : Subgroup G) :
    IsDiagUniformityBase (rightCosetLeftBase K) (rightCosetLeftUniformity K) :=
  isDiagUniformityBase_map_equiv (doubleCosetBotRightHomeomorph K).toEquiv
    (rightCosetLeftBase_eq_map K) (isDiagBaseCandidate_leftDoubleCosetBase isNeutralSubgroup_bot)

theorem inducedTopOfDiagUniformity_rightCosetLeftUniformity_eq (K : Subgroup G) :
    inducedTopOfDiagUniformity (rightCosetLeftUniformity K)
      (isDiagUniformity_rightCosetLeftUniformity K) =
      (inferInstance : TopologicalSpace (RightCosetSpace K)) :=
  inducedTopOfDiagUniformity_map_homeomorph (doubleCosetBotRightHomeomorph K)
    (isDiagUniformity_leftDoubleCosetUniformity_bot_right K) _
    (diagUniformityOfBase_map_equiv _ (rightCosetLeftBase_eq_map K))
    (inducedTopOfDiagUniformity_leftDoubleCosetUniformity_bot_right_eq K)

theorem isSeparatedDiagUniformity_rightCosetLeftUniformity {K : Subgroup G}
    (hK : IsClosed (K : Set G)) : IsSeparatedDiagUniformity (rightCosetLeftUniformity K) :=
  isSeparatedDiagUniformity_map_equiv (doubleCosetBotRightHomeomorph K).toEquiv
    (rightCosetLeftBase_eq_map K) (isDiagBaseCandidate_leftDoubleCosetBase isNeutralSubgroup_bot)
    (sInter_leftDoubleCosetBase_eq_diagonal hK isStronglyNeutralSubgroup_bot)

/-- When $H$ is closed and neutral (not necessarily strongly neutral), the intersection of
`leftDoubleCosetBase ⊥ H` is the diagonal, so `leftDoubleCosetUniformity ⊥ H` is separated. -/
theorem sInter_leftDoubleCosetBase_bot_left_eq_diagonal {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H) :
    ⋂₀ leftDoubleCosetBase (⊥ : Subgroup G) H =
      Set.diagonal (DoubleCosetSpace (⊥ : Subgroup G) H) := by
  rw [sInter_map_equiv (doubleCosetInvHomeomorph H ⊥).toEquiv
    (leftDoubleCosetBase_eq_map_rightDoubleCosetBase ⊥ H),
    sInter_rightDoubleCosetBase_bot_right_eq_diagonal hHcl hHneut, prodMapEquiv_image_diagonal]

theorem isSeparatedDiagUniformity_leftDoubleCosetUniformity_bot_left {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H) :
    IsSeparatedDiagUniformity (leftDoubleCosetUniformity (⊥ : Subgroup G) H) :=
  isSeparatedDiagUniformity_diagUniformityOfBase (isDiagBaseCandidate_leftDoubleCosetBase hHneut)
    (sInter_leftDoubleCosetBase_bot_left_eq_diagonal hHcl hHneut)

/-- Transported to $G / H$, under neutrality of $H$ the left uniformity $\mathcal{U}_{G/H}^l$
induces the quotient topology and is separated when $H$ is closed. -/
theorem isDiagUniformity_quotientGroupLeftUniformity {H : Subgroup G} (hH : IsNeutralSubgroup H) :
    IsDiagUniformity (quotientGroupLeftUniformity H) :=
  isDiagUniformity_map_equiv (doubleCosetBotLeftHomeomorph H).toEquiv
    (quotientGroupLeftBase_eq_map H) (isDiagBaseCandidate_leftDoubleCosetBase hH)

theorem isDiagUniformityBase_quotientGroupLeftBase {H : Subgroup G} (hH : IsNeutralSubgroup H) :
    IsDiagUniformityBase (quotientGroupLeftBase H) (quotientGroupLeftUniformity H) :=
  isDiagUniformityBase_map_equiv (doubleCosetBotLeftHomeomorph H).toEquiv
    (quotientGroupLeftBase_eq_map H) (isDiagBaseCandidate_leftDoubleCosetBase hH)

theorem inducedTopOfDiagUniformity_quotientGroupLeftUniformity_eq {H : Subgroup G}
    (hH : IsNeutralSubgroup H) :
    inducedTopOfDiagUniformity (quotientGroupLeftUniformity H)
      (isDiagUniformity_quotientGroupLeftUniformity hH) =
      (inferInstance : TopologicalSpace (G ⧸ H)) :=
  inducedTopOfDiagUniformity_map_homeomorph (doubleCosetBotLeftHomeomorph H)
    (isDiagUniformity_leftDoubleCosetUniformity hH) _
    (diagUniformityOfBase_map_equiv _ (quotientGroupLeftBase_eq_map H))
    (inducedTopOfDiagUniformity_leftDoubleCosetUniformity_eq hH)

theorem isSeparatedDiagUniformity_quotientGroupLeftUniformity {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H) :
    IsSeparatedDiagUniformity (quotientGroupLeftUniformity H) :=
  isSeparatedDiagUniformity_map_equiv (doubleCosetBotLeftHomeomorph H).toEquiv
    (quotientGroupLeftBase_eq_map H) (isDiagBaseCandidate_leftDoubleCosetBase hHneut)
    (sInter_leftDoubleCosetBase_bot_left_eq_diagonal hHcl hHneut)

end Remarks35And37

section Aff1RealCounterexample

/-- The orientation-preserving affine group $\mathbb{R} \rtimes \mathbb{R}$ of transformations
$u \mapsto e^t u + b$. -/
@[ext] structure Aff1Real where
  /-- Translation component $b \in \mathbb{R}$. -/
  b : ℝ
  /-- Log-scaling component $t \in \mathbb{R}$. -/
  t : ℝ

noncomputable instance : Group Aff1Real where
  mul x y := ⟨x.b + Real.exp x.t * y.b, x.t + y.t⟩
  one := ⟨0, 0⟩
  inv x := ⟨-Real.exp (-x.t) * x.b, -x.t⟩
  mul_assoc x y z := by
    change Aff1Real.mk ((x.b + Real.exp x.t * y.b) + Real.exp (x.t + y.t) * z.b)
      ((x.t + y.t) + z.t) = Aff1Real.mk (x.b + Real.exp x.t * (y.b + Real.exp y.t * z.b))
      (x.t + (y.t + z.t))
    rw [Real.exp_add]; congr 1 <;> ring
  one_mul x := by change Aff1Real.mk (0 + Real.exp 0 * x.b) (0 + x.t) = x; ext <;> simp
  mul_one x := by change Aff1Real.mk (x.b + Real.exp x.t * 0) (x.t + 0) = x; ext <;> simp
  inv_mul_cancel x := by
    change Aff1Real.mk (-Real.exp (-x.t) * x.b + Real.exp (-x.t) * x.b) (-x.t + x.t) = ⟨0, 0⟩
    simp

@[simp] private lemma aff1Mul_b (x y : Aff1Real) : (x * y).b = x.b + Real.exp x.t * y.b := rfl
@[simp] private lemma aff1Mul_t (x y : Aff1Real) : (x * y).t = x.t + y.t := rfl
@[simp] private lemma aff1One_b : (1 : Aff1Real).b = 0 := rfl

/-- Underlying coordinate bijection `Aff1Real ≃ ℝ × ℝ`. -/
def aff1RealEquivProd : Aff1Real ≃ ℝ × ℝ where
  toFun x := (x.b, x.t); invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl; right_inv _ := rfl

instance : TopologicalSpace Aff1Real := TopologicalSpace.induced aff1RealEquivProd inferInstance

/-- Homeomorphism `Aff1Real ≃ₜ ℝ × ℝ`. -/
def aff1RealHomeomorphProd : Aff1Real ≃ₜ ℝ × ℝ where
  toEquiv := aff1RealEquivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private lemma continuous_aff1Real_b : Continuous fun x : Aff1Real ↦ x.b :=
  continuous_fst.comp aff1RealHomeomorphProd.continuous

private lemma continuous_aff1Real_t : Continuous fun x : Aff1Real ↦ x.t :=
  continuous_snd.comp aff1RealHomeomorphProd.continuous

noncomputable instance : IsTopologicalGroup Aff1Real where
  continuous_mul := continuous_induced_rng.mpr <| ((continuous_aff1Real_b.comp continuous_fst).add
    ((continuous_aff1Real_t.comp continuous_fst).rexp.mul
      (continuous_aff1Real_b.comp continuous_snd))).prodMk
    ((continuous_aff1Real_t.comp continuous_fst).add (continuous_aff1Real_t.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr <|
    ((continuous_aff1Real_t.neg.rexp.neg).mul continuous_aff1Real_b).prodMk
      continuous_aff1Real_t.neg

instance : T2Space Aff1Real := aff1RealHomeomorphProd.symm.t2Space

instance : ConnectedSpace Aff1Real :=
  (Homeomorph.connectedSpace_iff aff1RealHomeomorphProd).mpr inferInstance

instance : TopologicalSpace.MetrizableSpace Aff1Real :=
  aff1RealHomeomorphProd.isEmbedding.metrizableSpace

/-- The closed scaling subgroup
$K = \{(0, t) : t \in \mathbb{R}\} \le \mathrm{Aff}_1(\mathbb{R})$. -/
noncomputable def aff1ScaleSubgroup : Subgroup Aff1Real where
  carrier := {x | x.b = 0}; one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.b + Real.exp x.t * y.b = 0; simp [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy]
  inv_mem' {x} hx := by change -Real.exp (-x.t) * x.b = 0; simp [Set.mem_ofPred_eq.mp hx]

@[simp, grind =]
lemma mem_aff1ScaleSubgroup {x : Aff1Real} : x ∈ aff1ScaleSubgroup ↔ x.b = 0 := Iff.rfl

theorem isClosed_aff1ScaleSubgroup : IsClosed (aff1ScaleSubgroup : Set Aff1Real) :=
  isClosed_singleton.preimage continuous_aff1Real_b

/-- For every $V \in \mathscr{N}_s(e)$ in `Aff1Real`, $K V K$ is the whole group `Aff1Real`. -/
theorem aff1ScaleSubgroup_mul_nhds_mul_eq_univ {V : Set Aff1Real}
    (hV : V ∈ openSymmNhdsOne Aff1Real) :
    (aff1ScaleSubgroup : Set Aff1Real) * V * (aff1ScaleSubgroup : Set Aff1Real) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  have hline : Continuous fun δ : ℝ ↦ (⟨δ, 0⟩ : Aff1Real) :=
    continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hVε⟩ := Metric.mem_nhds_iff.mp
    ((hV.1.preimage hline).mem_nhds (show (1 : Aff1Real) ∈ V from hV.2.1))
  let s₁ : ℝ := |x.b| / ε + 1
  have hs₁_gt : |x.b| / ε < Real.exp s₁ :=
    lt_of_lt_of_le (by simp [s₁]; linarith) (Real.add_one_le_exp s₁)
  have hδ_abs : |x.b * Real.exp (-s₁)| < ε := by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-s₁)), Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos s₁)]
    exact mul_comm (Real.exp s₁) ε ▸ (div_lt_iff₀ hε).mp hs₁_gt
  refine ⟨⟨0, s₁⟩ * ⟨x.b * Real.exp (-s₁), 0⟩,
    ⟨⟨0, s₁⟩, mem_aff1ScaleSubgroup.mpr rfl, ⟨x.b * Real.exp (-s₁), 0⟩,
      hVε (by simpa [Real.dist_eq] using hδ_abs), rfl⟩,
    ⟨0, x.t - s₁⟩, mem_aff1ScaleSubgroup.mpr rfl, ?_⟩
  ext
  · rw [aff1Mul_b, aff1Mul_b, aff1Mul_t]; simp [mul_comm (Real.exp s₁), mul_assoc, ← Real.exp_add]
  · rw [aff1Mul_t, aff1Mul_t]; dsimp; ring

/-- The closed scaling subgroup `aff1ScaleSubgroup` is not neutral in `Aff1Real`. -/
theorem not_isNeutralSubgroup_aff1ScaleSubgroup : ¬ IsNeutralSubgroup aff1ScaleSubgroup := by
  intro hneut
  obtain ⟨W, hW, -, hKW⟩ := exists_symm_mul_subset_of_neutral hneut
    (isOpen_Iio.preimage continuous_aff1Real_b.abs) (show |(1 : Aff1Real).b| < 1 by simp)
  have hmem : (⟨1, 0⟩ : Aff1Real) ∈
      (aff1ScaleSubgroup : Set Aff1Real) * W * (aff1ScaleSubgroup : Set Aff1Real) := by
    rw [aff1ScaleSubgroup_mul_nhds_mul_eq_univ hW]; trivial
  obtain ⟨z, hz, k₂, hk₂, hzk⟩ := hmem; obtain ⟨u, hu, k₃, hk₃, huk⟩ := hKW hz
  have hzb : z.b = 1 := by simpa [mem_aff1ScaleSubgroup.mp hk₂] using congrArg Aff1Real.b hzk
  have hub : u.b = z.b := by simpa [mem_aff1ScaleSubgroup.mp hk₃] using congrArg Aff1Real.b huk
  have hlt : |u.b| < 1 := hu; rw [hub, hzb, abs_one] at hlt; exact lt_irrefl _ hlt

private lemma aff1_doubleCoset_bot_right_eq_one {x : Aff1Real}
    (h : doubleCosetMk aff1ScaleSubgroup ⊥ x = doubleCosetMk aff1ScaleSubgroup ⊥ (1 : Aff1Real)) :
    x.b = 0 := by
  rw [doubleCosetMk_eq_iff] at h; obtain ⟨_, ⟨k, hk, _, hu, rfl⟩, a, ha, hxeq⟩ := h
  rw [Set.mem_singleton_iff.mp hu, Subgroup.mem_bot.mp ha] at hxeq
  simpa [mem_aff1ScaleSubgroup.mp hk] using (congrArg Aff1Real.b hxeq).symm

private lemma aff1_doubleCoset_bot_left_eq_one {x : Aff1Real}
    (h : doubleCosetMk ⊥ aff1ScaleSubgroup x = doubleCosetMk ⊥ aff1ScaleSubgroup (1 : Aff1Real)) :
    x.b = 0 := by
  rw [doubleCosetMk_eq_iff] at h; obtain ⟨_, ⟨k, hk, _, hu, rfl⟩, a, ha, hxeq⟩ := h
  rw [Set.mem_singleton_iff.mp hu, Subgroup.mem_bot.mp hk] at hxeq
  simpa [mem_aff1ScaleSubgroup.mp ha] using congrArg Aff1Real.b hxeq

theorem rightDoubleCosetBase_aff1ScaleSubgroup_bot :
    rightDoubleCosetBase aff1ScaleSubgroup (⊥ : Subgroup Aff1Real) = {Set.univ} := by
  ext E; simp only [mem_rightDoubleCosetBase, Set.mem_singleton_iff]; constructor
  · rintro ⟨V, hV, rfl⟩; refine Set.eq_univ_iff_forall.mpr fun ⟨p₁, p₂⟩ ↦ ?_
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective aff1ScaleSubgroup ⊥ p₁
    obtain ⟨y, rfl⟩ := doubleCosetMk_surjective aff1ScaleSubgroup ⊥ p₂
    rw [mem_rightDoubleCosetEntourage_mk_iff]
    have hyx : y * x⁻¹ ∈
        (aff1ScaleSubgroup : Set Aff1Real) * V * (aff1ScaleSubgroup : Set Aff1Real) := by
      rw [aff1ScaleSubgroup_mul_nhds_mul_eq_univ hV]; trivial
    obtain ⟨_, ⟨k₁, hk₁, v, hv, rfl⟩, k₂, hk₂, hak⟩ := hyx
    exact ⟨(k₁ * v * k₂) * x, ⟨k₁ * v * k₂, ⟨k₁ * v, ⟨k₁, hk₁, v, hv, rfl⟩, k₂, hk₂, rfl⟩,
      x, rfl, rfl⟩, 1, by simp, by simp [hak]⟩
  · rintro rfl
    refine ⟨Set.univ, univ_mem_openSymmNhdsOne, (Set.eq_univ_iff_forall.mpr fun ⟨p₁, p₂⟩ ↦ ?_).symm⟩
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective aff1ScaleSubgroup ⊥ p₁
    obtain ⟨y, rfl⟩ := doubleCosetMk_surjective aff1ScaleSubgroup ⊥ p₂
    rw [mem_rightDoubleCosetEntourage_mk_iff]
    exact ⟨1 * (y * x⁻¹) * 1 * x, ⟨1 * (y * x⁻¹) * 1, ⟨1 * (y * x⁻¹),
      ⟨1, aff1ScaleSubgroup.one_mem, y * x⁻¹, trivial, rfl⟩, 1, aff1ScaleSubgroup.one_mem, rfl⟩,
      x, rfl, rfl⟩, 1, by simp, by simp⟩

theorem sInter_rightDoubleCosetBase_aff1ScaleSubgroup_bot_ne_diagonal :
    ⋂₀ rightDoubleCosetBase aff1ScaleSubgroup (⊥ : Subgroup Aff1Real) ≠
      Set.diagonal (DoubleCosetSpace aff1ScaleSubgroup (⊥ : Subgroup Aff1Real)) := by
  rw [rightDoubleCosetBase_aff1ScaleSubgroup_bot, Set.sInter_singleton]; intro h
  have hmem : (doubleCosetMk aff1ScaleSubgroup ⊥ (⟨1, 0⟩ : Aff1Real),
      doubleCosetMk aff1ScaleSubgroup ⊥ (1 : Aff1Real)) ∈
      Set.diagonal (DoubleCosetSpace aff1ScaleSubgroup (⊥ : Subgroup Aff1Real)) := h ▸ trivial
  have h0 : (⟨1, 0⟩ : Aff1Real).b = 0 := aff1_doubleCoset_bot_right_eq_one hmem; norm_num at h0

private lemma diagUniformity_of_base_eq_singleton_univ {X : Type*} {ℬ : Set (Set (X × X))}
    (hℬ : ℬ = {Set.univ}) :
    diagUniformityOfBase X ℬ = {Set.univ} ∧ IsDiagUniformity (diagUniformityOfBase X ℬ) := by
  have hunif : diagUniformityOfBase X ℬ = {Set.univ} := by
    ext W; simp only [mem_diagUniformityOfBase, hℬ, Set.mem_singleton_iff, exists_eq_left,
      Set.univ_subset_iff]
    exact ⟨fun ⟨_, hW⟩ ↦ hW, fun hW ↦ ⟨hW ▸ univ_mem_diagEntourages, hW⟩⟩
  refine ⟨hunif, ?_⟩; rw [hunif]
  exact ⟨⟨Set.univ, rfl⟩, fun _ h ↦ h ▸ univ_mem_diagEntourages,
    fun U hU _ _ hUV ↦ Set.mem_singleton_iff.mpr (Set.univ_subset_iff.mp
      ((Set.mem_singleton_iff.mp hU) ▸ hUV)),
    fun U hU V hV ↦ by rw [Set.mem_singleton_iff.mp hU, Set.mem_singleton_iff.mp hV]; simp,
    fun U hU ↦ ⟨Set.univ, rfl, by rw [Set.mem_singleton_iff.mp hU]; exact Set.subset_univ _⟩⟩

theorem inducedTopOfDiagUniformity_aff1ScaleSubgroup_right_ne :
    ∃ h𝒰 : IsDiagUniformity (rightDoubleCosetUniformity aff1ScaleSubgroup (⊥ : Subgroup Aff1Real)),
      inducedTopOfDiagUniformity
        (rightDoubleCosetUniformity aff1ScaleSubgroup (⊥ : Subgroup Aff1Real)) h𝒰 ≠
        (inferInstance : TopologicalSpace
          (DoubleCosetSpace aff1ScaleSubgroup (⊥ : Subgroup Aff1Real))) := by
  obtain ⟨hunif, h𝒰⟩ :=
    diagUniformity_of_base_eq_singleton_univ rightDoubleCosetBase_aff1ScaleSubgroup_bot
  refine ⟨h𝒰, fun htop ↦ ?_⟩
  let S : Set (DoubleCosetSpace aff1ScaleSubgroup (⊥ : Subgroup Aff1Real)) :=
    {doubleCosetMk aff1ScaleSubgroup ⊥ (1 : Aff1Real)}ᶜ
  have hSopen : IsOpen S := by
    rw [← (isQuotientMap_doubleCosetMk aff1ScaleSubgroup ⊥).isOpen_preimage]
    have hpre : doubleCosetMk aff1ScaleSubgroup ⊥ ⁻¹' S = (aff1ScaleSubgroup : Set Aff1Real)ᶜ := by
      ext x; simp only [S, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      refine not_congr ⟨aff1_doubleCoset_bot_right_eq_one, fun hxb ↦ ?_⟩
      rw [eq_comm, doubleCosetMk_eq_iff]
      exact ⟨x * 1, ⟨x, hxb, 1, rfl, rfl⟩, 1, Subgroup.mem_bot.mpr rfl, by simp⟩
    exact hpre ▸ isClosed_aff1ScaleSubgroup.isOpen_compl
  have hSopen' : @IsOpen _ (inducedTopOfDiagUniformity _ h𝒰) S := htop.symm ▸ hSopen
  rw [isOpen_inducedTopOfDiagUniformity_iff] at hSopen'
  obtain ⟨V, hV, hsub⟩ := hSopen' (doubleCosetMk aff1ScaleSubgroup ⊥ (⟨1, 0⟩ : Aff1Real))
    fun h ↦ by simpa using aff1_doubleCoset_bot_right_eq_one h
  change V ∈ diagUniformityOfBase _ _ at hV; rw [hunif, Set.mem_singleton_iff] at hV; subst hV
  exact hsub (show doubleCosetMk aff1ScaleSubgroup ⊥ (1 : Aff1Real) ∈ entourageBall Set.univ _
    from trivial) rfl

theorem leftDoubleCosetBase_bot_aff1ScaleSubgroup :
    leftDoubleCosetBase (⊥ : Subgroup Aff1Real) aff1ScaleSubgroup = {Set.univ} := by
  rw [leftDoubleCosetBase_eq_map_rightDoubleCosetBase ⊥ aff1ScaleSubgroup,
    rightDoubleCosetBase_aff1ScaleSubgroup_bot, Set.image_singleton]
  exact congrArg ({·}) (Set.image_univ.trans (prodMapEquiv_bijective _).surjective.range_eq)

theorem sInter_leftDoubleCosetBase_bot_aff1ScaleSubgroup_ne_diagonal :
    ⋂₀ leftDoubleCosetBase (⊥ : Subgroup Aff1Real) aff1ScaleSubgroup ≠
      Set.diagonal (DoubleCosetSpace (⊥ : Subgroup Aff1Real) aff1ScaleSubgroup) := by
  rw [leftDoubleCosetBase_bot_aff1ScaleSubgroup, Set.sInter_singleton]; intro h
  have hmem : (doubleCosetMk ⊥ aff1ScaleSubgroup (⟨1, 0⟩ : Aff1Real),
      doubleCosetMk ⊥ aff1ScaleSubgroup (1 : Aff1Real)) ∈
      Set.diagonal (DoubleCosetSpace (⊥ : Subgroup Aff1Real) aff1ScaleSubgroup) := h ▸ trivial
  have h0 : (⟨1, 0⟩ : Aff1Real).b = 0 := aff1_doubleCoset_bot_left_eq_one hmem; norm_num at h0

theorem inducedTopOfDiagUniformity_aff1ScaleSubgroup_left_ne :
    ∃ h𝒰 : IsDiagUniformity (leftDoubleCosetUniformity (⊥ : Subgroup Aff1Real) aff1ScaleSubgroup),
      inducedTopOfDiagUniformity
        (leftDoubleCosetUniformity (⊥ : Subgroup Aff1Real) aff1ScaleSubgroup) h𝒰 ≠
        (inferInstance : TopologicalSpace
          (DoubleCosetSpace (⊥ : Subgroup Aff1Real) aff1ScaleSubgroup)) := by
  obtain ⟨hunif_l, h𝒰l⟩ :=
    diagUniformity_of_base_eq_singleton_univ leftDoubleCosetBase_bot_aff1ScaleSubgroup
  obtain ⟨h𝒰r, hner⟩ := inducedTopOfDiagUniformity_aff1ScaleSubgroup_right_ne
  obtain ⟨hunif_r, -⟩ :=
    diagUniformity_of_base_eq_singleton_univ rightDoubleCosetBase_aff1ScaleSubgroup_bot
  let e := doubleCosetInvHomeomorph aff1ScaleSubgroup (⊥ : Subgroup Aff1Real)
  refine ⟨h𝒰l, fun htop ↦ hner ?_⟩
  refine inducedTopOfDiagUniformity_map_homeomorph e.symm h𝒰l h𝒰r ?_ htop
  change diagUniformityOfBase _ _ = _; rw [hunif_r, hunif_l, Set.image_singleton]
  exact congrArg ({·})
    (Set.image_univ.trans (prodMapEquiv_bijective e.symm.toEquiv).surjective.range_eq).symm

end Aff1RealCounterexample

end CosetUniformitiesAndErrata

end Papers.arxiv_2311_08814
