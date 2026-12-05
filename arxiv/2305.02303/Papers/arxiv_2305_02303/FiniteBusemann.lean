module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liran Ron-George, Ariel Yadin, "Groups with
   finitely many Busemann points", arXiv:2305.02303 (v1), https://arxiv.org/abs/2305.02303.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02303.GeodesicLemmas
public import PaperLib.Geometry.Group.WordMetric

import Papers.arxiv_2305_02303.VirtuallyZ

/-!
# Kernel Cardinality Bound and Virtually `ℤ` from Finite Busemann Boundaries

Formalization of the general-group kernel cardinality bounds (Lemma 3.5,
`\label{lemma:at least ker(h) busemann}`, sharp repaired bound at word length `≥ 2` and
unconditional `x ^ 2` bound) and the theorem that finite Busemann boundaries across two-element
symmetric generator extensions imply virtually `ℤ` structure (Lemma 3.1, `\label{lem:main lem}`)
from Liran Ron-George and Ariel Yadin, *Groups with finitely many Busemann points*
(`arXiv:2305.02303v1`, `finite_Buseman_boundary-arxiv.tex`).

All declarations live strictly inside `namespace Papers.«arxiv-2305.02303»` and are proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.02303».two_le_wordLength_iff_notMem`: word-length characterization
  `2 ≤ wordLength S x ↔ x ∉ S` for `x ≠ 1` over a symmetric generating set `S`.
- `Papers.«arxiv-2305.02303».encard_ker_le_encard_cayleyBusemannBoundary_of_two_le_wordLength`:
  sharp repaired Lemma 3.5 bound
  `{g : G | g ∈ K ∧ h g = 0}.encard ≤ (cayleyBusemannBoundary (S ∪ {x, x⁻¹})).encard`
  when `2 ≤ wordLength S x`.
- `Papers.«arxiv-2305.02303».encard_ker_le_encard_cayleyBusemannBoundary_sq`: unconditional
  `x ^ 2` kernel cardinality bound
  `{g : G | g ∈ K ∧ h g = 0}.encard ≤ (cayleyBusemannBoundary (S ∪ {x ^ 2, (x ^ 2)⁻¹})).encard`
  for every `x ∈ K` with `x ≠ 1` and `h x = wordLength S x`.
- `Papers.«arxiv-2305.02303».isVirtuallyZ_of_forall_cayleyBusemannBoundary_finite`: Lemma 3.1,
  showing that an infinite group with a finite symmetric generating set `S` whose Cayley graph
  `Γ(G, S ∪ {x, x⁻¹})` has finite Busemann boundary for every `x : G` is virtually `ℤ`.
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Group Set
open scoped Pointwise Topology

/-! ### 1. Kernel Cardinality Bound for Lipschitz Subgroup Homomorphisms (Lemma 3.5) -/

section KernelBound

variable {G : Type*} [Group G]

private lemma mem_submonoid_closure_of_symm {S : Set G} (hS : IsSymmetricGeneratingSet S)
    (z : G) : z ∈ Submonoid.closure S := by
  have hcl_sub : (Submonoid.closure S : Set G) = (Subgroup.closure S : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hS.inv_eq, Set.union_self]
  rw [← SetLike.mem_coe, hcl_sub, SetLike.mem_coe, hS.closure_eq_top]
  trivial

private lemma hom_on_subgroup_one {K : Subgroup G} {h : G → ℝ}
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b) : h 1 = 0 := by
  have h1 := hHom 1 K.one_mem 1 K.one_mem; rw [one_mul] at h1; linarith

/-- For a symmetric generating set `S` and `x ≠ 1`, `2 ≤ wordLength S x` holds iff `x ∉ S`. -/
theorem two_le_wordLength_iff_notMem {S : Set G} (hS : IsSymmetricGeneratingSet S)
    {x : G} (hx1 : x ≠ 1) : 2 ≤ wordLength S x ↔ x ∉ S := by
  refine ⟨fun hx2 hxS ↦ by have := wordLength_le_one_of_mem hxS; omega, fun hxS ↦ ?_⟩
  by_contra! hlt
  have hpos := one_le_wordLength_of_ne_one hS.closure_eq_top hx1
  have hlen1 : wordLength S x = 1 := by omega
  rw [wordLength_eq_setWordLength_of_symm hS.inv_eq] at hlen1
  obtain ⟨w, hw, hw_len⟩ :=
    Monoid.exists_isWordOver_length_eq_setWordLength (mem_submonoid_closure_of_symm hS x)
  rw [Monoid.isWordOver_iff] at hw
  obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp (hw_len.trans hlen1)
  rw [List.prod_singleton] at hw
  exact hxS (hw.2 ▸ hw.1 s (List.mem_singleton.mpr rfl))

private lemma eq_one_of_horofunctionAct_cayleyGeodesicLimit_eq {S : Set G}
    (hS : IsSymmetricGeneratingSet S) {K : Subgroup G} {h : G → ℝ}
    (hLip : ∀ u v : G, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ))
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b)
    {x : G} (hxK : x ∈ K) (hx_eq : h x = (wordLength S x : ℝ)) (hx2 : 2 ≤ wordLength S x)
    {g : G} (hgK : g ∈ K) (hg0 : h g = 0)
    (hfix : horofunctionAct g (cayleyGeodesicLimit (S ∪ {x, x⁻¹}) (fun t : ℕ ↦ x ^ t)) =
      cayleyGeodesicLimit (S ∪ {x, x⁻¹}) (fun t : ℕ ↦ x ^ t)) :
    g = 1 := by
  have hx1 : x ≠ 1 := by rintro rfl; simp at hx2
  let m : ℕ := wordLength S x
  let U : Set G := S ∪ {x, x⁻¹}
  have hU : IsSymmetricGeneratingSet U := IsSymmetricGeneratingSet.union_pair hS x
  let γ : ℕ → G := fun t ↦ x ^ t
  let β : ℕ → G := fun t ↦ g * x ^ t
  have hγ : IsInfiniteGeodesic (SimpleGraph.mulCayley U) γ := by
    simpa only [γ, one_mul] using isInfiniteGeodesic_mul_pow_union_pair hS hLip hHom hxK hx1 hx_eq 1
  have hβ : IsInfiniteGeodesic (SimpleGraph.mulCayley U) β :=
    isInfiniteGeodesic_mul_pow_union_pair hS hLip hHom hxK hx1 hx_eq g
  have hlim_eq : cayleyGeodesicLimit U β = cayleyGeodesicLimit U γ :=
    (horofunctionAct_cayleyGeodesicLimit hU.closure_eq_top g hγ).symm.trans hfix
  have htend_γ := tendsto_cayleyBusemannFun_geodesicLimit hU.closure_eq_top hγ
  have htend_β := (tendsto_cayleyBusemannFun_geodesicLimit hU.closure_eq_top hβ).trans
    (by rw [hlim_eq])
  have hfun_γ : (fun t ↦ cayleyBusemannFun U (γ t)) =
      fun t ↦ busemannFun (SimpleGraph.mulCayley U) 1 (γ t) :=
    funext fun t ↦ cayleyBusemannFun_def U (γ t)
  have hfun_β : (fun t ↦ cayleyBusemannFun U (β t)) =
      fun t ↦ busemannFun (SimpleGraph.mulCayley U) 1 (β t) :=
    funext fun t ↦ cayleyBusemannFun_def U (β t)
  have hev_γ := eventually_busemannFun_eq_of_tendsto (hfun_γ ▸ htend_γ)
    ((Set.finite_singleton g).insert (1 : G))
  have hev_β := eventually_busemannFun_eq_of_tendsto (hfun_β ▸ htend_β)
    ((Set.finite_singleton g).insert (1 : G))
  obtain ⟨t, htγ, htβ⟩ := (hev_γ.and hev_β).exists
  have hlenS : t * m ≤ wordLength S (g⁻¹ * x ^ t) := by
    have hd := (le_abs_self _).trans (hLip (γ t) g)
    rw [hom_on_subgroup_pow hHom hxK t, hx_eq, ← Nat.cast_mul, hg0, sub_zero,
      SimpleGraph.dist_comm, dist_mulCayley_eq_wordLength hS.closure_eq_top] at hd
    exact_mod_cast hd
  have hd_γg : t ≤ (SimpleGraph.mulCayley U).dist (γ t) g := by
    have h2 : m * t ≤ m * (SimpleGraph.mulCayley U).dist (γ t) g := by
      rw [mul_comm, SimpleGraph.dist_comm, dist_mulCayley_eq_wordLength hU.closure_eq_top]
      exact hlenS.trans (wordLength_le_mul_wordLength_union_pair hS hx1 (g⁻¹ * x ^ t))
    exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < m)
  have hd_β1 : t ≤ (SimpleGraph.mulCayley U).dist (β t) 1 := by
    have hd := (le_abs_self _).trans (hLip (β t) 1)
    rw [hHom g hgK (x ^ t) (K.pow_mem hxK t), hg0, zero_add, hom_on_subgroup_pow hHom hxK t,
      hx_eq, ← Nat.cast_mul, hom_on_subgroup_one hHom, sub_zero,
      dist_mulCayley_one_right hS.closure_eq_top] at hd
    have h1 : t * m ≤ wordLength S (β t) := by exact_mod_cast hd
    have h2 : m * t ≤ m * (SimpleGraph.mulCayley U).dist (β t) 1 := by
      rw [mul_comm, dist_mulCayley_one_right hU.closure_eq_top]
      exact h1.trans (wordLength_le_mul_wordLength_union_pair hS hx1 (β t))
    exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < m)
  have hd_γ1 : (SimpleGraph.mulCayley U).dist (γ t) 1 = t := by
    simpa only [γ, pow_zero, Nat.sub_zero] using isInfiniteGeodesic_iff.mp hγ (Nat.zero_le t)
  have hd_βg : (SimpleGraph.mulCayley U).dist (β t) g = t := by
    simpa only [β, pow_zero, mul_one,
      Nat.sub_zero] using isInfiniteGeodesic_iff.mp hβ (Nat.zero_le t)
  have hbus_eq :
      busemannFun (SimpleGraph.mulCayley U) 1 (γ t) 1 -
        busemannFun (SimpleGraph.mulCayley U) 1 (γ t) g =
      busemannFun (SimpleGraph.mulCayley U) 1 (β t) 1 -
        busemannFun (SimpleGraph.mulCayley U) 1 (β t) g := by
    rw [htγ 1 (Set.mem_insert 1 _), htγ g (Set.mem_insert_of_mem 1 rfl),
      htβ 1 (Set.mem_insert 1 _), htβ g (Set.mem_insert_of_mem 1 rfl)]
  simp only [busemannFun_apply, sub_sub_sub_cancel_right, hd_γ1, hd_βg] at hbus_eq
  have hlenU : wordLength U (g⁻¹ * x ^ t) = t := by
    rw [← dist_mulCayley_eq_wordLength hU.closure_eq_top, SimpleGraph.dist_comm]
    have hr1 : (t : ℝ) ≤ ((SimpleGraph.mulCayley U).dist (γ t) g : ℝ) := by exact_mod_cast hd_γg
    have hr2 : (t : ℝ) ≤ ((SimpleGraph.mulCayley U).dist (β t) 1 : ℝ) := by exact_mod_cast hd_β1
    exact_mod_cast (by linarith : ((SimpleGraph.mulCayley U).dist (γ t) g : ℝ) = (t : ℝ))
  obtain ⟨k, hk_le, hk_bound, hk_pow⟩ := exists_union_pair_word_decomp hS x (g⁻¹ * x ^ t)
  rw [hlenU] at hk_le hk_bound
  have hk0 : k = 0 := by
    have hcomb : t * m ≤ k + (t - k) * m := hlenS.trans hk_bound
    have hsplit : t * m = (t - k) * m + k * m := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_le, Nat.add_mul]
    have hkm : 2 * k ≤ k * m := by rw [mul_comm]; exact Nat.mul_le_mul_left k hx2
    omega
  obtain ⟨n, hn⟩ := hk_pow hk0
  have hg_zpow : g = x ^ ((t : ℤ) - n) := by
    calc g = (x ^ t) * (g⁻¹ * x ^ t)⁻¹ := by group
      _ = (x ^ (t : ℤ)) * (x ^ n)⁻¹ := by rw [zpow_natCast, hn]
      _ = x ^ ((t : ℤ) - n) := (zpow_sub x (t : ℤ) n).symm
  have htn_zero : (t : ℤ) - n = 0 := by
    have hval := hom_on_subgroup_zpow hHom hxK ((t : ℤ) - n)
    rw [← hg_zpow, hg0, hx_eq] at hval
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact_mod_cast (mul_eq_zero.mp hval.symm).resolve_right hm_ne
  rw [hg_zpow, htn_zero, zpow_zero]

/-- **Sharp repaired kernel cardinality bound**: if `S` is a symmetric generating set of `G`,
`h : G → ℝ` is `1`-Lipschitz on `SimpleGraph.mulCayley S` and restricts to an additive homomorphism
on `K ≤ G`, and `x ∈ K` satisfies `h x = wordLength S x` and `2 ≤ wordLength S x`, then
`{g : G | g ∈ K ∧ h g = 0}.encard ≤ (cayleyBusemannBoundary (S ∪ {x, x⁻¹})).encard`. -/
theorem encard_ker_le_encard_cayleyBusemannBoundary_of_two_le_wordLength {S : Set G}
    (hS : IsSymmetricGeneratingSet S) {K : Subgroup G} {h : G → ℝ}
    (hLip : ∀ u v : G, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ))
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b)
    {x : G} (hxK : x ∈ K) (hx_eq : h x = (wordLength S x : ℝ)) (hx2 : 2 ≤ wordLength S x) :
    {g : G | g ∈ K ∧ h g = 0}.encard ≤
      (cayleyBusemannBoundary (S ∪ {x, x⁻¹})).encard := by
  have hx1 : x ≠ 1 := by rintro rfl; simp at hx2
  let U : Set G := S ∪ {x, x⁻¹}
  have hU : IsSymmetricGeneratingSet U := IsSymmetricGeneratingSet.union_pair hS x
  let γ : ℕ → G := fun t ↦ x ^ t
  have hγ : IsInfiniteGeodesic (SimpleGraph.mulCayley U) γ := by
    simpa only [γ, one_mul] using isInfiniteGeodesic_mul_pow_union_pair hS hLip hHom hxK hx1 hx_eq 1
  let ξ : G → ℝ := cayleyGeodesicLimit U γ
  have hξ_pts : ξ ∈ cayleyBusemannPoints U := by
    dsimp only [ξ]
    rw [cayleyBusemannPoints_def, cayleyGeodesicLimit_def]
    exact geodesicLimit_mem_busemannPoints (IsSymmetricGeneratingSet.connected_mulCayley hU) 1 hγ
  have hξ1 : ξ 1 = 0 := (mem_horofunctionSpace_iff.mp
    (horoboundary_subset_horofunctionSpace (IsSymmetricGeneratingSet.connected_mulCayley hU) 1
      (cayleyHoroboundary_def U ▸
        cayleyGeodesicLimit_mem_cayleyHoroboundary hU.closure_eq_top hγ))).1
  let kerSet : Set G := {g : G | g ∈ K ∧ h g = 0}
  have hinj : Set.InjOn (fun g ↦ horofunctionAct g ξ) kerSet := by
    intro g₁ hg₁ g₂ hg₂ heq
    dsimp only at heq
    have hact : horofunctionAct (g₂⁻¹ * g₁) ξ = ξ := by
      rw [horofunctionAct_mul, heq, ← horofunctionAct_mul, inv_mul_cancel,
        horofunctionAct_one_of_apply_one_eq_zero hξ1]
    have hzero : h (g₂⁻¹ * g₁) = 0 := by
      rw [hHom g₂⁻¹ (K.inv_mem hg₂.1) g₁ hg₁.1, hom_on_subgroup_inv hHom hg₂.1, hg₂.2, hg₁.2]; ring
    exact (inv_mul_eq_one.mp (eq_one_of_horofunctionAct_cayleyGeodesicLimit_eq hS hLip hHom hxK
      hx_eq hx2 (K.mul_mem (K.inv_mem hg₂.1) hg₁.1) hzero hact)).symm
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨g, -, rfl⟩
  exact cayleyBusemannPoints_subset_cayleyBusemannBoundary U
    (horofunctionAct_mem_cayleyBusemannPoints g hξ_pts)

/-- **Unconditional `x ^ 2` kernel cardinality bound**: for any non-identity `x ∈ K` satisfying
`h x = wordLength S x` under the Lipschitz subgroup-homomorphism hypotheses on `(S, K, h)`,
`{g : G | g ∈ K ∧ h g = 0}.encard ≤ (cayleyBusemannBoundary (S ∪ {x ^ 2, (x ^ 2)⁻¹})).encard`. -/
theorem encard_ker_le_encard_cayleyBusemannBoundary_sq {S : Set G}
    (hS : IsSymmetricGeneratingSet S) {K : Subgroup G} {h : G → ℝ}
    (hLip : ∀ u v : G, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ))
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b)
    {x : G} (hxK : x ∈ K) (hx1 : x ≠ 1) (hx_eq : h x = (wordLength S x : ℝ)) :
    {g : G | g ∈ K ∧ h g = 0}.encard ≤
      (cayleyBusemannBoundary (S ∪ {x ^ 2, (x ^ 2)⁻¹})).encard := by
  have hx2_len := wordLength_pow_eq_mul_of_lipschitz_hom hS hLip hHom hxK hx_eq 2
  have hx_pos := one_le_wordLength_of_ne_one hS.closure_eq_top hx1
  have hx2_eq : h (x ^ 2) = (wordLength S (x ^ 2) : ℝ) := by
    rw [hom_on_subgroup_pow hHom hxK 2, hx_eq, hx2_len]; push_cast; ring
  exact encard_ker_le_encard_cayleyBusemannBoundary_of_two_le_wordLength hS hLip hHom
    (K.pow_mem hxK 2) hx2_eq (by omega)

end KernelBound

/-! ### 2. Finite Busemann Boundaries Across Generator Extensions Imply Virtually `ℤ` -/

section VirtuallyZFromFiniteBusemann

variable {G : Type*} [Group G]

/-- If `G` is an infinite group with a finite symmetric generating set `S` such that the Busemann
boundary `cayleyBusemannBoundary (S ∪ {x, x⁻¹})` is finite for every `x : G`, then `G` is
virtually `ℤ`. -/
theorem isVirtuallyZ_of_forall_cayleyBusemannBoundary_finite [Infinite G] {S : Set G}
    (hS : IsSymmetricGeneratingSet S) (hfin : S.Finite)
    (hB : ∀ x : G, (cayleyBusemannBoundary (S ∪ {x, x⁻¹})).Finite) :
    IsVirtuallyZ G := by
  obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr fun (hemp : S = ∅) ↦
    not_isSymmetricGeneratingSet_empty (hemp ▸ hS)
  have hBS_fin : (cayleyBusemannBoundary S).Finite := by
    have hU₀ : S ∪ {s₀, s₀⁻¹} = S :=
      Set.union_eq_self_of_subset_right (Set.pair_subset_iff.mpr ⟨hs₀, hS.inv_mem hs₀⟩)
    exact hU₀ ▸ hB s₀
  let K : Subgroup G := horofunctionPointwiseStabilizer (cayleyBusemannBoundary S)
  have : K.FiniteIndex :=
    finiteIndex_horofunctionPointwiseStabilizer_cayleyBusemannBoundary hS.closure_eq_top hBS_fin
  obtain ⟨h, hh_pts, y, hyK, hy1, hy_eq⟩ :=
    exists_mem_cayleyBusemannPoints_and_apply_eq_neg_wordLength_of_finiteIndex hS hfin K
  have hh_bdy := cayleyBusemannPoints_subset_cayleyBusemannBoundary S hh_pts
  have hh_horo := cayleyBusemannPoints_subset_cayleyHoroboundary hS.closure_eq_top hh_pts
  have hh_space : h ∈ cayleyHorofunctionSpace S := by
    rw [cayleyHorofunctionSpace_def]; rw [cayleyHoroboundary_def] at hh_horo
    exact horoboundary_subset_horofunctionSpace
      (IsSymmetricGeneratingSet.connected_mulCayley hS) 1 hh_horo
  have hh1 : h 1 = 0 := (mem_cayleyHorofunctionSpace_iff.mp hh_space).1
  have hLip := (mem_cayleyHorofunctionSpace_iff.mp hh_space).2
  have hK_stab : K ≤ horofunctionStabilizer h := fun a ha ↦ by
    change a ∈ horofunctionPointwiseStabilizer (cayleyBusemannBoundary S) at ha
    rw [horofunctionPointwiseStabilizer_def] at ha
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha h) hh_bdy
  have hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b :=
    fun a ha b _ ↦ apply_mul_of_mem_horofunctionStabilizer hh1 (hK_stab ha) b
  let x₀ : G := y⁻¹
  have hx₀K : x₀ ∈ K := K.inv_mem hyK
  have hx₀1 : x₀ ≠ 1 := inv_ne_one.mpr hy1
  have hx₀_eq : h x₀ = (wordLength S x₀ : ℝ) := by
    dsimp only [x₀]; rw [hom_on_subgroup_inv hHom hyK, hy_eq, neg_neg, wordLength_inv]
  have hker_fin : {g : G | g ∈ K ∧ h g = 0}.Finite :=
    Set.encard_lt_top_iff.mp
      ((encard_ker_le_encard_cayleyBusemannBoundary_sq hS hLip hHom hx₀K hx₀1 hx₀_eq).trans_lt
        (Set.encard_lt_top_iff.mpr (hB (x₀ ^ 2))))
  let m : ℕ := wordLength S x₀
  have hm_pos : 1 ≤ m := one_le_wordLength_of_ne_one hS.closure_eq_top hx₀1
  let xK : ↥K := ⟨x₀, hx₀K⟩
  let H : Subgroup ↥K := Subgroup.zpowers xK
  have hH_cyc : IsCyclic H :=
    ⟨⟨xK, Subgroup.mem_zpowers xK⟩, fun ⟨u, hu⟩ ↦
      let ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hu; ⟨z, Subtype.ext hz⟩⟩
  have hH_inf : Infinite H := by
    refine Infinite.of_injective
      (fun n : ℕ ↦ (⟨xK ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers xK) n⟩ : ↥H)) ?_
    intro n₁ n₂ heq
    have hg_eq : x₀ ^ n₁ = x₀ ^ n₂ := congrArg (fun u : ↥H ↦ u.1.1) heq
    have hr_eq : (n₁ : ℝ) * (m : ℝ) = (n₂ : ℝ) * (m : ℝ) := by
      have h1 := hom_on_subgroup_pow hHom hx₀K n₁; have h2 := hom_on_subgroup_pow hHom hx₀K n₂
      rw [hx₀_eq] at h1 h2; exact h1.symm.trans ((congrArg h hg_eq).trans h2)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hm_ne hr_eq)
  let S_rem : Set G := ⋃ i ∈ Finset.range m, {g : G | g ∈ K ∧ h g = (i : ℝ)}
  have hS_rem_fin : S_rem.Finite :=
    (Finset.range m).finite_toSet.biUnion fun i _ ↦ by
      by_cases hne : {g : G | g ∈ K ∧ h g = (i : ℝ)}.Nonempty
      · obtain ⟨g₀, hg₀K, hg₀i⟩ := hne
        refine Set.Finite.of_finite_image (f := fun g ↦ g₀⁻¹ * g) (hker_fin.subset ?_)
          (fun _ _ _ _ hmul ↦ mul_left_cancel hmul)
        rintro _ ⟨g, ⟨hgK, hgi⟩, rfl⟩
        refine ⟨K.mul_mem (K.inv_mem hg₀K) hgK, ?_⟩
        rw [hHom g₀⁻¹ (K.inv_mem hg₀K) g hgK, hom_on_subgroup_inv hHom hg₀K, hg₀i, hgi]; ring
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  let T : Set ↥K := {u : ↥K | u.1 ∈ S_rem}
  have : Finite ↥T := (hS_rem_fin.preimage Subtype.coe_injective.injOn).to_subtype
  have : Finite (↥K ⧸ H) := by
    refine Finite.of_surjective (fun t : ↥T ↦ (t.1 : ↥K ⧸ H)) fun q ↦ ?_
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨nk, hnk⟩ := mem_range_intCast_of_mem_horoboundary
      (by rwa [← cayleyHoroboundary_def]) k.1
    let d : ℤ := nk / (m : ℤ)
    let r_int : ℤ := nk % (m : ℤ)
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    have hr_nonneg : 0 ≤ r_int := Int.emod_nonneg nk hm_int_pos.ne'
    have hr_lt : r_int.toNat < m := by
      have hlt : r_int < (m : ℤ) := Int.emod_lt_of_pos nk hm_int_pos
      have h2 := Int.toNat_of_nonneg hr_nonneg
      omega
    let w : ↥K := k * xK ^ (-d)
    have hw_mem : w.1 ∈ S_rem := by
      refine Set.mem_iUnion₂.mpr ⟨r_int.toNat, Finset.mem_range.mpr hr_lt, w.2, ?_⟩
      change h (k.1 * x₀ ^ (-d)) = (r_int.toNat : ℝ)
      rw [hHom k.1 k.2 (x₀ ^ (-d)) (K.zpow_mem hx₀K (-d)), hom_on_subgroup_zpow hHom hx₀K (-d),
        ← hnk, hx₀_eq]
      have hdiv_eq : nk - d * (m : ℤ) = (r_int.toNat : ℤ) := by
        have h1 : r_int + (m : ℤ) * d = nk := Int.emod_add_mul_ediv nk (m : ℤ)
        have h2 : ((r_int.toNat : ℤ)) = r_int := Int.toNat_of_nonneg hr_nonneg
        linarith [mul_comm (m : ℤ) d]
      have hcast := congrArg (Int.cast (R := ℝ)) hdiv_eq
      push_cast at hcast ⊢; linarith
    refine ⟨⟨w, hw_mem⟩, QuotientGroup.eq.mpr ?_⟩
    have hwk : w⁻¹ * k = xK ^ d := by dsimp only [w]; group
    exact hwk ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers xK) d
  have hH_fi : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact (isVirtuallyZ_iff_exists_infinite_isCyclic.mpr ⟨H, hH_fi, hH_cyc, hH_inf⟩).of_finiteIndex

end VirtuallyZFromFiniteBusemann

end Papers.arxiv_2305_02303

end
