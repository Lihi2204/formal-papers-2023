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
public import Papers.arxiv_2305_02303.VirtuallyZ

import PaperLib.GroupTheory.Growth.QuasiIsometry

/-!
# Linear-Growth Graphs and Horoboundary of Virtually `ℤ` Cayley Graphs

Formalization of Proposition 4.1 (`\label{prop:linear growth implies finite Busemann}`) and
Theorem 4.3 (`\label{thm:horofunction are Busemann}`) from Liran Ron-George and Ariel Yadin,
*Groups with finitely many Busemann points* (`arXiv:2305.02303v1`,
`finite_Buseman_boundary-arxiv.tex`).

## Main declarations

- **Spherical lower limit bound and linear-growth finiteness**
  (`\label{prop:linear growth implies finite Busemann}`):
  `Papers.«arxiv-2305.02303».encard_busemannPoints_le_liminf_sphere`,
  `Papers.«arxiv-2305.02303».encard_busemannBoundary_le_liminf_sphere`,
  `Papers.«arxiv-2305.02303».liminf_sphere_lt_top_of_hasLinearGrowth`,
  `Papers.«arxiv-2305.02303».finite_busemannBoundary_of_hasLinearGrowth`.
- **Horofunctions are Busemann points on virtually `ℤ` Cayley graphs**
  (`\label{thm:horofunction are Busemann}`):
  `Papers.«arxiv-2305.02303».hasLinearGrowth_mulCayley_of_isVirtuallyZ`,
  `Papers.«arxiv-2305.02303».finite_cayleyBusemannBoundary_of_isVirtuallyZ`,
  `Papers.«arxiv-2305.02303».cayleyHoroboundary_eq_cayleyBusemannPoints_of_isVirtuallyZ`,
  `Papers.«arxiv-2305.02303».cayleyHoroboundary_eq_cayleyBusemannBoundary_of_isVirtuallyZ`,
  `Papers.«arxiv-2305.02303».finite_cayleyHoroboundary_of_isVirtuallyZ`.

All declarations are proved under standard Lean axioms inside `namespace Papers.«arxiv-2305.02303»`.
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Group Set
open scoped Pointwise Topology

/-! ### 1. Spherical Cardinality Bound and Linear-Growth Graphs (Proposition 4.1) -/

section LinearGrowth

variable {V : Type*}

private lemma exists_unique_mem_sphere_of_isInfiniteGeodesic {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃! x : V, Γ.dist x o = r ∧ ∃ t : ℕ, γ t = x := by
  obtain ⟨t₀, ht₀⟩ := eventually_geodesicLimit_apply_eq_neg_dist hconn o hγ
  let r₀ : ℕ :=
    max (Γ.dist (γ 0) o + t₀) (Finset.sup (Finset.range t₀) fun t ↦ Γ.dist (γ t) o + 1)
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hd_step : ∀ t ≥ t₀, (Γ.dist (γ t) o : ℝ) =
      (Γ.dist (γ t₀) o : ℝ) + ((t - t₀ : ℕ) : ℝ) := by
    intro t ht
    have h1 := ht₀ t ht
    have h2 := ht₀ t₀ le_rfl
    have hsub1 := geodesicLimit_apply_eq_sub hconn o hγ t
    have hsub2 := geodesicLimit_apply_eq_sub hconn o hγ t₀
    rw [Nat.cast_sub ht]; linarith
  have hd_nat : ∀ t ≥ t₀, Γ.dist (γ t) o = Γ.dist (γ t₀) o + (t - t₀) := fun t ht ↦ by
    exact_mod_cast hd_step t ht
  have hd_t0 : Γ.dist (γ t₀) o ≤ r := by
    have htri := hconn.dist_triangle (u := γ t₀) (v := γ 0) (w := o)
    have h0t0 : Γ.dist (γ t₀) (γ 0) = t₀ := by
      simpa using isInfiniteGeodesic_iff.mp hγ (Nat.zero_le t₀)
    have hge : Γ.dist (γ 0) o + t₀ ≤ r := (le_max_left _ _).trans hr
    omega
  let t_star : ℕ := t₀ + (r - Γ.dist (γ t₀) o)
  refine ⟨γ t_star, ⟨?_, t_star, rfl⟩, ?_⟩
  · rw [hd_nat t_star (Nat.le_add_right _ _)]; omega
  · rintro y ⟨hy_dist, t, rfl⟩
    by_cases ht : t < t₀
    · exfalso
      have hsup : Γ.dist (γ t) o + 1 ≤
          Finset.sup (Finset.range t₀) (fun s ↦ Γ.dist (γ s) o + 1) :=
        Finset.le_sup (f := fun s ↦ Γ.dist (γ s) o + 1) (Finset.mem_range.mpr ht)
      have hr_max := (le_max_right _ _).trans hr
      omega
    · push Not at ht
      have hdt := hd_nat t ht
      exact congrArg γ (by omega : t = t_star)

/-- On any connected graph `Γ` with base vertex `o : V`, the extended cardinality of the set of
Busemann points is bounded above by the lower limit of sphere cardinalities:
`(busemannPoints Γ o).encard ≤ liminf_{r → ∞} {x : V | Γ.dist x o = r}.encard`. -/
theorem encard_busemannPoints_le_liminf_sphere {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) :
    (busemannPoints Γ o).encard ≤
      Filter.liminf (fun r : ℕ ↦ {x : V | Γ.dist x o = r}.encard) atTop := by
  have hfinite_bound : ∀ n : ℕ, (n : ℕ∞) ≤ (busemannPoints Γ o).encard →
      (n : ℕ∞) ≤ Filter.liminf (fun r : ℕ ↦ {x : V | Γ.dist x o = r}.encard) atTop := by
    intro n hn
    obtain ⟨F, hF_sub, hF_card⟩ := Set.exists_subset_encard_eq hn
    have hF_fin : F.Finite := Set.encard_lt_top_iff.mp (hF_card ▸ WithTop.coe_lt_top n)
    have : Finite ↥F := hF_fin.to_subtype
    have hcard_F : Nat.card ↥F = n := by
      rw [Nat.card_coe_set_eq]
      exact Nat.cast_injective (R := ℕ∞) (hF_fin.cast_ncard_eq.trans hF_card)
    let e : Fin n ≃ ↥F := (Finite.equivFinOfCardEq hcard_F).symm
    have hex_γ : ∀ i : Fin n, ∃ γ : ℕ → V, IsInfiniteGeodesic Γ γ ∧
        geodesicLimit Γ o γ = (e i).1 := fun i ↦
      (mem_busemannPoints_iff_geodesicLimit hconn).mp (hF_sub (e i).2)
    choose γ hγ hγ_lim using hex_γ
    choose r₁ hr₁ using fun i : Fin n ↦
      exists_unique_mem_sphere_of_isInfiniteGeodesic hconn o (hγ i)
    have hfin_inter : ∀ i j : Fin n, i ≠ j →
        {x : V | (∃ t : ℕ, γ i t = x) ∧ (∃ k : ℕ, γ j k = x)}.Finite := by
      intro i j hij
      by_contra hinf_ij
      have heq := geodesicLimit_eq_of_infinite_inter hconn o (hγ i) (hγ j) hinf_ij
      rw [hγ_lim i, hγ_lim j] at heq
      exact hij (e.injective (Subtype.ext heq))
    have hex_disj : ∀ p : {q : Fin n × Fin n // q.1 ≠ q.2},
        ∃ R : ℕ, ∀ r ≥ R, ∀ x : V, Γ.dist x o = r →
          ¬ ((∃ t : ℕ, γ p.1.1 t = x) ∧ (∃ k : ℕ, γ p.1.2 k = x)) := by
      intro p
      let S_ij := {x : V | (∃ t : ℕ, γ p.1.1 t = x) ∧ (∃ k : ℕ, γ p.1.2 k = x)}
      have hS_fin : S_ij.Finite := hfin_inter p.1.1 p.1.2 p.2
      refine ⟨Finset.sup hS_fin.toFinset (fun x ↦ Γ.dist x o + 1), fun r hr x hxr hmem ↦ ?_⟩
      have hx_le := Finset.le_sup (f := fun y ↦ Γ.dist y o + 1) (hS_fin.mem_toFinset.mpr hmem)
      omega
    choose r₂ hr₂ using hex_disj
    let r₀ : ℕ := max (Finset.sup Finset.univ r₁) (Finset.sup Finset.univ r₂)
    refine Filter.le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨r₀, fun r hr ↦ ?_⟩)
    have hr_1 : ∀ i : Fin n, r₁ i ≤ r := fun i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans ((le_max_left _ _).trans hr)
    choose x hx_mem _ using fun i : Fin n ↦ hr₁ i r (hr_1 i)
    have hinj : Function.Injective x := by
      intro i j hij
      by_contra hne
      have hr_2 : r₂ ⟨(i, j), hne⟩ ≤ r :=
        (Finset.le_sup (Finset.mem_univ _)).trans ((le_max_right _ _).trans hr)
      exact hr₂ ⟨(i, j), hne⟩ r hr_2 (x i) (hx_mem i).1 ⟨(hx_mem i).2, hij ▸ (hx_mem j).2⟩
    have hsub : Set.range x ⊆ {y : V | Γ.dist y o = r} := by
      rintro _ ⟨i, rfl⟩; exact (hx_mem i).1
    have hrange_card : (Set.range x).encard = n := by
      rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact hrange_card ▸ Set.encard_le_encard hsub
  by_cases hfin : (busemannPoints Γ o).Finite
  · rw [← hfin.cast_ncard_eq]
    exact hfinite_bound _ hfin.cast_ncard_eq.le
  · have hinf_card : (busemannPoints Γ o).encard = ⊤ := Set.Infinite.encard_eq hfin
    have hlim_top : Filter.liminf (fun r : ℕ ↦ {x : V | Γ.dist x o = r}.encard) atTop = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hle := hfinite_bound (m + 1) (hinf_card ▸ le_top)
      rw [← hm] at hle
      exact absurd (Nat.cast_le.mp hle) (by omega)
    rw [hlim_top]; exact le_top

/-- On any connected graph `Γ` with base vertex `o : V`, the extended cardinality of the Busemann
boundary `busemannBoundary Γ o` is bounded above by the lower limit of sphere cardinalities:
`(busemannBoundary Γ o).encard ≤ liminf_{r → ∞} {x : V | Γ.dist x o = r}.encard`. -/
theorem encard_busemannBoundary_le_liminf_sphere {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) :
    (busemannBoundary Γ o).encard ≤
      Filter.liminf (fun r : ℕ ↦ {x : V | Γ.dist x o = r}.encard) atTop := by
  by_cases hfin : (busemannPoints Γ o).Finite
  · rw [busemannBoundary_eq_busemannPoints_of_finite hfin]
    exact encard_busemannPoints_le_liminf_sphere hconn o
  · have htop : (busemannPoints Γ o).encard = ⊤ := Set.Infinite.encard_eq hfin
    have hlim_top : Filter.liminf (fun r : ℕ ↦ {x : V | Γ.dist x o = r}.encard) atTop = ⊤ :=
      top_unique (htop ▸ encard_busemannPoints_le_liminf_sphere hconn o)
    rw [hlim_top]; exact le_top

/-- If `Γ` has linear ball growth around `o`, then `liminf_{r → ∞} |S_r| < ∞`. -/
theorem liminf_sphere_lt_top_of_hasLinearGrowth {Γ : SimpleGraph V} {o : V}
    (hlin : HasLinearGrowth Γ o) :
    Filter.liminf (fun r : ℕ ↦ {x : V | Γ.dist x o = r}.encard) atTop < ⊤ := by
  classical
  obtain ⟨C, _, hball⟩ := hasLinearGrowth_iff.mp hlin
  let M : ℕ := ⌈C⌉₊ + 1
  have hfreq : ∃ᶠ r in atTop, {x : V | Γ.dist x o = r}.encard ≤ (M : ℕ∞) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    obtain ⟨R, hR⟩ := eventually_atTop.mp hnot
    let r : ℕ := R * M + R + 1
    let B := (hball r).1.toFinset
    let I : Finset ℕ := Finset.Icc R r
    have hge : ∀ k ∈ I, M ≤ (B.filter fun x ↦ Γ.dist x o = k).card := by
      intro k hk
      obtain ⟨hkR, hkr⟩ := Finset.mem_Icc.mp hk
      have hgt : (M : ℕ∞) < {x : V | Γ.dist x o = k}.encard := not_le.mp (hR k hkR)
      have hcoe_eq : ((B.filter fun x ↦ Γ.dist x o = k : Finset V) : Set V) =
          {x : V | Γ.dist x o = k} := by
        ext x
        simp only [B, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le hkr, h⟩⟩
      rw [← hcoe_eq, Set.encard_coe_eq_coe_finsetCard] at hgt
      exact (Nat.cast_lt.mp hgt).le
    have hsum_le : ∑ k ∈ I, (B.filter fun x ↦ Γ.dist x o = k).card ≤ B.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun x hx ↦ ?_
        obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hxk).1
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun x hxi hxj ↦
          hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
    have hlow : I.card * M ≤ ∑ k ∈ I, (B.filter fun x ↦ Γ.dist x o = k).card := by
      simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hge
    have hcard_I : I.card = R * M + 2 := by
      dsimp only [I, r]; rw [Nat.card_Icc]; omega
    have hcard_B : B.card = {x : V | Γ.dist x o ≤ r}.ncard := by
      dsimp only [B]; rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hrm : (r + 1) * ⌈C⌉₊ < I.card * M := by
      rw [hcard_I]; dsimp only [r, M]; ring_nf; omega
    have h1 : C * ((r : ℝ) + 1) ≤ (((r + 1) * ⌈C⌉₊ : ℕ) : ℝ) := by
      have hC_le : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
      have hr1 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
      calc C * ((r : ℝ) + 1) ≤ (⌈C⌉₊ : ℝ) * ((r : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hC_le hr1
        _ = (((r + 1) * ⌈C⌉₊ : ℕ) : ℝ) := by push_cast; ring
    have h2 : (((r + 1) * ⌈C⌉₊ : ℕ) : ℝ) < ({x : V | Γ.dist x o ≤ r}.ncard : ℝ) := by
      exact_mod_cast hrm.trans_le (hcard_B ▸ hlow.trans hsum_le)
    linarith [(hball r).2]
  exact (Filter.liminf_le_of_frequently_le hfreq (by isBoundedDefault)).trans_lt
    (WithTop.coe_lt_top M)

/-- On any connected graph `Γ` of linear ball growth around `o`, the Busemann boundary
`busemannBoundary Γ o` is finite. -/
theorem finite_busemannBoundary_of_hasLinearGrowth {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {o : V} (hlin : HasLinearGrowth Γ o) :
    (busemannBoundary Γ o).Finite :=
  Set.encard_lt_top_iff.mp
    ((encard_busemannBoundary_le_liminf_sphere hconn o).trans_lt
      (liminf_sphere_lt_top_of_hasLinearGrowth hlin))

end LinearGrowth

/-! ### 2. Horofunctions Are Busemann Points on Virtually `ℤ` Cayley Graphs (Theorem 4.3) -/

section VirtuallyZBusemann

variable {G : Type*} [Group G]

/-- Every Cayley graph of a virtually `ℤ` group with respect to a finite generating set `S` has
linear ball growth (`HasLinearGrowth`). -/
theorem hasLinearGrowth_mulCayley_of_isVirtuallyZ (hVZ : IsVirtuallyZ G) {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) :
    HasLinearGrowth (SimpleGraph.mulCayley S) 1 := by
  classical
  have : Infinite G := hVZ.infinite
  have : IsVirtuallyCyclic G := hVZ.isVirtuallyCyclic
  let Sf : Finset G := hfin.toFinset
  have hSf_coe : (Sf : Set G) = S := hfin.coe_toFinset
  have hSf_gen : Subgroup.closure (Sf : Set G) = ⊤ := hSf_coe ▸ hgen
  have hpow1 : GrowthLe (wordGrowth Sf) (fun n ↦ n ^ 1) := by
    simpa only [pow_one] using
      (growthEquiv_iff.mp (growthEquiv_wordGrowth_of_isVirtuallyCyclic_of_infinite hSf_gen)).1
  obtain ⟨C, hC_pos, hC_bd⟩ := growthLe_pow_iff_exists_const_mul.mp hpow1
  refine hasLinearGrowth_iff.mpr ⟨(C : ℝ), Nat.cast_pos.mpr hC_pos, fun r ↦ ?_⟩
  refine ⟨finite_mulCayley_closedBall hgen hfin r, ?_⟩
  have hset_eq : {x : G | (SimpleGraph.mulCayley S).dist x 1 ≤ r} =
      ((wordBall Sf r : Finset G) : Set G) := by
    ext x
    rw [Set.mem_ofPred_eq, dist_mulCayley_one_right hgen, Finset.mem_coe, mem_wordBall_iff,
      hSf_coe, hgen]
    simp
  have hncard : {x : G | (SimpleGraph.mulCayley S).dist x 1 ≤ r}.ncard = wordGrowth Sf r := by
    rw [hset_eq, Set.ncard_coe_finset, card_wordBall]
  rw [hncard]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [wordGrowth_zero]; push_cast
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_pos
    linarith
  · have h1 := hC_bd r hr_pos
    rw [pow_one] at h1
    have h2 : wordGrowth Sf r ≤ C * (r + 1) := h1.trans (Nat.mul_le_mul_left C (Nat.le_succ r))
    exact_mod_cast h2

/-- Every Cayley graph of a virtually `ℤ` group with respect to a finite generating set `S` has
finite Busemann boundary `cayleyBusemannBoundary S`. -/
theorem finite_cayleyBusemannBoundary_of_isVirtuallyZ (hVZ : IsVirtuallyZ G) {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) :
    (cayleyBusemannBoundary S).Finite := by
  rw [cayleyBusemannBoundary_def]
  exact finite_busemannBoundary_of_hasLinearGrowth (connected_mulCayley_of_closure_eq_top hgen)
    (hasLinearGrowth_mulCayley_of_isVirtuallyZ hVZ hgen hfin)

/-- If `G` is virtually `ℤ` and `S` is any finite symmetric generating set of `G`, then every
horofunction in `cayleyHoroboundary S` is a Busemann point:
`cayleyHoroboundary S = cayleyBusemannPoints S`. -/
theorem cayleyHoroboundary_eq_cayleyBusemannPoints_of_isVirtuallyZ (hVZ : IsVirtuallyZ G)
    {S : Set G} (hS : IsSymmetricGeneratingSet S) (hfin : S.Finite) :
    cayleyHoroboundary S = cayleyBusemannPoints S := by
  have : Infinite G := hVZ.infinite
  have hconn := IsSymmetricGeneratingSet.connected_mulCayley hS
  have hBS_fin := finite_cayleyBusemannBoundary_of_isVirtuallyZ hVZ hS.closure_eq_top hfin
  have hpts_sub_horo : cayleyBusemannPoints S ⊆ cayleyHoroboundary S := by
    rw [cayleyBusemannPoints_def, cayleyHoroboundary_def]
    exact busemannPoints_subset_horoboundary hconn 1
  refine Set.Subset.antisymm (fun h hh ↦ ?_) hpts_sub_horo
  let K : Subgroup G := horofunctionPointwiseStabilizer (cayleyBusemannBoundary S)
  have : K.FiniteIndex :=
    finiteIndex_horofunctionPointwiseStabilizer_cayleyBusemannBoundary hS.closure_eq_top hBS_fin
  obtain ⟨φ, hφ_pts, y, hyK, hy1, hy_eq⟩ :=
    exists_mem_cayleyBusemannPoints_and_apply_eq_neg_wordLength_of_finiteIndex hS hfin K
  have hφ_bdy : φ ∈ cayleyBusemannBoundary S := by
    rw [cayleyBusemannBoundary_def]; rw [cayleyBusemannPoints_def] at hφ_pts
    exact busemannPoints_subset_busemannBoundary (SimpleGraph.mulCayley S) 1 hφ_pts
  have hφ_horo : φ ∈ cayleyHoroboundary S := hpts_sub_horo hφ_pts
  have hφ_space : φ ∈ cayleyHorofunctionSpace S := by
    rw [cayleyHorofunctionSpace_def]; rw [cayleyHoroboundary_def] at hφ_horo
    exact horoboundary_subset_horofunctionSpace hconn 1 hφ_horo
  have hφ1 : φ 1 = 0 := (mem_cayleyHorofunctionSpace_iff.mp hφ_space).1
  have hφ_lip := (mem_cayleyHorofunctionSpace_iff.mp hφ_space).2
  have hK_stab : K ≤ horofunctionStabilizer φ := fun a ha ↦ by
    change a ∈ horofunctionPointwiseStabilizer (cayleyBusemannBoundary S) at ha
    rw [horofunctionPointwiseStabilizer_def] at ha
    exact Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp ha φ) hφ_bdy
  have hφ_hom : ∀ a ∈ K, ∀ b ∈ K, φ (a * b) = φ a + φ b :=
    fun a ha b _ ↦ apply_mul_of_mem_horofunctionStabilizer hφ1 (hK_stab ha) b
  let x : G := y⁻¹
  have hxK : x ∈ K := K.inv_mem hyK
  have hx1 : x ≠ 1 := inv_ne_one.mpr hy1
  have hx_eq : φ x = (wordLength S x : ℝ) := by
    dsimp only [x]
    rw [apply_inv_of_mem_horofunctionStabilizer hφ1 (hK_stab hyK), hy_eq, neg_neg, wordLength_inv]
  obtain ⟨α, hα, hα0, hα_pow⟩ :=
    exists_isInfiniteGeodesic_mul_wordLength_eq_pow hS hφ_lip hφ_hom hxK hx1 hx_eq
  have hnφ_lip : ∀ u v : G, |(-φ) u - (-φ) v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ) := by
    intro u v; simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hφ_lip u v
  have hnφ_hom : ∀ a ∈ K, ∀ b ∈ K, (-φ) (a * b) = (-φ) a + (-φ) b := by
    intro a ha b hb; simp only [Pi.neg_apply, hφ_hom a ha b hb, neg_add]
  have hnφ_y : (-φ) y = (wordLength S y : ℝ) := by
    simp only [Pi.neg_apply, hy_eq, neg_neg]
  obtain ⟨β, hβ, hβ0, hβ_pow⟩ :=
    exists_isInfiniteGeodesic_mul_wordLength_eq_pow hS hnφ_lip hnφ_hom hyK hy1 hnφ_y
  let m : ℕ := wordLength S x
  have hm_pos : 1 ≤ m := by
    by_contra! hlt
    have h0 : wordLength S x = 0 := by omega
    exact hx1 ((wordLength_eq_zero_iff (hS.closure_eq_top ▸ Subgroup.mem_top x)).mp h0)
  let N : Subgroup G := Subgroup.zpowers x
  have : Infinite ↥N := by
    refine Infinite.of_injective
      (fun k : ℕ ↦ (⟨x ^ k, Subgroup.pow_mem _ (Subgroup.mem_zpowers x) k⟩ : ↥N)) fun k₁ k₂ heq ↦ ?_
    have hg_eq : x ^ k₁ = x ^ k₂ := congrArg Subtype.val heq
    have hlen1 := wordLength_pow_eq_mul_of_lipschitz_hom hS hφ_lip hφ_hom hxK hx_eq k₁
    have hlen2 := wordLength_pow_eq_mul_of_lipschitz_hom hS hφ_lip hφ_hom hxK hx_eq k₂
    have hmul : k₁ * m = k₂ * m := hlen1.symm.trans ((congrArg (wordLength S) hg_eq).trans hlen2)
    exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
  have : N.FiniteIndex := hVZ.finiteIndex_of_infinite_subgroup N
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨seq, hseq_tend⟩ := exists_seq_tendsto_of_mem_cayleyHorofunctionClosure
    hS.closure_eq_top hfin (mem_cayleyHoroboundary_iff.mp hh).1
  have hseq_div := tendsto_wordLength_atTop_of_tendsto_cayleyHoroboundary
    hS.closure_eq_top hfin hseq_tend hh
  obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber (fun n : ℕ ↦ (seq n : G ⧸ N))
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective c
  let I : Set ℕ := {n : ℕ | (seq n : G ⧸ N) = (r : G ⧸ N)}
  have hI_inf : I.Infinite := Set.infinite_coe_iff.mp hc_inf
  let I_pos : Set ℕ := {n : ℕ | ∃ k : ℕ, seq n = r * x ^ k}
  let I_neg : Set ℕ := {n : ℕ | ∃ k : ℕ, seq n = r * y ^ k}
  have hI_sub : I ⊆ I_pos ∪ I_neg := by
    intro n hn
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp (Eq.symm hn))
    have hseq_eq : seq n = r * x ^ z := eq_mul_of_inv_mul_eq hz.symm
    cases z with
    | ofNat k => exact Or.inl ⟨k, by simpa using hseq_eq⟩
    | negSucc k =>
      refine Or.inr ⟨k + 1, ?_⟩
      rw [hseq_eq, zpow_negSucc, ← inv_pow]
      have hxy : x⁻¹ = y := by simp [x]
      rw [hxy]
  have hray_eq : ∀ {γ : ℕ → G}, IsInfiniteGeodesic (SimpleGraph.mulCayley S) γ → γ 0 = 1 →
      {n : ℕ | ∃ t : ℕ, seq n = r * γ t}.Infinite →
      h = cayleyGeodesicLimit S (fun t ↦ r * γ t) := by
    intro γ hγ hγ0 hinf_γ
    have hrγ : IsInfiniteGeodesic (SimpleGraph.mulCayley S) (fun t ↦ r * γ t) :=
      isInfiniteGeodesic_mulCayley_mul_left S r hγ
    ext w
    have hfun_seq : (fun n ↦ cayleyBusemannFun S (seq n)) =
        fun n ↦ busemannFun (SimpleGraph.mulCayley S) 1 (seq n) :=
      funext fun n ↦ cayleyBusemannFun_def S (seq n)
    have hfun_ray : (fun t ↦ cayleyBusemannFun S (r * γ t)) =
        fun t ↦ busemannFun (SimpleGraph.mulCayley S) 1 (r * γ t) :=
      funext fun t ↦ cayleyBusemannFun_def S (r * γ t)
    have hev_seq := eventually_busemannFun_eq_of_tendsto (hfun_seq ▸ hseq_tend)
      (Set.finite_singleton w)
    have hev_ray := eventually_busemannFun_eq_of_tendsto
      (hfun_ray ▸ tendsto_cayleyBusemannFun_geodesicLimit hS.closure_eq_top hrγ)
      (Set.finite_singleton w)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_seq
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev_ray
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hseq_div.eventually (eventually_ge_atTop (wordLength S r + T₁)))
    obtain ⟨n, ⟨t, hseq_n⟩, hn_not_lt⟩ :=
      (hinf_γ.sdiff (Finset.range (max N₁ N₂)).finite_toSet).nonempty
    have hn_ge : max N₁ N₂ ≤ n := not_lt.mp fun hlt ↦
      hn_not_lt (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
    have hlen_le : wordLength S (seq n) ≤ wordLength S r + t := by
      rw [hseq_n]
      have ht_len : wordLength S (γ t) = t := by
        rw [← dist_mulCayley_one_right hS.closure_eq_top, ← hγ0]
        simpa using isInfiniteGeodesic_iff.mp hγ (Nat.zero_le t)
      exact (wordLength_mul_le hS.closure_eq_top r (γ t)).trans (by rw [ht_len])
    have ht_ge : T₁ ≤ t := by
      have := hN₂ n ((le_max_right _ _).trans hn_ge); omega
    have h1 := hN₁ n ((le_max_left _ _).trans hn_ge) w rfl
    have h2 := hT₁ t ht_ge w rfl
    exact h1.symm.trans (hseq_n ▸ h2)
  rcases Set.infinite_union.mp (hI_inf.mono hI_sub) with hpos_inf | hneg_inf
  · have hα_inf : {n : ℕ | ∃ t : ℕ, seq n = r * α t}.Infinite := by
      refine Set.Infinite.mono (fun n hn ↦ ?_) hpos_inf
      obtain ⟨k, hk⟩ := hn
      exact ⟨k * m, hk.trans (congrArg (r * ·) (hα_pow k).symm)⟩
    rw [hray_eq hα hα0 hα_inf, cayleyBusemannPoints_def, cayleyGeodesicLimit_def]
    exact geodesicLimit_mem_busemannPoints hconn 1
      (isInfiniteGeodesic_mulCayley_mul_left S r hα)
  · have hβ_inf : {n : ℕ | ∃ t : ℕ, seq n = r * β t}.Infinite := by
      refine Set.Infinite.mono (fun n hn ↦ ?_) hneg_inf
      obtain ⟨k, hk⟩ := hn
      exact ⟨k * wordLength S y, hk.trans (congrArg (r * ·) (hβ_pow k).symm)⟩
    rw [hray_eq hβ hβ0 hβ_inf, cayleyBusemannPoints_def, cayleyGeodesicLimit_def]
    exact geodesicLimit_mem_busemannPoints hconn 1
      (isInfiniteGeodesic_mulCayley_mul_left S r hβ)

/-- If `G` is virtually `ℤ` and `S` is any finite symmetric generating set of `G`, then the
horofunction boundary coincides with the Busemann boundary:
`cayleyHoroboundary S = cayleyBusemannBoundary S`. -/
theorem cayleyHoroboundary_eq_cayleyBusemannBoundary_of_isVirtuallyZ (hVZ : IsVirtuallyZ G)
    {S : Set G} (hS : IsSymmetricGeneratingSet S) (hfin : S.Finite) :
    cayleyHoroboundary S = cayleyBusemannBoundary S := by
  have hBS_fin := finite_cayleyBusemannBoundary_of_isVirtuallyZ hVZ hS.closure_eq_top hfin
  have hpts_fin : (cayleyBusemannPoints S).Finite := cayleyBusemannBoundary_finite_iff.mp hBS_fin
  have hpts_fin' : (busemannPoints (SimpleGraph.mulCayley S) 1).Finite :=
    cayleyBusemannPoints_def S ▸ hpts_fin
  rw [cayleyHoroboundary_eq_cayleyBusemannPoints_of_isVirtuallyZ hVZ hS hfin,
    cayleyBusemannBoundary_def, cayleyBusemannPoints_def]
  exact (busemannBoundary_eq_busemannPoints_of_finite hpts_fin').symm

/-- Every Cayley graph of a virtually `ℤ` group with respect to a finite symmetric generating set
`S` has finite horofunction boundary `cayleyHoroboundary S`. -/
theorem finite_cayleyHoroboundary_of_isVirtuallyZ (hVZ : IsVirtuallyZ G) {S : Set G}
    (hS : IsSymmetricGeneratingSet S) (hfin : S.Finite) :
    (cayleyHoroboundary S).Finite := by
  rw [cayleyHoroboundary_eq_cayleyBusemannBoundary_of_isVirtuallyZ hVZ hS hfin]
  exact finite_cayleyBusemannBoundary_of_isVirtuallyZ hVZ hS.closure_eq_top hfin

end VirtuallyZBusemann

end Papers.arxiv_2305_02303

end
