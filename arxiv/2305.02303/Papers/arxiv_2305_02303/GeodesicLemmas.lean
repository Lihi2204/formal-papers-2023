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

public import Papers.arxiv_2305_02303.CayleyAction
public import PaperLib.Geometry.Group.WordMetric

/-!
# Bi-Infinite Cayley Geodesics, Zero-Horofunction Subgroup, and Lipschitz Geodesic Rays

Geodesic and subgroup lemmas supporting the virtually `ℤ` theorem (`\label{lem:main lem}`,
Lemma 3.1) in Liran Ron-George and Ariel Yadin, *Groups with finitely many Busemann points*
(`arXiv:2305.02303v1`, `finite_Buseman_boundary-arxiv.tex`):

1. Existence of bi-infinite Cayley geodesics and the cardinality lower bound `2 ≤ #∂_b Γ(G, S)`
   for infinite finitely generated groups (`exists_isBiInfiniteCayleyGeodesic`,
   `two_le_encard_cayleyBusemannPoints`, `two_le_encard_cayleyBusemannBoundary`).
2. Boundedness and finiteness of finitely generated subgroups inside the zero-horofunction
   subgroup `F = horofunctionZeroSubgroup hgen`
   (`exists_wordLength_le_of_subset_horofunctionZeroSubgroup`,
   `finite_horofunctionZeroSubgroup_of_fg`).
3. Lemma 3.3 (`\label{lem:exist x}`): existence of a Busemann point `h` and a non-identity element
   `y ∈ K` in any finite-index subgroup `K ≤ G` satisfying `h y = -|y|_S`
   (`exists_mem_cayleyBusemannPoints_and_apply_eq_neg_wordLength_of_finiteIndex`).
4. Lemma 3.4 (`\label{lem:geod from hom}`): `1`-Lipschitz functions additive on a subgroup `K`
   generate infinite geodesic rays along powers `x^t` in both `Γ(G, S ∪ {x, x⁻¹})` and `Γ(G, S)`
   (`wordLength_union_pair_pow_eq`, `isInfiniteGeodesic_mul_pow_union_pair`,
   `exists_isInfiniteGeodesic_mul_wordLength_eq_pow`).

Also provides the word-length positivity helper `one_le_wordLength_of_ne_one` used across
downstream modules.

All declarations live strictly in `namespace Papers.«arxiv-2305.02303»` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Group Set
open scoped Pointwise Topology

/-! ### 1. Bi-Infinite Cayley Geodesics and Cardinality Lower Bounds -/

section BiInfiniteGeodesic

variable {G : Type*} [Group G]

/-- Every Busemann point of `Γ(G, S)` lies in the Busemann boundary `∂_b Γ(G, S)`. -/
theorem cayleyBusemannPoints_subset_cayleyBusemannBoundary (S : Set G) :
    cayleyBusemannPoints S ⊆ cayleyBusemannBoundary S := by
  rw [cayleyBusemannPoints_def, cayleyBusemannBoundary_def]
  exact busemannPoints_subset_busemannBoundary (SimpleGraph.mulCayley S) 1

/-- Every Busemann point of a connected Cayley graph `Γ(G, S)` lies in `∂Γ(G, S)`. -/
theorem cayleyBusemannPoints_subset_cayleyHoroboundary {S : Set G}
    (hgen : Subgroup.closure S = ⊤) :
    cayleyBusemannPoints S ⊆ cayleyHoroboundary S := by
  rw [cayleyBusemannPoints_def, cayleyHoroboundary_def]
  exact busemannPoints_subset_horoboundary (connected_mulCayley_of_closure_eq_top hgen) 1

/-- Symmetric distance evaluation `d_S(γ a, γ b) = (a - b).natAbs` along a bi-infinite geodesic. -/
theorem IsBiInfiniteCayleyGeodesic.dist_eq_natAbs {S : Set G} {γ : ℤ → G}
    (hγ : IsBiInfiniteCayleyGeodesic S γ) (a b : ℤ) :
    (SimpleGraph.mulCayley S).dist (γ a) (γ b) = (a - b).natAbs := by
  rw [isBiInfiniteCayleyGeodesic_iff] at hγ
  rcases le_total b a with hba | hab
  · rw [hγ hba]; omega
  · rw [SimpleGraph.dist_comm, hγ hab]; omega

/-- The forward ray `t ↦ γ t` of a bi-infinite Cayley geodesic is an infinite geodesic. -/
theorem IsBiInfiniteCayleyGeodesic.isInfiniteGeodesic_nat {S : Set G} {γ : ℤ → G}
    (hγ : IsBiInfiniteCayleyGeodesic S γ) :
    IsInfiniteGeodesic (SimpleGraph.mulCayley S) (fun t : ℕ ↦ γ t) := by
  rw [isInfiniteGeodesic_iff]
  intro m k hmk
  rw [isBiInfiniteCayleyGeodesic_iff.mp hγ (Int.ofNat_le.mpr hmk)]
  omega

/-- The backward ray `t ↦ γ (-t)` of a bi-infinite Cayley geodesic is an infinite geodesic. -/
theorem IsBiInfiniteCayleyGeodesic.isInfiniteGeodesic_neg_nat {S : Set G} {γ : ℤ → G}
    (hγ : IsBiInfiniteCayleyGeodesic S γ) :
    IsInfiniteGeodesic (SimpleGraph.mulCayley S) (fun t : ℕ ↦ γ (-(t : ℤ))) := by
  rw [isInfiniteGeodesic_iff]
  intro m k hmk
  rw [SimpleGraph.dist_comm, isBiInfiniteCayleyGeodesic_iff.mp hγ (by omega : -(k : ℤ) ≤ -(m : ℤ))]
  omega

/-- Every infinite group `G` with a finite generating set `S` admits a bi-infinite geodesic
`γ : ℤ → G` in `SimpleGraph.mulCayley S` passing through `γ 0 = 1`. -/
theorem exists_isBiInfiniteCayleyGeodesic [Infinite G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) :
    ∃ γ : ℤ → G, IsBiInfiniteCayleyGeodesic S γ ∧ γ 0 = 1 := by
  obtain ⟨α, hα, -⟩ := exists_cayleyInfiniteGeodesic hgen hfin
  let f : ℕ → ℤ → G := fun n z ↦
    if -(n : ℤ) ≤ z then (α n)⁻¹ * α (((n : ℤ) + z).toNat) else 1
  have hf_len : ∀ (n : ℕ) (z : ℤ), wordLength S (f n z) ≤ z.natAbs := fun n z ↦ by
    dsimp only [f]; split_ifs with hnz
    · rw [← dist_mulCayley_eq_wordLength hgen, hα.dist_eq_natAbs]; omega
    · simp
  let B : ℤ → Type _ := fun z ↦ {g : G // wordLength S g ≤ z.natAbs}
  have hB_fin : ∀ z : ℤ, Finite (B z) := fun z ↦
    (finite_setOf_wordLength_le hgen hfin z.natAbs).to_subtype
  let e : ∀ z : ℤ, B z ≃ Fin (Nat.card (B z)) := fun z ↦ @Finite.equivFin (B z) (hB_fin z)
  let X : Type _ := ∀ z : ℤ, Fin (Nat.card (B z))
  let u : ℕ → X := fun n z ↦ e z ⟨f n z, hf_len n z⟩
  obtain ⟨c, -, hc⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).exists_clusterPt
    (f := atTop.map u) (le_principal_iff.mpr univ_mem)
  let γ : ℤ → G := fun z ↦ ((e z).symm (c z)).1
  have hpair : ∀ (a b : ℤ) (N : ℕ), ∃ n ≥ N, f n a = γ a ∧ f n b = γ b := fun a b N ↦ by
    let U : Set X := ((fun p : X ↦ p a) ⁻¹' {c a}) ∩ ((fun p : X ↦ p b) ⁻¹' {c b})
    have hU : IsOpen U := ((isOpen_discrete ({c a} : Set _)).preimage (continuous_apply a)).inter
      ((isOpen_discrete ({c b} : Set _)).preimage (continuous_apply b))
    obtain ⟨n, hnN, hna, hnb⟩ := frequently_atTop.mp
      (mapClusterPt_iff_frequently.mp hc U (hU.mem_nhds ⟨rfl, rfl⟩)) N
    exact ⟨n, hnN, congrArg Subtype.val (by simpa [u] using congrArg (e a).symm hna),
      congrArg Subtype.val (by simpa [u] using congrArg (e b).symm hnb)⟩
  refine ⟨γ, isBiInfiniteCayleyGeodesic_iff.mpr fun a b hab ↦ ?_, ?_⟩
  · obtain ⟨n, hn, hfa, hfb⟩ := hpair a b (max a.natAbs b.natAbs)
    have hna : -(n : ℤ) ≤ a := by have := (le_max_left _ _).trans hn; omega
    have hnb : -(n : ℤ) ≤ b := by have := (le_max_right _ _).trans hn; omega
    have hfa' : γ a = (α n)⁻¹ * α (((n : ℤ) + a).toNat) := by simp [← hfa, f, hna]
    have hfb' : γ b = (α n)⁻¹ * α (((n : ℤ) + b).toNat) := by simp [← hfb, f, hnb]
    have hle : ((n : ℤ) + a).toNat ≤ ((n : ℤ) + b).toNat := by omega
    rw [hfb', hfa', dist_mulCayley_mul_left, isInfiniteGeodesic_iff.mp hα hle]
    omega
  · obtain ⟨n, -, hf0, -⟩ := hpair 0 0 0
    simp [← hf0, f]

/-- Along any bi-infinite geodesic `γ` in `SimpleGraph.mulCayley S` (`Subgroup.closure S = ⊤`) with
`γ 0 = 1`, the forward and backward rays yield distinct Busemann points. -/
theorem cayleyGeodesicLimit_nat_ne_neg_nat_of_isBiInfiniteCayleyGeodesic {S : Set G}
    (hgen : Subgroup.closure S = ⊤) {γ : ℤ → G} (hγ : IsBiInfiniteCayleyGeodesic S γ)
    (h0 : γ 0 = 1) :
    cayleyGeodesicLimit S (fun t : ℕ ↦ γ t) ≠
      cayleyGeodesicLimit S (fun t : ℕ ↦ γ (-(t : ℤ))) := by
  have hfwd := cayleyGeodesicLimit_apply_eq_neg_of_zero_eq_one hgen hγ.isInfiniteGeodesic_nat h0 1
  have hbwd_tend := tendsto_cayleyBusemannFun_geodesicLimit hgen hγ.isInfiniteGeodesic_neg_nat
  have hbwd_eval : Tendsto (fun t : ℕ ↦ cayleyBusemannFun S (γ (-(t : ℤ))) (γ 1)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun t ↦ ?_
    rw [cayleyBusemannFun_apply, ← h0, hγ.dist_eq_natAbs, hγ.dist_eq_natAbs]
    have h1 : (-(t : ℤ) - 1).natAbs = t + 1 := by omega
    have h2 : (-(t : ℤ) - 0).natAbs = t := by omega
    rw [h1, h2]; push_cast; ring
  have hbwd : cayleyGeodesicLimit S (fun t : ℕ ↦ γ (-(t : ℤ))) (γ 1) = 1 :=
    tendsto_nhds_unique ((continuous_apply (γ 1)).continuousAt.tendsto.comp hbwd_tend) hbwd_eval
  intro heq
  have h1 : (-(1 : ℝ)) = 1 := by
    simpa only [Nat.cast_one] using hfwd.symm.trans ((congrFun heq (γ 1)).trans hbwd)
  linarith

/-- Every Cayley graph of an infinite group with respect to a finite generating set has at least
`2` Busemann points. -/
theorem two_le_encard_cayleyBusemannPoints [Infinite G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) :
    2 ≤ (cayleyBusemannPoints S).encard := by
  obtain ⟨γ, hγ, h0⟩ := exists_isBiInfiniteCayleyGeodesic hgen hfin
  let h₁ := cayleyGeodesicLimit S (fun t : ℕ ↦ γ t)
  let h₂ := cayleyGeodesicLimit S (fun t : ℕ ↦ γ (-(t : ℤ)))
  have hconn := connected_mulCayley_of_closure_eq_top hgen
  have hmem₁ : h₁ ∈ cayleyBusemannPoints S := by
    dsimp only [h₁]
    rw [cayleyBusemannPoints_def, cayleyGeodesicLimit_def]
    exact geodesicLimit_mem_busemannPoints hconn 1 hγ.isInfiniteGeodesic_nat
  have hmem₂ : h₂ ∈ cayleyBusemannPoints S := by
    dsimp only [h₂]
    rw [cayleyBusemannPoints_def, cayleyGeodesicLimit_def]
    exact geodesicLimit_mem_busemannPoints hconn 1 hγ.isInfiniteGeodesic_neg_nat
  have hne : h₁ ≠ h₂ := cayleyGeodesicLimit_nat_ne_neg_nat_of_isBiInfiniteCayleyGeodesic hgen hγ h0
  have hcard : ({h₁, h₂} : Set (G → ℝ)).encard = 2 := by
    rw [Set.encard_insert_of_notMem (by simpa using hne), Set.encard_singleton]; norm_num
  exact hcard ▸ Set.encard_le_encard (Set.pair_subset_iff.mpr ⟨hmem₁, hmem₂⟩)

/-- Every Cayley graph of an infinite group with respect to a finite generating set has Busemann
boundary of extended cardinality at least `2`. -/
theorem two_le_encard_cayleyBusemannBoundary [Infinite G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) :
    2 ≤ (cayleyBusemannBoundary S).encard :=
  (two_le_encard_cayleyBusemannPoints hgen hfin).trans
    (Set.encard_le_encard (cayleyBusemannPoints_subset_cayleyBusemannBoundary S))

/-- Every Cayley graph of an infinite group with respect to a finite generating set has
horofunction boundary of extended cardinality at least `2`. -/
theorem two_le_encard_cayleyHoroboundary [Infinite G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) :
    2 ≤ (cayleyHoroboundary S).encard :=
  (two_le_encard_cayleyBusemannPoints hgen hfin).trans
    (Set.encard_le_encard (cayleyBusemannPoints_subset_cayleyHoroboundary hgen))

end BiInfiniteGeodesic

/-! ### 2. Boundedness and Finiteness of the Zero-Horofunction Subgroup -/

section ZeroHorofunctionSubgroup

variable {G : Type*} [Group G]

private lemma exists_suffix_wordLength_gt_and_mul_inv_le {S B : Set G} {R : ℕ} :
    ∀ {w : List G}, (∀ b ∈ w, b ∈ B) → R < wordLength S w.prod →
      ∃ z : G, ∃ b ∈ B, R < wordLength S z ∧ wordLength S (b⁻¹ * z) ≤ R
  | [], _, hgt => by simp at hgt
  | b :: ws, hw, hgt => by
    by_cases htail : R < wordLength S ws.prod
    · exact exists_suffix_wordLength_gt_and_mul_inv_le
        (fun x hx ↦ hw x (List.mem_cons_of_mem b hx)) htail
    · refine ⟨(b :: ws).prod, b, hw b List.mem_cons_self, hgt, ?_⟩
      rw [List.prod_cons, inv_mul_cancel_left]; exact not_lt.mp htail

/-- Any finite subset `A` of `horofunctionZeroSubgroup hgen` generates a subgroup contained in a
closed word-metric ball of finite radius `r` in `SimpleGraph.mulCayley S`. -/
theorem exists_wordLength_le_of_subset_horofunctionZeroSubgroup {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) {A : Set G}
    (hA : A ⊆ (horofunctionZeroSubgroup hgen : Set G)) (hAfin : A.Finite) :
    ∃ r : ℕ, ∀ g ∈ Subgroup.closure A, wordLength S g ≤ r := by
  by_contra! hnot
  let B : Set G := A ∪ A⁻¹
  have hB_fin : B.Finite := hAfin.union hAfin.inv
  have hB_sub : B ⊆ (horofunctionZeroSubgroup hgen : Set G) := by
    rintro x (hxA | hxinv)
    · exact hA hxA
    · exact inv_inv x ▸ (horofunctionZeroSubgroup hgen).inv_mem (hA (Set.mem_inv.mp hxinv))
  have hstep : ∀ R : ℕ, ∃ z : G, ∃ b ∈ B, R < wordLength S z ∧ wordLength S (b⁻¹ * z) ≤ R := by
    intro R; obtain ⟨g, hgA, hgR⟩ := hnot R
    have hgB : g ∈ Submonoid.closure B := by
      rw [← SetLike.mem_coe, ← Subgroup.closure_toSubmonoid, Subgroup.coe_toSubmonoid]
      exact hgA
    obtain ⟨w, hw⟩ := Monoid.mem_closure_iff_exists_isWordOver.mp hgB
    rw [Monoid.isWordOver_iff] at hw
    exact exists_suffix_wordLength_gt_and_mul_inv_le hw.1 (hw.2.symm ▸ hgR)
  choose z b hb hz_gt hz_le using hstep
  have : Finite ↥B := hB_fin.to_subtype
  obtain ⟨b₀, hb₀_inf⟩ := Finite.exists_infinite_fiber (fun R : ℕ ↦ (⟨b R, hb R⟩ : ↥B))
  let L : Set ℕ := (fun R : ℕ ↦ (⟨b R, hb R⟩ : ↥B)) ⁻¹' {b₀}
  have hL_freq : ∃ᶠ R in atTop, R ∈ L :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb₀_inf)
  have : NeBot (atTop ⊓ 𝓟 L) := frequently_iff_neBot.mp hL_freq
  have hconn := connected_mulCayley_of_closure_eq_top hgen
  have hK_comp : IsCompact (cayleyHorofunctionClosure S) := by
    rw [cayleyHorofunctionClosure_def]; exact isCompact_horofunctionClosure hconn 1
  have hmap_le : (atTop ⊓ 𝓟 L).map (fun R ↦ cayleyBusemannFun S (z R)) ≤
      𝓟 (cayleyHorofunctionClosure S) :=
    tendsto_principal.mpr (Eventually.of_forall fun R ↦ by
      rw [cayleyHorofunctionClosure_def, cayleyBusemannFun_def]
      exact busemannFun_mem_horofunctionClosure (SimpleGraph.mulCayley S) 1 (z R))
  obtain ⟨h, hh_mem, hh_cl⟩ := hK_comp.exists_clusterPt hmap_le
  have hh_horo : h ∈ cayleyHoroboundary S := by
    refine mem_cayleyHoroboundary_iff.mpr ⟨hh_mem, ?_⟩
    rintro ⟨w, rfl⟩
    let r : ℕ := (SimpleGraph.mulCayley S).dist w 1 + 1
    let D : Set G := {y : G | (SimpleGraph.mulCayley S).dist y 1 ≤ r}
    have hD_fin : D.Finite := finite_mulCayley_closedBall hgen hfin r
    let V : Set (G → ℝ) := ⋂ y ∈ D, {f : G → ℝ | |f y - cayleyBusemannFun S w y| < 1}
    have hV_open : IsOpen V := hD_fin.isOpen_biInter fun y _ ↦
      isOpen_lt (continuous_abs.comp ((continuous_apply y).sub continuous_const)) continuous_const
    have hfreqV : ∃ᶠ R in atTop, cayleyBusemannFun S (z R) ∈ V :=
      (mapClusterPt_iff_frequently.mp hh_cl V
        (hV_open.mem_nhds (Set.mem_iInter₂.mpr fun _ _ ↦ by simp))).filter_mono inf_le_left
    obtain ⟨R, hRr, hRV⟩ := frequently_atTop.mp hfreqV r
    have hdist_zR : r ≤ (SimpleGraph.mulCayley S).dist 1 (z R) := by
      rw [dist_mulCayley_one_left hgen]; exact hRr.trans (hz_gt R).le
    obtain ⟨γ, hγ, hγ0, hγz⟩ := exists_isFiniteGeodesic hconn 1 (z R)
    let x : G := γ r
    have hxD : x ∈ D := (by
      simpa only [hγ0, Nat.sub_zero] using
        isFiniteGeodesic_iff.mp hγ (Nat.zero_le r) hdist_zR :
      (SimpleGraph.mulCayley S).dist x 1 = r).le
    have hclose : |cayleyBusemannFun S (z R) x - cayleyBusemannFun S w x| < 1 :=
      Set.mem_iInter₂.mp hRV x hxD
    have hzR_val : cayleyBusemannFun S (z R) x = -(r : ℝ) := by
      have hdx : (SimpleGraph.mulCayley S).dist (z R) x =
          (SimpleGraph.mulCayley S).dist 1 (z R) - r := by
        simpa only [hγz] using isFiniteGeodesic_iff.mp hγ hdist_zR le_rfl
      rw [cayleyBusemannFun_apply, hdx, SimpleGraph.dist_comm (u := z R) (v := 1),
        Nat.cast_sub hdist_zR]; ring
    rw [hzR_val, cayleyBusemannFun_apply] at hclose
    have hr_cast : (r : ℝ) = ((SimpleGraph.mulCayley S).dist w 1 : ℝ) + 1 := by exact_mod_cast rfl
    linarith [(abs_lt.mp hclose).1, Nat.cast_nonneg (α := ℝ) ((SimpleGraph.mulCayley S).dist w x)]
  have hb₀_zero : h b₀.1 = 0 := (mem_horofunctionZeroSubgroup_iff.mp (hB_sub b₀.2)).2 h hh_horo
  have hb₀_le : h b₀.1 ≤ -1 := by
    by_contra! hgt
    let W : Set (G → ℝ) := {f : G → ℝ | -1 < f b₀.1}
    have hfreqW : ∃ᶠ R in atTop ⊓ 𝓟 L, cayleyBusemannFun S (z R) ∈ W :=
      mapClusterPt_iff_frequently.mp hh_cl W
        ((isOpen_lt continuous_const (continuous_apply b₀.1)).mem_nhds hgt)
    obtain ⟨R, hRL, hRW⟩ := (frequently_inf_principal.mp hfreqW).exists
    have hbR : b R = b₀.1 := congrArg Subtype.val hRL
    have hval : cayleyBusemannFun S (z R) b₀.1 ≤ -1 := by
      rw [cayleyBusemannFun_apply, dist_mulCayley_eq_wordLength hgen,
        dist_mulCayley_one_right hgen, ← wordLength_inv, mul_inv_rev, inv_inv, ← hbR]
      have h1 : (wordLength S ((b R)⁻¹ * z R) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hz_le R
      have h2 : (R : ℝ) + 1 ≤ (wordLength S (z R) : ℝ) := by exact_mod_cast hz_gt R
      linarith
    have hRW' : -1 < cayleyBusemannFun S (z R) b₀.1 := hRW
    linarith
  linarith

/-- Any finite subset `A` of `horofunctionZeroSubgroup hgen` generates a finite subgroup of `G`. -/
theorem finite_closure_of_subset_horofunctionZeroSubgroup {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hfin : S.Finite) {A : Set G}
    (hA : A ⊆ (horofunctionZeroSubgroup hgen : Set G)) (hAfin : A.Finite) :
    (Subgroup.closure A : Set G).Finite := by
  obtain ⟨r, hr⟩ := exists_wordLength_le_of_subset_horofunctionZeroSubgroup hgen hfin hA hAfin
  exact (finite_setOf_wordLength_le hgen hfin r).subset fun g hg ↦ hr g hg

/-- If `horofunctionZeroSubgroup hgen` is finitely generated (for a finite generating set `S` of
`G`), then `horofunctionZeroSubgroup hgen` is finite. -/
theorem finite_horofunctionZeroSubgroup_of_fg {S : Set G} (hgen : Subgroup.closure S = ⊤)
    (hfin : S.Finite) (hfg : Group.FG ↥(horofunctionZeroSubgroup hgen)) :
    Finite ↥(horofunctionZeroSubgroup hgen) := by
  obtain ⟨A₀, hA₀_top, hA₀_fin⟩ := Group.fg_iff.mp hfg
  let F := horofunctionZeroSubgroup hgen
  let A : Set G := F.subtype '' A₀
  have hA_sub : A ⊆ (F : Set G) := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hF_sub : (F : Set G) ⊆ Subgroup.closure A := fun g hg ↦ by
    have hmem : (⟨g, hg⟩ : ↥F) ∈ Subgroup.closure A₀ := hA₀_top ▸ Subgroup.mem_top _
    exact (MonoidHom.map_closure F.subtype A₀) ▸ ⟨⟨g, hg⟩, hmem, rfl⟩
  exact ((finite_closure_of_subset_horofunctionZeroSubgroup hgen hfin hA_sub
    (hA₀_fin.image F.subtype)).subset hF_sub).to_subtype

end ZeroHorofunctionSubgroup

/-! ### 3. Horofunction Evaluation on Finite-Index Subgroups (Lemma 3.3) -/

section FiniteIndexEvaluation

variable {G : Type*} [Group G]

/-- In any Cayley graph of an infinite group `G` with respect to a finite symmetric generating set
`S`, for every finite-index subgroup `K ≤ G` there exist a Busemann point
`h ∈ cayleyBusemannPoints S` and a non-identity element `y ∈ K` such that
`h y = -(wordLength S y : ℝ)`. -/
theorem exists_mem_cayleyBusemannPoints_and_apply_eq_neg_wordLength_of_finiteIndex [Infinite G]
    {S : Set G} (hS : IsSymmetricGeneratingSet S) (hfin : S.Finite)
    (K : Subgroup G) [K.FiniteIndex] :
    ∃ h ∈ cayleyBusemannPoints S, ∃ y ∈ K, y ≠ 1 ∧ h y = -(wordLength S y : ℝ) := by
  obtain ⟨γ, hγ, -⟩ := exists_cayleyInfiniteGeodesic hS.closure_eq_top hfin
  have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨c, hc_inf⟩ := Finite.exists_infinite_fiber (fun t : ℕ ↦ (γ t : G ⧸ K))
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective c
  let β : ℕ → G := fun t ↦ r⁻¹ * γ t
  have hβ : IsInfiniteGeodesic (SimpleGraph.mulCayley S) β :=
    isInfiniteGeodesic_mulCayley_mul_left S r⁻¹ hγ
  obtain ⟨t₀, ht₀⟩ := eventually_cayleyGeodesicLimit_apply_eq_neg_wordLength hS.closure_eq_top hβ
  let bad : Set ℕ := (Finset.range t₀ : Set ℕ) ∪ {t : ℕ | β t = 1}
  have hbad_fin : bad.Finite := (Finset.range t₀).finite_toSet.union
    (Set.Subsingleton.finite fun _ ha _ hb ↦ IsInfiniteGeodesic.injective hβ (ha.trans hb.symm))
  obtain ⟨t, ht_coset, ht_not_bad⟩ := ((Set.infinite_coe_iff.mp hc_inf).sdiff hbad_fin).nonempty
  have ht_ge : t₀ ≤ t := not_lt.mp fun hlt ↦
    ht_not_bad (Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)))
  have hh_pts : cayleyGeodesicLimit S β ∈ cayleyBusemannPoints S := by
    rw [cayleyBusemannPoints_def, cayleyGeodesicLimit_def]
    exact geodesicLimit_mem_busemannPoints (IsSymmetricGeneratingSet.connected_mulCayley hS) 1 hβ
  exact ⟨cayleyGeodesicLimit S β, hh_pts, β t, QuotientGroup.eq.mp (Eq.symm ht_coset),
    fun h1 ↦ ht_not_bad (Or.inr h1), ht₀ t ht_ge⟩

/-- In any Cayley graph of an infinite group `G` with respect to a finite symmetric generating set
`S`, for every finite-index subgroup `K ≤ G` there exist `h ∈ cayleyBusemannBoundary S` and
`y ∈ K` with `y ≠ 1` and `h y = -(wordLength S y : ℝ)`. -/
theorem exists_mem_cayleyBusemannBoundary_and_apply_eq_neg_wordLength_of_finiteIndex [Infinite G]
    {S : Set G} (hS : IsSymmetricGeneratingSet S) (hfin : S.Finite)
    (K : Subgroup G) [K.FiniteIndex] :
    ∃ h ∈ cayleyBusemannBoundary S, ∃ y ∈ K, y ≠ 1 ∧ h y = -(wordLength S y : ℝ) := by
  obtain ⟨h, hh, y, hyK, hy1, hyeq⟩ :=
    exists_mem_cayleyBusemannPoints_and_apply_eq_neg_wordLength_of_finiteIndex hS hfin K
  exact ⟨h, cayleyBusemannPoints_subset_cayleyBusemannBoundary S hh, y, hyK, hy1, hyeq⟩

end FiniteIndexEvaluation

/-! ### 4. 1-Lipschitz Subgroup Homomorphisms and Geodesic Rays (Lemma 3.4) -/

section LipschitzHomGeodesics

variable {G : Type*} [Group G]

/-- Every non-identity element `x ≠ 1` of a group generated by `S` has word length at least `1`. -/
theorem one_le_wordLength_of_ne_one {S : Set G} (hgen : Subgroup.closure S = ⊤) {x : G}
    (hx1 : x ≠ 1) : 1 ≤ wordLength S x :=
  Nat.one_le_iff_ne_zero.mpr ((wordLength_eq_zero_iff (hgen ▸ Subgroup.mem_top x)).not.mpr hx1)

private lemma mem_submonoid_closure_of_symm {S : Set G} (hS : IsSymmetricGeneratingSet S)
    (z : G) : z ∈ Submonoid.closure S := by
  have hcl_sub : (Submonoid.closure S : Set G) = (Subgroup.closure S : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hS.inv_eq, Set.union_self]
  rw [← SetLike.mem_coe, hcl_sub, SetLike.mem_coe, hS.closure_eq_top]
  trivial

/-- Adding `{x, x⁻¹}` to a symmetric generating set `S` preserves `IsSymmetricGeneratingSet`. -/
theorem IsSymmetricGeneratingSet.union_pair {S : Set G} (hS : IsSymmetricGeneratingSet S)
    (x : G) : IsSymmetricGeneratingSet (S ∪ {x, x⁻¹}) := by
  rw [isSymmetricGeneratingSet_iff]
  refine ⟨?_, eq_top_iff.mpr (hS.closure_eq_top ▸ Subgroup.closure_mono Set.subset_union_left)⟩
  ext y
  simp only [Set.mem_inv, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (hyS | hyx | hyx')
    · exact Or.inl (hS.inv_eq ▸ Set.mem_inv.mpr hyS)
    · exact Or.inr (Or.inr (inv_eq_iff_eq_inv.mp hyx))
    · exact Or.inr (Or.inl (inv_inj.mp hyx'))
  · rintro (hyS | rfl | rfl)
    · exact Or.inl (hS.inv_mem hyS)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (inv_inv x))

private lemma hom_on_subgroup_one {K : Subgroup G} {h : G → ℝ}
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b) : h 1 = 0 := by
  have h1 := hHom 1 K.one_mem 1 K.one_mem; rw [one_mul] at h1; linarith

/-- Any function `h : G → ℝ` additive on a subgroup `K ≤ G` satisfies `h a⁻¹ = -h a` for all
`a ∈ K`. -/
theorem hom_on_subgroup_inv {K : Subgroup G} {h : G → ℝ}
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b) {a : G} (ha : a ∈ K) :
    h a⁻¹ = -h a := by
  have h1 := hHom a ha a⁻¹ (K.inv_mem ha)
  rw [mul_inv_cancel, hom_on_subgroup_one hHom] at h1; linarith

/-- Any function `h : G → ℝ` additive on a subgroup `K ≤ G` satisfies `h (x ^ t) = t * h x` for all
`x ∈ K` and `t : ℕ`. -/
theorem hom_on_subgroup_pow {K : Subgroup G} {h : G → ℝ}
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b) {x : G} (hx : x ∈ K) (t : ℕ) :
    h (x ^ t) = (t : ℝ) * h x := by
  induction t with
  | zero => simp [hom_on_subgroup_one hHom]
  | succ t ih =>
    rw [pow_succ', hHom x hx (x ^ t) (K.pow_mem hx t), ih, Nat.cast_add, Nat.cast_one]; ring

/-- Any function `h : G → ℝ` additive on a subgroup `K ≤ G` satisfies `h (x ^ z) = z * h x` for all
`x ∈ K` and `z : ℤ`. -/
theorem hom_on_subgroup_zpow {K : Subgroup G} {h : G → ℝ}
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b) {x : G} (hx : x ∈ K) (z : ℤ) :
    h (x ^ z) = (z : ℝ) * h x := by
  cases z with
  | ofNat t =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using
      hom_on_subgroup_pow hHom hx t
  | negSucc t =>
    rw [zpow_negSucc, ← inv_pow, hom_on_subgroup_pow hHom (K.inv_mem hx),
      hom_on_subgroup_inv hHom hx, Int.cast_negSucc]; ring

/-- If `h : G → ℝ` is `1`-Lipschitz on `SimpleGraph.mulCayley S` (`IsSymmetricGeneratingSet S`),
additive on `K ≤ G`, and satisfies `h x = wordLength S x` for `x ∈ K`, then
`wordLength S (x ^ t) = t * wordLength S x` for all `t : ℕ`. -/
theorem wordLength_pow_eq_mul_of_lipschitz_hom {S : Set G} (hS : IsSymmetricGeneratingSet S)
    {K : Subgroup G} {h : G → ℝ}
    (hLip : ∀ u v : G, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ))
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b)
    {x : G} (hxK : x ∈ K) (hx_eq : h x = (wordLength S x : ℝ)) (t : ℕ) :
    wordLength S (x ^ t) = t * wordLength S x := by
  apply le_antisymm
  · induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Nat.succ_mul, add_comm (t * wordLength S x)]
      exact (wordLength_mul_le hS.closure_eq_top x (x ^ t)).trans (Nat.add_le_add_left ih _)
  · have hlow : ((t * wordLength S x : ℕ) : ℝ) ≤ (wordLength S (x ^ t) : ℝ) := by
      have hd := (le_abs_self _).trans (hLip (x ^ t) 1)
      rwa [hom_on_subgroup_pow hHom hxK t, hx_eq, ← Nat.cast_mul, hom_on_subgroup_one hHom,
        sub_zero, dist_mulCayley_one_right hS.closure_eq_top] at hd
    exact_mod_cast hlow

private lemma list_union_pair_bound {S : Set G} (hS : IsSymmetricGeneratingSet S) (x : G) :
    ∀ w : List G, (∀ u ∈ w, u ∈ S ∪ {x, x⁻¹}) →
      ∃ k : ℕ, k ≤ w.length ∧
        wordLength S w.prod ≤ k + (w.length - k) * wordLength S x ∧
        (k = 0 → ∃ m : ℤ, w.prod = x ^ m)
  | [], _ => ⟨0, le_rfl, by simp, fun _ ↦ ⟨0, by simp⟩⟩
  | u :: ws, hw => by
    obtain ⟨k', hk'_le, hk'_len, hk'_pow⟩ := list_union_pair_bound hS x ws
      (fun v hv ↦ hw v (List.mem_cons_of_mem u hv))
    have hu_mem : u ∈ S ∪ {x, x⁻¹} := hw u List.mem_cons_self
    have htri := wordLength_mul_le hS.closure_eq_top u ws.prod
    by_cases hux : u = x ∨ u = x⁻¹
    · refine ⟨k', Nat.le_succ_of_le hk'_le, ?_, fun hk0 ↦ ?_⟩
      · have hu_len : wordLength S u = wordLength S x := by rcases hux with rfl | rfl <;> simp
        rw [List.prod_cons, List.length_cons, Nat.succ_sub hk'_le, Nat.succ_mul]
        calc wordLength S (u * ws.prod)
            ≤ wordLength S x + (k' + (ws.length - k') * wordLength S x) :=
              htri.trans (by rw [hu_len]; exact Nat.add_le_add_left hk'_len _)
          _ = k' + ((ws.length - k') * wordLength S x + wordLength S x) := by ring
      · obtain ⟨m, hm⟩ := hk'_pow hk0; rw [List.prod_cons, hm]
        rcases hux with rfl | rfl
        · exact ⟨1 + m, by rw [zpow_add, zpow_one]⟩
        · exact ⟨-1 + m, by rw [zpow_add, zpow_neg_one]⟩
    · have huS : u ∈ S := hu_mem.elim id (fun hp ↦ absurd (by simpa using hp) hux)
      refine ⟨k' + 1, Nat.succ_le_succ hk'_le, ?_, fun hk0 ↦ by omega⟩
      rw [List.prod_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      calc wordLength S (u * ws.prod)
          ≤ 1 + (k' + (ws.length - k') * wordLength S x) :=
            htri.trans (Nat.add_le_add (wordLength_le_one_of_mem huS) hk'_len)
        _ = (k' + 1) + (ws.length - k') * wordLength S x := by ring

/-- Decomposes any element `z : G` along a minimal word over `S ∪ {x, x⁻¹}` by counting the number
`k` of `S`-letters and bounding `wordLength S z` in terms of `wordLength (S ∪ {x, x⁻¹}) z`. -/
theorem exists_union_pair_word_decomp {S : Set G} (hS : IsSymmetricGeneratingSet S)
    (x z : G) :
    ∃ k : ℕ, k ≤ wordLength (S ∪ {x, x⁻¹}) z ∧
      wordLength S z ≤ k + (wordLength (S ∪ {x, x⁻¹}) z - k) * wordLength S x ∧
      (k = 0 → ∃ m : ℤ, z = x ^ m) := by
  have hU : IsSymmetricGeneratingSet (S ∪ {x, x⁻¹}) := IsSymmetricGeneratingSet.union_pair hS x
  obtain ⟨w, hw, hlen⟩ :=
    Monoid.exists_isWordOver_length_eq_setWordLength (mem_submonoid_closure_of_symm hU z)
  rw [Monoid.isWordOver_iff] at hw
  rw [← wordLength_eq_setWordLength_of_symm hU.inv_eq] at hlen
  obtain ⟨k, hk_le, hk_bound, hk_pow⟩ := list_union_pair_bound hS x w hw.1
  rw [hlen] at hk_le hk_bound; rw [hw.2] at hk_bound hk_pow
  exact ⟨k, hk_le, hk_bound, hk_pow⟩

/-- Comparison inequality `wordLength S z ≤ wordLength S x * wordLength (S ∪ {x, x⁻¹}) z` for any
non-identity element `x ≠ 1`. -/
theorem wordLength_le_mul_wordLength_union_pair {S : Set G}
    (hS : IsSymmetricGeneratingSet S) {x : G} (hx1 : x ≠ 1) (z : G) :
    wordLength S z ≤ wordLength S x * wordLength (S ∪ {x, x⁻¹}) z := by
  have hm_pos := one_le_wordLength_of_ne_one hS.closure_eq_top hx1
  obtain ⟨k, hk_le, hk_bound, -⟩ := exists_union_pair_word_decomp hS x z
  have hk_mul : k ≤ k * wordLength S x := by simpa using Nat.mul_le_mul_left k hm_pos
  calc wordLength S z
      ≤ k + (wordLength (S ∪ {x, x⁻¹}) z - k) * wordLength S x := hk_bound
    _ ≤ k * wordLength S x + (wordLength (S ∪ {x, x⁻¹}) z - k) * wordLength S x :=
        Nat.add_le_add_right hk_mul _
    _ = wordLength S x * wordLength (S ∪ {x, x⁻¹}) z := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hk_le, mul_comm]

/-- Under the Lipschitz subgroup-homomorphism hypotheses on `(S, K, h, x)` with `x ≠ 1`, the word
length of `x ^ t` over `S ∪ {x, x⁻¹}` equals `t` for every `t : ℕ`. -/
theorem wordLength_union_pair_pow_eq {S : Set G} (hS : IsSymmetricGeneratingSet S)
    {K : Subgroup G} {h : G → ℝ}
    (hLip : ∀ u v : G, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ))
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b)
    {x : G} (hxK : x ∈ K) (hx1 : x ≠ 1) (hx_eq : h x = (wordLength S x : ℝ)) (t : ℕ) :
    wordLength (S ∪ {x, x⁻¹}) (x ^ t) = t := by
  let U := S ∪ {x, x⁻¹}
  have hU : IsSymmetricGeneratingSet U := IsSymmetricGeneratingSet.union_pair hS x
  apply le_antisymm
  · induction t with
    | zero => simp
    | succ t ih =>
      have hxU : wordLength U x ≤ 1 := wordLength_le_one_of_mem (Or.inr (Set.mem_insert x _))
      rw [pow_succ', add_comm t 1]
      exact (wordLength_mul_le hU.closure_eq_top x (x ^ t)).trans (Nat.add_le_add hxU ih)
  · have hm_pos : 0 < wordLength S x := one_le_wordLength_of_ne_one hS.closure_eq_top hx1
    have hmul : wordLength S x * t ≤ wordLength S x * wordLength U (x ^ t) := by
      rw [mul_comm, ← wordLength_pow_eq_mul_of_lipschitz_hom hS hLip hHom hxK hx_eq t]
      exact wordLength_le_mul_wordLength_union_pair hS hx1 (x ^ t)
    exact Nat.le_of_mul_le_mul_left hmul hm_pos

/-- Under the Lipschitz subgroup-homomorphism hypotheses on `(S, K, h, x)` with `x ≠ 1`, for every
`g : G` the sequence `t ↦ g * x ^ t` is an infinite geodesic in
`SimpleGraph.mulCayley (S ∪ {x, x⁻¹})`. -/
theorem isInfiniteGeodesic_mul_pow_union_pair {S : Set G} (hS : IsSymmetricGeneratingSet S)
    {K : Subgroup G} {h : G → ℝ}
    (hLip : ∀ u v : G, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ))
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b)
    {x : G} (hxK : x ∈ K) (hx1 : x ≠ 1) (hx_eq : h x = (wordLength S x : ℝ)) (g : G) :
    IsInfiniteGeodesic (SimpleGraph.mulCayley (S ∪ {x, x⁻¹})) (fun t : ℕ ↦ g * x ^ t) := by
  let U := S ∪ {x, x⁻¹}
  refine isInfiniteGeodesic_mulCayley_mul_left U g (isInfiniteGeodesic_iff.mpr ?_)
  intro a b hab
  rw [SimpleGraph.dist_comm,
    dist_mulCayley_eq_wordLength (IsSymmetricGeneratingSet.union_pair hS x).closure_eq_top]
  have hpow : (x ^ a)⁻¹ * x ^ b = x ^ (b - a) := by
    conv_lhs => rw [← Nat.add_sub_of_le hab, pow_add, inv_mul_cancel_left]
  rw [hpow]
  exact wordLength_union_pair_pow_eq hS hLip hHom hxK hx1 hx_eq (b - a)

/-- Under the Lipschitz subgroup-homomorphism hypotheses on `(S, K, h, x)` with `x ≠ 1`, there
exists an infinite geodesic `γ : ℕ → G` in `SimpleGraph.mulCayley S` with `γ 0 = 1` such that
`γ (t * wordLength S x) = x ^ t` for all `t : ℕ`. -/
theorem exists_isInfiniteGeodesic_mul_wordLength_eq_pow {S : Set G}
    (hS : IsSymmetricGeneratingSet S) {K : Subgroup G} {h : G → ℝ}
    (hLip : ∀ u v : G, |h u - h v| ≤ ((SimpleGraph.mulCayley S).dist u v : ℝ))
    (hHom : ∀ a ∈ K, ∀ b ∈ K, h (a * b) = h a + h b)
    {x : G} (hxK : x ∈ K) (hx1 : x ≠ 1) (hx_eq : h x = (wordLength S x : ℝ)) :
    ∃ γ : ℕ → G, IsInfiniteGeodesic (SimpleGraph.mulCayley S) γ ∧ γ 0 = 1 ∧
      ∀ t : ℕ, γ (t * wordLength S x) = x ^ t := by
  let m : ℕ := wordLength S x
  have hm_pos : 0 < m := one_le_wordLength_of_ne_one hS.closure_eq_top hx1
  have hconn := IsSymmetricGeneratingSet.connected_mulCayley hS
  obtain ⟨p, hp, hp0, hpx⟩ := exists_isFiniteGeodesic hconn 1 x
  rw [dist_mulCayley_one_left hS.closure_eq_top x] at hp hpx
  let γ : ℕ → G := fun s ↦ x ^ (s / m) * p (s % m)
  have hγ0 : γ 0 = 1 := by simp [γ, hp0]
  have hγ_mult : ∀ t : ℕ, γ (t * m) = x ^ t := fun t ↦ by
    simp [γ, Nat.mul_div_cancel t hm_pos, hp0]
  have hstep1 : ∀ s : ℕ, (SimpleGraph.mulCayley S).dist (γ (s + 1)) (γ s) ≤ 1 := fun s ↦ by
    let n := s / m; let r := s % m
    have hr_lt : r < m := Nat.mod_lt s hm_pos
    have hs_eq : s = r + m * n := by
      dsimp only [n, r]; rw [add_comm]; exact (Nat.div_add_mod s m).symm
    by_cases hr1 : r + 1 < m
    · have hs1 : s + 1 = (r + 1) + m * n := by omega
      have hdiv1 : (s + 1) / m = n := by
        rw [hs1, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt hr1, zero_add]
      have hmod1 : (s + 1) % m = r + 1 := by
        rw [hs1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
      dsimp only [γ]
      rw [hdiv1, hmod1, dist_mulCayley_mul_left,
        isFiniteGeodesic_iff.mp hp (Nat.le_succ r) hr1.le]; omega
    · have hrm : r + 1 = m := by omega
      have hs1 : s + 1 = m * (n + 1) := by
        calc s + 1 = (r + 1) + m * n := by omega
          _ = m + m * n := by rw [hrm]
          _ = m * (n + 1) := by ring
      have hγs1 : γ (s + 1) = x ^ n * p m := by
        dsimp only [γ]
        rw [hs1, Nat.mul_div_right _ hm_pos, Nat.mul_mod_right, hp0, mul_one, pow_succ, hpx]
      rw [hγs1]; dsimp only [γ]
      rw [dist_mulCayley_mul_left, isFiniteGeodesic_iff.mp hp hr_lt.le le_rfl]; omega
  have hle : ∀ {a b : ℕ}, a ≤ b → (SimpleGraph.mulCayley S).dist (γ b) (γ a) ≤ b - a := by
    intro a b hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have htri := hconn.dist_triangle (u := γ (a + d + 1)) (v := γ (a + d)) (w := γ a)
      have h1 := hstep1 (a + d); have h2 := ih (Nat.le_add_right a d); omega
  refine ⟨γ, isInfiniteGeodesic_iff.mpr fun a b hab ↦ ?_, hγ0, hγ_mult⟩
  have hbm : b ≤ b * m := Nat.le_mul_of_pos_right b hm_pos
  have h0a := hle (Nat.zero_le a); have hab' := hle hab; have hbm' := hle hbm
  have htri1 := hconn.dist_triangle (u := γ (b * m)) (v := γ b) (w := γ 0)
  have htri2 := hconn.dist_triangle (u := γ b) (v := γ a) (w := γ 0)
  have htot : (SimpleGraph.mulCayley S).dist (γ (b * m)) (γ 0) = b * m := by
    rw [hγ_mult b, hγ0, dist_mulCayley_one_right hS.closure_eq_top]
    exact wordLength_pow_eq_mul_of_lipschitz_hom hS hLip hHom hxK hx_eq b
  omega

end LipschitzHomGeodesics

end Papers.arxiv_2305_02303

end
