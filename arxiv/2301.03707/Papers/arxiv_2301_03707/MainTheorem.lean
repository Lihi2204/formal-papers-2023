module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kapovich, Bernhard Leeb, "Domains
   of discontinuity of Lorentzian affine group actions", arXiv:2301.03707,
   https://arxiv.org/abs/2301.03707. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03707.ConvexCocompact
public import Papers.arxiv_2301_03707.LorentzAffine
public import Papers.arxiv_2301_03707.TauMod

/-!
# Main Theorem: Domains of Discontinuity for Convex-Cocompact Lorentzian Affine Actions

This module completes the proof of the main theorem of Michael Kapovich and Bernhard Leeb,
*Domains of discontinuity of Lorentzian affine group actions* (`arXiv:2301.03707v1`), using
standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2301_03707.stdHyperboloidHomeomorph_geodesic`: compatibility of the hyperboloid
  homeomorphism $\mathbb{H}^{d-1} \simeq_t \mathbb{H}(V', q')$ with unit-speed geodesics.
* `Papers.arxiv_2301_03707.stdIsConvexCocompact_iff_oppositeFrame`: equivalence between
  standard convex-cocompactness in $O(1, d - 1)$ and convex-cocompactness in the opposite-frame
  model $O(V', q')$ for $d \ge 2$.
* `Papers.arxiv_2301_03707.OppositeFrame.exists_tauModConvergesTo_ne_L_of_convexCocompact`:
  every injective sequence in a faithfully linearly projected convex-cocompact affine subgroup
  $\Gamma \le G'_L$ admits a $\tau_{\mathrm{mod}}$-convergent subsequence with attracting limit
  point distinct from $L$.
* `Papers.arxiv_2301_03707.OppositeFrame.isTauModRegular_of_convexCocompact`,
  `Papers.arxiv_2301_03707.OppositeFrame.not_mem_tauModLimitSet_of_convexCocompact`,
  `Papers.arxiv_2301_03707.OppositeFrame.tauModLimitSet_subset_quadricAtInfinity_sdiff_singleton`,
  `Papers.arxiv_2301_03707.OppositeFrame.tauModLimitSet_conj_centralDilation`:
  $\tau_{\mathrm{mod}}$-regularity, exclusion of $L$ from $\Lambda_{\tau_{\mathrm{mod}}}(\Gamma)$,
  compactness inside $\mathrm{St}(L) \setminus \{L\}$, and central dilation equivariance.
* `Papers.arxiv_2301_03707.cor_convexCocompact_discontinuity`: proper discontinuity on the open
  complement $\mathrm{F}_1 \setminus \mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$ meeting
  the opposite Schubert cell $L^{\mathrm{opp}}$.
* `Papers.arxiv_2301_03707.thm_main`: existence of a nonempty open $\Gamma$-invariant domain of
  discontinuity $\Omega \subseteq \mathbb{R}^{1, d-1}$ for every $d \ge 1$.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter

/-! ### Part 1: Geodesics and Equivalence of Convex-Cocompactness for $d \ge 2$ -/

/-- The hyperboloid homeomorphism $\mathbb{H}^{d-1} \simeq_t \mathbb{H}(V', q')$ preserves
unit-speed geodesic segments. -/
theorem stdHyperboloidHomeomorph_geodesic (d : ℕ) (hd : 2 ≤ d)
    (x y : StdHyperboloid d) (t : ℝ) (ht0 : 0 ≤ t) (htr : t ≤ stdHypDist d x y) :
    stdHyperboloidHomeomorph d hd (stdHypGeodesic x y t ht0 htr) =
      (stdOppositeFrame (d - 2)).hypGeodesic
        (stdHyperboloidHomeomorph d hd x)
        (stdHyperboloidHomeomorph d hd y)
        t ht0 (by rwa [stdHyperboloidHomeomorph_dist]) := by
  by_cases hxy : x = y
  · subst hxy
    rw [stdHypGeodesic_self, OppositeFrame.hypGeodesic_self]
  · have hxy' : stdHyperboloidHomeomorph d hd x ≠ stdHyperboloidHomeomorph d hd y :=
      fun h ↦ hxy ((stdHyperboloidHomeomorph d hd).injective h)
    ext1
    rw [stdHyperboloidHomeomorph_val, coe_stdHypGeodesic_of_ne hxy,
      OppositeFrame.coe_hypGeodesic_of_ne _ hxy',
      stdHyperboloidHomeomorph_dist, stdHyperboloidHomeomorph_val, stdHyperboloidHomeomorph_val]
    simp only [map_add, map_smul, smul_add]
    rw [smul_comm (stdSheetSign d hd), smul_comm (stdSheetSign d hd)]

private theorem stdIsDiscrete_iff_oppositeFrame (d : ℕ) (hd : 2 ≤ d)
    (Γ₀ : Subgroup (LorentzOrthGroup d)) :
    StdIsDiscreteLorentzSubgroup Γ₀ ↔
      (stdOppositeFrame (d - 2)).IsDiscreteLorentzSubgroup
        (Γ₀.map (stdLorentzOrthIso d hd).toMonoidHom) := by
  let F := stdOppositeFrame (d - 2)
  let h := stdHyperboloidHomeomorph d hd
  let iso := stdLorentzOrthIso d hd
  let e : Γ₀ ≃* Γ₀.map iso.toMonoidHom :=
    Γ₀.equivMapOfInjective iso.toMonoidHom iso.injective
  rw [stdIsDiscreteLorentzSubgroup_iff,
    F.isDiscreteLorentzSubgroup_iff_closedBall_finite _ (h (stdHypOrigin d))]
  have hdist : ∀ A : Γ₀,
      F.hypDist (h (stdHypOrigin d)) (F.hypAct (e A).1 (h (stdHypOrigin d))) =
        stdHypDist d (stdHypOrigin d) (stdHypAct A.1 (stdHypOrigin d)) := by
    intro A
    have hA : (e A).1 = iso A.1 := rfl
    rw [hA, stdHyperboloidHomeomorph_act, stdHyperboloidHomeomorph_dist]
  constructor
  · intro hdisc B
    refine ((hdisc B).image e).subset ?_
    intro B' hB'
    refine ⟨e.symm B', ?_, e.apply_symm_apply B'⟩
    change stdHypDist d (stdHypOrigin d) (stdHypAct (e.symm B').1 (stdHypOrigin d)) ≤ B
    rw [← hdist (e.symm B'), e.apply_symm_apply]
    exact hB'
  · intro hdisc B
    refine ((hdisc B).preimage e.injective.injOn).subset ?_
    intro A hA
    change F.hypDist (h (stdHypOrigin d)) (F.hypAct (e A).1 (h (stdHypOrigin d))) ≤ B
    rw [hdist A]
    exact hA

/-- For $d \ge 2$, convex-cocompactness of $\Gamma_0 \le O(1, d - 1)$ on $\mathbb{H}^{d-1}$ is
equivalent to convex-cocompactness of its image in $O(V', q')$ on $\mathbb{H}(V', q')$. -/
theorem stdIsConvexCocompact_iff_oppositeFrame (d : ℕ) (hd : 2 ≤ d)
    (Γ₀ : Subgroup (LorentzOrthGroup d)) :
    StdIsConvexCocompact d Γ₀ ↔
      (stdOppositeFrame (d - 2)).IsConvexCocompact
        (Γ₀.map (stdLorentzOrthIso d hd).toMonoidHom) := by
  let F := stdOppositeFrame (d - 2)
  let h := stdHyperboloidHomeomorph d hd
  let iso := stdLorentzOrthIso d hd
  let e : Γ₀ ≃* Γ₀.map iso.toMonoidHom :=
    Γ₀.equivMapOfInjective iso.toMonoidHom iso.injective
  rw [stdIsConvexCocompact_iff, OppositeFrame.isConvexCocompact_iff,
    stdIsDiscrete_iff_oppositeFrame d hd Γ₀]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨C, K, hC_ne, hC_cl, hC_conv, hC_inv, hK_comp, hCK⟩
    rw [stdIsGeodesicallyConvex_iff] at hC_conv
    refine ⟨h '' C, h '' K, hC_ne.image h, h.isClosed_image.mpr hC_cl, ?_, ?_,
      hK_comp.image h.continuous, ?_⟩
    · rw [OppositeFrame.isGeodesicallyConvex_iff]
      rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩ t ht0 htr
      have htr' : t ≤ stdHypDist d x y := by rwa [stdHyperboloidHomeomorph_dist] at htr
      rw [← stdHyperboloidHomeomorph_geodesic d hd x y t ht0 htr']
      exact ⟨_, hC_conv x hxC y hyC t ht0 htr', rfl⟩
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨x, hxC, rfl⟩
      rw [MulEquiv.coe_toMonoidHom, stdHyperboloidHomeomorph_act]
      exact ⟨_, hC_inv A hA x hxC, rfl⟩
    · rintro _ ⟨x, hxC, rfl⟩
      rcases mem_iUnion.mp (hCK hxC) with ⟨A, k, hkK, rfl⟩
      refine mem_iUnion.mpr ⟨e A, h k, ⟨k, hkK, rfl⟩, ?_⟩
      exact stdHyperboloidHomeomorph_act d hd A.1 k
  · rintro ⟨C', K', hC'_ne, hC'_cl, hC'_conv, hC'_inv, hK'_comp, hC'K'⟩
    rw [OppositeFrame.isGeodesicallyConvex_iff] at hC'_conv
    refine ⟨h.symm '' C', h.symm '' K', hC'_ne.image h.symm, h.symm.isClosed_image.mpr hC'_cl,
      ?_, ?_, hK'_comp.image h.symm.continuous, ?_⟩
    · rw [stdIsGeodesicallyConvex_iff]
      rintro x hx y hy t ht0 htr
      have hx' : h x ∈ C' := by
        rcases hx with ⟨u, hu, rfl⟩; simpa using hu
      have hy' : h y ∈ C' := by
        rcases hy with ⟨v, hv, rfl⟩; simpa using hv
      have htr' : t ≤ F.hypDist (h x) (h y) := by rwa [stdHyperboloidHomeomorph_dist]
      have hmem : h (stdHypGeodesic x y t ht0 htr) ∈ C' := by
        rw [stdHyperboloidHomeomorph_geodesic d hd x y t ht0 htr]
        exact hC'_conv (h x) hx' (h y) hy' t ht0 htr'
      exact ⟨h (stdHypGeodesic x y t ht0 htr), hmem, h.symm_apply_apply _⟩
    · rintro A hA x hx
      have hx' : h x ∈ C' := by
        rcases hx with ⟨u, hu, rfl⟩; simpa using hu
      have hmem : h (stdHypAct A x) ∈ C' := by
        rw [← stdHyperboloidHomeomorph_act]
        exact hC'_inv (iso A) ⟨A, hA, rfl⟩ (h x) hx'
      exact ⟨h (stdHypAct A x), hmem, h.symm_apply_apply _⟩
    · rintro x ⟨u, huC', rfl⟩
      rcases mem_iUnion.mp (hC'K' huC') with ⟨B, k', hk'K', hBk'⟩
      refine mem_iUnion.mpr ⟨e.symm B, h.symm k', ⟨k', hk'K', rfl⟩, ?_⟩
      apply h.injective
      rw [h.apply_symm_apply, ← stdHyperboloidHomeomorph_act, h.apply_symm_apply]
      have hB : iso (e.symm B).1 = B.1 := congrArg Subtype.val (e.apply_symm_apply B)
      rw [hB, hBk']

/-! ### Part 2: $\tau_{\mathrm{mod}}$-Regularity and Limit Set Bounds -/

namespace OppositeFrame

variable {n : ℕ} (F : OppositeFrame n)

private theorem tendsto_add_one_mul_exp_neg {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k ↦ (r k + 1) * Real.exp (-r k)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 : Tendsto (fun x : ℝ ↦ x ^ 0 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hcomb : Tendsto (fun x : ℝ ↦ (x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
    have hsum := h1.add h0
    simp only [add_zero] at hsum
    refine hsum.congr fun x ↦ ?_
    ring
  exact hcomb.comp hr

private theorem tendsto_add_one_sq_mul_exp_neg {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k ↦ (r k + 1) ^ 2 * Real.exp (-r k)) atTop (𝓝 0) := by
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hcomb : Tendsto (fun x : ℝ ↦ (x + 1) ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
    have hsum := (h2.add (h1.const_mul 2)).add h0
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun x ↦ ?_
    ring
  exact hcomb.comp hr

private theorem tendsto_exp_neg_mul_cosh {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k ↦ Real.exp (-r k) * Real.cosh (r k)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h2r : Tendsto (fun k ↦ 2 * r k) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp hr
  have hexp : Tendsto (fun k ↦ Real.exp (-(2 * r k))) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).comp h2r
  have hlim : Tendsto (fun k ↦ (1 + Real.exp (-(2 * r k))) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    (tendsto_const_nhds.add hexp).div_const 2
  rw [add_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]
  have h1 : -r k + r k = 0 := neg_add_cancel (r k)
  have h2 : -r k + -r k = -(2 * r k) := by ring
  rw [h1, h2, Real.exp_zero]

private theorem tendsto_exp_neg_mul_sinh {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun k ↦ Real.exp (-r k) * Real.sinh (r k)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h2r : Tendsto (fun k ↦ 2 * r k) atTop atTop :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp hr
  have hexp : Tendsto (fun k ↦ Real.exp (-(2 * r k))) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).comp h2r
  have hlim : Tendsto (fun k ↦ (1 - Real.exp (-(2 * r k))) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub hexp).div_const 2
  rw [sub_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [Real.sinh_eq, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
  have h1 : -r k + r k = 0 := neg_add_cancel (r k)
  have h2 : -r k + -r k = -(2 * r k) := by ring
  rw [h1, h2, Real.exp_zero]

private theorem tendsto_zero_of_refNorm_tendsto_zero (x₀ : F.Hyperboloid)
    {u : ℕ → F.lorentzSubspace}
    (hu : Tendsto (fun k ↦ F.refNorm x₀ (u k)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, _, _, hbound⟩ := F.refNorm_equiv_norm x₀
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg (u k)) (fun k ↦ ?_)
    (by simpa using hu.div_const c₁)
  have h1 : c₁ * ‖(u k).1‖ ≤ F.refNorm x₀ (u k) := (hbound (u k)).1
  have hnorm : ‖u k‖ = ‖(u k).1‖ := rfl
  rw [hnorm, le_div_iff₀ hc₁]
  linarith

private theorem isCompact_unitSpacelikeSphere (x₀ : F.Hyperboloid) :
    IsCompact { ξ : F.lorentzSubspace |
      bilinForm n x₀.1.1 ξ.1 = 0 ∧ quadForm n ξ.1 = 1 } := by
  let S : Set F.lorentzSubspace :=
    { ξ : F.lorentzSubspace | bilinForm n x₀.1.1 ξ.1 = 0 ∧ quadForm n ξ.1 = 1 }
  have hclosed : IsClosed S := by
    have h1 : IsClosed { ξ : F.lorentzSubspace | bilinForm n x₀.1.1 ξ.1 = 0 } :=
      isClosed_eq ((continuous_bilinForm n).comp (continuous_const.prodMk continuous_subtype_val))
        continuous_const
    have h2 : IsClosed { ξ : F.lorentzSubspace | quadForm n ξ.1 = 1 } :=
      isClosed_eq ((continuous_quadForm n).comp continuous_subtype_val) continuous_const
    exact h1.inter h2
  obtain ⟨c₁, hc₁, _, _, hbound⟩ := F.refNorm_equiv_norm x₀
  refine (isCompact_closedBall (0 : F.lorentzSubspace) c₁⁻¹).of_isClosed_subset hclosed ?_
  intro ξ ⟨hxo, hq⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have href : F.refNorm x₀ ξ = 1 := by
    have hsq : F.refNorm x₀ ξ ^ 2 = 1 ^ 2 := by
      rw [F.sq_refNorm, F.refNormSq_eq, hxo, hq]; norm_num
    nlinarith [F.refNorm_nonneg x₀ ξ]
  have h1 : c₁ * ‖ξ.1‖ ≤ 1 := href ▸ (hbound ξ).1
  have hnorm : ‖ξ‖ = ‖ξ.1‖ := rfl
  rw [hnorm]
  have hle : ‖ξ.1‖ ≤ 1 / c₁ := (le_div_iff₀' hc₁).mpr h1
  rwa [one_div] at hle

private theorem refNorm_sub_unitDir (x₀ : F.Hyperboloid) {ξ : F.lorentzSubspace}
    (hxo : bilinForm n x₀.1.1 ξ.1 = 0) (hq : quadForm n ξ.1 = 1) :
    F.refNorm x₀ (x₀.1 - ξ) = Real.sqrt 2 := by
  have hsq : F.refNorm x₀ (x₀.1 - ξ) ^ 2 = Real.sqrt 2 ^ 2 := by
    rw [F.sq_refNorm, F.refNormSq_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Submodule.coe_sub, quadForm_sub, x₀.2.1, hq, hxo, map_sub, x₀.bilinForm_self]
    ring
  have hnn1 : 0 ≤ F.refNorm x₀ (x₀.1 - ξ) := F.refNorm_nonneg x₀ _
  have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

private theorem cocycle_decomp_props (x₀ : F.Hyperboloid) {y : F.Hyperboloid}
    (hr : 0 < F.hypDist x₀ y) (v : F.lorentzSubspace) :
    let ξ := F.hypDir x₀ y
    let a := -(1 / 2 : ℝ) * bilinForm n v.1 (x₀.1 - ξ).1
    let b := -(1 / 2 : ℝ) * bilinForm n v.1 (x₀.1 + ξ).1
    let v_perp := v - a • (x₀.1 + ξ) - b • (x₀.1 - ξ)
    bilinForm n x₀.1.1 v_perp.1 = 0 ∧
    bilinForm n ξ.1 v_perp.1 = 0 ∧
    bilinForm n y.1.1 v_perp.1 = 0 ∧
    quadForm n v.1 = -4 * a * b + quadForm n v_perp.1 := by
  intro ξ a b v_perp
  have hxo : bilinForm n x₀.1.1 ξ.1 = 0 := F.bilinForm_left_hypDir x₀ y
  have hox : bilinForm n ξ.1 x₀.1.1 = 0 := by rw [bilinForm_comm, hxo]
  have hqξ : quadForm n ξ.1 = 1 := F.quadForm_hypDir hr
  have hξξ : bilinForm n ξ.1 ξ.1 = 1 := by rwa [← quadForm_apply_eq_bilinForm_self]
  have hxx : bilinForm n x₀.1.1 x₀.1.1 = -1 := x₀.bilinForm_self
  have h_vx : bilinForm n x₀.1.1 v_perp.1 = 0 := by
    dsimp only [v_perp, a, b]
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, map_sub, map_add,
      LinearMap.map_smul, smul_eq_mul, hxx, hxo]
    rw [bilinForm_comm n x₀.1.1 v.1]
    ring
  have h_vξ : bilinForm n ξ.1 v_perp.1 = 0 := by
    dsimp only [v_perp, a, b]
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, map_sub, map_add,
      LinearMap.map_smul, smul_eq_mul, hox, hξξ]
    rw [bilinForm_comm n ξ.1 v.1]
    ring
  have h_vy : bilinForm n y.1.1 v_perp.1 = 0 := by
    have h_vξ' : bilinForm n (F.hypDir x₀ y).1 v_perp.1 = 0 := h_vξ
    rw [F.hyp_eq_cosh_add_sinh_hypDir hr]
    simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, h_vx, h_vξ']
    ring
  have hq : quadForm n v.1 = -4 * a * b + quadForm n v_perp.1 := by
    have hv_eq : v = a • (x₀.1 + ξ) + b • (x₀.1 - ξ) + v_perp := by
      dsimp only [v_perp]; abel
    have hq_p : quadForm n (x₀.1 + ξ).1 = 0 := F.quadForm_add_hypDir hr
    have hq_m : quadForm n (x₀.1 - ξ).1 = 0 := by
      simp only [Submodule.coe_sub, quadForm_sub, x₀.2.1, hqξ, hxo]; ring
    have hpm : bilinForm n (x₀.1 + ξ).1 (x₀.1 - ξ).1 = -2 := by
      simp only [Submodule.coe_add, Submodule.coe_sub, map_add, map_sub,
        LinearMap.add_apply, hxx, hxo, hox, hξξ]; ring
    have hpv : bilinForm n (x₀.1 + ξ).1 v_perp.1 = 0 := by
      simp only [Submodule.coe_add, map_add, LinearMap.add_apply, h_vx, h_vξ]; ring
    have hmv : bilinForm n (x₀.1 - ξ).1 v_perp.1 = 0 := by
      simp only [Submodule.coe_sub, map_sub, LinearMap.sub_apply, h_vx, h_vξ]; ring
    have h1 : (a • (x₀.1 + ξ) + b • (x₀.1 - ξ) + v_perp).1 =
        (a • (x₀.1 + ξ) + b • (x₀.1 - ξ)).1 + v_perp.1 := rfl
    have h2 : (a • (x₀.1 + ξ) + b • (x₀.1 - ξ)).1 =
        a • (x₀.1 + ξ).1 + b • (x₀.1 - ξ).1 := rfl
    rw [hv_eq, h1, quadForm_add, h2, quadForm_add, quadForm_smul, quadForm_smul, hq_p, hq_m]
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smul, LinearMap.smul_apply,
      smul_eq_mul, hpm, hpv, hmv]
    ring
  exact ⟨h_vx, h_vξ, h_vy, hq⟩

private theorem refNorm_vperp_le (x₀ : F.Hyperboloid) {y : F.Hyperboloid}
    (hr : 0 < F.hypDist x₀ y) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (v : F.lorentzSubspace)
    (hB2 : ∀ w : F.lorentzSubspace,
      bilinForm n x₀.1.1 w.1 = 0 → bilinForm n y.1.1 w.1 = 0 → quadForm n w.1 = 1 →
      |bilinForm n v.1 w.1| ≤ C₂ * (F.hypDist x₀ y + 1)) :
    let ξ := F.hypDir x₀ y
    let a := -(1 / 2 : ℝ) * bilinForm n v.1 (x₀.1 - ξ).1
    let b := -(1 / 2 : ℝ) * bilinForm n v.1 (x₀.1 + ξ).1
    let v_perp := v - a • (x₀.1 + ξ) - b • (x₀.1 - ξ)
    F.refNorm x₀ v_perp ≤ C₂ * (F.hypDist x₀ y + 1) := by
  intro ξ a b v_perp
  obtain ⟨h_vx, h_vξ, h_vy, _⟩ := F.cocycle_decomp_props x₀ hr v
  change bilinForm n x₀.1.1 v_perp.1 = 0 at h_vx
  change bilinForm n ξ.1 v_perp.1 = 0 at h_vξ
  change bilinForm n y.1.1 v_perp.1 = 0 at h_vy
  by_cases h0 : v_perp = 0
  · rw [h0, F.refNorm_zero]
    have := F.hypDist_nonneg x₀ y
    nlinarith
  · have hn_pos : 0 < F.refNorm x₀ v_perp :=
      lt_of_le_of_ne (F.refNorm_nonneg x₀ v_perp)
        (Ne.symm (mt (F.refNorm_eq_zero_iff x₀ v_perp).mp h0))
    have hn_ne : F.refNorm x₀ v_perp ≠ 0 := ne_of_gt hn_pos
    have hq_eq : quadForm n v_perp.1 = F.refNorm x₀ v_perp ^ 2 := by
      rw [F.sq_refNorm, F.refNormSq_eq, h_vx]; ring
    let w : F.lorentzSubspace := (F.refNorm x₀ v_perp)⁻¹ • v_perp
    have hwx : bilinForm n x₀.1.1 w.1 = 0 := by
      simp only [w, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul, h_vx, mul_zero]
    have hwy : bilinForm n y.1.1 w.1 = 0 := by
      simp only [w, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul, h_vy, mul_zero]
    have hwq : quadForm n w.1 = 1 := by
      simp only [w, Submodule.coe_smul, quadForm_smul, hq_eq]
      field_simp [hn_ne]
    have hvw : bilinForm n v.1 w.1 = F.refNorm x₀ v_perp := by
      have hv_eq : v = a • (x₀.1 + ξ) + b • (x₀.1 - ξ) + v_perp := by
        dsimp only [v_perp]; abel
      have hpw : bilinForm n (x₀.1 + ξ).1 w.1 = 0 := by
        simp only [w, Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
          LinearMap.map_smul, smul_eq_mul, h_vx, h_vξ, add_zero, mul_zero]
      have hmw : bilinForm n (x₀.1 - ξ).1 w.1 = 0 := by
        simp only [w, Submodule.coe_sub, Submodule.coe_smul, map_sub, LinearMap.sub_apply,
          LinearMap.map_smul, smul_eq_mul, h_vx, h_vξ, sub_self, mul_zero]
      have hvv : bilinForm n v_perp.1 v_perp.1 = F.refNorm x₀ v_perp ^ 2 := by
        rw [← quadForm_apply_eq_bilinForm_self, hq_eq]
      have h1 : (a • (x₀.1 + ξ) + b • (x₀.1 - ξ) + v_perp).1 =
          a • (x₀.1 + ξ).1 + b • (x₀.1 - ξ).1 + v_perp.1 := rfl
      rw [hv_eq, h1]
      simp only [map_add, LinearMap.add_apply, LinearMap.map_smul, LinearMap.smul_apply,
        smul_eq_mul, hpw, hmw]
      simp only [w, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul, hvv]
      field_simp [hn_ne]
      ring
    have hbd := hB2 w hwx hwy hwq
    rw [hvw, abs_of_pos hn_pos] at hbd
    exact hbd

private theorem lorentzOrth_apply_hypDir_inv (x₀ : F.Hyperboloid)
    (A : F.LorentzOrthogonalGroup) (hr : 0 < F.hypDist x₀ (F.hypAct A x₀)) :
    let y := F.hypAct A x₀
    let z := F.hypAct A⁻¹ x₀
    let r := F.hypDist x₀ y
    let ε := F.timeSign A
    A.1 (F.hypDir x₀ z) = -ε • (Real.sinh r • x₀.1 + Real.cosh r • F.hypDir x₀ y) := by
  intro y z r ε
  have hrz : F.hypDist x₀ z = r := by
    change F.hypDist x₀ (F.hypAct A⁻¹ x₀) = F.hypDist x₀ (F.hypAct A x₀)
    rw [← F.hypDist_hypAct A x₀ (F.hypAct A⁻¹ x₀), F.hypAct_hypAct_inv, F.hypDist_comm]
  have hε2 : ε ^ 2 = 1 := F.timeSign_sq A
  have hε_inv : F.timeSign A⁻¹ = ε := F.timeSign_inv A
  have hAx0 : A.1 x₀.1 = ε • y.1 := by
    have hy : y.1 = ε • A.1 x₀.1 := F.coe_hypAct A x₀
    rw [hy, smul_smul]
    have : ε * ε = 1 := by nlinarith
    rw [this, one_smul]
  have hAz : A.1 z.1 = ε • x₀.1 := by
    have hz : z.1 = ε • A⁻¹.1 x₀.1 := by rw [← hε_inv]; exact F.coe_hypAct A⁻¹ x₀
    rw [hz, map_smul]
    have hAA : A.1 (A⁻¹.1 x₀.1) = x₀.1 := A.1.apply_symm_apply x₀.1
    rw [hAA]
  have hz_exp : z.1 = Real.cosh r • x₀.1 + Real.sinh r • F.hypDir x₀ z := by
    rw [← hrz]; exact F.hyp_eq_cosh_add_sinh_hypDir (hrz.symm ▸ hr)
  have hy_exp : y.1 = Real.cosh r • x₀.1 + Real.sinh r • F.hypDir x₀ y :=
    F.hyp_eq_cosh_add_sinh_hypDir hr
  have hsr_ne : Real.sinh r ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr)
  have h1 : Real.sinh r • A.1 (F.hypDir x₀ z) =
      Real.sinh r • (-ε • (Real.sinh r • x₀.1 + Real.cosh r • F.hypDir x₀ y)) := by
    have hstep : Real.cosh r • A.1 x₀.1 + Real.sinh r • A.1 (F.hypDir x₀ z) = ε • x₀.1 := by
      rw [← map_smul, ← map_smul, ← map_add, ← hz_exp, hAz]
    have hsub : Real.sinh r • A.1 (F.hypDir x₀ z) = ε • x₀.1 - Real.cosh r • A.1 x₀.1 :=
      eq_sub_of_add_eq' hstep
    rw [hsub, hAx0, hy_exp]
    have hid : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    ext1
    simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul,
      sub_eq_add_neg, neg_add, ← neg_smul]
    have hc1 : ε + -(Real.cosh r * (ε * Real.cosh r)) = Real.sinh r * (-ε * Real.sinh r) := by
      linear_combination -ε * hid
    have hc2 : -(Real.cosh r * (ε * Real.sinh r)) = Real.sinh r * (-ε * Real.cosh r) := by
      ring
    rw [← add_assoc, ← add_smul, hc1, hc2]
  exact smul_right_injective F.lorentzSubspace hsr_ne h1

private theorem tendsto_exp_neg_smul_lorentzOrth (x₀ : F.Hyperboloid)
    {A : ℕ → F.LorentzOrthogonalGroup} {ε₀ : ℝ} {ξ_p₀ ξ_m₀ : F.lorentzSubspace}
    (hr_pos : ∀ k, 0 < F.hypDist x₀ (F.hypAct (A k) x₀))
    (hr_top : Tendsto (fun k ↦ F.hypDist x₀ (F.hypAct (A k) x₀)) atTop atTop)
    (hε : ∀ k, F.timeSign (A k) = ε₀)
    (hξp : Tendsto (fun k ↦ F.hypDir x₀ (F.hypAct (A k) x₀)) atTop (𝓝 ξ_p₀))
    (hξm : Tendsto (fun k ↦ F.hypDir x₀ (F.hypAct (A k)⁻¹ x₀)) atTop (𝓝 ξ_m₀))
    (w : F.lorentzSubspace) :
    Tendsto (fun k ↦ Real.exp (-F.hypDist x₀ (F.hypAct (A k) x₀)) • (A k).1 w) atTop
      (𝓝 ((-(ε₀ / 2) * bilinForm n (x₀.1 + ξ_m₀).1 w.1) • (x₀.1 + ξ_p₀))) := by
  let r : ℕ → ℝ := fun k ↦ F.hypDist x₀ (F.hypAct (A k) x₀)
  let ξp : ℕ → F.lorentzSubspace := fun k ↦ F.hypDir x₀ (F.hypAct (A k) x₀)
  let ξm : ℕ → F.lorentzSubspace := fun k ↦ F.hypDir x₀ (F.hypAct (A k)⁻¹ x₀)
  let w_perp : ℕ → F.lorentzSubspace :=
    fun k ↦ w + bilinForm n x₀.1.1 w.1 • x₀.1 - bilinForm n (ξm k).1 w.1 • ξm k
  have hrz : ∀ k, F.hypDist x₀ (F.hypAct (A k)⁻¹ x₀) = r k := fun k ↦ by
    dsimp only [r]
    rw [← F.hypDist_hypAct (A k) x₀ (F.hypAct (A k)⁻¹ x₀), F.hypAct_hypAct_inv, F.hypDist_comm]
  have hAx0 : ∀ k, (A k).1 x₀.1 = ε₀ • (Real.cosh (r k) • x₀.1 + Real.sinh (r k) • ξp k) := by
    intro k
    have hε2 : ε₀ ^ 2 = 1 := by rw [← hε k]; exact F.timeSign_sq (A k)
    have hy : (F.hypAct (A k) x₀).1 = ε₀ • (A k).1 x₀.1 := by
      rw [← hε k]; exact F.coe_hypAct (A k) x₀
    rw [← F.hyp_eq_cosh_add_sinh_hypDir (hr_pos k), hy, smul_smul]
    have : ε₀ * ε₀ = 1 := by nlinarith
    rw [this, one_smul]
  have hAξm : ∀ k, (A k).1 (ξm k) = -ε₀ • (Real.sinh (r k) • x₀.1 + Real.cosh (r k) • ξp k) := by
    intro k
    have h := F.lorentzOrth_apply_hypDir_inv x₀ (A k) (hr_pos k)
    rw [hε k] at h
    exact h
  have hw_decomp : ∀ k, (A k).1 w =
      (-bilinForm n x₀.1.1 w.1) • (A k).1 x₀.1 +
      bilinForm n (ξm k).1 w.1 • (A k).1 (ξm k) + (A k).1 (w_perp k) := by
    intro k
    have hw : w = (-bilinForm n x₀.1.1 w.1) • x₀.1 +
        bilinForm n (ξm k).1 w.1 • ξm k + w_perp k := by
      dsimp only [w_perp]; simp only [neg_smul]; abel
    conv_lhs => rw [hw]
    simp only [map_add, map_smul]
  have hperp_zero : Tendsto (fun k ↦ Real.exp (-r k) • (A k).1 (w_perp k)) atTop (𝓝 0) := by
    apply F.tendsto_zero_of_refNorm_tendsto_zero x₀
    have hexp_w : Tendsto (fun k ↦ Real.exp (-r k) * F.refNorm x₀ w) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero).comp hr_top).mul_const (F.refNorm x₀ w)
    refine squeeze_zero (fun k ↦ F.refNorm_nonneg x₀ _) (fun k ↦ ?_) hexp_w
    rw [F.refNorm_smul, abs_of_pos (Real.exp_pos _), F.refNorm_lorentzOrth_eq]
    have hrz_pos : 0 < F.hypDist x₀ (F.hypAct (A k)⁻¹ x₀) := by rw [hrz k]; exact hr_pos k
    have hxo : bilinForm n x₀.1.1 (ξm k).1 = 0 := F.bilinForm_left_hypDir x₀ _
    have hox : bilinForm n (ξm k).1 x₀.1.1 = 0 := by rw [bilinForm_comm, hxo]
    have hqξ : quadForm n (ξm k).1 = 1 := F.quadForm_hypDir hrz_pos
    have hξξ : bilinForm n (ξm k).1 (ξm k).1 = 1 := by rwa [← quadForm_apply_eq_bilinForm_self]
    have hwx : bilinForm n x₀.1.1 (w_perp k).1 = 0 := by
      dsimp only [w_perp]
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, map_sub, map_add,
        LinearMap.map_smul, smul_eq_mul, x₀.bilinForm_self, hxo]
      ring
    have hwξ : bilinForm n (ξm k).1 (w_perp k).1 = 0 := by
      dsimp only [w_perp]
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, map_sub, map_add,
        LinearMap.map_smul, smul_eq_mul, hox, hξξ]
      ring
    have hwz : bilinForm n (F.hypAct (A k)⁻¹ x₀).1.1 (w_perp k).1 = 0 := by
      have hwξ' : bilinForm n (F.hypDir x₀ (F.hypAct (A k)⁻¹ x₀)).1 (w_perp k).1 = 0 := hwξ
      rw [F.hyp_eq_cosh_add_sinh_hypDir hrz_pos]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hwx, hwξ']
      ring
    have hle : F.refNorm (F.hypAct (A k)⁻¹ x₀) (w_perp k) ≤ F.refNorm x₀ w := by
      have hsq_le : F.refNorm (F.hypAct (A k)⁻¹ x₀) (w_perp k) ^ 2 ≤ F.refNorm x₀ w ^ 2 := by
        rw [F.sq_refNorm, F.sq_refNorm, F.refNormSq_eq, F.refNormSq_eq, hwz]
        have hq_wp : quadForm n (w_perp k).1 =
            quadForm n w.1 + (bilinForm n x₀.1.1 w.1) ^ 2 - (bilinForm n (ξm k).1 w.1) ^ 2 := by
          dsimp only [w_perp]
          simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, quadForm_sub,
            quadForm_add, quadForm_smul, x₀.2.1, hqξ, map_add, LinearMap.add_apply,
            LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hxo]
          rw [bilinForm_comm n w.1 x₀.1.1, bilinForm_comm n w.1 (ξm k).1]
          ring
        rw [hq_wp]
        nlinarith [sq_nonneg (bilinForm n x₀.1.1 w.1), sq_nonneg (bilinForm n (ξm k).1 w.1)]
      nlinarith [F.refNorm_nonneg (F.hypAct (A k)⁻¹ x₀) (w_perp k), F.refNorm_nonneg x₀ w]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hcosh := tendsto_exp_neg_mul_cosh hr_top
  have hsinh := tendsto_exp_neg_mul_sinh hr_top
  have h1 : Tendsto (fun k ↦ Real.exp (-r k) • (A k).1 x₀.1) atTop
      (𝓝 ((ε₀ / 2) • (x₀.1 + ξ_p₀))) := by
    have hlim : Tendsto (fun k ↦
        (ε₀ * (Real.exp (-r k) * Real.cosh (r k))) • x₀.1 +
        (ε₀ * (Real.exp (-r k) * Real.sinh (r k))) • ξp k) atTop
        (𝓝 ((ε₀ * (1 / 2 : ℝ)) • x₀.1 + (ε₀ * (1 / 2 : ℝ)) • ξ_p₀)) :=
      ((hcosh.const_mul ε₀).smul tendsto_const_nhds).add ((hsinh.const_mul ε₀).smul hξp)
    have hEq : (ε₀ * (1 / 2 : ℝ)) • x₀.1 + (ε₀ * (1 / 2 : ℝ)) • ξ_p₀ =
        (ε₀ / 2) • (x₀.1 + ξ_p₀) := by
      rw [smul_add]; ring_nf
    rw [hEq] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [hAx0 k, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have h2 : Tendsto (fun k ↦ Real.exp (-r k) • (A k).1 (ξm k)) atTop
      (𝓝 ((-(ε₀ / 2)) • (x₀.1 + ξ_p₀))) := by
    have hlim : Tendsto (fun k ↦
        (-ε₀ * (Real.exp (-r k) * Real.sinh (r k))) • x₀.1 +
        (-ε₀ * (Real.exp (-r k) * Real.cosh (r k))) • ξp k) atTop
        (𝓝 ((-ε₀ * (1 / 2 : ℝ)) • x₀.1 + (-ε₀ * (1 / 2 : ℝ)) • ξ_p₀)) :=
      ((hsinh.const_mul (-ε₀)).smul tendsto_const_nhds).add ((hcosh.const_mul (-ε₀)).smul hξp)
    have hEq : (-ε₀ * (1 / 2 : ℝ)) • x₀.1 + (-ε₀ * (1 / 2 : ℝ)) • ξ_p₀ =
        (-(ε₀ / 2)) • (x₀.1 + ξ_p₀) := by
      rw [smul_add]; ring_nf
    rw [hEq] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [hAξm k, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hbil_m : Tendsto (fun k ↦ bilinForm n (ξm k).1 w.1) atTop (𝓝 (bilinForm n ξ_m₀.1 w.1)) :=
    ((continuous_bilinForm n).comp (continuous_subtype_val.prodMk continuous_const)).tendsto ξ_m₀
      |>.comp hξm
  have htot := ((tendsto_const_nhds (x := -bilinForm n x₀.1.1 w.1)).smul h1).add
    (hbil_m.smul h2) |>.add hperp_zero
  have htarget : (-bilinForm n x₀.1.1 w.1) • ((ε₀ / 2) • (x₀.1 + ξ_p₀)) +
      bilinForm n ξ_m₀.1 w.1 • (-(ε₀ / 2)) • (x₀.1 + ξ_p₀) + 0 =
      (-(ε₀ / 2) * bilinForm n (x₀.1 + ξ_m₀).1 w.1) • (x₀.1 + ξ_p₀) := by
    rw [add_zero, smul_smul, smul_smul, ← add_smul]
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
    congr 1
    ring
  rw [htarget] at htot
  refine htot.congr fun k ↦ ?_
  rw [hw_decomp k, smul_add, smul_add, smul_comm (Real.exp (-r k)), smul_comm (Real.exp (-r k))]

private theorem horoball_apply_decomp (g : F.HoroballStabilizer) (u : AmbientSpace n) :
    let A := F.horoballLinearProj g
    let v := F.horoballTranslPart g
    let α := bilinForm n F.f u
    let β := bilinForm n F.e u
    let w := F.projLorentz u
    g.1.1 u =
      (α + β * (-(1 / 2 : ℝ) * quadForm n v.1) - bilinForm n (A⁻¹.1 v).1 w.1) • F.e +
      β • F.f + (β • v + A.1 w).1 := by
  intro A v α β w
  have hdec := F.horoballStabilizer_decomp g
  have h1 : g.1.1 u = F.shearLinearMap v ((F.liftLorentzOrthogonal A).1 u) := by
    rw [hdec]
    change (F.shearOrth v).1 ((F.liftLorentzOrthogonal A).1 u) = _
    rw [F.shearOrth_apply]
  rw [h1, F.liftLorentzOrthogonal_apply]
  have hbil : bilinForm n v.1 (A.1 w).1 = bilinForm n (A⁻¹.1 v).1 w.1 := by
    have hA := F.isLorentzOrthogonal_of_mem A
    have h := IsLorentzOrthogonal.bilinForm_map F hA (A⁻¹.1 v) w
    have hAA : A.1 (A⁻¹.1 v) = v := A.1.apply_symm_apply v
    rw [hAA] at h
    exact h
  change F.shearLinearMap v (α • F.e + β • F.f + (A.1 w).1) = _
  simp only [map_add, LinearMap.map_smul, F.shearLinearMap_apply_e, F.shearLinearMap_apply_f,
    F.shearLinearMap_apply_mem v (A.1 w).2, hbil, Submodule.coe_add, Submodule.coe_smul]
  module

private theorem tendsto_exp_neg_smul_cocycle (x₀ : F.Hyperboloid)
    {C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂)
    {y : ℕ → F.Hyperboloid} {v : ℕ → F.lorentzSubspace}
    {ξ₀ : F.lorentzSubspace} {lam : ℝ}
    (hr_pos : ∀ k, 0 < F.hypDist x₀ (y k))
    (hr_top : Tendsto (fun k ↦ F.hypDist x₀ (y k)) atTop atTop)
    (hξ : Tendsto (fun k ↦ F.hypDir x₀ (y k)) atTop (𝓝 ξ₀))
    (ha : Tendsto (fun k ↦
      Real.exp (-F.hypDist x₀ (y k)) *
        (-(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 - F.hypDir x₀ (y k)).1))
      atTop (𝓝 lam))
    (hB2 : ∀ k (w : F.lorentzSubspace),
      bilinForm n x₀.1.1 w.1 = 0 → bilinForm n (y k).1.1 w.1 = 0 → quadForm n w.1 = 1 →
      |bilinForm n (v k).1 w.1| ≤ C₂ * (F.hypDist x₀ (y k) + 1))
    (hB3 : ∀ k, |bilinForm n (v k).1 (x₀.1 + F.hypDir x₀ (y k)).1| ≤ C₃) :
    Tendsto (fun k ↦ Real.exp (-F.hypDist x₀ (y k)) • v k) atTop (𝓝 (lam • (x₀.1 + ξ₀))) := by
  let r : ℕ → ℝ := fun k ↦ F.hypDist x₀ (y k)
  let ξ : ℕ → F.lorentzSubspace := fun k ↦ F.hypDir x₀ (y k)
  let a : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 - ξ k).1
  let b : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 + ξ k).1
  let v_perp : ℕ → F.lorentzSubspace := fun k ↦ v k - a k • (x₀.1 + ξ k) - b k • (x₀.1 - ξ k)
  have hexp_zero : Tendsto (fun k ↦ Real.exp (-r k)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hr_top
  have hvperp_zero : Tendsto (fun k ↦ Real.exp (-r k) • v_perp k) atTop (𝓝 0) := by
    apply F.tendsto_zero_of_refNorm_tendsto_zero x₀
    have hlim : Tendsto (fun k ↦ C₂ * ((r k + 1) * Real.exp (-r k))) atTop (𝓝 0) := by
      simpa using (tendsto_add_one_mul_exp_neg hr_top).const_mul C₂
    refine squeeze_zero (fun k ↦ F.refNorm_nonneg x₀ _) (fun k ↦ ?_) hlim
    rw [F.refNorm_smul, abs_of_pos (Real.exp_pos _)]
    have hbd := F.refNorm_vperp_le x₀ (hr_pos k) hC₂ (v k) (hB2 k)
    have hmul := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (-r k)).le
    linarith
  have h1 : Tendsto (fun k ↦ (Real.exp (-r k) * a k) • (x₀.1 + ξ k)) atTop
      (𝓝 (lam • (x₀.1 + ξ₀))) :=
    ha.smul (tendsto_const_nhds.add hξ)
  have h2 : Tendsto (fun k ↦ (Real.exp (-r k) * b k) • (x₀.1 - ξ k)) atTop (𝓝 0) := by
    have hbz : Tendsto (fun k ↦ Real.exp (-r k) * b k) atTop (𝓝 0) := by
      have hlim : Tendsto (fun k ↦ Real.exp (-r k) * (C₃ / 2)) atTop (𝓝 0) := by
        simpa using hexp_zero.mul_const (C₃ / 2)
      refine squeeze_zero_norm (fun k ↦ ?_) hlim
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hb_le : |b k| ≤ C₃ / 2 := by
        dsimp only [b]
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [hB3 k]
      exact mul_le_mul_of_nonneg_left hb_le (Real.exp_pos _).le
    simpa using hbz.smul (tendsto_const_nhds.sub hξ)
  have htot := (h1.add h2).add hvperp_zero
  simp only [add_zero] at htot
  refine htot.congr fun k ↦ ?_
  have hv_eq : v k = a k • (x₀.1 + ξ k) + b k • (x₀.1 - ξ k) + v_perp k := by
    dsimp only [v_perp]; abel
  conv_rhs => rw [hv_eq, smul_add, smul_add, smul_smul, smul_smul]

private theorem tendsto_neg_half_exp_neg_quadForm (x₀ : F.Hyperboloid)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    {y : ℕ → F.Hyperboloid} {v : ℕ → F.lorentzSubspace}
    {lam b₀ : ℝ}
    (hr_pos : ∀ k, 0 < F.hypDist x₀ (y k))
    (hr_top : Tendsto (fun k ↦ F.hypDist x₀ (y k)) atTop atTop)
    (ha : Tendsto (fun k ↦
      Real.exp (-F.hypDist x₀ (y k)) *
        (-(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 - F.hypDir x₀ (y k)).1))
      atTop (𝓝 lam))
    (hb : Tendsto (fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 + F.hypDir x₀ (y k)).1)
      atTop (𝓝 b₀))
    (hB2 : ∀ k (w : F.lorentzSubspace),
      bilinForm n x₀.1.1 w.1 = 0 → bilinForm n (y k).1.1 w.1 = 0 → quadForm n w.1 = 1 →
      |bilinForm n (v k).1 w.1| ≤ C₂ * (F.hypDist x₀ (y k) + 1)) :
    Tendsto (fun k ↦ -(1 / 2 : ℝ) * Real.exp (-F.hypDist x₀ (y k)) * quadForm n (v k).1)
      atTop (𝓝 (2 * lam * b₀)) := by
  let r : ℕ → ℝ := fun k ↦ F.hypDist x₀ (y k)
  let ξ : ℕ → F.lorentzSubspace := fun k ↦ F.hypDir x₀ (y k)
  let a : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 - ξ k).1
  let b : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 + ξ k).1
  let v_perp : ℕ → F.lorentzSubspace := fun k ↦ v k - a k • (x₀.1 + ξ k) - b k • (x₀.1 - ξ k)
  have hqperp_zero : Tendsto (fun k ↦ Real.exp (-r k) * quadForm n (v_perp k).1) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ C₂ ^ 2 * ((r k + 1) ^ 2 * Real.exp (-r k))) atTop (𝓝 0) := by
      simpa using (tendsto_add_one_sq_mul_exp_neg hr_top).const_mul (C₂ ^ 2)
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hlim
    · have h_vx := (F.cocycle_decomp_props x₀ (hr_pos k) (v k)).1
      exact mul_nonneg (Real.exp_pos _).le (F.quadForm_nonneg_of_ortho_hyp x₀ h_vx)
    · have h_vx := (F.cocycle_decomp_props x₀ (hr_pos k) (v k)).1
      have hbd := F.refNorm_vperp_le x₀ (hr_pos k) hC₂ (v k) (hB2 k)
      have hq_eq : quadForm n (v_perp k).1 = F.refNorm x₀ (v_perp k) ^ 2 := by
        rw [F.sq_refNorm, F.refNormSq_eq, h_vx]; ring
      have hsq_le : quadForm n (v_perp k).1 ≤ C₂ ^ 2 * (r k + 1) ^ 2 := by
        rw [hq_eq]
        have hnn := F.refNorm_nonneg x₀ (v_perp k)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos (-r k)).le
      linarith
  have hmain : Tendsto (fun k ↦
      2 * (Real.exp (-r k) * a k) * b k -
        (1 / 2 : ℝ) * (Real.exp (-r k) * quadForm n (v_perp k).1)) atTop
      (𝓝 (2 * lam * b₀ - (1 / 2 : ℝ) * 0)) :=
    ((ha.const_mul 2).mul hb).sub (hqperp_zero.const_mul (1 / 2))
  rw [mul_zero, sub_zero] at hmain
  refine hmain.congr fun k ↦ ?_
  have hq := (F.cocycle_decomp_props x₀ (hr_pos k) (v k)).2.2.2
  rw [hq]; ring

private theorem eq_mul_of_cocycle_limits (x₀ : F.Hyperboloid)
    {A : ℕ → F.LorentzOrthogonalGroup} {v : ℕ → F.lorentzSubspace}
    {ε₀ lam_p b₀ lam_m : ℝ} {ξ_m₀ : F.lorentzSubspace}
    (hε₀_sq : ε₀ ^ 2 = 1) (hξm₀_ortho : bilinForm n x₀.1.1 ξ_m₀.1 = 0)
    (hr_pos : ∀ k, 0 < F.hypDist x₀ (F.hypAct (A k) x₀))
    (hr_top : Tendsto (fun k ↦ F.hypDist x₀ (F.hypAct (A k) x₀)) atTop atTop)
    (hε : ∀ k, F.timeSign (A k) = ε₀)
    (ha : Tendsto (fun k ↦
      Real.exp (-F.hypDist x₀ (F.hypAct (A k) x₀)) *
        (-(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 - F.hypDir x₀ (F.hypAct (A k) x₀)).1))
      atTop (𝓝 lam_p))
    (hb : Tendsto (fun k ↦
      -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 + F.hypDir x₀ (F.hypAct (A k) x₀)).1)
      atTop (𝓝 b₀))
    (hlim_Ainv_v : Tendsto (fun k ↦
      Real.exp (-F.hypDist x₀ (F.hypAct (A k) x₀)) • (A k)⁻¹.1 (v k))
      atTop (𝓝 (lam_m • (x₀.1 + ξ_m₀)))) :
    b₀ = ε₀ * lam_m := by
  let r : ℕ → ℝ := fun k ↦ F.hypDist x₀ (F.hypAct (A k) x₀)
  let ξp : ℕ → F.lorentzSubspace := fun k ↦ F.hypDir x₀ (F.hypAct (A k) x₀)
  let a : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 - ξp k).1
  let b : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 + ξp k).1
  have hexp_zero : Tendsto (fun k ↦ Real.exp (-r k)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hr_top
  have hL : Tendsto (fun k ↦ Real.exp (-r k) *
      bilinForm n (v k).1 ((A k).1 x₀.1).1) atTop (𝓝 (-lam_m)) := by
    have h1 : Tendsto (fun k ↦
        bilinForm n (Real.exp (-r k) • (A k)⁻¹.1 (v k)).1 x₀.1.1) atTop
        (𝓝 (bilinForm n (lam_m • (x₀.1 + ξ_m₀)).1 x₀.1.1)) :=
      ((continuous_bilinForm n).comp (continuous_subtype_val.prodMk continuous_const)).tendsto _
        |>.comp hlim_Ainv_v
    have hval : bilinForm n (lam_m • (x₀.1 + ξ_m₀)).1 x₀.1.1 = -lam_m := by
      simp only [Submodule.coe_smul, Submodule.coe_add, map_add, LinearMap.add_apply,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, x₀.bilinForm_self,
        bilinForm_comm n ξ_m₀.1 x₀.1.1, hξm₀_ortho]
      ring
    rw [hval] at h1
    refine h1.congr fun k ↦ ?_
    have hA := F.isLorentzOrthogonal_of_mem (A k)
    have horth := IsLorentzOrthogonal.bilinForm_map F hA ((A k)⁻¹.1 (v k)) x₀.1
    have hAA : (A k).1 ((A k)⁻¹.1 (v k)) = v k := (A k).1.apply_symm_apply _
    rw [hAA] at horth
    simp only [Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, horth]
  have hR : Tendsto (fun k ↦ Real.exp (-r k) *
      bilinForm n (v k).1 ((A k).1 x₀.1).1) atTop (𝓝 (-ε₀ * b₀)) := by
    have h1 : Tendsto (fun k ↦
        ε₀ * (-b k - Real.exp (-r k) * (Real.exp (-r k) * a k))) atTop
        (𝓝 (ε₀ * (-b₀ - 0 * lam_p))) :=
      (hb.neg.sub (hexp_zero.mul ha)).const_mul ε₀
    have hval : ε₀ * (-b₀ - 0 * lam_p) = -ε₀ * b₀ := by ring
    rw [hval] at h1
    refine h1.congr fun k ↦ ?_
    have hAx0 : (A k).1 x₀.1 = ε₀ • (Real.cosh (r k) • x₀.1 + Real.sinh (r k) • ξp k) := by
      have hy : (F.hypAct (A k) x₀).1 = ε₀ • (A k).1 x₀.1 := by
        rw [← hε k]; exact F.coe_hypAct (A k) x₀
      rw [← F.hyp_eq_cosh_add_sinh_hypDir (hr_pos k), hy, smul_smul]
      have : ε₀ * ε₀ = 1 := by nlinarith
      rw [this, one_smul]
    have hy_lin : Real.cosh (r k) • x₀.1 + Real.sinh (r k) • ξp k =
        (Real.exp (r k) / 2) • (x₀.1 + ξp k) + (Real.exp (-r k) / 2) • (x₀.1 - ξp k) := by
      ext1
      simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Real.cosh_eq,
        Real.sinh_eq]
      module
    have hlin_c : (ε₀ • ((Real.exp (r k) / 2) • (x₀.1 + ξp k) +
        (Real.exp (-r k) / 2) • (x₀.1 - ξp k))).1 =
        ε₀ • ((Real.exp (r k) / 2) • (x₀.1 + ξp k).1 +
          (Real.exp (-r k) / 2) • (x₀.1 - ξp k).1) := rfl
    have hba : bilinForm n (v k).1 (x₀.1 - ξp k).1 = -2 * a k := by dsimp only [a]; ring
    have hbb : bilinForm n (v k).1 (x₀.1 + ξp k).1 = -2 * b k := by dsimp only [b]; ring
    rw [hAx0, hy_lin, hlin_c]
    simp only [map_add, LinearMap.map_smul, smul_eq_mul, hba, hbb]
    have hexp_mul : Real.exp (-r k) * Real.exp (r k) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination ε₀ * b k * hexp_mul
  have heq : -lam_m = -ε₀ * b₀ := tendsto_nhds_unique hL hR
  linear_combination ε₀ * heq - b₀ * hε₀_sq

private theorem tauModConvergesTo_of_horoball_limits (x₀ : F.Hyperboloid)
    {g : ℕ → F.HoroballStabilizer} {r : ℕ → ℝ}
    {ε₀ lam_p b₀ lam_m : ℝ} {ξ_p₀ ξ_m₀ : F.lorentzSubspace}
    (hε₀_cases : ε₀ = 1 ∨ ε₀ = -1)
    (hξp₀_S : bilinForm n x₀.1.1 ξ_p₀.1 = 0 ∧ quadForm n ξ_p₀.1 = 1)
    (hξm₀_S : bilinForm n x₀.1.1 ξ_m₀.1 = 0 ∧ quadForm n ξ_m₀.1 = 1)
    (hb₀_eq : b₀ = ε₀ * lam_m)
    (hr_top : Tendsto r atTop atTop)
    (hlim_A : ∀ w : F.lorentzSubspace,
      Tendsto (fun k ↦ Real.exp (-r k) • (F.horoballLinearProj (g k)).1 w) atTop
        (𝓝 ((-(ε₀ / 2) * bilinForm n (x₀.1 + ξ_m₀).1 w.1) • (x₀.1 + ξ_p₀))))
    (hlim_v : Tendsto (fun k ↦ Real.exp (-r k) • F.horoballTranslPart (g k)) atTop
      (𝓝 (lam_p • (x₀.1 + ξ_p₀))))
    (hlim_Ainv_v : Tendsto (fun k ↦
      Real.exp (-r k) • (F.horoballLinearProj (g k))⁻¹.1 (F.horoballTranslPart (g k))) atTop
      (𝓝 (lam_m • (x₀.1 + ξ_m₀))))
    (hlim_qv : Tendsto (fun k ↦
      -(1 / 2 : ℝ) * Real.exp (-r k) * quadForm n (F.horoballTranslPart (g k)).1) atTop
      (𝓝 (2 * lam_p * b₀))) :
    ∃ L_plus L_minus : F1 n,
      TauModConvergesTo (fun k ↦ (g k).1) L_plus L_minus ∧ L_plus ≠ F.L := by
  have hε₀_sq : ε₀ ^ 2 = 1 := by rcases hε₀_cases with rfl | rfl <;> norm_num
  have hexp_zero : Tendsto (fun k ↦ Real.exp (-r k)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hr_top
  let u_plus : AmbientSpace n := (2 * ε₀ * lam_m) • F.e + (x₀.1 + ξ_p₀).1
  let u_minus : AmbientSpace n := (2 * lam_p) • F.e - ε₀ • (x₀.1 + ξ_m₀).1
  have hproj_p : F.projLorentz u_plus = x₀.1 + ξ_p₀ := by
    dsimp only [u_plus]
    rw [map_add, LinearMap.map_smul, F.projLorentz_e, smul_zero, zero_add, F.projLorentz_of_mem]
  have hxp_ne : x₀.1 + ξ_p₀ ≠ 0 := by
    intro h0
    have hb := congrArg (fun w : F.lorentzSubspace ↦ bilinForm n x₀.1.1 w.1) h0
    simp only [Submodule.coe_add, Submodule.coe_zero, map_add, map_zero, x₀.bilinForm_self,
      hξp₀_S.1, add_zero] at hb
    norm_num at hb
  have hxm_ne : x₀.1 + ξ_m₀ ≠ 0 := by
    intro h0
    have hb := congrArg (fun w : F.lorentzSubspace ↦ bilinForm n x₀.1.1 w.1) h0
    simp only [Submodule.coe_add, Submodule.coe_zero, map_add, map_zero, x₀.bilinForm_self,
      hξm₀_S.1, add_zero] at hb
    norm_num at hb
  have hu_plus : u_plus ≠ 0 := fun h ↦ hxp_ne (by rw [← hproj_p, h, map_zero])
  have hu_minus : u_minus ≠ 0 := by
    intro h
    have hp : F.projLorentz u_minus = -ε₀ • (x₀.1 + ξ_m₀) := by
      dsimp only [u_minus]
      rw [map_sub, LinearMap.map_smul, LinearMap.map_smul, F.projLorentz_e, smul_zero, zero_sub,
        F.projLorentz_of_mem, neg_smul]
    rw [h, map_zero] at hp
    have hε0_ne : -ε₀ ≠ 0 := by rcases hε₀_cases with rfl | rfl <;> norm_num
    exact hxm_ne ((smul_eq_zero.mp hp.symm).resolve_left hε0_ne)
  have hq_plus : quadForm n u_plus = 0 := by
    have h : u_plus = (2 * ε₀ * lam_m) • F.e + (0 : ℝ) • F.f + (x₀.1 + ξ_p₀).1 := by
      dsimp only [u_plus]; simp
    rw [h, F.quadForm_decomp, Submodule.coe_add, quadForm_add, x₀.2.1, hξp₀_S.2, hξp₀_S.1]
    ring
  have hq_minus : quadForm n u_minus = 0 := by
    have h : u_minus = (2 * lam_p) • F.e + (0 : ℝ) • F.f + (-ε₀ • (x₀.1 + ξ_m₀)).1 := by
      dsimp only [u_minus]
      simp only [zero_smul, add_zero, neg_smul, Submodule.coe_neg, Submodule.coe_smul,
        sub_eq_add_neg]
    rw [h, F.quadForm_decomp, Submodule.coe_smul, quadForm_smul, Submodule.coe_add, quadForm_add,
      x₀.2.1, hξm₀_S.2, hξm₀_S.1]
    ring
  refine ⟨F1.mk u_plus hu_plus hq_plus, F1.mk u_minus hu_minus hq_minus, ?_, ?_⟩
  · rw [tauModConvergesTo_iff]
    refine ⟨u_plus, u_minus, hu_plus, hu_minus, hq_plus, hq_minus,
      fun k ↦ 2 * Real.exp (-r k), rfl, rfl,
      fun k ↦ mul_pos two_pos (Real.exp_pos _),
      by simpa using hexp_zero.const_mul 2, fun u ↦ ?_⟩
    let α := bilinForm n F.f u
    let β := bilinForm n F.e u
    let w := F.projLorentz u
    have hbil_um : bilinForm n u_minus u =
        2 * lam_p * β - ε₀ * bilinForm n (x₀.1 + ξ_m₀).1 w.1 := by
      conv_rhs => dsimp only [β, w]
      conv_lhs => rw [F.decomp_eq u]
      dsimp only [u_minus]
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.map_smul,
        LinearMap.smul_apply, smul_eq_mul, F.bilinForm_e_e, F.bilinForm_e_f,
        F.bilinForm_e_of_mem (F.projLorentz u).2, F.bilinForm_of_mem_e (x₀.1 + ξ_m₀).2,
        F.bilinForm_of_mem_f (x₀.1 + ξ_m₀).2]
      ring
    have he_lim : Tendsto (fun k ↦
        2 * Real.exp (-r k) *
          (α + β * (-(1 / 2 : ℝ) * quadForm n (F.horoballTranslPart (g k)).1) -
            bilinForm n ((F.horoballLinearProj (g k))⁻¹.1 (F.horoballTranslPart (g k))).1 w.1))
        atTop (𝓝 ((2 * ε₀ * lam_m) * bilinForm n u_minus u)) := by
      have ht1 : Tendsto (fun k ↦ 2 * α * Real.exp (-r k)) atTop (𝓝 0) := by
        simpa using hexp_zero.const_mul (2 * α)
      have ht2 : Tendsto (fun k ↦
          2 * β * (-(1 / 2 : ℝ) * Real.exp (-r k) * quadForm n (F.horoballTranslPart (g k)).1))
          atTop (𝓝 (2 * β * (2 * lam_p * b₀))) := hlim_qv.const_mul (2 * β)
      have ht3 : Tendsto (fun k ↦
          2 * bilinForm n
            (Real.exp (-r k) • (F.horoballLinearProj (g k))⁻¹.1 (F.horoballTranslPart (g k))).1 w.1)
          atTop (𝓝 (2 * bilinForm n (lam_m • (x₀.1 + ξ_m₀)).1 w.1)) :=
        (((continuous_bilinForm n).comp (continuous_subtype_val.prodMk continuous_const)).tendsto _
          |>.comp hlim_Ainv_v).const_mul 2
      have htot := (ht1.add ht2).sub ht3
      have hval : 0 + 2 * β * (2 * lam_p * b₀) - 2 * bilinForm n (lam_m • (x₀.1 + ξ_m₀)).1 w.1 =
          (2 * ε₀ * lam_m) * bilinForm n u_minus u := by
        rw [hbil_um, hb₀_eq]
        simp only [Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        linear_combination 2 * lam_m * bilinForm n (x₀.1 + ξ_m₀).1 w.1 * hε₀_sq
      rw [hval] at htot
      refine htot.congr fun k ↦ ?_
      simp only [Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hf_lim : Tendsto (fun k ↦ (2 * Real.exp (-r k) * β) • F.f) atTop (𝓝 0) := by
      have hc : Tendsto (fun k ↦ 2 * Real.exp (-r k) * β) atTop (𝓝 0) := by
        simpa using (hexp_zero.const_mul 2).mul_const β
      simpa using hc.smul (tendsto_const_nhds (x := F.f))
    have hw_lim : Tendsto (fun k ↦
        (2 * Real.exp (-r k)) •
          (β • F.horoballTranslPart (g k) + (F.horoballLinearProj (g k)).1 w).1) atTop
        (𝓝 (bilinForm n u_minus u • (x₀.1 + ξ_p₀).1)) := by
      have hs1 : Tendsto (fun k ↦ (2 * β) • (Real.exp (-r k) • F.horoballTranslPart (g k))) atTop
          (𝓝 ((2 * β) • (lam_p • (x₀.1 + ξ_p₀)))) := hlim_v.const_smul (2 * β)
      have hs2 : Tendsto (fun k ↦
          (2 : ℝ) • (Real.exp (-r k) • (F.horoballLinearProj (g k)).1 w)) atTop
          (𝓝 ((2 : ℝ) • ((-(ε₀ / 2) * bilinForm n (x₀.1 + ξ_m₀).1 w.1) • (x₀.1 + ξ_p₀)))) :=
        (hlim_A w).const_smul 2
      have hsub_lim := continuous_subtype_val.continuousAt.tendsto.comp (hs1.add hs2)
      have hval : ((2 * β) • (lam_p • (x₀.1 + ξ_p₀)) +
          (2 : ℝ) • ((-(ε₀ / 2) * bilinForm n (x₀.1 + ξ_m₀).1 w.1) • (x₀.1 + ξ_p₀))).1 =
          bilinForm n u_minus u • (x₀.1 + ξ_p₀).1 := by
        rw [hbil_um, smul_smul, smul_smul, ← add_smul, Submodule.coe_smul]
        congr 1; ring
      rw [hval] at hsub_lim
      refine hsub_lim.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_add, smul_smul]
      module
    have hsum := ((he_lim.smul (tendsto_const_nhds (x := F.e))).add hf_lim).add hw_lim
    have htarget : ((2 * ε₀ * lam_m) * bilinForm n u_minus u) • F.e + 0 +
        bilinForm n u_minus u • (x₀.1 + ξ_p₀).1 = bilinForm n u_minus u • u_plus := by
      dsimp only [u_plus]
      rw [add_zero, smul_add, smul_smul]
      congr 1; congr 1; ring
    rw [htarget] at hsum
    refine hsum.congr fun k ↦ ?_
    have hdec := F.horoball_apply_decomp (g k) u
    rw [hdec, smul_add, smul_add, smul_smul, smul_smul]
  · intro heq
    have hmk : Projectivization.mk ℝ u_plus hu_plus = Projectivization.mk ℝ F.e F.e_ne_zero := by
      rw [← F1.coe_mk u_plus hu_plus hq_plus, ← F1.coe_mk F.e F.e_ne_zero F.quadForm_e, ← F.L_def]
      exact congrArg Subtype.val heq
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℝ u_plus F.e hu_plus F.e_ne_zero).mp hmk
    have hp := congrArg F.projLorentz ht
    rw [Units.smul_def, LinearMap.map_smul, F.projLorentz_e, smul_zero, hproj_p] at hp
    exact hxp_ne hp.symm

/-- Every injective sequence in a subgroup $\Gamma \le G'_L$ whose linear projection to
$O(V', q')$ is faithful and convex-cocompact admits a $\tau_{\mathrm{mod}}$-convergent
subsequence whose attracting isotropic line is distinct from $L$. -/
theorem exists_tauModConvergesTo_ne_L_of_convexCocompact
    {Γ : Subgroup (OrthogonalGroup n)} (hΓ : Γ ≤ F.HoroballStabilizer)
    (hfaith : Function.Injective (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)))
    (hcc : F.IsConvexCocompact (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)).range)
    {γ : ℕ → Γ} (hinj : Function.Injective γ) :
    ∃ (φ : ℕ → ℕ) (L_plus L_minus : F1 n),
      StrictMono φ ∧
      TauModConvergesTo (fun k ↦ (γ (φ k) : OrthogonalGroup n)) L_plus L_minus ∧
      L_plus ≠ F.L := by
  let ℓ : Γ →* F.LorentzOrthogonalGroup := F.horoballLinearProj.comp (Subgroup.inclusion hΓ)
  have hℓ_inj : Function.Injective ℓ.rangeRestrict :=
    fun x y h ↦ hfaith (congrArg Subtype.val h)
  let eℓ : Γ ≃* ℓ.range := MulEquiv.ofBijective ℓ.rangeRestrict ⟨hℓ_inj, ℓ.rangeRestrict_surjective⟩
  let toH : Γ →* F.HoroballStabilizer := Subgroup.inclusion hΓ
  let c : ℓ.range → F.lorentzSubspace := fun g ↦ F.horoballTranslPart (toH (eℓ.symm g))
  have hc : ∀ g₁ g₂ : ℓ.range, c (g₁ * g₂) = c g₁ + g₁.1.1 (c g₂) := by
    intro g₁ g₂
    dsimp only [c]
    rw [map_mul, map_mul, F.horoballTranslPart_mul]
    have hlin : F.horoballLinearProj (toH (eℓ.symm g₁)) = g₁.1 :=
      congrArg Subtype.val (eℓ.apply_symm_apply g₁)
    rw [hlin]
  have hc_one : c 1 = 0 := by
    have h := hc 1 1
    rw [mul_one] at h
    have h1 : (1 : ℓ.range).1.1 (c 1) = c 1 := rfl
    rw [h1] at h
    exact add_left_cancel (by rw [add_zero]; exact h.symm)
  have hc_inv : ∀ g : ℓ.range, c g⁻¹ = -(g⁻¹.1.1 (c g)) := by
    intro g
    have h := hc g⁻¹ g
    rw [inv_mul_cancel, hc_one] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  obtain ⟨x₀, C₁, C₂, C₃, hC₁, hC₂, hC₃, hbounds⟩ :=
    F.cocycle_bounds_of_isConvexCocompact hcc c hc
  let A₀ : ℕ → ℓ.range := fun k ↦ eℓ (γ k)
  have hA₀_inj : Function.Injective A₀ := eℓ.injective.comp hinj
  have hr₀_top : Tendsto (fun k ↦ F.hypDist x₀ (F.hypAct (A₀ k).1 x₀)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    have hdisc : F.IsDiscreteLorentzSubgroup ℓ.range := ((F.isConvexCocompact_iff ℓ.range).mp hcc).1
    have hfin : { g : ℓ.range | F.hypDist x₀ (F.hypAct g.1 x₀) ≤ B }.Finite :=
      (F.isDiscreteLorentzSubgroup_iff_closedBall_finite ℓ.range x₀).mp hdisc B
    have hfin_k : { k : ℕ | F.hypDist x₀ (F.hypAct (A₀ k).1 x₀) ≤ B }.Finite :=
      hfin.preimage hA₀_inj.injOn
    obtain ⟨N, hN⟩ := hfin_k.bddAbove
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hk_le : k ≤ N := hN hlt.le
    omega
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp hr₀_top 1).exists_forall_of_atTop
  let shift : ℕ → ℕ := fun k ↦ k + N₀
  have hshift_mono : StrictMono shift := fun i j hij ↦ by dsimp [shift]; omega
  let A : ℕ → ℓ.range := fun k ↦ A₀ (shift k)
  let v : ℕ → F.lorentzSubspace := fun k ↦ c (A k)
  let v' : ℕ → F.lorentzSubspace := fun k ↦ c (A k)⁻¹
  let y : ℕ → F.Hyperboloid := fun k ↦ F.hypAct (A k).1 x₀
  let z : ℕ → F.Hyperboloid := fun k ↦ F.hypAct (A k)⁻¹.1 x₀
  let r : ℕ → ℝ := fun k ↦ F.hypDist x₀ (y k)
  let ε : ℕ → ℝ := fun k ↦ F.timeSign (A k).1
  let ξp : ℕ → F.lorentzSubspace := fun k ↦ F.hypDir x₀ (y k)
  let ξm : ℕ → F.lorentzSubspace := fun k ↦ F.hypDir x₀ (z k)
  have hr_pos : ∀ k, 0 < r k := fun k ↦
    lt_of_lt_of_le zero_lt_one (hN₀ (shift k) (Nat.le_add_left N₀ k))
  have hr_top : Tendsto r atTop atTop := hr₀_top.comp hshift_mono.tendsto_atTop
  have hrz : ∀ k, F.hypDist x₀ (z k) = r k := fun k ↦ by
    dsimp only [z, y, r]
    rw [show ((A k)⁻¹ : ℓ.range).1 = (A k).1⁻¹ from rfl,
      ← F.hypDist_hypAct (A k).1 x₀ (F.hypAct (A k).1⁻¹ x₀),
      F.hypAct_hypAct_inv, F.hypDist_comm]
  have hrz_pos : ∀ k, 0 < F.hypDist x₀ (z k) := fun k ↦ by rw [hrz k]; exact hr_pos k
  let a : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 - ξp k).1
  let b : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v k).1 (x₀.1 + ξp k).1
  let a' : ℕ → ℝ := fun k ↦ -(1 / 2 : ℝ) * bilinForm n (v' k).1 (x₀.1 - ξm k).1
  let M₁ : ℝ := Real.sqrt 2 / 2 * C₁
  let M₃ : ℝ := C₃ / 2
  have ha_bd_gen : ∀ g : ℓ.range, 0 < F.hypDist x₀ (F.hypAct g.1 x₀) →
      |Real.exp (-F.hypDist x₀ (F.hypAct g.1 x₀)) *
        (-(1 / 2 : ℝ) * bilinForm n (c g).1 (x₀.1 - F.hypDir x₀ (F.hypAct g.1 x₀)).1)| ≤ M₁ := by
    intro g hg_pos
    have hB1 := (hbounds g).1
    have href : F.refNorm x₀ (x₀.1 - F.hypDir x₀ (F.hypAct g.1 x₀)) = Real.sqrt 2 :=
      F.refNorm_sub_unitDir x₀ (F.bilinForm_left_hypDir x₀ _) (F.quadForm_hypDir hg_pos)
    have hbil := F.abs_bilinForm_le_refNorm x₀ (c g) (x₀.1 - F.hypDir x₀ (F.hypAct g.1 x₀))
    rw [href] at hbil
    have h1 : |-(1 / 2 : ℝ) * bilinForm n (c g).1 (x₀.1 - F.hypDir x₀ (F.hypAct g.1 x₀)).1| ≤
        Real.sqrt 2 / 2 * F.refNorm x₀ (c g) := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left hB1 (by positivity)))
      (Real.exp_pos (-F.hypDist x₀ (F.hypAct g.1 x₀))).le
    calc Real.exp (-F.hypDist x₀ (F.hypAct g.1 x₀)) *
          |-(1 / 2 : ℝ) * bilinForm n (c g).1 (x₀.1 - F.hypDir x₀ (F.hypAct g.1 x₀)).1|
        ≤ Real.exp (-F.hypDist x₀ (F.hypAct g.1 x₀)) *
            (Real.sqrt 2 / 2 * (C₁ * Real.exp (F.hypDist x₀ (F.hypAct g.1 x₀)))) := hmul
      _ = M₁ * (Real.exp (-F.hypDist x₀ (F.hypAct g.1 x₀)) *
            Real.exp (F.hypDist x₀ (F.hypAct g.1 x₀))) := by dsimp only [M₁]; ring
      _ = M₁ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hb_bd : ∀ k, |b k| ≤ M₃ := by
    intro k
    have hB3 := (hbounds (A k)).2.2 (hr_pos k)
    dsimp only [b, M₃]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  -- Extract a single convergent subsequence from a compact product
  let S : Set F.lorentzSubspace :=
    { ξ : F.lorentzSubspace | bilinForm n x₀.1.1 ξ.1 = 0 ∧ quadForm n ξ.1 = 1 }
  let Kprod : Set (ℝ × F.lorentzSubspace × F.lorentzSubspace × ℝ × ℝ × ℝ) :=
    ({1, -1} : Set ℝ) ×ˢ S ×ˢ S ×ˢ Icc (-M₁) M₁ ×ˢ Icc (-M₃) M₃ ×ˢ Icc (-M₁) M₁
  have hKprod : IsCompact Kprod :=
    ((isCompact_singleton.union isCompact_singleton).prod
      ((F.isCompact_unitSpacelikeSphere x₀).prod
        ((F.isCompact_unitSpacelikeSphere x₀).prod
          (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))))
  let seq : ℕ → ℝ × F.lorentzSubspace × F.lorentzSubspace × ℝ × ℝ × ℝ :=
    fun k ↦ (ε k, ξp k, ξm k, Real.exp (-r k) * a k, b k, Real.exp (-r k) * a' k)
  have hseq_mem : ∀ k, seq k ∈ Kprod := fun k ↦
    ⟨by rcases F.timeSign_eq_one_or_neg_one (A k).1 with h | h <;> [exact Or.inl h; exact Or.inr h],
     ⟨F.bilinForm_left_hypDir x₀ (y k), F.quadForm_hypDir (hr_pos k)⟩,
     ⟨F.bilinForm_left_hypDir x₀ (z k), F.quadForm_hypDir (hrz_pos k)⟩,
     abs_le.mp (ha_bd_gen (A k) (hr_pos k)),
     abs_le.mp (hb_bd k),
     abs_le.mp (by dsimp only [seq, a']; rw [← hrz k]; exact ha_bd_gen (A k)⁻¹ (hrz_pos k))⟩
  obtain ⟨⟨ε₀, ξ_p₀, ξ_m₀, lam_p, b₀, lam_m'⟩, hlim_mem, ψ, hψ_mono, hψ_lim⟩ :=
    hKprod.tendsto_subseq hseq_mem
  have hε₀_cases : ε₀ = 1 ∨ ε₀ = -1 := hlim_mem.1
  have hε₀_sq : ε₀ ^ 2 = 1 := by rcases hε₀_cases with rfl | rfl <;> norm_num
  have hξp₀_S : bilinForm n x₀.1.1 ξ_p₀.1 = 0 ∧ quadForm n ξ_p₀.1 = 1 := hlim_mem.2.1
  have hξm₀_S : bilinForm n x₀.1.1 ξ_m₀.1 = 0 ∧ quadForm n ξ_m₀.1 = 1 := hlim_mem.2.2.1
  have hε_lim : Tendsto (fun k ↦ ε (ψ k)) atTop (𝓝 ε₀) :=
    (continuous_fst.tendsto _).comp hψ_lim
  have hε_ev : ∀ᶠ k in atTop, ε (ψ k) = ε₀ := by
    have hball : ∀ᶠ k in atTop, dist (ε (ψ k)) ε₀ < 1 :=
      Metric.tendsto_nhds.mp hε_lim 1 zero_lt_one
    filter_upwards [hball] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    have h1 : ε (ψ k) = 1 ∨ ε (ψ k) = -1 := F.timeSign_eq_one_or_neg_one (A (ψ k)).1
    rcases h1 with h1 | h1 <;> rcases hε₀_cases with h2 | h2
    · rw [h1, h2]
    · linarith
    · linarith
    · rw [h1, h2]
  obtain ⟨N₁, hN₁⟩ := hε_ev.exists_forall_of_atTop
  let ψ' : ℕ → ℕ := fun k ↦ ψ (k + N₁)
  have hψ'_mono : StrictMono ψ' := fun i j hij ↦ hψ_mono (by omega)
  have hψ'_lim := hψ_lim.comp (tendsto_add_atTop_nat N₁)
  have hε_const : ∀ k, F.timeSign (A (ψ' k)).1 = ε₀ := fun k ↦ hN₁ (k + N₁) (Nat.le_add_left N₁ k)
  have hr'_top : Tendsto (fun k ↦ r (ψ' k)) atTop atTop := hr_top.comp hψ'_mono.tendsto_atTop
  have hξp_lim : Tendsto (fun k ↦ ξp (ψ' k)) atTop (𝓝 ξ_p₀) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp hψ'_lim
  have hξm_lim : Tendsto (fun k ↦ ξm (ψ' k)) atTop (𝓝 ξ_m₀) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hψ'_lim
  have ha_lim : Tendsto (fun k ↦ Real.exp (-r (ψ' k)) * a (ψ' k)) atTop (𝓝 lam_p) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _
      |>.comp hψ'_lim
  have hb_lim : Tendsto (fun k ↦ b (ψ' k)) atTop (𝓝 b₀) :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).tendsto _ |>.comp hψ'_lim
  have ha'_lim : Tendsto (fun k ↦ Real.exp (-r (ψ' k)) * a' (ψ' k)) atTop (𝓝 lam_m') :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).tendsto _ |>.comp hψ'_lim
  let lam_m : ℝ := -lam_m'
  let φ : ℕ → ℕ := shift ∘ ψ'
  have hφ_mono : StrictMono φ := hshift_mono.comp hψ'_mono
  let g_sub : ℕ → F.HoroballStabilizer := fun k ↦ toH (γ (φ k))
  have hlin_sub : ∀ k, F.horoballLinearProj (g_sub k) = (A (ψ' k)).1 := fun _ ↦ rfl
  have htr_sub : ∀ k, F.horoballTranslPart (g_sub k) = v (ψ' k) := fun k ↦ by
    change F.horoballTranslPart (toH (γ (shift (ψ' k)))) =
      F.horoballTranslPart (toH (eℓ.symm (eℓ (γ (shift (ψ' k))))))
    rw [eℓ.symm_apply_apply]
  have hlim_A : ∀ w : F.lorentzSubspace,
      Tendsto (fun k ↦ Real.exp (-r (ψ' k)) • (F.horoballLinearProj (g_sub k)).1 w) atTop
        (𝓝 ((-(ε₀ / 2) * bilinForm n (x₀.1 + ξ_m₀).1 w.1) • (x₀.1 + ξ_p₀))) := fun w ↦ by
    simp only [hlin_sub]
    exact F.tendsto_exp_neg_smul_lorentzOrth x₀
      (fun k ↦ hr_pos (ψ' k)) hr'_top hε_const hξp_lim hξm_lim w
  have hlim_v : Tendsto (fun k ↦ Real.exp (-r (ψ' k)) • F.horoballTranslPart (g_sub k)) atTop
      (𝓝 (lam_p • (x₀.1 + ξ_p₀))) := by
    simp only [htr_sub]
    exact F.tendsto_exp_neg_smul_cocycle x₀ hC₂ (fun k ↦ hr_pos (ψ' k)) hr'_top hξp_lim ha_lim
      (fun k ↦ (hbounds (A (ψ' k))).2.1) (fun k ↦ (hbounds (A (ψ' k))).2.2 (hr_pos (ψ' k)))
  have hlim_Ainv_v : Tendsto (fun k ↦
      Real.exp (-r (ψ' k)) • (F.horoballLinearProj (g_sub k))⁻¹.1 (F.horoballTranslPart (g_sub k)))
      atTop (𝓝 (lam_m • (x₀.1 + ξ_m₀))) := by
    have hv'_lim : Tendsto (fun k ↦ Real.exp (-F.hypDist x₀ (z (ψ' k))) • v' (ψ' k)) atTop
        (𝓝 (lam_m' • (x₀.1 + ξ_m₀))) := by
      refine F.tendsto_exp_neg_smul_cocycle x₀ hC₂ (fun k ↦ hrz_pos (ψ' k)) ?_ hξm_lim ?_
        (fun k ↦ (hbounds (A (ψ' k))⁻¹).2.1)
        (fun k ↦ (hbounds (A (ψ' k))⁻¹).2.2 (hrz_pos (ψ' k)))
      · exact hr'_top.congr fun k ↦ (hrz (ψ' k)).symm
      · exact ha'_lim.congr fun k ↦ by rw [hrz (ψ' k)]
    have hneg := hv'_lim.neg
    rw [← neg_smul] at hneg
    refine hneg.congr fun k ↦ ?_
    rw [hlin_sub k, htr_sub k, hrz (ψ' k)]
    have hinv : v' (ψ' k) = -((A (ψ' k)).1⁻¹.1 (v (ψ' k))) := hc_inv (A (ψ' k))
    rw [hinv, smul_neg, neg_neg]
  have hlim_qv : Tendsto (fun k ↦
      -(1 / 2 : ℝ) * Real.exp (-r (ψ' k)) * quadForm n (F.horoballTranslPart (g_sub k)).1) atTop
      (𝓝 (2 * lam_p * b₀)) := by
    simp only [htr_sub]
    exact F.tendsto_neg_half_exp_neg_quadForm x₀ hC₂ (fun k ↦ hr_pos (ψ' k)) hr'_top ha_lim hb_lim
      (fun k ↦ (hbounds (A (ψ' k))).2.1)
  have hb₀_eq : b₀ = ε₀ * lam_m :=
    F.eq_mul_of_cocycle_limits x₀ hε₀_sq hξm₀_S.1 (fun k ↦ hr_pos (ψ' k)) hr'_top hε_const
      ha_lim hb_lim (hlim_Ainv_v.congr fun k ↦ by rw [hlin_sub k, htr_sub k])
  obtain ⟨L_plus, L_minus, hconv, hne⟩ :=
    F.tauModConvergesTo_of_horoball_limits x₀ hε₀_cases hξp₀_S hξm₀_S hb₀_eq hr'_top
      hlim_A hlim_v hlim_Ainv_v hlim_qv
  exact ⟨φ, L_plus, L_minus, hφ_mono, hconv, hne⟩

/-- Every subgroup $\Gamma \le G'_L$ whose linear projection to $O(V', q')$ is faithful and
convex-cocompact is $\tau_{\mathrm{mod}}$-regular. -/
theorem isTauModRegular_of_convexCocompact
    {Γ : Subgroup (OrthogonalGroup n)} (hΓ : Γ ≤ F.HoroballStabilizer)
    (hfaith : Function.Injective (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)))
    (hcc : F.IsConvexCocompact (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)).range) :
    IsTauModRegular Γ := by
  rw [isTauModRegular_iff]
  intro γ hinj
  obtain ⟨φ, L_plus, L_minus, hφ, hconv, _⟩ :=
    F.exists_tauModConvergesTo_ne_L_of_convexCocompact hΓ hfaith hcc hinj
  exact ⟨φ, L_plus, L_minus, hφ, hconv⟩

/-- For any subgroup $\Gamma \le G'_L$ whose linear projection to $O(V', q')$ is faithful and
convex-cocompact, the fixed isotropic line $L$ does not belong to
$\Lambda_{\tau_{\mathrm{mod}}}(\Gamma)$. -/
theorem not_mem_tauModLimitSet_of_convexCocompact
    {Γ : Subgroup (OrthogonalGroup n)} (hΓ : Γ ≤ F.HoroballStabilizer)
    (hfaith : Function.Injective (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)))
    (hcc : F.IsConvexCocompact (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)).range) :
    F.L ∉ tauModLimitSet Γ := by
  rw [mem_tauModLimitSet_iff]
  rintro ⟨γ, L_minus, hinj, hconv⟩
  obtain ⟨φ, L_plus', L_minus', hφ, hconv', hne⟩ :=
    F.exists_tauModConvergesTo_ne_L_of_convexCocompact hΓ hfaith hcc hinj
  exact hne (tauModConvergesTo_unique_left hconv' (tauModConvergesTo_comp hconv hφ))

/-- The $\tau_{\mathrm{mod}}$-limit set of a convex-cocompact affine subgroup $\Gamma \le G'_L$
is a compact subset of $\mathrm{St}(L) \setminus \{L\}$. -/
theorem tauModLimitSet_subset_quadricAtInfinity_sdiff_singleton
    {Γ : Subgroup (OrthogonalGroup n)} (hΓ : Γ ≤ F.HoroballStabilizer)
    (hfaith : Function.Injective (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)))
    (hcc : F.IsConvexCocompact (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)).range) :
    tauModLimitSet Γ ⊆ QuadricAtInfinity F.L \ {F.L} ∧ IsCompact (tauModLimitSet Γ) := by
  have hL := F.not_mem_tauModLimitSet_of_convexCocompact hΓ hfaith hcc
  exact ⟨fun M hM ↦ ⟨lemma_limitSet_subset_quadricAtInfinity F hΓ hM, fun h ↦ hL (h ▸ hM)⟩,
    isCompact_tauModLimitSet Γ⟩

/-- Conjugating a subgroup $\Gamma \le O(V, q)$ by central dilations transforms the
$\tau_{\mathrm{mod}}$-limit set equivariantly by the ratio dilation. -/
theorem tauModLimitSet_conj_centralDilation (Γ : Subgroup (OrthogonalGroup n))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    (F.centralDilation (t₂ / t₁) (div_pos ht₂ ht₁) • ·) ''
      tauModLimitSet (Γ.map (MulAut.conj (F.centralDilation t₁ ht₁)).toMonoidHom) =
      tauModLimitSet (Γ.map (MulAut.conj (F.centralDilation t₂ ht₂)).toMonoidHom) := by
  rw [tauModLimitSet_conj, tauModLimitSet_conj, ← Set.image_comp]
  congr 1
  ext L'
  simp only [Function.comp_apply, ← mul_smul, F.centralDilation_mul]
  have hmul : t₂ / t₁ * t₁ = t₂ := div_mul_cancel₀ t₂ (ne_of_gt ht₁)
  congr 1
  simp [hmul]

end OppositeFrame

/-! ### Part 3: Discontinuity Corollary and Main Theorem -/

/-- For any subgroup $\Gamma \le G'_L$ whose linear projection to $O(V', q')$ is faithful and
convex-cocompact, $\mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$ is a proper closed subset
of $\mathrm{F}_1$ avoiding a point of $L^{\mathrm{opp}}$, and $\Gamma$ acts properly
discontinuously on its open complement $\mathrm{F}_1 \setminus
\mathrm{Th}(\Lambda_{\tau_{\mathrm{mod}}}(\Gamma))$. -/
theorem cor_convexCocompact_discontinuity {n : ℕ} (F : OppositeFrame n)
    {Γ : Subgroup (OrthogonalGroup n)} (hΓ : Γ ≤ F.HoroballStabilizer)
    (hfaith : Function.Injective (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)))
    (hcc : F.IsConvexCocompact (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)).range) :
    thickening (tauModLimitSet Γ) ≠ Set.univ ∧
    (∃ M ∈ OppositeCell F.L, M ∉ thickening (tauModLimitSet Γ)) ∧
    IsOpen (thickening (tauModLimitSet Γ))ᶜ ∧
    ProperlyDiscontinuousSMul Γ (DiscontinuityDomain Γ) :=
  prop_pd F hΓ
    (F.isTauModRegular_of_convexCocompact hΓ hfaith hcc)
    (F.not_mem_tauModLimitSet_of_convexCocompact hΓ hfaith hcc)

private theorem finite_lorentzOrthGroup_one : Finite (LorentzOrthGroup 1) := by
  let f : LorentzOrthGroup 1 → Bool := fun A ↦ decide (0 < (A.1 (1, 0)).1)
  refine Finite.of_injective f ?_
  intro A B hAB
  have hsq : ∀ C : LorentzOrthGroup 1, (C.1 (1, 0)).1 = 1 ∨ (C.1 (1, 0)).1 = -1 := by
    intro C
    have hq := (mem_lorentzOrthGroup_iff C.1).mp C.2 (1, 0)
    rw [lorentzQuadFormStd_apply, lorentzQuadFormStd_apply] at hq
    have hz1 : ∑ i : Fin (1 - 1), (C.1 (1, 0)).2 i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
    have hz2 : ∑ i : Fin (1 - 1), ((1, 0) : LorentzSpace 1).2 i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
    rw [hz1, hz2] at hq
    have h1 : (C.1 (1, 0)).1 ^ 2 = 1 := by linarith
    exact sq_eq_one_iff.mp h1
  have hfirst : (A.1 (1, 0)).1 = (B.1 (1, 0)).1 := by
    dsimp only [f] at hAB
    rcases hsq A with hA | hA <;> rcases hsq B with hB | hB
    · rw [hA, hB]
    · rw [hA, hB] at hAB; norm_num at hAB
    · rw [hA, hB] at hAB; norm_num at hAB
    · rw [hA, hB]
  have hvec : A.1 (1, 0) = B.1 (1, 0) :=
    Prod.ext hfirst (PiLp.ext fun i ↦ Fin.elim0 i)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  have hw : w = w.1 • ((1, 0) : LorentzSpace 1) :=
    Prod.ext (by simp) (PiLp.ext fun i ↦ Fin.elim0 i)
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  simp only [map_smul, hvec]

/-- **Main Theorem**: Let $d \ge 1$ and let $\Gamma \le \mathrm{Isom}(\mathbb{R}^{1, d-1})$ be a
subgroup of the Lorentzian affine group whose linear part $\Gamma \to O(1, d - 1)$ is injective
with convex-cocompact image. Then there exists a nonempty open $\Gamma$-invariant subset
$\Omega \subseteq \mathbb{R}^{1, d-1}$ on which $\Gamma$ acts properly discontinuously. -/
theorem thm_main {d : ℕ} (hd : 1 ≤ d) (Γ : Subgroup (LorentzAffineGroup d))
    (hfaith : Function.Injective ((LorentzAffineGroup.linearProj d).domRestrict Γ))
    (hcc : StdIsConvexCocompact d (Γ.map (LorentzAffineGroup.linearProj d))) :
    ∃ (Ω : Set (LorentzSpace d)) (hΩ_inv : ∀ γ ∈ Γ, ∀ x ∈ Ω, γ • x ∈ Ω),
      Ω.Nonempty ∧ IsOpen Ω ∧
      ProperlyDiscontinuousSMul Γ (InvariantDomain Γ Ω hΩ_inv) := by
  by_cases hd2 : 2 ≤ d
  · let F := stdOppositeFrame (d - 2)
    let emb : LorentzAffineGroup d →* OrthogonalGroup (d - 2) :=
      F.HoroballStabilizer.subtype.comp (stdHoroballEmbed d hd2)
    have hemb_inj : Function.Injective emb :=
      Subtype.val_injective.comp (stdHoroballEmbed_injective d hd2)
    let Γ' : Subgroup (OrthogonalGroup (d - 2)) := Γ.map emb
    let eΓ : Γ ≃* Γ' := Γ.equivMapOfInjective emb hemb_inj
    have hΓ' : Γ' ≤ F.HoroballStabilizer := by
      rintro _ ⟨g, _, rfl⟩
      exact (stdHoroballEmbed d hd2 g).2
    let ℓ : Γ' →* F.LorentzOrthogonalGroup := F.horoballLinearProj.comp (Subgroup.inclusion hΓ')
    have hℓ_eΓ : ∀ g : Γ, ℓ (eΓ g) = stdLorentzOrthIso d hd2 g.1.lin := fun g ↦
      horoballLinearProj_stdHoroballEmbed d hd2 g.1
    have hfaith' : Function.Injective ℓ := by
      intro x y hxy
      apply eΓ.symm.injective
      apply hfaith
      apply (stdLorentzOrthIso d hd2).injective
      have hx : ℓ (eΓ (eΓ.symm x)) = ℓ x := by rw [eΓ.apply_symm_apply]
      have hy : ℓ (eΓ (eΓ.symm y)) = ℓ y := by rw [eΓ.apply_symm_apply]
      change stdLorentzOrthIso d hd2 (LorentzAffineGroup.linearProj d (eΓ.symm x).1) =
        stdLorentzOrthIso d hd2 (LorentzAffineGroup.linearProj d (eΓ.symm y).1)
      rw [LorentzAffineGroup.linearProj_apply, LorentzAffineGroup.linearProj_apply,
        ← hℓ_eΓ, ← hℓ_eΓ, hx, hy, hxy]
    have hrange_eq : ℓ.range =
        (Γ.map (LorentzAffineGroup.linearProj d)).map (stdLorentzOrthIso d hd2).toMonoidHom := by
      ext A
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨(eΓ.symm x).1.lin,
          ⟨(eΓ.symm x).1, (eΓ.symm x).2, LorentzAffineGroup.linearProj_apply d _⟩, ?_⟩
        rw [MulEquiv.coe_toMonoidHom, ← hℓ_eΓ, eΓ.apply_symm_apply]
      · rintro ⟨B, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨eΓ ⟨g, hg⟩, ?_⟩
        rw [hℓ_eΓ, MulEquiv.coe_toMonoidHom, LorentzAffineGroup.linearProj_apply]
    have hcc' : F.IsConvexCocompact ℓ.range := by
      rw [hrange_eq]
      exact (stdIsConvexCocompact_iff_oppositeFrame d hd2 _).mp hcc
    obtain ⟨_, ⟨M, hM_opp, hM_not⟩, hopen, hpd⟩ :=
      cor_convexCocompact_discontinuity F hΓ' hfaith' hcc'
    let f : LorentzSpace d → F1 (d - 2) := fun w ↦ F.schubertMap (stdLorentzIso d hd2 w)
    have hf_cont : Continuous f :=
      F.continuous_schubertMap.comp
        (stdLorentzIso d hd2).toLinearMap.continuous_of_finiteDimensional
    let Ω : Set (LorentzSpace d) := f ⁻¹' (thickening (tauModLimitSet Γ'))ᶜ
    have hΩ_inv : ∀ γ ∈ Γ, ∀ x ∈ Ω, γ • x ∈ Ω := by
      intro γ hγ x hx
      change f (γ • x) ∉ thickening (tauModLimitSet Γ')
      have hsmul : f (γ • x) = emb γ • f x :=
        (stdHoroballEmbed_smul_schubertMap d hd2 γ x).symm
      rw [hsmul]
      exact not_mem_thickening_tauModLimitSet_smul (Subgroup.mem_map_of_mem emb hγ) hx
    refine ⟨Ω, hΩ_inv, ?_, hopen.preimage hf_cont, ?_⟩
    · let w₀ : LorentzSpace d :=
        (stdLorentzIso d hd2).symm (F.schubertCellHomeomorph.symm ⟨M, hM_opp⟩)
      refine ⟨w₀, ?_⟩
      change f w₀ ∉ thickening (tauModLimitSet Γ')
      have hfw : f w₀ = M := by
        dsimp only [f, w₀]
        rw [(stdLorentzIso d hd2).apply_symm_apply, ← F.coe_schubertCellMap,
          ← F.schubertCellHomeomorph_apply, F.schubertCellHomeomorph.apply_symm_apply]
      rwa [hfw]
    · let ψ : InvariantDomain Γ Ω hΩ_inv → DiscontinuityDomain Γ' :=
        fun x ↦ ⟨f x.val, x.mem⟩
      have hψ_cont : Continuous ψ :=
        continuous_induced_rng.mpr (hf_cont.comp InvariantDomain.continuous_val)
      have hψ_eq : ∀ (γ : Γ) (x : InvariantDomain Γ Ω hΩ_inv), ψ (γ • x) = eΓ γ • ψ x := by
        intro γ x
        cases x with
        | mk val mem =>
          change (⟨f (γ.1 • val), _⟩ : DiscontinuityDomain Γ') = ⟨emb γ.1 • f val, _⟩
          congr 1
          exact (stdHoroballEmbed_smul_schubertMap d hd2 γ.1 val).symm
      refine ⟨fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
      have hfin := hpd.finite_disjoint_inter_image (hK₁.image hψ_cont) (hK₂.image hψ_cont)
      refine (hfin.preimage eΓ.injective.injOn).subset ?_
      rintro γ ⟨y, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨ψ (γ • x), ⟨ψ x, ⟨x, hx, rfl⟩, (hψ_eq γ x).symm⟩, ⟨γ • x, hy, rfl⟩⟩
  · have hd1 : d = 1 := by omega
    subst hd1
    have : Finite (LorentzOrthGroup 1) := finite_lorentzOrthGroup_one
    have : Finite Γ := Finite.of_injective _ hfaith
    let hΩ_inv : ∀ γ ∈ Γ, ∀ x ∈ (Set.univ : Set (LorentzSpace 1)), γ • x ∈ Set.univ :=
      fun _ _ _ _ ↦ trivial
    refine ⟨Set.univ, hΩ_inv, Set.univ_nonempty, isOpen_univ,
      ⟨fun _ _ ↦ Set.toFinite _⟩⟩

end Papers.arxiv_2301_03707
