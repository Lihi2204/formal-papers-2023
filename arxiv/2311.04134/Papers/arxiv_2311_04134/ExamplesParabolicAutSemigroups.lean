module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel D. Contreras, Santiago
   Díaz-Madrigal, Pavel Gumenyuk, "Centralizers of non-elliptic univalent self-maps and the
   embeddability problem in the unit disc", arXiv:2311.04134, https://arxiv.org/abs/2311.04134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04134.Examples
public import Papers.arxiv_2311_04134.ExamplesLift
public import Papers.arxiv_2311_04134.ParabolicPositiveStepSMap

/-!
# Continuous One-Parameter Semigroups in Parabolic Centralizers (`arXiv:2311.04134`, §8)

Split from `Papers/arxiv_2311_04134/Examples.lean`: formalization of the continuous one-parameter
semigroup correspondence and dichotomy for parabolic automorphisms (`EX_parab-autom` in
`main.tex`, lines 1608–1629):
`CentralizerSemigroup`, `FixZeroSemigroup`, `parabAutSemigroupEquiv`,
`parabAutSemigroupEquiv_apply`, and `centralizerSemigroup_dichotomy`.

All proofs rely exclusively on standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped Papers.arxiv_2311_04134 ContDiff Manifold

/-! ### Continuous One-Parameter Semigroups in `Z(φ)` and Dichotomy (`EX_parab-autom`) -/

section SemigroupCorrespondenceAndDichotomy

private lemma uhpSemigroupToDisc_eq (Ψ : ℝ → ℂ → ℂ) (t : ℝ) (z : ℂ) :
    uhpSemigroupToDisc Ψ t z =
      (Ψ t (I * (1 + z) / (1 - z)) - I) / (Ψ t (I * (1 + z) / (1 - z)) + I) := rfl

/-- Continuous one-parameter semigroups in `discCentralizer φ`. -/
@[expose] def CentralizerSemigroup (φ : UnivalentSelfMap unitDisc) : Type :=
  {ψ : {t : ℝ // 0 ≤ t} → discCentralizer φ //
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
      ∀ (t : ℝ) (ht : 0 ≤ t), (ψ ⟨t, ht⟩ : UnivalentSelfMap unitDisc) = semigroupSelfMap hΦ ht}

/-- Continuous one-parameter semigroups in `unitDiscFixZero`. -/
@[expose] def FixZeroSemigroup : Type :=
  {f : {t : ℝ // 0 ≤ t} → unitDiscFixZero //
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
      ∀ (t : ℝ) (ht : 0 ≤ t), (f ⟨t, ht⟩ : UnivalentSelfMap unitDisc) = semigroupSelfMap hΦ ht}

private lemma tendstoLocallyUniformlyOn_conj_open {U V : Set ℂ} {f g : ℂ → ℂ} {H : ℝ → ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hg_cont : ContinuousOn g U) (hf_cont : ContinuousOn f V)
    (hg_maps : MapsTo g U V) (hfg : ∀ u ∈ U, f (g u) = u)
    (hH : TendstoLocallyUniformlyOn H id (𝓝[≥] 0) V) :
    TendstoLocallyUniformlyOn (fun t u ↦ f (H t (g u))) id (𝓝[≥] 0) U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]; intro K hKU hKc
  have hKc' := hKc.image_of_continuousOn (hg_cont.mono hKU)
  obtain ⟨δ, hδ, hthick⟩ := hKc'.exists_thickening_subset_open hV
    ((image_mono hKU).trans hg_maps.image_subset)
  have hf_uc := hKc'.cthickening.uniformContinuousOn_of_continuous (hf_cont.mono
    ((cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hthick))
  have hHunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hH (g '' K)
    ((image_mono hKU).trans hg_maps.image_subset) hKc'
  rw [Metric.tendstoUniformlyOn_iff] at hHunif ⊢; intro ε hε
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε hε
  filter_upwards [hHunif (min η (δ / 2)) (lt_min hη (half_pos hδ))] with t ht u huK
  have hgu : g u ∈ g '' K := mem_image_of_mem g huK
  have hd : dist (H t (g u)) (g u) < min η (δ / 2) := by simpa [dist_comm] using ht (g u) hgu
  rw [show id u = f (g u) from (hfg u (hKU huK)).symm, dist_comm]
  exact hη_unif _ (mem_cthickening_of_dist_le _ (g u) _ _ hgu (hd.le.trans (min_le_right _ _)))
    _ (self_subset_cthickening _ hgu) (hd.trans_le (min_le_left _ _))

private lemma eq_const_of_continuousOn_Ici_intValued {D : ℝ → ℂ} (hDc : ContinuousOn D (Ici 0))
    (hDz : ∀ s ≥ 0, ∃ k : ℤ, D s = k) (hD0 : D 0 = 0) : ∀ s ≥ 0, D s = 0 := by
  have hz {m : ℤ} (hm : ‖(m : ℂ)‖ ≤ 1 / 2) : m = 0 := by_contra fun h0 ↦ by
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [← ofReal_intCast, norm_real, Real.norm_eq_abs] at hm; linarith
  have hsub : D '' Ici 0 ⊆ ball (0 : ℂ) (1 / 2) :=
    (isPreconnected_Ici.image D hDc).subset_left_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl (disjoint_compl_right_iff_subset.mpr ball_subset_closedBall)
      (by rintro _ ⟨s, hs, rfl⟩; obtain ⟨m, hm⟩ := hDz s hs; rw [hm]
          exact (eq_or_ne m 0).elim (fun e ↦ Or.inl (by simp [e]))
            fun h0 ↦ Or.inr fun h1 ↦ h0 (hz (by simpa [mem_closedBall] using h1)))
      ⟨0, ⟨⟨0, le_rfl, hD0⟩, mem_ball_self (by norm_num)⟩⟩
  intro s hs; obtain ⟨m, hm⟩ := hDz s hs
  exact hm.trans (by simp [hz (by simpa [mem_ball, hm] using hsub ⟨s, hs, rfl⟩ : _ < _).le])

private lemma centralizerSemigroup_to_uhp_and_fixZero {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) {ψ : ℝ → ℂ → ℂ}
    (hψ : Complex.IsHolomorphicSemigroup ψ)
    (hcent : ∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hψ ht ∈ discCentralizer φ) :
    ∃ (Ψ : ℝ → ℂ → ℂ) (_hΨ : IsHolomorphicSemigroupUHP Ψ)
      (f : ℝ → ℂ → ℂ) (hf : Complex.IsHolomorphicSemigroup f),
      (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) ∧
      (∀ t (ht : 0 ≤ t), ∀ z : unitDisc,
        koenigsFun φ ⟨ψ t z.1, hψ.mapsTo ht z.2⟩ = Ψ t (koenigsFun φ z)) ∧
      (∀ t ≥ 0, f t 0 = 0) ∧
      (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = f t (expTwoPiI w)) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t),
        semigroupSelfMap hf ht =
          (parabAutQuotientMap hφ haut ⟨semigroupSelfMap hψ ht, hcent t ht⟩).1) := by
  have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
  let hC := discToComplexFun (koenigsFun φ)
  let hInv := Function.invFunOn hC unitDisc
  have hC_maps : MapsTo hC unitDisc upperHalfPlaneSet := fun z hz ↦ by
    rw [← hdom]; exact koenigsDom_eq_image_discToComplexFun φ ▸ ⟨z, hz, rfl⟩
  have hInv_maps : MapsTo hInv upperHalfPlaneSet unitDisc := fun w hw ↦
    Function.invFunOn_mem (by
      dsimp only [hC]; rw [← Set.mem_image, ← koenigsDom_eq_image_discToComplexFun φ, hdom]
      exact hw)
  have hInv_diff : DifferentiableOn ℂ hInv upperHalfPlaneSet :=
    hdom ▸ differentiableOn_invFunOn_koenigsFun φ
  have hC_diff := differentiableOn_discToComplexFun_koenigsFun φ
  have hC_Inv : ∀ w ∈ upperHalfPlaneSet, hC (hInv w) = w := fun w hw ↦
    Function.invFunOn_eq (by
      dsimp only [hC]; rw [← Set.mem_image, ← koenigsDom_eq_image_discToComplexFun φ, hdom]
      exact hw)
  have hInv_C : ∀ z ∈ unitDisc, hInv (hC z) = z := fun z hz ↦
    (injOn_discToComplexFun_koenigsFun φ).leftInvOn_invFunOn hz
  let Ψ : ℝ → ℂ → ℂ := fun t w ↦ hC (ψ t (hInv w))
  have hΨ : IsHolomorphicSemigroupUHP Ψ := isHolomorphicSemigroupUHP_iff.mpr
    ⟨fun t ht ↦ ⟨hC_diff.comp ((hψ.differentiableOn ht).comp hInv_diff hInv_maps)
        fun w hw ↦ hψ.mapsTo ht (hInv_maps hw),
        fun w hw ↦ hC_maps (hψ.mapsTo ht (hInv_maps hw))⟩,
      fun w hw ↦ by dsimp only [Ψ, id]; rw [hψ.zero_apply (hInv_maps hw), hC_Inv w hw],
      fun t ht s hs w hw ↦ by
        dsimp only [Ψ, Function.comp_apply]
        rw [hInv_C _ (hψ.mapsTo hs (hInv_maps hw)), hψ.add_apply ht hs (hInv_maps hw)],
      tendstoLocallyUniformlyOn_conj_open isOpen_upperHalfPlaneSet isOpen_ball
        hInv_diff.continuousOn hC_diff.continuousOn hInv_maps hC_Inv hψ.tendstoLocallyUniformlyOn⟩
  have hΨ_inter : ∀ t (ht : 0 ≤ t), ∀ z : unitDisc,
      koenigsFun φ ⟨ψ t z.1, hψ.mapsTo ht z.2⟩ = Ψ t (koenigsFun φ z) := fun t ht z ↦ by
    dsimp only [Ψ]
    rw [← discToComplexFun_apply (koenigsFun φ) z]
    change koenigsFun φ ⟨ψ t z.1, hψ.mapsTo ht z.2⟩ = hC (ψ t (hInv (hC z.1)))
    rw [hInv_C z.1 z.2, ← discToComplexFun_apply_of_mem (koenigsFun φ) (hψ.mapsTo ht z.2)]
  have hΨ_per : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1 := fun t ht w hw ↦ by
    obtain ⟨z, hz⟩ : w ∈ koenigsDom φ := hdom ▸ hw
    have hzw1 : koenigsFun φ (φ z) = w + 1 := by
      rw [koenigsFun_intertwine_of_isNonElliptic hφ.1 z, hz]
    rw [← hzw1, ← hz, ← hΨ_inter t ht (φ z), ← hΨ_inter t ht z]
    have hcomm := mem_discCentralizer_iff_forall.mp (hcent t ht) z
    have hpt : (⟨ψ t (φ z : ℂ), hψ.mapsTo ht (φ z).2⟩ : unitDisc) =
        φ ⟨ψ t z.1, hψ.mapsTo ht z.2⟩ := by
      have h1 : (⟨ψ t (φ z : ℂ), hψ.mapsTo ht (φ z).2⟩ : unitDisc) =
          semigroupSelfMap hψ ht (φ z) := Subtype.ext (coe_semigroupSelfMap hψ ht (φ z)).symm
      have h2 : (⟨ψ t z.1, hψ.mapsTo ht z.2⟩ : unitDisc) =
          semigroupSelfMap hψ ht z := Subtype.ext (coe_semigroupSelfMap hψ ht z).symm
      rw [h1, h2, ← hcomm]
    rw [hpt, koenigsFun_intertwine_of_isNonElliptic hφ.1]
  obtain ⟨f, hf, hf0, hlift, -⟩ := existsUnique_discSemigroup_of_uhpSemigroup_periodic hΨ hΨ_per
  refine ⟨Ψ, hΨ, f, hf, hΨ_per, hΨ_inter, hf0, hlift, fun t ht ↦ ?_⟩
  refine UnivalentMap.ext fun z ↦ Subtype.ext ?_
  have heq := eqOn_unitDisc_of_comp_expTwoPiI_eq (g := Ψ t)
    (f₁ := (semigroupSelfMap hf ht).toComplexFun)
    (f₂ := ((parabAutQuotientMap hφ haut ⟨semigroupSelfMap hψ ht, hcent t ht⟩).1 :
      UnivalentSelfMap unitDisc).toComplexFun)
    (by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
      exact hf0 t ht)
    (by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
      exact congrArg Subtype.val (parabAutQuotientMap hφ haut
        ⟨semigroupSelfMap hψ ht, hcent t ht⟩).2)
    (fun w hw ↦ by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
        coe_semigroupSelfMap, hlift t ht w hw])
    (fun w hw ↦ ?_) z.2
  · rw [← UnivalentMap.toComplexFun_apply_of_mem _ z.2,
      ← UnivalentMap.toComplexFun_apply_of_mem _ z.2]
    exact heq
  · obtain ⟨u, hu⟩ : w ∈ koenigsDom φ := hdom ▸ hw
    rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
      parabAutQuotientMap_apply_expTwoPiI hφ haut hsign _ hw hu, ← hu, ← hΨ_inter t ht u]
    rfl

private lemma uhp_lift_to_centralizerSemigroup {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) {f : ℝ → ℂ → ℂ}
    (hf : Complex.IsHolomorphicSemigroup f) (hf0 : ∀ t ≥ 0, f t 0 = 0) :
    ∃ (Ψ : ℝ → ℂ → ℂ) (_hΨ : IsHolomorphicSemigroupUHP Ψ)
      (ψ : ℝ → ℂ → ℂ) (hψ : Complex.IsHolomorphicSemigroup ψ)
      (hcent : ∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hψ ht ∈ discCentralizer φ),
      (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) ∧
      (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = f t (expTwoPiI w)) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t),
        (parabAutQuotientMap hφ haut ⟨semigroupSelfMap hψ ht, hcent t ht⟩).1 =
          semigroupSelfMap hf ht) := by
  obtain ⟨Ψ, hΨ, hΨ_per, hlift, -⟩ := existsUnique_uhpSemigroup_of_discSemigroup_fixZero hf hf0
  have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
  let hC := discToComplexFun (koenigsFun φ)
  let hInv := Function.invFunOn hC unitDisc
  have hC_maps : MapsTo hC unitDisc upperHalfPlaneSet := fun z hz ↦ by
    rw [← hdom]; exact koenigsDom_eq_image_discToComplexFun φ ▸ ⟨z, hz, rfl⟩
  have hInv_maps : MapsTo hInv upperHalfPlaneSet unitDisc := fun w hw ↦
    Function.invFunOn_mem (by
      dsimp only [hC]; rw [← Set.mem_image, ← koenigsDom_eq_image_discToComplexFun φ, hdom]
      exact hw)
  have hInv_diff : DifferentiableOn ℂ hInv upperHalfPlaneSet :=
    hdom ▸ differentiableOn_invFunOn_koenigsFun φ
  have hC_diff := differentiableOn_discToComplexFun_koenigsFun φ
  have hC_Inv : ∀ w ∈ upperHalfPlaneSet, hC (hInv w) = w := fun w hw ↦
    Function.invFunOn_eq (by
      dsimp only [hC]; rw [← Set.mem_image, ← koenigsDom_eq_image_discToComplexFun φ, hdom]
      exact hw)
  have hInv_C : ∀ z ∈ unitDisc, hInv (hC z) = z := fun z hz ↦
    (injOn_discToComplexFun_koenigsFun φ).leftInvOn_invFunOn hz
  let ψ : ℝ → ℂ → ℂ := fun t z ↦ hInv (Ψ t (hC z))
  have hψ : Complex.IsHolomorphicSemigroup ψ := Complex.isHolomorphicSemigroup_iff.mpr
    ⟨fun t ht ↦ ⟨hInv_diff.comp ((hΨ.differentiableOn ht).comp hC_diff hC_maps)
        fun z hz ↦ hΨ.mapsTo ht (hC_maps hz),
        fun z hz ↦ hInv_maps (hΨ.mapsTo ht (hC_maps hz))⟩,
      fun z hz ↦ by dsimp only [ψ, id]; rw [hΨ.zero_apply (hC_maps hz), hInv_C z hz],
      fun t ht s hs z hz ↦ by
        dsimp only [ψ, Function.comp_apply]
        rw [hC_Inv _ (hΨ.mapsTo hs (hC_maps hz)), hΨ.add_apply ht hs (hC_maps hz)],
      tendstoLocallyUniformlyOn_conj_open isOpen_ball isOpen_upperHalfPlaneSet
        hC_diff.continuousOn hInv_diff.continuousOn hC_maps hInv_C hΨ.tendstoLocallyUniformlyOn⟩
  have hψ_koen : ∀ (t : ℝ) (ht : 0 ≤ t) (z : unitDisc),
      koenigsFun φ (semigroupSelfMap hψ ht z) = Ψ t (koenigsFun φ z) := fun t ht z ↦ by
    change koenigsFun φ ⟨hInv (Ψ t (hC z.1)), hInv_maps (hΨ.mapsTo ht (hC_maps z.2))⟩ = _
    rw [← discToComplexFun_apply_of_mem (koenigsFun φ) (hInv_maps (hΨ.mapsTo ht (hC_maps z.2)))]
    change hC (hInv (Ψ t (hC z.1))) = Ψ t (koenigsFun φ z)
    rw [hC_Inv _ (hΨ.mapsTo ht (hC_maps z.2))]; dsimp only [hC]; rw [discToComplexFun_apply]
  have hcent : ∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hψ ht ∈ discCentralizer φ := fun t ht ↦
    mem_discCentralizer_iff_forall.mpr fun z ↦ koenigsFun_injective φ <| by
      rw [koenigsFun_intertwine_of_isNonElliptic hφ.1, hψ_koen t ht z, hψ_koen t ht (φ z),
        koenigsFun_intertwine_of_isNonElliptic hφ.1, hΨ_per t ht (koenigsFun φ z) (by
          rw [← hdom]; exact ⟨z, rfl⟩)]
  refine ⟨Ψ, hΨ, ψ, hψ, hcent, hΨ_per, hlift, fun t ht ↦ ?_⟩
  refine UnivalentMap.ext fun z ↦ Subtype.ext ?_
  have heq := eqOn_unitDisc_of_comp_expTwoPiI_eq (g := Ψ t)
    (f₁ := ((parabAutQuotientMap hφ haut ⟨semigroupSelfMap hψ ht, hcent t ht⟩).1 :
      UnivalentSelfMap unitDisc).toComplexFun)
    (f₂ := (semigroupSelfMap hf ht).toComplexFun)
    (by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
      exact congrArg Subtype.val (parabAutQuotientMap hφ haut
        ⟨semigroupSelfMap hψ ht, hcent t ht⟩).2)
    (by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]
      exact hf0 t ht)
    (fun w hw ↦ ?_)
    (fun w hw ↦ by
      rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
        coe_semigroupSelfMap, hlift t ht w hw]) z.2
  · rw [← UnivalentMap.toComplexFun_apply_of_mem _ z.2,
      ← UnivalentMap.toComplexFun_apply_of_mem _ z.2]
    exact heq
  · obtain ⟨u, hu⟩ : w ∈ koenigsDom φ := hdom ▸ hw
    rw [UnivalentMap.toComplexFun_apply_of_mem _ (expTwoPiI_mem_unitDisc_iff.mpr hw),
      parabAutQuotientMap_apply_expTwoPiI hφ haut hsign _ hw hu, hψ_koen t ht u, hu]

private lemma conj_isHolomorphicSemigroup {ψ : ℝ → ℂ → ℂ} (hψ : Complex.IsHolomorphicSemigroup ψ) :
    Complex.IsHolomorphicSemigroup (fun t z ↦ starRingEnd ℂ (ψ t (starRingEnd ℂ z))) := by
  refine Complex.isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦ ⟨?_, fun z hz ↦ ?_⟩,
    fun z hz ↦ ?_, fun t ht s hs z hz ↦ ?_, ?_⟩
  · have hd := differentiableOn_conj_comp_conj (hψ.differentiableOn ht)
    change DifferentiableOn ℂ _ (starRingEnd ℂ ⁻¹' unitDisc) at hd
    rwa [show starRingEnd ℂ ⁻¹' unitDisc =
      unitDisc from by ext w; exact conj_mem_unitDisc_iff] at hd
  · exact conj_mem_unitDisc_iff.mpr (hψ.mapsTo ht (conj_mem_unitDisc_iff.mpr hz))
  · dsimp only [id]; rw [hψ.zero_apply (conj_mem_unitDisc_iff.mpr hz), conj_conj]
  · dsimp only [Function.comp_apply]; rw [conj_conj,
      hψ.add_apply ht hs (conj_mem_unitDisc_iff.mpr hz)]
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hKD hKc
    have hKc' := hKc.image continuous_conj
    have hK'D : starRingEnd ℂ '' K ⊆ unitDisc := by
      rintro _ ⟨z, hzK, rfl⟩; exact conj_mem_unitDisc_iff.mpr (hKD hzK)
    have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      hψ.tendstoLocallyUniformlyOn _ hK'D hKc'
    rw [Metric.tendstoUniformlyOn_iff] at hU ⊢; intro ε hε
    filter_upwards [hU ε hε] with t ht z hzK
    have h1 := ht (starRingEnd ℂ z) ⟨z, hzK, rfl⟩
    rw [dist_eq_norm] at h1 ⊢
    dsimp only [id]
    rwa [← Complex.norm_conj (z - starRingEnd ℂ (ψ t (starRingEnd ℂ z))), map_sub, conj_conj]

/-- **Example `\label{EX_parab-autom}` (1-to-1 semigroup correspondence)**:
for any parabolic automorphism `φ`, `parabAutQuotientMap` induces a bijection
`CentralizerSemigroup φ ≃ FixZeroSemigroup` between continuous one-parameter semigroups in
`discCentralizer φ` and continuous one-parameter semigroups in `unitDiscFixZero`. -/
def parabAutSemigroupEquiv {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) :
    CentralizerSemigroup φ ≃ FixZeroSemigroup := by
  let toFun : CentralizerSemigroup φ → FixZeroSemigroup := fun ψ ↦
    ⟨fun t ↦ parabAutQuotientMap hφ haut (ψ.1 t), by
      obtain ⟨Φ, hΦ, hΦ_eq⟩ := ψ.2
      by_cases hsign : canonicalHalfPlaneSign φ = true
      · obtain ⟨_, _, f, hf, _, _, _, _, hf_eq⟩ :=
          centralizerSemigroup_to_uhp_and_fixZero hφ haut hsign hΦ fun t ht ↦ by
            rw [← hΦ_eq t ht]; exact (ψ.1 ⟨t, ht⟩).2
        refine ⟨f, hf, fun t ht ↦ ?_⟩
        have hsub : ψ.1 ⟨t, ht⟩ = ⟨semigroupSelfMap hΦ ht, by
            rw [← hΦ_eq t ht]; exact (ψ.1 ⟨t, ht⟩).2⟩ := Subtype.ext (hΦ_eq t ht)
        dsimp only; rw [hsub, ← hf_eq t ht]
      · have hs := Bool.eq_false_iff.mpr hsign
        have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
        let Φc : ℝ → ℂ → ℂ := fun t z ↦ starRingEnd ℂ (Φ t (starRingEnd ℂ z))
        have hΦc := conj_isHolomorphicSemigroup hΦ
        have hcentc : ∀ (t : ℝ) (ht : 0 ≤ t),
            semigroupSelfMap hΦc ht ∈ discCentralizer (conjUnivalentSelfMap φ) := fun t ht ↦ by
          have h1 : semigroupSelfMap hΦc ht = conjUnivalentSelfMap (semigroupSelfMap hΦ ht) := by
            ext z; rw [coe_semigroupSelfMap, conjUnivalentSelfMap_apply, coe_semigroupSelfMap]
          rw [h1]; exact mem_discCentralizer_conj_iff.mp (hΦ_eq t ht ▸ (ψ.1 ⟨t, ht⟩).2)
        obtain ⟨_, _, fc, hfc, _, _, _, _, hfc_eq⟩ :=
          centralizerSemigroup_to_uhp_and_fixZero (isParabolic_conj_iff.mpr hφ)
            (isAutomorphism_conj_of haut)
            (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1 hΦc hcentc
        refine ⟨fun t z ↦ starRingEnd ℂ (fc t (starRingEnd ℂ z)),
          conj_isHolomorphicSemigroup hfc, fun t ht ↦ ?_⟩
        have heq_f : semigroupSelfMap (conj_isHolomorphicSemigroup hfc) ht =
            conjUnivalentSelfMap (semigroupSelfMap hfc ht) := by
          ext z; rw [coe_semigroupSelfMap, conjUnivalentSelfMap_apply, coe_semigroupSelfMap]
        have hqm := parabAutQuotientMap_coe_of_ne_true hφ haut hsign (ψ.1 ⟨t, ht⟩)
        rw [hqm, heq_f]; congr 1
        have hsub : (⟨conjUnivalentSelfMap (ψ.1 ⟨t, ht⟩).1,
            mem_discCentralizer_conj_iff.mp (ψ.1 ⟨t, ht⟩).2⟩ :
              discCentralizer (conjUnivalentSelfMap φ)) =
            ⟨semigroupSelfMap hΦc ht, hcentc t ht⟩ := by
          apply Subtype.ext; ext z
          rw [conjUnivalentSelfMap_apply, coe_semigroupSelfMap, hΦ_eq t ht]; rfl
        rw [hsub, ← hfc_eq t ht]⟩
  have hinj : Injective toFun := by
    intro ψ₁ ψ₂ heq
    obtain ⟨Φ₁, hΦ₁, h₁⟩ := ψ₁.2; obtain ⟨Φ₂, hΦ₂, h₂⟩ := ψ₂.2
    have hcont₁ := hΦ₁.isInfinitesimalGeneratorOf_neg_semigroupVelocity.continuousOn_t
      zero_mem_unitDisc
    have hcont₂ := hΦ₂.isInfinitesimalGeneratorOf_neg_semigroupVelocity.continuousOn_t
      zero_mem_unitDisc
    let D : ℝ → ℂ := fun t ↦ if ht : 0 ≤ t then
      koenigsFun φ ⟨Φ₁ t 0, hΦ₁.mapsTo ht zero_mem_unitDisc⟩ -
        koenigsFun φ ⟨Φ₂ t 0, hΦ₂.mapsTo ht zero_mem_unitDisc⟩ else 0
    have hDc : ContinuousOn D (Ici 0) := by
      let kC := discToComplexFun (koenigsFun φ)
      have hk_cont : ContinuousOn kC unitDisc :=
        (differentiableOn_discToComplexFun_koenigsFun φ).continuousOn
      have hsub : ContinuousOn (fun t ↦ kC (Φ₁ t 0) - kC (Φ₂ t 0)) (Ici 0) :=
        (hk_cont.comp hcont₁ fun t ht ↦ hΦ₁.mapsTo ht zero_mem_unitDisc).sub
          (hk_cont.comp hcont₂ fun t ht ↦ hΦ₂.mapsTo ht zero_mem_unitDisc)
      exact hsub.congr fun t (ht : 0 ≤ t) ↦ by
        dsimp only [D, kC]
        rw [dite_eq_left ht, discToComplexFun_apply_of_mem _ (hΦ₁.mapsTo ht zero_mem_unitDisc),
          discToComplexFun_apply_of_mem _ (hΦ₂.mapsTo ht zero_mem_unitDisc)]
    have hDz : ∀ s ≥ 0, ∃ k : ℤ, D s = k := fun s hs ↦ by
      have hqm : parabAutQuotientMap hφ haut (ψ₁.1 ⟨s, hs⟩) =
          parabAutQuotientMap hφ haut (ψ₂.1 ⟨s, hs⟩) := congrArg (fun x ↦ x.1 ⟨s, hs⟩) heq
      obtain ⟨k, hk⟩ := (parabAutQuotientMap_eq_iff hφ haut _ _).mp hqm
      refine ⟨k, ?_⟩
      have hk0 := congrArg (fun u : UnivalentSelfMap unitDisc ↦
        koenigsFun φ (u ⟨0, zero_mem_unitDisc⟩)) hk
      rw [← tMap_intCast_of_isAutomorphism hφ.1 haut k, UnivalentSelfMap.mul_apply,
        koenigsFun_tMap] at hk0
      have hu₁ : (ψ₁.1 ⟨s, hs⟩ : UnivalentSelfMap unitDisc) ⟨0, zero_mem_unitDisc⟩ =
          ⟨Φ₁ s 0, hΦ₁.mapsTo hs zero_mem_unitDisc⟩ := Subtype.ext <| by rw [h₁ s hs]; rfl
      have hu₂ : (ψ₂.1 ⟨s, hs⟩ : UnivalentSelfMap unitDisc) ⟨0, zero_mem_unitDisc⟩ =
          ⟨Φ₂ s 0, hΦ₂.mapsTo hs zero_mem_unitDisc⟩ := Subtype.ext <| by rw [h₂ s hs]; rfl
      dsimp only [D]; rw [dite_eq_left hs, ← hu₁, ← hu₂, hk0]; ring
    have hD0 : D 0 = 0 := by
      dsimp only [D]; rw [dite_eq_left le_rfl]
      simp [hΦ₁.zero_apply zero_mem_unitDisc, hΦ₂.zero_apply zero_mem_unitDisc]
    have hD_zero := eq_const_of_continuousOn_Ici_intValued hDc hDz hD0
    refine Subtype.ext <| funext fun ⟨t, ht⟩ ↦ Subtype.ext <| UnivalentMap.ext fun z ↦
      Subtype.ext ?_
    obtain ⟨k, hk⟩ := (parabAutQuotientMap_eq_iff hφ haut (ψ₁.1 ⟨t, ht⟩)
      (ψ₂.1 ⟨t, ht⟩)).mp (congrArg (fun x ↦ x.1 ⟨t, ht⟩) heq)
    have hk0 : (k : ℂ) = 0 := by
      have h1 := congrArg (fun u : UnivalentSelfMap unitDisc ↦
        koenigsFun φ (u ⟨0, zero_mem_unitDisc⟩)) hk
      rw [← tMap_intCast_of_isAutomorphism hφ.1 haut k, UnivalentSelfMap.mul_apply,
        koenigsFun_tMap] at h1
      have hdz := hD_zero t ht
      have hu₁ : (ψ₁.1 ⟨t, ht⟩ : UnivalentSelfMap unitDisc) ⟨0, zero_mem_unitDisc⟩ =
          ⟨Φ₁ t 0, hΦ₁.mapsTo ht zero_mem_unitDisc⟩ := Subtype.ext <| by rw [h₁ t ht]; rfl
      have hu₂ : (ψ₂.1 ⟨t, ht⟩ : UnivalentSelfMap unitDisc) ⟨0, zero_mem_unitDisc⟩ =
          ⟨Φ₂ t 0, hΦ₂.mapsTo ht zero_mem_unitDisc⟩ := Subtype.ext <| by rw [h₂ t ht]; rfl
      dsimp only [D] at hdz
      rw [dite_eq_left ht, ← hu₁, ← hu₂, h1] at hdz
      change koenigsFun φ ((ψ₂.1 ⟨t, ht⟩).1 ⟨0, zero_mem_unitDisc⟩) + (k : ℂ) -
        koenigsFun φ ((ψ₂.1 ⟨t, ht⟩).1 ⟨0, zero_mem_unitDisc⟩) = 0 at hdz
      linear_combination hdz
    have hk_int : k = 0 := Int.cast_eq_zero.mp hk0
    rw [hk_int, UnivalentSelfMap.zpowAut_zero, one_mul] at hk
    exact congrArg Subtype.val (DFunLike.congr_fun hk z)
  have hsurj : Surjective toFun := fun f ↦ by
    obtain ⟨F, hF, hF_eq⟩ := f.2
    have hF0 : ∀ t ≥ 0, F t 0 = 0 := fun t ht ↦ by
      have h1 := congrArg (fun u : UnivalentSelfMap unitDisc ↦ (u ⟨0, zero_mem_unitDisc⟩ : ℂ))
        (hF_eq t ht)
      rw [congrArg Subtype.val (f.1 ⟨t, ht⟩).2] at h1; exact h1.symm
    by_cases hsign : canonicalHalfPlaneSign φ = true
    · obtain ⟨_, _, ψ, hψ, hcent, _, _, hq_eq⟩ :=
        uhp_lift_to_centralizerSemigroup hφ haut hsign hF hF0
      refine ⟨⟨fun t ↦ ⟨semigroupSelfMap hψ t.2, hcent t.1 t.2⟩, ⟨ψ, hψ, fun _ _ ↦ rfl⟩⟩,
        Subtype.ext <| funext fun ⟨t, ht⟩ ↦ Subtype.ext ?_⟩
      exact (hq_eq t ht).trans (hF_eq t ht).symm
    · have hs := Bool.eq_false_iff.mpr hsign
      have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
      let Fc : ℝ → ℂ → ℂ := fun t z ↦ starRingEnd ℂ (F t (starRingEnd ℂ z))
      have hFc := conj_isHolomorphicSemigroup hF
      have hFc0 : ∀ t ≥ 0, Fc t 0 = 0 := fun t ht ↦ by simp [Fc, hF0 t ht]
      obtain ⟨_, _, ψc, hψc, hcentc, _, _, hqc_eq⟩ :=
        uhp_lift_to_centralizerSemigroup (isParabolic_conj_iff.mpr hφ)
          (isAutomorphism_conj_of haut)
          (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1 hFc hFc0
      let ψ : ℝ → ℂ → ℂ := fun t z ↦ starRingEnd ℂ (ψc t (starRingEnd ℂ z))
      have hψ := conj_isHolomorphicSemigroup hψc
      have hcent : ∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hψ ht ∈ discCentralizer φ :=
        fun t ht ↦ by
          have h1 : semigroupSelfMap hψ ht = conjUnivalentSelfMap (semigroupSelfMap hψc ht) := by
            ext z; rw [coe_semigroupSelfMap, conjUnivalentSelfMap_apply, coe_semigroupSelfMap]
          rw [h1, mem_discCentralizer_conj_iff, conjUnivalentSelfMap_conj]; exact hcentc t ht
      refine ⟨⟨fun t ↦ ⟨semigroupSelfMap hψ t.2, hcent t.1 t.2⟩, ⟨ψ, hψ, fun _ _ ↦ rfl⟩⟩,
        Subtype.ext <| funext fun ⟨t, ht⟩ ↦ Subtype.ext ?_⟩
      have hqm := parabAutQuotientMap_coe_of_ne_true hφ haut hsign
        ⟨semigroupSelfMap hψ ht, hcent t ht⟩
      change (parabAutQuotientMap hφ haut ⟨semigroupSelfMap hψ ht, hcent t ht⟩).1 = _
      rw [hqm]
      have heq_sub : (⟨conjUnivalentSelfMap (semigroupSelfMap hψ ht),
          mem_discCentralizer_conj_iff.mp (hcent t ht)⟩ :
            discCentralizer (conjUnivalentSelfMap φ)) =
          ⟨semigroupSelfMap hψc ht, hcentc t ht⟩ := by
        apply Subtype.ext; ext z
        rw [conjUnivalentSelfMap_apply, coe_semigroupSelfMap, coe_semigroupSelfMap]
        simp
      rw [heq_sub, hqc_eq t ht]
      rw [show (f.1 ⟨t, ht⟩ : UnivalentSelfMap unitDisc) = semigroupSelfMap hF ht from hF_eq t ht]
      ext z; rw [conjUnivalentSelfMap_apply, coe_semigroupSelfMap, coe_semigroupSelfMap]
      simp
  exact Equiv.ofBijective toFun ⟨hinj, hsurj⟩

@[simp] lemma parabAutSemigroupEquiv_apply {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (ψ : CentralizerSemigroup φ) (t : {t : ℝ // 0 ≤ t}) :
    (parabAutSemigroupEquiv hφ haut ψ).1 t = parabAutQuotientMap hφ haut (ψ.1 t) := by
  rfl

private lemma isParabolic_zeroStep_conj_biholomorph {ψ₁ ψ₂ : UnivalentSelfMap unitDisc}
    (e : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc)
    (hconj : ∀ z : unitDisc, e (ψ₁ z) = ψ₂ (e z))
    (hpar : HolSelfMap.IsParabolic ψ₂.toHolMap) (hzs : HolSelfMap.IsZeroHyperbolicStep ψ₂.toHolMap)
      :
    HolSelfMap.IsParabolic ψ₁.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep ψ₁.toHolMap := by
  obtain ⟨h, hM⟩ := isParabolic_zeroStep_iff_exists_model_complex.mp ⟨hpar, hzs⟩
  refine isParabolic_zeroStep_iff_exists_model_complex.mpr ⟨fun z ↦ h (e z),
    by exact hM.mdifferentiable_h.comp (mdifferentiable_biholomorph e),
    hM.injective_h.comp e.injective, fun z ↦ by rw [hconj z, hM.intertwine], ?_⟩
  refine eq_univ_of_forall fun w ↦ ?_
  obtain ⟨n, _, ⟨u, rfl⟩, hu⟩ := mem_iUnion.mp (hM.absorb.symm ▸ mem_univ w)
  exact mem_iUnion.mpr ⟨n, h (e (e.symm u)), ⟨e.symm u, by simp⟩, by simpa using hu⟩

private lemma centralizerSemigroup_dichotomy_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism)
    (hsign : canonicalHalfPlaneSign φ = true) {ψ : ℝ → ℂ → ℂ}
    (hψ : Complex.IsHolomorphicSemigroup ψ)
    (hcent : ∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hψ ht ∈ discCentralizer φ)
    (hnt : ∃ t > (0 : ℝ), ¬ Set.EqOn (ψ t) id unitDisc) :
    (Complex.IsParabolic0HS ψ ∧
      ∀ (t : ℝ) (ht : 0 < t),
        HolSelfMap.IsParabolic (semigroupSelfMap hψ ht.le).toHolMap ∧
        HolSelfMap.IsZeroHyperbolicStep (semigroupSelfMap hψ ht.le).toHolMap) ∨
    ((∀ (t : ℝ) (ht : 0 < t),
        (semigroupSelfMap hψ ht.le).IsAutomorphism ∧
        HolSelfMap.IsParabolic (semigroupSelfMap hψ ht.le).toHolMap) ∧
      ∃ (t : ℝ) (ht : 0 < t),
        semigroupSelfMap hψ ht.le = φ ∨
          semigroupSelfMap hψ ht.le = UnivalentSelfMap.autInv isOpen_unitDisc haut) := by
  obtain ⟨Ψ, hΨ, f, hf, hΨ_per, hΨ_inter, hf0, hlift, -⟩ :=
    centralizerSemigroup_to_uhp_and_fixZero hφ haut hsign hψ hcent
  have hnt_Ψ : ∃ t > (0 : ℝ), ¬ Set.EqOn (Ψ t) id upperHalfPlaneSet := by
    obtain ⟨t, ht, hne⟩ := hnt; refine ⟨t, ht, fun heq ↦ hne fun z hz ↦ ?_⟩
    have h1 := hΨ_inter t ht.le ⟨z, hz⟩
    rw [heq (show koenigsFun φ ⟨z, hz⟩ ∈ upperHalfPlaneSet from
      koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign ▸ ⟨⟨z, hz⟩, rfl⟩)] at h1
    exact congrArg Subtype.val (koenigsFun_injective φ h1)
  have hnt_f : ∃ t > (0 : ℝ), ¬ Set.EqOn (f t) id unitDisc := by
    by_contra hcon; push Not at hcon; obtain ⟨t, ht, hne⟩ := hnt_Ψ; apply hne
    have hΨI : ContinuousOn (fun s ↦ Ψ s I) (Ici 0) := fun s hs ↦
      (hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 I I_mem_upperHalfPlaneSet s hs).continuousWithinAt
    have hD := eq_const_of_continuousOn_Ici_intValued (hΨI.sub continuousOn_const)
      (fun s hs ↦ (expTwoPiI_eq_iff.mp ((hlift s hs I I_mem_upperHalfPlaneSet).trans (by
        rcases eq_or_lt_of_le hs with rfl | hsp
        · exact hf.zero_apply (expTwoPiI_mem_unitDisc_iff.mpr I_mem_upperHalfPlaneSet)
        · exact hcon s hsp (expTwoPiI_mem_unitDisc_iff.mpr I_mem_upperHalfPlaneSet)))).elim
        fun k hk ↦ ⟨k, sub_eq_iff_eq_add'.mpr hk⟩)
      (by simp [hΨ.zero_apply I_mem_upperHalfPlaneSet]) t ht.le
    intro w hw; change Ψ t w = w
    have h_int : ∀ u ∈ upperHalfPlaneSet, ∃ k : ℤ, Ψ t u - u = k := fun u hu ↦
      (expTwoPiI_eq_iff.mp ((hlift t ht.le u hu).trans
        (hcon t ht (expTwoPiI_mem_unitDisc_iff.mpr hu)))).elim fun k hk ↦ ⟨k,
          by linear_combination hk⟩
    have hsub : (fun u ↦ Ψ t u - u) '' upperHalfPlaneSet ⊆ ball (0 : ℂ) (1 / 2) :=
      (isConnected_upperHalfPlaneSet.isPreconnected.image _
        ((hΨ.differentiableOn ht.le).continuousOn.sub continuousOn_id)).subset_left_of_subset_union
        isOpen_ball isClosed_closedBall.isOpen_compl
        (disjoint_compl_right_iff_subset.mpr ball_subset_closedBall)
        (by rintro _ ⟨u, hu, rfl⟩; obtain ⟨m, hm⟩ := h_int u hu
            dsimp only; rw [hm]
            by_cases hm0 : m = 0
            · exact Or.inl (by simp [hm0])
            · exact Or.inr fun h1 ↦ hm0 (by_contra fun _ ↦ by
                have hge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
                have h2 : |(m : ℝ)| ≤ 1 / 2 := by
                  simpa [Complex.norm_intCast, Real.norm_eq_abs] using h1
                linarith))
        ⟨0, ⟨I, I_mem_upperHalfPlaneSet, hD⟩, mem_ball_self (by norm_num)⟩
    obtain ⟨m, hm⟩ := h_int w hw
    have hm0 : m = 0 := by_contra fun hne0 ↦ by
      have hge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
      have h2 : |(m : ℝ)| < 1 / 2 := by
        simpa [mem_ball, hm, Complex.norm_intCast, Real.norm_eq_abs] using hsub ⟨w, hw, rfl⟩
      linarith
    rw [hm0, Int.cast_zero] at hm; exact sub_eq_zero.mp hm
  obtain ⟨p, hp_car, hp_vel, hp_gen⟩ :=
    exists_caratheodory_generator_of_semigroupLift hf hf0 hΨ hlift
  obtain ⟨hp0, hΨ_ne, -⟩ := koenigs_periodicity_of_uhpLift hf hnt_f hΨ hlift hp_car hp_vel hp_gen
  have hdom := koenigsDom_eq_upperHalfPlaneSet_of_isAutomorphism hφ haut hsign
  by_cases him_const : ∃ b : ℝ, ∀ z ∈ unitDisc, p z = (b : ℂ) * I
  · right; obtain ⟨b, hb⟩ := him_const
    have hb0 : b ≠ 0 := fun h0 ↦ hp0 (by rw [hb 0 zero_mem_unitDisc, h0]; simp)
    let α : ℝ := b / (2 * Real.pi); have hα0 : α ≠ 0 := div_ne_zero hb0 (by positivity)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hD_zero : ∀ w ∈ upperHalfPlaneSet,
        HasDerivAt (fun u ↦ uhpKoenigsMap Ψ u + ((α⁻¹ : ℝ) : ℂ) * u) 0 w := fun w hw ↦ by
      refine ((hasDerivAt_uhpKoenigsMap hΨ_ne hw).add
        ((hasDerivAt_id w).const_mul _)).congr_deriv ?_
      rw [hp_gen w hw, hb _ (expTwoPiI_mem_unitDisc_iff.mpr hw)]; dsimp only [α]
      push_cast; field_simp [hpi, Complex.ofReal_ne_zero.mpr hb0]; rw [I_sq]; ring
    have hK_lin : ∀ w ∈ upperHalfPlaneSet,
        uhpKoenigsMap Ψ w - uhpKoenigsMap Ψ I = -((α⁻¹ : ℝ) : ℂ) * (w - I) := fun w hw ↦ by
      have hc := convex_upperHalfPlaneSet.is_const_of_fderivWithin_eq_zero
        (fun u hu ↦ (hD_zero u hu).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by rw [((hD_zero u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (isOpen_upperHalfPlaneSet.uniqueDiffWithinAt hu)]; simp) hw I_mem_upperHalfPlaneSet
      linear_combination hc
    have hΨt_eq : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t w = w - ((t * α : ℝ) : ℂ) :=
      fun t ht w hw ↦ by
        have h1 := hK_lin _ (hΨ.mapsTo ht hw); have h2 := hK_lin w hw
        have h3 := uhpKoenigsMap_apply_semigroup hΨ_ne ht hw; rw [h3] at h1
        have heq : -((α⁻¹ : ℝ) : ℂ) * (Ψ t w - w) = t := by linear_combination h2 - h1
        have h4 := congrArg (fun u ↦ -(α : ℂ) * u) heq; push_cast at h4 ⊢
        rw [show -(α : ℂ) * (-((α⁻¹ : ℂ)) * (Ψ t w - w)) = Ψ t w - w from by
          field_simp [Complex.ofReal_ne_zero.mpr hα0]] at h4
        linear_combination h4
    have hψt_koen : ∀ (t : ℝ) (ht : 0 ≤ t) (z : unitDisc),
        koenigsFun φ (semigroupSelfMap hψ ht z) = koenigsFun φ z - ((t * α : ℝ) : ℂ) :=
      fun t ht z ↦ (hΨ_inter t ht z).trans (hΨt_eq t ht _ (hdom ▸ ⟨z, rfl⟩))
    refine ⟨fun t ht ↦ ⟨fun z ↦ ?_, ?_⟩, ?_⟩
    · obtain ⟨u, hu⟩ : koenigsFun φ z + ((t * α : ℝ) : ℂ) ∈ koenigsDom φ := by
        rw [hdom, mem_upperHalfPlaneSet_iff]; simpa using mem_upperHalfPlaneSet_iff.mp (hdom ▸ ⟨z,
          rfl⟩)
      exact ⟨u, koenigsFun_injective φ (by rw [hψt_koen t ht.le u, hu]; ring)⟩
    · let c : ℝ := -(t * α)
      have hc0 : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ht.ne' hα0)
      have hsub_eq : ∀ z : unitDisc, (c⁻¹ : ℂ) * koenigsFun φ (semigroupSelfMap hψ ht.le z) =
          (c⁻¹ : ℂ) * koenigsFun φ z + 1 := fun z ↦ by
        rw [hψt_koen t ht.le z]; dsimp only [c]
        field_simp [Complex.ofReal_ne_zero.mpr ht.ne', Complex.ofReal_ne_zero.mpr hα0]; push_cast
        ring
      have hMd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (c⁻¹ : ℂ) * koenigsFun φ z) :=
        mdifferentiable_const.mul (koenigsFun_mdifferentiable φ)
      have hInj : Injective (fun z ↦ (c⁻¹ : ℂ) * koenigsFun φ z) := fun _ _ heq ↦
        koenigsFun_injective φ
          (mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc0)) heq)
      by_cases hc_pos : 0 < c
      · let hm : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi := fun z ↦
          ⟨(c⁻¹ : ℂ) * koenigsFun φ z, by
            change 0 < ((c⁻¹ : ℂ) * koenigsFun φ z).im
            simpa using mul_pos (inv_pos.mpr hc_pos) (mem_upperHalfPlaneSet_iff.mp (hdom ▸ ⟨z,
              rfl⟩))⟩
        refine (isParabolic_posStep_of_model_ioi (hM := ⟨by
          have : Nonempty (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) := ⟨hm ⟨0, zero_mem_unitDisc⟩⟩
          exact ((contMDiff_subtypeVal_opens_comp_iff _ hm (⊤ : ℕ∞ω)).mp
            hMd.contMDiff).mdifferentiable (by simp),
          fun _ _ heq ↦ hInj (congrArg Subtype.val heq), fun z ↦ Subtype.ext (hsub_eq z),
          eq_univ_of_forall fun w ↦ mem_iUnion.mpr ⟨0, by
            obtain ⟨z, hz⟩ : (c : ℂ) * w.1 ∈ koenigsDom φ := by
              rw [hdom, mem_upperHalfPlaneSet_iff]; simpa using mul_pos hc_pos w.2
            exact ⟨hm z, ⟨z, rfl⟩, Subtype.ext <| by
              change (c⁻¹ : ℂ) * koenigsFun φ z = w.1
              rw [hz]; field_simp [Complex.ofReal_ne_zero.mpr hc0]⟩⟩⟩)).1
      · have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc0
        let hm : unitDisc → horizStripOpen (Iio (0 : ℝ)) isOpen_Iio := fun z ↦
          ⟨(c⁻¹ : ℂ) * koenigsFun φ z, by
            change ((c⁻¹ : ℂ) * koenigsFun φ z).im < 0
            simpa using mul_neg_of_neg_of_pos (inv_lt_zero.mpr hc_neg)
              (mem_upperHalfPlaneSet_iff.mp (hdom ▸ ⟨z, rfl⟩))⟩
        refine (isParabolic_posStep_of_model_iio (hM := ⟨by
          have : Nonempty (horizStripOpen (Iio (0 : ℝ)) isOpen_Iio) := ⟨hm ⟨0, zero_mem_unitDisc⟩⟩
          exact ((contMDiff_subtypeVal_opens_comp_iff _ hm (⊤ : ℕ∞ω)).mp
            hMd.contMDiff).mdifferentiable (by simp),
          fun _ _ heq ↦ hInj (congrArg Subtype.val heq), fun z ↦ Subtype.ext (hsub_eq z),
          eq_univ_of_forall fun w ↦ mem_iUnion.mpr ⟨0, by
            obtain ⟨z, hz⟩ : (c : ℂ) * w.1 ∈ koenigsDom φ := by
              rw [hdom, mem_upperHalfPlaneSet_iff]; simpa using mul_pos_of_neg_of_neg hc_neg w.2
            exact ⟨hm z, ⟨z, rfl⟩, Subtype.ext <| by
              change (c⁻¹ : ℂ) * koenigsFun φ z = w.1
              rw [hz]; field_simp [Complex.ofReal_ne_zero.mpr hc0]⟩⟩⟩)).1
    · rcases lt_or_gt_of_ne hα0 with hα_neg | hα_pos
      · refine ⟨-α⁻¹, neg_pos.mpr (inv_lt_zero.mpr hα_neg), Or.inl ?_⟩
        ext z; refine congrArg Subtype.val (koenigsFun_injective φ ?_)
        rw [hψt_koen (-α⁻¹) (neg_pos.mpr (inv_lt_zero.mpr hα_neg)).le z,
          koenigsFun_intertwine_of_isNonElliptic hφ.1 z]
        simp [neg_mul, inv_mul_cancel₀ hα0, sub_neg_eq_add]
      · refine ⟨α⁻¹, inv_pos.mpr hα_pos, Or.inr ?_⟩
        ext z; refine congrArg Subtype.val (koenigsFun_injective φ ?_)
        rw [hψt_koen α⁻¹ (inv_pos.mpr hα_pos).le z]
        have htm := koenigsFun_tMap φ hφ.1 ⟨(-1 : ℤ),
          intCast_mem_koenigsShiftSemigroup_of_isAutomorphism hφ.1 haut (-1)⟩ z
        rw [tMap_intCast_of_isAutomorphism hφ.1 haut (-1), UnivalentSelfMap.zpowAut_neg_one] at htm
        rw [htm]; simp [inv_mul_cancel₀ hα0, sub_eq_add_neg]
  · left
    have hkoen_mem : ∀ z : unitDisc, koenigsFun φ z ∈ upperHalfPlaneSet := fun z ↦ by
      rw [← hdom]; exact ⟨z, rfl⟩
    have htoFun_mem : ∀ z : unitDisc, cayleyUHPToDisc (koenigsFun φ z) ∈ unitDisc := fun z ↦
      cayleyUHPToDisc_mem_unitDisc (hkoen_mem z)
    have hinvFun_mem : ∀ z : unitDisc,
        cayleyDiscToUHP z.1 ∈ discToComplexFun (koenigsFun φ) '' unitDisc := fun z ↦ by
      rw [← koenigsDom_eq_image_discToComplexFun φ, hdom]
      exact cayleyDiscToUHP_mem_upperHalfPlaneSet z.2
    let e_uhp : unitDisc ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc :=
      { toFun := fun z ↦ ⟨cayleyUHPToDisc (koenigsFun φ z), htoFun_mem z⟩
        invFun := fun z ↦ ⟨Function.invFunOn (discToComplexFun (koenigsFun φ)) unitDisc
          (cayleyDiscToUHP z.1), Function.invFunOn_mem ((Set.mem_image _ _ _).mp (hinvFun_mem z))⟩
        left_inv := fun z ↦ Subtype.ext <| by
          dsimp only
          rw [cayleyDiscToUHP_cayleyUHPToDisc (TauCeti.add_I_ne_zero_of_im_nonneg
            (mem_upperHalfPlaneSet_iff.mp (hkoen_mem z)).le),
            ← discToComplexFun_apply (koenigsFun φ)]
          exact (injOn_discToComplexFun_koenigsFun φ).leftInvOn_invFunOn z.2
        right_inv := fun z ↦ Subtype.ext <| by
          dsimp only
          rw [← discToComplexFun_apply (koenigsFun φ),
            Function.invFunOn_eq ((Set.mem_image _ _ _).mp (hinvFun_mem z)),
            cayleyUHPToDisc_cayleyDiscToUHP (fun h ↦ (mem_unitDisc_iff.mp z.2).ne (by rw [h,
              norm_one]))]
        contMDiff_toFun := by
          have : Nonempty unitDisc := nonempty_unitDisc
          refine ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal ?_
          exact ((mdifferentiable_unitDisc_of_differentiableOn
            (differentiableOn_cayleyUHPToDisc.comp (differentiableOn_discToComplexFun_koenigsFun φ)
              fun z hz ↦ by
                rw [← hdom, koenigsDom_eq_image_discToComplexFun φ]; exact ⟨z, hz,
                  rfl⟩)).contMDiff).congr
            fun z ↦ by dsimp only [Function.comp_apply]; rw [discToComplexFun_apply]; rfl
        contMDiff_invFun := by
          have : Nonempty unitDisc := nonempty_unitDisc
          refine ContMDiff.of_comp_isOpenEmbedding isOpen_unitDisc.isOpenEmbedding_subtypeVal ?_
          exact (mdifferentiable_unitDisc_of_differentiableOn
            ((hdom ▸ differentiableOn_invFunOn_koenigsFun φ).comp differentiableOn_cayleyDiscToUHP
              bijOn_cayleyDiscToUHP.mapsTo)).contMDiff }
    have hconj_t : ∀ (t : ℝ) (ht : 0 ≤ t) (z : unitDisc),
        e_uhp (semigroupSelfMap hψ ht z) = semigroupSelfMap hΨ.toDisc ht (e_uhp z) :=
          fun t ht z ↦ by
      apply Subtype.ext; change cayleyUHPToDisc (koenigsFun φ (semigroupSelfMap hψ ht z)) =
        uhpSemigroupToDisc Ψ t (cayleyUHPToDisc (koenigsFun φ z))
      rw [uhpSemigroupToDisc_eq]
      have hc1 : I * (1 + cayleyUHPToDisc (koenigsFun φ z)) /
          (1 - cayleyUHPToDisc (koenigsFun φ z)) =
          cayleyDiscToUHP (cayleyUHPToDisc (koenigsFun φ z)) :=
        congrFun cayleyDiscToUHP_def.symm _
      rw [hc1, cayleyDiscToUHP_cayleyUHPToDisc (TauCeti.add_I_ne_zero_of_im_nonneg
        (mem_upperHalfPlaneSet_iff.mp (hkoen_mem z)).le), ← hΨ_inter t ht z]
      exact (congrFun cayleyUHPToDisc_def _).symm
    have hstep : ∀ (t : ℝ) (ht : 0 < t),
        HolSelfMap.IsParabolic (semigroupSelfMap hψ ht.le).toHolMap ∧
        HolSelfMap.IsZeroHyperbolicStep (semigroupSelfMap hψ ht.le).toHolMap := fun t ht ↦ by
      let fs : ℝ → ℂ → ℂ := fun s z ↦ f (t * s) z
      let Ψs : ℝ → ℂ → ℂ := fun s w ↦ Ψ (t * s) w
      have hfs : Complex.IsHolomorphicSemigroup fs := Complex.isHolomorphicSemigroup_iff.mpr
        ⟨fun s hs ↦ ⟨hf.differentiableOn (mul_nonneg ht.le hs), hf.mapsTo (mul_nonneg ht.le hs)⟩,
          fun z hz ↦ by simp [fs, hf.zero_apply hz],
          fun s₁ hs₁ s₂ hs₂ z hz ↦ by
            simpa [fs, mul_add] using hf.add_apply (mul_nonneg ht.le hs₁) (mul_nonneg ht.le hs₂) hz,
          by
            rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hKD hKc
            have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
              hf.tendstoLocallyUniformlyOn K hKD hKc
            have ht0_tend : Tendsto (fun s : ℝ ↦ t * s) (𝓝[≥] 0) (𝓝 0) := by
              have hc : Continuous (fun s : ℝ ↦ t * s) := continuous_const.mul continuous_id
              have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
                (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
              simpa [mul_zero] using h0
            have ht0 : Tendsto (fun s : ℝ ↦ t * s) (𝓝[≥] 0) (𝓝[≥] 0) :=
              tendsto_nhdsWithin_iff.mpr
                ⟨ht0_tend, eventually_nhdsWithin_of_forall fun s hs ↦ mul_nonneg ht.le hs⟩
            exact fun u hu ↦ ht0.eventually (h1 u hu)⟩
      have hΨs : IsHolomorphicSemigroupUHP Ψs := isHolomorphicSemigroupUHP_iff.mpr
        ⟨fun s hs ↦ ⟨hΨ.differentiableOn (mul_nonneg ht.le hs), hΨ.mapsTo (mul_nonneg ht.le hs)⟩,
          fun w hw ↦ by simp [Ψs, hΨ.zero_apply hw],
          fun s₁ hs₁ s₂ hs₂ w hw ↦ by
            simpa [Ψs, mul_add] using hΨ.add_apply (mul_nonneg ht.le hs₁) (mul_nonneg ht.le hs₂) hw,
          by
            rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
            intro K hKU hKc
            have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet).mp
              hΨ.tendstoLocallyUniformlyOn K hKU hKc
            have ht0_tend : Tendsto (fun s : ℝ ↦ t * s) (𝓝[≥] 0) (𝓝 0) := by
              have hc : Continuous (fun s : ℝ ↦ t * s) := continuous_const.mul continuous_id
              have h0 := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
                (nhdsWithin_le_nhds (s := Ici (0 : ℝ)))
              simpa [mul_zero] using h0
            have ht0 : Tendsto (fun s : ℝ ↦ t * s) (𝓝[≥] 0) (𝓝[≥] 0) :=
              tendsto_nhdsWithin_iff.mpr
                ⟨ht0_tend, eventually_nhdsWithin_of_forall fun s hs ↦ mul_nonneg ht.le hs⟩
            exact fun u hu ↦ ht0.eventually (h1 u hu)⟩
      have hfs_car : Complex.IsCaratheodoryOnDisc (fun z ↦ (t : ℂ) * p z) :=
        Complex.isCaratheodoryOnDisc_iff.mpr
          ⟨(Complex.isCaratheodoryOnDisc_iff.mp hp_car).1.const_mul (t : ℂ),
            fun z hz ↦ by
              simpa using mul_nonneg ht.le
                ((Complex.isCaratheodoryOnDisc_iff.mp hp_car).2 z hz)⟩
      have hfs_vel : ∀ z ∈ unitDisc, Complex.semigroupVelocity fs z = -z * ((t : ℂ) * p z) := by
        intro z hz
        have hhd := by
          have hd0 := hf.isInfinitesimalGeneratorOf_neg_semigroupVelocity.hasDerivWithinAt hz le_rfl
          simp only [Pi.neg_apply, neg_neg, hf.zero_apply hz] at hd0
          have hm : HasDerivWithinAt (fun s : ℝ ↦ t * s) t (Ici 0) 0 :=
            (((hasDerivAt_id (0 : ℝ)).const_mul t).congr_deriv (mul_one t)).hasDerivWithinAt
          have hd0' : HasDerivWithinAt (fun s ↦ f s z) (Complex.semigroupVelocity f z)
              (Ici 0) (t * 0) := by rw [mul_zero]; exact hd0
          exact hd0'.scomp 0 hm fun s hs ↦ mul_nonneg ht.le hs
        have hfs0 := hfs.isInfinitesimalGeneratorOf_neg_semigroupVelocity.hasDerivWithinAt hz le_rfl
        simp only [Pi.neg_apply, neg_neg, hfs.zero_apply hz] at hfs0
        rw [UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hfs0 hhd,
          Complex.real_smul, hp_vel z hz]; ring
      have hΨs_gen : ∀ w ∈ upperHalfPlaneSet,
          uhpSemigroupGenerator Ψs w = (I / (2 * Real.pi)) * ((t : ℂ) * p (expTwoPiI w)) :=
        fun w hw ↦ by
          have hd0 := hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 w hw 0 le_rfl
          rw [hΨ.zero_apply hw] at hd0
          have hm : HasDerivWithinAt (fun s : ℝ ↦ t * s) t (Ici 0) 0 :=
            (((hasDerivAt_id (0 : ℝ)).const_mul t).congr_deriv (mul_one t)).hasDerivWithinAt
          have hd0' : HasDerivWithinAt (fun s ↦ Ψ s w) (uhpSemigroupGenerator Ψ w)
              (Ici 0) (t * 0) := by rw [mul_zero]; exact hd0
          have hhd := hd0'.scomp 0 hm fun s hs ↦ mul_nonneg ht.le hs
          have hs0 := hΨs.isInfinitesimalGeneratorUHPOf.2.2.2 w hw 0 le_rfl
          rw [hΨs.zero_apply hw] at hs0
          rw [UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hs0 hhd,
            Complex.real_smul, hp_gen w hw]; ring
      have hnt_fs : ∃ s > (0 : ℝ), ¬ Set.EqOn (fs s) id unitDisc := by
        by_contra hc; push Not at hc
        have hhalf : (1 / 2 : ℂ) ∈ unitDisc := by rw [mem_unitDisc_iff]; norm_num
        have hfs0 :=
          hfs.isInfinitesimalGeneratorOf_neg_semigroupVelocity.hasDerivWithinAt hhalf le_rfl
        simp only [Pi.neg_apply, neg_neg, hfs.zero_apply hhalf] at hfs0
        have h0 : Complex.semigroupVelocity fs (1 / 2) = 0 :=
          UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hfs0
            ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (1 / 2 : ℂ)).congr_of_eventuallyEq
              (eventually_nhdsWithin_of_forall fun s hs ↦ by
                rcases eq_or_lt_of_le hs with rfl | hsp
                · exact hfs.zero_apply hhalf
                · exact hc s hsp hhalf)
              (hfs.zero_apply hhalf))
        rw [hfs_vel _ hhalf] at h0
        have hp_re : 0 < (p (1 / 2)).re :=
          hp_car.re_pos_or_eq_im_mul_I.resolve_right him_const (1 / 2) hhalf
        have hp_ne : p (1 / 2) ≠ 0 := fun h0' ↦ hp_re.ne' (by rw [h0', Complex.zero_re])
        have hne1 : -(1 / 2 : ℂ) ≠ 0 := by norm_num
        exact mul_ne_zero (mul_ne_zero hne1 (Complex.ofReal_ne_zero.mpr ht.ne')) hp_ne
          (by linear_combination h0)
      have hpar := isParabolic_uhpLift_and_zeroStep_of_not_imag_const hfs hnt_fs hΨs
        (fun s hs w hw ↦ hlift (t * s) (mul_nonneg ht.le hs) w hw) hfs_car hfs_vel hΨs_gen
      have hres := hpar.2.2.2 fun ⟨b, hb⟩ ↦ him_const ⟨b / t, fun z hz ↦ by
        have h1 := hb z hz
        have h2 : (t : ℂ) * (p z - ((b / t : ℝ) : ℂ) * I) = 0 := by
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr ht.ne']; linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (Complex.ofReal_ne_zero.mpr ht.ne'))⟩
      have h1eq : semigroupSelfMap hΨs.toDisc zero_le_one = semigroupSelfMap hΨ.toDisc ht.le := by
        ext z; simp [uhpSemigroupToDisc_eq, Ψs]
      have hpar1 := hpar.2.2.1
      have hzs1 := hres.2.2
      rw [h1eq] at hpar1 hzs1
      exact isParabolic_zeroStep_conj_biholomorph e_uhp (hconj_t t ht.le) hpar1 hzs1
    have h1 := hstep 1 one_pos
    exact ⟨(isParabolic0HS_iff_isZeroHyperbolicStep_one
      (isNonEllipticSemigroup_of_isNonElliptic_one hψ h1.1.1)).mpr h1, hstep⟩

/-- **Example `\label{EX_parab-autom}` (semigroup dichotomy)**: every nontrivial continuous
one-parameter semigroup `(ψ_t) ⊂ discCentralizer φ` is of zero hyperbolic step unless every
`ψ_t` (`t > 0`) is a parabolic automorphism (in which case `φ ∈ range ψ` or `φ⁻¹ ∈ range ψ`). -/
theorem centralizerSemigroup_dichotomy {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (haut : φ.IsAutomorphism) {ψ : ℝ → ℂ → ℂ}
    (hψ : Complex.IsHolomorphicSemigroup ψ)
    (hcent : ∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hψ ht ∈ discCentralizer φ)
    (hnt : ∃ t > (0 : ℝ), ¬ Set.EqOn (ψ t) id unitDisc) :
    Xor
      (Complex.IsParabolic0HS ψ ∧
        ∀ (t : ℝ) (ht : 0 < t),
          HolSelfMap.IsParabolic (semigroupSelfMap hψ ht.le).toHolMap ∧
          HolSelfMap.IsZeroHyperbolicStep (semigroupSelfMap hψ ht.le).toHolMap)
      ((∀ (t : ℝ) (ht : 0 < t),
          (semigroupSelfMap hψ ht.le).IsAutomorphism ∧
          HolSelfMap.IsParabolic (semigroupSelfMap hψ ht.le).toHolMap) ∧
        ∃ (t : ℝ) (ht : 0 < t),
          semigroupSelfMap hψ ht.le = φ ∨
            semigroupSelfMap hψ ht.le = UnivalentSelfMap.autInv isOpen_unitDisc haut) := by
  have hxor : ∀ P Q : Prop, (P → ¬ Q) → P ∨ Q → Xor P Q := fun P Q hnpq hpq ↦
    hpq.elim (fun hp ↦ Or.inl ⟨hp, hnpq hp⟩) (fun hq ↦ Or.inr ⟨hq, fun hp ↦ hnpq hp hq⟩)
  refine hxor _ _ (fun ⟨_, hzs⟩ ⟨haut_all, _⟩ ↦
    not_isAutomorphism_of_isParabolic_zeroStep (hzs 1 one_pos).1 (hzs 1 one_pos).2
      (haut_all 1 one_pos).1) ?_
  by_cases hsign : canonicalHalfPlaneSign φ = true
  · exact centralizerSemigroup_dichotomy_upper hφ haut hsign hψ hcent hnt
  · have hs := Bool.eq_false_iff.mpr hsign
    have hpos := not_isZeroHyperbolicStep_of_isParabolic_isAutomorphism hφ haut
    let ψc : ℝ → ℂ → ℂ := fun t z ↦ starRingEnd ℂ (ψ t (starRingEnd ℂ z))
    have hψc := conj_isHolomorphicSemigroup hψ
    have hcentc : ∀ (t : ℝ) (ht : 0 ≤ t),
        semigroupSelfMap hψc ht ∈ discCentralizer (conjUnivalentSelfMap φ) := fun t ht ↦ by
      have h1 : semigroupSelfMap hψc ht = conjUnivalentSelfMap (semigroupSelfMap hψ ht) := by
        ext z; rw [coe_semigroupSelfMap, conjUnivalentSelfMap_apply, coe_semigroupSelfMap]
      rw [h1]; exact mem_discCentralizer_conj_iff.mp (hcent t ht)
    have hnt_c : ∃ t > (0 : ℝ), ¬ Set.EqOn (ψc t) id unitDisc := by
      obtain ⟨t, ht, hne⟩ := hnt; refine ⟨t, ht, fun hc ↦ hne fun z hz ↦ ?_⟩
      have h1 := congrArg (starRingEnd ℂ) (hc (conj_mem_unitDisc_iff.mpr hz))
      simpa [ψc, conj_conj] using h1
    rcases centralizerSemigroup_dichotomy_upper (isParabolic_conj_iff.mpr hφ)
        (isAutomorphism_conj_of haut)
        (canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hs).1 hψc hcentc hnt_c with
      ⟨_, hstep⟩ | ⟨haut_all, ⟨t, ht, hφ_or⟩⟩
    · left
      have hstep' : ∀ (t : ℝ) (ht : 0 < t),
          HolSelfMap.IsParabolic (semigroupSelfMap hψ ht.le).toHolMap ∧
          HolSelfMap.IsZeroHyperbolicStep (semigroupSelfMap hψ ht.le).toHolMap := fun t ht ↦ by
        have h1 : conjUnivalentSelfMap (semigroupSelfMap hψ ht.le) =
            semigroupSelfMap hψc ht.le := by
          ext z; rw [conjUnivalentSelfMap_apply, coe_semigroupSelfMap, coe_semigroupSelfMap]
        have ⟨hp, hz⟩ := hstep t ht
        rw [← h1] at hp hz
        exact ⟨isParabolic_conj_iff.mp hp, isZeroHyperbolicStep_conj_iff.mp hz⟩
      exact ⟨(isParabolic0HS_iff_isZeroHyperbolicStep_one
        (isNonEllipticSemigroup_of_isNonElliptic_one hψ (hstep' 1 one_pos).1.1)).mpr
          (hstep' 1 one_pos), hstep'⟩
    · right
      refine ⟨fun t ht ↦ ?_, t, ht, ?_⟩
      · have h1 : conjUnivalentSelfMap (semigroupSelfMap hψ ht.le) =
            semigroupSelfMap hψc ht.le := by
          ext z; rw [conjUnivalentSelfMap_apply, coe_semigroupSelfMap, coe_semigroupSelfMap]
        obtain ⟨ha, hp⟩ := haut_all t ht; rw [← h1] at ha hp
        exact ⟨by simpa [conjUnivalentSelfMap_conj] using isAutomorphism_conj_of ha,
          isParabolic_conj_iff.mp hp⟩
      · have h1 : conjUnivalentSelfMap (semigroupSelfMap hψ ht.le) =
            semigroupSelfMap hψc ht.le := by
          ext z; rw [conjUnivalentSelfMap_apply, coe_semigroupSelfMap, coe_semigroupSelfMap]
        rcases hφ_or with heq | heq
        · left; exact conjUnivalentSelfMap_involutive.injective (h1.trans heq)
        · right; refine conjUnivalentSelfMap_involutive.injective ?_
          rw [h1, heq, autInv_conjUnivalentSelfMap]

end SemigroupCorrespondenceAndDichotomy

end Papers.arxiv_2311_04134

end
