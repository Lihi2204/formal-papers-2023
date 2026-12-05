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

public import Papers.arxiv_2311_04134.ParabolicPositiveStepSMap

import PaperLib.Analysis.Complex.AngularDerivative
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Normed.Group.LocallyBounded

/-!
# Limit Dichotomy, Simultaneous Abel, and Main Dichotomies (`arXiv:2311.04134`, §1, §3, §4)

Formalization of the remaining main results from Sections 1, 3, and 4 of
Contreras--Díaz-Madrigal--Gumenyuk (`main.tex`):

- **Theorem `\label{Thm:general2}`** (`centralizer_limit_dichotomy_not_hyperbolicAut`,
  `centralizer_limit_dichotomy_hyperbolicAut`, `centralizer_limit_dichotomy`): locally uniform
  limits of sequences in `discCentralizer φ`.
- **Proposition `\label{PR_abelian}`**
  (`mem_discCentralizer_iff_koenigsFun_shift_of_hyperbolic_or_zeroStep`,
  `discCentralizer_comm_of_hyperbolic_or_zeroStep`): shift characterization and abelianity of the
  centralizer for hyperbolic and parabolic zero-step self-maps.
- **Theorem `\label{TH_simultaneous}`** (`exists_simultaneous_abel_of_isNonElliptic`):
  simultaneous univalent solution to Abel's equations for any abelian subset of `discCentralizer φ`.
- **Formula `\eqref{EQ_formula-for-c}`** (`sMapNonElliptic`,
  `unique_abel_const_of_isNonElliptic`, `sMapNonElliptic_hasNontangentialLimit_of_isParabolic`,
  `sMapNonElliptic_eq_log_div_of_isHyperbolic`, `simultaneous_abel_const_formula`).
- **Theorem `\label{TH_dichotomy-nonelliptic}`**
  (`exists_nontrivial_semigroup_of_accPt_one_discCentralizer`): non-isolated identity in the
  centralizer yields a non-trivial continuous one-parameter semigroup inside the centralizer.
- **Section 1 Main Theorem** (`main_nonelliptic_centralizer_dichotomies`): combined statement of
  the four centralizer/embeddability dichotomies for non-elliptic self-maps.

All proofs rely solely on standard Lean axioms.
-/

open Complex Filter Metric Set Topology
open scoped Manifold

namespace Papers.arxiv_2311_04134

public section

/-! ### Section 1: Limit Dichotomy for Centralizers -/

private lemma univalent_limit_mem_discCentralizer_of_injOn {φ : UnivalentSelfMap unitDisc}
    {ψ_seq : ℕ → UnivalentSelfMap unitDisc} (hmem : ∀ k, ψ_seq k ∈ discCentralizer φ)
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ unitDisc)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ (ψ_seq k).toComplexFun z) ψ atTop unitDisc)
    (hinj : Set.InjOn ψ unitDisc) :
    ∃ ψ' ∈ discCentralizer φ, Set.EqOn ψ'.toComplexFun ψ unitDisc := by
  have hmaps_cl : Set.MapsTo ψ unitDisc (closedBall (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    exact le_of_tendsto (hconv.tendsto_at hz).norm (Eventually.of_forall fun k ↦
      (mem_ball_zero_iff.mp ((ψ_seq k).mapsTo_toComplexFun hz)).le)
  have hmaps : Set.MapsTo ψ unitDisc unitDisc := fun z hz ↦ by
    have hopen := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_unitDisc hψ_diff hinj
    have hmem_int := interior_maximal hmaps_cl.image_subset hopen (mem_image_of_mem ψ hz)
    rwa [interior_closedBall (0 : ℂ) one_ne_zero] at hmem_int
  let ψ' : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo hψ_diff hmaps hinj
  have hEq : Set.EqOn ψ'.toComplexFun ψ unitDisc :=
    HolMap.toComplexFun_mkOfMapsTo_eqOn hψ_diff hmaps
  have htend : Tendsto ψ_seq atTop (𝓝 ψ') := by
    rw [UnivalentMap.tendsto_univalentMap_iff_tendstoLocallyUniformlyOn isOpen_unitDisc]
    exact hconv.congr_right fun z hz ↦ (hEq hz).symm
  exact ⟨ψ', (isClosed_discCentralizer φ).mem_of_tendsto htend (Eventually.of_forall hmem), hEq⟩

private lemma eq_denjoyWolffPoint_of_const_in_unitDisc {φ : UnivalentSelfMap unitDisc}
    (hne : φ ≠ 1) {ψ_seq : ℕ → UnivalentSelfMap unitDisc}
    (hmem : ∀ k, ψ_seq k ∈ discCentralizer φ) {σ : ℂ} (hσ : σ ∈ unitDisc)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ (ψ_seq k).toComplexFun z)
      (fun _ ↦ σ) atTop unitDisc) :
    HolSelfMap.IsElliptic φ.toHolMap ∧ σ = HolSelfMap.denjoyWolffPoint φ.toHolMap := by
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have hφ_cont : ContinuousAt φ.toComplexFun σ :=
    (φ.continuousOn_toComplexFun σ hσ).continuousAt (isOpen_unitDisc.mem_nhds hσ)
  have hfix_c : φ.toComplexFun σ = σ := by
    refine tendsto_nhds_unique (hφ_cont.tendsto.comp (hconv.tendsto_at z₀.2))
      ((hconv.tendsto_at (φ z₀).2).congr fun k ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [UnivalentMap.toComplexFun_apply_of_mem _ z₀.2,
      UnivalentMap.toComplexFun_apply_of_mem _ (ψ_seq k z₀).2,
      UnivalentMap.toComplexFun_apply_of_mem _ (φ z₀).2]
    exact congrArg Subtype.val ((mem_discCentralizer_iff_forall.mp (hmem k) z₀).symm)
  have hfix : φ ⟨σ, hσ⟩ = ⟨σ, hσ⟩ := Subtype.ext <| by
    simpa [UnivalentMap.toComplexFun_apply_of_mem _ hσ] using hfix_c
  refine ⟨HolSelfMap.isElliptic_iff_exists_fixedPt.mpr ⟨⟨σ, hσ⟩, hfix⟩, ?_⟩
  have hne_hol := UnivalentSelfMap.toHolMap_ne_one_iff.mpr hne
  by_cases haut : HolSelfMap.IsEllipticAut φ.toHolMap
  · exact (HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut haut hne_hol hfix).symm
  · have hiter : ∀ n : ℕ, (φ.toHolMap.toComplexFun)^[n] σ = σ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]; simpa [UnivalentMap.toComplexFun_def] using hfix_c
    exact (HolSelfMap.denjoyWolffPoint_eq_of_tendsto_iterate haut (z := ⟨σ, hσ⟩)
      (by simp [hiter])).symm

private lemma eq_of_frequently_julia_horodisc {ψ_seq : ℕ → UnivalentSelfMap unitDisc}
    {τ σ : ℂ} (hτ : ‖τ‖ = 1) (hσ : ‖σ‖ = 1)
    (h0 : Tendsto (fun k ↦ (ψ_seq k).toComplexFun 0) atTop (𝓝 σ))
    (hfreq : ∃ᶠ k in atTop, ∃ d : ℂ, ‖d‖ ≤ 1 ∧
      Complex.HasAngularDerivAt (ψ_seq k).toHolMap.toComplexFun τ τ d) :
    σ = τ := by
  have hle_freq : ∃ᶠ k in atTop,
      ‖τ - (ψ_seq k).toComplexFun 0‖ ^ 2 ≤ 1 - ‖(ψ_seq k).toComplexFun 0‖ ^ 2 :=
    hfreq.mono fun k ⟨d, hd_le, hang⟩ ↦ by
      have hj := Complex.julia_lemma_of_hasAngularDerivAt
        (ψ_seq k).toHolMap.differentiableOn_toComplexFun
        (ψ_seq k).toHolMap.mapsTo_toComplexFun hang 0 (mem_ball_self one_pos)
      have h0_lt : ‖(ψ_seq k).toComplexFun 0‖ < 1 :=
        mem_ball_zero_iff.mp ((ψ_seq k).mapsTo_toComplexFun zero_mem_unitDisc)
      have hden_pos : 0 < 1 - ‖(ψ_seq k).toComplexFun 0‖ ^ 2 := by
        nlinarith [norm_nonneg ((ψ_seq k).toComplexFun 0)]
      have hrhs : ‖d‖ * (‖τ - 0‖ ^ 2 / (1 - ‖(0 : ℂ)‖ ^ 2)) ≤ 1 := by
        rw [sub_zero, hτ, norm_zero]; norm_num; exact hd_le
      exact (div_le_one hden_pos).mp (hj.trans hrhs)
  have hle : ‖τ - σ‖ ^ 2 ≤ 1 - ‖σ‖ ^ 2 := by
    by_contra hlt; push Not at hlt
    have hdiff : Tendsto (fun k ↦ ‖τ - (ψ_seq k).toComplexFun 0‖ ^ 2 -
        (1 - ‖(ψ_seq k).toComplexFun 0‖ ^ 2)) atTop
        (𝓝 (‖τ - σ‖ ^ 2 - (1 - ‖σ‖ ^ 2))) :=
      (((tendsto_const_nhds.sub h0).norm).pow 2).sub (tendsto_const_nhds.sub (h0.norm.pow 2))
    obtain ⟨k, hle_k, hgt_k⟩ :=
      (hle_freq.and_eventually (hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlt)))).exists
    linarith
  rw [hσ, one_pow, sub_self] at hle
  have hnorm0 : ‖τ - σ‖ = 0 := by nlinarith [norm_nonneg (τ - σ)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

private lemma isAutomorphism_of_mem_discCentralizer_of_isHyperbolic_isAutomorphism
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsHyperbolic φ.toHolMap)
    (haut : φ.IsAutomorphism) {ψ : UnivalentSelfMap unitDisc} (hψ : ψ ∈ discCentralizer φ) :
    ψ.IsAutomorphism := by
  obtain ⟨c, rfl⟩ :=
    (mem_discCentralizer_iff_shift_of_isHyperbolic_isAutomorphism hφ haut ψ).mp hψ
  have hmem_neg : ((-c : ℝ) : ℂ) ∈ koenigsShiftSemigroup φ :=
    (koenigsShiftSemigroup_eq_real_of_isHyperbolic_isAutomorphism hφ haut).ge
      (Complex.ofReal_im (-c))
  have hmem_pos : (c : ℂ) ∈ koenigsShiftSemigroup φ :=
    (koenigsShiftSemigroup_eq_real_of_isHyperbolic_isAutomorphism hφ haut).ge (Complex.ofReal_im c)
  have hmul : (tMap φ hφ.1 ⟨(c : ℂ), hmem_pos⟩ : UnivalentSelfMap unitDisc) *
      (tMap φ hφ.1 ⟨((-c : ℝ) : ℂ), hmem_neg⟩ : UnivalentSelfMap unitDisc) = 1 := by
    have hadd := tMap_add φ hφ.1 ⟨(c : ℂ), hmem_pos⟩ ⟨((-c : ℝ) : ℂ), hmem_neg⟩
    rw [show (⟨(c : ℂ) + ((-c : ℝ) : ℂ), add_mem_koenigsShiftSemigroup hmem_pos hmem_neg⟩ :
        koenigsShiftSemigroup φ) = ⟨0, zero_mem_koenigsShiftSemigroup φ⟩ from
      Subtype.ext (by simp), tMap_zero] at hadd
    exact (congrArg Subtype.val hadd).symm
  intro z
  refine ⟨(tMap φ hφ.1 ⟨((-c : ℝ) : ℂ), hmem_neg⟩ : UnivalentSelfMap unitDisc) z, ?_⟩
  simpa only [UnivalentSelfMap.mul_apply,
    UnivalentSelfMap.one_apply] using DFunLike.congr_fun hmul z

/-- **Theorem `\label{Thm:general2}` (Part A)**: if `φ ≠ 1` is not a hyperbolic automorphism and
`(ψ_k) ⊂ discCentralizer φ` converges locally uniformly on `unitDisc` to a holomorphic map `ψ`,
then either `ψ ∈ discCentralizer φ` or `ψ` is constant equal to the Denjoy--Wolff point of `φ`. -/
theorem centralizer_limit_dichotomy_not_hyperbolicAut {φ : UnivalentSelfMap unitDisc}
    (hne : φ ≠ 1) (hnot : ¬ (HolSelfMap.IsHyperbolic φ.toHolMap ∧ φ.IsAutomorphism))
    {ψ_seq : ℕ → UnivalentSelfMap unitDisc} (hmem : ∀ k, ψ_seq k ∈ discCentralizer φ)
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ unitDisc)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ (ψ_seq k).toComplexFun z) ψ atTop unitDisc) :
    (∃ ψ' ∈ discCentralizer φ, Set.EqOn ψ'.toComplexFun ψ unitDisc) ∨
      (∀ z ∈ unitDisc, ψ z = HolSelfMap.denjoyWolffPoint φ.toHolMap) := by
  rcases UnivalentMap.injOn_or_const_of_tendstoLocallyUniformlyOn
      isOpen_unitDisc (convex_ball (0 : ℂ) 1).isPreconnected hconv with hinj | ⟨σ, hσ_eq⟩
  · exact Or.inl (univalent_limit_mem_discCentralizer_of_injOn hmem hψ_diff hconv hinj)
  · right
    have hconv_c := hconv.congr_right hσ_eq
    have h0 : Tendsto (fun k ↦ (ψ_seq k).toComplexFun 0) atTop (𝓝 σ) :=
      hconv_c.tendsto_at zero_mem_unitDisc
    have hσ_le : ‖σ‖ ≤ 1 := le_of_tendsto h0.norm (Eventually.of_forall fun k ↦
      (mem_ball_zero_iff.mp ((ψ_seq k).mapsTo_toComplexFun zero_mem_unitDisc)).le)
    rcases lt_or_eq_of_le hσ_le with hσ_lt | hσ_eq1
    · have ⟨_, hσ_dw⟩ := eq_denjoyWolffPoint_of_const_in_unitDisc hne hmem
        (mem_unitDisc_iff.mpr hσ_lt) hconv_c
      exact fun z hz ↦ (hσ_eq z hz).trans hσ_dw
    · have hne_ell : HolSelfMap.IsNonElliptic φ.toHolMap := by
        by_contra hnot_ne
        have hell : HolSelfMap.IsElliptic φ.toHolMap := by
          rcases (HolSelfMap.trichotomy φ.toHolMap).1 with h | h | h
          · exact h
          · exact (hnot_ne h.1).elim
          · exact (hnot_ne h.1).elim
        obtain ⟨z₀, hz₀⟩ := HolSelfMap.isElliptic_iff_exists_fixedPt.mp hell
        have huniq := HolSelfMap.existsUnique_fixedPt_of_exists_fixedPt_ne_one
          (UnivalentSelfMap.toHolMap_ne_one_iff.mpr hne) hz₀
        have hfixk : ∀ k, (ψ_seq k).toComplexFun z₀.1 = z₀.1 := fun k ↦ by
          have hk : φ.toHolMap (ψ_seq k z₀) = ψ_seq k z₀ := by
            change φ (ψ_seq k z₀) = ψ_seq k z₀
            rw [mem_discCentralizer_iff_forall.mp (hmem k) z₀]; exact congrArg (ψ_seq k) hz₀
          rw [UnivalentMap.toComplexFun_apply_of_mem _ z₀.2, huniq.unique hk hz₀]
        have hσz : σ = z₀.1 :=
          tendsto_nhds_unique (hconv_c.tendsto_at z₀.2)
            (tendsto_const_nhds.congr fun k ↦ (hfixk k).symm)
        linarith [hσz ▸ mem_unitDisc_iff.mp z₀.2]
      have hev_ne : ∀ᶠ k in atTop, ψ_seq k ≠ 1 := by
        have hσ_ne0 : σ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hσ_eq1; norm_num at hσ_eq1
        filter_upwards [h0.eventually (isOpen_ne.mem_nhds hσ_ne0)] with k hk h1
        exact hk (by rw [h1, UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc]; rfl)
      have hfreq : ∃ᶠ k in atTop, ∃ d : ℂ, ‖d‖ ≤ 1 ∧
          Complex.HasAngularDerivAt (ψ_seq k).toHolMap.toComplexFun
            (HolSelfMap.denjoyWolffPoint φ.toHolMap)
            (HolSelfMap.denjoyWolffPoint φ.toHolMap) d :=
        hev_ne.frequently.mono fun k hk_ne ↦ by
          rcases hne_ell.hyperbolic_or_parabolic.1 with hhyp | hpar
          · obtain ⟨c, hc0, hc_mem, hψk⟩ :=
              (mem_discCentralizer_iff_shift_of_isHyperbolic_not_isAutomorphism hhyp
                (fun ha ↦ hnot ⟨hhyp, ha⟩) (ψ_seq k)).mp (hmem k)
            have hang := hψk ▸ hasAngularDerivAt_tMap_of_isHyperbolic hhyp hc_mem
            obtain ⟨hlam0, hlam1, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hhyp.1
            refine ⟨((Real.rpow (HolSelfMap.multiplier φ.toHolMap).re c : ℝ) : ℂ), ?_, hang⟩
            rw [Real.rpow_eq_pow, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le c)]
            exact Real.rpow_le_one hlam0.le hlam1 hc0
          · have hψk_par_dw : HolSelfMap.IsParabolic (ψ_seq k).toHolMap ∧
                HolSelfMap.denjoyWolffPoint (ψ_seq k).toHolMap =
                  HolSelfMap.denjoyWolffPoint φ.toHolMap := by
              by_cases h0s : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
              · obtain ⟨b, _, hkoen⟩ :=
                  exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep hpar h0s (hmem k)
                exact ⟨isParabolic_of_mem_discCentralizer_of_isParabolic hpar (hmem k) hk_ne,
                  denjoyWolffPoint_eq_of_isParabolic_comm_abel hpar hk_ne
                    (mem_discCentralizer_iff.mp (hmem k)) (koenigsFun_mdifferentiable φ)
                    (koenigsFun_injective φ) (koenigsFun_intertwine_of_isNonElliptic hpar.1) hkoen⟩
              · exact isParabolic_and_denjoyWolffPoint_eq_of_mem_discCentralizer_of_posStep
                  hpar h0s (hmem k) hk_ne
            have hang := HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hψk_par_dw.1.1
            obtain ⟨hm0, hm1, _, hmeq⟩ :=
              HolSelfMap.multiplier_spec_of_isNonElliptic hψk_par_dw.1.1
            rw [hψk_par_dw.2] at hang
            exact ⟨HolSelfMap.multiplier (ψ_seq k).toHolMap,
              by rw [hmeq, Complex.norm_real, Real.norm_of_nonneg hm0.le]; exact hm1, hang⟩
      have hσ_dw := eq_of_frequently_julia_horodisc hne_ell.norm_denjoyWolffPoint hσ_eq1 h0 hfreq
      exact fun z hz ↦ (hσ_eq z hz).trans hσ_dw

/-- **Theorem `\label{Thm:general2}` (Part B)**: if `φ` is a hyperbolic automorphism and
`(ψ_k) ⊂ discCentralizer φ` converges locally uniformly on `unitDisc` to a holomorphic map `ψ`,
then every `ψ_k` is an automorphism, and either `ψ ∈ discCentralizer φ` or `ψ` is constant equal
to one of the two boundary fixed points of `φ` (the Denjoy--Wolff points of `φ` and `φ⁻¹`). -/
theorem centralizer_limit_dichotomy_hyperbolicAut {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (haut : φ.IsAutomorphism)
    {ψ_seq : ℕ → UnivalentSelfMap unitDisc} (hmem : ∀ k, ψ_seq k ∈ discCentralizer φ)
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ unitDisc)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ (ψ_seq k).toComplexFun z) ψ atTop unitDisc) :
    (∀ k, (ψ_seq k).IsAutomorphism) ∧
      ((∃ ψ' ∈ discCentralizer φ, Set.EqOn ψ'.toComplexFun ψ unitDisc) ∨
        (∃ σ ∈ Metric.sphere (0 : ℂ) 1,
          (σ = HolSelfMap.denjoyWolffPoint φ.toHolMap ∨
            σ = HolSelfMap.denjoyWolffPoint
              (UnivalentSelfMap.autInv isOpen_unitDisc haut).toHolMap) ∧
          ∀ z ∈ unitDisc, ψ z = σ)) := by
  refine ⟨fun k ↦ isAutomorphism_of_mem_discCentralizer_of_isHyperbolic_isAutomorphism
    hφ haut (hmem k), ?_⟩
  rcases UnivalentMap.injOn_or_const_of_tendstoLocallyUniformlyOn
      isOpen_unitDisc (convex_ball (0 : ℂ) 1).isPreconnected hconv with hinj | ⟨σ, hσ_eq⟩
  · exact Or.inl (univalent_limit_mem_discCentralizer_of_injOn hmem hψ_diff hconv hinj)
  · right
    have hconv_c := hconv.congr_right hσ_eq
    have h0 : Tendsto (fun k ↦ (ψ_seq k).toComplexFun 0) atTop (𝓝 σ) :=
      hconv_c.tendsto_at zero_mem_unitDisc
    have hσ_le : ‖σ‖ ≤ 1 := le_of_tendsto h0.norm (Eventually.of_forall fun k ↦
      (mem_ball_zero_iff.mp ((ψ_seq k).mapsTo_toComplexFun zero_mem_unitDisc)).le)
    have hσ_eq1 : ‖σ‖ = 1 := by
      rcases lt_or_eq_of_le hσ_le with hlt | heq
      · have ⟨hell, _⟩ := eq_denjoyWolffPoint_of_const_in_unitDisc
          (UnivalentSelfMap.toHolMap_ne_one_iff.mp hφ.1.ne_one) hmem (mem_unitDisc_iff.mpr hlt)
          hconv_c
        exact ((HolSelfMap.trichotomy φ.toHolMap).2.1 ⟨hell, hφ⟩).elim
      · exact heq
    refine ⟨σ, mem_sphere_zero_iff_norm.mpr hσ_eq1, ?_, hσ_eq⟩
    let c : ℕ → ℝ := fun k ↦ sMapHyperbolic φ ⟨ψ_seq k, hmem k⟩
    by_cases hfreq_nn : ∃ᶠ k in atTop, 0 ≤ c k
    · left
      have hfreq : ∃ᶠ k in atTop, ∃ d : ℂ, ‖d‖ ≤ 1 ∧
          Complex.HasAngularDerivAt (ψ_seq k).toHolMap.toComplexFun
            (HolSelfMap.denjoyWolffPoint φ.toHolMap)
            (HolSelfMap.denjoyWolffPoint φ.toHolMap) d :=
        hfreq_nn.mono fun k hck ↦ by
          have hcmem := sMapHyperbolic_mem_koenigsShiftSemigroup hφ ⟨ψ_seq k, hmem k⟩
          have hang := hasAngularDerivAt_tMap_of_isHyperbolic hφ hcmem
          rw [congrArg Subtype.val (tMap_sMapHyperbolic hφ ⟨ψ_seq k, hmem k⟩)] at hang
          obtain ⟨hlam0, hlam1, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφ.1
          exact ⟨((Real.rpow (HolSelfMap.multiplier φ.toHolMap).re (c k) : ℝ) : ℂ),
            by rw [Real.rpow_eq_pow, Complex.norm_real,
                 Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
               exact Real.rpow_le_one hlam0.le hlam1 hck, hang⟩
      exact eq_of_frequently_julia_horodisc hφ.1.norm_denjoyWolffPoint hσ_eq1 h0 hfreq
    · right
      have hev_neg : ∀ᶠ k in atTop, c k < 0 := by
        simpa only [Filter.not_frequently, not_le] using hfreq_nn
      let φinv : UnivalentSelfMap unitDisc := UnivalentSelfMap.autInv isOpen_unitDisc haut
      have hneg1_mem : ((-1 : ℝ) : ℂ) ∈ koenigsShiftSemigroup φ :=
        (koenigsShiftSemigroup_eq_real_of_isHyperbolic_isAutomorphism hφ haut).ge
          (Complex.ofReal_im (-1))
      have hφinv_eq : φinv = (tMap φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩ :
          UnivalentSelfMap unitDisc) := by
        have hadd := tMap_add φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩
          ⟨1, one_mem_koenigsShiftSemigroup hφ.1⟩
        rw [show (⟨((-1 : ℝ) : ℂ) + 1, add_mem_koenigsShiftSemigroup hneg1_mem
            (one_mem_koenigsShiftSemigroup hφ.1)⟩ : koenigsShiftSemigroup φ) =
            ⟨0, zero_mem_koenigsShiftSemigroup φ⟩ from Subtype.ext (by simp), tMap_zero] at hadd
        have hmul : (tMap φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩ : UnivalentSelfMap unitDisc) *
            φ = 1 := by
          have h1 := congrArg Subtype.val hadd.symm
          rw [Submonoid.coe_mul, coe_tMap] at h1
          have h1' : (tMap φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩ : UnivalentSelfMap unitDisc) *
              (tMap φ hφ.1 ⟨1, one_mem_koenigsShiftSemigroup hφ.1⟩ :
                UnivalentSelfMap unitDisc) = 1 := h1
          rwa [tMap_one] at h1'
        calc φinv = 1 * φinv := (one_mul _).symm
          _ = ((tMap φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩ : UnivalentSelfMap unitDisc) * φ) *
              φinv := by rw [hmul]
          _ = (tMap φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩ : UnivalentSelfMap unitDisc) := by
              rw [mul_assoc, UnivalentSelfMap.mul_autInv, mul_one]
      have hφinv_ne : φinv ≠ 1 := fun h1 ↦
        (UnivalentSelfMap.toHolMap_ne_one_iff.mp hφ.1.ne_one) <| by
          have hm : φ * φinv = 1 := UnivalentSelfMap.mul_autInv isOpen_unitDisc haut
          rw [h1, mul_one] at hm
          exact hm
      obtain ⟨hφinv_hyp, hcent_eq, _⟩ := discCentralizer_eq_of_mem_discCentralizer_ne_one hφ
        (hφinv_eq ▸ (tMap φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩).2) hφinv_ne
      have hfreq : ∃ᶠ k in atTop, ∃ d : ℂ, ‖d‖ ≤ 1 ∧
          Complex.HasAngularDerivAt (ψ_seq k).toHolMap.toComplexFun
            (HolSelfMap.denjoyWolffPoint φinv.toHolMap)
            (HolSelfMap.denjoyWolffPoint φinv.toHolMap) d :=
        hev_neg.frequently.mono fun k hck ↦ by
          have hmem_inv : ψ_seq k ∈ discCentralizer φinv := hcent_eq.symm ▸ hmem k
          have hcmem_inv := sMapHyperbolic_mem_koenigsShiftSemigroup hφinv_hyp ⟨ψ_seq k, hmem_inv⟩
          have htk_inv : (tMap φinv hφinv_hyp.1
              ⟨(sMapHyperbolic φinv ⟨ψ_seq k, hmem_inv⟩ : ℂ), hcmem_inv⟩ :
              UnivalentSelfMap unitDisc) = ψ_seq k :=
            congrArg Subtype.val (tMap_sMapHyperbolic hφinv_hyp ⟨ψ_seq k, hmem_inv⟩)
          have hs_eq : sMapHyperbolic φinv ⟨ψ_seq k, hmem_inv⟩ = -c k := by
            have h1 : ∀ z : unitDisc, koenigsFun φinv (ψ_seq k z) =
                koenigsFun φinv z + (sMapHyperbolic φinv ⟨ψ_seq k, hmem_inv⟩ : ℂ) := fun z ↦ by
              have hkt := koenigsFun_tMap φinv hφinv_hyp.1
                ⟨(sMapHyperbolic φinv ⟨ψ_seq k, hmem_inv⟩ : ℂ), hcmem_inv⟩ z
              rwa [htk_inv] at hkt
            have h2_φinv : ∀ z : unitDisc, -koenigsFun φ (φinv z) = -koenigsFun φ z + 1 :=
              fun z ↦ by
                have hk := hφinv_eq ▸ koenigsFun_tMap φ hφ.1 ⟨((-1 : ℝ) : ℂ), hneg1_mem⟩ z
                rw [hk]; push_cast; ring
            have h2_ψk : ∀ z : unitDisc,
                -koenigsFun φ (ψ_seq k z) = -koenigsFun φ z + ((-c k : ℝ) : ℂ) := fun z ↦ by
              have htk := congrArg Subtype.val (tMap_sMapHyperbolic hφ ⟨ψ_seq k, hmem k⟩)
              have hk := koenigsFun_tMap φ hφ.1
                ⟨(c k : ℂ), sMapHyperbolic_mem_koenigsShiftSemigroup hφ ⟨ψ_seq k, hmem k⟩⟩ z
              rw [htk] at hk; rw [hk]; push_cast; ring
            exact_mod_cast (unique_abel_const_of_isHyperbolic hφinv_hyp h1
              (koenigsFun_mdifferentiable φ).neg h2_φinv h2_ψk).2.symm
          have hang := htk_inv ▸ hasAngularDerivAt_tMap_of_isHyperbolic hφinv_hyp hcmem_inv
          obtain ⟨hlam0, hlam1, _, _⟩ := HolSelfMap.multiplier_spec_of_isNonElliptic hφinv_hyp.1
          exact ⟨((Real.rpow (HolSelfMap.multiplier φinv.toHolMap).re
              (sMapHyperbolic φinv ⟨ψ_seq k, hmem_inv⟩) : ℝ) : ℂ),
            by rw [Real.rpow_eq_pow, Complex.norm_real,
                 Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
               exact Real.rpow_le_one hlam0.le hlam1 (by linarith [hs_eq]), hang⟩
      exact eq_of_frequently_julia_horodisc hφinv_hyp.1.norm_denjoyWolffPoint hσ_eq1 h0 hfreq

/-- **Theorem `\label{Thm:general2}` (combined)**: Parts (A) and (B) for locally uniform limits
of sequences in `discCentralizer φ`. -/
theorem centralizer_limit_dichotomy {φ : UnivalentSelfMap unitDisc} (hne : φ ≠ 1)
    {ψ_seq : ℕ → UnivalentSelfMap unitDisc} (hmem : ∀ k, ψ_seq k ∈ discCentralizer φ)
    {ψ : ℂ → ℂ} (hψ_diff : DifferentiableOn ℂ ψ unitDisc)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ (ψ_seq k).toComplexFun z) ψ atTop unitDisc) :
    (¬ (HolSelfMap.IsHyperbolic φ.toHolMap ∧ φ.IsAutomorphism) →
      (∃ ψ' ∈ discCentralizer φ, Set.EqOn ψ'.toComplexFun ψ unitDisc) ∨
        (∀ z ∈ unitDisc, ψ z = HolSelfMap.denjoyWolffPoint φ.toHolMap)) ∧
    (∀ (_hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (haut : φ.IsAutomorphism),
      (∀ k, (ψ_seq k).IsAutomorphism) ∧
        ((∃ ψ' ∈ discCentralizer φ, Set.EqOn ψ'.toComplexFun ψ unitDisc) ∨
          (∃ σ ∈ Metric.sphere (0 : ℂ) 1,
            (σ = HolSelfMap.denjoyWolffPoint φ.toHolMap ∨
              σ = HolSelfMap.denjoyWolffPoint
                (UnivalentSelfMap.autInv isOpen_unitDisc haut).toHolMap) ∧
            ∀ z ∈ unitDisc, ψ z = σ))) :=
  ⟨fun hnot ↦ centralizer_limit_dichotomy_not_hyperbolicAut hne hnot hmem hψ_diff hconv,
   fun hφ haut ↦ centralizer_limit_dichotomy_hyperbolicAut hφ haut hmem hψ_diff hconv⟩

/-! ### Section 2: Abelianity & Simultaneous Abel
-/

/-- **Proposition `\label{PR_abelian}` (characterization)**: for `φ` hyperbolic or parabolic of
zero hyperbolic step, `ψ ∈ discCentralizer φ` iff `koenigsFun φ ∘ ψ = koenigsFun φ + c` for some
complex constant `c`. -/
theorem mem_discCentralizer_iff_koenigsFun_shift_of_hyperbolic_or_zeroStep
    {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap ∨
      (HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap))
    (ψ : UnivalentSelfMap unitDisc) :
    ψ ∈ discCentralizer φ ↔ ∃ c : ℂ, ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + c := by
  have hne : HolSelfMap.IsNonElliptic φ.toHolMap := hφ.elim (fun h ↦ h.1) (fun h ↦ h.1.1)
  constructor
  · intro hψ
    rcases hφ with hhyp | ⟨hpar, h0⟩
    · obtain ⟨c, hc⟩ := exists_koenigsFun_comp_eq_add_real_of_isHyperbolic hhyp hψ
      exact ⟨(c : ℂ), hc⟩
    · obtain ⟨c, _, hc⟩ := exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep hpar h0 hψ
      exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    rw [mem_discCentralizer_iff_forall]
    intro z; apply koenigsFun_injective φ
    rw [koenigsFun_intertwine_of_isNonElliptic hne (ψ z), hc z, hc (φ z),
      koenigsFun_intertwine_of_isNonElliptic hne z]
    ring

/-- **Proposition `\label{PR_abelian}` (abelianity)**: for `φ` hyperbolic or parabolic of zero
hyperbolic step, `discCentralizer φ` is abelian. -/
theorem discCentralizer_comm_of_hyperbolic_or_zeroStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap ∨
      (HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap))
    {ψ₁ ψ₂ : UnivalentSelfMap unitDisc} (h₁ : ψ₁ ∈ discCentralizer φ)
    (h₂ : ψ₂ ∈ discCentralizer φ) : ψ₁ * ψ₂ = ψ₂ * ψ₁ :=
  hφ.elim (fun hhyp ↦ discCentralizer_comm_of_isHyperbolic hhyp h₁ h₂)
    (fun ⟨hpar, h0⟩ ↦ discCentralizer_comm_of_isParabolic_zeroStep hpar h0 h₁ h₂)

/-- **Theorem `\label{TH_simultaneous}`**: for any non-elliptic `φ : UnivalentSelfMap unitDisc`
and abelian subset `Δ ⊆ discCentralizer φ`, there exists a univalent map `h : unitDisc → ℂ`
solving `h (φ z) = h z + 1` and `h (ψ z) = h z + c_ψ` simultaneously for all `ψ ∈ Δ`. -/
theorem exists_simultaneous_abel_of_isNonElliptic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    {Δ : Set (UnivalentSelfMap unitDisc)} (hΔ_sub : Δ ⊆ discCentralizer φ)
    (hΔ_comm : ∀ ψ₁ ∈ Δ, ∀ ψ₂ ∈ Δ, ψ₁ * ψ₂ = ψ₂ * ψ₁) :
    ∃ h : unitDisc → ℂ,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ Function.Injective h ∧
      (∀ z : unitDisc, h (φ z) = h z + 1) ∧
      ∀ ψ : Δ, ∃ c : ℂ, ∀ z : unitDisc, h (ψ.1 z) = h z + c := by
  rcases hφ.hyperbolic_or_parabolic.1 with hhyp | hpar
  · exact ⟨koenigsFun φ, koenigsFun_mdifferentiable φ, koenigsFun_injective φ,
      koenigsFun_intertwine_of_isNonElliptic hφ, fun ψ ↦
        (mem_discCentralizer_iff_koenigsFun_shift_of_hyperbolic_or_zeroStep
          (Or.inl hhyp) ψ.1).mp (hΔ_sub ψ.2)⟩
  · by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
    · exact ⟨koenigsFun φ, koenigsFun_mdifferentiable φ, koenigsFun_injective φ,
        koenigsFun_intertwine_of_isNonElliptic hφ, fun ψ ↦
          (mem_discCentralizer_iff_koenigsFun_shift_of_hyperbolic_or_zeroStep
            (Or.inr ⟨hpar, h0⟩) ψ.1).mp (hΔ_sub ψ.2)⟩
    · obtain ⟨_, c, _, _, _, hh_diff, hh_inj, hh_φ, hh_ψ⟩ :=
        exists_beta_simultaneous_of_isParabolic_posStep hpar h0 hΔ_sub hΔ_comm
      exact ⟨_, hh_diff, hh_inj, hh_φ, fun ψ ↦ ⟨c ψ, hh_ψ ψ⟩⟩

/-! ### Section 3: Formula for the Simultaneous Abel Constant (`\eqref{EQ_formula-for-c}`) -/

/-- Unified simultaneous Abel constant `c_{φ, ψ}` for a non-elliptic self-map `φ` and
`ψ ∈ discCentralizer φ`, matching `sMapParabolic φ ψ` in the parabolic case and
`(sMapHyperbolic φ ψ : ℂ)` in the hyperbolic case. -/
@[expose] noncomputable def sMapNonElliptic (φ : UnivalentSelfMap unitDisc)
    (ψ : discCentralizer φ) : ℂ := by
  classical
  exact if HolSelfMap.IsParabolic φ.toHolMap then sMapParabolic φ ψ
    else (sMapHyperbolic φ ψ : ℂ)

/-- Definitional formula for `sMapNonElliptic`. -/
lemma sMapNonElliptic_def (φ : UnivalentSelfMap unitDisc) (ψ : discCentralizer φ) :
    sMapNonElliptic φ ψ =
      @ite ℂ (HolSelfMap.IsParabolic φ.toHolMap) (Classical.propDecidable _)
        (sMapParabolic φ ψ) (sMapHyperbolic φ ψ : ℂ) := rfl

@[simp]
lemma sMapNonElliptic_of_isParabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (ψ : discCentralizer φ) :
    sMapNonElliptic φ ψ = sMapParabolic φ ψ := by
  classical simp [sMapNonElliptic, hφ]

@[simp]
lemma sMapNonElliptic_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (ψ : discCentralizer φ) :
    sMapNonElliptic φ ψ = (sMapHyperbolic φ ψ : ℂ) := by
  classical
  have hnot : ¬ HolSelfMap.IsParabolic φ.toHolMap :=
    fun hp ↦ hφ.1.hyperbolic_or_parabolic.2 ⟨hφ, hp⟩
  simp [sMapNonElliptic, hnot]

/-- Uniqueness of the simultaneous Abel constant (`\eqref{EQ_two-Abel-in-remark}`): for any
non-elliptic `φ` and `ψ ∈ discCentralizer φ`, `sMapNonElliptic φ ψ` is the unique complex constant
`c` admitting a univalent solution `h_* : unitDisc → ℂ` to `h_* ∘ φ = h_* + 1` and
`h_* ∘ ψ = h_* + c`. -/
theorem unique_abel_const_of_isNonElliptic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (ψ : discCentralizer φ)
    {hstar : unitDisc → ℂ} (hh_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar)
    (hh_inj : Function.Injective hstar) {c : ℂ}
    (hstar_φ : ∀ z : unitDisc, hstar (φ z) = hstar z + 1)
    (hstar_ψ : ∀ z : unitDisc, hstar (ψ.1 z) = hstar z + c) :
    c = sMapNonElliptic φ ψ := by
  rcases hφ.hyperbolic_or_parabolic.1 with hhyp | hpar
  · rw [sMapNonElliptic_of_isHyperbolic hhyp]
    have hψ_koen : ∀ z : unitDisc, koenigsFun φ (ψ.1 z) =
        koenigsFun φ z + (sMapHyperbolic φ ψ : ℂ) := fun z ↦ by
      have ht := congrArg Subtype.val (tMap_sMapHyperbolic hhyp ψ)
      have hk := koenigsFun_tMap φ hhyp.1
        ⟨(sMapHyperbolic φ ψ : ℂ), sMapHyperbolic_mem_koenigsShiftSemigroup hhyp ψ⟩ z
      rwa [ht] at hk
    exact (unique_abel_const_of_isHyperbolic hhyp hψ_koen hh_diff hstar_φ hstar_ψ).2
  · rw [sMapNonElliptic_of_isParabolic hpar]
    by_cases h0 : HolSelfMap.IsZeroHyperbolicStep φ.toHolMap
    · rw [sMapParabolic_eq_zeroStep]
      exact unique_abel_const_of_isParabolic_zeroStep hpar h0 ψ hh_diff hh_inj hstar_φ hstar_ψ
    · rw [sMapParabolic_eq_posStep]
      exact unique_abel_const_of_isParabolic_posStep hpar h0 ψ hh_diff hh_inj hstar_φ hstar_ψ

/-- Angular-limit formula (`\eqref{EQ_formula-for-c}`, parabolic branch): for parabolic `φ`,
`sMapNonElliptic φ ψ = ∠lim_{z → τ} (ψ(z) - z) / (φ(z) - z)`. -/
theorem sMapNonElliptic_hasNontangentialLimit_of_isParabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap) (ψ : discCentralizer φ) :
    Complex.HasNontangentialLimit
      (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
        (φ.toHolMap.toComplexFun z - z))
      (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapNonElliptic φ ψ) := by
  rw [sMapNonElliptic_of_isParabolic hφ]; exact hasNontangentialLimit_sMapParabolic hφ ψ

/-- Angular-derivative ratio formula (`\eqref{EQ_formula-for-c}`, hyperbolic branch): for
hyperbolic `φ`, `sMapNonElliptic φ ψ = log ψ'(τ) / log φ'(τ)`. -/
theorem sMapNonElliptic_eq_log_div_of_isHyperbolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsHyperbolic φ.toHolMap) (ψ : discCentralizer φ) :
    sMapNonElliptic φ ψ =
      ((Real.log (angularDerivAt (ψ : UnivalentSelfMap unitDisc).toHolMap
          (HolSelfMap.denjoyWolffPoint φ.toHolMap)).re /
        Real.log (angularDerivAt φ.toHolMap
          (HolSelfMap.denjoyWolffPoint φ.toHolMap)).re : ℝ) : ℂ) := by
  rw [sMapNonElliptic_of_isHyperbolic hφ, sMapHyperbolic_def,
    angularDerivAt_eq_multiplier_of_isNonElliptic hφ.1]

/-- **Formula `\eqref{EQ_formula-for-c}` (combined)**: for any non-elliptic `φ` and
`ψ ∈ discCentralizer φ`, `sMapNonElliptic φ ψ` is the unique simultaneous Abel constant and
satisfies the parabolic angular-limit and hyperbolic logarithmic-derivative formulas. -/
theorem simultaneous_abel_const_formula {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) (ψ : discCentralizer φ) :
    (∀ {hstar : unitDisc → ℂ}, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar → Function.Injective hstar →
      ∀ {c : ℂ}, (∀ z : unitDisc, hstar (φ z) = hstar z + 1) →
        (∀ z : unitDisc, hstar (ψ.1 z) = hstar z + c) → c = sMapNonElliptic φ ψ) ∧
    (HolSelfMap.IsParabolic φ.toHolMap →
      Complex.HasNontangentialLimit
        (fun z ↦ ((ψ : UnivalentSelfMap unitDisc).toHolMap.toComplexFun z - z) /
          (φ.toHolMap.toComplexFun z - z))
        (HolSelfMap.denjoyWolffPoint φ.toHolMap) (sMapNonElliptic φ ψ)) ∧
    (HolSelfMap.IsHyperbolic φ.toHolMap →
      sMapNonElliptic φ ψ =
        ((Real.log (angularDerivAt (ψ : UnivalentSelfMap unitDisc).toHolMap
            (HolSelfMap.denjoyWolffPoint φ.toHolMap)).re /
          Real.log (angularDerivAt φ.toHolMap
            (HolSelfMap.denjoyWolffPoint φ.toHolMap)).re : ℝ) : ℂ)) :=
  ⟨fun hh_diff hh_inj _ hφ' hψ' ↦
      unique_abel_const_of_isNonElliptic hφ ψ hh_diff hh_inj hφ' hψ',
   fun hpar ↦ sMapNonElliptic_hasNontangentialLimit_of_isParabolic hpar ψ,
   fun hhyp ↦ sMapNonElliptic_eq_log_div_of_isHyperbolic hhyp ψ⟩

/-! ### Section 4: Non-Elliptic Centralizer Dichotomy -/

private lemma isSchlicht_div_deriv_zero {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h unitDisc)
    (hh_inj : Set.InjOn h unitDisc) (hh0 : h 0 = 0) :
    Complex.IsSchlicht (fun z ↦ h z / deriv h 0) := by
  have hd0 : deriv h 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_unitDisc hh_inj zero_mem_unitDisc
  rw [Complex.isSchlicht_iff]
  refine ⟨hh_diff.div_const _, fun z₁ hz₁ z₂ hz₂ hEq ↦ hh_inj hz₁ hz₂ ((div_left_inj₀ hd0).mp hEq),
    by simp [hh0], ?_⟩
  have hda : DifferentiableAt ℂ h 0 :=
    (hh_diff 0 zero_mem_unitDisc).differentiableAt (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)
  rw [show (fun z ↦ h z / deriv h 0) = (fun z ↦ (deriv h 0)⁻¹ * h z) by ext z; rw [div_eq_inv_mul],
    deriv_const_mul _ hda, inv_mul_cancel₀ hd0]

private lemma koebe_ball_subset_image_of_injOn {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h unitDisc) (hh_inj : Set.InjOn h unitDisc) (hh0 : h 0 = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ unitDisc) :
    ball (h z₀) ((1 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) * ‖deriv h z₀‖) ⊆ h '' unitDisc := by
  have hd0 : deriv h 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_unitDisc hh_inj zero_mem_unitDisc
  have hball := Complex.ball_one_fourth_subset_image_of_isSchlicht
    (Complex.isSchlicht_moebiusRenorm (isSchlicht_div_deriv_zero hh_diff hh_inj hh0) hz₀)
  have hdz₀ : deriv h z₀ ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hh_diff isOpen_unitDisc hh_inj hz₀
  have h1z : (1 : ℝ) - ‖z₀‖ ^ 2 > 0 := by
    have := mem_unitDisc_iff.mp hz₀; nlinarith [norm_nonneg z₀]
  have hscale_ne : ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv h z₀) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h1z.ne') hdz₀
  have hderiv_f : deriv (fun z ↦ h z / deriv h 0) z₀ = deriv h z₀ / deriv h 0 := by
    have hda := (hh_diff z₀ hz₀).differentiableAt (isOpen_unitDisc.mem_nhds hz₀)
    rw [show (fun z ↦ h z / deriv h 0) =
      (fun z ↦ (deriv h 0)⁻¹ * h z) by ext z; rw [div_eq_inv_mul],
      deriv_const_mul _ hda, div_eq_inv_mul]
  intro w hw
  have hζ_mem : (w - h z₀) / ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv h z₀) ∈ ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff, norm_div, norm_mul,
      show ‖(1 : ℂ) - (‖z₀‖ : ℂ) ^ 2‖ = 1 - ‖z₀‖ ^ 2 by
        rw [show (1 : ℂ) - (‖z₀‖ : ℂ) ^ 2 = ((1 - ‖z₀‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg h1z.le],
      div_lt_iff₀ (mul_pos h1z (norm_pos_iff.mpr hdz₀))]
    have hw' : ‖w - h z₀‖ < (1 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) * ‖deriv h z₀‖ := by
      simpa [mem_ball, dist_eq_norm] using hw
    linarith
  obtain ⟨u, hu, hu_eq⟩ := hball hζ_mem
  rw [Complex.moebiusRenorm_apply, hderiv_f] at hu_eq
  let z : ℂ := (u + z₀) / (1 + starRingEnd ℂ z₀ * u)
  have hz_mem : z ∈ unitDisc := by
    have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    have hz01 : ‖z₀‖ < 1 := mem_unitDisc_iff.mp hz₀
    have hden_ne : 1 + starRingEnd ℂ z₀ * u ≠ 0 := fun heq ↦ by
      have h1 : ‖starRingEnd ℂ z₀ * u‖ = 1 := by
        rw [← neg_eq_iff_add_eq_zero.mpr heq, norm_neg, norm_one]
      rw [norm_mul, Complex.norm_conj] at h1; nlinarith [norm_nonneg z₀, norm_nonneg u]
    rw [mem_unitDisc_iff, norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
    have hsq : ‖1 + starRingEnd ℂ z₀ * u‖ ^ 2 - ‖u + z₀‖ ^ 2 = (1 - ‖z₀‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]; ring
    have hpos : 0 < ‖1 + starRingEnd ℂ z₀ * u‖ ^ 2 - ‖u + z₀‖ ^ 2 :=
      hsq ▸ mul_pos h1z (by nlinarith [norm_nonneg u])
    nlinarith [norm_nonneg (u + z₀), norm_nonneg (1 + starRingEnd ℂ z₀ * u)]
  refine ⟨z, hz_mem, ?_⟩
  rw [show (h z / deriv h 0 - h z₀ / deriv h 0) /
      ((1 - (‖z₀‖ : ℂ) ^ 2) * (deriv h z₀ / deriv h 0)) =
      (h z - h z₀) / ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv h z₀) by field_simp [hd0, hscale_ne]] at hu_eq
  exact sub_left_inj.mp ((div_left_inj₀ hscale_ne).mp hu_eq)

private lemma image_subset_kernel_of_tendstoLocallyUniformlyOn {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hh_diff : ∀ n, DifferentiableOn ℂ (h n) unitDisc)
    (hh_inj : ∀ n, Set.InjOn (h n) unitDisc) (hh0 : ∀ n, h n 0 = 0)
    (hg_diff : DifferentiableOn ℂ g unitDisc) (hg_inj : Set.InjOn g unitDisc)
    (hconv : TendstoLocallyUniformlyOn h g atTop unitDisc) :
    g '' unitDisc ⊆ ⋃ m : ℕ, interior (⋂ n ≥ m, h n '' unitDisc) := by
  rintro w₀ ⟨z₀, hz₀, rfl⟩
  have hd_lim : Tendsto (fun n ↦ deriv (h n) z₀) atTop (𝓝 (deriv g z₀)) := by
    let F : ℕ → HolMap unitDisc Set.univ :=
      fun n ↦ HolMap.mkOfMapsTo (hh_diff n) (fun _ _ ↦ Set.mem_univ _)
    let f : HolMap unitDisc Set.univ := HolMap.mkOfMapsTo hg_diff (fun _ _ ↦ Set.mem_univ _)
    have hF_tend : Tendsto F atTop (𝓝 f) := by
      rw [HolMap.tendsto_holMap_iff_tendstoLocallyUniformlyOn isOpen_unitDisc]
      refine (hconv.congr_right fun z hz ↦
        (HolMap.toComplexFun_mkOfMapsTo_eqOn hg_diff _ hz).symm).congr fun n z hz ↦
        (HolMap.toComplexFun_mkOfMapsTo_eqOn (hh_diff n) _ hz).symm
    have hd := (HolMap.tendsto_deriv_of_tendsto isOpen_unitDisc hF_tend).tendsto_at hz₀
    have heqF : ∀ n, deriv (F n).toComplexFun z₀ = deriv (h n) z₀ := fun n ↦
      Filter.EventuallyEq.deriv_eq <| Filter.eventuallyEq_of_mem (isOpen_unitDisc.mem_nhds hz₀)
        fun z hz ↦ HolMap.toComplexFun_mkOfMapsTo_eqOn (hh_diff n) _ hz
    have heqf : deriv f.toComplexFun z₀ = deriv g z₀ :=
      Filter.EventuallyEq.deriv_eq <| Filter.eventuallyEq_of_mem (isOpen_unitDisc.mem_nhds hz₀)
        fun z hz ↦ HolMap.toComplexFun_mkOfMapsTo_eqOn hg_diff _ hz
    simpa [heqF, heqf] using hd
  have h1z : 0 < 1 - ‖z₀‖ ^ 2 := by have := mem_unitDisc_iff.mp hz₀; nlinarith [norm_nonneg z₀]
  set R : ℝ := (1 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) * ‖deriv g z₀‖
  have hR_pos : 0 < R := mul_pos (mul_pos (by norm_num) h1z)
    (norm_pos_iff.mpr (TauCeti.deriv_ne_zero_of_injOn hg_diff isOpen_unitDisc hg_inj hz₀))
  have hev1 : ∀ᶠ n in atTop, dist (h n z₀) (g z₀) < R / 4 :=
    (hconv.tendsto_at hz₀).eventually (Metric.ball_mem_nhds _ (by linarith))
  have hev2 : ∀ᶠ n in atTop, R / 2 < (1 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) * ‖deriv (h n) z₀‖ :=
    (tendsto_const_nhds.mul hd_lim.norm).eventually (Ioi_mem_nhds (show R / 2 < R by linarith))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hev1.and hev2)
  refine mem_iUnion.mpr ⟨m, interior_maximal ?_ isOpen_ball
    (mem_ball_self (by positivity : 0 < R / 4))⟩
  intro w hw; simp only [mem_iInter]; intro n hn
  apply koebe_ball_subset_image_of_injOn (hh_diff n) (hh_inj n) (hh0 n) hz₀
  rw [mem_ball]
  calc dist w (h n z₀) ≤ dist w (g z₀) + dist (g z₀) (h n z₀) := dist_triangle _ _ _
    _ < R / 4 + R / 4 := add_lt_add (mem_ball.mp hw) (by rw [dist_comm]; exact (hm n hn).1)
    _ = R / 2 := by ring
    _ < (1 / 4 : ℝ) * (1 - ‖z₀‖ ^ 2) * ‖deriv (h n) z₀‖ := (hm n hn).2

private lemma isPreconnected_biUnion_ball_of_cover {ι : Type*} {C : Set ℂ} (hC : IsPreconnected C)
    {s : Finset ι} {c : ι → ℂ} {r : ι → ℝ} (hc : ∀ i ∈ s, c i ∈ C) (hr : ∀ i ∈ s, 0 < r i)
    (hcov : C ⊆ ⋃ i ∈ s, ball (c i) (r i)) :
    IsPreconnected (⋃ i ∈ s, ball (c i) (r i)) := by
  intro U₁ U₂ hU₁ hU₂ hW hW₁ hW₂
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hlift : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B →
      (⋃ i ∈ s, ball (c i) (r i)) ⊆ A ∪ B →
      ((⋃ i ∈ s, ball (c i) (r i)) ∩ (A ∩ B)) = ∅ →
      ((⋃ i ∈ s, ball (c i) (r i)) ∩ A).Nonempty → (C ∩ A).Nonempty := by
    intro A B hA hB hAB hABe ⟨x, hxW, hxA⟩
    obtain ⟨i, hi, hxB⟩ := mem_iUnion₂.mp hxW
    refine ⟨c i, hc i hi, by_contra fun hciA ↦ ?_⟩
    have hciB := (hAB (mem_biUnion hi (mem_ball_self (hr i hi)))).resolve_left hciA
    obtain ⟨y, hyB, hyAB⟩ := (convex_ball (c i) (r i)).isPreconnected A B hA hB
      ((subset_biUnion_of_mem (u := fun j ↦ ball (c j) (r j)) hi).trans hAB)
      ⟨x, hxB, hxA⟩ ⟨c i, mem_ball_self (hr i hi), hciB⟩
    exact Set.eq_empty_iff_forall_notMem.mp hABe y ⟨mem_biUnion hi hyB, hyAB⟩
  obtain ⟨y, hyC, hy₁₂⟩ := hC U₁ U₂ hU₁ hU₂ (hcov.trans hW)
    (hlift hU₁ hU₂ hW hemp hW₁)
    (hlift hU₂ hU₁ (by rwa [union_comm]) (by rwa [inter_comm U₂ U₁]) hW₂)
  exact Set.eq_empty_iff_forall_notMem.mp hemp y ⟨hcov hyC, hy₁₂⟩

private lemma connectedComponentIn_kernel_subset_image {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hh_diff : ∀ n, DifferentiableOn ℂ (h n) unitDisc)
    (hh_inj : ∀ n, Set.InjOn (h n) unitDisc) (hh0 : ∀ n, h n 0 = 0)
    (hg_diff : DifferentiableOn ℂ g unitDisc) (hg_inj : Set.InjOn g unitDisc) (hg0 : g 0 = 0)
    (hconv : TendstoLocallyUniformlyOn h g atTop unitDisc) :
    connectedComponentIn (⋃ m : ℕ, interior (⋂ n ≥ m, h n '' unitDisc)) 0 ⊆ g '' unitDisc := by
  let U : Set ℂ := ⋃ m : ℕ, interior (⋂ n ≥ m, h n '' unitDisc)
  let V : Set ℂ := connectedComponentIn U 0
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_interior
  have h0_Ω : (0 : ℂ) ∈ g '' unitDisc := ⟨0, zero_mem_unitDisc, hg0⟩
  have h0_U : (0 : ℂ) ∈ U :=
    image_subset_kernel_of_tendstoLocallyUniformlyOn hh_diff hh_inj hh0 hg_diff hg_inj hconv h0_Ω
  have hV_open : IsOpen V := hU_open.connectedComponentIn
  have hV_path : IsPathConnected V :=
    hV_open.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr h0_U)
  intro w hwV
  obtain ⟨γ, hγ⟩ := hV_path.joinedIn 0 (mem_connectedComponentIn h0_U) w hwV
  have hr_ex : ∀ t : unitInterval, ∃ r > 0, closedBall (γ t) r ⊆ V := fun t ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (γ t) (hγ t)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr_pos hr_sub using hr_ex
  obtain ⟨s, hs_cov⟩ := (isCompact_range γ.continuous).elim_finite_subcover
    (fun t : unitInterval ↦ ball (γ t) (r t)) (fun _ ↦ isOpen_ball)
    (fun x ⟨t, ht⟩ ↦ mem_iUnion.mpr ⟨t, ht ▸ mem_ball_self (hr_pos t)⟩)
  let W : Set ℂ := ⋃ t ∈ s, ball (γ t) (r t)
  let K : Set ℂ := ⋃ t ∈ s, closedBall (γ t) (r t)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have h0W : (0 : ℂ) ∈ W := hs_cov ⟨0, γ.source⟩
  have hwW : w ∈ W := hs_cov ⟨1, γ.target⟩
  have hW_conn : IsPreconnected W :=
    isPreconnected_biUnion_ball_of_cover
      (by simpa [image_univ] using isPreconnected_univ.image γ γ.continuous.continuousOn)
      (fun t _ ↦ mem_range_self t) (fun t _ ↦ hr_pos t) hs_cov
  obtain ⟨tfin, htfin⟩ := (s.isCompact_biUnion fun t _ ↦ isCompact_closedBall (γ t) (r t))
    |>.elim_finite_subcover (fun m : ℕ ↦ interior (⋂ n ≥ m, h n '' unitDisc))
      (fun _ ↦ isOpen_interior) ((iUnion₂_subset fun t _ ↦ hr_sub t).trans
        (connectedComponentIn_subset U 0))
  let m₀ : ℕ := tfin.sup id
  have hW_sub_Ω : ∀ k : ℕ, W ⊆ h (m₀ + k) '' unitDisc := fun k ζ hζW ↦ by
    obtain ⟨m, hm_t, hζm⟩ :=
      mem_iUnion₂.mp (htfin (iUnion₂_mono (fun _ _ ↦ ball_subset_closedBall) hζW))
    exact mem_iInter₂.mp (interior_subset hζm) (m₀ + k)
      ((Finset.le_sup (f := id) hm_t).trans (Nat.le_add_right m₀ k))
  let F : ℕ → ℂ → ℂ := fun k ↦ Function.invFunOn (h (m₀ + k)) unitDisc
  have hF_diff : ∀ k, DifferentiableOn ℂ (F k) W := fun k ↦
    ((hh_diff (m₀ + k)).invFunOn isOpen_unitDisc (hh_inj (m₀ + k))).mono (hW_sub_Ω k)
  have hF_maps : ∀ k, Set.MapsTo (F k) W unitDisc := fun k ζ hζW ↦
    Function.invFunOn_mem (hW_sub_Ω k hζW)
  have hF_inj : ∀ k, Set.InjOn (F k) W := fun k ζ₁ hζ₁ ζ₂ hζ₂ hEq ↦ by
    have h1 : h (m₀ + k) (F k ζ₁) = ζ₁ := Function.invFunOn_eq (hW_sub_Ω k hζ₁)
    have h2 : h (m₀ + k) (F k ζ₂) = ζ₂ := Function.invFunOn_eq (hW_sub_Ω k hζ₂)
    rw [← h1, ← h2, hEq]
  have hF_bdd : TauCeti.IsLocallyBoundedOn F W :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun k ζ hζ ↦
      (mem_ball_zero_iff.mp (hF_maps k hζ)).le
  obtain ⟨σ, G, hσ_mono, hG_diff, hG_conv⟩ := TauCeti.montel hW_open hF_diff hF_bdd
  have hΩ_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_unitDisc hg_diff hg_inj
  have hG_inv : ∀ ζ ∈ g '' unitDisc ∩ W, G ζ = Function.invFunOn g unitDisc ζ := by
    rintro ζ ⟨⟨z, hz, rfl⟩, hζW⟩
    have hadd : Tendsto (fun k ↦ m₀ + σ k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_left (σ k) m₀) hσ_mono.tendsto_atTop
    have hhz : Tendsto (fun k ↦ h (m₀ + σ k) z) atTop (𝓝 (g z)) :=
      (hconv.tendsto_at hz).comp hadd
    have hhz_within : Tendsto (fun k ↦ h (m₀ + σ k) z) atTop (𝓝[W] (g z)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhz
        (hhz.eventually (hW_open.mem_nhds hζW))
    have hcomp := hG_conv.tendsto_comp (hG_diff.continuousOn (g z) hζW) hζW hhz_within
    have hconst : ∀ k, F (σ k) (h (m₀ + σ k) z) = z := fun k ↦
      (hh_inj (m₀ + σ k)).leftInvOn_invFunOn hz
    have hGz : G (g z) = z := tendsto_nhds_unique hcomp (by simp [hconst])
    rw [hGz, hg_inj.leftInvOn_invFunOn hz]
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hΩ_open.inter hW_open) 0 ⟨h0_Ω, h0W⟩
  have hG_not_const : ¬ ∃ v : ℂ, ∀ ζ ∈ W, G ζ = v := by
    rintro ⟨v, hv⟩
    let ζ₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hζ₁_ball : ζ₁ ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ_pos).le]
      exact half_lt_self hδ_pos
    have hinv_eq : Function.invFunOn g unitDisc 0 = Function.invFunOn g unitDisc ζ₁ := by
      rw [← hG_inv 0 ⟨h0_Ω, h0W⟩, ← hG_inv ζ₁ (hδ_sub hζ₁_ball),
        hv 0 h0W, hv ζ₁ (hδ_sub hζ₁_ball).2]
    have h01 : (0 : ℂ) = ζ₁ := by
      rw [← Function.invFunOn_eq h0_Ω, ← Function.invFunOn_eq (hδ_sub hζ₁_ball).1, hinv_eq]
    have hne0 : ζ₁ ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hδ_pos).ne'
    exact hne0 h01.symm
  have hG_inj : Set.InjOn G W :=
    (TauCeti.hurwitz_injOn hW_open hW_conn (Eventually.of_forall fun k ↦ hF_diff (σ k))
      hG_conv (Frequently.of_forall fun k ↦ hF_inj (σ k))).resolve_right hG_not_const
  have hG_maps : Set.MapsTo G W unitDisc := by
    have hG_cl : Set.MapsTo G W (closedBall (0 : ℂ) 1) := fun ζ hζW ↦ by
      rw [mem_closedBall_zero_iff]
      exact le_of_tendsto (hG_conv.tendsto_at hζW).norm (Eventually.of_forall fun k ↦
        (mem_ball_zero_iff.mp (hF_maps (σ k) hζW)).le)
    have hG_open := TauCeti.isOpen_image_of_differentiableOn_of_injOn hW_open hG_diff hG_inj
    intro ζ hζW
    have hmem_int := interior_maximal hG_cl.image_subset hG_open (mem_image_of_mem G hζW)
    rwa [interior_closedBall (0 : ℂ) one_ne_zero] at hmem_int
  have hcomp_an : AnalyticOnNhd ℂ (fun ζ ↦ g (G ζ) - ζ) W :=
    ((hg_diff.comp hG_diff hG_maps).sub differentiableOn_id).analyticOnNhd hW_open
  have hev_zero : (fun ζ ↦ g (G ζ) - ζ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with ζ hζ
    dsimp only [Pi.zero_apply]
    rw [hG_inv ζ (hδ_sub hζ), Function.invFunOn_eq (hδ_sub hζ).1, sub_self]
  exact ⟨G w, hG_maps hwW,
    sub_eq_zero.mp
      (hcomp_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conn h0W hev_zero hwW)⟩

private lemma kernel_add_invariant {h : ℕ → ℂ → ℂ} {c : ℕ → ℂ} {u : ℂ}
    (hc_ne : ∀ n, c n ≠ 0) (hc_tend : Tendsto c atTop (𝓝 0))
    (hu_tend : Tendsto (fun n ↦ c n / (‖c n‖ : ℂ)) atTop (𝓝 u))
    (hstep : ∀ n, ∀ w ∈ h n '' unitDisc, w + c n ∈ h n '' unitDisc)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ w₀ ∈ ⋃ m : ℕ, interior (⋂ n ≥ m, h n '' unitDisc),
      w₀ + (t : ℂ) * u ∈ ⋃ m : ℕ, interior (⋂ n ≥ m, h n '' unitDisc) := by
  intro w₀ hw₀
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hw₀
  have hU_open : IsOpen (⋃ m : ℕ, interior (⋂ n ≥ m, h n '' unitDisc)) :=
    isOpen_iUnion fun _ ↦ isOpen_interior
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open w₀ hw₀
  obtain ⟨tfin, htfin⟩ := (isCompact_closedBall w₀ (r / 2)).elim_finite_subcover
    (fun m : ℕ ↦ interior (⋂ n ≥ m, h n '' unitDisc)) (fun _ ↦ isOpen_interior)
    ((closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub)
  let m₀ : ℕ := tfin.sup id
  have hB_sub : ∀ n ≥ m₀, closedBall w₀ (r / 2) ⊆ h n '' unitDisc := fun n hn w hw ↦ by
    obtain ⟨m, hm_t, hwm⟩ := mem_iUnion₂.mp (htfin hw)
    exact mem_iInter₂.mp (interior_subset hwm) n ((Finset.le_sup (f := id) hm_t).trans hn)
  let k : ℕ → ℕ := fun n ↦ Nat.floor (t / ‖c n‖)
  have hk_mul : Tendsto (fun n ↦ (k n : ℝ) * ‖c n‖) atTop (𝓝 t) := by
    have hnorm0 : Tendsto (fun n ↦ ‖c n‖) atTop (𝓝 0) := by simpa using hc_tend.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hnorm0) tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
    · have hcn : 0 < ‖c n‖ := norm_pos_iff.mpr (hc_ne n)
      have hmul := (div_lt_iff₀ hcn).mp (Nat.lt_floor_add_one (t / ‖c n‖))
      dsimp only [k]; linarith
    · have hcn : 0 < ‖c n‖ := norm_pos_iff.mpr (hc_ne n)
      exact (le_div_iff₀ hcn).mp (Nat.floor_le (div_nonneg ht_pos.le hcn.le))
  have hk_tend : Tendsto (fun n ↦ (k n : ℂ) * c n) atTop (𝓝 ((t : ℂ) * u)) := by
    have hEq : ∀ n, (k n : ℂ) * c n = (((k n : ℝ) * ‖c n‖ : ℝ) : ℂ) * (c n / (‖c n‖ : ℂ)) :=
      fun n ↦ by
        have hcn : (‖c n‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr (hc_ne n)).ne'
        push_cast; field_simp [hcn]
    simp_rw [hEq]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hk_mul).mul hu_tend
  have hsub : Tendsto (fun n ↦ (t : ℂ) * u - (k n : ℂ) * c n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (t : ℂ) * u)).sub hk_tend
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp
    (hsub.norm.eventually (Iio_mem_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < r / 4)))
  let m₂ : ℕ := max m₀ m₁
  have hstep_nat : ∀ (n j : ℕ), ∀ w ∈ h n '' unitDisc, w + (j : ℂ) * c n ∈ h n '' unitDisc := by
    intro n j; induction j with
    | zero => intro w hw; simpa using hw
    | succ j ih =>
      intro w hw; convert hstep n _ (ih w hw) using 1; push_cast; ring
  refine mem_iUnion.mpr ⟨m₂, interior_maximal ?_ isOpen_ball
    (mem_ball_self (by positivity : 0 < r / 4))⟩
  intro ζ hζ; simp only [mem_iInter]; intro n hn
  let w : ℂ := ζ - (t : ℂ) * u
  have hw_dist : ‖w - w₀‖ < r / 4 := by
    have hζ' : ‖ζ - (w₀ + (t : ℂ) * u)‖ < r / 4 := by simpa [mem_ball, dist_eq_norm] using hζ
    convert hζ' using 2; ring
  let ω : ℂ := w + ((t : ℂ) * u - (k n : ℂ) * c n)
  have hω_mem : ω ∈ closedBall w₀ (r / 2) := by
    rw [mem_closedBall, dist_eq_norm,
      show ω - w₀ = (w - w₀) + ((t : ℂ) * u - (k n : ℂ) * c n) by simp only [ω]; ring]
    have hm1n : ‖(t : ℂ) * u - (k n : ℂ) * c n‖ < r / 4 :=
      hm₁ n ((le_max_right m₀ m₁).trans hn)
    calc ‖(w - w₀) + ((t : ℂ) * u - (k n : ℂ) * c n)‖
        ≤ ‖w - w₀‖ + ‖(t : ℂ) * u - (k n : ℂ) * c n‖ := norm_add_le _ _
      _ ≤ r / 4 + r / 4 := add_le_add hw_dist.le hm1n.le
      _ = r / 2 := by ring
  rw [show ζ = ω + (k n : ℂ) * c n by simp only [ω, w]; ring]
  exact hstep_nat n (k n) ω (hB_sub n ((le_max_left m₀ m₁).trans hn) hω_mem)

private lemma exists_nontrivial_semigroup_of_univalent_abel_dir_starlike
    {φ : UnivalentSelfMap unitDisc} {g : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hg_diff : DifferentiableOn ℂ g unitDisc) (hg_inj : Set.InjOn g unitDisc)
    (hg_φ : ∀ z ∈ unitDisc, g (φ.toComplexFun z) = g z + 1)
    (hg_star : ∀ w ∈ g '' unitDisc, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) * u ∈ g '' unitDisc) :
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
      (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ) ∧
      semigroupSelfMap hΦ zero_le_one ≠ 1 := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let gtilde : unitDisc → ℂ := fun z ↦ u⁻¹ * g z.1
  have hgt_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) gtilde :=
    mdifferentiable_unitDisc_of_differentiableOn (hg_diff.const_mul u⁻¹)
  have hgt_inj : Function.Injective gtilde := fun z₁ z₂ hEq ↦
    Subtype.ext <| hg_inj z₁.2 z₂.2 ((mul_right_inj' (inv_ne_zero hu_ne)).mp hEq)
  have hgt_star : ∀ w ∈ Set.range gtilde, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Set.range gtilde := by
    rintro _ ⟨z, rfl⟩ t ht
    obtain ⟨z', hz', hz'_eq⟩ := hg_star (g z.1) ⟨z.1, z.2, rfl⟩ t ht
    refine ⟨⟨z', hz'⟩, ?_⟩
    change u⁻¹ * g z' = u⁻¹ * g z.1 + (t : ℂ)
    rw [hz'_eq, mul_add, ← mul_assoc, mul_comm u⁻¹ (t : ℂ), mul_assoc, inv_mul_cancel₀ hu_ne,
      mul_one]
  let ginv := Function.invFunOn g unitDisc
  have hadd_u : ∀ z ∈ unitDisc, g z + u ∈ g '' unitDisc := fun z hz ↦ by
    simpa using hg_star (g z) ⟨z, hz, rfl⟩ 1 zero_le_one
  let ψ₁ : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo
    ((hg_diff.invFunOn isOpen_unitDisc hg_inj).comp (hg_diff.add (differentiableOn_const u)) hadd_u)
    (fun z hz ↦ Function.invFunOn_mem (hadd_u z hz))
    (fun z₁ hz₁ z₂ hz₂ hEq ↦ hg_inj hz₁ hz₂ <| add_right_cancel <| by
      change Function.invFunOn g unitDisc (g z₁ + u) = Function.invFunOn g unitDisc (g z₂ + u)
        at hEq
      rw [← Function.invFunOn_eq (hadd_u z₁ hz₁), ← Function.invFunOn_eq (hadd_u z₂ hz₂), hEq])
  have hgt_abel : ∀ z : unitDisc, gtilde (ψ₁ z) = gtilde z + 1 := fun z ↦ by
    change u⁻¹ * g (ginv (g z.1 + u)) = u⁻¹ * g z.1 + 1
    rw [Function.invFunOn_eq (hadd_u z.1 z.2), mul_add, inv_mul_cancel₀ hu_ne]
  obtain ⟨Φ, hΦ, hΦ_one, hΦ_eq⟩ :=
    exists_semigroup_of_univalent_abel_starlike hgt_diff hgt_inj hgt_abel hgt_star
  refine ⟨Φ, hΦ, fun t ht ↦ ?_, fun h1 ↦ ?_⟩
  · rw [mem_discCentralizer_iff_forall]; intro z
    have hg_flow : ∀ w : unitDisc, g (semigroupSelfMap hΦ ht w).1 = g w.1 + (t : ℂ) * u := by
      intro w
      have hflow : gtilde (semigroupSelfMap hΦ ht w) = gtilde w + (t : ℂ) := by
        rw [← discToComplexFun_apply gtilde (semigroupSelfMap hΦ ht w), coe_semigroupSelfMap,
          hΦ_eq t ht w]
        refine Function.invFunOn_eq ?_
        obtain ⟨a, ha⟩ := hgt_star (gtilde w) ⟨w, rfl⟩ t ht
        exact ⟨a.1, a.2, (discToComplexFun_apply gtilde a).trans ha⟩
      have h1 := congrArg (u * ·) hflow
      dsimp only [gtilde] at h1
      rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul, mul_add, ← mul_assoc,
        mul_inv_cancel₀ hu_ne, one_mul, mul_comm u (t : ℂ)] at h1
      exact h1
    apply Subtype.ext
    apply hg_inj (φ (semigroupSelfMap hΦ ht z)).2 (semigroupSelfMap hΦ ht (φ z)).2
    have hφ_g : ∀ w : unitDisc, g (φ w).1 = g w.1 + 1 := fun w ↦ by
      simpa [UnivalentMap.toComplexFun_apply_of_mem _ w.2] using hg_φ w.1 w.2
    rw [hφ_g, hg_flow, hg_flow, hφ_g]; ring
  · have h0 := hgt_abel ⟨0, zero_mem_unitDisc⟩
    rw [hΦ_one.symm.trans h1, UnivalentSelfMap.one_apply] at h0
    exact one_ne_zero (by linear_combination -h0 : (1 : ℂ) = 0)

/-- **Theorem `\label{TH_dichotomy-nonelliptic}`**: if `φ : UnivalentSelfMap unitDisc` is
non-elliptic and `1` is not isolated in `discCentralizer φ`, then `discCentralizer φ` contains a
non-trivial continuous one-parameter semigroup. -/
theorem exists_nontrivial_semigroup_of_accPt_one_discCentralizer
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsNonElliptic φ.toHolMap)
    (hacc : AccPt (1 : UnivalentSelfMap unitDisc)
      (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc)))) :
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
      (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ) ∧
      semigroupSelfMap hΦ zero_le_one ≠ 1 := by
  have : FirstCountableTopology (UnivalentSelfMap unitDisc) := by
    have := HolMap.firstCountableTopology (E := unitDisc) isOpen_unitDisc
    exact UnivalentMap.isInducing_toHolMap.firstCountableTopology
  have hcl : (1 : UnivalentSelfMap unitDisc) ∈
      closure ((discCentralizer φ : Set (UnivalentSelfMap unitDisc)) \ {1}) := by
    rw [mem_closure_iff_clusterPt, Set.sdiff_eq, Set.inter_comm, ← inf_principal]
    exact accPt_iff_clusterPt.mp hacc
  obtain ⟨ψ_seq, hψ_mem_ne, hψ_tend⟩ := mem_closure_iff_seq_limit.mp hcl
  have hex_abel : ∀ n : ℕ, ∃ (h : ℂ → ℂ) (c : ℂ),
      DifferentiableOn ℂ h unitDisc ∧ Set.InjOn h unitDisc ∧ h 0 = 0 ∧ c ≠ 0 ∧
      (∀ z ∈ unitDisc, h (φ.toComplexFun z) = h z + 1) ∧
      (∀ z ∈ unitDisc, h ((ψ_seq n).toComplexFun z) = h z + c) := fun n ↦ by
    obtain ⟨h₀, hh₀_diff, hh₀_inj, hh₀_φ, hh₀_Δ⟩ :=
      exists_simultaneous_abel_of_isNonElliptic hφ (Δ := {ψ_seq n})
        (Set.singleton_subset_iff.mpr (hψ_mem_ne n).1) (by intro a ha b hb; rw [ha, hb])
    obtain ⟨c, hc⟩ := hh₀_Δ ⟨ψ_seq n, rfl⟩
    let h : ℂ → ℂ := fun z ↦ discToComplexFun h₀ z - h₀ ⟨0, zero_mem_unitDisc⟩
    refine ⟨h, c, (differentiableOn_discToComplexFun_of_mdifferentiable hh₀_diff).sub_const _,
      fun z₁ hz₁ z₂ hz₂ hEq ↦ by
        have hsub := sub_left_inj.mp hEq
        rw [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] at hsub
        exact congrArg Subtype.val (hh₀_inj hsub),
      by simp [h, discToComplexFun_apply_of_mem _ zero_mem_unitDisc],
      fun hc0 ↦ (hψ_mem_ne n).2 <| UnivalentMap.ext fun z ↦ hh₀_inj <| by simpa [hc0] using hc z,
      fun z hz ↦ by
        simp only [h, UnivalentMap.toComplexFun_apply_of_mem _ hz,
          discToComplexFun_apply_of_mem _ (φ ⟨z, hz⟩).2, discToComplexFun_apply_of_mem _ hz,
          hh₀_φ ⟨z, hz⟩]; ring,
      fun z hz ↦ by
        simp only [h, UnivalentMap.toComplexFun_apply_of_mem _ hz,
          discToComplexFun_apply_of_mem _ (ψ_seq n ⟨z, hz⟩).2, discToComplexFun_apply_of_mem _ hz,
          hc ⟨z, hz⟩]; ring⟩
  choose h_seq c_seq hh_diff hh_inj hh0 hc_ne hh_φ hh_ψ using hex_abel
  let w₀ : ℂ := φ.toComplexFun 0
  have hw₀_mem : w₀ ∈ unitDisc := φ.mapsTo_toComplexFun zero_mem_unitDisc
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦
    (HolSelfMap.isNonElliptic_iff_forall_ne.mp hφ ⟨0, zero_mem_unitDisc⟩) <| Subtype.ext <| by
      simpa [w₀, UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc] using h0
  have hderiv_bdd : ∀ n, ‖deriv (h_seq n) 0‖ ≤ (1 + ‖w₀‖) ^ 2 / ‖w₀‖ := fun n ↦ by
    have hlow := (Complex.norm_bounds_of_isSchlicht
      (isSchlicht_div_deriv_zero (hh_diff n) (hh_inj n) (hh0 n)) hw₀_mem).1
    have hd_pos : 0 < ‖deriv (h_seq n) 0‖ := norm_pos_iff.mpr
      (TauCeti.deriv_ne_zero_of_injOn (hh_diff n) isOpen_unitDisc (hh_inj n) zero_mem_unitDisc)
    rw [show h_seq n w₀ = 1 by rw [hh_φ n 0 zero_mem_unitDisc, hh0 n, zero_add],
      norm_div, norm_one] at hlow
    rw [le_div_iff₀ (norm_pos_iff.mpr hw₀_ne)]
    linarith [(div_le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖w₀‖) ^ 2) hd_pos).mp hlow]
  have hh_loc_bdd : TauCeti.IsLocallyBoundedOn h_seq unitDisc := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK_sub hK_cpt
    by_cases hKne : K.Nonempty
    · obtain ⟨zmax, hzmaxK, hzmax⟩ := hK_cpt.exists_isMaxOn hKne continuous_norm.continuousOn
      have hr1 : ‖zmax‖ < 1 := mem_unitDisc_iff.mp (hK_sub hzmaxK)
      refine ⟨((1 + ‖w₀‖) ^ 2 / ‖w₀‖) * (‖zmax‖ / (1 - ‖zmax‖) ^ 2), fun n z hzK ↦ ?_⟩
      have hup := (Complex.norm_bounds_of_isSchlicht
        (isSchlicht_div_deriv_zero (hh_diff n) (hh_inj n) (hh0 n)) (hK_sub hzK)).2
      have hd_pos : 0 < ‖deriv (h_seq n) 0‖ := norm_pos_iff.mpr
        (TauCeti.deriv_ne_zero_of_injOn (hh_diff n) isOpen_unitDisc (hh_inj n) zero_mem_unitDisc)
      rw [norm_div, div_le_iff₀ hd_pos] at hup
      have hzr : ‖z‖ ≤ ‖zmax‖ := hzmax hzK
      have hmono : ‖z‖ / (1 - ‖z‖) ^ 2 ≤ ‖zmax‖ / (1 - ‖zmax‖) ^ 2 :=
        div_le_div₀ (norm_nonneg zmax) hzr (by nlinarith) (by nlinarith [norm_nonneg z])
      calc ‖h_seq n z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 * ‖deriv (h_seq n) 0‖ := hup
        _ ≤ ‖zmax‖ / (1 - ‖zmax‖) ^ 2 * ((1 + ‖w₀‖) ^ 2 / ‖w₀‖) :=
            mul_le_mul hmono (hderiv_bdd n) hd_pos.le (by positivity)
        _ = ((1 + ‖w₀‖) ^ 2 / ‖w₀‖) * (‖zmax‖ / (1 - ‖zmax‖) ^ 2) := mul_comm _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; exact ⟨0, fun _ z hz ↦ (hKne ▸ hz).elim⟩
  obtain ⟨σ₁, g, hσ₁_mono, hg_diff, hg_conv⟩ := TauCeti.montel isOpen_unitDisc hh_diff hh_loc_bdd
  have hg0 : g 0 = 0 := tendsto_nhds_unique (hg_conv.tendsto_at zero_mem_unitDisc) (by simp [hh0])
  have hg_φ : ∀ z ∈ unitDisc, g (φ.toComplexFun z) = g z + 1 := fun z hz ↦
    tendsto_nhds_unique (hg_conv.tendsto_at (φ.mapsTo_toComplexFun hz)) <|
      ((hg_conv.tendsto_at hz).add (tendsto_const_nhds (x := (1 : ℂ)))).congr fun n ↦
        (hh_φ (σ₁ n) z hz).symm
  have hg_inj : Set.InjOn g unitDisc :=
    (TauCeti.hurwitz_injOn isOpen_unitDisc (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun n ↦ hh_diff (σ₁ n)) hg_conv
      (Frequently.of_forall fun n ↦ hh_inj (σ₁ n))).resolve_right fun ⟨v, hv⟩ ↦ by
        have h0 := hv 0 zero_mem_unitDisc; have h1 := hv w₀ hw₀_mem
        rw [hg0] at h0; rw [hg_φ 0 zero_mem_unitDisc, hg0, zero_add] at h1
        exact one_ne_zero (h1.trans h0.symm)
  have hc_tend₁ : Tendsto (fun n ↦ c_seq (σ₁ n)) atTop (𝓝 0) := by
    have hψ0 : Tendsto (fun n ↦ (ψ_seq (σ₁ n)).toComplexFun 0) atTop (𝓝 0) := by
      have ht := (UnivalentMap.tendsto_univalentMap_iff_tendstoLocallyUniformlyOn
        isOpen_unitDisc).mp (hψ_tend.comp hσ₁_mono.tendsto_atTop)
      simpa [UnivalentMap.toComplexFun_apply_of_mem _ zero_mem_unitDisc] using
        ht.tendsto_at zero_mem_unitDisc
    have hψ0_w : Tendsto (fun n ↦ (ψ_seq (σ₁ n)).toComplexFun 0) atTop (𝓝[unitDisc] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ0
        (Eventually.of_forall fun n ↦ (ψ_seq (σ₁ n)).mapsTo_toComplexFun zero_mem_unitDisc)
    have hcomp := hg_conv.tendsto_comp (hg_diff.continuousOn 0 zero_mem_unitDisc)
      zero_mem_unitDisc hψ0_w
    rw [hg0] at hcomp
    exact hcomp.congr fun n ↦ by rw [hh_ψ (σ₁ n) 0 zero_mem_unitDisc, hh0 (σ₁ n), zero_add]
  obtain ⟨u, hu_sph, σ₂, hσ₂_mono, hu_tend⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    (fun n ↦ show c_seq (σ₁ n) / (‖c_seq (σ₁ n)‖ : ℂ) ∈ sphere (0 : ℂ) 1 by
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr (hc_ne (σ₁ n))))
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hg_conv' : TendstoLocallyUniformlyOn (fun n ↦ h_seq (σ n)) g atTop unitDisc := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hg_conv ⊢
    exact fun x hx ↦ (hg_conv x hx).comp (hσ₂_mono.tendsto_atTop.prodMap tendsto_id)
  have hc_tend' := hc_tend₁.comp hσ₂_mono.tendsto_atTop
  let U : Set ℂ := ⋃ m : ℕ, interior (⋂ n ≥ m, h_seq (σ n) '' unitDisc)
  have hΩ_sub_U : g '' unitDisc ⊆ U :=
    image_subset_kernel_of_tendstoLocallyUniformlyOn (fun n ↦ hh_diff (σ n))
      (fun n ↦ hh_inj (σ n)) (fun n ↦ hh0 (σ n)) hg_diff hg_inj hg_conv'
  have hΩ_eq_cc : g '' unitDisc = connectedComponentIn U 0 :=
    Set.Subset.antisymm
      (((convex_ball (0 : ℂ) 1).isPreconnected.image g
          hg_diff.continuousOn).subset_connectedComponentIn
        ⟨0, zero_mem_unitDisc, hg0⟩ hΩ_sub_U)
      (connectedComponentIn_kernel_subset_image (fun n ↦ hh_diff (σ n))
        (fun n ↦ hh_inj (σ n)) (fun n ↦ hh0 (σ n)) hg_diff hg_inj hg0 hg_conv')
  have hU_inv : ∀ w₀ ∈ U, ∀ t : ℝ, 0 ≤ t → w₀ + (t : ℂ) * u ∈ U := fun w₀ hw₀ t ht ↦
    kernel_add_invariant (h := fun n ↦ h_seq (σ n)) (fun n ↦ hc_ne (σ n)) hc_tend' hu_tend
      (fun n _ ⟨z, hz, hw⟩ ↦
        ⟨(ψ_seq (σ n)).toComplexFun z, (ψ_seq (σ n)).mapsTo_toComplexFun hz,
          by rw [hh_ψ (σ n) z hz, hw]⟩)
      ht w₀ hw₀
  have hg_star : ∀ w ∈ g '' unitDisc, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) * u ∈ g '' unitDisc := by
    intro w hw t ht; rw [hΩ_eq_cc] at hw ⊢
    let ray : Set ℂ := (fun s : ℝ ↦ w + (s : ℂ) * u) '' Ici (0 : ℝ)
    have hray_conn : IsPreconnected ray := isPreconnected_Ici.image _
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hray_sub : ray ⊆ U := by
      rintro _ ⟨s, hs, rfl⟩; exact hU_inv w (connectedComponentIn_subset U 0 hw) s hs
    rw [connectedComponentIn_eq hw]
    exact hray_conn.subset_connectedComponentIn ⟨0, le_rfl, by simp⟩ hray_sub ⟨t, ht, rfl⟩
  exact exists_nontrivial_semigroup_of_univalent_abel_dir_starlike
    (mem_sphere_zero_iff_norm.mp hu_sph) hg_diff hg_inj hg_φ hg_star

/-! ### Section 5: Main Theorem of Section 1 (`main.tex:295-323`) -/

/-- **Main Theorem (Section 1)**: combined centralizer and embeddability dichotomies for any
non-elliptic univalent self-map `φ : UnivalentSelfMap unitDisc`, gathering
Theorem `\label{TH_dichotomy-nonelliptic}`, Proposition `\label{Pro:hyp-dichotomy}` (2),
Theorem `\label{PR_emb-dichotomy-P0HS}`, and Theorem `\label{TH_emb-dichotomy-P-PHS}`. -/
theorem main_nonelliptic_centralizer_dichotomies {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    (AccPt (1 : UnivalentSelfMap unitDisc)
        (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc))) →
      ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
        (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ) ∧
        semigroupSelfMap hΦ zero_le_one ≠ 1) ∧
    (HolSelfMap.IsHyperbolic φ.toHolMap → ¬ φ.IsAutomorphism →
      Xor
        (¬ AccPt (1 : UnivalentSelfMap unitDisc)
            (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc))) ∧ ¬ IsEmbeddable φ)
        (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
          semigroupSelfMap hΦ zero_le_one = φ ∧
          (∀ (Φ' : ℝ → ℂ → ℂ) (hΦ' : Complex.IsHolomorphicSemigroup Φ'),
            semigroupSelfMap hΦ' zero_le_one = φ →
            ∀ {t : ℝ} (ht : 0 ≤ t), semigroupSelfMap hΦ' ht = semigroupSelfMap hΦ ht) ∧
          (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) =
            {ψ | ∃ (t : ℝ) (ht : 0 ≤ t), ψ = semigroupSelfMap hΦ ht})) ∧
    (HolSelfMap.IsParabolic φ.toHolMap → HolSelfMap.IsZeroHyperbolicStep φ.toHolMap →
      Xor
        (∃ ρ > 0, ∃ δ > 0,
          Disjoint (koenigsShiftSemigroup φ)
            {c : ℂ | 0 < ‖c‖ ∧ ‖c‖ < ρ ∧ |Complex.arg c| < δ})
        (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
          semigroupSelfMap hΦ zero_le_one = φ ∧
          (∀ (Φ' : ℝ → ℂ → ℂ) (hΦ' : Complex.IsHolomorphicSemigroup Φ'),
            semigroupSelfMap hΦ' zero_le_one = φ →
            ∀ {t : ℝ} (ht : 0 ≤ t), semigroupSelfMap hΦ' ht = semigroupSelfMap hΦ ht))) ∧
    (HolSelfMap.IsParabolic φ.toHolMap → HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap →
      Xor
        (∃ ρ > 0, ∃ δ > 0,
          Disjoint (Set.range (sMapParabolicPosStep φ))
            {c : ℂ | 0 < ‖c‖ ∧ ‖c‖ < ρ ∧ |Complex.arg c| < δ})
        (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
          semigroupSelfMap hΦ zero_le_one = φ ∧
          (∀ (Φ' : ℝ → ℂ → ℂ) (hΦ' : Complex.IsHolomorphicSemigroup Φ'),
            semigroupSelfMap hΦ' zero_le_one = φ →
            ∀ {t : ℝ} (ht : 0 ≤ t), semigroupSelfMap hΦ' ht = semigroupSelfMap hΦ ht))) :=
  ⟨fun hacc ↦ exists_nontrivial_semigroup_of_accPt_one_discCentralizer hφ hacc,
   fun hhyp hnot ↦ hyperbolic_not_isAutomorphism_dichotomy hhyp hnot,
   fun hpar _ ↦ parabolic_zeroStep_dichotomy hpar,
   fun hpar hphs ↦ parabolic_posStep_dichotomy hpar fun h0 ↦
     hφ.positiveHyperbolicStep_or_zeroHyperbolicStep.2 ⟨hphs, h0⟩⟩

end

end Papers.arxiv_2311_04134
