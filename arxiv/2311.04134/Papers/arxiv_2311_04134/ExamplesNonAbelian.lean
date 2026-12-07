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

public import Papers.arxiv_2311_04134.ExamplesLift
public import Papers.arxiv_2311_04134.ParabolicPositiveStepSMap

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Non-Abelian Centralizers and Strict `S`-Map Inclusion (`arXiv:2311.04134`, §8)

Formalization of Section 8 (`main.tex`, `arXiv:2311.04134v3`,
lines 1663–1710): Examples `\label{EX_Z-non-abelian}`, and
`\label{EX_A-neq-Astar}`, plus Remarks `\label{RM_examples-not-iso}` and
`\label{RM_PHS-commute-with-PHS}`. All proofs use standard Lean axioms only.

## Formalization Notes

In `main.tex` (`arXiv:2311.04134v3`, line 1695), the tangent
identity for `h_*(w) = 2 log(cos(π w))` is written as `tan(Im h_*(a + i t)) = -tan(π a) tanh(π t)`,
omitting the factor `1 / 2` inside the tangent. We prove a counterexample
(`ex_A_neq_Astar_q_formula_counterexample`) and the sharp repaired identities
`tan_half_im_uhpStarKoenigs` and `tan_im_uhpStarKoenigs`; the geometric conclusion for Example
`\label{EX_A-neq-Astar}` follows unchanged via `tan_half_im_uhpStarKoenigs`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped Papers.arxiv_2311_04134 ContDiff Manifold

/-! ### Shared UHP–Koenigs and `uhpStarSemigroup` Helpers -/

section SharedHelpers

private lemma koenigsDom_subset_uhp {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) : koenigsDom φ ⊆ upperHalfPlaneSet := by
  have hphs := hφ.1.positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right hpos
  have hI := canonicalModelInterval_eq_Ioi_of_upper hφ hphs
    ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign)
  rintro _ ⟨z, rfl⟩
  simpa [hI, mem_upperHalfPlaneSet_iff] using
    koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z

private lemma tendsto_uhpSemigroupGenerator_uhpStar :
    Tendsto (uhpSemigroupGenerator uhpStarSemigroup) (comap Complex.im atTop)
      (𝓝 (I / (2 * Real.pi))) :=
  tendsto_uhpStarGenerator_im_atTop.congr' <| eventually_comap.mpr <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hy w hwy ↦
      (uhpSemigroupGenerator_uhpStarSemigroup_eq (show 0 < w.im from hwy ▸ hy)).symm

private lemma cos_pi_mul_eq (w : ℂ) :
    Complex.cos (Real.pi * w) =
      ↑(Real.cos (Real.pi * w.re) * Real.cosh (Real.pi * w.im)) -
        ↑(Real.sin (Real.pi * w.re) * Real.sinh (Real.pi * w.im)) * I := by
  rw [show Real.pi * w = ↑(Real.pi * w.re) + ↑(Real.pi * w.im) * I from
      Complex.ext (by simp) (by simp),
    Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cosh, ← ofReal_sinh,
    ← ofReal_cos, ← ofReal_sin]; push_cast; ring

private lemma isStarlikeAtInfty_of_open_add_rhp {V : Set ℂ} (hV_open : IsOpen V) (C : ℝ)
    (hRHP : {ζ : ℂ | C < ζ.re} ⊆ V) (hadd : ∀ ζ ∈ V, ∀ t : ℝ, 0 ≤ t → ζ + (t : ℂ) ∈ V) :
    IsStarlikeAtInfty V := by
  have hconv : Convex ℝ {ζ : ℂ | C < ζ.re} :=
    convex_halfSpace_gt (f := Complex.re) ⟨fun _ _ ↦ add_re _ _, fun _ _ ↦ by simp⟩ C
  refine isStarlikeAtInfty_iff.mpr ⟨hV_open, ⟨C + 1, hRHP (by change C < _; simp)⟩,
    isPreconnected_of_forall_pair fun x hx y hy ↦ ?_, hadd⟩
  let tx : ℝ := max (C + 1 - x.re) 0; let ty : ℝ := max (C + 1 - y.re) 0
  let Sx : Set ℂ := (fun s : ℝ ↦ x + (s : ℂ)) '' Icc 0 tx
  let Sy : Set ℂ := (fun s : ℝ ↦ y + (s : ℂ)) '' Icc 0 ty
  have hSx : Sx ⊆ V := by rintro _ ⟨s, hs, rfl⟩; exact hadd x hx s hs.1
  have hSy : Sy ⊆ V := by rintro _ ⟨s, hs, rfl⟩; exact hadd y hy s hs.1
  have hSx_pc : IsPreconnected Sx := isPreconnected_Icc.image _ (by fun_prop)
  have hSy_pc : IsPreconnected Sy := isPreconnected_Icc.image _ (by fun_prop)
  have hx_mem : x + (tx : ℂ) ∈ Sx := ⟨tx, ⟨le_max_right _ _, le_rfl⟩, rfl⟩
  have hy_mem : y + (ty : ℂ) ∈ Sy := ⟨ty, ⟨le_max_right _ _, le_rfl⟩, rfl⟩
  refine ⟨Sx ∪ {ζ : ℂ | C < ζ.re} ∪ Sy, union_subset (union_subset hSx hRHP) hSy,
    Or.inl (Or.inl ⟨0, ⟨le_rfl, le_max_right _ _⟩, by simp⟩),
    Or.inr ⟨0, ⟨le_rfl, le_max_right _ _⟩, by simp⟩,
    (hSx_pc.union (x + (tx : ℂ)) hx_mem
      (show C < (x + (tx : ℂ)).re by
        simp only [add_re, ofReal_re, tx]; linarith [le_max_left (C + 1 - x.re) 0])
      hconv.isPreconnected).union (y + (ty : ℂ))
      (Or.inr (show C < (y + (ty : ℂ)).re by
        simp only [add_re, ofReal_re, ty]; linarith [le_max_left (C + 1 - y.re) 0]))
      hy_mem hSy_pc⟩

private lemma exists_uhp_parabolic_posStep_model {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sc : IsSimplyConnected Ω) (hΩ_sub : Ω ⊆ upperHalfPlaneSet) (h2I : (2 : ℂ) * I ∈ Ω)
    (hΩ_shift : ∀ w ∈ Ω, w + 1 ∈ Ω)
    (hΩ_abs : ∀ w ∈ upperHalfPlaneSet, ∃ n : ℕ, w + (n : ℂ) ∈ Ω) :
    ∃ φ : UnivalentSelfMap unitDisc,
      HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap ∧
      canonicalHalfPlaneSign φ = true ∧ HolSelfMap.denjoyWolffPoint φ.toHolMap = 1 ∧
      koenigsDom φ = Ω := by
  obtain ⟨f, hf_bij, hf_diff, hg_diff, hf_left, hf_right⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩ_open hΩ_sc fun h ↦ by
      have := hΩ_sub (h ▸ mem_univ (0 : ℂ)); simp [mem_upperHalfPlaneSet_iff] at this
  let g := Function.invFunOn f Ω
  have hg_maps : MapsTo g unitDisc Ω := fun _ hz ↦ invFunOn_mem (hf_bij.surjOn hz)
  have hg_inj : InjOn g unitDisc := fun _ hz₁ _ hz₂ heq ↦
    (hf_right hz₁).symm.trans ((congrArg f heq).trans (hf_right hz₂))
  let φ₀ : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo
    (hf_diff.comp (hg_diff.add_const 1) fun _ hz ↦ hΩ_shift _ (hg_maps hz))
    (fun _ hz ↦ hf_bij.mapsTo (hΩ_shift _ (hg_maps hz))) fun _ hz₁ _ hz₂ heq ↦ hg_inj hz₁ hz₂
      (add_right_cancel <| hf_bij.injOn (hΩ_shift _ (hg_maps hz₁)) (hΩ_shift _ (hg_maps hz₂)) heq)
  have ha_mem : f (2 * I) ∈ unitDisc := hf_bij.mapsTo h2I
  let e := unitDiscMoebiusBiholomorph (mem_unitDisc_iff.mp ha_mem)
  let m := UnivalentSelfMap.ofBiholomorph_unitDisc e.symm
  let m_inv := UnivalentSelfMap.ofBiholomorph_unitDisc e
  have hm z : m z = e.symm z := UnivalentSelfMap.ofMDifferentiable_unitDisc_apply _ _ z
  have hmi z : m_inv z = e z := UnivalentSelfMap.ofMDifferentiable_unitDisc_apply _ _ z
  let φ₁ : UnivalentSelfMap unitDisc := m_inv * φ₀ * m
  let h₁ : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi :=
    fun z ↦ ⟨g (m z : ℂ), hΩ_sub (hg_maps (m z).2)⟩
  have hh₁_range : Set.range (fun z : unitDisc ↦ (h₁ z : ℂ)) = Ω := Set.ext fun w ↦
    ⟨fun ⟨z, hz⟩ ↦ hz ▸ hg_maps (m z).2, fun hw ↦ ⟨e ⟨f w, hf_bij.mapsTo hw⟩, by
      dsimp only [h₁]; rw [hm, e.symm_apply_apply]; exact hf_left hw⟩⟩
  have hM₁ : IsHolomorphicModel φ₁ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h₁
      (horizStripShift (Ioi 0) isOpen_Ioi 1) := by
    have hmd_val : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDisc ↦ (h₁ z : ℂ)) :=
      (mdifferentiable_unitDisc_of_differentiableOn hg_diff).comp m.mdifferentiable_unitDisc
    refine ⟨fun z ↦ ((contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp hmd_val.contMDiff z
        ).mdifferentiableAt (by simp),
      fun _ _ heq ↦ e.symm.injective (Subtype.ext <| by
        have h1 := hg_inj (m _).2 (m _).2 (congrArg Subtype.val heq); rwa [hm, hm] at h1),
      fun z ↦ Subtype.ext <| by
        change g (m (φ₁ z) : ℂ) = g (m z : ℂ) + 1
        dsimp only [φ₁]; rw [UnivalentSelfMap.mul_apply, UnivalentSelfMap.mul_apply, hm, hmi,
          e.symm_apply_apply]; exact hf_left (hΩ_shift _ (hg_maps (m z).2)),
      eq_univ_of_forall fun w ↦ ?_⟩
    obtain ⟨n, hn⟩ := hΩ_abs w.1 w.2; obtain ⟨z, hz⟩ := hh₁_range ▸ hn
    have hz' : (h₁ z : ℂ) = w.1 + (n : ℂ) := hz
    refine mem_iUnion.mpr ⟨n, h₁ z, ⟨z, rfl⟩, Subtype.ext ?_⟩
    have hiter : ∀ k : ℕ, ∀ x : horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi,
        (((horizStripShift (Ioi 0) isOpen_Ioi 1).symm)^[k] x : ℂ) = (x : ℂ) - (k : ℂ) := fun k ↦
      Nat.rec (fun _ ↦ by simp) (fun _ ih x ↦ by
        rw [Function.iterate_succ_apply', horizStripShift_symm_apply, ih x]; push_cast; ring) k
    rw [hiter n (h₁ z), hz']; ring
  obtain ⟨hpar₁, _⟩ := isParabolic_posStep_of_model_ioi hM₁
  set τ : ℂ := HolSelfMap.denjoyWolffPoint φ₁.toHolMap
  have hτ_norm : ‖τ‖ = 1 := hpar₁.1.norm_denjoyWolffPoint
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ_norm
  let r : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo (g := fun z ↦ τ⁻¹ * z)
    (differentiableOn_const _ |>.mul differentiableOn_id)
    (fun z hz ↦ by rw [mem_unitDisc_iff, norm_mul, norm_inv, hτ_norm, inv_one, one_mul]
                   exact mem_unitDisc_iff.mp hz)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hτ_ne) h)
  let r_inv : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo (g := fun z ↦ τ * z)
    (differentiableOn_const _ |>.mul differentiableOn_id)
    (fun z hz ↦ by rw [mem_unitDisc_iff, norm_mul, hτ_norm, one_mul]; exact mem_unitDisc_iff.mp hz)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hτ_ne h)
  have hrr (z : unitDisc) : r_inv (r z) = z := Subtype.ext <| by
    change τ * (τ⁻¹ * z.1) = z.1; rw [← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul]
  let φ : UnivalentSelfMap unitDisc := r * φ₁ * r_inv
  let h : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi := fun z ↦ h₁ (r_inv z)
  have hM : IsHolomorphicModel φ (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) h
      (horizStripShift (Ioi 0) isOpen_Ioi 1) :=
    ⟨hM₁.mdifferentiable_h.comp r_inv.mdifferentiable_unitDisc,
      hM₁.injective_h.comp r_inv.injective, fun z ↦ by
        dsimp only [h, φ]; rw [UnivalentSelfMap.mul_apply, UnivalentSelfMap.mul_apply, hrr]
        exact hM₁.intertwine (r_inv z), by
        rw [show Set.range h = Set.range h₁ from Set.ext fun x ↦
          ⟨fun ⟨z, hz⟩ ↦ ⟨r_inv z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨r z, by simp [h, hrr, hz]⟩⟩]
        exact hM₁.absorb⟩
  obtain ⟨hpar, hphs⟩ := isParabolic_posStep_of_model_ioi hM
  have hh0_val : (h ⟨0, zero_mem_unitDisc⟩ : ℂ) = 2 * I := by
    have hr0 : r_inv ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩ := Subtype.ext (mul_zero τ)
    have he0 : e ⟨f (2 * I), ha_mem⟩ = ⟨0, zero_mem_unitDisc⟩ := Subtype.ext <| by
      rw [unitDiscMoebiusBiholomorph_apply, sub_self, zero_div]
    change (h₁ (r_inv ⟨0, zero_mem_unitDisc⟩) : ℂ) = 2 * I
    rw [hr0]; dsimp only [h₁]; rw [hm, ← he0, e.symm_apply_apply]; exact hf_left h2I
  obtain ⟨hsign, hkeq⟩ :=
    koenigsFun_eq_of_normalized_model_upperHalfPlane hM (by rw [hh0_val]; simp)
  have hdom : koenigsDom φ = Ω := by
    rw [koenigsDom_def, ← hh₁_range]; ext w; exact ⟨fun ⟨z, hz⟩ ↦ ⟨r_inv z, hz ▸ (hkeq z).symm⟩,
      fun ⟨z, hz⟩ ↦ ⟨r z, (hkeq (r z)).trans (by dsimp only [h]; rw [hrr]; exact hz)⟩⟩
  have hdw : HolSelfMap.denjoyWolffPoint φ.toHolMap = 1 := by
    have hiter (n : ℕ) : (φ.toHolMap^[n] ⟨0, zero_mem_unitDisc⟩ : ℂ) =
        τ⁻¹ * (φ₁.toHolMap^[n] ⟨0, zero_mem_unitDisc⟩ : ℂ) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hk : φ.toHolMap^[k] ⟨0, zero_mem_unitDisc⟩ =
            r (φ₁.toHolMap^[k] ⟨0, zero_mem_unitDisc⟩) := Subtype.ext ih
        have hstep : φ.toHolMap (φ.toHolMap^[k] ⟨0, zero_mem_unitDisc⟩) =
            r (φ₁.toHolMap (φ₁.toHolMap^[k] ⟨0, zero_mem_unitDisc⟩)) := by
          rw [hk]; change r (φ₁ (r_inv (r (φ₁.toHolMap^[k] ⟨0, zero_mem_unitDisc⟩)))) = _
          rw [hrr]; rfl
        rw [hstep]; rfl
    refine HolSelfMap.denjoyWolffPoint_eq_of_tendsto_iterate hpar.1.not_isEllipticAut
      (z := ⟨0, zero_mem_unitDisc⟩) ?_
    have hlim := ((continuous_const_mul τ⁻¹).tendsto τ).comp
      (hpar₁.1.tendsto_iterate ⟨0, zero_mem_unitDisc⟩)
    rw [inv_mul_cancel₀ hτ_ne] at hlim
    exact hlim.congr fun n ↦ by rw [HolSelfMap.iterate_toComplexFun_eq, hiter n]; rfl
  exact ⟨φ, hpar, hphs, hsign, hdw, hdom⟩

private lemma not_isAutomorphism_of_koenigsDom_ne_uhp {φ : UnivalentSelfMap unitDisc}
    (hpar : HolSelfMap.IsParabolic φ.toHolMap)
    (hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) (hne : koenigsDom φ ≠ upperHalfPlaneSet) :
    ¬ φ.IsAutomorphism := fun haut ↦ hne <| by
  rw [koenigsDom_eq_horizStrip_of_isAutomorphism hpar.1 haut,
    canonicalModelInterval_eq_Ioi_of_upper hpar hphs
      ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign)]
  ext w; simp [mem_horizStrip_iff, mem_upperHalfPlaneSet_iff]

/-- Imaginary-part monotonicity of `uhpStarSemigroup`: `w.im ≤ (uhpStarSemigroup t w).im`
for all `t ≥ 0` and `w ∈ upperHalfPlaneSet`. -/
theorem uhpStarSemigroup_im_ge {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    w.im ≤ (uhpStarSemigroup t w).im := by
  have hschwarz : Complex.IsSchwarzMap (koebeLiftDiscSemigroup t) :=
    Complex.isSchwarzMap_iff.mpr ⟨isHolomorphicSemigroup_koebeLiftDiscSemigroup.differentiableOn ht,
      isHolomorphicSemigroup_koebeLiftDiscSemigroup.mapsTo ht, koebeLiftDiscSemigroup_zero t⟩
  have hnorm := hschwarz.norm_le_norm (expTwoPiI_mem_unitDisc_iff.mpr hw)
  rw [← expTwoPiI_uhpStarSemigroup ht hw, norm_expTwoPiI, norm_expTwoPiI, Real.exp_le_exp] at hnorm
  nlinarith [Real.pi_pos]

private lemma koebeLiftDiscSemigroup_conj {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ unitDisc) :
    koebeLiftDiscSemigroup t (starRingEnd ℂ z) = starRingEnd ℂ (koebeLiftDiscSemigroup t z) := by
  set s : ℂ := (1 - z) / (1 + z)
  have hre : 0 < s.re := by
    have h1 : (1 : ℂ) + z ≠ 0 := fun h ↦ by
      simpa [eq_neg_of_add_eq_zero_right h] using mem_unitDisc_iff.mp hz
    have hn : Complex.normSq z < 1 :=
      Complex.normSq_eq_norm_sq z ▸ by nlinarith [mem_unitDisc_iff.mp hz, norm_nonneg z]
    rw [show s = (1 - z) / (1 + z) from rfl, Complex.div_re, ← add_div, Complex.normSq_apply] at *
    exact div_pos (by simp; nlinarith) (Complex.normSq_pos.mpr h1)
  set u : ℂ := 1 - (Real.exp (-t) : ℂ) + (Real.exp (-t) : ℂ) * s ^ 2
  have hu_slit : u ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (or_iff_not_imp_right.mpr fun him ↦ ?_)
    simp only [not_not, u, add_im, sub_im, one_im, ofReal_im, sub_self, mul_im, zero_mul, add_zero,
      zero_add, ofReal_re, sq] at him
    have hsim : s.im = 0 := (mul_eq_zero.mp (show s.re * s.im = 0 by
      linarith [(mul_eq_zero.mp him).resolve_left (Real.exp_ne_zero _)])).resolve_left hre.ne'
    simp only [u, add_re, sub_re, one_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, sq,
      hsim]
    nlinarith [sq_pos_of_pos hre, Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
  have hlog : Complex.log (starRingEnd ℂ u) = starRingEnd ℂ (Complex.log u) :=
    Complex.log_conj u fun h ↦
      (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hu_slit).imp le_of_lt id)).ne h
  have hu_conj : 1 - (Real.exp (-t) : ℂ) +
      (Real.exp (-t) : ℂ) * ((1 - starRingEnd ℂ z) / (1 + starRingEnd ℂ z)) ^ 2 =
      starRingEnd ℂ u := by
    simp only [u, s, map_add, map_sub, map_one, map_mul, map_div₀, map_pow, conj_ofReal]
  rw [koebeLiftDiscSemigroup_apply, koebeLiftDiscSemigroup_apply]; dsimp only
  rw [hu_conj, hlog]
  simp only [u, s, map_div₀, map_sub, map_add, map_one, ← Complex.exp_conj, map_mul, map_ofNat]

/-- Reflection symmetry of `uhpStarSemigroup` across the imaginary axis. -/
theorem uhpStarSemigroup_neg_conj {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpStarSemigroup t (-starRingEnd ℂ w) = -starRingEnd ℂ (uhpStarSemigroup t w) := by
  let σ : ℂ → ℂ := fun u ↦ -starRingEnd ℂ u
  have hσ_uhp {u : ℂ} (hu : u ∈ upperHalfPlaneSet) : σ u ∈ upperHalfPlaneSet := by
    simpa [σ, mem_upperHalfPlaneSet_iff] using hu
  have hσ_invol (u : ℂ) : σ (σ u) = u := by simp [σ]
  have hσ_exp (u : ℂ) : expTwoPiI (σ u) = starRingEnd ℂ (expTwoPiI u) := by
    rw [expTwoPiI_apply, expTwoPiI_apply, ← Complex.exp_conj]; congr 1
    simp only [σ, map_mul, map_ofNat, conj_ofReal, conj_I]; ring
  let Ψ' : ℝ → ℂ → ℂ := fun s u ↦ σ (uhpStarSemigroup s (σ u))
  have hΨ'_semi : IsHolomorphicSemigroupUHP Ψ' := by
    have hΨ := isHolomorphicSemigroupUHP_uhpStarSemigroup
    refine isHolomorphicSemigroupUHP_iff.mpr ⟨fun s hs ↦ ⟨?_, fun _ hu ↦ hσ_uhp
      (hΨ.mapsTo hs (hσ_uhp hu))⟩, fun _ hu ↦ by dsimp only [Ψ', id]; rw [hΨ.zero_apply (hσ_uhp hu),
      hσ_invol], fun s₁ hs₁ s₂ hs₂ _ hu ↦ by dsimp only [Ψ', Function.comp_apply]; rw [hσ_invol,
      hΨ.add_apply hs₁ hs₂ (hσ_uhp hu)], ?_⟩
    · have hpre : starRingEnd ℂ ⁻¹' (Neg.neg ⁻¹' upperHalfPlaneSet) = upperHalfPlaneSet := by
        ext u; simp [mem_upperHalfPlaneSet_iff]
      have hd := (differentiableOn_conj_comp_conj <| (hΨ.differentiableOn hs).comp
        (differentiableOn_neg (Neg.neg ⁻¹' upperHalfPlaneSet)) fun _ hu ↦ hu).neg
      rw [hpre] at hd; exact hd.congr fun u _ ↦ by simp [Ψ', σ]
    · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet]
      intro K hKU hKc
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_upperHalfPlaneSet).mp
        hΨ.tendstoLocallyUniformlyOn (σ '' K) (by rintro _ ⟨u, hu, rfl⟩; exact hσ_uhp (hKU hu))
        (hKc.image continuous_conj.neg)
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro ε hε
      filter_upwards [hunif ε hε] with s hs u huK
      have h1 := hs (σ u) ⟨u, huK, rfl⟩
      rw [dist_eq_norm] at h1 ⊢
      have hdist : ‖id u - Ψ' s u‖ = ‖id (σ u) - uhpStarSemigroup s (σ u)‖ := by
        dsimp only [Ψ', id, σ]
        rw [show u - -starRingEnd ℂ (uhpStarSemigroup s (-starRingEnd ℂ u)) =
            -starRingEnd ℂ (-starRingEnd ℂ u - uhpStarSemigroup s (-starRingEnd ℂ u)) by
              simp only [map_sub, map_neg, conj_conj]; ring,
          norm_neg, Complex.norm_conj]
      exact hdist.symm ▸ h1
  have hlift' : ∀ s ≥ 0, ∀ u ∈ upperHalfPlaneSet,
      expTwoPiI (Ψ' s u) = koebeLiftDiscSemigroup s (expTwoPiI u) := fun s hs u hu ↦ by
    dsimp only [Ψ']
    rw [hσ_exp, expTwoPiI_uhpStarSemigroup hs (hσ_uhp hu), hσ_exp,
      koebeLiftDiscSemigroup_conj hs (expTwoPiI_mem_unitDisc_iff.mpr hu), conj_conj]
  exact (eqOn_uhpStarSemigroup_of_lift hΨ'_semi hlift' ht (hσ_uhp hw)).symm.trans <| by
    dsimp only [Ψ']; rw [hσ_invol]

/-- `uhpStarSemigroup t` preserves the open first quadrant `{w ∈ ℍ | 0 < w.re}`. -/
theorem uhpStarSemigroup_re_pos {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet)
    (hre : 0 < w.re) : 0 < (uhpStarSemigroup t w).re := by
  by_contra hle; push Not at hle
  have hΨ := isHolomorphicSemigroupUHP_uhpStarSemigroup
  have hcont : ContinuousOn (fun s : ℝ ↦ (uhpStarSemigroup s w).re) (Icc 0 t) :=
    Complex.continuous_re.comp_continuousOn fun s hs ↦
      (hΨ.isInfinitesimalGeneratorUHPOf.2.2.2 w hw s hs.1).continuousWithinAt.mono
        Icc_subset_Ici_self
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcont
    ⟨hle, by rw [hΨ.zero_apply hw]; exact hre.le⟩
  have heq : -starRingEnd ℂ w = w := hΨ.injOn hs.1 (by simpa [mem_upperHalfPlaneSet_iff] using hw)
    hw ((uhpStarSemigroup_neg_conj hs.1 hw).trans (Complex.ext (by simp [hs0]) (by simp)))
  have := congrArg Complex.re heq; simp at this; linarith

/-- Explicit evaluation `uhpStarKoenigs (i y) = 2 log(cosh(π y))` on the positive imaginary axis. -/
theorem uhpStarKoenigs_I_mul {y : ℝ} (hy : 0 < y) :
    uhpStarKoenigs ((y : ℂ) * I) = (2 * Real.log (Real.cosh (Real.pi * y)) : ℂ) := by
  let F : ℝ → ℂ := fun u ↦
    uhpStarKoenigs ((u : ℂ) * I) - ((2 * Real.log (Real.cosh (Real.pi * u)) : ℝ) : ℂ)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F 0 u := fun u (hu : 0 < u) ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) I u := by
      simpa using (hasDerivAt_id' u).ofReal_comp.mul_const I
    have h2 := (hasDerivAt_uhpStarKoenigs (w := (u : ℂ) * I)
      (by simpa [mem_upperHalfPlaneSet_iff] using hu)).comp u h1
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * Real.log (Real.cosh (Real.pi * s)))
        (2 * (Real.pi * Real.sinh (Real.pi * u) / Real.cosh (Real.pi * u))) u :=
      ((((hasDerivAt_id' u).const_mul Real.pi).cosh.log (Real.cosh_pos _).ne').const_mul 2
        ).congr_deriv (by ring)
    refine (h2.sub h3.ofReal_comp).congr_deriv ?_
    have hsin : Complex.sin (Real.pi * ((u : ℂ) * I)) = (Real.sinh (Real.pi * u) : ℂ) * I := by
      rw [show (Real.pi : ℂ) * ((u : ℂ) * I) = ((Real.pi * u : ℝ) : ℂ) * I by push_cast; ring,
        Complex.sin_mul_I, ← ofReal_sinh]
    have hcos : Complex.cos (Real.pi * ((u : ℂ) * I)) = (Real.cosh (Real.pi * u) : ℂ) := by
      rw [show (Real.pi : ℂ) * ((u : ℂ) * I) = ((Real.pi * u : ℝ) : ℂ) * I by push_cast; ring,
        Complex.cos_mul_I, ← ofReal_cosh]
    have hcp : (Real.cosh (Real.pi * u) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    rw [hsin, hcos]; push_cast; field_simp [hcp]; rw [I_sq]; ring
  have hconst := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by rw [((hderiv u hu).hasFDerivAt.hasFDerivWithinAt).fderivWithin
      (isOpen_Ioi.uniqueDiffWithinAt hu)]; simp) hy zero_lt_one
  have hF1 : F 1 = 0 := by simp [F, uhpStarKoenigs_I]
  simpa [F] using sub_eq_zero.mp (hconst.trans hF1)

private lemma uhpStarKoenigs_add_nat (n : ℕ) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpStarKoenigs (w + (n : ℂ)) = uhpStarKoenigs w - 2 * Real.pi * (n : ℂ) * I := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast; rw [← add_assoc,
      uhpStarKoenigs_add_one (by simpa [mem_upperHalfPlaneSet_iff] using hw),
      ih]; ring

private lemma uhpStarKoenigs_sub_nat (k : ℕ) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpStarKoenigs (w - (k : ℂ)) = uhpStarKoenigs w + 2 * Real.pi * (k : ℂ) * I := by
  have h := uhpStarKoenigs_add_nat k (w := w - (k : ℂ))
    (by simpa [mem_upperHalfPlaneSet_iff] using hw)
  rw [sub_add_cancel] at h; linear_combination -h

private lemma isSimplyConnected_and_mapsTo_of_starlike_uhpStarKoenigs {Ω : Set ℂ}
    (hΩ_sub : Ω ⊆ upperHalfPlaneSet) (hstar : IsStarlikeAtInfty (uhpStarKoenigs '' Ω)) :
    IsSimplyConnected Ω ∧ ∀ t ≥ 0, MapsTo (uhpStarSemigroup t) Ω Ω := by
  let invH := Function.invFunOn uhpStarKoenigs upperHalfPlaneSet
  have hinv_diff : DifferentiableOn ℂ invH (uhpStarKoenigs '' upperHalfPlaneSet) :=
    DifferentiableOn.invFunOn uhpStarKoenigs_differentiableOn isOpen_upperHalfPlaneSet
      uhpStarKoenigs_injOn
  have hinv_inj : InjOn invH (uhpStarKoenigs '' upperHalfPlaneSet) := fun _ h₁ _ h₂ hEq ↦
    (Function.invFunOn_eq h₁).symm.trans ((congrArg uhpStarKoenigs hEq).trans
      (Function.invFunOn_eq h₂))
  have himg_eq : invH '' (uhpStarKoenigs '' Ω) = Ω := Set.ext fun w ↦
    ⟨fun ⟨_, ⟨u, hu, h1⟩, h2⟩ ↦ by
      rw [← h2, ← h1]; dsimp only [invH]
      rw [uhpStarKoenigs_injOn.leftInvOn_invFunOn (hΩ_sub hu)]; exact hu,
     fun hw ↦ ⟨uhpStarKoenigs w, ⟨w, hw, rfl⟩,
      uhpStarKoenigs_injOn.leftInvOn_invFunOn (hΩ_sub hw)⟩⟩
  refine ⟨himg_eq ▸ TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hstar.isOpen
      hstar.isSimplyConnected (hinv_diff.mono (image_mono hΩ_sub))
      (hinv_inj.mono (image_mono hΩ_sub)), fun t ht w hw ↦ ?_⟩
  obtain ⟨w', hw', hEq⟩ := hstar.add_real_mem ⟨w, hw, rfl⟩ ht
  exact (uhpStarKoenigs_injOn (isHolomorphicSemigroupUHP_uhpStarSemigroup.mapsTo ht (hΩ_sub hw))
    (hΩ_sub hw') ((uhpStarKoenigs_semigroup ht (hΩ_sub hw)).trans hEq.symm)) ▸ hw'

private lemma uhpStarGenerator_two_I_ne :
    uhpStarGenerator (2 * I) ≠ uhpStarGenerator (2 * I + 1 / 2) := by
  rw [uhpStarGenerator_eq_expTwoPiI (by simp [mem_upperHalfPlaneSet_iff]),
    uhpStarGenerator_eq_expTwoPiI (by simp [mem_upperHalfPlaneSet_iff])]
  set r : ℝ := Real.exp (-4 * Real.pi)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have he1 : expTwoPiI (2 * I) = (r : ℂ) := by
    rw [expTwoPiI_apply, show 2 * (Real.pi : ℂ) * I * (2 * I) = ((-4 * Real.pi : ℝ) : ℂ) by
      push_cast; rw [show 2 * (Real.pi : ℂ) * I * (2 * I) = 4 * Real.pi * (I * I) by ring,
        I_mul_I]; ring, Complex.ofReal_exp]
  have he2 : expTwoPiI (2 * I + 1 / 2) = -(r : ℂ) := by
    rw [expTwoPiI_add, he1, expTwoPiI_apply, show 2 * (Real.pi : ℂ) * I * (1 / 2) = Real.pi * I by
      ring, Complex.exp_pi_mul_I]; ring
  rw [he1, he2]; intro hEq
  have hq := mul_left_cancel₀ (div_ne_zero I_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.mpr Real.pi_ne_zero))) hEq
  have hne1 : (1 : ℂ) - r ≠ 0 := sub_ne_zero.mpr fun h ↦
    hr_lt.ne (show r = 1 by simpa using congrArg re h.symm)
  have hne2 : (1 : ℂ) - (-r) ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
  field_simp [hne1, hne2] at hq
  have hre := congrArg re (show (4 : ℂ) * r = 0 by linear_combination hq)
  simp at hre; linarith

private lemma velocity_of_abel_intertwine {Φ : ℝ → ℂ → ℂ} (hΦ : Complex.IsHolomorphicSemigroup Φ)
    {g : ℂ → ℂ} {c : ℂ} (hg : DifferentiableOn ℂ g unitDisc)
    (hflow : ∀ (t : ℝ), 0 ≤ t → ∀ z ∈ unitDisc, g (Φ t z) = g z + (t : ℂ) * c)
    {z : ℂ} (hz : z ∈ unitDisc) :
    deriv g z * Complex.semigroupVelocity Φ z = c := by
  have hdg : HasDerivAt g (deriv g z) (Φ 0 z) := by
    rw [hΦ.zero_apply hz]; exact (hg.differentiableAt (isOpen_unitDisc.mem_nhds hz)).hasDerivAt
  have hV0 : HasDerivWithinAt (fun t : ℝ ↦ Φ t z) (Complex.semigroupVelocity Φ z) (Ici 0) 0 := by
    simpa [Pi.neg_apply, neg_neg, hΦ.zero_apply hz] using
      hΦ.isInfinitesimalGeneratorOf_neg_semigroupVelocity.hasDerivWithinAt hz le_rfl
  have hL : HasDerivWithinAt (fun t : ℝ ↦ g (Φ t z))
      (deriv g z * Complex.semigroupVelocity Φ z) (Ici 0) 0 :=
    ((hdg.scomp_hasDerivWithinAt 0 hV0).congr_deriv
      (by rw [smul_eq_mul, mul_comm])).congr (fun _ _ ↦ rfl) rfl
  have hR : HasDerivWithinAt (fun t : ℝ ↦ g (Φ t z)) c (Ici 0) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const c).const_add (g z)).hasDerivWithinAt
      ).congr_deriv (by simp) |>.congr (fun t ht ↦ hflow t ht z hz)
      (by simp [hΦ.zero_apply hz])
  exact UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hL hR

private lemma exists_discSemigroup_uhpStarLift {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true)
    (hmaps : ∀ t ≥ 0, MapsTo (uhpStarSemigroup t) (koenigsDom φ) (koenigsDom φ)) :
    ∃ (Ψ : ℝ → ℂ → ℂ) (hΨ : Complex.IsHolomorphicSemigroup Ψ),
      (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΨ ht ∈ discCentralizer φ) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t) (z : unitDisc),
        koenigsFun φ (semigroupSelfMap hΨ ht z) = uhpStarSemigroup t (koenigsFun φ z)) ∧
      (∀ z ∈ unitDisc, Complex.semigroupVelocity Ψ z =
        uhpStarGenerator (discToComplexFun (koenigsFun φ) z) *
          (deriv (discToComplexFun (koenigsFun φ)) z)⁻¹) := by
  have hsub := koenigsDom_subset_uhp hφ hpos hsign
  obtain ⟨ψ₁, hψ₁_eq, -⟩ := exists_discCentralizer_uhpLift_and_sMap
    isHolomorphicSemigroupUHP_uhpStarSemigroup (fun _ ht _ hw ↦ uhpStarSemigroup_add_one ht hw)
    tendsto_uhpSemigroupGenerator_uhpStar hφ hpos hsign zero_le_one (hmaps 1 zero_le_one)
  let g : unitDisc → ℂ := fun z ↦ uhpStarKoenigs (koenigsFun φ z)
  have hg_diff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := by
    simpa only [g, Function.comp_apply, discToComplexFun_apply] using
      mdifferentiable_unitDisc_of_differentiableOn (uhpStarKoenigs_differentiableOn.comp
        (differentiableOn_discToComplexFun_koenigsFun φ) fun z hz ↦ by
          rw [discToComplexFun_apply_of_mem _ hz]; exact hsub ⟨⟨z, hz⟩, rfl⟩)
  have hg_inj : Function.Injective g := fun z₁ z₂ hEq ↦ koenigsFun_injective φ <|
    uhpStarKoenigs_injOn (hsub ⟨z₁, rfl⟩) (hsub ⟨z₂, rfl⟩) hEq
  have hg_star : ∀ w ∈ Set.range g, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Set.range g := by
    rintro _ ⟨z, rfl⟩ t ht; obtain ⟨u, hu⟩ := hmaps t ht ⟨z, rfl⟩
    exact ⟨u, by dsimp only [g]; rw [hu, uhpStarKoenigs_semigroup ht (hsub ⟨z, rfl⟩)]⟩
  obtain ⟨Ψ, hΨ, _, hΨ_inv⟩ := exists_semigroup_of_univalent_abel_starlike hg_diff hg_inj
    (fun z ↦ by dsimp only [g]; rw [hψ₁_eq z, uhpStarKoenigs_semigroup zero_le_one
      (hsub ⟨z, rfl⟩)]; simp) hg_star
  have hΨ_koenigs (t : ℝ) (ht : 0 ≤ t) (z : unitDisc) :
      koenigsFun φ (semigroupSelfMap hΨ ht z) = uhpStarSemigroup t (koenigsFun φ z) := by
    obtain ⟨u, hu⟩ := hg_star (g z) ⟨z, rfl⟩ t ht
    have hval := Function.invFunOn_eq ⟨u.1, u.2, (discToComplexFun_apply g u).trans hu⟩
    rw [← hΨ_inv t ht z, discToComplexFun_apply_of_mem g (hΨ.mapsTo ht z.2)] at hval
    exact uhpStarKoenigs_injOn (hsub ⟨_, rfl⟩)
      (isHolomorphicSemigroupUHP_uhpStarSemigroup.mapsTo ht (hsub ⟨z, rfl⟩))
      (hval.trans (uhpStarKoenigs_semigroup ht (hsub ⟨z, rfl⟩)).symm)
  refine ⟨Ψ, hΨ, fun t ht ↦ mem_discCentralizer_iff_forall.mpr fun z ↦ koenigsFun_injective φ <| by
    rw [koenigsFun_intertwine_of_isNonElliptic hφ.1, hΨ_koenigs t ht z, hΨ_koenigs t ht (φ z),
      koenigsFun_intertwine_of_isNonElliptic hφ.1, uhpStarSemigroup_add_one ht (hsub ⟨z, rfl⟩)],
    hΨ_koenigs, fun z hz ↦ ?_⟩
  let hC := discToComplexFun (koenigsFun φ)
  have hhz : hC z ∈ upperHalfPlaneSet := by
    dsimp only [hC]; rw [discToComplexFun_apply_of_mem _ hz]; exact hsub ⟨⟨z, hz⟩, rfl⟩
  have hdg : HasDerivAt (uhpStarKoenigs ∘ hC) ((uhpStarGenerator (hC z))⁻¹ * deriv hC z) z := by
    refine ((hasDerivAt_uhpStarKoenigs hhz).comp z ((differentiableOn_discToComplexFun_koenigsFun φ
      ).differentiableAt (isOpen_unitDisc.mem_nhds hz)).hasDerivAt).congr_deriv ?_
    rw [uhpStarGenerator_apply]
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, cos_pi_mul_ne_zero_of_uhp hhz,
      sin_pi_mul_ne_zero_of_uhp hhz]
    dsimp only [hC]
  have hvel := velocity_of_abel_intertwine hΨ (g := uhpStarKoenigs ∘ hC) (c := 1)
    (uhpStarKoenigs_differentiableOn.comp (differentiableOn_discToComplexFun_koenigsFun φ)
      fun u hu ↦ by
        dsimp only [hC]; rw [discToComplexFun_apply_of_mem _ hu]; exact hsub ⟨⟨u, hu⟩, rfl⟩)
    (fun t ht u hu ↦ by
      dsimp only [Function.comp_apply, hC]; rw [discToComplexFun_apply_of_mem _ (hΨ.mapsTo ht hu),
        show koenigsFun φ ⟨Ψ t u, hΨ.mapsTo ht hu⟩ = koenigsFun φ (semigroupSelfMap hΨ ht ⟨u, hu⟩)
          from rfl, hΨ_koenigs t ht ⟨u, hu⟩, uhpStarKoenigs_semigroup ht (hsub ⟨⟨u, hu⟩, rfl⟩),
        ← discToComplexFun_apply_of_mem (koenigsFun φ) hu, mul_one]) hz
  rw [hdg.deriv] at hvel
  have hinv := eq_inv_of_mul_eq_one_right hvel
  rw [hinv, mul_inv, inv_inv, mul_comm]

private lemma exists_noncomm_with_uhpStarSemigroup {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true)
    (hupper : {w : ℂ | 1 < w.im} ⊆ koenigsDom φ)
    (hmaps : ∀ t ≥ 0, MapsTo (uhpStarSemigroup t) (koenigsDom φ) (koenigsDom φ))
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hshift : ∀ t : ℝ, 0 ≤ t → (t : ℂ) * c₀ ∈ koenigsShiftSemigroup φ) :
    ∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ)
      (Ψ : ℝ → ℂ → ℂ) (hΨ : Complex.IsHolomorphicSemigroup Ψ),
      (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ ∧
        ∀ z : unitDisc, koenigsFun φ (semigroupSelfMap hΦ ht z) = koenigsFun φ z + (t : ℂ) * c₀) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΨ ht ∈ discCentralizer φ ∧
        ∀ z : unitDisc, koenigsFun φ (semigroupSelfMap hΨ ht z) =
          uhpStarSemigroup t (koenigsFun φ z)) ∧
      (∃ (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s),
        semigroupSelfMap hΦ ht.le * semigroupSelfMap hΨ hs.le ≠
          semigroupSelfMap hΨ hs.le * semigroupSelfMap hΦ ht.le) ∧
      (∃ ψ₁ ∈ discCentralizer φ, ∃ ψ₂ ∈ discCentralizer φ, ψ₁ * ψ₂ ≠ ψ₂ * ψ₁) := by
  obtain ⟨Ψ, hΨ, hΨ_cent, hΨ_koenigs, hΨ_vel⟩ :=
    exists_discSemigroup_uhpStarLift hφ hpos hsign hmaps
  have hc₀_mem : c₀ ∈ koenigsShiftSemigroup φ := by simpa using hshift 1 zero_le_one
  let ψ₁ : UnivalentSelfMap unitDisc := tMap φ hφ.1 ⟨c₀, hc₀_mem⟩
  let g : unitDisc → ℂ := fun z ↦ c₀⁻¹ * koenigsFun φ z
  have hg_star : ∀ w ∈ Set.range g, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Set.range g := by
    rintro _ ⟨z, rfl⟩ t ht
    obtain ⟨u, hu⟩ := mem_koenigsShiftSemigroup_iff.mp (hshift t ht) (koenigsFun φ z) ⟨z, rfl⟩
    exact ⟨u, by dsimp only [g]; rw [hu, mul_add, mul_left_comm, inv_mul_cancel₀ hc₀, mul_one]⟩
  have hg_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g :=
    mdifferentiable_const.mul (koenigsFun_mdifferentiable φ)
  obtain ⟨Φ, hΦ, hΦ_one, hΦ_inv⟩ :=
    exists_semigroup_of_univalent_abel_starlike (φ := ψ₁) (g := g) hg_md
      (fun _ _ h ↦ koenigsFun_injective φ (mul_left_cancel₀ (inv_ne_zero hc₀) h))
      (fun z ↦ by dsimp only [g, ψ₁]; rw [koenigsFun_tMap, mul_add, inv_mul_cancel₀ hc₀]) hg_star
  have hΦ_koenigs (t : ℝ) (ht : 0 ≤ t) (z : unitDisc) :
      koenigsFun φ (semigroupSelfMap hΦ ht z) = koenigsFun φ z + (t : ℂ) * c₀ := by
    obtain ⟨u, hu⟩ := hg_star (g z) ⟨z, rfl⟩ t ht
    have hval := Function.invFunOn_eq ⟨u.1, u.2, (discToComplexFun_apply g u).trans hu⟩
    rw [← hΦ_inv t ht z, discToComplexFun_apply_of_mem g (hΦ.mapsTo ht z.2)] at hval
    have hmul := congrArg (c₀ * ·) hval; dsimp only [g] at hmul
    rwa [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc₀, one_mul, one_mul, mul_comm c₀]
      at hmul
  have hΦ_cent (t : ℝ) (ht : 0 ≤ t) : semigroupSelfMap hΦ ht ∈ discCentralizer φ :=
    mem_discCentralizer_iff_forall.mpr fun z ↦ koenigsFun_injective φ <| by
      rw [koenigsFun_intertwine_of_isNonElliptic hφ.1, hΦ_koenigs t ht z, hΦ_koenigs t ht (φ z),
        koenigsFun_intertwine_of_isNonElliptic hφ.1]; ring
  have hΦ_ne : Complex.IsNonEllipticSemigroup Φ :=
    (isNonEllipticSemigroup_iff_isNonElliptic_one hΦ).mpr (hΦ_one.symm ▸
      isNonElliptic_of_intertwine_add hc₀ fun z ↦ koenigsFun_tMap φ hφ.1 ⟨c₀, hc₀_mem⟩ z)
  have hΦ_vel (z : ℂ) (hz : z ∈ unitDisc) : Complex.semigroupVelocity Φ z =
      c₀ * (deriv (discToComplexFun (koenigsFun φ)) z)⁻¹ := by
    have hdh_ne := TauCeti.deriv_ne_zero_of_injOn (differentiableOn_discToComplexFun_koenigsFun φ)
      isOpen_ball (injOn_discToComplexFun_koenigsFun φ) hz
    have heq := velocity_of_abel_intertwine hΦ (differentiableOn_discToComplexFun_koenigsFun φ)
      (fun t ht u hu ↦ by
        rw [discToComplexFun_apply_of_mem _ (hΦ.mapsTo ht hu),
          show koenigsFun φ ⟨Φ t u, hΦ.mapsTo ht hu⟩ = koenigsFun φ (semigroupSelfMap hΦ ht ⟨u, hu⟩)
            from rfl, hΦ_koenigs t ht ⟨u, hu⟩,
              ← discToComplexFun_apply_of_mem (koenigsFun φ) hu]) hz
    exact mul_left_cancel₀ hdh_ne (by rw [heq, mul_comm, mul_assoc, inv_mul_cancel₀ hdh_ne,
      mul_one])
  have hnot_prop : ¬ ∃ c : ℂ, ∀ z ∈ unitDisc,
      Complex.semigroupVelocity Ψ z = c * Complex.semigroupVelocity Φ z := by
    rintro ⟨c, hc⟩
    obtain ⟨z₁, hz₁⟩ := hupper (show 1 < ((2 : ℂ) * I).im by simp)
    obtain ⟨z₂, hz₂⟩ := hupper (show 1 < ((2 : ℂ) * I + 1 / 2).im by simp)
    have hgen (z : unitDisc) : uhpStarGenerator (koenigsFun φ z) = c * c₀ := by
      have h1 := hc z.1 z.2
      rw [hΨ_vel z.1 z.2, hΦ_vel z.1 z.2, discToComplexFun_apply] at h1
      have hdh_ne := TauCeti.deriv_ne_zero_of_injOn (differentiableOn_discToComplexFun_koenigsFun φ)
        isOpen_ball (injOn_discToComplexFun_koenigsFun φ) z.2
      exact mul_right_cancel₀ (inv_ne_zero hdh_ne) (by linear_combination h1)
    exact uhpStarGenerator_two_I_ne ((hz₁ ▸ hgen z₁).trans (hz₂ ▸ hgen z₂).symm)
  obtain ⟨t, ht, s, hs, z, hz, hne⟩ :=
    exists_ne_of_not_semigroupVelocity_eq_const_mul hΦ_ne hΨ hnot_prop
  have hne_map : semigroupSelfMap hΦ ht.le * semigroupSelfMap hΨ hs.le ≠
      semigroupSelfMap hΨ hs.le * semigroupSelfMap hΦ ht.le := fun heq ↦ hne <| by
    simpa [UnivalentSelfMap.mul_apply, coe_semigroupSelfMap] using
      congrArg (fun f : UnivalentSelfMap unitDisc ↦ (f ⟨z, hz⟩ : ℂ)) heq
  exact ⟨Φ, hΦ, Ψ, hΨ, fun t ht ↦ ⟨hΦ_cent t ht, hΦ_koenigs t ht⟩,
    fun t ht ↦ ⟨hΨ_cent t ht, hΨ_koenigs t ht⟩, ⟨t, ht, s, hs, hne_map⟩,
    ⟨_, hΦ_cent t ht.le, _, hΨ_cent s hs.le, hne_map⟩⟩

private lemma not_surjective_tMap_and_not_injective_sMap_of_uhpStar {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true)
    (hupper : {w : ℂ | 1 < w.im} ⊆ koenigsDom φ)
    (hmaps : ∀ t ≥ 0, MapsTo (uhpStarSemigroup t) (koenigsDom φ) (koenigsDom φ)) :
    ¬ Function.Surjective (tMap φ hφ.1) ∧ ¬ Function.Injective (sMapParabolicPosStep φ) := by
  have hsub := koenigsDom_subset_uhp hφ hpos hsign
  have hI_mem : I ∈ koenigsShiftSemigroup φ := mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦
    hupper (show 1 < (w + I).im by
      simp only [add_im, I_im]; linarith [mem_upperHalfPlaneSet_iff.mp (hsub hw)])
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  obtain ⟨ψstar, hψstar_eq, hψstar_s⟩ := exists_discCentralizer_uhpLift_and_sMap
    isHolomorphicSemigroupUHP_uhpStarSemigroup (fun _ ht _ hw ↦ uhpStarSemigroup_add_one ht hw)
    tendsto_uhpSemigroupGenerator_uhpStar hφ hpos hsign h2pi (hmaps (2 * Real.pi) h2pi)
  have hs_eq : sMapParabolicPosStep φ ψstar = I := by
    rw [hψstar_s]; push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  let ψshift : discCentralizer φ := tMap φ hφ.1 ⟨I, hI_mem⟩
  have hne : ψstar ≠ ψshift := fun heq ↦ by
    obtain ⟨z₀, hz₀⟩ := hupper (show 1 < ((2 : ℂ) * I).im by simp)
    have h1 := hψstar_eq z₀
    rw [heq, show koenigsFun φ (ψshift.1 z₀) = koenigsFun φ z₀ + I from
      koenigsFun_tMap φ hφ.1 ⟨I, hI_mem⟩ z₀, hz₀] at h1
    have h2 := congrArg (fun u ↦ (uhpStarKoenigs u).re) h1
    rw [uhpStarKoenigs_semigroup h2pi (by simp [mem_upperHalfPlaneSet_iff]),
      show (2 : ℂ) * I + I = ((3 : ℝ) : ℂ) * I by push_cast; ring,
      show (2 : ℂ) * I = ((2 : ℝ) : ℂ) * I by push_cast; ring,
      uhpStarKoenigs_I_mul (by norm_num : (0 : ℝ) < 3),
      uhpStarKoenigs_I_mul (by norm_num : (0 : ℝ) < 2)] at h2
    simp only [add_re, mul_re, re_ofNat, im_ofNat, ofReal_re, zero_mul, sub_zero] at h2
    have h4 := congrArg Real.exp (show Real.log (Real.cosh (Real.pi * 3)) =
      Real.log (Real.cosh (Real.pi * 2)) + Real.pi by linarith)
    rw [Real.exp_log (Real.cosh_pos _), Real.exp_add, Real.exp_log (Real.cosh_pos _),
      Real.cosh_eq, Real.cosh_eq] at h4
    have h5 : Real.exp (-(Real.pi * 3)) = Real.exp (-(Real.pi * 2) + Real.pi) := by
      have e1 : Real.exp (Real.pi * 2) * Real.exp Real.pi = Real.exp (Real.pi * 3) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-(Real.pi * 2)) * Real.exp Real.pi =
          Real.exp (-(Real.pi * 2) + Real.pi) := (Real.exp_add _ _).symm
      linarith
    linarith [Real.exp_injective h5, Real.pi_pos]
  refine ⟨fun hsurj ↦ ?_, fun hinj ↦ hne (hinj (hs_eq.trans (sMapParabolicPosStep_tMap hφ hpos
    ⟨I, hI_mem⟩).symm))⟩
  obtain ⟨b, hb⟩ := hsurj ψstar
  exact hne (hb.symm.trans (congrArg (tMap φ hφ.1) (Subtype.ext <|
    (sMapParabolicPosStep_tMap hφ hpos b).symm.trans (hb.symm ▸ hs_eq))))

private lemma rightHalfPlane_subset_uhpStarKoenigs_im_gt_one :
    {ζ : ℂ | 2 * Real.log (Real.cosh Real.pi) < ζ.re} ⊆
      uhpStarKoenigs '' {w : ℂ | 1 < w.im} := by
  intro ζ hζ; change 2 * Real.log (Real.cosh Real.pi) < ζ.re at hζ
  have hC_pos : 0 < 2 * Real.log (Real.cosh Real.pi) :=
    mul_pos two_pos (Real.log_pos (Real.one_lt_cosh.mpr Real.pi_ne_zero))
  have hζ_mem : ζ ∈ uhpStarKoenigs '' upperHalfPlaneSet := by
    rw [image_uhpStarKoenigs_upperHalfPlaneSet]
    intro hmem; obtain ⟨_, hk_re, _⟩ := mem_iUnion.mp hmem; linarith
  obtain ⟨w, hw, rfl⟩ := hζ_mem
  refine ⟨w, ?_, rfl⟩; change 1 < w.im; by_contra hle; push Not at hle
  have hy_pos : 0 < Real.pi * w.im := mul_pos Real.pi_pos (mem_upperHalfPlaneSet_iff.mp hw)
  have hnorm_sq : ‖Complex.cos (Real.pi * w)‖ ^ 2 ≤ Real.cosh (Real.pi * w.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, cos_pi_mul_eq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, sub_im, mul_im, add_zero, zero_sub]
    have h1 : Real.sinh (Real.pi * w.im) ^ 2 ≤ Real.cosh (Real.pi * w.im) ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * w.im)]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * w.re), sq_nonneg (Real.sin (Real.pi * w.re))]
  have hnorm_le : ‖Complex.cos (Real.pi * w)‖ ≤ Real.cosh Real.pi :=
    ((sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp hnorm_sq).trans
      (Real.cosh_le_cosh.mpr (by
        rw [abs_of_pos hy_pos, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]))
  have hexp_le : Real.exp ((uhpStarKoenigs w).re / 2) ≤ Real.cosh Real.pi := by
    simpa [Complex.norm_exp, div_re] using (congrArg norm (exp_half_uhpStarKoenigs hw)).trans_le
      hnorm_le
  linarith [(Real.le_log_iff_exp_le (Real.cosh_pos _)).mpr hexp_le]

private lemma isParabolic_zeroStep_uhpStarLift {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true)
    (hupper : {w : ℂ | 1 < w.im} ⊆ koenigsDom φ) {t : ℝ} (ht : 0 < t) (ψ : discCentralizer φ)
    (hψ_eq : ∀ z : unitDisc, koenigsFun φ (ψ.1 z) = uhpStarSemigroup t (koenigsFun φ z)) :
    HolSelfMap.IsParabolic ψ.1.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep ψ.1.toHolMap := by
  have hsub := koenigsDom_subset_uhp hφ hpos hsign
  let h_t : unitDisc → ℂ := fun z ↦ ((t : ℂ)⁻¹) * uhpStarKoenigs (koenigsFun φ z)
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have h_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h_t := by
    simpa only [h_t, Function.comp_apply, discToComplexFun_apply] using
      mdifferentiable_unitDisc_of_differentiableOn ((uhpStarKoenigs_differentiableOn.comp
        (differentiableOn_discToComplexFun_koenigsFun φ) fun z hz ↦ by
          rw [discToComplexFun_apply_of_mem _ hz]; exact hsub ⟨⟨z, hz⟩, rfl⟩).const_mul _)
  have h_inj : Function.Injective h_t := fun z₁ z₂ hEq ↦ koenigsFun_injective φ <|
    uhpStarKoenigs_injOn (hsub ⟨z₁, rfl⟩) (hsub ⟨z₂,
      rfl⟩) (mul_left_cancel₀ (inv_ne_zero ht_ne) hEq)
  have h_inter (z : unitDisc) : h_t (ψ.1 z) = h_t z + 1 := by
    dsimp only [h_t]; rw [hψ_eq z, uhpStarKoenigs_semigroup ht.le (hsub ⟨z, rfl⟩), mul_add,
      inv_mul_cancel₀ ht_ne]
  refine (abelSpan_eq_univ_iff_isParabolic_zeroStep
    (isNonElliptic_of_intertwine_add one_ne_zero h_inter) h_md h_inj h_inter).mpr
    (eq_univ_of_forall fun ξ ↦ ?_)
  set C : ℝ := 2 * Real.log (Real.cosh Real.pi)
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t - ξ.re)
  obtain ⟨w, hw_gt, hw_eq⟩ := rightHalfPlane_subset_uhpStarKoenigs_im_gt_one
    (show C < ((t : ℂ) * (ξ + (n : ℂ))).re by
      rw [show ((t : ℂ) * (ξ + (n : ℂ))).re = (ξ.re + (n : ℝ)) * t by
        simp [mul_re, add_re]; ring]
      exact (div_lt_iff₀ ht).mp (by linarith))
  obtain ⟨z, hz⟩ := hupper hw_gt
  refine mem_abelSpan_iff_exists_add.mpr ⟨n, z, ?_⟩
  dsimp only [h_t]; rw [mul_one, hz, hw_eq, ← mul_assoc, inv_mul_cancel₀ ht_ne, one_mul]

end SharedHelpers

/-! ### Example `\label{EX_Z-non-abelian}` -/

section ExZNonAbelian

/-- Koenigs domain `Ω₁ := ℍ \ {w : Re w ≤ 0 ∧ Im w ≤ 1}` for Example `\label{EX_Z-non-abelian}`. -/
@[expose] def exZNonAbelianDom : Set ℂ := upperHalfPlaneSet \ {w : ℂ | w.re ≤ 0 ∧ w.im ≤ 1}

/-- Definitional characterization of `exZNonAbelianDom`. -/
theorem exZNonAbelianDom_def :
    exZNonAbelianDom = upperHalfPlaneSet \ {w : ℂ | w.re ≤ 0 ∧ w.im ≤ 1} := rfl

/-- Membership characterization of `exZNonAbelianDom`. -/
@[simp, grind =] theorem mem_exZNonAbelianDom_iff {w : ℂ} :
    w ∈ exZNonAbelianDom ↔ 0 < w.im ∧ (0 < w.re ∨ 1 < w.im) := by
  simp only [exZNonAbelianDom_def, Set.mem_sdiff, mem_upperHalfPlaneSet_iff, Set.mem_ofPred_eq,
    not_and_or, not_le]

/-- `exZNonAbelianDom` is open in `ℂ`. -/
theorem isOpen_exZNonAbelianDom : IsOpen exZNonAbelianDom :=
  isOpen_upperHalfPlaneSet.sdiff ((isClosed_le Complex.continuous_re continuous_const).inter
    (isClosed_le Complex.continuous_im continuous_const))

/-- `exZNonAbelianDom` is starlike at infinity. -/
theorem isStarlikeAtInfty_exZNonAbelianDom : IsStarlikeAtInfty exZNonAbelianDom := by
  have hQ1_conv : Convex ℝ {w : ℂ | 0 < w.im ∧ 0 < w.re} :=
    (convex_halfSpace_gt (f := Complex.im) ⟨fun _ _ ↦ add_im _ _, fun _ _ ↦ by simp⟩ 0).inter
      (convex_halfSpace_gt (f := Complex.re) ⟨fun _ _ ↦ add_re _ _, fun _ _ ↦ by simp⟩ 0)
  have hU1_conv : Convex ℝ {w : ℂ | 1 < w.im} :=
    convex_halfSpace_gt (f := Complex.im) ⟨fun _ _ ↦ add_im _ _, fun _ _ ↦ by simp⟩ 1
  have hunion : exZNonAbelianDom = {w : ℂ | 0 < w.im ∧ 0 < w.re} ∪ {w : ℂ | 1 < w.im} := by
    ext w; simp only [mem_exZNonAbelianDom_iff, mem_union, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h0, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨h0, h1⟩) (fun h1 ↦ Or.inr h1),
      fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inl h1⟩) fun h1 ↦ ⟨zero_lt_one.trans h1, Or.inr h1⟩⟩
  refine isStarlikeAtInfty_iff.mpr ⟨isOpen_exZNonAbelianDom,
    ⟨2 * I, mem_exZNonAbelianDom_iff.mpr (by norm_num)⟩,
    hunion ▸ hQ1_conv.isPreconnected.union (1 + 2 * I) (by simp) (by simp) hU1_conv.isPreconnected,
    fun w hw t ht ↦ ?_⟩
  obtain ⟨him, hre | him1⟩ := mem_exZNonAbelianDom_iff.mp hw
  · exact mem_exZNonAbelianDom_iff.mpr ⟨by simpa using him, Or.inl (by simp; linarith)⟩
  · exact mem_exZNonAbelianDom_iff.mpr ⟨by simpa using him, Or.inr (by simpa using him1)⟩

/-- `exZNonAbelianDom` is simply connected. -/
theorem isSimplyConnected_exZNonAbelianDom : IsSimplyConnected exZNonAbelianDom :=
  isStarlikeAtInfty_exZNonAbelianDom.isSimplyConnected

/-- Backward-translation absorption of `exZNonAbelianDom` to `upperHalfPlaneSet`. -/
theorem iUnion_sub_nat_exZNonAbelianDom :
    (⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ)) '' exZNonAbelianDom) = upperHalfPlaneSet := by
  ext w; simp only [mem_iUnion, mem_image, mem_exZNonAbelianDom_iff, mem_upperHalfPlaneSet_iff]
  refine ⟨fun ⟨n, u, ⟨hu, _⟩, hwu⟩ ↦ by rw [← hwu]; simpa using hu, fun hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-w.re)
  exact ⟨n, w + (n : ℂ), ⟨by simpa using hw, Or.inl (by simp; linarith)⟩, by ring⟩

/-- `uhpStarSemigroup t` maps `exZNonAbelianDom` into itself for every `t ≥ 0`. -/
theorem mapsTo_uhpStarSemigroup_exZNonAbelianDom {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (uhpStarSemigroup t) exZNonAbelianDom exZNonAbelianDom := fun w hw ↦ by
  have hw_uhp : w ∈ upperHalfPlaneSet := hw.1
  have him_t : 0 < (uhpStarSemigroup t w).im :=
    isHolomorphicSemigroupUHP_uhpStarSemigroup.mapsTo ht hw_uhp
  obtain ⟨_, hre | him1⟩ := mem_exZNonAbelianDom_iff.mp hw
  · exact mem_exZNonAbelianDom_iff.mpr ⟨him_t, Or.inl (uhpStarSemigroup_re_pos ht hw_uhp hre)⟩
  · exact mem_exZNonAbelianDom_iff.mpr
      ⟨him_t, Or.inr (him1.trans_le (uhpStarSemigroup_im_ge ht hw_uhp))⟩

/-- **Example `\label{EX_Z-non-abelian}`**: an embeddable parabolic positive-step non-automorphism
with Denjoy–Wolff point `1`, Koenigs domain `exZNonAbelianDom`, and non-abelian centralizer. -/
theorem exists_ex_Z_non_abelian :
    ∃ φ : UnivalentSelfMap unitDisc,
      HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap ∧
      canonicalHalfPlaneSign φ = true ∧ HolSelfMap.denjoyWolffPoint φ.toHolMap = 1 ∧
      ¬ φ.IsAutomorphism ∧ IsEmbeddable φ ∧ koenigsDom φ = exZNonAbelianDom ∧
      (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ)
          (Ψ : ℝ → ℂ → ℂ) (hΨ : Complex.IsHolomorphicSemigroup Ψ),
        semigroupSelfMap hΦ zero_le_one = φ ∧
        (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ) ∧
        (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΨ ht ∈ discCentralizer φ ∧
          ∀ z : unitDisc, koenigsFun φ (semigroupSelfMap hΨ ht z) =
            uhpStarSemigroup t (koenigsFun φ z)) ∧
        (∃ (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s),
          semigroupSelfMap hΦ ht.le * semigroupSelfMap hΨ hs.le ≠
            semigroupSelfMap hΨ hs.le * semigroupSelfMap hΦ ht.le)) ∧
      (∃ ψ₁ ∈ discCentralizer φ, ∃ ψ₂ ∈ discCentralizer φ, ψ₁ * ψ₂ ≠ ψ₂ * ψ₁) := by
  obtain ⟨φ, hpar, hphs, hsign, hdw, hdom⟩ := exists_uhp_parabolic_posStep_model
    isOpen_exZNonAbelianDom isSimplyConnected_exZNonAbelianDom (fun _ h ↦ h.1)
    (mem_exZNonAbelianDom_iff.mpr (by norm_num))
    (fun w hw ↦ by simpa using isStarlikeAtInfty_exZNonAbelianDom.add_real_mem hw zero_le_one)
    fun w hw ↦ let ⟨n, hn⟩ := exists_nat_gt (-w.re)
      ⟨n, mem_exZNonAbelianDom_iff.mpr ⟨by simpa using hw, Or.inl (by simp; linarith)⟩⟩
  have hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap := fun h0 ↦
    hpar.1.positiveHyperbolicStep_or_zeroHyperbolicStep.2 ⟨hphs, h0⟩
  have hnot_aut : ¬ φ.IsAutomorphism := not_isAutomorphism_of_koenigsDom_ne_uhp hpar hphs hsign
    fun h ↦ by
      have h1 : (1 / 2 : ℂ) * I ∈ exZNonAbelianDom :=
        hdom ▸ h ▸ (by simp [mem_upperHalfPlaneSet_iff])
      rw [mem_exZNonAbelianDom_iff] at h1; norm_num at h1
  obtain ⟨Φ, hΦ, Ψ, hΨ, hΦ_spec, hΨ_spec, hnc, hna⟩ := exists_noncomm_with_uhpStarSemigroup hpar
    hpos hsign (fun w hw ↦ hdom ▸ mem_exZNonAbelianDom_iff.mpr ⟨zero_lt_one.trans hw, Or.inr hw⟩)
    (fun _ ht ↦ hdom ▸ mapsTo_uhpStarSemigroup_exZNonAbelianDom ht) one_ne_zero
    fun t ht ↦ mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦ by
      rw [hdom] at hw ⊢; simpa using isStarlikeAtInfty_exZNonAbelianDom.add_real_mem hw ht
  have hΦ_one : semigroupSelfMap hΦ zero_le_one = φ := UnivalentMap.ext fun z ↦
    koenigsFun_injective φ <| by
      rw [(hΦ_spec 1 zero_le_one).2 z, koenigsFun_intertwine_of_isNonElliptic hpar.1]; simp
  exact ⟨φ, hpar, hphs, hsign, hdw, hnot_aut,
    (isEmbeddable_iff_isStarlikeAtInfty_koenigsDom hpar.1).mpr
      (hdom ▸ isStarlikeAtInfty_exZNonAbelianDom),
    hdom, ⟨Φ, hΦ, Ψ, hΨ, hΦ_one, fun t ht ↦ (hΦ_spec t ht).1, hΨ_spec, hnc⟩, hna⟩

end ExZNonAbelian

/-! ### Example `\label{EX_again-non-abelian}` -/

section ExAgainNonAbelian

/-- Koenigs domain `Ω₂ := ℍ \ ⋃ k : ℕ, {-k + i y : y ∈ [0, 1]}`. -/
@[expose] def exAgainDom : Set ℂ :=
  upperHalfPlaneSet \ ⋃ k : ℕ, {w : ℂ | w.re = -(k : ℝ) ∧ w.im ∈ Set.Icc 0 1}

/-- Definitional characterization of `exAgainDom`. -/
theorem exAgainDom_def : exAgainDom =
    upperHalfPlaneSet \ ⋃ k : ℕ, {w : ℂ | w.re = -(k : ℝ) ∧ w.im ∈ Set.Icc 0 1} := rfl

/-- Membership characterization of `exAgainDom`. -/
@[simp, grind =] theorem mem_exAgainDom_iff {w : ℂ} :
    w ∈ exAgainDom ↔ 0 < w.im ∧ ∀ k : ℕ, w.re = -(k : ℝ) → 1 < w.im := by
  simp only [exAgainDom_def, Set.mem_sdiff, mem_upperHalfPlaneSet_iff, mem_iUnion,
    Set.mem_ofPred_eq, mem_Icc, not_exists, not_and, not_le]
  exact ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun k hk ↦ hall k hk h0.le⟩,
    fun ⟨h0, hall⟩ ↦ ⟨h0, fun k hk _ ↦ hall k hk⟩⟩

/-- `exAgainDom` is open in `ℂ`. -/
theorem isOpen_exAgainDom : IsOpen exAgainDom :=
  isOpen_upperHalfPlaneSet.sdiff <| LocallyFinite.isClosed_iUnion (fun w ↦ ⟨ball w (1 / 2),
    ball_mem_nhds w (by norm_num), (finite_Iic (Nat.ceil (-w.re) +
      1)).subset fun k ⟨u, huS, huB⟩ ↦ by
      have h1 := abs_lt.mp ((abs_re_le_norm (u - w)).trans_lt
        (Complex.dist_eq u w ▸ mem_ball.mp huB)); rw [sub_re, huS.1] at h1
      exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith [Nat.le_ceil (-w.re)])⟩)
    fun _ ↦ (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_Icc.preimage Complex.continuous_im)

/-- `exAgainDom` is not starlike at infinity. -/
theorem not_isStarlikeAtInfty_exAgainDom : ¬ IsStarlikeAtInfty exAgainDom := fun h ↦ by
  have hw : (-1 / 2 : ℂ) + (1 / 2 : ℂ) * I ∈ exAgainDom := mem_exAgainDom_iff.mpr
    ⟨by norm_num, fun k hk ↦ by
      have hk' : (-1 / 2 : ℝ) = -(k : ℝ) := by simpa using hk
      rcases Nat.eq_zero_or_pos k with rfl | h1
      · simp at hk'
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast h1
        linarith⟩
  have := (mem_exAgainDom_iff.mp (h.add_real_mem hw (by norm_num : (0 : ℝ) ≤
    1 / 2))).2 0 (by norm_num)
  norm_num at this

/-- `uhpStarKoenigs '' exAgainDom` is starlike at infinity. -/
theorem isStarlikeAtInfty_image_uhpStarKoenigs_exAgainDom :
    IsStarlikeAtInfty (uhpStarKoenigs '' exAgainDom) := by
  set C : ℝ := 2 * Real.log (Real.cosh Real.pi)
  have hC_pos : 0 < C := mul_pos two_pos (Real.log_pos (Real.one_lt_cosh.mpr Real.pi_ne_zero))
  have himg : uhpStarKoenigs '' exAgainDom =
      (⋃ m : ℤ, {ζ : ℂ | ζ.re ≤ 0 ∧ ζ.im = 2 * Real.pi * m})ᶜ ∩
        (⋃ k : ℕ, {ζ : ℂ | ζ.re ≤ C ∧ ζ.im = 2 * Real.pi * k})ᶜ := by
    ext ζ; constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : uhpStarKoenigs w ∈ (⋃ m : ℤ, {ζ : ℂ | ζ.re ≤ 0 ∧ ζ.im = 2 * Real.pi * m})ᶜ :=
        image_uhpStarKoenigs_upperHalfPlaneSet ▸ ⟨w, hw.1, rfl⟩
      refine ⟨h1, fun hmem ↦ ?_⟩
      obtain ⟨k, hk_re, hk_im⟩ := mem_iUnion.mp hmem
      have hre_pos : 0 < (uhpStarKoenigs w).re := by
        by_contra hle; push Not at hle
        exact h1 (mem_iUnion.mpr ⟨(k : ℤ), hle, by simpa using hk_im⟩)
      have hcont : ContinuousOn (fun y : ℝ ↦ 2 * Real.log (Real.cosh (Real.pi * y))) (Icc 0 1) :=
        continuousOn_const.mul ((Real.continuous_cosh.comp (continuous_const.mul
          continuous_id)).continuousOn.log fun _ _ ↦ (Real.cosh_pos _).ne')
      obtain ⟨y, hy, hyeq⟩ := intermediate_value_Icc zero_le_one hcont
        ⟨by simp only [mul_zero, Real.cosh_zero, Real.log_one]; exact hre_pos.le,
          by simpa [C] using hk_re⟩
      have hy0 : 0 < y :=
        lt_of_le_of_ne hy.1 fun h0 ↦ hre_pos.ne' (by simp [← h0] at hyeq; exact hyeq.symm)
      have hweq : uhpStarKoenigs ((y : ℂ) * I - (k : ℂ)) = uhpStarKoenigs w := by
        rw [uhpStarKoenigs_sub_nat k (by simpa [mem_upperHalfPlaneSet_iff] using hy0),
          uhpStarKoenigs_I_mul hy0]
        exact Complex.ext (by simp [hyeq]) (by simp [hk_im])
      have hpt := uhpStarKoenigs_injOn (by simpa [mem_upperHalfPlaneSet_iff] using hy0) hw.1 hweq
      have := (mem_exAgainDom_iff.mp hw).2 k (by rw [← hpt]; simp)
      rw [← hpt] at this; simp at this; linarith [hy.2]
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, rfl⟩ := image_uhpStarKoenigs_upperHalfPlaneSet.symm ▸ h1
      refine ⟨w, mem_exAgainDom_iff.mpr ⟨hw, fun k hre ↦ ?_⟩, rfl⟩
      by_contra hle; push Not at hle
      have hw_eq : w = (w.im : ℂ) * I - (k : ℂ) := Complex.ext (by simp [hre]) (by simp)
      have hval : uhpStarKoenigs w = (2 * Real.log (Real.cosh (Real.pi * w.im)) : ℂ) +
          2 * Real.pi * (k : ℂ) * I := by
        conv_lhs => rw [hw_eq]
        rw [uhpStarKoenigs_sub_nat k (by simpa [mem_upperHalfPlaneSet_iff] using hw),
          uhpStarKoenigs_I_mul hw]
      have hcosh : Real.cosh (Real.pi * w.im) ≤ Real.cosh Real.pi := Real.cosh_le_cosh.mpr <| by
        rw [abs_of_pos (mul_pos Real.pi_pos hw), abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
      exact h2 (mem_iUnion.mpr ⟨k, by
        have hre_val : (uhpStarKoenigs w).re = 2 * Real.log (Real.cosh (Real.pi * w.im)) := by
          rw [hval]; simp
        rw [hre_val]; dsimp only [C]; linarith [Real.log_le_log (Real.cosh_pos _) hcosh],
        by rw [hval]; simp⟩)
  refine isStarlikeAtInfty_of_open_add_rhp
    (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_exAgainDom
      (uhpStarKoenigs_differentiableOn.mono fun _ h ↦ h.1)
      (uhpStarKoenigs_injOn.mono fun _ h ↦ h.1)) C ?_ ?_
  · rw [himg]; intro ζ hζ; change C < ζ.re at hζ
    refine ⟨fun hm ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨_, hre, _⟩ := mem_iUnion.mp hm; linarith
    · obtain ⟨_, hre, _⟩ := mem_iUnion.mp hk; linarith
  · rw [himg]; rintro ζ ⟨h1, h2⟩ t ht; refine ⟨fun hm ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨m, hre, him⟩ := mem_iUnion.mp hm
      exact h1 (mem_iUnion.mpr ⟨m, by simp at hre; linarith, by simpa using him⟩)
    · obtain ⟨k, hre, him⟩ := mem_iUnion.mp hk
      exact h2 (mem_iUnion.mpr ⟨k, by simp at hre; linarith, by simpa using him⟩)

/-- `exAgainDom` is simply connected. -/
theorem isSimplyConnected_exAgainDom : IsSimplyConnected exAgainDom :=
  (isSimplyConnected_and_mapsTo_of_starlike_uhpStarKoenigs (fun _ (h : _ ∈ exAgainDom) ↦ h.1)
    isStarlikeAtInfty_image_uhpStarKoenigs_exAgainDom).1

/-- Backward-translation absorption of `exAgainDom` to `upperHalfPlaneSet`. -/
theorem iUnion_sub_nat_exAgainDom :
    (⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ)) '' exAgainDom) = upperHalfPlaneSet := by
  ext w; simp only [mem_iUnion, mem_image, mem_exAgainDom_iff, mem_upperHalfPlaneSet_iff]
  refine ⟨fun ⟨n, u, ⟨hu, _⟩, hwu⟩ ↦ by rw [← hwu]; simpa using hu, fun hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (-w.re)
  exact ⟨n, w + (n : ℂ), ⟨by simpa using hw, fun k hk ↦ by
    simp at hk; linarith [Nat.cast_nonneg (α := ℝ) k]⟩, by ring⟩

/-- `uhpStarSemigroup t` maps `exAgainDom` into itself for every `t ≥ 0`. -/
theorem mapsTo_uhpStarSemigroup_exAgainDom {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (uhpStarSemigroup t) exAgainDom exAgainDom :=
  (isSimplyConnected_and_mapsTo_of_starlike_uhpStarKoenigs (fun _ (h : _ ∈ exAgainDom) ↦ h.1)
    isStarlikeAtInfty_image_uhpStarKoenigs_exAgainDom).2 t ht

/-- **Example `\label{EX_again-non-abelian}`**: a non-embeddable parabolic positive-step
non-automorphism with Denjoy–Wolff point `1`, Koenigs domain `exAgainDom`, and non-abelian
centralizer. -/
theorem exists_ex_again_non_abelian :
    ∃ φ : UnivalentSelfMap unitDisc,
      HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap ∧
      canonicalHalfPlaneSign φ = true ∧ HolSelfMap.denjoyWolffPoint φ.toHolMap = 1 ∧
      ¬ φ.IsAutomorphism ∧ ¬ IsEmbeddable φ ∧ koenigsDom φ = exAgainDom ∧
      (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ)
          (Ψ : ℝ → ℂ → ℂ) (hΨ : Complex.IsHolomorphicSemigroup Ψ),
        (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ ∧
          ∀ z : unitDisc, koenigsFun φ (semigroupSelfMap hΦ ht z) =
            koenigsFun φ z + (t : ℂ) * I) ∧
        (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΨ ht ∈ discCentralizer φ ∧
          ∀ z : unitDisc, koenigsFun φ (semigroupSelfMap hΨ ht z) =
            uhpStarSemigroup t (koenigsFun φ z)) ∧
        (∃ (t : ℝ) (ht : 0 < t) (s : ℝ) (hs : 0 < s),
          semigroupSelfMap hΦ ht.le * semigroupSelfMap hΨ hs.le ≠
            semigroupSelfMap hΨ hs.le * semigroupSelfMap hΦ ht.le)) ∧
      (∃ ψ₁ ∈ discCentralizer φ, ∃ ψ₂ ∈ discCentralizer φ, ψ₁ * ψ₂ ≠ ψ₂ * ψ₁) := by
  obtain ⟨φ, hpar, hphs, hsign, hdw, hdom⟩ := exists_uhp_parabolic_posStep_model
    isOpen_exAgainDom isSimplyConnected_exAgainDom (fun _ h ↦ h.1)
    (mem_exAgainDom_iff.mpr ⟨by norm_num, fun _ _ ↦ by norm_num⟩)
    (fun w hw ↦ mem_exAgainDom_iff.mpr ⟨by simpa using hw.1, fun k hk ↦ by
      simp at hk
      simpa using (mem_exAgainDom_iff.mp hw).2 (k + 1) (by push_cast; linarith)⟩)
    fun w hw ↦ let ⟨n, hn⟩ := exists_nat_gt (-w.re)
      ⟨n, mem_exAgainDom_iff.mpr ⟨by simpa using hw, fun k hk ↦ by
        simp at hk; linarith [Nat.cast_nonneg (α := ℝ) k]⟩⟩
  have hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap := fun h0 ↦
    hpar.1.positiveHyperbolicStep_or_zeroHyperbolicStep.2 ⟨hphs, h0⟩
  have hnot_aut : ¬ φ.IsAutomorphism := not_isAutomorphism_of_koenigsDom_ne_uhp hpar hphs hsign
    fun h ↦ by
      have h1 : (1 / 2 : ℂ) * I ∈ exAgainDom := hdom ▸ h ▸ (by simp [mem_upperHalfPlaneSet_iff])
      have := (mem_exAgainDom_iff.mp h1).2 0 (by simp); norm_num at this
  have hnot_emb : ¬ IsEmbeddable φ := fun hemb ↦ not_isStarlikeAtInfty_exAgainDom
    (hdom ▸ (isEmbeddable_iff_isStarlikeAtInfty_koenigsDom hpar.1).mp hemb)
  obtain ⟨Φ, hΦ, Ψ, hΨ, hΦ_spec, hΨ_spec, hnc, hna⟩ := exists_noncomm_with_uhpStarSemigroup hpar
    hpos hsign (fun w hw ↦ hdom ▸ mem_exAgainDom_iff.mpr ⟨zero_lt_one.trans hw, fun _ _ ↦ hw⟩)
    (fun _ ht ↦ hdom ▸ mapsTo_uhpStarSemigroup_exAgainDom ht) I_ne_zero
    fun t ht ↦ mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦ by
      rw [hdom, mem_exAgainDom_iff] at hw ⊢
      exact ⟨by simp; linarith [hw.1], fun k hk ↦ by
        have := hw.2 k (by simpa using hk); simp; linarith⟩
  exact ⟨φ, hpar, hphs, hsign, hdw, hnot_aut, hnot_emb, hdom,
    ⟨Φ, hΦ, Ψ, hΨ, hΦ_spec, hΨ_spec, hnc⟩, hna⟩

end ExAgainNonAbelian

/-! ### Example `\label{EX_A-neq-Astar}` and Tangent Formula Repair -/

section ExANeqAstar

/-- Repaired half-angle tangent identity for `uhpStarKoenigs` on vertical rays:
`tan(Im h_*(a + i t) / 2) = -tan(π a) tanh(π t)` for all `a : ℝ` and `t > 0`. -/
theorem tan_half_im_uhpStarKoenigs (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.tan ((uhpStarKoenigs ((a : ℂ) + (t : ℂ) * I)).im / 2) =
      -Real.tan (Real.pi * a) * Real.tanh (Real.pi * t) := by
  have hw : (a : ℂ) + (t : ℂ) * I ∈ upperHalfPlaneSet := by
    simpa [mem_upperHalfPlaneSet_iff] using ht
  have hexp := exp_half_uhpStarKoenigs hw
  rw [cos_pi_mul_eq] at hexp
  have hre_w : ((a : ℂ) + (t : ℂ) * I).re = a := by simp
  have him_w : ((a : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [hre_w, him_w] at hexp
  set u : ℝ := (uhpStarKoenigs ((a : ℂ) + (t : ℂ) * I)).re / 2
  set θ : ℝ := (uhpStarKoenigs ((a : ℂ) + (t : ℂ) * I)).im / 2
  have hdiv_re (w : ℂ) : (w / 2).re = w.re / 2 := by
    rw [div_re, Complex.normSq_apply, re_ofNat, im_ofNat]; ring
  have hdiv_im (w : ℂ) : (w / 2).im = w.im / 2 := by
    rw [div_im, Complex.normSq_apply, re_ofNat, im_ofNat]; ring
  have hre : Real.exp u * Real.cos θ = Real.cos (Real.pi * a) * Real.cosh (Real.pi * t) := by
    have h := congrArg Complex.re hexp
    have hrhs : (((Real.cos (Real.pi * a) * Real.cosh (Real.pi * t) : ℝ) : ℂ) -
        ((Real.sin (Real.pi * a) * Real.sinh (Real.pi * t) : ℝ) : ℂ) * I).re =
        Real.cos (Real.pi * a) * Real.cosh (Real.pi * t) := by
      rw [sub_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
    rw [Complex.exp_re, hdiv_re, hdiv_im, hrhs] at h; exact h
  have him : Real.exp u * Real.sin θ = -(Real.sin (Real.pi * a) * Real.sinh (Real.pi * t)) := by
    have h := congrArg Complex.im hexp
    have hrhs : (((Real.cos (Real.pi * a) * Real.cosh (Real.pi * t) : ℝ) : ℂ) -
        ((Real.sin (Real.pi * a) * Real.sinh (Real.pi * t) : ℝ) : ℂ) * I).im =
        -(Real.sin (Real.pi * a) * Real.sinh (Real.pi * t)) := by
      rw [sub_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
    rw [Complex.exp_im, hdiv_re, hdiv_im, hrhs] at h; exact h
  have heu : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have hch : Real.cosh (Real.pi * t) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tanh_eq_sinh_div_cosh]
  by_cases hca : Real.cos (Real.pi * a) = 0
  · have hct : Real.cos θ = 0 := (mul_eq_zero.mp (hre.trans (by simp [hca]))).resolve_left heu
    simp [hca, hct]
  · have hct : Real.cos θ ≠ 0 := fun h0 ↦ mul_ne_zero hca hch (by simpa [h0] using hre.symm)
    rw [show Real.sin θ / Real.cos θ = (Real.exp u * Real.sin θ) / (Real.exp u * Real.cos θ) by
      field_simp [heu, hct], him, hre]; field_simp [hca, hch]

/-- Exact double-angle tangent identity for `uhpStarKoenigs` on vertical rays. -/
theorem tan_im_uhpStarKoenigs (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.tan (uhpStarKoenigs ((a : ℂ) + (t : ℂ) * I)).im =
      (-2 * Real.tan (Real.pi * a) * Real.tanh (Real.pi * t)) /
        (1 - (Real.tan (Real.pi * a) * Real.tanh (Real.pi * t)) ^ 2) := by
  set θ : ℝ := (uhpStarKoenigs ((a : ℂ) + (t : ℂ) * I)).im / 2
  have hth : Real.tan θ = -Real.tan (Real.pi * a) * Real.tanh (Real.pi * t) :=
    tan_half_im_uhpStarKoenigs a ht
  rw [show (uhpStarKoenigs ((a : ℂ) + (t : ℂ) * I)).im = 2 * θ by ring,
    show -2 * Real.tan (Real.pi * a) * Real.tanh (Real.pi * t) =
      2 * (-Real.tan (Real.pi * a) * Real.tanh (Real.pi * t)) by ring,
    show (Real.tan (Real.pi * a) * Real.tanh (Real.pi * t)) ^ 2 =
      (-Real.tan (Real.pi * a) * Real.tanh (Real.pi * t)) ^ 2 by ring, ← hth,
    Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
  by_cases hc : Real.cos θ = 0
  · simp [Real.tan_eq_sin_div_cos, hc]
  · rw [Real.tan_eq_sin_div_cos]
    have h1 : 2 * Real.cos θ ^ 2 - 1 = Real.cos θ ^ 2 * (1 - (Real.sin θ / Real.cos θ) ^ 2) := by
      field_simp [hc]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have h2 : 2 * Real.sin θ * Real.cos θ = Real.cos θ ^ 2 * (2 * (Real.sin θ / Real.cos θ)) := by
      field_simp [hc]
    rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Counterexample showing that the literal unscaled tangent formula at `main.tex:1695`,
`tan(Im h_*(a + i t)) = -tan(π a) tanh(π t)`, fails (e.g. at `a = 1 / 4`, `t = 1`). -/
theorem ex_A_neq_Astar_q_formula_counterexample :
    ∃ (a t : ℝ), 0 < t ∧
      Real.tan (uhpStarKoenigs ((a : ℂ) + (t : ℂ) * I)).im ≠
        -Real.tan (Real.pi * a) * Real.tanh (Real.pi * t) := by
  refine ⟨1 / 4, 1, one_pos, ?_⟩
  rw [tan_im_uhpStarKoenigs (1 / 4) one_pos,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one, one_mul,
    mul_one]
  set th := Real.tanh Real.pi
  have hch : 1 < Real.cosh Real.pi := Real.one_lt_cosh.mpr Real.pi_ne_zero
  have hth_pos : 0 < th := by
    rw [show th = Real.sinh Real.pi / Real.cosh Real.pi from Real.tanh_eq_sinh_div_cosh _]
    exact div_pos (Real.sinh_pos_iff.mpr Real.pi_pos) (zero_lt_one.trans hch)
  have hth_lt : th < 1 := by
    rw [show th = Real.sinh Real.pi / Real.cosh Real.pi from Real.tanh_eq_sinh_div_cosh _,
      div_lt_one (zero_lt_one.trans hch)]
    nlinarith [Real.cosh_sq_sub_sinh_sq Real.pi, Real.cosh_pos Real.pi]
  intro hEq; have h1 := (div_eq_iff (show 0 < 1 - th ^ 2 by nlinarith).ne').mp hEq; nlinarith

/-- Slit `widetilde{Γ}_k := h_*⁻¹((-∞, 0] + 2π i (k + 1/3))` in `upperHalfPlaneSet`. -/
@[expose] def exANeqAstarSlit (k : ℕ) : Set ℂ :=
  {w ∈ upperHalfPlaneSet | ∃ x : ℝ, x ≤ 0 ∧
    uhpStarKoenigs w = (x : ℂ) + 2 * Real.pi * ((k : ℂ) + 1 / 3) * I}

/-- Definitional characterization of `exANeqAstarSlit`. -/
theorem exANeqAstarSlit_def (k : ℕ) : exANeqAstarSlit k =
    {w ∈ upperHalfPlaneSet | ∃ x : ℝ, x ≤ 0 ∧
      uhpStarKoenigs w = (x : ℂ) + 2 * Real.pi * ((k : ℂ) + 1 / 3) * I} := rfl

/-- Membership characterization of `exANeqAstarSlit`. -/
@[simp, grind =] theorem mem_exANeqAstarSlit_iff {k : ℕ} {w : ℂ} :
    w ∈ exANeqAstarSlit k ↔ 0 < w.im ∧ (uhpStarKoenigs w).re ≤ 0 ∧
      (uhpStarKoenigs w).im = 2 * Real.pi * ((k : ℝ) + 1 / 3) := by
  simp only [exANeqAstarSlit_def, Set.mem_ofPred_eq, mem_upperHalfPlaneSet_iff]
  refine ⟨fun ⟨hw, x, hx, heq⟩ ↦ ⟨hw, ?_, ?_⟩, fun ⟨hw, hre, him⟩ ↦ ⟨hw, (uhpStarKoenigs w).re, hre,
    Complex.ext (by simp) (by simp [him])⟩⟩
  · have := congrArg Complex.re heq; simp at this; linarith
  · have := congrArg Complex.im heq; simp at this; linarith

/-- Koenigs domain `Ω₃ := ℍ \ ⋃ k : ℕ, exANeqAstarSlit k` for Example `\label{EX_A-neq-Astar}`. -/
@[expose] def exANeqAstarDom : Set ℂ := upperHalfPlaneSet \ ⋃ k : ℕ, exANeqAstarSlit k

/-- Definitional characterization of `exANeqAstarDom`. -/
theorem exANeqAstarDom_def :
    exANeqAstarDom = upperHalfPlaneSet \ ⋃ k : ℕ, exANeqAstarSlit k := rfl

/-- Membership characterization of `exANeqAstarDom`. -/
@[simp, grind =] theorem mem_exANeqAstarDom_iff {w : ℂ} :
    w ∈ exANeqAstarDom ↔ 0 < w.im ∧ ∀ k : ℕ,
      (uhpStarKoenigs w).im = 2 * Real.pi * ((k : ℝ) + 1 / 3) → 0 < (uhpStarKoenigs w).re := by
  simp only [exANeqAstarDom_def, Set.mem_sdiff, mem_upperHalfPlaneSet_iff, mem_iUnion,
    mem_exANeqAstarSlit_iff, not_exists, not_and]
  exact ⟨fun ⟨h0, hall⟩ ↦ ⟨h0, fun k him ↦ by by_contra hle; exact hall k h0 (not_lt.mp hle) him⟩,
    fun ⟨h0, hall⟩ ↦ ⟨h0, fun k _ hre him ↦ (hall k him).not_ge hre⟩⟩

private lemma im_lt_one_of_mem_exANeqAstarSlit {k : ℕ} {w : ℂ} (hw : w ∈ exANeqAstarSlit k) :
    w.im < 1 := by
  obtain ⟨hw0, hre, _⟩ := mem_exANeqAstarSlit_iff.mp hw
  by_contra hge; push Not at hge
  have hnorm_ge : Real.sinh (Real.pi * w.im) ^ 2 ≤ ‖Complex.cos (Real.pi * w)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, cos_pi_mul_eq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      sub_zero, sub_im, mul_im, add_zero, zero_sub]
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * w.im),
      Real.sin_sq_add_cos_sq (Real.pi * w.re), sq_nonneg (Real.cos (Real.pi * w.re))]
  have hnorm_le : ‖Complex.cos (Real.pi * w)‖ ≤ 1 := by
    rw [← exp_half_uhpStarKoenigs hw0, Complex.norm_exp, div_re]
    exact Real.exp_le_one_iff.mpr (by simp; linarith)
  have hsinh_gt : 1 < Real.sinh (Real.pi * w.im) := by
    have h1 := Real.sinh_le_sinh.mpr (show Real.pi ≤ Real.pi * w.im by nlinarith [Real.pi_pos])
    have h2 : 4 < Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three]
    have h3 : Real.exp (-Real.pi) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
    rw [Real.sinh_eq] at h1; linarith
  nlinarith [norm_nonneg (Complex.cos (Real.pi * w))]

private lemma im_gt_one_subset_exANeqAstarDom : {w : ℂ | 1 < w.im} ⊆ exANeqAstarDom := fun _ hw ↦
  ⟨mem_upperHalfPlaneSet_iff.mpr (zero_lt_one.trans hw), fun hmem ↦
    let ⟨_, hk⟩ := mem_iUnion.mp hmem; (im_lt_one_of_mem_exANeqAstarSlit hk).not_gt hw⟩

/-- `exANeqAstarDom` is open in `ℂ`. -/
theorem isOpen_exANeqAstarDom : IsOpen exANeqAstarDom := by
  let F : Set ℂ := ⋃ k : ℕ, {ζ : ℂ | ζ.re ≤ 0 ∧ ζ.im = 2 * Real.pi * ((k : ℝ) + 1 / 3)}
  have hF_closed : IsClosed F := LocallyFinite.isClosed_iUnion (fun ζ ↦ ⟨ball ζ 1,
    ball_mem_nhds ζ one_pos, (finite_Iic (Nat.ceil (|ζ.im| + 1))).subset fun k ⟨u, huS, huB⟩ ↦ by
      have h1 := abs_lt.mp ((abs_im_le_norm (u - ζ)).trans_lt
        (Complex.dist_eq u ζ ▸ mem_ball.mp huB)); rw [sub_im, huS.2] at h1
      have hk : (k : ℝ) ≤ |ζ.im| + 1 := by
        nlinarith [le_abs_self ζ.im, Nat.cast_nonneg (α := ℝ) k, Real.pi_gt_three]
      exact (Nat.cast_le (α := ℝ)).mp (hk.trans (Nat.le_ceil _))⟩)
    fun _ ↦ (isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_eq Complex.continuous_im continuous_const)
  have heq : exANeqAstarDom = upperHalfPlaneSet ∩ uhpStarKoenigs ⁻¹' Fᶜ := by
    ext w; simp only [mem_exANeqAstarDom_iff, mem_inter_iff, mem_upperHalfPlaneSet_iff,
      mem_preimage, mem_compl_iff, F, mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and]
    exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun k hre him ↦ (h k him).not_ge hre⟩,
      fun ⟨h0, h⟩ ↦ ⟨h0, fun k him ↦ by by_contra hle; exact h k (not_lt.mp hle) him⟩⟩
  rw [heq]
  exact uhpStarKoenigs_differentiableOn.continuousOn.isOpen_inter_preimage
    isOpen_upperHalfPlaneSet hF_closed.isOpen_compl

/-- `uhpStarKoenigs '' exANeqAstarDom` is starlike at infinity. -/
theorem isStarlikeAtInfty_image_uhpStarKoenigs_exANeqAstarDom :
    IsStarlikeAtInfty (uhpStarKoenigs '' exANeqAstarDom) := by
  have himg : uhpStarKoenigs '' exANeqAstarDom =
      (⋃ m : ℤ, {ζ : ℂ | ζ.re ≤ 0 ∧ ζ.im = 2 * Real.pi * m})ᶜ ∩
        (⋃ k : ℕ, {ζ : ℂ | ζ.re ≤ 0 ∧ ζ.im = 2 * Real.pi * ((k : ℝ) + 1 / 3)})ᶜ := by
    ext ζ; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨image_uhpStarKoenigs_upperHalfPlaneSet ▸ ⟨w, hw.1, rfl⟩, fun hm ↦ ?_⟩
      obtain ⟨k, hre, him⟩ := mem_iUnion.mp hm
      exact ((mem_exANeqAstarDom_iff.mp hw).2 k him).not_ge hre
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, rfl⟩ := image_uhpStarKoenigs_upperHalfPlaneSet.symm ▸ h1
      exact ⟨w, mem_exANeqAstarDom_iff.mpr ⟨hw, fun k him ↦ by
        by_contra hle; exact h2 (mem_iUnion.mpr ⟨k, not_lt.mp hle, him⟩)⟩, rfl⟩
  refine isStarlikeAtInfty_of_open_add_rhp
    (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_exANeqAstarDom
      (uhpStarKoenigs_differentiableOn.mono fun _ h ↦ h.1)
      (uhpStarKoenigs_injOn.mono fun _ h ↦ h.1)) 0 ?_ ?_
  · rw [himg]; intro ζ hζ; change 0 < ζ.re at hζ
    refine ⟨fun hm ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨_, hre, _⟩ := mem_iUnion.mp hm; linarith
    · obtain ⟨_, hre, _⟩ := mem_iUnion.mp hk; linarith
  · rw [himg]; rintro ζ ⟨h1, h2⟩ t ht; refine ⟨fun hm ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨m, hre, him⟩ := mem_iUnion.mp hm
      exact h1 (mem_iUnion.mpr ⟨m, by simp at hre; linarith, by simpa using him⟩)
    · obtain ⟨k, hre, him⟩ := mem_iUnion.mp hk
      exact h2 (mem_iUnion.mpr ⟨k, by simp at hre; linarith, by simpa using him⟩)

/-- `exANeqAstarDom` is simply connected. -/
theorem isSimplyConnected_exANeqAstarDom : IsSimplyConnected exANeqAstarDom :=
  (isSimplyConnected_and_mapsTo_of_starlike_uhpStarKoenigs (fun _ (h : _ ∈ exANeqAstarDom) ↦ h.1)
    isStarlikeAtInfty_image_uhpStarKoenigs_exANeqAstarDom).1

/-- Backward-translation absorption of `exANeqAstarDom` to `upperHalfPlaneSet`. -/
theorem iUnion_sub_nat_exANeqAstarDom :
    (⋃ n : ℕ, (fun w : ℂ ↦ w - (n : ℂ)) '' exANeqAstarDom) = upperHalfPlaneSet := by
  ext w; simp only [mem_iUnion, mem_image, mem_exANeqAstarDom_iff, mem_upperHalfPlaneSet_iff]
  refine ⟨fun ⟨n, u, ⟨hu, _⟩, hwu⟩ ↦ by rw [← hwu]; simpa using hu, fun hw ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((uhpStarKoenigs w).im / (2 * Real.pi))
  refine ⟨n, w + (n : ℂ), ⟨by simpa using hw, fun k him ↦ ?_⟩, by ring⟩
  rw [uhpStarKoenigs_add_nat n hw] at him
  have him' : (uhpStarKoenigs w).im - 2 * Real.pi * (n : ℝ) = 2 * Real.pi * ((k : ℝ) + 1 / 3) := by
    simpa [mul_assoc] using him
  have h1 : (uhpStarKoenigs w).im < 2 * Real.pi * (n : ℝ) := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hn]
  have h2 : 0 < 2 * Real.pi * ((k : ℝ) + 1 / 3) := by positivity
  linarith

/-- `uhpStarSemigroup t` maps `exANeqAstarDom` into itself for every `t ≥ 0`. -/
theorem mapsTo_uhpStarSemigroup_exANeqAstarDom {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (uhpStarSemigroup t) exANeqAstarDom exANeqAstarDom :=
  (isSimplyConnected_and_mapsTo_of_starlike_uhpStarKoenigs (fun _ (h : _ ∈ exANeqAstarDom) ↦ h.1)
    isStarlikeAtInfty_image_uhpStarKoenigs_exANeqAstarDom).2 t ht

private lemma strictMono_tanh : StrictMono Real.tanh := fun x y hxy ↦ by
  have hrewrite (u : ℝ) : Real.tanh u = 1 - 2 / (Real.exp (2 * u) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
      show Real.exp (2 * u) = Real.exp u ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]
    have hpos : 0 < Real.exp u + (Real.exp u)⁻¹ := by positivity
    have hne : Real.exp u ^ 2 + 1 ≠ 0 := by positivity
    field_simp [Real.exp_ne_zero u, hpos.ne', hne]; ring
  rw [hrewrite x, hrewrite y]
  have hdiv : 2 / (Real.exp (2 * y) + 1) < 2 / (Real.exp (2 * x) + 1) :=
    div_lt_div_of_pos_left two_pos (by positivity) (by linarith [Real.exp_lt_exp.mpr (by linarith :
      2 * x < 2 * y)])
  linarith

/-- **Example `\label{EX_A-neq-Astar}`**: a parabolic positive-step non-automorphism with
Denjoy–Wolff point `1` and Koenigs domain `exANeqAstarDom` whose `S`-map range strictly contains
its Koenigs shift semigroup. -/
theorem exists_ex_A_neq_Astar :
    ∃ φ : UnivalentSelfMap unitDisc,
      HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap ∧
      canonicalHalfPlaneSign φ = true ∧ HolSelfMap.denjoyWolffPoint φ.toHolMap = 1 ∧
      ¬ φ.IsAutomorphism ∧ koenigsDom φ = exANeqAstarDom ∧
      (∃ t₀ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ((t : ℂ) * I) ∉ koenigsShiftSemigroup φ) ∧
      (∀ t : ℝ, 0 ≤ t → ((t : ℂ) * I) ∈ Set.range (sMapParabolicPosStep φ)) ∧
      Set.range (sMapParabolicPosStep φ) ≠ koenigsShiftSemigroup φ ∧
      koenigsShiftSemigroup φ ⊂ Set.range (sMapParabolicPosStep φ) := by
  obtain ⟨φ, hpar, hphs, hsign, hdw, hdom⟩ := exists_uhp_parabolic_posStep_model
    isOpen_exANeqAstarDom isSimplyConnected_exANeqAstarDom (fun _ h ↦ h.1)
    (im_gt_one_subset_exANeqAstarDom (by simp))
    (fun w hw ↦ mem_exANeqAstarDom_iff.mpr ⟨by simpa using hw.1, fun k him ↦ by
      rw [uhpStarKoenigs_add_one hw.1] at him ⊢
      have him' : (uhpStarKoenigs w).im = 2 * Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 3) := by
        have h1 : (uhpStarKoenigs w).im - 2 * Real.pi = 2 * Real.pi * ((k : ℝ) + 1 / 3) := by
          simpa using him
        push_cast; linarith
      simpa using (mem_exANeqAstarDom_iff.mp hw).2 (k + 1) him'⟩)
    fun w hw ↦ by
      have hmem : w ∈ ⋃ n : ℕ, (fun u : ℂ ↦ u - (n : ℂ)) '' exANeqAstarDom :=
        iUnion_sub_nat_exANeqAstarDom.symm ▸ hw
      simp only [mem_iUnion, mem_image] at hmem
      obtain ⟨n, u, hu, hwu⟩ := hmem
      exact ⟨n, by rw [← hwu, sub_add_cancel]; exact hu⟩
  have hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap := fun h0 ↦
    hpar.1.positiveHyperbolicStep_or_zeroHyperbolicStep.2 ⟨hphs, h0⟩
  have hζ₀ : (2 * Real.pi / 3 : ℝ) * I ∈ uhpStarKoenigs '' upperHalfPlaneSet := by
    rw [image_uhpStarKoenigs_upperHalfPlaneSet]; intro hm
    obtain ⟨m, _, him⟩ := mem_iUnion.mp hm; simp at him
    have h1 : (m : ℝ) = 1 / 3 := by nlinarith [Real.pi_pos]
    exact (le_or_gt m 0).elim (fun h ↦ by linarith [show (m : ℝ) ≤ 0 from mod_cast h])
      fun h ↦ by linarith [show (1 : ℝ) ≤ m from mod_cast h]
  obtain ⟨w₀, hw₀_uhp, hw₀_eq⟩ := hζ₀
  have hw₀_not : w₀ ∉ exANeqAstarDom := fun hm ↦ by
    have := (mem_exANeqAstarDom_iff.mp hm).2 0 (by rw [hw₀_eq]; simp; ring)
    rw [hw₀_eq] at this; simp at this
  have hnot_aut : ¬ φ.IsAutomorphism := not_isAutomorphism_of_koenigsDom_ne_uhp hpar hphs hsign
    fun h ↦ hw₀_not (hdom ▸ h ▸ hw₀_uhp)
  have hno_small : ∃ t₀ > (0 : ℝ), ∀ t ∈ Set.Ioo (0 : ℝ) t₀,
      ((t : ℂ) * I) ∉ koenigsShiftSemigroup φ := by
    refine ⟨w₀.im, hw₀_uhp, fun t ht hmem ↦ ?_⟩
    set s : ℝ := w₀.im - t; have hs : 0 < s := sub_pos.mpr ht.2
    let w : ℂ := (w₀.re : ℂ) + (s : ℂ) * I
    have hw_add : w + (t : ℂ) * I = w₀ := Complex.ext (by simp [w]) (by simp [w, s])
    have hw_mem : w ∈ exANeqAstarDom := mem_exANeqAstarDom_iff.mpr ⟨by simpa [w] using hs,
      fun k him ↦ by
        have htan_w : Real.tan ((uhpStarKoenigs w).im / 2) = Real.tan (Real.pi / 3) := by
          rw [him, show 2 * Real.pi * ((k : ℝ) + 1 / 3) / 2 = Real.pi / 3 + (k : ℝ) * Real.pi by
            ring, Real.tan_add_nat_mul_pi]
        have htan_w0 : Real.tan ((uhpStarKoenigs ((w₀.re : ℂ) + (w₀.im : ℂ) * I)).im / 2) =
            Real.tan (Real.pi / 3) := by
          rw [show (w₀.re : ℂ) + (w₀.im : ℂ) * I = w₀ from Complex.ext (by simp) (by simp),
            hw₀_eq]; simp [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring]
        rw [tan_half_im_uhpStarKoenigs w₀.re hs] at htan_w
        rw [tan_half_im_uhpStarKoenigs w₀.re hw₀_uhp] at htan_w0
        have htan_ne : Real.tan (Real.pi / 3) ≠ 0 := by rw [Real.tan_pi_div_three]; positivity
        have hta_ne : -Real.tan (Real.pi * w₀.re) ≠ 0 := fun h0 ↦ htan_ne <| by
          rw [← htan_w0, h0, zero_mul]
        exact absurd (mul_left_cancel₀ hta_ne (htan_w.trans htan_w0.symm))
          (strictMono_tanh (by nlinarith [ht.1, Real.pi_pos])).ne⟩
    exact hw₀_not (hdom ▸ hw_add ▸ mem_koenigsShiftSemigroup_iff.mp hmem w (hdom ▸ hw_mem))
  have hrange_I : ∀ t : ℝ, 0 ≤ t → ((t : ℂ) * I) ∈ Set.range (sMapParabolicPosStep φ) := by
    intro t ht; have h2pt : 0 ≤ 2 * Real.pi * t := by positivity
    obtain ⟨ψ, _, hψ_s⟩ := exists_discCentralizer_uhpLift_and_sMap
      isHolomorphicSemigroupUHP_uhpStarSemigroup (fun _ hs _ hw ↦ uhpStarSemigroup_add_one hs hw)
      tendsto_uhpSemigroupGenerator_uhpStar hpar hpos hsign h2pt
      (hdom ▸ mapsTo_uhpStarSemigroup_exANeqAstarDom h2pt)
    refine ⟨ψ, hψ_s.trans ?_⟩; push_cast; field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero]
  obtain ⟨t₀, ht₀, hno⟩ := hno_small
  have hne_range : Set.range (sMapParabolicPosStep φ) ≠ koenigsShiftSemigroup φ := fun hEq ↦
    hno (t₀ / 2) ⟨half_pos ht₀, half_lt_self ht₀⟩ (hEq ▸ hrange_I (t₀ / 2) (half_pos ht₀).le)
  exact ⟨φ, hpar, hphs, hsign, hdw, hnot_aut, hdom, ⟨t₀, ht₀, hno⟩, hrange_I, hne_range,
    ssubset_iff_subset_ne.mpr ⟨fun b hb ↦ ⟨tMap φ hpar.1 ⟨b, hb⟩,
      sMapParabolicPosStep_tMap hpar hpos ⟨b, hb⟩⟩, hne_range.symm⟩⟩

end ExANeqAstar

/-! ### Remarks `\label{RM_examples-not-iso}` and `\label{RM_PHS-commute-with-PHS}` -/

section Remarks

private lemma upper_and_mapsTo_of_three_examples {Ω : Set ℂ}
    (hΩ : Ω = exZNonAbelianDom ∨ Ω = exAgainDom ∨ Ω = exANeqAstarDom) :
    {w : ℂ | 1 < w.im} ⊆ Ω ∧ ∀ t ≥ 0, MapsTo (uhpStarSemigroup t) Ω Ω := by
  rcases hΩ with rfl | rfl | rfl
  · exact ⟨fun _ hw ↦ mem_exZNonAbelianDom_iff.mpr ⟨zero_lt_one.trans hw, Or.inr hw⟩,
      fun _ ht ↦ mapsTo_uhpStarSemigroup_exZNonAbelianDom ht⟩
  · exact ⟨fun _ hw ↦ mem_exAgainDom_iff.mpr ⟨zero_lt_one.trans hw, fun _ _ ↦ hw⟩,
      fun _ ht ↦ mapsTo_uhpStarSemigroup_exAgainDom ht⟩
  · exact ⟨im_gt_one_subset_exANeqAstarDom, fun _ ht ↦ mapsTo_uhpStarSemigroup_exANeqAstarDom ht⟩

/-- **Remark `\label{RM_examples-not-iso}`**: in all three examples (`exZNonAbelianDom`,
`exAgainDom`, `exANeqAstarDom`), `tMap φ` is not surjective and `sMapParabolicPosStep φ` is not
injective. -/
theorem rm_examples_not_iso {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true)
    (hdom : koenigsDom φ = exZNonAbelianDom ∨ koenigsDom φ = exAgainDom ∨
      koenigsDom φ = exANeqAstarDom) :
    ¬ Function.Surjective (tMap φ hφ.1) ∧ ¬ Function.Injective (sMapParabolicPosStep φ) := by
  obtain ⟨hupper, hmaps⟩ := upper_and_mapsTo_of_three_examples hdom
  exact not_surjective_tMap_and_not_injective_sMap_of_uhpStar hφ hpos hsign hupper hmaps

/-- **Remark `\label{RM_PHS-commute-with-PHS}`**: in all three examples (`exZNonAbelianDom`,
`exAgainDom`, `exANeqAstarDom`), for every `t > 0`, the lifted centralizer element `ψ^*_t`
intertwining `uhpStarSemigroup t` exists and is parabolic of zero hyperbolic step. -/
theorem rm_phs_commute_with_phs {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true)
    (hdom : koenigsDom φ = exZNonAbelianDom ∨ koenigsDom φ = exAgainDom ∨
      koenigsDom φ = exANeqAstarDom)
    {t : ℝ} (ht : 0 < t) :
    (∃ ψ : discCentralizer φ,
      ∀ z : unitDisc, koenigsFun φ (ψ.1 z) = uhpStarSemigroup t (koenigsFun φ z)) ∧
    (∀ ψ : discCentralizer φ,
      (∀ z : unitDisc, koenigsFun φ (ψ.1 z) = uhpStarSemigroup t (koenigsFun φ z)) →
      HolSelfMap.IsParabolic ψ.1.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep ψ.1.toHolMap) := by
  obtain ⟨hupper, hmaps⟩ := upper_and_mapsTo_of_three_examples hdom
  obtain ⟨ψ, hψ_eq, -⟩ := exists_discCentralizer_uhpLift_and_sMap
    isHolomorphicSemigroupUHP_uhpStarSemigroup (fun _ hs _ hw ↦ uhpStarSemigroup_add_one hs hw)
    tendsto_uhpSemigroupGenerator_uhpStar hφ hpos hsign ht.le (hmaps t ht.le)
  exact ⟨⟨ψ, hψ_eq⟩, fun ψ' hψ' ↦ isParabolic_zeroStep_uhpStarLift hφ hpos hsign hupper ht ψ' hψ'⟩

end Remarks

end Papers.arxiv_2311_04134

end
