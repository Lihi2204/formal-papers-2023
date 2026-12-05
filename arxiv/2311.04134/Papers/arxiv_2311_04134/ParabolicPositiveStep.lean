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

public import Papers.arxiv_2311_04134.ParabolicZeroStep
public import Papers.arxiv_2311_04134.Appendix

import PaperLib.Analysis.Complex.AngularDerivative
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Centralizers of Parabolic Self-Maps of Positive Hyperbolic Step (`arXiv:2311.04134`, §7.1)

Formalizes the first half of Section 7 of Contreras--Díaz-Madrigal--
Gumenyuk (`arXiv:2311.04134`):

1. Conjugation reflection symmetry `conjUnivalentSelfMap` swapping upper and lower half-plane
   canonical Koenigs models (`canonicalHalfPlaneSign`).
2. Upper half-plane periodic descent (`exists_periodic_holomorphic_unitDisc_of_uhp`) via
   Schwarz--Pick contraction, removable singularity, and maximum modulus.
3. Cayley conjugation (`cayleyConjSelfMap`) and the single-pair simultaneous Abel factorizer
   (`exists_abel_intertwine_of_uhp_comm_shift`).
4. Simultaneous Abel linearization for abelian subsets of `discCentralizer φ`
   (`Proposition \label{PR_simultaneous-para-positive}`,
   `exists_beta_simultaneous_of_isParabolic_posStep`).
5. Periodic perturbation representation (`Proposition \label{positivo1}` /
   `\eqref{EQ_represent-P-PHS}`): `mem_discCentralizer_iff_periodic_of_isParabolic_posStep_upper`,
   uniqueness `periodic_eqOn_of_koenigsFun_comp_eq`, shared Denjoy--Wolff point
   `isParabolic_and_denjoyWolffPoint_eq_of_mem_discCentralizer_of_posStep`, and `C_A^∞(∞)` /
   parabolicity at `∞` (`periodic_inAngularClassInftyUHPInfty_and_parabolic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold UpperHalfPlane

/-! ### Part 1: Conjugation Reflection Symmetry (`z ↦ conj (φ (conj z))`) -/

section ConjugationReflection

lemma conj_mem_unitDisc_iff {z : ℂ} : starRingEnd ℂ z ∈ unitDisc ↔ z ∈ unitDisc := by
  simp only [mem_unitDisc_iff, Complex.norm_conj]

private lemma preimage_conj_unitDisc : starRingEnd ℂ ⁻¹' unitDisc = unitDisc := by
  ext z; exact conj_mem_unitDisc_iff

/-- Conjugation reflection `z ↦ conj (φ (conj z))` on `UnivalentSelfMap unitDisc`, swapping upper
and lower half-plane canonical models. -/
def conjUnivalentSelfMap (φ : UnivalentSelfMap unitDisc) : UnivalentSelfMap unitDisc :=
  UnivalentMap.mkOfMapsTo
    (g := fun z ↦ starRingEnd ℂ (φ.toComplexFun (starRingEnd ℂ z)))
    (by
      have hd : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (φ.toComplexFun (starRingEnd ℂ z)))
          (starRingEnd ℂ ⁻¹' unitDisc) :=
        differentiableOn_conj_comp_conj φ.differentiableOn_toComplexFun
      rwa [preimage_conj_unitDisc] at hd)
    (fun z hz ↦ by
      rw [conj_mem_unitDisc_iff]
      exact φ.mapsTo_toComplexFun (conj_mem_unitDisc_iff.mpr hz))
    (fun _ hz₁ _ hz₂ hEq ↦
      (starRingEnd ℂ).injective <| φ.injOn_toComplexFun (conj_mem_unitDisc_iff.mpr hz₁)
        (conj_mem_unitDisc_iff.mpr hz₂) ((starRingEnd ℂ).injective hEq))

lemma conjUnivalentSelfMap_def (φ : UnivalentSelfMap unitDisc) (z : unitDisc) :
    (conjUnivalentSelfMap φ z : ℂ) =
      starRingEnd ℂ (φ ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩ : ℂ) := by
  change starRingEnd ℂ (φ.toComplexFun (starRingEnd ℂ z.1)) = _
  exact congrArg (starRingEnd ℂ)
    (φ.toComplexFun_apply ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩)

@[simp, grind =]
lemma conjUnivalentSelfMap_apply (φ : UnivalentSelfMap unitDisc) (z : unitDisc) :
    (conjUnivalentSelfMap φ z : ℂ) =
      starRingEnd ℂ (φ ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩ : ℂ) :=
  conjUnivalentSelfMap_def φ z

lemma conjUnivalentSelfMap_toComplexFun (φ : UnivalentSelfMap unitDisc) {z : ℂ}
    (hz : z ∈ unitDisc) :
    (conjUnivalentSelfMap φ).toComplexFun z =
      starRingEnd ℂ (φ.toComplexFun (starRingEnd ℂ z)) := by
  rw [(conjUnivalentSelfMap φ).toComplexFun_apply_of_mem hz, conjUnivalentSelfMap_apply,
    φ.toComplexFun_apply_of_mem (conj_mem_unitDisc_iff.mpr hz)]

lemma conjUnivalentSelfMap_involutive : Function.Involutive conjUnivalentSelfMap := by
  intro φ; ext z; simp

@[simp, grind =]
lemma conjUnivalentSelfMap_conj (φ : UnivalentSelfMap unitDisc) :
    conjUnivalentSelfMap (conjUnivalentSelfMap φ) = φ :=
  conjUnivalentSelfMap_involutive φ

@[simp, grind =]
lemma conjUnivalentSelfMap_one : conjUnivalentSelfMap 1 = 1 := by
  ext z; simp

@[simp, grind =]
lemma conjUnivalentSelfMap_mul (φ ψ : UnivalentSelfMap unitDisc) :
    conjUnivalentSelfMap (φ * ψ) = conjUnivalentSelfMap φ * conjUnivalentSelfMap ψ := by
  ext z; simp [UnivalentSelfMap.mul_apply]

lemma conjUnivalentSelfMap_eq_one_iff {φ : UnivalentSelfMap unitDisc} :
    conjUnivalentSelfMap φ = 1 ↔ φ = 1 :=
  ⟨fun h ↦ by simpa using congrArg conjUnivalentSelfMap h, fun h ↦ h ▸ conjUnivalentSelfMap_one⟩

lemma mem_discCentralizer_conj_iff {φ ψ : UnivalentSelfMap unitDisc} :
    ψ ∈ discCentralizer φ ↔
      conjUnivalentSelfMap ψ ∈ discCentralizer (conjUnivalentSelfMap φ) := by
  simp only [mem_discCentralizer_iff, ← conjUnivalentSelfMap_mul]
  exact ⟨fun h ↦ congrArg conjUnivalentSelfMap h,
    fun h ↦ conjUnivalentSelfMap_involutive.injective h⟩

private lemma toHolMap_iterate_apply (φ : UnivalentSelfMap unitDisc) (n : ℕ) (z : unitDisc) :
    φ.toHolMap^[n] z = φ^[n] z := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

private lemma conjUnivalentSelfMap_iterate (φ : UnivalentSelfMap unitDisc) (n : ℕ)
    (z : unitDisc) :
    ((conjUnivalentSelfMap φ)^[n] z : ℂ) =
      starRingEnd ℂ (φ^[n] ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩ : ℂ) := by
  induction n generalizing z with
  | zero => simp
  | succ k ih =>
    have hpt : (⟨starRingEnd ℂ ((conjUnivalentSelfMap φ)^[k] z : ℂ),
        conj_mem_unitDisc_iff.mpr ((conjUnivalentSelfMap φ)^[k] z).2⟩ : unitDisc) =
        φ^[k] ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩ :=
      Subtype.ext <| by dsimp only; rw [ih]; simp
    rw [Function.iterate_succ_apply', conjUnivalentSelfMap_apply, hpt,
      Function.iterate_succ_apply']

private lemma isNonElliptic_conj_of {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    HolSelfMap.IsNonElliptic (conjUnivalentSelfMap φ).toHolMap := by
  rw [HolSelfMap.isNonElliptic_iff_forall_ne] at hφ ⊢
  intro z hz
  let z' : unitDisc := ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩
  refine hφ z' (Subtype.ext ?_)
  have h1 := congrArg (fun x : unitDisc ↦ (x : ℂ)) hz
  change (conjUnivalentSelfMap φ z : ℂ) = z.1 at h1
  rw [conjUnivalentSelfMap_apply] at h1
  simpa [z'] using congrArg (starRingEnd ℂ) h1

lemma isNonElliptic_conj_iff {φ : UnivalentSelfMap unitDisc} :
    HolSelfMap.IsNonElliptic (conjUnivalentSelfMap φ).toHolMap ↔
      HolSelfMap.IsNonElliptic φ.toHolMap :=
  ⟨fun h ↦ by simpa using isNonElliptic_conj_of h, isNonElliptic_conj_of⟩

lemma denjoyWolffPoint_conj_of_isNonElliptic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    HolSelfMap.denjoyWolffPoint (conjUnivalentSelfMap φ).toHolMap =
      starRingEnd ℂ (HolSelfMap.denjoyWolffPoint φ.toHolMap) := by
  let z₀ : unitDisc := ⟨0, zero_mem_unitDisc⟩
  have hz₀ : (⟨starRingEnd ℂ z₀.1, conj_mem_unitDisc_iff.mpr z₀.2⟩ : unitDisc) = z₀ :=
    Subtype.ext (by simp [z₀])
  have hconv : Tendsto (fun n : ℕ ↦ ((conjUnivalentSelfMap φ).toHolMap.toComplexFun)^[n] z₀)
      atTop (𝓝 (starRingEnd ℂ (HolSelfMap.denjoyWolffPoint φ.toHolMap))) :=
    (Complex.continuous_conj.continuousAt.tendsto.comp (hφ.tendsto_iterate z₀)).congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [HolSelfMap.iterate_toComplexFun_eq, toHolMap_iterate_apply, toHolMap_iterate_apply,
        conjUnivalentSelfMap_iterate φ n z₀, hz₀]
  exact HolSelfMap.denjoyWolffPoint_eq_of_tendsto_iterate
    (isNonElliptic_conj_of hφ).not_isEllipticAut hconv

private lemma multiplier_conj_of_isNonElliptic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsNonElliptic φ.toHolMap) :
    HolSelfMap.multiplier (conjUnivalentSelfMap φ).toHolMap =
      HolSelfMap.multiplier φ.toHolMap := by
  have hc_ne := isNonElliptic_conj_of hφ
  set τ := HolSelfMap.denjoyWolffPoint φ.toHolMap
  have hang_φ := Complex.hasAngularDerivAt_iff.mp
    (HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hφ)
  have hstolz_conj : ∀ {M : ℝ}, Tendsto (starRingEnd ℂ)
      (𝓝[Complex.stolzRegion (starRingEnd ℂ τ) M] (starRingEnd ℂ τ))
      (𝓝[Complex.stolzRegion τ M] τ) := fun {M} ↦ by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ ?_⟩
    · simpa using
        (Complex.continuous_conj.continuousAt (x := starRingEnd ℂ τ)).tendsto.mono_left
          nhdsWithin_le_nhds
    · rw [Complex.mem_stolzRegion_iff] at hz ⊢
      refine ⟨conj_mem_unitDisc_iff.mpr hz.1, ?_⟩
      rw [← Complex.norm_conj (τ - starRingEnd ℂ z), map_sub, Complex.conj_conj,
        Complex.norm_conj]
      exact hz.2
  have hlim_conj : Complex.HasNontangentialLimit
      (fun z ↦ (starRingEnd ℂ τ - (conjUnivalentSelfMap φ).toHolMap.toComplexFun z) /
        (starRingEnd ℂ τ - z))
      (starRingEnd ℂ τ) (HolSelfMap.multiplier φ.toHolMap) := by
    rw [Complex.hasNontangentialLimit_iff]
    intro M hM
    have hconj := Complex.continuous_conj.continuousAt.tendsto.comp
      ((Complex.hasNontangentialLimit_iff.mp hang_φ.2.2 M hM).comp (hstolz_conj (M := M)))
    rw [(HolSelfMap.multiplier_spec_of_isNonElliptic hφ).2.2.2] at hconj ⊢
    rw [Complex.conj_ofReal] at hconj
    refine hconj.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    dsimp only [Function.comp_apply]
    rw [← UnivalentMap.toComplexFun_def, ← UnivalentMap.toComplexFun_def,
      conjUnivalentSelfMap_toComplexFun φ (Complex.mem_stolzRegion_iff.mp hz).1]
    simp only [map_div₀, map_sub, Complex.conj_conj, τ]
  have hang_c := Complex.hasAngularDerivAt_iff.mp
    (HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hc_ne)
  rw [denjoyWolffPoint_conj_of_isNonElliptic hφ] at hang_c
  exact hang_c.2.2.unique (by simpa using hφ.norm_denjoyWolffPoint) hlim_conj

lemma isParabolic_conj_iff {φ : UnivalentSelfMap unitDisc} :
    HolSelfMap.IsParabolic (conjUnivalentSelfMap φ).toHolMap ↔
      HolSelfMap.IsParabolic φ.toHolMap := by
  have hstep : ∀ ψ : UnivalentSelfMap unitDisc, HolSelfMap.IsParabolic ψ.toHolMap →
      HolSelfMap.IsParabolic (conjUnivalentSelfMap ψ).toHolMap := fun ψ h ↦
    ⟨isNonElliptic_conj_of h.1, by rw [multiplier_conj_of_isNonElliptic h.1, h.2]⟩
  exact ⟨fun h ↦ by simpa using hstep _ h, hstep _⟩

private lemma hyperbolicDist_conj (u v : ℂ) :
    TauCeti.hyperbolicDist (starRingEnd ℂ u) (starRingEnd ℂ v) = TauCeti.hyperbolicDist u v := by
  rw [TauCeti.hyperbolicDist_def, TauCeti.hyperbolicDist_def]
  congr 1
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def, ← Complex.norm_conj]
  simp only [map_div₀, map_sub, map_one, map_mul, Complex.conj_conj]

lemma isZeroHyperbolicStep_conj_iff {φ : UnivalentSelfMap unitDisc} :
    HolSelfMap.IsZeroHyperbolicStep (conjUnivalentSelfMap φ).toHolMap ↔
      HolSelfMap.IsZeroHyperbolicStep φ.toHolMap := by
  have hstep : ∀ ψ : UnivalentSelfMap unitDisc, HolSelfMap.IsZeroHyperbolicStep ψ.toHolMap →
      HolSelfMap.IsZeroHyperbolicStep (conjUnivalentSelfMap ψ).toHolMap := fun ψ ⟨hne, h0⟩ ↦ by
    refine ⟨isNonElliptic_conj_of hne, fun z ↦ ?_⟩
    let z' : unitDisc := ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩
    have heq : (fun n : ℕ ↦ 2 * TauCeti.hyperbolicDist
        (((conjUnivalentSelfMap ψ).toHolMap^[n + 1] z : unitDisc) : ℂ)
        (((conjUnivalentSelfMap ψ).toHolMap^[n] z : unitDisc) : ℂ)) =
        (fun n : ℕ ↦ 2 * TauCeti.hyperbolicDist
          ((ψ.toHolMap^[n + 1] z' : unitDisc) : ℂ)
          ((ψ.toHolMap^[n] z' : unitDisc) : ℂ)) := funext fun n ↦ by
      simp only [toHolMap_iterate_apply, conjUnivalentSelfMap_iterate, z']
      exact congrArg (2 * ·) (hyperbolicDist_conj _ _)
    change ⨅ n : ℕ, _ = 0
    rw [heq]; exact h0 z'
  exact ⟨fun h ↦ by simpa using hstep _ h, hstep _⟩

lemma isPositiveHyperbolicStep_conj_iff {φ : UnivalentSelfMap unitDisc} :
    HolSelfMap.IsPositiveHyperbolicStep (conjUnivalentSelfMap φ).toHolMap ↔
      HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap := by
  have hstep : ∀ ψ : UnivalentSelfMap unitDisc, HolSelfMap.IsPositiveHyperbolicStep ψ.toHolMap →
      HolSelfMap.IsPositiveHyperbolicStep (conjUnivalentSelfMap ψ).toHolMap := fun ψ h ↦
    (isNonElliptic_conj_iff.mpr h.1).positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right
      fun h0 ↦ h.1.positiveHyperbolicStep_or_zeroHyperbolicStep.2
        ⟨h, isZeroHyperbolicStep_conj_iff.mp h0⟩
  exact ⟨fun h ↦ by simpa using hstep _ h, hstep _⟩

lemma canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) :
    canonicalHalfPlaneSign (conjUnivalentSelfMap φ) = true ∧
      ∀ z : unitDisc, koenigsFun (conjUnivalentSelfMap φ) z =
        starRingEnd ℂ (koenigsFun φ ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩) := by
  have hphs : HolSelfMap.IsPositiveHyperbolicStep φ.toHolMap :=
    hφ.1.positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right hpos
  have hI : canonicalModelInterval φ = Iio 0 :=
    canonicalModelInterval_eq_Iio_of_lower hφ hphs
      ((canonicalHalfPlaneSign_eq_false_iff φ).mp hsign)
  let gFun : ℂ → ℂ := fun z ↦ starRingEnd ℂ (discToComplexFun (koenigsFun φ) (starRingEnd ℂ z))
  have hg_diff : DifferentiableOn ℂ gFun unitDisc := preimage_conj_unitDisc ▸
    differentiableOn_conj_comp_conj (differentiableOn_discToComplexFun_koenigsFun φ)
  have hg_maps : MapsTo gFun unitDisc (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) := fun z hz ↦ by
    have him : (koenigsFun φ ⟨starRingEnd ℂ z, conj_mem_unitDisc_iff.mpr hz⟩).im < 0 := by
      rw [← Set.mem_Iio, ← hI]
      exact koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 _
    change 0 < (gFun z).im
    dsimp only [gFun]
    rw [Complex.conj_im, discToComplexFun_apply_of_mem _ (conj_mem_unitDisc_iff.mpr hz)]
    exact neg_pos.mpr him
  let htilde : unitDisc → horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi :=
    fun z ↦ ⟨gFun z.1, hg_maps z.2⟩
  have htilde_coe : ∀ z : unitDisc, (htilde z : ℂ) =
      starRingEnd ℂ (koenigsFun φ ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩) := fun z ↦
    congrArg (starRingEnd ℂ) (discToComplexFun_apply_of_mem _ (conj_mem_unitDisc_iff.mpr z.2))
  have hM : IsHolomorphicModel (conjUnivalentSelfMap φ)
      (horizStripOpen (Ioi (0 : ℝ)) isOpen_Ioi) htilde
      (horizStripShift (Ioi 0) isOpen_Ioi 1) := by
    refine ⟨mdifferentiable_unitDisc_mk hg_diff hg_maps, fun z₁ z₂ hEq ↦ ?_, fun z ↦ ?_, ?_⟩
    · exact Subtype.ext ((starRingEnd ℂ).injective
        (congrArg Subtype.val (koenigsFun_injective φ <| (starRingEnd ℂ).injective
          ((htilde_coe z₁).symm.trans ((congrArg Subtype.val hEq).trans (htilde_coe z₂))))))
    · apply Subtype.ext
      rw [htilde_coe, horizStripShift_apply, Complex.ofReal_one, htilde_coe]
      have hz_eq : (⟨starRingEnd ℂ (conjUnivalentSelfMap φ z : ℂ),
          conj_mem_unitDisc_iff.mpr (conjUnivalentSelfMap φ z).2⟩ : unitDisc) =
          φ ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩ :=
        Subtype.ext <| by simp [conjUnivalentSelfMap_apply]
      rw [hz_eq, koenigsFun_intertwine_of_isNonElliptic hφ.1, map_add, map_one]
    · refine eq_univ_of_forall fun w ↦ ?_
      let w' : horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) :=
        ⟨starRingEnd ℂ w.1, by
          change (starRingEnd ℂ w.1).im ∈ canonicalModelInterval φ
          rw [hI, Complex.conj_im]; exact neg_lt_zero.mpr w.2⟩
      obtain ⟨n, _, ⟨z', rfl⟩, hzn⟩ := mem_iUnion.mp
        ((isHolomorphicModel_koenigs_of_isNonElliptic hφ.1).absorb.symm ▸ mem_univ w')
      have hsymm_it : ∀ (I : Set ℝ) (hIo : IsOpen I) (k : ℕ) (x : horizStripOpen I hIo),
          (((⇑(horizStripShift I hIo 1).symm)^[k] x : horizStripOpen I hIo) : ℂ) =
            (x : ℂ) - (k : ℂ) := fun I hIo k x ↦ by
        induction k generalizing x with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', horizStripShift_symm_apply, Complex.ofReal_one, ih]
          push_cast; ring
      have hc := congrArg (fun x : horizStripOpen (canonicalModelInterval φ)
          (isOpen_canonicalModelInterval φ) ↦ (x : ℂ)) hzn
      rw [hsymm_it] at hc
      let z : unitDisc := ⟨starRingEnd ℂ z'.1, conj_mem_unitDisc_iff.mpr z'.2⟩
      refine mem_iUnion.mpr ⟨n, htilde z, ⟨z, rfl⟩, Subtype.ext ?_⟩
      rw [hsymm_it, htilde_coe, show (⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩ :
        unitDisc) = z' from Subtype.ext (Complex.conj_conj z'.1)]
      have hc' := congrArg (starRingEnd ℂ) hc
      simp only [map_sub, map_natCast, w', Complex.conj_conj] at hc'
      exact hc'
  have h0 : (htilde ⟨0, zero_mem_unitDisc⟩ : ℂ).re = 0 := by
    rw [htilde_coe, Complex.conj_re]
    simpa [map_zero] using koenigsFun_zero_re_of_isParabolic_posStep hφ hphs
  obtain ⟨hsign_c, heq_c⟩ := koenigsFun_eq_of_normalized_model_upperHalfPlane hM h0
  exact ⟨hsign_c, fun z ↦ (heq_c z).trans (htilde_coe z)⟩

end ConjugationReflection

/-! ### Part 2: Upper Half-Plane Periodic Descent (Without Valiron's Theorem) -/

section UHPPeriodicDescent

private lemma im_le_of_mapsTo_upperHalfPlaneSet_add_one {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_maps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet)
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1) :
    ∀ w ∈ upperHalfPlaneSet, w.im ≤ (g w).im := by
  intro w hw
  let f_uhp : unitDisc → ℍ := fun z ↦
    ⟨g (cayleyDiscToUHP z.1), hg_maps (cayleyDiscToUHP_mem_upperHalfPlaneSet z.2)⟩
  have hf_cm : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (UpperHalfPlane.coe ∘ f_uhp) :=
    (mdifferentiable_unitDisc_of_differentiableOn
      (hg_diff.comp differentiableOn_cayleyDiscToUHP bijOn_cayleyDiscToUHP.mapsTo)).contMDiff
  have hf_uhp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f_uhp :=
    (ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe hf_cm).mdifferentiable
      (by simp)
  have hw1 : w + 1 ∈ upperHalfPlaneSet := by simpa [mem_upperHalfPlaneSet_iff] using hw
  let z₁ : unitDisc := ⟨cayleyUHPToDisc w, cayleyUHPToDisc_mem_unitDisc hw⟩
  let z₂ : unitDisc := ⟨cayleyUHPToDisc (w + 1), cayleyUHPToDisc_mem_unitDisc hw1⟩
  have hsp := unitDisc_to_uhp_dist_le hf_uhp z₁ z₂
  have hc1 : cayleyAt 1 z₁.1 = w := cayleyDiscToUHP_cayleyUHPToDisc
    (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le)
  have hc2 : cayleyAt 1 z₂.1 = w + 1 := cayleyDiscToUHP_cayleyUHPToDisc
    (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw1).le)
  let w_uhp : ℍ := ⟨w, mem_upperHalfPlaneSet_iff.mp hw⟩
  let w1_uhp : ℍ := ⟨w + 1, mem_upperHalfPlaneSet_iff.mp hw1⟩
  let gw_uhp : ℍ := ⟨g w, mem_upperHalfPlaneSet_iff.mp (hg_maps hw)⟩
  let gw1_uhp : ℍ := ⟨g w + 1, by simpa [mem_upperHalfPlaneSet_iff] using hg_maps hw⟩
  have hdist_w : dist w_uhp w1_uhp = 2 * TauCeti.hyperbolicDist z₁.1 z₂.1 := by
    simpa [w_uhp, w1_uhp, hc1, hc2] using dist_upperHalfPlane_cayleyAt (τ := 1) norm_one z₁.2 z₂.2
  have hf1 : f_uhp z₁ = gw_uhp := UpperHalfPlane.ext (by
    change g (cayleyAt 1 z₁.1) = g w; rw [hc1])
  have hf2 : f_uhp z₂ = gw1_uhp := UpperHalfPlane.ext (by
    change g (cayleyAt 1 z₂.1) = g w + 1; rw [hc2, hg_per w hw])
  rw [hf1, hf2, ← hdist_w, UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq] at hsp
  have hgw_pos : 0 < (g w).im := hg_maps hw
  have hw_pos : 0 < w.im := hw
  simp only [gw_uhp, gw1_uhp, w_uhp, w1_uhp, dist_self_add_right, norm_one,
    UpperHalfPlane.mk_im, Complex.add_im, Complex.one_im, add_zero,
    Real.sqrt_mul_self hgw_pos.le, Real.sqrt_mul_self hw_pos.le] at hsp
  have hars : 1 / (2 * (g w).im) ≤ 1 / (2 * w.im) := Real.arsinh_le_arsinh.mp (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at hars
  linarith

private lemma tendsto_one_div_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 2)) atTop (𝓝 0) ∧
      ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 2) ∈ puncturedDisc := by
  refine ⟨?_, fun n ↦ mem_puncturedDisc_iff.mpr ⟨?_, ?_⟩⟩
  · have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; push_cast; rw [one_div]
  · rw [one_div, norm_inv,
      show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_lt_one_iff₀]
    right; linarith
  · exact div_ne_zero one_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne')

lemma eqOn_unitDisc_of_add_expTwoPiI_eq {F₁ F₂ : ℂ → ℂ}
    (hF₁_cont : ContinuousOn F₁ unitDisc) (hF₂_cont : ContinuousOn F₂ unitDisc)
    (hEq : ∀ w ∈ upperHalfPlaneSet, w + F₁ (expTwoPiI w) = w + F₂ (expTwoPiI w)) :
    Set.EqOn F₁ F₂ unitDisc := by
  have hpunc : Set.EqOn F₁ F₂ puncturedDisc := fun ζ hζ ↦ by
    rw [← image_expTwoPiI_upperHalfPlaneSet] at hζ
    obtain ⟨w, hw, rfl⟩ := hζ
    exact add_left_cancel (hEq w hw)
  intro ζ hζ
  rcases eq_or_ne ζ 0 with rfl | hne
  · obtain ⟨hu_lim, hu_punc⟩ := tendsto_one_div_add_two
    have h1 := (hF₁_cont.continuousAt (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)).tendsto.comp
      hu_lim
    have h2 := (hF₂_cont.continuousAt (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)).tendsto.comp
      hu_lim
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hpunc (hu_punc n)).symm)
  · exact hpunc ⟨hζ, hne⟩

/-- Upper half-plane periodic descent (Proposition `\label{positivo1}`, without Valiron's
theorem): any holomorphic `g : ℍ → ℍ` satisfying `g (w + 1) = g w + 1` has the form
`g w = w + F (expTwoPiI w)` for a unique holomorphic `F : 𝔻 → ℂ` with `0 ≤ (F ζ).im`, and either
`F` is a real constant or `0 < (F ζ).im` everywhere on `𝔻`. -/
theorem exists_periodic_holomorphic_unitDisc_of_uhp {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_maps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet)
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F unitDisc ∧ (∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im) ∧
      (∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w)) ∧
      ((∃ r : ℝ, ∀ ζ ∈ unitDisc, F ζ = r) ∨ ∀ ζ ∈ unitDisc, 0 < (F ζ).im) := by
  obtain ⟨-, -, F₀, hF₀_diff, hF₀_eq, -⟩ := exists_holomorphic_comp_expTwoPiI_of_periodic
    isOpen_upperHalfPlaneSet isConnected_upperHalfPlaneSet shift_image_upperHalfPlaneSet
    (hg_diff.sub differentiableOn_id) fun w hw ↦ by dsimp; rw [hg_per w hw]; ring
  rw [image_expTwoPiI_upperHalfPlaneSet] at hF₀_diff
  have hF₀_im : ∀ ζ ∈ puncturedDisc, 0 ≤ (F₀ ζ).im := fun ζ hζ ↦ by
    rw [← image_expTwoPiI_upperHalfPlaneSet] at hζ
    obtain ⟨w, hw, rfl⟩ := hζ
    rw [← hF₀_eq w hw]
    exact sub_nonneg.mpr (im_le_of_mapsTo_upperHalfPlaneSet_add_one hg_diff hg_maps hg_per w hw)
  let G : ℂ → ℂ := cayleyUHPToDisc ∘ F₀
  have hG_diff : DifferentiableOn ℂ G (unitDisc \ {0}) := by
    rw [← puncturedDisc_eq_unitDisc_sdiff]
    exact TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.comp hF₀_diff hF₀_im
  have hG_norm : ∀ ζ ∈ puncturedDisc, ‖G ζ‖ ≤ 1 := fun ζ hζ ↦ by
    have hden := TauCeti.add_I_ne_zero_of_im_nonneg (hF₀_im ζ hζ)
    dsimp only [G, Function.comp_apply]
    rw [cayleyUHPToDisc_def]
    dsimp only
    rw [norm_div, div_le_one (norm_pos_iff.mpr hden), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, I_re, I_im, sub_zero, add_zero]
    nlinarith [hF₀_im ζ hζ]
  have hG_bdd : BddAbove (norm ∘ G '' (unitDisc \ {0})) := ⟨1, by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← puncturedDisc_eq_unitDisc_sdiff] at hζ
    exact hG_norm ζ hζ⟩
  let G₁ : ℂ → ℂ := Function.update G 0 ((𝓝[≠] (0 : ℂ)).limUnder G)
  have hG₁_diff : DifferentiableOn ℂ G₁ unitDisc :=
    Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_unitDisc.mem_nhds zero_mem_unitDisc) hG_diff hG_bdd
  have hG₁_punc : ∀ ζ ∈ puncturedDisc, G₁ ζ = G ζ := fun ζ hζ ↦
    Function.update_of_ne (mem_puncturedDisc_iff.mp hζ).2 _ G
  have hG₁_norm : ∀ ζ ∈ unitDisc, ‖G₁ ζ‖ ≤ 1 := fun ζ hζ ↦ by
    rcases eq_or_ne ζ 0 with rfl | hne
    · obtain ⟨hu_lim, hu_punc⟩ := tendsto_one_div_add_two
      have hcont : ContinuousAt G₁ 0 :=
        hG₁_diff.continuousOn.continuousAt (isOpen_unitDisc.mem_nhds zero_mem_unitDisc)
      exact le_of_tendsto (hcont.norm.tendsto.comp hu_lim)
        (Eventually.of_forall fun n ↦ by
          rw [Function.comp_apply, hG₁_punc _ (hu_punc n)]
          exact hG_norm _ (hu_punc n))
    · rw [hG₁_punc ζ ⟨hζ, hne⟩]; exact hG_norm ζ ⟨hζ, hne⟩
  have hG₁_ne_one : ∀ ζ ∈ unitDisc, G₁ ζ ≠ 1 := by
    have hpunc_ne : ∀ ζ ∈ puncturedDisc, G₁ ζ ≠ 1 := fun ζ hζ ↦ by
      rw [hG₁_punc ζ hζ]
      exact cayleyUHPToDisc_ne_one (TauCeti.add_I_ne_zero_of_im_nonneg (hF₀_im ζ hζ))
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | hne
    · intro h0
      have hmax : IsMaxOn (norm ∘ G₁) unitDisc 0 := fun w hw ↦ by
        change ‖G₁ w‖ ≤ ‖G₁ 0‖; rw [h0, norm_one]; exact hG₁_norm w hw
      have hhalf : (1 / 2 : ℂ) ∈ puncturedDisc :=
        mem_puncturedDisc_iff.mpr ⟨by norm_num, by norm_num⟩
      have hEq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
        convex_unitDisc.isPreconnected isOpen_unitDisc hG₁_diff zero_mem_unitDisc hmax
        (puncturedDisc_subset_unitDisc hhalf)
      dsimp only [Function.const_apply] at hEq
      rw [h0] at hEq
      exact hpunc_ne (1 / 2) hhalf hEq
    · exact hpunc_ne ζ ⟨hζ, hne⟩
  let F : ℂ → ℂ := cayleyDiscToUHP ∘ G₁
  have hF_diff : DifferentiableOn ℂ F unitDisc :=
    ((differentiableOn_const I).mul ((differentiableOn_const 1).add hG₁_diff)).div
      ((differentiableOn_const 1).sub hG₁_diff) fun ζ hζ hsub ↦
      hG₁_ne_one ζ hζ (sub_eq_zero.mp hsub).symm
  have hF_im : ∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im := fun ζ hζ ↦ by
    dsimp only [F, Function.comp_apply]; rw [im_cayleyDiscToUHP]
    exact div_nonneg (by nlinarith [norm_nonneg (G₁ ζ), hG₁_norm ζ hζ]) (sq_nonneg _)
  have hF_eq : ∀ w ∈ upperHalfPlaneSet, g w = w + F (expTwoPiI w) := fun w hw ↦ by
    have hexp : expTwoPiI w ∈ puncturedDisc := expTwoPiI_mem_puncturedDisc_iff.mpr hw
    dsimp only [F, Function.comp_apply]; rw [hG₁_punc _ hexp]
    dsimp only [G, Function.comp_apply]
    rw [cayleyDiscToUHP_cayleyUHPToDisc (TauCeti.add_I_ne_zero_of_im_nonneg (hF₀_im _ hexp)),
      ← hF₀_eq w hw]
    dsimp; ring
  refine ⟨F, hF_diff, hF_im, hF_eq, ?_⟩
  by_cases hlt : ∀ ζ ∈ unitDisc, ‖G₁ ζ‖ < 1
  · refine Or.inr fun ζ hζ ↦ ?_
    dsimp only [F, Function.comp_apply]; rw [im_cayleyDiscToUHP]
    exact div_pos (by nlinarith [norm_nonneg (G₁ ζ), hlt ζ hζ])
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hG₁_ne_one ζ hζ).symm)) 2)
  · push Not at hlt
    obtain ⟨ζ₀, hζ₀, hle⟩ := hlt
    have hnorm1 : ‖G₁ ζ₀‖ = 1 := le_antisymm (hG₁_norm ζ₀ hζ₀) hle
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      convex_unitDisc.isPreconnected isOpen_unitDisc hG₁_diff hζ₀
      fun ζ hζ ↦ by change ‖G₁ ζ‖ ≤ ‖G₁ ζ₀‖; rw [hnorm1]; exact hG₁_norm ζ hζ
    refine Or.inl ⟨(F ζ₀).re, fun ζ hζ ↦ ?_⟩
    have hEq : F ζ = F ζ₀ := congrArg cayleyDiscToUHP (hconst hζ)
    rw [hEq]
    exact Complex.ext rfl (by
      dsimp only [F, Function.comp_apply]; rw [im_cayleyDiscToUHP, hnorm1]; simp)

end UHPPeriodicDescent

/-! ### Part 3: Cayley Conjugate and Single-Pair Simultaneous Abel Factorizer -/

section SinglePairAbel

/-- Cayley conjugate `cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP` as a univalent self-map of
`unitDisc`. -/
def cayleyConjSelfMap {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_maps : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet) :
    UnivalentSelfMap unitDisc :=
  UnivalentMap.mkOfMapsTo (g := cayleyUHPToDisc ∘ g ∘ cayleyDiscToUHP)
    (differentiableOn_cayleyUHPToDisc.comp
      (hg_diff.comp differentiableOn_cayleyDiscToUHP bijOn_cayleyDiscToUHP.mapsTo)
      fun _ hz ↦ hg_maps (bijOn_cayleyDiscToUHP.mapsTo hz))
    (fun _ hz ↦ cayleyUHPToDisc_mem_unitDisc
      (hg_maps (cayleyDiscToUHP_mem_upperHalfPlaneSet hz)))
    (fun _ hz₁ _ hz₂ hEq ↦ bijOn_cayleyDiscToUHP.injOn hz₁ hz₂ <| hg_inj
      (cayleyDiscToUHP_mem_upperHalfPlaneSet hz₁)
      (cayleyDiscToUHP_mem_upperHalfPlaneSet hz₂) <| bijOn_cayleyUHPToDisc.injOn
      (hg_maps (cayleyDiscToUHP_mem_upperHalfPlaneSet hz₁))
      (hg_maps (cayleyDiscToUHP_mem_upperHalfPlaneSet hz₂)) hEq)

lemma cayleyConjSelfMap_def {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_maps : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet) (z : unitDisc) :
    (cayleyConjSelfMap hg_diff hg_inj hg_maps z : ℂ) =
      cayleyUHPToDisc (g (cayleyDiscToUHP z.1)) :=
  UnivalentMap.coe_mkOfMapsTo _ _ _ z

@[simp, grind =]
lemma cayleyConjSelfMap_apply {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_maps : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet) (z : unitDisc) :
    (cayleyConjSelfMap hg_diff hg_inj hg_maps z : ℂ) =
      cayleyUHPToDisc (g (cayleyDiscToUHP z.1)) :=
  cayleyConjSelfMap_def hg_diff hg_inj hg_maps z

lemma cayleyConjSelfMap_toComplexFun {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_maps : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet) {z : ℂ} (hz : z ∈ unitDisc) :
    (cayleyConjSelfMap hg_diff hg_inj hg_maps).toComplexFun z =
      cayleyUHPToDisc (g (cayleyDiscToUHP z)) := by
  rw [(cayleyConjSelfMap hg_diff hg_inj hg_maps).toComplexFun_apply_of_mem hz,
    cayleyConjSelfMap_apply]

lemma cayleyDiscToUHP_cayleyConjSelfMap {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_maps : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet) (z : unitDisc) :
    cayleyDiscToUHP (cayleyConjSelfMap hg_diff hg_inj hg_maps z : ℂ) =
      g (cayleyDiscToUHP z.1) := by
  rw [cayleyConjSelfMap_apply]
  exact cayleyDiscToUHP_cayleyUHPToDisc
    (TauCeti.add_I_ne_zero_of_im_nonneg (hg_maps (cayleyDiscToUHP_mem_upperHalfPlaneSet z.2)).le)

lemma cayleyConjSelfMap_eq_one_iff {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_maps : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet) :
    cayleyConjSelfMap hg_diff hg_inj hg_maps = 1 ↔
      ∀ w ∈ upperHalfPlaneSet, g w = w := by
  constructor
  · intro h1 w hw
    let z : unitDisc := ⟨cayleyUHPToDisc w, cayleyUHPToDisc_mem_unitDisc hw⟩
    have hz := congrArg (fun x : unitDisc ↦ cayleyDiscToUHP x.1) (DFunLike.congr_fun h1 z)
    rw [cayleyDiscToUHP_cayleyConjSelfMap, UnivalentSelfMap.one_apply] at hz
    simpa [z, cayleyDiscToUHP_cayleyUHPToDisc
      (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw).le)] using hz
  · intro hg
    ext z
    rw [cayleyConjSelfMap_apply, UnivalentSelfMap.one_apply,
      hg _ (cayleyDiscToUHP_mem_upperHalfPlaneSet z.2),
      cayleyUHPToDisc_cayleyDiscToUHP (fun h ↦
        (mem_unitDisc_iff.mp z.2).ne (by rw [h, norm_one]))]

private def opensUnivEquivℂ (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) = univ) :
    U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ where
  toFun := Subtype.val
  invFun w := ⟨w, by change w ∈ (U : Set ℂ); rw [hU]; exact mem_univ w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := MDifferentiable.contMDiff (mdifferentiable_subtype_val_opens _)
  contMDiff_invFun := (contMDiff_subtypeVal_opens_comp_iff _ _ ω).mp contMDiff_id

private lemma expTwoPiI_nsmul (n : ℕ) (c : ℂ) :
    expTwoPiI ((n : ℂ) * c) = expTwoPiI c ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, expTwoPiI_add, ih, pow_succ, mul_comm]

private lemma add_int_eq_of_add_one_uhp {g : ℂ → ℂ}
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1)
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) (k : ℤ) : g (w + k) = g w + k := by
  have hU : ∀ u ∈ upperHalfPlaneSet, ∀ m : ℤ, u + m ∈ upperHalfPlaneSet := fun u hu m ↦ by
    simpa [mem_upperHalfPlaneSet_iff] using hu
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show w + ((i : ℂ) + 1) = (w + (i : ℂ)) + 1 by ring, hg_per _ (by simpa using hU w hw i),
      ih]; ring
  | pred i ih =>
    push_cast at ih ⊢
    have hstep := hg_per (w + (-(i : ℂ) - 1))
      (by simpa [Int.cast_sub, Int.cast_neg] using hU w hw (-(i : ℤ) - 1))
    rw [show w + (-(i : ℂ) - 1) + 1 = w + -(i : ℂ) by ring, ih] at hstep
    linear_combination -hstep

/-- **Single-Pair Simultaneous Abel Factorizer**: any univalent holomorphic `g : ℍ → ℍ`
commuting with `w ↦ w + 1` is either a real horizontal shift `w ↦ w + r` or intertwines
with a univalent periodic `F : ℍ → ℂ` (`F (w + 1) = F w + 1`, `F (g w) = F w + c`, `c ≠ 0`)
making the Cayley conjugate of `g` parabolic of zero hyperbolic step with Koenigs map
`c⁻¹ * (F ∘ cayleyDiscToUHP - F i)`. -/
theorem exists_abel_intertwine_of_uhp_comm_shift {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g upperHalfPlaneSet)
    (hg_inj : Set.InjOn g upperHalfPlaneSet)
    (hg_maps : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet)
    (hg_per : ∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1) :
    (∃ r : ℝ, ∀ w ∈ upperHalfPlaneSet, g w = w + r) ∨
      ∃ (F : ℂ → ℂ) (c : ℂ), c ≠ 0 ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
        Set.InjOn F upperHalfPlaneSet ∧ (∀ w ∈ upperHalfPlaneSet, F (w + 1) = F w + 1) ∧
        (∀ w ∈ upperHalfPlaneSet, F (g w) = F w + c) ∧
        let G := cayleyConjSelfMap hg_diff hg_inj hg_maps
        HolSelfMap.IsParabolic G.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep G.toHolMap ∧
        ∀ z : unitDisc, koenigsFun G z =
          c⁻¹ * (F (cayleyDiscToUHP z.1) - F (cayleyDiscToUHP 0)) := by
  obtain ⟨f, hf_diff, hf_inj, hf0, hf_eq, -, hf_d0, -⟩ :=
    exists_univalent_unitDisc_comp_expTwoPiI hg_diff hg_inj hg_per
  have hf_maps : MapsTo f unitDisc unitDisc := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hne
    · simp [hf0]
    · have hpunc : z ∈ puncturedDisc := ⟨hz, hne⟩
      rw [← image_expTwoPiI_upperHalfPlaneSet] at hpunc
      obtain ⟨w, hw, rfl⟩ := hpunc
      rw [← hf_eq w hw]
      exact expTwoPiI_mem_unitDisc_iff.mpr (hg_maps hw)
  have hf_cb : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) 1) := by
    rw [hf0]; exact hf_maps.mono_right ball_subset_closedBall
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rcases lt_or_eq_of_le (Complex.norm_deriv_le_one_of_mapsTo_ball hf_diff hf_cb one_pos) with
      hlt | heq
  · right
    set lam : ℂ := deriv f 0
    let fSelf : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo hf_diff hf_maps hf_inj
    have hfSelf_toComplex : Set.EqOn fSelf.toHolMap.toComplexFun f unitDisc := fun z hz ↦ by
      rw [HolMap.toComplexFun_apply_of_mem _ hz]; rfl
    have hfSelf_zero : fSelf ⟨0, zero_mem_unitDisc⟩ = ⟨0, zero_mem_unitDisc⟩ := Subtype.ext hf0
    have hell : HolSelfMap.IsElliptic fSelf.toHolMap :=
      HolSelfMap.isElliptic_iff_exists_fixedPt.mpr ⟨⟨0, zero_mem_unitDisc⟩, hfSelf_zero⟩
    have hfSelf_deriv0 : deriv fSelf.toHolMap.toComplexFun 0 = lam :=
      (eventuallyEq_iff_exists_mem.mpr ⟨unitDisc, isOpen_unitDisc.mem_nhds zero_mem_unitDisc,
        fun z hz ↦ hfSelf_toComplex hz⟩).deriv_eq
    have hfSelf_ne : fSelf.toHolMap ≠ 1 := fun h1 ↦ by
      have hid : (1 : HolSelfMap unitDisc).toComplexFun =ᶠ[𝓝 0] id :=
        eventuallyEq_iff_exists_mem.mpr ⟨unitDisc, isOpen_unitDisc.mem_nhds zero_mem_unitDisc,
          fun z hz ↦ (1 : HolSelfMap unitDisc).toComplexFun_apply_of_mem hz⟩
      have hdrv : (1 : ℂ) = lam := by
        simpa [h1, hid.deriv_eq, deriv_id] using hfSelf_deriv0
      rw [← hdrv, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hnot : ¬ HolSelfMap.IsEllipticAut fSelf.toHolMap := fun haut ↦ by
      have hdw := HolSelfMap.denjoyWolffPoint_eq_of_isEllipticAut haut hfSelf_ne hfSelf_zero
      have hmult : HolSelfMap.multiplier fSelf.toHolMap = lam := by
        rw [HolSelfMap.multiplier_eq_deriv_of_isElliptic hell hfSelf_ne, hdw, hfSelf_deriv0]
      have hnorm1 := (norm_multiplier_eq_one_and_ne_one_of_isEllipticAut haut
        (UnivalentSelfMap.toHolMap_ne_one_iff.mp hfSelf_ne)).1
      rw [hmult] at hnorm1; linarith
    have hdw0 : HolSelfMap.denjoyWolffPoint fSelf.toHolMap = 0 :=
      HolSelfMap.denjoyWolffPoint_eq_of_tendsto_iterate hnot (z := ⟨0, zero_mem_unitDisc⟩)
        (tendsto_const_nhds.congr fun n ↦ by
          rw [HolSelfMap.iterate_toComplexFun_eq,
            Function.IsFixedPt.iterate (show fSelf.toHolMap ⟨0, zero_mem_unitDisc⟩ =
              ⟨0, zero_mem_unitDisc⟩ from hfSelf_zero) n])
    have hmult : HolSelfMap.multiplier fSelf.toHolMap = lam := by
      rw [HolSelfMap.multiplier_eq_deriv_of_isElliptic hell hfSelf_ne, hdw0, hfSelf_deriv0]
    obtain ⟨h₀, hM₀⟩ := (isElliptic_not_aut_iff_exists_model_complex hf_d0 hlt).mp
      ⟨hell, hnot, hmult⟩
    have hh₀_0 : h₀ ⟨0, zero_mem_unitDisc⟩ = 0 := by
      have h1 := hM₀.intertwine ⟨0, zero_mem_unitDisc⟩
      rw [hfSelf_zero, complexAffineBiholomorph_apply, add_zero] at h1
      have hne1 : 1 - lam ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      exact mul_left_cancel₀ hne1 (by linear_combination h1)
    let h₀c : ℂ → ℂ := discToComplexFun h₀
    have hh₀c_diff : DifferentiableOn ℂ h₀c unitDisc :=
      differentiableOn_discToComplexFun_of_mdifferentiable hM₀.mdifferentiable_h
    have hh₀c_inj : Set.InjOn h₀c unitDisc := fun z₁ hz₁ z₂ hz₂ hEq ↦ by
      dsimp only [h₀c] at hEq
      rw [discToComplexFun_apply_of_mem _ hz₁, discToComplexFun_apply_of_mem _ hz₂] at hEq
      exact congrArg Subtype.val (hM₀.injective_h hEq)
    have hh₀c_0 : h₀c 0 = 0 := by
      dsimp only [h₀c]; rw [discToComplexFun_apply_of_mem _ zero_mem_unitDisc]; exact hh₀_0
    have hh₀c_inter : ∀ z ∈ unitDisc, h₀c (f z) = lam * h₀c z := fun z hz ↦ by
      have hfz : f z = (fSelf ⟨z, hz⟩ : ℂ) := by
        rw [← hfSelf_toComplex hz, HolMap.toComplexFun_apply_of_mem _ hz]; rfl
      dsimp only [h₀c]
      rw [hfz, discToComplexFun_apply, discToComplexFun_apply_of_mem _ hz, hM₀.intertwine,
        complexAffineBiholomorph_apply, add_zero]
    obtain ⟨F, hF_diff, hF_inj, hF_per, hF_eq, -⟩ :=
      exists_univalent_upperHalfPlane_periodic_of_unitDisc hh₀c_diff hh₀c_inj hh₀c_0
    let c₀ : ℂ := Complex.log lam / (2 * Real.pi * Complex.I)
    have hexp_c₀ : expTwoPiI c₀ = lam := by
      rw [expTwoPiI_apply, show 2 * (Real.pi : ℂ) * Complex.I * c₀ = Complex.log lam by
        dsimp only [c₀]; field_simp [h2piI], Complex.exp_log hf_d0]
    obtain ⟨k, hk⟩ := exists_int_add_eqOn_upperHalfPlaneSet_of_expTwoPiI_eq
      (f := fun z ↦ lam * h₀c z) (F₁ := fun w ↦ F (g w)) (F₂ := fun w ↦ F w + c₀)
      (hF_diff.continuousOn.comp hg_diff.continuousOn hg_maps)
      (hF_diff.continuousOn.add continuousOn_const)
      (fun w hw ↦ by
        rw [← hh₀c_inter _ (expTwoPiI_mem_unitDisc_iff.mpr hw), ← hf_eq w hw,
          hF_eq (g w) (hg_maps hw)])
      (fun w hw ↦ by rw [expTwoPiI_add, hF_eq w hw, hexp_c₀, mul_comm])
    let c : ℂ := c₀ + k
    have hc_ne : c ≠ 0 := fun hc0 ↦ by
      have h1 : lam = 1 := by
        rw [← hexp_c₀, ← expTwoPiI_add_int c₀ k, show c₀ + k = c from rfl, hc0, expTwoPiI_zero]
      rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hc_eq : ∀ w ∈ upperHalfPlaneSet, F (g w) = F w + c := fun w hw ↦ by
      have hk' : F (g w) = F w + c₀ + k := hk w hw
      rw [hk']; dsimp only [c]; ring
    let G := cayleyConjSelfMap hg_diff hg_inj hg_maps
    let h : unitDisc → ℂ := fun z ↦ c⁻¹ * (F (cayleyDiscToUHP z.1) - F (cayleyDiscToUHP 0))
    have hh_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h :=
      mdifferentiable_unitDisc_of_differentiableOn <| (differentiableOn_const _).mul
        ((hF_diff.comp differentiableOn_cayleyDiscToUHP bijOn_cayleyDiscToUHP.mapsTo).sub
          (differentiableOn_const _))
    have hh_inj : Function.Injective h := fun z₁ z₂ hEq ↦ Subtype.ext <|
      bijOn_cayleyDiscToUHP.injOn z₁.2 z₂.2 <| hF_inj (cayleyDiscToUHP_mem_upperHalfPlaneSet z₁.2)
        (cayleyDiscToUHP_mem_upperHalfPlaneSet z₂.2)
        (sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero hc_ne) hEq))
    have hh_inter : ∀ z : unitDisc, h (G z) = h z + 1 := fun z ↦ by
      dsimp only [h]
      rw [cayleyDiscToUHP_cayleyConjSelfMap, hc_eq _ (cayleyDiscToUHP_mem_upperHalfPlaneSet z.2)]
      field_simp [hc_ne]; ring
    have hh_0 : h ⟨0, zero_mem_unitDisc⟩ = 0 := by simp [h]
    have hspan_univ : abelSpan h 1 = univ := by
      refine eq_univ_of_forall fun ζ ↦ ?_
      let u : ℂ := c * ζ + F (cayleyDiscToUHP 0)
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hM₀.isOpen_range_h 0
        ⟨⟨0, zero_mem_unitDisc⟩, hh₀_0⟩
      have hlim_n : Tendsto (fun n : ℕ ↦ ‖lam‖ ^ n * ‖expTwoPiI u‖) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlt).mul_const
          ‖expTwoPiI u‖
      obtain ⟨n, hn⟩ := (hlim_n.eventually (gt_mem_nhds hε)).exists
      obtain ⟨zd, hzd_eq⟩ := hball (by simpa [Metric.mem_ball, dist_zero_right, norm_mul,
        norm_pow] using hn : lam ^ n * expTwoPiI u ∈ ball (0 : ℂ) ε)
      have hzd0 : zd ≠ ⟨0, zero_mem_unitDisc⟩ := fun h0 ↦ by
        rw [h0, hh₀_0] at hzd_eq
        exact mul_ne_zero (pow_ne_zero n hf_d0) (expTwoPiI_ne_zero u) hzd_eq.symm
      have hzd_punc : zd.1 ∈ puncturedDisc := ⟨zd.2, fun h0 ↦ hzd0 (Subtype.ext h0)⟩
      rw [← image_expTwoPiI_upperHalfPlaneSet] at hzd_punc
      obtain ⟨w₀, hw₀, hw₀_eq⟩ := hzd_punc
      have hexp_eq : expTwoPiI (F w₀ - (n : ℂ) * c) = expTwoPiI u := by
        rw [expTwoPiI_sub, ← hF_eq w₀ hw₀, expTwoPiI_nsmul,
          show expTwoPiI c = lam by dsimp only [c]; rw [expTwoPiI_add_int, hexp_c₀],
          show h₀c (expTwoPiI w₀) = h₀ zd by
            dsimp only [h₀c]; rw [hw₀_eq, discToComplexFun_apply],
          hzd_eq, mul_div_cancel_left₀ _ (pow_ne_zero n hf_d0)]
      obtain ⟨m, hm⟩ := expTwoPiI_eq_iff.mp hexp_eq.symm
      have hwm : w₀ + m ∈ upperHalfPlaneSet := by simpa [mem_upperHalfPlaneSet_iff] using hw₀
      let z : unitDisc := ⟨cayleyUHPToDisc (w₀ + m), cayleyUHPToDisc_mem_unitDisc hwm⟩
      refine mem_abelSpan_iff.mpr ⟨n, z, ?_⟩
      dsimp only [h]
      rw [cayleyDiscToUHP_cayleyUHPToDisc
          (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hwm).le),
        add_int_eq_of_add_one_uhp hF_per hw₀ m, mul_one,
        show F w₀ + m - F (cayleyDiscToUHP 0) = u + (n : ℂ) * c - F (cayleyDiscToUHP 0) by
          linear_combination -hm]
      dsimp only [u]; field_simp [hc_ne]; ring
    have hG_ne := isNonElliptic_of_intertwine_add one_ne_zero hh_inter
    obtain ⟨hG_par, hG_zs⟩ :=
      (abelSpan_eq_univ_iff_isParabolic_zeroStep hG_ne hh_mdiff hh_inj hh_inter).mpr hspan_univ
    let e := opensUnivEquivℂ (abelSpanOpen hh_mdiff hh_inj 1) hspan_univ
    have hα : (e.symm.trans (abelSpan_biholomorph_shift hh_mdiff hh_inj hh_inter)).trans e =
        complexShiftBiholomorph 1 := by
      ext w
      change ((abelSpan_biholomorph_shift hh_mdiff hh_inj hh_inter (e.symm w) : ℂ)) =
        complexShiftBiholomorph 1 w
      rw [abelSpan_biholomorph_shift_apply, complexShiftBiholomorph_apply]; rfl
    exact ⟨F, c, hc_ne, hF_diff, hF_inj, hF_per, hc_eq, hG_par, hG_zs,
      koenigsFun_eq_of_normalized_model_complex_parabolic
        (hα ▸ (isHolomorphicModel_abelSpan hh_mdiff hh_inj hh_inter).transfer e) hh_0⟩
  · left
    have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf_diff hf_cb
      zero_mem_unitDisc (by simpa [dslope_same] using heq)
    have hf_lin : ∀ z ∈ unitDisc, f z = deriv f 0 * z := fun z hz ↦ by
      have h1 := haff hz; dsimp only at h1
      rw [hf0, zero_add, sub_zero, dslope_same, smul_eq_mul, mul_comm] at h1; exact h1
    let c₀ : ℂ := Complex.log (deriv f 0) / (2 * Real.pi * Complex.I)
    have hexp_c₀ : expTwoPiI c₀ = deriv f 0 := by
      rw [expTwoPiI_apply, show 2 * (Real.pi : ℂ) * Complex.I * c₀ = Complex.log (deriv f 0) by
        dsimp only [c₀]; field_simp [h2piI], Complex.exp_log hf_d0]
    obtain ⟨k, hk⟩ := exists_int_add_eqOn_upperHalfPlaneSet_of_expTwoPiI_eq
      (f := f) (F₁ := g) (F₂ := fun w ↦ w + c₀)
      hg_diff.continuousOn (continuousOn_id.add continuousOn_const)
      (fun w hw ↦ (hf_eq w hw).symm)
      (fun w hw ↦ by
        rw [hf_lin _ (expTwoPiI_mem_unitDisc_iff.mpr hw), ← hexp_c₀, ← expTwoPiI_add,
          add_comm c₀])
    let c : ℂ := c₀ + k
    have hexp_c_norm : ‖expTwoPiI c‖ = 1 := by
      dsimp only [c]; rw [expTwoPiI_add_int, hexp_c₀, heq]
    rw [norm_expTwoPiI, Real.exp_eq_one_iff] at hexp_c_norm
    have hc_im : c.im = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hexp_c_norm)).resolve_left
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine ⟨c.re, fun w hw ↦ ?_⟩
    have hk' : g w = w + c₀ + k := hk w hw
    rw [hk', show w + c₀ + k = w + c from by dsimp only [c]; ring]
    exact congrArg (w + ·) (Complex.ext rfl hc_im)

end SinglePairAbel

/-! ### Part 4: Simultaneous Abel Linearization (`PR_simultaneous-para-positive`) -/

section SimultaneousAbel

private lemma canonicalModelInterval_eq_Ioi_of_sign_true {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) : canonicalModelInterval φ = Ioi 0 :=
  canonicalModelInterval_eq_Ioi_of_upper hφ
    (hφ.1.positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right hpos)
    ((canonicalHalfPlaneSign_eq_true_iff φ).mp hsign)

private lemma canonicalModelInterval_eq_Iio_of_sign_false {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = false) : canonicalModelInterval φ = Iio 0 :=
  canonicalModelInterval_eq_Iio_of_lower hφ
    (hφ.1.positiveHyperbolicStep_or_zeroHyperbolicStep.1.resolve_right hpos)
    ((canonicalHalfPlaneSign_eq_false_iff φ).mp hsign)

private lemma koenigsDom_subset_upperHalfPlaneSet_of_sign_true {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) : koenigsDom φ ⊆ upperHalfPlaneSet := by
  have hsub := koenigsDom_subset_horizStrip hφ.1
  rwa [canonicalModelInterval_eq_Ioi_of_sign_true hφ hpos hsign] at hsub

private lemma coe_horizStripOpen_canonical_of_sign_true {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) :
    (horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) : Set ℂ) =
      upperHalfPlaneSet := by
  rw [coe_horizStripOpen, canonicalModelInterval_eq_Ioi_of_sign_true hφ hpos hsign]; rfl

private lemma mem_horizStripOpen_canonical_iff_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {w : ℂ} :
    w ∈ horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ) ↔
      w ∈ upperHalfPlaneSet := by
  rw [← SetLike.mem_coe, coe_horizStripOpen_canonical_of_sign_true hφ hpos hsign]

/-- Extract the upper half-plane map `g : ℍ → ℍ` commuting with `w ↦ w + 1` and preserving
`koenigsDom φ` for any `ψ ∈ discCentralizer φ` when `canonicalHalfPlaneSign φ = true`. -/
lemma exists_uhp_map_of_mem_discCentralizer_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g upperHalfPlaneSet ∧ Set.InjOn g upperHalfPlaneSet ∧
      Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet ∧
      (∀ w ∈ upperHalfPlaneSet, g (w + 1) = g w + 1) ∧
      Set.MapsTo g (koenigsDom φ) (koenigsDom φ) ∧
      ∀ z : unitDisc, koenigsFun φ (ψ z) = g (koenigsFun φ z) := by
  obtain ⟨g₀, hg₀_cent, hg₀_dom, hg₀_eq⟩ :=
    (mem_discCentralizer_iff_exists_riemannCentralizer_koenigs hφ.1 ψ).mp hψ
  let S := horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ)
  have hS : (S : Set ℂ) = upperHalfPlaneSet :=
    coe_horizStripOpen_canonical_of_sign_true hφ hpos hsign
  have hmem : ∀ {w : ℂ}, w ∈ S ↔ w ∈ upperHalfPlaneSet :=
    mem_horizStripOpen_canonical_iff_upper hφ hpos hsign
  let g : ℂ → ℂ := opensToComplexFun S (fun x ↦ (g₀ x : ℂ))
  refine ⟨g, hS ▸ differentiableOn_opensToComplexFun_of_mdifferentiable
      ((mdifferentiable_subtype_val_opens S).comp g₀.mdifferentiable),
    fun w₁ hw₁ w₂ hw₂ hEq ↦ by
      dsimp only [g] at hEq
      rw [opensToComplexFun_apply_of_mem _ (hmem.mpr hw₁),
        opensToComplexFun_apply_of_mem _ (hmem.mpr hw₂)] at hEq
      exact congrArg Subtype.val (g₀.injective (Subtype.ext hEq)),
    fun w hw ↦ by
      dsimp only [g]; rw [opensToComplexFun_apply_of_mem _ (hmem.mpr hw)]
      exact hmem.mp (g₀ ⟨w, hmem.mpr hw⟩).2,
    fun w hw ↦ by
      have hcomm := congrArg (fun x : S ↦ (x : ℂ))
        (mem_riemannCentralizer_iff_forall.mp hg₀_cent ⟨w, hmem.mpr hw⟩)
      simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph, horizStripShift_apply,
        Complex.ofReal_one] at hcomm
      dsimp only [g]
      rw [opensToComplexFun_apply_of_mem _
          (hmem.mpr (by simpa [mem_upperHalfPlaneSet_iff] using hw)),
        opensToComplexFun_apply_of_mem _ (hmem.mpr hw)]
      exact hcomm.symm,
    fun w hw ↦ by
      have hwS : w ∈ S :=
        hmem.mpr (koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign hw)
      dsimp only [g]; rw [opensToComplexFun_apply_of_mem _ hwS]; exact hg₀_dom ⟨w, hwS⟩ hw,
    fun z ↦ by
      dsimp only [g]
      rw [opensToComplexFun_apply_of_mem _
        (koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z)]
      exact hg₀_eq z⟩

private lemma exists_beta_simultaneous_upper {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {Δ : Set (UnivalentSelfMap unitDisc)}
    (hΔ_sub : Δ ⊆ discCentralizer φ) (hΔ_comm : ∀ ψ₁ ∈ Δ, ∀ ψ₂ ∈ Δ, ψ₁ * ψ₂ = ψ₂ * ψ₁) :
    let I := canonicalModelInterval φ
    let S := horizStripOpen I (isOpen_canonicalModelInterval φ)
    ∃ (β : S → ℂ) (c : Δ → ℂ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) β ∧ Function.Injective β ∧
      (∀ w : S, β (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w) = β w + 1) ∧
      (∀ (ψ : Δ) (z : unitDisc),
        β ⟨koenigsFun φ (ψ.1 z), koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 _⟩ =
          β ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩ +
            c ψ) := by
  let I := canonicalModelInterval φ
  let S := horizStripOpen I (isOpen_canonicalModelInterval φ)
  have hmem : ∀ {w : ℂ}, w ∈ S ↔ w ∈ upperHalfPlaneSet :=
    mem_horizStripOpen_canonical_iff_upper hφ hpos hsign
  by_cases hreal : ∀ ψ ∈ Δ, ∃ r : ℝ, ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + r
  · refine ⟨Subtype.val, fun ψ ↦ ((Classical.choose (hreal ψ.1 ψ.2) : ℝ) : ℂ),
      mdifferentiable_subtype_val_opens S, Subtype.val_injective, fun w ↦ ?_, fun ψ z ↦ ?_⟩
    · rw [horizStripShift_apply, Complex.ofReal_one]
    · exact Classical.choose_spec (hreal ψ.1 ψ.2) z
  · push Not at hreal
    obtain ⟨ψ₀, hψ₀Δ, hψ₀_not⟩ := hreal
    obtain ⟨g₀, hg₀_diff, hg₀_inj, hg₀_maps, hg₀_per, -, hg₀_eq⟩ :=
      exists_uhp_map_of_mem_discCentralizer_upper hφ hpos hsign (hΔ_sub hψ₀Δ)
    rcases exists_abel_intertwine_of_uhp_comm_shift hg₀_diff hg₀_inj hg₀_maps hg₀_per with
      ⟨r, hr⟩ | ⟨F, c₀, hc₀_ne, hF_diff, hF_inj, hF_per, -, hG₀_par, hG₀_zs, hG₀_koenigs⟩
    · exfalso
      obtain ⟨z, hz⟩ := hψ₀_not r
      exact hz (by rw [hg₀_eq z,
        hr _ (koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign ⟨z, rfl⟩)])
    · let G₀ := cayleyConjSelfMap hg₀_diff hg₀_inj hg₀_maps
      let β : S → ℂ := fun w ↦ F w.1
      have hβ_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) β := fun w ↦
        (mdifferentiableAt_iff_differentiableAt.mpr
          (hF_diff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds (hmem.mp w.2)))).comp w
          (mdifferentiable_subtype_val_opens S w)
      have hβ_inj : Function.Injective β := fun w₁ w₂ hEq ↦
        Subtype.ext (hF_inj (hmem.mp w₁.2) (hmem.mp w₂.2) hEq)
      have hβ_shift : ∀ w : S, β (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w) =
          β w + 1 := fun w ↦ by
        dsimp only [β]
        rw [horizStripShift_apply, Complex.ofReal_one]
        exact hF_per w.1 (hmem.mp w.2)
      have hc_ex : ∀ ψ : Δ, ∃ c : ℂ, ∀ z : unitDisc,
          F (koenigsFun φ (ψ.1 z)) = F (koenigsFun φ z) + c := fun ψ ↦ by
        obtain ⟨g, hg_diff, hg_inj, hg_maps, hg_per, -, hg_eq⟩ :=
          exists_uhp_map_of_mem_discCentralizer_upper hφ hpos hsign (hΔ_sub ψ.2)
        have hcomm_k : Set.EqOn (g₀ ∘ g) (g ∘ g₀) (koenigsDom φ) := by
          rintro _ ⟨z, rfl⟩
          dsimp only [Function.comp_apply]
          rw [← hg_eq z, ← hg₀_eq (ψ.1 z), ← hg₀_eq z, ← hg_eq (ψ₀ z)]
          have h1 := DFunLike.congr_fun (hΔ_comm ψ₀ hψ₀Δ ψ.1 ψ.2) z
          rw [UnivalentSelfMap.mul_apply, UnivalentSelfMap.mul_apply] at h1
          rw [h1]
        obtain ⟨w₀, hw₀⟩ := koenigsDom_nonempty φ
        have hcomm_uhp : Set.EqOn (g₀ ∘ g) (g ∘ g₀) upperHalfPlaneSet :=
          ((hg₀_diff.comp hg_diff hg_maps).analyticOnNhd isOpen_upperHalfPlaneSet
            ).eqOn_of_preconnected_of_eventuallyEq
            ((hg_diff.comp hg₀_diff hg₀_maps).analyticOnNhd isOpen_upperHalfPlaneSet)
            isConnected_upperHalfPlaneSet.isPreconnected
            (koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign hw₀)
            (eventuallyEq_iff_exists_mem.mpr
              ⟨koenigsDom φ, (isOpen_koenigsDom φ).mem_nhds hw₀, hcomm_k⟩)
        let G := cayleyConjSelfMap hg_diff hg_inj hg_maps
        have hG_cent : G ∈ discCentralizer G₀ := mem_discCentralizer_iff_forall.mpr fun z ↦
          Subtype.ext <| by
            dsimp only [G₀, G]
            rw [cayleyConjSelfMap_apply, cayleyDiscToUHP_cayleyConjSelfMap,
              cayleyConjSelfMap_apply, cayleyDiscToUHP_cayleyConjSelfMap]
            exact congrArg cayleyUHPToDisc
              (hcomm_uhp (cayleyDiscToUHP_mem_upperHalfPlaneSet z.2))
        obtain ⟨b, -, hb⟩ :=
          exists_koenigsFun_comp_eq_add_complex_of_isParabolic_zeroStep hG₀_par hG₀_zs hG_cent
        refine ⟨c₀ * b, fun z ↦ ?_⟩
        have hz_uhp : koenigsFun φ z ∈ upperHalfPlaneSet :=
          koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign ⟨z, rfl⟩
        let u : unitDisc :=
          ⟨cayleyUHPToDisc (koenigsFun φ z), cayleyUHPToDisc_mem_unitDisc hz_uhp⟩
        have hcu : cayleyDiscToUHP u.1 = koenigsFun φ z := cayleyDiscToUHP_cayleyUHPToDisc
          (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hz_uhp).le)
        have hGu : cayleyDiscToUHP (G u : ℂ) = koenigsFun φ (ψ.1 z) := by
          dsimp only [G]; rw [cayleyDiscToUHP_cayleyConjSelfMap, hcu, hg_eq z]
        have hb_u := hb u
        rw [hG₀_koenigs (G u), hG₀_koenigs u, hGu, hcu] at hb_u
        have hmul := congrArg (c₀ * ·) hb_u
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc₀_ne, one_mul, one_mul] at hmul
        linear_combination hmul
      exact ⟨β, fun ψ ↦ Classical.choose (hc_ex ψ), hβ_mdiff, hβ_inj, hβ_shift,
        fun ψ z ↦ Classical.choose_spec (hc_ex ψ) z⟩

/-- **Proposition `\label{PR_simultaneous-para-positive}`**: for any parabolic self-map `φ` of
positive hyperbolic step with canonical half-plane model `(S, h, z ↦ z + 1)` (`S ∈ {-ℍ, ℍ}`) and
any abelian subset `Δ ⊆ discCentralizer φ`, there exists a univalent map `β : S → ℂ` with
`β (w + 1) = β w + 1` such that `hstar := β ∘ koenigsFun φ` solves `hstar ∘ φ = hstar + 1` and
`hstar ∘ ψ = hstar + c ψ` simultaneously for all `ψ ∈ Δ`. -/
theorem exists_beta_simultaneous_of_isParabolic_posStep {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    {Δ : Set (UnivalentSelfMap unitDisc)} (hΔ_sub : Δ ⊆ discCentralizer φ)
    (hΔ_comm : ∀ ψ₁ ∈ Δ, ∀ ψ₂ ∈ Δ, ψ₁ * ψ₂ = ψ₂ * ψ₁) :
    let I := canonicalModelInterval φ
    let S := horizStripOpen I (isOpen_canonicalModelInterval φ)
    ∃ (β : S → ℂ) (c : Δ → ℂ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) β ∧ Function.Injective β ∧
      (∀ w : S, β (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w) = β w + 1) ∧
      let hstar : unitDisc → ℂ := fun z ↦
        β ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar ∧ Function.Injective hstar ∧
      (∀ z : unitDisc, hstar (φ z) = hstar z + 1) ∧
      (∀ (ψ : Δ) (z : unitDisc), hstar (ψ.1 z) = hstar z + c ψ) := by
  let I := canonicalModelInterval φ
  let S := horizStripOpen I (isOpen_canonicalModelInterval φ)
  have hwrap : ∀ (β : S → ℂ) (c : Δ → ℂ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) β → Function.Injective β →
      (∀ w : S, β (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w) = β w + 1) →
      (∀ (ψ : Δ) (z : unitDisc),
        β ⟨koenigsFun φ (ψ.1 z), koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 _⟩ =
          β ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩ +
            c ψ) →
      ∃ (β' : S → ℂ) (c' : Δ → ℂ),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) β' ∧ Function.Injective β' ∧
        (∀ w : S, β' (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w) = β' w + 1) ∧
        let hstar : unitDisc → ℂ := fun z ↦
          β' ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hstar ∧ Function.Injective hstar ∧
        (∀ z : unitDisc, hstar (φ z) = hstar z + 1) ∧
        (∀ (ψ : Δ) (z : unitDisc), hstar (ψ.1 z) = hstar z + c' ψ) := by
    intro β c hβ_mdiff hβ_inj hβ_shift hβ_ψ
    let hval : unitDisc → S := fun z ↦
      ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩
    have hhval_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hval := fun z ↦
      ((contMDiff_subtypeVal_opens_comp_iff S hval ω).mp
        (koenigsFun_mdifferentiable φ).contMDiff z).mdifferentiableAt (by simp)
    refine ⟨β, c, hβ_mdiff, hβ_inj, hβ_shift, hβ_mdiff.comp hhval_mdiff, fun z₁ z₂ hEq ↦
      koenigsFun_injective φ (congrArg Subtype.val (hβ_inj hEq)), fun z ↦ ?_, hβ_ψ⟩
    have hpt : (⟨koenigsFun φ (φ z),
        koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 (φ z)⟩ : S) =
        horizStripShift I (isOpen_canonicalModelInterval φ) 1
          ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩ :=
      Subtype.ext <| by
        rw [horizStripShift_apply, Complex.ofReal_one]
        exact koenigsFun_intertwine_of_isNonElliptic hφ.1 z
    dsimp only; rw [hpt, hβ_shift]
  cases hsign : canonicalHalfPlaneSign φ
  · let φ' := conjUnivalentSelfMap φ
    let Δ' : Set (UnivalentSelfMap unitDisc) := conjUnivalentSelfMap '' Δ
    have hφ' : HolSelfMap.IsParabolic φ'.toHolMap := isParabolic_conj_iff.mpr hφ
    have hpos' : ¬ HolSelfMap.IsZeroHyperbolicStep φ'.toHolMap :=
      fun h ↦ hpos (isZeroHyperbolicStep_conj_iff.mp h)
    obtain ⟨hsign', hkoenigs'⟩ :=
      canonicalHalfPlaneSign_conj_eq_true_and_koenigsFun hφ hpos hsign
    have hkoenigs'' : ∀ z : unitDisc, koenigsFun φ' z =
        starRingEnd ℂ (koenigsFun φ ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩) :=
      hkoenigs'
    have hΔ'_sub : Δ' ⊆ discCentralizer φ' := by
      rintro _ ⟨ψ, hψ, rfl⟩; exact mem_discCentralizer_conj_iff.mp (hΔ_sub hψ)
    have hΔ'_comm : ∀ ψ₁ ∈ Δ', ∀ ψ₂ ∈ Δ', ψ₁ * ψ₂ = ψ₂ * ψ₁ := by
      rintro _ ⟨ψ₁, h₁, rfl⟩ _ ⟨ψ₂, h₂, rfl⟩
      rw [← conjUnivalentSelfMap_mul, ← conjUnivalentSelfMap_mul, hΔ_comm ψ₁ h₁ ψ₂ h₂]
    obtain ⟨β', c', hβ'_mdiff, hβ'_inj, hβ'_shift, hβ'_ψ⟩ :=
      exists_beta_simultaneous_upper hφ' hpos' hsign' hΔ'_sub hΔ'_comm
    let I' := canonicalModelInterval φ'
    let S' := horizStripOpen I' (isOpen_canonicalModelInterval φ')
    have hI : I = Iio 0 := canonicalModelInterval_eq_Iio_of_sign_false hφ hpos hsign
    have hI' : I' = Ioi 0 := canonicalModelInterval_eq_Ioi_of_sign_true hφ' hpos' hsign'
    have hconj_mem : ∀ {w : ℂ}, w ∈ S → starRingEnd ℂ w ∈ S' := fun {w} hw ↦ by
      change (starRingEnd ℂ w).im ∈ I'
      have hwm : w.im ∈ I := hw
      rw [hI] at hwm; rw [hI', Complex.conj_im]; exact neg_pos.mpr hwm
    let β : S → ℂ := fun w ↦ starRingEnd ℂ (β' ⟨starRingEnd ℂ w.1, hconj_mem w.2⟩)
    let c : Δ → ℂ := fun ψ ↦ starRingEnd ℂ (c' ⟨conjUnivalentSelfMap ψ.1, ⟨ψ.1, ψ.2, rfl⟩⟩)
    have hβ_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) β := fun w ↦ by
      let g' : ℂ → ℂ := opensToComplexFun S' (fun x ↦ β' x)
      have hdiff_at : DifferentiableAt ℂ (fun u ↦ starRingEnd ℂ (g' (starRingEnd ℂ u))) w.1 :=
        ((differentiableOn_conj_comp_conj (differentiableOn_opensToComplexFun_of_mdifferentiable
          hβ'_mdiff)).mono (fun _ hw ↦ hconj_mem hw)).differentiableAt (S.isOpen.mem_nhds w.2)
      have heq_fun : β = (fun u ↦ starRingEnd ℂ (g' (starRingEnd ℂ u))) ∘ Subtype.val :=
        funext fun u ↦ by
          dsimp only [β, Function.comp_apply, g']
          rw [opensToComplexFun_apply_of_mem _ (hconj_mem u.2)]
      rw [heq_fun]
      exact (mdifferentiableAt_iff_differentiableAt.mpr hdiff_at).comp w
        (mdifferentiable_subtype_val_opens S w)
    have hβ_inj : Function.Injective β := fun w₁ w₂ hEq ↦ Subtype.ext <|
      (starRingEnd ℂ).injective <| congrArg Subtype.val <|
        hβ'_inj <| (starRingEnd ℂ).injective hEq
    have hβ_shift : ∀ w : S, β (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w) =
        β w + 1 := fun w ↦ by
      have hpt : (⟨starRingEnd ℂ (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w : ℂ),
          hconj_mem (horizStripShift I (isOpen_canonicalModelInterval φ) 1 w).2⟩ : S') =
          horizStripShift I' (isOpen_canonicalModelInterval φ') 1
            ⟨starRingEnd ℂ w.1, hconj_mem w.2⟩ := Subtype.ext <| by
        dsimp only
        rw [horizStripShift_apply, horizStripShift_apply, Complex.ofReal_one, map_add, map_one]
      dsimp only [β]; rw [hpt, hβ'_shift, map_add, map_one]
    have hβ_ψ : ∀ (ψ : Δ) (z : unitDisc),
        β ⟨koenigsFun φ (ψ.1 z), koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 _⟩ =
          β ⟨koenigsFun φ z, koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z⟩ +
            c ψ := fun ψ z ↦ by
      let z' : unitDisc := ⟨starRingEnd ℂ z.1, conj_mem_unitDisc_iff.mpr z.2⟩
      have hconj_ψz : (⟨starRingEnd ℂ (conjUnivalentSelfMap ψ.1 z' : ℂ),
          conj_mem_unitDisc_iff.mpr (conjUnivalentSelfMap ψ.1 z').2⟩ : unitDisc) = ψ.1 z :=
        Subtype.ext <| by simp [z']
      have hconj_z : (⟨starRingEnd ℂ z'.1, conj_mem_unitDisc_iff.mpr z'.2⟩ : unitDisc) = z :=
        Subtype.ext (Complex.conj_conj z.1)
      have hp1 : (⟨starRingEnd ℂ (koenigsFun φ (ψ.1 z)), hconj_mem
          (koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 (ψ.1 z))⟩ : S') =
          ⟨koenigsFun φ' ((conjUnivalentSelfMap ψ.1) z'),
            koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ'.1 _⟩ :=
        Subtype.ext <| by dsimp only; rw [hkoenigs'' ((conjUnivalentSelfMap ψ.1) z'), hconj_ψz]
      have hp2 : (⟨starRingEnd ℂ (koenigsFun φ z), hconj_mem
          (koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ.1 z)⟩ : S') =
          ⟨koenigsFun φ' z', koenigsFun_mem_canonicalModelInterval_of_isNonElliptic hφ'.1 z'⟩ :=
        Subtype.ext <| by dsimp only; rw [hkoenigs'' z', hconj_z]
      dsimp only [β, c]
      rw [hp1, hp2, hβ'_ψ ⟨conjUnivalentSelfMap ψ.1, ⟨ψ.1, ψ.2, rfl⟩⟩ z', map_add]
    exact hwrap β c hβ_mdiff hβ_inj hβ_shift hβ_ψ
  · obtain ⟨β, c, hβ_mdiff, hβ_inj, hβ_shift, hβ_ψ⟩ :=
      exists_beta_simultaneous_upper hφ hpos hsign hΔ_sub hΔ_comm
    exact hwrap β c hβ_mdiff hβ_inj hβ_shift hβ_ψ

end SimultaneousAbel

/-! ### Part 5: Periodic Perturbation Representation & `C_A^∞(∞)` (`Proposition positivo1`) -/

section PropositionPositivo1

lemma mapsTo_upperHalfPlaneSet_of_im_nonneg_periodic {F : ℂ → ℂ}
    (hF_im : ∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im) :
    MapsTo (fun w ↦ w + F (expTwoPiI w)) upperHalfPlaneSet upperHalfPlaneSet := fun w hw ↦ by
  rw [mem_upperHalfPlaneSet_iff, add_im]
  linarith [show 0 < w.im from mem_upperHalfPlaneSet_iff.mp hw,
    hF_im (expTwoPiI w) (expTwoPiI_mem_unitDisc_iff.mpr hw)]

lemma differentiableOn_periodic_of_unitDisc {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc) :
    DifferentiableOn ℂ (fun w ↦ w + F (expTwoPiI w)) upperHalfPlaneSet :=
  differentiableOn_id.add (hF_diff.comp differentiable_expTwoPiI.differentiableOn
    fun _ hw ↦ expTwoPiI_mem_unitDisc_iff.mpr hw)

/-- **Proposition `\label{positivo1}` / `\eqref{EQ_represent-P-PHS}`**: for a parabolic
self-map `φ` of positive hyperbolic step with canonical model `(ℍ, h, w ↦ w + 1)`
(`canonicalHalfPlaneSign φ = true`), `ψ ∈ discCentralizer φ` if and only if `ψ` is conjugated via
`h = koenigsFun φ` to `g w = w + F (expTwoPiI w)` for some holomorphic `F : 𝔻 → ℍ ∪ ℝ` such that
`g` is univalent on `ℍ` and maps `koenigsDom φ` into `koenigsDom φ`. -/
theorem mem_discCentralizer_iff_periodic_of_isParabolic_posStep_upper
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) (ψ : UnivalentSelfMap unitDisc) :
    ψ ∈ discCentralizer φ ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F unitDisc ∧ (∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im) ∧
        let g : ℂ → ℂ := fun w ↦ w + F (expTwoPiI w)
        Set.InjOn g upperHalfPlaneSet ∧ MapsTo g (koenigsDom φ) (koenigsDom φ) ∧
        ∀ z : unitDisc, koenigsFun φ (ψ z) = g (koenigsFun φ z) := by
  constructor
  · intro hψ
    obtain ⟨g, hg_diff, hg_inj, hg_maps, hg_per, hg_dom, hg_eq⟩ :=
      exists_uhp_map_of_mem_discCentralizer_upper hφ hpos hsign hψ
    obtain ⟨F, hF_diff, hF_im, hF_eq, -⟩ :=
      exists_periodic_holomorphic_unitDisc_of_uhp hg_diff hg_maps hg_per
    refine ⟨F, hF_diff, hF_im,
      fun w₁ hw₁ w₂ hw₂ hEq ↦ by
        dsimp only at hEq; rw [← hF_eq w₁ hw₁, ← hF_eq w₂ hw₂] at hEq; exact hg_inj hw₁ hw₂ hEq,
      fun w hw ↦ by
        dsimp only
        rw [← hF_eq w (koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign hw)]
        exact hg_dom hw,
      fun z ↦ by
        rw [hg_eq z, hF_eq _ (koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign
          ⟨z, rfl⟩)]⟩
  · rintro ⟨F, hF_diff, hF_im, hg_inj, hg_dom, hg_eq⟩
    let S := horizStripOpen (canonicalModelInterval φ) (isOpen_canonicalModelInterval φ)
    have hS : (S : Set ℂ) = upperHalfPlaneSet :=
      coe_horizStripOpen_canonical_of_sign_true hφ hpos hsign
    have hmem : ∀ {w : ℂ}, w ∈ S ↔ w ∈ upperHalfPlaneSet :=
      mem_horizStripOpen_canonical_iff_upper hφ hpos hsign
    let g : ℂ → ℂ := fun w ↦ w + F (expTwoPiI w)
    have hg_maps : MapsTo g upperHalfPlaneSet upperHalfPlaneSet :=
      mapsTo_upperHalfPlaneSet_of_im_nonneg_periodic hF_im
    let gS : RiemannUnivalentSelfMap S :=
      { toFun := fun w ↦ ⟨g w.1, hmem.mpr (hg_maps (hmem.mp w.2))⟩
        mdifferentiable' := mdifferentiable_opens_mkOfMapsTo (U := S) (V := S)
          (hS.symm ▸ differentiableOn_periodic_of_unitDisc hF_diff)
          fun _ hw ↦ hmem.mpr (hg_maps (hmem.mp hw))
        injective' := fun w₁ w₂ hEq ↦
          Subtype.ext (hg_inj (hmem.mp w₁.2) (hmem.mp w₂.2) (congrArg Subtype.val hEq)) }
    refine (mem_discCentralizer_iff_exists_riemannCentralizer_koenigs hφ.1 ψ).mpr
      ⟨gS, ?_, fun _ hw ↦ hg_dom hw, hg_eq⟩
    rw [mem_riemannCentralizer_iff_forall]
    intro w
    apply Subtype.ext
    simp only [RiemannUnivalentSelfMap.coe_ofBiholomorph, horizStripShift_apply,
      Complex.ofReal_one]
    change g w.1 + 1 = g (w.1 + 1)
    dsimp only [g]; rw [expTwoPiI_add_one]; ring

private lemma eqOn_upperHalfPlaneSet_of_koenigsFun_comp_eq {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {ψ : UnivalentSelfMap unitDisc} {g₁ g₂ : ℂ → ℂ}
    (hg₁_diff : DifferentiableOn ℂ g₁ upperHalfPlaneSet)
    (hg₂_diff : DifferentiableOn ℂ g₂ upperHalfPlaneSet)
    (hEq₁ : ∀ z : unitDisc, koenigsFun φ (ψ z) = g₁ (koenigsFun φ z))
    (hEq₂ : ∀ z : unitDisc, koenigsFun φ (ψ z) = g₂ (koenigsFun φ z)) :
    Set.EqOn g₁ g₂ upperHalfPlaneSet := by
  obtain ⟨w₀, hw₀⟩ := koenigsDom_nonempty φ
  exact (hg₁_diff.analyticOnNhd isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_eventuallyEq
    (hg₂_diff.analyticOnNhd isOpen_upperHalfPlaneSet)
    isConnected_upperHalfPlaneSet.isPreconnected
    (koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign hw₀)
    (eventuallyEq_iff_exists_mem.mpr ⟨koenigsDom φ, (isOpen_koenigsDom φ).mem_nhds hw₀, by
      rintro _ ⟨z, rfl⟩; exact (hEq₁ z).symm.trans (hEq₂ z)⟩)

/-- Uniqueness of `(F, g)` in Proposition `\label{positivo1}` (`\eqref{EQ_represent-P-PHS}`). -/
theorem periodic_eqOn_of_koenigsFun_comp_eq {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {ψ : UnivalentSelfMap unitDisc} {F₁ F₂ : ℂ → ℂ}
    (hF₁_diff : DifferentiableOn ℂ F₁ unitDisc) (hF₂_diff : DifferentiableOn ℂ F₂ unitDisc)
    (hEq₁ : ∀ z : unitDisc, koenigsFun φ (ψ z) = koenigsFun φ z + F₁ (expTwoPiI (koenigsFun φ z)))
    (hEq₂ : ∀ z : unitDisc,
      koenigsFun φ (ψ z) = koenigsFun φ z + F₂ (expTwoPiI (koenigsFun φ z))) :
    Set.EqOn F₁ F₂ unitDisc ∧
      Set.EqOn (fun w ↦ w + F₁ (expTwoPiI w)) (fun w ↦ w + F₂ (expTwoPiI w))
        upperHalfPlaneSet := by
  have hg_eq := eqOn_upperHalfPlaneSet_of_koenigsFun_comp_eq hφ hpos hsign
    (differentiableOn_periodic_of_unitDisc hF₁_diff)
    (differentiableOn_periodic_of_unitDisc hF₂_diff) hEq₁ hEq₂
  exact ⟨eqOn_unitDisc_of_add_expTwoPiI_eq hF₁_diff.continuousOn hF₂_diff.continuousOn hg_eq,
    hg_eq⟩

/-- **Proposition `\label{positivo1}` (parabolicity and shared Denjoy--Wolff point, both
signs)**: if `φ` is parabolic of positive hyperbolic step and `ψ ∈ discCentralizer φ \ {1}`, then
`ψ` is parabolic with the same Denjoy--Wolff point as `φ`. -/
theorem isParabolic_and_denjoyWolffPoint_eq_of_mem_discCentralizer_of_posStep
    {φ : UnivalentSelfMap unitDisc} (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    {ψ : UnivalentSelfMap unitDisc} (hψ : ψ ∈ discCentralizer φ) (hψ_ne : ψ ≠ 1) :
    HolSelfMap.IsParabolic ψ.toHolMap ∧
      HolSelfMap.denjoyWolffPoint ψ.toHolMap = HolSelfMap.denjoyWolffPoint φ.toHolMap := by
  obtain ⟨_, _, _, _, _, hstar_mdiff, hstar_inj, hstar_φ, hstar_ψ⟩ :=
    exists_beta_simultaneous_of_isParabolic_posStep hφ hpos (Δ := {ψ})
      (Set.singleton_subset_iff.mpr hψ) fun ψ₁ h₁ ψ₂ h₂ ↦ by
        rw [Set.mem_singleton_iff.mp h₁, Set.mem_singleton_iff.mp h₂]
  exact ⟨isParabolic_of_mem_discCentralizer_of_isParabolic hφ hψ hψ_ne,
    denjoyWolffPoint_eq_of_isParabolic_comm_abel hφ hψ_ne
      (mem_discCentralizer_iff.mp hψ) hstar_mdiff hstar_inj hstar_φ
      (hstar_ψ ⟨ψ, Set.mem_singleton ψ⟩)⟩

/-- Every periodic perturbation `w ↦ w + F (expTwoPiI w)` (`F : 𝔻 → ℍ ∪ ℝ` holomorphic) belongs
to `C_A^∞(∞)`. -/
theorem periodic_inAngularClassInftyUHPInfty {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc) (hF_im : ∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im) :
    InAngularClassInftyUHPInfty (fun w ↦ w + F (expTwoPiI w)) :=
  inAngularClassInftyUHPInfty_of_periodic hF_diff
    (mapsTo_upperHalfPlaneSet_of_im_nonneg_periodic hF_im) fun _ _ ↦ rfl

/-- Any non-identity univalent periodic perturbation `g w = w + F (expTwoPiI w)` (`F : 𝔻 → ℍ ∪ ℝ`
holomorphic) conjugates via Cayley transform to a parabolic self-map of `𝔻` with Denjoy--Wolff
point `1`. -/
theorem isParabolic_cayleyConjSelfMap_of_periodic_ne_id {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc) (hF_im : ∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im)
    (hg_inj : Set.InjOn (fun w ↦ w + F (expTwoPiI w)) upperHalfPlaneSet)
    (hg_ne : ∃ w ∈ upperHalfPlaneSet, w + F (expTwoPiI w) ≠ w) :
    let G := cayleyConjSelfMap (differentiableOn_periodic_of_unitDisc hF_diff) hg_inj
      (mapsTo_upperHalfPlaneSet_of_im_nonneg_periodic hF_im)
    HolSelfMap.IsParabolic G.toHolMap ∧ HolSelfMap.denjoyWolffPoint G.toHolMap = 1 := by
  let g : ℂ → ℂ := fun w ↦ w + F (expTwoPiI w)
  have hg_diff := differentiableOn_periodic_of_unitDisc hF_diff
  have hg_maps := mapsTo_upperHalfPlaneSet_of_im_nonneg_periodic hF_im
  let G := cayleyConjSelfMap hg_diff hg_inj hg_maps
  have hG_hol_ne1 : G.toHolMap ≠ 1 := UnivalentSelfMap.toHolMap_ne_one_iff.mpr fun h1 ↦ by
    obtain ⟨w, hw, hwne⟩ := hg_ne
    exact hwne ((cayleyConjSelfMap_eq_one_iff hg_diff hg_inj hg_maps).mp h1 w hw)
  have hG_ne : HolSelfMap.IsNonElliptic G.toHolMap := fun hell ↦ by
    obtain ⟨z₀, hz₀⟩ := HolSelfMap.isElliptic_iff_exists_fixedPt.mp hell
    have hGz₀ : G z₀ = z₀ := Subtype.ext (congrArg Subtype.val hz₀)
    let w₀ : ℂ := cayleyDiscToUHP z₀.1
    have hw₀ : w₀ ∈ upperHalfPlaneSet := cayleyDiscToUHP_mem_upperHalfPlaneSet z₀.2
    have hgw₀ : g w₀ = w₀ := by
      dsimp only [w₀]
      exact (cayleyDiscToUHP_cayleyConjSelfMap hg_diff hg_inj hg_maps z₀).symm.trans
        (by rw [hGz₀])
    have hw₁ : w₀ + 1 ∈ upperHalfPlaneSet := by simpa [mem_upperHalfPlaneSet_iff] using hw₀
    have hgw₁ : g (w₀ + 1) = w₀ + 1 := by
      rw [show g (w₀ + 1) = g w₀ + 1 by dsimp only [g]; rw [expTwoPiI_add_one]; ring, hgw₀]
    let z₁ : unitDisc := ⟨cayleyUHPToDisc (w₀ + 1), cayleyUHPToDisc_mem_unitDisc hw₁⟩
    have hc1 : cayleyDiscToUHP z₁.1 = w₀ + 1 := cayleyDiscToUHP_cayleyUHPToDisc
      (TauCeti.add_I_ne_zero_of_im_nonneg (mem_upperHalfPlaneSet_iff.mp hw₁).le)
    have hGz₁ : G.toHolMap z₁ = z₁ := Subtype.ext <| by
      change (G z₁ : ℂ) = z₁.1
      rw [cayleyConjSelfMap_apply, hc1]
      exact congrArg cayleyUHPToDisc hgw₁
    have hcw : cayleyDiscToUHP z₁.1 = cayleyDiscToUHP z₀.1 :=
      congrArg (fun x ↦ cayleyDiscToUHP x.1)
        ((HolSelfMap.existsUnique_fixedPt_of_exists_fixedPt_ne_one hG_hol_ne1 hz₀).unique hGz₁
          hz₀)
    rw [hc1] at hcw
    exact one_ne_zero (by linear_combination hcw : (1 : ℂ) = 0)
  have htay : HasAngularTaylorAt G.toHolMap.toComplexFun 1 1
      (fun k ↦ ((k.1 + 1).factorial : ℂ) * (-I / 2 * F 0) ^ k.1) :=
    (hasAngularTaylorAt_cayley_of_periodic hF_diff hg_maps (fun _ _ ↦ rfl) 1).congr_unitDisc
      fun z hz ↦ by
        dsimp only [Function.comp_apply, G]
        rw [HolMap.toComplexFun_apply_of_mem _ hz]
        exact (cayleyConjSelfMap_apply hg_diff hg_inj hg_maps ⟨z, hz⟩).symm
  have hang : Complex.HasAngularDerivAt G.toHolMap.toComplexFun 1 1 1 := by
    simpa using (hasAngularTaylorAt_one_iff.mp htay).2
  have hspec := HolSelfMap.denjoyWolffPoint_spec_of_not_isEllipticAut hG_ne.not_isEllipticAut
  have hdw : HolSelfMap.denjoyWolffPoint G.toHolMap = 1 :=
    Complex.eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt
      G.toHolMap.differentiableOn_toComplexFun G.toHolMap.mapsTo_toComplexFun
      hspec.1 hspec.2.1 (le_refl (1 : ℝ)) (Complex.ofReal_one ▸ hang)
  have hang_mult := HolSelfMap.hasAngularDerivAt_multiplier_of_isNonElliptic hG_ne
  rw [hdw] at hang_mult
  exact ⟨⟨hG_ne, hang_mult.unique_deriv hang⟩, hdw⟩

/-- **Proposition `\label{positivo1}` (angular regularity and parabolicity of `g`)**: when
`φ` is parabolic of positive hyperbolic step with `canonicalHalfPlaneSign φ = true`,
`ψ ∈ discCentralizer φ \ {1}`, and `g w = w + F (expTwoPiI w)` intertwines `ψ` via
`koenigsFun φ`, `ψ` is parabolic with the same Denjoy--Wolff point as `φ`, `g ∈ C_A^∞(∞)`, and
the Cayley conjugate of `g` is parabolic with Denjoy--Wolff point `1`. -/
theorem periodic_inAngularClassInftyUHPInfty_and_parabolic {φ : UnivalentSelfMap unitDisc}
    (hφ : HolSelfMap.IsParabolic φ.toHolMap)
    (hpos : ¬ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap)
    (hsign : canonicalHalfPlaneSign φ = true) {ψ : UnivalentSelfMap unitDisc}
    (hψ : ψ ∈ discCentralizer φ) (hψ_ne : ψ ≠ 1) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F unitDisc) (hF_im : ∀ ζ ∈ unitDisc, 0 ≤ (F ζ).im)
    (hg_inj : Set.InjOn (fun w ↦ w + F (expTwoPiI w)) upperHalfPlaneSet)
    (hg_eq : ∀ z : unitDisc,
      koenigsFun φ (ψ z) = koenigsFun φ z + F (expTwoPiI (koenigsFun φ z))) :
    HolSelfMap.IsParabolic ψ.toHolMap ∧
      HolSelfMap.denjoyWolffPoint ψ.toHolMap = HolSelfMap.denjoyWolffPoint φ.toHolMap ∧
      InAngularClassInftyUHPInfty (fun w ↦ w + F (expTwoPiI w)) ∧
      let G := cayleyConjSelfMap (differentiableOn_periodic_of_unitDisc hF_diff) hg_inj
        (mapsTo_upperHalfPlaneSet_of_im_nonneg_periodic hF_im)
      HolSelfMap.IsParabolic G.toHolMap ∧ HolSelfMap.denjoyWolffPoint G.toHolMap = 1 := by
  obtain ⟨hψ_par, hψ_dw⟩ :=
    isParabolic_and_denjoyWolffPoint_eq_of_mem_discCentralizer_of_posStep hφ hpos hψ hψ_ne
  have hg_ne : ∃ w ∈ upperHalfPlaneSet, w + F (expTwoPiI w) ≠ w := by
    by_contra hcon; push Not at hcon; apply hψ_ne; ext z
    refine congrArg Subtype.val (koenigsFun_injective φ ?_)
    rw [hg_eq z, hcon _ (koenigsDom_subset_upperHalfPlaneSet_of_sign_true hφ hpos hsign ⟨z, rfl⟩)]
    rfl
  exact ⟨hψ_par, hψ_dw, periodic_inAngularClassInftyUHPInfty hF_diff hF_im,
    isParabolic_cayleyConjSelfMap_of_periodic_ne_id hF_diff hF_im hg_inj hg_ne⟩

end PropositionPositivo1

end Papers.arxiv_2311_04134

end

