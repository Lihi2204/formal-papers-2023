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

public import Papers.arxiv_2311_04134.Hyperbolic
public import Papers.arxiv_2311_04134.SemigroupLifting

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Topology.FilledHull

/-!
# Rigid Centralizers, Non-Embeddable Examples, and Koebe–UHP Lift (`arXiv:2311.04134`, §8)

Formalization of Section 8 (`main.tex`, lines 1633–1655):
`exists_isHyperbolic_rigid_centralizer`, `exists_ex_non_non`, and the Koebe/UHP lift
(`uhpStarSemigroup`, `uhpStarGenerator`, `uhpStarKoenigs`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_04134

open Bornology Complex Filter Function Metric Set Topology
open scoped Papers.arxiv_2311_04134 ContDiff Manifold

/-! ### Rigid Hyperbolic Centralizer -/

section RigidHyperbolic

/-- Hyperbolic non-automorphism `φ` with centralizer `{φ ^ n | n : ℕ}`. -/
theorem exists_isHyperbolic_rigid_centralizer :
    ∃ φ : UnivalentSelfMap unitDisc, HolSelfMap.IsHyperbolic φ.toHolMap ∧ ¬ φ.IsAutomorphism ∧
      (discCentralizer φ : Set (UnivalentSelfMap unitDisc)) = Set.range (fun n : ℕ ↦ φ ^ n) := by
  obtain ⟨φ, hhyp, hnot, hsemi⟩ := exists_isHyperbolic_not_aut_koenigsShiftSemigroup_eq
    Nat.isClosedEmbedding_coe_real.isClosed_range (fun _ ⟨n, hn⟩ ↦ hn ▸ Nat.cast_nonneg n)
    ⟨0, Nat.cast_zero⟩ ⟨1, Nat.cast_one⟩ fun _ ⟨m, hm⟩ _ ⟨n, hn⟩ ↦ ⟨m + n, by simp [← hm, ← hn]⟩
  have hne := hhyp.1; have hmem (n : ℕ) : (n : ℂ) ∈ koenigsShiftSemigroup φ :=
    hsemi.symm ▸ ⟨n, ⟨n, rfl⟩, Complex.ofReal_natCast n⟩
  have htMap (n : ℕ) : (tMap φ hne ⟨(n : ℂ), hmem n⟩ : UnivalentSelfMap unitDisc) = φ ^ n := by
    induction n with
    | zero =>
      rw [show (⟨_, hmem 0⟩ : koenigsShiftSemigroup φ) = ⟨0, zero_mem_koenigsShiftSemigroup φ⟩
        from Subtype.ext Nat.cast_zero, tMap_zero]; rfl
    | succ k ih =>
      rw [show (⟨_, hmem (k + 1)⟩ : koenigsShiftSemigroup φ) = ⟨(k : ℂ) + 1,
        add_mem_koenigsShiftSemigroup (hmem k) (one_mem_koenigsShiftSemigroup hne)⟩ from
        Subtype.ext (Nat.cast_succ k),
        tMap_add φ hne ⟨_, hmem k⟩ ⟨_, one_mem_koenigsShiftSemigroup hne⟩,
        Submonoid.coe_mul, ih, tMap_one, pow_succ]
  refine ⟨φ, hhyp, hnot, Set.ext fun ψ ↦ ⟨fun hψ ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ Submonoid.pow_mem
    (discCentralizer φ) (mem_discCentralizer_iff_forall.mpr fun _ ↦ rfl) n⟩⟩
  obtain ⟨c, _, hc, rfl⟩ :=
    (mem_discCentralizer_iff_shift_of_isHyperbolic_not_isAutomorphism hhyp hnot ψ).mp hψ
  obtain ⟨r, ⟨n, rfl⟩, hr⟩ := hsemi ▸ hc
  exact ⟨n, by rw [show (⟨_, hc⟩ : koenigsShiftSemigroup φ) = ⟨_, hmem n⟩ from
    Subtype.ext hr.symm, htMap n]⟩

end RigidHyperbolic

/-! ### Non-Embeddable Parabolic Map with Non-Isolated Identity -/

section ExampleNonNon

/-- Slit ray `{n + i y : y ≤ -(n + 1)}` for `n : ℤ`. -/
@[expose] def exNonNonSlit (n : ℤ) : Set ℂ := {w : ℂ | w.re = (n : ℝ) ∧ w.im ≤ -((n : ℝ) + 1)}

/-- Definitional characterization of `exNonNonSlit`. -/
theorem exNonNonSlit_def (n : ℤ) :
    exNonNonSlit n = {w : ℂ | w.re = (n : ℝ) ∧ w.im ≤ -((n : ℝ) + 1)} := rfl

/-- Membership characterization of `exNonNonSlit`. -/
@[simp, grind =] theorem mem_exNonNonSlit_iff {n : ℤ} {w : ℂ} :
    w ∈ exNonNonSlit n ↔ w.re = (n : ℝ) ∧ w.im ≤ -((n : ℝ) + 1) := Iff.rfl

/-- Koenigs domain `ℂ \ ⋃ n : ℤ, exNonNonSlit n`. -/
@[expose] def exNonNonDomain : Set ℂ := (⋃ n : ℤ, exNonNonSlit n)ᶜ

/-- Definitional characterization of `exNonNonDomain`. -/
theorem exNonNonDomain_def : exNonNonDomain = (⋃ n : ℤ, exNonNonSlit n)ᶜ := rfl

/-- Membership characterization of `exNonNonDomain`. -/
@[simp, grind =] theorem mem_exNonNonDomain_iff {w : ℂ} :
    w ∈ exNonNonDomain ↔ ∀ n : ℤ, w.re = (n : ℝ) → -((n : ℝ) + 1) < w.im := by
  simp only [exNonNonDomain_def, mem_compl_iff, mem_iUnion, mem_exNonNonSlit_iff, not_exists,
    not_and, not_le]

/-- `exNonNonDomain` is open in `ℂ`. -/
theorem isOpen_exNonNonDomain : IsOpen exNonNonDomain :=
  isOpen_compl_iff.mpr <| LocallyFinite.isClosed_iUnion (fun w ↦ ⟨ball w (1 / 2),
    ball_mem_nhds w (by norm_num), (finite_Icc (Int.floor w.re - 1) (Int.ceil w.re + 1)).subset
      fun n ⟨u, huS, huB⟩ ↦ by
        have h1 := abs_lt.mp ((abs_re_le_norm (u - w)).trans_lt
          (Complex.dist_eq u w ▸ mem_ball.mp huB)); rw [sub_re, huS.1] at h1
        exact ⟨(Int.cast_le (R := ℝ)).mp (by push_cast; linarith [Int.floor_le w.re]),
          (Int.cast_le (R := ℝ)).mp (by push_cast; linarith [Int.le_ceil w.re])⟩⟩) fun _ ↦
    (isClosed_eq Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im continuous_const)

private lemma hp_sub : {w : ℂ | -1 < w.re + w.im} ⊆ exNonNonDomain := fun w hw ↦
  mem_exNonNonDomain_iff.mpr fun _ _ ↦ by have : -1 < w.re + w.im := hw; linarith
private lemma add_one_mem {w : ℂ} (hw : w ∈ exNonNonDomain) : w + 1 ∈ exNonNonDomain :=
  mem_exNonNonDomain_iff.mpr fun n hn ↦ by
    have := mem_exNonNonDomain_iff.mp hw (n - 1) (by simp at hn; push_cast; linarith)
    simp; push_cast at this; linarith

/-- `exNonNonDomain` is simply connected. -/
theorem isSimplyConnected_exNonNonDomain : IsSimplyConnected exNonNonDomain := by
  let H : Set ℂ := {w : ℂ | -1 < w.re + w.im}
  have seg w (hw : w ∈ exNonNonDomain) : ∃ S ⊆ exNonNonDomain, w ∈ S ∧ (S ∩ H).Nonempty ∧
      IsPreconnected S := let t : ℝ := max (-(w.re + w.im)) 0 + 1
    ⟨(fun s : ℝ ↦ w + (s : ℂ) * I) '' Icc 0 t, fun _ ⟨_, hs, h⟩ ↦ h ▸
      mem_exNonNonDomain_iff.mpr fun n hn ↦ by
        have := mem_exNonNonDomain_iff.mp hw n (by simpa using hn); simp; linarith [hs.1],
      ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩, ⟨w + (t : ℂ) * I, ⟨t, ⟨by positivity, le_rfl⟩, rfl⟩,
        by change -1 < _; simp; linarith [le_max_left (-(w.re + w.im)) 0]⟩,
      isPreconnected_Icc.image _ (by fun_prop)⟩
  refine TauCeti.isSimplyConnected_of_filledHull_subset isOpen_exNonNonDomain
    ⟨⟨0, hp_sub (by simp)⟩, isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩ fun z hz ↦ ?_
  · obtain ⟨Sx, hSx, hxS, ⟨_, hpxS, hpxH⟩, hSxc⟩ := seg x hx
    obtain ⟨Sy, hSy, hyS, ⟨_, hpyS, hpyH⟩, hSyc⟩ := seg y hy
    exact ⟨Sx ∪ H ∪ Sy, union_subset (union_subset hSx hp_sub) hSy, Or.inl (Or.inl hxS),
      Or.inr hyS, (hSxc.union _ hpxS hpxH (convex_halfSpace_gt (f := fun w : ℂ ↦ w.re + w.im)
        ⟨fun _ _ ↦ by simp; ring, fun _ _ ↦ by simp; ring⟩ (-1)).isPreconnected).union _
        (Or.inr hpyH) hpyS hSyc⟩
  · by_contra hz_not; obtain ⟨n, hn_re, _⟩ := by simpa [mem_exNonNonDomain_iff] using hz_not
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (TauCeti.mem_filledHull_iff.mp hz)
    set t₀ : ℝ := max (C + ‖z‖ + 1) 0
    have hsub : (fun t : ℝ ↦ z - (t : ℂ) * I) '' Ici 0 ⊆
        connectedComponentIn exNonNonDomainᶜ z :=
      (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn ⟨0, le_rfl, by simp⟩
        fun _ ⟨t, ht, h⟩ hm ↦ by
          subst h; have := mem_exNonNonDomain_iff.mp hm n (by simp [hn_re])
          simp at this; linarith [mem_Ici.mp ht]
    have h1 := norm_sub_norm_le ((t₀ : ℂ) * I) z; rw [norm_sub_rev] at h1; simp at h1
    linarith [le_abs_self t₀, le_max_left (C + ‖z‖ + 1) 0, hC _ (hsub ⟨t₀, le_max_right _ _, rfl⟩)]

private lemma exNonNonDomain_shift_iff (c : ℂ) :
    (∀ w ∈ exNonNonDomain, w + c ∈ exNonNonDomain) ↔
      ∃ k : ℤ, ∃ t : ℝ, -(k : ℝ) ≤ t ∧ c = (k : ℂ) + (t : ℂ) * I := by
  refine ⟨fun hsh ↦ ?_, fun ⟨k, t, _, hck⟩ w hw ↦ ?_⟩
  · by_cases hre : ∃ k : ℤ, c.re = (k : ℝ)
    · obtain ⟨k, hk⟩ := hre; refine ⟨k, c.im, ?_, Complex.ext (by simp [hk]) (by simp)⟩
      by_contra hlt; push Not at hlt
      let w : ℂ := -(k : ℂ) + (((k : ℝ) - 1 + (-(k : ℝ) - c.im) / 2 : ℝ) : ℂ) * I
      have := mem_exNonNonDomain_iff.mp (hsh w (mem_exNonNonDomain_iff.mpr fun n hn ↦ by
        obtain rfl : n = -k := Int.cast_injective (by simpa [w] using hn.symm)
        simp [w]; linarith)) 0 (by simp [w, hk]); simp [w] at this; linarith
    · let w : ℂ := -c - 2 * I
      have := mem_exNonNonDomain_iff.mp (hsh w (mem_exNonNonDomain_iff.mpr fun n hn ↦
        absurd ⟨-n, by simp [w] at hn; push_cast; linarith⟩ hre)) 0 (by simp [w])
      simp [w] at this; linarith
  · subst hck; rw [mem_exNonNonDomain_iff] at hw ⊢; intro n hn
    have := hw (n - k) (by simp at hn; push_cast; linarith); simp; push_cast at this; linarith

private lemma exists_exNonNon_parabolic_model :
    ∃ φ : UnivalentSelfMap unitDisc, HolSelfMap.IsParabolic φ.toHolMap ∧
      HolSelfMap.IsZeroHyperbolicStep φ.toHolMap ∧ koenigsDom φ = exNonNonDomain := by
  obtain ⟨f, hf_bij, hf_diff, hg_diff, hf_left, hf_right⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn isOpen_exNonNonDomain
      isSimplyConnected_exNonNonDomain fun h ↦ by
        have := mem_exNonNonDomain_iff.mp (h ▸ mem_univ (-I)) 0 (by simp); norm_num at this
  let g := Function.invFunOn f exNonNonDomain
  have hg_maps : MapsTo g unitDisc exNonNonDomain := fun _ hz ↦ invFunOn_mem (hf_bij.surjOn hz)
  have hg_inj : InjOn g unitDisc := fun _ hz₁ _ hz₂ heq ↦
    (hf_right hz₁).symm.trans ((congrArg f heq).trans (hf_right hz₂))
  let φ₀ : UnivalentSelfMap unitDisc := UnivalentMap.mkOfMapsTo
    (hf_diff.comp (hg_diff.add_const 1) fun _ hz ↦ add_one_mem (hg_maps hz))
    (fun _ hz ↦ hf_bij.mapsTo (add_one_mem (hg_maps hz))) fun _ hz₁ _ hz₂ heq ↦ hg_inj hz₁ hz₂
      (add_right_cancel <| hf_bij.injOn (add_one_mem (hg_maps hz₁)) (add_one_mem (hg_maps hz₂)) heq)
  have ha_mem : f 0 ∈ unitDisc := hf_bij.mapsTo (hp_sub (by simp))
  let e := unitDiscMoebiusBiholomorph (mem_unitDisc_iff.mp ha_mem)
  let m := UnivalentSelfMap.ofBiholomorph_unitDisc e.symm
  let m_inv := UnivalentSelfMap.ofBiholomorph_unitDisc e
  have hm z : m z = e.symm z := UnivalentSelfMap.ofMDifferentiable_unitDisc_apply _ _ z
  have hmi z : m_inv z = e z := UnivalentSelfMap.ofMDifferentiable_unitDisc_apply _ _ z
  let φ : UnivalentSelfMap unitDisc := m_inv * φ₀ * m
  let h : unitDisc → ℂ := fun z ↦ g (m z : ℂ)
  have h_range : Set.range h = exNonNonDomain := Set.ext fun w ↦
    ⟨fun ⟨z, hz⟩ ↦ hz ▸ hg_maps (m z).2, fun hw ↦ ⟨e ⟨f w, hf_bij.mapsTo hw⟩, by
      dsimp only [h]; rw [hm, e.symm_apply_apply]; exact hf_left hw⟩⟩
  have hM : IsHolomorphicModel φ ℂ h (complexShiftBiholomorph 1) := by
    refine ⟨(mdifferentiable_unitDisc_of_differentiableOn hg_diff).comp m.mdifferentiable_unitDisc,
      fun _ _ heq ↦ e.symm.injective (Subtype.ext <| by
        have h1 := hg_inj (m _).2 (m _).2 heq; rwa [hm, hm] at h1), fun z ↦ ?_,
      eq_univ_of_forall fun w ↦ ?_⟩
    · rw [complexShiftBiholomorph_apply]; dsimp only [h, φ]
      rw [UnivalentSelfMap.mul_apply, UnivalentSelfMap.mul_apply, hm, hmi, e.symm_apply_apply]
      exact hf_left (add_one_mem (hg_maps (m z).2))
    · obtain ⟨n, _⟩ := exists_nat_gt (-(w.re + w.im))
      obtain ⟨z, hz⟩ := h_range ▸ hp_sub (show -1 < (w + n).re + (w + n).im by simp; linarith)
      exact mem_iUnion.mpr ⟨n, h z, ⟨z, rfl⟩, by
        rw [hz, ← mul_one (n : ℂ), ← complexShiftBiholomorph_iterate 1 n w]
        exact (complexShiftBiholomorph 1).left_inv.iterate n w⟩
  obtain ⟨hpar, hzs⟩ := isZeroHyperbolicStep_of_model_complex hM
  refine ⟨φ, hpar, hzs, by rw [koenigsDom_def, ← h_range]; ext w; simp [
    koenigsFun_eq_of_normalized_model_complex_parabolic hM (by
      dsimp only [h]; rw [hm, ← show e ⟨f 0, ha_mem⟩ = ⟨0, zero_mem_unitDisc⟩ from Subtype.ext <|
        by rw [unitDiscMoebiusBiholomorph_apply, sub_self, zero_div], e.symm_apply_apply]
      exact hf_left (hp_sub (by simp)))]⟩

/-- Parabolic zero-step map with non-isolated identity in centralizer and `¬ IsEmbeddable`. -/
theorem exists_ex_non_non :
    ∃ φ : UnivalentSelfMap unitDisc,
      HolSelfMap.IsParabolic φ.toHolMap ∧ HolSelfMap.IsZeroHyperbolicStep φ.toHolMap ∧
      koenigsDom φ = exNonNonDomain ∧
      koenigsShiftSemigroup φ =
        {c : ℂ | ∃ k : ℤ, ∃ t : ℝ, -(k : ℝ) ≤ t ∧ c = (k : ℂ) + (t : ℂ) * I} ∧
      (∃ (Φ : ℝ → ℂ → ℂ) (hΦ : Complex.IsHolomorphicSemigroup Φ),
        (∀ (t : ℝ) (ht : 0 ≤ t), semigroupSelfMap hΦ ht ∈ discCentralizer φ) ∧
        semigroupSelfMap hΦ zero_le_one ≠ 1) ∧
      AccPt (1 : UnivalentSelfMap unitDisc)
        (𝓟 (discCentralizer φ : Set (UnivalentSelfMap unitDisc))) ∧
      ¬ IsEmbeddable φ := by
  obtain ⟨φ, hpar, hzs, hdom⟩ := exists_exNonNon_parabolic_model
  have hsemi : koenigsShiftSemigroup φ =
      {c : ℂ | ∃ k : ℤ, ∃ t : ℝ, -(k : ℝ) ≤ t ∧ c = (k : ℂ) + (t : ℂ) * I} :=
    Set.ext fun c ↦ (@mem_koenigsShiftSemigroup_iff φ c).trans (hdom ▸ exNonNonDomain_shift_iff c)
  have hI_mem (t : ℝ) (ht : 0 ≤ t) : (t : ℂ) * I ∈ koenigsShiftSemigroup φ :=
    hsemi ▸ ⟨0, t, by simpa using ht, by simp⟩
  let ψ₁ : UnivalentSelfMap unitDisc := tMap φ hpar.1 ⟨I, by simpa using hI_mem 1 zero_le_one⟩
  let g_vert (z : unitDisc) : ℂ := -I * koenigsFun φ z
  have hg_abel (z : unitDisc) : g_vert (ψ₁ z) = g_vert z + 1 := by
    dsimp only [g_vert, ψ₁]; rw [koenigsFun_tMap]; simp [mul_add]
  have hg_star : ∀ w ∈ Set.range g_vert, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Set.range g_vert :=
    fun _ ⟨z, hz⟩ t ht ↦ let ⟨u, hu⟩ := koenigsDom_def φ ▸
      mem_koenigsShiftSemigroup_iff.mp (hI_mem t ht) _ ⟨z, rfl⟩
    ⟨u, by dsimp only [g_vert] at hz ⊢; rw [← hz, hu, mul_add]; simp [mul_left_comm]⟩
  obtain ⟨Φ, hΦ, hΦ_one, hΦ_inv⟩ := exists_semigroup_of_univalent_abel_starlike
    (mdifferentiable_const.mul (koenigsFun_mdifferentiable φ)) (fun _ _ heq ↦ koenigsFun_injective
      φ (mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) heq)) hg_abel hg_star
  refine ⟨φ, hpar, hzs, hdom, hsemi, ⟨Φ, hΦ, fun t ht ↦ mem_discCentralizer_iff_forall.mpr fun z ↦
    koenigsFun_injective φ ?_, fun h1 ↦ I_ne_zero ?_⟩, ?_, fun hemb ↦ ?_⟩
  · have hmul (u : unitDisc) : koenigsFun φ (semigroupSelfMap hΦ ht u) =
        koenigsFun φ u + (t : ℂ) * I := by
      obtain ⟨v, hv⟩ := hg_star (g_vert u) ⟨u, rfl⟩ t ht
      have hval := Function.invFunOn_eq ⟨v.1, v.2, (discToComplexFun_apply g_vert v).trans hv⟩
      have hinv : Φ t u.1 = Function.invFunOn (discToComplexFun g_vert) unitDisc
          (g_vert u + (t : ℂ)) := hΦ_inv t ht u
      rw [← hinv, discToComplexFun_apply_of_mem _ (hΦ.mapsTo ht u.2)] at hval
      have h1 := congrArg (I * ·) hval; dsimp only [g_vert] at h1
      rwa [mul_add, ← mul_assoc, ← mul_assoc, show I * -I = 1 by simp, one_mul, one_mul,
        mul_comm I] at h1
    rw [koenigsFun_intertwine_of_isNonElliptic hpar.1, hmul z, hmul (φ z),
      koenigsFun_intertwine_of_isNonElliptic hpar.1]; ring
  · have h2 := DFunLike.congr_fun (hΦ_one.symm.trans h1) ⟨0, zero_mem_unitDisc⟩
    have h3 := koenigsFun_tMap φ hpar.1 ⟨I, by simpa using hI_mem 1 zero_le_one⟩
      ⟨0, zero_mem_unitDisc⟩
    change koenigsFun φ (ψ₁ _) = _ at h3; rw [h2] at h3; simpa using h3.symm
  · rw [accPt_iff_nhds]; intro U hU
    let f : ℝ → UnivalentSelfMap unitDisc := fun t ↦
      (tMap φ hpar.1 ⟨((max t 0 : ℝ) : ℂ) * I, hI_mem (max t 0) (le_max_right _ _)⟩ : _)
    have hf0 : f 0 = 1 := (congrArg (fun x ↦ (tMap φ hpar.1 x : UnivalentSelfMap unitDisc))
      (Subtype.ext (by simp))).trans (congrArg Subtype.val (tMap_zero φ hpar.1))
    have hf_cont : Continuous f := continuous_subtype_val.comp
      ((continuous_tMap φ hpar.1).comp (Continuous.subtype_mk (by fun_prop) _))
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp (hf_cont.continuousAt.tendsto (hf0 ▸ hU))
    refine ⟨f (δ / 2), ⟨hδU (by simp [abs_of_pos hδ]; linarith), (tMap φ hpar.1 _).2⟩, fun h1 ↦ ?_⟩
    have him := congrArg (fun x : koenigsShiftSemigroup φ ↦ x.1.im) (tMap_injective φ hpar.1
      (Subtype.ext (h1.trans (congrArg Subtype.val (tMap_zero φ hpar.1)).symm)))
    simp at him; linarith [le_max_left (δ / 2) 0, half_pos hδ]
  · obtain ⟨k, _, _, hkt⟩ := hsemi ▸ mem_koenigsShiftSemigroup_iff.mpr fun w hw ↦ by
      simpa using (isEmbeddable_iff_starlike_koenigsDom hpar.1).mp hemb w hw (1 / 2) (by norm_num)
    have hre : (k : ℝ) = 1 / 2 := by simpa using (congrArg Complex.re hkt).symm
    exact (le_or_gt k 0).elim (fun hk ↦ by linarith [show (k : ℝ) ≤ 0 from mod_cast hk])
      fun hk ↦ by linarith [show (1 : ℝ) ≤ k from mod_cast hk]

end ExampleNonNon

/-! ### Explicit Koebe–Cayley Semigroup and UHP Star Lift -/

section KoebeStarLift

/-- Disc semigroup generated by `G₀(z) = -z (1 + z) / (1 - z)` via `s = (1 - z) / (1 + z)`. -/
@[expose] def koebeLiftDiscSemigroup (t : ℝ) (z : ℂ) : ℂ :=
  let s := (1 - z) / (1 + z)
  let st := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - Real.exp (-t) + Real.exp (-t) * s ^ 2))
  (1 - st) / (1 + st)

/-- Definitional equation for `koebeLiftDiscSemigroup`. -/
theorem koebeLiftDiscSemigroup_def : koebeLiftDiscSemigroup = fun (t : ℝ) (z : ℂ) ↦
    let s := (1 - z) / (1 + z)
    let st := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - Real.exp (-t) + Real.exp (-t) * s ^ 2))
    (1 - st) / (1 + st) := rfl

/-- Evaluation formula for `koebeLiftDiscSemigroup`. -/
theorem koebeLiftDiscSemigroup_apply (t : ℝ) (z : ℂ) : koebeLiftDiscSemigroup t z =
    let s := (1 - z) / (1 + z)
    let st := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - Real.exp (-t) + Real.exp (-t) * s ^ 2))
    (1 - st) / (1 + st) := rfl

private lemma one_add_ne_zero' {z : ℂ} (hz : z ∈ unitDisc) : (1 : ℂ) + z ≠ 0 := fun h ↦ by
  simpa [eq_neg_of_add_eq_zero_right h] using mem_unitDisc_iff.mp hz
private lemma one_sub_ne_zero' {z : ℂ} (hz : z ∈ unitDisc) : (1 : ℂ) - z ≠ 0 := fun h ↦ by
  simpa [(sub_eq_zero.mp h).symm] using mem_unitDisc_iff.mp hz
private lemma cayley_re_pos {z : ℂ} (hz : z ∈ unitDisc) : 0 < ((1 - z) / (1 + z)).re := by
  have hn : Complex.normSq z < 1 :=
    Complex.normSq_eq_norm_sq z ▸ by nlinarith [mem_unitDisc_iff.mp hz, norm_nonneg z]
  rw [Complex.div_re, ← add_div, Complex.normSq_apply] at *
  exact div_pos (by simp; nlinarith) (Complex.normSq_pos.mpr (one_add_ne_zero' hz))
private lemma cayley_ball {s : ℂ} (hs : 0 < s.re) :
    (1 : ℂ) + s ≠ 0 ∧ (1 - s) / (1 + s) ∈ unitDisc :=
  have h1s : (1 : ℂ) + s ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  ⟨h1s, mem_unitDisc_iff.mpr <| by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1s), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; nlinarith⟩
private lemma cayley_invol {u : ℂ} (hu : (1 : ℂ) + u ≠ 0) :
    (1 - (1 - u) / (1 + u)) / (1 + (1 - u) / (1 + u)) = u := by field_simp [hu]; ring
private lemma w_slit {t : ℝ} (ht : 0 ≤ t) {s : ℂ} (hs : 0 < s.re) :
    1 - (Real.exp (-t) : ℂ) + (Real.exp (-t) : ℂ) * s ^ 2 ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (or_iff_not_imp_right.mpr fun him ↦ ?_)
  simp only [not_not, add_im, sub_im, one_im, ofReal_im, sub_self, mul_im, zero_mul, add_zero,
    zero_add, ofReal_re, sq] at him
  have hs_im : s.im = 0 := (mul_eq_zero.mp (show s.re * s.im = 0 by
    linarith [(mul_eq_zero.mp him).resolve_left (Real.exp_ne_zero _)])).resolve_left hs.ne'
  simp only [add_re, sub_re, one_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, sq, hs_im]
  nlinarith [sq_pos_of_pos hs, Real.exp_pos (-t), Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]
private lemma half_log_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (Complex.exp ((1 / 2 : ℂ) * Complex.log w)).re := by
  have hlt := Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hw).imp le_of_lt id)
  rw [Complex.exp_re]; refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  simp [Complex.log_im]; constructor <;> linarith [Complex.neg_pi_lt_arg w]
private lemma half_log_sq {w : ℂ} (hw : w ≠ 0) :
    (Complex.exp ((1 / 2 : ℂ) * Complex.log w)) ^ 2 = w := by
  rw [sq, ← Complex.exp_add, ← two_mul, ← mul_assoc]; simp [Complex.exp_log hw]
private lemma half_log_sq_eq {s : ℂ} (hs : 0 < s.re) :
    Complex.exp ((1 / 2 : ℂ) * Complex.log (s ^ 2)) = s :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp
    (half_log_sq (pow_ne_zero 2 fun h ↦ by simp [h] at hs))).resolve_right fun h ↦ by
      have := half_log_pos (by simpa using w_slit (t := 0) le_rfl hs)
      rw [h, neg_re] at this; linarith

/-- `koebeLiftDiscSemigroup` is a continuous one-parameter holomorphic semigroup on `unitDisc`. -/
theorem isHolomorphicSemigroup_koebeLiftDiscSemigroup :
    Complex.IsHolomorphicSemigroup koebeLiftDiscSemigroup := by
  have h0 : EqOn (koebeLiftDiscSemigroup 0) id unitDisc := fun z hz ↦ by
    dsimp only [koebeLiftDiscSemigroup, id]
    simp only [neg_zero, Real.exp_zero, ofReal_one, sub_self, zero_add, one_mul,
      half_log_sq_eq (cayley_re_pos hz), cayley_invol (one_add_ne_zero' hz)]
  refine Complex.isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦ ⟨fun z hz ↦ ?_, fun _ hz ↦
    (cayley_ball (half_log_pos (w_slit ht (cayley_re_pos hz)))).2⟩, h0, ?_, ?_⟩
  · have hslit := w_slit ht (cayley_re_pos hz)
    have hd := ((((((differentiableAt_id.const_sub 1).div (differentiableAt_id.const_add 1)
      (one_add_ne_zero' hz)).pow 2).const_mul _).const_add _).clog hslit).const_mul
      (1 / 2 : ℂ) |>.cexp
    exact ((hd.const_sub 1).div (hd.const_add 1)
      (cayley_ball (half_log_pos hslit)).1).differentiableWithinAt
  · intro t _ s hs z hz; have hslit := w_slit hs (cayley_re_pos hz)
    dsimp only [koebeLiftDiscSemigroup, Function.comp_apply]
    rw [cayley_invol (cayley_ball (half_log_pos hslit)).1,
      half_log_sq (Complex.slitPlane_ne_zero hslit),
      show 1 - (Real.exp (-t) : ℂ) + (Real.exp (-t) : ℂ) *
          (1 - (Real.exp (-s) : ℂ) + (Real.exp (-s) : ℂ) * ((1 - z) / (1 + z)) ^ 2) =
        1 - (Real.exp (-(t + s)) : ℂ) + (Real.exp (-(t + s)) : ℂ) * ((1 - z) / (1 + z)) ^ 2 by
          rw [neg_add, Real.exp_add, ofReal_mul]; ring]
  · rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hKD hK_cpt
    let S : Set (ℝ × ℂ) := Icc 0 1 ×ˢ K
    have hslit p (hp : p ∈ S) := w_slit hp.1.1 (cayley_re_pos (hKD hp.2))
    have hw_cont : ContinuousOn (fun p : ℝ × ℂ ↦ 1 - (Real.exp (-p.1) : ℂ) +
        (Real.exp (-p.1) : ℂ) * ((1 - p.2) / (1 + p.2)) ^ 2) S := by
      fun_prop (disch := intro (p : ℝ × ℂ) (hp : p ∈ S); exact one_add_ne_zero' (hKD hp.2))
    have hst := (continuousOn_const (c := (1 / 2 : ℂ)).mul (hw_cont.clog hslit)).cexp
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc.prod
      hK_cpt).uniformContinuousOn_of_continuous ((continuousOn_const.sub hst).div
      (continuousOn_const.add hst) fun p hp ↦ (cayley_ball (half_log_pos (hslit p hp))).1 :
        ContinuousOn (fun p : ℝ × ℂ ↦ koebeLiftDiscSemigroup p.1 p.2) S)) ε hε
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
      (lt_min hδ zero_lt_one))] with t ht_nn htb z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht_nn] at htb
    rw [← h0 (hKD hz), dist_comm]
    exact hδu (t, z) ⟨⟨ht_nn, (htb.trans_le (min_le_right _ _)).le⟩, hz⟩
      (0, z) ⟨⟨le_rfl, zero_le_one⟩, hz⟩ <| by
        simpa [Prod.dist_eq, Real.dist_eq, abs_of_nonneg ht_nn] using
          ⟨htb.trans_le (min_le_left _ _), hδ⟩

/-- `koebeLiftDiscSemigroup t` fixes `0` for every `t : ℝ`. -/
@[simp] theorem koebeLiftDiscSemigroup_zero (t : ℝ) : koebeLiftDiscSemigroup t 0 = 0 := by
  dsimp only [koebeLiftDiscSemigroup]; simp [Complex.log_one]

/-- `koebeLiftDiscSemigroup 1` is not the identity on `unitDisc`. -/
theorem koebeLiftDiscSemigroup_one_ne_id :
    ¬ EqOn (koebeLiftDiscSemigroup 1) id unitDisc := fun h ↦ by
  have hz : (1 / 2 : ℂ) ∈ unitDisc := by rw [mem_unitDisc_iff]; norm_num
  have hslit := w_slit zero_le_one (cayley_re_pos hz)
  have hsq : ((1 - koebeLiftDiscSemigroup 1 (1 / 2)) / (1 + koebeLiftDiscSemigroup 1 (1 / 2))) ^ 2 =
      1 - (Real.exp (-1) : ℂ) + (Real.exp (-1) : ℂ) * ((1 - (1 / 2 : ℂ)) / (1 + (1 / 2))) ^ 2 := by
    dsimp only [koebeLiftDiscSemigroup]; rw [cayley_invol (cayley_ball (half_log_pos hslit)).1,
      half_log_sq (Complex.slitPlane_ne_zero hslit)]
  have hre := congrArg Complex.re (h hz ▸ hsq)
  simp only [sub_re, one_re, add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at hre
  norm_num at hre; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

/-- Infinitesimal generator of `koebeLiftDiscSemigroup` on `unitDisc` is `-z (1 + z) / (1 - z)`. -/
theorem hasDerivAt_koebeLiftDiscSemigroup_zero {z : ℂ} (hz : z ∈ unitDisc) :
    HasDerivAt (fun t : ℝ ↦ koebeLiftDiscSemigroup t z) (-z * ((1 + z) / (1 - z))) 0 := by
  have hs_pos := cayley_re_pos hz; set s : ℂ := (1 - z) / (1 + z)
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs_pos; simp at hs_pos
  let wℂ : ℂ → ℂ := fun t ↦ 1 - Complex.exp (-t) + Complex.exp (-t) * s ^ 2
  let hd_exp := (hasDerivAt_neg (0 : ℂ)).cexp
  have hwℂ_d : HasDerivAt wℂ (1 - s ^ 2) 0 := (((hasDerivAt_const (0 : ℂ) 1).sub hd_exp).add
    (hd_exp.mul_const _)).congr_deriv (by simp; ring)
  have hw0 : wℂ 0 = s ^ 2 := by simp [wℂ]
  have hst0 := hw0.symm ▸ half_log_sq_eq hs_pos
  have hslit0 : wℂ 0 ∈ Complex.slitPlane := by simpa [wℂ] using w_slit (t := 0) le_rfl hs_pos
  have hd := ((hwℂ_d.clog hslit0).const_mul (1 / 2 : ℂ)).cexp
  rw [hw0, half_log_sq_eq hs_pos] at hd
  exact ((((hd.const_sub 1).div (hd.const_add 1)
    (hst0 ▸ (cayley_ball hs_pos).1)).comp_ofReal).congr_deriv (by
      rw [hst0]; dsimp only [s]; field_simp [one_add_ne_zero' hz, one_sub_ne_zero' hz,
        (cayley_ball hs_pos).1, hs_ne]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by
      dsimp only [koebeLiftDiscSemigroup, wℂ, Pi.div_apply]; rw [← ofReal_neg, ofReal_exp])

/-- Semigroup velocity of `koebeLiftDiscSemigroup` equals `-z * ((1 + z) / (1 - z))`. -/
theorem semigroupVelocity_koebeLiftDiscSemigroup {z : ℂ} (hz : z ∈ unitDisc) :
    Complex.semigroupVelocity koebeLiftDiscSemigroup z = -z * ((1 + z) / (1 - z)) :=
  UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) (by
    simpa [isHolomorphicSemigroup_koebeLiftDiscSemigroup.zero_apply hz] using
      isHolomorphicSemigroup_koebeLiftDiscSemigroup
        |>.isInfinitesimalGeneratorOf_neg_semigroupVelocity.hasDerivWithinAt hz le_rfl)
    (hasDerivAt_koebeLiftDiscSemigroup_zero hz).hasDerivWithinAt

private lemma uhpStar_lift_exists : ∃ Ψ : ℝ → ℂ → ℂ, IsHolomorphicSemigroupUHP Ψ ∧
    (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, Ψ t (w + 1) = Ψ t w + 1) ∧ (∀ t ≥ 0,
    ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ t w) = koebeLiftDiscSemigroup t (expTwoPiI w)) ∧
    ∀ Ψ', IsHolomorphicSemigroupUHP Ψ' → (∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet, expTwoPiI (Ψ' t w) =
      koebeLiftDiscSemigroup t (expTwoPiI w)) → ∀ t ≥ 0, Set.EqOn (Ψ' t) (Ψ t) upperHalfPlaneSet :=
  existsUnique_uhpSemigroup_of_discSemigroup_fixZero isHolomorphicSemigroup_koebeLiftDiscSemigroup
    fun t _ ↦ koebeLiftDiscSemigroup_zero t

/-- The UHP star semigroup `Ψ^*_t` lifting `koebeLiftDiscSemigroup` via `expTwoPiI`. -/
def uhpStarSemigroup : ℝ → ℂ → ℂ := uhpStar_lift_exists.choose

/-- `uhpStarSemigroup` is a continuous one-parameter holomorphic semigroup on UHP. -/
theorem isHolomorphicSemigroupUHP_uhpStarSemigroup : IsHolomorphicSemigroupUHP uhpStarSemigroup :=
  uhpStar_lift_exists.choose_spec.1

/-- `uhpStarSemigroup` commutes with unit horizontal translation on `upperHalfPlaneSet`. -/
theorem uhpStarSemigroup_add_one {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpStarSemigroup t (w + 1) = uhpStarSemigroup t w + 1 :=
  uhpStar_lift_exists.choose_spec.2.1 t ht w hw

/-- Exponential intertwining between `uhpStarSemigroup` and `koebeLiftDiscSemigroup`. -/
theorem expTwoPiI_uhpStarSemigroup {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    expTwoPiI (uhpStarSemigroup t w) = koebeLiftDiscSemigroup t (expTwoPiI w) :=
  uhpStar_lift_exists.choose_spec.2.2.1 t ht w hw

/-- Uniqueness of `uhpStarSemigroup` among UHP semigroups lifting `koebeLiftDiscSemigroup`. -/
theorem eqOn_uhpStarSemigroup_of_lift {Ψ' : ℝ → ℂ → ℂ} (hΨ' : IsHolomorphicSemigroupUHP Ψ')
    (hlift' : ∀ t ≥ 0, ∀ w ∈ upperHalfPlaneSet,
      expTwoPiI (Ψ' t w) = koebeLiftDiscSemigroup t (expTwoPiI w)) {t : ℝ} (ht : 0 ≤ t) :
    Set.EqOn (Ψ' t) (uhpStarSemigroup t) upperHalfPlaneSet :=
  uhpStar_lift_exists.choose_spec.2.2.2 Ψ' hΨ' hlift' t ht

/-- Infinitesimal generator `-(1 / (2π)) cot(π w)` of `uhpStarSemigroup`. -/
@[expose] def uhpStarGenerator (w : ℂ) : ℂ :=
  -(1 / (2 * Real.pi : ℂ)) * (Complex.cos (Real.pi * w) / Complex.sin (Real.pi * w))

/-- Definitional characterization of `uhpStarGenerator`. -/
theorem uhpStarGenerator_def : uhpStarGenerator = fun w : ℂ ↦
    -(1 / (2 * Real.pi : ℂ)) * (Complex.cos (Real.pi * w) / Complex.sin (Real.pi * w)) := rfl

/-- Evaluation formula for `uhpStarGenerator`. -/
@[simp] theorem uhpStarGenerator_apply (w : ℂ) : uhpStarGenerator w =
    -(1 / (2 * Real.pi : ℂ)) * (Complex.cos (Real.pi * w) / Complex.sin (Real.pi * w)) := rfl

/-- `sin (π w) ≠ 0` on `upperHalfPlaneSet`. -/
lemma sin_pi_mul_ne_zero_of_uhp {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    Complex.sin (Real.pi * w) ≠ 0 := fun h0 ↦
  let ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0; (mem_upperHalfPlaneSet_iff.mp hw).ne'
    (by simpa using congrArg Complex.im (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by rw [hk]; ring) : w = k))

/-- `cos (π w) ≠ 0` on `upperHalfPlaneSet`. -/
lemma cos_pi_mul_ne_zero_of_uhp {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    Complex.cos (Real.pi * w) ≠ 0 := fun h0 ↦
  let ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0; (mem_upperHalfPlaneSet_iff.mp hw).ne'
    (by simpa using congrArg Complex.im (mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
      (by rw [hk]; ring) : w = (2 * (k : ℂ) + 1) / 2))

/-- On `upperHalfPlaneSet`, `uhpStarGenerator` is `(i/(2π)) (1 + e^{2πiw}) / (1 - e^{2πiw})`. -/
theorem uhpStarGenerator_eq_expTwoPiI {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpStarGenerator w = (I / (2 * Real.pi)) * ((1 + expTwoPiI w) / (1 - expTwoPiI w)) := by
  let u : ℂ := Complex.exp (Real.pi * w * I); have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_sq : u ^ 2 = expTwoPiI w := by
    rw [sq, ← Complex.exp_add, expTwoPiI_apply]; congr 1; ring
  have h1 : (1 : ℂ) - u ^ 2 ≠ 0 := hu_sq ▸ one_sub_ne_zero' (expTwoPiI_mem_unitDisc_iff.mpr hw)
  have h2 : u⁻¹ - u ≠ 0 := fun h ↦ h1 <| by field_simp [hu_ne] at h; linear_combination h
  rw [uhpStarGenerator_apply, ← hu_sq, ← mul_div_mul_left (Complex.cos _) (Complex.sin _)
    two_ne_zero, Complex.two_cos, Complex.two_sin]; simp only [neg_mul, Complex.exp_neg]
  rw [show (u + u⁻¹) / ((u⁻¹ - u) * I) = -I * ((1 + u ^ 2) / (1 - u ^ 2)) by
    field_simp [hu_ne, h1, h2, I_ne_zero]; ring_nf; simp [I_sq]; ring]; ring

/-- `uhpStarGenerator` vanishes nowhere on `upperHalfPlaneSet`. -/
theorem uhpStarGenerator_ne_zero {w : ℂ} (hw : w ∈ upperHalfPlaneSet) : uhpStarGenerator w ≠ 0 :=
  uhpStarGenerator_apply w ▸ mul_ne_zero (neg_ne_zero.mpr <| div_ne_zero one_ne_zero
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (div_ne_zero (cos_pi_mul_ne_zero_of_uhp hw) (sin_pi_mul_ne_zero_of_uhp hw))

private def koebeC (z : ℂ) : ℂ := (1 + z) / (1 - z)
private lemma koebeC_isCaratheodory : Complex.IsCaratheodoryOnDisc koebeC :=
  Complex.isCaratheodoryOnDisc_iff.mpr ⟨(differentiableOn_const 1 |>.add differentiableOn_id).div
    (differentiableOn_const 1 |>.sub differentiableOn_id) (fun _ hz ↦ one_sub_ne_zero' hz),
    fun z hz ↦ le_of_lt <| by
      rw [koebeC, show (1 + z) / (1 - z) = (1 - (-z)) / (1 + (-z)) by ring]
      exact cayley_re_pos (by simpa [mem_unitDisc_iff] using hz)⟩
private lemma uhpStar_gen_data : (∀ w ∈ upperHalfPlaneSet, uhpSemigroupGenerator
      uhpStarSemigroup w = (I / (2 * Real.pi)) * koebeC (expTwoPiI w)) ∧
    (∀ w ∈ upperHalfPlaneSet, uhpSemigroupGenerator uhpStarSemigroup w = uhpStarGenerator w) :=
  let ⟨_, _, hp_vel, hp_gen⟩ := exists_caratheodory_generator_of_semigroupLift
    isHolomorphicSemigroup_koebeLiftDiscSemigroup (fun t _ ↦ koebeLiftDiscSemigroup_zero t)
    isHolomorphicSemigroupUHP_uhpStarSemigroup fun _ ht _ hw ↦ expTwoPiI_uhpStarSemigroup ht hw
  have h1 w (hw : w ∈ upperHalfPlaneSet) : uhpSemigroupGenerator uhpStarSemigroup w =
      (I / (2 * Real.pi)) * koebeC (expTwoPiI w) := by
    have hz := expTwoPiI_mem_unitDisc_iff.mpr hw
    rw [hp_gen w hw, mul_left_cancel₀ (neg_ne_zero.mpr (expTwoPiI_ne_zero w))
      ((hp_vel _ hz).symm.trans (semigroupVelocity_koebeLiftDiscSemigroup hz))]; rfl
  ⟨h1, fun w hw ↦ by rw [h1 w hw, uhpStarGenerator_eq_expTwoPiI hw]; rfl⟩

/-- `uhpSemigroupGenerator uhpStarSemigroup` equals `uhpStarGenerator` on `upperHalfPlaneSet`. -/
theorem uhpSemigroupGenerator_uhpStarSemigroup_eq {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpSemigroupGenerator uhpStarSemigroup w = uhpStarGenerator w := uhpStar_gen_data.2 w hw

/-- `uhpStarGenerator` is the infinitesimal generator of `uhpStarSemigroup`. -/
theorem isInfinitesimalGeneratorUHPOf_uhpStarGenerator :
    IsInfinitesimalGeneratorUHPOf uhpStarGenerator uhpStarSemigroup :=
  have hb := isInfinitesimalGeneratorUHPOf_iff.mp
    isHolomorphicSemigroupUHP_uhpStarSemigroup.isInfinitesimalGeneratorUHPOf
  isInfinitesimalGeneratorUHPOf_iff.mpr ⟨hb.1, fun w hw ↦ by
      rw [uhpStarGenerator_def]; fun_prop (disch := exact sin_pi_mul_ne_zero_of_uhp hw),
    fun w hw ↦ uhpSemigroupGenerator_uhpStarSemigroup_eq hw ▸ hb.2.2.1 w hw, fun w hw t ht ↦
    uhpSemigroupGenerator_uhpStarSemigroup_eq
      (isHolomorphicSemigroupUHP_uhpStarSemigroup.mem_uhp ht hw) ▸ hb.2.2.2 w hw t ht⟩

private lemma uhpStar_periodicity :
    koebeC 0 ≠ 0 ∧ IsNonEllipticSemigroupUHP uhpStarSemigroup ∧
    ∀ w ∈ upperHalfPlaneSet, uhpKoenigsMap uhpStarSemigroup (w + 1) =
      uhpKoenigsMap uhpStarSemigroup w + 2 * Real.pi / (I * koebeC 0) :=
  koenigs_periodicity_of_uhpLift isHolomorphicSemigroup_koebeLiftDiscSemigroup
    ⟨1, one_pos, koebeLiftDiscSemigroup_one_ne_id⟩ isHolomorphicSemigroupUHP_uhpStarSemigroup
    (fun _ ht _ hw ↦ expTwoPiI_uhpStarSemigroup ht hw) koebeC_isCaratheodory
    (fun _ hz ↦ semigroupVelocity_koebeLiftDiscSemigroup hz) uhpStar_gen_data.1

/-- `uhpStarSemigroup` is non-elliptic, parabolic, and of zero hyperbolic step with Denjoy–Wolff
point at `∞` (`Complex.denjoyWolffPt = 1`). -/
theorem isParabolicZeroStepUHP_uhpStarSemigroup :
    IsNonEllipticSemigroupUHP uhpStarSemigroup ∧ IsParabolicSemigroupUHP uhpStarSemigroup ∧
    IsParabolicZeroStepUHP uhpStarSemigroup ∧
    Complex.denjoyWolffPt (uhpSemigroupToDisc uhpStarSemigroup) = 1 ∧
    HolSelfMap.IsParabolic
      (semigroupSelfMap isHolomorphicSemigroupUHP_uhpStarSemigroup.toDisc zero_le_one).toHolMap ∧
    HolSelfMap.IsZeroHyperbolicStep (semigroupSelfMap
      isHolomorphicSemigroupUHP_uhpStarSemigroup.toDisc zero_le_one).toHolMap :=
  have hpar := isParabolic_uhpLift_and_zeroStep_of_not_imag_const
    isHolomorphicSemigroup_koebeLiftDiscSemigroup ⟨1, one_pos, koebeLiftDiscSemigroup_one_ne_id⟩
    isHolomorphicSemigroupUHP_uhpStarSemigroup (fun _ ht _ hw ↦ expTwoPiI_uhpStarSemigroup ht hw)
    koebeC_isCaratheodory (fun _ hz ↦ semigroupVelocity_koebeLiftDiscSemigroup hz)
    uhpStar_gen_data.1
  let ⟨_, h0hs, hzs⟩ := hpar.2.2.2 fun ⟨_, hb⟩ ↦ by
    simpa [koebeC] using congrArg Complex.re (hb 0 zero_mem_unitDisc)
  ⟨uhpStar_periodicity.2.1, hpar.1, h0hs, hpar.2.1, hpar.2.2.1, hzs⟩

/-- Limit of `uhpStarGenerator w` as `w.im → +∞` equals `i / (2π)`. -/
theorem tendsto_uhpStarGenerator_im_atTop :
    Tendsto uhpStarGenerator (comap Complex.im atTop) (𝓝 (I / (2 * Real.pi))) := by
  have hlim := (tendsto_generator_im_atTop_eq isHolomorphicSemigroup_koebeLiftDiscSemigroup
    koebeC_isCaratheodory (fun _ hz ↦ semigroupVelocity_koebeLiftDiscSemigroup hz)
    uhpStar_gen_data.1).1
  rw [show koebeC 0 = 1 by simp [koebeC], mul_one] at hlim
  exact hlim.congr' (eventually_comap.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ hy w hwy ↦
    uhpSemigroupGenerator_uhpStarSemigroup_eq (show 0 < w.im from hwy ▸ hy)))

/-- Normalized Koenigs map `h_*` of `uhpStarSemigroup` with `h_*(i) = 2 log(cosh π)`. -/
@[expose] def uhpStarKoenigs (w : ℂ) : ℂ := uhpKoenigsMap uhpStarSemigroup w -
  uhpKoenigsMap uhpStarSemigroup I + 2 * (Real.log (Real.cosh Real.pi) : ℂ)

/-- Definitional characterization of `uhpStarKoenigs`. -/
theorem uhpStarKoenigs_def : uhpStarKoenigs = fun w : ℂ ↦ uhpKoenigsMap uhpStarSemigroup w -
    uhpKoenigsMap uhpStarSemigroup I + 2 * (Real.log (Real.cosh Real.pi) : ℂ) := rfl

/-- Evaluation formula for `uhpStarKoenigs`. -/
theorem uhpStarKoenigs_apply (w : ℂ) : uhpStarKoenigs w = uhpKoenigsMap uhpStarSemigroup w -
    uhpKoenigsMap uhpStarSemigroup I + 2 * (Real.log (Real.cosh Real.pi) : ℂ) := rfl

/-- Normalization value `uhpStarKoenigs I = 2 log(cosh π)`. -/
theorem uhpStarKoenigs_I : uhpStarKoenigs I = 2 * (Real.log (Real.cosh Real.pi) : ℂ) := by
  simp [uhpStarKoenigs_apply]

/-- Derivative of `uhpStarKoenigs` on `upperHalfPlaneSet`: `-2π sin(π w) / cos(π w)`. -/
theorem hasDerivAt_uhpStarKoenigs {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    HasDerivAt uhpStarKoenigs
      (-2 * Real.pi * (Complex.sin (Real.pi * w) / Complex.cos (Real.pi * w))) w := by
  refine (((hasDerivAt_uhpKoenigsMap isParabolicZeroStepUHP_uhpStarSemigroup.1 hw).sub_const _
    ).add_const _).congr_deriv ?_
  rw [uhpSemigroupGenerator_uhpStarSemigroup_eq hw, uhpStarGenerator_apply]
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, cos_pi_mul_ne_zero_of_uhp hw,
    sin_pi_mul_ne_zero_of_uhp hw]

/-- `uhpStarKoenigs` is holomorphic on `upperHalfPlaneSet`. -/
theorem uhpStarKoenigs_differentiableOn : DifferentiableOn ℂ uhpStarKoenigs upperHalfPlaneSet :=
  fun _ hw ↦ (hasDerivAt_uhpStarKoenigs hw).differentiableAt.differentiableWithinAt

/-- `uhpStarKoenigs` is univalent on `upperHalfPlaneSet`. -/
theorem uhpStarKoenigs_injOn : InjOn uhpStarKoenigs upperHalfPlaneSet := fun w₁ hw₁ w₂ hw₂ h ↦ by
  have hne := isParabolicZeroStepUHP_uhpStarSemigroup.1
  have hc := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  have hsub : uhpKoenigsMap uhpStarSemigroup w₁ = uhpKoenigsMap uhpStarSemigroup w₂ := by
    rw [uhpStarKoenigs_apply, uhpStarKoenigs_apply] at h; linear_combination h
  exact hc.injOn (mem_upperHalfPlaneSet_iff.mp hw₁) (mem_upperHalfPlaneSet_iff.mp hw₂) <|
    (Complex.isKoenigsMap_iff.mp (hne.1.isNonElliptic_iff_toDisc.mp hne
      ).isKoenigsMap_koenigsMap.1).2.1 (hc.mapsTo (mem_upperHalfPlaneSet_iff.mp hw₁))
      (hc.mapsTo (mem_upperHalfPlaneSet_iff.mp hw₂)) hsub

/-- Abel intertwining equation `uhpStarKoenigs (uhpStarSemigroup t w) = uhpStarKoenigs w + t`. -/
theorem uhpStarKoenigs_semigroup {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpStarKoenigs (uhpStarSemigroup t w) = uhpStarKoenigs w + (t : ℂ) := by
  rw [uhpStarKoenigs_apply, uhpStarKoenigs_apply,
    uhpKoenigsMap_apply_semigroup isParabolicZeroStepUHP_uhpStarSemigroup.1 ht hw]; ring

/-- Periodicity `uhpStarKoenigs (w + 1) = uhpStarKoenigs w - 2π i` on `upperHalfPlaneSet`. -/
theorem uhpStarKoenigs_add_one {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    uhpStarKoenigs (w + 1) = uhpStarKoenigs w - 2 * Real.pi * I := by
  have hper := uhpStar_periodicity.2.2 w hw
  rw [show koebeC 0 = 1 by simp [koebeC], mul_one] at hper
  rw [uhpStarKoenigs_apply, uhpStarKoenigs_apply, hper, div_eq_mul_inv, inv_I]; ring

/-- Closed-form exponential identity `exp(h_*(w) / 2) = cos(π w)` on `upperHalfPlaneSet`. -/
theorem exp_half_uhpStarKoenigs {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    Complex.exp (uhpStarKoenigs w / 2) = Complex.cos (Real.pi * w) := by
  let F : ℂ → ℂ := fun u ↦ Complex.exp (uhpStarKoenigs u / 2) / Complex.cos (Real.pi * u)
  have hD u (hu : u ∈ upperHalfPlaneSet) : HasDerivAt F 0 u := (((hasDerivAt_uhpStarKoenigs
    hu).div_const 2).cexp.div ((Complex.hasDerivAt_cos (Real.pi * u)).comp u ((hasDerivAt_id u
    ).const_mul (Real.pi : ℂ))) (cos_pi_mul_ne_zero_of_uhp hu)).congr_deriv (by
      dsimp only [Function.comp_apply]; field_simp [cos_pi_mul_ne_zero_of_uhp hu]; ring)
  refine (div_eq_one_iff_eq (cos_pi_mul_ne_zero_of_uhp hw)).mp
    ((isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero convex_upperHalfPlaneSet.isPreconnected
      (fun u hu ↦ (hD u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hD u hu).deriv) hw I_mem_upperHalfPlaneSet).trans ?_)
  dsimp only [F]; rw [uhpStarKoenigs_I, mul_div_cancel_left₀ _ two_ne_zero, ← ofReal_exp,
    Real.exp_log (Real.cosh_pos _), Complex.cos_mul_I, ← ofReal_cosh,
    div_self (ofReal_ne_zero.mpr (Real.cosh_pos _).ne')]

/-- Image of `upperHalfPlaneSet` under `uhpStarKoenigs`: `ℂ \ ⋃ k : ℤ, (-∞, 0] + 2π i k`. -/
theorem image_uhpStarKoenigs_upperHalfPlaneSet :
    uhpStarKoenigs '' upperHalfPlaneSet =
      (⋃ k : ℤ, {ζ : ℂ | ζ.re ≤ 0 ∧ ζ.im = 2 * Real.pi * k})ᶜ := by
  ext ζ; constructor
  · rintro ⟨w, hw, rfl⟩ hmem; obtain ⟨k, hk_re, hk_im⟩ := mem_iUnion.mp hmem
    set x := Real.pi * w.re; set y := Real.pi * w.im
    have hy : 0 < y := mul_pos Real.pi_pos (mem_upperHalfPlaneSet_iff.mp hw)
    have hpiw : Complex.cos (Real.pi * w) =
        ↑(Real.cos x * Real.cosh y) - ↑(Real.sin x * Real.sinh y) * I := by
      rw [show Real.pi * w = ↑x + ↑y * I from Complex.ext (by simp [x]) (by simp [y]),
        Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cosh, ← ofReal_sinh,
        ← ofReal_cos, ← ofReal_sin]; push_cast; ring
    have heq := hpiw.symm.trans (exp_half_uhpStarKoenigs hw).symm
    have him := congrArg Complex.im heq
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_sub, Complex.exp_im, show (uhpStarKoenigs w / 2).im = (k : ℝ) * Real.pi by
        simp [hk_im]; ring, Real.sin_int_mul_pi, mul_zero] at him
    have hsin0 : Real.sin x = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp him)).resolve_right (Real.sinh_pos_iff.mpr hy).ne'
    have hcos1 : |Real.cos x| = 1 :=
      abs_eq zero_le_one |>.mpr (sq_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq x]))
    have hnorm : Real.cosh y = Real.exp ((uhpStarKoenigs w).re / 2) := by
      have hn := congrArg norm heq; rw [hsin0, zero_mul, ofReal_zero, zero_mul, sub_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, hcos1, one_mul,
        abs_of_pos (Real.cosh_pos y), Complex.norm_exp,
        show (uhpStarKoenigs w / 2).re = (uhpStarKoenigs w).re / 2 by simp] at hn; exact hn
    linarith [Real.exp_le_one_iff.mpr (by linarith : (uhpStarKoenigs w).re / 2 ≤ 0),
      Real.one_lt_cosh.mpr hy.ne']
  · intro hnot; let z : ℂ := Complex.exp (ζ / 2)
    have hns : ¬ (z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1) := fun ⟨him, hlo, hhi⟩ ↦ by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp <| (mul_eq_zero.mp (by
        simpa [z, Complex.exp_im, div_im] using him)).resolve_left (Real.exp_ne_zero (ζ.re / 2))
      have h1 : Real.exp (ζ.re / 2) ≤ 1 := by
        rw [show Real.exp (ζ.re / 2) = ‖z‖ by simp [z, Complex.norm_exp],
          show z = (z.re : ℂ) from Complex.ext rfl him]
        simpa using abs_le.mpr ⟨hlo, hhi⟩
      exact hnot (mem_iUnion.mpr ⟨k, by linarith [Real.exp_le_one_iff.mp h1], by linarith⟩)
    let s : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (z ^ 2 - 1))
    have hmul : (z + s) * (z - s) = 1 := by
      have hs2 : s ^ 2 = z ^ 2 - 1 := half_log_sq fun h0 ↦ by
        rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with h | h <;> exact hns (by rw [h]; norm_num)
      linear_combination -hs2
    obtain ⟨u, hup, hueq⟩ : ∃ u ∈ puncturedDisc, u + u⁻¹ = 2 * z := by
      rcases lt_trichotomy ‖z + s‖ 1 with hlt | hn | hgt
      · exact ⟨z + s, ⟨mem_unitDisc_iff.mpr hlt, left_ne_zero_of_mul_eq_one hmul⟩,
          by rw [inv_eq_of_mul_eq_one_right hmul]; ring⟩
      · have hc : z - s = starRingEnd ℂ (z + s) := mul_left_cancel₀
          (left_ne_zero_of_mul_eq_one hmul)
          (hmul.trans <| by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num)
        have hzr : z = ((z + s).re : ℂ) := mul_left_cancel₀ two_ne_zero <| by
          rw [← show (z + s) + (z - s) = 2 * z by ring, hc, Complex.add_conj]; push_cast; ring
        exact (hns (by rw [hzr]; simpa using abs_le.mp (hn ▸ abs_re_le_norm (z + s)))).elim
      · exact ⟨z - s, ⟨mem_unitDisc_iff.mpr <| by
          rw [← inv_eq_of_mul_eq_one_right hmul, norm_inv]; exact inv_lt_one_of_one_lt₀ hgt,
          right_ne_zero_of_mul_eq_one hmul⟩, by rw [inv_eq_of_mul_eq_one_left hmul]; ring⟩
    rw [← image_expTwoPiI_upperHalfPlaneSet] at hup; obtain ⟨w₁, hw₁, hw₁e⟩ := hup
    let w₀ : ℂ := 2 * w₁; have hw₀ : w₀ ∈ upperHalfPlaneSet := mem_upperHalfPlaneSet_iff.mpr <|
      by simpa [w₀] using mul_pos two_pos (mem_upperHalfPlaneSet_iff.mp hw₁)
    have hcw : Complex.cos (Real.pi * w₀) = z := mul_left_cancel₀ two_ne_zero <| by
      rw [Complex.two_cos, neg_mul, Complex.exp_neg, show Complex.exp (Real.pi * w₀ * I) = u by
        rw [← hw₁e, expTwoPiI_apply]; congr 1; dsimp only [w₀]; ring]; exact hueq
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((exp_half_uhpStarKoenigs hw₀).trans hcw)
    have hint (k : ℤ) : ∀ w ∈ upperHalfPlaneSet,
        uhpStarKoenigs (w + (k : ℂ)) = uhpStarKoenigs w - (k : ℂ) * (2 * Real.pi * I) := by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        intro w hw; push_cast at ih ⊢; rw [← add_assoc, uhpStarKoenigs_add_one
          (by simpa [mem_upperHalfPlaneSet_iff] using hw), ih w hw]; ring
      | pred k ih =>
        intro w hw; push_cast at ih ⊢; have h := uhpStarKoenigs_add_one (w := w + -(k : ℂ) - 1)
          (by simpa [mem_upperHalfPlaneSet_iff] using hw)
        rw [show w + -(k : ℂ) - 1 + 1 = w + -(k : ℂ) by ring,
          show w + -(k : ℂ) - 1 = w + (-(k : ℂ) - 1) by ring] at h; linear_combination ih w hw - h
    refine ⟨w₀ + ((2 * n : ℤ) : ℂ), by simpa [mem_upperHalfPlaneSet_iff] using hw₀, ?_⟩
    have h0 := hint (2 * n) w₀ hw₀; push_cast at h0 ⊢; linear_combination 2 * hn + h0

end KoebeStarLift

end Papers.arxiv_2311_04134

end
