module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17705.SchwarzChristoffel

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.Reflection.Line
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.SphericalExtension

/-!
# Canonical Lower-Half-Plane Prevertices and Zeroth-Order Limit

This module connects the genuine Schwarz–Christoffel representation
`exists_schwarzChristoffel_stripMap` to the canonical normalized lower-half-plane conformal map
`lowerStripMap w : ℍ⁻ → stripDomain w` (`0 ↦ 0`, `1 ↦ 1`, `∞ ↦ ∞`), and identifies its `β = 0`
limit (Appendix A of Starr and Wu 2023):

* `lowerStripMap`, `stripPrevertex`, `stripDensity`, and `stripScaleFactor` define the normalized
  real prevertices `0 = z₀ < z₁ < ⋯ < zₙ = 1` and positive Schwarz–Christoffel scale factor
  `C > 0`.
* `stripPrevertex_integral_eq` establishes the exact Schwarz–Christoffel arc-length integral
  identity `(t_{j+1} - t_j) √(1 + m_j²) = C ∫_{z_j}^{z_{j+1}} ∏_k |x - z_k|^{e_k} dx` for
  every edge index `j : Fin w.n`.
* `stripScaleFactor_scale_zero` and `stripPrevertex_scale_zero` identify the `β = 0` values
  `C(0) = π⁻¹` and `z_k(0) = zerothPrevertex w k = sin²(π t_k / 2)`.
-/

public section

namespace Papers.arxiv_2312_17705

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

/-! ## Section 1: Canonical Lower-Half-Plane Map and Normalized Prevertices -/

/-- Canonical lower-half-plane conformal map `φ⁻ : ℍ⁻ → stripDomain w` sending `0 ↦ 0`, `1 ↦ 1`,
and `∞ ↦ ∞`. -/
noncomputable def lowerStripMap (w : BridgeWalk) : ℂ → ℂ :=
  Classical.choose (exists_isLowerStripConformalMap w)

theorem lowerStripMap_def (w : BridgeWalk) :
    lowerStripMap w = Classical.choose (exists_isLowerStripConformalMap w) := by rfl

theorem isLowerStripConformalMap_lowerStripMap (w : BridgeWalk) :
    IsLowerStripConformalMap w (lowerStripMap w) :=
  Classical.choose_spec (exists_isLowerStripConformalMap w)

/-- The canonical Schwarz–Christoffel prevertex `z_k ∈ [0, 1]` corresponding to vertex
`t_k + i W_k` of `topArc w` under `lowerStripMap w`. -/
noncomputable def stripPrevertex (w : BridgeWalk) (k : Fin (w.n + 1)) : ℝ :=
  Function.invFunOn (fun x : ℝ => lowerStripMap w (x : ℂ)) (Icc (0 : ℝ) 1)
    ((w.t k : ℂ) + (w.W k : ℂ) * Complex.I)

theorem stripPrevertex_def (w : BridgeWalk) (k : Fin (w.n + 1)) :
    stripPrevertex w k =
      Function.invFunOn (fun x : ℝ => lowerStripMap w (x : ℂ)) (Icc (0 : ℝ) 1)
        ((w.t k : ℂ) + (w.W k : ℂ) * Complex.I) := by rfl

private lemma vertex_mem_topArc (w : BridgeWalk) (k : Fin (w.n + 1)) :
    ((w.t k : ℂ) + (w.W k : ℂ) * Complex.I) ∈ topArc w := by
  rw [mem_topArc_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa using w.t_nonneg k
  · simpa using w.t_le_one k
  · simp [w.interp_at_node k]

theorem stripPrevertex_mem_Icc (w : BridgeWalk) (k : Fin (w.n + 1)) :
    stripPrevertex w k ∈ Icc (0 : ℝ) 1 := by
  have hbij := (isLowerStripConformalMap_lowerStripMap w).bijOn_topArc
  exact invFunOn_mem (hbij.surjOn (vertex_mem_topArc w k))

@[simp]
theorem lowerStripMap_stripPrevertex (w : BridgeWalk) (k : Fin (w.n + 1)) :
    lowerStripMap w (stripPrevertex w k : ℂ) = (w.t k : ℂ) + (w.W k : ℂ) * Complex.I := by
  have hbij := (isLowerStripConformalMap_lowerStripMap w).bijOn_topArc
  exact invFunOn_eq (hbij.surjOn (vertex_mem_topArc w k))

@[simp]
theorem stripPrevertex_zero (w : BridgeWalk) : stripPrevertex w 0 = 0 := by
  have hφ := isLowerStripConformalMap_lowerStripMap w
  have h0 := hφ.boundary_endpoints.1
  have hv : lowerStripMap w (stripPrevertex w 0 : ℂ) = lowerStripMap w (0 : ℝ) := by
    rw [lowerStripMap_stripPrevertex, w.ht0, w.hW0]
    simpa using h0.symm
  exact hφ.bijOn_topArc.injOn (stripPrevertex_mem_Icc w 0) ⟨le_rfl, zero_le_one⟩ hv

@[simp]
theorem stripPrevertex_last (w : BridgeWalk) : stripPrevertex w (Fin.last w.n) = 1 := by
  have hφ := isLowerStripConformalMap_lowerStripMap w
  have h1 := hφ.boundary_endpoints.2.1
  have hv : lowerStripMap w (stripPrevertex w (Fin.last w.n) : ℂ) =
      lowerStripMap w ((1 : ℝ) : ℂ) := by
    have htn : w.t (Fin.last w.n) = 1 := w.htn
    have hWn : w.W (Fin.last w.n) = 0 := w.hWn
    rw [lowerStripMap_stripPrevertex, htn, hWn]
    simpa using h1.symm
  exact hφ.bijOn_topArc.injOn (stripPrevertex_mem_Icc w (Fin.last w.n)) ⟨zero_le_one, le_rfl⟩ hv

/-- The normalized prevertices `stripPrevertex w k` are strictly increasing in `k`. -/
theorem strictMono_stripPrevertex (w : BridgeWalk) : StrictMono (stripPrevertex w) := by
  have hφ := isLowerStripConformalMap_lowerStripMap w
  let g : ℝ → ℝ := fun x => (lowerStripMap w (x : ℂ)).re
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine hφ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x _ => ?_
    simp
  have hg_inj : InjOn g (Icc 0 1) := by
    intro x₁ hx₁ x₂ hx₂ hxeq
    have hm1 := hφ.bijOn_topArc.mapsTo hx₁
    have hm2 := hφ.bijOn_topArc.mapsTo hx₂
    rw [mem_topArc_iff] at hm1 hm2
    have him : (lowerStripMap w (x₁ : ℂ)).im = (lowerStripMap w (x₂ : ℂ)).im := by
      rw [hm1.2.2, hm2.2.2]
      exact congrArg w.interp hxeq
    exact hφ.bijOn_topArc.injOn hx₁ hx₂ (Complex.ext hxeq him)
  have hg0 : g 0 = 0 := by simp [g, hφ.boundary_endpoints.1]
  have hg_mono : StrictMonoOn g (Icc 0 1) := by
    intro a ha b hb hab
    by_contra hle
    push Not at hle
    have hgb_mem := hφ.bijOn_topArc.mapsTo hb
    rw [mem_topArc_iff] at hgb_mem
    have hgb0 : 0 ≤ g b := hgb_mem.1
    rcases eq_or_lt_of_le ha.1 with rfl | ha0
    · have : g b = g 0 := le_antisymm (by linarith [hg0]) (by linarith [hg0])
      exact hab.ne (hg_inj ha hb this.symm)
    · have hIVT : g b ∈ Icc (g 0) (g a) := ⟨by linarith [hg0], hle⟩
      obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc ha.1 (hg_cont.mono (fun x hx =>
        ⟨hx.1, hx.2.trans ha.2⟩)) hIVT
      have hc_icc : c ∈ Icc (0 : ℝ) 1 := ⟨hc_mem.1, hc_mem.2.trans ha.2⟩
      have hcb : c = b := hg_inj hc_icc hb hgc
      linarith [hc_mem.2]
  intro i j hij
  by_contra hji
  push Not at hji
  rcases eq_or_lt_of_le hji with heq | hlt
  · have hi : (lowerStripMap w (stripPrevertex w i : ℂ)).re = w.t i := by simp
    have hj : (lowerStripMap w (stripPrevertex w j : ℂ)).re = w.t j := by simp
    rw [heq] at hj
    exact (w.ht hij).ne (hi.symm.trans hj)
  · have hglt := hg_mono (stripPrevertex_mem_Icc w j) (stripPrevertex_mem_Icc w i) hlt
    have hi : g (stripPrevertex w i) = w.t i := by simp [g]
    have hj : g (stripPrevertex w j) = w.t j := by simp [g]
    rw [hi, hj] at hglt
    exact (w.ht hij).not_gt hglt

theorem stripPrevertex_mem_Ioo {w : BridgeWalk} {k : Fin (w.n + 1)}
    (hk0 : 0 < k.val) (hkn : k.val < w.n) :
    stripPrevertex w k ∈ Ioo (0 : ℝ) 1 := by
  rw [← stripPrevertex_zero w, ← stripPrevertex_last w]
  exact ⟨strictMono_stripPrevertex w (Fin.mk_lt_mk.mpr hk0),
    strictMono_stripPrevertex w (Fin.mk_lt_mk.mpr hkn)⟩

theorem stripPrevertex_castSucc_lt_succ (w : BridgeWalk) (j : Fin w.n) :
    stripPrevertex w j.castSucc < stripPrevertex w j.succ :=
  strictMono_stripPrevertex w Fin.castSucc_lt_succ

/-! ## Section 2: Schwarz–Christoffel Boundary Integral Identity -/

/-- The normalized Schwarz–Christoffel density `∏_k |x - z_k|^{e_k}` on `ℝ`. -/
noncomputable def stripDensity (w : BridgeWalk) (x : ℝ) : ℝ :=
  ∏ k : Fin (w.n + 1), |x - stripPrevertex w k| ^ turningExponent w k

theorem stripDensity_def (w : BridgeWalk) (x : ℝ) :
    stripDensity w x =
      ∏ k : Fin (w.n + 1), |x - stripPrevertex w k| ^ turningExponent w k := by rfl

theorem stripDensity_nonneg (w : BridgeWalk) (x : ℝ) : 0 ≤ stripDensity w x :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

private lemma intervalIntegrable_congr_uIoc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hfg : ∀ x ∈ uIoc a b, f x = g x) :
    IntervalIntegrable g volume a b :=
  ⟨hf.1.congr_fun (fun x hx => hfg x (Set.Ioc_subset_uIoc hx)) measurableSet_Ioc,
   hf.2.congr_fun (fun x hx => hfg x (Set.Ioc_subset_uIoc' hx)) measurableSet_Ioc⟩

private lemma continuousOn_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_abs_sub_rpow_of_ge {p α c : ℝ} (hα : -1 < α) (hpc : p ≤ c) :
    IntervalIntegrable (fun x : ℝ => |x - p| ^ α) volume p c := by
  have h1 : IntervalIntegrable (fun x : ℝ => (x - p) ^ α) volume p c := by
    simpa [sub_eq_add_neg] using
      (intervalIntegral.intervalIntegrable_rpow' (a := p + (-p)) (b := c + (-p)) hα).comp_add_right
        (-p)
  refine intervalIntegrable_congr_uIoc h1 fun x hx => ?_
  rw [uIoc_of_le hpc] at hx
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1.le)]

private lemma intervalIntegrable_abs_sub_rpow_of_le {p α a : ℝ} (hα : -1 < α) (hap : a ≤ p) :
    IntervalIntegrable (fun x : ℝ => |x - p| ^ α) volume a p := by
  have h1 : IntervalIntegrable (fun x : ℝ => (p - x) ^ α) volume a p := by
    have h :=
      (intervalIntegral.intervalIntegrable_rpow' (a := p - p) (b := p - a) hα).comp_sub_left p
    simpa using h.symm
  refine intervalIntegrable_congr_uIoc h1 fun x hx => ?_
  rw [uIoc_of_le hap] at hx
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]

lemma intervalIntegrable_abs_sub_rpow {p α : ℝ} (hα : -1 < α) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x - p| ^ α) volume a b := by
  wlog hab : a ≤ b
  · exact (this hα b a (le_of_not_ge hab)).symm
  rcases le_total p a with hpa | hap
  · exact (intervalIntegrable_abs_sub_rpow_of_ge hα (hpa.trans hab)).mono_set
      (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hpa, hab⟩)))
  · rcases le_total b p with hbp | hpb
    · exact (intervalIntegrable_abs_sub_rpow_of_le hα (hab.trans hbp)).mono_set
        (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hab, hbp⟩)))
    · exact (intervalIntegrable_abs_sub_rpow_of_le hα hap).trans
        (intervalIntegrable_abs_sub_rpow_of_ge hα hpb)

private lemma intervalIntegrable_prod_abs_sub_rpow {ι : Type*} [Fintype ι]
    (z e : ι → ℝ) (hz : Injective z) (he : ∀ k, -1 < e k) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume a b := by
  classical
  wlog hab : a ≤ b
  · exact (this z e hz he b a (le_of_not_ge hab)).symm
  have hcont : ∀ c d : ℝ, c ≤ d → (∀ k, z k ∉ Ioo c d) →
      IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume c d := by
    intro c d hcd hno
    rcases eq_or_lt_of_le hcd with rfl | hlt
    · exact IntervalIntegrable.refl
    let δ : ℝ := (d - c) / 3
    have hδ : 0 < δ := by positivity
    have hcd_mid : c + δ ≤ d - δ := by dsimp [δ]; linarith
    have h_mid : IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume (c + δ) (d - δ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hcd_mid]
      refine continuousOn_finset_prod' _ fun k _ => ContinuousOn.rpow_const ?_ fun x hx => ?_
      · fun_prop
      · left; exact abs_ne_zero.mpr (sub_ne_zero.mpr fun h => hno k ⟨by linarith [hx.1],
          by linarith [hx.2]⟩)
    have h_left : IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume c (c + δ) := by
      by_cases hex : ∃ k₀, z k₀ = c
      · obtain ⟨k₀, hk₀⟩ := hex
        let rest : ℝ → ℝ := fun x => ∏ k ∈ Finset.univ.erase k₀, |x - z k| ^ e k
        have hrest : ContinuousOn rest (uIcc c (c + δ)) := by
          rw [uIcc_of_le (by linarith : c ≤ c + δ)]
          refine continuousOn_finset_prod' _ fun k hk => ContinuousOn.rpow_const ?_ fun x hx => ?_
          · fun_prop
          · left; refine abs_ne_zero.mpr (sub_ne_zero.mpr fun h => ?_)
            have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
            rcases eq_or_lt_of_le hx.1 with rfl | hxc
            · exact hne (hz (h.symm.trans hk₀.symm))
            · subst h
              exact hno k ⟨hxc, hx.2.trans_lt (by dsimp [δ]; linarith)⟩
        have hpow : IntervalIntegrable (fun x : ℝ => |x - z k₀| ^ e k₀) volume c (c + δ) :=
          intervalIntegrable_abs_sub_rpow (he k₀) c (c + δ)
        have hmul := IntervalIntegrable.continuousOn_mul hpow hrest
        refine intervalIntegrable_congr_uIoc hmul fun x _ => ?_
        dsimp only [rest]
        rw [mul_comm, ← Finset.mul_prod_erase Finset.univ (fun k => |x - z k| ^ e k)
          (Finset.mem_univ k₀)]
      · push Not at hex
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith : c ≤ c + δ)]
        refine continuousOn_finset_prod' _ fun k _ => ContinuousOn.rpow_const ?_ fun x hx => ?_
        · fun_prop
        · left; refine abs_ne_zero.mpr (sub_ne_zero.mpr fun h => ?_)
          rcases eq_or_lt_of_le hx.1 with rfl | hxc
          · exact hex k h.symm
          · subst h
            exact hno k ⟨hxc, hx.2.trans_lt (by dsimp [δ]; linarith)⟩
    have h_right : IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume (d - δ) d := by
      by_cases hex : ∃ k₀, z k₀ = d
      · obtain ⟨k₀, hk₀⟩ := hex
        let rest : ℝ → ℝ := fun x => ∏ k ∈ Finset.univ.erase k₀, |x - z k| ^ e k
        have hrest : ContinuousOn rest (uIcc (d - δ) d) := by
          rw [uIcc_of_le (by linarith : d - δ ≤ d)]
          refine continuousOn_finset_prod' _ fun k hk => ContinuousOn.rpow_const ?_ fun x hx => ?_
          · fun_prop
          · left; refine abs_ne_zero.mpr (sub_ne_zero.mpr fun h => ?_)
            have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
            rcases eq_or_lt_of_le hx.2 with rfl | hxd
            · exact hne (hz (h.symm.trans hk₀.symm))
            · subst h
              exact hno k ⟨(by dsimp [δ]; linarith : c < d - δ).trans_le hx.1, hxd⟩
        have hpow : IntervalIntegrable (fun x : ℝ => |x - z k₀| ^ e k₀) volume (d - δ) d :=
          intervalIntegrable_abs_sub_rpow (he k₀) (d - δ) d
        have hmul := IntervalIntegrable.continuousOn_mul hpow hrest
        refine intervalIntegrable_congr_uIoc hmul fun x _ => ?_
        dsimp only [rest]
        rw [mul_comm, ← Finset.mul_prod_erase Finset.univ (fun k => |x - z k| ^ e k)
          (Finset.mem_univ k₀)]
      · push Not at hex
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by linarith : d - δ ≤ d)]
        refine continuousOn_finset_prod' _ fun k _ => ContinuousOn.rpow_const ?_ fun x hx => ?_
        · fun_prop
        · left; refine abs_ne_zero.mpr (sub_ne_zero.mpr fun h => ?_)
          rcases eq_or_lt_of_le hx.2 with rfl | hxd
          · exact hex k h.symm
          · subst h
            exact hno k ⟨(by dsimp [δ]; linarith : c < d - δ).trans_le hx.1, hxd⟩
    exact (h_left.trans h_mid).trans h_right
  have hfin : ∀ S : Finset ℝ, ∀ c d : ℝ, c ≤ d → (∀ k, z k ∈ Ioo c d → z k ∈ S) →
      IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume c d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro c d hcd hS
      exact hcont c d hcd fun k hk => by simpa using hS k hk
    | @insert p S hp ih =>
      intro c d hcd hS
      by_cases hpc : p ∈ Ioo c d
      · have hL : IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume c p := by
          refine ih c p hpc.1.le fun k hk => ?_
          have hk' := hS k ⟨hk.1, hk.2.trans hpc.2⟩
          rcases Finset.mem_insert.mp hk' with hkp | hkS
          · exact absurd hk.2 (hkp ▸ lt_irrefl p)
          · exact hkS
        have hR : IntervalIntegrable (fun x : ℝ => ∏ k, |x - z k| ^ e k) volume p d := by
          refine ih p d hpc.2.le fun k hk => ?_
          have hk' := hS k ⟨hpc.1.trans hk.1, hk.2⟩
          rcases Finset.mem_insert.mp hk' with hkp | hkS
          · exact absurd hk.1 (hkp ▸ lt_irrefl p)
          · exact hkS
        exact hL.trans hR
      · refine ih c d hcd fun k hk => ?_
        rcases Finset.mem_insert.mp (hS k hk) with hkp | hkS
        · exact absurd (hkp ▸ hk) hpc
        · exact hkS
  exact hfin (Finset.univ.image z) a b hab fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k)

theorem intervalIntegrable_stripDensity (w : BridgeWalk) (a b : ℝ) :
    IntervalIntegrable (stripDensity w) volume a b :=
  intervalIntegrable_prod_abs_sub_rpow (stripPrevertex w) (turningExponent w)
    (strictMono_stripPrevertex w).injective (fun k => (turningExponent_mem_Ioo w k).1) a b

private lemma stripDensity_subinterval_integral_pos (w : BridgeWalk) (j : Fin w.n) :
    0 < ∫ x in (stripPrevertex w j.castSucc)..(stripPrevertex w j.succ), stripDensity w x := by
  let a := stripPrevertex w j.castSucc
  let b := stripPrevertex w j.succ
  have hab : a < b := stripPrevertex_castSucc_lt_succ w j
  have hpos : ∀ x ∈ Ioo a b, 0 < stripDensity w x := fun x hx => by
    refine Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ?_)) _
    rcases lt_trichotomy k j.castSucc with hk | rfl | hk
    · linarith [hx.1, strictMono_stripPrevertex w hk]
    · linarith [hx.1]
    · have hj' : j.succ ≤ k := Nat.succ_le_of_lt hk
      linarith [hx.2, (strictMono_stripPrevertex w).monotone hj']
  rw [intervalIntegral.integral_of_le hab.le,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  exact (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun x _ => stripDensity_nonneg w x)
    ((intervalIntegrable_stripDensity w a b).1.mono_set Ioo_subset_Ioc_self)).mpr
    (by
      have hsub : Ioo a b ⊆ Function.support (stripDensity w) ∩ Ioo a b := fun x hx =>
        ⟨(hpos x hx).ne', hx⟩
      have hvol : 0 < volume (Ioo a b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      exact lt_of_lt_of_le hvol (measure_mono hsub))

/-- Canonical positive Schwarz–Christoffel scale factor `C > 0` for `lowerStripMap w`
(`C = ‖A‖` in any upper-half-plane Schwarz–Christoffel representation `A ∫ ∏ + B`). -/
noncomputable def stripScaleFactor (w : BridgeWalk) : ℝ :=
  ((w.t (⟨0, w.hn⟩ : Fin w.n).succ - w.t 0) * Real.sqrt (1 + walkSlope w ⟨0, w.hn⟩ ^ 2)) /
    ∫ x in (stripPrevertex w 0)..(stripPrevertex w (⟨0, w.hn⟩ : Fin w.n).succ), stripDensity w x

theorem stripScaleFactor_def (w : BridgeWalk) :
    stripScaleFactor w =
      ((w.t (⟨0, w.hn⟩ : Fin w.n).succ - w.t 0) * Real.sqrt (1 + walkSlope w ⟨0, w.hn⟩ ^ 2)) /
        ∫ x in (stripPrevertex w 0)..(stripPrevertex w (⟨0, w.hn⟩ : Fin w.n).succ),
          stripDensity w x := by rfl

private lemma exists_stripScaleFactor_integral_eq (w : BridgeWalk) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : Fin w.n,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope w j ^ 2) =
        C * ∫ x in (stripPrevertex w j.castSucc)..(stripPrevertex w j.succ), stripDensity w x := by
  obtain ⟨a, ha_inj, A, hA0, B, hF_bij, hF_vert⟩ := exists_schwarzChristoffel_stripMap w
  let e := turningExponent w
  let z₀ : UpperHalfPlane := ⟨Complex.I, by simp⟩
  let φp : ℂ → ℂ := fun z => lowerStripMap w (1 - z)
  have hφp : IsStripConformalMap w φp :=
    (isLowerStripConformalMap_iff_isStripConformalMap_one_sub w (lowerStripMap w)).mp
      (isLowerStripConformalMap_lowerStripMap w)
  let F : ℂ → ℂ := fun z => A * TauCeti.schwarzChristoffelPrimitive a e z₀ z + B
  let F_ext : ℂ → ℂ := fun z =>
    if 0 < z.im then F z else A * TauCeti.schwarzChristoffelBoundary a e z₀ z.re + B
  have he_sum : ∀ p : ℝ, -1 < ∑ i with a i = p, e i := fun p => by
    have hle : (Finset.univ.filter fun i => a i = p).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj =>
        ha_inj ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]; norm_num
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
      rw [hk, Finset.sum_singleton]
      exact (turningExponent_mem_Ioo w k).1
  have hS_cont : ContinuousOn (TauCeti.schwarzChristoffelSphereExtension a e z₀)
      (closure (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet)) :=
    TauCeti.continuousOn_schwarzChristoffelSphereExtension a e z₀ fun j => (he_sum (a j)).le
  have hF_ext_cont : ContinuousOn F_ext {z : ℂ | 0 ≤ z.im} := by
    intro z hz
    have hz_cl : (z : OnePoint ℂ) ∈
        closure (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet) := by
      rw [TauCeti.closure_coe_image_upperHalfPlaneSet]
      exact Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩
    have hS_at : ContinuousWithinAt (TauCeti.schwarzChristoffelSphereExtension a e z₀)
        (closure (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet)) (z : OnePoint ℂ) :=
      hS_cont (z : OnePoint ℂ) hz_cl
    have hcoe_map : Tendsto (↑) (𝓝[{z : ℂ | 0 ≤ z.im}] z)
        (𝓝[closure (((↑) : ℂ → OnePoint ℂ) '' upperHalfPlaneSet)] (z : OnePoint ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(OnePoint.continuous_coe.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [TauCeti.closure_coe_image_upperHalfPlaneSet]
      exact Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩
    have hcomp := hS_at.tendsto.comp hcoe_map
    let G : ℂ → ℂ := fun w =>
      if 0 < w.im then TauCeti.schwarzChristoffelPrimitive a e z₀ w
      else TauCeti.schwarzChristoffelBoundary a e z₀ w.re
    have hEq_sphere : ∀ w ∈ {u : ℂ | 0 ≤ u.im},
        TauCeti.schwarzChristoffelSphereExtension a e z₀ (w : OnePoint ℂ) = (G w : OnePoint ℂ) := by
      intro w hw
      change 0 ≤ w.im at hw
      rcases lt_or_eq_of_le hw with hw_pos | hw_zero
      · simp [G, hw_pos, TauCeti.schwarzChristoffelSphereExtension_coe_of_im_pos a e z₀ hw_pos]
      · have hw_re : (w : ℂ) = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← hw_zero])
        rw [hw_re, TauCeti.schwarzChristoffelSphereExtension_coe_of_exponent_sum_gt_neg_one
          a e z₀ w.re (he_sum w.re)]
        simp [G]
    have hG_tend : Tendsto (OnePoint.some ∘ G) (𝓝[{z : ℂ | 0 ≤ z.im}] z)
        (𝓝 (OnePoint.some (G z))) := by
      rw [hEq_sphere z hz] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact hEq_sphere w hw
    have hG_C : Tendsto G (𝓝[{z : ℂ | 0 ≤ z.im}] z) (𝓝 (G z)) :=
      (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff (f := G)).mpr hG_tend
    have hF_C : Tendsto (fun w => A * G w + B) (𝓝[{z : ℂ | 0 ≤ z.im}] z) (𝓝 (F_ext z)) := by
      have hFz : A * G z + B = F_ext z := by by_cases him : 0 < z.im <;> simp [F_ext, F, G, him]
      rw [← hFz]
      exact (hG_C.const_mul A).add tendsto_const_nhds
    refine hF_C.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    by_cases him : 0 < w.im <;> simp [F_ext, F, G, him]
  have hF_ext_maps : MapsTo F_ext {z : ℂ | 0 ≤ z.im} (closure (stripDomain w)) := by
    intro z hz
    change 0 ≤ z.im at hz
    rcases lt_or_eq_of_le hz with hz_pos | hz_zero
    · have hFz : F_ext z = F z := by
        dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd hz_pos hnot
      rw [hFz]
      exact subset_closure (hF_bij.mapsTo hz_pos)
    · have htend_pt : Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
          atTop (𝓝[{z : ℂ | 0 ≤ z.im}] z) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
              atTop (𝓝 (0 * Complex.I)) :=
            ((Complex.continuous_ofReal.tendsto 0).comp
              tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds
          simpa using tendsto_const_nhds.add h0
        · refine Eventually.of_forall fun n => ?_
          simp only [mem_ofPred_eq, add_im, mul_im, ofReal_re, Complex.I_im, mul_one,
            ofReal_im, Complex.I_re, mul_zero, add_zero, ← hz_zero, zero_add]
          positivity
      have hF_seq : Tendsto (fun n : ℕ => F_ext (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (F_ext z)) := (hF_ext_cont z hz).tendsto.comp htend_pt
      refine mem_closure_of_tendsto hF_seq (Eventually.of_forall fun n => ?_)
      have him_pos : 0 < (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im := by
        simp only [add_im, mul_im, ofReal_re, Complex.I_im, mul_one, ofReal_im, Complex.I_re,
          mul_zero, add_zero, ← hz_zero, zero_add]
        positivity
      have hFz : F_ext (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
          F (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
        dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd him_pos hnot
      rw [hFz]
      exact hF_bij.mapsTo him_pos
  let ψ : ℂ → ℂ := stripInv w φp
  have hψ_eq {u : ℂ} (hu : 0 ≤ u.im) : ψ (φp u) = u := stripInv_apply_of_mem hφp hu
  have hφψ {y : ℂ} (hy : y ∈ closure (stripDomain w)) : φp (ψ y) = y :=
    apply_stripInv_of_mem hφp hy
  have hψ_cont : ContinuousOn ψ (closure (stripDomain w)) := continuousOn_stripInv hφp
  have hψ_diff : DifferentiableOn ℂ ψ (stripDomain w) := differentiableOn_stripInv hφp
  let h : ℂ → ℂ := ψ ∘ F_ext
  have hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.im} :=
    hψ_cont.comp hF_ext_cont hF_ext_maps
  have hF_diff : DifferentiableOn ℂ F upperHalfPlaneSet := by
    refine ((TauCeti.differentiableOn_schwarzChristoffelPrimitive a e z₀).const_mul A).add_const B
  have hF_ext_diff : DifferentiableOn ℂ F_ext upperHalfPlaneSet :=
    hF_diff.congr fun z hz => by
      dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd (show 0 < z.im from hz) hnot
  have hh_diff : DifferentiableOn ℂ h upperHalfPlaneSet :=
    hψ_diff.comp hF_ext_diff (fun z hz => by
      have hFz : F_ext z = F z := by
        dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd (show 0 < z.im from hz) hnot
      rw [hFz]; exact hF_bij.mapsTo hz)
  have hh_maps_cl : MapsTo h {z : ℂ | 0 ≤ z.im} {z : ℂ | 0 ≤ z.im} := fun z hz =>
    stripInv_im_nonneg hφp (hF_ext_maps hz)
  have hh_bij_H : BijOn h upperHalfPlaneSet upperHalfPlaneSet := by
    refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hzeq => ?_, fun u hu => ?_⟩
    · have hFz : F_ext z = F z := by
        dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd (show 0 < z.im from hz) hnot
      have hF_in : F z ∈ stripDomain w := hF_bij.mapsTo hz
      obtain ⟨u, hu, hu_eq⟩ := hφp.bijOn_upperHalfPlaneSet.surjOn hF_in
      change ψ (F_ext z) ∈ upperHalfPlaneSet
      rwa [hFz, ← hu_eq, hψ_eq (le_of_lt hu)]
    · have h1 : F_ext z₁ = F z₁ := by
        dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd (show 0 < z₁.im from hz₁) hnot
      have h2 : F_ext z₂ = F z₂ := by
        dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd (show 0 < z₂.im from hz₂) hnot
      have hFeq : F z₁ = F z₂ := by
        have hz1_le : (0 : ℝ) ≤ z₁.im := le_of_lt hz₁
        have hz2_le : (0 : ℝ) ≤ z₂.im := le_of_lt hz₂
        rw [← h1, ← h2, ← hφψ (hF_ext_maps hz1_le), ← hφψ (hF_ext_maps hz2_le)]
        exact congrArg φp hzeq
      exact hF_bij.injOn hz₁ hz₂ hFeq
    · obtain ⟨z, hz, hzw⟩ := hF_bij.surjOn (hφp.bijOn_upperHalfPlaneSet.mapsTo hu)
      have hFz : F_ext z = F z := by
        dsimp [F_ext]; exact ite_eq_left_iff.mpr fun hnot => absurd (show 0 < z.im from hz) hnot
      refine ⟨z, hz, ?_⟩
      change ψ (F_ext z) = u
      change F z = φp u at hzw
      rw [hFz, hzw, hψ_eq (le_of_lt hu)]
  have hh_real : ∀ z : ℂ, z.im = 0 → (h z).im = 0 := by
    intro z hz
    by_contra hne
    have hz_nonneg : 0 ≤ (h z).im := hh_maps_cl hz.ge
    have hpos : (h z) ∈ upperHalfPlaneSet := lt_of_le_of_ne hz_nonneg (Ne.symm hne)
    obtain ⟨w₀, hw₀, hhw₀⟩ := hh_bij_H.surjOn hpos
    change 0 < w₀.im at hw₀
    let r : ℝ := w₀.im / 2
    have hr : 0 < r := half_pos hw₀
    have hU_sub : Metric.ball w₀ r ⊆ upperHalfPlaneSet := fun u hu => by
      have hnorm : ‖u - w₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
      have him := (Complex.abs_im_le_norm (u - w₀)).trans_lt hnorm
      rw [abs_lt] at him
      change 0 < u.im
      dsimp [r] at him
      linarith [him.1]
    have hopen : IsOpen (h '' Metric.ball w₀ r) := by
      let Φ := hh_diff.toOpenPartialHomeomorph isOpen_upperHalfPlaneSet hh_bij_H.injOn
      have hsub : Metric.ball w₀ r ⊆ Φ.source := by simpa [Φ] using hU_sub
      simpa [Φ] using Φ.isOpen_image_of_subset_source isOpen_ball hsub
    have hmem : h z ∈ h '' Metric.ball w₀ r := ⟨w₀, Metric.mem_ball_self hr, hhw₀⟩
    have hnhds : (h '' Metric.ball w₀ r) ∈ 𝓝 (h z) := hopen.mem_nhds hmem
    have hcont_at : ContinuousWithinAt h {u : ℂ | 0 ≤ u.im} z := hh_cont z hz.ge
    have hev : ∀ᶠ u in 𝓝[{u : ℂ | 0 ≤ u.im}] z, h u ∈ h '' Metric.ball w₀ r :=
      hcont_at hnhds
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let η : ℝ := min δ r / 2
    have hη : 0 < η := by positivity
    let u₁ : ℂ := z + (η : ℂ) * Complex.I
    have hu₁_mem : u₁ ∈ Metric.ball z δ ∩ {u : ℂ | 0 ≤ u.im} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : u₁ - z = (η : ℂ) * Complex.I := by ring
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact (half_lt_self (by positivity)).trans_le (min_le_left _ _)
      · change 0 ≤ u₁.im
        simp only [u₁, add_im, mul_im, ofReal_re, Complex.I_im, mul_one, ofReal_im, Complex.I_re,
          mul_zero, add_zero, hz, zero_add]
        exact hη.le
    obtain ⟨v, hv_ball, hhv⟩ := hδ_prop hu₁_mem
    have hu₁_H : u₁ ∈ upperHalfPlaneSet := by
      change 0 < u₁.im
      simp only [u₁, add_im, mul_im, ofReal_re, Complex.I_im, mul_one, ofReal_im, Complex.I_re,
        mul_zero, add_zero, hz, zero_add]
      exact hη
    have huv : u₁ = v := hh_bij_H.injOn hu₁_H (hU_sub hv_ball) hhv.symm
    have hnorm : ‖v - w₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hv_ball
    have hvim := (Complex.abs_im_le_norm (v - w₀)).trans_lt hnorm
    have h1 := (abs_lt.mp hvim).1
    have him_eq : (u₁ - w₀).im = η - w₀.im := by simp [u₁, hz]
    rw [← huv, him_eq] at h1
    dsimp [r, η] at h1
    linarith [min_le_right δ (w₀.im / 2), hw₀]
  let H := TauCeti.schwarzReflection h
  have hH_diff : Differentiable ℂ H := by
    rw [← differentiableOn_univ]
    exact TauCeti.differentiableOn_schwarzReflection_of_symmetric isOpen_univ (mapsTo_univ _ _)
      (by simpa only [univ_inter] using hh_cont) (by simpa only [univ_inter] using hh_diff)
      fun z _ => hh_real z
  have hH_inj : Injective H := by
    have hH_nonconst : ¬ ∃ w₀, ∀ z, H z = w₀ := by
      rintro ⟨w₀, hw₀⟩
      have h0 : (H 0).im = 0 := by
        dsimp [H]
        rw [TauCeti.schwarzReflection_of_im_nonneg (le_refl (0 : ℝ))]
        exact hh_real 0 rfl
      have hI : 0 < (H Complex.I).im := by
        dsimp [H]
        rw [TauCeti.schwarzReflection_of_im_nonneg (by simp : 0 ≤ Complex.I.im)]
        exact hh_bij_H.mapsTo (by simp [upperHalfPlaneSet])
      rw [hw₀ 0] at h0
      rw [hw₀ Complex.I] at hI
      linarith
    have hH_open : IsOpenMap H :=
      ((hH_diff.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap).resolve_left
        hH_nonconst
    intro z₁ z₂ hz_eq
    rcases lt_trichotomy z₁.im 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy z₂.im 0 with h2 | h2 | h2
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_neg h1, TauCeti.schwarzReflection_of_im_neg h2] at hz_eq
      exact (starRingEnd ℂ).injective (hh_bij_H.injOn
        (by simpa [upperHalfPlaneSet] using h1) (by simpa [upperHalfPlaneSet] using h2)
        ((starRingEnd ℂ).injective hz_eq))
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_neg h1,
        TauCeti.schwarzReflection_of_im_nonneg h2.ge] at hz_eq
      have h_neg : (starRingEnd ℂ (h (starRingEnd ℂ z₁))).im < 0 := by
        simpa using hh_bij_H.mapsTo (by simpa [upperHalfPlaneSet] using h1)
      have h_zero := hh_real z₂ h2
      linarith [congrArg Complex.im hz_eq]
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_neg h1,
        TauCeti.schwarzReflection_of_im_nonneg h2.le] at hz_eq
      have h_neg : (starRingEnd ℂ (h (starRingEnd ℂ z₁))).im < 0 := by
        simpa using hh_bij_H.mapsTo (by simpa [upperHalfPlaneSet] using h1)
      have h_pos : 0 < (h z₂).im := hh_bij_H.mapsTo h2
      linarith [congrArg Complex.im hz_eq]
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_nonneg h1.ge,
        TauCeti.schwarzReflection_of_im_neg h2] at hz_eq
      have h_zero := hh_real z₁ h1
      have h_neg : (starRingEnd ℂ (h (starRingEnd ℂ z₂))).im < 0 := by
        simpa using hh_bij_H.mapsTo (by simpa [upperHalfPlaneSet] using h2)
      linarith [congrArg Complex.im hz_eq]
    · by_contra hne
      let δ := ‖z₁ - z₂‖ / 2
      have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hO1 : IsOpen (H '' Metric.ball z₁ δ) := hH_open _ isOpen_ball
      have hO2 : IsOpen (H '' Metric.ball z₂ δ) := hH_open _ isOpen_ball
      have hV : H z₁ ∈ (H '' Metric.ball z₁ δ) ∩ (H '' Metric.ball z₂ δ) :=
        ⟨⟨z₁, Metric.mem_ball_self hδ, rfl⟩, ⟨z₂, Metric.mem_ball_self hδ, hz_eq.symm⟩⟩
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (hO1.inter hO2) (H z₁) hV
      have hHz1_im : (H z₁).im = 0 := by
        dsimp [H]; rw [TauCeti.schwarzReflection_of_im_nonneg h1.ge]; exact hh_real z₁ h1
      let w_pt : ℂ := H z₁ + ((r / 2 : ℝ) : ℂ) * Complex.I
      have hw_mem : w_pt ∈ Metric.ball (H z₁) r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : w_pt - H z₁ = ((r / 2 : ℝ) : ℂ) * Complex.I := by ring
        rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hr).le]
        exact half_lt_self hr
      obtain ⟨⟨u₁, hu1, hHu1⟩, ⟨u₂, hu2, hHu2⟩⟩ := hr_sub hw_mem
      have hw_pos : 0 < w_pt.im := by
        simp [w_pt, hHz1_im, hr]
      have hu_pos : ∀ u, H u = w_pt → u ∈ upperHalfPlaneSet := fun u hHu => by
        by_contra hu_not
        have hu_le : u.im ≤ 0 := not_lt.mp hu_not
        rcases lt_or_eq_of_le hu_le with hu_lt | hu_eq
        · have : (H u).im < 0 := by
            dsimp [H]; rw [TauCeti.schwarzReflection_of_im_neg hu_lt]
            simpa using hh_bij_H.mapsTo (by simpa [upperHalfPlaneSet] using hu_lt)
          linarith [hHu ▸ hw_pos]
        · have : (H u).im = 0 := by
            dsimp [H]; rw [TauCeti.schwarzReflection_of_im_nonneg hu_eq.ge]; exact hh_real u hu_eq
          linarith [hHu ▸ hw_pos]
      have hu12 : u₁ = u₂ :=
        hh_bij_H.injOn (hu_pos u₁ hHu1) (hu_pos u₂ hHu2) (by
          have h1' : H u₁ = h u₁ := by
            dsimp [H]; exact TauCeti.schwarzReflection_of_im_nonneg (le_of_lt (hu_pos u₁ hHu1))
          have h2' : H u₂ = h u₂ := by
            dsimp [H]; exact TauCeti.schwarzReflection_of_im_nonneg (le_of_lt (hu_pos u₂ hHu2))
          rw [← h1', ← h2', hHu1, hHu2])
      have hdist1 : ‖u₁ - z₁‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu1
      have hdist2 : ‖u₂ - z₂‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu2
      rw [← hu12] at hdist2
      have htri : ‖z₁ - z₂‖ ≤ ‖u₁ - z₁‖ + ‖u₁ - z₂‖ := by
        have hsum : z₁ - z₂ = (z₁ - u₁) + (u₁ - z₂) := by ring
        calc ‖z₁ - z₂‖ = ‖(z₁ - u₁) + (u₁ - z₂)‖ := by rw [hsum]
          _ ≤ ‖z₁ - u₁‖ + ‖u₁ - z₂‖ := norm_add_le _ _
          _ = ‖u₁ - z₁‖ + ‖u₁ - z₂‖ := by rw [norm_sub_rev]
      dsimp [δ] at hdist1 hdist2
      linarith
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_nonneg h1.ge,
        TauCeti.schwarzReflection_of_im_nonneg h2.le] at hz_eq
      have h_zero := hh_real z₁ h1
      have h_pos : 0 < (h z₂).im := hh_bij_H.mapsTo h2
      linarith [congrArg Complex.im hz_eq]
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_nonneg h1.le,
        TauCeti.schwarzReflection_of_im_neg h2] at hz_eq
      have h_pos : 0 < (h z₁).im := hh_bij_H.mapsTo h1
      have h_neg : (starRingEnd ℂ (h (starRingEnd ℂ z₂))).im < 0 := by
        simpa using hh_bij_H.mapsTo (by simpa [upperHalfPlaneSet] using h2)
      linarith [congrArg Complex.im hz_eq]
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_nonneg h1.le,
        TauCeti.schwarzReflection_of_im_nonneg h2.ge] at hz_eq
      have h_pos : 0 < (h z₁).im := hh_bij_H.mapsTo h1
      have h_zero := hh_real z₂ h2
      linarith [congrArg Complex.im hz_eq]
    · dsimp [H] at hz_eq
      rw [TauCeti.schwarzReflection_of_im_nonneg h1.le,
        TauCeti.schwarzReflection_of_im_nonneg h2.le] at hz_eq
      exact hh_bij_H.injOn h1 h2 hz_eq
  obtain ⟨c_c, d_c, _, hH_aff⟩ := hH_diff.exists_eq_mul_add_of_injective hH_inj
  have hd_im : d_c.im = 0 := by
    have h0 := hH_aff 0; dsimp [H] at h0
    rw [TauCeti.schwarzReflection_of_im_nonneg (le_refl (0 : ℝ))] at h0
    have := congrArg Complex.im h0
    simpa [hh_real 0 rfl] using this.symm
  have hc_im : c_c.im = 0 := by
    have h1 := hH_aff 1; dsimp [H] at h1
    rw [TauCeti.schwarzReflection_of_im_nonneg (by simp : 0 ≤ (1 : ℂ).im)] at h1
    have := congrArg Complex.im h1
    simp [hh_real 1 rfl, hd_im] at this
    exact this.symm
  have hc_pos : 0 < c_c.re := by
    have hI := hh_bij_H.mapsTo (by simp [upperHalfPlaneSet] : Complex.I ∈ upperHalfPlaneSet)
    have hHI := hH_aff Complex.I; dsimp [H] at hHI
    rw [TauCeti.schwarzReflection_of_im_nonneg (by simp : 0 ≤ Complex.I.im)] at hHI
    have him : (h Complex.I).im = c_c.re := by
      simpa [hc_im, hd_im] using congrArg Complex.im hHI
    rwa [← him]
  let c : ℝ := c_c.re
  let d : ℝ := d_c.re
  have hcc_eq : c_c = (c : ℂ) := Complex.ext rfl hc_im
  have hdc_eq : d_c = (d : ℂ) := Complex.ext rfl hd_im
  have h_real_aff : ∀ x : ℝ, h (x : ℂ) = ((c * x + d : ℝ) : ℂ) := fun x => by
    have hx := hH_aff (x : ℂ)
    dsimp [H] at hx
    rw [TauCeti.schwarzReflection_of_im_nonneg (by simp), hcc_eq, hdc_eq] at hx
    rw [hx]; push_cast; ring
  have h_F_ext_real : ∀ x : ℝ, F_ext (x : ℂ) = lowerStripMap w ((1 - (c * x + d) : ℝ) : ℂ) :=
    fun x => by
      have h1 := hφψ (hF_ext_maps (by simp : 0 ≤ (x : ℂ).im))
      change φp (h (x : ℂ)) = F_ext (x : ℂ) at h1
      rw [← h1, h_real_aff x]
      dsimp [φp]
      push_cast; ring_nf
  have h_prevertex_rel : ∀ k : Fin (w.n + 1), 1 - (c * a k + d) = stripPrevertex w k := by
    intro k
    have hFk : F_ext (a k : ℂ) = (w.t k : ℂ) + (w.W k : ℂ) * Complex.I := by
      dsimp [F_ext]
      simp only [lt_self_iff_false, ↓reduceIte]
      have hbd := TauCeti.schwarzChristoffelBoundary_apply_prevertex a e z₀ k (he_sum (a k))
      rw [hbd]
      exact hF_vert k
    have hl1 := h_F_ext_real (a k)
    rw [hFk, ← lowerStripMap_stripPrevertex w k] at hl1
    have hinj := (isLowerStripConformalMap_lowerStripMap w).bijOn_im_nonpos.injOn
      (by simp : ((stripPrevertex w k : ℝ) : ℂ) ∈ {z : ℂ | z.im ≤ 0})
      (by simp : ((1 - (c * a k + d) : ℝ) : ℂ) ∈ {z : ℂ | z.im ≤ 0})
      hl1
    exact (Complex.ofReal_injective hinj).symm
  have ha_anti : StrictAnti a := by
    intro i j hij
    have hz_lt := strictMono_stripPrevertex w hij
    rw [← h_prevertex_rel i, ← h_prevertex_rel j] at hz_lt
    have : c * a j < c * a i := by linarith
    exact lt_of_mul_lt_mul_left this hc_pos.le
  refine ⟨‖A‖, norm_pos_iff.mpr hA0, fun j => ?_⟩
  let p := a j.succ
  let q := a j.castSucc
  have hpq : p < q := ha_anti Fin.castSucc_lt_succ
  have ha_no : ∀ i, e i ≠ 0 → a i ∉ Ioo p q := fun i _ hi => by
    rcases le_or_gt i j.castSucc with hle | hlt
    · have := ha_anti.antitone hle; linarith [hi.2]
    · have hj' : j.succ ≤ i := Nat.succ_le_of_lt hlt
      have := ha_anti.antitone hj'; linarith [hi.1]
  have hB_cont : ContinuousOn (TauCeti.schwarzChristoffelBoundary a e z₀) (Icc p q) :=
    TauCeti.continuousOn_schwarzChristoffelBoundary_Icc a e z₀ ha_no (he_sum p) (he_sum q)
  have hB_int : IntervalIntegrable (TauCeti.schwarzChristoffelDensity a e) volume p q := by
    rw [funext (TauCeti.schwarzChristoffelDensity_def a e)]
    refine intervalIntegrable_prod_abs_sub_rpow a e ha_inj
      (fun k => (turningExponent_mem_Ioo w k).1) p q
  have hm_lt : p < (p + q) / 2 := by linarith
  have h_diff_seq : Tendsto (fun n : ℕ =>
      ‖TauCeti.schwarzChristoffelBoundary a e z₀ (q - (q - p) / (2 * ((n : ℝ) + 2))) -
        TauCeti.schwarzChristoffelBoundary a e z₀ (p + (q - p) / (2 * ((n : ℝ) + 2)))‖)
      atTop (𝓝 ‖TauCeti.schwarzChristoffelBoundary a e z₀ q -
        TauCeti.schwarzChristoffelBoundary a e z₀ p‖) := by
    have hq_lim : Tendsto (fun n : ℕ => q - (q - p) / (2 * ((n : ℝ) + 2)))
        atTop (𝓝[Icc p q] q) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
      · have h0 : Tendsto (fun n : ℕ => (q - p) / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              zero_lt_two)
        simpa using tendsto_const_nhds.sub h0
      · have : 4 ≤ 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : (q - p) / (2 * ((n : ℝ) + 2)) ≤ (q - p) / 4 :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hpq.le) (by norm_num) this
        linarith
      · have : 0 ≤ (q - p) / (2 * ((n : ℝ) + 2)) := by positivity
        linarith
    have hp_lim : Tendsto (fun n : ℕ => p + (q - p) / (2 * ((n : ℝ) + 2)))
        atTop (𝓝[Icc p q] p) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
      · have h0 : Tendsto (fun n : ℕ => (q - p) / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
              zero_lt_two)
        simpa using tendsto_const_nhds.add h0
      · have : 0 ≤ (q - p) / (2 * ((n : ℝ) + 2)) := by positivity
        linarith
      · have : 4 ≤ 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : (q - p) / (2 * ((n : ℝ) + 2)) ≤ (q - p) / 4 :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hpq.le) (by norm_num) this
        linarith
    exact ((hB_cont q ⟨hpq.le, le_rfl⟩).tendsto.comp hq_lim).sub
      ((hB_cont p ⟨le_rfl, hpq.le⟩).tendsto.comp hp_lim) |>.norm
  have h_int_seq : Tendsto (fun n : ℕ =>
      ∫ t in (p + (q - p) / (2 * ((n : ℝ) + 2)))..(q - (q - p) / (2 * ((n : ℝ) + 2))),
        TauCeti.schwarzChristoffelDensity a e t)
      atTop (𝓝 (∫ t in p..q, TauCeti.schwarzChristoffelDensity a e t)) := by
    let g := TauCeti.schwarzChristoffelDensity a e
    have hg_int : IntegrableOn g (Ioc p q) volume := by
      simpa [uIoc_of_le hpq.le] using hB_int.1
    have hg_ind : ∀ n : ℕ,
        ∫ t in (p + (q - p) / (2 * ((n : ℝ) + 2)))..(q - (q - p) / (2 * ((n : ℝ) + 2))), g t =
          ∫ t in Ioc p q,
            (Ioc (p + (q - p) / (2 * ((n : ℝ) + 2)))
              (q - (q - p) / (2 * ((n : ℝ) + 2)))).indicator g t := fun n => by
      have hp0 : 0 ≤ (q - p) / (2 * ((n : ℝ) + 2)) := by positivity
      have hle : p + (q - p) / (2 * ((n : ℝ) + 2)) ≤ q - (q - p) / (2 * ((n : ℝ) + 2)) := by
        have : 4 ≤ 2 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : (q - p) / (2 * ((n : ℝ) + 2)) ≤ (q - p) / 4 :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr hpq.le) (by norm_num) this
        linarith
      symm
      have hsub : Ioc (p + (q - p) / (2 * ((n : ℝ) + 2))) (q - (q - p) / (2 * ((n : ℝ) + 2))) ⊆
          Ioc p q := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right hsub, ← intervalIntegral.integral_of_le hle]
    change Tendsto (fun n : ℕ =>
        ∫ t in (p + (q - p) / (2 * ((n : ℝ) + 2)))..(q - (q - p) / (2 * ((n : ℝ) + 2))), g t)
        atTop (𝓝 (∫ t in p..q, g t))
    simp_rw [hg_ind]
    rw [intervalIntegral.integral_of_le hpq.le,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hg_int_Ioo : IntegrableOn g (Ioo p q) volume := hg_int.mono_set Ioo_subset_Ioc_self
    have h_ind_Ioo : ∀ n : ℕ,
        ∫ t in Ioc p q,
          (Ioc (p + (q - p) / (2 * ((n : ℝ) + 2))) (q - (q - p) / (2 * ((n : ℝ) + 2)))).indicator
            g t =
        ∫ t in Ioo p q,
          (Ioc (p + (q - p) / (2 * ((n : ℝ) + 2))) (q - (q - p) / (2 * ((n : ℝ) + 2)))).indicator
            g t := fun n =>
      (MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc).symm
    simp_rw [h_ind_Ioo]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence g ?_ hg_int_Ioo ?_ ?_
    · intro n
      exact hg_int_Ioo.aestronglyMeasurable.indicator measurableSet_Ioc
    · intro n
      filter_upwards with t
      by_cases ht :
          t ∈ Ioc (p + (q - p) / (2 * ((n : ℝ) + 2))) (q - (q - p) / (2 * ((n : ℝ) + 2)))
      · rw [Set.indicator_of_mem ht, Real.norm_eq_abs,
          abs_of_nonneg (TauCeti.schwarzChristoffelDensity_nonneg a e t)]
      · simp only [Set.indicator_of_notMem ht, norm_zero]
        exact TauCeti.schwarzChristoffelDensity_nonneg a e t
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
      have h_ev : ∀ᶠ n : ℕ in atTop,
          t ∈ Ioc (p + (q - p) / (2 * ((n : ℝ) + 2))) (q - (q - p) / (2 * ((n : ℝ) + 2))) := by
        have ht1 : 0 < t - p := sub_pos.mpr ht.1
        have ht2 : 0 < q - t := sub_pos.mpr ht.2
        obtain ⟨N₁, hN1⟩ := exists_nat_gt ((q - p) / (2 * (t - p)))
        obtain ⟨N₂, hN2⟩ := exists_nat_gt ((q - p) / (2 * (q - t)))
        refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn => ?_⟩
        have hpos_den : 0 < 2 * ((n : ℝ) + 2) := by positivity
        have hn1 : (q - p) / (2 * (t - p)) < (n : ℝ) + 2 :=
          hN1.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr ((le_max_left N₁ N₂).trans hn)])
        have hn2 : (q - p) / (2 * (q - t)) < (n : ℝ) + 2 :=
          hN2.trans_le (by linarith [Nat.cast_le (α := ℝ).mpr ((le_max_right N₁ N₂).trans hn)])
        have hd1 : (q - p) / (2 * ((n : ℝ) + 2)) < t - p := by
          rw [div_lt_iff₀ hpos_den]
          have := (div_lt_iff₀ (by positivity : 0 < 2 * (t - p))).mp hn1
          linarith
        have hd2 : (q - p) / (2 * ((n : ℝ) + 2)) < q - t := by
          rw [div_lt_iff₀ hpos_den]
          have := (div_lt_iff₀ (by positivity : 0 < 2 * (q - t))).mp hn2
          linarith
        exact ⟨by linarith, by linarith⟩
      exact tendsto_const_nhds.congr' (h_ev.mono fun n hn => (Set.indicator_of_mem hn g).symm)
  have h_eq_seq : ∀ n : ℕ,
      ‖TauCeti.schwarzChristoffelBoundary a e z₀ (q - (q - p) / (2 * ((n : ℝ) + 2))) -
        TauCeti.schwarzChristoffelBoundary a e z₀ (p + (q - p) / (2 * ((n : ℝ) + 2)))‖ =
      ∫ t in (p + (q - p) / (2 * ((n : ℝ) + 2)))..(q - (q - p) / (2 * ((n : ℝ) + 2))),
        TauCeti.schwarzChristoffelDensity a e t := fun n => by
    have hpos : 0 < (q - p) / (2 * ((n : ℝ) + 2)) := by positivity
    have h4 : (q - p) / (2 * ((n : ℝ) + 2)) ≤ (q - p) / 4 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hpq.le) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hx_in : q - (q - p) / (2 * ((n : ℝ) + 2)) ∈ Ioo p q := ⟨by linarith, by linarith⟩
    have hy_in : p + (q - p) / (2 * ((n : ℝ) + 2)) ∈ Ioo p q := ⟨by linarith, by linarith⟩
    have hle : p + (q - p) / (2 * ((n : ℝ) + 2)) ≤ q - (q - p) / (2 * ((n : ℝ) + 2)) := by
      linarith
    rw [TauCeti.schwarzChristoffelBoundary_sub_eq a e z₀ ha_no hx_in hy_in, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ =>
      TauCeti.schwarzChristoffelDensity_nonneg a e _)
  have h_bd_norm :
      ‖TauCeti.schwarzChristoffelBoundary a e z₀ q -
        TauCeti.schwarzChristoffelBoundary a e z₀ p‖ =
      ∫ t in p..q, TauCeti.schwarzChristoffelDensity a e t :=
    tendsto_nhds_unique (h_diff_seq.congr fun n => h_eq_seq n) h_int_seq
  have h_vert_diff :
      ‖A‖ * ‖TauCeti.schwarzChristoffelBoundary a e z₀ q -
        TauCeti.schwarzChristoffelBoundary a e z₀ p‖ =
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope w j ^ 2) := by
    have hAq : A * TauCeti.schwarzChristoffelBoundary a e z₀ q + B =
        (w.t j.castSucc : ℂ) + (w.W j.castSucc : ℂ) * Complex.I := by
      rw [TauCeti.schwarzChristoffelBoundary_apply_prevertex a e z₀ j.castSucc (he_sum q)]
      exact hF_vert j.castSucc
    have hAp : A * TauCeti.schwarzChristoffelBoundary a e z₀ p + B =
        (w.t j.succ : ℂ) + (w.W j.succ : ℂ) * Complex.I := by
      rw [TauCeti.schwarzChristoffelBoundary_apply_prevertex a e z₀ j.succ (he_sum p)]
      exact hF_vert j.succ
    have hsub : A * (TauCeti.schwarzChristoffelBoundary a e z₀ q -
        TauCeti.schwarzChristoffelBoundary a e z₀ p) =
        ((w.t j.castSucc - w.t j.succ : ℝ) : ℂ) +
          ((w.W j.castSucc - w.W j.succ : ℝ) : ℂ) * Complex.I := by
      calc A * (TauCeti.schwarzChristoffelBoundary a e z₀ q -
            TauCeti.schwarzChristoffelBoundary a e z₀ p)
          = (A * TauCeti.schwarzChristoffelBoundary a e z₀ q + B) -
              (A * TauCeti.schwarzChristoffelBoundary a e z₀ p + B) := by ring
        _ = ((w.t j.castSucc : ℂ) + (w.W j.castSucc : ℂ) * Complex.I) -
              ((w.t j.succ : ℂ) + (w.W j.succ : ℂ) * Complex.I) := by rw [hAq, hAp]
        _ = ((w.t j.castSucc - w.t j.succ : ℝ) : ℂ) +
              ((w.W j.castSucc - w.W j.succ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [← norm_mul, hsub]
    have hdt : 0 < w.t j.succ - w.t j.castSucc := sub_pos.mpr (w.t_castSucc_lt_succ j)
    have hdW : w.W j.castSucc - w.W j.succ = -(w.t j.succ - w.t j.castSucc) * walkSlope w j := by
      rw [walkSlope_def]; field_simp [hdt.ne']; ring
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [add_re, ofReal_re, mul_re, Complex.I_re, mul_zero, ofReal_im, Complex.I_im,
      sub_zero, add_zero, add_im, mul_im, mul_one, zero_add, hdW]
    have hsq : (w.t j.castSucc - w.t j.succ) ^ 2 +
        (-(w.t j.succ - w.t j.castSucc) * walkSlope w j) ^ 2 =
        (w.t j.succ - w.t j.castSucc) ^ 2 * (1 + walkSlope w j ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdt.le]
  have h_cov :
      ∫ t in p..q, TauCeti.schwarzChristoffelDensity a e t =
        ∫ x in (stripPrevertex w j.castSucc)..(stripPrevertex w j.succ), stripDensity w x := by
    have h_pt : ∀ t : ℝ, TauCeti.schwarzChristoffelDensity a e t =
        c * stripDensity w (1 - (c * t + d)) := fun t => by
      rw [TauCeti.schwarzChristoffelDensity_def a e t, stripDensity_def w (1 - (c * t + d))]
      have hf : ∀ k : Fin (w.n + 1),
          |t - a k| ^ e k = c ^ (-e k) * |1 - (c * t + d) - stripPrevertex w k| ^ e k := by
        intro k
        have hk : 1 - (c * t + d) - stripPrevertex w k = c * (a k - t) := by
          rw [← h_prevertex_rel k]; ring
        rw [hk, abs_mul, abs_of_pos hc_pos, abs_sub_comm (a k) t, Real.mul_rpow hc_pos.le
          (abs_nonneg _), ← mul_assoc, ← Real.rpow_add hc_pos, neg_add_cancel, Real.rpow_zero,
          one_mul]
      simp_rw [hf, Finset.prod_mul_distrib]
      have hpow_sum : ∀ s : Finset (Fin (w.n + 1)),
          ∏ k ∈ s, c ^ (-e k) = c ^ (∑ k ∈ s, -e k) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hks ih =>
          rw [Finset.prod_insert hks, Finset.sum_insert hks, ih, Real.rpow_add hc_pos]
      have hprod_c : ∏ k : Fin (w.n + 1), c ^ (-e k) = c := by
        rw [hpow_sum, Finset.sum_neg_distrib, sum_turningExponent_eq_neg_one w, neg_neg,
          Real.rpow_one]
      rw [hprod_c]
    simp_rw [h_pt, intervalIntegral.integral_const_mul]
    have hmul := intervalIntegral.mul_integral_comp_mul_add
      (f := fun y => stripDensity w (1 - y)) (a := p) (b := q) c d
    rw [hmul]
    have h_sub := intervalIntegral.integral_comp_sub_left (fun u => stripDensity w u) (1 : ℝ)
      (a := c * p + d) (b := c * q + d)
    rw [h_sub, h_prevertex_rel j.castSucc, h_prevertex_rel j.succ]
  rw [← h_vert_diff, h_bd_norm, h_cov]

/-- Exact Schwarz–Christoffel arc-length integral equation for every boundary edge `j : Fin w.n`
of the normalized lower-half-plane conformal map `lowerStripMap w`. -/
theorem stripPrevertex_integral_eq (w : BridgeWalk) (j : Fin w.n) :
    (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope w j ^ 2) =
      stripScaleFactor w *
        ∫ x in (stripPrevertex w j.castSucc)..(stripPrevertex w j.succ), stripDensity w x := by
  obtain ⟨C, _, hC⟩ := exists_stripScaleFactor_integral_eq w
  let j₀ : Fin w.n := ⟨0, w.hn⟩
  have hI0_pos : 0 < ∫ x in (stripPrevertex w 0)..(stripPrevertex w j₀.succ), stripDensity w x := by
    simpa [j₀] using stripDensity_subinterval_integral_pos w j₀
  have h0 := hC j₀
  have hj₀_cast : j₀.castSucc = 0 := Fin.ext rfl
  rw [hj₀_cast] at h0
  have hC_eq : stripScaleFactor w = C := by
    rw [stripScaleFactor_def, h0]
    exact mul_div_cancel_right₀ C hI0_pos.ne'
  rw [hC_eq]
  exact hC j

theorem stripScaleFactor_pos (w : BridgeWalk) : 0 < stripScaleFactor w := by
  obtain ⟨C, hC_pos, hC⟩ := exists_stripScaleFactor_integral_eq w
  let j₀ : Fin w.n := ⟨0, w.hn⟩
  have hI0_pos : 0 < ∫ x in (stripPrevertex w 0)..(stripPrevertex w j₀.succ), stripDensity w x := by
    simpa [j₀] using stripDensity_subinterval_integral_pos w j₀
  have h0 := hC j₀
  have hj₀_cast : j₀.castSucc = 0 := Fin.ext rfl
  rw [hj₀_cast] at h0
  have hC_eq : stripScaleFactor w = C := by
    rw [stripScaleFactor_def, h0]
    exact mul_div_cancel_right₀ C hI0_pos.ne'
  rwa [hC_eq]

private lemma turningExponent_eq_of_walkSlope_zero {w' : BridgeWalk}
    (hws : ∀ j : Fin w'.n, walkSlope w' j = 0) (k : Fin (w'.n + 1)) :
    turningExponent w' k = if k = 0 ∨ k = Fin.last w'.n then (-1 / 2 : ℝ) else 0 := by
  have hetaP : etaPlus w' k = if k = Fin.last w'.n then 0 else (1 / 2 : ℝ) := by
    induction k using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [etaPlus_castSucc, hws i, Real.arctan_zero, add_zero]
      have hne : i.castSucc ≠ Fin.last w'.n := Fin.castSucc_lt_last i |>.ne
      simp only [hne, ↓reduceIte]
      field_simp [Real.pi_ne_zero]
  have hetaM : etaMinus w' k = if k = 0 then 0 else (1 / 2 : ℝ) := by
    induction k using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [etaMinus_succ, hws i, Real.arctan_zero, sub_zero]
      have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
      simp only [hne, ↓reduceIte]
      field_simp [Real.pi_ne_zero]
  rw [turningExponent_def, interiorAngleRatio_def, hetaP, hetaM]
  have hne : (0 : Fin (w'.n + 1)) ≠ Fin.last w'.n := fun h => by
    have hv := congrArg Fin.val h
    exact w'.hn.ne (by simpa using hv)
  by_cases hk0 : k = 0 <;> by_cases hkn : k = Fin.last w'.n
  · exact absurd (hk0.symm.trans hkn) hne
  · simp [hk0, w'.hn.ne']; norm_num
  · simp [hkn, w'.hn.ne']; norm_num
  · simp [hk0, hkn]; norm_num

private lemma turningExponent_scale_zero (w : BridgeWalk) (k : Fin (w.n + 1)) :
    turningExponent (scaleWalk w 0) k =
      if k = 0 ∨ k = Fin.last w.n then (-1 / 2 : ℝ) else 0 :=
  @turningExponent_eq_of_walkSlope_zero (scaleWalk w 0)
    (fun j => (walkSlope_scaleWalk w 0 (⟨j.val, j.isLt⟩ : Fin w.n)).trans (zero_mul _)) k

private lemma stripDensity_scale_zero_ae {w : BridgeWalk} :
    ∀ x ∈ Ioo (0 : ℝ) 1, stripDensity (scaleWalk w 0) x = (Real.sqrt (x * (1 - x)))⁻¹ := by
  intro x hx
  have hsd : stripDensity (scaleWalk w 0) x =
      ∏ k : Fin (w.n + 1),
        |x - stripPrevertex (scaleWalk w 0) k| ^ turningExponent (scaleWalk w 0) k :=
    stripDensity_def (scaleWalk w 0) x
  rw [hsd]
  have h0 : (Finset.univ : Finset (Fin (w.n + 1))) =
      insert 0 (insert (Fin.last w.n) (Finset.univ.erase 0 |>.erase (Fin.last w.n))) := by
    ext k; simp [Finset.mem_insert, Finset.mem_erase]; tauto
  have hne : (0 : Fin (w.n + 1)) ≠ Fin.last w.n := fun h => by
    have hv := congrArg Fin.val h
    exact w.hn.ne (by simpa using hv)
  have h_not_0 : (0 : Fin (w.n + 1)) ∉
      insert (Fin.last w.n) ((Finset.univ.erase 0).erase (Fin.last w.n)) := by
    simp [hne]
  have h_not_last : Fin.last w.n ∉ (Finset.univ.erase 0).erase (Fin.last w.n) := by
    simp
  rw [h0, Finset.prod_insert h_not_0, Finset.prod_insert h_not_last]
  have h_rest : ∏ k ∈ (Finset.univ.erase 0).erase (Fin.last w.n),
      |x - stripPrevertex (scaleWalk w 0) k| ^ turningExponent (scaleWalk w 0) k = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkn : k ≠ Fin.last w.n := (Finset.mem_erase.mp hk).1
    have hexp : turningExponent (scaleWalk w 0) k = 0 := by
      rw [turningExponent_scale_zero w k]
      exact ite_eq_right_iff.mpr fun h => absurd h (not_or.mpr ⟨hk0, hkn⟩)
    rw [hexp, Real.rpow_zero]
  have hz0 : stripPrevertex (scaleWalk w 0) (0 : Fin (w.n + 1)) = 0 :=
    stripPrevertex_zero (scaleWalk w 0)
  have hzn : stripPrevertex (scaleWalk w 0) (Fin.last w.n) = 1 :=
    stripPrevertex_last (scaleWalk w 0)
  have he0 : turningExponent (scaleWalk w 0) (0 : Fin (w.n + 1)) = (-1 / 2 : ℝ) := by
    rw [turningExponent_scale_zero w 0]; simp
  have hen : turningExponent (scaleWalk w 0) (Fin.last w.n) = (-1 / 2 : ℝ) := by
    rw [turningExponent_scale_zero w (Fin.last w.n)]; simp
  rw [h_rest, mul_one, hz0, hzn, he0, hen, sub_zero, abs_of_pos hx.1, abs_sub_comm,
    abs_of_pos (sub_pos.mpr hx.2)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.1.le,
    Real.rpow_neg (sub_pos.mpr hx.2).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← mul_inv, ← Real.sqrt_mul hx.1.le]

lemma intervalIntegral_invSqrt_eq_pi_flatStripMap {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..u, (Real.sqrt (x * (1 - x)))⁻¹ = Real.pi * flatStripMap u := by
  have hint : IntervalIntegrable (fun x : ℝ => (Real.sqrt (x * (1 - x)))⁻¹) volume 0 u := by
    have h01 : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ))
        volume 0 u := by
      have hp1 : IntervalIntegrable (fun x : ℝ => |x - 0| ^ (-1 / 2 : ℝ)) volume 0 1 :=
        intervalIntegrable_abs_sub_rpow (by norm_num) 0 1
      have hp2 : IntervalIntegrable (fun x : ℝ => |x - 1| ^ (-1 / 2 : ℝ)) volume 0 1 :=
        intervalIntegrable_abs_sub_rpow (by norm_num) 0 1
      have hdom : IntervalIntegrable (fun x : ℝ => (x * (1 - x)) ^ (-1 / 2 : ℝ)) volume 0 1 := by
        have hsum : IntervalIntegrable
            (fun x : ℝ => 2 ^ (1 / 2 : ℝ) * (|x - 0| ^ (-1 / 2 : ℝ) + |x - 1| ^ (-1 / 2 : ℝ)))
            volume 0 1 := (hp1.add hp2).const_mul _
        refine IntervalIntegrable.mono_fun hsum ?_ ?_
        · refine Measurable.aestronglyMeasurable ?_
          fun_prop
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
          rw [uIoc_of_le zero_le_one] at hx
          have hx0 : 0 < x := hx.1
          have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg hx0.le hx1) _),
            Real.norm_of_nonneg (by positivity)]
          rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1
          · norm_num
            positivity
          · rcases le_total x (1 / 2) with hhalf | hhalf
            · have h1x : 1 / 2 ≤ 1 - x := by linarith
              have hpow : (1 - x) ^ (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h1x (by norm_num)
              have hhalf_eq : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) := by
                rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
                  one_div, Real.inv_rpow (by norm_num), inv_inv]
              rw [Real.mul_rpow hx0.le hx1]
              calc x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ)
                  ≤ x ^ (-1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_left (hhalf_eq ▸ hpow) (Real.rpow_nonneg hx0.le _)
                _ = 2 ^ (1 / 2 : ℝ) * |x - 0| ^ (-1 / 2 : ℝ) := by
                    rw [sub_zero, abs_of_pos hx0, mul_comm]
                _ ≤ 2 ^ (1 / 2 : ℝ) * (|x - 0| ^ (-1 / 2 : ℝ) + |x - 1| ^ (-1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
            · have hpow : x ^ (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hhalf (by norm_num)
              have hhalf_eq : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) := by
                rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by norm_num),
                  one_div, Real.inv_rpow (by norm_num), inv_inv]
              rw [Real.mul_rpow hx0.le hx1]
              calc x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ)
                  ≤ 2 ^ (1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_right (hhalf_eq ▸ hpow) (Real.rpow_nonneg hx1 _)
                _ = 2 ^ (1 / 2 : ℝ) * |x - 1| ^ (-1 / 2 : ℝ) := by
                    rw [abs_sub_comm, abs_of_nonneg hx1]
                _ ≤ 2 ^ (1 / 2 : ℝ) * (|x - 0| ^ (-1 / 2 : ℝ) + |x - 1| ^ (-1 / 2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
      refine intervalIntegrable_congr_uIoc
        (hdom.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl hu)))) fun x hx => ?_
      rw [uIoc_of_le hu.1] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr (hx.2.trans hu.2)
      rw [Real.mul_rpow hx0 hx1]
    refine intervalIntegrable_congr_uIoc h01 fun x hx => ?_
    rw [uIoc_of_le hu.1] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr (hx.2.trans hu.2)
    rw [Real.sqrt_mul hx0, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx0, Real.rpow_neg hx1]
  have hf_cont : ContinuousOn (fun x => Real.pi * flatStripMap x) (Icc 0 u) := by
    rw [funext flatStripMap_def]
    exact (continuous_const.mul (continuous_const.mul
      (Real.continuous_arcsin.comp Real.continuous_sqrt))).continuousOn
  have hf_deriv : ∀ x ∈ Ioo 0 u,
      HasDerivAt (fun x => Real.pi * flatStripMap x) (Real.sqrt (x * (1 - x)))⁻¹ x := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hu.2⟩
    have hd := (hasDerivAt_flatStripMap hx01).const_mul Real.pi
    refine hd.congr_deriv ?_
    field_simp [Real.pi_ne_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hf_cont hf_deriv hint]
  simp [flatStripMap_def]

private lemma intervalIntegral_stripDensity_scale_zero (w : BridgeWalk) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ x in a..b, stripDensity (scaleWalk w 0) x = Real.pi * (flatStripMap b - flatStripMap a) := by
  have h1 : ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..u, stripDensity (scaleWalk w 0) x = Real.pi * flatStripMap u := by
    intro u hu
    rw [← intervalIntegral_invSqrt_eq_pi_flatStripMap hu]
    refine intervalIntegral.integral_congr_ae ?_
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hu.1] at hx
    rcases eq_or_lt_of_le (hx.2.trans hu.2) with rfl | hx1
    · rw [sub_self, mul_zero, Real.sqrt_zero, inv_zero, stripDensity_def]
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last (scaleWalk w 0).n)) ?_
      rw [stripPrevertex_last (scaleWalk w 0), sub_self, abs_zero,
        @turningExponent_eq_of_walkSlope_zero (scaleWalk w 0)
          (fun j => (walkSlope_scaleWalk w 0 (⟨j.val, j.isLt⟩ : Fin w.n)).trans (zero_mul _))]
      simp [Real.zero_rpow]
    · exact stripDensity_scale_zero_ae x ⟨hx.1, hx1⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_stripDensity (scaleWalk w 0) 0 a)
    (intervalIntegrable_stripDensity (scaleWalk w 0) a b)
  rw [h1 a ha, h1 b hb] at hadd
  linarith

private lemma fin_sum_lt_sub {m : ℕ} (k : Fin (m + 1)) (f : Fin (m + 1) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k.val), (f j.succ - f j.castSucc) =
      f k - f 0 := by
  induction k using Fin.inductionOn with
  | zero => simp
  | @succ k' ih =>
    have hs_eq : Finset.univ.filter (fun j : Fin m => j.val < k'.succ.val) =
        insert k' (Finset.univ.filter fun j : Fin m => j.val < k'.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.ext_iff]
      omega
    have hk'_not : k' ∉ Finset.univ.filter (fun j : Fin m => j.val < k'.val) := by simp
    rw [hs_eq, Finset.sum_insert hk'_not]
    simp only [Fin.val_castSucc] at ih
    rw [ih]
    ring

private lemma fin_sum_univ_sub {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
  have huniv : (Finset.univ : Finset (Fin m)) =
      Finset.univ.filter (fun j : Fin m => j.val < (Fin.last m).val) := by
    ext j; simp
  rw [huniv]
  exact fin_sum_lt_sub (Fin.last m) f

/-- At `β = 0`, the canonical Schwarz–Christoffel scale factor equals `1 / π`. -/
@[simp]
theorem stripScaleFactor_scale_zero (w : BridgeWalk) :
    stripScaleFactor (scaleWalk w 0) = Real.pi⁻¹ := by
  let z0 : Fin (w.n + 1) → ℝ := fun i => stripPrevertex (scaleWalk w 0) i
  have hsum : ∑ j : Fin w.n,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w 0) j ^ 2) =
      stripScaleFactor (scaleWalk w 0) * ∑ j : Fin w.n,
        ∫ x in (z0 j.castSucc)..(z0 j.succ), stripDensity (scaleWalk w 0) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact stripPrevertex_integral_eq (scaleWalk w 0) j
  have hlhs : ∑ j : Fin w.n,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w 0) j ^ 2) = 1 := by
    have hsimp : ∀ j : Fin w.n,
        (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w 0) j ^ 2) =
          w.t j.succ - w.t j.castSucc := fun j => by
      rw [walkSlope_scaleWalk]
      simp
    simp_rw [hsimp]
    have htn : w.t (Fin.last w.n) = 1 := w.htn
    rw [fin_sum_univ_sub w.t, htn, w.ht0, sub_zero]
  have hrhs_sum : ∑ j : Fin w.n,
      ∫ x in (z0 j.castSucc)..(z0 j.succ), stripDensity (scaleWalk w 0) x = Real.pi := by
    have hterm : ∀ j : Fin w.n,
        ∫ x in (z0 j.castSucc)..(z0 j.succ), stripDensity (scaleWalk w 0) x =
          Real.pi * (flatStripMap (z0 j.succ) - flatStripMap (z0 j.castSucc)) := fun j => by
      have ha_mem : z0 j.castSucc ∈ Icc (0 : ℝ) 1 :=
        stripPrevertex_mem_Icc (scaleWalk w 0) j.castSucc
      have hb_mem : z0 j.succ ∈ Icc (0 : ℝ) 1 :=
        stripPrevertex_mem_Icc (scaleWalk w 0) j.succ
      exact intervalIntegral_stripDensity_scale_zero w ha_mem hb_mem
    simp_rw [hterm, ← Finset.mul_sum]
    rw [fin_sum_univ_sub (fun i => flatStripMap (z0 i))]
    have hz0 : z0 0 = 0 := stripPrevertex_zero (scaleWalk w 0)
    have hzn : z0 (Fin.last w.n) = 1 := stripPrevertex_last (scaleWalk w 0)
    have hf1 : flatStripMap 1 = 1 := by
      rw [flatStripMap_def, Real.sqrt_one, Real.arcsin_one]
      field_simp [Real.pi_ne_zero]
    have hf0 : flatStripMap 0 = 0 := by simp [flatStripMap_def]
    rw [hz0, hzn, hf1, hf0, sub_zero, mul_one]
  rw [hlhs, hrhs_sum] at hsum
  exact eq_inv_of_mul_eq_one_left hsum.symm

lemma injOn_flatStripMap : InjOn flatStripMap (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [flatStripMap_def, flatStripMap_def] at hab
  have hsin_arg : Real.arcsin (Real.sqrt a) = Real.arcsin (Real.sqrt b) :=
    mul_left_cancel₀ (div_ne_zero two_ne_zero Real.pi_ne_zero) hab
  have hsq : Real.sqrt a = Real.sqrt b := by
    have h1 : Real.sqrt a ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg a], by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha.2⟩
    have h2 : Real.sqrt b ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg b], by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb.2⟩
    have hs := congrArg Real.sin hsin_arg
    rwa [Real.sin_arcsin h1.1 h1.2, Real.sin_arcsin h2.1 h2.2] at hs
  have := congrArg (· ^ 2) hsq
  rwa [Real.sq_sqrt ha.1, Real.sq_sqrt hb.1] at this

/-- At `β = 0`, the `k`-th normalized prevertex equals `zerothPrevertex w k = sin²(π t_k / 2)`. -/
@[simp]
theorem stripPrevertex_scale_zero (w : BridgeWalk) (k : Fin (w.n + 1)) :
    stripPrevertex (scaleWalk w 0) k = zerothPrevertex w k := by
  let z0 : Fin (w.n + 1) → ℝ := fun i => stripPrevertex (scaleWalk w 0) i
  let s : Finset (Fin w.n) := Finset.univ.filter fun j => j.val < k.val
  have hsum : ∑ j ∈ s,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w 0) j ^ 2) =
      stripScaleFactor (scaleWalk w 0) * ∑ j ∈ s,
        ∫ x in (z0 j.castSucc)..(z0 j.succ), stripDensity (scaleWalk w 0) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact stripPrevertex_integral_eq (scaleWalk w 0) j
  have hlhs : ∑ j ∈ s,
      (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w 0) j ^ 2) =
      w.t k := by
    have hsimp : ∀ j : Fin w.n,
        (w.t j.succ - w.t j.castSucc) * Real.sqrt (1 + walkSlope (scaleWalk w 0) j ^ 2) =
          w.t j.succ - w.t j.castSucc := fun j => by
      rw [walkSlope_scaleWalk]
      simp
    simp_rw [hsimp]
    rw [show s = Finset.univ.filter (fun j : Fin w.n => j.val < k.val) from rfl,
      fin_sum_lt_sub k w.t, w.ht0, sub_zero]
  have hrhs : stripScaleFactor (scaleWalk w 0) * ∑ j ∈ s,
      ∫ x in (z0 j.castSucc)..(z0 j.succ), stripDensity (scaleWalk w 0) x =
      flatStripMap (z0 k) := by
    have hterm : ∀ j : Fin w.n,
        ∫ x in (z0 j.castSucc)..(z0 j.succ), stripDensity (scaleWalk w 0) x =
          Real.pi * (flatStripMap (z0 j.succ) - flatStripMap (z0 j.castSucc)) := fun j => by
      have ha_mem : z0 j.castSucc ∈ Icc (0 : ℝ) 1 :=
        stripPrevertex_mem_Icc (scaleWalk w 0) j.castSucc
      have hb_mem : z0 j.succ ∈ Icc (0 : ℝ) 1 :=
        stripPrevertex_mem_Icc (scaleWalk w 0) j.succ
      exact intervalIntegral_stripDensity_scale_zero w ha_mem hb_mem
    simp_rw [hterm, ← Finset.mul_sum]
    rw [show s = Finset.univ.filter (fun j : Fin w.n => j.val < k.val) from rfl,
      fin_sum_lt_sub k (fun i => flatStripMap (z0 i))]
    have hz0 : z0 0 = 0 := stripPrevertex_zero (scaleWalk w 0)
    rw [hz0, show flatStripMap 0 = 0 by simp [flatStripMap_def], sub_zero,
      stripScaleFactor_scale_zero]
    field_simp [Real.pi_ne_zero]
  have hflat : flatStripMap (z0 k) = flatStripMap (zerothPrevertex w k) := by
    rw [flatStripMap_zerothPrevertex w k, ← hlhs, hsum, hrhs]
  exact injOn_flatStripMap (stripPrevertex_mem_Icc (scaleWalk w 0) k)
    (zerothPrevertex_mem_Icc w k) hflat

end Papers.arxiv_2312_17705

