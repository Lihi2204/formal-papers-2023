module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MusielakSobolev.ConjugateScaling
public import PaperLib.Analysis.MusielakSobolev.FractionalCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Standing Assumptions and Open-Domain Extensions

Standing assumptions `(g_1)-(g_5)`, `(\mathcal{B}_f)`, `(A_1)`, `(cA)`, `(G_1)`, `(G_2)` from
Sections 1–2 of Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`), together with open-domain
density extension `extendDensity`, implication `s * g^+ < d → (g_5)`, and a standing-hypothesis
joint non-vacuity witness.

## Main declarations

* `twoPointFlux`, `AssumesG14`, `extendDensity`, `extendDensity_assumesG14`
* `AssumesBf`, `extendDensity_uniformUnitBoundsOn`, `AssumesG5`, `AssumesCA`, `AssumesG1`,
  `AssumesG2`, `assumesG5_of_lt_dim`, `assumesG14_nonvacuous`

## Source correspondence

Formalizes Section 1--2 structural assumptions (`main.tex:125-490`, `590-645`).
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

noncomputable section
public section

/-- The odd two-point flux `g(x, y, t) = t * a(x, y, |t|)` (`0` at `t = 0`), whose antiderivative
is `G(x, y, t) = ∫ τ in 0..|t|, τ * a(x, y, τ) dτ`. -/
@[expose]
def twoPointFlux {X : Type*} (a : X → X → ℝ → ℝ) (x y : X) (t : ℝ) : ℝ :=
  genFlux (uncurryTwoPoint a) (x, y) t

theorem twoPointFlux_def {X : Type*} (a : X → X → ℝ → ℝ) (x y : X) (t : ℝ) :
    twoPointFlux a x y t = genFlux (uncurryTwoPoint a) (x, y) t :=
  rfl

@[simp]
theorem twoPointFlux_zero {X : Type*} (a : X → X → ℝ → ℝ) (x y : X) :
    twoPointFlux a x y 0 = 0 :=
  genFlux_zero _ _

@[simp]
theorem twoPointFlux_neg {X : Type*} (a : X → X → ℝ → ℝ) (x y : X) (t : ℝ) :
    twoPointFlux a x y (-t) = -twoPointFlux a x y t :=
  genFlux_neg _ _ _

theorem twoPointFlux_of_pos {X : Type*} (a : X → X → ℝ → ℝ) (x y : X) {t : ℝ} (ht : 0 < t) :
    twoPointFlux a x y t = t * a x y t :=
  genFlux_of_pos _ _ ht

/-- Standing assumptions `(g_1)-(g_4)` on an open subset `Ω ⊆ ℝ^d` (`d ≥ 2`, `s ∈ (0, 1)`,
`1 < gMinus ≤ gPlus < gMinus_* = d * gMinus / (d - s * gMinus)`). -/
structure AssumesG14 (d : ℕ) (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (gMinus gPlus : ℝ) : Prop where
  hd2 : 2 ≤ d
  hs0 : 0 < s
  hs1 : s < 1
  hg_lo : 1 < gMinus
  hg_le : gMinus ≤ gPlus
  hs_lo : s * gMinus < (d : ℝ)
  hg_crit : gPlus < fracSobolevConjugateExp d s gMinus
  ha_meas : ∀ t > 0, Measurable fun
    p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ a p.1 p.2 t
  ha_on : ∀ x ∈ Ω, ∀ y ∈ Ω, IsNFunctionDensity (a x y) ∧
    StrictMonoOn (fun t ↦ t * a x y t) (Ioi 0) ∧
    HasSimonenkoBounds (a x y) (twoPointNFunctionOfDensity a x y) gMinus gPlus

namespace AssumesG14

theorem hd_pos {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) : 0 < d :=
  lt_of_lt_of_le (by norm_num) h.hd2

theorem hg_pos {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) : 0 < gMinus :=
  zero_lt_one.trans h.hg_lo

theorem hgPlus_pos {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) : 0 < gPlus :=
  h.hg_pos.trans_le h.hg_le

theorem simonenko_div {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) {t : ℝ} (ht : 0 < t) :
    gMinus ≤ a x y t * t ^ 2 / twoPointNFunctionOfDensity a x y t ∧
      a x y t * t ^ 2 / twoPointNFunctionOfDensity a x y t ≤ gPlus := by
  obtain ⟨hdens, _, hsim⟩ := h.ha_on x hx y hy
  have hGpos : 0 < twoPointNFunctionOfDensity a x y t :=
    hdens.isNFunction.pos_of_ne_zero ht.ne'
  obtain ⟨hlo, hhi⟩ := (hasSimonenkoBounds_iff.1 hsim) t ht
  exact ⟨(le_div_iff₀ hGpos).2 hlo, (div_le_iff₀ hGpos).2 hhi⟩

theorem diagTrace_bounds {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    IsNFunctionDensity (diagTrace a x) ∧
      StrictMonoOn (fun t ↦ t * diagTrace a x t) (Ioi 0) ∧
      HasSimonenkoBounds (diagTrace a x)
        (diagTrace (twoPointNFunctionOfDensity a) x) gMinus gPlus :=
  h.ha_on x hx x hx

theorem isGenNFunctionDensity_univ {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus) :
    IsGenNFunctionDensity (uncurryTwoPoint a) := by
  refine isGenNFunctionDensity_iff.2 ⟨fun t ht ↦ h.ha_meas t ht, fun p ↦ ?_⟩
  exact ⟨(h.ha_on p.1 (mem_univ _) p.2 (mem_univ _)).1,
    (h.ha_on p.1 (mem_univ _) p.2 (mem_univ _)).2.1⟩

theorem isGenNFunction_univ {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus) :
    IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)) := by
  rw [uncurryTwoPoint_twoPointNFunctionOfDensity]
  exact h.isGenNFunctionDensity_univ.isGenNFunction

theorem hasUniformSimonenkoBounds_univ {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus) :
    HasUniformSimonenkoBoundsOn Set.univ (uncurryTwoPoint a)
      (genNFunctionOfDensity (uncurryTwoPoint a)) gMinus gPlus := by
  intro p _
  exact (h.ha_on p.1 (mem_univ _) p.2 (mem_univ _)).2.2

theorem hasUniformScalingBounds_univ {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Set.univ a gMinus gPlus) :
    HasUniformScalingBoundsOn Set.univ
      (uncurryTwoPoint (twoPointNFunctionOfDensity a)) gMinus gPlus := by
  rw [uncurryTwoPoint_twoPointNFunctionOfDensity]
  exact h.hasUniformSimonenkoBounds_univ.hasUniformScalingBoundsOn h.isGenNFunctionDensity_univ
    h.hg_pos h.hg_le

end AssumesG14

/-- Canonical piecewise extension of an open-domain density `a` on `Ω ×ˢ Ω` to all of `ℝ^d × ℝ^d`,
matching `C₁ * |t|^gMinus` outside `Ω ×ˢ Ω`. -/
@[expose]
def extendDensity {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (C₁ gMinus : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  let _ := Classical.propDecidable (x ∈ Ω ∧ y ∈ Ω)
  if x ∈ Ω ∧ y ∈ Ω then a x y t else C₁ * gMinus * t ^ (gMinus - 2)

theorem extendDensity_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (C₁ gMinus : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    extendDensity Ω C₁ gMinus a x y t =
      (let _ := Classical.propDecidable (x ∈ Ω ∧ y ∈ Ω)
      if x ∈ Ω ∧ y ∈ Ω then a x y t else C₁ * gMinus * t ^ (gMinus - 2)) :=
  rfl

@[simp]
theorem extendDensity_apply_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {C₁ gMinus : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) (t : ℝ) :
    extendDensity Ω C₁ gMinus a x y t = a x y t := by
  dsimp only [extendDensity]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hx, hy⟩)

@[simp]
theorem extendDensity_apply_not_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {C₁ gMinus : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ¬(x ∈ Ω ∧ y ∈ Ω)) (t : ℝ) :
    extendDensity Ω C₁ gMinus a x y t = C₁ * gMinus * t ^ (gMinus - 2) := by
  dsimp only [extendDensity]
  exact ite_eq_right_of_eq_false _ _ (eq_false hxy)

theorem twoPointNFunctionOfDensity_extendDensity_mem {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C₁ gMinus : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (hy : y ∈ Ω) (t : ℝ) :
    twoPointNFunctionOfDensity (extendDensity Ω C₁ gMinus a) x y t =
      twoPointNFunctionOfDensity a x y t := by
  simp only [twoPointNFunctionOfDensity_def, nFunctionOfDensity_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [extendDensity_apply_mem hx hy]

theorem diagTrace_extendDensity_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {C₁ gMinus : ℝ} {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) (t : ℝ) :
    diagTrace (twoPointNFunctionOfDensity (extendDensity Ω C₁ gMinus a)) x t =
      diagTrace (twoPointNFunctionOfDensity a) x t :=
  twoPointNFunctionOfDensity_extendDensity_mem hx hx t

theorem twoPointNFunctionOfDensity_extendDensity_not_mem {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C₁ gMinus : ℝ} (hg : 1 < gMinus)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : ¬(x ∈ Ω ∧ y ∈ Ω)) (t : ℝ) :
    twoPointNFunctionOfDensity (extendDensity Ω C₁ gMinus a) x y t = C₁ * |t| ^ gMinus := by
  have hfun : (fun s : ℝ ↦ s * extendDensity Ω C₁ gMinus a x y s) =
      fun s ↦ (C₁ * gMinus) * (s * s ^ (gMinus - 2)) := by
    ext s
    rw [extendDensity_apply_not_mem hxy]
    ring
  rw [twoPointNFunctionOfDensity_def, nFunctionOfDensity_def, hfun,
    intervalIntegral.integral_const_mul]
  have hrpow : ∫ s in (0 : ℝ)..|t|, s * s ^ (gMinus - 2) = |t| ^ gMinus / gMinus := by
    simpa [nFunctionOfDensity_def] using nFunctionOfDensity_rpow_sub_two hg t
  rw [hrpow]
  have hg0 : gMinus ≠ 0 := (zero_lt_one.trans hg).ne'
  field_simp

private lemma isNFunctionDensity_const_rpow_sub_two {c p : ℝ} (hc : 0 < c) (hp : 1 < p) :
    IsNFunctionDensity (fun t : ℝ ↦ c * t ^ (p - 2)) ∧
      StrictMonoOn (fun t : ℝ ↦ t * (c * t ^ (p - 2))) (Ioi 0) ∧
      HasSimonenkoBounds (fun t : ℝ ↦ c * t ^ (p - 2))
        (nFunctionOfDensity fun t : ℝ ↦ c * t ^ (p - 2)) p p := by
  obtain ⟨h0_cont, h0_pos, h0_mono, h0_zero, h0_top⟩ :=
    isNFunctionDensity_iff.1 (isNFunctionDensity_rpow_sub_two hp)
  have hs0 := hasSimonenkoBounds_rpow_sub_two hp
  have hmul : ∀ t : ℝ, t * (c * t ^ (p - 2)) = c * (t * t ^ (p - 2)) := fun t ↦ by ring
  have hPhi : ∀ t : ℝ, nFunctionOfDensity (fun s : ℝ ↦ c * s ^ (p - 2)) t =
      c * nFunctionOfDensity (fun s : ℝ ↦ s ^ (p - 2)) t := fun t ↦ by
    simp only [nFunctionOfDensity_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  refine ⟨isNFunctionDensity_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
    hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
  · exact h0_cont.const_mul c
  · exact fun t ht ↦ mul_pos hc (h0_pos t ht)
  · simp_rw [hmul]
    exact fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (h0_mono hx hy hxy) hc.le
  · have htend : (fun t ↦ t * (c * t ^ (p - 2))) = fun t ↦ c * (t * t ^ (p - 2)) :=
      funext hmul
    rw [htend]
    simpa only [mul_zero] using h0_zero.const_mul c
  · have htend : (fun t ↦ t * (c * t ^ (p - 2))) = fun t ↦ c * (t * t ^ (p - 2)) :=
      funext hmul
    rw [htend]
    exact Filter.Tendsto.const_mul_atTop hc h0_top
  · intro x hx y hy hxy
    dsimp only
    have hp1 : 0 < p - 1 := sub_pos.2 hp
    have hpow_eq : ∀ z : ℝ, 0 < z → z * (c * z ^ (p - 2)) = c * z ^ (p - 1) := fun z hz ↦ by
      calc z * (c * z ^ (p - 2)) = c * (z ^ (1 : ℝ) * z ^ (p - 2)) := by
            rw [Real.rpow_one]; ring
        _ = c * z ^ (1 + (p - 2)) := by rw [← Real.rpow_add hz]
        _ = c * z ^ (p - 1) := by ring_nf
    rw [hpow_eq x hx, hpow_eq y hy]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hxy hp1) hc
  · rw [hPhi t]
    obtain ⟨hlo, hhi⟩ := (hasSimonenkoBounds_iff.1 hs0) t ht
    refine ⟨?_, ?_⟩
    · calc p * (c * nFunctionOfDensity (fun s ↦ s ^ (p - 2)) t)
          = c * (p * nFunctionOfDensity (fun s ↦ s ^ (p - 2)) t) := by ring
        _ ≤ c * (t ^ (p - 2) * t ^ 2) := mul_le_mul_of_nonneg_left hlo hc.le
        _ = c * t ^ (p - 2) * t ^ 2 := by ring
    · calc c * t ^ (p - 2) * t ^ 2 = c * (t ^ (p - 2) * t ^ 2) := by ring
        _ ≤ c * (p * nFunctionOfDensity (fun s ↦ s ^ (p - 2)) t) :=
            mul_le_mul_of_nonneg_left hhi hc.le
        _ = p * (c * nFunctionOfDensity (fun s ↦ s ^ (p - 2)) t) := by ring

theorem extendDensity_assumesG14 {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {C₁ : ℝ} (hC₁ : 0 < C₁)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) :
    AssumesG14 d s Set.univ (extendDensity Ω C₁ gMinus a) gMinus gPlus where
  hd2 := h.hd2
  hs0 := h.hs0
  hs1 := h.hs1
  hg_lo := h.hg_lo
  hg_le := h.hg_le
  hs_lo := h.hs_lo
  hg_crit := h.hg_crit
  ha_meas t ht := by
    classical
    have hS : MeasurableSet (Ω ×ˢ Ω) := hΩ.measurableSet.prod hΩ.measurableSet
    have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        extendDensity Ω C₁ gMinus a p.1 p.2 t) =
        (Ω ×ˢ Ω).piecewise (fun p ↦ a p.1 p.2 t)
          (fun _ ↦ C₁ * gMinus * t ^ (gMinus - 2)) := by
      ext p
      dsimp only [Set.piecewise]
      by_cases hp : p.1 ∈ Ω ∧ p.2 ∈ Ω
      · rw [extendDensity_apply_mem hp.1 hp.2, ite_eq_left_of_eq_true _ _ (eq_true (mem_prod.2 hp))]
      · rw [extendDensity_apply_not_mem hp,
          ite_eq_right_of_eq_false _ _ (eq_false (by simpa [mem_prod] using hp))]
    rw [hfun]
    exact Measurable.piecewise hS (h.ha_meas t ht) measurable_const
  ha_on x _ y _ := by
    by_cases hxy : x ∈ Ω ∧ y ∈ Ω
    · have ha := h.ha_on x hxy.1 y hxy.2
      have hG : twoPointNFunctionOfDensity (extendDensity Ω C₁ gMinus a) x y =
          twoPointNFunctionOfDensity a x y :=
        funext (twoPointNFunctionOfDensity_extendDensity_mem hxy.1 hxy.2)
      have ha_eq : extendDensity Ω C₁ gMinus a x y = a x y :=
        funext (extendDensity_apply_mem hxy.1 hxy.2)
      rw [ha_eq, hG]
      exact ha
    · have ha_eq : extendDensity Ω C₁ gMinus a x y = fun t ↦ C₁ * gMinus * t ^ (gMinus - 2) :=
        funext (extendDensity_apply_not_mem hxy)
      have hG : twoPointNFunctionOfDensity (extendDensity Ω C₁ gMinus a) x y =
          nFunctionOfDensity (fun t ↦ C₁ * gMinus * t ^ (gMinus - 2)) := by
        ext t
        rw [twoPointNFunctionOfDensity_def, ha_eq]
      rw [ha_eq, hG]
      obtain ⟨hd, hst, hs⟩ := isNFunctionDensity_const_rpow_sub_two
        (mul_pos hC₁ h.hg_pos) h.hg_lo
      refine ⟨hd, hst, hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
      obtain ⟨hlo, hhi⟩ := (hasSimonenkoBounds_iff.1 hs) t ht
      have hGnn : 0 ≤ nFunctionOfDensity (fun s ↦ C₁ * gMinus * s ^ (gMinus - 2)) t :=
        hd.isNFunction.nonneg t
      exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right h.hg_le hGnn)⟩

/-- Standing fractional boundedness condition `(\mathcal{B}_f)`: `C₁ ≤ Φ(p, 1) ≤ C₂`
on `Ω ×ˢ Ω`. -/
@[expose]
def AssumesBf {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (C₁ C₂ : ℝ) : Prop :=
  UniformUnitBoundsOn (Ω ×ˢ Ω) (uncurryTwoPoint Φ) C₁ C₂

theorem assumesBf_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {C₁ C₂ : ℝ} :
    AssumesBf Ω Φ C₁ C₂ ↔
      0 < C₁ ∧ C₁ ≤ C₂ ∧ ∀ x ∈ Ω, ∀ y ∈ Ω, C₁ ≤ Φ x y 1 ∧ Φ x y 1 ≤ C₂ := by
  simp only [AssumesBf, uniformUnitBoundsOn_iff, uncurryTwoPoint_apply, mem_prod, and_imp,
    Prod.forall]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x hx y hy ↦ h3 x y hx hy⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x y hx hy ↦ h3 x hx y hy⟩⟩

theorem extendDensity_uniformUnitBoundsOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {C₁ C₂ gMinus : ℝ} (hg : 1 < gMinus)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hbf : AssumesBf Ω (twoPointNFunctionOfDensity a) C₁ C₂) :
    UniformUnitBoundsOn Set.univ
      (uncurryTwoPoint (twoPointNFunctionOfDensity (extendDensity Ω C₁ gMinus a))) C₁ C₂ := by
  obtain ⟨hC₁, hC₁₂, hbd⟩ := assumesBf_iff.1 hbf
  refine uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun p _ ↦ ?_⟩
  rw [uncurryTwoPoint_apply]
  by_cases hp : p.1 ∈ Ω ∧ p.2 ∈ Ω
  · rw [twoPointNFunctionOfDensity_extendDensity_mem hp.1 hp.2]
    exact hbd p.1 hp.1 p.2 hp.2
  · rw [twoPointNFunctionOfDensity_extendDensity_not_mem hg hp]
    simp only [abs_one, Real.one_rpow, mul_one]
    exact ⟨le_rfl, hC₁₂⟩

/-- Condition `(g_5)` (fractional Donaldson--Trudinger critical integral) for `Φ_x` on `Ω`. -/
@[expose]
def AssumesG5 {d : ℕ} (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  FracDonaldsonTrudingerOn Ω d s Φ

theorem assumesG5_iff {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} :
    AssumesG5 s Ω Φ ↔ ∀ x ∈ Ω, FracDonaldsonTrudinger d s (Φ x) :=
  fracDonaldsonTrudingerOn_iff

/-- Structural growth bounds `\eqref{cA}` for a generalized `N`-function density `a_dens` on `Ω`:
`1 < ℓ_A ≤ A'(x,t) t / A(x,t) ≤ m_A < ∞`. -/
@[expose]
def AssumesCA {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a_dens : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (ℓ_A m_A : ℝ) : Prop :=
  1 < ℓ_A ∧ ℓ_A ≤ m_A ∧ (∀ t > 0, Measurable fun x ↦ a_dens x t) ∧
    ∀ x ∈ Ω, IsNFunctionDensity (a_dens x) ∧ StrictMonoOn (fun t ↦ t * a_dens x t) (Ioi 0) ∧
      HasSimonenkoBounds (a_dens x) (genNFunctionOfDensity a_dens x) ℓ_A m_A

theorem hasScalingBounds_of_assumesCA {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a_dens : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {ℓ_A m_A : ℝ}
    (hca : AssumesCA Ω a_dens ℓ_A m_A) :
    HasUniformScalingBoundsOn Ω (genNFunctionOfDensity a_dens) ℓ_A m_A := by
  intro x hx
  obtain ⟨hℓ, hℓm, _, ha_on⟩ := hca
  obtain ⟨hd, _, hsim⟩ := ha_on x hx
  have heq : genNFunctionOfDensity a_dens x = nFunctionOfDensity (a_dens x) :=
    funext fun t ↦ genNFunctionOfDensity_apply a_dens x t
  rw [heq]
  rw [heq] at hsim
  exact hd.hasScalingBounds (zero_lt_one.trans hℓ) hℓm hsim

/-- Condition `(G_1)` (`\eqref{mla1}`): `limsup_{|t| → 0} A_x(|t|) / G_x(|t|) < ∞`
uniformly on `Ω`. -/
@[expose]
def AssumesG1 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  UniformBoundedAtZeroOn Ω A G

/-- Condition `(G_2)` (`\eqref{mla2}`): `A_x(|t|) ≤ G_x(|t|)^a * (G_x^*(|t|))^{1-a}`
for `|t| ≤ 1`. -/
@[expose]
def AssumesG2 {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (A G Gstar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (a_exp : ℝ) : Prop :=
  0 < a_exp ∧ a_exp < 1 ∧ ∀ x ∈ Ω, ∀ t : ℝ, |t| ≤ 1 →
    A x |t| ≤ G x |t| ^ a_exp * Gstar x |t| ^ (1 - a_exp)

/-- Under `(g_1)-(g_4)` and the subcritical upper bound `s * g^+ < d`, condition `(g_5)` holds
automatically on `Ω`. -/
theorem assumesG5_of_lt_dim {d : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus : ℝ} (h : AssumesG14 d s Ω a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ)) :
    AssumesG5 s Ω (diagTrace (twoPointNFunctionOfDensity a)) := by
  let a' := extendDensity Ω 1 gMinus a
  have h' := extendDensity_assumesG14 hΩ zero_lt_one h
  have hG' := h'.isGenNFunction_univ
  have hsc' := h'.hasUniformScalingBounds_univ.diagTrace_univ
  have hdt := hsc'.fracDonaldsonTrudingerOn h.hd_pos h.hs0 hG'.diagTrace h.hg_pos h.hg_le hs_hi
  intro x hx
  have hdiag : diagTrace (twoPointNFunctionOfDensity a') x =
      diagTrace (twoPointNFunctionOfDensity a) x :=
    funext (diagTrace_extendDensity_mem hx)
  rw [← hdiag]
  exact hdt x (mem_univ x)

/-- Intended-domain joint non-vacuity check: a concrete two-point double-phase kernel in `ℝ³`
with `s = 3 / 4`, `gMinus = 2`, `gPlus = 3` satisfies `AssumesG14`, `AssumesBf`, `TwoPointA1`,
`s * gPlus < 3`, `AssumesG5`, and density monotonicity (`MonotoneOn`). -/
theorem assumesG14_nonvacuous :
    let a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
      fun _ _ t ↦ t ^ (2 - 2 : ℝ) + t ^ (3 - 2 : ℝ)
    AssumesG14 3 (3 / 4) Set.univ a 2 3 ∧
      AssumesBf Set.univ (twoPointNFunctionOfDensity a) (5 / 6) (5 / 6) ∧
      TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 ∧
      ((3 / 4 : ℝ) * 3 < (3 : ℝ)) ∧
      AssumesG5 (3 / 4) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) ∧
      (∀ x y, MonotoneOn (a x y) (Ioi 0)) := by
  intro a
  have ha_pos : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ {t : ℝ}, 0 < t → a x y t = 1 + t := by
    intro x y t ht
    dsimp [a]
    rw [show (2 - 2 : ℝ) = 0 by ring, show (3 - 2 : ℝ) = 1 by ring, Real.rpow_zero, Real.rpow_one]
  have hG_eq : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ,
      twoPointNFunctionOfDensity a x y t = |t| ^ 2 / 2 + |t| ^ 3 / 3 := by
    intro x y t
    rw [twoPointNFunctionOfDensity_def, nFunctionOfDensity_def]
    have hcongr : ∫ τ in (0 : ℝ)..|t|, τ * a x y τ = ∫ τ in (0 : ℝ)..|t|, (τ + τ ^ 2) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ0 : 0 ≤ τ := (Set.mem_Icc.1 (by simpa [Set.uIcc_of_le (abs_nonneg t)] using hτ)).1
      rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
      · simp
      · rw [ha_pos x y hτ_pos]
        ring
    calc ∫ τ in (0 : ℝ)..|t|, τ * a x y τ
        = ∫ τ in (0 : ℝ)..|t|, (τ + τ ^ 2) := hcongr
      _ = (∫ τ in (0 : ℝ)..|t|, τ) + (∫ τ in (0 : ℝ)..|t|, τ ^ 2) :=
          intervalIntegral.integral_add (continuous_id.intervalIntegrable _ _)
            ((continuous_pow 2).intervalIntegrable _ _)
      _ = |t| ^ 2 / 2 + |t| ^ 3 / 3 := by
          rw [integral_id, integral_pow]
          ring
  have hcrit : (3 : ℝ) < fracSobolevConjugateExp 3 (3 / 4) 2 := by
    norm_num [fracSobolevConjugateExp_def]
  have h14 : AssumesG14 3 (3 / 4) Set.univ a 2 3 := {
    hd2 := by norm_num
    hs0 := by norm_num
    hs1 := by norm_num
    hg_lo := by norm_num
    hg_le := by norm_num
    hs_lo := by norm_num
    hg_crit := hcrit
    ha_meas := fun _ _ ↦ measurable_const
    ha_on := fun x _ y _ ↦ by
      refine ⟨isNFunctionDensity_iff.2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
        hasSimonenkoBounds_iff.2 fun t ht ↦ ?_⟩
      · exact (continuous_const.add continuous_id).continuousOn.congr fun t ht ↦ ha_pos x y ht
      · intro t ht
        rw [ha_pos x y ht]
        linarith
      · intro s hs t ht hst
        dsimp only
        rw [ha_pos x y hs, ha_pos x y ht]
        nlinarith [hs.out, ht.out]
      · have hlim0 : Tendsto (fun t : ℝ ↦ t + t ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous fun t : ℝ ↦ t + t ^ 2 := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        refine hlim0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [ha_pos x y ht]
        ring
      · have hid : Tendsto (fun t : ℝ ↦ t + t ^ 2) atTop atTop :=
          tendsto_atTop_mono (fun t ↦ by dsimp; linarith [sq_nonneg t]) tendsto_id
        refine hid.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [ha_pos x y ht]
        ring
      · intro s hs t ht hst
        dsimp only
        rw [ha_pos x y hs, ha_pos x y ht]
        nlinarith [hs.out]
      · rw [ha_pos x y ht, hG_eq x y t, abs_of_nonneg ht.le]
        exact ⟨by nlinarith [pow_nonneg ht.le 3], by nlinarith [pow_nonneg ht.le 2]⟩ }
  have hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) (5 / 6) (5 / 6) := by
    refine assumesBf_iff.2 ⟨by norm_num, le_rfl, fun x _ y _ ↦ ?_⟩
    rw [hG_eq x y 1, abs_one]
    norm_num
  have ha1 : TwoPointA1 3 Set.univ (twoPointNFunctionOfDensity a) 1 := by
    have hfun : twoPointNFunctionOfDensity a = fun _ _ t ↦ |t| ^ 2 / 2 + |t| ^ 3 / 3 := by
      ext x y t
      exact hG_eq x y t
    rw [hfun]
    exact twoPointA1_const 3 Set.univ _
  have hg5 : AssumesG5 (3 / 4) Set.univ (diagTrace (twoPointNFunctionOfDensity a)) :=
    assumesG5_of_lt_dim isOpen_univ h14 (by norm_num)
  refine ⟨h14, hbf, ha1, by norm_num, hg5, fun x y s hs t ht hst ↦ ?_⟩
  rw [ha_pos x y hs, ha_pos x y ht]
  linarith

end
end
end Papers.arxiv_2302_09073
