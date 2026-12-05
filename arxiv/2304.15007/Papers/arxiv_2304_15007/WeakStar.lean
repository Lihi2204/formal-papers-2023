module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.WeightedSobolev

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Distribution.AELeOfIntegral

/-!
# Weak-$*$ Convergence in $L^\infty$ and $W^{2,\infty}((0, T))$ and Uniform Boundedness

This module defines the weak-$*$ convergence topologies used in Mainini and Percivale
(`arXiv:2304.15007`) without vacuity gaps:

* `TendstoWeakStarLInfIoi`, `TendstoWeakStarLInfOn`: weak-$*$ convergence in
  $L^\infty(\mathbb{R}^+; \mathbb{R}^N)$ and $L^\infty((0, T); \mathbb{R}^N)$.
* `w2InfFirstDerivOn`, `w2InfSecondDerivOn`, `w2InfRepOn`, `w2InfFirstDerivRepOn`: intrinsic
  weak derivatives and continuous representatives on $[0, T]$ for $W^{2,\infty}((0, T);
  \mathbb{R}^N)$,
  with compatibility lemmas against `w21Rep`, `w21FirstDerivRep`, and `w21SecondDeriv`.
* `TendstoWeakStarW2InfOn`: weak-$*$ convergence in $W^{2,\infty}((0, T); \mathbb{R}^N)$,
  with projections `.tendsto_w0_weakStar`, `.tendsto_w1_weakStar`, `.tendsto_w2_weakStar` and the
  step-function sharpness witness `not_tendstoWeakStarW2InfOn_step`.
* `exists_uniform_bound_of_tendstoWeakStarLInfIoi`: uniform $L^\infty(\mathbb{R}^+)$ bound via
  `banach_steinhaus`.

## Source correspondence

* `main.tex` (Section 2 and Section 3, lines 384–407, 675–700).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### Intrinsic `W^{2,∞}((0, T))` derivatives and continuous representatives -/

section BoundedW2Inf

/-- Canonical weak first derivative on `(0, T)` of `u ∈ W^{2,∞}((0, T); ℝ^N)`. -/
def w2InfFirstDerivOn (u : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin N) := by
  classical exact if h : IsW2InfOn u T then ((isW2InfOn_iff u T).mp h).choose else 0

/-- Canonical weak second derivative on `(0, T)` of `u ∈ W^{2,∞}((0, T); ℝ^N)`. -/
def w2InfSecondDerivOn (u : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin N) := by
  classical exact if h : IsW2InfOn u T then ((isW2InfOn_iff u T).mp h).choose_spec.choose else 0

/-- If `IsW2InfOn u T`, then `w2InfFirstDerivOn u T` and `w2InfSecondDerivOn u T` witness
`HasW2InfDerivOn u _ _ T`. -/
theorem hasW2InfDerivOn_of_isW2InfOn {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) :
    HasW2InfDerivOn u (w2InfFirstDerivOn u T) (w2InfSecondDerivOn u T) T := by
  classical
  rw [w2InfFirstDerivOn, w2InfSecondDerivOn]
  split_ifs
  exact ((isW2InfOn_iff u T).mp h).choose_spec.choose_spec

/-- Any candidate weak first derivative in `HasW2InfDerivOn u u' u'' T` agrees a.e. on
`(0, T)` with `w2InfFirstDerivOn u T`. -/
theorem w2InfFirstDerivOn_ae_eq {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : HasW2InfDerivOn u u' u'' T) :
    w2InfFirstDerivOn u T =ᵐ[volume.restrict (Ioo 0 T)] u' :=
  (hasW2InfDerivOn_of_isW2InfOn h.isW2InfOn).first_ae_eq h

/-- Any candidate weak second derivative in `HasW2InfDerivOn u u' u'' T` agrees a.e. on
`(0, T)` with `w2InfSecondDerivOn u T`. -/
theorem w2InfSecondDerivOn_ae_eq {u u' u'' : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : HasW2InfDerivOn u u' u'' T) :
    w2InfSecondDerivOn u T =ᵐ[volume.restrict (Ioo 0 T)] u'' :=
  (hasW2InfDerivOn_of_isW2InfOn h.isW2InfOn).second_ae_eq h

private lemma integrableOn_w2InfSecondDerivOn {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) : IntegrableOn (w2InfSecondDerivOn u T) (Ioo 0 T) volume := by
  have : Fact ((volume.restrict (Ioo (0 : ℝ) T)) univ < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  exact (hasW2InfDerivOn_of_isW2InfOn h).memLp_second.integrable le_top

/-- Canonical continuous representative on `[0, T]` of `u ∈ W^{2,∞}((0, T); ℝ^N)`. -/
def w2InfRepOn (u : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin N) := by
  classical exact if h : IsW2InfOn u T then
    ((hasW2InfDerivOn_of_isW2InfOn h).exists_continuousOn_ae_eq).choose
  else 0

private lemma w2InfRepOn_eq {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (h : IsW2InfOn u T) :
    w2InfRepOn u T = ((hasW2InfDerivOn_of_isW2InfOn h).exists_continuousOn_ae_eq).choose := by
  classical rw [w2InfRepOn]; split_ifs; rfl

/-- Continuity on `[0, T]` of `w2InfRepOn u T` when `IsW2InfOn u T`. -/
theorem continuousOn_w2InfRepOn {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) : ContinuousOn (w2InfRepOn u T) (Icc 0 T) := by
  rw [w2InfRepOn_eq h]
  exact ((hasW2InfDerivOn_of_isW2InfOn h).exists_continuousOn_ae_eq).choose_spec.1

/-- Almost everywhere agreement on `(0, T)` of `u` with `w2InfRepOn u T` when `IsW2InfOn u T`. -/
theorem ae_eq_w2InfRepOn {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) : u =ᵐ[volume.restrict (Ioo 0 T)] w2InfRepOn u T := by
  rw [w2InfRepOn_eq h]
  exact ((hasW2InfDerivOn_of_isW2InfOn h).exists_continuousOn_ae_eq).choose_spec.2

/-- Any continuous function `v` on `[0, T]` agreeing a.e. on `(0, T)` with `u ∈ W^{2,∞}((0, T))`
equals `w2InfRepOn u T` on `[0, T]`. -/
theorem eqOn_w2InfRepOn_of_continuousOn {u v : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) (hv : ContinuousOn v (Icc 0 T))
    (hae : u =ᵐ[volume.restrict (Ioo 0 T)] v) :
    EqOn v (w2InfRepOn u T) (Icc 0 T) := by
  have hae' : v =ᵐ[volume.restrict (Ioo 0 T)] w2InfRepOn u T := hae.symm.trans (ae_eq_w2InfRepOn h)
  rw [restrict_Ioo_eq_restrict_Icc] at hae'
  exact Measure.eqOn_Icc_of_ae_eq volume h.pos.ne hae' hv (continuousOn_w2InfRepOn h)

/-- Canonical continuous representative on `[0, T]` of the weak first derivative of
`u ∈ W^{2,∞}((0, T); ℝ^N)`. -/
def w2InfFirstDerivRepOn (u : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    ℝ → EuclideanSpace ℝ (Fin N) := by
  classical exact if h : IsW2InfOn u T then
    ((hasW2InfDerivOn_of_isW2InfOn h).second_weak.exists_continuousOn_ae_eq
      (integrableOn_w2InfSecondDerivOn h)).choose
  else 0

private lemma w2InfFirstDerivRepOn_eq {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) :
    w2InfFirstDerivRepOn u T =
      ((hasW2InfDerivOn_of_isW2InfOn h).second_weak.exists_continuousOn_ae_eq
        (integrableOn_w2InfSecondDerivOn h)).choose := by
  classical rw [w2InfFirstDerivRepOn]; split_ifs; rfl

/-- Continuity on `[0, T]` of `w2InfFirstDerivRepOn u T` when `IsW2InfOn u T`. -/
theorem continuousOn_w2InfFirstDerivRepOn {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) : ContinuousOn (w2InfFirstDerivRepOn u T) (Icc 0 T) := by
  rw [w2InfFirstDerivRepOn_eq h]
  exact ((hasW2InfDerivOn_of_isW2InfOn h).second_weak.exists_continuousOn_ae_eq
    (integrableOn_w2InfSecondDerivOn h)).choose_spec.1

/-- Almost everywhere agreement on `(0, T)` of `w2InfFirstDerivOn u T` with
`w2InfFirstDerivRepOn u T` when `IsW2InfOn u T`. -/
theorem w2InfFirstDerivOn_ae_eq_rep {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) :
    w2InfFirstDerivOn u T =ᵐ[volume.restrict (Ioo 0 T)] w2InfFirstDerivRepOn u T := by
  rw [w2InfFirstDerivRepOn_eq h]
  exact ((hasW2InfDerivOn_of_isW2InfOn h).second_weak.exists_continuousOn_ae_eq
    (integrableOn_w2InfSecondDerivOn h)).choose_spec.2

/-- Any continuous function `v'` on `[0, T]` agreeing a.e. on `(0, T)` with
`w2InfFirstDerivOn u T` equals `w2InfFirstDerivRepOn u T` on `[0, T]`. -/
theorem eqOn_w2InfFirstDerivRepOn_of_continuousOn {u v' : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (h : IsW2InfOn u T) (hv' : ContinuousOn v' (Icc 0 T))
    (hae : w2InfFirstDerivOn u T =ᵐ[volume.restrict (Ioo 0 T)] v') :
    EqOn v' (w2InfFirstDerivRepOn u T) (Icc 0 T) := by
  have hae' : v' =ᵐ[volume.restrict (Ioo 0 T)] w2InfFirstDerivRepOn u T :=
    hae.symm.trans (w2InfFirstDerivOn_ae_eq_rep h)
  rw [restrict_Ioo_eq_restrict_Icc] at hae'
  exact Measure.eqOn_Icc_of_ae_eq volume h.pos.ne hae' hv' (continuousOn_w2InfFirstDerivRepOn h)

/-- Compatibility on `(0, T)` between `w2InfFirstDerivOn u T` and `w21FirstDeriv u` when
`u ∈ W^{2,1}_{loc}((0, ∞)) ∩ W^{2,∞}((0, T))`. -/
theorem w2InfFirstDerivOn_ae_eq_w21FirstDeriv {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hu : IsW21Loc u) (h : IsW2InfOn u T) :
    w2InfFirstDerivOn u T =ᵐ[volume.restrict (Ioo 0 T)] w21FirstDeriv u :=
  (hasW2InfDerivOn_of_isW2InfOn h).first_weak.ae_eq
    (hu.hasW21LocDeriv.first_weak.mono Ioo_subset_Ioi_self)

/-- Compatibility on `(0, T)` between `w2InfSecondDerivOn u T` and `w21SecondDeriv u` when
`u ∈ W^{2,1}_{loc}((0, ∞)) ∩ W^{2,∞}((0, T))`. -/
theorem w2InfSecondDerivOn_ae_eq_w21SecondDeriv {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hu : IsW21Loc u) (h : IsW2InfOn u T) :
    w2InfSecondDerivOn u T =ᵐ[volume.restrict (Ioo 0 T)] w21SecondDeriv u :=
  ((hasW2InfDerivOn_of_isW2InfOn h).second_weak.congr_ae
    (w2InfFirstDerivOn_ae_eq_w21FirstDeriv hu h)).ae_eq
    (hu.hasW21LocDeriv.second_weak.mono Ioo_subset_Ioi_self)

/-- Compatibility on `[0, T]` between `w2InfRepOn u T` and `w21Rep u` when
`u ∈ W^{2,1}_{loc}((0, ∞)) ∩ W^{2,∞}((0, T))`. -/
theorem eqOn_w2InfRepOn_w21Rep {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hu : IsW21Loc u) (h : IsW2InfOn u T) :
    EqOn (w2InfRepOn u T) (w21Rep u) (Icc 0 T) :=
  (eqOn_w2InfRepOn_of_continuousOn h ((continuousOn_w21Rep hu).mono Icc_subset_Ici_self)
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (ae_eq_w21Rep hu))).symm

/-- Compatibility on `[0, T]` between `w2InfFirstDerivRepOn u T` and `w21FirstDerivRep u` when
`u ∈ W^{2,1}_{loc}((0, ∞)) ∩ W^{2,∞}((0, T))`. -/
theorem eqOn_w2InfFirstDerivRepOn_w21FirstDerivRep {u : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hu : IsW21Loc u) (h : IsW2InfOn u T) :
    EqOn (w2InfFirstDerivRepOn u T) (w21FirstDerivRep u) (Icc 0 T) := by
  have hae : w2InfFirstDerivOn u T =ᵐ[volume.restrict (Ioo 0 T)] w21FirstDerivRep u :=
    (w2InfFirstDerivOn_ae_eq_w21FirstDeriv hu h).trans
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self (w21FirstDeriv_ae_eq_rep hu))
  exact (eqOn_w2InfFirstDerivRepOn_of_continuousOn h
    ((continuousOn_w21FirstDerivRep hu).mono Icc_subset_Ici_self) hae).symm

end BoundedW2Inf

/-! ### Weak-$*$ convergence in $L^\infty$ and $W^{2,\infty}((0, T))$ -/

section WeakStarConvergence

/-- Weak-$*$ convergence `f_h ⇀ f` in `L^∞(ℝ⁺; ℝ^N)`:
`f_h, f ∈ L^∞(0, ∞)` and `∫₀^∞ ⟪g(t), f_h(t)⟫ dt → ∫₀^∞ ⟪g(t), f(t)⟫ dt` as `h → ∞`
for every `g ∈ L¹(0, ∞)`. -/
def TendstoWeakStarLInfIoi (f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N))
    (f : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ h : ℕ+, MemLp (f_h h) ∞ (volume.restrict (Ioi 0))) ∧
    MemLp f ∞ (volume.restrict (Ioi 0)) ∧
    ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioi 0)) →
      Tendsto (fun h : ℕ+ ↦ ∫ t in Ioi (0 : ℝ), ⟪g t, f_h h t⟫_ℝ) atTop
        (nhds (∫ t in Ioi (0 : ℝ), ⟪g t, f t⟫_ℝ))

/-- Definitional characterization of `TendstoWeakStarLInfIoi`. -/
theorem tendstoWeakStarLInfIoi_iff (f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N))
    (f : ℝ → EuclideanSpace ℝ (Fin N)) :
    TendstoWeakStarLInfIoi f_h f ↔
      (∀ h : ℕ+, MemLp (f_h h) ∞ (volume.restrict (Ioi 0))) ∧
        MemLp f ∞ (volume.restrict (Ioi 0)) ∧
        ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioi 0)) →
          Tendsto (fun h : ℕ+ ↦ ∫ t in Ioi (0 : ℝ), ⟪g t, f_h h t⟫_ℝ) atTop
            (nhds (∫ t in Ioi (0 : ℝ), ⟪g t, f t⟫_ℝ)) :=
  Iff.rfl

/-- Sequence regularity component of `TendstoWeakStarLInfIoi`. -/
theorem TendstoWeakStarLInfIoi.memLp_seq {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f) (h : ℕ+) :
    MemLp (f_h h) ∞ (volume.restrict (Ioi 0)) := hconv.1 h

/-- Limit regularity component of `TendstoWeakStarLInfIoi`. -/
theorem TendstoWeakStarLInfIoi.memLp_lim {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f) :
    MemLp f ∞ (volume.restrict (Ioi 0)) := hconv.2.1

/-- Weak-$*$ pairing convergence component of `TendstoWeakStarLInfIoi`. -/
theorem TendstoWeakStarLInfIoi.tendsto_integral {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} (hconv : TendstoWeakStarLInfIoi f_h f)
    {g : ℝ → EuclideanSpace ℝ (Fin N)} (hg : MemLp g 1 (volume.restrict (Ioi 0))) :
    Tendsto (fun h : ℕ+ ↦ ∫ t in Ioi (0 : ℝ), ⟪g t, f_h h t⟫_ℝ) atTop
      (nhds (∫ t in Ioi (0 : ℝ), ⟪g t, f t⟫_ℝ)) := hconv.2.2 g hg

/-- Weak-$*$ convergence `f_h ⇀ f` in `L^∞((0, T); ℝ^N)` for `T > 0`:
`f_h, f ∈ L^∞(0, T)` and `∫₀^T ⟪g(t), f_h(t)⟫ dt → ∫₀^T ⟪g(t), f(t)⟫ dt` as `h → ∞`
for every `g ∈ L¹(0, T)`. -/
def TendstoWeakStarLInfOn (f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N))
    (f : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) : Prop :=
  0 < T ∧
    (∀ h : ℕ+, MemLp (f_h h) ∞ (volume.restrict (Ioo 0 T))) ∧
    MemLp f ∞ (volume.restrict (Ioo 0 T)) ∧
    ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, f_h h t⟫_ℝ) atTop
        (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, f t⟫_ℝ))

/-- Definitional characterization of `TendstoWeakStarLInfOn`. -/
theorem tendstoWeakStarLInfOn_iff (f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N))
    (f : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    TendstoWeakStarLInfOn f_h f T ↔
      0 < T ∧
        (∀ h : ℕ+, MemLp (f_h h) ∞ (volume.restrict (Ioo 0 T))) ∧
        MemLp f ∞ (volume.restrict (Ioo 0 T)) ∧
        ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioo 0 T)) →
          Tendsto (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, f_h h t⟫_ℝ) atTop
            (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, f t⟫_ℝ)) :=
  Iff.rfl

/-- Positivity of `T` in `TendstoWeakStarLInfOn`. -/
theorem TendstoWeakStarLInfOn.pos {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarLInfOn f_h f T) :
    0 < T := hconv.1

/-- Sequence regularity component of `TendstoWeakStarLInfOn`. -/
theorem TendstoWeakStarLInfOn.memLp_seq {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarLInfOn f_h f T)
    (h : ℕ+) : MemLp (f_h h) ∞ (volume.restrict (Ioo 0 T)) := hconv.2.1 h

/-- Limit regularity component of `TendstoWeakStarLInfOn`. -/
theorem TendstoWeakStarLInfOn.memLp_lim {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarLInfOn f_h f T) :
    MemLp f ∞ (volume.restrict (Ioo 0 T)) := hconv.2.2.1

/-- Weak-$*$ pairing convergence component of `TendstoWeakStarLInfOn`. -/
theorem TendstoWeakStarLInfOn.tendsto_integral {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarLInfOn f_h f T)
    {g : ℝ → EuclideanSpace ℝ (Fin N)} (hg : MemLp g 1 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, f_h h t⟫_ℝ) atTop
      (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, f t⟫_ℝ)) := hconv.2.2.2 g hg

/-- Weak-$*$ convergence `y_h ⇀ y` in `W^{2,∞}((0, T); ℝ^N)`:
`T > 0`, `y_h, y ∈ W^{2,∞}((0, T); ℝ^N)`, uniform convergence on `[0, T]` of the continuous
representatives `w2InfRepOn (y_h h) T → w2InfRepOn y T` and
`w2InfFirstDerivRepOn (y_h h) T → w2InfFirstDerivRepOn y T`, and weak-$*$ convergence
`w2InfSecondDerivOn (y_h h) T ⇀ w2InfSecondDerivOn y T` in `L^∞((0, T); ℝ^N)`. -/
def TendstoWeakStarW2InfOn (y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N))
    (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) : Prop :=
  0 < T ∧
    (∀ h : ℕ+, IsW2InfOn (y_h h) T) ∧
    IsW2InfOn y T ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, ‖w2InfRepOn (y_h h) T t - w2InfRepOn y T t‖ < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖w2InfFirstDerivRepOn (y_h h) T t - w2InfFirstDerivRepOn y T t‖ < ε) ∧
    ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn (y_h h) T t⟫_ℝ) atTop
        (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn y T t⟫_ℝ))

/-- Definitional characterization of `TendstoWeakStarW2InfOn`. -/
theorem tendstoWeakStarW2InfOn_iff (y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N))
    (y : ℝ → EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    TendstoWeakStarW2InfOn y_h y T ↔
      0 < T ∧
        (∀ h : ℕ+, IsW2InfOn (y_h h) T) ∧
        IsW2InfOn y T ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
          ∀ t ∈ Icc (0 : ℝ) T, ‖w2InfRepOn (y_h h) T t - w2InfRepOn y T t‖ < ε) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
          ∀ t ∈ Icc (0 : ℝ) T,
            ‖w2InfFirstDerivRepOn (y_h h) T t - w2InfFirstDerivRepOn y T t‖ < ε) ∧
        ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioo 0 T)) →
          Tendsto
            (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn (y_h h) T t⟫_ℝ)
            atTop (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn y T t⟫_ℝ)) :=
  Iff.rfl

/-- Constructor for `TendstoWeakStarW2InfOn` from `W^{2,∞}((0, T))` membership, uniform
convergence of the continuous order-0 and order-1 representatives on `[0, T]`, and weak-$*$
convergence of the weak second derivatives in `L^∞((0, T))`. -/
theorem tendstoWeakStarW2InfOn_of_uniform {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hy_inf : ∀ h : ℕ+, IsW2InfOn (y_h h) T) (ylim_inf : IsW2InfOn y T)
    (h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, ‖w2InfRepOn (y_h h) T t - w2InfRepOn y T t‖ < ε)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖w2InfFirstDerivRepOn (y_h h) T t - w2InfFirstDerivRepOn y T t‖ < ε)
    (h2 : ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn (y_h h) T t⟫_ℝ) atTop
        (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn y T t⟫_ℝ))) :
    TendstoWeakStarW2InfOn y_h y T :=
  ⟨ylim_inf.pos, hy_inf, ylim_inf, h0, h1, h2⟩

/-- Constructor for `TendstoWeakStarW2InfOn` for sequences and limits in
`W^{2,1}_{loc}((0, ∞)) ∩ W^{2,∞}((0, T))` using the half-line representatives `w21Rep`,
`w21FirstDerivRep`, and `w21SecondDeriv`. -/
theorem tendstoWeakStarW2InfOn_of_isW21Loc_uniform {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hT : 0 < T)
    (hy_w21 : ∀ h : ℕ+, IsW21Loc (y_h h)) (ylim_w21 : IsW21Loc y)
    (hy_inf : ∀ h : ℕ+, IsW2InfOn (y_h h) T) (ylim_inf : IsW2InfOn y T)
    (h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, ‖w21Rep (y_h h) t - w21Rep y t‖ < ε)
    (h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, ‖w21FirstDerivRep (y_h h) t - w21FirstDerivRep y t‖ < ε)
    (h2 : ∀ g : ℝ → EuclideanSpace ℝ (Fin N), MemLp g 1 (volume.restrict (Ioo 0 T)) →
      Tendsto (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv (y_h h) t⟫_ℝ) atTop
        (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y t⟫_ℝ))) :
    TendstoWeakStarW2InfOn y_h y T := by
  refine ⟨hT, hy_inf, ylim_inf, ?_, ?_, ?_⟩
  · intro ε hε
    filter_upwards [h0 ε hε] with h hh t ht
    rw [eqOn_w2InfRepOn_w21Rep (hy_w21 h) (hy_inf h) ht,
      eqOn_w2InfRepOn_w21Rep ylim_w21 ylim_inf ht]
    exact hh t ht
  · intro ε hε
    filter_upwards [h1 ε hε] with h hh t ht
    rw [eqOn_w2InfFirstDerivRepOn_w21FirstDerivRep (hy_w21 h) (hy_inf h) ht,
      eqOn_w2InfFirstDerivRepOn_w21FirstDerivRep ylim_w21 ylim_inf ht]
    exact hh t ht
  · intro g hg
    have heq_h : ∀ h : ℕ+,
        ∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn (y_h h) T t⟫_ℝ =
          ∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv (y_h h) t⟫_ℝ := fun h ↦ by
      refine integral_congr_ae ?_
      filter_upwards [w2InfSecondDerivOn_ae_eq_w21SecondDeriv (hy_w21 h) (hy_inf h)] with t ht
      rw [ht]
    have heq_lim :
        ∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn y T t⟫_ℝ =
          ∫ t in Ioo (0 : ℝ) T, ⟪g t, w21SecondDeriv y t⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [w2InfSecondDerivOn_ae_eq_w21SecondDeriv ylim_w21 ylim_inf] with t ht
      rw [ht]
    simpa only [heq_h, heq_lim] using h2 g hg

/-- Positivity of `T` in `TendstoWeakStarW2InfOn`. -/
theorem TendstoWeakStarW2InfOn.pos {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarW2InfOn y_h y T) :
    0 < T := hconv.1

/-- `W^{2,∞}((0, T))` membership of each sequence term in `TendstoWeakStarW2InfOn`. -/
theorem TendstoWeakStarW2InfOn.isW2InfOn_seq {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarW2InfOn y_h y T)
    (h : ℕ+) : IsW2InfOn (y_h h) T := hconv.2.1 h

/-- `W^{2,∞}((0, T))` membership of the limit in `TendstoWeakStarW2InfOn`. -/
theorem TendstoWeakStarW2InfOn.isW2InfOn_lim {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarW2InfOn y_h y T) :
    IsW2InfOn y T := hconv.2.2.1

/-- Uniform convergence on `[0, T]` of the continuous representatives `w2InfRepOn` in
`TendstoWeakStarW2InfOn`. -/
theorem TendstoWeakStarW2InfOn.tendsto_w2InfRepOn {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hconv : TendstoWeakStarW2InfOn y_h y T) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, ‖w2InfRepOn (y_h h) T t - w2InfRepOn y T t‖ < ε :=
  hconv.2.2.2.1

/-- Uniform convergence on `[0, T]` of the continuous first-derivative representatives
`w2InfFirstDerivRepOn` in `TendstoWeakStarW2InfOn`. -/
theorem TendstoWeakStarW2InfOn.tendsto_w2InfFirstDerivRepOn
    {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hconv : TendstoWeakStarW2InfOn y_h y T) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T,
        ‖w2InfFirstDerivRepOn (y_h h) T t - w2InfFirstDerivRepOn y T t‖ < ε :=
  hconv.2.2.2.2.1

/-- Weak-$*$ convergence in `L^∞((0, T))` of the second weak derivatives `w2InfSecondDerivOn` in
`TendstoWeakStarW2InfOn`. -/
theorem TendstoWeakStarW2InfOn.tendsto_w2InfSecondDerivOn
    {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hconv : TendstoWeakStarW2InfOn y_h y T) {g : ℝ → EuclideanSpace ℝ (Fin N)}
    (hg : MemLp g 1 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun h : ℕ+ ↦ ∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn (y_h h) T t⟫_ℝ) atTop
      (nhds (∫ t in Ioo (0 : ℝ) T, ⟪g t, w2InfSecondDerivOn y T t⟫_ℝ)) :=
  hconv.2.2.2.2.2 g hg

private lemma integrable_inner_L1_LInf {μ : Measure ℝ}
    {g f : ℝ → EuclideanSpace ℝ (Fin N)} (hg : MemLp g 1 μ) (hf : MemLp f ∞ μ) :
    Integrable (fun t ↦ ⟪g t, f t⟫_ℝ) μ := by
  have hm : AEStronglyMeasurable (fun t ↦ ⟪g t, f t⟫_ℝ) μ :=
    continuous_inner.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  obtain ⟨M, hM_eq⟩ : ∃ M, M = (eLpNorm f ∞ μ).toReal := ⟨_, rfl⟩
  have hae : ∀ᵐ t ∂μ, ‖f t‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := f) (μ := μ)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
    filter_upwards [h1] with t ht
    exact hM_eq ▸ ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ht
  refine ((memLp_one_iff_integrable.mp hg).norm.const_mul M).mono' hm ?_
  filter_upwards [hae] with t ht
  rw [mul_comm]
  exact (abs_real_inner_le_norm (g t) (f t)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))

private lemma tendstoWeakStarLInfOn_of_uniform_on_Icc {T : ℝ} (hT : 0 < T)
    {u_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    {v_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {v : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu_mem : ∀ h : ℕ+, MemLp (u_h h) ∞ (volume.restrict (Ioo 0 T)))
    (hu_lim : MemLp u ∞ (volume.restrict (Ioo 0 T)))
    (hae_h : ∀ h : ℕ+, u_h h =ᵐ[volume.restrict (Ioo 0 T)] v_h h)
    (hae_lim : u =ᵐ[volume.restrict (Ioo 0 T)] v)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ+ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, ‖v_h h t - v t‖ < ε) :
    TendstoWeakStarLInfOn u_h u T := by
  refine ⟨hT, hu_mem, hu_lim, fun g hg ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hint_h : ∀ h : ℕ+, Integrable (fun t ↦ ⟪g t, v_h h t⟫_ℝ) μ :=
    fun h ↦ integrable_inner_L1_LInf hg ((hu_mem h).ae_eq (hae_h h))
  have hint_lim : Integrable (fun t ↦ ⟪g t, v t⟫_ℝ) μ :=
    integrable_inner_L1_LInf hg (hu_lim.ae_eq hae_lim)
  have heq_h : ∀ h : ℕ+, ∫ t, ⟪g t, u_h h t⟫_ℝ ∂μ = ∫ t, ⟪g t, v_h h t⟫_ℝ ∂μ := fun h ↦ by
    refine integral_congr_ae ?_
    filter_upwards [hae_h h] with t ht
    rw [ht]
  have heq_lim : ∫ t, ⟪g t, u t⟫_ℝ ∂μ = ∫ t, ⟪g t, v t⟫_ℝ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_lim] with t ht
    rw [ht]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set I : ℝ := ∫ t, ‖g t‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  set δ : ℝ := ε / (I + 1)
  have hδ : 0 < δ := by positivity
  filter_upwards [hunif δ hδ] with h hh
  change dist (∫ t, ⟪g t, u_h h t⟫_ℝ ∂μ) (∫ t, ⟪g t, u t⟫_ℝ ∂μ) < ε
  rw [Real.dist_eq, ← Real.norm_eq_abs, heq_h h, heq_lim, ← integral_sub (hint_h h) hint_lim]
  have hsub_eq :
      (fun t ↦ ⟪g t, v_h h t⟫_ℝ - ⟪g t, v t⟫_ℝ) = fun t ↦ ⟪g t, v_h h t - v t⟫_ℝ :=
    funext fun t ↦ (inner_sub_right _ _ _).symm
  have hint_sub : Integrable (fun t ↦ ⟪g t, v_h h t - v t⟫_ℝ) μ :=
    hsub_eq ▸ (hint_h h).sub hint_lim
  rw [hsub_eq]
  have hbound : ‖∫ t, ⟪g t, v_h h t - v t⟫_ℝ ∂μ‖ ≤ δ * I := by
    calc ‖∫ t, ⟪g t, v_h h t - v t⟫_ℝ ∂μ‖
        ≤ ∫ t, ‖⟪g t, v_h h t - v t⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, δ * ‖g t‖ ∂μ := by
          refine integral_mono_ae hint_sub.norm
            ((memLp_one_iff_integrable.mp hg).norm.const_mul δ) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [mul_comm]
          exact (abs_real_inner_le_norm (g t) (v_h h t - v t)).trans
            (mul_le_mul_of_nonneg_left (hh t (Ioo_subset_Icc_self ht)).le (norm_nonneg _))
      _ = δ * I := integral_const_mul _ _
  have hdiv : I / (I + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  calc ‖∫ t, ⟪g t, v_h h t - v t⟫_ℝ ∂μ‖ ≤ δ * I := hbound
    _ = ε * (I / (I + 1)) := by dsimp [δ]; ring
    _ < ε * 1 := mul_lt_mul_of_pos_left hdiv hε
    _ = ε := mul_one _

/-- Weak-$*$ convergence in `L^∞((0, T); ℝ^N)` of `y_h` to `y` implied by
`TendstoWeakStarW2InfOn y_h y T`. -/
theorem TendstoWeakStarW2InfOn.tendsto_w0_weakStar
    {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hconv : TendstoWeakStarW2InfOn y_h y T) : TendstoWeakStarLInfOn y_h y T :=
  tendstoWeakStarLInfOn_of_uniform_on_Icc hconv.pos
    (fun h ↦ (hasW2InfDerivOn_of_isW2InfOn (hconv.isW2InfOn_seq h)).memLp_val)
    (hasW2InfDerivOn_of_isW2InfOn hconv.isW2InfOn_lim).memLp_val
    (fun h ↦ ae_eq_w2InfRepOn (hconv.isW2InfOn_seq h))
    (ae_eq_w2InfRepOn hconv.isW2InfOn_lim)
    hconv.tendsto_w2InfRepOn

/-- Weak-$*$ convergence in `L^∞((0, T); ℝ^N)` of `w2InfFirstDerivOn (y_h h) T` to
`w2InfFirstDerivOn y T` implied by `TendstoWeakStarW2InfOn y_h y T`. -/
theorem TendstoWeakStarW2InfOn.tendsto_w1_weakStar
    {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hconv : TendstoWeakStarW2InfOn y_h y T) :
    TendstoWeakStarLInfOn (fun h ↦ w2InfFirstDerivOn (y_h h) T) (w2InfFirstDerivOn y T) T :=
  tendstoWeakStarLInfOn_of_uniform_on_Icc hconv.pos
    (fun h ↦ (hasW2InfDerivOn_of_isW2InfOn (hconv.isW2InfOn_seq h)).memLp_first)
    (hasW2InfDerivOn_of_isW2InfOn hconv.isW2InfOn_lim).memLp_first
    (fun h ↦ w2InfFirstDerivOn_ae_eq_rep (hconv.isW2InfOn_seq h))
    (w2InfFirstDerivOn_ae_eq_rep hconv.isW2InfOn_lim)
    hconv.tendsto_w2InfFirstDerivRepOn

/-- Weak-$*$ convergence in `L^∞((0, T); ℝ^N)` of `w2InfSecondDerivOn (y_h h) T` to
`w2InfSecondDerivOn y T` implied by `TendstoWeakStarW2InfOn y_h y T`. -/
theorem TendstoWeakStarW2InfOn.tendsto_w2_weakStar
    {y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {y : ℝ → EuclideanSpace ℝ (Fin N)} {T : ℝ}
    (hconv : TendstoWeakStarW2InfOn y_h y T) :
    TendstoWeakStarLInfOn (fun h ↦ w2InfSecondDerivOn (y_h h) T) (w2InfSecondDerivOn y T) T :=
  ⟨hconv.pos,
    fun h ↦ (hasW2InfDerivOn_of_isW2InfOn (hconv.isW2InfOn_seq h)).memLp_second,
    (hasW2InfDerivOn_of_isW2InfOn hconv.isW2InfOn_lim).memLp_second,
    fun _ hg ↦ hconv.tendsto_w2InfSecondDerivOn hg⟩

/-- Sharpness witness: a jump step function `1_{(1, ∞)} v` (`v ≠ 0`) cannot be a
`w*-W^{2,∞}((0, 2); ℝ^N)` limit. -/
theorem not_tendstoWeakStarW2InfOn_step {v : EuclideanSpace ℝ (Fin N)} (hv : v ≠ 0)
    (y_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)) :
    ¬ TendstoWeakStarW2InfOn y_h (Set.indicator (Ioi 1) (fun _ ↦ v)) 2 :=
  fun hconv ↦ not_isW2InfOn_step hv hconv.isW2InfOn_lim

private lemma memLp_top_integrableOn_Ioo {f : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf : MemLp f ∞ (volume.restrict (Ioi 0))) (T : ℝ) :
    IntegrableOn f (Ioo 0 T) volume := by
  have hfin : Fact ((volume.restrict (Ioo (0 : ℝ) T)) univ < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  exact (hf.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).integrable le_top

private lemma norm_toLp_one_eq_integral_norm {μ : Measure ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin N)} (hg : MemLp g 1 μ) :
    ‖hg.toLp g‖ = ∫ t, ‖g t‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  simp only [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp hg).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

private lemma norm_integral_inner_L1_LInf_le {μ : Measure ℝ}
    {g f : ℝ → EuclideanSpace ℝ (Fin N)} (hg : MemLp g 1 μ) (hf : MemLp f ∞ μ) :
    ‖∫ t, ⟪g t, f t⟫_ℝ ∂μ‖ ≤ (eLpNorm f ∞ μ).toReal * ‖hg.toLp g‖ := by
  obtain ⟨M, hM_eq⟩ : ∃ M, M = (eLpNorm f ∞ μ).toReal := ⟨_, rfl⟩
  rw [← hM_eq, norm_toLp_one_eq_integral_norm hg]
  have hae : ∀ᵐ t ∂μ, ‖f t‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := f) (μ := μ)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at h1
    filter_upwards [h1] with t ht
    exact hM_eq ▸ ENNReal.toReal_mono hf.eLpNorm_lt_top.ne ht
  calc ‖∫ t, ⟪g t, f t⟫_ℝ ∂μ‖
      ≤ ∫ t, ‖⟪g t, f t⟫_ℝ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, M * ‖g t‖ ∂μ := by
        refine integral_mono_ae (integrable_inner_L1_LInf hg hf).norm
          ((memLp_one_iff_integrable.mp hg).norm.const_mul M) ?_
        filter_upwards [hae] with t ht
        rw [mul_comm]
        exact (abs_real_inner_le_norm (g t) (f t)).trans
          (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    _ = M * ∫ t, ‖g t‖ ∂μ := integral_const_mul _ _

/-- **Uniform $L^\infty$ bound from $w^*$-$L^\infty$ convergence (`Banach–Steinhaus`).**
If `f_h ⇀ f` in `w*-L^∞(ℝ⁺; ℝ^N)`, then there exists `M ≥ 0` such that
`‖f_h‖_{L^∞(0, ∞)} ≤ M` for all `h : ℕ+`. -/
theorem exists_uniform_bound_of_tendstoWeakStarLInfIoi
    {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)} {f : ℝ → EuclideanSpace ℝ (Fin N)}
    (hconv : TendstoWeakStarLInfIoi f_h f) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ h : ℕ+, eLpNorm (f_h h) ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal M := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let L1 := Lp (EuclideanSpace ℝ (Fin N)) 1 μ₀
  let T_op : ℕ+ → L1 →L[ℝ] ℝ := fun h ↦
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ t, ⟪g t, f_h h t⟫_ℝ ∂μ₀
        map_add' := fun g₁ g₂ ↦ by
          rw [← integral_add (integrable_inner_L1_LInf (Lp.memLp g₁) (hconv.1 h))
            (integrable_inner_L1_LInf (Lp.memLp g₂) (hconv.1 h))]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add g₁ g₂] with t ht
          rw [ht, Pi.add_apply, inner_add_left]
        map_smul' := fun c g ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c g] with t ht
          rw [ht, Pi.smul_apply, real_inner_smul_left] }
      (eLpNorm (f_h h) ∞ μ₀).toReal
      fun g ↦ by
        have h1 := norm_integral_inner_L1_LInf_le (Lp.memLp g) (hconv.1 h)
        rwa [Lp.toLp_coeFn] at h1
  have hpt : ∀ g : L1, ∃ C : ℝ, ∀ h : ℕ+, ‖T_op h g‖ ≤ C := by
    intro g
    have htend : Tendsto (fun h : ℕ+ ↦ T_op h g) atTop
        (nhds (∫ t in Ioi (0 : ℝ), ⟪g t, f t⟫_ℝ)) := hconv.2.2 g (Lp.memLp g)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (htend.norm.eventually
      (Iio_mem_nhds (lt_add_one ‖∫ t in Ioi (0 : ℝ), ⟪g t, f t⟫_ℝ‖)))
    let S : Finset ℕ := Finset.Iic (N₀ : ℕ)
    refine ⟨max (‖∫ t in Ioi (0 : ℝ), ⟪g t, f t⟫_ℝ‖ + 1)
      (S.sup' ⟨1, Finset.mem_Iic.2 N₀.pos⟩ fun n ↦
        if hn : 0 < n then ‖T_op ⟨n, hn⟩ g‖ else 0), fun h ↦ ?_⟩
    by_cases hh : N₀ ≤ h
    · exact le_max_of_le_left (hN₀ h hh).le
    · push Not at hh
      have hmem : (h : ℕ) ∈ S := Finset.mem_Iic.2 hh.le
      have hsup := Finset.le_sup' (fun n ↦ if hn : 0 < n then ‖T_op ⟨n, hn⟩ g‖ else 0) hmem
      simp only [h.pos, ↓reduceDIte] at hsup
      exact le_max_of_le_right hsup
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  set M : ℝ := max C' 0
  have hM : 0 ≤ M := le_max_right C' 0
  refine ⟨M, hM, fun h ↦ ?_⟩
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let ρ : Measure Ω := Measure.comap Subtype.val volume
  have hloc : LocallyIntegrable (fun x : Ω ↦ f_h h x.1) ρ := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall (0 : ℝ)
    set T : ℝ := max R 0 + 1
    have hT : 0 < T := by positivity
    have hsub : Subtype.val '' K ⊆ Ioo 0 T := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_le : x.1 ≤ R := by
        have hd : dist x.1 0 ≤ R := hR ⟨x, hx, rfl⟩
        rw [Real.dist_eq, sub_zero] at hd
        exact (le_abs_self _).trans hd
      exact ⟨x.2, lt_of_le_of_lt (hx_le.trans (le_max_left R 0)) (lt_add_one _)⟩
    have hint_comap := (integrableOn_iff_comap_subtypeVal (measurableSet_Ioi (a := (0 : ℝ)))).1
      ((integrableOn_indicator_iff
        (hK.image continuous_subtype_val).measurableSet.nullMeasurableSet).2
        ((memLp_top_integrableOn_Ioo (hconv.1 h) T).mono_set (inter_subset_left.trans hsub)))
    rw [← inter_univ K]
    refine (integrableOn_indicator_iff hK.measurableSet.nullMeasurableSet).1
      (integrableOn_univ.2 (hint_comap.congr (Eventually.of_forall fun x ↦ ?_)))
    by_cases hx : x ∈ K
    · simp [hx]
    · have hnot : x.1 ∉ Subtype.val '' K := fun ⟨y, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy)
      simp [hx, hnot]
  have hae_Ω : ∀ᵐ x : Ω ∂ρ, ‖f_h h x.1‖ₑ ≤ ENNReal.ofReal M := by
    refine TauCeti.ae_enorm_le_of_forall_enorm_integral_inner_le hloc measurable_const
      (fun K hK ↦ ?_) fun U hU φ hφU hφ1 ↦ ?_
    · rw [setLIntegral_const]
      have hK_fin : ρ K < ∞ := by
        change (Measure.comap Subtype.val volume) K < ∞
        rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
        exact (hK.image continuous_subtype_val).measure_lt_top
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK_fin.ne
    have hint_eq : ∫ x : Ω, ⟪φ x, f_h h x.1⟫_ℝ ∂ρ =
        ∫ t in Ioi (0 : ℝ), ⟪(φ : ℝ → EuclideanSpace ℝ (Fin N)) t, f_h h t⟫_ℝ :=
      integral_subtype_comap measurableSet_Ioi
        (fun t ↦ ⟪(φ : ℝ → EuclideanSpace ℝ (Fin N)) t, f_h h t⟫_ℝ)
    rw [hint_eq]
    have hφ_mem1 : MemLp (φ : ℝ → EuclideanSpace ℝ (Fin N)) 1 μ₀ :=
      memLp_one_iff_integrable.2
        (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
    have hop : ‖∫ t in Ioi (0 : ℝ), ⟪(φ : ℝ → EuclideanSpace ℝ (Fin N)) t, f_h h t⟫_ℝ‖ ≤
        M * ∫ t in Ioi (0 : ℝ), ‖(φ : ℝ → EuclideanSpace ℝ (Fin N)) t‖ := by
      have h1 : ∫ t in Ioi (0 : ℝ), ⟪(φ : ℝ → EuclideanSpace ℝ (Fin N)) t, f_h h t⟫_ℝ =
          T_op h (hφ_mem1.toLp _) := by
        dsimp only [T_op, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        refine integral_congr_ae ?_
        filter_upwards [hφ_mem1.coeFn_toLp] with t ht
        rw [ht]
      rw [h1, ← norm_toLp_one_eq_integral_norm hφ_mem1]
      exact (T_op h).le_of_opNorm_le ((hC' h).trans (le_max_left C' 0)) _
    have hsupp : ∫⁻ t in Ioi (0 : ℝ), ‖(φ : ℝ → EuclideanSpace ℝ (Fin N)) t‖ₑ ≤
        ρ (Subtype.val ⁻¹' (U : Set ℝ)) := by
      have h1 : ∫⁻ t in Ioi (0 : ℝ), ‖(φ : ℝ → EuclideanSpace ℝ (Fin N)) t‖ₑ ≤
          ∫⁻ t in (U : Set ℝ), (1 : ℝ≥0∞) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator U.isOpen.measurableSet]
        refine lintegral_mono fun t ↦ ?_
        by_cases htU : t ∈ (U : Set ℝ)
        · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from hU htU),
            Set.indicator_of_mem htU, ← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr (hφ1 t)
        · simp [Set.indicator_of_notMem htU,
            image_eq_zero_of_notMem_tsupport fun hmem ↦ htU (hφU hmem)]
      refine h1.trans_eq ?_
      rw [setLIntegral_const, one_mul]
      change volume (U : Set ℝ) = (Measure.comap Subtype.val volume) (Subtype.val ⁻¹' (U : Set ℝ))
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
      congr 1
      ext x
      exact ⟨fun hx ↦ ⟨⟨x, hU hx⟩, hx, rfl⟩, fun ⟨y, hyU, hyx⟩ ↦ hyx ▸ hyU⟩
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hop).trans ?_
    rw [ENNReal.ofReal_mul hM,
      ofReal_integral_eq_lintegral_ofReal (memLp_one_iff_integrable.mp hφ_mem1).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _),
      setLIntegral_const]
    simp only [ofReal_norm]
    exact mul_le_mul_of_nonneg_left hsupp (by positivity)
  have hae_Ioi : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖f_h h t‖ₑ ≤ ENNReal.ofReal M := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    rw [ae_iff] at hae_Ω
    change (Measure.comap Subtype.val volume)
      {x : Ω | ¬ ‖f_h h x.1‖ₑ ≤ ENNReal.ofReal M} = 0 at hae_Ω
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply] at hae_Ω
    have hpre : Subtype.val '' {x : Ω | ¬ ‖f_h h x.1‖ₑ ≤ ENNReal.ofReal M} =
        {t | t ∈ Ioi (0 : ℝ) ∧ ¬ ‖f_h h t‖ₑ ≤ ENNReal.ofReal M} := by
      ext t
      exact ⟨fun ⟨x, hnot, hxt⟩ ↦ ⟨hxt ▸ x.2, hxt ▸ hnot⟩,
        fun ⟨ht, hnot⟩ ↦ ⟨⟨t, ht⟩, hnot, rfl⟩⟩
    simp only [not_imp]
    rwa [← hpre]
  rw [eLpNorm_exponent_top (hconv.1 h).aestronglyMeasurable]
  exact essSup_le_of_ae_le _ hae_Ioi

end WeakStarConvergence

end Papers.arxiv_2304_15007
