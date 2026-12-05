module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Justin Eilertsen, Santiago Schnell, and Sebastian Walcher, "Rigorous estimates for the quasi-steady
state approximation of the Michaelis--Menten reaction mechanism at low enzyme concentrations",
arXiv:2305.12602 (staged 2023-05-21), https://arxiv.org/abs/2305.12602. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_12602.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.Order.IntermediateValue

/-!
# Michaelis--Menten Phase-Plane Geometry, Crossing Time, and Isocline Trapping

Formalization of Section 2.2 of Eilertsen, Schnell, and Walcher (2023):
1. Strict monotonicity of substrate `s`, unique crossing time `t_cross > 0` across the QSS
   manifold `c = g(s)`, and unimodality of the complex `c` (**Lemma `schahelem`**).
2. Positive invariance of the isocline sector `{(s, c) ∈ [0, s₀] × [0, e₀] | g₀(s) ≤ c ≤ g_δ(s)}`
   for `δ^* ≤ δ ≤ 1` (**Lemma `nowaestlem`**), and its specialization along the trajectory from
   `(s₀, 0)` for `t ≥ t_cross`.
3. Explicit Reich--Selkov bound `δ^* ≤ (10/9) e₀ / (K_M + e₀) ≤ (10/9) ε_{RS}` whenever
   `ε_{RS} ≤ 0.1` (**Remark `\eqref{deltastarest}`**).

## Main declarations

- `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.c_lt_isocline_one`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.mmDriftS_neg`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.strictAntiOn_s`.
- `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.existsUnique_crossingTime`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.tCross`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.sCross`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.cCross`.
- `Papers.arxiv_2305_12602.Kinetics.inIsoclineRegion`,
  `Papers.arxiv_2305_12602.Kinetics.nowaestlem_invariance`,
  `Papers.arxiv_2305_12602.Kinetics.IsMMSolution.c_le_isocline_of_tCross_le`.
- `Papers.arxiv_2305_12602.Kinetics.deltaStar_le_ten_ninths_epsRS`.

## Source correspondence

- `sm_6_-_preprint.tex` (staged `2023-05-21`):
  - §2.2: `Lemma~\ref{schahelem}` (`existsUnique_crossingTime`, `tCross_*`, `sCross_*`,
    `cCross_*`), `Lemma~\ref{nowaestlem}` (`nowaestlem_invariance`, `c_le_isocline_of_tCross_le`),
    Remark `\eqref{deltastarest}` (`deltaStar_le_ten_ninths_epsRS`).

## Formalization Notes

None for the results in this module. (The intermediate prose step `\sqrt{1-x} - 1 \le -0.9 x` in
the Remark preceding `\eqref{deltastarest}` has a reversed sign, whereas `\eqref{deltastarest}`
itself holds and is proved here directly.)
-/

@[expose] public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2305_12602

namespace Kinetics

section PhasePlane

/-! ### 1. Isocline Derivatives and Strict Substrate Decrease -/

theorem hasDerivAt_isocline (p : Kinetics) {delta s : ℝ} (hdelta : delta ≤ 1) (hs : 0 ≤ s) :
    HasDerivAt (p.isocline delta)
      (p.k1 * p.e0 * ((1 - delta) * p.k2 + p.km1) /
        ((1 - delta) * p.k2 + p.km1 + p.k1 * s) ^ 2) s := by
  have hden : (1 - delta) * p.k2 + p.km1 + p.k1 * s ≠ 0 :=
    (p.isocline_denom_pos hdelta hs).ne'
  have h1 : HasDerivAt (fun x ↦ p.k1 * p.e0 * x) (p.k1 * p.e0) s :=
    ((hasDerivAt_id' s).const_mul (p.k1 * p.e0)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun x ↦ (1 - delta) * p.k2 + p.km1 + p.k1 * x) p.k1 s := by
    have ha := ((hasDerivAt_id' s).const_mul p.k1).const_add ((1 - delta) * p.k2 + p.km1)
    exact ha.congr_deriv (mul_one _)
  refine (h1.div h2 hden).congr_deriv ?_
  ring

theorem qssManifold_lt_isocline_one {p : Kinetics} {s : ℝ} (hs : 0 < s) :
    p.qssManifold s < p.isocline 1 s := by
  rw [p.qssManifold_def, p.isocline_one]
  exact div_lt_div_of_pos_left (mul_pos p.he0 hs) (add_pos p.ks_pos hs)
    (by linarith [p.ks_lt_km])

theorem qssManifold_le_isocline_one {p : Kinetics} {s : ℝ} (hs : 0 ≤ s) :
    p.qssManifold s ≤ p.isocline 1 s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp
  · exact (qssManifold_lt_isocline_one hpos).le

private lemma exists_pos_of_hasDerivWithinAt_Ici_pos {f : ℝ → ℝ} {t0 d : ℝ}
    (ht0 : 0 ≤ t0) (hd : HasDerivWithinAt f d (Ici 0) t0) (hd_pos : 0 < d) (hf0 : 0 ≤ f t0) :
    ∀ b, t0 < b → ∃ r ∈ Ioo t0 b, 0 < f r := by
  intro b hb
  have hd_ici : HasDerivWithinAt f d (Ici t0) t0 := hd.mono (Ici_subset_Ici.mpr ht0)
  have htend : Tendsto (slope f t0) (𝓝[>] t0) (𝓝 d) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope).mp hd_ici
    have hsub : Ici t0 \ {t0} = Ioi t0 := by
      ext x
      exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun hx ↦ ⟨hx.le, hx.ne'⟩⟩
    rwa [hsub] at h
  have hev : ∀ᶠ t in 𝓝[>] t0, 0 < slope f t0 t :=
    htend.eventually (lt_mem_nhds hd_pos)
  have hinter : ∀ᶠ t in 𝓝[>] t0, t ∈ Ioo t0 b :=
    Ioo_mem_nhdsGT hb
  obtain ⟨r, hr_gt, hr_mem⟩ := (hev.and hinter).exists
  refine ⟨r, hr_mem, ?_⟩
  rw [slope_def_field] at hr_gt
  have hsub_pos : 0 < f r - f t0 := by
    have hr0 : 0 < r - t0 := sub_pos.mpr hr_mem.1
    exact (div_pos_iff_of_pos_right hr0).mp hr_gt
  linarith

section Crossing

variable {p : Kinetics} {s c : ℝ → ℝ}

/-- Throughout `[0, ∞)`, the trajectory remains strictly below the `s`-nullcline `g₁(s)`:
`c(t) < g₁(s(t))`. -/
theorem IsMMSolution.c_lt_isocline_one (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    c t < p.isocline 1 (s t) := by
  let phi : ℝ → ℝ := fun r ↦ c r - p.isocline 1 (s r)
  have hphi0 : phi 0 < 0 := by
    dsimp only [phi]
    rw [h.c_zero, h.s_zero, p.isocline_one, sub_lt_zero]
    exact div_pos (mul_pos p.he0 p.hs0) (add_pos p.ks_pos p.hs0)
  let phi' : ℝ → ℝ := fun r ↦
    p.mmDriftC (s r) (c r) -
      (p.k1 * p.e0 * p.km1 / (p.km1 + p.k1 * s r) ^ 2) * p.mmDriftS (s r) (c r)
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt phi (phi' r) (Ici 0) r := by
    intro r hr
    have hg1 : HasDerivAt (p.isocline 1)
        (p.k1 * p.e0 * p.km1 / (p.km1 + p.k1 * s r) ^ 2) (s r) := by
      simpa using p.hasDerivAt_isocline le_rfl (h.s_nonneg hr)
    have hcomp := hg1.comp_hasDerivWithinAt r (h.hasDerivWithinAt_s hr)
    exact (h.hasDerivWithinAt_c hr).sub hcomp
  have hlt := ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici hderiv hphi0
    (fun r hr hphi ↦ by
      have hc_ge : p.isocline 1 (s r) ≤ c r := sub_nonneg.mp hphi
      have hs_pos : 0 < s r := h.s_pos hr
      have hg_lt : p.qssManifold (s r) < c r :=
        (qssManifold_lt_isocline_one hs_pos).trans_le hc_ge
      have hc'_neg : p.mmDriftC (s r) (c r) < 0 := by
        rw [p.mmDriftC_eq_qssManifold (by linarith [p.km_pos])]
        have hpos : 0 < p.km1 + p.k2 + p.k1 * s r := by
          linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le hs_pos.le]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (sub_pos.mpr hg_lt)
      have hs'_nonneg : 0 ≤ p.mmDriftS (s r) (c r) := by
        rw [p.mmDriftS_eq_isocline hs_pos.le]
        exact mul_nonneg (by linarith [p.hkm1, mul_nonneg p.hk1.le hs_pos.le])
          (sub_nonneg.mpr hc_ge)
      have hgn : 0 ≤ p.k1 * p.e0 * p.km1 / (p.km1 + p.k1 * s r) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg p.hk1.le p.he0.le) p.hkm1.le) (sq_nonneg _)
      have hmul : 0 ≤
          (p.k1 * p.e0 * p.km1 / (p.km1 + p.k1 * s r) ^ 2) *
            p.mmDriftS (s r) (c r) :=
        mul_nonneg hgn hs'_nonneg
      dsimp only [phi']
      linarith) t ht
  exact sub_lt_zero.mp hlt

/-- Strict negativity of the substrate derivative: `\dot s(t) < 0` for all `t ≥ 0`. -/
theorem IsMMSolution.mmDriftS_neg (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    p.mmDriftS (s t) (c t) < 0 := by
  rw [p.mmDriftS_eq_isocline (h.s_nonneg ht)]
  have hpos : 0 < p.km1 + p.k1 * s t := by linarith [p.hkm1, mul_nonneg p.hk1.le (h.s_nonneg ht)]
  exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr (h.c_lt_isocline_one ht))

/-- Strict monotonicity of substrate concentration: `s` is strictly decreasing on `[0, ∞)`. -/
theorem IsMMSolution.strictAntiOn_s (h : p.IsMMSolution s c) : StrictAntiOn s (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) h.continuousOn_s fun t ht ↦ ?_
  rw [interior_Ici] at ht
  rw [(h.hasDerivAt_s ht).deriv]
  exact h.mmDriftS_neg ht.le

theorem IsMMSolution.s_lt_s0 (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 < t) : s t < p.s0 := by
  rw [← h.s_zero]
  exact h.strictAntiOn_s (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht

private lemma hasDerivWithinAt_qssDiff (h : p.IsMMSolution s c) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun u ↦ c u - p.qssManifold (s u))
      (p.mmDriftC (s r) (c r) -
        (p.km * p.e0 / (p.km + s r) ^ 2) * p.mmDriftS (s r) (c r)) (Ici 0) r := by
  have hg : HasDerivAt p.qssManifold (p.km * p.e0 / (p.km + s r) ^ 2) (s r) :=
    p.hasDerivAt_qssManifold (by linarith [p.km_pos, h.s_nonneg hr])
  exact (h.hasDerivWithinAt_c hr).sub (hg.comp_hasDerivWithinAt r (h.hasDerivWithinAt_s hr))

private lemma exists_qssManifold_lt_c (h : p.IsMMSolution s c) :
    ∃ T > 0, p.qssManifold (s T) < c T := by
  by_contra hno
  push Not at hno
  have hc_mono : MonotoneOn c (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) h.continuousOn_c
      (f' := fun r ↦ p.mmDriftC (s r) (c r)) ?_ ?_
    · intro r hr
      rw [interior_Ici] at hr
      exact (h.hasDerivAt_c hr).hasDerivWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [p.mmDriftC_eq_qssManifold (by linarith [p.km_pos, h.s_nonneg hr.le])]
      have hpos : 0 < p.km1 + p.k2 + p.k1 * s r := by
        linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le (h.s_nonneg hr.le)]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpos.le)
        (sub_nonpos.mpr (hno r hr))
  have hc0' : HasDerivWithinAt c (p.k1 * p.e0 * p.s0) (Ici 0) 0 := by
    have hd := h.hasDerivWithinAt_c le_rfl
    simpa only [h.s_zero, h.c_zero, mmDriftC_def, mul_zero, sub_zero] using hd
  obtain ⟨t1, ht1_mem, ht1_pos⟩ := exists_pos_of_hasDerivWithinAt_Ici_pos le_rfl hc0'
    (mul_pos (mul_pos p.hk1 p.he0) p.hs0) (by rw [h.c_zero]) 1 zero_lt_one
  have ht1 : 0 < t1 := ht1_mem.1
  let k : ℝ := p.k2 * c t1
  have hk_pos : 0 < k := mul_pos p.hk2 ht1_pos
  have hanti : AntitoneOn (fun r ↦ s r + c r + k * r) (Ici t1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t1)
      (((h.continuousOn_s.mono (Ici_subset_Ici.mpr ht1.le)).add
        (h.continuousOn_c.mono (Ici_subset_Ici.mpr ht1.le))).add
        (continuousOn_const.mul continuousOn_id))
      (f' := fun r ↦ -p.k2 * c r + k) ?_ ?_
    · intro r hr
      have hr' : r ∈ Ioi t1 := by rwa [interior_Ici] at hr
      have hs_d := h.hasDerivAt_s (ht1.trans hr')
      have hc_d := h.hasDerivAt_c (ht1.trans hr')
      have hlin : HasDerivAt (fun u ↦ k * u) k r :=
        ((hasDerivAt_id' r).const_mul k).congr_deriv (mul_one k)
      have hsum := (((hs_d.add hc_d).add hlin).congr_deriv
        (by rw [p.mmDriftS_add_mmDriftC (s r) (c r)])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      exact hsum.hasDerivWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hcr : c t1 ≤ c r := hc_mono ht1.le (ht1.le.trans hr.le) hr.le
      dsimp only [k]
      nlinarith [p.hk2]
  let T : ℝ := t1 + (s t1 + c t1 + 1) / k
  have hT_ge : t1 ≤ T := by
    have hnum : 0 < s t1 + c t1 + 1 := by linarith [h.s_nonneg ht1.le, h.c_nonneg ht1.le]
    exact le_add_of_nonneg_right (div_pos hnum hk_pos).le
  have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_ge) hT_ge
  have hT_eq : k * T - k * t1 = s t1 + c t1 + 1 := by
    dsimp only [T]
    field_simp [hk_pos.ne']
    ring
  have hneg : s T + c T ≤ -1 := by linarith
  linarith [h.s_nonneg (ht1.le.trans hT_ge), h.c_nonneg (ht1.le.trans hT_ge)]

private lemma qssManifold_lt_c_after (h : p.IsMMSolution s c) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (hge : p.qssManifold (s t0) ≤ c t0) {t : ℝ} (ht : t0 < t) :
    p.qssManifold (s t) < c t := by
  let L : ℝ → ℝ := fun r ↦ c r - p.qssManifold (s r)
  let L' : ℝ → ℝ := fun r ↦
    p.mmDriftC (s r) (c r) - (p.km * p.e0 / (p.km + s r) ^ 2) * p.mmDriftS (s r) (c r)
  have hL'_pos : ∀ r ∈ Ici (0 : ℝ), L r ≤ 0 → 0 < L' r := by
    intro r hr hLr
    have hmc : 0 ≤ p.mmDriftC (s r) (c r) := by
      rw [p.mmDriftC_eq_qssManifold (by linarith [p.km_pos, h.s_nonneg hr])]
      have hpos : 0 < p.km1 + p.k2 + p.k1 * s r := by
        linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le (h.s_nonneg hr)]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpos.le) hLr
    have hg'_pos : 0 < p.km * p.e0 / (p.km + s r) ^ 2 :=
      div_pos (mul_pos p.km_pos p.he0) (sq_pos_of_pos (by linarith [p.km_pos, h.s_nonneg hr]))
    have hs'_neg : p.mmDriftS (s r) (c r) < 0 := h.mmDriftS_neg hr
    dsimp only [L']
    linarith [mul_neg_of_pos_of_neg hg'_pos hs'_neg]
  have hL_pos_at : ∃ r ∈ Ioo t0 t, 0 < L r := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hge) with h0 | hpos
    · exact exists_pos_of_hasDerivWithinAt_Ici_pos ht0 (hasDerivWithinAt_qssDiff h ht0)
        (hL'_pos t0 ht0 h0.symm.le) h0.le t ht
    · have hcont_L : ContinuousOn L (Ici 0) :=
        fun u hu ↦ (hasDerivWithinAt_qssDiff h hu).continuousWithinAt
      have hc_at : ContinuousWithinAt L (Ici t0) t0 :=
        (hcont_L t0 ht0).mono (Ici_subset_Ici.mpr ht0)
      have hnhds : ∀ᶠ u in 𝓝[>] t0, 0 < L u :=
        (hc_at.tendsto.mono_left (nhdsWithin_mono t0 Ioi_subset_Ici_self)).eventually
          (lt_mem_nhds hpos)
      obtain ⟨u, hu_pos, hu_mem⟩ := (hnhds.and (Ioo_mem_nhdsGT ht)).exists
      exact ⟨u, hu_mem, hu_pos⟩
  obtain ⟨r, hr_mem, hr_pos⟩ := hL_pos_at
  have hr0 : 0 ≤ r := ht0.trans hr_mem.1.le
  let y : ℝ → ℝ := fun u ↦ -L (r + u)
  have hy0 : y 0 < 0 := by simpa [y] using hr_pos
  have hy_deriv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt y (-L' (r + u)) (Ici 0) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have hshift : MapsTo (fun v ↦ r + v) (Ici 0) (Ici 0) :=
      fun v hv ↦ mem_Ici.mpr (by linarith [show 0 ≤ v from hv])
    have hcomp := (hasDerivWithinAt_qssDiff h (add_nonneg hr0 hu0)).comp u
      ((hasDerivAt_id' u).const_add r).hasDerivWithinAt hshift
    exact (hcomp.neg.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  have hy_dec : ∀ u ∈ Ici (0 : ℝ), 0 ≤ y u → -L' (r + u) < 0 := by
    intro u hu hyu
    have hL_le : L (r + u) ≤ 0 := by dsimp only [y] at hyu; linarith
    exact neg_lt_zero.mpr (hL'_pos (r + u) (add_nonneg hr0 hu) hL_le)
  have hyt := ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici hy_deriv hy0 hy_dec (t - r)
    (sub_nonneg.mpr hr_mem.2.le)
  have hL_pos : 0 < L t := by
    have : y (t - r) = -L t := by simp [y]
    linarith
  exact sub_pos.mp hL_pos

/-- Existence and uniqueness of the QSS manifold crossing time: there is a unique
`t_cross > 0` such that `c(t_cross) = g(s(t_cross))`, with `c(t) < g(s(t))` on `[0, t_cross)` and
`g(s(t)) < c(t)` on `(t_cross, ∞)`. -/
theorem IsMMSolution.existsUnique_crossingTime (h : p.IsMMSolution s c) :
    ∃! t : ℝ, 0 < t ∧ c t = p.qssManifold (s t) := by
  obtain ⟨T, hT_pos, hT_lt⟩ := exists_qssManifold_lt_c h
  let L : ℝ → ℝ := fun r ↦ c r - p.qssManifold (s r)
  have hL_cont : ContinuousOn L (Icc 0 T) :=
    fun r hr ↦ (hasDerivWithinAt_qssDiff h hr.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hL0 : L 0 < 0 := by
    dsimp only [L]
    rw [h.c_zero, h.s_zero, sub_lt_zero]
    exact p.qssManifold_pos p.hs0
  have hLT : 0 < L T := sub_pos.mpr hT_lt
  have hmem : (0 : ℝ) ∈ Icc (L 0) (L T) := ⟨hL0.le, hLT.le⟩
  obtain ⟨tc, htc_mem, htc_eq⟩ := intermediate_value_Icc hT_pos.le hL_cont hmem
  have htc_pos : 0 < tc := lt_of_le_of_ne htc_mem.1 (by
    intro h0; rw [← h0] at htc_eq; linarith)
  refine ⟨tc, ⟨htc_pos, sub_eq_zero.mp htc_eq⟩, ?_⟩
  intro t' ⟨ht'_pos, ht'_eq⟩
  rcases lt_trichotomy t' tc with hlt | heq | hgt
  · have hcontra := qssManifold_lt_c_after h ht'_pos.le ht'_eq.ge hlt
    linarith [sub_eq_zero.mp htc_eq]
  · exact heq
  · have hcontra := qssManifold_lt_c_after h htc_pos.le (sub_eq_zero.mp htc_eq).ge hgt
    linarith [ht'_eq]

/-- The distinguished crossing time `t_cross > 0` where `c(t_cross) = g(s(t_cross))`. -/
def IsMMSolution.tCross (h : p.IsMMSolution s c) : ℝ :=
  Classical.choose h.existsUnique_crossingTime

theorem IsMMSolution.tCross_pos (h : p.IsMMSolution s c) : 0 < h.tCross :=
  (Classical.choose_spec h.existsUnique_crossingTime).1.1

theorem IsMMSolution.c_tCross (h : p.IsMMSolution s c) :
    c h.tCross = p.qssManifold (s h.tCross) :=
  (Classical.choose_spec h.existsUnique_crossingTime).1.2

theorem IsMMSolution.tCross_eq_of_eq (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 < t)
    (heq : c t = p.qssManifold (s t)) : t = h.tCross :=
  (Classical.choose_spec h.existsUnique_crossingTime).2 t ⟨ht, heq⟩

/-- Crossing-time substrate value `s_cross = s(t_cross)`. -/
def IsMMSolution.sCross (h : p.IsMMSolution s c) : ℝ := s h.tCross

/-- Crossing-time complex value `c_cross = c(t_cross)`. -/
def IsMMSolution.cCross (h : p.IsMMSolution s c) : ℝ := c h.tCross

theorem IsMMSolution.sCross_pos (h : p.IsMMSolution s c) : 0 < h.sCross :=
  h.s_pos h.tCross_pos.le

theorem IsMMSolution.sCross_lt_s0 (h : p.IsMMSolution s c) : h.sCross < p.s0 :=
  h.s_lt_s0 h.tCross_pos

theorem IsMMSolution.cCross_eq_qssManifold (h : p.IsMMSolution s c) :
    h.cCross = p.qssManifold h.sCross :=
  h.c_tCross

theorem IsMMSolution.qssManifold_lt_c_of_tCross_lt (h : p.IsMMSolution s c)
    {t : ℝ} (ht : h.tCross < t) : p.qssManifold (s t) < c t :=
  qssManifold_lt_c_after h h.tCross_pos.le h.c_tCross.ge ht

theorem IsMMSolution.qssManifold_le_c_of_tCross_le (h : p.IsMMSolution s c)
    {t : ℝ} (ht : h.tCross ≤ t) : p.qssManifold (s t) ≤ c t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact h.c_tCross.ge
  · exact (h.qssManifold_lt_c_of_tCross_lt hlt).le

theorem IsMMSolution.c_lt_qssManifold_of_lt_tCross (h : p.IsMMSolution s c)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < h.tCross) : c t < p.qssManifold (s t) := by
  by_contra hge
  push Not at hge
  have hcontra := qssManifold_lt_c_after h ht0 hge ht
  linarith [h.c_tCross]

theorem IsMMSolution.c_le_qssManifold_of_le_tCross (h : p.IsMMSolution s c)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ h.tCross) : c t ≤ p.qssManifold (s t) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact h.c_tCross.le
  · exact (h.c_lt_qssManifold_of_lt_tCross ht0 hlt).le

/-- Nonnegativity of the complex derivative before crossing: `\dot c(t) ≥ 0` on
`[0, t_cross]`. -/
theorem IsMMSolution.mmDriftC_nonneg_of_le_tCross (h : p.IsMMSolution s c)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ h.tCross) : 0 ≤ p.mmDriftC (s t) (c t) := by
  rw [p.mmDriftC_eq_qssManifold (by linarith [p.km_pos, h.s_nonneg ht0])]
  have hpos : 0 < p.km1 + p.k2 + p.k1 * s t := by
    linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le (h.s_nonneg ht0)]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpos.le)
    (sub_nonpos.mpr (h.c_le_qssManifold_of_le_tCross ht0 ht))

/-- Nonpositivity of the complex derivative after crossing: `\dot c(t) ≤ 0` on `[t_cross, ∞)`. -/
theorem IsMMSolution.mmDriftC_nonpos_of_tCross_le (h : p.IsMMSolution s c)
    {t : ℝ} (ht : h.tCross ≤ t) : p.mmDriftC (s t) (c t) ≤ 0 := by
  have ht0 : 0 ≤ t := h.tCross_pos.le.trans ht
  rw [p.mmDriftC_eq_qssManifold (by linarith [p.km_pos, h.s_nonneg ht0])]
  have hpos : 0 < p.km1 + p.k2 + p.k1 * s t := by
    linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le (h.s_nonneg ht0)]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le)
    (sub_nonneg.mpr (h.qssManifold_le_c_of_tCross_le ht))

theorem IsMMSolution.monotoneOn_c_Icc_tCross (h : p.IsMMSolution s c) :
    MonotoneOn c (Icc 0 h.tCross) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h.tCross)
    (h.continuousOn_c.mono Icc_subset_Ici_self) (f' := fun r ↦ p.mmDriftC (s r) (c r)) ?_ ?_
  · intro r hr
    rw [interior_Icc] at hr
    exact (h.hasDerivAt_c hr.1).hasDerivWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    exact h.mmDriftC_nonneg_of_le_tCross hr.1.le hr.2.le

theorem IsMMSolution.antitoneOn_c_Ici_tCross (h : p.IsMMSolution s c) :
    AntitoneOn c (Ici h.tCross) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici h.tCross)
    (h.continuousOn_c.mono (Ici_subset_Ici.mpr h.tCross_pos.le))
    (f' := fun r ↦ p.mmDriftC (s r) (c r)) ?_ ?_
  · intro r hr
    rw [interior_Ici] at hr
    exact (h.hasDerivAt_c (h.tCross_pos.trans hr)).hasDerivWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    exact h.mmDriftC_nonpos_of_tCross_le hr.le

theorem IsMMSolution.c_le_cCross (h : p.IsMMSolution s c) {t : ℝ} (ht : 0 ≤ t) :
    c t ≤ h.cCross := by
  rcases le_or_gt t h.tCross with hle | hgt
  · exact h.monotoneOn_c_Icc_tCross ⟨ht, hle⟩ ⟨h.tCross_pos.le, le_rfl⟩ hle
  · exact h.antitoneOn_c_Ici_tCross le_rfl hgt.le hgt.le

end Crossing

/-! ### 2. Positive Invariance of the Isocline Sector (`Lemma~\ref{nowaestlem}`) -/

/-- The isocline sector `{(s, c) ∈ [0, s₀] × [0, e₀] | g₀(s) ≤ c ≤ g_δ(s)}`. -/
def inIsoclineRegion (p : Kinetics) (delta s c : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ p.s0 ∧ 0 ≤ c ∧ c ≤ p.e0 ∧ p.qssManifold s ≤ c ∧ c ≤ p.isocline delta s

theorem inIsoclineRegion_def (p : Kinetics) (delta s c : ℝ) :
    p.inIsoclineRegion delta s c =
      (0 ≤ s ∧ s ≤ p.s0 ∧ 0 ≤ c ∧ c ≤ p.e0 ∧ p.qssManifold s ≤ c ∧ c ≤ p.isocline delta s) :=
  rfl

private lemma mmDriftS_isocline (p : Kinetics) {delta s : ℝ} (hdelta : delta ≤ 1) (hs : 0 ≤ s) :
    p.mmDriftS s (p.isocline delta s) = -(1 - delta) * p.k2 * p.isocline delta s := by
  rw [p.mmDriftS_def, p.isocline_def]
  set d : ℝ := (1 - delta) * p.k2 + p.km1 + p.k1 * s
  have hd : d ≠ 0 := (p.isocline_denom_pos hdelta hs).ne'
  refine mul_right_cancel₀ hd ?_
  rw [add_mul, mul_assoc (p.k1 * s + p.km1), div_mul_cancel₀ _ hd,
    mul_assoc (-(1 - delta) * p.k2), div_mul_cancel₀ _ hd]
  dsimp only [d]
  ring

private lemma mmDriftC_isocline (p : Kinetics) {delta s : ℝ} (hdelta : delta ≤ 1) (hs : 0 ≤ s) :
    p.mmDriftC s (p.isocline delta s) = -delta * p.k2 * p.isocline delta s := by
  rw [p.mmDriftC_def, p.isocline_def]
  set d : ℝ := (1 - delta) * p.k2 + p.km1 + p.k1 * s
  have hd : d ≠ 0 := (p.isocline_denom_pos hdelta hs).ne'
  refine mul_right_cancel₀ hd ?_
  rw [sub_mul, mul_assoc (p.k1 * s + p.km1 + p.k2), div_mul_cancel₀ _ hd,
    mul_assoc (-delta * p.k2), div_mul_cancel₀ _ hd]
  dsimp only [d]
  ring

private lemma isocline_barrier_deriv_nonpos (p : Kinetics) {delta s : ℝ}
    (hd1 : p.deltaStar ≤ delta) (hd2 : delta ≤ 1) (hs : 0 ≤ s) :
    p.mmDriftC s (p.isocline delta s) -
      (p.k1 * p.e0 * ((1 - delta) * p.k2 + p.km1) /
        ((1 - delta) * p.k2 + p.km1 + p.k1 * s) ^ 2) *
        p.mmDriftS s (p.isocline delta s) ≤ 0 := by
  rw [p.mmDriftC_isocline hd2 hs, p.mmDriftS_isocline hd2 hs]
  have hg_nonneg : 0 ≤ p.isocline delta s :=
    div_nonneg (mul_nonneg (mul_nonneg p.hk1.le p.he0.le) hs) (p.isocline_denom_pos hd2 hs).le
  set u : ℝ := (1 - delta) * p.k2 + p.km1 + p.k1 * s
  set u0 : ℝ := (1 - delta) * p.k2 + p.km1
  have hu0_pos : 0 < u0 := by
    have h1 : 0 ≤ (1 - delta) * p.k2 := mul_nonneg (sub_nonneg.mpr hd2) p.hk2.le
    linarith [p.hkm1]
  have hu_ge : u0 ≤ u := by dsimp only [u, u0]; linarith [mul_nonneg p.hk1.le hs]
  have hu_pos : 0 < u := lt_of_lt_of_le hu0_pos hu_ge
  have hderiv_le : p.k1 * p.e0 * u0 / u ^ 2 ≤ p.k1 * p.e0 / u0 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu0_pos]
    have hsq : u0 * u0 ≤ u ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg p.hk1.le p.he0.le)
    linarith
  have hquad := p.deltaStar_quadratic_nonpos hd1 hd2
  have hnum_nonpos : -delta + (1 - delta) * (p.k1 * p.e0 / u0) ≤ 0 := by
    have hu0_eq : u0 / p.k1 = p.km - delta * (p.k2 / p.k1) := by
      dsimp only [u0]
      rw [← p.ks_add_vanSlyke, ks_def, vanSlyke_def]
      field_simp [p.hk1.ne']
      ring
    have heq : (-delta + (1 - delta) * (p.k1 * p.e0 / u0)) * (u0 / p.k1) =
        (p.k2 / p.k1) * delta ^ 2 - (p.km + p.e0) * delta + p.e0 := by
      rw [hu0_eq]
      have hne : (1 - delta) * p.k2 + p.km1 ≠ 0 := hu0_pos.ne'
      have hk : p.km = (p.km1 + p.k2) / p.k1 := p.km_def
      rw [hk]
      field_simp [p.hk1.ne', hne]
      ring
    have hprod_nonpos : (-delta + (1 - delta) * (p.k1 * p.e0 / u0)) * (u0 / p.k1) ≤ 0 := by
      rw [heq]; exact hquad
    exact nonpos_of_mul_nonpos_left hprod_nonpos (div_pos hu0_pos p.hk1)
  have hcoef_le : -delta + (1 - delta) * (p.k1 * p.e0 * u0 / u ^ 2) ≤ 0 := by
    have h1 : (1 - delta) * (p.k1 * p.e0 * u0 / u ^ 2) ≤ (1 - delta) * (p.k1 * p.e0 / u0) :=
      mul_le_mul_of_nonneg_left hderiv_le (sub_nonneg.mpr hd2)
    linarith
  have hfactor : -delta * p.k2 * p.isocline delta s -
      (p.k1 * p.e0 * u0 / u ^ 2) * (-(1 - delta) * p.k2 * p.isocline delta s) =
      (p.k2 * p.isocline delta s) * (-delta + (1 - delta) * (p.k1 * p.e0 * u0 / u ^ 2)) := by
    ring
  rw [hfactor]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg p.hk2.le hg_nonneg) hcoef_le

/-- Positive invariance of the isocline sector: for every `δ ∈ [δ^*, 1]`,
any solution `(s, c)` of the Michaelis--Menten ODE on `[t₀, ∞)` starting inside the sector
`{(s, c) ∈ [0, s₀] × [0, e₀] | g₀(s) ≤ c ≤ g_δ(s)}` remains in that sector for all `t ≥ t₀`. -/
theorem nowaestlem_invariance (p : Kinetics) {delta t0 : ℝ}
    (hd1 : p.deltaStar ≤ delta) (hd2 : delta ≤ 1)
    {s c : ℝ → ℝ}
    (hcont_s : ContinuousOn s (Ici t0)) (hcont_c : ContinuousOn c (Ici t0))
    (hderiv_s : ∀ t ∈ Ici t0, HasDerivWithinAt s (p.mmDriftS (s t) (c t)) (Ici t0) t)
    (hderiv_c : ∀ t ∈ Ici t0, HasDerivWithinAt c (p.mmDriftC (s t) (c t)) (Ici t0) t)
    (hinit : p.inIsoclineRegion delta (s t0) (c t0)) :
    ∀ t ∈ Ici t0, p.inIsoclineRegion delta (s t) (c t) := by
  let M : ℝ := s t0 + c t0
  let s' : ℝ → ℝ := fun r ↦ s (t0 + r)
  let c' : ℝ → ℝ := fun r ↦ c (t0 + r)
  have hshift : MapsTo (fun u ↦ t0 + u) (Ici 0) (Ici t0) :=
    fun u hu ↦ mem_Ici.mpr (le_add_of_nonneg_right hu)
  have hcont_s' : ContinuousOn s' (Ici 0) :=
    hcont_s.comp (continuous_const.add continuous_id).continuousOn hshift
  have hcont_c' : ContinuousOn c' (Ici 0) :=
    hcont_c.comp (continuous_const.add continuous_id).continuousOn hshift
  have hd_s' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt s' (p.mmDriftS (s' r) (c' r)) (Ici 0) r := by
    intro r hr
    have hcomp := (hderiv_s (t0 + r) (hshift hr)).comp r
      ((hasDerivAt_id' r).const_add t0).hasDerivWithinAt hshift
    exact (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  have hd_c' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt c' (p.mmDriftC (s' r) (c' r)) (Ici 0) r := by
    intro r hr
    have hcomp := (hderiv_c (t0 + r) (hshift hr)).comp r
      ((hasDerivAt_id' r).const_add t0).hasDerivWithinAt hshift
    exact (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) rfl
  have hnonneg_and_e0 : ∀ r ∈ Ici (0 : ℝ), 0 ≤ s' r ∧ 0 ≤ c' r ∧ c' r ≤ p.e0 := by
    intro r hr
    let x : ℝ → Fin 4 → ℝ := fun u ↦ ![p.e0 - c' u, s' u, c' u, M - s' u - c' u]
    have hx_cont : ContinuousOn x (Icc 0 r) := by
      rw [continuousOn_pi]
      intro i; fin_cases i
      · exact continuousOn_const.sub (hcont_c'.mono Icc_subset_Ici_self)
      · exact hcont_s'.mono Icc_subset_Ici_self
      · exact hcont_c'.mono Icc_subset_Ici_self
      · exact (continuousOn_const.sub (hcont_s'.mono Icc_subset_Ici_self)).sub
          (hcont_c'.mono Icc_subset_Ici_self)
    have hx_deriv : ∀ u ∈ Ioo 0 r, HasDerivAt x (p.irrevNetwork.massActionDrift (x u)) u := by
      intro u hu
      have hu0 : u ∈ Ici (0 : ℝ) := hu.1.le
      have hus : HasDerivAt s' (p.mmDriftS (s' u) (c' u)) u :=
        (hd_s' u hu0).hasDerivAt (Ici_mem_nhds hu.1)
      have huc : HasDerivAt c' (p.mmDriftC (s' u) (c' u)) u :=
        (hd_c' u hu0).hasDerivAt (Ici_mem_nhds hu.1)
      have hue : HasDerivAt (fun v ↦ p.e0 - c' v) (-p.mmDriftC (s' u) (c' u)) u :=
        ((hasDerivAt_const u p.e0).sub huc).congr_deriv (by ring)
      have hup : HasDerivAt (fun v ↦ M - s' v - c' v)
          (-p.mmDriftS (s' u) (c' u) - p.mmDriftC (s' u) (c' u)) u :=
        (((hasDerivAt_const u M).sub hus).sub huc).congr_deriv (by ring)
      rw [hasDerivAt_pi]
      have hdrift : p.irrevNetwork.massActionDrift (x u) =
          ![(p.km1 + p.k2) * c' u - p.k1 * (p.e0 - c' u) * s' u,
            -p.k1 * (p.e0 - c' u) * s' u + p.km1 * c' u,
            p.k1 * (p.e0 - c' u) * s' u - (p.km1 + p.k2) * c' u,
            p.k2 * c' u] := by
        rw [p.irrevNetwork_def, ODE.massActionDrift_michaelisMentenNetwork]
        ext i; fin_cases i <;> simp [x]
      rw [hdrift]
      intro i; fin_cases i
      · exact hue.congr_deriv (by simp [mmDriftC_def]; ring)
      · exact hus.congr_deriv (by simp [mmDriftS_def]; ring)
      · exact huc.congr_deriv (by simp [mmDriftC_def]; ring)
      · exact hup.congr_deriv (by simp [mmDriftS_def, mmDriftC_def]; ring)
    have hx0 : ∀ i, 0 ≤ x 0 i := fun i ↦ by
      fin_cases i
      · simpa [x, c'] using sub_nonneg.mpr hinit.2.2.2.1
      · simpa [x, s'] using hinit.1
      · simpa [x, c'] using hinit.2.2.1
      · simp [x, M, s', c']
    have hnn := p.irrevNetwork.nonneg_along_trajectory_of_hasDerivAt p.irrevNetwork_hasNonnegRates
      hx_cont hx_deriv hx0 r ⟨hr, le_rfl⟩
    have h0 := hnn 0
    have h1 := hnn 1
    have h2 := hnn 2
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact ⟨h1, h2, by linarith⟩
  have hupper : ∀ r ∈ Ici (0 : ℝ), c' r ≤ p.isocline delta (s' r) := by
    let phi : ℝ → ℝ := fun r ↦ c' r - p.isocline delta (s' r)
    let gd' : ℝ → ℝ := fun sv ↦
      p.k1 * p.e0 * ((1 - delta) * p.k2 + p.km1) /
        ((1 - delta) * p.k2 + p.km1 + p.k1 * sv) ^ 2
    let phi' : ℝ → ℝ := fun r ↦
      p.mmDriftC (s' r) (c' r) - gd' (s' r) * p.mmDriftS (s' r) (c' r)
    have hphi_cont : ContinuousOn phi (Ici 0) := by
      refine hcont_c'.sub ?_
      intro r hr
      have hs_nn := (hnonneg_and_e0 r hr).1
      exact (p.hasDerivAt_isocline hd2 hs_nn).continuousAt.continuousWithinAt.comp
        (hcont_s' r hr) (mapsTo_univ _ _)
    have hphi_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt phi (phi' r) (Ici r) r := by
      intro r hr
      have hs_nn := (hnonneg_and_e0 r hr).1
      have hgd : HasDerivAt (p.isocline delta) (gd' (s' r)) (s' r) :=
        p.hasDerivAt_isocline hd2 hs_nn
      have hcomp := hgd.comp_hasDerivWithinAt r ((hd_s' r hr).mono (Ici_subset_Ici.mpr hr))
      exact ((hd_c' r hr).mono (Ici_subset_Ici.mpr hr)).sub hcomp
    have hphi0 : phi 0 ≤ 0 := by
      dsimp only [phi, s', c']
      simpa only [add_zero] using sub_nonpos.mpr hinit.2.2.2.2.2
    have hphi_dec : ∀ r ∈ Ici (0 : ℝ), 0 < phi r → phi' r ≤ 0 := by
      intro r hr hphi_pos
      have hs_nn := (hnonneg_and_e0 r hr).1
      set sv := s' r
      set cv := c' r
      set gd := p.isocline delta sv
      set y := cv - gd
      have hy_pos : 0 < y := hphi_pos
      have hgd'_nonneg : 0 ≤ gd' sv := by
        dsimp only [gd']
        have h1 : 0 ≤ (1 - delta) * p.k2 := mul_nonneg (sub_nonneg.mpr hd2) p.hk2.le
        positivity [p.hk1, p.he0, p.hkm1]
      have hC_split : p.mmDriftC sv cv =
          p.mmDriftC sv gd - (p.k1 * sv + p.km1 + p.k2) * y := by
        rw [p.mmDriftC_def, p.mmDriftC_def]; dsimp only [y]; ring
      have hS_split : p.mmDriftS sv cv =
          p.mmDriftS sv gd + (p.k1 * sv + p.km1) * y := by
        rw [p.mmDriftS_def, p.mmDriftS_def]; dsimp only [y]; ring
      have hphi_split : phi' r =
          (p.mmDriftC sv gd - gd' sv * p.mmDriftS sv gd) -
            ((p.k1 * sv + p.km1 + p.k2) + gd' sv * (p.k1 * sv + p.km1)) * y := by
        dsimp only [phi']
        rw [hC_split, hS_split]
        ring
      have hterm1 := p.isocline_barrier_deriv_nonpos hd1 hd2 hs_nn
      have hcoef_pos : 0 < (p.k1 * sv + p.km1 + p.k2) + gd' sv * (p.k1 * sv + p.km1) := by
        have h1 : 0 ≤ p.k1 * sv + p.km1 := by linarith [mul_nonneg p.hk1.le hs_nn, p.hkm1]
        linarith [p.hk2, mul_nonneg hgd'_nonneg h1]
      have hterm2 : 0 ≤ ((p.k1 * sv + p.km1 + p.k2) + gd' sv * (p.k1 * sv + p.km1)) * y :=
        mul_nonneg hcoef_pos.le hy_pos.le
      rw [hphi_split]
      linarith
    intro r hr
    exact sub_nonpos.mp (ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hphi_cont hphi_deriv
      hphi0 hphi_dec r hr)
  have hlower : ∀ r ∈ Ici (0 : ℝ), p.qssManifold (s' r) ≤ c' r := by
    let psi : ℝ → ℝ := fun r ↦ p.qssManifold (s' r) - c' r
    let psi' : ℝ → ℝ := fun r ↦
      (p.km * p.e0 / (p.km + s' r) ^ 2) * p.mmDriftS (s' r) (c' r) - p.mmDriftC (s' r) (c' r)
    have hpsi_cont : ContinuousOn psi (Ici 0) := by
      refine ContinuousOn.sub ?_ hcont_c'
      intro r hr
      have hs_nn := (hnonneg_and_e0 r hr).1
      exact (p.hasDerivAt_qssManifold (by linarith [p.km_pos])).continuousAt.continuousWithinAt.comp
        (hcont_s' r hr) (mapsTo_univ _ _)
    have hpsi_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt psi (psi' r) (Ici r) r := by
      intro r hr
      have hs_nn := (hnonneg_and_e0 r hr).1
      have hg := p.hasDerivAt_qssManifold (by linarith [p.km_pos])
      have hcomp := hg.comp_hasDerivWithinAt r ((hd_s' r hr).mono (Ici_subset_Ici.mpr hr))
      exact hcomp.sub ((hd_c' r hr).mono (Ici_subset_Ici.mpr hr))
    have hpsi0 : psi 0 ≤ 0 := by
      dsimp only [psi, s', c']
      simpa only [add_zero] using sub_nonpos.mpr hinit.2.2.2.2.1
    have hpsi_dec : ∀ r ∈ Ici (0 : ℝ), 0 < psi r → psi' r ≤ 0 := by
      intro r hr hpsi_pos
      have hs_nn := (hnonneg_and_e0 r hr).1
      have hc_lt_g : c' r < p.qssManifold (s' r) := sub_pos.mp hpsi_pos
      have hc_lt_g1 : c' r < p.isocline 1 (s' r) :=
        hc_lt_g.trans_le (qssManifold_le_isocline_one hs_nn)
      have hs'_le : p.mmDriftS (s' r) (c' r) ≤ 0 := by
        rw [p.mmDriftS_eq_isocline hs_nn]
        exact mul_nonpos_of_nonneg_of_nonpos
          (by linarith [p.hkm1, mul_nonneg p.hk1.le hs_nn]) (sub_nonpos.mpr hc_lt_g1.le)
      have hc'_pos : 0 ≤ p.mmDriftC (s' r) (c' r) := by
        rw [p.mmDriftC_eq_qssManifold (by linarith [p.km_pos])]
        have hpos : 0 < p.km1 + p.k2 + p.k1 * s' r := by
          linarith [p.hkm1, p.hk2, mul_nonneg p.hk1.le hs_nn]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hpos.le) (sub_nonpos.mpr hc_lt_g.le)
      have hg'_nonneg : 0 ≤ p.km * p.e0 / (p.km + s' r) ^ 2 :=
        div_nonneg (mul_nonneg p.km_pos.le p.he0.le) (sq_nonneg _)
      dsimp only [psi']
      linarith [mul_nonpos_of_nonneg_of_nonpos hg'_nonneg hs'_le]
    intro r hr
    exact sub_nonpos.mp (ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici hpsi_cont hpsi_deriv
      hpsi0 hpsi_dec r hr)
  have hs_anti : AntitoneOn s' (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont_s'
      (f' := fun r ↦ p.mmDriftS (s' r) (c' r)) ?_ ?_
    · intro r hr
      rw [interior_Ici] at hr
      exact ((hd_s' r hr.le).hasDerivAt (Ici_mem_nhds hr)).hasDerivWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      have hs_nn := (hnonneg_and_e0 r hr.le).1
      have hc_le_g1 : c' r ≤ p.isocline 1 (s' r) :=
        (hupper r hr.le).trans (p.isocline_mono_delta hd2 le_rfl hs_nn)
      rw [p.mmDriftS_eq_isocline hs_nn]
      exact mul_nonpos_of_nonneg_of_nonpos
        (by linarith [p.hkm1, mul_nonneg p.hk1.le hs_nn]) (sub_nonpos.mpr hc_le_g1)
  intro t ht
  let r := t - t0
  have hr : r ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
  have htr : t0 + r = t := add_sub_cancel t0 t
  have h_nn := hnonneg_and_e0 r hr
  have hs_le : s t ≤ p.s0 := by
    have := hs_anti (mem_Ici.mpr le_rfl) hr hr
    dsimp only [s'] at this
    rw [add_zero, htr] at this
    exact this.trans hinit.2.1
  refine ⟨?_, hs_le, ?_, ?_, ?_, ?_⟩
  · simpa only [s', htr] using h_nn.1
  · simpa only [c', htr] using h_nn.2.1
  · simpa only [c', htr] using h_nn.2.2
  · simpa only [s', c', htr] using hlower r hr
  · simpa only [s', c', htr] using hupper r hr

/-- Specialization of isocline-sector invariance to the solution starting at `(s₀, 0)` for
`t ≥ t_cross`: `g₀(s(t)) ≤ c(t) ≤ g_δ(s(t))` whenever `δ^* ≤ δ ≤ 1`. -/
theorem IsMMSolution.c_le_isocline_of_tCross_le {p : Kinetics} {s c : ℝ → ℝ}
    (h : p.IsMMSolution s c) {delta : ℝ} (hd1 : p.deltaStar ≤ delta) (hd2 : delta ≤ 1)
    {t : ℝ} (ht : h.tCross ≤ t) :
    c t ≤ p.isocline delta (s t) := by
  have hinit : p.inIsoclineRegion delta (s h.tCross) (c h.tCross) := by
    have htc0 : 0 ≤ h.tCross := h.tCross_pos.le
    refine ⟨h.s_nonneg htc0, h.s_le_s0 htc0, h.c_nonneg htc0, h.c_le_e0 htc0, h.c_tCross.ge, ?_⟩
    rw [h.c_tCross, ← p.isocline_zero (s h.tCross)]
    exact p.isocline_mono_delta (p.deltaStar_pos.le.trans hd1) hd2 (h.s_nonneg htc0)
  have hinv := p.nowaestlem_invariance hd1 hd2
    (h.continuousOn_s.mono (Ici_subset_Ici.mpr h.tCross_pos.le))
    (h.continuousOn_c.mono (Ici_subset_Ici.mpr h.tCross_pos.le))
    (fun r hr ↦ (h.hasDerivWithinAt_s (h.tCross_pos.le.trans hr)).mono
      (Ici_subset_Ici.mpr h.tCross_pos.le))
    (fun r hr ↦ (h.hasDerivWithinAt_c (h.tCross_pos.le.trans hr)).mono
      (Ici_subset_Ici.mpr h.tCross_pos.le))
    hinit t ht
  exact hinv.2.2.2.2.2

/-! ### 3. Explicit Reich--Selkov Upper Bound on `δ^*` (`\eqref{deltastarest}`) -/

/-- Explicit Reich--Selkov upper bound on `δ^*`: whenever `ε_{RS} ≤ 0.1`,
`δ^* ≤ (10/9) e₀ / (K_M + e₀) ≤ (10/9) ε_{RS}`. -/
theorem deltaStar_le_ten_ninths_epsRS (p : Kinetics) (hrs : p.epsRS ≤ 1 / 10) :
    p.deltaStar ≤ (10 / 9 : ℝ) * (p.e0 / (p.km + p.e0)) ∧
    (10 / 9 : ℝ) * (p.e0 / (p.km + p.e0)) ≤ (10 / 9 : ℝ) * p.epsRS := by
  have hkme : 0 < p.km + p.e0 := add_pos p.km_pos p.he0
  have hsecond : (10 / 9 : ℝ) * (p.e0 / (p.km + p.e0)) ≤ (10 / 9 : ℝ) * p.epsRS := by
    rw [p.epsRS_def]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left p.he0.le p.km_pos (le_add_of_nonneg_right p.he0.le))
      (by norm_num)
  refine ⟨?_, hsecond⟩
  set x : ℝ := 4 * p.k2 * p.e0 / (p.k1 * (p.km + p.e0) ^ 2)
  have hx_pos : 0 < x :=
    div_pos (mul_pos (mul_pos (by norm_num) p.hk2) p.he0) (mul_pos p.hk1 (sq_pos_of_pos hkme))
  have hx_lt_bound : x < 4 * p.km * p.e0 / (p.km + p.e0) ^ 2 := by
    have hkm2 : p.k2 / p.k1 < p.km := by
      rw [p.km_def, add_div]; linarith [div_pos p.hkm1 p.hk1]
    have heq : x = 4 * (p.k2 / p.k1) * p.e0 / (p.km + p.e0) ^ 2 := by
      dsimp only [x]; field_simp [p.hk1.ne', hkme.ne']
    rw [heq]
    exact div_lt_div_of_pos_right (by nlinarith [p.he0, hkm2]) (sq_pos_of_pos hkme)
  have hx_le_9_25 : x ≤ 9 / 25 := by
    have he0_le : p.e0 ≤ p.km / 10 := by
      rw [p.epsRS_def] at hrs
      rw [div_le_iff₀ p.km_pos] at hrs
      linarith
    have hbound : 4 * p.km * p.e0 / (p.km + p.e0) ^ 2 ≤ 40 / 121 := by
      rw [div_le_iff₀ (sq_pos_of_pos hkme)]
      -- 121 * 4 * km * e0 ≤ 40 * (km + e0)^2 ↔ 40 km^2 - 404 km e0 + 40 e0^2 ≥ 0
      -- since 0 < e0 ≤ km / 10, 40 * 100 e0^2 - 404 * 10 e0^2 + 40 e0^2 = 0!
      nlinarith [p.km_pos, p.he0, he0_le,
        show (0 : ℝ) ≤ (40 * p.km - 4 * p.e0) * (p.km - 10 * p.e0) by
          nlinarith [p.km_pos, p.he0, he0_le]]
    linarith
  have hsqrt_ge : 1 - (5 / 9 : ℝ) * x ≤ Real.sqrt (1 - x) := by
    have hsq_le : (1 - (5 / 9 : ℝ) * x) ^ 2 ≤ 1 - x := by
      have hid : (1 - x) - (1 - (5 / 9 : ℝ) * x) ^ 2 = x * (1 / 9 - (25 / 81) * x) := by ring
      have hfac : 0 ≤ x * (1 / 9 - (25 / 81) * x) :=
        mul_nonneg hx_pos.le (by linarith)
      linarith
    have hlin_nonneg : 0 ≤ 1 - (5 / 9 : ℝ) * x := by linarith
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq hlin_nonneg] at hsqrt_le
  rw [p.deltaStar_def]
  change p.k1 / (2 * p.k2) * (p.km + p.e0) * (1 - Real.sqrt (1 - x)) ≤
    (10 / 9 : ℝ) * (p.e0 / (p.km + p.e0))
  have h1 : 1 - Real.sqrt (1 - x) ≤ (5 / 9 : ℝ) * x := by linarith
  have hpre : 0 < p.k1 / (2 * p.k2) * (p.km + p.e0) :=
    mul_pos (div_pos p.hk1 (by linarith [p.hk2])) hkme
  have hmul := mul_le_mul_of_nonneg_left h1 hpre.le
  have hid : p.k1 / (2 * p.k2) * (p.km + p.e0) * ((5 / 9 : ℝ) * x) =
      (10 / 9 : ℝ) * (p.e0 / (p.km + p.e0)) := by
    dsimp only [x]
    field_simp [p.hk1.ne', p.hk2.ne', hkme.ne']
    ring
  linarith

end PhasePlane

end Kinetics

end Papers.arxiv_2305_12602
