module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06426.FourierBridge
public import Papers.arxiv_2309_06426.NonzeroEnergy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise Enhanced Dissipation for $(U^1, U^3)$ (Proposition 2.2)

Smooth $C^1$ antiderivative majorant proving $\int_0^t p(s)^{-3/4}\,\mathrm{d}s \le 6 |k|^{-3/2}$
(`eq:intp34`) and pointwise enhanced dissipation bounds for the horizontal velocity components
$(U^1, U^3)$ in the moving frame (Proposition 2.2, `prop:enhancedu1u3`, eq. (2.37)).

## Main declarations

* `Papers.«arxiv-2309.06426».rpowThreeQuartersMajorant`,
  `Papers.«arxiv-2309.06426».movingSymbolRpowMajorant`: smooth $C^1$ antiderivative bound
  proving $\int_0^t p(s)^{-3/4}\,\mathrm{d}s \le 6 |k|^{-3/2}$ (`eq:intp34`).
* `Papers.«arxiv-2309.06426».norm_U1_forcing_le`,
  `Papers.«arxiv-2309.06426».norm_U3_forcing_le`: pointwise forcing bounds in terms of
  $(G, \Gamma)$.
* `Papers.«arxiv-2309.06426».prop_enhancedu1u3_U1`,
  `Papers.«arxiv-2309.06426».prop_enhancedu1u3_U3`: pointwise enhanced dissipation bounds for
  $|U^1(t)|$ and $|U^3(t)|$ (Proposition 2.2, `prop:enhancedu1u3`).

## Source correspondence

* Section 2.4 (`eq:U1`–`prop:enhancedu1u3`, eq. (2.37)) of `CZDZ-Linear3DBoussinesq.tex`
  (`arXiv:2309.06426`).

## Formalization notes

* Uses `repairedBetaConst` in `prop_enhancedu1u3_U1`/`prop_enhancedu1u3_U3`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Real

namespace Papers.arxiv_2309_06426

/-! ### Smooth $C^1$ antiderivative bound for $\int_0^t p(s)^{-3/4}\,\mathrm{d}s$ -/

/-- Explicit $C^1$ majorant antiderivative on $\mathbb{R}$ for $(1 + u^2)^{-3/4}$:
$F(u) = u$ for $|u| \le 1$, $F(u) = 3 - 2 u^{-1/2}$ for $u > 1$, and
$F(u) = -3 + 2(-u)^{-1/2}$ for $u < -1$, satisfying $-3 \le F(u) \le 3$ and
$F'(u) \ge (1 + u^2)^{-3/4}$. -/
noncomputable def rpowThreeQuartersMajorant (u : ℝ) : ℝ :=
  if u < -1 then -3 + 2 * (-u) ^ (-(1 / 2 : ℝ))
  else if u ≤ 1 then u
  else 3 - 2 * u ^ (-(1 / 2 : ℝ))

/-- Derivative of `rpowThreeQuartersMajorant`. -/
noncomputable def rpowThreeQuartersMajorantDeriv (u : ℝ) : ℝ :=
  if u < -1 then (-u) ^ (-(3 / 2 : ℝ))
  else if u ≤ 1 then 1
  else u ^ (-(3 / 2 : ℝ))

/-- Global bounds $-3 \le F(u) \le 3$ for `rpowThreeQuartersMajorant`. -/
theorem abs_rpowThreeQuartersMajorant_le_three (u : ℝ) :
    |rpowThreeQuartersMajorant u| ≤ 3 := by
  rw [abs_le]
  unfold rpowThreeQuartersMajorant
  split_ifs with h1 h2
  · have hu : 1 < -u := by linarith
    have hp : 0 ≤ (-u) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hp1 : (-u) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu.le (by norm_num)
    constructor <;> linarith
  · constructor <;> linarith
  · have hu : 1 < u := lt_of_not_ge h2
    have hp : 0 ≤ u ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hp1 : u ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu.le (by norm_num)
    constructor <;> linarith

/-- Everywhere differentiability of `rpowThreeQuartersMajorant`. -/
theorem hasDerivAt_rpowThreeQuartersMajorant (u : ℝ) :
    HasDerivAt rpowThreeQuartersMajorant (rpowThreeQuartersMajorantDeriv u) u := by
  unfold rpowThreeQuartersMajorantDeriv
  by_cases hlt : u < -1
  · simp only [hlt, ↓reduceIte]
    have hev : rpowThreeQuartersMajorant =ᶠ[nhds u]
        fun x : ℝ ↦ -3 + 2 * (-x) ^ (-(1 / 2 : ℝ)) := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      simp [rpowThreeQuartersMajorant, hx]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := (hasDerivAt_id u).neg
    have hneg_ne : -u ≠ 0 := by linarith
    have hrp : HasDerivAt (fun x : ℝ ↦ (-x) ^ (-(1 / 2 : ℝ)))
        ((-u) ^ (-(1 / 2 : ℝ) - 1) * (-(1 / 2 : ℝ)) * (-1)) u := by
      have hd := hneg.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hneg_ne)
      refine hd.congr_deriv ?_
      ring
    convert (hrp.const_mul 2).const_add (-3 : ℝ) using 1
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  · simp only [hlt, ↓reduceIte]
    by_cases hgt : 1 < u
    · have hnle : ¬ u ≤ 1 := not_le.mpr hgt
      simp only [hnle, ↓reduceIte]
      have hev : rpowThreeQuartersMajorant =ᶠ[nhds u]
          fun x : ℝ ↦ 3 - 2 * x ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_gt_nhds hgt] with x hx
        have hx1 : ¬ x < -1 := by linarith
        have hx2 : ¬ x ≤ 1 := not_le.mpr hx
        simp [rpowThreeQuartersMajorant, hx1, hx2]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      have hu_pos : (0 : ℝ) < u := by linarith
      have hrp : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
          (u ^ (-(1 / 2 : ℝ) - 1) * (-(1 / 2 : ℝ))) u := by
        have hd := (hasDerivAt_id u).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (ne_of_gt hu_pos))
        refine hd.congr_deriv ?_
        simp only [id_eq]
        ring
      convert (hrp.const_mul 2).const_sub (3 : ℝ) using 1
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp]
      ring
    · have hle : u ≤ 1 := le_of_not_gt hgt
      simp only [hle, ↓reduceIte]
      have hge : -1 ≤ u := le_of_not_gt hlt
      rcases lt_or_eq_of_le hge with hgt_m1 | rfl
      · rcases lt_or_eq_of_le hle with hlt_1 | rfl
        · have hev : rpowThreeQuartersMajorant =ᶠ[nhds u] id := by
            filter_upwards [eventually_gt_nhds hgt_m1, eventually_lt_nhds hlt_1] with x hx1 hx2
            have hx1' : ¬ x < -1 := not_lt.mpr hx1.le
            simp [rpowThreeQuartersMajorant, hx1', hx2.le]
          exact (hasDerivAt_id u).congr_of_eventuallyEq hev
        · have hleft : HasDerivWithinAt rpowThreeQuartersMajorant 1 (Set.Iic (1 : ℝ)) 1 := by
            have hev : Set.EqOn rpowThreeQuartersMajorant (id : ℝ → ℝ) (Set.Ioo 0 1) := by
              intro x hx
              have hx1' : ¬ x < -1 := by linarith [hx.1]
              simp [rpowThreeQuartersMajorant, hx1', hx.2.le]
            have hval : rpowThreeQuartersMajorant 1 = (id : ℝ → ℝ) 1 := by
              simp [rpowThreeQuartersMajorant]
            have hwithin : HasDerivWithinAt (id : ℝ → ℝ) 1 (Set.Iic (1 : ℝ)) 1 :=
              (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt
            refine hwithin.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
            rw [eventuallyEq_nhdsWithin_iff]
            filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx0 hx1
            rcases lt_or_eq_of_le (Set.mem_Iic.mp hx1) with hlt' | rfl
            · exact hev ⟨hx0, hlt'⟩
            · exact hval
          have hright : HasDerivWithinAt rpowThreeQuartersMajorant 1 (Set.Ici (1 : ℝ)) 1 := by
            have hrp : HasDerivAt (fun x : ℝ ↦ 3 - 2 * x ^ (-(1 / 2 : ℝ))) 1 1 := by
              have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))
                  ((1 : ℝ) ^ (-(1 / 2 : ℝ) - 1) * (-(1 / 2 : ℝ))) 1 := by
                have hd := (hasDerivAt_id (1 : ℝ)).rpow_const (p := -(1 / 2 : ℝ))
                  (Or.inl one_ne_zero)
                refine hd.congr_deriv ?_
                simp only [id_eq]
                ring
              convert (h1.const_mul 2).const_sub (3 : ℝ) using 1
              norm_num
            refine hrp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
            rw [eventuallyEq_nhdsWithin_iff]
            filter_upwards with x hx1
            have hx_ge : 1 ≤ x := Set.mem_Ici.mp hx1
            rcases lt_or_eq_of_le hx_ge with hgt' | rfl
            · have hx1' : ¬ x < -1 := by linarith
              have hx2' : ¬ x ≤ 1 := not_le.mpr hgt'
              simp [rpowThreeQuartersMajorant, hx1', hx2']
            · simp [rpowThreeQuartersMajorant]
              norm_num
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          exact hunion
      · have hleft : HasDerivWithinAt rpowThreeQuartersMajorant 1 (Set.Iic (-1 : ℝ)) (-1) := by
          have hrp : HasDerivAt (fun x : ℝ ↦ -3 + 2 * (-x) ^ (-(1 / 2 : ℝ))) 1 (-1) := by
            have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) (-1) := (hasDerivAt_id (-1 : ℝ)).neg
            have h1 : HasDerivAt (fun x : ℝ ↦ (-x) ^ (-(1 / 2 : ℝ)))
                ((-(-1 : ℝ)) ^ (-(1 / 2 : ℝ) - 1) * (-(1 / 2 : ℝ)) * (-1)) (-1) := by
              have hd := hneg.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
              refine hd.congr_deriv ?_
              ring
            convert (h1.const_mul 2).const_add (-3 : ℝ) using 1
            norm_num
          refine hrp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Iic.mpr le_rfl)
          rw [eventuallyEq_nhdsWithin_iff]
          filter_upwards with x hx1
          have hx_le : x ≤ -1 := Set.mem_Iic.mp hx1
          rcases lt_or_eq_of_le hx_le with hlt' | rfl
          · simp [rpowThreeQuartersMajorant, hlt']
          · simp [rpowThreeQuartersMajorant]
            norm_num
        have hright : HasDerivWithinAt rpowThreeQuartersMajorant 1 (Set.Ici (-1 : ℝ)) (-1) := by
          have hwithin : HasDerivWithinAt (id : ℝ → ℝ) 1 (Set.Ici (-1 : ℝ)) (-1) :=
            (hasDerivAt_id (-1 : ℝ)).hasDerivWithinAt
          refine hwithin.congr_of_eventuallyEq_of_mem ?_ (Set.mem_Ici.mpr le_rfl)
          rw [eventuallyEq_nhdsWithin_iff]
          filter_upwards [eventually_lt_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx0 hx1
          have hx_ge : -1 ≤ x := Set.mem_Ici.mp hx1
          have hx1' : ¬ x < -1 := not_lt.mpr hx_ge
          have hx2' : x ≤ 1 := by linarith
          simp [rpowThreeQuartersMajorant, hx1', hx2']
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
        exact hunion

/-- Lower bound $(1 + u^2)^{-3/4} \le F'(u)$ for all $u \in \mathbb{R}$. -/
theorem rpow_neg_three_quarters_le_majorantDeriv (u : ℝ) :
    (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ rpowThreeQuartersMajorantDeriv u := by
  have h1u : 1 ≤ 1 + u ^ 2 := by linarith [sq_nonneg u]
  unfold rpowThreeQuartersMajorantDeriv
  split_ifs with h1 h2
  · have hu : 1 < -u := by linarith
    have hu2 : (-u) ^ 2 ≤ 1 + u ^ 2 := by nlinarith
    calc
      (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
        ≤ ((-u) ^ 2) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu2 (by norm_num)
      _ = (-u) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
  · exact Real.rpow_le_one_of_one_le_of_nonpos h1u (by norm_num)
  · have hu : 1 < u := lt_of_not_ge h2
    have hu2 : u ^ 2 ≤ 1 + u ^ 2 := by linarith
    calc
      (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
        ≤ (u ^ 2) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu2 (by norm_num)
      _ = u ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num

/-- Scaled $C^1$ antiderivative majorant for $p(s, k, \eta, l)^{-3/4}$ (`eq:intp34`):
$M(s) := |k|^{-3/2} \cdot
\mathrm{rpowThreeQuartersMajorant}\left(\frac{|k|s - \mathrm{sgn}(k)\eta}{|k|}\right)$. -/
noncomputable def movingSymbolRpowMajorant (s : ℝ) (k : ℤ) (η : ℝ) : ℝ :=
  |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
    rpowThreeQuartersMajorant ((|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) / |(k : ℝ)|)

/-- Derivative of `movingSymbolRpowMajorant` at $s$. -/
theorem hasDerivAt_movingSymbolRpowMajorant (s : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ movingSymbolRpowMajorant τ k η)
      (|(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
        rpowThreeQuartersMajorantDeriv
          ((|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) / |(k : ℝ)|)) s := by
  have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hk_ne : |(k : ℝ)| ≠ 0 := ne_of_gt hk_abs
  have hu : HasDerivAt
      (fun τ : ℝ ↦ (|(k : ℝ)| * τ - (if 0 ≤ k then η else -η)) / |(k : ℝ)|) 1 s := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ |(k : ℝ)| * τ - (if 0 ≤ k then η else -η))
        (|(k : ℝ)| * 1) s :=
      ((hasDerivAt_id s).const_mul |(k : ℝ)|).sub_const _
    convert h1.div_const |(k : ℝ)| using 1
    field_simp [hk_ne]
  have hcomp := (hasDerivAt_rpowThreeQuartersMajorant _).comp s hu
  simpa [movingSymbolRpowMajorant, mul_one] using hcomp.const_mul (|(k : ℝ)| ^ (-(3 / 2 : ℝ)))

/-- Pointwise dominance $p(s, k, \eta, l)^{-3/4} \le M'(s)$ for $k \neq 0$. -/
theorem movingSymbol_rpow_neg_three_quarters_le_deriv (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (η : ℝ) (l : ℤ) :
    (movingSymbol s k η l) ^ (-(3 / 4 : ℝ)) ≤
      |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
        rpowThreeQuartersMajorantDeriv
          ((|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) / |(k : ℝ)|) := by
  have hk_abs : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hk_ne : |(k : ℝ)| ≠ 0 := ne_of_gt hk_abs
  set u : ℝ := (|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) / |(k : ℝ)|
  have hu_sq : |(k : ℝ)| ^ 2 * (1 + u ^ 2) ≤ movingSymbol s k η l := by
    have hdiff : |(k : ℝ)| * u = |(k : ℝ)| * s - (if 0 ≤ k then η else -η) := by
      dsimp only [u]
      field_simp [hk_ne]
    have hsq_eq : (|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) ^ 2 = (η - (k : ℝ) * s) ^ 2 := by
      by_cases hkn : 0 ≤ k
      · have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn
        simp only [hkn, ↓reduceIte, abs_of_nonneg hk0]
        ring
      · have hk0 : (k : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_not_ge hkn)
        simp only [hkn, ↓reduceIte, abs_of_neg hk0]
        ring
    have hmul : |(k : ℝ)| ^ 2 * (1 + u ^ 2) = |(k : ℝ)| ^ 2 + (|(k : ℝ)| * u) ^ 2 := by ring
    rw [hmul, hdiff, hsq_eq, sq_abs]
    rw [movingSymbol_def]
    linarith [sq_nonneg (l : ℝ)]
  calc
    (movingSymbol s k η l) ^ (-(3 / 4 : ℝ))
      ≤ (|(k : ℝ)| ^ 2 * (1 + u ^ 2)) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hu_sq (by norm_num)
    _ = (|(k : ℝ)| ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_abs.le]
        norm_num
    _ ≤ |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * rpowThreeQuartersMajorantDeriv u := by
        gcongr
        exact rpow_neg_three_quarters_le_majorantDeriv u

/-- Total increment bound $M(t) - M(0) \le 6 |k|^{-3/2}$ (`eq:intp34`, line 382). -/
theorem movingSymbolRpowMajorant_sub_le (t : ℝ) (k : ℤ) (η : ℝ) :
    movingSymbolRpowMajorant t k η - movingSymbolRpowMajorant 0 k η ≤
      6 * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) := by
  unfold movingSymbolRpowMajorant
  have h1 := (abs_le.mp (abs_rpowThreeQuartersMajorant_le_three
    ((|(k : ℝ)| * t - (if 0 ≤ k then η else -η)) / |(k : ℝ)|))).2
  have h0 := (abs_le.mp (abs_rpowThreeQuartersMajorant_le_three
    ((|(k : ℝ)| * 0 - (if 0 ≤ k then η else -η)) / |(k : ℝ)|))).1
  have hdiff : rpowThreeQuartersMajorant ((|(k : ℝ)| * t - (if 0 ≤ k then η else -η)) / |(k : ℝ)|) -
      rpowThreeQuartersMajorant ((|(k : ℝ)| * 0 - (if 0 ≤ k then η else -η)) / |(k : ℝ)|) ≤ 6 := by
    linarith
  calc
    |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
        rpowThreeQuartersMajorant ((|(k : ℝ)| * t - (if 0 ≤ k then η else -η)) / |(k : ℝ)|) -
      |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
        rpowThreeQuartersMajorant ((|(k : ℝ)| * 0 - (if 0 ≤ k then η else -η)) / |(k : ℝ)|)
      = |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
          (rpowThreeQuartersMajorant
              ((|(k : ℝ)| * t - (if 0 ≤ k then η else -η)) / |(k : ℝ)|) -
            rpowThreeQuartersMajorant
              ((|(k : ℝ)| * 0 - (if 0 ≤ k then η else -η)) / |(k : ℝ)|)) := by ring
    _ ≤ |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * 6 := by gcongr
    _ = 6 * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) := by ring

/-! ### Proposition 2.2: Enhanced dissipation for $U^1$ and $U^3$ -/

/-- Pointwise forcing bound on $U^1$ in terms of $(G, \Gamma)$ (`eq:U1` & line 362):
$\|p^{-1} Q + 2k^2 p^{-2} Q + \beta k(\eta - kt) p^{-1} \Theta\| \le
(3 + \beta) |k,l|^{1/2} p^{-3/4} \sqrt{\|G\|^2 + \|\Gamma\|^2}$. -/
theorem norm_U1_forcing_le {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ)
    (Q Θ : ℝ → ℂ) (t : ℝ) :
    ‖((movingSymbol t k η l)⁻¹ : ℂ) * Q t +
        2 * (k : ℂ) ^ 2 * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t +
        (β : ℂ) * (k : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖ ≤
      (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
        Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hG_norm : ‖Q t‖ =
      (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
        ‖symG k η l Q t‖ := by
    rw [symG_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (horizNorm k l) ^ (1 / 2 : ℝ) * (horizNorm k l) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hkl, add_neg_cancel, Real.rpow_zero]
    have h2 : (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
        (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
    calc
      ‖Q t‖ = 1 * 1 * ‖Q t‖ := by ring
      _ = ((horizNorm k l) ^ (1 / 2 : ℝ) * (horizNorm k l) ^ (-(1 / 2 : ℝ))) *
            ((movingSymbol t k η l) ^ (1 / 4 : ℝ) *
              (movingSymbol t k η l) ^ (-(1 / 4 : ℝ))) * ‖Q t‖ := by rw [h1, h2]
      _ = (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
            ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
              ‖Q t‖) := by ring
  have hΓ_norm : ‖Θ t‖ =
      (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
        ‖symGamma k η l Θ t‖ := by
    rw [symGamma_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (horizNorm k l) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hkl, neg_add_cancel, Real.rpow_zero]
    have h2 : (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
        (movingSymbol t k η l) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
    calc
      ‖Θ t‖ = 1 * 1 * ‖Θ t‖ := by ring
      _ = ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (horizNorm k l) ^ (1 / 2 : ℝ)) *
            ((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
              (movingSymbol t k η l) ^ (1 / 4 : ℝ)) * ‖Θ t‖ := by rw [h1, h2]
      _ = (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
            ((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
              ‖Θ t‖) := by ring
  have hG_le_s : ‖symG k η l Q t‖ ≤
      Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    calc
      ‖symG k η l Q t‖ = Real.sqrt (‖symG k η l Q t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖symGamma k η l Θ t‖])
  have hΓ_le_s : ‖symGamma k η l Θ t‖ ≤
      Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    calc
      ‖symGamma k η l Θ t‖ = Real.sqrt (‖symGamma k η l Θ t‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖symG k η l Q t‖])
  have hk_le_p : (k : ℝ) ^ 2 ≤ movingSymbol t k η l := by
    rw [movingSymbol_def]
    linarith [sq_nonneg (η - (k : ℝ) * t), sq_nonneg (l : ℝ)]
  have hterm12 :
      ‖((movingSymbol t k η l)⁻¹ : ℂ) * Q t +
          2 * (k : ℂ) ^ 2 * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t‖ ≤
        3 * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    have hfac :
        ((movingSymbol t k η l)⁻¹ : ℂ) * Q t +
            2 * (k : ℂ) ^ 2 * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t =
          (((movingSymbol t k η l)⁻¹ + 2 * (k : ℝ) ^ 2 * (movingSymbol t k η l ^ 2)⁻¹ : ℝ) : ℂ) *
            Q t := by
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hG_norm]
    have hcoeff : (movingSymbol t k η l)⁻¹ + 2 * (k : ℝ) ^ 2 * (movingSymbol t k η l ^ 2)⁻¹ ≤
        3 * (movingSymbol t k η l)⁻¹ := by
      have h1 : 2 * (k : ℝ) ^ 2 * (movingSymbol t k η l ^ 2)⁻¹ ≤
          2 * movingSymbol t k η l * (movingSymbol t k η l ^ 2)⁻¹ := by gcongr
      have h2 : 2 * movingSymbol t k η l * (movingSymbol t k η l ^ 2)⁻¹ =
          2 * (movingSymbol t k η l)⁻¹ := by
        field_simp [ne_of_gt hp]
      linarith
    have hp_rpow : (movingSymbol t k η l)⁻¹ * (movingSymbol t k η l) ^ (1 / 4 : ℝ) =
        (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hp]
      norm_num
    calc
      ((movingSymbol t k η l)⁻¹ + 2 * (k : ℝ) ^ 2 * (movingSymbol t k η l ^ 2)⁻¹) *
          ((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
            ‖symG k η l Q t‖)
        ≤ (3 * (movingSymbol t k η l)⁻¹) *
            ((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
              Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2)) := by
          gcongr
      _ = 3 * (horizNorm k l) ^ (1 / 2 : ℝ) *
            ((movingSymbol t k η l)⁻¹ * (movingSymbol t k η l) ^ (1 / 4 : ℝ)) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by ring
      _ = 3 * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by rw [hp_rpow]
  have hterm3 :
      ‖(β : ℂ) * (k : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖ ≤
        β * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    have hfac :
        (β : ℂ) * (k : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
            ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t =
          ((β * (k : ℝ) * (η - (k : ℝ) * t) * (movingSymbol t k η l)⁻¹ : ℝ) : ℂ) * Θ t := by
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, hΓ_norm]
    have habs_coeff : |β * (k : ℝ) * (η - (k : ℝ) * t) * (movingSymbol t k η l)⁻¹| ≤
        β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (inv_pos.mpr hp)]
      have hderiv := abs_movingSymbolDeriv_le t k η l
      rw [movingSymbolDeriv_def] at hderiv
      have hkη : |(k : ℝ)| * |η - (k : ℝ) * t| ≤
          horizNorm k l * Real.sqrt (movingSymbol t k η l) := by
        have h1 : |-2 * (k : ℝ) * (η - (k : ℝ) * t)| = 2 * (|(k : ℝ)| * |η - (k : ℝ) * t|) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        linarith
      have hsqrt_inv : Real.sqrt (movingSymbol t k η l) * (movingSymbol t k η l)⁻¹ =
          (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hp]
        norm_num
      calc
        β * |(k : ℝ)| * |η - (k : ℝ) * t| * (movingSymbol t k η l)⁻¹
          = β * (|(k : ℝ)| * |η - (k : ℝ) * t|) * (movingSymbol t k η l)⁻¹ := by ring
        _ ≤ β * (horizNorm k l * Real.sqrt (movingSymbol t k η l)) *
              (movingSymbol t k η l)⁻¹ := by gcongr
        _ = β * horizNorm k l *
              (Real.sqrt (movingSymbol t k η l) * (movingSymbol t k η l)⁻¹) := by ring
        _ = β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by rw [hsqrt_inv]
    have hkl_rpow : horizNorm k l * (horizNorm k l) ^ (-(1 / 2 : ℝ)) =
        (horizNorm k l) ^ (1 / 2 : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one (horizNorm k l)]
      rw [← Real.rpow_add hkl]
      norm_num
    have hp_rpow : (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
        (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) =
        (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hp]
      norm_num
    calc
      |β * (k : ℝ) * (η - (k : ℝ) * t) * (movingSymbol t k η l)⁻¹| *
          ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
            ‖symGamma k η l Θ t‖)
        ≤ (β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ))) *
            ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
              Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2)) := by
          gcongr
      _ = β * (horizNorm k l * (horizNorm k l) ^ (-(1 / 2 : ℝ))) *
            ((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
              (movingSymbol t k η l) ^ (-(1 / 4 : ℝ))) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by ring
      _ = β * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
          rw [hkl_rpow, hp_rpow]
  calc
    ‖((movingSymbol t k η l)⁻¹ : ℂ) * Q t +
        2 * (k : ℂ) ^ 2 * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t +
        (β : ℂ) * (k : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖
      ≤ ‖((movingSymbol t k η l)⁻¹ : ℂ) * Q t +
          2 * (k : ℂ) ^ 2 * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t‖ +
        ‖(β : ℂ) * (k : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖ := norm_add_le _ _
    _ ≤ 3 * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) +
        β * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) :=
        add_le_add hterm12 hterm3
    _ = (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by ring

/-- Pointwise forcing bound on $U^3$ in terms of $(G, \Gamma)$ (`eq:U3` & line 363):
$\|2kl p^{-2} Q + \beta l(\eta - kt) p^{-1} \Theta\| \le
(3 + \beta) |k,l|^{1/2} p^{-3/4} \sqrt{\|G\|^2 + \|\Gamma\|^2}$. -/
theorem norm_U3_forcing_le {β : ℝ} (hβ : 0 < β) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ)
    (Q Θ : ℝ → ℂ) (t : ℝ) :
    ‖2 * (k : ℂ) * (l : ℂ) * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t +
        (β : ℂ) * (l : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖ ≤
      (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
        Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hG_norm : ‖Q t‖ =
      (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
        ‖symG k η l Q t‖ := by
    rw [symG_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (horizNorm k l) ^ (1 / 2 : ℝ) * (horizNorm k l) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hkl, add_neg_cancel, Real.rpow_zero]
    have h2 : (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
        (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
    calc
      ‖Q t‖ = 1 * 1 * ‖Q t‖ := by ring
      _ = ((horizNorm k l) ^ (1 / 2 : ℝ) * (horizNorm k l) ^ (-(1 / 2 : ℝ))) *
            ((movingSymbol t k η l) ^ (1 / 4 : ℝ) *
              (movingSymbol t k η l) ^ (-(1 / 4 : ℝ))) * ‖Q t‖ := by rw [h1, h2]
      _ = (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
            ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
              ‖Q t‖) := by ring
  have hΓ_norm : ‖Θ t‖ =
      (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
        ‖symGamma k η l Θ t‖ := by
    rw [symGamma_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (horizNorm k l) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hkl, neg_add_cancel, Real.rpow_zero]
    have h2 : (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
        (movingSymbol t k η l) ^ (1 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
    calc
      ‖Θ t‖ = 1 * 1 * ‖Θ t‖ := by ring
      _ = ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (horizNorm k l) ^ (1 / 2 : ℝ)) *
            ((movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
              (movingSymbol t k η l) ^ (1 / 4 : ℝ)) * ‖Θ t‖ := by rw [h1, h2]
      _ = (horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
            ((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
              ‖Θ t‖) := by ring
  have hG_le_s : ‖symG k η l Q t‖ ≤
      Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    calc
      ‖symG k η l Q t‖ = Real.sqrt (‖symG k η l Q t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖symGamma k η l Θ t‖])
  have hΓ_le_s : ‖symGamma k η l Θ t‖ ≤
      Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    calc
      ‖symGamma k η l Θ t‖ = Real.sqrt (‖symGamma k η l Θ t‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖symG k η l Q t‖])
  have h2kl_le_p : 2 * |(k : ℝ)| * |(l : ℝ)| ≤ movingSymbol t k η l := by
    rw [movingSymbol_def]
    nlinarith [sq_nonneg (|(k : ℝ)| - |(l : ℝ)|), sq_abs (k : ℝ), sq_abs (l : ℝ),
      sq_nonneg (η - (k : ℝ) * t)]
  have hterm1 :
      ‖2 * (k : ℂ) * (l : ℂ) * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t‖ ≤
        3 * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    have hfac :
        2 * (k : ℂ) * (l : ℂ) * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t =
          ((2 * (k : ℝ) * (l : ℝ) * (movingSymbol t k η l ^ 2)⁻¹ : ℝ) : ℂ) * Q t := by
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, hG_norm]
    have habs : |2 * (k : ℝ) * (l : ℝ) * (movingSymbol t k η l ^ 2)⁻¹| ≤
        3 * (movingSymbol t k η l)⁻¹ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hp))]
      have h1 : 2 * |(k : ℝ)| * |(l : ℝ)| * (movingSymbol t k η l ^ 2)⁻¹ ≤
          movingSymbol t k η l * (movingSymbol t k η l ^ 2)⁻¹ := by gcongr
      have h2 : movingSymbol t k η l * (movingSymbol t k η l ^ 2)⁻¹ =
          (movingSymbol t k η l)⁻¹ := by
        field_simp [ne_of_gt hp]
      linarith [inv_pos.mpr hp]
    have hp_rpow : (movingSymbol t k η l)⁻¹ * (movingSymbol t k η l) ^ (1 / 4 : ℝ) =
        (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hp]
      norm_num
    calc
      |2 * (k : ℝ) * (l : ℝ) * (movingSymbol t k η l ^ 2)⁻¹| *
          ((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
            ‖symG k η l Q t‖)
        ≤ (3 * (movingSymbol t k η l)⁻¹) *
            ((horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (1 / 4 : ℝ) *
              Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2)) := by
          gcongr
      _ = 3 * (horizNorm k l) ^ (1 / 2 : ℝ) *
            ((movingSymbol t k η l)⁻¹ * (movingSymbol t k η l) ^ (1 / 4 : ℝ)) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by ring
      _ = 3 * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by rw [hp_rpow]
  have hterm2 :
      ‖(β : ℂ) * (l : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖ ≤
        β * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
    have hfac :
        (β : ℂ) * (l : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
            ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t =
          ((β * (l : ℝ) * (η - (k : ℝ) * t) * (movingSymbol t k η l)⁻¹ : ℝ) : ℂ) * Θ t := by
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, hΓ_norm]
    have habs_coeff : |β * (l : ℝ) * (η - (k : ℝ) * t) * (movingSymbol t k η l)⁻¹| ≤
        β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hβ, abs_of_pos (inv_pos.mpr hp)]
      have hl : |(l : ℝ)| ≤ horizNorm k l := by
        rw [horizNorm_def, horizNormSq_def, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ)])
      have hη : |η - (k : ℝ) * t| ≤ Real.sqrt (movingSymbol t k η l) := by
        rw [movingSymbol_def, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k : ℝ), sq_nonneg (l : ℝ)])
      have hsqrt_inv : Real.sqrt (movingSymbol t k η l) * (movingSymbol t k η l)⁻¹ =
          (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hp]
        norm_num
      calc
        β * |(l : ℝ)| * |η - (k : ℝ) * t| * (movingSymbol t k η l)⁻¹
          = β * (|(l : ℝ)| * |η - (k : ℝ) * t|) * (movingSymbol t k η l)⁻¹ := by ring
        _ ≤ β * (horizNorm k l * Real.sqrt (movingSymbol t k η l)) *
              (movingSymbol t k η l)⁻¹ := by gcongr
        _ = β * horizNorm k l *
              (Real.sqrt (movingSymbol t k η l) * (movingSymbol t k η l)⁻¹) := by ring
        _ = β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by rw [hsqrt_inv]
    have hkl_rpow : horizNorm k l * (horizNorm k l) ^ (-(1 / 2 : ℝ)) =
        (horizNorm k l) ^ (1 / 2 : ℝ) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one (horizNorm k l)]
      rw [← Real.rpow_add hkl]
      norm_num
    have hp_rpow : (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
        (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) =
        (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add hp]
      norm_num
    calc
      |β * (l : ℝ) * (η - (k : ℝ) * t) * (movingSymbol t k η l)⁻¹| *
          ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
            ‖symGamma k η l Θ t‖)
        ≤ (β * horizNorm k l * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ))) *
            ((horizNorm k l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (-(1 / 4 : ℝ)) *
              Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2)) := by
          gcongr
      _ = β * (horizNorm k l * (horizNorm k l) ^ (-(1 / 2 : ℝ))) *
            ((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
              (movingSymbol t k η l) ^ (-(1 / 4 : ℝ))) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by ring
      _ = β * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by
          rw [hkl_rpow, hp_rpow]
  calc
    ‖2 * (k : ℂ) * (l : ℂ) * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t +
        (β : ℂ) * (l : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖
      ≤ ‖2 * (k : ℂ) * (l : ℂ) * ((movingSymbol t k η l ^ 2)⁻¹ : ℂ) * Q t‖ +
        ‖(β : ℂ) * (l : ℂ) * ((η - (k : ℝ) * t : ℝ) : ℂ) *
          ((movingSymbol t k η l)⁻¹ : ℂ) * Θ t‖ := norm_add_le _ _
    _ ≤ 3 * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) +
        β * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) :=
        add_le_add hterm1 hterm2
    _ = (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2) := by ring

/-- Integrated Duhamel estimate for any curve $U : \mathbb{R} \to \mathbb{C}$ satisfying
$\partial_t U + \nu p U = R(t)$ with $\|R(t)\| \le (3 + \beta)|k,l|^{1/2} p^{-3/4}
\sqrt{\|G(t)\|^2 + \|\Gamma(t)\|^2}$. -/
theorem norm_horizontal_mode_le {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U Q Θ : ℝ → ℂ}
    (hQ : ∀ t : ℝ, 0 ≤ t → HasDerivAt Q
      ((β : ℂ) * (horizNormSq k l : ℂ) * Θ t - (ν : ℂ) * (movingSymbol t k η l : ℂ) * Q t) t)
    (hΘ : ∀ t : ℝ, 0 ≤ t → HasDerivAt Θ
      (-(β : ℂ) * ((movingSymbol t k η l)⁻¹ : ℂ) * Q t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) * Θ t) t)
    {R : ℝ → ℂ}
    (hU : ∀ t : ℝ, 0 ≤ t → HasDerivAt U
      (-(ν : ℂ) * (movingSymbol t k η l : ℂ) * U t + R t) t)
    (hR : ∀ t : ℝ, 0 ≤ t → ‖R t‖ ≤
      (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol t k η l) ^ (-(3 / 4 : ℝ)) *
        Real.sqrt (‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U t‖ ≤
      Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
        (‖U 0‖ +
          6 * repairedBetaConst β * (3 + β) *
            (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) := by
  have hβ_pos : 0 < β := by linarith
  have h2β1 : 0 < 2 * β - 1 := by linarith
  have h2βp1 : 0 < 2 * β + 1 := by linarith
  have hlam_pos : 0 < enhancedRate β ν κ := enhancedRate_pos hβ hν hκ hratio
  have hC_nonneg : 0 ≤ repairedBetaConst β := Real.sqrt_nonneg _
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  let P : ℝ → ℝ := fun s ↦ movingSymbolIntegral s k η l
  let α_rate : ℝ := (2 * β / (2 * β + 1)) * enhancedRate β ν κ
  have hα_pos : 0 < α_rate := by positivity
  have hν_sub_α : 0 < ν - α_rate := by
    have hlam_le_ν : enhancedRate β ν κ ≤ ν := by
      rw [enhancedRate_def]
      have hmin_le : min ν κ ≤ ν := min_le_left ν κ
      have hfac_lt : 1 - 1 / (4 * β) - 1 / (4 * β) * (max ν κ / min ν κ) < 1 := by
        have : 0 < 1 / (4 * β) := by positivity
        have : 0 ≤ 1 / (4 * β) * (max ν κ / min ν κ) := by positivity
        linarith
      nlinarith [lt_min hν hκ]
    have hfrac_lt : 2 * β / (2 * β + 1) < 1 := (div_lt_one h2βp1).mpr (by linarith)
    nlinarith
  let S0 : ℝ := Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)
  let K0 : ℝ := Real.exp ((ν - α_rate) * P t) *
    (repairedBetaConst β * (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * S0)
  have hK0_nonneg : 0 ≤ K0 := by positivity
  let W : ℝ → ℂ := fun s ↦ ((Real.exp (ν * P s) : ℝ) : ℂ) * U s
  let B : ℝ → ℝ := fun s ↦
    ‖U 0‖ + K0 * (movingSymbolRpowMajorant s k η - movingSymbolRpowMajorant 0 k η)
  have hW_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt W (((Real.exp (ν * P s) : ℝ) : ℂ) * R s) s := by
    intro s hs
    have hP_d : HasDerivAt P (movingSymbol s k η l) s := hasDerivAt_movingSymbolIntegral s k η l
    have hexp_d : HasDerivAt (fun τ : ℝ ↦ ((Real.exp (ν * P τ) : ℝ) : ℂ))
        (((Real.exp (ν * P s) * (ν * movingSymbol s k η l) : ℝ) : ℂ)) s := by
      refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        ((hP_d.const_mul ν).exp)).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply]
    refine (hexp_d.fun_mul (hU s hs.1)).congr_deriv ?_
    push_cast
    ring
  have hB_deriv : ∀ s : ℝ,
      HasDerivAt B
        (K0 * (|(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
          rpowThreeQuartersMajorantDeriv
            ((|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) / |(k : ℝ)|))) s := by
    intro s
    exact ((hasDerivAt_movingSymbolRpowMajorant s hk η).sub_const _).const_mul K0 |>.const_add _
  have hnorm_le : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖((Real.exp (ν * P s) : ℝ) : ℂ) * R s‖ ≤
        K0 * (|(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
          rpowThreeQuartersMajorantDeriv
            ((|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) / |(k : ℝ)|)) := by
    intro s hs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hE_le := pointwiseEnergy_le_integral hβ hν hκ hratio hk hQ hΘ hs.1
    obtain ⟨hlow_s, _⟩ := pointwiseEnergy_coercive hβ hk η l (symG k η l Q) (symGamma k η l Θ) s
    obtain ⟨_, hhigh_0⟩ := pointwiseEnergy_coercive hβ hk η l (symG k η l Q) (symGamma k η l Θ) 0
    have hE0_nonneg : 0 ≤ pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) 0 :=
      pointwiseEnergy_nonneg hβ hk η l (symG k η l Q) (symGamma k η l Θ) 0
    have hGΓ_sq : ‖symG k η l Q s‖ ^ 2 + ‖symGamma k η l Θ s‖ ^ 2 ≤
        (repairedBetaConst β * Real.exp (-α_rate * P s) * S0) ^ 2 := by
      have hnorm_s : ‖symG k η l Q s‖ ^ 2 + ‖symGamma k η l Θ s‖ ^ 2 ≤
          (4 * β / (2 * β - 1)) * pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) s := by
        have hcoeff : (1 / 2 : ℝ) * (1 - 1 / (2 * β)) = (2 * β - 1) / (4 * β) := by
          field_simp [ne_of_gt hβ_pos]
          ring
        rw [hcoeff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hlow_s
        rw [div_mul_eq_mul_div, le_div_iff₀ h2β1]
        linarith
      have hC_sq : repairedBetaConst β ^ 2 =
          (2 * β + 1) / (2 * β - 1) * Real.exp (2 / (2 * β - 1)) := by
        rw [repairedBetaConst_def, Real.sq_sqrt (by positivity)]
      have hS0_sq : S0 ^ 2 = ‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hexp_sq : Real.exp (-α_rate * P s) ^ 2 =
          Real.exp (-(4 * β / (2 * β + 1)) * enhancedRate β ν κ * P s) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [α_rate]
        ring
      rw [mul_pow, mul_pow, hC_sq, hexp_sq, hS0_sq]
      calc
        ‖symG k η l Q s‖ ^ 2 + ‖symGamma k η l Θ s‖ ^ 2
          ≤ (4 * β / (2 * β - 1)) *
              pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) s := hnorm_s
        _ ≤ (4 * β / (2 * β - 1)) *
              (Real.exp (2 / (2 * β - 1)) *
                Real.exp (-(4 * β / (2 * β + 1)) * enhancedRate β ν κ * P s) *
                pointwiseEnergy β k η l (symG k η l Q) (symGamma k η l Θ) 0) := by
            gcongr
        _ ≤ (4 * β / (2 * β - 1)) *
              (Real.exp (2 / (2 * β - 1)) *
                Real.exp (-(4 * β / (2 * β + 1)) * enhancedRate β ν κ * P s) *
                ((1 / 2 : ℝ) * (1 + 1 / (2 * β)) *
                  (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2))) := by
            gcongr
        _ = (2 * β + 1) / (2 * β - 1) * Real.exp (2 / (2 * β - 1)) *
              Real.exp (-(4 * β / (2 * β + 1)) * enhancedRate β ν κ * P s) *
              (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by
            field_simp [ne_of_gt hβ_pos, ne_of_gt h2β1]
            ring
    have hGΓ : Real.sqrt (‖symG k η l Q s‖ ^ 2 + ‖symGamma k η l Θ s‖ ^ 2) ≤
        repairedBetaConst β * Real.exp (-α_rate * P s) * S0 :=
      (Real.sqrt_le_sqrt hGΓ_sq).trans
        (le_of_eq (Real.sqrt_sq (by positivity :
          0 ≤ repairedBetaConst β * Real.exp (-α_rate * P s) * S0)))
    have hP_mono : P s ≤ P t := movingSymbolIntegral_mono hs.2.le k η l
    have hexp_mono : Real.exp (ν * P s) * Real.exp (-α_rate * P s) ≤
        Real.exp ((ν - α_rate) * P t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : ν * P s + -α_rate * P s = (ν - α_rate) * P s := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hP_mono hν_sub_α.le
    have hmaj := movingSymbol_rpow_neg_three_quarters_le_deriv s hk η l
    have hkl_nonneg : 0 ≤ horizNorm k l := hkl.le
    have hp_s_nonneg : 0 ≤ movingSymbol s k η l := (movingSymbol_pos_of_ne_zero s hk η l).le
    calc
      Real.exp (ν * P s) * ‖R s‖
        ≤ Real.exp (ν * P s) *
            ((3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol s k η l) ^ (-(3 / 4 : ℝ)) *
              Real.sqrt (‖symG k η l Q s‖ ^ 2 + ‖symGamma k η l Θ s‖ ^ 2)) := by
          gcongr
          exact hR s hs.1
      _ ≤ Real.exp (ν * P s) *
            ((3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * (movingSymbol s k η l) ^ (-(3 / 4 : ℝ)) *
              (repairedBetaConst β * Real.exp (-α_rate * P s) * S0)) := by gcongr
      _ = (Real.exp (ν * P s) * Real.exp (-α_rate * P s)) *
            (repairedBetaConst β * (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * S0) *
            (movingSymbol s k η l) ^ (-(3 / 4 : ℝ)) := by ring
      _ ≤ Real.exp ((ν - α_rate) * P t) *
            (repairedBetaConst β * (3 + β) * (horizNorm k l) ^ (1 / 2 : ℝ) * S0) *
            (|(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
              rpowThreeQuartersMajorantDeriv
                ((|(k : ℝ)| * s - (if 0 ≤ k then η else -η)) / |(k : ℝ)|)) := by gcongr
  have hW_cont : ContinuousOn W (Set.Icc (0 : ℝ) t) :=
    fun s hs ↦ (hW_deriv s hs).continuousAt.continuousWithinAt
  have hW_right : ∀ s ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt W (((Real.exp (ν * P s) : ℝ) : ℂ) * R s) (Set.Ici s) s :=
    fun s hs ↦ (hW_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
  have hW0_le : ‖W 0‖ ≤ B 0 := by
    simp [W, B, P]
  have hWt_bound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    hW_cont hW_right hW0_le hB_deriv hnorm_le (Set.right_mem_Icc.mpr ht)
  have hB_diff : B t ≤ ‖U 0‖ + K0 * (6 * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by
    dsimp only [B]
    have hsub := movingSymbolRpowMajorant_sub_le t k η
    nlinarith
  have hWt : ‖W t‖ = Real.exp (ν * P t) * ‖U t‖ := by
    simp only [W, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hWt_le : Real.exp (ν * P t) * ‖U t‖ ≤
      ‖U 0‖ + K0 * (6 * |(k : ℝ)| ^ (-(3 / 2 : ℝ))) := by
    linarith [hWt, hWt_bound, hB_diff]
  have hPt_nonneg : 0 ≤ P t := le_trans (by positivity) (movingSymbolIntegral_ge ht k η l)
  have hexp_ν_le_α : Real.exp (-ν * P t) ≤ Real.exp (-α_rate * P t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hexp_α : Real.exp (-α_rate * P t) ≤
      Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) := by
    apply Real.exp_le_exp.mpr
    have hPt : (1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3 ≤ P t := movingSymbolIntegral_ge ht k η l
    have hrate_ge : 1 / 2 ≤ 2 * β / (2 * β + 1) := by
      rw [div_le_div_iff₀ (by norm_num) h2βp1]
      linarith
    have h1 : (1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3 ≤
        α_rate * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3) := by
      dsimp only [α_rate]
      calc
        (1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3
          = (1 / 2 : ℝ) * (enhancedRate β ν κ * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3)) := by ring
        _ ≤ (2 * β / (2 * β + 1)) *
              (enhancedRate β ν κ * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3)) := by gcongr
        _ = (2 * β / (2 * β + 1)) * enhancedRate β ν κ *
              ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3) := by ring
    have h2 : α_rate * ((1 / 12 : ℝ) * (k : ℝ) ^ 2 * t ^ 3) ≤ α_rate * P t := by gcongr
    linarith
  have hprod_exp : Real.exp (-ν * P t) * Real.exp ((ν - α_rate) * P t) =
      Real.exp (-α_rate * P t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    ‖U t‖ = Real.exp (-ν * P t) * (Real.exp (ν * P t) * ‖U t‖) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-ν * P t) * (‖U 0‖ + K0 * (6 * |(k : ℝ)| ^ (-(3 / 2 : ℝ)))) := by
        gcongr
    _ = Real.exp (-ν * P t) * ‖U 0‖ +
          (Real.exp (-ν * P t) * Real.exp ((ν - α_rate) * P t)) *
            (6 * repairedBetaConst β * (3 + β) *
              (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * S0) := by
        dsimp only [K0]
        ring
    _ ≤ Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) * ‖U 0‖ +
          Real.exp (-α_rate * P t) *
            (6 * repairedBetaConst β * (3 + β) *
              (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * S0) := by
        rw [hprod_exp]
        have h1 : Real.exp (-ν * P t) * ‖U 0‖ ≤
            Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) * ‖U 0‖ := by
          have : Real.exp (-ν * P t) ≤
              Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) :=
            hexp_ν_le_α.trans hexp_α
          gcongr
        linarith
    _ ≤ Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
          (‖U 0‖ +
            6 * repairedBetaConst β * (3 + β) *
              (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * S0) := by
        have h3 : Real.exp (-α_rate * P t) *
            (6 * repairedBetaConst β * (3 + β) *
              (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * S0) ≤
            Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
              (6 * repairedBetaConst β * (3 + β) *
                (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) * S0) := by gcongr
        linarith

/-- Proposition 2.2 (`prop:enhancedu1u3`, eq. (2.37)) for $U^1$: pointwise enhanced dissipation
of $|U^1(t)|$ for $k \neq 0$ and $t \ge 0$. -/
theorem prop_enhancedu1u3_U1 {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U1 t‖ ≤
      Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
        (‖U1 0‖ +
          6 * repairedBetaConst β * (3 + β) *
            (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) :=
  norm_horizontal_mode_le hβ hν hκ hratio hk hsol.2.1 hsol.2.2.1
    (fun s hs ↦ (hsol.2.2.2.1 s hs).congr_deriv (by ring))
    (fun s _ ↦ norm_U1_forcing_le (by linarith) hk η l Q Θ s) ht

/-- Proposition 2.2 (`prop:enhancedu1u3`, eq. (2.37)) for $U^3$: pointwise enhanced dissipation
of $|U^3(t)|$ for $k \neq 0$ and $t \ge 0$. -/
theorem prop_enhancedu1u3_U3 {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U3 t‖ ≤
      Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
        (‖U3 0‖ +
          6 * repairedBetaConst β * (3 + β) *
            (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) :=
  norm_horizontal_mode_le hβ hν hκ hratio hk hsol.2.1 hsol.2.2.1
    (fun s hs ↦ (hsol.2.2.2.2 s hs).congr_deriv (by ring))
    (fun s _ ↦ norm_U3_forcing_le (by linarith) hk η l Q Θ s) ht

end Papers.arxiv_2309_06426
