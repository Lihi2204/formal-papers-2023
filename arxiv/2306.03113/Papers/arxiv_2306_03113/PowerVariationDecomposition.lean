module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman R. Goswami, "Generalizing the
   Concept of Bounded Variation", arXiv:2306.03113 (v1), https://arxiv.org/abs/2306.03113.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.03113/README.md.
-/

public import Papers.arxiv_2306_03113.ApproxMonotone
public import Papers.arxiv_2306_03113.PowerVariationDefs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Modulus of $r$-Variation and Generalized Jordan Decomposition (`arXiv:2306.03113v1`, Section 3)

This module formalizes the $r$-variation modulus $\Phi$, its subadditivity and Hölder
regularity properties (`Prp 99`, `Prp phi`, `Prp 000`), and the generalized Jordan
decomposition theorem (`Thm 233`) of Section 3 of Angshuman R. Goswami,
*Generalizing the Concept of Bounded Variation* (`arXiv:2306.03113v1`).

## Main Results

* `Papers.«arxiv-2306.03113».rVarModulus`: the $r$-variation modulus
  $\Phi(u) := \sup_{x,\,x+u \in [a,b]} (\max({}^r v_f(x+u) - {}^r v_f(x), 0))^{1/r}$,
  agreeing with $({}^r v_f(x+u) - {}^r v_f(x))^{1/r}$ for all $u \ge 0$.
* `Papers.«arxiv-2306.03113».prp_phi`: subadditivity of `rVarModulus r f a b` on `[0, b - a]`
  for `1 ≤ r` and `HasFinitePVariationOn r f (Set.Icc a b)`.
* `Papers.«arxiv-2306.03113».prp_000`: $\Phi$-Hölder continuity of `f` on `[a, b]` for
  `1 ≤ r` and `HasFinitePVariationOn r f (Set.Icc a b)`.
* `Papers.«arxiv-2306.03113».thm_233_le_one`, `Papers.«arxiv-2306.03113».thm_233_one_iff`,
  `Papers.«arxiv-2306.03113».thm_233_gt_one`: generalized Jordan decomposition for
  `0 < r ≤ 1`, characterization at `r = 1`, and monotone majorant approximation for `1 < r`.
* `Papers.«arxiv-2306.03113».not_thm_233_converse_lt_one`,
  `Papers.«arxiv-2306.03113».not_thm_233_converse_gt_one`: failure of the converse of
  `Thm 233` for `r ∈ (0, 1)` and `r > 1`.
* `Papers.«arxiv-2306.03113».prp_99`: sufficient condition for finite $r$-variation via a
  $\Phi$-Hölder bound whose $r$-th power $\Phi^r$ is superadditive.
-/

public section

namespace Papers.arxiv_2306_03113

open Set Filter PaperLib

/-! ### Auxiliary power and telescoping inequalities -/

private lemma add_rpow_le_rpow_add_of_one_le {r a b : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hinv_nn : 0 ≤ 1 / r := by positivity
  have hinv_le : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr
  have har : 0 ≤ a ^ r := Real.rpow_nonneg ha r
  have hbr : 0 ≤ b ^ r := Real.rpow_nonneg hb r
  have hsub := Real.rpow_add_le_add_rpow har hbr hinv_nn hinv_le
  rw [← Real.rpow_mul ha, mul_one_div_cancel hr_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hb, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hsub
  calc
    a ^ r + b ^ r = ((a ^ r + b ^ r) ^ (1 / r)) ^ r := by
      rw [← Real.rpow_mul (add_nonneg har hbr), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
    _ ≤ (a + b) ^ r :=
      Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg har hbr) _) hsub hr_pos.le

private lemma fin_sum_sub_telescope {n : ℕ} (g : Fin (n + 2) → ℝ) :
    ∑ i : Fin (n + 1), (g i.succ - g i.castSucc) = g (Fin.last (n + 1)) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hsum : (∑ i : Fin (n + 1),
          (g (Fin.castSucc i).succ - g (Fin.castSucc i).castSucc)) =
          g (Fin.last (n + 1)).castSucc - g 0 := by
        simpa using ih (fun k : Fin (n + 2) ↦ g k.castSucc)
      rw [hsum]
      have hlast : (Fin.last (n + 1) : Fin (n + 2)).succ = Fin.last (n + 2) := rfl
      rw [hlast]
      ring

/-! ### The $r$-variation modulus (`Prp phi` and `Prp 000`) -/

/-- The $r$-variation modulus
`Φ(u) := sup_{x, x+u ∈ [a, b]} (max (rVarFun r f a (x + u) - rVarFun r f a x) 0) ^ (1 / r)`,
which agrees with `(rVarFun r f a (x + u) - rVarFun r f a x) ^ (1 / r)` for all `u ≥ 0`. -/
noncomputable def rVarModulus (r : ℝ) (f : ℝ → ℝ) (a b u : ℝ) : ℝ :=
  sSup { t : ℝ | ∃ x ∈ Icc a b, x + u ∈ Icc a b ∧
    t = (max (rVarFun r f a (x + u) - rVarFun r f a x) 0) ^ (1 / r) }

/-- Definitional equality for `rVarModulus`. -/
theorem rVarModulus_def (r : ℝ) (f : ℝ → ℝ) (a b u : ℝ) :
    rVarModulus r f a b u =
      sSup { t : ℝ | ∃ x ∈ Icc a b, x + u ∈ Icc a b ∧
        t = (max (rVarFun r f a (x + u) - rVarFun r f a x) 0) ^ (1 / r) } := by rfl

private lemma rVarModulus_bddAbove {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b u : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) :
    BddAbove { t : ℝ | ∃ x ∈ Icc a b, x + u ∈ Icc a b ∧
      t = (max (rVarFun r f a (x + u) - rVarFun r f a x) 0) ^ (1 / r) } := by
  refine ⟨(ePVariationOn r f (Icc a b)).toReal ^ (1 / r), ?_⟩
  rintro _ ⟨x, _, hxu, rfl⟩
  have hle : max (rVarFun r f a (x + u) - rVarFun r f a x) 0 ≤
      (ePVariationOn r f (Icc a b)).toReal := by
    refine max_le ?_ ENNReal.toReal_nonneg
    have h1 : rVarFun r f a (x + u) ≤ (ePVariationOn r f (Icc a b)).toReal := by
      rw [rVarFun_def]
      exact ENNReal.toReal_mono (hasFinitePVariationOn_iff.mp hf)
        (ePVariationOn.mono f (Icc_subset_Icc_right hxu.2))
    linarith [rVarFun_nonneg r f a x]
  exact Real.rpow_le_rpow (le_max_right _ _) hle (by positivity)

/-- `rVarModulus` is always nonnegative. -/
theorem rVarModulus_nonneg (r : ℝ) (f : ℝ → ℝ) (a b u : ℝ) :
    0 ≤ rVarModulus r f a b u :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact Real.rpow_nonneg (le_max_right _ _) _)

/-- At `u = 0`, `rVarModulus` vanishes for `0 < r` and `a ≤ b`. -/
@[simp, grind =]
theorem rVarModulus_zero {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    rVarModulus r f a b 0 = 0 := by
  have hset :
      { t : ℝ | ∃ x ∈ Icc a b, x + 0 ∈ Icc a b ∧
        t = (max (rVarFun r f a (x + 0) - rVarFun r f a x) 0) ^ (1 / r) } = {0} := by
    ext t
    simp only [mem_ofPred_eq, add_zero, sub_self, max_self, mem_singleton_iff]
    constructor
    · rintro ⟨_, _, _, rfl⟩
      exact Real.zero_rpow (by positivity)
    · rintro rfl
      exact ⟨a, left_mem_Icc.mpr hab, left_mem_Icc.mpr hab, (Real.zero_rpow (by positivity)).symm⟩
  rw [rVarModulus_def, hset, csSup_singleton]

/-- Every valid shift `x, x + u ∈ [a, b]` with `0 ≤ u` bounds `rVarModulus r f a b u` from below. -/
theorem rpow_rVarFun_sub_le_rVarModulus {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} {a b x u : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) (hx : x ∈ Icc a b) (hxu : x + u ∈ Icc a b)
    (hu : 0 ≤ u) :
    (rVarFun r f a (x + u) - rVarFun r f a x) ^ (1 / r) ≤ rVarModulus r f a b u := by
  have hnn : 0 ≤ rVarFun r f a (x + u) - rVarFun r f a x :=
    sub_nonneg.mpr (prp_91 hr hf hx hxu (by linarith))
  have hmax : max (rVarFun r f a (x + u) - rVarFun r f a x) 0 =
      rVarFun r f a (x + u) - rVarFun r f a x := max_eq_left hnn
  rw [← hmax]
  exact le_csSup (rVarModulus_bddAbove hr hf) ⟨x, hx, hxu, rfl⟩

/-- `Prp phi`: for `1 ≤ r` and `HasFinitePVariationOn r f (Set.Icc a b)`, the $r$-variation
modulus `rVarModulus r f a b` is subadditive on `[0, b - a]`. -/
theorem prp_phi {r : ℝ} (hr : 1 ≤ r) {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) :
    Function.IsSuperadditiveOn (-rVarModulus r f a b) (Icc 0 (b - a)) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hinv_nn : 0 ≤ 1 / r := by positivity
  have hinv_le : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr
  have hmono := prp_91 hr_pos hf
  rw [isSuperadditiveOn_neg_iff]
  intro u hu v hv huv
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hne :
      { t : ℝ | ∃ x ∈ Icc a b, x + (u + v) ∈ Icc a b ∧
        t = (max (rVarFun r f a (x + (u + v)) - rVarFun r f a x) 0) ^ (1 / r) }.Nonempty := by
    refine ⟨(max (rVarFun r f a (a + (u + v)) - rVarFun r f a a) 0) ^ (1 / r), a, ?_, ?_, rfl⟩
    · exact ⟨le_rfl, by linarith [huv.1, huv.2]⟩
    · exact ⟨by linarith [huv.1], by linarith [huv.2]⟩
  obtain ⟨_, ⟨x, hx, hxuv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
  rw [← rVarModulus_def] at hlt
  have hxu : x + u ∈ Icc a b := ⟨by linarith [hx.1, hu.1], by linarith [hxuv.2, hv.1]⟩
  have h1_nn : 0 ≤ rVarFun r f a (x + (u + v)) - rVarFun r f a (x + u) :=
    sub_nonneg.mpr (hmono hxu hxuv (by linarith [hv.1]))
  have h2_nn : 0 ≤ rVarFun r f a (x + u) - rVarFun r f a x :=
    sub_nonneg.mpr (hmono hx hxu (by linarith [hu.1]))
  have htot_nn : 0 ≤ rVarFun r f a (x + (u + v)) - rVarFun r f a x := by linarith
  rw [max_eq_left htot_nn] at hlt
  have hsplit :
      rVarFun r f a (x + (u + v)) - rVarFun r f a x =
        (rVarFun r f a (x + (u + v)) - rVarFun r f a (x + u)) +
          (rVarFun r f a (x + u) - rVarFun r f a x) := by ring
  have hsub := Real.rpow_add_le_add_rpow h1_nn h2_nn hinv_nn hinv_le
  rw [← hsplit] at hsub
  have hb1 :
      (rVarFun r f a (x + (u + v)) - rVarFun r f a (x + u)) ^ (1 / r) ≤
        rVarModulus r f a b v := by
    have heq : x + (u + v) = (x + u) + v := by ring
    rw [heq]
    exact rpow_rVarFun_sub_le_rVarModulus hr_pos hf hxu (heq ▸ hxuv) hv.1
  have hb2 :
      (rVarFun r f a (x + u) - rVarFun r f a x) ^ (1 / r) ≤
        rVarModulus r f a b u :=
    rpow_rVarFun_sub_le_rVarModulus hr_pos hf hx hxu hu.1
  linarith

/-- `Prp 000`: for `1 ≤ r` and `HasFinitePVariationOn r f (Set.Icc a b)`, `f` is
`rVarModulus r f a b`-Hölder on `[a, b]`. -/
theorem prp_000 {r : ℝ} (hr : 1 ≤ r) {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) :
    Function.IsPhiHolderOn (rVarModulus r f a b) (Icc a b) f := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [isPhiHolderOn_iff_le (rVarModulus_nonneg r f a b 0)]
  intro x hx y hy hxy
  have hpow := abs_sub_rpow_le_rVarFun_sub hr_pos hf hx hy hxy
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hpow
    (by positivity : 0 ≤ 1 / r)
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hrpow
  have hxy_eq : x + (y - x) = y := add_sub_cancel x y
  have hmod := rpow_rVarFun_sub_le_rVarModulus hr_pos hf hx (hxy_eq.symm ▸ hy) (sub_nonneg.mpr hxy)
  rw [hxy_eq] at hmod
  have habs := hrpow.trans hmod
  have h1 : f x - f y ≤ rVarModulus r f a b (y - x) := by
    rw [← neg_sub (f y) (f x)]
    exact (neg_le_abs _).trans habs
  have h2 : f y - f x ≤ rVarModulus r f a b (y - x) := (le_abs_self _).trans habs
  exact ⟨by linarith, by linarith⟩

/-! ### Generalized Jordan decomposition (`Thm 233`) and failure of its converse -/

/-- `Thm 233` (first part, `0 < r ≤ 1`): every function of finite $r$-variation on `[a, b]`
decomposes as `f = g - h` where `g(x) = rVarFun r f a x ^ (1 / r)` and
`h(x) = rVarFun r f a x ^ (1 / r) - f x` are both monotone on `[a, b]`. -/
theorem thm_233_le_one {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {f : ℝ → ℝ} {a b : ℝ}
    (hf : HasFinitePVariationOn r f (Icc a b)) :
    let g : ℝ → ℝ := fun x ↦ rVarFun r f a x ^ (1 / r)
    let h : ℝ → ℝ := fun x ↦ rVarFun r f a x ^ (1 / r) - f x
    MonotoneOn g (Icc a b) ∧ MonotoneOn h (Icc a b) ∧ ∀ x, f x = g x - h x := by
  intro g h
  have hinv_ge : 1 ≤ 1 / r := (one_le_div hr).mpr hr1
  have hmono := prp_91 hr hf
  have hg : MonotoneOn g (Icc a b) := fun x hx y hy hxy ↦
    Real.rpow_le_rpow (rVarFun_nonneg r f a x) (hmono hx hy hxy) (by positivity)
  have hh : MonotoneOn h (Icc a b) := by
    intro x hx y hy hxy
    have hpow := abs_sub_rpow_le_rVarFun_sub hr hf hx hy hxy
    have hdiff_nn : 0 ≤ rVarFun r f a y - rVarFun r f a x := sub_nonneg.mpr (hmono hx hy hxy)
    have h1 : f y - f x ≤ (rVarFun r f a y - rVarFun r f a x) ^ (1 / r) := by
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hpow
        (by positivity : 0 ≤ 1 / r)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one] at hrp
      exact (le_abs_self _).trans hrp
    have h2 :
        (rVarFun r f a y - rVarFun r f a x) ^ (1 / r) + rVarFun r f a x ^ (1 / r) ≤
          rVarFun r f a y ^ (1 / r) := by
      have hsup := add_rpow_le_rpow_add_of_one_le hinv_ge hdiff_nn (rVarFun_nonneg r f a x)
      rwa [sub_add_cancel] at hsup
    dsimp only [h]
    linarith
  exact ⟨hg, hh, fun x ↦ by simp [g, h]⟩

/-- `Thm 233` (`r = 1` characterization): on `[a, b]`, `f` has finite $1$-variation if and
only if it agrees on `[a, b]` with the difference of two functions monotone on `[a, b]`. -/
theorem thm_233_one_iff {f : ℝ → ℝ} {a b : ℝ} :
    HasFinitePVariationOn 1 f (Icc a b) ↔
      ∃ g h : ℝ → ℝ, MonotoneOn g (Icc a b) ∧ MonotoneOn h (Icc a b) ∧
        ∀ x ∈ Icc a b, f x = g x - h x := by
  constructor
  · intro hf
    rcases thm_233_le_one zero_lt_one le_rfl hf with ⟨hg, hh, hfg⟩
    exact ⟨_, _, hg, hh, fun x _ ↦ hfg x⟩
  · rintro ⟨g, h, hg, hh, hfg⟩
    rcases le_or_gt b a with hba | hab
    · rcases hba.eq_or_lt with rfl | hlt
      · have hsub : (Icc b b).Subsingleton := by
          intro x hx y hy; rw [Icc_self, mem_singleton_iff] at hx hy; rw [hx, hy]
        rw [hasFinitePVariationOn_iff, ePVariationOn_subsingleton zero_lt_one f hsub]
        exact ENNReal.zero_ne_top
      · rw [hasFinitePVariationOn_iff, Icc_eq_empty_of_lt hlt, ePVariationOn_empty]
        exact ENNReal.zero_ne_top
    refine (hasFinitePVariationOn_Icc_iff_bddAbove zero_lt_one f hab).mpr ?_
    refine ⟨(g b - g a) + (h b - h a), ?_⟩
    rintro _ ⟨P, rfl⟩
    rw [partitionPVariation_def]
    calc
      ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| ^ (1 : ℝ) ≤
          ∑ i : Fin (P.n + 1),
            ((g (P.pts i.succ) - g (P.pts i.castSucc)) +
              (h (P.pts i.succ) - h (P.pts i.castSucc))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.rpow_one, hfg _ (P.pts_mem_Icc i.succ), hfg _ (P.pts_mem_Icc i.castSucc)]
        have hg_nn : 0 ≤ g (P.pts i.succ) - g (P.pts i.castSucc) :=
          sub_nonneg.mpr (hg (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
            (P.pts_castSucc_le_succ i))
        have hh_nn : 0 ≤ h (P.pts i.succ) - h (P.pts i.castSucc) :=
          sub_nonneg.mpr (hh (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
            (P.pts_castSucc_le_succ i))
        rw [show (g (P.pts i.succ) - h (P.pts i.succ)) -
            (g (P.pts i.castSucc) - h (P.pts i.castSucc)) =
            (g (P.pts i.succ) - g (P.pts i.castSucc)) -
              (h (P.pts i.succ) - h (P.pts i.castSucc)) by ring]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hg_nn, abs_of_nonneg hh_nn])
      _ = (g b - g a) + (h b - h a) := by
        rw [Finset.sum_add_distrib, fin_sum_sub_telescope (fun k ↦ g (P.pts k)),
          fin_sum_sub_telescope (fun k ↦ h (P.pts k)), P.last_eq, P.fst_eq]

/-- `Thm 233` (second part, `1 < r`): if `0 < b`, `f` has finite $r$-variation on `[0, b]`, and
`Φ := rVarModulus r f 0 b` is concave on `[0, b]`, then there exists a monotone majorant
`g` of `f` on `[0, b]` satisfying `Φ(x) ≤ g(x) - f(x) ≤ 2 * Φ(x / 2)`. -/
theorem thm_233_gt_one {r : ℝ} (hr : 1 < r) {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : HasFinitePVariationOn r f (Icc 0 b))
    (hconc : ConcaveOn ℝ (Icc 0 b) (rVarModulus r f 0 b)) :
    ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 b) ∧
      ∀ x ∈ Icc 0 b,
        rVarModulus r f 0 b x ≤ g x - f x ∧
          g x - f x ≤ 2 * rVarModulus r f 0 b (x / 2) := by
  have hphi_sub_neg : Function.IsSuperadditiveOn (-rVarModulus r f 0 b) (Icc 0 (b - 0)) :=
    prp_phi hr.le hf
  rw [sub_zero] at hphi_sub_neg
  have hphi_sub := (isSuperadditiveOn_neg_iff (rVarModulus r f 0 b) (Icc 0 b)).mp hphi_sub_neg
  have hphi_nn : ∀ u ∈ Icc 0 b, 0 ≤ rVarModulus r f 0 b u := fun u _ ↦
    rVarModulus_nonneg r f 0 b u
  have hf_phi : Function.IsPhiMonotoneOn (rVarModulus r f 0 b) (Icc 0 b) f :=
    (Function.isPhiHolderOn_iff_isPhiMonotoneOn_and_neg
      (rVarModulus_nonneg r f 0 b 0)).mp (prp_000 hr.le hf) |>.1
  obtain ⟨g, hg, hbound⟩ := thm_777_converse_Icc hb.le le_rfl hphi_nn hphi_sub hconc hf_phi
  exact ⟨g, hg, fun x hx ↦ ⟨(hbound x hx).2.1, (hbound x hx).2.2⟩⟩

/-- The converse of `Thm 233` fails for `0 < r < 1`: the identity function is monotone on
`[0, 1]` (hence a difference of two monotone functions) yet does not have finite $r$-variation. -/
theorem not_thm_233_converse_lt_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    MonotoneOn id (Icc (0 : ℝ) 1) ∧ ¬ HasFinitePVariationOn r id (Icc (0 : ℝ) 1) := by
  refine ⟨fun _ _ _ _ hxy ↦ hxy, fun hfin ↦ ?_⟩
  obtain ⟨M, hM⟩ := (hasFinitePVariationOn_Icc_iff_bddAbove hr id zero_lt_one).mp hfin
  have hex : ∃ N : ℕ, 1 ≤ N ∧ max M 0 < (N : ℝ) ^ (1 - r) := by
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    obtain ⟨B, hB⟩ := eventually_atTop.mp (tendsto_atTop.mp (tendsto_rpow_atTop hpos) (max M 0 + 1))
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 1)
    have hN1 : 1 ≤ N := by exact_mod_cast (le_max_right B 1).trans hN.le
    have hBN : B ≤ (N : ℝ) := (le_max_left B 1).trans hN.le
    exact ⟨N, hN1, by linarith [hB (N : ℝ) hBN]⟩
  obtain ⟨N, hN1, hNgt⟩ := hex
  set n : ℕ := N - 1
  have hn_eq : n + 1 = N := Nat.sub_add_cancel hN1
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  let P : Partition 0 1 := {
    n := n
    pts := fun i ↦ (i.val : ℝ) / ((n + 1 : ℕ) : ℝ)
    strictMono := by
      intro i j hij
      exact div_lt_div_of_pos_right (by exact_mod_cast hij) hn_pos
    fst_eq := by simp
    last_eq := by
      simp only [Fin.val_last]
      exact div_self hn_pos.ne'
  }
  have hsum : partitionPVariation r id P = ((n + 1 : ℕ) : ℝ) ^ (1 - r) := by
    rw [partitionPVariation_def]
    have hterm : ∀ i : Fin (n + 1),
        |id (P.pts i.succ) - id (P.pts i.castSucc)| ^ r =
          (1 / ((n + 1 : ℕ) : ℝ)) ^ r := by
      intro i
      simp only [id_eq, P, Fin.val_succ, Fin.val_castSucc]
      have hdiff :
          (((i.val + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) - (i.val : ℝ) / ((n + 1 : ℕ) : ℝ) =
            1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hdiff, abs_of_pos (one_div_pos.mpr hn_pos)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_one_add' hn_pos.le (by linarith [sub_pos.mpr hr1] : 1 + -r ≠ 0)]
    ring_nf
  have hle : partitionPVariation r id P ≤ M := hM ⟨P, rfl⟩
  rw [hsum, hn_eq] at hle
  linarith [le_max_left M 0]

/-- The converse of `Thm 233` fails for `1 < r`: on `[0, 1]`, an oscillating function `f`
sandwiched between `-2 * Φ (x / 2)` and `-Φ x` for the concave subadditive error function
`Φ(x) = x ^ (1 / (2 * r))` admits the monotone majorant `g = 0` with
`Φ(x) ≤ g(x) - f(x) ≤ 2 * Φ(x / 2)`, yet `f` fails to have finite $r$-variation on `[0, 1]`. -/
theorem not_thm_233_converse_gt_one {r : ℝ} (hr : 1 < r) :
    ∃ f : ℝ → ℝ,
      let Φ : ℝ → ℝ := fun x ↦ x ^ (1 / (2 * r))
      let g : ℝ → ℝ := fun _ ↦ 0
      Function.IsSuperadditiveOn (-Φ) (Icc (0 : ℝ) 1) ∧
        ConcaveOn ℝ (Icc (0 : ℝ) 1) Φ ∧
        MonotoneOn g (Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, Φ x ≤ g x - f x ∧ g x - f x ≤ 2 * Φ (x / 2)) ∧
        ¬ HasFinitePVariationOn r f (Icc (0 : ℝ) 1) := by
  classical
  let Φ : ℝ → ℝ := fun x ↦ x ^ (1 / (2 * r))
  let g : ℝ → ℝ := fun _ ↦ 0
  let f : ℝ → ℝ := fun x ↦
    if ∃ m : ℕ, 1 ≤ m ∧ x = 1 / ((2 * m : ℕ) : ℝ) then -2 * Φ (x / 2) else -Φ x
  refine ⟨f, ?_⟩
  dsimp only
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hp_pos : 0 < 1 / (2 * r) := by positivity
  have hp_lt1 : 1 / (2 * r) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hsub_raw : ∀ ⦃u : ℝ⦄, u ∈ Icc (0 : ℝ) 1 → ∀ ⦃v : ℝ⦄, v ∈ Icc (0 : ℝ) 1 →
      u + v ∈ Icc (0 : ℝ) 1 → Φ (u + v) ≤ Φ u + Φ v := fun _ hu _ hv _ ↦
    Real.rpow_add_le_add_rpow hu.1 hv.1 hp_pos.le hp_lt1.le
  have hsub : Function.IsSuperadditiveOn (-Φ) (Icc (0 : ℝ) 1) :=
    (isSuperadditiveOn_neg_iff Φ (Icc 0 1)).mpr hsub_raw
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) 1) Φ :=
    (Real.concaveOn_rpow hp_pos.le hp_lt1.le).subset (fun _ hx ↦ hx.1) (convex_Icc 0 1)
  have hg : MonotoneOn g (Icc (0 : ℝ) 1) := fun _ _ _ _ _ ↦ le_rfl
  have happr : ∀ x ∈ Icc (0 : ℝ) 1, Φ x ≤ g x - f x ∧ g x - f x ≤ 2 * Φ (x / 2) := by
    intro x hx
    have hx2 : x / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hΦ_le : Φ x ≤ 2 * Φ (x / 2) := by
      have h2 : Φ x = Φ (x / 2 + x / 2) := by congr 1; ring
      have h3 := hsub_raw hx2 hx2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← h2] at h3
      linarith
    dsimp only [f, g]
    split_ifs
    · have hgf : 0 - -2 * Φ (x / 2) = 2 * Φ (x / 2) := by ring
      rw [hgf]
      exact ⟨hΦ_le, le_rfl⟩
    · have hgf : 0 - -Φ x = Φ x := by ring
      rw [hgf]
      exact ⟨le_rfl, hΦ_le⟩
  refine ⟨hsub, hconc, hg, happr, fun hfin ↦ ?_⟩
  obtain ⟨M, hM⟩ := (hasFinitePVariationOn_Icc_iff_bddAbove hr_pos f zero_lt_one).mp hfin
  have hf_even : ∀ m : ℕ, 1 ≤ m →
      f (1 / ((2 * m : ℕ) : ℝ)) =
        -(2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    have hcond : ∃ k : ℕ, 1 ≤ k ∧ 1 / ((2 * m : ℕ) : ℝ) = 1 / ((2 * k : ℕ) : ℝ) := ⟨m, hm, rfl⟩
    dsimp only [f, Φ]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim), div_div, one_div,
      Real.inv_rpow (by positivity),
      Real.mul_rpow hm_pos.le (by norm_num), mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg hm_pos.le,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2) 1 (1 / (2 * r)), Real.rpow_one]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
    ring
  have hf_odd : ∀ m : ℕ, 1 ≤ m →
      f (1 / ((2 * m + 1 : ℕ) : ℝ)) = -(((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r)))) := by
    intro m hm
    have hm1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
    have hnot_cond : ¬ ∃ k : ℕ, 1 ≤ k ∧ 1 / ((2 * m + 1 : ℕ) : ℝ) = 1 / ((2 * k : ℕ) : ℝ) := by
      rintro ⟨k, hk, heq⟩
      have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      have hcast : ((2 * m + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
        rw [one_div, one_div, inv_inj] at heq
        exact heq
      have hnat : 2 * m + 1 = 2 * k := by exact_mod_cast hcast
      omega
    dsimp only [f, Φ]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot_cond h).elim), one_div, Real.inv_rpow hm1_pos.le,
      ← Real.rpow_neg hm1_pos.le]
  set c : ℝ := ((2 : ℝ) ^ (1 - 1 / (2 * r)) - 1) ^ r * ((2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹
  have hc_pos : 0 < c := by
    have h2gt : 1 < (2 : ℝ) ^ (1 - 1 / (2 * r)) :=
      Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp_lt1)
    exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr h2gt) r)
      (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))
  have hnot : ¬ Summable (fun m : ℕ ↦ ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
    rw [Real.summable_nat_rpow_inv]
    norm_num
  have htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹)
      atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun m ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _)) |>.mp hnot
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp htend (max M 0 / c + 3))
  set N : ℕ := max N₀ 2
  let pts : Fin (2 * N + 2) → ℝ := fun i ↦
    if i.val = 0 then 0 else if i.val = 2 * N + 1 then 1
    else 1 / ((2 * N + 2 - i.val : ℕ) : ℝ)
  have hpts_mono : StrictMono pts := by
    intro i j hij
    have hj_le : j.val ≤ 2 * N + 1 := Nat.lt_succ_iff.mp j.isLt
    have hij_val : i.val < j.val := hij
    have hj0 : j.val ≠ 0 := by omega
    have hiN : i.val ≠ 2 * N + 1 := by omega
    dsimp only [pts]
    simp only [hj0, hiN, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      by_cases hjN : j.val = 2 * N + 1
      · simp only [hjN, ↓reduceIte]; exact zero_lt_one
      · simp only [hjN, ↓reduceIte]
        have hpos : (0 : ℝ) < ((2 * N + 2 - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * N + 2 - j.val)
        exact div_pos zero_lt_one hpos
    · simp only [hi0, ↓reduceIte]
      by_cases hjN : j.val = 2 * N + 1
      · simp only [hjN, ↓reduceIte]
        have hpos : (0 : ℝ) < ((2 * N + 2 - i.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * N + 2 - i.val)
        have hgt : (1 : ℝ) < ((2 * N + 2 - i.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 < 2 * N + 2 - i.val)
        exact (div_lt_one hpos).mpr hgt
      · simp only [hjN, ↓reduceIte]
        have hpos : (0 : ℝ) < ((2 * N + 2 - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < 2 * N + 2 - j.val)
        have hlt : ((2 * N + 2 - j.val : ℕ) : ℝ) < ((2 * N + 2 - i.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * N + 2 - j.val < 2 * N + 2 - i.val)
        exact one_div_lt_one_div_of_lt hpos hlt
  let P : Partition 0 1 := {
    n := 2 * N
    pts := pts
    strictMono := hpts_mono
    fst_eq := by simp [pts]
    last_eq := by simp [pts]
  }
  have hP_ge :
      c * ∑ m ∈ Finset.Ico 1 (N + 1), ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
        partitionPVariation r f P := by
    rw [partitionPVariation_def, Finset.sum_fin_eq_sum_range, Finset.mul_sum]
    have hreindex :
        ∑ m ∈ Finset.Ico 1 (N + 1), c * ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
          ∑ idx ∈ Finset.Ico 1 (2 * N),
            if hidx : idx < 2 * N + 1 then
              |f (P.pts (⟨idx, hidx⟩ : Fin (2 * N + 1)).succ) -
                f (P.pts (⟨idx, hidx⟩ : Fin (2 * N + 1)).castSucc)| ^ r
            else 0 := by
      let term : ℕ → ℝ := fun idx ↦
        if hidx : idx < 2 * N + 1 then
          |f (P.pts (⟨idx, hidx⟩ : Fin (2 * N + 1)).succ) -
            f (P.pts (⟨idx, hidx⟩ : Fin (2 * N + 1)).castSucc)| ^ r
        else 0
      have heq_sum :
          ∑ m ∈ Finset.Ico 1 (N + 1),
            |f (1 / ((2 * m : ℕ) : ℝ)) - f (1 / ((2 * m + 1 : ℕ) : ℝ))| ^ r =
            ∑ m ∈ Finset.Ico 1 (N + 1), term (2 * N + 1 - 2 * m) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        set idx : ℕ := 2 * N + 1 - 2 * m
        have hidx_lt : idx < 2 * N + 1 := by omega
        have hidx0 : idx ≠ 0 := by omega
        have hidxN : idx ≠ 2 * N + 1 := by omega
        have hidx1_N : idx + 1 ≠ 2 * N + 1 := by omega
        have hsub0 : 2 * N + 2 - idx = 2 * m + 1 := by omega
        have hsub1 : 2 * N + 2 - (idx + 1) = 2 * m := by omega
        have hpts_cs : P.pts (⟨idx, hidx_lt⟩ : Fin (2 * N + 1)).castSucc =
            1 / ((2 * m + 1 : ℕ) : ℝ) := by
          dsimp [P, pts]
          simp only [hidx0, hidxN, ↓reduceIte, hsub0]
        have hpts_su : P.pts (⟨idx, hidx_lt⟩ : Fin (2 * N + 1)).succ =
            1 / ((2 * m : ℕ) : ℝ) := by
          dsimp [P, pts]
          simp only [hidx1_N, ↓reduceIte, hsub1]
        dsimp only [term]
        simp only [hidx_lt, ↓reduceDIte]
        rw [hpts_cs, hpts_su]
      have hsub_inj :
          ∑ m ∈ Finset.Ico 1 (N + 1), term (2 * N + 1 - 2 * m) ≤
            ∑ idx ∈ Finset.Ico 1 (2 * N), term idx := by
        have hmap :
            ∑ idx ∈ (Finset.Ico 1 (N + 1)).image (fun m ↦ 2 * N + 1 - 2 * m), term idx =
              ∑ m ∈ Finset.Ico 1 (N + 1), term (2 * N + 1 - 2 * m) := by
          refine Finset.sum_image ?_
          intro m₁ hm₁ m₂ hm₂ heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
          omega
        rw [← hmap]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun idx hidx ↦ ?_) fun _ _ _ ↦ by
          dsimp only [term]
          split_ifs
          · exact Real.rpow_nonneg (abs_nonneg _) _
          · exact le_rfl
        rw [Finset.mem_image] at hidx
        obtain ⟨m, hm, rfl⟩ := hidx
        rw [Finset.mem_Ico] at hm ⊢
        omega
      refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (heq_sum.trans_le hsub_inj)
      rw [Finset.mem_Ico] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
      have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < 2 * m + 1)
      rw [hf_even m hm.1, hf_odd m hm.1]
      have hle_pow :
          ((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r))) ≤ ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) := by
        rw [Real.rpow_neg h2m1_pos.le, Real.rpow_neg h2m_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2m_pos _)
          (Real.rpow_le_rpow h2m_pos.le (by exact_mod_cast Nat.le_succ (2 * m)) hp_pos.le)
      have h2gt : 1 < (2 : ℝ) ^ (1 - 1 / (2 * r)) :=
        Real.one_lt_rpow (by norm_num) (sub_pos.mpr hp_lt1)
      have hdiff_ge :
          ((2 : ℝ) ^ (1 - 1 / (2 * r)) - 1) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) ≤
            |-(2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) -
              -(((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r))))| := by
        have hpos_val :
            0 ≤ (2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) -
              ((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r))) := by
          nlinarith [Real.rpow_pos_of_pos h2m_pos (-(1 / (2 * r)))]
        have habs_eq :
            |-(2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) -
              -(((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r))))| =
              (2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) -
                ((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r))) := by
          have hneg :
              -(2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) -
                -(((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r)))) =
                -((2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) -
                  ((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r)))) := by ring
          rw [hneg, abs_neg, abs_of_nonneg hpos_val]
        rw [habs_eq]
        linarith
      have hpow_ge := Real.rpow_le_rpow
        (mul_nonneg (sub_nonneg.mpr h2gt.le) (Real.rpow_nonneg h2m_pos.le _))
        hdiff_ge hr_pos.le
      calc
        c * ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ =
            (((2 : ℝ) ^ (1 - 1 / (2 * r)) - 1) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r)))) ^ r := by
          dsimp only [c]
          rw [Real.mul_rpow (sub_nonneg.mpr h2gt.le) (Real.rpow_nonneg h2m_pos.le _),
            ← Real.rpow_mul h2m_pos.le,
            show -(1 / (2 * r)) * r = -((1 : ℝ) / 2) by field_simp [hr_pos.ne'],
            Real.rpow_neg h2m_pos.le, Nat.cast_mul, Nat.cast_ofNat,
            Real.mul_rpow (by norm_num) hm_pos.le, mul_inv, ← mul_assoc]
        _ ≤ |-(2 : ℝ) ^ (1 - 1 / (2 * r)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / (2 * r))) -
              -(((2 * m + 1 : ℕ) : ℝ) ^ (-(1 / (2 * r))))| ^ r := hpow_ge
    refine hreindex.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun idx hidx ↦ ?_) fun _ _ _ ↦ by
      split_ifs
      · exact Real.rpow_nonneg (abs_nonneg _) _
      · exact le_rfl)
    rw [Finset.mem_Ico] at hidx
    rw [Finset.mem_range]
    change idx < 2 * N + 1
    omega
  have hrange_split :
      ∑ m ∈ Finset.range N₀, ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
        1 + ∑ m ∈ Finset.Ico 1 (N + 1), ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    have hsub_ico : Finset.range N₀ ⊆ insert 0 (Finset.Ico 1 (N + 1)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have h0val : ((0 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = 0 := by norm_num
    calc
      ∑ m ∈ Finset.range N₀, ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ≤
          ∑ m ∈ insert 0 (Finset.Ico 1 (N + 1)), ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
          (fun m _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      _ = ∑ m ∈ Finset.Ico 1 (N + 1), ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [Finset.sum_insert (by simp), h0val, inv_zero, zero_add]
      _ ≤ 1 + ∑ m ∈ Finset.Ico 1 (N + 1), ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ :=
        le_add_of_nonneg_left zero_le_one
  have hmul_gt : max M 0 < c * ∑ m ∈ Finset.Ico 1 (N + 1), ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
    have hgt1 : max M 0 / c < ∑ m ∈ Finset.Ico 1 (N + 1), ((m : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      linarith [hN₀ N₀ le_rfl]
    exact (div_lt_iff₀' hc_pos).mp hgt1
  have hle : partitionPVariation r f P ≤ M := hM ⟨P, rfl⟩
  linarith [le_max_left M 0]

/-! ### Sufficient condition for finite $r$-variation (`Prp 99`) -/

/-- `Prp 99`: if `0 < r`, `Φ ^ r` is superadditive on `[0, b - a]`, and `f` is `Φ`-Hölder on
`[a, b]`, then `f` has finite $r$-variation on `[a, b]` with total $r$-variation at most
`Φ (b - a) ^ r`. -/
theorem prp_99 {r : ℝ} (hr : 0 < r) {Φ f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hphi_nn : ∀ u ∈ Icc 0 (b - a), 0 ≤ Φ u)
    (hsuper : Function.IsSuperadditiveOn (fun u ↦ Φ u ^ r) (Icc 0 (b - a)))
    (hf : Function.IsPhiHolderOn Φ (Icc a b) f) :
    HasFinitePVariationOn r f (Icc a b) ∧
      (ePVariationOn r f (Icc a b)).toReal ≤ Φ (b - a) ^ r := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hsub : (Icc a a).Subsingleton := by
      intro x hx y hy
      rw [Icc_self, mem_singleton_iff] at hx hy
      rw [hx, hy]
    have hzero : ePVariationOn r f (Icc a a) = 0 := ePVariationOn_subsingleton hr f hsub
    refine ⟨?_, ?_⟩
    · rw [hasFinitePVariationOn_iff, hzero]
      exact ENNReal.zero_ne_top
    · rw [hzero, ENNReal.toReal_zero, sub_self]
      exact Real.rpow_nonneg (hphi_nn 0 ⟨le_rfl, sub_nonneg.mpr le_rfl⟩) r
  rw [isPhiHolderOn_iff_le (hphi_nn 0 ⟨le_rfl, sub_nonneg.mpr hab⟩)] at hf
  rw [Function.isSuperadditiveOn_iff] at hsuper
  have hP : ∀ P : Partition a b, partitionPVariation r f P ≤ Φ (b - a) ^ r := by
    intro P
    rw [partitionPVariation_def]
    calc
      ∑ i : Fin (P.n + 1), |f (P.pts i.succ) - f (P.pts i.castSucc)| ^ r ≤
          ∑ i : Fin (P.n + 1), Φ (P.pts i.succ - P.pts i.castSucc) ^ r := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := (hf (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
          (P.pts_castSucc_lt_succ i).le).1
        have h2 := (hf (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
          (P.pts_castSucc_lt_succ i).le).2
        have habs : |f (P.pts i.succ) - f (P.pts i.castSucc)| ≤
            Φ (P.pts i.succ - P.pts i.castSucc) :=
          abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        exact Real.rpow_le_rpow (abs_nonneg _) habs hr.le
      _ ≤ Φ (b - a) ^ r := by
        have hstep_mem : ∀ i : Fin (P.n + 1), P.pts i.succ - P.pts i.castSucc ∈ Icc 0 (b - a) := by
          intro i
          refine ⟨sub_nonneg.mpr (P.pts_castSucc_lt_succ i).le, ?_⟩
          linarith [(P.pts_mem_Icc i.castSucc).1, (P.pts_mem_Icc i.succ).2]
        have htele : ∀ m : ℕ, (hm : m ≤ P.n + 1) →
            ∑ i ∈ Finset.univ.filter (fun i : Fin (P.n + 1) ↦ i.val < m),
              Φ (P.pts i.succ - P.pts i.castSucc) ^ r ≤
              Φ (P.pts ⟨m, by omega⟩ - a) ^ r := by
          intro m
          induction m with
          | zero =>
              intro _
              simp only [not_lt_zero, Finset.filter_false, Finset.sum_empty, Fin.zero_eta,
                Partition.pts_zero, sub_self]
              exact Real.rpow_nonneg (hphi_nn 0 ⟨le_rfl, sub_nonneg.mpr hab⟩) r
          | succ m ih =>
              intro hm
              have hm_lt : m < P.n + 1 := Nat.lt_of_succ_le hm
              let idx : Fin (P.n + 1) := ⟨m, hm_lt⟩
              have hfilter :
                  Finset.univ.filter (fun i : Fin (P.n + 1) ↦ i.val < m + 1) =
                    insert idx (Finset.univ.filter (fun i : Fin (P.n + 1) ↦ i.val < m)) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idx,
                  Fin.ext_iff]
                omega
              have hnot_mem :
                  idx ∉ Finset.univ.filter (fun i : Fin (P.n + 1) ↦ i.val < m) := by
                simp [idx]
              rw [hfilter, Finset.sum_insert hnot_mem]
              have hu : P.pts ⟨m, by omega⟩ - a ∈ Icc 0 (b - a) :=
                ⟨sub_nonneg.mpr (P.pts_mem_Icc ⟨m, by omega⟩).1,
                  sub_le_sub_right (P.pts_mem_Icc ⟨m, by omega⟩).2 a⟩
              have hv : P.pts idx.succ - P.pts idx.castSucc ∈ Icc 0 (b - a) := hstep_mem idx
              have huv :
                  (P.pts ⟨m, by omega⟩ - a) + (P.pts idx.succ - P.pts idx.castSucc) =
                    P.pts ⟨m + 1, by omega⟩ - a := by
                have hcs : P.pts idx.castSucc = P.pts ⟨m, by omega⟩ := rfl
                have hsu : P.pts idx.succ = P.pts ⟨m + 1, by omega⟩ := rfl
                rw [hcs, hsu]
                ring
              have huv_mem :
                  (P.pts ⟨m, by omega⟩ - a) + (P.pts idx.succ - P.pts idx.castSucc) ∈
                    Icc 0 (b - a) := by
                rw [huv]
                exact ⟨sub_nonneg.mpr (P.pts_mem_Icc ⟨m + 1, by omega⟩).1,
                  sub_le_sub_right (P.pts_mem_Icc ⟨m + 1, by omega⟩).2 a⟩
              calc
                Φ (P.pts idx.succ - P.pts idx.castSucc) ^ r +
                    ∑ i ∈ Finset.univ.filter (fun i : Fin (P.n + 1) ↦ i.val < m),
                      Φ (P.pts i.succ - P.pts i.castSucc) ^ r ≤
                  Φ (P.pts idx.succ - P.pts idx.castSucc) ^ r +
                    Φ (P.pts ⟨m, by omega⟩ - a) ^ r :=
                  add_le_add_right (ih hm_lt.le) _
                _ = Φ (P.pts ⟨m, by omega⟩ - a) ^ r +
                    Φ (P.pts idx.succ - P.pts idx.castSucc) ^ r := add_comm _ _
                _ ≤ Φ ((P.pts ⟨m, by omega⟩ - a) + (P.pts idx.succ - P.pts idx.castSucc)) ^ r :=
                  hsuper hu hv huv_mem
                _ = Φ (P.pts ⟨m + 1, by omega⟩ - a) ^ r := by rw [huv]
        have hall : Finset.univ.filter (fun i : Fin (P.n + 1) ↦ i.val < P.n + 1) = Finset.univ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact i.isLt
        have hlast : P.pts ⟨P.n + 1, by omega⟩ = b := by
          have : (⟨P.n + 1, by omega⟩ : Fin (P.n + 2)) = Fin.last (P.n + 1) := rfl
          rw [this, P.last_eq]
        have htop := htele (P.n + 1) le_rfl
        rwa [hall, hlast] at htop
  have hfin : HasFinitePVariationOn r f (Icc a b) :=
    (hasFinitePVariationOn_Icc_iff_bddAbove hr f hlt).mpr
      ⟨Φ (b - a) ^ r, by rintro _ ⟨P, rfl⟩; exact hP P⟩
  refine ⟨hfin, ?_⟩
  rw [toReal_ePVariationOn_Icc_eq_sSup hr hlt hfin]
  have hne : Nonempty (Partition a b) := nonempty_partition_iff.mpr hlt
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨P, rfl⟩
  exact hP P

end Papers.arxiv_2306_03113
