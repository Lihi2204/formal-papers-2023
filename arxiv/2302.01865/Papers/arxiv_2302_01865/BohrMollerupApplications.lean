module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "On a
   Weighted Series of the Hurwitz Zeta Function", arXiv:2302.01865,
   https://arxiv.org/abs/2302.01865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01865.MainSeriesIdentities

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bohr-Mollerup Uniqueness Applications for Higher-Order Convex Functions

Formalizes the uniqueness applications of $\mathcal{Z}_+(s, a, x)$ in Fox and Karamchedu
(`arXiv:2302.01865`) and sharp $p = 0$ parity-repaired counterparts (`polyZetaParticular`,
`forwardDiff_polyZetaParticular`, Propositions 2–4, and Lemma 2).
-/

public section

open Complex Real Set Filter Finset
open scoped Topology

namespace Papers.arxiv_2302_01865

section Helpers

private lemma antitoneOn_of_isPConcaveOn_zero {I : Set ℝ} {f : ℝ → ℝ}
    (h : IsPConcaveOn 0 I f) : AntitoneOn f I := by
  rw [isPConcaveOn_def] at h
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · let x : Fin 2 → ℝ := ![a, b]
    have hd := h.2 x (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x])
      (fun i ↦ by fin_cases i <;> simp [x, ha, hb])
    rw [dividedDiff_def, Lagrange.dividedDiff_apply] at hd
    change ∑ i : Fin 2, f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ ≤ 0 at hd
    rw [Fin.sum_univ_two, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
      show (Finset.univ.erase (1 : Fin 2)) = {0} by decide,
      Finset.prod_singleton, Finset.prod_singleton] at hd
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have hmul := mul_nonpos_of_nonpos_of_nonneg hd (sub_pos.mpr hlt).le
    rw [show a - b = -(b - a) by ring, inv_neg] at hmul
    have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'; field_simp at hmul; linarith

private lemma monotoneOn_of_isPConvexOn_zero {I : Set ℝ} {f : ℝ → ℝ}
    (h : IsPConvexOn 0 I f) : MonotoneOn f I := by
  rw [isPConvexOn_def] at h
  have hconc : IsPConcaveOn 0 I (-f) := by
    rw [isPConcaveOn_def]; refine ⟨h.1, fun x hx hxI ↦ ?_⟩
    have hd := h.2 x hx hxI
    simp only [Lagrange.dividedDiff_apply, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib] at hd ⊢; linarith
  intro a ha b hb hab; simpa using antitoneOn_of_isPConcaveOn_zero hconc ha hb hab

private lemma concaveOn_secant_le_of_isPConcaveOn_one {M : ℝ} {f : ℝ → ℝ}
    (h : IsPConcaveOn 1 (Ioi M) f) {a b c : ℝ} (ha : M < a) (hab : a < b) (hbc : b < c) :
    (f c - f a) * (b - a) ≤ (f b - f a) * (c - a) := by
  rw [isPConcaveOn_def] at h
  let x : Fin 3 → ℝ := ![a, b, c]
  have hd := h.2 x (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [x, hab.trans hbc])
    (fun i ↦ by fin_cases i <;> [exact ha; exact ha.trans hab; exact ha.trans (hab.trans hbc)])
  rw [dividedDiff_def, Lagrange.dividedDiff_apply] at hd
  change ∑ i : Fin 3, f (x i) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ ≤ 0 at hd
  rw [Fin.sum_univ_three, show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
    show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
    show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide,
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)] at hd
  have hx0 : x 0 = a := rfl; have hx1 : x 1 = b := rfl; have hx2 : x 2 = c := rfl
  rw [hx0, hx1, hx2, show a - b = -(b - a) by ring, show a - c = -(c - a) by ring,
    show b - c = -(c - b) by ring] at hd
  have hba : 0 < b - a := sub_pos.mpr hab; have hcb : 0 < c - b := sub_pos.mpr hbc
  have hca : 0 < c - a := sub_pos.mpr (hab.trans hbc)
  have hmul := mul_nonpos_of_nonpos_of_nonneg hd (mul_pos (mul_pos hba hcb) hca).le
  have hba_ne : b - a ≠ 0 := hba.ne'; have hcb_ne : c - b ≠ 0 := hcb.ne'
  have hca_ne : c - a ≠ 0 := hca.ne'; field_simp at hmul; linarith

private lemma periodic_step_const_of_local_mono {h : ℝ → ℝ}
    (hstep : ∀ x > 0, h (x + 1) = h x)
    (hloc : ∀ {u v : ℝ}, 0 < u → u < v → v < u + 1 → h u ≤ h v) :
    ∀ x > 0, h x = h 1 := by
  have hh_nat : ∀ (n : ℕ) {x : ℝ}, 0 < x → h (x + (n : ℝ)) = h x := fun n ↦ by
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      rw [show x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 by push_cast; ring,
        hstep (x + (n : ℝ)) (by positivity), ih hx]
  have hh_unit : ∀ {x y : ℝ}, 0 < x → x < y → y < x + 1 → h y = h x := fun {x y} hx hxy hyx1 ↦ by
    have h2 : h y ≤ h (x + 1) := hloc (hx.trans hxy) hyx1 (by linarith)
    rw [hstep x hx] at h2; exact le_antisymm h2 (hloc hx hxy hyx1)
  intro x hx; obtain ⟨k, _⟩ := exists_nat_ge (1 - x)
  set z : ℝ := x + (k : ℝ); have hz1 : 1 ≤ z := by dsimp [z]; linarith
  set m : ℕ := Nat.floor (z - 1)
  have hm_le : 1 + (m : ℝ) ≤ z := by linarith [Nat.floor_le (sub_nonneg.mpr hz1)]
  have hz_lt : z < (1 + (m : ℝ)) + 1 := by linarith [Nat.lt_floor_add_one (z - 1)]
  have hzm : h z = h (1 + (m : ℝ)) := by
    rcases eq_or_lt_of_le hm_le with heq | hlt
    · rw [heq]
    · exact hh_unit (by positivity) hlt hz_lt
  calc h x = h z := (hh_nat k hx).symm
    _ = h (1 + (m : ℝ)) := hzm
    _ = h 1 := hh_nat m zero_lt_one

private lemma rpow_neg_split_le (z a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (haz : a ≤ z)
    (hbz : b ≤ z) (hu : 0 ≤ u) (hv : 0 ≤ v) : z ^ (-(u + v)) ≤ a ^ (-u) * b ^ (-v) := by
  rw [show -(u + v) = -u + -v by ring, Real.rpow_add (lt_of_lt_of_le ha haz)]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ha haz (by linarith))
    (Real.rpow_le_rpow_of_nonpos hb hbz (by linarith))
    (Real.rpow_nonneg (lt_of_lt_of_le hb hbz).le _) (Real.rpow_nonneg ha.le _)

private lemma tendsto_const_mul_rpow_neg_shift {ε : ℝ} (hε : 0 < ε) (C x : ℝ) :
    Tendsto (fun n : ℕ ↦ C * (x + (n : ℝ)) ^ (-ε)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (x + (n : ℝ)) ^ (-ε)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hε).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [add_comm]
  simpa only [mul_zero] using h0.const_mul C

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma summable_nat_add_one_rpow_real {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-σ)) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hσ)).congr fun m ↦ by
    rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]

private lemma monom_hurwitzZetaR_bound {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s) {x : ℝ} (hx : 1 ≤ x) :
    let δ := (s - (a : ℝ) - 2) / 2
    x ^ a * hurwitzZetaR s x ≤ x ^ (-(1 + δ)) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
  intro δ; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hx0 : 0 < x := by linarith
  have hs1 : 1 < s := by linarith
  rw [hurwitzZetaR_eq_tsum hs1 hx0, ← tsum_mul_left, ← tsum_mul_left]
  refine ((hasSum_hurwitzZetaR hs1 hx0).summable.mul_left _).tsum_le_tsum (fun m ↦ ?_)
    ((summable_nat_add_one_rpow_real (by linarith)).mul_left _)
  have hmx : 0 < (m : ℝ) + x := by positivity
  have hm1 : 0 < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hle_x : x ≤ (m : ℝ) + x := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hle_m : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + x := by push_cast; linarith
  calc x ^ a * (1 / ((m : ℝ) + x) ^ s)
      ≤ ((m : ℝ) + x) ^ a * (1 / ((m : ℝ) + x) ^ s) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hle_x a) (by positivity)
    _ = ((m : ℝ) + x) ^ (-((1 + δ) + (1 + δ))) := by
        rw [one_div, ← Real.rpow_natCast, ← div_eq_mul_inv, ← Real.rpow_sub hmx]; congr 1
        dsimp [δ]; ring
    _ ≤ x ^ (-(1 + δ)) * ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ)) :=
        rpow_neg_split_le ((m : ℝ) + x) x ((m + 1 : ℕ) : ℝ) (1 + δ) (1 + δ)
          hx0 hm1 hle_x hle_m (by linarith) (by linarith)

private lemma monom_hurwitzZetaR_tendsto_zero {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (y + (n : ℝ)) ^ a * hurwitzZetaR s (y + (n : ℝ))) atTop (𝓝 0) := by
  let δ := (s - (a : ℝ) - 2) / 2; have h1δ : 0 < 1 + δ := by dsimp [δ]; linarith
  let C := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_rpow_neg_shift h1δ C y) (Filter.Eventually.of_forall fun n ↦
      mul_nonneg (pow_nonneg (by positivity) a)
        (hurwitzZetaR_pos (by linarith) (by positivity)).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hyn : 1 ≤ y + (n : ℝ) := by linarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ (n : ℝ))]
  have hb := monom_hurwitzZetaR_bound hs hyn; dsimp only [C]; linarith

private lemma summable_monom_hurwitzZetaR {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable
      (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + x) ^ a * hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + x)) := by
  let δ := (s - (a : ℝ) - 2) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let C₁ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))
  have hC₁ : 0 ≤ C₁ := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (by positivity) a)
      (hurwitzZetaR_pos (by linarith) (by positivity)).le)
    (fun k ↦ ?_) ((summable_nat_add_one_rpow_real (by linarith : 1 < 1 + δ / 2)).mul_left C₁)
  have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
  calc (((k + 1 : ℕ) : ℝ) + x) ^ a * hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + x)
      ≤ (((k + 1 : ℕ) : ℝ) + x) ^ (-(1 + δ)) * C₁ := monom_hurwitzZetaR_bound hs (by linarith)
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ / 2)) * C₁ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_nonpos hk1 (by linarith) (by linarith : -(1 + δ) ≤ 0)).trans
            (Real.rpow_le_rpow_of_exponent_le hk1_ge1 (by linarith : -(1 + δ) ≤ -(1 + δ / 2)))) hC₁
    _ = C₁ * ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ / 2)) := mul_comm _ _

private lemma weightedHurwitzPlus_re_eq_tsum {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {x : ℝ} (hx : 0 ≤ x) :
    (weightedHurwitzPlus (s : ℂ) a x).re =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + x) ^ a * hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + x) := by
  have hsumC : Summable (fun k : ℕ ↦
      (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a * hurwitzZetaReal (s : ℂ) (((k + 1 : ℕ) : ℝ) + x)) := by
    refine Summable.of_norm_bounded (summable_monom_hurwitzZetaR hs hx) fun k ↦ ?_
    have hkpos : 0 < ((k + 1 : ℕ) : ℝ) + x := by positivity
    have hs1 : 1 < s := by linarith
    have hreal : (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a = (((((k + 1 : ℕ) : ℝ) + x) ^ a : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, hreal, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hkpos.le a),
      hurwitzZetaReal_eq_tsum (by simpa using hs1) hkpos, hurwitzZetaR_eq_tsum hs1 hkpos]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hkpos.le a)
    have hsum := (hasSum_hurwitzZetaReal (s := (s : ℂ)) (by simpa using hs1) hkpos).summable
    refine (norm_tsum_le_tsum_norm hsum.norm).trans
      (hsum.norm.tsum_le_tsum (fun m ↦ ?_) (hasSum_hurwitzZetaR hs1 hkpos).summable)
    rw [norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp
  rw [weightedHurwitzPlus_def, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumC]
  refine tsum_congr fun k ↦ ?_
  have hreal : (((k + 1 : ℕ) : ℝ) + x : ℂ) ^ a = (((((k + 1 : ℕ) : ℝ) + x) ^ a : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.reCLM_apply, hreal, Complex.re_ofReal_mul, hurwitzZetaR_def]

private lemma weightedHurwitzPlus_re_tendsto_zero {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (weightedHurwitzPlus (s : ℂ) a (y + (n : ℝ))).re) atTop (𝓝 0) := by
  let δ := (s - (a : ℝ) - 2) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let C₁ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(1 + δ))
  have hC₁ : 0 ≤ C₁ := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  let C₂ := C₁ * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_rpow_neg_shift (by linarith : 0 < δ / 2) C₂ y)
    (Filter.Eventually.of_forall fun n ↦ by
      rw [weightedHurwitzPlus_re_eq_tsum hs (by positivity)]
      exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg (by positivity) a)
        (hurwitzZetaR_pos (by linarith) (by positivity)).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hyn : 1 ≤ y + (n : ℝ) := by linarith [(Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ (n : ℝ))]
  rw [weightedHurwitzPlus_re_eq_tsum hs (by linarith)]
  have hle_tsum := (summable_monom_hurwitzZetaR hs (by linarith : 0 ≤ y + (n : ℝ))).tsum_le_tsum
    (fun k ↦ ?_) ((summable_nat_add_one_rpow_real (by linarith : 1 < 1 + δ / 2)).mul_left
      (C₁ * (y + (n : ℝ)) ^ (-(δ / 2))))
  · rw [tsum_mul_left] at hle_tsum
    calc ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + (y + (n : ℝ))) ^ a *
            hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + (y + (n : ℝ)))
        ≤ C₁ * (y + (n : ℝ)) ^ (-(δ / 2)) *
            ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ / 2)) := hle_tsum
      _ = C₂ * (y + (n : ℝ)) ^ (-(δ / 2)) := by dsimp [C₂]; ring
  · have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hpow := rpow_neg_split_le (((k + 1 : ℕ) : ℝ) + (y + (n : ℝ))) (y + (n : ℝ))
      ((k + 1 : ℕ) : ℝ) (δ / 2) (1 + δ / 2) (by linarith) hk1 (by linarith) (by linarith)
      (by linarith) (by linarith)
    rw [show -(δ / 2 + (1 + δ / 2)) = -(1 + δ) by ring] at hpow
    calc (((k + 1 : ℕ) : ℝ) + (y + (n : ℝ))) ^ a *
            hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + (y + (n : ℝ)))
        ≤ (((k + 1 : ℕ) : ℝ) + (y + (n : ℝ))) ^ (-(1 + δ)) * C₁ :=
          monom_hurwitzZetaR_bound hs (by linarith)
      _ ≤ ((y + (n : ℝ)) ^ (-(δ / 2)) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ / 2))) * C₁ :=
          mul_le_mul_of_nonneg_right hpow hC₁
      _ = C₁ * (y + (n : ℝ)) ^ (-(δ / 2)) * ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ / 2)) := by ring

private lemma forwardDiff_monom_particular {s : ℝ} {a : ℕ} (hs : (a : ℝ) + 2 < s)
    {x : ℝ} (hx : 0 < x) :
    forwardDiff (fun y : ℝ ↦ -y ^ a * hurwitzZetaR s y +
      (weightedHurwitzPlus (s : ℂ) a 0).re - (weightedHurwitzPlus (s : ℂ) a y).re) x =
      x ^ a * hurwitzZetaR s x := by
  have hx1 : 0 < x + 1 := by linarith
  rw [forwardDiff_def, weightedHurwitzPlus_re_eq_tsum hs hx.le,
    weightedHurwitzPlus_re_eq_tsum hs hx1.le,
      (summable_monom_hurwitzZetaR hs hx.le).tsum_eq_zero_add]
  have htail :
      (∑' k : ℕ, (((k + 1 + 1 : ℕ) : ℝ) + x) ^ a * hurwitzZetaR s (((k + 1 + 1 : ℕ) : ℝ) + x)) =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + (x + 1)) ^ a * hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + (x + 1)) :=
    tsum_congr fun k ↦ by
      have harg : (((k + 1 + 1 : ℕ) : ℝ) + x) = (((k + 1 : ℕ) : ℝ) + (x + 1)) := by push_cast; ring
      rw [harg]
  rw [htail]; push_cast; rw [add_comm (1 : ℝ) x]; ring

private lemma eventuallyPConvex_neg_iff {p : ℤ} {f : ℝ → ℝ} :
    EventuallyPConvex p f ↔ EventuallyPConcave p (-f) := by
  rw [eventuallyPConvex_def, eventuallyPConcave_def]
  simp only [isPConvexOn_def, isPConcaveOn_def]
  constructor <;> rintro ⟨M, hM, hp, hdiv⟩ <;> refine ⟨M, hM, hp, fun x hsm hxI ↦ ?_⟩
  · have h := hdiv x hsm hxI
    simp only [Lagrange.dividedDiff_apply, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib] at h ⊢; linarith
  · have h := hdiv x hsm hxI
    simp only [Lagrange.dividedDiff_apply, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib] at h ⊢; linarith

end Helpers

section MainResults

/-- Canonical particular solution
$F_{s,Q}(x) = -Q(x)\zeta(s, x) + \sum_{a=0}^{\deg Q} \omega_a \mathrm{Re}(\mathcal{Z}_+(s, a, 0))
- \sum_{a=0}^{\deg Q} \omega_a \mathrm{Re}(\mathcal{Z}_+(s, a, x))$ to
$\Delta F_{s,Q}(x) = Q(x)\zeta(s, x)$. -/
noncomputable def polyZetaParticular (s : ℝ) (Q : Polynomial ℝ) (x : ℝ) : ℝ :=
  -Q.eval x * hurwitzZetaR s x +
    ∑ a ∈ Finset.range (Q.natDegree + 1),
      Q.coeff a * (weightedHurwitzPlus (s : ℂ) a 0).re -
    ∑ a ∈ Finset.range (Q.natDegree + 1),
      Q.coeff a * (weightedHurwitzPlus (s : ℂ) a x).re

/-- Definitional unfolding lemma for `polyZetaParticular`. -/
theorem polyZetaParticular_def (s : ℝ) (Q : Polynomial ℝ) (x : ℝ) :
    polyZetaParticular s Q x =
      -Q.eval x * hurwitzZetaR s x +
        ∑ a ∈ Finset.range (Q.natDegree + 1),
          Q.coeff a * (weightedHurwitzPlus (s : ℂ) a 0).re -
        ∑ a ∈ Finset.range (Q.natDegree + 1),
          Q.coeff a * (weightedHurwitzPlus (s : ℂ) a x).re := by
  rfl

/-- The canonical particular solution satisfies $\Delta F_{s,Q}(x) = Q(x)\zeta(s, x)$ for all
$x > 0$ when $s > \deg Q + 2$. -/
theorem forwardDiff_polyZetaParticular {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {x : ℝ} (hx : 0 < x) :
    forwardDiff (polyZetaParticular s Q) x = Q.eval x * hurwitzZetaR s x := by
  have hrewrite : polyZetaParticular s Q = fun y : ℝ ↦
      ∑ a ∈ Finset.range (Q.natDegree + 1),
        Q.coeff a * (-y ^ a * hurwitzZetaR s y + (weightedHurwitzPlus (s : ℂ) a 0).re -
          (weightedHurwitzPlus (s : ℂ) a y).re) := by
    ext y; rw [polyZetaParticular_def, Polynomial.eval_eq_sum_range]
    simp only [sub_eq_add_neg, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hrewrite, forwardDiff_def, ← Finset.sum_sub_distrib, Polynomial.eval_eq_sum_range,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hal : a ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hsa : (a : ℝ) + 2 < s := by linarith [(Nat.cast_le.mpr hal : (a : ℝ) ≤ (Q.natDegree : ℝ))]
  have hterm := forwardDiff_monom_particular hsa hx
  rw [forwardDiff_def] at hterm; rw [← mul_sub, hterm]; ring

private lemma polyZetaParticular_neg (s : ℝ) (Q : Polynomial ℝ) (x : ℝ) :
    polyZetaParticular s (-Q) x = -polyZetaParticular s Q x := by
  simp only [polyZetaParticular_def, Polynomial.eval_neg, Polynomial.natDegree_neg,
    Polynomial.coeff_neg, neg_mul, Finset.sum_neg_distrib]; ring

private lemma step_periodic_of_forwardDiff_eq {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {f : ℝ → ℝ}
    (hdiff : ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x) :
    ∀ (n : ℕ) {x : ℝ}, 0 < x →
      f (x + (n : ℝ)) - polyZetaParticular s Q (x + (n : ℝ)) =
        f x - polyZetaParticular s Q x := by
  have hstep : ∀ x > 0,
      f (x + 1) - polyZetaParticular s Q (x + 1) = f x - polyZetaParticular s Q x := fun x hx ↦ by
    have hdf := hdiff x hx; have hdF := forwardDiff_polyZetaParticular Q hs hx
    rw [forwardDiff_def] at hdf hdF; linarith
  intro n; induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [show x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 by push_cast; ring,
      hstep (x + (n : ℝ)) (by positivity), ih hx]

private lemma tendsto_poly_coeff_sum_zero {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) (f : ℕ → ℕ → ℝ)
    (hf : ∀ a : ℕ, (a : ℝ) + 2 < s → Tendsto (f a) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ Finset.range (Q.natDegree + 1), Q.coeff a * f a n)
      atTop (𝓝 0) := by
  rw [← (Finset.sum_const_zero : (∑ _ ∈ Finset.range (Q.natDegree + 1), (0 : ℝ)) = 0)]
  refine tendsto_finset_sum_real (Finset.range (Q.natDegree + 1)) _ _ fun a ha ↦ ?_
  have hal : a ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hsa : (a : ℝ) + 2 < s := by
    linarith [(Nat.cast_le.mpr hal : (a : ℝ) ≤ (Q.natDegree : ℝ))]
  simpa only [mul_zero] using (hf a hsa).const_mul (Q.coeff a)

private lemma tendsto_poly_mul_hurwitzZetaR {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℕ ↦ Q.eval (z + (n : ℝ)) * hurwitzZetaR s (z + (n : ℝ))) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ Q.eval (z + (n : ℝ)) * hurwitzZetaR s (z + (n : ℝ))) =
      fun n : ℕ ↦ ∑ a ∈ Finset.range (Q.natDegree + 1),
        Q.coeff a * ((z + (n : ℝ)) ^ a * hurwitzZetaR s (z + (n : ℝ))) := by
    ext n; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [heq]
  exact tendsto_poly_coeff_sum_zero Q hs _ fun a hsa ↦ monom_hurwitzZetaR_tendsto_zero hsa hz

private lemma tendsto_polyZetaParticular_sub {s : ℝ} (Q : Polynomial ℝ)
    (hs : (Q.natDegree : ℝ) + 2 < s) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ polyZetaParticular s Q (y + (n : ℝ)) -
      polyZetaParticular s Q (x + (n : ℝ))) atTop (𝓝 0) := by
  let C₀ := ∑ a ∈ Finset.range (Q.natDegree + 1), Q.coeff a * (weightedHurwitzPlus (s : ℂ) a 0).re
  have hlim_pt : ∀ z : ℝ, 0 < z →
      Tendsto (fun n : ℕ ↦ polyZetaParticular s Q (z + (n : ℝ))) atTop (𝓝 C₀) := fun z hz ↦ by
    have heq_f : (fun n : ℕ ↦ polyZetaParticular s Q (z + (n : ℝ))) =
        fun n : ℕ ↦ -(Q.eval (z + (n : ℝ)) * hurwitzZetaR s (z + (n : ℝ))) + C₀ -
          ∑ a ∈ Finset.range (Q.natDegree + 1),
            Q.coeff a * (weightedHurwitzPlus (s : ℂ) a (z + (n : ℝ))).re := by
      ext n; simp only [polyZetaParticular_def, C₀, neg_mul]
    rw [heq_f]
    have hcomb := ((tendsto_poly_mul_hurwitzZetaR Q hs hz).neg.add_const C₀).sub
      (tendsto_poly_coeff_sum_zero Q hs _ fun a hsa ↦ weightedHurwitzPlus_re_tendsto_zero hsa hz)
    simp only [neg_zero, zero_add, sub_zero] at hcomb; exact hcomb
  simpa only [sub_self] using (hlim_pt y hy).sub (hlim_pt x hx)

private lemma exists_nat_poly_pos {Q : Polynomial ℝ} (hQ : 0 < Q.leadingCoeff) (M : ℝ) :
    ∃ N : ℕ, M < (N : ℝ) ∧ 0 < Q.eval (N : ℝ) := by
  let B : ℝ := ∑ a ∈ Finset.range Q.natDegree, |Q.coeff a|
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max M 1) (B / Q.leadingCoeff))
  have hNM : M < (N : ℝ) := (le_max_of_le_left (le_max_left M 1)).trans_lt hN
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_of_le_left (le_max_right M 1)).trans_lt hN
  have hNB : B / Q.leadingCoeff < (N : ℝ) := (le_max_right _ _).trans_lt hN
  refine ⟨N, hNM, ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  rcases hdeg : Q.natDegree with _ | m
  · simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    simpa [Polynomial.leadingCoeff, hdeg] using hQ
  · rw [Finset.sum_range_succ]
    have hlow_sum : -(B * (N : ℝ) ^ m) ≤ ∑ a ∈ Finset.range (m + 1), Q.coeff a * (N : ℝ) ^ a := by
      have habs : |∑ a ∈ Finset.range (m + 1), Q.coeff a * (N : ℝ) ^ a| ≤ B * (N : ℝ) ^ m := by
        calc |∑ a ∈ Finset.range (m + 1), Q.coeff a * (N : ℝ) ^ a|
            ≤ ∑ a ∈ Finset.range (m + 1), |Q.coeff a * (N : ℝ) ^ a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a ∈ Finset.range (m + 1), |Q.coeff a| * (N : ℝ) ^ m := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < (N : ℝ))]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (N : ℝ)) ham) (abs_nonneg _)
          _ = B * (N : ℝ) ^ m := by dsimp [B]; rw [hdeg, ← Finset.sum_mul]
      exact (abs_le.mp habs).1
    have hlead : (N : ℝ) ^ (m + 1) = (N : ℝ) ^ m * (N : ℝ) := pow_succ (N : ℝ) m
    have hcoeff : Q.coeff (m + 1) = Q.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]
    have hB_lt : B < Q.coeff (m + 1) * (N : ℝ) := by rw [hcoeff]; exact (div_lt_iff₀' hQ).mp hNB
    have hpow_pos : 0 < (N : ℝ) ^ m := pow_pos (by linarith) m
    nlinarith

private lemma poly_sol_of_local_mono {Q : Polynomial ℝ} {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s)
    (M : ℝ) {f : ℝ → ℝ} (hdiff : ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x)
    (hstep_ineq : ∀ {u v : ℝ} {n : ℕ}, 0 < u → u < v → v < u + 1 → M < u + (n : ℝ) →
      forwardDiff f (u + (n : ℝ)) * (v - u) ≤ f (v + (n : ℝ)) - f (u + (n : ℝ))) :
    ∃ c : ℝ, ∀ x > 0, f x = c + polyZetaParticular s Q x := by
  let h : ℝ → ℝ := fun x ↦ f x - polyZetaParticular s Q x
  have hh_nat := step_periodic_of_forwardDiff_eq Q hs hdiff
  have hall := periodic_step_const_of_local_mono (h := h)
    (fun x hx ↦ by simpa [h] using hh_nat 1 hx) fun {u v} hu huv hvu1 ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M - u)
      have hfd_lim : Tendsto (fun n : ℕ ↦ forwardDiff f (u + (n : ℝ)) * (v - u)) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ forwardDiff f (u + (n : ℝ)) * (v - u)) =
            fun n : ℕ ↦ (Q.eval (u + (n : ℝ)) * hurwitzZetaR s (u + (n : ℝ))) * (v - u) := by
          ext n; rw [hdiff (u + (n : ℝ)) (by positivity)]
        rw [heq]; simpa only [zero_mul] using (tendsto_poly_mul_hurwitzZetaR Q hs hu).mul_const (v -
          u)
      have hdiff_lim : Tendsto (fun n : ℕ ↦ f (v + (n : ℝ)) - f (u + (n : ℝ)))
          atTop (𝓝 (h v - h u)) := by
        have heq : (fun n : ℕ ↦ f (v + (n : ℝ)) - f (u + (n : ℝ))) =
            fun n : ℕ ↦ (h v - h u) + (polyZetaParticular s Q (v + (n : ℝ)) -
              polyZetaParticular s Q (u + (n : ℝ))) := by
          ext n; have hnv := hh_nat n (hu.trans huv); have hnu := hh_nat n hu
          dsimp only [h]; linarith
        rw [heq]; simpa only [add_zero] using
          (tendsto_polyZetaParticular_sub Q hs hu (hu.trans huv)).const_add (h v - h u)
      have hle_ev : ∀ᶠ n : ℕ in atTop,
          forwardDiff f (u + (n : ℝ)) * (v - u) ≤ f (v + (n : ℝ)) - f (u + (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop N₀] with n hn
        exact hstep_ineq hu huv hvu1 (by linarith [(Nat.cast_le.mpr hn : (N₀ : ℝ) ≤ (n : ℝ))])
      linarith [le_of_tendsto_of_tendsto hfd_lim hdiff_lim hle_ev]
  refine ⟨h 1, fun x hx ↦ ?_⟩
  have hxeq := hall x hx; dsimp only [h] at hxeq; linarith

/-- Proposition 4 (`prop:phibohrpolynomial`, positive leading coefficient): for
$Q \in \mathbb{R}[X]$ with $\omega_\ell > 0$, $s > \deg Q + 2$, and $p \in \{0, 1\}$, all
eventually $p$-concave solutions $f : (0, \infty) \to \mathbb{R}$ to
$\Delta f(x) = Q(x)\zeta(s, x)$ have the form $f(x) = c + F_{s,Q}(x)$ for some
$c \in \mathbb{R}$. -/
theorem eventuallyPConcave_poly_hurwitzZeta_solutions {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s)
    {p : ℤ} (hp : p = 0 ∨ p = 1) {f : ℝ → ℝ} (hconc : EventuallyPConcave p f)
    (hdiff : ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0, f x = c + polyZetaParticular s Q x := by
  rw [eventuallyPConcave_def] at hconc
  rcases hconc with ⟨M, hM, hpconc⟩
  rcases hp with rfl | rfl
  · exfalso
    have hant := antitoneOn_of_isPConcaveOn_zero hpconc
    obtain ⟨N, hNM, hQN⟩ := exists_nat_poly_pos hQ M
    have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt hM hNM
    have hle := hant (show (N : ℝ) ∈ Set.Ioi M from hNM)
      (show (N : ℝ) + 1 ∈ Set.Ioi M by simp only [Set.mem_Ioi]; linarith) (by linarith)
    have hdf := hdiff (N : ℝ) hN0; rw [forwardDiff_def] at hdf
    have hs1 : 1 < s := by linarith [(Nat.cast_nonneg (α := ℝ) Q.natDegree)]
    have hpos : 0 < f ((N : ℝ) + 1) - f (N : ℝ) := by
      rw [hdf]; exact mul_pos hQN (hurwitzZetaR_pos hs1 hN0)
    linarith
  · refine poly_sol_of_local_mono hs M hdiff fun {u v n} _ huv hvu1 hMu ↦ ?_
    have hsec := concaveOn_secant_le_of_isPConcaveOn_one hpconc
      (a := u + (n : ℝ)) (b := v + (n : ℝ)) (c := u + (n : ℝ) + 1) hMu (by linarith) (by linarith)
    rw [forwardDiff_def]; linarith

private lemma neg_poly_sol_to_pos {s : ℝ} {Q : Polynomial ℝ} {f : ℝ → ℝ}
    (hQ : Q.leadingCoeff < 0) (hs : (Q.natDegree : ℝ) + 2 < s)
    (hdiff : ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x)
    (h : 0 < (-Q).leadingCoeff → ((-Q).natDegree : ℝ) + 2 < s →
      (∀ x > 0, forwardDiff (-f) x = (-Q).eval x * hurwitzZetaR s x) →
      ∃ c : ℝ, ∀ x > 0, (-f) x = c + polyZetaParticular s (-Q) x) :
    ∃ c : ℝ, ∀ x > 0, f x = c + polyZetaParticular s Q x := by
  have hdiff' : ∀ x > 0, forwardDiff (-f) x = (-Q).eval x * hurwitzZetaR s x := fun x hx ↦ by
    change forwardDiff (fun y ↦ -f y) x = _
    rw [forwardDiff_neg, hdiff x hx, Polynomial.eval_neg, neg_mul]
  obtain ⟨c', hc'⟩ := h (by rw [Polynomial.leadingCoeff_neg]; exact neg_pos.mpr hQ)
    (by rwa [Polynomial.natDegree_neg]) hdiff'
  refine ⟨-c', fun x hx ↦ ?_⟩
  have hfx := hc' x hx; simp only [Pi.neg_apply, polyZetaParticular_neg] at hfx; linarith

/-- Proposition 4 (`prop:phibohrpolynomial`, negative leading coefficient): for
$Q \in \mathbb{R}[X]$ with $\omega_\ell < 0$, $s > \deg Q + 2$, and $p \in \{0, 1\}$, all
eventually $p$-convex solutions $f : (0, \infty) \to \mathbb{R}$ to
$\Delta f(x) = Q(x)\zeta(s, x)$ have the form $f(x) = c + F_{s,Q}(x)$ for some
$c \in \mathbb{R}$. -/
theorem eventuallyPConvex_poly_hurwitzZeta_solutions {Q : Polynomial ℝ}
    (hQ : Q.leadingCoeff < 0) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s)
    {p : ℤ} (hp : p = 0 ∨ p = 1) {f : ℝ → ℝ} (hconv : EventuallyPConvex p f)
    (hdiff : ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0, f x = c + polyZetaParticular s Q x :=
  neg_poly_sol_to_pos hQ hs hdiff fun hQ' hs' hdiff' ↦
    eventuallyPConcave_poly_hurwitzZeta_solutions hQ' hs' hp (eventuallyPConvex_neg_iff.mp hconv)
      hdiff'

/-- Sharp $p = 0$ parity counterpart for positive leading coefficient: for $Q \in \mathbb{R}[X]$
with $\omega_\ell > 0$ and $s > \deg Q + 2$, all eventually $0$-convex solutions
$f : (0, \infty) \to \mathbb{R}$ to $\Delta f(x) = Q(x)\zeta(s, x)$ have the form
$f(x) = c + F_{s,Q}(x)$ for some $c \in \mathbb{R}$. -/
theorem eventuallyPConvex_zero_poly_hurwitzZeta_solutions {Q : Polynomial ℝ}
    (hQ : 0 < Q.leadingCoeff) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s)
    {f : ℝ → ℝ} (hconv : EventuallyPConvex 0 f)
    (hdiff : ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0, f x = c + polyZetaParticular s Q x := by
  rw [eventuallyPConvex_def] at hconv
  rcases hconv with ⟨M, _, hpconv⟩
  have hmon := monotoneOn_of_isPConvexOn_zero hpconv
  let h : ℝ → ℝ := fun x ↦ f x - polyZetaParticular s Q x
  have hh_nat := step_periodic_of_forwardDiff_eq Q hs hdiff
  have hall := periodic_step_const_of_local_mono (h := h)
    (fun x hx ↦ by simpa [h] using hh_nat 1 hx) fun {u v} hu huv _ ↦ by
      obtain ⟨N₀, hN₀, _⟩ := exists_nat_poly_pos hQ (M - u)
      have hlim_rhs : Tendsto (fun n : ℕ ↦ (h v - h u) +
          (polyZetaParticular s Q (v + (n : ℝ)) - polyZetaParticular s Q (u + (n : ℝ))))
          atTop (𝓝 (h v - h u)) := by
        simpa only [add_zero] using
          (tendsto_polyZetaParticular_sub Q hs hu (hu.trans huv)).const_add (h v - h u)
      have hle_ev : ∀ᶠ n : ℕ in atTop,
          0 ≤ (h v - h u) +
            (polyZetaParticular s Q (v + (n : ℝ)) - polyZetaParticular s Q (u + (n : ℝ))) := by
        filter_upwards [eventually_ge_atTop N₀] with n hn
        have hnR : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hfn := hmon (show u + (n : ℝ) ∈ Set.Ioi M by simp only [Set.mem_Ioi]; linarith)
          (show v + (n : ℝ) ∈ Set.Ioi M by simp only [Set.mem_Ioi]; linarith) (by linarith)
        have hnu := hh_nat n hu; have hnv := hh_nat n (hu.trans huv)
        dsimp only [h]; linarith
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hle_ev]
  refine ⟨h 1, fun x hx ↦ ?_⟩
  have hxeq := hall x hx; dsimp only [h] at hxeq; linarith

/-- Sharp $p = 0$ parity counterpart for negative leading coefficient: for $Q \in \mathbb{R}[X]$
with $\omega_\ell < 0$ and $s > \deg Q + 2$, all eventually $0$-concave solutions
$f : (0, \infty) \to \mathbb{R}$ to $\Delta f(x) = Q(x)\zeta(s, x)$ have the form
$f(x) = c + F_{s,Q}(x)$ for some $c \in \mathbb{R}$. -/
theorem eventuallyPConcave_zero_poly_hurwitzZeta_solutions {Q : Polynomial ℝ}
    (hQ : Q.leadingCoeff < 0) {s : ℝ} (hs : (Q.natDegree : ℝ) + 2 < s)
    {f : ℝ → ℝ} (hconc : EventuallyPConcave 0 f)
    (hdiff : ∀ x > 0, forwardDiff f x = Q.eval x * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0, f x = c + polyZetaParticular s Q x :=
  neg_poly_sol_to_pos hQ hs hdiff fun hQ' hs' hdiff' ↦
    eventuallyPConvex_zero_poly_hurwitzZeta_solutions hQ' hs'
      (eventuallyPConvex_neg_iff.mpr (by simpa only [neg_neg] using hconc)) hdiff'

private lemma polyZetaParticular_monomial (s ω : ℝ) (a : ℕ) (hω : ω ≠ 0) (x : ℝ) :
    polyZetaParticular s (Polynomial.monomial a ω) x =
      -ω * x ^ a * hurwitzZetaR s x +
        ω * (weightedHurwitzPlus (s : ℂ) a 0).re -
        ω * (weightedHurwitzPlus (s : ℂ) a x).re := by
  rw [polyZetaParticular_def, Polynomial.natDegree_monomial_eq a hω, Polynomial.eval_monomial]
  have hs1 : ∀ y : ℝ, ∑ j ∈ Finset.range (a + 1),
      (Polynomial.monomial a ω).coeff j * (weightedHurwitzPlus (s : ℂ) j y).re =
      ω * (weightedHurwitzPlus (s : ℂ) a y).re := fun y ↦ by
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [Polynomial.coeff_monomial, Ne.symm hja]
    · intro ha; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) ha
  rw [hs1 0, hs1 x]; ring

private lemma poly_sol_to_monomial {s ω : ℝ} {a : ℕ} (hω : ω ≠ 0) (hs : (a : ℝ) + 2 < s)
    {f : ℝ → ℝ} (hdiff : ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x)
    (h : (((Polynomial.monomial a ω).natDegree : ℝ) + 2 < s) →
      (∀ x > 0, forwardDiff f x = (Polynomial.monomial a ω).eval x * hurwitzZetaR s x) →
      ∃ c : ℝ, ∀ x > 0, f x = c + polyZetaParticular s (Polynomial.monomial a ω) x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c - ω * x ^ a * hurwitzZetaR s x +
        ω * (weightedHurwitzPlus (s : ℂ) a 0).re -
        ω * (weightedHurwitzPlus (s : ℂ) a x).re := by
  obtain ⟨c, hc⟩ := h (by simpa [Polynomial.natDegree_monomial_eq a hω] using hs)
    (fun x hx ↦ by simpa using hdiff x hx)
  refine ⟨c, fun x hx ↦ ?_⟩
  have hfx := hc x hx; rw [polyZetaParticular_monomial s ω a hω x] at hfx; linarith

/-- Lemma 2 (`lem:phibohr`, $\omega > 0$): for $a \in \mathbb{N}$, $s > a + 2$, and
$p \in \{0, 1\}$, all eventually $p$-concave solutions $f : (0, \infty) \to \mathbb{R}$ to
$\Delta f(x) = \omega x^a \zeta(s, x)$ have the form
$f(x) = c - \omega x^a \zeta(s, x) + \omega \mathrm{Re}(\mathcal{Z}_+(s, a, 0)) -
\omega \mathrm{Re}(\mathcal{Z}_+(s, a, x))$ for some $c \in \mathbb{R}$. -/
theorem eventuallyPConcave_monomial_hurwitzZeta_solutions {ω : ℝ} (hω : 0 < ω) {a : ℕ}
    {s : ℝ} (hs : (a : ℝ) + 2 < s) {p : ℤ} (hp : p = 0 ∨ p = 1) {f : ℝ → ℝ}
    (hconc : EventuallyPConcave p f)
    (hdiff : ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c - ω * x ^ a * hurwitzZetaR s x +
        ω * (weightedHurwitzPlus (s : ℂ) a 0).re -
        ω * (weightedHurwitzPlus (s : ℂ) a x).re :=
  poly_sol_to_monomial hω.ne' hs hdiff fun hsQ hdiffQ ↦
    eventuallyPConcave_poly_hurwitzZeta_solutions (by simpa using hω) hsQ hp hconc hdiffQ

/-- Lemma 2 (`lem:phibohr`, $\omega < 0$): for $a \in \mathbb{N}$, $s > a + 2$, and
$p \in \{0, 1\}$, all eventually $p$-convex solutions $f : (0, \infty) \to \mathbb{R}$ to
$\Delta f(x) = \omega x^a \zeta(s, x)$ have the form
$f(x) = c - \omega x^a \zeta(s, x) + \omega \mathrm{Re}(\mathcal{Z}_+(s, a, 0)) -
\omega \mathrm{Re}(\mathcal{Z}_+(s, a, x))$ for some $c \in \mathbb{R}$. -/
theorem eventuallyPConvex_monomial_hurwitzZeta_solutions {ω : ℝ} (hω : ω < 0) {a : ℕ}
    {s : ℝ} (hs : (a : ℝ) + 2 < s) {p : ℤ} (hp : p = 0 ∨ p = 1) {f : ℝ → ℝ}
    (hconv : EventuallyPConvex p f)
    (hdiff : ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c - ω * x ^ a * hurwitzZetaR s x +
        ω * (weightedHurwitzPlus (s : ℂ) a 0).re -
        ω * (weightedHurwitzPlus (s : ℂ) a x).re :=
  poly_sol_to_monomial hω.ne hs hdiff fun hsQ hdiffQ ↦
    eventuallyPConvex_poly_hurwitzZeta_solutions (by simpa using hω) hsQ hp hconv hdiffQ

/-- Sharp $p = 0$ monomial uniqueness for $\omega > 0$, $a \in \mathbb{N}$, and $s > a + 2$. -/
theorem eventuallyPConvex_zero_monomial_hurwitzZeta_solutions {ω : ℝ} (hω : 0 < ω) {a : ℕ}
    {s : ℝ} (hs : (a : ℝ) + 2 < s) {f : ℝ → ℝ}
    (hconv : EventuallyPConvex 0 f)
    (hdiff : ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c - ω * x ^ a * hurwitzZetaR s x +
        ω * (weightedHurwitzPlus (s : ℂ) a 0).re -
        ω * (weightedHurwitzPlus (s : ℂ) a x).re :=
  poly_sol_to_monomial hω.ne' hs hdiff fun hsQ hdiffQ ↦
    eventuallyPConvex_zero_poly_hurwitzZeta_solutions (by simpa using hω) hsQ hconv hdiffQ

/-- Sharp $p = 0$ monomial uniqueness for $\omega < 0$, $a \in \mathbb{N}$, and $s > a + 2$. -/
theorem eventuallyPConcave_zero_monomial_hurwitzZeta_solutions {ω : ℝ} (hω : ω < 0) {a : ℕ}
    {s : ℝ} (hs : (a : ℝ) + 2 < s) {f : ℝ → ℝ}
    (hconc : EventuallyPConcave 0 f)
    (hdiff : ∀ x > 0, forwardDiff f x = ω * x ^ a * hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c - ω * x ^ a * hurwitzZetaR s x +
        ω * (weightedHurwitzPlus (s : ℂ) a 0).re -
        ω * (weightedHurwitzPlus (s : ℂ) a x).re :=
  poly_sol_to_monomial hω.ne hs hdiff fun hsQ hdiffQ ↦
    eventuallyPConcave_zero_poly_hurwitzZeta_solutions (by simpa using hω) hsQ hconc hdiffQ

private lemma monomial_zero_sol_to_hurwitzZetaR {s : ℝ} (hs : 2 < s) {f : ℝ → ℝ}
    (hdiff : ∀ x > 0, forwardDiff f x = hurwitzZetaR s x)
    (h : ((0 : ℕ) : ℝ) + 2 < s →
      (∀ x > 0, forwardDiff f x = 1 * x ^ (0 : ℕ) * hurwitzZetaR s x) →
      ∃ c : ℝ, ∀ x > 0, f x = c - 1 * x ^ (0 : ℕ) * hurwitzZetaR s x +
        1 * (weightedHurwitzPlus (s : ℂ) 0 0).re - 1 * (weightedHurwitzPlus (s : ℂ) 0 x).re) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c + (riemannZeta ((s : ℂ) - 1)).re - ∑' k : ℕ, hurwitzZetaR s ((k : ℝ) + x) := by
  have hs0 : ((0 : ℕ) : ℝ) + 2 < s := by simpa using hs
  have hsC : ((0 : ℕ) : ℝ) + 2 < (s : ℂ).re := by simpa using hs
  have hzero := weightedHurwitzPlus_zero_eq (s := (s : ℂ)) (a := 0) hsC
  simp only [Nat.cast_zero, Nat.cast_one, div_one, zero_add, add_zero, Finset.range_one,
    Finset.sum_singleton, Nat.choose_zero_right, bernoulli'_zero, Rat.cast_one, one_mul,
    sub_zero] at hzero
  obtain ⟨c, hc⟩ := h hs0 (fun x hx ↦ by simp [hdiff x hx])
  refine ⟨c, fun x hx ↦ ?_⟩
  have hsum_k : Summable (fun k : ℕ ↦ hurwitzZetaR s ((k : ℝ) + x)) := by
    have hsum1 := summable_monom_hurwitzZetaR hs0 hx.le
    simp only [pow_zero, one_mul] at hsum1
    exact (summable_nat_add_iff 1).mp (hsum1.congr fun k ↦ by push_cast; ring_nf)
  rw [hsum_k.tsum_eq_zero_add]
  have htail : (∑' k : ℕ, hurwitzZetaR s (((k + 1 : ℕ) : ℝ) + x)) =
      (weightedHurwitzPlus (s : ℂ) 0 x).re := by
    rw [weightedHurwitzPlus_re_eq_tsum hs0 hx.le]; refine tsum_congr fun k ↦ by simp
  have hfx := hc x hx
  rw [htail]; rw [hzero] at hfx
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul] at hfx ⊢; linarith

/-- Proposition 3 (`prop:marichalzenaidizetaprop2`): for all real $s > 2$ and $p \in \{0, 1\}$,
all eventually $p$-concave solutions $f_s : (0, \infty) \to \mathbb{R}$ to
$\Delta f_s(x) = \zeta(s, x)$ have the form
$f_s(x) = c_s + \zeta(s - 1) - \sum_{k \ge 0} \zeta(s, k + x)$ for some $c_s \in \mathbb{R}$. -/
theorem eventuallyPConcave_hurwitzZeta_solutions {s : ℝ} (hs : 2 < s) {p : ℤ}
    (hp : p = 0 ∨ p = 1) {f : ℝ → ℝ} (hconc : EventuallyPConcave p f)
    (hdiff : ∀ x > 0, forwardDiff f x = hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c + (riemannZeta ((s : ℂ) - 1)).re -
        ∑' k : ℕ, hurwitzZetaR s ((k : ℝ) + x) :=
  monomial_zero_sol_to_hurwitzZetaR hs hdiff fun hs0 hdiff' ↦
    eventuallyPConcave_monomial_hurwitzZeta_solutions zero_lt_one hs0 hp hconc hdiff'

/-- Sharp $p = 0$ convex counterpart for $\Delta f_s(x) = \zeta(s, x)$ when $s > 2$. -/
theorem eventuallyPConvex_zero_hurwitzZeta_solutions {s : ℝ} (hs : 2 < s) {f : ℝ → ℝ}
    (hconv : EventuallyPConvex 0 f)
    (hdiff : ∀ x > 0, forwardDiff f x = hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c + (riemannZeta ((s : ℂ) - 1)).re -
        ∑' k : ℕ, hurwitzZetaR s ((k : ℝ) + x) :=
  monomial_zero_sol_to_hurwitzZetaR hs hdiff fun hs0 hdiff' ↦
    eventuallyPConvex_zero_monomial_hurwitzZeta_solutions zero_lt_one hs0 hconv hdiff'

/-- Proposition 2 (`prop:marichalzenaidizetaprop`): for all real $s > 2$, all eventually monotone
solutions $f_s : (0, \infty) \to \mathbb{R}$ to $\Delta f_s(x) = \zeta(s, x)$ have the form
$f_s(x) = c_s + \zeta(s - 1) - \sum_{k \ge 0} \zeta(s, k + x)$ for some $c_s \in \mathbb{R}$. -/
theorem eventuallyMonotone_hurwitzZeta_solutions {s : ℝ} (hs : 2 < s) {f : ℝ → ℝ}
    (hmon : EventuallyMonotone f)
    (hdiff : ∀ x > 0, forwardDiff f x = hurwitzZetaR s x) :
    ∃ c : ℝ, ∀ x > 0,
      f x = c + (riemannZeta ((s : ℂ) - 1)).re -
        ∑' k : ℕ, hurwitzZetaR s ((k : ℝ) + x) := by
  rw [eventuallyMonotone_def] at hmon
  rcases hmon with hconv | hconc
  · exact eventuallyPConvex_zero_hurwitzZeta_solutions hs hconv hdiff
  · exact eventuallyPConcave_hurwitzZeta_solutions hs (Or.inl rfl) hconc hdiff

end MainResults

end Papers.arxiv_2302_01865
