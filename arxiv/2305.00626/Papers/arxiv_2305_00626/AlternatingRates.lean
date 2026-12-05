module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00626.CatalanKummerSeeds

/-!
# Alternating Two-Term Recursions and Series Accelerations (`-1 / 4` and `-1 / 27`)

Formalization of Sections 4.8 and 4.9 of Campbell and Levrie (`arXiv:2305.00626`): step-2
hypergeometric recursions and accelerated series of convergence rates `-1 / 4` and `-1 / 27`
for Catalan's constant `catalanConst`, Apéry's constant `aperyConst`, `√2`, `√3`, and `2 ^ (1/3)`.

## Main declarations

* Section 4.8:
  `g1_negQuarter`, `g2_negQuarter`, `alternatingPochSum_step2_recurrence`,
  `hasSum_alternatingPochSum_accel`, `hasSum_rate_neg_quarter_catalan`,
  `hasSum_rate_neg_quarter_sqrt2`, `hasSum_rate_neg_quarter_sqrt3`,
  `hasSum_rate_neg_quarter_cbrt2`.
* Section 4.9:
  `polyCubeRec`, `g1_negTwentySeventh`, `g2_negTwentySeventh`,
  `tsum_poch_cubed_step2_recurrence`, `hasSum_poch_cubed_accel`,
  `hasSum_rate_neg_27_apery_one`, `hasSum_rate_neg_27_apery_half`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`), Sections 4.8 and 4.9
  (Theorem 4.39, `\eqref{notMarkov}`, and Examples 4.40–4.45, including `\eqref{5sqrt3}`,
  `\eqref{motivatingcube1}`, and `\eqref{motivatingzeta1}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped Nat Topology

namespace Papers.arxiv_2305_00626

/-! ### Common polynomial, asymptotic, Pochhammer, Gamma, and binomial helpers -/

section Helpers

private def evalPoly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

private lemma Tendsto.exists_eventually_abs_le {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto g atTop (𝓝 L)) : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g j| ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg 1 zero_lt_one
  refine ⟨|L| + 1, eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩⟩
  have h1 := hN j hj; rw [Real.dist_eq] at h1; linarith [abs_sub_abs_le_abs_sub (g j) L]

private lemma tendsto_of_ne_zero {f g : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (h : ∀ j : ℕ, (j : ℝ) ≠ 0 → f j = g j) : Tendsto f atTop (𝓝 L) :=
  hg.congr' <| by
    filter_upwards [eventually_ne_atTop 0] with j hj
    exact (h j (Nat.cast_ne_zero.mpr hj)).symm

private lemma exists_abs_le_of_ne_zero {f g : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (h : ∀ j : ℕ, (j : ℝ) ≠ 0 → f j = g j) : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f j| ≤ M :=
  Tendsto.exists_eventually_abs_le (tendsto_of_ne_zero hg h)

private lemma tendsto_inv_nat_pow_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun j : ℕ ↦ ((j : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [zero_pow (by omega : m ≠ 0)] using h1.pow m

private lemma tendsto_affine_div_nat (a b : ℝ) :
    Tendsto (fun j : ℕ ↦ (a * (j : ℝ) + b) / (j : ℝ)) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := a)).add
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul b)
  rw [mul_zero, add_zero] at h
  exact tendsto_of_ne_zero h fun j hj0 ↦ by simp only [Function.comp_apply]; field_simp [hj0]

private lemma tendsto_evalPoly_div_pow (cs : List ℝ) (n0 : ℝ) (d : ℕ) (hd : cs.length ≤ d + 1) :
    Tendsto (fun j : ℕ ↦ evalPoly cs (n0 + j) / (j : ℝ) ^ d) atTop (𝓝 (cs.getD d 0)) := by
  induction cs generalizing d with
  | nil => simp [evalPoly]
  | cons c rest ih =>
    simp only [List.length_cons] at hd
    cases d with
    | zero => cases rest with | nil => simp [evalPoly] | cons _ _ => simp at hd
    | succ d' =>
      simp only [List.getD_cons_succ]
      have h1 : Tendsto (fun j : ℕ ↦ c * ((j : ℝ)⁻¹) ^ (d' + 1)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_nat_pow_zero (by omega : 1 ≤ d' + 1)).const_mul c
      have hlin : Tendsto (fun j : ℕ ↦ (n0 + j) * (j : ℝ)⁻¹) atTop (𝓝 1) :=
        Filter.Tendsto.congr' (Eventually.of_forall fun j ↦ by ring) (tendsto_affine_div_nat 1 n0)
      have hsum := h1.add ((hlin.mul (ih d' (by omega))).trans_eq (congrArg 𝓝 (one_mul _)))
      rw [zero_add] at hsum
      exact tendsto_of_ne_zero hsum fun j hj0 ↦ by
        simp only [evalPoly, pow_succ']; rw [inv_pow]; field_simp [hj0]

private lemma list_prod_map_poch_succ_left (u : List ℝ) (j : ℕ) :
    (u.map (fun a ↦ poch a (j + 1))).prod = u.prod * (u.map (fun a ↦ poch (a + 1) j)).prod := by
  induction u with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons]; rw [poch_succ_left, ih]; ring

private lemma pochRatio_succ_left (u l : List ℝ) (j : ℕ) :
    pochRatio u l (j + 1) =
      (u.prod / l.prod) * pochRatio (u.map (· + 1)) (l.map (· + 1)) j := by
  simp only [pochRatio_def, list_prod_map_poch_succ_left, List.map_map, Function.comp_def]; ring

private lemma eventually_abs_evalPoly_div_ge (cs : List ℝ) (d : ℕ) (hd : cs.length ≤ d + 2)
    (c : ℝ) (hc : 0 < c) (D : ℕ → ℝ) (hD : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ d ≤ |D k|) :
    ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, |evalPoly cs k / D k| ≤ M * ((k : ℝ) + 1) := by
  obtain ⟨M0, hM0⟩ := Tendsto.exists_eventually_abs_le (tendsto_evalPoly_div_pow cs 0 (d + 1) hd)
  refine ⟨M0 / c, ?_⟩
  filter_upwards [hM0, hD, eventually_ge_atTop 1] with k hkM hkD hk1
  have hk1' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hk_pos : (0 : ℝ) < k := by linarith
  have hkM' : |evalPoly cs k| ≤ M0 * (k : ℝ) ^ (d + 1) := by
    simpa [zero_add, abs_div, abs_of_pos (pow_pos hk_pos (d + 1)),
      div_le_iff₀ (pow_pos hk_pos (d + 1))] using hkM
  have hM0_nn : 0 ≤ M0 :=
    nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hkM') (pow_pos hk_pos _)
  rw [pow_succ'] at hkM'; rw [abs_div]
  calc |evalPoly cs k| / |D k|
      ≤ (M0 * ((k : ℝ) * (k : ℝ) ^ d)) / (c * (k : ℝ) ^ d) :=
        div_le_div₀ (by positivity) hkM' (by positivity) hkD
    _ = (M0 / c) * (k : ℝ) := by field_simp [hc.ne', hk_pos.ne']
    _ ≤ (M0 / c) * ((k : ℝ) + 1) := by gcongr; linarith

private lemma poch_two_mul_succ_eq {n : ℝ} (hn0 : n ≠ 0) (hn1 : 2 * n + 1 ≠ 0) (k : ℕ) :
    poch (2 * (n + 1)) k =
      poch (2 * n) k * ((2 * n + k) * (2 * n + k + 1)) / (2 * n * (2 * n + 1)) := by
  have h1 := poch_succ_left (2 * n) (k + 1); have h2 := poch_succ_left (2 * n + 1) k
  rw [show (2 * n + 1) + 1 = 2 * (n + 1) by ring] at h2
  rw [h2, show k + 1 + 1 = (k + 1) + 1 by omega, poch_succ, poch_succ] at h1
  push_cast at h1; field_simp [hn0, hn1] at h1 ⊢; linear_combination -h1

private lemma poch_three_mul_succ_eq {n : ℝ} (hn0 : n ≠ 0) (hn1 : 3 * n + 1 ≠ 0)
    (hn2 : 3 * n + 2 ≠ 0) (k : ℕ) :
    poch (3 * (n + 1)) k =
      poch (3 * n) k * ((3 * n + k) * (3 * n + k + 1) * (3 * n + k + 2)) /
        (3 * n * (3 * n + 1) * (3 * n + 2)) := by
  have h1 := poch_succ_left (3 * n) (k + 2); have h2 := poch_succ_left (3 * n + 1) (k + 1)
  have h3 := poch_succ_left (3 * n + 2) k
  rw [show (3 * n + 1) + 1 = 3 * n + 2 by ring] at h2
  rw [show (3 * n + 2) + 1 = 3 * (n + 1) by ring] at h3
  rw [h2, h3, show k + 2 + 1 = ((k + 1) + 1) + 1 by omega, poch_succ, poch_succ, poch_succ] at h1
  push_cast at h1; field_simp [hn0, hn1, hn2] at h1 ⊢; linear_combination -h1


end Helpers

/-! ### Section 4.8: Series of convergence rate `-1 / 4` -/

section RateNegQuarter

/-- Non-homogeneous term `g₁(n)` in Theorem 4.39. -/
def g1_negQuarter (a b n : ℝ) : ℝ :=
  (a * (3 + 2 * b + 3 * n) + (1 + n) * (6 + 3 * b + 5 * n)) /
    (4 * (1 + a + n) * (1 + b + n))

/-- Homogeneous multiplier `g₂(n)` in Theorem 4.39. -/
def g2_negQuarter (a b n : ℝ) : ℝ :=
  ((-2 + a - b - n) * (1 + n) * (2 + n) * (2 + a - b + n)) /
    (4 * (1 + a + n) * (2 + a + n) * (1 + b + n) * (2 + b + n))

/-- Theorem 4.39: step-2 recurrence for the alternating
hypergeometric series `f(n) = ∑_{k=0}^∞ (-1)^k (a)_k (b)_k / ((a + n + 1)_k (b + n + 1)_k)`. -/
theorem alternatingPochSum_step2_recurrence {a b n : ℝ} (hn : -1 < n)
    (hden : ∀ k : ℕ, a + n + 1 + k ≠ 0 ∧ b + n + 1 + k ≠ 0) :
    alternatingPochSum a b n =
      g1_negQuarter a b n + g2_negQuarter a b n * alternatingPochSum a b (n + 2) := by
  have ha1 : 1 + a + n ≠ 0 := fun h0 ↦ (hden 0).1 (by push_cast; linear_combination h0)
  have hb1 : 1 + b + n ≠ 0 := fun h0 ↦ (hden 0).2 (by push_cast; linear_combination h0)
  have ha2 : 2 + a + n ≠ 0 := fun h0 ↦ (hden 1).1 (by push_cast; linear_combination h0)
  have hb2 : 2 + b + n ≠ 0 := fun h0 ↦ (hden 1).2 (by push_cast; linear_combination h0)
  have ha1' : a + n + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination h)
  have hb1' : b + n + 1 ≠ 0 := fun h ↦ hb1 (by linear_combination h)
  have ha2' : a + n + 2 ≠ 0 := fun h ↦ ha2 (by linear_combination h)
  have hb2' : b + n + 2 ≠ 0 := fun h ↦ hb2 (by linear_combination h)
  have hden2 : ∀ k : ℕ, a + (n + 2) + 1 + k ≠ 0 ∧ b + (n + 2) + 1 + k ≠ 0 := fun k ↦
    ⟨fun h0 ↦ (hden (k + 2)).1 (by push_cast; linear_combination h0),
     fun h0 ↦ (hden (k + 2)).2 (by push_cast; linear_combination h0)⟩
  let p1 : ℝ := (1 + n) * (2 + n) * ((a - b) ^ 2 - (2 + n) ^ 2)
  let P0 : ℝ := (a + n + 1) * (a + n + 2) * (b + n + 1) * (b + n + 2)
  let p2 : ℝ := -4 * P0
  have hP0_ne : P0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha1' ha2') hb1') hb2'
  have hp2 : p2 ≠ 0 := mul_ne_zero (by norm_num) hP0_ne
  let Fcurr : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k)
  let Fnext : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * poch a k * poch b k / (poch (a + (n + 2) + 1) k * poch (b + (n + 2) + 1) k)
  let Q : ℝ → ℝ := fun m ↦
    a * (2 * b + 2 * m + 3 * n + 3) + b * (2 * m + 3 * n + 3) +
      6 * m * n + 2 * m * (m + 3) + 5 * n ^ 2 + 11 * n + 6
  let numR : ℕ → ℝ := fun k ↦ P0 * Q k
  let G : ℕ → ℝ := fun k ↦ Fcurr k * (numR k / ((a + k + n + 1) * (b + k + n + 1)))
  have hG0 : Tendsto G atTop (𝓝 0) := by
    have ht0 : Tendsto (fun k : ℕ ↦
        |poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k)|) atTop (𝓝 0) :=
      (tendsto_poch_two_div_two_zero_of_lt (fun k ↦ (hden k).1) (fun k ↦ (hden k).2)
        (by linarith)).abs.trans_eq (by simp)
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (|a + n + 1| + |b + n + 1| + 1))
    set C : ℝ := |P0|
    set q0 : ℝ := a * (2 * b + 3 * n + 3) + b * (3 * n + 3) + 5 * n ^ 2 + 11 * n + 6
    set q1 : ℝ := 2 * a + 2 * b + 6 * n + 6
    set M : ℝ := 4 * (C * (|q0| + |q1| + 2))
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa using ht0.const_mul M)
    filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with k hkK hk1
    have hk_ge1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk_le2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hK_le : (K : ℝ) ≤ k := Nat.cast_le.mpr hkK
    have ha_pos : (1 / 2 : ℝ) * k ≤ a + k + n + 1 := by
      linarith [neg_abs_le (a + n + 1 : ℝ), abs_nonneg (b + n + 1 : ℝ)]
    have hb_pos : (1 / 2 : ℝ) * k ≤ b + k + n + 1 := by
      linarith [neg_abs_le (b + n + 1 : ℝ), abs_nonneg (a + n + 1 : ℝ)]
    have hden_ge : (1 / 4 : ℝ) * (k : ℝ) ^ 2 ≤ |(a + k + n + 1) * (b + k + n + 1)| := by
      rw [abs_of_pos (mul_pos (by linarith) (by linarith))]; nlinarith
    have hnum_le : |numR k| ≤ (C * (|q0| + |q1| + 2)) * (k : ℝ) ^ 2 := by
      dsimp only [numR, C]; rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg P0)
      have hlin : Q k = q0 + q1 * (k : ℝ) + 2 * (k : ℝ) ^ 2 := by dsimp only [Q, q0, q1]; ring
      rw [hlin]
      have h1 := abs_add_le (q0 + q1 * (k : ℝ)) (2 * (k : ℝ) ^ 2)
      have h2 := abs_add_le q0 (q1 * (k : ℝ))
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hk_pos]
        at h1 h2
      nlinarith [abs_nonneg q0, abs_nonneg q1]
    have hq_le : |numR k / ((a + k + n + 1) * (b + k + n + 1))| ≤ M := by
      rw [abs_div]; dsimp only [M]
      exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq
        (by field_simp [hk_pos.ne'])
    simp only [Function.comp_apply]; dsimp only [G, Fcurr]
    rw [abs_mul, mul_assoc, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      mul_comm M]
    exact mul_le_mul_of_nonneg_left hq_le
      (abs_nonneg (poch a k * poch b k / (poch (a + n + 1) k * poch (b + n + 1) k)))
  have hdiff : ∀ k : ℕ, p1 * Fnext k + p2 * Fcurr k = G (k + 1) - G k := by
    intro k
    have hda1 : a + k + n + 1 ≠ 0 := fun h ↦ (hden k).1 (by linear_combination h)
    have hda2 : a + k + n + 2 ≠ 0 := fun h ↦ (hden (k + 1)).1 (by push_cast; linear_combination h)
    have hdb1 : b + k + n + 1 ≠ 0 := fun h ↦ (hden k).2 (by linear_combination h)
    have hdb2 : b + k + n + 2 ≠ 0 := fun h ↦ (hden (k + 1)).2 (by push_cast; linear_combination h)
    let D : ℝ := (a + k + n + 1) * (a + k + n + 2) * (b + k + n + 1) * (b + k + n + 2)
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hda1 hda2) hdb1) hdb2
    have hshift_a : poch (a + (n + 2) + 1) k =
        poch (a + n + 1) k * ((a + k + n + 1) * (a + k + n + 2)) / ((1 + a + n) * (2 + a + n)) := by
      have h1 := poch_succ_left (a + n + 1) (k + 1); have h2 := poch_succ_left (a + n + 2) k
      rw [show a + n + 1 + 1 = a + n + 2 by ring] at h1
      rw [show a + n + 2 + 1 = a + (n + 2) + 1 by ring] at h2
      rw [h2, show k + 1 + 1 = (k + 1) + 1 by omega, poch_succ, poch_succ] at h1
      push_cast at h1; field_simp [ha1, ha2] at h1 ⊢; linear_combination -h1
    have hshift_b : poch (b + (n + 2) + 1) k =
        poch (b + n + 1) k * ((b + k + n + 1) * (b + k + n + 2)) / ((1 + b + n) * (2 + b + n)) := by
      have h1 := poch_succ_left (b + n + 1) (k + 1); have h2 := poch_succ_left (b + n + 2) k
      rw [show b + n + 1 + 1 = b + n + 2 by ring] at h1
      rw [show b + n + 2 + 1 = b + (n + 2) + 1 by ring] at h2
      rw [h2, show k + 1 + 1 = (k + 1) + 1 by omega, poch_succ, poch_succ] at h1
      push_cast at h1; field_simp [hb1, hb2] at h1 ⊢; linear_combination -h1
    have hPa : poch (a + n + 1) k ≠ 0 := poch_ne_zero fun i _ ↦ (hden i).1
    have hPb : poch (b + n + 1) k ≠ 0 := poch_ne_zero fun i _ ↦ (hden i).2
    have hFn : Fnext k * D = Fcurr k * P0 := by
      dsimp only [Fnext, Fcurr, D, P0]; rw [hshift_a, hshift_b]
      have hP0_eq : (a + n + 1) * (a + n + 2) * (b + n + 1) * (b + n + 2) =
          (1 + a + n) * (2 + a + n) * (1 + b + n) * (2 + b + n) := by ring
      rw [hP0_eq]; field_simp [ha1, ha2, hb1, hb2, hPa, hPb, hda1, hda2, hdb1, hdb2]
    have hF_succ : Fcurr (k + 1) =
        Fcurr k * (-(a + k) * (b + k) / ((a + k + n + 1) * (b + k + n + 1))) := by
      dsimp only [Fcurr]
      rw [pow_succ, poch_succ a k, poch_succ b k, poch_succ (a + n + 1) k, poch_succ (b + n + 1) k]
      rw [show a + n + 1 + (k : ℝ) = a + k + n + 1 by ring,
        show b + n + 1 + (k : ℝ) = b + k + n + 1 by ring]
      field_simp [hPa, hPb, hda1, hdb1]
    have hGd : (G (k + 1) - G k) * D = Fcurr k * P0 * (-(a + k) * (b + k) * Q (k + 1) -
        (a + k + n + 2) * (b + k + n + 2) * Q k) := by
      dsimp only [G, D]; rw [hF_succ]; dsimp only [numR, Q]; push_cast
      rw [show a + ((k : ℝ) + 1) + n + 1 = a + k + n + 2 by ring,
        show b + ((k : ℝ) + 1) + n + 1 = b + k + n + 2 by ring]
      field_simp [hda1, hda2, hdb1, hdb2]
    have hp2D : p2 * Fcurr k * D = Fcurr k * P0 * (-4 * D) := by dsimp only [p2]; ring
    have hL : p1 * (Fcurr k * P0) + Fcurr k * P0 * (-4 * D) = Fcurr k * P0 * (p1 - 4 * D) := by
      ring
    apply mul_right_cancel₀ hD; rw [add_mul, mul_assoc, hFn, hGd, hp2D, hL]
    congr 1; dsimp only [p1, Q, D]; ring
  have hrec := tendsto_zeilberger_recurrence
    (tendsto_sum_range_alternatingPochSum hn hden)
    (tendsto_sum_range_alternatingPochSum (by linarith) hden2) hG0 hp2 hdiff
  have hGzero : G 0 = (a + n + 2) * (b + n + 2) *
      (a * (2 * b + 3 * n + 3) + b * (3 * n + 3) + 5 * n ^ 2 + 11 * n + 6) := by
    dsimp only [G, Fcurr, numR, P0, Q]; simp only [pow_zero, poch_zero, Nat.cast_zero, add_zero,
      mul_zero, zero_add, mul_one]; field_simp [ha1', hb1']; ring
  rw [hGzero] at hrec; dsimp only [g1_negQuarter, g2_negQuarter, p1, p2, P0] at hrec ⊢
  field_simp [ha1, ha2, hb1, hb2, ha1', hb1', ha2', hb2'] at hrec ⊢; linear_combination hrec

/-- Step-2 acceleration of rate `-1 / 4` for `alternatingPochSum a b n₀`. -/
theorem hasSum_alternatingPochSum_accel {a b n0 : ℝ} (hn0 : -1 < n0)
    (hden : ∀ j : ℕ, ∀ k : ℕ,
      a + (n0 + 2 * (j : ℝ)) + 1 + k ≠ 0 ∧ b + (n0 + 2 * (j : ℝ)) + 1 + k ≠ 0) :
    HasSum
      (fun j : ℕ ↦ (∏ i ∈ Finset.range j, g2_negQuarter a b (n0 + 2 * i)) *
        g1_negQuarter a b (n0 + 2 * j))
      (alternatingPochSum a b n0) := by
  have hrec : ∀ j : ℕ, alternatingPochSum a b (n0 + 2 * j) =
      g1_negQuarter a b (n0 + 2 * j) +
        g2_negQuarter a b (n0 + 2 * j) * alternatingPochSum a b (n0 + 2 * (j + 1)) := fun j ↦ by
    have h := alternatingPochSum_step2_recurrence (a := a) (b := b) (n := n0 + 2 * (j : ℝ))
      (by have := Nat.cast_nonneg (α := ℝ) j; linarith) (hden j)
    rw [show n0 + 2 * ((j : ℝ) + 1) = (n0 + 2 * (j : ℝ)) + 2 by ring]; exact h
  obtain ⟨K0, hK0⟩ := exists_nat_gt (|1 + a + n0| + |2 + a + n0| + |1 + b + n0| + |2 + b + n0|)
  have hden_ev : ∀ᶠ j : ℕ in atTop,
      1 + a + (n0 + 2 * (j : ℝ)) ≠ 0 ∧ 2 + a + (n0 + 2 * (j : ℝ)) ≠ 0 ∧
      1 + b + (n0 + 2 * (j : ℝ)) ≠ 0 ∧ 2 + b + (n0 + 2 * (j : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop K0] with j hjK
    have hK_le : (K0 : ℝ) ≤ j := Nat.cast_le.mpr hjK
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [neg_abs_le (1 + a + n0), neg_abs_le (2 + a + n0),
        neg_abs_le (1 + b + n0), neg_abs_le (2 + b + n0),
        abs_nonneg (1 + a + n0), abs_nonneg (2 + a + n0),
        abs_nonneg (1 + b + n0), abs_nonneg (2 + b + n0)]
  have hg2_lim : Tendsto (fun j : ℕ ↦ g2_negQuarter a b (n0 + 2 * j))
      atTop (𝓝 (-(1 / 4 : ℝ))) := by
    have hnum := (((tendsto_affine_div_nat (-2) (-2 + a - b - n0)).mul
      (tendsto_affine_div_nat 2 (1 + n0))).mul (tendsto_affine_div_nat 2 (2 + n0))).mul
      (tendsto_affine_div_nat 2 (2 + a - b + n0))
    have hden' := (((tendsto_const_nhds (x := (4 : ℝ)).mul
      (tendsto_affine_div_nat 2 (1 + a + n0))).mul (tendsto_affine_div_nat 2 (2 + a + n0))).mul
      (tendsto_affine_div_nat 2 (1 + b + n0))).mul (tendsto_affine_div_nat 2 (2 + b + n0))
    refine Filter.Tendsto.congr' ?_ ((hnum.div hden' (by norm_num)).trans_eq
      (congrArg 𝓝 (by norm_num : (-2 * 2 * 2 * 2 : ℝ) / (4 * 2 * 2 * 2 * 2) = -(1 / 4))))
    filter_upwards [hden_ev, eventually_ne_atTop 0] with j ⟨h1a, h2a, h1b, h2b⟩ hj0
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    dsimp only [g2_negQuarter, Pi.div_apply]
    rw [show 2 * (j : ℝ) + (1 + a + n0) = 1 + a + (n0 + 2 * j) by ring,
      show 2 * (j : ℝ) + (2 + a + n0) = 2 + a + (n0 + 2 * j) by ring,
      show 2 * (j : ℝ) + (1 + b + n0) = 1 + b + (n0 + 2 * j) by ring,
      show 2 * (j : ℝ) + (2 + b + n0) = 2 + b + (n0 + 2 * j) by ring]
    field_simp [hj_ne, h1a, h2a, h1b, h2b]; ring
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |alternatingPochSum a b (n0 + 2 * j)| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_alternatingPochSum a b
    refine ⟨M, ?_⟩; obtain ⟨K, hK⟩ := exists_nat_gt (max |a| |b| + |a| + |b| + |n0| + 3)
    filter_upwards [eventually_ge_atTop K] with j hj
    have hK_le : (K : ℝ) ≤ j := Nat.cast_le.mpr hj
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hmax : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    exact hM (n0 + 2 * j)
      (by linarith [neg_abs_le a, neg_abs_le n0, abs_nonneg b, le_max_left |a| |b|])
      (by linarith [neg_abs_le b, neg_abs_le n0, abs_nonneg a, le_max_right |a| |b|])
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1_negQuarter a b (n0 + 2 * j)| ≤ M := by
    have hnum := tendsto_evalPoly_div_pow
      [a * (3 + 2 * b + 3 * n0) + (1 + n0) * (6 + 3 * b + 5 * n0),
       6 * a + 10 * (1 + n0) + 2 * (6 + 3 * b + 5 * n0), 20] 0 2 (by simp)
    have hden' := ((tendsto_const_nhds (x := (4 : ℝ)).mul
      (tendsto_affine_div_nat 2 (1 + a + n0))).mul (tendsto_affine_div_nat 2 (1 + b + n0)))
    refine Tendsto.exists_eventually_abs_le ((hnum.div hden' (by norm_num)).congr' ?_)
    filter_upwards [hden_ev, eventually_ne_atTop 0] with j ⟨h1a, _, h1b, _⟩ hj0
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
    dsimp only [g1_negQuarter, evalPoly, Pi.div_apply]
    rw [show 2 * (j : ℝ) + (1 + a + n0) = 1 + a + (n0 + 2 * j) by ring,
      show 2 * (j : ℝ) + (1 + b + n0) = 1 + b + (n0 + 2 * j) by ring]
    field_simp [hj_ne, h1a, h1b]; ring
  exact hasSum_twoTermRecurrence_step2 hrec hg2_lim (by norm_num) hf_bdd hg1_bdd

private lemma hasSum_negQuarter_example (mult : ℝ) {a b n0 seed target : ℝ}
    {u l : List ℝ} {P : ℕ → ℝ} (hn0 : -1 < n0)
    (hden : ∀ j : ℕ, ∀ k : ℕ,
      a + (n0 + 2 * (j : ℝ)) + 1 + k ≠ 0 ∧ b + (n0 + 2 * (j : ℝ)) + 1 + k ≠ 0)
    (hseed : alternatingPochSum a b n0 = seed) (hmult : mult * seed = target)
    (hstep_g2 : ∀ i : ℕ, g2_negQuarter a b (n0 + 2 * i) *
        ((1 + a + (n0 + 2 * (i : ℝ))) * (1 + b + (n0 + 2 * (i : ℝ)))) =
      (-(1 / 4 : ℝ)) * ((u.map (fun x ↦ x + (i : ℝ))).prod / (l.map (fun x ↦ x + (i : ℝ))).prod) *
        ((1 + a + (n0 + 2 * ((i + 1 : ℕ) : ℝ))) * (1 + b + (n0 + 2 * ((i + 1 : ℕ) : ℝ)))))
    (hstep_g1 : ∀ j : ℕ, mult * g1_negQuarter a b (n0 + 2 * j) *
        ((1 + a + (n0 + 2 * (j : ℝ))) * (1 + b + (n0 + 2 * (j : ℝ)))) =
      P j * ((1 + a + n0) * (1 + b + n0))) :
    HasSum (fun j : ℕ ↦ (-(1 / 4 : ℝ)) ^ j * pochRatio u l j * P j) target := by
  have hacc := (hasSum_alternatingPochSum_accel hn0 hden).mul_left mult
  rw [hseed, hmult] at hacc; refine hacc.congr_fun fun j ↦ ?_
  let d : ℕ → ℝ := fun i ↦ (1 + a + (n0 + 2 * (i : ℝ))) * (1 + b + (n0 + 2 * (i : ℝ)))
  have hd : ∀ i : ℕ, d i ≠ 0 := fun i ↦ mul_ne_zero
    (fun h0 ↦ (hden i 0).1 (by push_cast; linear_combination h0))
    (fun h0 ↦ (hden i 0).2 (by push_cast; linear_combination h0))
  have hprod := prod_range_eq_pow_mul_pochRatio_mul_div
    (g := fun i ↦ g2_negQuarter a b (n0 + 2 * i)) (u := u) (l := l)
    (rate := -(1 / 4 : ℝ)) (w := d) hd
    (fun i ↦ by
      have hs := hstep_g2 i; have hdi := hd i; dsimp only [d] at hs hdi ⊢; push_cast at hs ⊢
      calc g2_negQuarter a b (n0 + 2 * (i : ℝ))
          = (g2_negQuarter a b (n0 + 2 * (i : ℝ)) *
              ((1 + a + (n0 + 2 * (i : ℝ))) * (1 + b + (n0 + 2 * (i : ℝ))))) /
              ((1 + a + (n0 + 2 * (i : ℝ))) * (1 + b + (n0 + 2 * (i : ℝ)))) :=
              (mul_div_cancel_right₀ _ hdi).symm
        _ = (-(1 / 4 : ℝ) *
              ((u.map (fun x ↦ x + (i : ℝ))).prod / (l.map (fun x ↦ x + (i : ℝ))).prod) *
              ((1 + a + (n0 + 2 * ((i : ℝ) + 1))) * (1 + b + (n0 + 2 * ((i : ℝ) + 1))))) /
              ((1 + a + (n0 + 2 * (i : ℝ))) * (1 + b + (n0 + 2 * (i : ℝ)))) := by rw [hs]
        _ = -(1 / 4 : ℝ) *
              ((u.map (fun x ↦ x + (i : ℝ))).prod / (l.map (fun x ↦ x + (i : ℝ))).prod) *
              (((1 + a + (n0 + 2 * ((i : ℝ) + 1))) * (1 + b + (n0 + 2 * ((i : ℝ) + 1)))) /
                ((1 + a + (n0 + 2 * (i : ℝ))) * (1 + b + (n0 + 2 * (i : ℝ))))) := by ring) j
  have hd0 : d 0 ≠ 0 := hd 0
  have h1 : mult * g1_negQuarter a b (n0 + 2 * (j : ℝ)) * d j = P j * d 0 := by
    simpa [d] using hstep_g1 j
  rw [hprod]
  exact (calc mult * ((-(1 / 4 : ℝ)) ^ j * pochRatio u l j * (d j / d 0) *
        g1_negQuarter a b (n0 + 2 * (j : ℝ)))
      = (-(1 / 4 : ℝ)) ^ j * pochRatio u l j *
          ((mult * g1_negQuarter a b (n0 + 2 * (j : ℝ)) * d j) / d 0) := by ring
    _ = (-(1 / 4 : ℝ)) ^ j * pochRatio u l j * ((P j * d 0) / d 0) := by rw [h1]
    _ = (-(1 / 4 : ℝ)) ^ j * pochRatio u l j * P j := by rw [mul_div_cancel_right₀ _ hd0]).symm

/-- Example 4.40: Lupaș' series evaluation of rate `-1 / 4` for `18 * catalanConst` obtained
from `(a, b, n) = (1/2, 1/2, 0)`. -/
theorem hasSum_rate_neg_quarter_catalan :
    HasSum
      (fun j : ℕ ↦ (-(1 / 4 : ℝ)) ^ j *
        pochRatio [1 / 2, 1, 1, 1] [5 / 4, 5 / 4, 7 / 4, 7 / 4] j *
        (40 * (j : ℝ) ^ 2 + 56 * (j : ℝ) + 19))
      (18 * catalanConst) := by
  refine hasSum_negQuarter_example 18 (by norm_num) (fun j k ↦ ⟨by positivity, by positivity⟩)
    alternatingPochSum_half_half_zero rfl (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [g2_negQuarter, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    push_cast; field_simp; ring
  · dsimp only [g1_negQuarter]; field_simp; ring

/-- Example 4.41: accelerated series of rate `-1 / 4` for `21 * √2` obtained from
`(a, b, n) = (-1/4, 1/2, 1/4)`. -/
theorem hasSum_rate_neg_quarter_sqrt2 :
    HasSum
      (fun j : ℕ ↦ (-(1 / 4 : ℝ)) ^ j *
        pochRatio [5 / 8, 3 / 4, 9 / 8] [1, 11 / 8, 15 / 8] j *
        (80 * (j : ℝ) ^ 2 + 114 * (j : ℝ) + 39))
      (21 * Real.sqrt 2) := by
  have hseed : alternatingPochSum (-1 / 4) (1 / 2) (1 / 4) = (3 / 4 : ℝ) * Real.sqrt 2 := by
    rw [show (1 / 4 : ℝ) = -(-1 / 4 : ℝ) by norm_num,
      alternatingPochSum_kummer_shift_b (by norm_num) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) - (-1 / 4) + 1 = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (1 / 2 : ℝ) / 2 + 1 = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (1 / 2 : ℝ) / 2 - (-1 / 4) + 1 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc (3 / 4 : ℝ) * Real.Gamma (3 / 4) * ((1 / 4 : ℝ) * Real.Gamma (1 / 4)) /
            ((1 / 2 * Real.sqrt Real.pi) * (1 / 2 * Real.sqrt Real.pi))
        = (3 / 16 : ℝ) * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) /
            ((1 / 4 : ℝ) * Real.sqrt Real.pi ^ 2) := by ring
      _ = (3 / 16 : ℝ) * (Real.sqrt 2 * Real.pi) / ((1 / 4 : ℝ) * Real.pi) := by
            rw [Gamma_one_fourth_mul_Gamma_three_fourths, hsqpi]
      _ = (3 / 4 : ℝ) * Real.sqrt 2 := by field_simp [Real.pi_ne_zero]; ring
  refine hasSum_negQuarter_example 28 (by norm_num)
    (fun j k ↦ ⟨by have := Nat.cast_nonneg (α := ℝ) j; have := Nat.cast_nonneg (α := ℝ) k; linarith,
      by positivity⟩) hseed (by ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [g2_negQuarter, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; push_cast
    rw [show 1 + (-1 / 4 : ℝ) + (1 / 4 + 2 * i) = 2 * i + 1 by ring,
      show 2 + (-1 / 4 : ℝ) + (1 / 4 + 2 * i) = 2 * i + 2 by ring,
      show 1 + (-1 / 4 : ℝ) + (1 / 4 + 2 * ((i : ℝ) + 1)) = 2 * i + 3 by ring]
    field_simp; ring
  · dsimp only [g1_negQuarter]
    rw [show 1 + (-1 / 4 : ℝ) + (1 / 4 + 2 * j) = 2 * j + 1 by ring]; field_simp; ring

/-- Example 4.42 (`\eqref{5sqrt3}`): accelerated series of rate `-1 / 4` for `5 * √3` obtained
from `(a, b, n) = (1/3, 1/2, -1/2)`. -/
theorem hasSum_rate_neg_quarter_sqrt3 :
    HasSum
      (fun j : ℕ ↦ (-(1 / 4 : ℝ)) ^ j *
        pochRatio [1 / 4, 2 / 3, 3 / 4, 5 / 6] [11 / 12, 1, 17 / 12, 3 / 2] j *
        (60 * (j : ℝ) ^ 2 + 51 * (j : ℝ) + 10))
      (5 * Real.sqrt 3) := by
  have hseed : alternatingPochSum (1 / 3) (1 / 2) (-1 / 2) = Real.sqrt 3 / 2 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
      alternatingPochSum_kummer_of_pos (by norm_num) (by norm_num) (by norm_num),
      show (1 / 3 : ℝ) - 1 / 2 + 1 = 5 / 6 by norm_num,
      show (1 / 3 : ℝ) / 2 + 1 = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (1 / 3 : ℝ) + 1 = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (1 / 3 : ℝ) / 2 - 1 / 2 + 1 = 2 / 3 by norm_num]
    calc Real.Gamma (5 / 6) * ((1 / 6 : ℝ) * Real.Gamma (1 / 6)) /
            ((1 / 3 : ℝ) * Real.Gamma (1 / 3) * Real.Gamma (2 / 3))
        = (1 / 6 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) /
            ((1 / 3 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3))) := by ring
      _ = (1 / 6 : ℝ) * (2 * Real.pi) / ((1 / 3 : ℝ) * (2 * Real.pi / Real.sqrt 3)) := by
            rw [Gamma_one_sixth_mul_Gamma_five_sixths, Gamma_one_third_mul_Gamma_two_thirds]
      _ = Real.sqrt 3 / 2 := by
            field_simp [Real.pi_ne_zero, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]; ring
  refine hasSum_negQuarter_example 10 (by norm_num)
    (fun j k ↦
      ⟨by have := Nat.cast_nonneg (α := ℝ) j; have := Nat.cast_nonneg (α := ℝ) k; linarith,
       by have := Nat.cast_nonneg (α := ℝ) j; have := Nat.cast_nonneg (α := ℝ) k; linarith⟩)
    hseed (by ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [g2_negQuarter, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; push_cast
    rw [show 1 + (1 / 3 : ℝ) + (-1 / 2 + 2 * i) = 2 * i + 5 / 6 by ring,
      show 2 + (1 / 3 : ℝ) + (-1 / 2 + 2 * i) = 2 * i + 11 / 6 by ring,
      show 1 + (1 / 2 : ℝ) + (-1 / 2 + 2 * i) = 2 * i + 1 by ring,
      show 2 + (1 / 2 : ℝ) + (-1 / 2 + 2 * i) = 2 * i + 2 by ring,
      show 1 + (1 / 3 : ℝ) + (-1 / 2 + 2 * ((i : ℝ) + 1)) = 2 * i + 17 / 6 by ring,
      show 1 + (1 / 2 : ℝ) + (-1 / 2 + 2 * ((i : ℝ) + 1)) = 2 * i + 3 by ring]
    field_simp; ring
  · dsimp only [g1_negQuarter]
    rw [show 1 + (1 / 3 : ℝ) + (-1 / 2 + 2 * j) = 2 * j + 5 / 6 by ring,
      show 1 + (1 / 2 : ℝ) + (-1 / 2 + 2 * j) = 2 * j + 1 by ring]; field_simp; ring

/-- Example 4.43 (`\eqref{motivatingcube1}`): accelerated series of rate `-1 / 4` for
`(1215 / 7) * 2^(1/3)` obtained from `(a, b, n) = (-5/6, 2/3, 5/6)`. -/
theorem hasSum_rate_neg_quarter_cbrt2 :
    HasSum
      (fun j : ℕ ↦ (-(1 / 4 : ℝ)) ^ j *
        pochRatio [2 / 3, 11 / 12, 17 / 12, 13 / 6] [1, 3 / 2, 7 / 4, 9 / 4] j *
        (360 * (j : ℝ) ^ 2 + 678 * (j : ℝ) + 299))
      ((1215 / 7 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hseed : alternatingPochSum (-5 / 6) (2 / 3) (5 / 6) =
      (27 / 28 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (5 / 6 : ℝ) = -(-5 / 6 : ℝ) by norm_num,
      alternatingPochSum_kummer_shift_b (by norm_num) (by norm_num) (by norm_num),
      show (2 / 3 : ℝ) - (-5 / 6) + 1 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq,
      show (2 / 3 : ℝ) / 2 + 1 = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 / 3 : ℝ) + 1 = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 / 3 : ℝ) / 2 - (-5 / 6) + 1 = 7 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have h2pow : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have h2mul : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_add zero_lt_two, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
    calc (1 / 2 + 1) * (1 / 2 * Real.sqrt Real.pi) * ((1 / 3 : ℝ) * Real.Gamma (1 / 3)) /
            ((2 / 3 : ℝ) * Real.Gamma (2 / 3) * ((1 / 6 + 1) * (1 / 6 * Real.Gamma (1 / 6))))
        = (1 / 4 : ℝ) * Real.sqrt Real.pi * Real.Gamma (1 / 3) /
            ((7 / 54 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (2 / 3))) := by ring
      _ = (1 / 4 : ℝ) * Real.sqrt Real.pi * Real.Gamma (1 / 3) /
            ((7 / 54 : ℝ) * (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) *
              Real.sqrt Real.pi)) := by rw [Gamma_one_sixth_mul_Gamma_two_thirds]
      _ = (27 / 28 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) /
            (2 : ℝ) ^ ((2 : ℝ) / 3) := by rw [h2mul]; field_simp [hG3, hpi, h2pow]; ring
      _ = (27 / 28 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by field_simp [h2pow]
  refine hasSum_negQuarter_example 180 (by norm_num)
    (fun j k ↦ ⟨by have := Nat.cast_nonneg (α := ℝ) j; have := Nat.cast_nonneg (α := ℝ) k; linarith,
      by positivity⟩) hseed (by ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [g2_negQuarter, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; push_cast
    rw [show 1 + (-5 / 6 : ℝ) + (5 / 6 + 2 * i) = 2 * i + 1 by ring,
      show 2 + (-5 / 6 : ℝ) + (5 / 6 + 2 * i) = 2 * i + 2 by ring,
      show 1 + (-5 / 6 : ℝ) + (5 / 6 + 2 * ((i : ℝ) + 1)) = 2 * i + 3 by ring]
    field_simp; ring
  · dsimp only [g1_negQuarter]
    rw [show 1 + (-5 / 6 : ℝ) + (5 / 6 + 2 * j) = 2 * j + 1 by ring]; field_simp; ring

end RateNegQuarter

/-! ### Section 4.9: Series of convergence rate `-1 / 27` -/

section RateNegTwentySeventh

/-- Quintic polynomial `p(x, y)` appearing in the step-2 recurrence for `{}_4F_3(x, x, x, 1;
x + y, x + y, x + y | 1)` (Section 4.9 `\label{notMarkov}` and Section 5 of `arXiv:2305.00626`). -/
def polyCubeRec (x y : ℝ) : ℝ :=
  28 * y ^ 5 + 2 * (39 * x + 1) * y ^ 4 + (87 * x ^ 2 - 3 * x - 2) * y ^ 3 +
    9 * x * (5 * x ^ 2 - 1) * y ^ 2 + 3 * x ^ 2 * (3 * x ^ 2 + 2 * x - 3) * y +
    3 * x ^ 3 * (x - 1)

/-- Unfolding lemma for `polyCubeRec`. -/
theorem polyCubeRec_def (x y : ℝ) :
    polyCubeRec x y =
      28 * y ^ 5 + 2 * (39 * x + 1) * y ^ 4 + (87 * x ^ 2 - 3 * x - 2) * y ^ 3 +
        9 * x * (5 * x ^ 2 - 1) * y ^ 2 + 3 * x ^ 2 * (3 * x ^ 2 + 2 * x - 3) * y +
        3 * x ^ 3 * (x - 1) := by
  rw [polyCubeRec]

private def polyCubeList (a : ℝ) : List ℝ :=
  [3 * a ^ 3 * (a - 1), 3 * a ^ 2 * (3 * a ^ 2 + 2 * a - 3),
    9 * a * (5 * a ^ 2 - 1), 87 * a ^ 2 - 3 * a - 2, 2 * (39 * a + 1), 28]

private lemma polyCubeRec_eq_evalPoly (a y : ℝ) :
    polyCubeRec a y = evalPoly (polyCubeList a) y := by
  dsimp only [polyCubeRec, polyCubeList, evalPoly]; ring

/-- Non-homogeneous term `g₁(n)` in the step-2 recurrence `\label{notMarkov}` for
`f(n) = ∑_{k=0}^∞ (a)_k^3 / (n)_k^3`. -/
def g1_negTwentySeventh (a n : ℝ) : ℝ :=
  polyCubeRec a (n - a) / (3 * (3 * (n - a) - 1) * (3 * (n - a) + 1) * n ^ 3)

/-- Unfolding lemma for `g1_negTwentySeventh`. -/
theorem g1_negTwentySeventh_def (a n : ℝ) :
    g1_negTwentySeventh a n =
      polyCubeRec a (n - a) / (3 * (3 * (n - a) - 1) * (3 * (n - a) + 1) * n ^ 3) := by
  rw [g1_negTwentySeventh]

/-- Homogeneous multiplier `g₂(n)` in the step-2 recurrence `\label{notMarkov}` for
`f(n) = ∑_{k=0}^∞ (a)_k^3 / (n)_k^3`. -/
def g2_negTwentySeventh (a n : ℝ) : ℝ :=
  -((n - a) ^ 3 * (n - a + 1) ^ 5) /
    (3 * (3 * (n - a) - 1) * (3 * (n - a) + 1) * n ^ 3 * (n + 1) ^ 3)

/-- Unfolding lemma for `g2_negTwentySeventh`. -/
theorem g2_negTwentySeventh_def (a n : ℝ) :
    g2_negTwentySeventh a n =
      -((n - a) ^ 3 * (n - a + 1) ^ 5) /
        (3 * (3 * (n - a) - 1) * (3 * (n - a) + 1) * n ^ 3 * (n + 1) ^ 3) := by
  rw [g2_negTwentySeventh]

private def certCubeC1 (a n : ℝ) : ℝ :=
  -3 * a ^ 3 + 3 * a ^ 4 + 9 * a ^ 2 * n - 33 * a ^ 3 * n + 9 * a ^ 4 * n - 9 * n ^ 2 +
    9 * a * n ^ 2 + 108 * a ^ 2 * n ^ 2 - 81 * a ^ 3 * n ^ 2 + 9 * a ^ 4 * n ^ 2 - 30 * n ^ 3 -
    111 * a * n ^ 3 + 270 * a ^ 2 * n ^ 3 - 75 * a ^ 3 * n ^ 3 + 3 * a ^ 4 * n ^ 3 + 42 * n ^ 4 -
    387 * a * n ^ 4 + 252 * a ^ 2 * n ^ 4 - 24 * a ^ 3 * n ^ 4 + 216 * n ^ 5 - 405 * a * n ^ 5 +
    81 * a ^ 2 * n ^ 5 + 231 * n ^ 6 - 138 * a * n ^ 6 + 78 * n ^ 7

private def certCubeC2 (a n : ℝ) : ℝ :=
  -6 * a ^ 3 - 9 * n + 18 * a * n + 45 * a ^ 2 * n - 18 * a ^ 3 * n - 27 * n ^ 2 - 72 * a * n ^ 2 +
    135 * a ^ 2 * n ^ 2 - 18 * a ^ 3 * n ^ 2 + 60 * n ^ 3 - 324 * a * n ^ 3 + 135 * a ^ 2 * n ^ 3 -
    6 * a ^ 3 * n ^ 3 + 252 * n ^ 4 - 360 * a * n ^ 4 + 45 * a ^ 2 * n ^ 4 + 261 * n ^ 5 -
    126 * a * n ^ 5 + 87 * n ^ 6

private def certCubeC3 (a n : ℝ) : ℝ :=
  -3 + 6 * a + 9 * a ^ 2 - 3 * n - 36 * a * n + 27 * a ^ 2 * n + 54 * n ^ 2 - 144 * a * n ^ 2 +
    27 * a ^ 2 * n ^ 2 + 150 * n ^ 3 - 156 * a * n ^ 3 + 9 * a ^ 2 * n ^ 3 + 141 * n ^ 4 -
    54 * a * n ^ 4 + 45 * n ^ 5

private def certCubeC4 (a n : ℝ) : ℝ :=
  3 - 9 * a + 18 * n - 27 * a * n + 36 * n ^ 2 - 27 * a * n ^ 2 + 30 * n ^ 3 - 9 * a * n ^ 3 +
    9 * n ^ 4

private def certCubeNum (a n k : ℝ) : ℝ :=
  n ^ 3 * ((n + 1) ^ 3 * polyCubeRec a (n - a) + certCubeC1 a n * k + certCubeC2 a n * k ^ 2 +
    certCubeC3 a n * k ^ 3 + certCubeC4 a n * k ^ 4)

private lemma certCube_valid (a n k : ℝ) :
    ((n - a) ^ 3 * (n - a + 1) ^ 5) * n ^ 3 * (n + 1) ^ 3 +
      (3 * (3 * (n - a) - 1) * (3 * (n - a) + 1) * n ^ 3 * (n + 1) ^ 3) *
        (n + k) ^ 3 * (n + k + 1) ^ 3 =
    (n + k + 1) ^ 3 * certCubeNum a n k - (a + k) ^ 3 * certCubeNum a n (k + 1) := by
  dsimp only [certCubeNum, polyCubeRec, certCubeC1, certCubeC2, certCubeC3, certCubeC4]; ring

/-- Step-2 recurrence `\label{notMarkov}` for `f(n) = ∑_{k=0}^∞ (a)_k^3 / (n)_k^3`. -/
theorem tsum_poch_cubed_step2_recurrence {a n : ℝ} (hn : 0 < n) (hconv : 1 < 3 * (n - a))
    (h1 : 3 * (n - a) - 1 ≠ 0) (h2 : 3 * (n - a) + 1 ≠ 0) :
    ∑' k : ℕ, (poch a k) ^ 3 / (poch n k) ^ 3 =
      g1_negTwentySeventh a n +
        g2_negTwentySeventh a n * ∑' k : ℕ, (poch a k) ^ 3 / (poch (n + 2) k) ^ 3 := by
  let p1 : ℝ := (n - a) ^ 3 * (n - a + 1) ^ 5
  let p2 : ℝ := 3 * (3 * (n - a) - 1) * (3 * (n - a) + 1) * n ^ 3 * (n + 1) ^ 3
  have hp2 : p2 ≠ 0 := by
    dsimp only [p2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2)
      (pow_ne_zero 3 hn.ne')) (pow_ne_zero 3 (by positivity))
  let Fcurr : ℕ → ℝ := fun k ↦ (poch a k) ^ 3 / (poch n k) ^ 3
  let Fnext : ℕ → ℝ := fun k ↦ (poch a k) ^ 3 / (poch (n + 2) k) ^ 3
  let G : ℕ → ℝ := fun k ↦ -Fcurr k * (certCubeNum a n k / (n + k) ^ 3)
  have hsum0 : Summable Fcurr := summable_poch_three_div_three (fun _ ↦ by positivity) hconv
  have hsum1 : Summable Fnext := summable_poch_three_div_three (fun _ ↦ by positivity) (by linarith)
  have hG0 : Tendsto G atTop (𝓝 0) := by
    refine (tendsto_poly_mul_poch_three_div_three_zero (a := a) (n := n)
      (q := fun k : ℕ ↦ -(certCubeNum a n k / (n + k) ^ 3))
      (fun _ ↦ by positivity) hconv ?_).congr fun k ↦ by dsimp only [G, Fcurr]; ring
    obtain ⟨M, hM⟩ := eventually_abs_evalPoly_div_ge
      [n ^ 3 * ((n + 1) ^ 3 * polyCubeRec a (n - a)), n ^ 3 * certCubeC1 a n,
        n ^ 3 * certCubeC2 a n, n ^ 3 * certCubeC3 a n, n ^ 3 * certCubeC4 a n]
      3 (by simp) 1 zero_lt_one (fun k : ℕ ↦ (n + k) ^ 3) (by
        filter_upwards with k; have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [abs_of_pos (by positivity)]
        exact (one_mul _).trans_le (pow_le_pow_left₀ hk_nn (by linarith : (k : ℝ) ≤ n + k) 3))
    refine ⟨M, hM.mono fun k hk ↦ ?_⟩
    rw [abs_neg]; convert hk using 2; dsimp only [certCubeNum, evalPoly]; ring
  have hdiff : ∀ k : ℕ, p1 * Fnext k + p2 * Fcurr k = G (k + 1) - G k := by
    intro k
    let D : ℝ := (n + k) ^ 3 * (n + k + 1) ^ 3
    have hD : D ≠ 0 := by dsimp only [D]; positivity
    have hshift : poch (n + 2) k = poch n k * ((n + k) * (n + k + 1)) / (n * (n + 1)) := by
      have hL1 := poch_succ_left n (k + 1); have hL2 := poch_succ_left (n + 1) k
      rw [show n + 1 + 1 = n + 2 by ring] at hL2
      rw [hL2, show k + 1 + 1 = (k + 1) + 1 by omega, poch_succ, poch_succ] at hL1
      push_cast at hL1; field_simp [hn.ne'] at hL1 ⊢; linear_combination -hL1
    have hPn : poch n k ≠ 0 := (poch_pos hn k).ne'
    have hFn : Fnext k * D = Fcurr k * (n ^ 3 * (n + 1) ^ 3) := by
      dsimp only [Fnext, Fcurr, D]; rw [hshift]; field_simp [hn.ne', hPn]
    have hGd : (G (k + 1) - G k) * D = Fcurr k * ((n + k + 1) ^ 3 * certCubeNum a n k -
        (a + k) ^ 3 * certCubeNum a n (k + 1)) := by
      dsimp only [G, Fcurr, D]; rw [poch_succ a k, poch_succ n k]; push_cast; field_simp [hPn]; ring
    apply mul_right_cancel₀ hD; rw [add_mul, mul_assoc, hFn, hGd]
    linear_combination (Fcurr k) * certCube_valid a n k
  have hrec := tsum_zeilberger_recurrence hsum0 hsum1 hG0 hp2 hdiff
  have hGzero : G 0 = -((n + 1) ^ 3 * polyCubeRec a (n - a)) := by
    dsimp only [G, Fcurr, certCubeNum]; simp [hn.ne']
  dsimp only [Fcurr, Fnext, g1_negTwentySeventh, g2_negTwentySeventh, p1, p2] at hrec ⊢
  rw [hGzero] at hrec; field_simp [hn.ne', h1, h2] at hrec ⊢; linear_combination hrec

/-- Step-2 acceleration of rate `-1 / 27` for `∑' k, (a)_k^3 / (n₀)_k^3`. -/
theorem hasSum_poch_cubed_accel {a n0 : ℝ} (hn0 : 0 < n0) (hconv : 1 < 3 * (n0 - a))
    (h1 : ∀ j : ℕ, 3 * (n0 + 2 * (j : ℝ) - a) - 1 ≠ 0)
    (h2 : ∀ j : ℕ, 3 * (n0 + 2 * (j : ℝ) - a) + 1 ≠ 0) :
    HasSum
      (fun j : ℕ ↦ (∏ i ∈ Finset.range j, g2_negTwentySeventh a (n0 + 2 * i)) *
        g1_negTwentySeventh a (n0 + 2 * j))
      (∑' k : ℕ, (poch a k) ^ 3 / (poch n0 k) ^ 3) := by
  let f : ℝ → ℝ := fun x ↦ ∑' k : ℕ, (poch a k) ^ 3 / (poch x k) ^ 3
  have hrec : ∀ j : ℕ, f (n0 + 2 * j) = g1_negTwentySeventh a (n0 + 2 * j) +
      g2_negTwentySeventh a (n0 + 2 * j) * f (n0 + 2 * (j + 1)) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h := tsum_poch_cubed_step2_recurrence (a := a) (n := n0 + 2 * (j : ℝ))
      (by linarith) (by linarith) (h1 j) (h2 j)
    dsimp only [f]; rw [show n0 + 2 * ((j : ℝ) + 1) = (n0 + 2 * j) + 2 by ring]; exact h
  have hg2_lim : Tendsto (fun j : ℕ ↦ g2_negTwentySeventh a (n0 + 2 * j))
      atTop (𝓝 (-(1 / 27 : ℝ))) := by
    have hnum := ((tendsto_affine_div_nat 2 (n0 - a)).pow 3).neg.mul
      ((tendsto_affine_div_nat 2 (n0 - a + 1)).pow 5)
    have hden' := (((tendsto_const_nhds (x := (3 : ℝ)).mul
      (tendsto_affine_div_nat 6 (3 * (n0 - a) - 1))).mul
      (tendsto_affine_div_nat 6 (3 * (n0 - a) + 1))).mul
      ((tendsto_affine_div_nat 2 n0).pow 3)).mul ((tendsto_affine_div_nat 2 (n0 + 1)).pow 3)
    exact tendsto_of_ne_zero ((hnum.div hden' (by norm_num)).trans_eq
      (congrArg 𝓝 (by norm_num : -(2 : ℝ) ^ 3 * 2 ^ 5 / (3 * 6 * 6 * 2 ^ 3 * 2 ^ 3) = -(1 / 27))))
      fun j hj0 ↦ by
        have hden0 : 3 * (3 * (n0 + 2 * (j : ℝ) - a) - 1) * (3 * (n0 + 2 * (j : ℝ) - a) + 1) *
            (n0 + 2 * (j : ℝ)) ^ 3 * (n0 + 2 * (j : ℝ) + 1) ^ 3 ≠ 0 := by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (h1 j)) (h2 j))
            (pow_ne_zero 3 (by linarith))) (pow_ne_zero 3 (by linarith))
        dsimp only [g2_negTwentySeventh, Pi.div_apply]
        rw [show 6 * (j : ℝ) + (3 * (n0 - a) - 1) = 3 * (n0 + 2 * (j : ℝ) - a) - 1 by ring,
          show 6 * (j : ℝ) + (3 * (n0 - a) + 1) = 3 * (n0 + 2 * (j : ℝ) - a) + 1 by ring,
          show 2 * (j : ℝ) + n0 = n0 + 2 * (j : ℝ) by ring,
          show 2 * (j : ℝ) + (n0 + 1) = n0 + 2 * (j : ℝ) + 1 by ring,
          show 2 * (j : ℝ) + (n0 - a) = n0 + 2 * (j : ℝ) - a by ring,
          show 2 * (j : ℝ) + (n0 - a + 1) = n0 + 2 * (j : ℝ) - a + 1 by ring]
        field_simp [hj0, hden0]
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f (n0 + 2 * j)| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_tsum_poch_three_div_three a
    refine ⟨M, ?_⟩; obtain ⟨K, hK⟩ := exists_nat_gt (|a| + 2 - n0)
    filter_upwards [eventually_ge_atTop K] with j hj
    have hK_le : (K : ℝ) ≤ j := Nat.cast_le.mpr hj; exact hM (n0 + 2 * j) (by linarith)
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |g1_negTwentySeventh a (n0 + 2 * j)| ≤ M := by
    have h2top : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
      Filter.tendsto_id.nsmul_atTop (by omega : 0 < 2)
    have hnum := (tendsto_evalPoly_div_pow (polyCubeList a) (n0 - a) 5
      (by dsimp [polyCubeList]; norm_num)).comp h2top
    have hden' := (((tendsto_const_nhds (x := (3 : ℝ)).mul
      (tendsto_affine_div_nat 6 (3 * (n0 - a) - 1))).mul
      (tendsto_affine_div_nat 6 (3 * (n0 - a) + 1))).mul ((tendsto_affine_div_nat 2 n0).pow 3))
    exact exists_abs_le_of_ne_zero ((hnum.const_mul 32).div hden' (by norm_num)) fun j hj0 ↦ by
      have h1j := h1 j; have h2j := h2 j
      have hnj : n0 + 2 * (j : ℝ) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) j; positivity
      dsimp only [g1_negTwentySeventh, Function.comp_apply, Pi.div_apply]; push_cast
      rw [polyCubeRec_eq_evalPoly, show n0 - a + 2 * (j : ℝ) = n0 + 2 * (j : ℝ) - a by ring,
        show 6 * (j : ℝ) + (3 * (n0 - a) - 1) = 3 * (n0 + 2 * (j : ℝ) - a) - 1 by ring,
        show 6 * (j : ℝ) + (3 * (n0 - a) + 1) = 3 * (n0 + 2 * (j : ℝ) - a) + 1 by ring,
        show 2 * (j : ℝ) + n0 = n0 + 2 * (j : ℝ) by ring]
      field_simp [hj0, h1j, h2j, hnj]; ring
  simpa [f] using hasSum_twoTermRecurrence_step2 hrec hg2_lim (by norm_num) hf_bdd hg1_bdd

/-- Example 4.44: Amdeberhan's series evaluation of rate `-1 / 27` for `24 * aperyConst`
obtained from `(a, n) = (1, 2)`. -/
theorem hasSum_rate_neg_27_apery_one :
    HasSum
      (fun j : ℕ ↦ (-(1 / 27 : ℝ)) ^ j * pochRatio [1, 1, 1] [4 / 3, 5 / 3, 2] j *
        ((56 * (j : ℝ) ^ 2 + 80 * (j : ℝ) + 29) / (2 * (j : ℝ) + 1) ^ 2))
      (24 * aperyConst) := by
  have hacc := (hasSum_poch_cubed_accel (a := 1) (n0 := 2) (by norm_num) (by norm_num)
    (fun j ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    (fun j ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith)).mul_left 24
  rw [tsum_poch_one_cubed_div_two_cubed] at hacc; refine hacc.congr_fun fun j ↦ ?_
  let w : ℕ → ℝ := fun i ↦
    (6 * (i : ℝ) + 2) * (6 * (i : ℝ) + 4) * ((i : ℝ) + 1) / (2 * (i : ℝ) + 1) ^ 3
  have hprod := prod_range_eq_pow_mul_pochRatio_mul_div
    (g := fun i ↦ g2_negTwentySeventh 1 (2 + 2 * i)) (u := [1, 1, 1]) (l := [4 / 3, 5 / 3, 2])
    (rate := -(1 / 27 : ℝ)) (w := w)
    (fun _ ↦ by dsimp only [w]; exact div_ne_zero (by positivity) (by positivity))
    (fun i ↦ by
      simp only [g2_negTwentySeventh, w, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      push_cast
      rw [show 3 * ((2 : ℝ) + 2 * i - 1) - 1 = 6 * i + 2 by ring,
        show 3 * ((2 : ℝ) + 2 * i - 1) + 1 = 6 * i + 4 by ring,
        show (2 : ℝ) + 2 * i + 1 = 2 * ((i : ℝ) + 1) + 1 by ring]
      field_simp [(by positivity : 6 * (i : ℝ) + 2 ≠ 0),
        (by positivity : 6 * (i : ℝ) + 4 ≠ 0), (by positivity : 2 * (i : ℝ) + 1 ≠ 0),
        (by positivity : 2 * ((i : ℝ) + 1) + 1 ≠ 0)]; ring) j
  rw [hprod]; dsimp only [g1_negTwentySeventh, polyCubeRec, w]
  rw [show 3 * ((2 : ℝ) + 2 * j - 1) - 1 = 6 * j + 2 by ring,
    show 3 * ((2 : ℝ) + 2 * j - 1) + 1 = 6 * j + 4 by ring]
  field_simp [(by positivity : 6 * (j : ℝ) + 2 ≠ 0), (by positivity : 6 * (j : ℝ) + 4 ≠ 0),
    (by positivity : 2 * (j : ℝ) + 1 ≠ 0)]; ring

/-- Example 4.45 (`\eqref{motivatingzeta1}`): accelerated series of rate `-1 / 27` for
`567 * aperyConst` obtained from `(a, n) = (1/2, 3/2)`. -/
theorem hasSum_rate_neg_27_apery_half :
    HasSum
      (fun j : ℕ ↦ (-(1 / 27 : ℝ)) ^ j *
        pochRatio [1 / 2, 1 / 2, 1 / 2, 1, 1, 1, 1, 1]
          [5 / 4, 5 / 4, 5 / 4, 4 / 3, 5 / 3, 7 / 4, 7 / 4, 7 / 4] j *
        (7168 * (j : ℝ) ^ 5 + 23168 * (j : ℝ) ^ 4 + 29584 * (j : ℝ) ^ 3 +
          18620 * (j : ℝ) ^ 2 + 5761 * (j : ℝ) + 698))
      (567 * aperyConst) := by
  have hacc := (hasSum_poch_cubed_accel (a := 1 / 2) (n0 := 3 / 2) (by norm_num) (by norm_num)
    (fun j ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    (fun j ↦ by have := Nat.cast_nonneg (α := ℝ) j; linarith)).mul_left 648
  rw [tsum_poch_half_cubed_div_three_halves_cubed,
    show (648 : ℝ) * ((7 / 8 : ℝ) * aperyConst) = 567 * aperyConst by ring] at hacc
  refine hacc.congr_fun fun j ↦ ?_
  let w : ℕ → ℝ := fun i ↦ (6 * (i : ℝ) + 2) * (6 * (i : ℝ) + 4) * (4 * (i : ℝ) + 3) ^ 3
  have hprod := prod_range_eq_pow_mul_pochRatio_mul_div
    (g := fun i ↦ g2_negTwentySeventh (1 / 2) (3 / 2 + 2 * i))
    (u := [1 / 2, 1 / 2, 1 / 2, 1, 1, 1, 1, 1])
    (l := [5 / 4, 5 / 4, 5 / 4, 4 / 3, 5 / 3, 7 / 4, 7 / 4, 7 / 4])
    (rate := -(1 / 27 : ℝ)) (w := w) (fun _ ↦ by dsimp only [w]; positivity)
    (fun i ↦ by
      simp only [g2_negTwentySeventh, w, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      push_cast
      rw [show 3 * ((3 / 2 : ℝ) + 2 * i - 1 / 2) - 1 = 6 * i + 2 by ring,
        show 3 * ((3 / 2 : ℝ) + 2 * i - 1 / 2) + 1 = 6 * i + 4 by ring,
        show (3 / 2 : ℝ) + 2 * i = (4 * i + 3) / 2 by ring]
      field_simp [(by positivity : 6 * (i : ℝ) + 2 ≠ 0),
        (by positivity : 6 * (i : ℝ) + 4 ≠ 0), (by positivity : 4 * (i : ℝ) + 3 ≠ 0),
        (by positivity : 4 * ((i : ℝ) + 1) + 3 ≠ 0)]; ring) j
  rw [hprod]; dsimp only [g1_negTwentySeventh, polyCubeRec, w]
  rw [show 3 * ((3 / 2 : ℝ) + 2 * j - 1 / 2) - 1 = 6 * j + 2 by ring,
    show 3 * ((3 / 2 : ℝ) + 2 * j - 1 / 2) + 1 = 6 * j + 4 by ring,
    show (3 / 2 : ℝ) + 2 * j = (4 * j + 3) / 2 by ring]
  field_simp [(by positivity : 6 * (j : ℝ) + 2 ≠ 0), (by positivity : 6 * (j : ℝ) + 4 ≠ 0),
    (by positivity : 4 * (j : ℝ) + 3 ≠ 0)]; ring

end RateNegTwentySeventh

end Papers.arxiv_2305_00626

end

end
