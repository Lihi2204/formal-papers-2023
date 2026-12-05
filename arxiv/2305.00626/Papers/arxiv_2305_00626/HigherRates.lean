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
# Higher-Rate Series Accelerations (`27 / 256` and `108 / 3125`)

Formalization of Sections 4.3 and 4.4 of Campbell and Levrie (`arXiv:2305.00626`): Zeilberger-based
series accelerations of convergence rates `27 / 256` and `108 / 3125` and all six Chu-style
series evaluations (Examples 4.21–4.26).

## Main declarations

* Section 4.3: `hasSum_rate_27_256_quarter`,
  `hasSum_rate_27_256_half`, `hasSum_rate_27_256_sixth`.
* Section 4.4: `hasSum_rate_108_3125_half`,
  `hasSum_rate_108_3125_third`, `hasSum_rate_108_3125_quarter`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`), Sections 4.3 and 4.4.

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

private lemma gamma_three_sub_mul_of_add_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : Real.Gamma (3 - a) * Real.Gamma (3 - b) =
      (1 + a) * a * (1 + b) * b * (Real.Gamma a * Real.Gamma b) := by
  rw [show 3 - a = (1 + b) + 1 by linarith, Real.Gamma_add_one (by linarith),
    show 1 + b = b + 1 by ring, Real.Gamma_add_one hb.ne',
    show 3 - b = (1 + a) + 1 by linarith, Real.Gamma_add_one (by linarith),
    show 1 + a = a + 1 by ring, Real.Gamma_add_one ha.ne']; ring

private lemma tsum_poch_one_three_of_add_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : ∑' k : ℕ, poch a k * poch b k / (poch 1 k * poch 3 k) =
      2 / ((1 + a) * a * (1 + b) * b * (Real.Gamma a * Real.Gamma b)) := by
  have hg := tsum_poch_two_div_one_eq_Gamma (a := a) (b := b) (c := 3)
    (fun _ ↦ by positivity) (by linarith)
  rw [tsum_congr (fun k ↦ by ring : ∀ k : ℕ,
      poch a k * poch b k / (poch 1 k * poch 3 k) = poch a k * poch b k / (poch 3 k * poch 1 k)),
    hg, show (3 : ℝ) - a - b = 2 by linarith, gamma_three_sub_mul_of_add_eq_one ha hb hab,
    show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; ring

private lemma tsum_poch_two_three_of_add_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    ∑' k : ℕ, poch a k * poch b k / (poch (2 * (1 : ℝ)) k * poch (3 * (1 : ℝ)) k) =
      4 / ((1 + a) * (1 + b) * (a * b) ^ 2 * (Real.Gamma a * Real.Gamma b)) - 2 / (a * b) := by
  have hg := tsum_poch_two_div_two_three_eq_Gamma (a := a) (b := b)
    (by linarith) (by linarith) (by linarith)
  simp only [show 2 * (1 : ℝ) = 2 by norm_num, show 3 * (1 : ℝ) = 3 by norm_num]
  rw [hg, Real.Gamma_two, show (4 : ℝ) - a - b = 3 by linarith,
    gamma_three_sub_mul_of_add_eq_one ha hb hab, show (3 : ℝ) = 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_two,
    show a - 1 = -b by linarith, show b - 1 = -a by linarith]
  have hga : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hgb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  field_simp [ha.ne', hb.ne', hga, hgb]; ring

private lemma choose_ne_zero {n k : ℕ} (hk : k ≤ n) : (Nat.choose n k : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'

private lemma choose_real_eq {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k : ℝ) * ((k ! : ℝ) * ((n - k)! : ℝ)) = (n ! : ℝ) := by
  rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma fact_succ_real (m : ℕ) : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring

private lemma fact_two_succ_real (m : ℕ) :
    ((2 * (m + 1))! : ℝ) = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * ((2 * m)! : ℝ) := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

private lemma choose_two_mul_succ (m : ℕ) :
    (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * (Nat.choose (2 * m) m : ℝ) := by
  have h1 := choose_real_eq (by omega : m + 1 ≤ 2 * (m + 1))
  have h2 := choose_real_eq (by omega : m ≤ 2 * m)
  rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h1; rw [show 2 * m - m = m by omega] at h2
  rw [fact_two_succ_real, ← h2, fact_succ_real] at h1
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero] at h1 ⊢; linarith

private lemma choose_three_mul_succ (m : ℕ) :
    (Nat.choose (3 * (m + 1)) (m + 1) : ℝ) =
      (3 * (3 * (m : ℝ) + 1) * (3 * (m : ℝ) + 2) /
        (2 * (((m : ℝ) + 1) * (2 * (m : ℝ) + 1)))) * (Nat.choose (3 * m) m : ℝ) := by
  have h1 := choose_real_eq (by omega : m + 1 ≤ 3 * (m + 1))
  have h2 := choose_real_eq (by omega : m ≤ 3 * m)
  rw [show 3 * (m + 1) - (m + 1) = 2 * (m + 1) by omega] at h1
  rw [show 3 * m - m = 2 * m by omega] at h2
  have hf3 : ((3 * (m + 1))! : ℝ) =
      (3 * (m : ℝ) + 3) * (3 * (m : ℝ) + 2) * (3 * (m : ℝ) + 1) * ((3 * m)! : ℝ) := by
    rw [show 3 * (m + 1) = ((3 * m + 1) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hf3, ← h2, fact_succ_real, fact_two_succ_real] at h1
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero] at h1 ⊢; linear_combination h1

private lemma choose_four_mul_succ (m : ℕ) :
    (Nat.choose (4 * (m + 1)) (2 * (m + 1)) : ℝ) =
      (2 * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) / ((2 * (m : ℝ) + 1) * ((m : ℝ) + 1))) *
        (Nat.choose (4 * m) (2 * m) : ℝ) := by
  have h1 := choose_real_eq (by omega : 2 * (m + 1) ≤ 4 * (m + 1))
  have h2 := choose_real_eq (by omega : 2 * m ≤ 4 * m)
  rw [show 4 * (m + 1) - 2 * (m + 1) = 2 * (m + 1) by omega] at h1
  rw [show 4 * m - 2 * m = 2 * m by omega] at h2
  have hf4 : ((4 * (m + 1))! : ℝ) =
      (4 * (m : ℝ) + 4) * (4 * (m : ℝ) + 3) * (4 * (m : ℝ) + 2) * (4 * (m : ℝ) + 1) *
        ((4 * m)! : ℝ) := by
    rw [show 4 * (m + 1) = (((4 * m + 1) + 1) + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hf4, ← h2, fact_two_succ_real] at h1
  field_simp [Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero] at h1 ⊢
  apply mul_right_cancel₀ (show 2 * (2 * (m : ℝ) + 1) ≠ 0 by positivity)
  linear_combination (1 / 2 : ℝ) * h1

end Helpers

/-! ### Section 4.3: Series of convergence rate `27 / 256` -/

section Rate27Div256

private structure CertF3 where
  p1 : List ℝ
  p2 : List ℝ
  c0 : List ℝ
  c1 : List ℝ
  c2 : List ℝ
  c3 : List ℝ

private def CertF3.numC (cert : CertF3) (n k : ℝ) : ℝ :=
  evalPoly cert.c0 n + evalPoly cert.c1 n * k +
    evalPoly cert.c2 n * k ^ 2 + evalPoly cert.c3 n * k ^ 3

private def CertF3.g1 (cert : CertF3) (n : ℝ) : ℝ :=
  -(evalPoly cert.c0 n / (3 * n * (3 * n + 1))) / evalPoly cert.p2 n

private def CertF3.g2 (cert : CertF3) (n : ℝ) : ℝ := -evalPoly cert.p1 n / evalPoly cert.p2 n

private def CertF3.Valid (cert : CertF3) (a b : ℝ) : Prop :=
  ∀ n k : ℝ,
    evalPoly cert.p1 n * n * (3 * n) * (3 * n + 1) * (3 * n + 2) +
      evalPoly cert.p2 n * (n + k) * (3 * n + k) * (3 * n + k + 1) * (3 * n + k + 2) =
    (a + k) * (b + k) * cert.numC n (k + 1) - (n + k) * (3 * n + k + 2) * cert.numC n k

private lemma tsum_F3_recurrence_of_cert {cert : CertF3} {a b n : ℝ}
    (hcert : cert.Valid a b) (hn_pos : 0 < n) (hp2 : evalPoly cert.p2 n ≠ 0)
    (hconv0 : 1 < 4 * n - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch n k * poch (3 * n) k) =
      cert.g1 n + cert.g2 n *
        ∑' k : ℕ, poch a k * poch b k / (poch (n + 1) k * poch (3 * (n + 1)) k) := by
  let Fcurr : ℕ → ℝ := fun k ↦ poch a k * poch b k / (poch n k * poch (3 * n) k)
  let Fnext : ℕ → ℝ := fun k ↦ poch a k * poch b k / (poch (n + 1) k * poch (3 * (n + 1)) k)
  let G : ℕ → ℝ := fun k ↦ Fcurr k * (cert.numC n k / ((3 * n + k) * (3 * n + k + 1)))
  have hsum0 : Summable Fcurr :=
    summable_poch_two_div_two (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith)
  have hsum1 : Summable Fnext :=
    summable_poch_two_div_two (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith)
  have hG0 : Tendsto G atTop (𝓝 0) := by
    refine (tendsto_poly_mul_poch_two_div_two_zero (a := a) (b := b) (c := n) (d := 3 * n)
      (q := fun k : ℕ ↦ cert.numC n k / ((3 * n + k) * (3 * n + k + 1)))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith) ?_).congr
        fun k ↦ by dsimp only [G, Fcurr]; ring
    obtain ⟨M, hM⟩ := eventually_abs_evalPoly_div_ge
      [evalPoly cert.c0 n, evalPoly cert.c1 n, evalPoly cert.c2 n, evalPoly cert.c3 n]
      2 (by simp) 1 zero_lt_one (fun k : ℕ ↦ (3 * n + k) * (3 * n + k + 1)) (by
        filter_upwards with k; have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [abs_of_pos (by positivity)]
        calc 1 * (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := by ring
          _ ≤ (3 * n + k) * (3 * n + k + 1) :=
              mul_le_mul (by linarith) (by linarith) hk_nn (by positivity))
    refine ⟨M, hM.mono fun k hk ↦ ?_⟩; convert hk using 2; dsimp only [CertF3.numC, evalPoly]; ring
  have hdiff : ∀ k : ℕ, evalPoly cert.p1 n * Fnext k + evalPoly cert.p2 n * Fcurr k =
      G (k + 1) - G k := by
    intro k
    let D : ℝ := (n + k) * (3 * n + k) * (3 * n + k + 1) * (3 * n + k + 2)
    have hD : D ≠ 0 := by dsimp only [D]; positivity
    have hshift_n : poch (n + 1) k = poch n k * (n + k) / n := by
      have h1 := poch_succ n k; have h2 := poch_succ_left n k; field_simp [hn_pos.ne']; linarith
    have hshift_3n := poch_three_mul_succ_eq hn_pos.ne'
      (show 3 * n + 1 ≠ 0 by positivity) (show 3 * n + 2 ≠ 0 by positivity) k
    have hPn : poch n k ≠ 0 := (poch_pos hn_pos k).ne'
    have hP3n : poch (3 * n) k ≠ 0 := (poch_pos (by positivity) k).ne'
    have hFn : Fnext k * D = Fcurr k * (n * (3 * n) * (3 * n + 1) * (3 * n + 2)) := by
      dsimp only [Fnext, Fcurr, D]; rw [hshift_n, hshift_3n]; field_simp [hn_pos.ne', hPn, hP3n]
    have hGd : (G (k + 1) - G k) * D = Fcurr k * ((a + k) * (b + k) * cert.numC n (k + 1) -
        (n + k) * (3 * n + k + 2) * cert.numC n k) := by
      dsimp only [G, Fcurr, D]
      rw [poch_succ a k, poch_succ b k, poch_succ n k, poch_succ (3 * n) k]; push_cast
      simp only [add_assoc]; field_simp [hPn, hP3n]; ring
    apply mul_right_cancel₀ hD; rw [add_mul, mul_assoc, hFn, hGd]
    linear_combination (Fcurr k) * hcert n k
  have hrec := tsum_zeilberger_recurrence hsum0 hsum1 hG0 hp2 hdiff
  have hGzero : G 0 = evalPoly cert.c0 n / (3 * n * (3 * n + 1)) := by
    dsimp only [G, Fcurr, CertF3.numC]; simp
  dsimp only [Fcurr, Fnext, CertF3.g1, CertF3.g2] at hrec ⊢; rw [hGzero] at hrec
  linear_combination hrec

private lemma hasSum_F3_example (cert : CertF3) (a b mult w0 seed target : ℝ)
    {u l : List ℝ} {P w : ℕ → ℝ} {d : ℕ}
    (hseed : ∑' k : ℕ, poch a k * poch b k / (poch 1 k * poch 3 k) = seed)
    (hcert : cert.Valid a b) (hconv0 : 1 < 4 * (1 : ℝ) - a - b)
    (hp1_len : cert.p1.length ≤ d + 1) (hp2_len : cert.p2.length ≤ d + 1)
    (hlead1 : cert.p1.getD d 0 = 27 / 64) (hlead2 : cert.p2.getD d 0 = -4)
    (hc0_len : cert.c0.length ≤ d + 3) (hp2 : ∀ j : ℕ, evalPoly cert.p2 ((1 : ℝ) + j) ≠ 0)
    (hw : ∀ i : ℕ, w i ≠ 0) (hw0 : w 0 = w0) (hmult : mult * seed = target)
    (hstep_g2 : ∀ i : ℕ, cert.g2 ((1 : ℝ) + i) * w (i + 1) = (27 / 256 : ℝ) *
      ((u.map (fun x ↦ x + (i : ℝ))).prod / (l.map (fun x ↦ x + (i : ℝ))).prod) * w i)
    (hstep_g1 : ∀ j : ℕ, mult * w0 * cert.g1 ((1 : ℝ) + j) = P j * w j) :
    HasSum (fun j : ℕ ↦ (27 / 256 : ℝ) ^ j * pochRatio u l j * P j) target := by
  have hg2_lim : Tendsto (fun j : ℕ ↦ cert.g2 ((1 : ℝ) + j)) atTop (𝓝 (27 / 256)) := by
    have hnum := (tendsto_evalPoly_div_pow cert.p1 1 d hp1_len).neg
    have hden := tendsto_evalPoly_div_pow cert.p2 1 d hp2_len
    rw [hlead1] at hnum; rw [hlead2] at hden
    exact tendsto_of_ne_zero ((hnum.div hden (by norm_num)).trans_eq
      (congrArg 𝓝 (by norm_num : -(27 / 64 : ℝ) / (-4) = 27 / 256))) fun j hj0 ↦ by
        have hp2j := hp2 j; dsimp only [CertF3.g2, Pi.div_apply]; field_simp [hj0, hp2j]
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |cert.g1 ((1 : ℝ) + j)| ≤ M := by
    have hnum := (tendsto_evalPoly_div_pow cert.c0 1 (d + 2) hc0_len).neg
    have hden := ((tendsto_const_nhds (x := (3 : ℝ)).mul (tendsto_affine_div_nat 1 1)).mul
      (tendsto_affine_div_nat 3 4)).mul (tendsto_evalPoly_div_pow cert.p2 1 d hp2_len)
    rw [hlead2] at hden
    exact exists_abs_le_of_ne_zero (hnum.div hden (by norm_num)) fun j hj0 ↦ by
      have hp2j := hp2 j; dsimp only [CertF3.g1, Pi.div_apply]; rw [pow_add, pow_two]
      field_simp [hj0, hp2j]; ring
  let f : ℕ → ℝ := fun j ↦
    ∑' k : ℕ, poch a k * poch b k / (poch ((1 : ℝ) + j) k * poch (3 * ((1 : ℝ) + j)) k)
  have hrec : ∀ j : ℕ, f j = cert.g1 ((1 : ℝ) + j) + cert.g2 ((1 : ℝ) + j) * f (j + 1) :=
    fun j ↦ by
      have h := tsum_F3_recurrence_of_cert hcert (by positivity) (hp2 j)
        (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
      dsimp only [f]; push_cast; rw [show (1 : ℝ) + ((j : ℝ) + 1) = ((1 : ℝ) + j) + 1 by ring]
      exact h
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f j| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two a b
    refine ⟨M, ?_⟩; obtain ⟨K, hK⟩ := exists_nat_gt (max |a| |b| + 2 - 1)
    filter_upwards [eventually_ge_atTop K] with j hj
    have hj_ge : (K : ℝ) ≤ j := Nat.cast_le.mpr hj
    exact hM ((1 : ℝ) + j) (3 * ((1 : ℝ) + j)) (by linarith) (by linarith)
  have hacc := (hasSum_twoTermRecurrence_of_tendsto_g2
    hrec hg2_lim (by norm_num) hf_bdd hg1_bdd).mul_left mult
  have hf0 : f 0 = seed := by simpa [f] using hseed
  rw [hf0, hmult] at hacc; refine hacc.congr_fun fun j ↦ ?_
  have hprod := prod_range_eq_pow_mul_pochRatio_mul_div (u := u) (l := l)
    (w := fun i ↦ (w i)⁻¹) (fun i ↦ inv_ne_zero (hw i))
    (fun i ↦ by
      have h1 := hstep_g2 i; have hwi := hw i; have hwi1 := hw (i + 1)
      calc cert.g2 ((1 : ℝ) + i) = (cert.g2 ((1 : ℝ) + i) * w (i + 1)) / w (i + 1) := by
            field_simp [hwi1]
        _ = (27 / 256 : ℝ) *
              ((u.map (fun x ↦ x + (i : ℝ))).prod / (l.map (fun x ↦ x + (i : ℝ))).prod) *
              ((w (i + 1))⁻¹ / (w i)⁻¹) := by rw [h1]; field_simp [hwi, hwi1]) j
  have hwj := hw j; have hw0_ne : w0 ≠ 0 := hw0 ▸ hw 0
  calc (27 / 256 : ℝ) ^ j * pochRatio u l j * P j
      = (27 / 256 : ℝ) ^ j * pochRatio u l j * (P j * w j) / w j := by field_simp [hwj]
    _ = mult * ((∏ i ∈ Finset.range j, cert.g2 ((1 : ℝ) + i)) * cert.g1 ((1 : ℝ) + j)) := by
        rw [hprod, hw0, ← hstep_g1 j]; field_simp [hwj, hw0_ne]

private def certF3_quarter : CertF3 where
  p1 := [-35 / 262144, 1 / 6144, 1027 / 49152, -3 / 128, -249 / 1024, 0, 27 / 64]
  p2 := [0, 0, 0, 4 / 9, 10 / 9, -2, -4]
  c0 := [0, 0, -19 / 8192, 959 / 49152, -31969 / 49152, -1583 / 384, 103 / 512,
    1839 / 64, 2061 / 64]
  c1 := [0, 0, -1 / 512, -2201 / 9216, -12661 / 9216, 3025 / 768, 1765 / 64, 465 / 16]
  c2 := [0, 0, 0, -1 / 24, 269 / 144, 145 / 16, 37 / 4]
  c3 := [0, 0, 0, 2 / 9, 1, 1]

private def certF3_half : CertF3 where
  p1 := [1 / 49152, 0, -5 / 3072, 0, 59 / 1536, 0, -15 / 64, 0, 27 / 64]
  p2 := [0, 0, 0, -1 / 36, -5 / 72, 41 / 72, 49 / 36, -2, -4]
  c0 := [0, 0, 5 / 18432, -35 / 36864, 1373 / 36864, 2705 / 9216, -1535 / 3072,
    -4207 / 768, -373 / 256, 1839 / 64, 2061 / 64]
  c1 := [0, 0, 1 / 4608, 145 / 9216, 287 / 3072, -323 / 768, -3377 / 1152,
    433 / 192, 1765 / 64, 465 / 16]
  c2 := [0, 0, 0, 1 / 288, -7 / 64, -113 / 192, 47 / 36, 145 / 16, 37 / 4]
  c3 := [0, 0, 0, -1 / 72, -1 / 16, 23 / 144, 1, 1]

private def certF3_sixth : CertF3 where
  p1 := [9625 / 2902376448, -25 / 2519424, -23785 / 20155392, 13 / 3888,
    1457 / 41472, -1 / 24, -19 / 64, 0, 27 / 64]
  p2 := certF3_half.p2
  c0 := [0, 0, 1025 / 13436928, -3535 / 2985984, 120625 / 2985984, 22193 / 82944,
    -65309 / 82944, -14425 / 2304, -1603 / 768, 1839 / 64, 2061 / 64]
  c1 := [0, 0, 25 / 373248, 10793 / 746496, 709 / 9216, -11089 / 20736, -413 / 128,
    1163 / 576, 1765 / 64, 465 / 16]
  c2 := [0, 0, 0, 5 / 2592, -635 / 5184, -359 / 576, 23 / 18, 145 / 16, 37 / 4]
  c3 := certF3_half.c3

private lemma certF3_quarter_p2_factor (n : ℝ) : evalPoly certF3_quarter.p2 n =
    -(2 / 9 : ℝ) * n ^ 3 * (2 * n - 1) * (3 * n + 1) * (3 * n + 2) := by
  dsimp only [certF3_quarter, evalPoly]; ring

private lemma certF3_half_p2_factor (n : ℝ) : evalPoly certF3_half.p2 n =
    -(1 / 72 : ℝ) * n ^ 3 * (2 * n - 1) * (3 * n + 1) * (3 * n + 2) *
      (4 * n - 1) * (4 * n + 1) := by
  dsimp only [certF3_half, evalPoly]; ring

private lemma certF3_quarter_p2_ne (j : ℕ) : evalPoly certF3_quarter.p2 ((1 : ℝ) + j) ≠ 0 := by
  rw [certF3_quarter_p2_factor]; have h1 : 0 < 2 * ((1 : ℝ) + j) - 1 := by linarith
  positivity

private lemma certF3_half_p2_ne (j : ℕ) : evalPoly certF3_half.p2 ((1 : ℝ) + j) ≠ 0 := by
  rw [certF3_half_p2_factor]; have h1 : 0 < 2 * ((1 : ℝ) + j) - 1 := by linarith
  have h2 : 0 < 4 * ((1 : ℝ) + j) - 1 := by linarith
  positivity

/-- Example 4.21 (`\eqref{motivatingnewrate}`): accelerated series of rate `27 / 256` for
`33554432 * √2 / (105 * π)` obtained from `(a, b, n) = (1/4, 3/4, 1)`. -/
theorem hasSum_rate_27_256_quarter :
    HasSum
      (fun j : ℕ ↦ (27 / 256 : ℝ) ^ j *
        pochRatio [1 / 4, 3 / 4, 11 / 12, 13 / 12, 17 / 12, 19 / 12]
          [1, 3 / 2, 5 / 3, 2, 2, 7 / 3] j *
        (175872 * (j : ℝ) ^ 4 + 684544 * (j : ℝ) ^ 3 + 979360 * (j : ℝ) ^ 2 +
          609312 * (j : ℝ) + 138567))
      (33554432 * Real.sqrt 2 / (105 * Real.pi)) := by
  have hseed : ∑' k : ℕ, poch (1 / 4) k * poch (3 / 4) k / (poch 1 k * poch 3 k) =
      256 * Real.sqrt 2 / (105 * Real.pi) := by
    rw [tsum_poch_one_three_of_add_eq_one (by norm_num) (by norm_num) (by norm_num),
      Gamma_one_fourth_mul_Gamma_three_fourths, div_eq_div_iff (by positivity) (by positivity)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (2 : ℝ) * (105 * Real.pi) = 105 * Real.pi * (Real.sqrt 2 ^ 2) := by rw [hsq2]; ring
      _ = 256 * Real.sqrt 2 * ((1 + 1 / 4) * (1 / 4) * (1 + 3 / 4) * (3 / 4) *
            (Real.sqrt 2 * Real.pi)) := by ring
  refine hasSum_F3_example certF3_quarter (1 / 4) (3 / 4) 131072 (1 / 4) _ _ (d := 6)
    (w := fun i ↦ (((i : ℝ) + 1) ^ 2 * (2 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4))⁻¹) hseed
    (fun n k ↦ by simp only [CertF3.numC, certF3_quarter, evalPoly]; ring)
    (by norm_num) (by simp [certF3_quarter]) (by simp [certF3_quarter])
    (by dsimp [certF3_quarter, List.getD]; norm_num)
    (by dsimp [certF3_quarter, List.getD]; norm_num) (by simp [certF3_quarter])
    certF3_quarter_p2_ne (fun _ ↦ by positivity) (by norm_num) (by ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [CertF3.g2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [certF3_quarter_p2_factor, show 2 * ((1 : ℝ) + i) - 1 = 2 * i + 1 by ring]
    push_cast; dsimp only [certF3_quarter, evalPoly]; field_simp; ring
  · dsimp only [CertF3.g1]
    rw [certF3_quarter_p2_factor, show 2 * ((1 : ℝ) + j) - 1 = 2 * j + 1 by ring]
    dsimp only [certF3_quarter, evalPoly]; field_simp; ring

/-- Example 4.22: accelerated series of rate `27 / 256` for `327680 / π` obtained from
`(a, b, n) = (1/2, 1/2, 1)`. -/
theorem hasSum_rate_27_256_half :
    HasSum
      (fun j : ℕ ↦ (27 / 256 : ℝ) ^ j *
        pochRatio [1 / 2, 1 / 2, 5 / 6, 5 / 6, 7 / 6, 7 / 6, 3 / 2]
          [1, 5 / 3, 7 / 4, 2, 2, 9 / 4, 7 / 3] j *
        (131904 * (j : ℝ) ^ 6 + 777216 * (j : ℝ) ^ 5 + 1886448 * (j : ℝ) ^ 4 +
          2413504 * (j : ℝ) ^ 3 + 1716268 * (j : ℝ) ^ 2 + 643120 * (j : ℝ) + 99225))
      (327680 / Real.pi) := by
  have hseed : ∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch 1 k * poch 3 k) =
      32 / (9 * Real.pi) := by
    rw [tsum_poch_one_three_of_add_eq_one (by norm_num) (by norm_num) (by norm_num),
      Real.Gamma_one_half_eq, div_eq_div_iff (by positivity) (by positivity)]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc (2 : ℝ) * (9 * Real.pi) = 18 * Real.sqrt Real.pi ^ 2 := by rw [hsq]; ring
      _ = 32 * ((1 + 1 / 2) * (1 / 2) * (1 + 1 / 2) * (1 / 2) *
            (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
  refine hasSum_F3_example certF3_half (1 / 2) (1 / 2) 92160 (1 / 60) _ _ (d := 8)
    (w := fun i ↦ (((i : ℝ) + 1) ^ 2 * (2 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4) *
      (4 * (i : ℝ) + 3) * (4 * (i : ℝ) + 5))⁻¹) hseed
    (fun n k ↦ by simp only [CertF3.numC, certF3_half, evalPoly]; ring)
    (by norm_num) (by simp [certF3_half]) (by simp [certF3_half])
    (by dsimp [certF3_half, List.getD]; norm_num)
    (by dsimp [certF3_half, List.getD]; norm_num) (by simp [certF3_half])
    certF3_half_p2_ne (fun _ ↦ by positivity) (by norm_num) (by ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [CertF3.g2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [certF3_half_p2_factor, show 2 * ((1 : ℝ) + i) - 1 = 2 * i + 1 by ring,
      show 4 * ((1 : ℝ) + i) - 1 = 4 * i + 3 by ring]
    push_cast; dsimp only [certF3_half, evalPoly]; field_simp; ring
  · dsimp only [CertF3.g1]
    rw [certF3_half_p2_factor, show 2 * ((1 : ℝ) + j) - 1 = 2 * j + 1 by ring,
      show 4 * ((1 : ℝ) + j) - 1 = 4 * j + 3 by ring]
    dsimp only [certF3_half, evalPoly]; field_simp; ring

/-- Example 4.23: accelerated series of rate `27 / 256` for `17414258688 / (77 * π)` obtained
from `(a, b, n) = (1/6, 5/6, 1)`. -/
theorem hasSum_rate_27_256_sixth :
    HasSum
      (fun j : ℕ ↦ (27 / 256 : ℝ) ^ j *
        pochRatio [1 / 6, 13 / 18, 5 / 6, 17 / 18, 19 / 18, 23 / 18, 25 / 18, 29 / 18]
          [1, 3 / 2, 5 / 3, 7 / 4, 2, 2, 9 / 4, 7 / 3] j *
        (96158016 * (j : ℝ) ^ 6 + 566590464 * (j : ℝ) ^ 5 + 1373338800 * (j : ℝ) ^ 4 +
          1751461056 * (j : ℝ) ^ 3 + 1238515308 * (j : ℝ) ^ 2 +
          459977904 * (j : ℝ) + 70018325))
      (17414258688 / (77 * Real.pi)) := by
  have hseed : ∑' k : ℕ, poch (1 / 6) k * poch (5 / 6) k / (poch 1 k * poch 3 k) =
      1296 / (385 * Real.pi) := by
    rw [tsum_poch_one_three_of_add_eq_one (by norm_num) (by norm_num) (by norm_num),
      Gamma_one_sixth_mul_Gamma_five_sixths, div_eq_div_iff (by positivity) (by positivity)]; ring
  refine hasSum_F3_example certF3_sixth (1 / 6) (5 / 6) 67184640 (1 / 60) _ _ (d := 8)
    (w := fun i ↦ (((i : ℝ) + 1) ^ 2 * (2 * (i : ℝ) + 1) * (3 * (i : ℝ) + 4) *
      (4 * (i : ℝ) + 3) * (4 * (i : ℝ) + 5))⁻¹) hseed
    (fun n k ↦ by simp only [CertF3.numC, certF3_sixth, certF3_half, evalPoly]; ring)
    (by norm_num) (by simp [certF3_sixth]) (by simp [certF3_sixth, certF3_half])
    (by dsimp [certF3_sixth, List.getD]; norm_num)
    (by dsimp [certF3_sixth, certF3_half, List.getD]; norm_num)
    (by simp [certF3_sixth]) certF3_half_p2_ne (fun _ ↦ by positivity) (by norm_num)
    (by ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [CertF3.g2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [show certF3_sixth.p2 = certF3_half.p2 from rfl, certF3_half_p2_factor,
      show 2 * ((1 : ℝ) + i) - 1 = 2 * i + 1 by ring,
      show 4 * ((1 : ℝ) + i) - 1 = 4 * i + 3 by ring]
    push_cast; dsimp only [certF3_sixth, evalPoly]; field_simp; ring
  · dsimp only [CertF3.g1]
    rw [show certF3_sixth.p2 = certF3_half.p2 from rfl, certF3_half_p2_factor,
      show 2 * ((1 : ℝ) + j) - 1 = 2 * j + 1 by ring,
      show 4 * ((1 : ℝ) + j) - 1 = 4 * j + 3 by ring]
    dsimp only [certF3_sixth, evalPoly]; field_simp; ring

end Rate27Div256

/-! ### Section 4.4: Series of convergence rate `108 / 3125` -/

section Rate108Div3125

private structure CertF4 where
  p1 : List ℝ
  p2 : List ℝ
  c0 : List ℝ
  c1 : List ℝ
  c2 : List ℝ
  c3 : List ℝ
  c4 : List ℝ

private def CertF4.numC (cert : CertF4) (n k : ℝ) : ℝ :=
  evalPoly cert.c0 n + evalPoly cert.c1 n * k + evalPoly cert.c2 n * k ^ 2 +
    evalPoly cert.c3 n * k ^ 3 + evalPoly cert.c4 n * k ^ 4

private def CertF4.g1 (cert : CertF4) (n : ℝ) : ℝ :=
  evalPoly cert.c0 n / ((2 * n * (3 * n) * (3 * n + 1)) * evalPoly cert.p2 n)

private def CertF4.g2 (cert : CertF4) (n : ℝ) : ℝ := -evalPoly cert.p1 n / evalPoly cert.p2 n

private def CertF4.Valid (cert : CertF4) (a b : ℝ) : Prop :=
  ∀ n k : ℝ,
    evalPoly cert.p1 n * (6 * n ^ 2 * (2 * n + 1) * (3 * n + 1) * (3 * n + 2)) +
      evalPoly cert.p2 n *
        ((2 * n + k) * (2 * n + k + 1) * (3 * n + k) * (3 * n + k + 1) * (3 * n + k + 2)) =
    (2 * n + k + 1) * (3 * n + k + 2) * cert.numC n k -
      (a + k) * (b + k) * cert.numC n (k + 1)

private lemma tsum_F4_recurrence_of_cert {cert : CertF4} {a b n : ℝ}
    (hcert : cert.Valid a b) (hn_pos : 0 < n) (hp2 : evalPoly cert.p2 n ≠ 0)
    (hconv0 : 1 < 5 * n - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch (2 * n) k * poch (3 * n) k) =
      cert.g1 n + cert.g2 n *
        ∑' k : ℕ, poch a k * poch b k / (poch (2 * (n + 1)) k * poch (3 * (n + 1)) k) := by
  let Fcurr : ℕ → ℝ := fun k ↦ poch a k * poch b k / (poch (2 * n) k * poch (3 * n) k)
  let Fnext : ℕ → ℝ := fun k ↦
    poch a k * poch b k / (poch (2 * (n + 1)) k * poch (3 * (n + 1)) k)
  let G : ℕ → ℝ := fun k ↦
    -Fcurr k * (cert.numC n k / ((2 * n + k) * (3 * n + k) * (3 * n + k + 1)))
  have hsum0 : Summable Fcurr :=
    summable_poch_two_div_two (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith)
  have hsum1 : Summable Fnext :=
    summable_poch_two_div_two (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith)
  have hG0 : Tendsto G atTop (𝓝 0) := by
    refine (tendsto_poly_mul_poch_two_div_two_zero (a := a) (b := b) (c := 2 * n) (d := 3 * n)
      (q := fun k : ℕ ↦ -(cert.numC n k / ((2 * n + k) * (3 * n + k) * (3 * n + k + 1))))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by linarith) ?_).congr
        fun k ↦ by dsimp only [G, Fcurr]; ring
    obtain ⟨M, hM⟩ := eventually_abs_evalPoly_div_ge
      [evalPoly cert.c0 n, evalPoly cert.c1 n, evalPoly cert.c2 n,
        evalPoly cert.c3 n, evalPoly cert.c4 n]
      3 (by simp) 1 zero_lt_one (fun k : ℕ ↦ (2 * n + k) * (3 * n + k) * (3 * n + k + 1)) (by
        filter_upwards with k; have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [abs_of_pos (by positivity)]
        calc 1 * (k : ℝ) ^ 3 = ((k : ℝ) * (k : ℝ)) * (k : ℝ) := by ring
          _ ≤ ((2 * n + k) * (3 * n + k)) * (3 * n + k + 1) :=
              mul_le_mul (mul_le_mul (by linarith) (by linarith) hk_nn (by positivity))
                (by linarith) hk_nn (by positivity))
    refine ⟨M, hM.mono fun k hk ↦ ?_⟩
    rw [abs_neg]; convert hk using 2; dsimp only [CertF4.numC, evalPoly]; ring
  have hdiff : ∀ k : ℕ, evalPoly cert.p1 n * Fnext k + evalPoly cert.p2 n * Fcurr k =
      G (k + 1) - G k := by
    intro k
    let C : ℝ := 6 * n ^ 2 * (2 * n + 1) * (3 * n + 1) * (3 * n + 2)
    let D : ℝ := (2 * n + k) * (2 * n + k + 1) * (3 * n + k) * (3 * n + k + 1) * (3 * n + k + 2)
    have hD : D ≠ 0 := by dsimp only [D]; positivity
    have hshift_2n := poch_two_mul_succ_eq hn_pos.ne' (show 2 * n + 1 ≠ 0 by positivity) k
    have hshift_3n := poch_three_mul_succ_eq hn_pos.ne'
      (show 3 * n + 1 ≠ 0 by positivity) (show 3 * n + 2 ≠ 0 by positivity) k
    have hP2n : poch (2 * n) k ≠ 0 := (poch_pos (by positivity) k).ne'
    have hP3n : poch (3 * n) k ≠ 0 := (poch_pos (by positivity) k).ne'
    have hFn : Fnext k * D = Fcurr k * C := by
      dsimp only [Fnext, Fcurr, C, D]; rw [hshift_2n, hshift_3n]
      field_simp [hn_pos.ne', hP2n, hP3n]; ring
    have hGd : (G (k + 1) - G k) * D = Fcurr k * ((2 * n + k + 1) * (3 * n + k + 2) *
        cert.numC n k - (a + k) * (b + k) * cert.numC n (k + 1)) := by
      dsimp only [G, Fcurr, D]
      rw [poch_succ a k, poch_succ b k, poch_succ (2 * n) k, poch_succ (3 * n) k]; push_cast
      simp only [add_assoc]; field_simp [hP2n, hP3n]; ring
    apply mul_right_cancel₀ hD; rw [add_mul, mul_assoc, hFn, hGd]
    have hid := hcert n k; dsimp only [C, D] at hid ⊢; linear_combination (Fcurr k) * hid
  have hrec := tsum_zeilberger_recurrence hsum0 hsum1 hG0 hp2 hdiff
  have hGzero : G 0 = -(evalPoly cert.c0 n / (2 * n * (3 * n) * (3 * n + 1))) := by
    dsimp only [G, Fcurr, CertF4.numC]; simp
  dsimp only [Fcurr, Fnext, CertF4.g1, CertF4.g2] at hrec ⊢; rw [hGzero] at hrec
  field_simp [hn_pos.ne', hp2] at hrec ⊢; linear_combination hrec

private def certF4_p2 : List ℝ :=
  [0, 0, 0, -240, -1560, 4260, 46590, 63750, -176250, -506250, -337500]

private def certF4_c4 : List ℝ :=
  [0, 0, 0, 120, 1080, 570, -21870, -86550, -128250, -67500]

private def certF4_half : CertF4 where
  p1 := [9 / 1024, 9 / 256, -225 / 256, -117 / 32, 1935 / 64, 2169 / 16, -6255 / 16,
    -2106, 810, 11664, 11664]
  p2 := certF4_p2
  c0 := [0, 0, -27 / 64, -615 / 128, 6267 / 128, -31119 / 64, -309759 / 32, -158037 / 16,
    1961895 / 8, 3429981 / 4, -825885 / 2, -6369813, -10857564, -5865048]
  c1 := [0, 0, -15 / 8, 9 / 8, -18633 / 32, -220389 / 32, 13959 / 16, 1853793 / 8,
    2722311 / 4, -2242101 / 2, -8206659, -13430394, -7262460]
  c2 := [0, 0, -3 / 2, -141, -11313 / 8, 14379 / 4, 632457 / 8, 660489 / 4,
    -1692663 / 2, -4242741, -6639570, -3566700]
  c3 := [0, 0, 0, -30, 1140, 25035 / 2, 11745, -475155 / 2, -990645, -1497150, -796500]
  c4 := certF4_c4

private def certF4_third : CertF4 where
  p1 := [320 / 59049, 16 / 729, -5056 / 6561, -260 / 81, 23420 / 729, 1288 / 9,
    -1304 / 3, -2340, 540, 11664, 11664]
  p2 := certF4_p2
  c0 := [0, 0, -640 / 2187, -7328 / 2187, 4240 / 81, -42632 / 81, -264052 / 27, -71584 / 9,
    258764, 2683040 / 3, -366564, -6347520, -10857564, -5865048]
  c1 := [0, 0, -352 / 243, 112 / 27, -140000 / 243, -20260 / 3, 24602 / 9, 725114 / 3,
    706160, -1089480, -8191614, -13430394, -7262460]
  c2 := [0, 0, -32 / 27, -3688 / 27, -36592 / 27, 112042 / 27, 245318 / 3, 171924,
    -837984, -4238766, -6639570, -3566700]
  c3 := [0, 0, 0, -80 / 3, 3560 / 3, 38300 / 3, 37150 / 3, -236790, -990270, -1497150, -796500]
  c4 := certF4_c4

private def certF4_quarter : CertF4 where
  p1 := [2835 / 1048576, 729 / 65536, -40221 / 65536, -5265 / 2048, 146025 / 4096,
    40257 / 256, -123543 / 256, -5265 / 2, 405 / 2, 11664, 11664]
  p2 := certF4_p2
  c0 := [0, 0, -2835 / 16384, -65367 / 32768, 1728495 / 32768, -9858843 / 16384,
    -20504313 / 2048, -5952969 / 1024, 35243127 / 128, 60175485 / 64, -2468727 / 8,
    -25278615 / 4, -10857564, -5865048]
  c1 := [0, 0, -513 / 512, 3447 / 512, -1182135 / 2048, -13566315 / 2048, 5086587 / 1024,
    32520489 / 128, 47237295 / 64, -8400135 / 8, -32691231 / 4, -13430394, -7262460]
  c2 := [0, 0, -27 / 32, -2109 / 16, -164553 / 128, 309339 / 64, 10899813 / 128,
    11546901 / 64, -6620397 / 8, -16935189 / 4, -6639570, -3566700]
  c3 := [0, 0, 0, -45 / 2, 1245, 104625 / 8, 52725 / 4, -1886445 / 8, -3959205 / 4,
    -1497150, -796500]
  c4 := certF4_c4

private lemma certF4_p2_factor (n : ℝ) : evalPoly certF4_p2 n =
    -30 * n ^ 3 * (2 * n + 1) * (3 * n + 1) * (3 * n + 2) *
      (5 * n - 2) * (5 * n - 1) * (5 * n + 1) * (5 * n + 2) := by
  dsimp only [certF4_p2, evalPoly]; ring

private lemma certF4_p2_ne_zero {n : ℝ} (hn : 1 / 2 ≤ n) : evalPoly certF4_p2 n ≠ 0 := by
  rw [certF4_p2_factor]; have h1 : 0 < 5 * n - 2 := by linarith
  have h2 : 0 < 5 * n - 1 := by linarith
  positivity

private lemma hasSum_F4_accel_std (cert : CertF4) (a b n0 : ℝ)
    (hcert : cert.Valid a b) (hn0 : 1 / 2 ≤ n0) (hconv0 : 1 < 5 * n0 - a - b)
    (hp2_eq : cert.p2 = certF4_p2) (hp1_len : cert.p1.length ≤ 11)
    (hp1_lead : cert.p1.getD 10 0 = 11664) (hc0_len : cert.c0.length ≤ 14) :
    HasSum (fun j : ℕ ↦ (∏ i ∈ Finset.range j, cert.g2 (n0 + i)) * cert.g1 (n0 + j))
      (∑' k : ℕ, poch a k * poch b k / (poch (2 * n0) k * poch (3 * n0) k)) := by
  have hp2 : ∀ j : ℕ, evalPoly cert.p2 (n0 + j) ≠ 0 := fun j ↦ by
    rw [hp2_eq]; exact certF4_p2_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hg2_lim : Tendsto (fun j : ℕ ↦ cert.g2 (n0 + j)) atTop (𝓝 (108 / 3125)) := by
    have hnum := (tendsto_evalPoly_div_pow cert.p1 n0 10 hp1_len).neg
    have hden := tendsto_evalPoly_div_pow cert.p2 n0 10 (by simp [hp2_eq, certF4_p2])
    rw [hp1_lead] at hnum; have hlead2 : cert.p2.getD 10 0 = -337500 := by simp [hp2_eq, certF4_p2]
    rw [hlead2] at hden
    exact tendsto_of_ne_zero ((hnum.div hden (by norm_num)).trans_eq
      (congrArg 𝓝 (by norm_num : -(11664 : ℝ) / (-337500) = 108 / 3125))) fun j hj0 ↦ by
        have hp2j := hp2 j; dsimp only [CertF4.g2, Pi.div_apply]; field_simp [hj0, hp2j]
  have hg1_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |cert.g1 (n0 + j)| ≤ M := by
    have hnum := tendsto_evalPoly_div_pow cert.c0 n0 13 (by omega)
    have hden := (((tendsto_const_nhds (x := (6 : ℝ)).mul ((tendsto_affine_div_nat 1 n0).pow 2)).mul
      (tendsto_affine_div_nat 3 (3 * n0 + 1))).mul
      (tendsto_evalPoly_div_pow cert.p2 n0 10 (by simp [hp2_eq, certF4_p2])))
    have hlead2 : cert.p2.getD 10 0 = -337500 := by simp [hp2_eq, certF4_p2]
    rw [hlead2] at hden
    exact exists_abs_le_of_ne_zero (hnum.div hden (by norm_num)) fun j hj0 ↦ by
      have hp2j := hp2 j; dsimp only [CertF4.g1, Pi.div_apply]
      rw [show (j : ℝ) ^ 13 = (j : ℝ) ^ 2 * (j : ℝ) * (j : ℝ) ^ 10 by ring]
      field_simp [hj0, hp2j]; ring
  let f : ℕ → ℝ := fun j ↦
    ∑' k : ℕ, poch a k * poch b k / (poch (2 * (n0 + j)) k * poch (3 * (n0 + j)) k)
  have hrec : ∀ j : ℕ, f j = cert.g1 (n0 + j) + cert.g2 (n0 + j) * f (j + 1) := fun j ↦ by
    have h := tsum_F4_recurrence_of_cert hcert (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hp2 j)
      (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    dsimp only [f]; push_cast; rw [show n0 + ((j : ℝ) + 1) = (n0 + j) + 1 by ring]; exact h
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j : ℕ in atTop, |f j| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two a b
    refine ⟨M, ?_⟩; obtain ⟨K, hK⟩ := exists_nat_gt (max |a| |b| + 2 - 2 * n0)
    filter_upwards [eventually_ge_atTop K] with j hj
    have hj_ge : (K : ℝ) ≤ j := Nat.cast_le.mpr hj
    exact hM (2 * (n0 + j)) (3 * (n0 + j)) (by linarith) (by linarith)
  simpa [f] using hasSum_twoTermRecurrence_of_tendsto_g2 hrec hg2_lim (by norm_num) hf_bdd hg1_bdd

private lemma hasSum_F4_shifted_example (cert : CertF4) (a b c w0 seed target : ℝ)
    {u l : List ℝ} {P w : ℕ → ℝ}
    (hcert : cert.Valid a b) (hconv0 : 1 < 5 * (1 : ℝ) - a - b)
    (hp2_eq : cert.p2 = certF4_p2) (hp1_len : cert.p1.length ≤ 11)
    (hp1_lead : cert.p1.getD 10 0 = 11664) (hc0_len : cert.c0.length ≤ 14)
    (hseed : ∑' k : ℕ, poch a k * poch b k / (poch (2 * (1 : ℝ)) k * poch (3 * (1 : ℝ)) k) = seed)
    (hw : ∀ i : ℕ, w i ≠ 0) (hw0 : w 0 = w0) (hl : l.prod ≠ 0)
    (hc : c ≠ 0) (htarget : P 0 + seed / c = target)
    (hstep_g2 : ∀ i : ℕ, cert.g2 ((1 : ℝ) + i) * w (i + 1) = (108 / 3125 : ℝ) *
      (((u.map (· + 1)).map (fun x ↦ x + (i : ℝ))).prod /
        ((l.map (· + 1)).map (fun x ↦ x + (i : ℝ))).prod) * w i)
    (hstep_g1 : ∀ j : ℕ, cert.g1 ((1 : ℝ) + j) * w0 =
      c * (108 / 3125 : ℝ) * (u.prod / l.prod) * P (j + 1) * w j) :
    HasSum (fun j : ℕ ↦ (108 / 3125 : ℝ) ^ j * pochRatio u l j * P j) target := by
  have hacc := hasSum_F4_accel_std cert a b 1 hcert (by norm_num) hconv0
    hp2_eq hp1_len hp1_lead hc0_len
  rw [hseed] at hacc
  let term : ℕ → ℝ := fun j ↦ (108 / 3125 : ℝ) ^ j * pochRatio u l j * P j
  have hshift := hasSum_shift_one (u := term) (c := c) hc (hacc.congr_fun fun j ↦ ?_)
  · have ht0 : term 0 = P 0 := by simp [term]
    rwa [ht0, htarget] at hshift
  · have hprod := prod_range_eq_pow_mul_pochRatio_mul_div
      (u := u.map (· + 1)) (l := l.map (· + 1))
      (w := fun i ↦ (w i)⁻¹) (fun i ↦ inv_ne_zero (hw i))
      (fun i ↦ by
        have h1 := hstep_g2 i; have hwi := hw i; have hwi1 := hw (i + 1)
        calc cert.g2 ((1 : ℝ) + i) = (cert.g2 ((1 : ℝ) + i) * w (i + 1)) / w (i + 1) := by
              field_simp [hwi1]
          _ = (108 / 3125 : ℝ) * (((u.map (· + 1)).map (fun x ↦ x + (i : ℝ))).prod /
                ((l.map (· + 1)).map (fun x ↦ x + (i : ℝ))).prod) *
              ((w (i + 1))⁻¹ / (w i)⁻¹) := by rw [h1]; field_simp [hwi, hwi1]) j
    have hwj := hw j; have hw0_ne : w0 ≠ 0 := hw0 ▸ hw 0; have h1 := hstep_g1 j
    dsimp only [term]; rw [hprod, hw0, pow_succ', pochRatio_succ_left]
    calc c * ((108 / 3125 : ℝ) * (108 / 3125) ^ j *
            ((u.prod / l.prod) * pochRatio (u.map (· + 1)) (l.map (· + 1)) j) * P (j + 1))
        = (108 / 3125 : ℝ) ^ j * pochRatio (u.map (· + 1)) (l.map (· + 1)) j *
            (c * (108 / 3125 : ℝ) * (u.prod / l.prod) * P (j + 1) * w j) / w j := by
          field_simp [hwj]
      _ = (108 / 3125 : ℝ) ^ j * pochRatio (u.map (· + 1)) (l.map (· + 1)) j *
            ((w j)⁻¹ / w0⁻¹) * cert.g1 ((1 : ℝ) + j) := by rw [← h1]; field_simp [hwj, hw0_ne]

/-- Example 4.24: accelerated series of rate `108 / 3125` for `14175 * π / 8` obtained from
`(a, b, n) = (1/2, 1/2, 1/2)`. -/
theorem hasSum_rate_108_3125_half :
    HasSum
      (fun j : ℕ ↦ (108 / 3125 : ℝ) ^ j *
        pochRatio [1 / 4, 1 / 4, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 3 / 4, 3 / 4, 1]
          [11 / 10, 7 / 6, 13 / 10, 3 / 2, 3 / 2, 3 / 2, 17 / 10, 11 / 6, 19 / 10] j *
        (1737792 * (j : ℝ) ^ 8 + 7561536 * (j : ℝ) ^ 7 + 14017560 * (j : ℝ) ^ 6 +
          14432512 * (j : ℝ) ^ 5 + 9006976 * (j : ℝ) ^ 4 + 3479240 * (j : ℝ) ^ 3 +
          809366 * (j : ℝ) ^ 2 + 103131 * (j : ℝ) + 5472))
      (14175 * Real.pi / 8) := by
  have hseed : ∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k /
      (poch (2 * (1 / 2 : ℝ)) k * poch (3 * (1 / 2 : ℝ)) k) = Real.pi / 2 := by
    have hg := tsum_poch_two_div_one_eq_Gamma (a := 1 / 2) (b := 1 / 2) (c := 3 / 2)
      (fun _ ↦ by positivity) (by norm_num)
    have hcongr : ∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k /
        (poch (2 * (1 / 2 : ℝ)) k * poch (3 * (1 / 2 : ℝ)) k) =
      ∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch (3 / 2) k * poch 1 k) :=
      tsum_congr fun k ↦ by
        rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, show 3 * (1 / 2 : ℝ) = 3 / 2 by norm_num]; ring
    rw [hcongr, hg, show (3 / 2 : ℝ) - 1 / 2 - 1 / 2 = 1 / 2 by norm_num,
      show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one, Real.Gamma_one_half_eq]
    have hsq := Real.sq_sqrt Real.pi_pos.le; ring_nf; linarith
  have hacc := (hasSum_F4_accel_std certF4_half (1 / 2) (1 / 2) (1 / 2)
    (fun n k ↦ by simp only [CertF4.numC, certF4_half, certF4_p2, certF4_c4, evalPoly]; ring)
    (le_refl _) (by norm_num) rfl (by simp [certF4_half])
    (by dsimp [certF4_half, List.getD]; norm_num) (by simp [certF4_half])).mul_left (14175 / 4)
  rw [hseed, show (14175 / 4 : ℝ) * (Real.pi / 2) = 14175 * Real.pi / 8 by ring] at hacc
  let P : ℕ → ℝ := fun i ↦
    1737792 * (i : ℝ) ^ 8 + 7561536 * (i : ℝ) ^ 7 + 14017560 * (i : ℝ) ^ 6 +
      14432512 * (i : ℝ) ^ 5 + 9006976 * (i : ℝ) ^ 4 + 3479240 * (i : ℝ) ^ 3 +
      809366 * (i : ℝ) ^ 2 + 103131 * (i : ℝ) + 5472
  have hc0_neg : ∀ i : ℕ, evalPoly certF4_half.c0 ((1 / 2 : ℝ) + i) < 0 := fun i ↦ by
    have hpos : (0 : ℝ) < 17955 / 4 + 14883507 / 128 * (i : ℝ) + 172500717 / 128 * (i : ℝ) ^ 2 +
        594459405 / 64 * (i : ℝ) ^ 3 + 340744707 / 8 * (i : ℝ) ^ 4 + 550050993 / 4 * (i : ℝ) ^ 5 +
        5153477085 / 16 * (i : ℝ) ^ 6 + 8877828987 / 16 * (i : ℝ) ^ 7 +
        2814839265 / 4 * (i : ℝ) ^ 8 + 1298938977 / 2 * (i : ℝ) ^ 9 + 424272186 * (i : ℝ) ^ 10 +
        185883633 * (i : ℝ) ^ 11 + 48980376 * (i : ℝ) ^ 12 + 5865048 * (i : ℝ) ^ 13 := by
      positivity
    have heq : evalPoly certF4_half.c0 ((1 / 2 : ℝ) + i) =
        -(17955 / 4 + 14883507 / 128 * (i : ℝ) + 172500717 / 128 * (i : ℝ) ^ 2 +
          594459405 / 64 * (i : ℝ) ^ 3 + 340744707 / 8 * (i : ℝ) ^ 4 +
          550050993 / 4 * (i : ℝ) ^ 5 + 5153477085 / 16 * (i : ℝ) ^ 6 +
          8877828987 / 16 * (i : ℝ) ^ 7 + 2814839265 / 4 * (i : ℝ) ^ 8 +
          1298938977 / 2 * (i : ℝ) ^ 9 + 424272186 * (i : ℝ) ^ 10 +
          185883633 * (i : ℝ) ^ 11 + 48980376 * (i : ℝ) ^ 12 + 5865048 * (i : ℝ) ^ 13) := by
      dsimp only [certF4_half, evalPoly]; ring
    linarith
  have hp2_ne : ∀ i : ℕ, evalPoly certF4_half.p2 ((1 / 2 : ℝ) + i) ≠ 0 := fun i ↦
    certF4_p2_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hg1_ne : ∀ i : ℕ, certF4_half.g1 ((1 / 2 : ℝ) + i) ≠ 0 := fun i ↦ by
    dsimp only [CertF4.g1]
    exact div_ne_zero (hc0_neg i).ne (mul_ne_zero (by positivity) (hp2_ne i))
  let w : ℕ → ℝ := fun i ↦ P i / ((14175 / 4 : ℝ) * certF4_half.g1 ((1 / 2 : ℝ) + i))
  have hw0 : w 0 = 1 := by dsimp only [w, P, CertF4.g1, certF4_half, certF4_p2, evalPoly]; norm_num
  refine hacc.congr_fun fun j ↦ ?_
  have hprod := prod_range_eq_pow_mul_pochRatio_mul_div
    (g := fun i ↦ certF4_half.g2 ((1 / 2 : ℝ) + i))
    (u := [1 / 4, 1 / 4, 1 / 3, 1 / 3, 2 / 3, 2 / 3, 3 / 4, 3 / 4, 1])
    (l := [11 / 10, 7 / 6, 13 / 10, 3 / 2, 3 / 2, 3 / 2, 17 / 10, 11 / 6, 19 / 10])
    (rate := 108 / 3125) (w := w)
    (fun i ↦ div_ne_zero (by dsimp only [P]; positivity) (mul_ne_zero (by norm_num) (hg1_ne i)))
    (fun i ↦ ?_) j
  · have hg1' : certF4_half.g1 ((1 + 2 * (j : ℝ)) / 2) ≠ 0 := by convert hg1_ne j using 2; ring
    rw [hprod, hw0]; dsimp only [w]; field_simp [hg1']; dsimp only [P]; ring
  · have hc0i' : evalPoly certF4_half.c0 ((1 + 2 * (i : ℝ)) / 2) ≠ 0 := by
      convert (hc0_neg i).ne using 2; ring
    have hc0i1' : evalPoly certF4_half.c0 ((1 + 2 * ((i : ℝ) + 1)) / 2) ≠ 0 := by
      convert (hc0_neg (i + 1)).ne using 2; push_cast; ring
    simp only [w, P, CertF4.g2, CertF4.g1, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    rw [show certF4_half.p2 = certF4_p2 from rfl, certF4_p2_factor, certF4_p2_factor,
      show 5 * ((1 / 2 : ℝ) + i) - 2 = 5 * i + 1 / 2 by ring,
      show 5 * ((1 / 2 : ℝ) + i) - 1 = 5 * i + 3 / 2 by ring,
      show 5 * ((1 / 2 : ℝ) + ((i + 1 : ℕ) : ℝ)) - 2 = 5 * i + 11 / 2 by push_cast; ring,
      show 5 * ((1 / 2 : ℝ) + ((i + 1 : ℕ) : ℝ)) - 1 = 5 * i + 13 / 2 by push_cast; ring]
    push_cast; field_simp [hc0i', hc0i1']; dsimp only [certF4_half, evalPoly]; ring

/-- Example 4.25: accelerated series of rate `108 / 3125` for `162 * √3 / π` obtained from
`(a, b, n) = (1/3, 2/3, 1)`. -/
theorem hasSum_rate_108_3125_third :
    HasSum
      (fun j : ℕ ↦ (108 / 3125 : ℝ) ^ j *
        pochRatio [-2 / 9, -1 / 6, -1 / 9, 1 / 9, 1 / 6, 2 / 9, 4 / 9, 5 / 9]
          [1 / 2, 3 / 5, 4 / 5, 1, 1, 1, 6 / 5, 7 / 5] j *
        (-19794537 * (j : ℝ) ^ 6 - 6952473 * (j : ℝ) ^ 5 + 1102491 * (j : ℝ) ^ 4 +
          258147 * (j : ℝ) ^ 3 - 17244 * (j : ℝ) ^ 2 + 396 * (j : ℝ) + 80))
      (162 * Real.sqrt 3 / Real.pi) := by
  have hseed : ∑' k : ℕ, poch (1 / 3) k * poch (2 / 3) k /
      (poch (2 * (1 : ℝ)) k * poch (3 * (1 : ℝ)) k) =
      729 * Real.sqrt 3 / (40 * Real.pi) - 9 := by
    rw [tsum_poch_two_three_of_add_eq_one (by norm_num) (by norm_num) (by norm_num),
      Gamma_one_third_mul_Gamma_two_thirds]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsr : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hq : 4 / ((1 + 1 / 3) * (1 + 2 / 3) * ((1 / 3) * (2 / 3)) ^ 2 *
        (2 * Real.pi / Real.sqrt 3)) = 729 * Real.sqrt 3 / (40 * Real.pi) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc (4 : ℝ) * (40 * Real.pi) = (160 / 3 : ℝ) * Real.pi * (Real.sqrt 3 ^ 2) := by
            rw [hsq3]; ring
        _ = 729 * Real.sqrt 3 * ((1 + 1 / 3) * (1 + 2 / 3) * ((1 / 3) * (2 / 3)) ^ 2 *
              (2 * Real.pi / Real.sqrt 3)) := by field_simp [hsr]; rw [hsq3]; ring
    rw [hq]; ring
  refine hasSum_F4_shifted_example certF4_third (1 / 3) (2 / 3) (9 / 80) (1 / 252) _ _
    (w := fun i ↦ (3 * (i : ℝ) + 2) /
      (((i : ℝ) + 1) ^ 3 * (5 * i + 3) * (5 * i + 4) * (5 * i + 6) * (5 * i + 7)))
    (fun n k ↦ by simp only [CertF4.numC, certF4_third, certF4_p2, certF4_c4, evalPoly]; ring)
    (by norm_num) rfl (by simp [certF4_third])
    (by dsimp [certF4_third, List.getD]; norm_num) (by simp [certF4_third])
    hseed (fun _ ↦ by positivity) (by norm_num) (by simp) (by norm_num)
    (by simp; ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [CertF4.g2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [show certF4_third.p2 = certF4_p2 from rfl, certF4_p2_factor,
      show 5 * ((1 : ℝ) + i) - 2 = 5 * i + 3 by ring,
      show 5 * ((1 : ℝ) + i) - 1 = 5 * i + 4 by ring]
    push_cast; dsimp only [certF4_third, evalPoly]; field_simp; ring
  · simp only [CertF4.g1, List.prod_cons, List.prod_nil]
    rw [show certF4_third.p2 = certF4_p2 from rfl, certF4_p2_factor,
      show 5 * ((1 : ℝ) + j) - 2 = 5 * j + 3 by ring,
      show 5 * ((1 : ℝ) + j) - 1 = 5 * j + 4 by ring]
    push_cast; dsimp only [certF4_third, evalPoly]; field_simp; ring

/-- Example 4.26: accelerated series of rate `108 / 3125` for `768 * √2 / π` obtained from
`(a, b, n) = (1/4, 3/4, 1)`. -/
theorem hasSum_rate_108_3125_quarter :
    HasSum
      (fun j : ℕ ↦ (108 / 3125 : ℝ) ^ j *
        pochRatio [-3 / 8, -1 / 4, -1 / 8, -1 / 12, 1 / 12, 1 / 8, 1 / 4, 3 / 8, 5 / 12, 7 / 12]
          [1 / 2, 3 / 5, 2 / 3, 4 / 5, 1, 1, 1, 6 / 5, 4 / 3, 7 / 5] j *
        (1186332672 * (j : ℝ) ^ 8 + 416677888 * (j : ℝ) ^ 7 - 203526144 * (j : ℝ) ^ 6 -
          65040384 * (j : ℝ) ^ 5 + 8069888 * (j : ℝ) ^ 4 + 1789952 * (j : ℝ) ^ 3 -
          110576 * (j : ℝ) ^ 2 + 1584 * (j : ℝ) + 315))
      (768 * Real.sqrt 2 / Real.pi) := by
  have hseed : ∑' k : ℕ, poch (1 / 4) k * poch (3 / 4) k /
      (poch (2 * (1 : ℝ)) k * poch (3 * (1 : ℝ)) k) =
      8192 * Real.sqrt 2 / (315 * Real.pi) - 32 / 3 := by
    rw [tsum_poch_two_three_of_add_eq_one (by norm_num) (by norm_num) (by norm_num),
      Gamma_one_fourth_mul_Gamma_three_fourths]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hq : 4 / ((1 + 1 / 4) * (1 + 3 / 4) * ((1 / 4) * (3 / 4)) ^ 2 *
        (Real.sqrt 2 * Real.pi)) = 8192 * Real.sqrt 2 / (315 * Real.pi) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc (4 : ℝ) * (315 * Real.pi) = 630 * Real.pi * (Real.sqrt 2 ^ 2) := by rw [hsq2]; ring
        _ = 8192 * Real.sqrt 2 * ((1 + 1 / 4) * (1 + 3 / 4) * ((1 / 4) * (3 / 4)) ^ 2 *
              (Real.sqrt 2 * Real.pi)) := by ring
    rw [hq]; ring
  refine hasSum_F4_shifted_example certF4_quarter (1 / 4) (3 / 4) (32 / 945) (1 / 2016) _ _
    (w := fun i ↦ (((i : ℝ) + 1) ^ 3 * (3 * i + 4) *
      (5 * i + 3) * (5 * i + 4) * (5 * i + 6) * (5 * i + 7))⁻¹)
    (fun n k ↦ by simp only [CertF4.numC, certF4_quarter, certF4_p2, certF4_c4, evalPoly]; ring)
    (by norm_num) rfl (by simp [certF4_quarter])
    (by dsimp [certF4_quarter, List.getD]; norm_num) (by simp [certF4_quarter])
    hseed (fun _ ↦ by positivity) (by norm_num) (by simp) (by norm_num)
    (by simp; ring) (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [CertF4.g2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rw [show certF4_quarter.p2 = certF4_p2 from rfl, certF4_p2_factor,
      show 5 * ((1 : ℝ) + i) - 2 = 5 * i + 3 by ring,
      show 5 * ((1 : ℝ) + i) - 1 = 5 * i + 4 by ring]
    push_cast; dsimp only [certF4_quarter, evalPoly]; field_simp; ring
  · simp only [CertF4.g1, List.prod_cons, List.prod_nil]
    rw [show certF4_quarter.p2 = certF4_p2 from rfl, certF4_p2_factor,
      show 5 * ((1 : ℝ) + j) - 2 = 5 * j + 3 by ring,
      show 5 * ((1 : ℝ) + j) - 1 = 5 * j + 4 by ring]
    push_cast; dsimp only [certF4_quarter, evalPoly]; field_simp; ring

end Rate108Div3125

end Papers.arxiv_2305_00626

end
