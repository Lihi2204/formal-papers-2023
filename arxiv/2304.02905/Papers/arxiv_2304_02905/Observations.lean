module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najiya V K, Chithra A, Naveen Palanivel, "A
   study on $A_\alpha$-spectrum and $A_\alpha$-energy of unitary addition Cayley graphs",
   arXiv:2304.02905, https://arxiv.org/abs/2304.02905. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02905.Defs
public import Papers.arxiv_2304_02905.BasicGraphProps
public import Papers.arxiv_2304_02905.PrimePower
public import Papers.arxiv_2304_02905.ComplementPrimePower

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Observations 1–2, Counterexamples, and Table Verifications

Formalizes the Observations section (`arXiv:2304.02905`, `UACG.tex`,
lines 734–900) under standard Lean axioms:

- **Observation 1**:
  - Part (1) (refuted for odd primes `p ≥ 3`, holds for `p = 2`): `obs1_part1_counterexample_five`,
    `not_antitoneOn_alphaEnergy_uacg_primePow`, `antitoneOn_alphaEnergy_uacg_two_pow`.
  - Part (2) (proved): `uacg_primePow_isStrictAlphaHyperenergeticAt`,
    `uacg_primePow_isStrictAlphaHyperenergetic`, `uacg_primePow_isAlphaHyperenergetic`.
  - Part (3) (general odd-prime claim proved, `p = 2` obstruction and concrete example
    refutations/repairs proved): `uacg_compl_primePow_exists_hyperenergetic_gt`,
    `alphaEnergy_uacg_compl_two_pow`, `not_isAlphaHyperenergetic_uacg_compl_two_pow`,
    `obs1_part3_example_nine_counterexample`, `obs1_part3_example_twentyfive_counterexample`,
    `uacg_compl_nine_isAlphaHyperenergeticAt_iff`.
- **Observation 2**:
  - Part (1) (proved): `uacg_nine_borderenergetic_at_three_eighths`,
    `uacg_three_pow_borderenergetic_exists`, `uacg_three_pow_borderenergetic_tendsto_zero`,
    `not_isAlphaBorderenergetic_uacg_primePow`.
  - Part (2) (proved for `p ≥ 3` and `(2, m ≥ 2)`, counterexample at `p = 2, m = 1`):
    `not_isBorderenergetic_uacg_primePow`, `unitaryAdditionCayleyGraph_two_eq_top`,
    `isBorderenergetic_uacg_two`, `not_isBorderenergetic_uacg_two_pow_of_two_le`.
  - Part (3) (refuted with repaired companion):
    `uacg_compl_primePow_alphaEnergy_lt_top_of_le_half`,
    `not_exists_borderenergetic_uacg_compl_primePow_Ioo`, `obs2_part3_concrete_counterexamples`,
    `uacg_compl_primePow_borderenergetic_gt_half`.
- **Table checks & non-vacuity**: `table_spot_checks`, `uacg_five_borderenergetic_Ioo`,
  `uacg_standing_hypotheses_nonvacuous`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2304_02905

/-! ### 1. Observation 1 (`UACG.tex:738-747`) -/

section Observation1

private lemma pow_real_eq_mul_pow_pred {p m : ℕ} (hm : 1 ≤ m) :
    (p : ℝ) * (p ^ (m - 1) : ℝ) = (p ^ m : ℝ) := by
  have h : p * p ^ (m - 1) = p ^ m := by conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  exact_mod_cast h

/-- **Observation 1(1) counterexample at `n = 5`**: $\varepsilon_{0.9}(G_5) <
\varepsilon_{0.99}(G_5)$, refuting the paper's claim that $\varepsilon_\alpha(G_{p^m})$ decreases
as $\alpha$ increases. -/
theorem obs1_part1_counterexample_five :
    alphaEnergy (unitaryAdditionCayleyGraph 5) (9 / 10) <
      alphaEnergy (unitaryAdditionCayleyGraph 5) (99 / 100) := by
  have hiso : unitaryAdditionCayleyGraph 5 ≃g unitaryAdditionCayleyGraph (5 ^ 1) :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  rw [iso_alphaEnergy_eq hiso (9 / 10), iso_alphaEnergy_eq hiso (99 / 100)]
  have h1 := alphaEnergy_uacg_primePow (p := 5) (m := 1) (α := 9 / 10) (by decide) (by decide)
    (by decide) ⟨by norm_num, by norm_num⟩
  have h2 := alphaEnergy_uacg_primePow (p := 5) (m := 1) (α := 99 / 100) (by decide) (by decide)
    (by decide) ⟨by norm_num, by norm_num⟩
  simp only [Nat.cast_ofNat] at h1 h2
  have hs65_pos : 0 ≤ Real.sqrt 65 := Real.sqrt_nonneg 65
  have hs377_pos : 0 ≤ Real.sqrt 377 := Real.sqrt_nonneg 377
  have hs65_sq : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hs377_sq : Real.sqrt 377 ^ 2 = 377 := Real.sq_sqrt (by norm_num)
  have hy1 : uacgPrimePowY 5 1 (9 / 10) = Real.sqrt 65 / 10 := by
    rw [uacgPrimePowY_def, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
    linear_combination (-1 / 100 : ℝ) * hs65_sq
  have hy2 : uacgPrimePowY 5 1 (99 / 100) = Real.sqrt 377 / 20 := by
    rw [uacgPrimePowY_def, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
    linear_combination (-1 / 400 : ℝ) * hs377_sq
  have hx1 : uacgPrimePowX 5 1 (9 / 10) = 13 / 2 := by rw [uacgPrimePowX_def]; norm_num
  have hx2 : uacgPrimePowX 5 1 (99 / 100) = 139 / 20 := by rw [uacgPrimePowX_def]; norm_num
  rw [h1, h2,
    abs_of_neg (by rw [hx1, hy1]; nlinarith :
      (uacgPrimePowX 5 1 (9 / 10) - uacgPrimePowY 5 1 (9 / 10)) / 2 -
        9 / 10 * ((5 ^ 1 : ℝ) - 1) * ((5 : ℝ) - 1) / (5 : ℝ) < 0),
    abs_of_pos (by rw [hx1, hy1]; nlinarith :
      0 < (uacgPrimePowX 5 1 (9 / 10) + uacgPrimePowY 5 1 (9 / 10)) / 2 -
        9 / 10 * ((5 ^ 1 : ℝ) - 1) * ((5 : ℝ) - 1) / (5 : ℝ)),
    abs_of_neg (by rw [hx2, hy2]; nlinarith :
      (uacgPrimePowX 5 1 (99 / 100) - uacgPrimePowY 5 1 (99 / 100)) / 2 -
        99 / 100 * ((5 ^ 1 : ℝ) - 1) * ((5 : ℝ) - 1) / (5 : ℝ) < 0),
    abs_of_pos (by rw [hx2, hy2]; nlinarith :
      0 < (uacgPrimePowX 5 1 (99 / 100) + uacgPrimePowY 5 1 (99 / 100)) / 2 -
        99 / 100 * ((5 ^ 1 : ℝ) - 1) * ((5 : ℝ) - 1) / (5 : ℝ)), hy1, hy2]
  norm_num
  have hstep : 6300 * Real.sqrt 65 < 69156 := by nlinarith
  nlinarith

/-- **Observation 1(1) general refutation**: for every odd prime `p ≥ 3` and every `m ≥ 1`,
`alphaEnergy (unitaryAdditionCayleyGraph (p ^ m))` is NOT antitone on `[0, 1)`. -/
theorem not_antitoneOn_alphaEnergy_uacg_primePow {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ¬ AntitoneOn (alphaEnergy (unitaryAdditionCayleyGraph (p ^ m))) (Set.Ico (0 : ℝ) 1) := by
  intro hanti
  let N : ℝ := (p ^ m : ℝ); let K : ℝ := (p ^ (m - 1) : ℝ)
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < p := by linarith
  have hK_ge : (1 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast Nat.one_le_pow (m - 1) p hp.pos
  have hN_eq : (p : ℝ) * K = N := pow_real_eq_mul_pow_pred hm
  have hN_ge : (3 : ℝ) ≤ N := by nlinarith
  let d₁ : ℝ := 1 / (4 * (p : ℝ) * N); let d₂ : ℝ := d₁ / 16
  have hd1_pos : 0 < d₁ := by dsimp [d₁]; positivity
  have hd2_pos : 0 < d₂ := by dsimp [d₂]; linarith
  have hd1_lt : d₁ < 1 := by dsimp [d₁]; rw [div_lt_one (by positivity)]; nlinarith
  have hd2_lt_d1 : d₂ < d₁ := by dsimp [d₂]; linarith
  have hnear (d : ℝ) (hd0 : 0 < d) (hdle : d ≤ d₁) :
      alphaEnergy (unitaryAdditionCayleyGraph (p ^ m)) (1 - d) =
        2 * K * ((p : ℝ) - 1) / (p : ℝ) - 1 +
          d * K * ((p : ℝ) - 4 + 2 / (p : ℝ)) + uacgPrimePowY p m (1 - d) := by
    have hdN : d * N ≤ 1 / (4 * (p : ℝ)) :=
      (mul_le_mul_of_nonneg_right hdle (by linarith)).trans
        (by dsimp [d₁]; field_simp; exact le_rfl)
    have hdNp : d * N * (p : ℝ) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hdN hp_pos.le).trans (by field_simp; exact le_rfl)
    have hinv12 : 1 / (4 * (p : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hα : 1 - d ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1dN : 0 < 1 - d * N := by linarith
    have hmid_neg : ((N - (p : ℝ)) * (1 - (1 - d)) - (1 - d)) < 0 := by nlinarith
    have hy_gt : 1 - d * N < uacgPrimePowY p m (1 - d) := by
      rw [uacgPrimePowY_def, show (1 - N + (1 - d) * N) ^ 2 + 4 * (1 - (1 - d)) * K =
        (1 - d * N) ^ 2 + 4 * d * K by ring, Real.lt_sqrt h1dN.le]; nlinarith
    have hneg_root : (uacgPrimePowX p m (1 - d) - uacgPrimePowY p m (1 - d)) / 2 -
        (1 - d) * (N - 1) * ((p : ℝ) - 1) / (p : ℝ) < 0 := by
      have hx2s : (uacgPrimePowX p m (1 - d) -
          2 * ((1 - d) * (N - 1) * ((p : ℝ) - 1) / (p : ℝ))) * (p : ℝ) =
          ((p : ℝ) - 2) + d * ((p : ℝ) * N - 2 * N - 2 * (p : ℝ) + 2) := by
        rw [uacgPrimePowX_def]; dsimp [N, K] at hN_eq ⊢; field_simp; rw [← hN_eq]; ring
      have hlt : uacgPrimePowX p m (1 - d) -
          2 * ((1 - d) * (N - 1) * ((p : ℝ) - 1) / (p : ℝ)) < 1 - d * N :=
        lt_of_mul_lt_mul_right (by rw [hx2s]; nlinarith) hp_pos.le
      linarith
    have hpos_root := sub_pos.mpr (uacgPrimePow_shift_lt_posRoot hp3 hm hα.1 hα.2.le)
    rw [alphaEnergy_uacg_primePow hp hp3 hm hα, abs_of_neg hmid_neg, abs_of_neg hneg_root,
      abs_of_pos hpos_root, show (p ^ (m + 1) : ℝ) = (p : ℝ) * N by dsimp [N]; rw [pow_succ']]
    field_simp; dsimp [N, K] at hN_eq ⊢; rw [← hN_eq]; ring
  have hy1_lt : uacgPrimePowY p m (1 - d₁) < 1 - d₁ * N + 3 * d₁ * K := by
    have hd1N : d₁ * N = 1 / (4 * (p : ℝ)) := by dsimp [d₁]; field_simp
    have hinv : 1 / (4 * (p : ℝ)) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hpos_rhs : 0 < 1 - d₁ * N + 3 * d₁ * K := by nlinarith
    rw [uacgPrimePowY_def, Real.sqrt_lt' hpos_rhs]
    have hdiff : (1 - d₁ * N + 3 * d₁ * K) ^ 2 -
        ((1 - N + (1 - d₁) * N) ^ 2 + 4 * (1 - (1 - d₁)) * K) =
        d₁ * K * (2 - 6 * (d₁ * N) + 9 * d₁ * K) := by ring
    have hterm_pos : 0 < d₁ * K * (2 - 6 * (d₁ * N) + 9 * d₁ * K) :=
      mul_pos (mul_pos hd1_pos (by linarith)) (by nlinarith)
    linarith
  have hy2_gt : 1 - d₂ * N < uacgPrimePowY p m (1 - d₂) := by
    have hd2N : d₂ * N = 1 / (64 * (p : ℝ)) := by dsimp [d₂, d₁]; field_simp; ring
    have hinv : 1 / (64 * (p : ℝ)) ≤ 1 / 192 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [uacgPrimePowY_def, Real.lt_sqrt (by linarith : 0 ≤ 1 - d₂ * N),
      show (1 - N + (1 - d₂) * N) ^ 2 + 4 * (1 - (1 - d₂)) * K =
        (1 - d₂ * N) ^ 2 + 4 * d₂ * K by ring]
    nlinarith
  have hE1 := hnear d₁ hd1_pos (le_refl d₁)
  have hE2 := hnear d₂ hd2_pos hd2_lt_d1.le
  have hle : alphaEnergy (unitaryAdditionCayleyGraph (p ^ m)) (1 - d₂) ≤
      alphaEnergy (unitaryAdditionCayleyGraph (p ^ m)) (1 - d₁) :=
    hanti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hdiff_pos : 0 < (1 - d₂ * N + d₂ * K * ((p : ℝ) - 4 + 2 / (p : ℝ))) -
      (1 - d₁ * N + 3 * d₁ * K + d₁ * K * ((p : ℝ) - 4 + 2 / (p : ℝ))) := by
    have heq : (1 - d₂ * N + d₂ * K * ((p : ℝ) - 4 + 2 / (p : ℝ))) -
        (1 - d₁ * N + 3 * d₁ * K + d₁ * K * ((p : ℝ) - 4 + 2 / (p : ℝ))) =
        d₂ * K * (12 * (p : ℝ) - 30) / (p : ℝ) := by
      have hd1_eq : d₁ = 16 * d₂ := by dsimp [d₂]; ring
      rw [hd1_eq, ← hN_eq]; field_simp; ring
    rw [heq]; exact div_pos (mul_pos (mul_pos hd2_pos (by linarith)) (by linarith)) hp_pos
  linarith

/-- **Observation 1(1) at `p = 2`**: for every `m ≥ 1`, `alphaEnergy` of
`unitaryAdditionCayleyGraph (2 ^ m)` is antitone on `[0, 1)`. -/
theorem antitoneOn_alphaEnergy_uacg_two_pow {m : ℕ} [NeZero (2 ^ m)] (hm : 1 ≤ m) :
    AntitoneOn (alphaEnergy (unitaryAdditionCayleyGraph (2 ^ m))) (Set.Ico (0 : ℝ) 1) := by
  intro α hα β hβ hαβ
  have hm_ne : m ≠ 0 := by omega
  have hn : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
  rw [alphaEnergy_uacg_of_even hn (even_two.pow_of_ne_zero hm_ne) hα,
    alphaEnergy_uacg_of_even hn (even_two.pow_of_ne_zero hm_ne) hβ]
  have h1 : 0 ≤ ((2 : ℝ) ^ (2 ^ m).primeFactors.card) * ((2 ^ m).totient : ℝ) := by positivity
  nlinarith

/-- **Observation 1(2) (strict, all `α ∈ [0, 1)`)**: for every prime `p ≥ 5`, `m ≥ 2`, and
`α ∈ [0, 1)`, $\varepsilon_\alpha(K_{p^m}) < \varepsilon_\alpha(G_{p^m})$. -/
theorem uacg_primePow_isStrictAlphaHyperenergeticAt {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy (⊤ : SimpleGraph (ZMod (p ^ m))) α <
      alphaEnergy (unitaryAdditionCayleyGraph (p ^ m)) α := by
  let N : ℝ := (p ^ m : ℝ); let K : ℝ := (p ^ (m - 1) : ℝ)
  have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp_pos : (0 : ℝ) < p := by linarith
  have hK_ge : (p : ℝ) ≤ K := by
    dsimp [K]; exact_mod_cast Nat.le_self_pow (by omega : m - 1 ≠ 0) p
  have hN_eq : (p : ℝ) * K = N := pow_real_eq_mul_pow_pred (by omega)
  have hy_ge : (1 - α) * N - 1 ≤ uacgPrimePowY p m α := by
    rw [uacgPrimePowY_def]
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith :
      ((1 - α) * N - 1) ^ 2 ≤ (1 - N + α * N) ^ 2 + 4 * (1 - α) * K))
  have hpair_ge : uacgPrimePowY p m α ≤
      |(uacgPrimePowX p m α - uacgPrimePowY p m α) / 2 -
        α * (N - 1) * ((p : ℝ) - 1) / (p : ℝ)| +
      |(uacgPrimePowX p m α + uacgPrimePowY p m α) / 2 -
        α * (N - 1) * ((p : ℝ) - 1) / (p : ℝ)| := by
    let a := (uacgPrimePowX p m α + uacgPrimePowY p m α) / 2 -
      α * (N - 1) * ((p : ℝ) - 1) / (p : ℝ)
    let b := (uacgPrimePowX p m α - uacgPrimePowY p m α) / 2 -
      α * (N - 1) * ((p : ℝ) - 1) / (p : ℝ)
    have hsub : a - b = uacgPrimePowY p m α := by dsimp [a, b]; ring
    have hy_pos := uacgPrimePowY_pos (by omega : 3 ≤ p) hα.2.le (m := m)
    have h1 : uacgPrimePowY p m α ≤ |a| + |b| :=
      (by rw [← hsub, abs_of_pos (hsub ▸ hy_pos)] : uacgPrimePowY p m α ≤ |a - b|).trans
        (abs_sub a b)
    dsimp [a, b] at h1; linarith
  have h3 : (((p : ℝ) - 1) / (2 * (p : ℝ))) * ((N - (p : ℝ)) * (1 - α) - α) ≤
      (((p : ℝ) - 1) / (2 * (p : ℝ))) * |(N - (p : ℝ)) * (1 - α) - α| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg (by linarith) (by linarith))
  have hlb_eq :
      (3 * N - 5 * K - (p : ℝ) - 1) / 2 +
        (α / (2 * (p : ℝ))) *
          (-3 * (p : ℝ) * N + 9 * N - 4 * K + (p : ℝ) ^ 2 - 2 * (p : ℝ) + 1) +
        (((p : ℝ) - 1) / (2 * (p : ℝ))) * ((N - (p : ℝ)) * (1 - α) - α) +
        ((1 - α) * N - 1) - 2 * (1 - α) * (N - 1) =
      (1 - α) * (K * ((p : ℝ) - 3) - ((p : ℝ) - 1)) +
        α * (((2 * K - 3) * (p : ℝ) - 2 * K + 1) / (p : ℝ)) := by
    field_simp; rw [← hN_eq]; ring
  have h0_pos : 0 < K * ((p : ℝ) - 3) - ((p : ℝ) - 1) := by nlinarith
  have h1_pos : 0 < ((2 * K - 3) * (p : ℝ) - 2 * K + 1) / (p : ℝ) :=
    div_pos (by nlinarith) hp_pos
  have hlb_pos : 0 < (1 - α) * (K * ((p : ℝ) - 3) - ((p : ℝ) - 1)) +
      α * (((2 * K - 3) * (p : ℝ) - 2 * K + 1) / (p : ℝ)) := by
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα.2; nlinarith [hα.1]
  rw [alphaEnergy_top_zmod (p ^ m) hα.2.le, Nat.cast_pow,
    alphaEnergy_uacg_primePow hp (by omega) (by omega) hα,
    show (p ^ (m + 1) : ℝ) = (p : ℝ) * N by dsimp [N]; rw [pow_succ']]
  dsimp [N, K] at h3 hy_ge hpair_ge hlb_eq hlb_pos ⊢; linarith

/-- **Observation 1(2) (strict class)**: `unitaryAdditionCayleyGraph (p ^ m)` is strictly
$A_\alpha$-hyperenergetic for every prime `p ≥ 5` and `m ≥ 2`. -/
theorem uacg_primePow_isStrictAlphaHyperenergetic {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m) :
    IsStrictAlphaHyperenergetic (unitaryAdditionCayleyGraph (p ^ m)) :=
  ⟨by rw [ZMod.card]; exact Nat.one_le_pow m p hp.pos, 0, ⟨le_refl 0, by norm_num⟩,
    uacg_primePow_isStrictAlphaHyperenergeticAt hp hp5 hm ⟨le_refl 0, by norm_num⟩⟩

/-- **Observation 1(2)**: `unitaryAdditionCayleyGraph (p ^ m)` is $A_\alpha$-hyperenergetic
for every prime `p ≥ 5` and `m ≥ 2`. -/
theorem uacg_primePow_isAlphaHyperenergetic {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m) :
    IsAlphaHyperenergetic (unitaryAdditionCayleyGraph (p ^ m)) :=
  isStrictAlphaHyperenergetic_isAlphaHyperenergetic
    (uacg_primePow_isStrictAlphaHyperenergetic hp hp5 hm)

/-- **Observation 1(3) (general statement)**: for every odd prime `p ≥ 3` and `m ≥ 1`, there
exists `α ∈ (2 / 5, 1)` at which `(unitaryAdditionCayleyGraph (p ^ m))ᶜ` is strictly
$A_\alpha$-hyperenergetic. -/
theorem uacg_compl_primePow_exists_hyperenergetic_gt {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ∃ α ∈ Set.Ico (0 : ℝ) 1, (2 / 5 : ℝ) < α ∧
      alphaEnergy (⊤ : SimpleGraph (ZMod (p ^ m))) α <
        alphaEnergy ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α ∧
      IsAlphaHyperenergeticAt ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α := by
  let N : ℝ := (p ^ m : ℝ); let K : ℝ := (p ^ (m - 1) : ℝ)
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < p := by linarith
  have hK_ge : (1 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast Nat.one_le_pow (m - 1) p hp.pos
  have hN_eq : (p : ℝ) * K = N := pow_real_eq_mul_pow_pred hm
  have hN_ge : (3 : ℝ) ≤ N := by nlinarith
  let α : ℝ := 1 - 1 / (2 * N + 2)
  have hα_ge : (7 / 8 : ℝ) ≤ α := by
    dsimp [α]
    have : 1 / (2 * N + 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hα_mem : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by
    dsimp [α]; have hinv : (0 : ℝ) < 1 / (2 * N + 2) := by positivity
    linarith⟩
  have hhigh : N / (N + 1) ≤ α := by
    dsimp [α]; rw [show 1 - 1 / (2 * N + 2) = (2 * N + 1) / (2 * N + 2) by field_simp; ring,
      div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have htop_lt : alphaEnergy (⊤ : SimpleGraph (ZMod (p ^ m))) α < 1 := by
    rw [alphaEnergy_top_zmod (p ^ m) hα_mem.2.le, Nat.cast_pow]; dsimp [α, N]
    rw [show 2 * (1 - (1 - 1 / (2 * (p ^ m : ℝ) + 2))) * ((p ^ m : ℝ) - 1) =
        ((p ^ m : ℝ) - 1) / ((p ^ m : ℝ) + 1) by field_simp; ring,
      div_lt_one (by linarith)]; linarith
  have hcompl_gt : (1 : ℝ) < alphaEnergy ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α := by
    rw [alphaEnergy_uacg_compl_primePow_of_high hp hp3 hm hα_mem hhigh, lt_div_iff₀ hp_pos]
    have hsub_ge : (p : ℝ) - 1 ≤ N - K := by nlinarith
    dsimp [N, K] at hsub_ge ⊢; nlinarith
  exact ⟨α, hα_mem, by linarith, lt_trans htop_lt hcompl_gt,
    ⟨by rw [ZMod.card]; exact Nat.one_le_pow m p hp.pos, hα_mem, (lt_trans htop_lt hcompl_gt).le⟩⟩

/-- Exact $A_\alpha$-energy of `(unitaryAdditionCayleyGraph (2 ^ m))ᶜ` (`m ≥ 1`, `α ∈ [0, 1)`),
showing that `p = 2` is excluded from Observation 1(3). -/
theorem alphaEnergy_uacg_compl_two_pow {m : ℕ} [NeZero (2 ^ m)] (hm : 1 ≤ m)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    alphaEnergy ((unitaryAdditionCayleyGraph (2 ^ m))ᶜ) α =
      2 * (1 - α) * ((2 ^ m : ℝ) - 2) := by
  have hm_ne : m ≠ 0 := by omega
  have hn : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
  have heven : Even (2 ^ m) := even_two.pow_of_ne_zero hm_ne
  have hpf : (2 ^ m).primeFactors = {2} := by
    rw [Nat.primeFactors_pow 2 hm_ne, Nat.prime_two.primeFactors]
  rw [alphaEnergy_uacg_compl_of_even hn heven hα, hpf, Finset.card_singleton,
    Finset.prod_singleton, Finset.prod_singleton]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  norm_num; ring

/-- **Observation 1(3) `p = 2` obstruction**: `(unitaryAdditionCayleyGraph (2 ^ m))ᶜ` is NOT
$A_\alpha$-hyperenergetic for any `m ≥ 1` (so the odd-prime condition `p ≥ 3` is sharp). -/
theorem not_isAlphaHyperenergetic_uacg_compl_two_pow {m : ℕ} [NeZero (2 ^ m)] (hm : 1 ≤ m) :
    ¬ IsAlphaHyperenergetic ((unitaryAdditionCayleyGraph (2 ^ m))ᶜ) := by
  rintro ⟨_, α, hα, hle⟩
  rw [alphaEnergy_top_zmod (2 ^ m) hα.2.le, alphaEnergy_uacg_compl_two_pow hm hα] at hle
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  push_cast at hle
  nlinarith

/-- **Observation 1(3) example counterexample ($\overline{G_9}$)**: `1 / 2 > 0.428571428571`,
yet $\varepsilon_{1/2}(\overline{G_9}) = 6 < 8 = \varepsilon_{1/2}(K_9)$. -/
theorem obs1_part3_example_nine_counterexample :
    (428571428571 / 1000000000000 : ℝ) < 1 / 2 ∧
      alphaEnergy ((unitaryAdditionCayleyGraph 9)ᶜ) (1 / 2) = 6 ∧
      alphaEnergy (⊤ : SimpleGraph (ZMod 9)) (1 / 2) = 8 ∧
      ¬ IsAlphaHyperenergeticAt ((unitaryAdditionCayleyGraph 9)ᶜ) (1 / 2) := by
  have hiso : (unitaryAdditionCayleyGraph 9)ᶜ ≃g (unitaryAdditionCayleyGraph (3 ^ 2))ᶜ :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  have hE : alphaEnergy ((unitaryAdditionCayleyGraph 9)ᶜ) (1 / 2) = 6 := by
    rw [iso_alphaEnergy_eq hiso (1 / 2), alphaEnergy_uacg_compl_primePow_of_le_low (p := 3)
      (m := 2) (by decide) (by decide) (by decide) ⟨by norm_num, by norm_num⟩ (by norm_num)]
    norm_num
  have hK : alphaEnergy (⊤ : SimpleGraph (ZMod 9)) (1 / 2) = 8 := by
    rw [alphaEnergy_top_zmod 9 (by norm_num : (1 / 2 : ℝ) ≤ 1)]; norm_num
  exact ⟨by norm_num, hE, hK, fun h ↦ by linarith [h.2.2]⟩

/-- **Observation 1(3) example counterexample ($\overline{G_{25}}$)**: `1 / 2 > 0.438596491228`,
yet $\varepsilon_{1/2}(\overline{G_{25}}) = 84 / 5 < 24 = \varepsilon_{1/2}(K_{25})$. -/
theorem obs1_part3_example_twentyfive_counterexample :
    (438596491228 / 1000000000000 : ℝ) < 1 / 2 ∧
      alphaEnergy ((unitaryAdditionCayleyGraph 25)ᶜ) (1 / 2) = 84 / 5 ∧
      alphaEnergy (⊤ : SimpleGraph (ZMod 25)) (1 / 2) = 24 ∧
      ¬ IsAlphaHyperenergeticAt ((unitaryAdditionCayleyGraph 25)ᶜ) (1 / 2) := by
  have hiso : (unitaryAdditionCayleyGraph 25)ᶜ ≃g (unitaryAdditionCayleyGraph (5 ^ 2))ᶜ :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  have hE : alphaEnergy ((unitaryAdditionCayleyGraph 25)ᶜ) (1 / 2) = 84 / 5 := by
    rw [iso_alphaEnergy_eq hiso (1 / 2), alphaEnergy_uacg_compl_primePow_of_le_low (p := 5)
      (m := 2) (by decide) (by decide) (by decide) ⟨by norm_num, by norm_num⟩ (by norm_num)]
    norm_num
  have hK : alphaEnergy (⊤ : SimpleGraph (ZMod 25)) (1 / 2) = 24 := by
    rw [alphaEnergy_top_zmod 25 (by norm_num : (1 / 2 : ℝ) ≤ 1)]; norm_num
  exact ⟨by norm_num, hE, hK, fun h ↦ by linarith [h.2.2]⟩

/-- **Repaired exact threshold for $\overline{G_9}$**: `(unitaryAdditionCayleyGraph 9)ᶜ` is
$A_\alpha$-hyperenergetic at `α` if and only if `3 / 4 ≤ α ∧ α < 1`. -/
theorem uacg_compl_nine_isAlphaHyperenergeticAt_iff (α : ℝ) :
    IsAlphaHyperenergeticAt ((unitaryAdditionCayleyGraph 9)ᶜ) α ↔ 3 / 4 ≤ α ∧ α < 1 := by
  have hiso : (unitaryAdditionCayleyGraph 9)ᶜ ≃g (unitaryAdditionCayleyGraph (3 ^ 2))ᶜ :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  rw [isAlphaHyperenergeticAt_iff]
  constructor
  · rintro ⟨_, hα, hle⟩; refine ⟨?_, hα.2⟩
    by_contra hlt; push Not at hlt
    rw [alphaEnergy_top_zmod 9 hα.2.le, iso_alphaEnergy_eq hiso α,
      alphaEnergy_uacg_compl_primePow_of_le_low (p := 3) (m := 2) (by decide) (by decide)
        (by decide) hα (by norm_num; linarith)] at hle
    norm_num at hle; linarith
  · rintro ⟨h34, h1⟩
    have hα : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, h1⟩
    refine ⟨by rw [ZMod.card]; decide, hα, ?_⟩
    rw [alphaEnergy_top_zmod 9 h1.le, iso_alphaEnergy_eq hiso α]
    by_cases h910 : α ≤ 9 / 10
    · rw [alphaEnergy_uacg_compl_primePow_of_mid (p := 3) (m := 2) (by decide) (by decide)
        (by decide) hα (by norm_num; linarith) (by norm_num; linarith)]; norm_num; linarith
    · push Not at h910
      rw [alphaEnergy_uacg_compl_primePow_of_high (p := 3) (m := 2) (by decide) (by decide)
        (by decide) hα (by norm_num; linarith)]; norm_num; linarith

end Observation1

/-! ### 2. Observation 2 (`UACG.tex:809-824`, Tables 1–3) -/

section Observation2

/-- **Observation 2(1) concrete example (`Table 2`)**: `G_9` is $A_\alpha$-borderenergetic at
`α = 3 / 8` with common $A_\alpha$-energy `10`. -/
theorem uacg_nine_borderenergetic_at_three_eighths :
    IsAlphaBorderenergeticAt (unitaryAdditionCayleyGraph 9) (3 / 8) ∧
      alphaEnergy (unitaryAdditionCayleyGraph 9) (3 / 8) = 10 := by
  have hiso : unitaryAdditionCayleyGraph 9 ≃g unitaryAdditionCayleyGraph (3 ^ 2) :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  have hE : alphaEnergy (unitaryAdditionCayleyGraph 9) (3 / 8) = 10 := by
    rw [iso_alphaEnergy_eq hiso (3 / 8),
      alphaEnergy_uacg_three_pow (m := 2) (by decide) ⟨by norm_num, by norm_num⟩,
      uacgPrimePowY_def]; norm_num
    rw [show (1849 : ℝ) = 43 ^ 2 by norm_num, show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  have hK : alphaEnergy (⊤ : SimpleGraph (ZMod 9)) (3 / 8) = 10 := by
    rw [alphaEnergy_top_zmod 9 (by norm_num : (3 / 8 : ℝ) ≤ 1)]; norm_num
  exact ⟨⟨by rw [ZMod.card]; decide, ⟨by norm_num, by norm_num⟩, hE.trans hK.symm⟩, hE⟩

/-- **Observation 2(1) (existence with quantitative vanishing bound)**: for every `m ≥ 1`, there
exists `α ∈ [0, min (3 / 4) (2 / 3 ^ (m - 1))] ⊆ [0, 1)` such that
`unitaryAdditionCayleyGraph (3 ^ m)` is $A_\alpha$-borderenergetic at `α`. -/
theorem uacg_three_pow_borderenergetic_exists {m : ℕ} (hm : 1 ≤ m) :
    ∃ α ∈ Set.Ico (0 : ℝ) 1,
      IsAlphaBorderenergeticAt (unitaryAdditionCayleyGraph (3 ^ m)) α ∧
        0 ≤ α ∧ α ≤ min (3 / 4 : ℝ) (2 / (3 ^ (m - 1) : ℝ)) := by
  let K : ℝ := (3 ^ (m - 1) : ℝ)
  have h3m : (3 : ℝ) * K = (3 ^ m : ℝ) := by simpa [K] using pow_real_eq_mul_pow_pred (p := 3) hm
  have hK_ge : (1 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast Nat.one_le_pow (m - 1) 3 (by decide)
  let g : ℝ → ℝ := fun α ↦
    2 * K - 2 + (α / 6) * (4 - 4 * K) + (1 / 3 : ℝ) * |((3 ^ m : ℝ) - 3) * (1 - α) - α| +
      uacgPrimePowY 3 m α - 2 * (1 - α) * ((3 ^ m : ℝ) - 1)
  have hg_cont : Continuous g := by dsimp [g]; simp_rw [uacgPrimePowY_def]; fun_prop
  have hg_eq (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
      g α = alphaEnergy (unitaryAdditionCayleyGraph (3 ^ m)) α -
        alphaEnergy (⊤ : SimpleGraph (ZMod (3 ^ m))) α := by
    rw [alphaEnergy_uacg_three_pow hm hα, alphaEnergy_top_zmod (3 ^ m) hα.2.le, Nat.cast_pow]
    simp only [Nat.cast_ofNat]; rfl
  have hg0 : g 0 < 0 := by
    dsimp [g]
    rw [abs_of_nonneg (by linarith : 0 ≤ ((3 ^ m : ℝ) - 3) * (1 - 0) - 0)]
    have hy0 : uacgPrimePowY 3 m 0 < 3 * K + 1 := by
      rw [uacgPrimePowY_def, Real.sqrt_lt' (by linarith)]
      simp only [Nat.cast_ofNat]; rw [← h3m]; nlinarith
    rw [← h3m]; linarith
  let b : ℝ := min (3 / 4 : ℝ) (2 / K)
  have hb_pos : 0 ≤ b := le_min (by norm_num) (by positivity)
  have hb_lt1 : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hgb : 0 < g b := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [show b = 3 / 4 by dsimp [b, K]; norm_num]; dsimp [g, K]
      rw [uacgPrimePowY_def]; norm_num
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hpos : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]
    · have hK3 : (3 : ℝ) ≤ K := by
        dsimp [K]; exact_mod_cast Nat.le_self_pow (by omega : m - 1 ≠ 0) 3
      rw [show b = 2 / K from min_eq_right (by rw [div_le_iff₀ (by linarith)]; linarith)]
      dsimp [g]
      have hmid_le : ((3 ^ m : ℝ) - 3) * (1 - 2 / K) - 2 / K ≤
          |((3 ^ m : ℝ) - 3) * (1 - 2 / K) - 2 / K| := le_abs_self _
      have hy_ge : (1 - 2 / K) * (3 ^ m : ℝ) - 1 ≤ uacgPrimePowY 3 m (2 / K) := by
        rw [uacgPrimePowY_def]
        have h1b : 0 ≤ 1 - 2 / K := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
        exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith :
          ((1 - 2 / K) * (3 ^ m : ℝ) - 1) ^ 2 ≤
            (1 - (3 ^ m : ℝ) + 2 / K * (3 ^ m : ℝ)) ^ 2 + 4 * (1 - 2 / K) * K))
      have hlb : 2 * K - 2 + (2 / K / 6) * (4 - 4 * K) +
          (1 / 3 : ℝ) * (((3 ^ m : ℝ) - 3) * (1 - 2 / K) - 2 / K) +
          ((1 - 2 / K) * (3 ^ m : ℝ) - 1) - 2 * (1 - 2 / K) * ((3 ^ m : ℝ) - 1) =
          (2 * K - 4) / (3 * K) := by rw [← h3m]; field_simp; ring
      have hpos : 0 < (2 * K - 4) / (3 * K) := div_pos (by linarith) (by linarith)
      linarith
  obtain ⟨α, hα_mem, hα_zero⟩ :=
    intermediate_value_Icc hb_pos hg_cont.continuousOn ⟨hg0.le, hgb.le⟩
  have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα_mem.1, lt_of_le_of_lt hα_mem.2 hb_lt1⟩
  exact ⟨α, hα_Ico, ⟨by rw [ZMod.card]; exact Nat.one_le_pow m 3 (by decide), hα_Ico,
    sub_eq_zero.mp (by rw [← hg_eq α hα_Ico, hα_zero])⟩, hα_mem.1, hα_mem.2⟩

/-- **Observation 2(1) (convergence to `0`)**: there exists a sequence `α : ℕ → ℝ` such that
`unitaryAdditionCayleyGraph (3 ^ m)` is $A_\alpha$-borderenergetic at `α m` for every `m ≥ 1`
and `α m → 0` as `m → ∞`. -/
theorem uacg_three_pow_borderenergetic_tendsto_zero :
    ∃ α : ℕ → ℝ,
      (∀ m ≥ 1, IsAlphaBorderenergeticAt (unitaryAdditionCayleyGraph (3 ^ m)) (α m)) ∧
      Filter.Tendsto α Filter.atTop (nhds 0) := by
  let α : ℕ → ℝ := fun m ↦
    if hm : 1 ≤ m then (uacg_three_pow_borderenergetic_exists hm).choose else 0
  refine ⟨α, fun m hm ↦ ?_, ?_⟩
  · simp only [α, hm, ↓reduceDIte]
    exact (uacg_three_pow_borderenergetic_exists hm).choose_spec.2.1
  · have hbound : Filter.Tendsto (fun m : ℕ ↦ 6 * ((1 / 3 : ℝ) ^ m)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) < 1)).const_mul (6 : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ ?_) ?_ hbound
    · by_cases hm : 1 ≤ m
      · simp only [α, hm, ↓reduceDIte]
        exact (uacg_three_pow_borderenergetic_exists hm).choose_spec.2.2.1
      · simp [α, hm]
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      simp only [α, hm, ↓reduceDIte]
      have hle := le_trans (uacg_three_pow_borderenergetic_exists hm).choose_spec.2.2.2
        (min_le_right _ _)
      have hpow : 2 / (3 ^ (m - 1) : ℝ) = 6 * (1 / 3 : ℝ) ^ m := by
        have h3m : (3 : ℝ) * (3 : ℝ) ^ (m - 1) = (3 : ℝ) ^ m := by
          simpa using pow_real_eq_mul_pow_pred (p := 3) hm
        rw [one_div, inv_pow, ← div_eq_mul_inv, ← h3m]; field_simp; ring
      rwa [← hpow]

/-- **Observation 2(1) (non-borderenergeticity for `p ≥ 5, m ≥ 2`)**: for every prime `p ≥ 5`
and `m ≥ 2`, `unitaryAdditionCayleyGraph (p ^ m)` is NOT $A_\alpha$-borderenergetic. -/
theorem not_isAlphaBorderenergetic_uacg_primePow {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2 ≤ m) :
    ¬ IsAlphaBorderenergetic (unitaryAdditionCayleyGraph (p ^ m)) := by
  rintro ⟨_, α, hα, heq⟩
  exact (uacg_primePow_isStrictAlphaHyperenergeticAt hp hp5 hm hα).ne heq.symm

/-- **Observation 2(2)**: for every odd prime `p ≥ 3` and every `m ≥ 1`,
`unitaryAdditionCayleyGraph (p ^ m)` is NOT adjacency borderenergetic. -/
theorem not_isBorderenergetic_uacg_primePow {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ¬ (unitaryAdditionCayleyGraph (p ^ m)).IsBorderenergetic := by
  intro hborder
  rw [SimpleGraph.isBorderenergetic_iff, ZMod.card, ← alphaEnergy_zero_eq_energy] at hborder
  have hE := hborder.2
  by_cases hm1 : m = 1
  · subst hm1
    have h0 := alphaEnergy_uacg_primePow_zero hp hp3 (le_refl 1)
    have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hy_lt : uacgPrimePowY p 1 0 < (p : ℝ) + 1 := by
      rw [uacgPrimePowY_def, Real.sqrt_lt' (by linarith)]; norm_num; nlinarith
    simp only [pow_one, Nat.sub_self, pow_zero, sub_self, mul_zero, add_zero] at h0 hE; linarith
  · have hm2 : 2 ≤ m := by omega
    by_cases hp3eq : p = 3
    · subst hp3eq
      have h0 := alphaEnergy_uacg_three_pow hm ⟨le_refl 0, by norm_num⟩
      have h3m : (3 : ℝ) * (3 ^ (m - 1) : ℝ) = (3 ^ m : ℝ) := by
        simpa using pow_real_eq_mul_pow_pred (p := 3) hm
      have hK_ge : (1 : ℝ) ≤ (3 ^ (m - 1) : ℝ) := by
        exact_mod_cast Nat.one_le_pow (m - 1) 3 (by decide)
      have hy_lt : uacgPrimePowY 3 m 0 < 3 * (3 ^ (m - 1) : ℝ) + 1 := by
        rw [uacgPrimePowY_def, Real.sqrt_lt' (by linarith)]
        simp only [Nat.cast_ofNat]; rw [← h3m]; nlinarith
      simp only [zero_div, zero_mul, add_zero, sub_zero, mul_one] at h0
      rw [abs_of_nonneg (by linarith : 0 ≤ (3 ^ m : ℝ) - 3)] at h0
      rw [h0, Nat.cast_pow, Nat.cast_ofNat, ← h3m] at hE; linarith
    · have hp5 : 5 ≤ p := by
        have hne4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
        omega
      have hlt := uacg_primePow_isStrictAlphaHyperenergeticAt hp hp5 hm2 ⟨le_refl 0, by norm_num⟩
      rw [alphaEnergy_top_zmod (p ^ m) (by norm_num : (0 : ℝ) ≤ 1)] at hlt; linarith

/-- At `n = 2`, `unitaryAdditionCayleyGraph 2` coincides with the complete graph `⊤` on
`ZMod 2`. -/
theorem unitaryAdditionCayleyGraph_two_eq_top : unitaryAdditionCayleyGraph 2 = ⊤ := by
  ext x y
  simp only [unitaryAdditionCayleyGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro hxy
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | exact isUnit_one

/-- **Observation 2(2) counterexample at `p = 2, m = 1`**: `unitaryAdditionCayleyGraph 2` ($= K_2$)
IS adjacency borderenergetic, refuting the unrestricted claim for all primes `p` and `m ≥ 1`. -/
theorem isBorderenergetic_uacg_two : (unitaryAdditionCayleyGraph 2).IsBorderenergetic := by
  rw [SimpleGraph.isBorderenergetic_iff, ZMod.card, ← alphaEnergy_zero_eq_energy,
    alphaEnergy_uacg_of_even (n := 2) (by decide) ⟨1, rfl⟩ ⟨le_refl 0, by norm_num⟩,
    Nat.prime_two.primeFactors, Finset.card_singleton, Nat.totient_two]
  norm_num

/-- **Observation 2(2) at `p = 2, m ≥ 2`**: for every `m ≥ 2`, `unitaryAdditionCayleyGraph (2 ^ m)`
is NOT adjacency borderenergetic. -/
theorem not_isBorderenergetic_uacg_two_pow_of_two_le {m : ℕ} [NeZero (2 ^ m)] (hm : 2 ≤ m) :
    ¬ (unitaryAdditionCayleyGraph (2 ^ m)).IsBorderenergetic := by
  intro hborder
  rw [SimpleGraph.isBorderenergetic_iff, ZMod.card, ← alphaEnergy_zero_eq_energy] at hborder
  have hm_ne : m ≠ 0 := by omega
  have hn : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm)
  have hE := hborder.2
  rw [alphaEnergy_uacg_of_even hn (even_two.pow_of_ne_zero hm_ne) ⟨le_refl 0, by norm_num⟩,
    Nat.primeFactors_pow 2 hm_ne, Nat.prime_two.primeFactors, Finset.card_singleton,
    Nat.totient_prime_pow Nat.prime_two (by omega : 1 ≤ m),
    show 2 - 1 = 1 by decide] at hE
  have hpow : (4 : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm)
  have h2m : (2 : ℝ) * (2 ^ (m - 1) : ℝ) = (2 ^ m : ℝ) := by
    simpa using pow_real_eq_mul_pow_pred (p := 2) (by omega)
  simp only [pow_one, sub_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hE
  linarith

/-- **Observation 2(3) (general refutation on `[0, 1 / 2]`)**: for every odd prime `p ≥ 3`,
`m ≥ 1`, and `α ∈ [0, 1 / 2]`, $\varepsilon_\alpha(\overline{G_{p^m}}) <
\varepsilon_\alpha(K_{p^m})$. -/
theorem uacg_compl_primePow_alphaEnergy_lt_top_of_le_half {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    alphaEnergy ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α <
      alphaEnergy (⊤ : SimpleGraph (ZMod (p ^ m))) α := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < p := by linarith
  have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  rw [alphaEnergy_top_zmod (p ^ m) hα_Ico.2.le, Nat.cast_pow]
  by_cases hm1 : m = 1
  · subst hm1
    have hmid1 : ((p ^ 1 : ℝ) - (p : ℝ)) / ((p ^ 1 : ℝ) - 1) ≤ α := by simp [hα.1]
    have hmid2 : α ≤ (p ^ 1 : ℝ) / ((p ^ 1 : ℝ) + 1) := by
      have : (1 / 2 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      simpa using le_trans hα.2 this
    rw [alphaEnergy_uacg_compl_primePow_of_mid hp hp3 (le_refl 1) hα_Ico hmid1 hmid2,
      div_lt_iff₀ hp_pos]
    simp only [Nat.sub_self, pow_zero, pow_succ]
    have hdiff : 2 * (1 - α) * ((p : ℝ) - 1) * (p : ℝ) -
        ((p : ℝ) * (p : ℝ) - (p : ℝ) +
          α * (-((p : ℝ) * (p : ℝ)) + 3 * (p : ℝ) - 2 * 1 - (p : ℝ) + 1)) =
        ((p : ℝ) - 1) * ((p : ℝ) - α * ((p : ℝ) + 1)) := by ring
    have hpos : 0 < ((p : ℝ) - 1) * ((p : ℝ) - α * ((p : ℝ) + 1)) :=
      mul_pos (by linarith) (by nlinarith [hα.2])
    linarith
  · have hm2 : 2 ≤ m := by omega
    let N : ℝ := (p ^ m : ℝ); let K : ℝ := (p ^ (m - 1) : ℝ)
    have hK_ge : (p : ℝ) ≤ K := by
      dsimp [K]; exact_mod_cast Nat.le_self_pow (by omega : m - 1 ≠ 0) p
    have hN_eq : (p : ℝ) * K = N := pow_real_eq_mul_pow_pred hm
    have hN_pos : 0 < N := by nlinarith
    have hlow : α ≤ (N - (p : ℝ)) / (N - 1) := le_trans hα.2
      (by rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]; nlinarith)
    rw [alphaEnergy_uacg_compl_primePow_of_le_low hp hp3 hm hα_Ico hlow,
      show (p ^ (m + 1) : ℝ) = (p : ℝ) * N by dsimp [N]; rw [pow_succ'], div_lt_iff₀ hp_pos]
    have hD : 2 * (1 - α) * (N - 1) * (p : ℝ) -
        ((p : ℝ) * N + N - 2 * (p : ℝ) + α * (-((p : ℝ) * N) + N - 2 * K - (p : ℝ) + 3)) =
        (1 - 2 * α) * (N * ((p : ℝ) - 1)) +
          α * (((p : ℝ) - 3) * N + 2 * K + 3 * ((p : ℝ) - 1)) := by ring
    have h12 : 0 ≤ 1 - 2 * α := by linarith [hα.2]
    have h0_pos : 0 < N * ((p : ℝ) - 1) := mul_pos hN_pos (by linarith)
    have hhalf_pos : 0 < ((p : ℝ) - 3) * N + 2 * K + 3 * ((p : ℝ) - 1) := by nlinarith
    have hpos : 0 < (1 - 2 * α) * (N * ((p : ℝ) - 1)) +
        α * (((p : ℝ) - 3) * N + 2 * K + 3 * ((p : ℝ) - 1)) := by
      rcases eq_or_lt_of_le hα.1 with rfl | hα_pos <;> nlinarith
    dsimp [N, K] at hD hpos ⊢; linarith

/-- **Observation 2(3) (refutation on `(2 / 5, 1 / 2)`)**: for every odd prime `p ≥ 3` and
`m ≥ 1`, `(unitaryAdditionCayleyGraph (p ^ m))ᶜ` is NEVER $A_\alpha$-borderenergetic at any
`α ∈ (2 / 5, 1 / 2)`. -/
theorem not_exists_borderenergetic_uacg_compl_primePow_Ioo {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ¬ ∃ α ∈ Set.Ioo (2 / 5 : ℝ) (1 / 2),
      IsAlphaBorderenergeticAt ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α := by
  rintro ⟨α, hα, hborder⟩
  exact (uacg_compl_primePow_alphaEnergy_lt_top_of_le_half hp hp3 hm
    ⟨by linarith [hα.1], hα.2.le⟩).ne hborder.2.2

/-- **Observation 2(3) concrete example refutations**: refutes the four claimed borderenergetic
parameters for $\overline{G_5}$ (`5 / 11` and `0.454545454545`) and $\overline{G_{49}}$
(`49 / 109` and `0.449541284404`). -/
theorem obs2_part3_concrete_counterexamples :
    ¬ IsAlphaBorderenergeticAt ((unitaryAdditionCayleyGraph 5)ᶜ) (5 / 11) ∧
      ¬ IsAlphaBorderenergeticAt ((unitaryAdditionCayleyGraph 5)ᶜ)
        (454545454545 / 1000000000000) ∧
      ¬ IsAlphaBorderenergeticAt ((unitaryAdditionCayleyGraph 49)ᶜ) (49 / 109) ∧
      ¬ IsAlphaBorderenergeticAt ((unitaryAdditionCayleyGraph 49)ᶜ)
        (449541284404 / 1000000000000) := by
  have hiso5 : (unitaryAdditionCayleyGraph 5)ᶜ ≃g (unitaryAdditionCayleyGraph (5 ^ 1))ᶜ :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  have hiso49 : (unitaryAdditionCayleyGraph 49)ᶜ ≃g (unitaryAdditionCayleyGraph (7 ^ 2))ᶜ :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (uacg_compl_primePow_alphaEnergy_lt_top_of_le_half (p := 5) (m := 1)
      (by decide) (by decide) (by decide) ⟨by norm_num, by norm_num⟩).ne
      ((iso_isAlphaBorderenergeticAt_iff hiso5 _).mp h).2.2
  · exact (uacg_compl_primePow_alphaEnergy_lt_top_of_le_half (p := 5) (m := 1)
      (by decide) (by decide) (by decide) ⟨by norm_num, by norm_num⟩).ne
      ((iso_isAlphaBorderenergeticAt_iff hiso5 _).mp h).2.2
  · exact (uacg_compl_primePow_alphaEnergy_lt_top_of_le_half (p := 7) (m := 2)
      (by decide) (by decide) (by decide) ⟨by norm_num, by norm_num⟩).ne
      ((iso_isAlphaBorderenergeticAt_iff hiso49 _).mp h).2.2
  · exact (uacg_compl_primePow_alphaEnergy_lt_top_of_le_half (p := 7) (m := 2)
      (by decide) (by decide) (by decide) ⟨by norm_num, by norm_num⟩).ne
      ((iso_isAlphaBorderenergeticAt_iff hiso49 _).mp h).2.2

/-- **Observation 2(3) repaired companion**: for every odd prime `p ≥ 3` and every `m ≥ 1`,
`(unitaryAdditionCayleyGraph (p ^ m))ᶜ` IS $A_\alpha$-borderenergetic at an explicit parameter
`α ∈ (1 / 2, 1)` (`p / (p + 1)` when `m = 1`, and `p ^ m / (p ^ m + 2 * p ^ (m - 1) - 3)` when
`m ≥ 2`). -/
theorem uacg_compl_primePow_borderenergetic_gt_half {p m : ℕ} [NeZero (p ^ m)]
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) :
    ∃ α ∈ Set.Ioo (1 / 2 : ℝ) 1,
      IsAlphaBorderenergeticAt ((unitaryAdditionCayleyGraph (p ^ m))ᶜ) α := by
  have hp_real : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < p := by linarith
  by_cases hm1 : m = 1
  · subst hm1
    let α : ℝ := (p : ℝ) / ((p : ℝ) + 1)
    have hα_Ioo : α ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      ⟨by dsimp [α]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith,
       by dsimp [α]; rw [div_lt_one (by linarith)]; linarith⟩
    have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hα_Ioo.1], hα_Ioo.2⟩
    refine ⟨α, hα_Ioo, by rw [ZMod.card]; exact Nat.one_le_pow 1 p hp.pos, hα_Ico, ?_⟩
    rw [alphaEnergy_uacg_compl_primePow_of_high hp hp3 (le_refl 1) hα_Ico (by simp [α]),
      alphaEnergy_top_zmod (p ^ 1) hα_Ico.2.le]
    dsimp [α]; simp only [pow_one, pow_zero]; field_simp; ring
  · have hm2 : 2 ≤ m := by omega
    let N : ℝ := (p ^ m : ℝ); let K : ℝ := (p ^ (m - 1) : ℝ)
    have hK_ge : (p : ℝ) ≤ K := by
      dsimp [K]; exact_mod_cast Nat.le_self_pow (by omega : m - 1 ≠ 0) p
    have hN_eq : (p : ℝ) * K = N := pow_real_eq_mul_pow_pred hm
    let α : ℝ := N / (N + 2 * K - 3)
    have hden_pos : 0 < N + 2 * K - 3 := by nlinarith
    have hα_Ioo : α ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      ⟨by dsimp [α]; rw [div_lt_div_iff₀ (by norm_num) hden_pos]; nlinarith,
       by dsimp [α]; rw [div_lt_one hden_pos]; linarith⟩
    have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hα_Ioo.1], hα_Ioo.2⟩
    have hlow : α ≤ (N - (p : ℝ)) / (N - 1) := by
      dsimp [α]; rw [div_le_div_iff₀ hden_pos (by nlinarith)]
      have hfac : (N - (p : ℝ)) * (N + 2 * K - 3) - N * (N - 1) =
          (p : ℝ) * (K * (K - (p : ℝ)) + (K - 1) * (K - 3)) := by rw [← hN_eq]; ring
      have hnn : 0 ≤ (p : ℝ) * (K * (K - (p : ℝ)) + (K - 1) * (K - 3)) :=
        mul_nonneg hp_pos.le (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith)))
      linarith
    refine ⟨α, hα_Ioo, by rw [ZMod.card]; exact Nat.one_le_pow m p hp.pos, hα_Ico, ?_⟩
    rw [alphaEnergy_uacg_compl_primePow_of_le_low hp hp3 hm hα_Ico hlow,
      alphaEnergy_top_zmod (p ^ m) hα_Ico.2.le, Nat.cast_pow,
      show (p ^ (m + 1) : ℝ) = (p : ℝ) * N by dsimp [N]; rw [pow_succ']]
    dsimp [α, N, K] at hden_pos hN_eq ⊢; field_simp; rw [← hN_eq]; ring

/-! ### 3. Table 1–2 Spot Checks and Standing-Hypothesis Non-Vacuity -/

/-- Exact Table 1 spot checks: true entries for `G_9` at `3 / 5` (`36 / 5`) and `9 / 10` (`4`),
plus Table 1 erratum witnesses for $\overline{G_5}$ at `9 / 10` (`36 / 25 ≠ 4.72`) and
$\overline{G_9}$ at `1 / 2` (`6 ≠ 9`). -/
theorem table_spot_checks :
    alphaEnergy (unitaryAdditionCayleyGraph 9) (3 / 5) = 36 / 5 ∧
      alphaEnergy (unitaryAdditionCayleyGraph 9) (9 / 10) = 4 ∧
      alphaEnergy ((unitaryAdditionCayleyGraph 5)ᶜ) (9 / 10) = 36 / 25 ∧
      alphaEnergy ((unitaryAdditionCayleyGraph 5)ᶜ) (9 / 10) ≠ 118 / 25 ∧
      alphaEnergy ((unitaryAdditionCayleyGraph 9)ᶜ) (1 / 2) = 6 ∧
      alphaEnergy ((unitaryAdditionCayleyGraph 9)ᶜ) (1 / 2) ≠ 9 := by
  have hiso9 : unitaryAdditionCayleyGraph 9 ≃g unitaryAdditionCayleyGraph (3 ^ 2) :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  have hiso5c : (unitaryAdditionCayleyGraph 5)ᶜ ≃g (unitaryAdditionCayleyGraph (5 ^ 1))ᶜ :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  have hG9_35 : alphaEnergy (unitaryAdditionCayleyGraph 9) (3 / 5) = 36 / 5 := by
    rw [iso_alphaEnergy_eq hiso9 (3 / 5),
      alphaEnergy_uacg_three_pow (m := 2) (by decide) ⟨by norm_num, by norm_num⟩,
      uacgPrimePowY_def]; norm_num
    rw [show (289 : ℝ) = 17 ^ 2 by norm_num, show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  have hG9_910 : alphaEnergy (unitaryAdditionCayleyGraph 9) (9 / 10) = 4 := by
    rw [iso_alphaEnergy_eq hiso9 (9 / 10),
      alphaEnergy_uacg_three_pow (m := 2) (by decide) ⟨by norm_num, by norm_num⟩,
      uacgPrimePowY_def]; norm_num
    rw [show (121 : ℝ) = 11 ^ 2 by norm_num, show (100 : ℝ) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  have hG5c_910 : alphaEnergy ((unitaryAdditionCayleyGraph 5)ᶜ) (9 / 10) = 36 / 25 := by
    rw [iso_alphaEnergy_eq hiso5c (9 / 10), alphaEnergy_uacg_compl_primePow_of_high (p := 5)
      (m := 1) (by decide) (by decide) (by decide) ⟨by norm_num, by norm_num⟩ (by norm_num)]
    norm_num
  have hG9c_half := obs1_part3_example_nine_counterexample.2.1
  exact ⟨hG9_35, hG9_910, hG5c_910, by rw [hG5c_910]; norm_num, hG9c_half,
    by rw [hG9c_half]; norm_num⟩

/-- **Table 2 witness for `G_5`**: there exists `α ∈ (3 / 4, 4 / 5)` (matching the tabulated
root `α ≈ 0.755511381250`) such that `unitaryAdditionCayleyGraph 5` is
$A_\alpha$-borderenergetic at `α`. -/
theorem uacg_five_borderenergetic_Ioo :
    ∃ α ∈ Set.Ioo (3 / 4 : ℝ) (4 / 5),
      IsAlphaBorderenergeticAt (unitaryAdditionCayleyGraph 5) α := by
  have hiso : unitaryAdditionCayleyGraph 5 ≃g unitaryAdditionCayleyGraph (5 ^ 1) :=
    ⟨Equiv.refl _, fun {_ _} ↦ Iff.rfl⟩
  let g : ℝ → ℝ := fun α ↦
    2 - (7 / 5 : ℝ) * α +
      |(uacgPrimePowX 5 1 α - uacgPrimePowY 5 1 α) / 2 - 16 / 5 * α| +
      |(uacgPrimePowX 5 1 α + uacgPrimePowY 5 1 α) / 2 - 16 / 5 * α| - 8 * (1 - α)
  have hg_cont : Continuous g := by
    dsimp [g]; simp_rw [uacgPrimePowX_def, uacgPrimePowY_def]; fun_prop
  have hg_eq (α : ℝ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
      g α = alphaEnergy (unitaryAdditionCayleyGraph 5) α -
        alphaEnergy (⊤ : SimpleGraph (ZMod 5)) α := by
    rw [iso_alphaEnergy_eq hiso α, alphaEnergy_uacg_primePow (p := 5) (m := 1)
      (by decide) (by decide) (by decide) hα, alphaEnergy_top_zmod 5 hα.2.le]
    dsimp [g]
    rw [show |((5 ^ 1 : ℝ) - 5) * (1 - α) - α| = α by
        rw [show ((5 ^ 1 : ℝ) - 5) * (1 - α) - α = -α by ring, abs_neg, abs_of_nonneg hα.1],
      show α * ((5 ^ 1 : ℝ) - 1) * (5 - 1) / 5 = 16 / 5 * α by ring]
    norm_num; ring
  have hg34 : g (3 / 4) < 0 := by
    dsimp [g]
    have hx : uacgPrimePowX 5 1 (3 / 4) = 23 / 4 := by rw [uacgPrimePowX_def]; norm_num
    have hy : uacgPrimePowY 5 1 (3 / 4) = Real.sqrt 17 / 4 := by
      rw [uacgPrimePowY_def]; norm_num
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpos : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    rw [hx, hy,
      abs_of_neg (by nlinarith : (23 / 4 - Real.sqrt 17 / 4) / 2 - 16 / 5 * (3 / 4) < 0),
      abs_of_pos (by nlinarith : 0 < (23 / 4 + Real.sqrt 17 / 4) / 2 - 16 / 5 * (3 / 4))]
    nlinarith
  have hg45 : 0 < g (4 / 5) := by
    dsimp [g]
    have hx : uacgPrimePowX 5 1 (4 / 5) = 6 := by rw [uacgPrimePowX_def]; norm_num
    have hy : uacgPrimePowY 5 1 (4 / 5) = 2 * Real.sqrt 5 / 5 := by
      rw [uacgPrimePowY_def]; norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h5 : Real.sqrt 5 ≠ 0 := by positivity
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rw [hx, hy,
      abs_of_neg (by nlinarith : (6 - 2 * Real.sqrt 5 / 5) / 2 - 16 / 5 * (4 / 5) < 0),
      abs_of_pos (by nlinarith : 0 < (6 + 2 * Real.sqrt 5 / 5) / 2 - 16 / 5 * (4 / 5))]
    nlinarith
  obtain ⟨α, hα_mem, hα_zero⟩ := intermediate_value_Ioo (by norm_num : (3 / 4 : ℝ) ≤ 4 / 5)
    hg_cont.continuousOn ⟨hg34, hg45⟩
  have hα_Ico : α ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hα_mem.1], by linarith [hα_mem.2]⟩
  exact ⟨α, hα_mem, (isAlphaBorderenergeticAt_iff _ _).mpr
    ⟨by rw [ZMod.card]; decide, hα_Ico, sub_eq_zero.mp (by rw [← hg_eq α hα_Ico, hα_zero])⟩⟩

/-- Joint non-vacuity witness for the paper's standing prime-power, even, and odd composite
hypotheses on `ZMod n` carriers. -/
theorem uacg_standing_hypotheses_nonvacuous :
    (Nat.Prime 3 ∧ 3 ≤ 3 ∧ 2 ≤ 2 ∧ 1 ≤ Fintype.card (ZMod (3 ^ 2))) ∧
      (Nat.Prime 5 ∧ 5 ≤ 5 ∧ 2 ≤ 2 ∧ 1 ≤ Fintype.card (ZMod (5 ^ 2))) ∧
      (2 ≤ 6 ∧ Even 6 ∧ 1 ≤ Fintype.card (ZMod 6)) ∧
      (3 ≤ 15 ∧ Odd 15 ∧ ¬ Nat.Prime 15 ∧ 1 ≤ Fintype.card (ZMod 15)) :=
  ⟨⟨by decide, le_refl 3, le_refl 2, by rw [ZMod.card]; decide⟩,
    ⟨by decide, le_refl 5, le_refl 2, by rw [ZMod.card]; decide⟩,
    ⟨by decide, ⟨3, rfl⟩, by rw [ZMod.card]; decide⟩,
    ⟨by decide, ⟨7, rfl⟩, by decide, by rw [ZMod.card]; decide⟩⟩

end Observation2

end Papers.arxiv_2304_02905
