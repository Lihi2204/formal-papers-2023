module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Vignat, M. Milgram, "Curious
   multisection identities by index factorization", arXiv:2305.17585,
   https://arxiv.org/abs/2305.17585. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaFactorization.Basic
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import Papers.arxiv_2305_17585.IndexFactorization
import Papers.arxiv_2305_17585.MultisectionCore
import Papers.arxiv_2305_17585.MultisectionConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8.2 (Part 1): Dieckmann Products, Log Series, Hurwitz Zeta, and Master Polygamma Identity

Formalization of the first half of Section 8.2 (`main.tex:1281–1330`) of C. Vignat and M. Milgram,
*A curious multisection identity by index factorization* (`arXiv:2305.17585`), under standard Lean
axioms.

## Main declarations and source correspondence

- `\eqref{Dkm}` (`main.tex:1285–1289`): `dieckmann_product`,
  `hasProd_one_sub_div_pow_eq_gamma`, `hasProd_one_sub_div_pow_eq_gamma_one_sub`,
  `hasProd_one_add_div_pow_eq_gamma_zero`, `hasProd_one_add_div_pow_eq_gamma_one_sub`.
- Principal-branch logarithm bridges for `∏_{m ≥ 1} (1 - w / m^k)`:
  `tsum_log_one_sub_div_pow_eq_log`, `neg_tsum_log_one_sub_div_pow_eq_log_inv`.
- `\eqref{Lex2}` (`main.tex:1299–1302`): `hasSum_log_one_sub_baseThree_subTwo`,
  `hasSum_log_one_sub_baseThree_subOne`.
- `\eqref{Ls3C}` (`main.tex:1306–1309`): `tsum_log_baseThree_reordered` (repaired with the minus
  sign from `\eqref{Lex2}`), `tsum_log_baseThree_reordered_real`, and
  `eq_Ls3C_literal_counterexample` (refuting the literal unsigned RHS at `k = 2, x = 1`).
- `\eqref{Ls3e2}` (`main.tex:1314–1318`): `hasSum_hurwitzZeta_baseThree`.
- `\eqref{Ls3e2p}` (`main.tex:1323–1327`): `hasSum_polygamma_baseThree`.

## Formalization Notes

In `\eqref{Ls3C}` (`main.tex:1308`), the leading minus sign from `\eqref{Lex2}` is omitted on the
reordered right-hand side; `eq_Ls3C_literal_counterexample` refutes the literal unsigned equality
at `k = 2, x = 1`, while `tsum_log_baseThree_reordered` proves the repaired identity.
-/

public section

namespace Papers.arxiv_2305_17585

open Filter PaperLib Topology

/-! ### Private Helpers: Logarithm Series, Principal-Branch Bound, and Hurwitz Bridges -/

section Helpers

private lemma tsum_prod_eq {α β : Type*} {F : α × β → ℂ} (hF : Summable F) :
    ∑' p : α × β, F p = ∑' a : α, ∑' b : β, F (a, b) :=
  (((Equiv.sigmaEquivProd α β).hasSum_iff.mpr hF.hasSum).sigma
    fun a ↦ (hF.prod_factor a).hasSum).tsum_eq.symm

private lemma three_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) : (3 : ℂ) ^ m - 1 ≠ 0 := by
  intro h0
  have hn : ‖(3 : ℂ) ^ m‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
  rw [norm_pow, Complex.norm_ofNat] at hn
  linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 3) (by omega : m ≠ 0)]

private lemma hasSum_neg_log_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun p : ℕ ↦ z ^ (p + 1) / ((p : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h2 := (hasSum_nat_add_iff' 1).mpr
    (Complex.hasSum_taylorSeries_log (z := -z) (by simpa using hz))
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero, ← sub_eq_add_neg] at h2
  refine h2.neg.congr_fun fun p ↦ ?_
  have hsign : (-1 : ℂ) ^ (p + 1 + 1) * (-z) ^ (p + 1) = -z ^ (p + 1) := by
    rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, ← pow_add,
      show p + 1 + 1 + (p + 1) = 2 * (p + 1) + 1 by ring, pow_succ, pow_mul]; norm_num
  push_cast; rw [hsign, neg_div, neg_neg]

private lemma norm_log_one_sub_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z)‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have hsum := hasSum_neg_log_one_sub hz
  have hgeom : HasSum (fun p : ℕ ↦ ‖z‖ ^ (p + 1)) (‖z‖ / (1 - ‖z‖)) := by
    simpa [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
  have hle : ∀ p : ℕ, ‖z ^ (p + 1) / ((p : ℂ) + 1)‖ ≤ ‖z‖ ^ (p + 1) := fun p ↦ by
    rw [norm_div, norm_pow, show ((p : ℂ) + 1) = (((p + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos p)
  have hsn : Summable (fun p : ℕ ↦ ‖z ^ (p + 1) / ((p : ℂ) + 1)‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖Complex.log (1 - z)‖
      = ‖∑' p : ℕ, z ^ (p + 1) / ((p : ℂ) + 1)‖ := by rw [← norm_neg, hsum.tsum_eq]
    _ ≤ ∑' p : ℕ, ‖z ^ (p + 1) / ((p : ℂ) + 1)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' p : ℕ, ‖z‖ ^ (p + 1) := hsn.tsum_le_tsum hle hgeom.summable
    _ = ‖z‖ / (1 - ‖z‖) := hgeom.tsum_eq

private lemma hasSum_inv_mul_succ :
    HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have htel : ∀ N : ℕ,
        ∑ m ∈ Finset.range N, ((1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [htel]
    have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub hlim
  · intro m; exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

private lemma norm_log_one_sub_div_pow_tail_le {k : ℕ} (hk : 2 ≤ k) {w : ℂ} (hw : ‖w‖ < 1)
    (m : ℕ) :
    ‖Complex.log (1 - w / ((m : ℂ) + 2) ^ k)‖ ≤
      (4 / 3 : ℝ) * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hz_norm : ‖w / ((m : ℂ) + 2) ^ k‖ ≤ 1 / ((m : ℝ) + 2) ^ 2 := by
    rw [norm_div, norm_pow, show ((m : ℂ) + 2) = (((m : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (div_le_div_of_nonneg_right hw.le (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hk))
  have hz_q : ‖w / ((m : ℂ) + 2) ^ k‖ ≤ 1 / 4 :=
    hz_norm.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hdiv : ‖w / ((m : ℂ) + 2) ^ k‖ / (1 - ‖w / ((m : ℂ) + 2) ^ k‖) ≤
      (4 / 3 : ℝ) * (1 / ((m : ℝ) + 2) ^ 2) := by
    calc ‖w / ((m : ℂ) + 2) ^ k‖ / (1 - ‖w / ((m : ℂ) + 2) ^ k‖)
        ≤ (1 / ((m : ℝ) + 2) ^ 2) / (3 / 4) :=
          div_le_div₀ (by positivity) hz_norm (by norm_num) (by linarith)
      _ = (4 / 3 : ℝ) * (1 / ((m : ℝ) + 2) ^ 2) := by ring
  have htel : (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
    rw [show (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) =
        1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) by field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  exact (norm_log_one_sub_le (lt_of_le_of_lt hz_q (by norm_num))).trans
    (hdiv.trans (mul_le_mul_of_nonneg_left htel (by positivity)))

private lemma summable_norm_log_one_sub_div_pow {k : ℕ} (hk : 2 ≤ k) {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun m : ℕ ↦ ‖Complex.log (1 - w / ((m : ℂ) + 1) ^ k)‖) := by
  rw [← summable_nat_add_iff 1]
  refine (hasSum_inv_mul_succ.summable.mul_left (4 / 3 : ℝ)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hcast : (((m + 1 : ℕ) : ℂ) + 1) = (m : ℂ) + 2 := by push_cast; ring
  rw [hcast]
  exact norm_log_one_sub_div_pow_tail_le hk hw m

private lemma abs_im_tsum_log_one_sub_div_pow_lt_pi {k : ℕ} (hk : 2 ≤ k) {w : ℂ} (hw : ‖w‖ < 1) :
    |(∑' m : ℕ, Complex.log (1 - w / ((m : ℂ) + 1) ^ k)).im| < Real.pi := by
  have hsn := summable_norm_log_one_sub_div_pow hk hw
  have hs_im : Summable (fun m : ℕ ↦ |(Complex.log (1 - w / ((m : ℂ) + 1) ^ k)).im|) :=
    hsn.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦ Complex.abs_im_le_norm _)
  have him : (∑' m : ℕ, Complex.log (1 - w / ((m : ℂ) + 1) ^ k)).im =
      ∑' m : ℕ, (Complex.log (1 - w / ((m : ℂ) + 1) ^ k)).im :=
    Complex.imCLM.map_tsum hsn.of_norm
  have hsplit := hs_im.of_abs.tsum_eq_zero_add
  rw [him, hsplit]
  have hterm0 : |(Complex.log (1 - w / (((0 : ℕ) : ℂ) + 1) ^ k)).im| < Real.pi / 2 := by
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]))
  have hs_tail : Summable (fun m : ℕ ↦
      ‖(Complex.log (1 - w / (((m + 1 : ℕ) : ℂ) + 1) ^ k)).im‖) :=
    (hs_im.congr fun _ ↦ (Real.norm_eq_abs _).symm).comp_injective (add_left_injective 1)
  have htail_le : |∑' m : ℕ, (Complex.log (1 - w / (((m + 1 : ℕ) : ℂ) + 1) ^ k)).im| ≤ 4 / 3 := by
    calc |∑' m : ℕ, (Complex.log (1 - w / (((m + 1 : ℕ) : ℂ) + 1) ^ k)).im|
        ≤ ∑' m : ℕ, ‖(Complex.log (1 - w / (((m + 1 : ℕ) : ℂ) + 1) ^ k)).im‖ := by
            rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs_tail
      _ ≤ ∑' m : ℕ, ((4 / 3 : ℝ) * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2))) := by
            refine hs_tail.tsum_le_tsum (fun m ↦ ?_)
              (hasSum_inv_mul_succ.summable.mul_left (4 / 3 : ℝ))
            rw [Real.norm_eq_abs, show (((m + 1 : ℕ) : ℂ) + 1) = (m : ℂ) + 2 by push_cast; ring]
            exact (Complex.abs_im_le_norm _).trans (norm_log_one_sub_div_pow_tail_le hk hw m)
      _ = 4 / 3 := by rw [tsum_mul_left, hasSum_inv_mul_succ.tsum_eq, mul_one]
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add_of_lt_of_le hterm0 htail_le).trans (by linarith [Real.pi_gt_three]))

private lemma one_sub_div_pow_ne_zero {k : ℕ} {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    1 - w / ((m : ℂ) + 1) ^ k ≠ 0 := by
  intro h
  have hnorm : ‖w / ((m : ℂ) + 1) ^ k‖ = 1 := by
    rw [show w / ((m : ℂ) + 1) ^ k = 1 by linear_combination -h, norm_one]
  rw [norm_div, norm_pow, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
  have hlt : ‖w‖ / ((m : ℝ) + 1) ^ k < 1 :=
    (div_lt_one (by positivity)).mpr
      (lt_of_lt_of_le hw (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])))
  linarith

private lemma polygamma_eq_hurwitzZeta {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Complex.polygamma m (a : ℂ) =
      (-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ) *
        HurwitzZeta.hurwitzZeta (a : UnitAddCircle) ((m + 1 : ℕ) : ℂ) := by
  have ha_ne : ∀ n : ℕ, (a : ℂ) + (n : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_re : 1 < (((m + 1 : ℕ) : ℂ)).re := by
    simp only [Complex.natCast_re]; exact_mod_cast (by omega : 1 < m + 1)
  have hhz := (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨ha0.le, ha1⟩ hs_re).mul_left
    ((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ))
  exact (Complex.hasSum_polygamma hm ha_ne).unique
    (hhz.congr_fun fun n ↦ by rw [Complex.cpow_natCast, add_comm (n : ℂ) (a : ℂ), mul_one_div])

private lemma hasSum_baseThree_tail {u : ℕ → ℂ} {S : ℂ}
    (hS : HasSum (fun m : ℕ ↦ u (3 * (m + 1))) S) :
    HasSum (fun p : ℕ × ℕ ↦
      u ((3 * p.2 + 2) * 3 ^ (p.1 + 1)) + u ((3 * p.2 + 1) * 3 ^ (p.1 + 1))) S := by
  have h1 := (hasSum_multisection_ge (R := ℕ) (b := 3) (by decide) 1
    (fun _ ↦ 1) u).mpr (by simpa only [one_smul, pow_one, mul_comm _ 3] using hS)
  simp only [one_smul] at h1
  let e : (ℕ × ℕ) × Fin 2 ≃ {j : ℕ // 1 ≤ j} × {r : ℕ // 1 ≤ r ∧ r < 3} × ℕ :=
    { toFun := fun ⟨⟨j, n⟩, r⟩ ↦
        (⟨j + 1, Nat.succ_pos j⟩, ⟨r.1 + 1, ⟨Nat.succ_pos r.1, by omega⟩⟩, n)
      invFun := fun ⟨⟨j, _⟩, ⟨r, _, _⟩, n⟩ ↦ ((j - 1, n), ⟨r - 1, by omega⟩)
      left_inv := fun ⟨⟨j, n⟩, ⟨r, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨j, _⟩, ⟨r, _, _⟩, n⟩ ↦
        Prod.ext (Subtype.ext (by dsimp; omega)) (Prod.ext (Subtype.ext (by dsimp; omega)) rfl) }
  have hsig : HasSum (fun x : Σ _ : ℕ × ℕ, Fin 2 ↦
      u ((3 * (x.1.2 + 1) - (x.2.1 + 1)) * 3 ^ (x.1.1 + 1))) S :=
    (Equiv.sigmaEquivProd (ℕ × ℕ) (Fin 2)).hasSum_iff.mpr (e.hasSum_iff.mpr h1)
  refine (hsig.sigma (fun _ ↦ hasSum_fintype _)).congr_fun fun p ↦ ?_
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one]
  rw [show 3 * (p.2 + 1) - (0 + 1) = 3 * p.2 + 2 by omega,
    show 3 * (p.2 + 1) - (1 + 1) = 3 * p.2 + 1 by omega]

private lemma hasSum_baseThree_hurwitz {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    HasSum (fun n : ℕ ↦
      (1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ p + (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ p)
      ((1 / (3 : ℂ) ^ (k * p)) *
        (HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) ((k * p : ℕ) : ℂ) +
         HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((k * p : ℕ) : ℂ))) := by
  have hs_re : 1 < (((k * p : ℕ) : ℂ)).re := by
    simp only [Complex.natCast_re]; exact_mod_cast (by nlinarith : 1 < k * p)
  have h23 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (2 / 3 : ℝ))
    ⟨by norm_num, by norm_num⟩ hs_re
  have h13 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (a := (1 / 3 : ℝ))
    ⟨by norm_num, by norm_num⟩ hs_re
  refine ((h23.add h13).mul_left (1 / (3 : ℂ) ^ (k * p))).congr_fun fun n ↦ ?_
  rw [Complex.cpow_natCast, Complex.cpow_natCast, one_div_pow, one_div_pow, ← pow_mul, ← pow_mul,
    mul_add, ← show (3 : ℂ) * ((n : ℂ) + ((2 / 3 : ℝ) : ℂ)) = ((3 * n + 2 : ℕ) : ℂ) by
      push_cast; ring,
    ← show (3 : ℂ) * ((n : ℂ) + ((1 / 3 : ℝ) : ℂ)) = ((3 * n + 1 : ℕ) : ℂ) by push_cast; ring,
    mul_pow, mul_pow]
  field_simp [(by norm_num : (3 : ℂ) ≠ 0)]

private lemma hasSum_log_one_sub_div_pow_of_ge_three {k m : ℕ} (hk : 1 ≤ k) (hm : 3 ≤ m)
    {x : ℂ} (hx : ‖x‖ < 3) :
    HasSum (fun p : ℕ ↦ -(1 / ((p : ℂ) + 1)) * (x ^ k / (m : ℂ) ^ k) ^ (p + 1))
      (Complex.log (1 - x ^ k / (m : ℂ) ^ k)) := by
  have hz : ‖x ^ k / (m : ℂ) ^ k‖ < 1 := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ (lt_of_lt_of_le hx (by exact_mod_cast hm)) (norm_nonneg x) (by omega)
  have h := (hasSum_neg_log_one_sub hz).neg
  rw [neg_neg] at h
  exact h.congr_fun fun _ ↦ by ring

private lemma summable_triple_baseThree {k : ℕ} (hk : 2 ≤ k) {x : ℂ} (hx : ‖x‖ < 3) :
    Summable (fun t : (ℕ × ℕ) × ℕ ↦
      ((x / (3 : ℂ) ^ (t.1.2 + 1)) ^ (k * (t.1.1 + 1)) / ((t.1.1 : ℂ) + 1)) *
        ((1 / (((3 * t.2 + 2 : ℕ) : ℂ) ^ k)) ^ (t.1.1 + 1) +
         (1 / (((3 * t.2 + 1 : ℕ) : ℂ) ^ k)) ^ (t.1.1 + 1))) := by
  let r : ℝ := ‖x‖ / 3
  have hr1 : r < 1 := by dsimp only [r]; rw [div_lt_one (by norm_num)]; exact hx
  have hsp : Summable (fun p : ℕ ↦ r ^ (k * (p + 1))) :=
    ((summable_geometric_of_lt_one (by positivity)
      (pow_lt_one₀ (n := k) (by positivity) hr1 (by omega))).mul_left (r ^ k)).congr
      fun p ↦ by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hsj : Summable (fun j : ℕ ↦ ((1 / 9 : ℝ) ^ j)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsn : Summable (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))).mul_left 2).congr
      fun n ↦ by simp only [Nat.cast_add, Nat.cast_one, Real.rpow_two, div_eq_mul_inv]
  refine ((hsp.mul_of_nonneg hsj (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_of_nonneg hsn
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_norm_bounded fun ⟨⟨p, j⟩, n⟩ ↦ ?_
  dsimp only
  have hkp : 2 ≤ k * (p + 1) := by nlinarith
  have hfirst : ‖(x / (3 : ℂ) ^ (j + 1)) ^ (k * (p + 1)) / ((p : ℂ) + 1)‖ ≤
      r ^ (k * (p + 1)) * (1 / 9 : ℝ) ^ j := by
    rw [norm_div, norm_pow, norm_div, norm_pow, Complex.norm_ofNat]
    have hp1 : (1 : ℝ) ≤ ‖((p : ℂ) + 1)‖ := by
      rw [show ((p : ℂ) + 1) = (((p + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_pos p
    calc (‖x‖ / (3 : ℝ) ^ (j + 1)) ^ (k * (p + 1)) / ‖((p : ℂ) + 1)‖
        ≤ (‖x‖ / (3 : ℝ) ^ (j + 1)) ^ (k * (p + 1)) := div_le_self (by positivity) hp1
      _ = r ^ (k * (p + 1)) * ((1 / (3 : ℝ) ^ j) ^ (k * (p + 1))) := by
          dsimp only [r]; rw [pow_succ', ← div_div, div_eq_mul_one_div (‖x‖ / 3), mul_pow]
      _ ≤ r ^ (k * (p + 1)) * (1 / 9 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (by
            rw [one_div_pow, ← pow_mul, one_div_pow,
              show (9 : ℝ) ^ j = (3 : ℝ) ^ (2 * j) by rw [pow_mul]; norm_num]
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by nlinarith))) (by positivity)
  have hle : ∀ c : ℕ, 1 ≤ c →
      ‖(1 / (((3 * n + c : ℕ) : ℂ) ^ k)) ^ (p + 1)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := fun c hc ↦ by
    rw [norm_pow, norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkp).trans
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ 3 * n + c)) _))
  rw [norm_mul]
  exact mul_le_mul hfirst
    ((norm_add_le _ _).trans ((add_le_add (hle 2 (by omega)) (hle 1 (by omega))).trans
      (by rw [← add_div, one_add_one_eq_two])))
    (norm_nonneg _) (by positivity)

end Helpers

/-! ### Principal-Branch Logarithm Bridges for `∏_{m ≥ 1} (1 - w / m^k)` -/

section LogProdBridge

/-- For `k ≥ 2` and `w : ℂ` with `‖w‖ < 1`, if `∏_{m ≥ 1} (1 - w / m^k) = P`, then the sum of
principal-branch complex logarithms equals `Complex.log P`. -/
theorem tsum_log_one_sub_div_pow_eq_log {k : ℕ} (hk : 2 ≤ k) {w P : ℂ} (hw : ‖w‖ < 1)
    (hP : HasProd (fun m : ℕ ↦ 1 - w / ((m : ℂ) + 1) ^ k) P) :
    ∑' m : ℕ, Complex.log (1 - w / ((m : ℂ) + 1) ^ k) = Complex.log P := by
  have hs := (summable_norm_log_one_sub_div_pow hk hw).of_norm
  have hexp := (Complex.hasProd_of_hasSum_log (one_sub_div_pow_ne_zero hw) hs.hasSum).unique hP
  have him := abs_im_tsum_log_one_sub_div_pow_lt_pi hk hw
  rw [← hexp, Complex.log_exp (neg_lt_of_abs_lt him) (le_of_lt (lt_of_abs_lt him))]

/-- For `k ≥ 2` and `w : ℂ` with `‖w‖ < 1`, if `∏_{m ≥ 1} (1 - w / m^k) = P`, then the negated
sum of principal-branch complex logarithms equals `Complex.log P⁻¹`. -/
theorem neg_tsum_log_one_sub_div_pow_eq_log_inv {k : ℕ} (hk : 2 ≤ k) {w P : ℂ}
    (hw : ‖w‖ < 1) (hP : HasProd (fun m : ℕ ↦ 1 - w / ((m : ℂ) + 1) ^ k) P) :
    -(∑' m : ℕ, Complex.log (1 - w / ((m : ℂ) + 1) ^ k)) = Complex.log P⁻¹ := by
  have hs := (summable_norm_log_one_sub_div_pow hk hw).of_norm
  have hexp : Complex.exp (-(∑' m : ℕ, Complex.log (1 - w / ((m : ℂ) + 1) ^ k))) = P⁻¹ := by
    rw [Complex.exp_neg,
      (Complex.hasProd_of_hasSum_log (one_sub_div_pow_ne_zero hw) hs.hasSum).unique hP]
  have him : |(-(∑' m : ℕ, Complex.log (1 - w / ((m : ℂ) + 1) ^ k))).im| < Real.pi := by
    rw [Complex.neg_im, abs_neg]; exact abs_im_tsum_log_one_sub_div_pow_lt_pi hk hw
  rw [← hexp, Complex.log_exp (neg_lt_of_abs_lt him) (le_of_lt (lt_of_abs_lt him))]

end LogProdBridge

/-! ### Section 8.2 (Part 1): Dieckmann Products and Base-3 Polygamma Expansion -/

section Sec8_2Part1

/-- Dieckmann's `n`-th power Gamma product identity: for `n ≥ 2` and `b, x : ℂ` with
`m + 1 + b ≠ 0` for all `m : ℕ` and `b ^ n + x ^ n ≠ 0`. -/
theorem dieckmann_product {n : ℕ} (hn : 2 ≤ n) {b x : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) + 1 + b ≠ 0) (hbx : b ^ n + x ^ n ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + (x / ((m : ℂ) + 1 + b)) ^ n)
      ((Complex.Gamma (1 + b) ^ n / (b ^ n + x ^ n)) *
        ∏ j ∈ Finset.Icc 1 n,
          (Complex.Gamma (b - x * Complex.exp
            (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))))⁻¹) :=
  Complex.hasProd_one_add_div_pow_eq_gamma_Icc hn hb hbx

/-- Specialization of Dieckmann's identity at `b = 0` for `a(m) = 1 - x^k / m^k`, valid for all
`k ≥ 2` and `x ≠ 0`. -/
theorem hasProd_one_sub_div_pow_eq_gamma {k : ℕ} (hk : 2 ≤ k) {x : ℂ} (hx : x ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 - x ^ k / ((m : ℂ) + 1) ^ k)
      ((-x ^ k *
        ∏ j ∈ Finset.range k,
          Complex.Gamma (-x * Complex.exp
            (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))))⁻¹) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x' : ℂ := x * Complex.exp (-Complex.I * (Real.pi : ℂ) / (k : ℂ))
  have hx'pow : x' ^ k = -x ^ k := by
    rw [mul_pow, ← Complex.exp_nat_mul,
      show (k : ℂ) * (-Complex.I * (Real.pi : ℂ) / (k : ℂ)) = -((Real.pi : ℂ) * Complex.I) by
        field_simp [hk0], Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  have hD := Complex.hasProd_one_add_div_pow_eq_gamma (b := (0 : ℂ)) (x := x') hk
    (fun m ↦ by rw [add_zero]; exact Nat.cast_add_one_ne_zero m)
    (by rw [zero_pow (by omega), zero_add, hx'pow]; exact neg_ne_zero.mpr (pow_ne_zero k hx))
  have hlim : (Complex.Gamma (1 + 0) ^ k / ((0 : ℂ) ^ k + x' ^ k)) *
      ∏ j : Fin k,
        (Complex.Gamma (0 - x' * Complex.exp
          (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹ =
      (-x ^ k * ∏ j ∈ Finset.range k, Complex.Gamma (-x * Complex.exp
        (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))))⁻¹ := by
    rw [add_zero, Complex.Gamma_one, one_pow, zero_pow (by omega), zero_add, hx'pow,
      Fin.prod_univ_eq_prod_range (fun j : ℕ ↦
        (Complex.Gamma (0 - x' * Complex.exp
          (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹) k,
      one_div, Finset.prod_inv_distrib, ← mul_inv]
    congr 2; refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; dsimp only [x']; rw [zero_sub, ← neg_mul, ← neg_mul, mul_assoc, ← Complex.exp_add]
    congr 2; field_simp [hk0]; ring
  rw [hlim] at hD
  exact hD.congr_fun fun m ↦ by rw [add_zero, div_pow, hx'pow, neg_div, sub_eq_add_neg]

/-- Product-of-Gamma form of `∏_{m ≥ 1} (1 - x^k / m^k)` valid for all `x : ℂ` and `k ≥ 2`. -/
theorem hasProd_one_sub_div_pow_eq_gamma_one_sub {k : ℕ} (hk : 2 ≤ k) (x : ℂ) :
    HasProd (fun m : ℕ ↦ 1 - x ^ k / ((m : ℂ) + 1) ^ k)
      (∏ j ∈ Finset.range k,
        (Complex.Gamma (1 - x * Complex.exp
          (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))))⁻¹) := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_pow (by omega : k ≠ 0), zero_div, sub_zero, zero_mul, Complex.Gamma_one,
      inv_one, Finset.prod_const_one]
    exact hasProd_one
  · have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod_eq : ∏ j ∈ Finset.range k, Complex.Gamma (1 - x * Complex.exp
          (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))) =
        -x ^ k * ∏ j ∈ Finset.range k, Complex.Gamma (-x * Complex.exp
          (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))) := by
      have hfac : ∀ j ∈ Finset.range k,
          Complex.Gamma (1 - x * Complex.exp
            (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))) =
          (-x * Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))) *
            Complex.Gamma (-x * Complex.exp
              (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))) := fun j _ ↦ by
        rw [show (1 : ℂ) - x * Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ)) =
            (-x * Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))) + 1 by ring]
        exact Complex.Gamma_add_one _ (mul_ne_zero (neg_ne_zero.mpr hx) (Complex.exp_ne_zero _))
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_range, ← Complex.exp_sum]
      congr 1
      have hnat : (2 : ℂ) * ∑ j ∈ Finset.range k, (j : ℂ) = (k : ℂ) * ((k : ℂ) - 1) := by
        have h' : ((∑ j ∈ Finset.range k, j) * 2 : ℂ) = ((k * (k - 1) : ℕ) : ℂ) := by
          exact_mod_cast Finset.sum_range_id_mul_two k
        rw [Nat.cast_sum, mul_comm] at h'
        rw [h', Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hsum : ∑ j ∈ Finset.range k, 2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ) =
          ((k - 1 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        rw [show ∑ j ∈ Finset.range k, 2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ) =
            (Complex.I * (Real.pi : ℂ) / (k : ℂ)) * (2 * ∑ j ∈ Finset.range k, (j : ℂ)) by
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hnat, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        field_simp [hk0]
      rw [hsum, Complex.exp_nat_mul, Complex.exp_pi_mul_I, neg_eq_neg_one_mul x, mul_pow,
        mul_comm ((-1 : ℂ) ^ k) (x ^ k), mul_assoc, ← pow_add,
        show k + (k - 1) = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [Finset.prod_inv_distrib, hprod_eq]
    exact hasProd_one_sub_div_pow_eq_gamma hk hx

/-- Specialization of Dieckmann's identity at `b = 0` for `a(m) = 1 + x^k / m^k`, valid for all
`k ≥ 2` and `x ≠ 0`. -/
theorem hasProd_one_add_div_pow_eq_gamma_zero {k : ℕ} (hk : 2 ≤ k) {x : ℂ} (hx : x ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + x ^ k / ((m : ℂ) + 1) ^ k)
      ((x ^ k *
        ∏ j ∈ Finset.range k,
          Complex.Gamma (-x * Complex.exp
            (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹) := by
  have hD := Complex.hasProd_one_add_div_pow_eq_gamma (b := (0 : ℂ)) (x := x) hk
    (fun m ↦ by rw [add_zero]; exact Nat.cast_add_one_ne_zero m)
    (by rw [zero_pow (by omega), zero_add]; exact pow_ne_zero k hx)
  have hlim : (Complex.Gamma (1 + 0) ^ k / ((0 : ℂ) ^ k + x ^ k)) *
      ∏ j : Fin k,
        (Complex.Gamma (0 - x * Complex.exp
          (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹ =
      (x ^ k * ∏ j ∈ Finset.range k, Complex.Gamma (-x * Complex.exp
        (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹ := by
    rw [add_zero, Complex.Gamma_one, one_pow, zero_pow (by omega), zero_add,
      Fin.prod_univ_eq_prod_range (fun j : ℕ ↦
        (Complex.Gamma (0 - x * Complex.exp
          (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹) k,
      one_div, Finset.prod_inv_distrib, ← mul_inv]
    simp only [zero_sub, neg_mul]
  rw [hlim] at hD
  exact hD.congr_fun fun m ↦ by rw [add_zero, div_pow]

/-- Product-of-Gamma form of `∏_{m ≥ 1} (1 + x^k / m^k)` valid for all `x : ℂ` and `k ≥ 2`. -/
theorem hasProd_one_add_div_pow_eq_gamma_one_sub {k : ℕ} (hk : 2 ≤ k) (x : ℂ) :
    HasProd (fun m : ℕ ↦ 1 + x ^ k / ((m : ℂ) + 1) ^ k)
      (∏ j ∈ Finset.range k,
        (Complex.Gamma (1 - x * Complex.exp
          (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let y : ℂ := x * Complex.exp (Complex.I * (Real.pi : ℂ) / (k : ℂ))
  have hypow : y ^ k = -x ^ k := by
    rw [mul_pow, ← Complex.exp_nat_mul,
      show (k : ℂ) * (Complex.I * (Real.pi : ℂ) / (k : ℂ)) = (Real.pi : ℂ) * Complex.I by
        field_simp [hk0], Complex.exp_pi_mul_I]; ring
  have h := hasProd_one_sub_div_pow_eq_gamma_one_sub hk y
  have hlim : ∏ j ∈ Finset.range k, (Complex.Gamma (1 - y * Complex.exp
          (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))))⁻¹ =
      ∏ j ∈ Finset.range k, (Complex.Gamma (1 - x * Complex.exp
          (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ))))⁻¹ :=
    Finset.prod_congr rfl fun j _ ↦ by
      have hexp : y * Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ)) =
          x * Complex.exp (Complex.I * (Real.pi : ℂ) * (2 * (j : ℂ) + 1) / (k : ℂ)) := by
        dsimp only [y]; rw [mul_assoc, ← Complex.exp_add]
        congr 2; field_simp [hk0]; ring
      rw [hexp]
  rw [hlim] at h
  exact h.congr_fun fun m ↦ by rw [hypow, neg_div, sub_neg_eq_add]

/-- Logarithm power series for `(3n + 1) 3^(j + 1)` with `k ≥ 1` and `‖x‖ < 3`. -/
theorem hasSum_log_one_sub_baseThree_subTwo {k : ℕ} (hk : 1 ≤ k) (n j : ℕ) {x : ℂ}
    (hx : ‖x‖ < 3) :
    HasSum (fun p : ℕ ↦
      -(1 / ((p : ℂ) + 1)) *
        (x ^ k / (((3 * n + 1) * 3 ^ (j + 1) : ℕ) : ℂ) ^ k) ^ (p + 1))
      (Complex.log (1 - x ^ k / (((3 * n + 1) * 3 ^ (j + 1) : ℕ) : ℂ) ^ k)) :=
  hasSum_log_one_sub_div_pow_of_ge_three hk (m := (3 * n + 1) * 3 ^ (j + 1))
    (by have h3 : 3 ≤ 3 ^ (j + 1) := by
          simpa using (Nat.pow_le_pow_right (by omega : 0 < 3) (Nat.succ_pos j))
        nlinarith) hx

/-- Companion logarithm power series for `(3n + 2) 3^(j + 1)` with `k ≥ 1` and `‖x‖ < 3`. -/
theorem hasSum_log_one_sub_baseThree_subOne {k : ℕ} (hk : 1 ≤ k) (n j : ℕ) {x : ℂ}
    (hx : ‖x‖ < 3) :
    HasSum (fun p : ℕ ↦
      -(1 / ((p : ℂ) + 1)) *
        (x ^ k / (((3 * n + 2) * 3 ^ (j + 1) : ℕ) : ℂ) ^ k) ^ (p + 1))
      (Complex.log (1 - x ^ k / (((3 * n + 2) * 3 ^ (j + 1) : ℕ) : ℂ) ^ k)) :=
  hasSum_log_one_sub_div_pow_of_ge_three hk (m := (3 * n + 2) * 3 ^ (j + 1))
    (by have h3 : 3 ≤ 3 ^ (j + 1) := by
          simpa using (Nat.pow_le_pow_right (by omega : 0 < 3) (Nat.succ_pos j))
        nlinarith) hx

/-- Reordered base-3 logarithm series (restoring the leading minus sign on the RHS): for `k ≥ 2`
and `x : ℂ` with `‖x‖ < 3`. -/
theorem tsum_log_baseThree_reordered {k : ℕ} (hk : 2 ≤ k) {x : ℂ} (hx : ‖x‖ < 3) :
    ∑' q : ℕ × ℕ,
      (Complex.log (1 - x ^ k / (((3 * q.2 + 2) * 3 ^ (q.1 + 1) : ℕ) : ℂ) ^ k) +
       Complex.log (1 - x ^ k / (((3 * q.2 + 1) * 3 ^ (q.1 + 1) : ℕ) : ℂ) ^ k)) =
    -∑' r : ℕ × ℕ,
      ((x / (3 : ℂ) ^ (r.2 + 1)) ^ (k * (r.1 + 1)) / ((r.1 : ℂ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1)) := by
  let F : (ℕ × ℕ) × ℕ → ℂ := fun ⟨⟨p, j⟩, n⟩ ↦
    ((x / (3 : ℂ) ^ (j + 1)) ^ (k * (p + 1)) / ((p : ℂ) + 1)) *
      ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ (p + 1) +
       (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ (p + 1))
  have hF : Summable F := summable_triple_baseThree hk hx
  let e : (ℕ × ℕ) × ℕ ≃ (ℕ × ℕ) × ℕ :=
    { toFun := fun ⟨⟨j, n⟩, p⟩ ↦ ((p, j), n), invFun := fun ⟨⟨p, j⟩, n⟩ ↦ ((j, n), p),
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hGe : Summable (fun t : (ℕ × ℕ) × ℕ ↦ -F (e t)) := (e.summable_iff.mpr hF).neg
  have hF_eq : ∑' t : (ℕ × ℕ) × ℕ, F t =
      ∑' r : ℕ × ℕ, ((x / (3 : ℂ) ^ (r.2 + 1)) ^ (k * (r.1 + 1)) / ((r.1 : ℂ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1)) := by
    rw [tsum_prod_eq hF]; exact tsum_congr fun _ ↦ tsum_mul_left
  rw [← hF_eq, ← e.tsum_eq F, ← tsum_neg, tsum_prod_eq hGe]
  refine (tsum_congr fun ⟨j, n⟩ ↦ ?_).symm
  rw [← ((hasSum_log_one_sub_baseThree_subOne (by omega) n j hx).add
    (hasSum_log_one_sub_baseThree_subTwo (by omega) n j hx)).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  change -F ((p, j), n) = _
  dsimp only [F]; push_cast
  simp only [div_pow, mul_pow, one_pow, ← pow_mul]
  ring

/-- Real form of the reordered base-3 logarithm series for `k ≥ 2` and `x : ℝ` with `|x| < 3`. -/
theorem tsum_log_baseThree_reordered_real {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : |x| < 3) :
    ∑' q : ℕ × ℕ,
      (Real.log (1 - x ^ k / (((3 * q.2 + 2) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ k) +
       Real.log (1 - x ^ k / (((3 * q.2 + 1) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ k)) =
    -∑' r : ℕ × ℕ,
      ((x / (3 : ℝ) ^ (r.2 + 1)) ^ (k * (r.1 + 1)) / ((r.1 : ℝ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℝ) ^ k)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℝ) ^ k)) ^ (r.1 + 1)) := by
  have hpos : ∀ m : ℕ, 3 ≤ m → 0 < (1 : ℝ) - x ^ k / (m : ℝ) ^ k := fun m hm ↦ by
    have hpow : |x ^ k| < (m : ℝ) ^ k := by
      rw [abs_pow]
      exact pow_lt_pow_left₀ (lt_of_lt_of_le hx (by exact_mod_cast hm)) (abs_nonneg x) (by omega)
    linarith [(div_lt_one (by positivity)).mpr (lt_of_le_of_lt (le_abs_self _) hpow)]
  have h3p : ∀ j : ℕ, 3 ≤ 3 ^ (j + 1) := fun j ↦ by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < 3) (Nat.succ_pos j))
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_tsum, Complex.ofReal_neg, Complex.ofReal_tsum]
  have hlhs : ∑' q : ℕ × ℕ,
      ((Real.log (1 - x ^ k / (((3 * q.2 + 2) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ k) +
        Real.log (1 - x ^ k / (((3 * q.2 + 1) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ k) : ℝ) : ℂ) =
      ∑' q : ℕ × ℕ,
        (Complex.log (1 - (x : ℂ) ^ k / (((3 * q.2 + 2) * 3 ^ (q.1 + 1) : ℕ) : ℂ) ^ k) +
         Complex.log (1 - (x : ℂ) ^ k / (((3 * q.2 + 1) * 3 ^ (q.1 + 1) : ℕ) : ℂ) ^ k)) :=
    tsum_congr fun ⟨j, n⟩ ↦ by
      dsimp only
      rw [Complex.ofReal_add, Complex.ofReal_log (hpos _ (by nlinarith [h3p j])).le,
        Complex.ofReal_log (hpos _ (by nlinarith [h3p j])).le]; push_cast; rfl
  have hrhs : -∑' r : ℕ × ℕ,
      ((((x / (3 : ℝ) ^ (r.2 + 1)) ^ (k * (r.1 + 1)) / ((r.1 : ℝ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℝ) ^ k)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℝ) ^ k)) ^ (r.1 + 1)) : ℝ) : ℂ) =
      -∑' r : ℕ × ℕ,
        (((x : ℂ) / (3 : ℂ) ^ (r.2 + 1)) ^ (k * (r.1 + 1)) / ((r.1 : ℂ) + 1)) *
          ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1) +
            (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1)) := by
    congr 1; exact tsum_congr fun ⟨p, j⟩ ↦ by
      dsimp only; rw [Complex.ofReal_mul, Complex.ofReal_tsum]; push_cast; rfl
  rw [hlhs, hrhs]
  exact tsum_log_baseThree_reordered hk (x := (x : ℂ)) (by rwa [Complex.norm_real])

/-- Counterexample refuting the literal unsigned RHS of the reordered base-3 logarithm series at
`k = 2, x = 1`: the LHS sum of logarithms is strictly negative while the literal RHS sum of
positive terms is strictly positive. -/
theorem eq_Ls3C_literal_counterexample :
    (∑' q : ℕ × ℕ,
      (Real.log (1 - (1 : ℝ) ^ 2 / (((3 * q.2 + 2) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ 2) +
       Real.log (1 - (1 : ℝ) ^ 2 / (((3 * q.2 + 1) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ 2))) < 0 ∧
    0 < (∑' r : ℕ × ℕ,
      (((1 : ℝ) / (3 : ℝ) ^ (r.2 + 1)) ^ (2 * (r.1 + 1)) / ((r.1 : ℝ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1))) ∧
    (∑' q : ℕ × ℕ,
      (Real.log (1 - (1 : ℝ) ^ 2 / (((3 * q.2 + 2) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ 2) +
       Real.log (1 - (1 : ℝ) ^ 2 / (((3 * q.2 + 1) * 3 ^ (q.1 + 1) : ℕ) : ℝ) ^ 2))) ≠
    (∑' r : ℕ × ℕ,
      (((1 : ℝ) / (3 : ℝ) ^ (r.2 + 1)) ^ (2 * (r.1 + 1)) / ((r.1 : ℝ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1))) := by
  have heq := tsum_log_baseThree_reordered_real (k := 2) (by decide) (x := 1) (by norm_num)
  have hF := summable_triple_baseThree (k := 2) (by decide) (x := (1 : ℂ)) (by norm_num)
  have hR_sum : Summable (fun r : ℕ × ℕ ↦
      (((1 : ℝ) / (3 : ℝ) ^ (r.2 + 1)) ^ (2 * (r.1 + 1)) / ((r.1 : ℝ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1))) := by
    refine (Complex.reCLM.summable hF.prod).congr fun ⟨p, j⟩ ↦ ?_
    change (∑' n : ℕ, (((1 : ℂ) / (3 : ℂ) ^ (j + 1)) ^ (2 * (p + 1)) / ((p : ℂ) + 1)) *
        ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ 2)) ^ (p + 1) +
         (1 / (((3 * n + 1 : ℕ) : ℂ) ^ 2)) ^ (p + 1))).re = _
    have hofR : (((((1 : ℝ) / (3 : ℝ) ^ (j + 1)) ^ (2 * (p + 1)) / ((p : ℝ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℝ) ^ 2)) ^ (p + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℝ) ^ 2)) ^ (p + 1)) : ℝ) : ℂ) =
        (((1 : ℂ) / (3 : ℂ) ^ (j + 1)) ^ (2 * (p + 1)) / ((p : ℂ) + 1)) *
          ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ 2)) ^ (p + 1) +
            (1 / (((3 * n + 1 : ℕ) : ℂ) ^ 2)) ^ (p + 1)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_tsum]; push_cast; rfl
    rw [tsum_mul_left, ← hofR, Complex.ofReal_re]
  have hinner_sum : Summable (fun n : ℕ ↦
      (1 / (((3 * n + 2 : ℕ) : ℝ) ^ 2)) ^ (0 + 1) +
      (1 / (((3 * n + 1 : ℕ) : ℝ) ^ 2)) ^ (0 + 1)) := by
    refine (Complex.reCLM.summable ((hF.prod_factor (0, 0)).mul_left 9)).congr fun n ↦ ?_
    dsimp only [Complex.reCLM_apply]
    rw [← show ((((1 / (((3 * n + 2 : ℕ) : ℝ) ^ 2)) ^ (0 + 1) +
        (1 / (((3 * n + 1 : ℕ) : ℝ) ^ 2)) ^ (0 + 1)) : ℝ) : ℂ) =
        (9 : ℂ) * ((((1 : ℂ) / (3 : ℂ) ^ (0 + 1)) ^ (2 * (0 + 1)) / (((0 : ℕ) : ℂ) + 1)) *
          ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ 2)) ^ (0 + 1) +
           (1 / (((3 * n + 1 : ℕ) : ℂ) ^ 2)) ^ (0 + 1))) by push_cast; ring, Complex.ofReal_re]
  have hR_pos : 0 < ∑' r : ℕ × ℕ,
      (((1 : ℝ) / (3 : ℝ) ^ (r.2 + 1)) ^ (2 * (r.1 + 1)) / ((r.1 : ℝ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℝ) ^ 2)) ^ (r.1 + 1)) :=
    hR_sum.tsum_pos (fun _ ↦ mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity))
      (0, 0)
      (mul_pos (by positivity) (hinner_sum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity)))
  exact ⟨by linarith, hR_pos, by linarith⟩

/-- Hurwitz-zeta power series identity for base-3 multisection: for `k ≥ 2` and `x : ℂ` with
`x ≠ 0` and `‖x‖ < 1`. -/
theorem hasSum_hurwitzZeta_baseThree {k : ℕ} (hk : 2 ≤ k) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦
      x ^ (k * (p + 1)) / (((3 : ℂ) ^ (k * (p + 1)) - 1) * ((p : ℂ) + 1)) *
        (HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ) +
         HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ)))
      (Complex.log (-x ^ k *
        ∏ j ∈ Finset.range k,
          Complex.Gamma (-x * Complex.exp
            (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))))) := by
  have hx3 : ‖(3 : ℂ) * x‖ < 3 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  have hxk : ‖x ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
  let u : ℕ → ℂ := fun m ↦ Complex.log (1 - ((3 : ℂ) * x) ^ k / (m : ℂ) ^ k)
  have hu_congr : ∀ m : ℕ, u (3 * (m + 1)) = Complex.log (1 - x ^ k / ((m : ℂ) + 1) ^ k) :=
    fun m ↦ by
      dsimp only [u]; push_cast
      rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero k (by norm_num : (3 : ℂ) ≠ 0))]
  have hu_sum : Summable (fun m : ℕ ↦ u (3 * (m + 1))) :=
    (summable_norm_log_one_sub_div_pow hk hxk).of_norm.congr fun m ↦ (hu_congr m).symm
  have hreord := tsum_log_baseThree_reordered hk hx3
  rw [(hasSum_baseThree_tail hu_sum.hasSum).tsum_eq, tsum_congr hu_congr] at hreord
  have houter : Summable (fun r : ℕ × ℕ ↦
      (((3 : ℂ) * x / (3 : ℂ) ^ (r.2 + 1)) ^ (k * (r.1 + 1)) / ((r.1 : ℂ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1))) :=
    (summable_triple_baseThree hk hx3).prod.congr fun ⟨_, _⟩ ↦ by dsimp only; exact tsum_mul_left
  have hterm_eq : ∀ p : ℕ,
      HasSum (fun j : ℕ ↦
        (((3 : ℂ) * x / (3 : ℂ) ^ (j + 1)) ^ (k * (p + 1)) / ((p : ℂ) + 1)) *
          ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ (p + 1) +
            (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ (p + 1)))
        (x ^ (k * (p + 1)) / (((3 : ℂ) ^ (k * (p + 1)) - 1) * ((p : ℂ) + 1)) *
          (HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ) +
           HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ))) := by
    intro p
    have hhz := (hasSum_baseThree_hurwitz hk (by omega : 1 ≤ p + 1)).tsum_eq
    have h3ne : (3 : ℂ) ^ (k * (p + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3sub := three_pow_sub_one_ne_zero (m := k * (p + 1)) (by nlinarith)
    have hgeom : HasSum (fun j : ℕ ↦ ((1 : ℂ) / (3 : ℂ) ^ (k * (p + 1))) ^ j)
        ((3 : ℂ) ^ (k * (p + 1)) / ((3 : ℂ) ^ (k * (p + 1)) - 1)) := by
      have hg := hasSum_geometric_of_norm_lt_one (ξ := (1 : ℂ) / (3 : ℂ) ^ (k * (p + 1))) (by
        rw [norm_div, norm_one, norm_pow, Complex.norm_ofNat, div_lt_one (by positivity)]
        exact one_lt_pow₀ (by norm_num) (by nlinarith))
      rwa [show (1 - (1 : ℂ) / (3 : ℂ) ^ (k * (p + 1)))⁻¹ =
          (3 : ℂ) ^ (k * (p + 1)) / ((3 : ℂ) ^ (k * (p + 1)) - 1) by field_simp [h3ne, h3sub]] at hg
    let C : ℂ := (x ^ (k * (p + 1)) / ((p : ℂ) + 1)) *
      ((1 / (3 : ℂ) ^ (k * (p + 1))) *
        (HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ) +
         HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ)))
    have hscaled := hgeom.mul_left C
    rw [show C * ((3 : ℂ) ^ (k * (p + 1)) / ((3 : ℂ) ^ (k * (p + 1)) - 1)) =
        x ^ (k * (p + 1)) / (((3 : ℂ) ^ (k * (p + 1)) - 1) * ((p : ℂ) + 1)) *
          (HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ) +
           HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ)) by
      dsimp only [C]; field_simp [h3ne, h3sub, Nat.cast_add_one_ne_zero p]] at hscaled
    refine hscaled.congr_fun fun j ↦ ?_
    rw [hhz]; dsimp only [C]
    rw [show (3 : ℂ) * x / (3 : ℂ) ^ (j + 1) = x / (3 : ℂ) ^ j by
        rw [pow_succ', mul_div_mul_left _ _ (by norm_num : (3 : ℂ) ≠ 0)],
      div_pow, one_div_pow, ← pow_mul, mul_comm j (k * (p + 1)), pow_mul]; ring
  have hsig : HasSum (fun r : ℕ × ℕ ↦
      (((3 : ℂ) * x / (3 : ℂ) ^ (r.2 + 1)) ^ (k * (r.1 + 1)) / ((r.1 : ℂ) + 1)) *
        ∑' n : ℕ, ((1 / (((3 * n + 2 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1) +
          (1 / (((3 * n + 1 : ℕ) : ℂ) ^ k)) ^ (r.1 + 1)))
      (-(∑' m : ℕ, Complex.log (1 - x ^ k / ((m : ℂ) + 1) ^ k))) := by
    rw [hreord, neg_neg]; exact houter.hasSum
  have hsum_p := ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hsig).sigma hterm_eq
  have hlog_eq := neg_tsum_log_one_sub_div_pow_eq_log_inv hk hxk
    (hasProd_one_sub_div_pow_eq_gamma hk hx0)
  rw [inv_inv] at hlog_eq
  rwa [hlog_eq] at hsum_p

/-- Master base-3 polygamma power series identity: for `k ≥ 2` and `x : ℂ` with `x ≠ 0` and
`‖x‖ < 1`. -/
theorem hasSum_polygamma_baseThree {k : ℕ} (hk : 2 ≤ k) {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    HasSum (fun p : ℕ ↦
      (Complex.polygamma (k * (p + 1) - 1) (2 / 3 : ℂ) +
        Complex.polygamma (k * (p + 1) - 1) (1 / 3 : ℂ)) * (-x) ^ (k * (p + 1)) /
        (((3 : ℂ) ^ (k * (p + 1)) - 1) * Complex.Gamma (((k * (p + 1) : ℕ) : ℂ) + 1)))
      ((1 / (k : ℂ)) * Complex.log (-x ^ k *
        ∏ j ∈ Finset.range k,
          Complex.Gamma (-x * Complex.exp
            (2 * Complex.I * (Real.pi : ℂ) * (j : ℂ) / (k : ℂ))))) := by
  refine ((hasSum_hurwitzZeta_baseThree hk hx0 hx).mul_left (1 / (k : ℂ))).congr_fun fun p ↦ ?_
  have hkp : 2 ≤ k * (p + 1) := by nlinarith
  have hm1 : k * (p + 1) - 1 + 1 = k * (p + 1) := by omega
  have hpg2 := polygamma_eq_hurwitzZeta (m := k * (p + 1) - 1) (by omega)
    (a := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hpg1 := polygamma_eq_hurwitzZeta (m := k * (p + 1) - 1) (by omega)
    (a := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  rw [hm1] at hpg2 hpg1
  rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, hpg2, hpg1,
    Complex.Gamma_nat_eq_factorial,
    show ((k * (p + 1)).factorial : ℂ) =
      ((k * (p + 1) : ℕ) : ℂ) * ((k * (p + 1) - 1).factorial : ℂ) by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k * (p + 1) ≠ 0)).symm]
  have hsign : (-1 : ℂ) ^ (k * (p + 1)) * (-x) ^ (k * (p + 1)) = x ^ (k * (p + 1)) := by
    rw [neg_eq_neg_one_mul x, mul_pow, ← mul_assoc, ← pow_add,
      show k * (p + 1) + k * (p + 1) = 2 * (k * (p + 1)) by ring, pow_mul]; norm_num
  have hcomb :
      ((-1 : ℂ) ^ (k * (p + 1)) * ((k * (p + 1) - 1).factorial : ℂ) *
          HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ) +
       (-1 : ℂ) ^ (k * (p + 1)) * ((k * (p + 1) - 1).factorial : ℂ) *
          HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ)) *
        (-x) ^ (k * (p + 1)) =
      ((k * (p + 1) - 1).factorial : ℂ) * x ^ (k * (p + 1)) *
        (HurwitzZeta.hurwitzZeta ((2 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ) +
         HurwitzZeta.hurwitzZeta ((1 / 3 : ℝ) : UnitAddCircle) ((k * (p + 1) : ℕ) : ℂ)) := by
    rw [← hsign]; ring
  rw [hcomb]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
    Nat.cast_ne_zero.mpr (by omega : k ≠ 0), Nat.cast_add_one_ne_zero p,
    three_pow_sub_one_ne_zero (m := k * (p + 1)) (by omega)]

end Sec8_2Part1

end Papers.arxiv_2305_17585
