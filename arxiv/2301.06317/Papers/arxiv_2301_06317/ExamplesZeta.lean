module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, Junesang Choi, "Four types of
   variant Euler harmonic sums", arXiv:2301.06317, https://arxiv.org/abs/2301.06317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06317.TypeThree
import PaperLib.NumberTheory.Harmonic.OddHarmonic

/-!
# Section 4 Zeta Series Examples (`Example 3` and Repaired `Example 4`)

Formalizes `Example 3` (`\eqref{ER-ex3-eq1}`–`\eqref{ER-ex3-eq5}`) and repaired `Example 4`
(`\eqref{Cr2-10-eq-a}`) of Batir and Choi, *Four types of variant Euler harmonic sums*
(`arXiv:2301.06317v1`) inside `namespace Papers.arxiv_2301_06317`. The Goldbach–Euler equivalence
(`\eqref{GB-Th}`) is formalized in `Papers/arxiv_2301_06317/GoldbachEuler.lean`.

## Main declarations

* `Papers.arxiv_2301_06317.hasSum_example3_digamma`,
  `Papers.arxiv_2301_06317.tsum_example3_digamma`,
  `Papers.arxiv_2301_06317.hasSum_example3_hurwitz`,
  `Papers.arxiv_2301_06317.tsum_example3_hurwitz`,
  `Papers.arxiv_2301_06317.hasSum_example3_hurwitz_eval`,
  `Papers.arxiv_2301_06317.tsum_example3_hurwitz_eval`,
  `Papers.arxiv_2301_06317.hasSum_example3_zeta_sub_one`,
  `Papers.arxiv_2301_06317.tsum_example3_zeta_sub_one`,
  `Papers.arxiv_2301_06317.hasSum_zeta_sub_one_eq_one`,
  `Papers.arxiv_2301_06317.tsum_zeta_sub_one_eq_one`: `Example 3`
  (`\eqref{ER-ex3-eq1}`–`\eqref{ER-ex3-eq5}`).
* `Papers.arxiv_2301_06317.polygamma_one_half_of_pos`,
  `Papers.arxiv_2301_06317.hasSum_example4_repaired`,
  `Papers.arxiv_2301_06317.tsum_example4_repaired`: repaired `Example 4` (`\eqref{Cr2-10-eq-a}`).

## Source correspondence

* `main.tex` (`arXiv:2301.06317v1`):
  - Section 4 (`\label{PR}`, L1217–1272): `Example 3` (`\eqref{ER-ex3-eq1}`–`\eqref{ER-ex3-eq5}`)
    and repaired `Example 4` (`\eqref{Cr2-10-eq-a}`).

## Formalization notes

* `Example 4` (`\eqref{Cr2-10-eq-a}`, L1262–1272): `arXiv:2301.06317v1` prints `p = 1/2` instead
  of `p = -1/2` and omits the factor `(-1)^{m + 1} 2^{m + 1}` on `2 log^2 2 - zeta(2)`
  inherited from un-repaired `\ref{Cor2.10}` (see `ErrataCounterexamples.lean` and
  `Papers/arxiv_2301_06317/README.md` (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2301_06317

noncomputable section

open Complex Filter Set Topology
open scoped Nat BigOperators

/-! ### Example 3 (`\eqref{ER-ex3-eq1}`–`\eqref{ER-ex3-eq5}`) -/

/-- **`Example 3`, equation `\eqref{ER-ex3-eq1}` (`HasSum` form)**:
for all `p ∈ ℂ \ ℤ_{≤ -1}`, `∑_{k=1}^∞ p / (k (p + k)) = γ + ψ(p + 1)`. -/
theorem hasSum_example3_digamma {p : ℂ} (hp : ∀ k : ℕ, p + ((k + 1 : ℕ) : ℂ) ≠ 0) :
    HasSum (fun k : ℕ ↦ p / (((k + 1 : ℕ) : ℂ) * (p + ((k + 1 : ℕ) : ℂ))))
      ((Real.eulerMascheroniConstant : ℂ) + Complex.digamma (p + 1)) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_div, zero_add, Complex.digamma_one, add_neg_cancel, hasSum_zero]
  · have hp' : ∀ k : ℕ, p + (k : ℂ) ≠ 0 := fun k ↦ by
      cases k with
      | zero => simpa using hp0
      | succ k => exact hp k
    have h := (hasSum_inv_mul_add_pow hp' 0).mul_left p
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, one_mul, div_one, zero_add, pow_one, Complex.polygamma_zero] at h
    have hrhs : p * ((Real.eulerMascheroniConstant : ℂ) / p + 1 / p * Complex.digamma (p + 1)) =
        (Real.eulerMascheroniConstant : ℂ) + Complex.digamma (p + 1) := by
      field_simp [hp0]
    rw [hrhs] at h
    refine h.congr_fun fun k ↦ ?_
    ring

/-- **`Example 3`, equation `\eqref{ER-ex3-eq1}` (`tsum` form)**. -/
theorem tsum_example3_digamma {p : ℂ} (hp : ∀ k : ℕ, p + ((k + 1 : ℕ) : ℂ) ≠ 0) :
    (∑' k : ℕ, p / (((k + 1 : ℕ) : ℂ) * (p + ((k + 1 : ℕ) : ℂ)))) =
      (Real.eulerMascheroniConstant : ℂ) + Complex.digamma (p + 1) :=
  (hasSum_example3_digamma hp).tsum_eq

private theorem norm_one_add_le_norm_add_nat_succ {p : ℂ} (hp : ‖p‖ < ‖1 + p‖) (k : ℕ) :
    ‖1 + p‖ ≤ ‖p + ((k + 1 : ℕ) : ℂ)‖ ∧ (k : ℝ) + 1 / 2 < (p + ((k + 1 : ℕ) : ℂ)).re := by
  have hsq : ‖p‖ ^ 2 < ‖1 + p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hns : Complex.normSq p < Complex.normSq (1 + p) := by
    simpa [Complex.normSq_eq_norm_sq] using hsq
  have hre : 0 < 2 * p.re + 1 := by
    have h1 := Complex.normSq_apply (1 + p)
    have h0 := Complex.normSq_apply p
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add] at h1
    nlinarith
  have hle_ns : Complex.normSq (1 + p) ≤ Complex.normSq (p + ((k + 1 : ℕ) : ℂ)) := by
    have h1 : Complex.normSq (1 + p) = (1 + p.re) ^ 2 + p.im ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add]
      ring
    have hk : Complex.normSq (p + ((k + 1 : ℕ) : ℂ)) = (p.re + ((k : ℝ) + 1)) ^ 2 + p.im ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.natCast_re, Complex.add_im,
        Complex.natCast_im, Nat.cast_add, Nat.cast_one, Complex.one_re, Complex.one_im, add_zero]
      ring
    have hdiff : ((p.re + ((k : ℝ) + 1)) ^ 2 + p.im ^ 2) - ((1 + p.re) ^ 2 + p.im ^ 2) =
        (k : ℝ) * (2 * p.re + (k : ℝ) + 2) := by ring
    have hnonneg : 0 ≤ (k : ℝ) * (2 * p.re + (k : ℝ) + 2) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  have hle_norm : ‖1 + p‖ ≤ ‖p + ((k + 1 : ℕ) : ℂ)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (1 + p)), ← Real.sqrt_sq (norm_nonneg (p + ((k + 1 : ℕ) : ℂ)))]
    exact Real.sqrt_le_sqrt (by simpa [Complex.normSq_eq_norm_sq] using hle_ns)
  have hre_k : (k : ℝ) + 1 / 2 < (p + ((k + 1 : ℕ) : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    push_cast
    linarith
  exact ⟨hle_norm, hre_k⟩

private theorem summable_example3_double {p : ℂ} (hp : ‖p‖ < ‖1 + p‖) (m : ℕ) :
    Summable (fun x : ℕ × ℕ ↦ p ^ x.2 / (p + ((x.1 + 1 : ℕ) : ℂ)) ^ (m + x.2 + 2)) := by
  let r : ℝ := ‖p‖ / ‖1 + p‖
  have h1p_pos : 0 < ‖1 + p‖ := lt_of_le_of_lt (norm_nonneg p) hp
  have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg p) h1p_pos.le
  have hr_lt : r < 1 := (div_lt_one h1p_pos).mpr hp
  let c : ℕ → ℝ := fun k ↦ 1 / ‖p + ((k + 1 : ℕ) : ℂ)‖ ^ (m + 2)
  have hc_sum : Summable c := by
    rw [← summable_nat_add_iff 1]
    have hs2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
      Harmonic.summable_one_div_nat_add_one_pow (by omega)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs2
    have hk_re := (norm_one_add_le_norm_add_nat_succ hp (k + 1)).2
    have hnorm_ge : ((k : ℝ) + 1) ≤ ‖p + ((k + 1 + 1 : ℕ) : ℂ)‖ := by
      have h1 : (k : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith
      exact h1.trans (hk_re.le.trans (Complex.re_le_norm _))
    have h1_le : (1 : ℝ) ≤ ‖p + ((k + 1 + 1 : ℕ) : ℂ)‖ :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) hnorm_ge
    have hpow_ge : ((k : ℝ) + 1) ^ 2 ≤ ‖p + ((k + 1 + 1 : ℕ) : ℂ)‖ ^ (m + 2) := by
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ ‖p + ((k + 1 + 1 : ℕ) : ℂ)‖ ^ 2 := by gcongr
      exact hsq.trans (pow_le_pow_right₀ h1_le (by omega))
    exact one_div_le_one_div_of_le (by positivity) hpow_ge
  have hmaj : Summable (fun x : ℕ × ℕ ↦ c x.1 * r ^ x.2) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun k ↦ (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (c k), ?_⟩
    simpa only [tsum_mul_left] using hc_sum.mul_right (∑' j : ℕ, r ^ j)
  refine Summable.of_norm_bounded hmaj fun ⟨k, j⟩ ↦ ?_
  have hle := (norm_one_add_le_norm_add_nat_succ hp k).1
  have hpk_pos : 0 < ‖p + ((k + 1 : ℕ) : ℂ)‖ := h1p_pos.trans_le hle
  have hr_ge : ‖p‖ / ‖p + ((k + 1 : ℕ) : ℂ)‖ ≤ r :=
    div_le_div_of_nonneg_left (norm_nonneg p) h1p_pos hle
  rw [norm_div, norm_pow, norm_pow, show m + j + 2 = (m + 2) + j by omega, pow_add]
  calc ‖p‖ ^ j / (‖p + ((k + 1 : ℕ) : ℂ)‖ ^ (m + 2) * ‖p + ((k + 1 : ℕ) : ℂ)‖ ^ j)
      = c k * (‖p‖ / ‖p + ((k + 1 : ℕ) : ℂ)‖) ^ j := by
        dsimp [c]; rw [div_pow]; ring
    _ ≤ c k * r ^ j := by gcongr

/-- **`Example 3`, equation `\eqref{ER-ex3-eq2}` (`HasSum` form)**:
for `‖p‖ < ‖1 + p‖` and `m : ℕ`,
`∑_{j=0}^∞ p^j ζ(m + j + 2, p + 1) = ∑_{k=1}^∞ 1 / (k (k + p)^{m + 1})`. -/
theorem hasSum_example3_hurwitz {p : ℂ} (hp : ‖p‖ < ‖1 + p‖) (m : ℕ) :
    HasSum (fun j : ℕ ↦ p ^ j * SelbergClass.hurwitzZetaNat (m + j + 2) (p + 1))
      (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + p) ^ (m + 1))) := by
  let f : ℕ → ℕ → ℂ := fun k j ↦ p ^ j / (p + ((k + 1 : ℕ) : ℂ)) ^ (m + j + 2)
  have hs_unc : Summable (Function.uncurry f) := summable_example3_double hp m
  have hrow : ∀ k : ℕ, (∑' j : ℕ, f k j) =
      (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + p) ^ (m + 1)) := fun k ↦ by
    have hnorm_lt : ‖p / (p + ((k + 1 : ℕ) : ℂ))‖ < 1 := by
      have h1p_pos : 0 < ‖1 + p‖ := lt_of_le_of_lt (norm_nonneg p) hp
      have hle := (norm_one_add_le_norm_add_nat_succ hp k).1
      rw [norm_div]
      exact (div_lt_one (h1p_pos.trans_le hle)).mpr (hp.trans_le hle)
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left
      ((p + ((k + 1 : ℕ) : ℂ)) ^ (m + 2))⁻¹
    have hpk_ne : p + ((k + 1 : ℕ) : ℂ) ≠ 0 := by
      have := (norm_one_add_le_norm_add_nat_succ hp k).2
      intro h0
      rw [h0, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hsub : 1 - p / (p + ((k + 1 : ℕ) : ℂ)) =
        ((k + 1 : ℕ) : ℂ) / (p + ((k + 1 : ℕ) : ℂ)) := by
      field_simp [hpk_ne]; ring
    have hrhs_eq : ((p + ((k + 1 : ℕ) : ℂ)) ^ (m + 2))⁻¹ *
        (1 - p / (p + ((k + 1 : ℕ) : ℂ)))⁻¹ =
        (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + p) ^ (m + 1)) := by
      rw [hsub, inv_div, pow_succ]
      have heq_add : ((k + 1 : ℕ) : ℂ) + p = p + ((k + 1 : ℕ) : ℂ) := add_comm _ _
      rw [heq_add]
      field_simp [hpk_ne, hk_ne]
    rw [hrhs_eq] at hgeom
    refine (hgeom.congr_fun fun j ↦ ?_).tsum_eq
    dsimp [f]
    rw [div_pow, show m + j + 2 = (m + 2) + j by omega, pow_add]
    field_simp [hpk_ne]
  have hcol : ∀ j : ℕ, (∑' k : ℕ, f k j) =
      p ^ j * SelbergClass.hurwitzZetaNat (m + j + 2) (p + 1) := fun j ↦ by
    have hhz := (SelbergClass.hasSum_hurwitzZetaNat (k := m + j + 2) (by omega) (p + 1)).mul_left
      (p ^ j)
    refine (hhz.congr_fun fun k ↦ ?_).tsum_eq
    dsimp [f]
    have hidx : (k : ℂ) + (p + 1) = p + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hidx]; ring
  have hs_col : Summable (fun j : ℕ ↦ ∑' k : ℕ, f k j) := hs_unc.prod_symm.prod
  have hcomm : (∑' j : ℕ, ∑' k : ℕ, f k j) = ∑' k : ℕ, ∑' j : ℕ, f k j := hs_unc.tsum_comm
  simp_rw [hrow, hcol] at hcomm hs_col
  rw [← hcomm]
  exact hs_col.hasSum

/-- **`Example 3`, equation `\eqref{ER-ex3-eq2}` (`tsum` form)**. -/
theorem tsum_example3_hurwitz {p : ℂ} (hp : ‖p‖ < ‖1 + p‖) (m : ℕ) :
    (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + p) ^ (m + 1))) =
      ∑' j : ℕ, p ^ j * SelbergClass.hurwitzZetaNat (m + j + 2) (p + 1) :=
  (hasSum_example3_hurwitz hp m).tsum_eq.symm

/-- **`Example 3`, equation `\eqref{ER-ex3-eq3}` (`HasSum` form)**:
for `p ∈ ℂ \ ℤ_{≤ 0}` with `‖p‖ < ‖1 + p‖` and `m : ℕ`,
`∑_{j=0}^∞ p^j ζ(m + j + 2, p + 1)` equals
`γ / p^{m + 1} + 1 / p^{m + 1} ∑_{j=0}^m ((-1)^j p^j / j!) ψ^{(j)}(p + 1)`. -/
theorem hasSum_example3_hurwitz_eval {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (hp_norm : ‖p‖ < ‖1 + p‖) (m : ℕ) :
    HasSum (fun j : ℕ ↦ p ^ j * SelbergClass.hurwitzZetaNat (m + j + 2) (p + 1))
      ((Real.eulerMascheroniConstant : ℂ) / p ^ (m + 1) +
        1 / p ^ (m + 1) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) * Complex.polygamma j (p + 1)) := by
  have h1 := hasSum_example3_hurwitz hp_norm m
  have h2 := (hasSum_inv_mul_add_pow hp m).tsum_eq
  have hcongr : (∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + p) ^ (m + 1))) =
      ∑' k : ℕ, (1 : ℂ) / (((k + 1 : ℕ) : ℂ) * (p + ((k + 1 : ℕ) : ℂ)) ^ (m + 1)) := by
    refine tsum_congr fun k ↦ ?_
    rw [add_comm ((k + 1 : ℕ) : ℂ) p]
  rwa [hcongr, h2] at h1

/-- **`Example 3`, equation `\eqref{ER-ex3-eq3}` (`tsum` form)**. -/
theorem tsum_example3_hurwitz_eval {p : ℂ} (hp : ∀ k : ℕ, p + (k : ℂ) ≠ 0)
    (hp_norm : ‖p‖ < ‖1 + p‖) (m : ℕ) :
    (∑' j : ℕ, p ^ j * SelbergClass.hurwitzZetaNat (m + j + 2) (p + 1)) =
      (Real.eulerMascheroniConstant : ℂ) / p ^ (m + 1) +
        1 / p ^ (m + 1) * ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j * p ^ j / (j.factorial : ℂ) * Complex.polygamma j (p + 1) :=
  (hasSum_example3_hurwitz_eval hp hp_norm m).tsum_eq

private theorem hurwitzZetaNat_two_eq_zeta_sub_one {r : ℕ} (hr : 2 ≤ r) :
    SelbergClass.hurwitzZetaNat r 2 = riemannZeta (r : ℂ) - 1 := by
  have h1 := SelbergClass.hurwitzZetaNat_add_one hr (1 : ℂ)
  rw [show (1 : ℂ) + 1 = 2 by ring, one_pow, div_one] at h1
  have hre : 1 < (r : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast hr
  have hrz : riemannZeta (r : ℂ) = SelbergClass.hurwitzZetaNat r 1 := by
    refine (zeta_eq_tsum_one_div_nat_add_one_cpow hre).trans ?_
    rw [SelbergClass.hurwitzZetaNat_def]
    refine tsum_congr fun k ↦ ?_
    rw [cpow_natCast, one_div]
  rw [← hrz] at h1
  linear_combination -h1

/-- **`Example 3`, equation `\eqref{ER-ex3-eq4}` (`HasSum` form)**:
for `m : ℕ`, `∑_{j=2}^∞ (ζ(m + j) - 1) = m + 1 - ∑_{k=1}^m ζ(k + 1)`. -/
theorem hasSum_example3_zeta_sub_one (m : ℕ) :
    HasSum (fun j : ℕ ↦ riemannZeta ((m + j + 2 : ℕ) : ℂ) - 1)
      (((m + 1 : ℕ) : ℂ) - ∑ k ∈ Finset.Icc 1 m, riemannZeta ((k + 1 : ℕ) : ℂ)) := by
  have hp1 : ∀ k : ℕ, (1 : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp_norm : ‖(1 : ℂ)‖ < ‖(1 : ℂ) + 1‖ := by norm_num
  have h := hasSum_example3_hurwitz_eval hp1 hp_norm m
  simp only [one_pow, one_mul, mul_one, div_one, show (1 : ℂ) + 1 = 2 by norm_num] at h
  have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := Finset.ext fun x ↦ by simp
  have hrhs_split :
      (Real.eulerMascheroniConstant : ℂ) + ∑ j ∈ Finset.range (m + 1),
          (-1 : ℂ) ^ j / (j.factorial : ℂ) * Complex.polygamma j 2 =
        ((Real.eulerMascheroniConstant : ℂ) + Complex.digamma 2) +
          ∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ j / (j.factorial : ℂ) * Complex.polygamma j 2 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), hIco]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      Complex.polygamma_zero]
    ring
  have hlead : (Real.eulerMascheroniConstant : ℂ) + Complex.digamma 2 = 1 := by
    have h1 := (harmonic_eq_eulerMascheroni_add_digamma 1).symm
    simp only [harmonic_succ, harmonic_zero, zero_add, Nat.cast_one, Rat.cast_one, inv_one] at h1
    simpa [show (1 : ℂ) + 1 = 2 by ring] using h1
  have htail : (∑ j ∈ Finset.Icc 1 m, (-1 : ℂ) ^ j / (j.factorial : ℂ) * Complex.polygamma j 2) =
      ∑ j ∈ Finset.Icc 1 m, (1 - riemannZeta ((j + 1 : ℕ) : ℂ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hgen := genHarmonicC_succ_eq_zeta_add_polygamma hj1 1
    have h1 : genHarmonicC 1 (j + 1) = 1 := by
      rw [genHarmonicC_succ, genHarmonicC_zero_left]
      norm_num
    rw [h1, Nat.cast_one, show (1 : ℂ) + 1 = 2 by ring] at hgen
    linear_combination -hgen
  have hsum_ones : (∑ j ∈ Finset.Icc 1 m, (1 - riemannZeta ((j + 1 : ℕ) : ℂ))) =
      (m : ℂ) - ∑ k ∈ Finset.Icc 1 m, riemannZeta ((k + 1 : ℕ) : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_one]
  rw [hrhs_split, hlead, htail, hsum_ones] at h
  have hrhs_eq : (1 : ℂ) + ((m : ℂ) - ∑ k ∈ Finset.Icc 1 m, riemannZeta ((k + 1 : ℕ) : ℂ)) =
      ((m + 1 : ℕ) : ℂ) - ∑ k ∈ Finset.Icc 1 m, riemannZeta ((k + 1 : ℕ) : ℂ) := by
    push_cast; ring
  rw [hrhs_eq] at h
  refine h.congr_fun fun j ↦ ?_
  exact (hurwitzZetaNat_two_eq_zeta_sub_one (r := m + j + 2) (by omega)).symm

/-- **`Example 3`, equation `\eqref{ER-ex3-eq4}` (`tsum` form)**. -/
theorem tsum_example3_zeta_sub_one (m : ℕ) :
    (∑' j : ℕ, (riemannZeta ((m + j + 2 : ℕ) : ℂ) - 1)) =
      ((m + 1 : ℕ) : ℂ) - ∑ k ∈ Finset.Icc 1 m, riemannZeta ((k + 1 : ℕ) : ℂ) :=
  (hasSum_example3_zeta_sub_one m).tsum_eq

/-- **`Example 3`, equation `\eqref{ER-ex3-eq5}` (`HasSum` form)**:
`∑_{j=2}^∞ (ζ(j) - 1) = 1`. -/
theorem hasSum_zeta_sub_one_eq_one :
    HasSum (fun j : ℕ ↦ riemannZeta ((j + 2 : ℕ) : ℂ) - 1) 1 := by
  have h := hasSum_example3_zeta_sub_one 0
  simp only [zero_add, Nat.cast_one, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
    Finset.sum_empty, sub_zero] at h
  exact h

/-- **`Example 3`, equation `\eqref{ER-ex3-eq5}` (`tsum` form)**. -/
theorem tsum_zeta_sub_one_eq_one :
    (∑' j : ℕ, (riemannZeta ((j + 2 : ℕ) : ℂ) - 1)) = 1 :=
  hasSum_zeta_sub_one_eq_one.tsum_eq

/-! ### Repaired Example 4 (`\eqref{Cr2-10-eq-a}`) -/

/-- Exact formula `ψ^{(s)}(1/2) = -((-1)^s * s! * (2^{s + 1} - 1) * ζ(s + 1))` for `s ≥ 1`. -/
theorem polygamma_one_half_of_pos {s : ℕ} (hs : 1 ≤ s) :
    Complex.polygamma s (1 / 2 : ℂ) =
      -((-1 : ℂ) ^ s * (s.factorial : ℂ) * ((2 : ℂ) ^ (s + 1) - 1) *
        riemannZeta ((s + 1 : ℕ) : ℂ)) := by
  have hdup := Complex.two_pow_mul_polygamma_two_mul hs (z := 1 / 2) fun k h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [show 2 * (1 / 2 : ℂ) = 1 by norm_num, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num] at hdup
  have hpg1 : Complex.polygamma s 1 =
      -((-1 : ℂ) ^ s * (s.factorial : ℂ) * riemannZeta ((s + 1 : ℕ) : ℂ)) := by
    have hg := genHarmonicC_succ_eq_zeta_add_polygamma hs 0
    simp only [genHarmonicC_zero_left, Nat.cast_zero, zero_add] at hg
    have hs_ne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
    have hsign : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have heq : (-1 : ℂ) ^ s / (s.factorial : ℂ) * Complex.polygamma s 1 =
        -riemannZeta ((s + 1 : ℕ) : ℂ) := by linear_combination -hg
    calc Complex.polygamma s 1
        = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) * ((s.factorial : ℂ) / (s.factorial : ℂ)) *
            Complex.polygamma s 1 := by rw [hsign, div_self hs_ne, one_mul, one_mul]
      _ = (-1 : ℂ) ^ s * (s.factorial : ℂ) *
            ((-1 : ℂ) ^ s / (s.factorial : ℂ) * Complex.polygamma s 1) := by ring
      _ = -((-1 : ℂ) ^ s * (s.factorial : ℂ) * riemannZeta ((s + 1 : ℕ) : ℂ)) := by
          rw [heq]; ring
  have hsub : Complex.polygamma s (1 / 2 : ℂ) =
      ((2 : ℂ) ^ (s + 1) - 1) * Complex.polygamma s 1 := by
    linear_combination -hdup
  rw [hsub, hpg1]
  ring

private theorem sum_range_succ_split_ends' {l : ℕ} (hl : 1 ≤ l) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (l + 1), f j) = f 0 + f l + ∑ j ∈ Finset.Icc 1 (l - 1), f j := by
  rcases l with _ | s
  · omega
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hsum : (∑ j ∈ Finset.range s, f (j + 1)) = ∑ j ∈ Finset.Icc 1 s, f j := by
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega), by
        rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)
  rw [Nat.add_sub_cancel, hsum]
  ring

/-- **Repaired `Example 4`, equation `\eqref{Cr2-10-eq-a}` (`HasSum` form)**:
setting `p = -1/2` in repaired `\ref{Cor2.10}` gives for all `m : ℕ`:
`∑_{k=2}^∞ H_{k - 1} / (k (k - 1/2)^{m + 1}) = (-1)^{m + 1} 2^{m + 1} (2 log^2 2 - ζ(2)) +`
`(-1)^{m + 1} 2^m ∑_{ℓ=1}^m (-1)^ℓ 2^{-ℓ} ((ℓ + 1)(1 - 2^{ℓ + 2}) ζ(ℓ + 2) +`
`4 log 2 (2^{ℓ + 1} - 1) ζ(ℓ + 1) +`
`∑_{j=1}^{ℓ - 1} (2^{j + 1} - 1)(2^{ℓ - j + 1} - 1) ζ(j + 1) ζ(ℓ - j + 1))`. -/
theorem hasSum_example4_repaired (m : ℕ) :
    HasSum (fun k : ℕ ↦ (harmonic (k + 1) : ℂ) /
        (((k + 2 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) - 1 / 2) ^ (m + 1)))
      ((-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (m + 1) * (2 * (Complex.log 2) ^ 2 - riemannZeta 2) +
        (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * ∑ l ∈ Finset.Icc 1 m,
          (-1 : ℂ) ^ l * (2 : ℂ) ^ (-(l : ℤ)) *
            (((l + 1 : ℂ)) * (1 - (2 : ℂ) ^ (l + 2)) * riemannZeta ((l + 2 : ℕ) : ℂ) +
              4 * Complex.log 2 * ((2 : ℂ) ^ (l + 1) - 1) * riemannZeta ((l + 1 : ℕ) : ℂ) +
              ∑ j ∈ Finset.Icc 1 (l - 1), ((2 : ℂ) ^ (j + 1) - 1) *
                ((2 : ℂ) ^ (l - j + 1) - 1) * riemannZeta ((j + 1 : ℕ) : ℂ) *
                riemannZeta ((l - j + 1 : ℕ) : ℂ))) := by
  have hp_ne : ∀ k : ℕ, (-1 / 2 : ℂ) + (k : ℂ) ≠ 0 := fun k h ↦ by
    have := congrArg Complex.re h
    norm_num at this
    have hint : (1 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  have hbase := hasSum_harmonic_div_mul_add_pow hp_ne m
  have hshift := (hasSum_nat_add_iff' 1).mpr hbase
  simp only [Finset.sum_range_one, harmonic_zero, Rat.cast_zero, zero_div, sub_zero] at hshift
  have hhalf : (-1 / 2 : ℂ) + 1 = 1 / 2 := by ring
  have hlead : 1 / (2 * (-1 / 2 : ℂ) ^ (m + 1)) *
      (((Real.eulerMascheroniConstant : ℂ) + Complex.digamma ((-1 / 2 : ℂ) + 1)) ^ 2 +
        riemannZeta 2 - Complex.polygamma 1 ((-1 / 2 : ℂ) + 1)) =
      (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (m + 1) * (2 * (Complex.log 2) ^ 2 - riemannZeta 2) := by
    have hz2_eq : ((riemannZeta 2).re : ℂ) = riemannZeta 2 := by
      simpa using Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ 2)
    have hz2 : (Real.pi : ℂ) ^ 2 / 2 = 3 * riemannZeta 2 := by
      rw [← hz2_eq, Harmonic.riemannZeta_two_re]
      push_cast
      ring
    rw [hhalf, Complex.digamma_one_half, Complex.polygamma_one_one_half, hz2,
      show (-1 / 2 : ℂ) = -(2 : ℂ)⁻¹ by norm_num, neg_pow, inv_pow]
    have hpow2 : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsign : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpre_eq : 1 / (2 * ((-1 : ℂ) ^ (m + 1) * ((2 : ℂ) ^ (m + 1))⁻¹)) =
        (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m := by
      have hden : 2 * ((-1 : ℂ) ^ (m + 1) * ((2 : ℂ) ^ (m + 1))⁻¹) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (inv_ne_zero hpow2))
      rw [div_eq_iff hden]
      calc (1 : ℂ)
          = ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) *
              ((2 : ℂ) ^ (m + 1) * ((2 : ℂ) ^ (m + 1))⁻¹) := by
            rw [hsign, mul_inv_cancel₀ hpow2, one_mul]
        _ = (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m *
              (2 * ((-1 : ℂ) ^ (m + 1) * ((2 : ℂ) ^ (m + 1))⁻¹)) := by
            rw [pow_succ (2 : ℂ) m]; ring
    calc 1 / (2 * ((-1 : ℂ) ^ (m + 1) * ((2 : ℂ) ^ (m + 1))⁻¹)) *
          (((Real.eulerMascheroniConstant : ℂ) +
              (-2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ))) ^ 2 +
            riemannZeta 2 - 3 * riemannZeta 2)
        = (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * (4 * (Complex.log 2) ^ 2 - 2 * riemannZeta 2) := by
          rw [hpre_eq]; ring
      _ = (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (m + 1) *
            (2 * (Complex.log 2) ^ 2 - riemannZeta 2) := by
          rw [pow_succ (2 : ℂ) m]; ring
  have htail : 1 / 2 * ∑ l ∈ Finset.Icc 1 m,
        (-1 : ℂ) ^ l / ((l.factorial : ℂ) * (-1 / 2 : ℂ) ^ (m - l + 1)) *
          (2 * (Real.eulerMascheroniConstant : ℂ) * Complex.polygamma l ((-1 / 2 : ℂ) + 1) -
            Complex.polygamma (l + 1) ((-1 / 2 : ℂ) + 1) +
            ∑ j ∈ Finset.range (l + 1), (l.choose j : ℂ) *
              Complex.polygamma j ((-1 / 2 : ℂ) + 1) *
              Complex.polygamma (l - j) ((-1 / 2 : ℂ) + 1)) =
      (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * ∑ l ∈ Finset.Icc 1 m,
        (-1 : ℂ) ^ l * (2 : ℂ) ^ (-(l : ℤ)) *
          (((l + 1 : ℂ)) * (1 - (2 : ℂ) ^ (l + 2)) * riemannZeta ((l + 2 : ℕ) : ℂ) +
            4 * Complex.log 2 * ((2 : ℂ) ^ (l + 1) - 1) * riemannZeta ((l + 1 : ℕ) : ℂ) +
            ∑ j ∈ Finset.Icc 1 (l - 1), ((2 : ℂ) ^ (j + 1) - 1) *
              ((2 : ℂ) ^ (l - j + 1) - 1) * riemannZeta ((j + 1 : ℕ) : ℂ) *
              riemannZeta ((l - j + 1 : ℕ) : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.mp hl
    rw [hhalf, sum_range_succ_split_ends' hl1]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.sub_self, Complex.polygamma_zero]
    rw [polygamma_one_half_of_pos hl1, polygamma_one_half_of_pos (by omega : 1 ≤ l + 1)]
    have hmid : (∑ j ∈ Finset.Icc 1 (l - 1), (l.choose j : ℂ) *
          Complex.polygamma j (1 / 2 : ℂ) * Complex.polygamma (l - j) (1 / 2 : ℂ)) =
        (-1 : ℂ) ^ l * (l.factorial : ℂ) * ∑ j ∈ Finset.Icc 1 (l - 1),
          ((2 : ℂ) ^ (j + 1) - 1) * ((2 : ℂ) ^ (l - j + 1) - 1) *
            riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj1, hjl⟩ := Finset.mem_Icc.mp hj
      have hj_le : j ≤ l := by omega
      have hlj1 : 1 ≤ l - j := by omega
      rw [polygamma_one_half_of_pos hj1, polygamma_one_half_of_pos hlj1]
      have hch_c : (l.choose j : ℂ) * (j.factorial : ℂ) * ((l - j).factorial : ℂ) =
          (l.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
      have hpow_sgn : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (l - j) = (-1 : ℂ) ^ l := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      calc (l.choose j : ℂ) *
            -((-1 : ℂ) ^ j * (j.factorial : ℂ) * ((2 : ℂ) ^ (j + 1) - 1) *
              riemannZeta ((j + 1 : ℕ) : ℂ)) *
            -((-1 : ℂ) ^ (l - j) * ((l - j).factorial : ℂ) * ((2 : ℂ) ^ (l - j + 1) - 1) *
              riemannZeta ((l - j + 1 : ℕ) : ℂ))
          = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (l - j)) *
              ((l.choose j : ℂ) * (j.factorial : ℂ) * ((l - j).factorial : ℂ)) *
              (((2 : ℂ) ^ (j + 1) - 1) * ((2 : ℂ) ^ (l - j + 1) - 1) *
                riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) := by ring
        _ = (-1 : ℂ) ^ l * (l.factorial : ℂ) *
              (((2 : ℂ) ^ (j + 1) - 1) * ((2 : ℂ) ^ (l - j + 1) - 1) *
                riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) := by
            rw [hpow_sgn, hch_c]
    rw [hmid, Complex.digamma_one_half, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℂ) l,
      show l + 1 + 1 = l + 2 by omega]
    let body : ℂ :=
      ((l + 1 : ℂ)) * (1 - (2 : ℂ) ^ (l + 2)) * riemannZeta ((l + 2 : ℕ) : ℂ) +
        4 * Complex.log 2 * ((2 : ℂ) ^ (l + 1) - 1) * riemannZeta ((l + 1 : ℕ) : ℂ) +
        ∑ j ∈ Finset.Icc 1 (l - 1), ((2 : ℂ) ^ (j + 1) - 1) *
          ((2 : ℂ) ^ (l - j + 1) - 1) * riemannZeta ((j + 1 : ℕ) : ℂ) *
          riemannZeta ((l - j + 1 : ℕ) : ℂ)
    have hinner :
        2 * (Real.eulerMascheroniConstant : ℂ) *
            -((-1 : ℂ) ^ l * (l.factorial : ℂ) * ((2 : ℂ) ^ (l + 1) - 1) *
              riemannZeta ((l + 1 : ℕ) : ℂ)) -
          -((-1 : ℂ) ^ l * (-1 : ℂ) * (((l + 1 : ℕ) : ℂ) * (l.factorial : ℂ)) *
            ((2 : ℂ) ^ (l + 2) - 1) * riemannZeta ((l + 2 : ℕ) : ℂ)) +
          ((-2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ)) *
              -((-1 : ℂ) ^ l * (l.factorial : ℂ) * ((2 : ℂ) ^ (l + 1) - 1) *
                riemannZeta ((l + 1 : ℕ) : ℂ)) +
            -((-1 : ℂ) ^ l * (l.factorial : ℂ) * ((2 : ℂ) ^ (l + 1) - 1) *
              riemannZeta ((l + 1 : ℕ) : ℂ)) *
              (-2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ)) +
            (-1 : ℂ) ^ l * (l.factorial : ℂ) * ∑ j ∈ Finset.Icc 1 (l - 1),
              ((2 : ℂ) ^ (j + 1) - 1) * ((2 : ℂ) ^ (l - j + 1) - 1) *
                riemannZeta ((j + 1 : ℕ) : ℂ) * riemannZeta ((l - j + 1 : ℕ) : ℂ)) =
        (-1 : ℂ) ^ l * (l.factorial : ℂ) * body := by
      dsimp [body]
      push_cast
      ring
    rw [hinner]
    have hl_ne : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
    have hpow_m : (2 : ℂ) ^ (m - l + 1) = (2 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (-(l : ℤ)) := by
      rw [show m - l + 1 = (m + 1) - l by omega, ← zpow_natCast (2 : ℂ),
        Nat.cast_sub (by omega : l ≤ m + 1), zpow_sub₀ (by norm_num), zpow_neg,
        div_eq_mul_inv, zpow_natCast]
    have hpow_neg : (-1 / 2 : ℂ) ^ (m - l + 1) =
        (-1 : ℂ) ^ (m - l + 1) * ((2 : ℂ) ^ (m - l + 1))⁻¹ := by
      rw [show (-1 / 2 : ℂ) = -(2 : ℂ)⁻¹ by norm_num, neg_pow, inv_pow]
    have hpow_sgn : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hpow_m1 : (-1 : ℂ) ^ (m - l + 1) * (-1 : ℂ) ^ l = (-1 : ℂ) ^ (m + 1) := by
      rw [← pow_add, show m - l + 1 + l = m + 1 by omega]
    have h2m1_ne : (2 : ℂ) ^ (m - l + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hsq_m : (-1 : ℂ) ^ (m - l + 1) * (-1 : ℂ) ^ (m - l + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hinv_m : ((-1 : ℂ) ^ (m - l + 1))⁻¹ = (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ l := by
      rw [inv_eq_of_mul_eq_one_right hsq_m, ← hpow_m1, mul_assoc, hpow_sgn, mul_one]
    have hpref : 1 / 2 * ((-1 : ℂ) ^ l / ((l.factorial : ℂ) * (-1 / 2 : ℂ) ^ (m - l + 1)) *
          ((-1 : ℂ) ^ l * (l.factorial : ℂ))) =
        (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * ((-1 : ℂ) ^ l * (2 : ℂ) ^ (-(l : ℤ))) := by
      rw [hpow_neg]
      calc 1 / 2 * ((-1 : ℂ) ^ l / ((l.factorial : ℂ) *
              ((-1 : ℂ) ^ (m - l + 1) * ((2 : ℂ) ^ (m - l + 1))⁻¹)) *
              ((-1 : ℂ) ^ l * (l.factorial : ℂ)))
          = 1 / 2 * (((-1 : ℂ) ^ l * (-1 : ℂ) ^ l) * ((-1 : ℂ) ^ (m - l + 1))⁻¹ *
              ((l.factorial : ℂ) / (l.factorial : ℂ)) * (2 : ℂ) ^ (m - l + 1)) := by
            field_simp [hl_ne, h2m1_ne]
        _ = 1 / 2 * (1 * ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ l) * 1 *
              ((2 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (-(l : ℤ)))) := by
            rw [hpow_sgn, hinv_m, div_self hl_ne, hpow_m]
        _ = (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * ((-1 : ℂ) ^ l * (2 : ℂ) ^ (-(l : ℤ))) := by
            rw [pow_succ (2 : ℂ) m]; ring
    calc 1 / 2 * ((-1 : ℂ) ^ l / ((l.factorial : ℂ) * (-1 / 2 : ℂ) ^ (m - l + 1)) *
            (((-1 : ℂ) ^ l * (l.factorial : ℂ)) * body))
        = (1 / 2 * ((-1 : ℂ) ^ l / ((l.factorial : ℂ) * (-1 / 2 : ℂ) ^ (m - l + 1)) *
            ((-1 : ℂ) ^ l * (l.factorial : ℂ)))) * body := by ring
      _ = (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * ((-1 : ℂ) ^ l * (2 : ℂ) ^ (-(l : ℤ))) * body := by
          rw [hpref]
      _ = (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * ((-1 : ℂ) ^ l * (2 : ℂ) ^ (-(l : ℤ)) * body) := by
          dsimp [body]; ring
  rw [hlead, htail] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  have hk1 : ((k + 1 + 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) := by push_cast; ring
  have hk2 : (-1 / 2 : ℂ) + ((k + 1 + 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) - 1 / 2 := by
    push_cast; ring
  rw [hk1, hk2]

/-- **Repaired `Example 4`, equation `\eqref{Cr2-10-eq-a}` (`tsum` form)**. -/
theorem tsum_example4_repaired (m : ℕ) :
    (∑' k : ℕ, (harmonic (k + 1) : ℂ) /
        (((k + 2 : ℕ) : ℂ) * (((k + 2 : ℕ) : ℂ) - 1 / 2) ^ (m + 1))) =
      (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (m + 1) * (2 * (Complex.log 2) ^ 2 - riemannZeta 2) +
        (-1 : ℂ) ^ (m + 1) * (2 : ℂ) ^ m * ∑ l ∈ Finset.Icc 1 m,
          (-1 : ℂ) ^ l * (2 : ℂ) ^ (-(l : ℤ)) *
            (((l + 1 : ℂ)) * (1 - (2 : ℂ) ^ (l + 2)) * riemannZeta ((l + 2 : ℕ) : ℂ) +
              4 * Complex.log 2 * ((2 : ℂ) ^ (l + 1) - 1) * riemannZeta ((l + 1 : ℕ) : ℂ) +
              ∑ j ∈ Finset.Icc 1 (l - 1), ((2 : ℂ) ^ (j + 1) - 1) *
                ((2 : ℂ) ^ (l - j + 1) - 1) * riemannZeta ((j + 1 : ℕ) : ℂ) *
                riemannZeta ((l - j + 1 : ℕ) : ℂ)) :=
  (hasSum_example4_repaired m).tsum_eq

end

end Papers.arxiv_2301_06317
