module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajai Choudhry, Bibekananda Maji, "Finite
   sequences of integers expressible as sums of two squares", arXiv:2310.13317,
   https://arxiv.org/abs/2310.13317. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13317.Defs

/-!
# Three-Term Consecutive and Four-Term Parametric Families

Formalizes Sections 3.1 and 3.2 (Theorems 2 and 3, `\label{Thconsectriple}` and `\label{Thmn124}`)
of Ajai Choudhry and Bibekananda Maji, *Finite sequences of integers expressible as sums of two
squares* (`arXiv:2310.13317`).

## Main declarations

* `Papers.arxiv_2310_13317.consecTripleX`, `Papers.arxiv_2310_13317.consecTripleY`,
  `Papers.arxiv_2310_13317.consecTripleN`: the three-parameter solution
  `\eqref{valxythreeconsecint}` producing three consecutive integers `n - 1, n, n + 1`
  expressible as sums of two squares.
* `Papers.arxiv_2310_13317.thm2_three_consecutive`: Theorem 2.
* `Papers.arxiv_2310_13317.consecTriple_plus_two_identity`: polynomial identity
  `\eqref{identsectriple}` used for `n + 1` in the second nonzero-square specialization.
* `Papers.arxiv_2310_13317.three_consecutive_nonzero_family1`,
  `Papers.arxiv_2310_13317.three_consecutive_nonzero_family2`: the two one-parameter and
  three-parameter specializations giving three consecutive sums of two nonzero squares.
* `Papers.arxiv_2310_13317.fourTermX`, `Papers.arxiv_2310_13317.fourTermU`,
  `Papers.arxiv_2310_13317.fourTermV`, `Papers.arxiv_2310_13317.fourTermN`: the two-parameter
  polynomial family `\eqref{solxuv}` for `{n, n + 1, n + 2, n + 4}`.
* `Papers.arxiv_2310_13317.thm3_four_term`, `Papers.arxiv_2310_13317.thm3_four_term_nonzero`:
  Theorem 3.

## Source correspondence

* Section 3.1 (`main.tex`, lines 143–178): Theorem 2, Eqs.
  `\eqref{valxythreeconsecint}`–`\eqref{identsectriple}`, and nonzero-square specializations.
* Section 3.2 (`main.tex`, lines 179–222): Theorem 3, Eqs.
  `\eqref{eqxuv}`–`\eqref{solxuv}`, and general sum-of-two-squares divisor remark.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_13317

/-! ### Section 3.1: Three consecutive integers expressible as sums of two squares -/

/-- Three-parameter coordinate `x(p, q, r)` in Eq. `\eqref{valxythreeconsecint}`. -/
def consecTripleX (p q r : ℤ) : ℤ :=
  4 * r * (16 * p ^ 2 * r ^ 2 + 8 * p * r + 4 * r ^ 2 + 1) * q ^ 2 -
    8 * r * (4 * p ^ 2 * r ^ 2 - 4 * p ^ 2 * r + 2 * p * r + r ^ 2 - p - r) * q -
    2 * r * (4 * p ^ 2 * r - 2 * p ^ 2 + 2 * p + r - 1)

/-- Three-parameter coordinate `y(p, q, r)` in Eq. `\eqref{valxythreeconsecint}`. -/
def consecTripleY (p q r : ℤ) : ℤ :=
  -2 * (4 * p * r + 1) * (16 * p ^ 2 * r ^ 2 + 8 * p * r + 4 * r ^ 2 + 1) * q ^ 2 +
    4 * (4 * p * r + 1) * (4 * p ^ 2 * r ^ 2 - 4 * p ^ 2 * r + 2 * p * r + r ^ 2 - p - r) * q +
    16 * p ^ 3 * r ^ 2 - 8 * p ^ 3 * r + 8 * p ^ 2 * r + 4 * p * r ^ 2 - 2 * p ^ 2 - 4 * p * r - 1

/-- Three-parameter middle integer `n(p, q, r) = x^2 + y^2` in Eq. `\eqref{valxythreeconsecint}`. -/
def consecTripleN (p q r : ℤ) : ℤ :=
  consecTripleX p q r ^ 2 + consecTripleY p q r ^ 2

theorem consecTripleN_def (p q r : ℤ) :
    consecTripleN p q r = consecTripleX p q r ^ 2 + consecTripleY p q r ^ 2 :=
  rfl

/-- Connection between `(consecTripleX, consecTripleY)` and the Section 2 linear system
`\eqref{valxy}` at `(h, k, f, g, t) = (1, -1, 2p, 2q, 2r)`. -/
theorem consecTriple_eq_half_num (p q r : ℤ) :
    xNum 1 (-1) (u1Ansatz1 (2 * p) (2 * r)) (u2Ansatz1 (2 * r))
        (v1Ansatz1 (2 * p) (2 * q) (2 * r)) (v2Ansatz1 (2 * q) (2 * r)) =
      2 * consecTripleX p q r ∧
    yNum 1 (-1) (u1Ansatz1 (2 * p) (2 * r)) (u2Ansatz1 (2 * r))
        (v1Ansatz1 (2 * p) (2 * q) (2 * r)) (v2Ansatz1 (2 * q) (2 * r)) =
      2 * consecTripleY p q r := by
  constructor
  · rw [xNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
    dsimp only [consecTripleX]
    ring
  · rw [yNum_def, u1Ansatz1_def, u2Ansatz1_def, v1Ansatz1_def, v2Ansatz1_def]
    dsimp only [consecTripleY]
    ring

/-- **Theorem 2** (`\label{Thconsectriple}`, Section 3.1): For arbitrary integer parameters
`p, q, r`, the three consecutive integers `n - 1`, `n`, and `n + 1` given by
`\eqref{valxythreeconsecint}` are all expressible as sums of two squares. -/
theorem thm2_three_consecutive (p q r : ℤ) :
    IsSumTwoSq (consecTripleN p q r - 1) ∧
      IsSumTwoSq (consecTripleN p q r) ∧
      IsSumTwoSq (consecTripleN p q r + 1) := by
  have hhalf := consecTriple_eq_half_num p q r
  have hsys := linear_system_identities
    (u₁ := u1Ansatz1 (2 * p) (2 * r)) (u₂ := u2Ansatz1 (2 * r))
    (v₁ := v1Ansatz1 (2 * p) (2 * q) (2 * r)) (v₂ := v2Ansatz1 (2 * q) (2 * r))
    (x := consecTripleX p q r) (y := consecTripleY p q r)
    (by rw [det_ansatz1]; exact one_ne_zero)
    (by rw [det_ansatz1, mul_one]; exact hhalf.1)
    (by rw [det_ansatz1, mul_one]; exact hhalf.2)
  refine ⟨⟨consecTripleX p q r + v1Ansatz1 (2 * p) (2 * q) (2 * r),
      consecTripleY p q r + v2Ansatz1 (2 * q) (2 * r), ?_⟩,
    ⟨consecTripleX p q r, consecTripleY p q r, rfl⟩,
    ⟨consecTripleX p q r + u1Ansatz1 (2 * p) (2 * r),
      consecTripleY p q r + u2Ansatz1 (2 * r), ?_⟩⟩
  · have : consecTripleN p q r - 1 = consecTripleN p q r + (-1) := by ring
    rw [this]; exact hsys.2
  · exact hsys.1

/-- First specialization of Theorem 2 (`q = 0, r = 0, p = 17m + 5`, lines 162–167): for every
integer `m`, all three consecutive integers `n - 1`, `n`, `n + 1` are sums of two nonzero
squares. -/
theorem three_consecutive_nonzero_family1 (m : ℤ) :
    let n := consecTripleN (17 * m + 5) 0 0
    IsSumTwoNonzeroSq (n - 1) ∧ IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + 1) := by
  dsimp only
  set p : ℤ := 17 * m + 5
  set q : ℤ := 34 * m ^ 2 + 20 * m + 3
  have hp_ne : p ≠ 0 := by omega
  have hq_pos : 0 < q := by
    have : 34 * q = (34 * m + 10) ^ 2 + 2 := by dsimp only [q]; ring
    nlinarith [sq_nonneg (34 * m + 10)]
  have hn_eq : consecTripleN p 0 0 = (2 * p ^ 2 + 1) ^ 2 := by
    simp only [consecTripleN, consecTripleX, consecTripleY]; ring
  have h2p2_eq : 2 * p ^ 2 + 1 = 17 * q := by
    dsimp only [p, q]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine isSumTwoNonzeroSq_of_ne_zero (x := 2 * p ^ 2) (y := 2 * p) ?_ ?_ ?_
    · exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hp_ne)
    · exact mul_ne_zero two_ne_zero hp_ne
    · rw [hn_eq]; ring
  · refine isSumTwoNonzeroSq_of_pos (x := 15 * q) (y := 8 * q) (by positivity) (by positivity) ?_
    rw [hn_eq, h2p2_eq]; ring
  · refine isSumTwoNonzeroSq_of_pos (x := 2 * p ^ 2 + 1) (y := 1) ?_ one_pos ?_
    · rw [h2p2_eq]; positivity
    · rw [hn_eq]; ring

/-- Identity `\eqref{identsectriple}`: `(2r(r - 1))^2 + 2 = (2r^2 - 2r - 1)^2 + (2r - 1)^2`. -/
theorem consecTriple_plus_two_identity (r : ℤ) :
    (2 * r * (r - 1)) ^ 2 + 2 = (2 * r ^ 2 - 2 * r - 1) ^ 2 + (2 * r - 1) ^ 2 := by
  ring

/-- Second specialization of Theorem 2 (`p = 0, q = 0, r = (r₁^2 + r₂^2) * m`, lines 169–177):
when `r₁, r₂, m` are nonzero integers with `r₁^2 ≠ r₂^2`, all three consecutive integers
`n - 1`, `n`, `n + 1` are sums of two nonzero squares. -/
theorem three_consecutive_nonzero_family2 {r₁ r₂ m : ℤ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hdiff : r₁ ^ 2 ≠ r₂ ^ 2) (hm : m ≠ 0) :
    let n := consecTripleN 0 0 ((r₁ ^ 2 + r₂ ^ 2) * m)
    IsSumTwoNonzeroSq (n - 1) ∧ IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + 1) := by
  dsimp only
  set r : ℤ := (r₁ ^ 2 + r₂ ^ 2) * m
  have ha : 1 ≤ r₁ ^ 2 := by
    have : r₁ ≤ -1 ∨ 1 ≤ r₁ := by omega
    rcases this with h | h <;> nlinarith
  have hb : 1 ≤ r₂ ^ 2 := by
    have : r₂ ≤ -1 ∨ 1 ≤ r₂ := by omega
    rcases this with h | h <;> nlinarith
  have h1_or : r₁ ^ 2 ≠ 1 ∨ r₂ ^ 2 ≠ 1 := by
    by_cases h1 : r₁ ^ 2 = 1
    · right; intro h2; exact hdiff (h1.trans h2.symm)
    · left; exact h1
  have hr_ge : 5 ≤ r₁ ^ 2 + r₂ ^ 2 := by
    rcases h1_or with h1 | h2
    · have : 4 ≤ r₁ ^ 2 := by
        have hnot1 : r₁ ≠ 1 ∧ r₁ ≠ -1 := ⟨fun h => h1 (by rw [h]; norm_num),
          fun h => h1 (by rw [h]; norm_num)⟩
        have : r₁ ≤ -2 ∨ 2 ≤ r₁ := by omega
        rcases this with h | h <;> nlinarith
      linarith
    · have : 4 ≤ r₂ ^ 2 := by
        have hnot1 : r₂ ≠ 1 ∧ r₂ ≠ -1 := ⟨fun h => h2 (by rw [h]; norm_num),
          fun h => h2 (by rw [h]; norm_num)⟩
        have : r₂ ≤ -2 ∨ 2 ≤ r₂ := by omega
        rcases this with h | h <;> nlinarith
      linarith
  have hr_ne : r ≠ 0 := mul_ne_zero (by linarith) hm
  have hr_sub_ne : r - 1 ≠ 0 := by
    have : r ≤ -5 ∨ 5 ≤ r := by
      rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
      · left; nlinarith
      · right; nlinarith
    omega
  have hn_eq : consecTripleN 0 0 r = (2 * r * (r - 1)) ^ 2 + 1 := by
    simp only [consecTripleN, consecTripleX, consecTripleY]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine isSumTwoNonzeroSq_of_ne_zero
      (x := (r₁ ^ 2 - r₂ ^ 2) * (2 * m * (r - 1)))
      (y := (2 * r₁ * r₂) * (2 * m * (r - 1))) ?_ ?_ ?_
    · exact mul_ne_zero (sub_ne_zero.mpr hdiff)
        (mul_ne_zero (mul_ne_zero two_ne_zero hm) hr_sub_ne)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr₁) hr₂)
        (mul_ne_zero (mul_ne_zero two_ne_zero hm) hr_sub_ne)
    · rw [hn_eq]
      have : r = (r₁ ^ 2 + r₂ ^ 2) * m := rfl
      calc
        (2 * r * (r - 1)) ^ 2 + 1 - 1
          = (r₁ ^ 2 + r₂ ^ 2) ^ 2 * (2 * m * (r - 1)) ^ 2 := by
            conv_lhs => rw [this]
            ring
        _ = ((r₁ ^ 2 - r₂ ^ 2) * (2 * m * (r - 1))) ^ 2 +
              (2 * r₁ * r₂ * (2 * m * (r - 1))) ^ 2 := by ring
  · refine isSumTwoNonzeroSq_of_ne_zero (x := 2 * r * (r - 1)) (y := 1) ?_ one_ne_zero hn_eq
    exact mul_ne_zero (mul_ne_zero two_ne_zero hr_ne) hr_sub_ne
  · refine isSumTwoNonzeroSq_of_ne_zero (x := 2 * r ^ 2 - 2 * r - 1) (y := 2 * r - 1) ?_ ?_ ?_
    · intro h0
      have hsq3 : (2 * r - 1) ^ 2 = 3 := by linear_combination 2 * h0
      have hmod : (2 * r - 1) % 3 = 0 ∨ (2 * r - 1) % 3 = 1 ∨ (2 * r - 1) % 3 = 2 := by omega
      rcases hmod with h | h | h
      · obtain ⟨q, hq⟩ : ∃ q, 2 * r - 1 = 3 * q := ⟨(2 * r - 1) / 3, by omega⟩
        rw [hq] at hsq3; ring_nf at hsq3; omega
      · obtain ⟨q, hq⟩ : ∃ q, 2 * r - 1 = 3 * q + 1 := ⟨(2 * r - 1) / 3, by omega⟩
        rw [hq] at hsq3; ring_nf at hsq3; omega
      · obtain ⟨q, hq⟩ : ∃ q, 2 * r - 1 = 3 * q + 2 := ⟨(2 * r - 1) / 3, by omega⟩
        rw [hq] at hsq3; ring_nf at hsq3; omega
    · omega
    · rw [hn_eq]
      linarith [consecTriple_plus_two_identity r]

/-- Corollary of `three_consecutive_nonzero_family2` for `r = 5 * m` (`m ≠ 0`, line 177). -/
theorem three_consecutive_nonzero_family2_five {m : ℤ} (hm : m ≠ 0) :
    let n := consecTripleN 0 0 (5 * m)
    IsSumTwoNonzeroSq (n - 1) ∧ IsSumTwoNonzeroSq n ∧ IsSumTwoNonzeroSq (n + 1) := by
  have h := three_consecutive_nonzero_family2 (r₁ := 2) (r₂ := 1)
    (by decide) (by decide) (by decide) hm
  simpa [show ((2 : ℤ) ^ 2 + 1 ^ 2) * m = 5 * m by norm_num] using h

/-! ### Section 3.2: Four integers `n, n + 1, n + 2, n + 4` expressible as sums of two squares -/

/-- Two-parameter integer `x(m, r)` in Eq. `\eqref{solxuv}`. -/
def fourTermX (m r : ℤ) : ℤ :=
  (4 * m ^ 2 - 4 * m + 2) * r ^ 2 - (8 * m ^ 3 - 8 * m ^ 2 + 2) * r +
    4 * m * (m + 1) * (m - 1) ^ 2

/-- Two-parameter integer `u(m, r)` in Eq. `\eqref{solxuv}`. -/
def fourTermU (m r : ℤ) : ℤ :=
  4 * m * (m - 1) * r ^ 2 - (8 * m ^ 3 - 8 * m ^ 2 - 4 * m + 2) * r +
    4 * m ^ 4 - 4 * m ^ 3 - 6 * m ^ 2 + 4 * m + 1

/-- Two-parameter integer `v(m, r)` in Eq. `\eqref{solxuv}`. -/
def fourTermV (m r : ℤ) : ℤ :=
  (4 * m - 2) * r ^ 2 - (8 * m ^ 2 - 4 * m - 2) * r +
    4 * m ^ 3 - 2 * m ^ 2 - 4 * m + 1

/-- Two-parameter integer `n(m, r) = x(m, r)^2` in Theorem 3. -/
def fourTermN (m r : ℤ) : ℤ :=
  fourTermX m r ^ 2

theorem fourTermN_def (m r : ℤ) : fourTermN m r = fourTermX m r ^ 2 :=
  rfl

/-- Polynomial solution to Diophantine equation `\eqref{eqxuv}`: `x^2 + 2 = u^2 + v^2`. -/
theorem fourTermX_sq_add_two (m r : ℤ) :
    fourTermX m r ^ 2 + 2 = fourTermU m r ^ 2 + fourTermV m r ^ 2 := by
  simp only [fourTermX, fourTermU, fourTermV]
  ring

/-- Both `fourTermU m r` and `fourTermV m r` are always odd, hence never zero. -/
theorem fourTermU_ne_zero (m r : ℤ) : fourTermU m r ≠ 0 := by
  have hodd : fourTermU m r =
      2 * (2 * m * (m - 1) * r ^ 2 - (4 * m ^ 3 - 4 * m ^ 2 - 2 * m + 1) * r +
        2 * m ^ 4 - 2 * m ^ 3 - 3 * m ^ 2 + 2 * m) + 1 := by
    simp only [fourTermU]; ring
  omega

theorem fourTermV_ne_zero (m r : ℤ) : fourTermV m r ≠ 0 := by
  have hodd : fourTermV m r =
      2 * ((2 * m - 1) * r ^ 2 - (4 * m ^ 2 - 2 * m - 1) * r +
        2 * m ^ 3 - m ^ 2 - 2 * m) + 1 := by
    simp only [fourTermV]; ring
  omega

/-- If `5 ∣ m` and `5 ∣ r` with `(m, r) ≠ (0, 0)`, then `fourTermX m r ≠ 0`. -/
theorem fourTermX_ne_zero_of_five_dvd {m r : ℤ}
    (hm : 5 ∣ m) (hr : 5 ∣ r) (hmr : m ≠ 0 ∨ r ≠ 0) :
    fourTermX m r ≠ 0 := by
  intro hx0
  have heq : fourTermU m r ^ 2 + fourTermV m r ^ 2 = 2 := by
    have hid := fourTermX_sq_add_two m r
    rw [hx0] at hid
    linarith
  have hu_sq : fourTermU m r ^ 2 ≤ 2 := by
    linarith [sq_nonneg (fourTermV m r)]
  have hv_sq : fourTermV m r ^ 2 ≤ 2 := by
    linarith [sq_nonneg (fourTermU m r)]
  have hu_cases : fourTermU m r = 1 ∨ fourTermU m r = -1 := by
    set u := fourTermU m r
    have hne := fourTermU_ne_zero m r
    have hgt : ¬(2 ≤ u) := fun h => by nlinarith
    have hlt : ¬(u ≤ -2) := fun h => by nlinarith
    omega
  have hv_cases : fourTermV m r = 1 ∨ fourTermV m r = -1 := by
    set v := fourTermV m r
    have hne := fourTermV_ne_zero m r
    have hgt : ¬(2 ≤ v) := fun h => by nlinarith
    have hlt : ¬(v ≤ -2) := fun h => by nlinarith
    omega
  obtain ⟨m', rfl⟩ := hm
  obtain ⟨r', rfl⟩ := hr
  rcases hu_cases with hu1 | hum1 <;> rcases hv_cases with hv1 | hvm1
  · set M : ℤ := 5 * m'
    set R : ℤ := 5 * r'
    have hrel : 2 * ((R - M) * (M ^ 2 + (M - 1) ^ 2) + M * (M - 1)) = 0 := by
      calc
        2 * ((R - M) * (M ^ 2 + (M - 1) ^ 2) + M * (M - 1)) =
            M * (fourTermV M R - 1) -
              (2 * M - 1) * (M * fourTermV M R - fourTermU M R - (M - 1)) := by
          simp only [fourTermU, fourTermV]; ring
        _ = 0 := by rw [hu1, hv1]; ring
    have hrel0 : (R - M) * (M ^ 2 + (M - 1) ^ 2) = -(M * (M - 1)) := by omega
    have hR_eq_M : R = M := by
      by_contra hne_RM
      have hdiff_sq : 1 ≤ (R - M) ^ 2 := by
        have : R - M ≤ -1 ∨ 1 ≤ R - M := by omega
        rcases this with h | h <;> nlinarith
      have hsq_eq : (R - M) ^ 2 * (M ^ 2 + (M - 1) ^ 2) ^ 2 = (M * (M - 1)) ^ 2 := by
        calc
          (R - M) ^ 2 * (M ^ 2 + (M - 1) ^ 2) ^ 2 =
              ((R - M) * (M ^ 2 + (M - 1) ^ 2)) ^ 2 := by ring
          _ = (-(M * (M - 1))) ^ 2 := by rw [hrel0]
          _ = (M * (M - 1)) ^ 2 := by ring
      have hbase_pos : 1 ≤ M ^ 2 + (M - 1) ^ 2 := by
        have : M = 0 ∨ M ≤ -1 ∨ 1 ≤ M := by omega
        rcases this with h | h | h <;> nlinarith [sq_nonneg M, sq_nonneg (M - 1)]
      have hge1 : (M ^ 2 + (M - 1) ^ 2) ^ 2 ≤ (M * (M - 1)) ^ 2 := by
        nlinarith [sq_nonneg (M ^ 2 + (M - 1) ^ 2)]
      have hge2 : (M * (M - 1)) ^ 2 < (M ^ 2 + (M - 1) ^ 2) ^ 2 := by
        have hdiff : (M ^ 2 + (M - 1) ^ 2) ^ 2 - (M * (M - 1)) ^ 2 =
            M ^ 4 + M ^ 2 * (M - 1) ^ 2 + (M - 1) ^ 4 := by ring
        have hq_pos : 1 ≤ M ^ 4 + (M - 1) ^ 4 := by
          have : M = 0 ∨ M ≤ -1 ∨ 1 ≤ M := by omega
          rcases this with h | h | h <;> nlinarith [sq_nonneg M, sq_nonneg (M - 1),
            sq_nonneg (M ^ 2), sq_nonneg ((M - 1) ^ 2)]
        have hmid_nonneg : 0 ≤ M ^ 2 * (M - 1) ^ 2 := by positivity
        linarith
      linarith
    have hM_mul : M * (M - 1) = 0 := by
      rw [hR_eq_M] at hrel0
      linarith
    rcases mul_eq_zero.mp hM_mul with hM0 | hM1
    · dsimp only [M, R] at hM0 hR_eq_M
      omega
    · dsimp only [M] at hM1
      omega
  · simp only [fourTermV] at hvm1
    ring_nf at hvm1
    omega
  · simp only [fourTermU] at hum1
    ring_nf at hum1
    omega
  · simp only [fourTermU] at hum1
    ring_nf at hum1
    omega

/-- **Theorem 3 (first part)** (`\label{Thmn124}`, Section 3.2): For arbitrary integer parameters
`m` and `r`, the four integers `n`, `n + 1`, `n + 2`, and `n + 4` given by `n = fourTermN m r`
are all expressible as sums of two squares. -/
theorem thm3_four_term (m r : ℤ) :
    IsSumTwoSq (fourTermN m r) ∧
      IsSumTwoSq (fourTermN m r + 1) ∧
      IsSumTwoSq (fourTermN m r + 2) ∧
      IsSumTwoSq (fourTermN m r + 4) := by
  refine ⟨⟨fourTermX m r, 0, by simp [fourTermN]⟩,
    ⟨fourTermX m r, 1, by simp [fourTermN]⟩,
    ⟨fourTermU m r, fourTermV m r, by rw [fourTermN]; exact fourTermX_sq_add_two m r⟩,
    ⟨fourTermX m r, 2, by simp only [fourTermN]; ring⟩⟩

/-- **Theorem 3 (second part)** (`\label{Thmn124}`, Section 3.2): When `m` and `r` are multiples
of `5` (not both zero), all four integers `n`, `n + 1`, `n + 2`, and `n + 4` are expressible as
sums of squares of two nonzero integers. -/
theorem thm3_four_term_nonzero {m r : ℤ}
    (hm : 5 ∣ m) (hr : 5 ∣ r) (hmr : m ≠ 0 ∨ r ≠ 0) :
    IsSumTwoNonzeroSq (fourTermN m r) ∧
      IsSumTwoNonzeroSq (fourTermN m r + 1) ∧
      IsSumTwoNonzeroSq (fourTermN m r + 2) ∧
      IsSumTwoNonzeroSq (fourTermN m r + 4) := by
  have hx_ne : fourTermX m r ≠ 0 := fourTermX_ne_zero_of_five_dvd hm hr hmr
  have hx_five : 5 ∣ fourTermX m r := by
    obtain ⟨m', rfl⟩ := hm
    obtain ⟨r', rfl⟩ := hr
    refine ⟨500 * m' ^ 2 * r' ^ 2 - 100 * m' * r' ^ 2 + 10 * r' ^ 2 -
      1000 * m' ^ 3 * r' + 200 * m' ^ 2 * r' - 2 * r' +
      500 * m' ^ 4 - 100 * m' ^ 3 - 20 * m' ^ 2 + 4 * m', ?_⟩
    simp only [fourTermX]; ring
  obtain ⟨z, hz⟩ := hx_five
  have hz_ne : z ≠ 0 := by intro hz0; rw [hz0, mul_zero] at hz; exact hx_ne hz
  refine ⟨isSumTwoNonzeroSq_of_ne_zero (x := 3 * z) (y := 4 * z)
      (mul_ne_zero (by decide) hz_ne) (mul_ne_zero (by decide) hz_ne) ?_,
    isSumTwoNonzeroSq_of_ne_zero (x := fourTermX m r) (y := 1) hx_ne one_ne_zero
      (by simp [fourTermN]),
    isSumTwoNonzeroSq_of_ne_zero (x := fourTermU m r) (y := fourTermV m r)
      (fourTermU_ne_zero m r) (fourTermV_ne_zero m r)
      (by rw [fourTermN]; exact fourTermX_sq_add_two m r),
    isSumTwoNonzeroSq_of_ne_zero (x := fourTermX m r) (y := 2) hx_ne two_ne_zero
      (by simp only [fourTermN]; ring)⟩
  rw [fourTermN, hz]
  ring

/-- Generalization remarked after Theorem 3 (line 221): if `m` and `r` are multiples of any
integer `c = a^2 + b^2` (`a, b ≠ 0`, `a^2 ≠ b^2`, `fourTermX m r ≠ 0`), all four integers
`n`, `n + 1`, `n + 2`, and `n + 4` are sums of two nonzero squares. -/
theorem thm3_four_term_nonzero_general {a b m r : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hdiff : a ^ 2 ≠ b ^ 2)
    (hm : a ^ 2 + b ^ 2 ∣ m) (hr : a ^ 2 + b ^ 2 ∣ r)
    (hx_ne : fourTermX m r ≠ 0) :
    IsSumTwoNonzeroSq (fourTermN m r) ∧
      IsSumTwoNonzeroSq (fourTermN m r + 1) ∧
      IsSumTwoNonzeroSq (fourTermN m r + 2) ∧
      IsSumTwoNonzeroSq (fourTermN m r + 4) := by
  have hc_dvd_x : a ^ 2 + b ^ 2 ∣ fourTermX m r := by
    obtain ⟨m', rfl⟩ := hm
    obtain ⟨r', rfl⟩ := hr
    set c : ℤ := a ^ 2 + b ^ 2
    refine ⟨(4 * (c * m') ^ 2 - 4 * (c * m') + 2) * c * r' ^ 2 -
      (8 * (c * m') ^ 3 - 8 * (c * m') ^ 2 + 2) * r' +
      4 * m' * (c * m' + 1) * (c * m' - 1) ^ 2, ?_⟩
    simp only [fourTermX]; ring
  obtain ⟨z, hz⟩ := hc_dvd_x
  have hz_ne : z ≠ 0 := by intro hz0; rw [hz0, mul_zero] at hz; exact hx_ne hz
  have h1 : IsSumTwoNonzeroSq (fourTermN m r) := by
    refine isSumTwoNonzeroSq_of_ne_zero
      (x := (a ^ 2 - b ^ 2) * z) (y := 2 * a * b * z)
      (mul_ne_zero (sub_ne_zero.mpr hdiff) hz_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) hz_ne) ?_
    rw [fourTermN, hz]
    ring
  exact ⟨h1,
    isSumTwoNonzeroSq_of_ne_zero hx_ne one_ne_zero (by simp [fourTermN]),
    isSumTwoNonzeroSq_of_ne_zero (fourTermU_ne_zero m r) (fourTermV_ne_zero m r)
      (by rw [fourTermN]; exact fourTermX_sq_add_two m r),
    isSumTwoNonzeroSq_of_ne_zero hx_ne two_ne_zero (by simp only [fourTermN]; ring)⟩

end Papers.arxiv_2310_13317
