module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.Analysis.QCalculus.Summation

/-!
# $q$-Series Helpers, Stationary Distributions, and Euler Coefficients

Reusable $q$-series helpers, infinite product constants, stationary probability distributions,
and Euler expansion coefficients for the Markov chains arising from coranks of random matrices
over finite fields.

## Main declarations

* Finite and infinite $q$-Euler products: `etaFin`, `etaInf`, `thetaM`, `alphaQ`, `betaQ`,
  with positivity, monotonicity, normalization bounds, and `1 / 4 < etaInf 2`.
* Stationary distributions and exact `HasSum ... 1` normalizations:
  `piUniform`, `piSym`, `piAlt`, `piAltEven`, `piHer`.
* Euler $q$-series coefficients and vanishing identities at powers of $q$ and $-q$:
  `eulerB`, `eulerBAlt`.

## Source correspondence

* `Error_term.tex`:
  - Section 1.1, Section 1.3, Section 3 (lines 576--588), and Section 4.1 (lines 745--748):
    `etaFin`, `etaInf`, `thetaM`, `piUniform`, `hasSum_piUniform`.
  - Section 3 (lines 635--668): `eulerB`, `hasSum_eulerB_one`, `hasSum_eulerB_mul_pow`.
  - Section 4.1 (`rmk:comparetoFG15`, lines 812--826): `etaInf_two_gt_quarter`.
  - Section 4.3 (lines 955--958): `alphaQ`, `piSym`, `hasSum_piSym`.
  - Section 4.4 (lines 1098--1101): `piAlt`, `piAltEven`, `hasSum_piAlt`, `hasSum_piAltEven`.
  - Section 4.5 (lines 1209--1248): `betaQ`, `piHer`, `hasSum_piHer`, `eulerBAlt`,
    `hasSum_eulerBAlt_one`, `hasSum_eulerBAlt_mul_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02232

/-! ### Private real-analytic and combinatorial helpers -/

section Helpers

private lemma norm_inv_lt_one_of_one_lt_abs {x : ℝ} (hx : 1 < |x|) : ‖x⁻¹‖ < 1 := by
  rw [Real.norm_eq_abs, abs_inv]; exact inv_lt_one_of_one_lt₀ hx

private lemma norm_inv_lt_one {q : ℝ} (hq : 1 < q) : ‖q⁻¹‖ < 1 :=
  norm_inv_lt_one_of_one_lt_abs (by rwa [abs_of_pos (zero_lt_one.trans hq)])

private lemma norm_inv_sq_lt_one {q : ℝ} (hq : 1 < q) : ‖q⁻¹ ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_inv_lt_one hq) two_ne_zero

private lemma qPochhammer_nonneg {a r : ℝ} (ha : a ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k : ℕ) : 0 ≤ TauCeti.qPochhammer a r k := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ?_
  rcases le_or_gt 0 a with ha0 | ha0
  · exact (mul_le_of_le_one_right ha0 (pow_le_one₀ hr0 hr1)).trans ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hr0 i)).trans zero_le_one

private lemma qPochhammer_antitone {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : Antitone (TauCeti.qPochhammer a r) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [TauCeti.qPochhammer_succ]
  exact mul_le_of_le_one_right (qPochhammer_nonneg ha1 hr0 hr1 k)
    (sub_le_self 1 (mul_nonneg ha0 (pow_nonneg hr0 k)))

private lemma qPochhammerInf_pos {a r : ℝ} (ha : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf a r := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hge : 0 ≤ TauCeti.qPochhammerInf a r :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hrnorm a)
      (Filter.Eventually.of_forall fun k ↦ (TauCeti.qPochhammer_pos ha hr0 hr1.le k).le)
  have hne : TauCeti.qPochhammerInf a r ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hrnorm fun k hk ↦ ?_
    have hlt : a * r ^ k < 1 := by
      rcases le_or_gt 0 a with ha0 | ha0
      · exact (mul_le_of_le_one_right ha0 (pow_le_one₀ hr0 hr1.le)).trans_lt ha
      · exact (mul_nonpos_of_nonpos_of_nonneg ha0.le (pow_nonneg hr0 k)).trans_lt zero_lt_one
    linarith
  exact lt_of_le_of_ne hge hne.symm

private lemma qPochhammerInf_le_qPochhammer {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (k : ℕ) : TauCeti.qPochhammerInf a r ≤ TauCeti.qPochhammer a r k := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  refine le_of_tendsto (TauCeti.tendsto_qPochhammer hrnorm a) ?_
  rw [Filter.eventually_atTop]
  exact ⟨k, fun n hn ↦ qPochhammer_antitone ha0 ha1 hr0 hr1.le hn⟩

private lemma one_lt_qPochhammerInf_neg {a r : ℝ} (ha : 0 < a) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 < TauCeti.qPochhammerInf (-a) r := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have h1 : 1 + a ≤ TauCeti.qPochhammerInf (-a) r := by
    have ht : Filter.Tendsto (fun n ↦ TauCeti.qPochhammer (-a) r (n + 1))
        Filter.atTop (nhds (TauCeti.qPochhammerInf (-a) r)) :=
      (TauCeti.tendsto_qPochhammer hrnorm (-a)).comp (Filter.tendsto_add_atTop_nat 1)
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [TauCeti.qPochhammer_succ_left, sub_neg_eq_add]
    refine le_mul_of_one_le_right (by linarith) ?_
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x) (fun _ _ ha hb ↦ by nlinarith) le_rfl
      fun k _ ↦ by simp only [neg_mul, sub_neg_eq_add]; exact le_add_of_nonneg_right (by positivity)
  linarith

private lemma prod_one_sub_le_one {n : ℕ} {f : ℕ → ℝ} (hf0 : ∀ j, 0 ≤ f j)
    (hf1 : ∀ j, f j ≤ 1) : ∏ j ∈ Finset.range n, (1 - f j) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hf1 n))).trans
      (by rw [one_mul]; exact sub_le_self 1 (hf0 n))

private lemma one_sub_sum_le_prod_one_sub {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hu1 : ∀ k, u k ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ Finset.range n, u k ≤ ∏ k ∈ Finset.range n, (1 - u k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ k ∈ Finset.range n, u k := Finset.sum_nonneg fun k _ ↦ hu0 k
    have hmul : (1 - ∑ k ∈ Finset.range n, u k) * (1 - u n) ≤
        (∏ k ∈ Finset.range n, (1 - u k)) * (1 - u n) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hu1 n))
    nlinarith [mul_nonneg hS (hu0 n)]

private lemma choose_two_add_eq_div_two (k : ℕ) : k.choose 2 + k = k * (k + 1) / 2 := by
  rw [Nat.choose_two_right]
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    obtain ⟨m, hm⟩ := (Nat.mul_comm _ _ ▸ (Nat.even_mul_succ_self k).two_dvd : 2 ∣ (k + 1) * k)
    rw [hm, Nat.mul_div_cancel_left _ two_pos,
      show (k + 1) * (k + 1 + 1) = 2 * (m + (k + 1)) by linarith,
      Nat.mul_div_cancel_left _ two_pos]

private lemma choose_two_two_mul (j : ℕ) : (2 * j).choose 2 = 2 * j ^ 2 - j := by
  rw [Nat.choose_two_right]
  cases j with
  | zero => simp
  | succ j =>
    have h : 2 * (j + 1) * (2 * (j + 1) - 1) = 2 * (2 * (j + 1) ^ 2 - (j + 1)) := by
      have hj1 : j + 1 ≤ 2 * (j + 1) ^ 2 := by nlinarith
      zify [hj1, show 1 ≤ 2 * (j + 1) by omega]; ring
    rw [h, Nat.mul_div_cancel_left _ two_pos]

private lemma choose_two_two_mul_add_one (j : ℕ) : (2 * j + 1).choose 2 = 2 * j ^ 2 + j := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel,
    show (2 * j + 1) * (2 * j) = 2 * (2 * j ^ 2 + j) by ring,
    Nat.mul_div_cancel_left _ two_pos]

private lemma two_mul_choose_two_add (j : ℕ) : 2 * j.choose 2 + j = j ^ 2 := by
  rw [Nat.choose_two_right]
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.add_sub_cancel]
    obtain ⟨m, hm⟩ := (Nat.mul_comm _ _ ▸ (Nat.even_mul_succ_self j).two_dvd : 2 ∣ (j + 1) * j)
    rw [hm, Nat.mul_div_cancel_left _ two_pos]; nlinarith

private lemma prod_pow_sub_one {x : ℝ} (hx : x ≠ 0) (k : ℕ) :
    ∏ j ∈ Finset.range k, (x ^ (j + 1) - 1) =
      x ^ (k.choose 2 + k) * TauCeti.qPochhammer x⁻¹ x⁻¹ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, TauCeti.qPochhammer_succ, Nat.choose_succ_succ' k 1,
      Nat.choose_one_right, show k + k.choose (1 + 1) + (k + 1) = (k.choose 2 + k) + (k + 1) by
        rw [show (1 + 1 : ℕ) = 2 from rfl]; omega, pow_add x (k.choose 2 + k) (k + 1)]
    have hxk : x ^ (k + 1) * (1 - x⁻¹ * x⁻¹ ^ k) = x ^ (k + 1) - 1 := by
      rw [← pow_succ', inv_pow, mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero _ hx)]
    calc (x ^ (k.choose 2 + k) * TauCeti.qPochhammer x⁻¹ x⁻¹ k) * (x ^ (k + 1) - 1)
        = (x ^ (k.choose 2 + k) * TauCeti.qPochhammer x⁻¹ x⁻¹ k) *
            (x ^ (k + 1) * (1 - x⁻¹ * x⁻¹ ^ k)) := by rw [hxk]
      _ = _ := by ring

private lemma hasSum_durfee_real {r z : ℝ} (hr : ‖r‖ < 1)
    (hz : TauCeti.qPochhammerInf z r ≠ 0) :
    HasSum
      (fun k : ℕ ↦ r ^ (k * (k - 1)) * z ^ k /
        (TauCeti.qPochhammer r r k * TauCeti.qPochhammer z r k))
      (1 / TauCeti.qPochhammerInf z r) := by
  have hs : Summable fun k : ℕ ↦
      (r ^ (k * (k - 1)) * z ^ k * TauCeti.qPochhammerInf (z * r ^ k) r /
        TauCeti.qPochhammer r r k) / TauCeti.qPochhammerInf z r :=
    (QCalculus.summable_norm_durfee_mul_qPochhammerInf hr z).of_norm.div_const _
  have hsum : HasSum (fun k : ℕ ↦
      r ^ (k * (k - 1)) * z ^ k / (TauCeti.qPochhammer r r k * TauCeti.qPochhammer z r k))
      (∑' k : ℕ, r ^ (k * (k - 1)) * z ^ k /
        (TauCeti.qPochhammer r r k * TauCeti.qPochhammer z r k)) := by
    refine (hs.congr fun k ↦ ?_).hasSum
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hr z k
    have hne : TauCeti.qPochhammerInf (z * r ^ k) r ≠ 0 := right_ne_zero_of_mul (hfac ▸ hz)
    rw [hfac]; field_simp [hne]
  rwa [QCalculus.tsum_durfee hr hz] at hsum

end Helpers

/-! ### Finite and infinite $q$-Euler products and auxiliary constants -/

section EulerProducts

/-- The finite $q$-Euler product $\eta_k(q) = \prod_{i=1}^k (1 - q^{-i})$. -/
@[expose] noncomputable def etaFin (k : ℕ) (q : ℝ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 - q ^ (-(i + 1 : ℤ)))

theorem etaFin_def (k : ℕ) (q : ℝ) :
    etaFin k q = ∏ i ∈ Finset.range k, (1 - q ^ (-(i + 1 : ℤ))) := rfl

/-- Bridge expressing `etaFin k q` as `TauCeti.qPochhammer q⁻¹ q⁻¹ k`. -/
theorem etaFin_eq_qPochhammer (k : ℕ) (q : ℝ) :
    etaFin k q = TauCeti.qPochhammer q⁻¹ q⁻¹ k := by
  rw [etaFin_def, TauCeti.qPochhammer_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]; congr 2

@[simp, grind =]
theorem etaFin_zero (q : ℝ) : etaFin 0 q = 1 := by simp [etaFin_def]

/-- Rightward recurrence $\eta_{k+1}(q) = \eta_k(q) (1 - q^{-(k+1)})$. -/
theorem etaFin_succ (k : ℕ) (q : ℝ) :
    etaFin (k + 1) q = etaFin k q * (1 - q ^ (-(k + 1 : ℤ))) := by
  rw [etaFin_def, etaFin_def, Finset.prod_range_succ]

@[simp, grind =]
theorem etaFin_one (q : ℝ) : etaFin 1 q = 1 - q⁻¹ := by simp [etaFin_eq_qPochhammer]

/-- Additive splitting $\eta_{m+n}(q) = \eta_m(q) \prod_{j=0}^{n-1} (1 - q^{-m-(j+1)})$. -/
theorem etaFin_add (q : ℝ) (m n : ℕ) :
    etaFin (m + n) q =
      etaFin m q * ∏ j ∈ Finset.range n, (1 - q ^ (-(m : ℝ) - ((j + 1 : ℕ) : ℝ))) := by
  rw [etaFin_def, etaFin_def, Finset.prod_range_add]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_intCast]; congr 2; push_cast; ring

theorem etaFin_pos {q : ℝ} (hq : 1 < q) (k : ℕ) : 0 < etaFin k q := by
  rw [etaFin_eq_qPochhammer]
  exact TauCeti.qPochhammer_pos (inv_lt_one_of_one_lt₀ hq) (by positivity)
    (inv_le_one_of_one_le₀ hq.le) k

theorem etaFin_ne_zero {q : ℝ} (hq : 1 < q) (k : ℕ) : etaFin k q ≠ 0 := (etaFin_pos hq k).ne'

theorem etaFin_antitone {q : ℝ} (hq : 1 < q) : Antitone (fun k ↦ etaFin k q) := by
  intro m n hmn; dsimp only; rw [etaFin_eq_qPochhammer, etaFin_eq_qPochhammer]
  exact qPochhammer_antitone (by positivity) (inv_le_one_of_one_le₀ hq.le)
    (by positivity) (inv_le_one_of_one_le₀ hq.le) hmn

theorem etaFin_strictAnti {q : ℝ} (hq : 1 < q) : StrictAnti (fun k ↦ etaFin k q) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    rw [etaFin_succ]
    exact mul_lt_of_lt_one_right (etaFin_pos hq k)
      (sub_lt_self 1 (zpow_pos (zero_lt_one.trans hq) _))

theorem etaFin_le_one {q : ℝ} (hq : 1 < q) (k : ℕ) : etaFin k q ≤ 1 :=
  (etaFin_antitone hq (Nat.zero_le k)).trans_eq (etaFin_zero q)

/-- The infinite $q$-Euler product $\eta_\infty(q) = (q^{-1}; q^{-1})_\infty$. -/
@[expose] noncomputable def etaInf (q : ℝ) : ℝ := TauCeti.qPochhammerInf q⁻¹ q⁻¹

theorem etaInf_def (q : ℝ) : etaInf q = TauCeti.qPochhammerInf q⁻¹ q⁻¹ := rfl

theorem tendsto_etaFin {q : ℝ} (hq : 1 < q) :
    Filter.Tendsto (fun k ↦ etaFin k q) Filter.atTop (nhds (etaInf q)) := by
  simp_rw [etaFin_eq_qPochhammer]; exact TauCeti.tendsto_qPochhammer (norm_inv_lt_one hq) q⁻¹

theorem etaInf_pos {q : ℝ} (hq : 1 < q) : 0 < etaInf q :=
  qPochhammerInf_pos (inv_lt_one_of_one_lt₀ hq) (by positivity) (inv_lt_one_of_one_lt₀ hq)

theorem etaInf_ne_zero {q : ℝ} (hq : 1 < q) : etaInf q ≠ 0 := (etaInf_pos hq).ne'

theorem etaInf_le_etaFin {q : ℝ} (hq : 1 < q) (k : ℕ) : etaInf q ≤ etaFin k q := by
  rw [etaInf_def, etaFin_eq_qPochhammer]
  exact qPochhammerInf_le_qPochhammer (by positivity) (inv_le_one_of_one_le₀ hq.le)
    (by positivity) (inv_lt_one_of_one_lt₀ hq) k

theorem etaInf_lt_etaFin {q : ℝ} (hq : 1 < q) (k : ℕ) : etaInf q < etaFin k q :=
  (etaInf_le_etaFin hq (k + 1)).trans_lt (etaFin_strictAnti hq (Nat.lt_succ_self k))

theorem etaInf_lt_one {q : ℝ} (hq : 1 < q) : etaInf q < 1 :=
  (etaInf_lt_etaFin hq 0).trans_eq (etaFin_zero q)

theorem etaInf_le_one {q : ℝ} (hq : 1 < q) : etaInf q ≤ 1 := (etaInf_lt_one hq).le

/-- Monotonicity of $\eta_\infty(q)$ in $q$ for $1 < q_1 \le q_2$. -/
theorem etaInf_le_etaInf_of_le {q₁ q₂ : ℝ} (hq₁ : 1 < q₁) (hq : q₁ ≤ q₂) :
    etaInf q₁ ≤ etaInf q₂ := by
  have hq₂ : 1 < q₂ := hq₁.trans_le hq
  refine le_of_tendsto_of_tendsto (tendsto_etaFin hq₁) (tendsto_etaFin hq₂)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [etaFin_eq_qPochhammer, etaFin_eq_qPochhammer, TauCeti.qPochhammer_def,
    TauCeti.qPochhammer_def]
  refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · rw [sub_nonneg, ← pow_succ']
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hq₁.le)
  · rw [sub_le_sub_iff_left, ← pow_succ', ← pow_succ']
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (zero_lt_one.trans hq₁) hq) _

/-- Elementary lower bound $1 / 4 < \eta_\infty(2)$
(via $(3/8) \cdot (3/4) = 9/32 \le \eta_\infty(2)$). -/
theorem etaInf_two_gt_quarter : (1 / 4 : ℝ) < etaInf 2 := by
  have h2 : ‖(2 : ℝ)⁻¹‖ < 1 := norm_inv_lt_one one_lt_two
  have hsplit : etaInf 2 =
      TauCeti.qPochhammer (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ 2 *
        TauCeti.qPochhammerInf (1 / 8 : ℝ) (2 : ℝ)⁻¹ := by
    rw [etaInf_def, TauCeti.qPochhammerInf_eq_qPochhammer_mul h2 (2 : ℝ)⁻¹ 2]; norm_num
  have hpref : TauCeti.qPochhammer (2 : ℝ)⁻¹ (2 : ℝ)⁻¹ 2 = 3 / 8 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  have htail : (3 / 4 : ℝ) ≤ TauCeti.qPochhammerInf (1 / 8 : ℝ) (2 : ℝ)⁻¹ := by
    refine ge_of_tendsto (TauCeti.tendsto_qPochhammer h2 (1 / 8 : ℝ))
      (Filter.Eventually.of_forall fun n ↦ ?_)
    let u : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3)
    have hsum_le : ∑ k ∈ Finset.range n, u k ≤ 1 / 4 := by
      have hs : Summable u := by
        simpa only [u, pow_add] using
          (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
            ((1 / 2 : ℝ) ^ 3)
      have hts : ∑' k : ℕ, u k = 1 / 4 := by
        have hg := tsum_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
        simp only [u, pow_add, tsum_mul_right, hg]; norm_num
      exact (hs.sum_le_tsum (Finset.range n) fun k _ ↦ by positivity).trans_eq hts
    have hprod := one_sub_sum_le_prod_one_sub (u := u) (fun _ ↦ by positivity)
      (fun _ ↦ pow_le_one₀ (by positivity) (by norm_num)) n
    have hqp : ∏ k ∈ Finset.range n, (1 - u k) = TauCeti.qPochhammer (1 / 8 : ℝ) (2 : ℝ)⁻¹ n := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp only [u, one_div, pow_add]; ring
    linarith
  rw [hsplit, hpref]; linarith

/-- The normalizing constant $\theta_m(q) = (q^{-m - 1}; q^{-1})_\infty$. -/
@[expose] noncomputable def thetaM (q m : ℝ) : ℝ := TauCeti.qPochhammerInf (q ^ (-m - 1)) q⁻¹

theorem thetaM_def (q m : ℝ) : thetaM q m = TauCeti.qPochhammerInf (q ^ (-m - 1)) q⁻¹ := rfl

theorem thetaM_pos {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : 0 < thetaM q m := by
  rw [thetaM_def]
  refine qPochhammerInf_pos ?_ (by positivity) (inv_lt_one_of_one_lt₀ hq)
  exact (Real.rpow_lt_rpow_of_exponent_lt hq (by linarith : -m - 1 < 0)).trans_eq (Real.rpow_zero q)

theorem thetaM_ne_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : thetaM q m ≠ 0 :=
  (thetaM_pos hq hm).ne'

theorem thetaM_le_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : thetaM q m ≤ 1 := by
  have ha0 : 0 ≤ q ^ (-m - 1) := (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _).le
  have ha1 : q ^ (-m - 1) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith : -m - 1 ≤ 0)).trans_eq (Real.rpow_zero q)
  rw [thetaM_def]
  simpa only [TauCeti.qPochhammer_zero] using
    qPochhammerInf_le_qPochhammer ha0 ha1 (by positivity) (inv_lt_one_of_one_lt₀ hq) 0

/-- For a natural number $m : \mathbb{N}$, $\theta_m(q) = \eta_\infty(q) / \eta_m(q)$. -/
theorem thetaM_natCast {q : ℝ} (hq : 1 < q) (m : ℕ) :
    thetaM q (m : ℝ) = etaInf q / etaFin m q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_inv_lt_one hq) q⁻¹ m
  have harg : q⁻¹ * (q⁻¹) ^ m = q ^ (-(m : ℝ) - 1) := by
    rw [← pow_succ', inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le]
    congr 1; push_cast; ring
  rw [harg, ← etaInf_def, ← etaFin_eq_qPochhammer, ← thetaM_def] at hfac
  exact eq_div_of_mul_eq (etaFin_ne_zero hq m) (by linarith)

/-- The odd-index product $\alpha(q) = (q^{-1}; q^{-2})_\infty$. -/
@[expose] noncomputable def alphaQ (q : ℝ) : ℝ := TauCeti.qPochhammerInf q⁻¹ (q⁻¹ ^ 2)

theorem alphaQ_def (q : ℝ) : alphaQ q = TauCeti.qPochhammerInf q⁻¹ (q⁻¹ ^ 2) := rfl

theorem alphaQ_pos {q : ℝ} (hq : 1 < q) : 0 < alphaQ q :=
  qPochhammerInf_pos (inv_lt_one_of_one_lt₀ hq) (by positivity)
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero)

theorem alphaQ_ne_zero {q : ℝ} (hq : 1 < q) : alphaQ q ≠ 0 := (alphaQ_pos hq).ne'

theorem alphaQ_lt_one {q : ℝ} (hq : 1 < q) : alphaQ q < 1 := by
  have h1 := qPochhammerInf_le_qPochhammer (by positivity) (inv_le_one_of_one_le₀ hq.le)
    (by positivity) (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero) 1
  rw [TauCeti.qPochhammer_one, ← alphaQ_def] at h1
  exact h1.trans_lt (sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans hq)))

/-- Euler's partition identity: $\alpha(q) = (-q^{-1}; q^{-1})_\infty^{-1}$ for $1 < q$. -/
theorem alphaQ_eq_inv_qPochhammerInf_neg {q : ℝ} (hq : 1 < q) :
    alphaQ q = (TauCeti.qPochhammerInf (-q⁻¹) q⁻¹)⁻¹ := by
  rw [QCalculus.qPochhammerInf_neg_eq_inv_odd (norm_inv_lt_one hq), inv_inv, alphaQ_def]

theorem qPochhammerInf_neg_eq_inv_alphaQ {q : ℝ} (hq : 1 < q) :
    TauCeti.qPochhammerInf (-q⁻¹) q⁻¹ = (alphaQ q)⁻¹ :=
  QCalculus.qPochhammerInf_neg_eq_inv_odd (norm_inv_lt_one hq)

/-- The Hermitian product $\beta(q) = (-q^{-1}; q^{-2})_\infty^{-1}$. -/
@[expose] noncomputable def betaQ (q : ℝ) : ℝ := (TauCeti.qPochhammerInf (-q⁻¹) (q⁻¹ ^ 2))⁻¹

theorem betaQ_def (q : ℝ) : betaQ q = (TauCeti.qPochhammerInf (-q⁻¹) (q⁻¹ ^ 2))⁻¹ := rfl

theorem betaQ_pos {q : ℝ} (hq : 1 < q) : 0 < betaQ q := by
  rw [betaQ_def, inv_pos]
  exact qPochhammerInf_pos (by linarith [inv_pos.mpr (zero_lt_one.trans hq)]) (by positivity)
    (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero)

theorem betaQ_ne_zero {q : ℝ} (hq : 1 < q) : betaQ q ≠ 0 := (betaQ_pos hq).ne'

theorem betaQ_lt_one {q : ℝ} (hq : 1 < q) : betaQ q < 1 := by
  rw [betaQ_def]
  exact inv_lt_one_of_one_lt₀ <|
    one_lt_qPochhammerInf_neg (inv_pos.mpr (zero_lt_one.trans hq)) (by positivity)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero)

end EulerProducts

/-! ### Stationary distributions and exact `HasSum ... 1` normalizations -/

section StationaryDistributions

/-- Stationary distribution $\pi_m$ for the uniform random matrix Markov chain. -/
@[expose] noncomputable def piUniform (q m : ℝ) (i : ℕ) : ℝ :=
  thetaM q m /
    (q ^ ((i : ℝ) * ((i : ℝ) + m)) * etaFin i q *
      ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))))

theorem piUniform_def (q m : ℝ) (i : ℕ) :
    piUniform q m i =
      thetaM q m /
        (q ^ ((i : ℝ) * ((i : ℝ) + m)) * etaFin i q *
          ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ)))) := rfl

@[simp, grind =]
theorem piUniform_zero (q m : ℝ) : piUniform q m 0 = thetaM q m := by simp [piUniform_def]

/-- For $m : \mathbb{N}$, $\pi_m(i) = \eta_\infty(q) / (q^{i(i+m)} \eta_i(q) \eta_{i+m}(q))$. -/
theorem piUniform_natCast {q : ℝ} (hq : 1 < q) (m i : ℕ) :
    piUniform q (m : ℝ) i =
      etaInf q / (q ^ (i * (i + m)) * etaFin i q * etaFin (i + m) q) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  rw [piUniform_def, thetaM_natCast hq m, add_comm i m, etaFin_add q m i]
  have hpow : q ^ ((i : ℝ) * ((i : ℝ) + (m : ℝ))) = q ^ (i * (m + i)) := by
    rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  rw [hpow]
  have hprod : ∏ j ∈ Finset.range i, (1 - q ^ (-(m : ℝ) - ((j + 1 : ℕ) : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (ne_of_gt ?_)
    have hexp : -(m : ℝ) - ((j + 1 : ℕ) : ℝ) < 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    exact (Real.rpow_lt_rpow_of_exponent_lt hq hexp).trans_eq (Real.rpow_zero q)
  field_simp [etaFin_ne_zero hq m, pow_ne_zero (i * (m + i)) hq0, etaFin_ne_zero hq i, hprod]

theorem piUniform_pos {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) : 0 < piUniform q m i := by
  rw [piUniform_def]
  refine div_pos (thetaM_pos hq hm)
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _) (etaFin_pos hq i)) ?_)
  refine Finset.prod_pos fun j _ ↦ sub_pos.mpr ?_
  have hexp : -m - ((j + 1 : ℕ) : ℝ) < 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  exact (Real.rpow_lt_rpow_of_exponent_lt hq hexp).trans_eq (Real.rpow_zero q)

theorem piUniform_ne_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    piUniform q m i ≠ 0 := (piUniform_pos hq hm i).ne'

/-- Lower asymptotic bound $\theta_m(q) / q^{i(i+m)} \le \pi_m(i)$ for $1 < q$ and $-1 < m$. -/
theorem le_piUniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    thetaM q m / q ^ ((i : ℝ) * ((i : ℝ) + m)) ≤ piUniform q m i := by
  rw [piUniform_def]
  have hqpow : 0 < q ^ ((i : ℝ) * ((i : ℝ) + m)) := Real.rpow_pos_of_pos (zero_lt_one.trans hq) _
  have hprod_pos : 0 < ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) :=
    Finset.prod_pos fun j _ ↦ sub_pos.mpr <|
      (Real.rpow_lt_rpow_of_exponent_lt hq
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).trans_eq (Real.rpow_zero q)
  have hprod_le : ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) ≤ 1 :=
    prod_one_sub_le_one (fun j ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _).le) fun j ↦
      (Real.rpow_le_rpow_of_exponent_le hq.le
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])).trans_eq (Real.rpow_zero q)
  have hden : q ^ ((i : ℝ) * ((i : ℝ) + m)) * etaFin i q *
      ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) ≤
      q ^ ((i : ℝ) * ((i : ℝ) + m)) :=
    (mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hqpow.le (etaFin_pos hq i).le)).trans
      (by rw [mul_one]; exact mul_le_of_le_one_right hqpow.le (etaFin_le_one hq i))
  exact div_le_div_of_nonneg_left (thetaM_pos hq hm).le
    (mul_pos (mul_pos hqpow (etaFin_pos hq i)) hprod_pos) hden

/-- Upper asymptotic bound $\pi_m(i) \le \eta_\infty(q)^{-1} / q^{i(i+m)}$ for $1 < q$ and
$-1 < m$. -/
theorem piUniform_le {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    piUniform q m i ≤ (etaInf q)⁻¹ / q ^ ((i : ℝ) * ((i : ℝ) + m)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqp : ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) =
      TauCeti.qPochhammer (q ^ (-m - 1)) q⁻¹ i := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]
    congr 2; push_cast; ring
  have hle_prod : thetaM q m ≤ ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) := by
    rw [hqp, thetaM_def]
    refine qPochhammerInf_le_qPochhammer (Real.rpow_pos_of_pos hq0 _).le ?_ (by positivity)
      (inv_lt_one_of_one_lt₀ hq) i
    exact (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)).trans_eq (Real.rpow_zero q)
  have hqpow : 0 < q ^ ((i : ℝ) * ((i : ℝ) + m)) := Real.rpow_pos_of_pos hq0 _
  rw [piUniform_def]
  calc thetaM q m /
        (q ^ ((i : ℝ) * ((i : ℝ) + m)) * etaFin i q *
          ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))))
      ≤ thetaM q m / (q ^ ((i : ℝ) * ((i : ℝ) + m)) * etaInf q * thetaM q m) := by
        refine div_le_div_of_nonneg_left (thetaM_pos hq hm).le
          (mul_pos (mul_pos hqpow (etaInf_pos hq)) (thetaM_pos hq hm)) ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (etaInf_le_etaFin hq i) hqpow.le) hle_prod
          (thetaM_pos hq hm).le (mul_nonneg hqpow.le (etaFin_pos hq i).le)
    _ = (etaInf q)⁻¹ / q ^ ((i : ℝ) * ((i : ℝ) + m)) := by
        field_simp [thetaM_ne_zero hq hm, etaInf_ne_zero hq, hqpow.ne']

/-- Exact normalization $\sum_{i=0}^\infty \pi_m(i) = 1$ (`HasSum`) for $1 < q$ and $-1 < m$. -/
theorem hasSum_piUniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : HasSum (piUniform q m) 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have htheta : TauCeti.qPochhammerInf (q ^ (-m - 1)) q⁻¹ ≠ 0 := by
    rw [← thetaM_def]; exact thetaM_ne_zero hq hm
  have hdurf := (hasSum_durfee_real (norm_inv_lt_one hq) htheta).mul_left (thetaM q m)
  rw [← thetaM_def, mul_one_div_cancel (thetaM_ne_zero hq hm)] at hdurf
  refine hdurf.congr_fun fun i ↦ ?_
  rw [piUniform_def, ← etaFin_eq_qPochhammer]
  have hqp : TauCeti.qPochhammer (q ^ (-m - 1)) q⁻¹ i =
      ∏ j ∈ Finset.range i, (1 - q ^ (-m - ((j + 1 : ℕ) : ℝ))) := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]
    congr 2; push_cast; ring
  have hpow : (q⁻¹) ^ (i * (i - 1)) * (q ^ (-m - 1)) ^ i =
      (q ^ ((i : ℝ) * ((i : ℝ) + m)))⁻¹ := by
    rw [inv_pow, ← Real.rpow_natCast q (i * (i - 1)), ← Real.rpow_natCast (q ^ (-m - 1)) i,
      ← Real.rpow_neg hq0.le, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, ← Real.rpow_neg hq0.le]
    congr 1
    cases i with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel]; push_cast; ring
  rw [hqp, hpow, mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring

theorem summable_piUniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : Summable (piUniform q m) :=
  (hasSum_piUniform hq hm).summable

theorem tsum_piUniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : ∑' i : ℕ, piUniform q m i = 1 :=
  (hasSum_piUniform hq hm).tsum_eq

/-- Stationary distribution $\pi_{\mathrm{sym}}$ for symmetric random matrices. -/
@[expose] noncomputable def piSym (q : ℝ) (k : ℕ) : ℝ :=
  alphaQ q / ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1)

theorem piSym_def (q : ℝ) (k : ℕ) :
    piSym q k = alphaQ q / ∏ i ∈ Finset.range k, (q ^ (i + 1) - 1) := rfl

@[simp, grind =]
theorem piSym_zero (q : ℝ) : piSym q 0 = alphaQ q := by simp [piSym_def]

theorem piSym_eq_div_etaFin {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    piSym q k = alphaQ q / (q ^ (k * (k + 1) / 2) * etaFin k q) := by
  rw [piSym_def, prod_pow_sub_one hq k, choose_two_add_eq_div_two, etaFin_eq_qPochhammer]

theorem piSym_pos {q : ℝ} (hq : 1 < q) (k : ℕ) : 0 < piSym q k := by
  rw [piSym_def]
  exact div_pos (alphaQ_pos hq)
    (Finset.prod_pos fun i _ ↦ sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero i)))

theorem piSym_ne_zero {q : ℝ} (hq : 1 < q) (k : ℕ) : piSym q k ≠ 0 := (piSym_pos hq k).ne'

theorem le_piSym {q : ℝ} (hq : 1 < q) (k : ℕ) :
    alphaQ q / q ^ (k * (k + 1) / 2) ≤ piSym q k := by
  rw [piSym_eq_div_etaFin (zero_lt_one.trans hq).ne' k]
  exact div_le_div_of_nonneg_left (alphaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos hq k))
    (mul_le_of_le_one_right (pow_nonneg (zero_lt_one.trans hq).le _) (etaFin_le_one hq k))

theorem piSym_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    piSym q k ≤ (alphaQ q / etaInf q) / q ^ (k * (k + 1) / 2) := by
  rw [piSym_eq_div_etaFin (zero_lt_one.trans hq).ne' k, div_div,
    mul_comm (etaInf q) (q ^ (k * (k + 1) / 2))]
  exact div_le_div_of_nonneg_left (alphaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaInf_pos hq))
    (mul_le_mul_of_nonneg_left (etaInf_le_etaFin hq k) (pow_nonneg (zero_lt_one.trans hq).le _))

/-- Exact normalization $\sum_{k=0}^\infty \pi_{\mathrm{sym}}(k) = 1$ (`HasSum`) for $1 < q$. -/
theorem hasSum_piSym {q : ℝ} (hq : 1 < q) : HasSum (piSym q) 1 := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have heul := (QCalculus.hasSum_euler_qPochhammerInf (norm_inv_lt_one hq) (-q⁻¹)).mul_left
    (alphaQ q)
  rw [qPochhammerInf_neg_eq_inv_alphaQ hq, mul_inv_cancel₀ (alphaQ_ne_zero hq)] at heul
  refine heul.congr_fun fun k ↦ ?_
  rw [piSym_def, prod_pow_sub_one hq0 k]
  have hnum : (-1 : ℝ) ^ k * (q⁻¹) ^ (k.choose 2) * (-q⁻¹) ^ k =
      (q ^ (k.choose 2 + k))⁻¹ := by
    rw [neg_eq_neg_one_mul q⁻¹, mul_pow, inv_pow, inv_pow]
    have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℝ) ^ k * (q ^ (k.choose 2))⁻¹ * ((-1 : ℝ) ^ k * (q ^ k)⁻¹)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((q ^ (k.choose 2))⁻¹ * (q ^ k)⁻¹) := by ring
      _ = (q ^ (k.choose 2 + k))⁻¹ := by rw [h1, one_mul, pow_add, mul_inv]
  rw [hnum, div_eq_mul_inv, div_eq_mul_inv, mul_inv]

theorem summable_piSym {q : ℝ} (hq : 1 < q) : Summable (piSym q) := (hasSum_piSym hq).summable

theorem tsum_piSym {q : ℝ} (hq : 1 < q) : ∑' k : ℕ, piSym q k = 1 := (hasSum_piSym hq).tsum_eq

/-- Stationary distribution $\pi_{\mathrm{alt}}$ for odd-size alternating random matrices. -/
@[expose] noncomputable def piAlt (q : ℝ) (j : ℕ) : ℝ :=
  alphaQ q / (q ^ (2 * j ^ 2 + j) * etaFin (2 * j + 1) q)

theorem piAlt_def (q : ℝ) (j : ℕ) :
    piAlt q j = alphaQ q / (q ^ (2 * j ^ 2 + j) * etaFin (2 * j + 1) q) := rfl

theorem piAlt_pos {q : ℝ} (hq : 1 < q) (j : ℕ) : 0 < piAlt q j := by
  rw [piAlt_def]
  exact div_pos (alphaQ_pos hq)
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos hq (2 * j + 1)))

theorem piAlt_ne_zero {q : ℝ} (hq : 1 < q) (j : ℕ) : piAlt q j ≠ 0 := (piAlt_pos hq j).ne'

theorem le_piAlt {q : ℝ} (hq : 1 < q) (j : ℕ) :
    alphaQ q / q ^ (2 * j ^ 2 + j) ≤ piAlt q j := by
  rw [piAlt_def]
  exact div_le_div_of_nonneg_left (alphaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos hq (2 * j + 1)))
    (mul_le_of_le_one_right (pow_nonneg (zero_lt_one.trans hq).le _)
      (etaFin_le_one hq (2 * j + 1)))

theorem piAlt_le {q : ℝ} (hq : 1 < q) (j : ℕ) :
    piAlt q j ≤ (alphaQ q / etaInf q) / q ^ (2 * j ^ 2 + j) := by
  rw [piAlt_def, div_div, mul_comm (etaInf q) (q ^ (2 * j ^ 2 + j))]
  exact div_le_div_of_nonneg_left (alphaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaInf_pos hq))
    (mul_le_mul_of_nonneg_left (etaInf_le_etaFin hq (2 * j + 1))
      (pow_nonneg (zero_lt_one.trans hq).le _))

/-- Stationary distribution $\pi'_{\mathrm{alt}}$ for even-size alternating random matrices. -/
@[expose] noncomputable def piAltEven (q : ℝ) (j : ℕ) : ℝ :=
  alphaQ q / (q ^ (2 * j ^ 2 - j) * etaFin (2 * j) q)

theorem piAltEven_def (q : ℝ) (j : ℕ) :
    piAltEven q j = alphaQ q / (q ^ (2 * j ^ 2 - j) * etaFin (2 * j) q) := rfl

@[simp, grind =]
theorem piAltEven_zero (q : ℝ) : piAltEven q 0 = alphaQ q := by simp [piAltEven_def]

theorem piAltEven_pos {q : ℝ} (hq : 1 < q) (j : ℕ) : 0 < piAltEven q j := by
  rw [piAltEven_def]
  exact div_pos (alphaQ_pos hq)
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos hq (2 * j)))

theorem piAltEven_ne_zero {q : ℝ} (hq : 1 < q) (j : ℕ) : piAltEven q j ≠ 0 :=
  (piAltEven_pos hq j).ne'

theorem le_piAltEven {q : ℝ} (hq : 1 < q) (j : ℕ) :
    alphaQ q / q ^ (2 * j ^ 2 - j) ≤ piAltEven q j := by
  rw [piAltEven_def]
  exact div_le_div_of_nonneg_left (alphaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos hq (2 * j)))
    (mul_le_of_le_one_right (pow_nonneg (zero_lt_one.trans hq).le _) (etaFin_le_one hq (2 * j)))

theorem piAltEven_le {q : ℝ} (hq : 1 < q) (j : ℕ) :
    piAltEven q j ≤ (alphaQ q / etaInf q) / q ^ (2 * j ^ 2 - j) := by
  rw [piAltEven_def, div_div, mul_comm (etaInf q) (q ^ (2 * j ^ 2 - j))]
  exact div_le_div_of_nonneg_left (alphaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaInf_pos hq))
    (mul_le_mul_of_nonneg_left (etaInf_le_etaFin hq (2 * j))
      (pow_nonneg (zero_lt_one.trans hq).le _))

private lemma hasSum_euler_neg_one_div_alphaQ {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ (q⁻¹) ^ (k.choose 2) / etaFin k q) (2 * (alphaQ q)⁻¹) := by
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift (norm_inv_lt_one hq) (-1 : ℝ)
  rw [neg_one_mul, show (1 - (-1 : ℝ)) = 2 by norm_num, qPochhammerInf_neg_eq_inv_alphaQ hq]
    at hshift
  rw [← hshift]
  refine (QCalculus.hasSum_euler_qPochhammerInf (norm_inv_lt_one hq) (-1 : ℝ)).congr_fun ?_
  intro k; rw [etaFin_eq_qPochhammer]
  have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (q⁻¹) ^ (k.choose 2) / TauCeti.qPochhammer q⁻¹ q⁻¹ k
      = (1 * (q⁻¹) ^ (k.choose 2)) / TauCeti.qPochhammer q⁻¹ q⁻¹ k := by rw [one_mul]
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k * (q⁻¹) ^ (k.choose 2)) /
          TauCeti.qPochhammer q⁻¹ q⁻¹ k := by rw [h1]
    _ = (-1 : ℝ) ^ k * (q⁻¹) ^ (k.choose 2) * (-1 : ℝ) ^ k /
          TauCeti.qPochhammer q⁻¹ q⁻¹ k := by ring

private lemma hasSum_euler_one_zero {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (q⁻¹) ^ (k.choose 2) / etaFin k q) 0 := by
  have he := QCalculus.hasSum_euler_qPochhammerInf (norm_inv_lt_one hq) (1 : ℝ)
  rw [TauCeti.qPochhammerInf_one_left] at he
  refine he.congr_fun fun k ↦ by rw [etaFin_eq_qPochhammer, one_pow, mul_one]

/-- Exact normalization $\sum_{j=0}^\infty \pi'_{\mathrm{alt}}(j) = 1$ (`HasSum`) for $1 < q$. -/
theorem hasSum_piAltEven {q : ℝ} (hq : 1 < q) : HasSum (piAltEven q) 1 := by
  have hcomb := (((hasSum_euler_neg_one_div_alphaQ hq).add (hasSum_euler_one_zero hq)).div_const 2)
    |>.mul_left (alphaQ q)
  have hval : alphaQ q * ((2 * (alphaQ q)⁻¹ + 0) / 2) = 1 := by
    simp only [add_zero]; field_simp [alphaQ_ne_zero hq]
  rw [hval] at hcomb
  have hsub : HasSum ((fun k : ℕ ↦ alphaQ q * (((q⁻¹) ^ (k.choose 2) / etaFin k q +
      (-1 : ℝ) ^ k * (q⁻¹) ^ (k.choose 2) / etaFin k q) / 2)) ∘ fun j : ℕ ↦ 2 * j) 1 := by
    refine (Function.Injective.hasSum_iff (g := fun j : ℕ ↦ 2 * j)
      (fun a b h ↦ by dsimp at h; omega) ?_).mpr hcomb
    intro k hk
    have hmod : k % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · exfalso; exact hk ⟨k / 2, by dsimp; omega⟩
      · exact h1
    have hpow : (-1 : ℝ) ^ k = -1 := by
      rw [show k = 2 * (k / 2) + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
        pow_one]
    simp only [hpow, neg_mul, one_mul, div_eq_mul_inv]; ring
  refine hsub.congr_fun fun j ↦ ?_
  dsimp only [Function.comp_apply]
  have heven : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [heven, one_mul, choose_two_two_mul, inv_pow, piAltEven_def]; ring

theorem summable_piAltEven {q : ℝ} (hq : 1 < q) : Summable (piAltEven q) :=
  (hasSum_piAltEven hq).summable

theorem tsum_piAltEven {q : ℝ} (hq : 1 < q) : ∑' j : ℕ, piAltEven q j = 1 :=
  (hasSum_piAltEven hq).tsum_eq

/-- Exact normalization $\sum_{j=0}^\infty \pi_{\mathrm{alt}}(j) = 1$ (`HasSum`) for $1 < q$. -/
theorem hasSum_piAlt {q : ℝ} (hq : 1 < q) : HasSum (piAlt q) 1 := by
  have hcomb := (((hasSum_euler_neg_one_div_alphaQ hq).sub (hasSum_euler_one_zero hq)).div_const 2)
    |>.mul_left (alphaQ q)
  have hval : alphaQ q * ((2 * (alphaQ q)⁻¹ - 0) / 2) = 1 := by
    simp only [sub_zero]; field_simp [alphaQ_ne_zero hq]
  rw [hval] at hcomb
  have hsub : HasSum ((fun k : ℕ ↦ alphaQ q * (((q⁻¹) ^ (k.choose 2) / etaFin k q -
      (-1 : ℝ) ^ k * (q⁻¹) ^ (k.choose 2) / etaFin k q) / 2)) ∘ fun j : ℕ ↦ 2 * j + 1) 1 := by
    refine (Function.Injective.hasSum_iff (g := fun j : ℕ ↦ 2 * j + 1)
      (fun a b h ↦ by dsimp at h; omega) ?_).mpr hcomb
    intro k hk
    have hmod : k % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · exact h0
      · exfalso; exact hk ⟨k / 2, by dsimp; omega⟩
    have hpow : (-1 : ℝ) ^ k = 1 := by
      rw [show k = 2 * (k / 2) by omega, pow_mul, neg_one_sq, one_pow]
    simp only [hpow, one_mul, sub_self, zero_div, mul_zero]
  refine hsub.congr_fun fun j ↦ ?_
  dsimp only [Function.comp_apply]
  have hodd : (-1 : ℝ) ^ (2 * j + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hodd, neg_mul, one_mul, neg_div, sub_neg_eq_add, choose_two_two_mul_add_one, inv_pow,
    piAlt_def]; ring

theorem summable_piAlt {q : ℝ} (hq : 1 < q) : Summable (piAlt q) := (hasSum_piAlt hq).summable

theorem tsum_piAlt {q : ℝ} (hq : 1 < q) : ∑' j : ℕ, piAlt q j = 1 := (hasSum_piAlt hq).tsum_eq

/-- Stationary distribution $\pi_{\mathrm{Her}}$ for Hermitian random matrices. -/
@[expose] noncomputable def piHer (q : ℝ) (j : ℕ) : ℝ :=
  betaQ q / (q ^ (j ^ 2) * etaFin j (q ^ 2))

theorem piHer_def (q : ℝ) (j : ℕ) :
    piHer q j = betaQ q / (q ^ (j ^ 2) * etaFin j (q ^ 2)) := rfl

@[simp, grind =]
theorem piHer_zero (q : ℝ) : piHer q 0 = betaQ q := by simp [piHer_def]

theorem piHer_pos {q : ℝ} (hq : 1 < q) (j : ℕ) : 0 < piHer q j := by
  rw [piHer_def]
  exact div_pos (betaQ_pos hq)
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos (one_lt_pow₀ hq two_ne_zero) j))

theorem piHer_ne_zero {q : ℝ} (hq : 1 < q) (j : ℕ) : piHer q j ≠ 0 := (piHer_pos hq j).ne'

theorem le_piHer {q : ℝ} (hq : 1 < q) (j : ℕ) : betaQ q / q ^ (j ^ 2) ≤ piHer q j := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  rw [piHer_def]
  exact div_le_div_of_nonneg_left (betaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos hq2 j))
    (mul_le_of_le_one_right (pow_nonneg (zero_lt_one.trans hq).le _) (etaFin_le_one hq2 j))

theorem piHer_le {q : ℝ} (hq : 1 < q) (j : ℕ) :
    piHer q j ≤ (betaQ q / etaInf (q ^ 2)) / q ^ (j ^ 2) := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
  rw [piHer_def, div_div, mul_comm (etaInf (q ^ 2)) (q ^ (j ^ 2))]
  exact div_le_div_of_nonneg_left (betaQ_pos hq).le
    (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaInf_pos hq2))
    (mul_le_mul_of_nonneg_left (etaInf_le_etaFin hq2 j)
      (pow_nonneg (zero_lt_one.trans hq).le _))

/-- Exact normalization $\sum_{j=0}^\infty \pi_{\mathrm{Her}}(j) = 1$ (`HasSum`) for $1 < q$. -/
theorem hasSum_piHer {q : ℝ} (hq : 1 < q) : HasSum (piHer q) 1 := by
  have hqpi : TauCeti.qPochhammerInf (-q⁻¹) (q⁻¹ ^ 2) ≠ 0 :=
    (qPochhammerInf_pos (by linarith [inv_pos.mpr (zero_lt_one.trans hq)]) (by positivity)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) two_ne_zero)).ne'
  have heul := (QCalculus.hasSum_euler_qPochhammerInf (norm_inv_sq_lt_one hq) (-q⁻¹)).mul_left
    (betaQ q)
  rw [betaQ_def, inv_mul_cancel₀ hqpi] at heul
  refine heul.congr_fun fun j ↦ ?_
  rw [← betaQ_def, piHer_def, etaFin_eq_qPochhammer, ← inv_pow q 2]
  have hnum : (-1 : ℝ) ^ j * (q⁻¹ ^ 2) ^ (j.choose 2) * (-q⁻¹) ^ j = (q ^ (j ^ 2))⁻¹ := by
    rw [neg_eq_neg_one_mul q⁻¹, mul_pow, ← pow_mul, inv_pow, inv_pow]
    have h1 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : ℝ) ^ j * (q ^ (2 * j.choose 2))⁻¹ * ((-1 : ℝ) ^ j * (q ^ j)⁻¹)
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * ((q ^ (2 * j.choose 2))⁻¹ * (q ^ j)⁻¹) := by ring
      _ = (q ^ (j ^ 2))⁻¹ := by
          rw [h1, one_mul, ← mul_inv, ← pow_add, two_mul_choose_two_add]
  rw [hnum, div_eq_mul_inv, div_eq_mul_inv, mul_inv]

theorem summable_piHer {q : ℝ} (hq : 1 < q) : Summable (piHer q) := (hasSum_piHer hq).summable

theorem tsum_piHer {q : ℝ} (hq : 1 < q) : ∑' j : ℕ, piHer q j = 1 := (hasSum_piHer hq).tsum_eq

end StationaryDistributions

/-! ### Euler expansion coefficients `eulerB` and `eulerBAlt` -/

section EulerCoefficients

/-- Euler $q$-product expansion coefficient $b_k = (-1)^k / \prod_{j=1}^k (q^j - 1)$. -/
@[expose] noncomputable def eulerB (q : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1)

theorem eulerB_def (q : ℝ) (k : ℕ) :
    eulerB q k = (-1 : ℝ) ^ k / ∏ j ∈ Finset.range k, (q ^ (j + 1) - 1) := rfl

@[simp, grind =]
theorem eulerB_zero (q : ℝ) : eulerB q 0 = 1 := by simp [eulerB_def]

theorem eulerB_succ (q : ℝ) (k : ℕ) :
    eulerB q (k + 1) = -eulerB q k / (q ^ (k + 1) - 1) := by
  rw [eulerB_def, eulerB_def, Finset.prod_range_succ, pow_succ, neg_div, div_div]; ring

theorem eulerB_eq_div_etaFin {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    eulerB q k = (-1 : ℝ) ^ k / (q ^ (k * (k + 1) / 2) * etaFin k q) := by
  rw [eulerB_def, prod_pow_sub_one hq k, choose_two_add_eq_div_two, etaFin_eq_qPochhammer]

theorem abs_eulerB {q : ℝ} (hq : 1 < q) (k : ℕ) :
    |eulerB q k| = 1 / (q ^ (k * (k + 1) / 2) * etaFin k q) := by
  rw [eulerB_eq_div_etaFin (zero_lt_one.trans hq).ne' k, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, abs_of_pos (mul_pos (pow_pos (zero_lt_one.trans hq) _) (etaFin_pos hq k))]

theorem abs_eulerB_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    |eulerB q k| ≤ (etaInf q)⁻¹ / q ^ (k * (k + 1) / 2) := by
  rw [abs_eulerB hq k, one_div, mul_inv, inv_eq_one_div, inv_eq_one_div,
    mul_comm (1 / q ^ (k * (k + 1) / 2)), div_eq_mul_one_div (etaInf q)⁻¹]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [one_div]; exact inv_anti₀ (etaInf_pos hq) (etaInf_le_etaFin hq k)

theorem eulerB_sq_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (eulerB q k) ^ 2 ≤ (etaInf q ^ 2)⁻¹ / q ^ (k * (k + 1)) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_eulerB_le hq k) 2
  rw [sq_abs, div_pow, inv_pow, ← pow_mul, Nat.mul_comm _ 2,
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd] at h1
  exact h1

/-- General Euler expansion $\sum_{k=0}^\infty b_k t^k = (q^{-1} t; q^{-1})_\infty$ for
$1 < |q|$. -/
theorem hasSum_eulerB_mul_t_general {q : ℝ} (hq : 1 < |q|) (t : ℝ) :
    HasSum (fun k : ℕ ↦ eulerB q k * t ^ k) (TauCeti.qPochhammerInf (q⁻¹ * t) q⁻¹) := by
  have hq0 : q ≠ 0 := abs_pos.mp (zero_lt_one.trans hq)
  refine (QCalculus.hasSum_euler_qPochhammerInf (norm_inv_lt_one_of_one_lt_abs hq)
    (q⁻¹ * t)).congr_fun fun k ↦ ?_
  rw [eulerB_def, prod_pow_sub_one hq0 k, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_pow,
    inv_pow, inv_pow, pow_add, mul_inv]; ring

theorem hasSum_eulerB_mul_t {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasSum (fun k : ℕ ↦ eulerB q k * t ^ k) (TauCeti.qPochhammerInf (q⁻¹ * t) q⁻¹) :=
  hasSum_eulerB_mul_t_general (by rwa [abs_of_pos (zero_lt_one.trans hq)]) t

/-- Normalization $\sum_{k=0}^\infty b_k = \eta_\infty(q)$ (`HasSum`) for $1 < q$. -/
theorem hasSum_eulerB_one {q : ℝ} (hq : 1 < q) : HasSum (eulerB q) (etaInf q) := by
  simpa only [one_pow, mul_one, etaInf_def] using hasSum_eulerB_mul_t hq 1

theorem tsum_eulerB_one {q : ℝ} (hq : 1 < q) : ∑' k : ℕ, eulerB q k = etaInf q :=
  (hasSum_eulerB_one hq).tsum_eq

private lemma qPochhammerInf_inv_mul_pow_eq_zero {x : ℝ} (hx : 1 < |x|) {i : ℕ} (hi : 1 ≤ i) :
    TauCeti.qPochhammerInf (x⁻¹ * x ^ i) x⁻¹ = 0 := by
  have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hx)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hx0, one_mul,
    TauCeti.qPochhammerInf_eq_qPochhammer_mul (norm_inv_lt_one_of_one_lt_abs hx) (x ^ m) (m + 1)]
  have hzero : TauCeti.qPochhammer (x ^ m) x⁻¹ (m + 1) = 0 :=
    TauCeti.qPochhammer_eq_zero_iff.mpr
      ⟨m, Nat.lt_succ_self m, by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero m hx0)]⟩
  rw [hzero, zero_mul]

/-- Vanishing identity $\sum_{k=0}^\infty b_k (q^i)^k = 0$ (`HasSum`) for $1 < q$ and $i \ge 1$. -/
theorem hasSum_eulerB_mul_pow {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 1 ≤ i) :
    HasSum (fun k : ℕ ↦ eulerB q k * (q ^ i) ^ k) 0 := by
  have hqabs : 1 < |q| := by rwa [abs_of_pos (zero_lt_one.trans hq)]
  simpa only [qPochhammerInf_inv_mul_pow_eq_zero hqabs hi] using
    hasSum_eulerB_mul_t_general hqabs (q ^ i)

theorem tsum_eulerB_mul_pow {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 1 ≤ i) :
    ∑' k : ℕ, eulerB q k * (q ^ i) ^ k = 0 := (hasSum_eulerB_mul_pow hq hi).tsum_eq

/-- Alternating Euler coefficients $b'_k = (-1)^k / \prod_{j=1}^k ((-q)^j - 1)$ for the
Hermitian random matrix model. -/
@[expose] noncomputable def eulerBAlt (q : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ∏ j ∈ Finset.range k, ((-q) ^ (j + 1) - 1)

theorem eulerBAlt_def (q : ℝ) (k : ℕ) :
    eulerBAlt q k = (-1 : ℝ) ^ k / ∏ j ∈ Finset.range k, ((-q) ^ (j + 1) - 1) := rfl

@[simp, grind =]
theorem eulerBAlt_zero (q : ℝ) : eulerBAlt q 0 = 1 := by simp [eulerBAlt_def]

theorem eulerBAlt_eq_eulerB_neg (q : ℝ) (k : ℕ) : eulerBAlt q k = eulerB (-q) k := rfl

theorem abs_eulerBAlt_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    |eulerBAlt q k| ≤ (etaInf q)⁻¹ / q ^ (k * (k + 1) / 2) := by
  have hle : |eulerBAlt q k| ≤ |eulerB q k| := by
    rw [eulerBAlt_def, eulerB_def, abs_div, abs_div, Finset.abs_prod, Finset.abs_prod]
    refine div_le_div_of_nonneg_left (abs_nonneg _)
      (Finset.prod_pos fun j _ ↦ abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt
        (one_lt_pow₀ hq (Nat.succ_ne_zero j))))) ?_
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
    rw [abs_of_pos (sub_pos.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero j)))]
    calc q ^ (j + 1) - 1 = |(-q) ^ (j + 1)| - |(1 : ℝ)| := by
          rw [abs_pow, abs_neg, abs_of_pos (zero_lt_one.trans hq), abs_one]
      _ ≤ |(-q) ^ (j + 1) - 1| := abs_sub_abs_le_abs_sub _ _
  exact hle.trans (abs_eulerB_le hq k)

theorem eulerBAlt_sq_le {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (eulerBAlt q k) ^ 2 ≤ (etaInf q ^ 2)⁻¹ / q ^ (k * (k + 1)) := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_eulerBAlt_le hq k) 2
  rw [sq_abs, div_pow, inv_pow, ← pow_mul, Nat.mul_comm _ 2,
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd] at h1
  exact h1

theorem hasSum_eulerBAlt_mul_t {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasSum (fun k : ℕ ↦ eulerBAlt q k * t ^ k)
      (TauCeti.qPochhammerInf ((-q)⁻¹ * t) (-q)⁻¹) := by
  have hqabs : 1 < |-q| := by rwa [abs_neg, abs_of_pos (zero_lt_one.trans hq)]
  simpa only [eulerBAlt_eq_eulerB_neg] using hasSum_eulerB_mul_t_general hqabs t

/-- Evaluation at $i = 0$: $\sum_{k=0}^\infty b'_k = ((-q)^{-1}; (-q)^{-1})_\infty$ (`HasSum`). -/
theorem hasSum_eulerBAlt_one {q : ℝ} (hq : 1 < q) :
    HasSum (eulerBAlt q) (TauCeti.qPochhammerInf (-q)⁻¹ (-q)⁻¹) := by
  simpa only [one_pow, mul_one] using hasSum_eulerBAlt_mul_t hq 1

theorem tsum_eulerBAlt_one {q : ℝ} (hq : 1 < q) :
    ∑' k : ℕ, eulerBAlt q k = TauCeti.qPochhammerInf (-q)⁻¹ (-q)⁻¹ :=
  (hasSum_eulerBAlt_one hq).tsum_eq

theorem hasSum_eulerBAlt_mul_pow_zero {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ eulerBAlt q k * (-q) ^ (k * 0))
      (TauCeti.qPochhammerInf (-q)⁻¹ (-q)⁻¹) := by
  simpa only [mul_zero, pow_zero, mul_one] using hasSum_eulerBAlt_one hq

theorem tsum_eulerBAlt_mul_pow_zero {q : ℝ} (hq : 1 < q) :
    ∑' k : ℕ, eulerBAlt q k * (-q) ^ (k * 0) = TauCeti.qPochhammerInf (-q)⁻¹ (-q)⁻¹ :=
  (hasSum_eulerBAlt_mul_pow_zero hq).tsum_eq

/-- Vanishing identity $\sum_{k=0}^\infty b'_k (-q)^{ki} = 0$ (`HasSum`) for $1 < q$ and
$i \ge 1$. -/
theorem hasSum_eulerBAlt_mul_pow {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 1 ≤ i) :
    HasSum (fun k : ℕ ↦ eulerBAlt q k * (-q) ^ (k * i)) 0 := by
  have hqabs : 1 < |-q| := by rwa [abs_neg, abs_of_pos (zero_lt_one.trans hq)]
  have h := hasSum_eulerB_mul_t_general hqabs ((-q) ^ i)
  rw [qPochhammerInf_inv_mul_pow_eq_zero hqabs hi] at h
  exact h.congr_fun fun k ↦ by rw [eulerBAlt_eq_eulerB_neg, ← pow_mul, mul_comm i k]

theorem tsum_eulerBAlt_mul_pow {q : ℝ} (hq : 1 < q) {i : ℕ} (hi : 1 ≤ i) :
    ∑' k : ℕ, eulerBAlt q k * (-q) ^ (k * i) = 0 := (hasSum_eulerBAlt_mul_pow hq hi).tsum_eq

end EulerCoefficients

end Papers.arxiv_2308_02232
