module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.RankModEightNegLemmas
public import Papers.arxiv_2307_09853.RankModEightPosLemmas
public import Papers.arxiv_2307_09853.ProductIdentitiesRf

/-!
# Even-Index Generating Function for $NT(2, 8, 2n) - NT(6, 8, 2n)$ (Theorem 3.1)

Proves the `J_{16}` bilateral decomposition `\eqref{plq}` (`main.tex` lines 820–844), shows that
all eight bilateral `bilatMod16SqFamily / J_{16}` summands vanish on even powers `q^{2n}`,
dissects `seriesL` using `\eqref{zp1}`, `\eqref{x4}`, and `\eqref{x22}` to establish Theorem 3.1
(`\label{thrank}`, `\eqref{thn8}`), and proves a compiling genuine-carrier disproof of the literal
`-q^3 - q^3` misprint on `main.tex` line 520 (`seriesR2Literal`).

## Main declarations

* `Papers.arxiv_2307_09853.seriesL`: the remainder series $L(q)$ in `\eqref{plq}`.
* `Papers.arxiv_2307_09853.nt_2_8_diff_eq_odd_bilat_add_L`: identity `\eqref{plq}`.
* `Papers.arxiv_2307_09853.bilatMod16Sq_div_j16_coeff_even_eq_zero`: vanishing of even
  coefficients of the eight bilateral `J_{16}` summands.
* `Papers.arxiv_2307_09853.ntDiffEvenSeries`: generating series
  $\sum_{n \ge 0} (NT(2, 8, 2n) - NT(6, 8, 2n)) X^n$.
* `Papers.arxiv_2307_09853.theorem_thrank`: Theorem 3.1 (`\label{thrank}`, `\eqref{thn8}`).
* `Papers.arxiv_2307_09853.seriesR2_sub_seriesR2Literal_coeff_six`,
  `Papers.arxiv_2307_09853.theorem_thrank_literal_disproof`: explicit coefficient discrepancy
  `-9 / 8` at `q^6` and disproof of the literal compiled-TeX `-q^3 - q^3` formula.

## Source correspondence

`main.tex`: Theorem 3.1 (`\label{thrank}`, `\eqref{thn8}`, lines
506–532) and Section 3 proof (`\eqref{plq}`, lines 819–848).

## Formalization Notes

In `main.tex` line 520, the third summand inside $R_2(q)$ prints
`[q^2, -q^3 - q^3; q^8]_\infty` (missing a comma). `theorem_thrank` holds for the repaired
`seriesR2` (`[q^2, -q^3, -q^3; q^8]_\infty`), whereas `theorem_thrank_literal_disproof` refutes
the literal `-q^3 - q^3` expression (`seriesR2Literal`) at `coeff 6`.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Remainder Series `seriesL` and Identity `\eqref{plq}` -/

section PlqIdentity

/-- Remainder series $L(q)$ in `\eqref{plq}` (`main.tex` lines 840–843). -/
noncomputable def seriesL {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  (2 * Xlam (-q ^ 12) (q ^ 16) *
      (qBracket (-q ^ 6) (q ^ 16) / qBracket (-1) (q ^ 16) +
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) / qBracket (-q ^ 8) (q ^ 16)) +
    2 * Xlam (q ^ 22) (q ^ 16) *
      (qBracket (-q ^ 6) (q ^ 16) / qBracket (-1) (q ^ 16) -
        q ^ 3 * qBracket (-q ^ 2) (q ^ 16) / qBracket (-q ^ 8) (q ^ 16)) -
    (2 * qBracket (-q ^ 6) (q ^ 16) / qBracket (-1) (q ^ 16) -
      q ^ 3 * qBracket (-q ^ 2) (q ^ 16) / qBracket (-q ^ 8) (q ^ 16))) *
    (2 * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
      (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) * jSeries 1 q))

/-- Defining formula for `seriesL`. -/
theorem seriesL_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesL q =
      (2 * Xlam (-q ^ 12) (q ^ 16) *
          (qBracket (-q ^ 6) (q ^ 16) / qBracket (-1) (q ^ 16) +
            q ^ 3 * qBracket (-q ^ 2) (q ^ 16) / qBracket (-q ^ 8) (q ^ 16)) +
        2 * Xlam (q ^ 22) (q ^ 16) *
          (qBracket (-q ^ 6) (q ^ 16) / qBracket (-1) (q ^ 16) -
            q ^ 3 * qBracket (-q ^ 2) (q ^ 16) / qBracket (-q ^ 8) (q ^ 16)) -
        (2 * qBracket (-q ^ 6) (q ^ 16) / qBracket (-1) (q ^ 16) -
          q ^ 3 * qBracket (-q ^ 2) (q ^ 16) / qBracket (-q ^ 8) (q ^ 16))) *
        (2 * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) * jSeries 1 q)) := by
  rfl

private lemma qBracket_neg_one_mod16_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (-1) (q ^ 16) ≠ 0 := by
  have hq16 : 0 < (q ^ 16).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)
  exact (qBracket_ne_zero_iff (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero 16 hq0) hq16).mpr
    (neg_one_ne_zpow h2 (pow_ne_zero 16 hq0) hq16)

/-- **Bilateral `J_{16}` identity `\eqref{plq}`** (`main.tex` lines 820–844): expresses
`ntDiffSeries ℚ 2 8` as the eight odd-index `bilatMod16SqFamily / J_{16}` terms plus
`seriesL q`. -/
theorem nt_2_8_diff_eq_odd_bilat_add_L :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((ntDiffSeries ℚ 2 8 : ℚ⟦X⟧) : ℚ⸨X⸩) =
      -(9 / (2 * jSeries 16 q)) * (bilatMod16SqFamily (-1) 1 72 53 22 q).hsum -
        9 / (2 * jSeries 16 q) * (bilatMod16SqFamily (-1) 1 88 75 22 q).hsum -
        3 / (2 * jSeries 16 q) * (bilatMod16SqFamily (-1) 1 104 97 22 q).hsum -
        3 / (2 * jSeries 16 q) * (bilatMod16SqFamily (-1) 1 56 31 22 q).hsum -
        7 / (2 * jSeries 16 q) * (bilatMod16SqFamily (-1) (-1) 72 53 22 q).hsum -
        7 / (2 * jSeries 16 q) * (bilatMod16SqFamily (-1) (-1) 40 15 10 q).hsum +
        3 / (2 * jSeries 16 q) * (bilatMod16SqFamily (-1) (-1) 8 (-15) (-10) q).hsum -
        3 / (2 * jSeries 16 q) * (bilatMod16SqFamily (-1) (-1) 24 (-13) (-6) q).hsum +
        seriesL q := by
  intro q
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hq0 : q ≠ 0 := by simp [q]
  have hq : 0 < q.orderTop := by simp [q]
  have h2q : (2 : ℚ⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 2]
    exact HahnSeries.C_ne_zero h2
  have hj1 : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hj16 : jSeries 16 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hbq6 : qBracket (q ^ 6) (q ^ 16) ≠ 0 := by
    simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ 6)
  have hbq8 : qBracket (q ^ 8) (q ^ 16) ≠ 0 := by
    simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ 8)
  have hbm1 : qBracket (-1) (q ^ 16) ≠ 0 := qBracket_neg_one_mod16_ne_zero h2 hq0 hq
  have hbm4 : qBracket (-q ^ 4) (q ^ 16) ≠ 0 := by
    simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 4
  have hbm6 : qBracket (-q ^ 6) (q ^ 16) ≠ 0 := by
    simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 6
  have hbm8 : qBracket (-q ^ 8) (q ^ 16) ≠ 0 := by
    simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 8
  rw [nt_2_8_diff_split_mod4,
    lemma_3_3_neg_eq_41 h2 hq0 hq, lemma_3_3_neg_eq_42 h2 hq0 hq,
    lemma_3_3_neg_eq_49 h2 hq0 hq, lemma_3_3_neg_eq_410 h2 hq0 hq,
    lemma_3_3_pos_eq_411 h2 hq0 hq, lemma_3_3_pos_eq_422 h2 hq0 hq,
    lemma_3_3_pos_eq_499 h2 hq0 hq, lemma_3_3_pos_eq_41010 h2 hq0 hq,
    seriesL_def]
  dsimp only [q] at hj1 hj16 hbq6 hbq8 hbm1 hbm4 hbm6 hbm8 ⊢
  field_simp [h2q, hj1, hj16, hbq6, hbq8, hbm1, hbm4, hbm6, hbm8]
  ring

end PlqIdentity

/-! ### Section 2: Oddness of the Eight Bilateral Summands -/

section BilateralOddness

private noncomputable def substX2 {K : Type*} [Field K] : K⸨X⸩ →ₐ[K] K⸨X⸩ :=
  TauCeti.LaurentSeries.substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ 2)
    (by simp) (pow_ne_zero 2 PowerSeries.X_ne_zero)

private lemma substX2_single_one {K : Type*} [Field K] :
    let q : K⸨X⸩ := HahnSeries.single 1 (1 : K)
    substX2 q = q ^ 2 := by
  intro q
  dsimp only [substX2, q]
  rw [TauCeti.LaurentSeries.substAlgHom_single_one, PowerSeries.coe_pow, PowerSeries.coe_X]

private lemma substX2_C {K : Type*} [Field K] (c : K) :
    substX2 (HahnSeries.C c : K⸨X⸩) = HahnSeries.C c := by
  dsimp only [substX2]
  rw [HahnSeries.C_apply, TauCeti.LaurentSeries.substAlgHom_single, zpow_zero, mul_one]
  rw [← HahnSeries.C_apply]

private lemma coeff_substX2_not_dvd {K : Type*} [Field K] (f : K⸨X⸩) {d : ℤ}
    (hd : ¬ (2 : ℤ) ∣ d) : (substX2 f).coeff d = 0 :=
  TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_of_not_dvd (by decide : (2 : ℕ) ≠ 0) f hd

private lemma coeff_substX2_mul {K : Type*} [Field K] (f : K⸨X⸩) (k : ℤ) :
    (substX2 f).coeff (2 * k) = f.coeff k := by
  dsimp only [substX2]
  exact TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_mul (by decide : (2 : ℕ) ≠ 0) f k

private lemma coeff_mul_odd_even_eq_zero {K : Type*} [Field K] {g f : K⸨X⸩}
    (hg : ∀ k : ℤ, g.coeff (2 * k) = 0)
    (hf : ∀ d : ℤ, ¬ (2 : ℤ) ∣ d → f.coeff d = 0) (k : ℤ) :
    (g * f).coeff (2 * k) = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = 2 * k := (Finset.mem_antidiagonal.mp hx).2.2
  by_cases hx2 : (2 : ℤ) ∣ x.2
  · obtain ⟨m, hm⟩ := hx2
    have hx1 : x.1 = 2 * (k - m) := by omega
    rw [hx1, hg (k - m), zero_mul]
  · rw [hf x.2 hx2, mul_zero]

/-- Vanishing of even-index coefficients for `(bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum /
jSeries 16 q` whenever `2 ∣ b₁`, `¬ 2 ∣ b₀`, and `2 ∣ c`. -/
theorem bilatMod16Sq_div_j16_coeff_even_eq_zero {K : Type*} [Field K] (alt sgn : K)
    (b₁ b₀ c : ℤ) (halt : alt ≠ 0) (hb1 : (2 : ℤ) ∣ b₁) (hb0 : ¬ (2 : ℤ) ∣ b₀)
    (hc : (2 : ℤ) ∣ c) (k : ℤ) :
    let q : K⸨X⸩ := HahnSeries.single 1 (1 : K)
    ((bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum / jSeries 16 q).coeff (2 * k) = 0 := by
  intro q
  have hq0 : q ≠ 0 := by simp [q]
  have hq : 0 < q.orderTop := by simp [q]
  obtain ⟨b₁', rfl⟩ := hb1
  obtain ⟨c', rfl⟩ := hc
  have hb0_odd : b₀ - 1 = 2 * ((b₀ - 1) / 2) := by omega
  have hj16 : jSeries 16 q = substX2 (jSeries 8 q) := by
    have h := substAlgHom_jSeries (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ 2)
      (by simp) (pow_ne_zero 2 PowerSeries.X_ne_zero) (by omega : 0 < 8) hq
    change substX2 (jSeries 8 q) = jSeries 8 (substX2 q) at h
    rw [h, substX2_single_one, jSeries_def, jSeries_def, show (q ^ 2) ^ 8 = q ^ 16 by ring]
  have hterm_odd : ∀ (n : ℤ) (m : ℤ),
      (bilatMod16SqFamily alt sgn (2 * b₁') b₀ (2 * c') q n).coeff (2 * m) = 0 := fun n m ↦ by
    rw [bilatMod16SqFamily_apply alt sgn _ _ _ hq hq0 halt n]
    let u : K⸨X⸩ :=
      (HahnSeries.C alt) ^ n * q ^ (12 * n ^ 2 + b₁' * n + (b₀ - 1) / 2) /
        (1 + HahnSeries.C sgn * q ^ (8 * n + c')) ^ 2
    have hSq : substX2 q = q ^ 2 := substX2_single_one
    have hS2 : substX2 u =
        (HahnSeries.C alt) ^ n * q ^ (24 * n ^ 2 + 2 * b₁' * n + (b₀ - 1)) /
          (1 + HahnSeries.C sgn * q ^ (16 * n + 2 * c')) ^ 2 := by
      dsimp only [u]
      simp only [map_div₀, map_pow, map_add, map_one, map_mul, map_zpow₀, substX2_C, hSq]
      rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_mul]
      congr 2
      · congr 2; norm_num; linarith [hb0_odd]
      · congr 4; ring
    have heq : (HahnSeries.C alt) ^ n * q ^ (24 * n ^ 2 + 2 * b₁' * n + b₀) /
          (1 + HahnSeries.C sgn * q ^ (16 * n + 2 * c')) ^ 2 =
        q * substX2 u := by
      have hexp : q ^ (24 * n ^ 2 + 2 * b₁' * n + b₀) =
          q * q ^ (24 * n ^ 2 + 2 * b₁' * n + (b₀ - 1)) := by
        calc q ^ (24 * n ^ 2 + 2 * b₁' * n + b₀)
            = q ^ (1 + (24 * n ^ 2 + 2 * b₁' * n + (b₀ - 1))) := by congr 1; ring
          _ = q ^ (1 : ℤ) * q ^ (24 * n ^ 2 + 2 * b₁' * n + (b₀ - 1)) := zpow_add₀ hq0 _ _
          _ = q * q ^ (24 * n ^ 2 + 2 * b₁' * n + (b₀ - 1)) := by rw [zpow_one]
      rw [hS2, mul_div_assoc', mul_left_comm, hexp]
    rw [heq]
    change (HahnSeries.single 1 (1 : K) * substX2 u).coeff (2 * m) = 0
    rw [HahnSeries.coeff_single_mul, one_mul]
    exact coeff_substX2_not_dvd u (by omega)
  have hhsum_odd : ∀ m : ℤ,
      (bilatMod16SqFamily alt sgn (2 * b₁') b₀ (2 * c') q).hsum.coeff (2 * m) = 0 := fun m ↦ by
    rw [HahnSeries.SummableFamily.coeff_hsum]
    exact finsum_eq_zero_of_forall_eq_zero fun n ↦ hterm_odd n m
  have hinv_even : ∀ d : ℤ, ¬ (2 : ℤ) ∣ d → ((jSeries 16 q)⁻¹).coeff d = 0 := fun d hd ↦ by
    rw [hj16, ← map_inv₀]
    exact coeff_substX2_not_dvd _ hd
  rw [div_eq_mul_inv]
  exact coeff_mul_odd_even_eq_zero hhsum_odd hinv_even k

end BilateralOddness

/-! ### Section 3: 2-Dissection of `seriesL` and Theorem 3.1 -/

section ThRank

/-- Generating power series $\sum_{n=0}^\infty (NT(2, 8, 2n) - NT(6, 8, 2n)) X^n$. -/
noncomputable def ntDiffEvenSeries (R : Type*) [Ring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Nat.Partition.beckNT 2 8 (2 * n) : R) - (Nat.Partition.beckNT 6 8 (2 * n) : R)

/-- Defining formula for `ntDiffEvenSeries`. -/
theorem ntDiffEvenSeries_def (R : Type*) [Ring R] :
    ntDiffEvenSeries R = PowerSeries.mk fun n ↦
      (Nat.Partition.beckNT 2 8 (2 * n) : R) - (Nat.Partition.beckNT 6 8 (2 * n) : R) := by
  rfl

/-- `n`-th coefficient of `ntDiffEvenSeries`. -/
@[simp, grind =]
theorem coeff_ntDiffEvenSeries (R : Type*) [Ring R] (n : ℕ) :
    PowerSeries.coeff n (ntDiffEvenSeries R) =
      (Nat.Partition.beckNT 2 8 (2 * n) : R) - (Nat.Partition.beckNT 6 8 (2 * n) : R) := by
  rw [ntDiffEvenSeries_def, PowerSeries.coeff_mk]

private lemma seriesL_two_dissection {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    let q : K⸨X⸩ := HahnSeries.single 1 (1 : K)
    ∃ oddPart : K⸨X⸩, seriesL q = substX2 (seriesR1 q + seriesR2 q) + q * substX2 oddPart := by
  intro q
  have hq0 : q ≠ 0 := by simp [q]
  have hq : 0 < q.orderTop := by simp [q]
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq2 : 0 < (q ^ 2).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le (orderTop_pow_ge_nat hq0 hq 2)
  have hq8 : 0 < (q ^ 8).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hq0 hq 8)
  have hq16 : 0 < (q ^ 16).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)
  have h2K : (2 : K⸨X⸩) ≠ 0 := by
    intro h0; apply h2
    have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0)
      (show (HahnSeries.C (2 : K) : K⸨X⸩) = 0 by simpa only [map_ofNat] using h0)
    simpa [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] using hc
  have h4K : (4 : K⸨X⸩) ≠ 0 := by
    rw [show (4 : K⸨X⸩) = 2 * 2 by ring]; exact mul_ne_zero h2K h2K
  have h8K : (8 : K⸨X⸩) ≠ 0 := by
    rw [show (8 : K⸨X⸩) = 2 * 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2K h2K) h2K
  have hnz_pos : ∀ {r : ℕ}, 0 < r → r < 8 → qBracket (q ^ r) (q ^ 8) ≠ 0 := by
    intro r hr0 hr8
    exact (qBracket_ne_zero_iff (pow_ne_zero r hq0) (pow_ne_zero 8 hq0) hq8).mpr fun n h ↦ by
      have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
      have hord := congrArg HahnSeries.order h
      rw [← zpow_natCast q r, ← zpow_natCast q 8, ← zpow_mul, order_zpow_of_ne_zero hq0,
        order_zpow_of_ne_zero hq0] at hord
      have heq : (r : ℤ) = (8 : ℤ) * n := mul_right_cancel₀ hqo.ne' hord
      rcases le_or_gt n 0 with hn | hn <;> nlinarith
  have hnz_neg : ∀ r : ℕ, qBracket (-q ^ r) (q ^ 8) ≠ 0 := fun r ↦
    (qBracket_ne_zero_iff (neg_ne_zero.mpr (pow_ne_zero r hq0)) (pow_ne_zero 8 hq0) hq8).mpr
      (by
        simpa only [← zpow_natCast] using
          neg_zpow_ne_zpow_self h2 hq0 hq (k := (r : ℤ)) (m := 8) (by omega))
  have hb1 : qBracket q (q ^ 8) ≠ 0 := by simpa using hnz_pos one_pos (by omega)
  have hb2 : qBracket (q ^ 2) (q ^ 8) ≠ 0 := hnz_pos (by omega) (by omega)
  have hb3 : qBracket (q ^ 3) (q ^ 8) ≠ 0 := hnz_pos (by omega) (by omega)
  have hb4 : qBracket (q ^ 4) (q ^ 8) ≠ 0 := hnz_pos (by omega) (by omega)
  have hbn0 : qBracket (-1) (q ^ 8) ≠ 0 := by simpa using hnz_neg 0
  have hbn1 : qBracket (-q) (q ^ 8) ≠ 0 := by simpa using hnz_neg 1
  have hbn2 : qBracket (-q ^ 2) (q ^ 8) ≠ 0 := hnz_neg 2
  have hbn3 : qBracket (-q ^ 3) (q ^ 8) ≠ 0 := hnz_neg 3
  have hbn4 : qBracket (-q ^ 4) (q ^ 8) ≠ 0 := hnz_neg 4
  have hj1 : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hj8 : jSeries 8 q ≠ 0 := jSeries_ne_zero (by omega) hq
  let B1 := qBracket q (q ^ 8)
  let B2 := qBracket (q ^ 2) (q ^ 8)
  let B3 := qBracket (q ^ 3) (q ^ 8)
  let B4 := qBracket (q ^ 4) (q ^ 8)
  let BN0 := qBracket (-1) (q ^ 8)
  let BN1 := qBracket (-q) (q ^ 8)
  let BN2 := qBracket (-q ^ 2) (q ^ 8)
  let BN3 := qBracket (-q ^ 3) (q ^ 8)
  let BN4 := qBracket (-q ^ 4) (q ^ 8)
  let J1 := jSeries 1 q
  let J8 := jSeries 8 q
  let twoX12 : K⸨X⸩ := 1 / 2 - B2 ^ 2 * B4 * J8 ^ 2 / (BN2 ^ 2 * (BN0 * BN4))
  let twoX22 : K⸨X⸩ :=
    7 / 4 - 3 * q * B2 ^ 3 * J8 ^ 2 / (4 * B3 ^ 3 * B1) + B2 ^ 3 * J8 ^ 2 / (4 * B1 ^ 3 * B3)
  let EA : K⸨X⸩ := (twoX12 + twoX22 - 2) * (BN3 / BN0)
  let EB : K⸨X⸩ := (twoX12 - twoX22 + 1) * (q * BN1 / BN4)
  let C : K⸨X⸩ := 2 * B2 * J8 ^ 3 / (B3 * BN2 * J1 ^ 2)
  have hSq : substX2 q = q ^ 2 := substX2_single_one
  have hS_qb : ∀ a : K⸨X⸩, substX2 (qBracket a (q ^ 8)) = qBracket (substX2 a) (q ^ 16) :=
    fun a ↦ by
      dsimp only [substX2]
      rw [substAlgHom_qBracket _ _ a hq8]
      change qBracket (substX2 a) (substX2 (q ^ 8)) = _
      rw [map_pow substX2 q 8, hSq, show (q ^ 2) ^ 8 = q ^ 16 by ring]
      rfl
  have hS_j1 : substX2 J1 = jSeries 2 q := by
    dsimp only [J1, substX2]
    rw [substAlgHom_jSeries (by simp) (pow_ne_zero 2 PowerSeries.X_ne_zero) one_pos hq]
    change jSeries 1 (substX2 q) = jSeries 2 q
    rw [hSq, jSeries_def, jSeries_def, pow_one]
  have hS_j8 : substX2 J8 = jSeries 16 q := by
    dsimp only [J8, substX2]
    rw [substAlgHom_jSeries (by simp) (pow_ne_zero 2 PowerSeries.X_ne_zero) (by omega : 0 < 8) hq]
    change jSeries 8 (substX2 q) = jSeries 16 q
    rw [hSq, jSeries_def, jSeries_def, show (q ^ 2) ^ 8 = q ^ 16 by ring]
  have hS_B1 : substX2 B1 = qBracket (q ^ 2) (q ^ 16) := by
    dsimp only [B1]; rw [hS_qb, hSq]
  have hS_B2 : substX2 B2 = qBracket (q ^ 4) (q ^ 16) := by
    dsimp only [B2]; rw [hS_qb, map_pow, hSq, ← pow_mul]
  have hS_B3 : substX2 B3 = qBracket (q ^ 6) (q ^ 16) := by
    dsimp only [B3]; rw [hS_qb, map_pow, hSq, ← pow_mul]
  have hS_B4 : substX2 B4 = qBracket (q ^ 8) (q ^ 16) := by
    dsimp only [B4]; rw [hS_qb, map_pow, hSq, ← pow_mul]
  have hS_BN0 : substX2 BN0 = qBracket (-1) (q ^ 16) := by
    dsimp only [BN0]; rw [hS_qb, map_neg, map_one]
  have hS_BN1 : substX2 BN1 = qBracket (-q ^ 2) (q ^ 16) := by
    dsimp only [BN1]; rw [hS_qb, map_neg, hSq]
  have hS_BN2 : substX2 BN2 = qBracket (-q ^ 4) (q ^ 16) := by
    dsimp only [BN2]; rw [hS_qb, map_neg, map_pow, hSq, ← pow_mul]
  have hS_BN3 : substX2 BN3 = qBracket (-q ^ 6) (q ^ 16) := by
    dsimp only [BN3]; rw [hS_qb, map_neg, map_pow, hSq, ← pow_mul]
  have hS_BN4 : substX2 BN4 = qBracket (-q ^ 8) (q ^ 16) := by
    dsimp only [BN4]; rw [hS_qb, map_neg, map_pow, hSq, ← pow_mul]
  have hS_twoX12 : substX2 twoX12 = 2 * Xlam (-q ^ 12) (q ^ 16) := by
    dsimp only [twoX12]
    simp only [map_sub, map_div₀, map_mul, map_pow, map_one, map_ofNat,
      hS_B2, hS_B4, hS_BN2, hS_BN0, hS_BN4, hS_j8]
    rw [xlam_neg_q12_q16 h2 hq0 hq]
    have hbn2_16 : qBracket (-q ^ 4) (q ^ 16) ≠ 0 := by
      simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 4
    have hbn0_16 : qBracket (-1) (q ^ 16) ≠ 0 := qBracket_neg_one_mod16_ne_zero h2 hq0 hq
    have hbn4_16 : qBracket (-q ^ 8) (q ^ 16) ≠ 0 := by
      simpa using qBracket_neg_zpow_ne_zero h2 hq0 hq 8
    field_simp [h2K, hbn2_16, hbn0_16, hbn4_16]
    ring
  have hS_twoX22 : substX2 twoX22 = 2 * Xlam (q ^ 22) (q ^ 16) := by
    dsimp only [twoX22]
    simp only [map_add, map_sub, map_div₀, map_mul, map_pow, map_ofNat, hSq,
      hS_B1, hS_B2, hS_B3, hS_j8]
    rw [xlam_q22_q16 h2 hq0 hq]
    have hq2_16 : qBracket (q ^ 2) (q ^ 16) ≠ 0 := by
      simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (Or.inl rfl)
        (by decide : ¬ (16 : ℤ) ∣ 2)
    have hq6_16 : qBracket (q ^ 6) (q ^ 16) ≠ 0 := by
      simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (Or.inl rfl)
        (by decide : ¬ (16 : ℤ) ∣ 6)
    field_simp [h4K, h8K, hq2_16, hq6_16]
    ring
  have hS_EA : substX2 EA =
      (2 * Xlam (-q ^ 12) (q ^ 16) + 2 * Xlam (q ^ 22) (q ^ 16) - 2) *
        (qBracket (-q ^ 6) (q ^ 16) / qBracket (-1) (q ^ 16)) := by
    dsimp only [EA]
    rw [map_mul, map_sub, map_add, map_ofNat, hS_twoX12, hS_twoX22, map_div₀, hS_BN3, hS_BN0]
  have hS_EB : q * substX2 EB =
      (2 * Xlam (-q ^ 12) (q ^ 16) - 2 * Xlam (q ^ 22) (q ^ 16) + 1) *
        (q ^ 3 * qBracket (-q ^ 2) (q ^ 16) / qBracket (-q ^ 8) (q ^ 16)) := by
    dsimp only [EB]
    rw [map_mul, map_add, map_sub, map_one, hS_twoX12, hS_twoX22, map_div₀, map_mul,
      hSq, hS_BN1, hS_BN4]
    ring
  have hS_C : substX2 C =
      2 * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 3 /
        (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) * jSeries 2 q ^ 2) := by
    dsimp only [C]
    simp only [map_div₀, map_mul, map_pow, map_ofNat, hS_B2, hS_B3, hS_BN2, hS_j1, hS_j8]
  have hzp := j16_div_j2_sq_mul_bracket_add_eq_inv_j1 hq
  have hL_fac : seriesL q =
      (substX2 EA + q * substX2 EB) *
        (substX2 C * (substX2 BN3 + q * substX2 BN1)) := by
    have hj1_eq : 2 * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) * jSeries 1 q) =
        substX2 C * (substX2 BN3 + q * substX2 BN1) := by
      rw [hS_C, hS_BN3, hS_BN1]
      calc 2 * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
            (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) * jSeries 1 q)
          = 2 * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
              (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) * (1 / jSeries 1 q) := by
            ring
        _ = 2 * qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
              (qBracket (q ^ 6) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16)) *
              (jSeries 16 q / jSeries 2 q ^ 2 *
                (qBracket (-q ^ 6) (q ^ 16) + q * qBracket (-q ^ 2) (q ^ 16))) := by
            rw [hzp]
        _ = _ := by ring
    rw [seriesL_def, hj1_eq]
    congr 1
    rw [hS_EA, hS_EB]
    ring
  have hEven_eq : (EA * BN3 + q * EB * BN1) * C = seriesR1 q + seriesR2 q := by
    rw [seriesR1_def, seriesR2_def]
    dsimp only [EA, EB, C, twoX12, twoX22, B1, B2, B3, B4, BN0, BN1, BN2, BN3, BN4, J1, J8]
    field_simp [h2K, h4K, h8K, hb1, hb2, hb3, hb4, hbn0, hbn1, hbn2, hbn3, hbn4, hj1, hj8]
    ring
  refine ⟨(EA * BN1 + EB * BN3) * C, ?_⟩
  rw [hL_fac, ← hEven_eq]
  simp only [map_mul, map_add, hSq]
  ring

/-- **Theorem 3.1 (`\label{thrank}`, `\eqref{thn8}`)** (`main.tex` lines 506–532):
$\sum_{n=0}^\infty (NT(2, 8, 2n) - NT(6, 8, 2n)) q^n = R_1(q) + R_2(q)$. -/
theorem theorem_thrank :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((ntDiffEvenSeries ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) = seriesR1 q + seriesR2 q := by
  intro q
  obtain ⟨oddPart, hL⟩ := seriesL_two_dissection (K := ℚ) (by norm_num)
  have heven_coeff : ∀ k : ℤ,
      ((ntDiffSeries ℚ 2 8 : ℚ⟦X⟧) : ℚ⸨X⸩).coeff (2 * k) =
        (seriesR1 q + seriesR2 q).coeff k := fun k ↦ by
    have hplq := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff (2 * k)) nt_2_8_diff_eq_odd_bilat_add_L
    have hbilat : ∀ (r : ℚ) (alt sgn : ℚ) (b₁ b₀ c : ℤ),
        alt ≠ 0 → (2 : ℤ) ∣ b₁ → ¬ (2 : ℤ) ∣ b₀ → (2 : ℤ) ∣ c →
        (HahnSeries.C r / (2 * jSeries 16 q) *
            (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum).coeff (2 * k) = 0 :=
      fun r alt sgn b₁ b₀ c halt hb1 hb0 hc ↦ by
        have hr : HahnSeries.C r / (2 * jSeries 16 q) *
              (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum =
            HahnSeries.C (r / 2) *
              ((bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum / jSeries 16 q) := by
          rw [← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 2,
            div_eq_mul_inv (HahnSeries.C r), mul_inv,
            map_div₀ (HahnSeries.C : ℚ →+* ℚ⸨X⸩), div_eq_mul_inv, map_ofNat]
          ring
        rw [hr, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
          bilatMod16Sq_div_j16_coeff_even_eq_zero alt sgn b₁ b₀ c halt hb1 hb0 hc k, mul_zero]
    have hbilat_nat : ∀ (n : ℕ) (alt sgn : ℚ) (b₁ b₀ c : ℤ),
        alt ≠ 0 → (2 : ℤ) ∣ b₁ → ¬ (2 : ℤ) ∣ b₀ → (2 : ℤ) ∣ c →
        ((n : ℚ⸨X⸩) / (2 * jSeries 16 q) *
            (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum).coeff (2 * k) = 0 :=
      fun n alt sgn b₁ b₀ c halt hb1 hb0 hc ↦ by
        rw [← map_natCast (HahnSeries.C : ℚ →+* ℚ⸨X⸩) n]
        exact hbilat n alt sgn b₁ b₀ c halt hb1 hb0 hc
    have ht1 : (9 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) 1 72 53 22 q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 9 (-1) 1 72 53 22 (by norm_num) (by omega) (by omega) (by omega)
    have ht2 : (9 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) 1 88 75 22 q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 9 (-1) 1 88 75 22 (by norm_num) (by omega) (by omega) (by omega)
    have ht3 : (3 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) 1 104 97 22 q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 3 (-1) 1 104 97 22 (by norm_num) (by omega) (by omega) (by omega)
    have ht4 : (3 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) 1 56 31 22 q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 3 (-1) 1 56 31 22 (by norm_num) (by omega) (by omega) (by omega)
    have ht5 : (7 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) (-1) 72 53 22 q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 7 (-1) (-1) 72 53 22 (by norm_num) (by omega) (by omega) (by omega)
    have ht6 : (7 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) (-1) 40 15 10 q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 7 (-1) (-1) 40 15 10 (by norm_num) (by omega) (by omega) (by omega)
    have ht7 : (3 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) (-1) 8 (-15) (-10) q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 3 (-1) (-1) 8 (-15) (-10) (by norm_num) (by omega) (by omega) (by omega)
    have ht8 : (3 / (2 * jSeries 16 q) *
          (bilatMod16SqFamily (-1) (-1) 24 (-13) (-6) q).hsum).coeff (2 * k) = 0 := by
      simpa only [Nat.cast_ofNat] using
        hbilat_nat 3 (-1) (-1) 24 (-13) (-6) (by norm_num) (by omega) (by omega) (by omega)
    have ht1' : (-(9 / (2 * jSeries 16 q)) *
          (bilatMod16SqFamily (-1) 1 72 53 22 q).hsum).coeff (2 * k) = 0 := by
      rw [neg_mul, HahnSeries.coeff_neg, ht1, neg_zero]
    have hLc : (seriesL q).coeff (2 * k) = (seriesR1 q + seriesR2 q).coeff k := by
      rw [hL, HahnSeries.coeff_add, coeff_substX2_mul]
      change _ + (HahnSeries.single 1 (1 : ℚ) * substX2 oddPart).coeff (2 * k) = _
      rw [HahnSeries.coeff_single_mul, one_mul, coeff_substX2_not_dvd oddPart (by omega), add_zero]
    dsimp only [q] at ht1' ht2 ht3 ht4 ht5 ht6 ht7 ht8
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, ht1', ht2, ht3, ht4, ht5, ht6,
      ht7, ht8, sub_zero, add_zero, zero_add] at hplq
    exact hplq.trans hLc
  ext k
  rw [← heven_coeff k, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with hk h2k h2k
  · rfl
  · omega
  · omega
  · lift k to ℕ using (not_lt.mp hk) with m rfl
    have h2m : (2 * (m : ℤ)).natAbs = 2 * m := by
      rw [show (2 : ℤ) * (m : ℤ) = ↑(2 * m) by push_cast; rfl, Int.natAbs_natCast]
    simp only [coeff_ntDiffEvenSeries, coeff_ntDiffSeries, h2m]
    norm_num

end ThRank

/-! ### Section 4: Errata Disproof for `seriesR2Literal` (`main.tex` line 520) -/

section ErrataDisproof

private lemma orderTop_C_eq_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    (HahnSeries.C c : K⸨X⸩).orderTop = 0 := by
  rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc]
  rfl

private lemma orderTop_pow_nonneg {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 ≤ q.orderTop)
    (n : ℕ) : 0 ≤ (q ^ n).orderTop := by
  simpa using (nsmul_nonneg hq n).trans orderTop_nsmul_le_orderTop_pow

private lemma orderTop_qPochhammer_nonneg {K : Type*} [Field K] {a Q : K⸨X⸩}
    (ha : 0 ≤ a.orderTop) (hQ : 0 < Q.orderTop) (n : ℕ) :
    0 ≤ (TauCeti.qPochhammer a Q n).orderTop := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ]
    have haqk : 0 ≤ (a * Q ^ k).orderTop :=
      (add_nonneg ha (orderTop_pow_nonneg hQ.le k)).trans orderTop_add_le_mul
    have hfac : 0 ≤ (1 - a * Q ^ k).orderTop := by
      rw [sub_eq_add_neg]
      exact (le_min (orderTop_one (R := K)).ge (by rwa [orderTop_neg])).trans
        min_orderTop_le_orderTop_add
    exact (add_nonneg ih hfac).trans orderTop_add_le_mul

private lemma orderTop_qPochInf_nonneg {K : Type*} [Field K] {a Q : K⸨X⸩}
    (ha : 0 ≤ a.orderTop) (hQ : 0 < Q.orderTop) : 0 ≤ (qPochInf a Q).orderTop := by
  obtain ⟨B, hB⟩ := orderTop_sub_prod_range_qPochInf a hQ 1
  have hsub : 0 ≤ (qPochInf a Q - TauCeti.qPochhammer a Q B).orderTop :=
    (WithTop.coe_nonneg.mpr zero_le_one).trans (hB B le_rfl)
  rw [show qPochInf a Q = (qPochInf a Q - TauCeti.qPochhammer a Q B) +
      TauCeti.qPochhammer a Q B by ring]
  exact (le_min hsub (orderTop_qPochhammer_nonneg ha hQ B)).trans min_orderTop_le_orderTop_add

private lemma coeff_zero_mul_of_nonneg {K : Type*} [Field K] {f g : K⸨X⸩}
    (hf : 0 ≤ f.orderTop) (hg : 0 ≤ g.orderTop) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  change (f * g).coeff ((0 : ℕ) : ℤ) = f.coeff ((0 : ℕ) : ℤ) * g.coeff ((0 : ℕ) : ℤ)
  simp_rw [← coeff_toPowerSeries _ 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [toPowerSeries_mul hf hg, map_mul]

private lemma coeff_zero_qPochInf_of_pos {K : Type*} [Field K] {a Q : K⸨X⸩}
    (ha : 0 < a.orderTop) (hQ : 0 < Q.orderTop) : (qPochInf a Q).coeff 0 = 1 := by
  have hpk : ∀ k : ℕ, (TauCeti.qPochhammer a Q k).coeff 0 = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have haqm : 0 < (a * Q ^ m).orderTop :=
        (add_pos_of_pos_of_nonneg ha (orderTop_pow_nonneg hQ.le m)).trans_le orderTop_add_le_mul
      have hfac : 0 ≤ (1 - a * Q ^ m).orderTop := by
        rw [sub_eq_add_neg]
        exact (le_min (orderTop_one (R := K)).ge (by rw [orderTop_neg]; exact haqm.le)).trans
          min_orderTop_le_orderTop_add
      rw [TauCeti.qPochhammer_succ,
        coeff_zero_mul_of_nonneg (orderTop_qPochhammer_nonneg ha.le hQ m) hfac, ih, one_mul,
        HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl,
        HahnSeries.coeff_eq_zero_of_lt_orderTop haqm, sub_zero]
  obtain ⟨B, hB⟩ := orderTop_sub_prod_range_qPochInf a hQ 1
  have hdiff : (qPochInf a Q - TauCeti.qPochhammer a Q B).coeff 0 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr zero_lt_one).trans_le (hB B le_rfl))
  rw [HahnSeries.coeff_sub, sub_eq_zero] at hdiff
  rw [hdiff, hpk B]

private lemma qPochInf_sub_one_orderTop_ge {K : Type*} [Field K] {a Q : K⸨X⸩} {d : ℤ}
    (hd : 1 ≤ d) (ha : (d : WithTop ℤ) ≤ a.orderTop) (hQ : 0 < Q.orderTop) :
    (d : WithTop ℤ) ≤ (qPochInf a Q - 1).orderTop := by
  have ha0 : 0 ≤ a.orderTop := (WithTop.coe_nonneg.mpr (by omega : 0 ≤ d)).trans ha
  have hpk : ∀ k : ℕ, (d : WithTop ℤ) ≤ (TauCeti.qPochhammer a Q k - 1).orderTop := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have haqm' : (d : WithTop ℤ) ≤ a.orderTop + (Q ^ m).orderTop := by
        simpa only [add_zero] using add_le_add ha (orderTop_pow_nonneg hQ.le m)
      have haqm : (d : WithTop ℤ) ≤ (a * Q ^ m).orderTop :=
        haqm'.trans orderTop_add_le_mul
      have hmul' : (d : WithTop ℤ) ≤
          (TauCeti.qPochhammer a Q m).orderTop + (a * Q ^ m).orderTop := by
        simpa only [zero_add] using add_le_add (orderTop_qPochhammer_nonneg ha0 hQ m) haqm
      have hmul : (d : WithTop ℤ) ≤ (TauCeti.qPochhammer a Q m * (a * Q ^ m)).orderTop :=
        hmul'.trans orderTop_add_le_mul
      rw [TauCeti.qPochhammer_succ, show TauCeti.qPochhammer a Q m * (1 - a * Q ^ m) - 1 =
        (TauCeti.qPochhammer a Q m - 1) - TauCeti.qPochhammer a Q m * (a * Q ^ m) by ring,
        sub_eq_add_neg]
      exact (le_min ih (by rwa [orderTop_neg])).trans min_orderTop_le_orderTop_add
  obtain ⟨B, hB⟩ := orderTop_sub_prod_range_qPochInf a hQ d
  rw [show qPochInf a Q - 1 =
      (qPochInf a Q - TauCeti.qPochhammer a Q B) + (TauCeti.qPochhammer a Q B - 1) by ring]
  exact (le_min (hB B le_rfl) (hpk B)).trans min_orderTop_le_orderTop_add

private lemma coeff_zero_inv_of_nonneg {K : Type*} [Field K] {u : K⸨X⸩}
    (hu : 0 ≤ u.orderTop) (hc0 : u.coeff 0 ≠ 0) :
    0 ≤ (u⁻¹).orderTop ∧ (u⁻¹).coeff 0 = (u.coeff 0)⁻¹ := by
  have hu0 : u.orderTop = 0 := by
    refine le_antisymm ?_ hu
    exact orderTop_le_of_coeff_ne_zero hc0
  have hinv0 := orderTop_inv_eq_zero hu0
  have hne : u ≠ 0 := fun h ↦ by simp [h] at hc0
  have hm := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) (mul_inv_cancel₀ hne)
  rw [coeff_zero_mul_of_nonneg hu hinv0.ge, HahnSeries.coeff_one, ite_eq_left rfl] at hm
  exact ⟨hinv0.ge, eq_inv_of_mul_eq_one_right hm⟩

private lemma mod8_bracket_coeff0_rat {s : ℚ} (hs : s ≠ 0) {r : ℕ} (hr0 : 0 < r) (hr8 : r < 8) :
    0 ≤ (qBracket (HahnSeries.C s * (HahnSeries.single 1 (1 : ℚ) : ℚ⸨X⸩) ^ r)
        ((HahnSeries.single 1 (1 : ℚ) : ℚ⸨X⸩) ^ 8)).orderTop ∧
      (qBracket (HahnSeries.C s * (HahnSeries.single 1 (1 : ℚ) : ℚ⸨X⸩) ^ r)
        ((HahnSeries.single 1 (1 : ℚ) : ℚ⸨X⸩) ^ 8)).coeff 0 = 1 := by
  set q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
  have hq0 : q ≠ 0 := by simp [q]
  have hq : 0 < q.orderTop := by simp [q]
  have hq8 : 0 < (q ^ 8).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hq0 hq 8)
  have ha_ge : ((r : ℤ) : WithTop ℤ) ≤ (HahnSeries.C s * q ^ r).orderTop := by
    rw [orderTop_mul, orderTop_C_eq_zero hs, zero_add]
    exact orderTop_pow_ge_nat hq0 hq r
  have ha : 0 < (HahnSeries.C s * q ^ r).orderTop :=
    (WithTop.coe_pos.mpr (Nat.cast_pos.mpr hr0)).trans_le ha_ge
  have hdiv : q ^ 8 / (HahnSeries.C s * q ^ r) = HahnSeries.C s⁻¹ * q ^ (8 - r) := by
    rw [div_eq_iff (mul_ne_zero (HahnSeries.C_ne_zero hs) (pow_ne_zero r hq0)),
      mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul,
      ← pow_add, Nat.sub_add_cancel hr8.le]
  have hqa_ge : (((8 - r : ℕ) : ℤ) : WithTop ℤ) ≤
      (q ^ 8 / (HahnSeries.C s * q ^ r)).orderTop := by
    rw [hdiv, orderTop_mul, orderTop_C_eq_zero (inv_ne_zero hs), zero_add]
    exact orderTop_pow_ge_nat hq0 hq (8 - r)
  have hqa : 0 < (q ^ 8 / (HahnSeries.C s * q ^ r)).orderTop :=
    (WithTop.coe_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hr8))).trans_le hqa_ge
  rw [qBracket_def]
  exact ⟨(add_nonneg (orderTop_qPochInf_nonneg ha.le hq8)
      (orderTop_qPochInf_nonneg hqa.le hq8)).trans orderTop_add_le_mul,
    by rw [coeff_zero_mul_of_nonneg (orderTop_qPochInf_nonneg ha.le hq8)
        (orderTop_qPochInf_nonneg hqa.le hq8), coeff_zero_qPochInf_of_pos ha hq8,
        coeff_zero_qPochInf_of_pos hqa hq8, mul_one]⟩

private lemma mod8_neg_one_coeff0_rat :
    0 ≤ (qBracket (-1) ((HahnSeries.single 1 (1 : ℚ) : ℚ⸨X⸩) ^ 8)).orderTop ∧
      (qBracket (-1) ((HahnSeries.single 1 (1 : ℚ) : ℚ⸨X⸩) ^ 8)).coeff 0 = 2 := by
  set q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
  have hq0 : q ≠ 0 := by simp [q]
  have hq : 0 < q.orderTop := by simp [q]
  have hq8 : 0 < (q ^ 8).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hq0 hq 8)
  have hmq8 : 0 < (-q ^ 8).orderTop := by rwa [orderTop_neg]
  have heq : qBracket (-1) (q ^ 8) = 2 * qPochInf (-q ^ 8) (q ^ 8) ^ 2 := by
    rw [qBracket_def, show q ^ 8 / (-1 : ℚ⸨X⸩) = -q ^ 8 by ring,
      qPochInf_succ_left (-1) hq8, neg_one_mul, show (1 - (-1 : ℚ⸨X⸩)) = 2 by ring]; ring
  have ho_p := orderTop_qPochInf_nonneg hmq8.le hq8
  have hc_p := coeff_zero_qPochInf_of_pos hmq8 hq8
  have ho_sq : 0 ≤ (qPochInf (-q ^ 8) (q ^ 8) ^ 2).orderTop := orderTop_pow_nonneg ho_p 2
  have hc_sq : (qPochInf (-q ^ 8) (q ^ 8) ^ 2).coeff 0 = 1 := by
    rw [sq, coeff_zero_mul_of_nonneg ho_p ho_p, hc_p, mul_one]
  have hC2 : (0 : WithTop ℤ) ≤ (HahnSeries.C (2 : ℚ) : ℚ⸨X⸩).orderTop :=
    (orderTop_C_eq_zero (by norm_num)).ge
  rw [heq, ← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 2]
  refine ⟨(add_nonneg hC2 ho_sq).trans orderTop_add_le_mul, ?_⟩
  rw [coeff_zero_mul_of_nonneg hC2 ho_sq, hc_sq, mul_one, HahnSeries.C_apply,
    HahnSeries.coeff_single_same]

/-- Explicit coefficient discrepancy at `q^6` between the repaired `seriesR2` and the literal
compiled-TeX variant `seriesR2Literal` (`main.tex` line 520): `(seriesR2 q - seriesR2Literal
q).coeff 6 = -9 / 8`. -/
theorem seriesR2_sub_seriesR2Literal_coeff_six :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    (seriesR2 q - seriesR2Literal q).coeff 6 = -9 / 8 := by
  intro q
  have hq0 : q ≠ 0 := by simp [q]
  have hq : 0 < q.orderTop := by simp [q]
  have hq8 : 0 < (q ^ 8).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hq0 hq 8)
  have hq_pow_ge : ∀ r : ℕ, ((r : ℤ) : WithTop ℤ) ≤ (q ^ r).orderTop := fun r ↦
    orderTop_pow_ge_nat hq0 hq r
  have hc_ge : ∀ (s : ℚ) (_ : s ≠ 0) {r : ℕ},
      ((r : ℤ) : WithTop ℤ) ≤ (HahnSeries.C s * q ^ r).orderTop := fun s hs r ↦ by
    rw [orderTop_mul, orderTop_C_eq_zero hs, zero_add]
    exact hq_pow_ge r
  have hord_mul_ge : ∀ {f g : ℚ⸨X⸩} {a b : ℤ},
      (a : WithTop ℤ) ≤ f.orderTop → (b : WithTop ℤ) ≤ g.orderTop →
      ((a + b : ℤ) : WithTop ℤ) ≤ (f * g).orderTop := fun {f g a b} ha hb ↦ by
    simpa [WithTop.coe_add] using (add_le_add ha hb).trans orderTop_add_le_mul
  have hbr_approx : ∀ (s : ℚ) (_ : s ≠ 0) (r₁ r₂ : ℕ),
      r₁ + r₂ = 8 → 6 ≤ r₁ + 8 → 6 ≤ r₂ + 8 →
      ∃ e : ℚ⸨X⸩, (6 : WithTop ℤ) ≤ e.orderTop ∧
        qBracket (HahnSeries.C s * q ^ r₁) (q ^ 8) =
          (1 - HahnSeries.C s * q ^ r₁) * (1 - HahnSeries.C s⁻¹ * q ^ r₂) + e := by
    intro s hs r₁ r₂ hr12 h1 h2
    have ha1 : (6 : WithTop ℤ) ≤ (HahnSeries.C s * q ^ r₁ * q ^ 8).orderTop := by
      rw [mul_assoc, ← pow_add]
      exact (WithTop.coe_le_coe.mpr (by omega : (6 : ℤ) ≤ ↑(r₁ + 8))).trans (hc_ge s hs)
    have ha2 : (6 : WithTop ℤ) ≤ (HahnSeries.C s⁻¹ * q ^ r₂ * q ^ 8).orderTop := by
      rw [mul_assoc, ← pow_add]
      exact (WithTop.coe_le_coe.mpr (by omega : (6 : ℤ) ≤ ↑(r₂ + 8))).trans
        (hc_ge s⁻¹ (inv_ne_zero hs))
    have hdiv : q ^ 8 / (HahnSeries.C s * q ^ r₁) = HahnSeries.C s⁻¹ * q ^ r₂ := by
      rw [div_eq_iff (mul_ne_zero (HahnSeries.C_ne_zero hs) (pow_ne_zero r₁ hq0)),
        mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul,
        ← pow_add, show r₂ + r₁ = 8 by omega]
    have hp1 := qPochInf_sub_one_orderTop_ge (by omega : (1 : ℤ) ≤ 6) ha1 hq8
    have hp2 := qPochInf_sub_one_orderTop_ge (by omega : (1 : ℤ) ≤ 6) ha2 hq8
    set p₁ := qPochInf (HahnSeries.C s * q ^ r₁ * q ^ 8) (q ^ 8) - 1
    set p₂ := qPochInf (HahnSeries.C s⁻¹ * q ^ r₂ * q ^ 8) (q ^ 8) - 1
    have ho1 : 0 ≤ (1 - HahnSeries.C s * q ^ r₁).orderTop := by
      have hcr : 0 ≤ (HahnSeries.C s * q ^ r₁).orderTop :=
        (WithTop.coe_nonneg.mpr (by omega)).trans (hc_ge s hs)
      rw [sub_eq_add_neg]
      exact (le_min (orderTop_one (R := ℚ)).ge (by rwa [orderTop_neg])).trans
        min_orderTop_le_orderTop_add
    have ho2 : 0 ≤ (1 - HahnSeries.C s⁻¹ * q ^ r₂).orderTop := by
      have hcr : 0 ≤ (HahnSeries.C s⁻¹ * q ^ r₂).orderTop :=
        (WithTop.coe_nonneg.mpr (by omega)).trans (hc_ge s⁻¹ (inv_ne_zero hs))
      rw [sub_eq_add_neg]
      exact (le_min (orderTop_one (R := ℚ)).ge (by rwa [orderTop_neg])).trans
        min_orderTop_le_orderTop_add
    have ho_p1 : 0 ≤ p₁.orderTop := (WithTop.coe_nonneg.mpr (by omega)).trans hp1
    have he_ord : (6 : WithTop ℤ) ≤
        ((1 - HahnSeries.C s * q ^ r₁) * (1 - HahnSeries.C s⁻¹ * q ^ r₂) *
          (p₁ + p₂ + p₁ * p₂)).orderTop := by
      have hp12 : (6 : WithTop ℤ) ≤ (p₁ * p₂).orderTop := by
        simpa using hord_mul_ge ho_p1 hp2
      have hs12 : (6 : WithTop ℤ) ≤ (p₁ + p₂ + p₁ * p₂).orderTop :=
        (le_min ((le_min hp1 hp2).trans min_orderTop_le_orderTop_add) hp12).trans
          min_orderTop_le_orderTop_add
      simpa using hord_mul_ge ((add_nonneg ho1 ho2).trans orderTop_add_le_mul) hs12
    refine ⟨_, he_ord, ?_⟩
    rw [qBracket_def, hdiv, qPochInf_succ_left (HahnSeries.C s * q ^ r₁) hq8,
      qPochInf_succ_left (HahnSeries.C s⁻¹ * q ^ r₂) hq8]
    rw [show qPochInf (HahnSeries.C s * q ^ r₁ * q ^ 8) (q ^ 8) = 1 + p₁ by dsimp [p₁]; ring,
      show qPochInf (HahnSeries.C s⁻¹ * q ^ r₂ * q ^ 8) (q ^ 8) = 1 + p₂ by dsimp [p₂]; ring]
    ring
  obtain ⟨e1, he1, hbn3⟩ := hbr_approx (-1) (by norm_num) 3 5 rfl (by omega) (by omega)
  obtain ⟨e2, he2, hlit⟩ := hbr_approx (-2) (by norm_num) 3 5 rfl (by omega) (by omega)
  simp only [map_neg, map_one, neg_one_mul, inv_neg, inv_one, sub_neg_eq_add] at hbn3
  simp only [map_neg, map_ofNat, inv_neg, neg_mul, sub_neg_eq_add] at hlit
  have he1_nn : 0 ≤ e1.orderTop := (WithTop.coe_nonneg.mpr (by omega)).trans he1
  have ho_p35 : 0 ≤ ((1 + q ^ 3) * (1 + q ^ 5)).orderTop := by
    have h3 : 0 ≤ (1 + q ^ 3 : ℚ⸨X⸩).orderTop :=
      (le_min (orderTop_one (R := ℚ)).ge
        ((WithTop.coe_nonneg.mpr (by omega)).trans (hq_pow_ge 3))).trans
        min_orderTop_le_orderTop_add
    have h5 : 0 ≤ (1 + q ^ 5 : ℚ⸨X⸩).orderTop :=
      (le_min (orderTop_one (R := ℚ)).ge
        ((WithTop.coe_nonneg.mpr (by omega)).trans (hq_pow_ge 5))).trans
        min_orderTop_le_orderTop_add
    exact (add_nonneg h3 h5).trans orderTop_add_le_mul
  have h2q : (2 : ℚ⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 2]
    exact HahnSeries.C_ne_zero (by norm_num)
  have hrem_poly : ((1 + q ^ 3) * (1 + q ^ 5)) ^ 2 -
      (1 + 2 * q ^ 3) * (1 + HahnSeries.C (2 : ℚ)⁻¹ * q ^ 5) =
      HahnSeries.C (3 / 2 : ℚ) * q ^ 5 +
        (q ^ 6 + 3 * q ^ 8 + q ^ 10 + 2 * q ^ 11 + 2 * q ^ 13 + q ^ 16) := by
    have hinv2 : (HahnSeries.C (2 : ℚ)⁻¹ : ℚ⸨X⸩) = (2 : ℚ⸨X⸩)⁻¹ := by
      rw [map_inv₀, map_ofNat]
    have h32 : (HahnSeries.C (3 / 2 : ℚ) : ℚ⸨X⸩) = (3 : ℚ⸨X⸩) / 2 := by
      rw [map_div₀, map_ofNat, map_ofNat]
    rw [hinv2, h32]
    field_simp [h2q]
    ring
  have h2_0 : (0 : WithTop ℤ) ≤ (2 : ℚ⸨X⸩).orderTop := by
    rw [← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 2]
    exact (orderTop_C_eq_zero (by norm_num)).ge
  have h3_0 : (0 : WithTop ℤ) ≤ (3 : ℚ⸨X⸩).orderTop := by
    rw [← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 3]
    exact (orderTop_C_eq_zero (by norm_num)).ge
  have hq7_err : (7 : WithTop ℤ) ≤
      (HahnSeries.C (-3 / 2 : ℚ) * q * (qBracket (-q ^ 3) (q ^ 8) ^ 2 -
        qBracket (-q ^ 3 - q ^ 3) (q ^ 8)) - HahnSeries.C (-9 / 4 : ℚ) * q ^ 6).orderTop := by
    have hlit_arg : -q ^ 3 - q ^ 3 = -(2 * q ^ 3) := by ring
    rw [hlit_arg, hbn3, hlit]
    have hexp : ((1 + q ^ 3) * (1 + q ^ 5) + e1) ^ 2 -
          ((1 + 2 * q ^ 3) * (1 + HahnSeries.C (2 : ℚ)⁻¹ * q ^ 5) + e2) =
        HahnSeries.C (3 / 2 : ℚ) * q ^ 5 +
          ((q ^ 6 + 3 * q ^ 8 + q ^ 10 + 2 * q ^ 11 + 2 * q ^ 13 + q ^ 16) +
            (2 * ((1 + q ^ 3) * (1 + q ^ 5)) * e1 + e1 ^ 2 - e2)) := by
      linear_combination hrem_poly
    have h6_p : (6 : WithTop ℤ) ≤
        (q ^ 6 + 3 * q ^ 8 + q ^ 10 + 2 * q ^ 11 + 2 * q ^ 13 + q ^ 16).orderTop := by
      have hp6 : (6 : WithTop ℤ) ≤ (q ^ 6).orderTop := hq_pow_ge 6
      have hp8 : (6 : WithTop ℤ) ≤ (3 * q ^ 8).orderTop := by
        have h8 : (6 : WithTop ℤ) ≤ (q ^ 8).orderTop :=
          (WithTop.coe_le_coe.mpr (by decide : (6 : ℤ) ≤ (8 : ℕ))).trans (hq_pow_ge 8)
        simpa using hord_mul_ge (a := 0) (b := 6) h3_0 h8
      have hp10 : (6 : WithTop ℤ) ≤ (q ^ 10).orderTop :=
        (WithTop.coe_le_coe.mpr (by decide : (6 : ℤ) ≤ (10 : ℕ))).trans (hq_pow_ge 10)
      have hp11 : (6 : WithTop ℤ) ≤ (2 * q ^ 11).orderTop := by
        have h11 : (6 : WithTop ℤ) ≤ (q ^ 11).orderTop :=
          (WithTop.coe_le_coe.mpr (by decide : (6 : ℤ) ≤ (11 : ℕ))).trans (hq_pow_ge 11)
        simpa using hord_mul_ge (a := 0) (b := 6) h2_0 h11
      have hp13 : (6 : WithTop ℤ) ≤ (2 * q ^ 13).orderTop := by
        have h13 : (6 : WithTop ℤ) ≤ (q ^ 13).orderTop :=
          (WithTop.coe_le_coe.mpr (by decide : (6 : ℤ) ≤ (13 : ℕ))).trans (hq_pow_ge 13)
        simpa using hord_mul_ge (a := 0) (b := 6) h2_0 h13
      have hp16 : (6 : WithTop ℤ) ≤ (q ^ 16).orderTop :=
        (WithTop.coe_le_coe.mpr (by decide : (6 : ℤ) ≤ (16 : ℕ))).trans (hq_pow_ge 16)
      exact (le_min ((le_min ((le_min ((le_min ((le_min hp6 hp8).trans
        min_orderTop_le_orderTop_add) hp10).trans min_orderTop_le_orderTop_add) hp11).trans
        min_orderTop_le_orderTop_add) hp13).trans min_orderTop_le_orderTop_add) hp16).trans
        min_orderTop_le_orderTop_add
    have h6_e : (6 : WithTop ℤ) ≤
        (2 * ((1 + q ^ 3) * (1 + q ^ 5)) * e1 + e1 ^ 2 - e2).orderTop := by
      have ha : (6 : WithTop ℤ) ≤ (2 * ((1 + q ^ 3) * (1 + q ^ 5)) * e1).orderTop := by
        simpa using hord_mul_ge ((add_nonneg h2_0 ho_p35).trans orderTop_add_le_mul) he1
      have hb : (6 : WithTop ℤ) ≤ (e1 ^ 2).orderTop := by
        rw [sq]; simpa using hord_mul_ge he1 he1_nn
      rw [sub_eq_add_neg]
      exact (le_min ((le_min ha hb).trans min_orderTop_le_orderTop_add)
        (by rwa [orderTop_neg])).trans min_orderTop_le_orderTop_add
    have hCeq : HahnSeries.C (-3 / 2 : ℚ) * q * (HahnSeries.C (3 / 2 : ℚ) * q ^ 5) =
        HahnSeries.C (-9 / 4 : ℚ) * q ^ 6 := by
      rw [mul_mul_mul_comm, ← map_mul, show (-3 / 2 : ℚ) * (3 / 2) = -9 / 4 by norm_num]
      ring
    have hC0 : (0 : WithTop ℤ) ≤ (HahnSeries.C (-3 / 2 : ℚ) : ℚ⸨X⸩).orderTop :=
      (orderTop_C_eq_zero (by norm_num)).ge
    rw [hexp, mul_add, hCeq, add_sub_cancel_left]
    have hCq1 : (1 : WithTop ℤ) ≤ (HahnSeries.C (-3 / 2 : ℚ) * q).orderTop := by
      simpa using hord_mul_ge (a := 0) (b := 1) hC0 (hq_pow_ge 1)
    have h6_sum : (6 : WithTop ℤ) ≤
        ((q ^ 6 + 3 * q ^ 8 + q ^ 10 + 2 * q ^ 11 + 2 * q ^ 13 + q ^ 16) +
          (2 * ((1 + q ^ 3) * (1 + q ^ 5)) * e1 + e1 ^ 2 - e2)).orderTop :=
      (le_min h6_p h6_e).trans min_orderTop_le_orderTop_add
    exact (by norm_cast : (7 : WithTop ℤ) ≤ ((1 + 6 : ℤ) : WithTop ℤ)).trans
      (hord_mul_ge (a := 1) (b := 6) hCq1 h6_sum)
  have ho_j1 : 0 ≤ (jSeries 1 q).orderTop ∧ (jSeries 1 q).coeff 0 = 1 := by
    rw [jSeries_def, pow_one]
    exact ⟨orderTop_qPochInf_nonneg hq.le hq, coeff_zero_qPochInf_of_pos hq hq⟩
  have ho_j8 : 0 ≤ (jSeries 8 q).orderTop ∧ (jSeries 8 q).coeff 0 = 1 := by
    rw [jSeries_def]
    exact ⟨orderTop_qPochInf_nonneg hq8.le hq8, coeff_zero_qPochInf_of_pos hq8 hq8⟩
  have ho_b1 : 0 ≤ (qBracket q (q ^ 8)).orderTop ∧ (qBracket q (q ^ 8)).coeff 0 = 1 := by
    have h := mod8_bracket_coeff0_rat (s := 1) one_ne_zero (r := 1) one_pos (by omega)
    simpa only [map_one, one_mul, pow_one] using h
  have ho_b2 : 0 ≤ (qBracket (q ^ 2) (q ^ 8)).orderTop ∧
      (qBracket (q ^ 2) (q ^ 8)).coeff 0 = 1 := by
    have h := mod8_bracket_coeff0_rat (s := 1) one_ne_zero (r := 2) (by omega) (by omega)
    simpa only [map_one, one_mul] using h
  have ho_b3 : 0 ≤ (qBracket (q ^ 3) (q ^ 8)).orderTop ∧
      (qBracket (q ^ 3) (q ^ 8)).coeff 0 = 1 := by
    have h := mod8_bracket_coeff0_rat (s := 1) one_ne_zero (r := 3) (by omega) (by omega)
    simpa only [map_one, one_mul] using h
  have ho_bm2 : 0 ≤ (qBracket (-q ^ 2) (q ^ 8)).orderTop ∧
      (qBracket (-q ^ 2) (q ^ 8)).coeff 0 = 1 := by
    have h := mod8_bracket_coeff0_rat (s := -1) (by norm_num) (r := 2) (by omega) (by omega)
    simpa only [map_neg, map_one, neg_one_mul] using h
  have ho_bm0 : 0 ≤ (qBracket (-1) (q ^ 8)).orderTop ∧ (qBracket (-1) (q ^ 8)).coeff 0 = 2 :=
    mod8_neg_one_coeff0_rat
  have hmul_c0 : ∀ {f g : ℚ⸨X⸩}, 0 ≤ f.orderTop → 0 ≤ g.orderTop →
      0 ≤ (f * g).orderTop ∧ (f * g).coeff 0 = f.coeff 0 * g.coeff 0 :=
    fun {f g} hf hg ↦ ⟨(add_nonneg hf hg).trans orderTop_add_le_mul,
      coeff_zero_mul_of_nonneg hf hg⟩
  have hpow_c0 : ∀ {f : ℚ⸨X⸩}, 0 ≤ f.orderTop → ∀ k : ℕ,
      0 ≤ (f ^ k).orderTop ∧ (f ^ k).coeff 0 = f.coeff 0 ^ k := fun {f} hf k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      obtain ⟨ho, hc⟩ := hmul_c0 ih.1 hf
      exact ⟨ho, by rw [hc, ih.2, pow_succ]⟩
  let G : ℚ⸨X⸩ :=
    (qBracket (q ^ 2) (q ^ 8) ^ 4 * jSeries 8 q ^ 5) *
      (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) ^ 4 *
        qBracket (-q ^ 2) (q ^ 8) * jSeries 1 q ^ 2)⁻¹
  have hoG : 0 ≤ G.orderTop ∧ G.coeff 0 = 1 / 2 := by
    obtain ⟨ho_num, hc_num⟩ := hmul_c0 (hpow_c0 ho_b2.1 4).1 (hpow_c0 ho_j8.1 5).1
    have hc_num_1 : (qBracket (q ^ 2) (q ^ 8) ^ 4 * jSeries 8 q ^ 5).coeff 0 = 1 := by
      rw [hc_num, (hpow_c0 ho_b2.1 4).2, (hpow_c0 ho_j8.1 5).2, ho_b2.2, ho_j8.2]; norm_num
    have hden1 := hmul_c0 ho_bm0.1 ho_b1.1
    have hden2 := hmul_c0 hden1.1 (hpow_c0 ho_b3.1 4).1
    have hden3 := hmul_c0 hden2.1 ho_bm2.1
    have hden4 := hmul_c0 hden3.1 (hpow_c0 ho_j1.1 2).1
    have hc_den : (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) ^ 4 *
        qBracket (-q ^ 2) (q ^ 8) * jSeries 1 q ^ 2).coeff 0 = 2 := by
      rw [hden4.2, hden3.2, hden2.2, hden1.2, ho_bm0.2, ho_b1.2, (hpow_c0 ho_b3.1 4).2,
        ho_b3.2, ho_bm2.2, (hpow_c0 ho_j1.1 2).2, ho_j1.2]
      norm_num
    have hinv := coeff_zero_inv_of_nonneg hden4.1 (by rw [hc_den]; norm_num)
    obtain ⟨ho, hc⟩ := hmul_c0 ho_num hinv.1
    refine ⟨ho, ?_⟩
    rw [hc, hc_num_1, hinv.2, hc_den]; norm_num
  have hG_tail : (1 : WithTop ℤ) ≤ (G - HahnSeries.C (1 / 2 : ℚ)).orderTop := by
    rw [le_orderTop_iff_forall]; intro k hk
    have hk1 : k < 1 := WithTop.coe_lt_coe.mp hk
    rw [HahnSeries.coeff_sub]
    rcases lt_or_eq_of_le (by omega : k ≤ 0) with hk0 | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hk0).trans_le hoG.1),
        HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hk0.ne, sub_zero]
    · rw [hoG.2, HahnSeries.C_apply, HahnSeries.coeff_single_same, sub_self]
  let F : ℚ⸨X⸩ :=
    HahnSeries.C (-3 / 2 : ℚ) * q *
      (qBracket (-q ^ 3) (q ^ 8) ^ 2 - qBracket (-q ^ 3 - q ^ 3) (q ^ 8))
  have hdiff_eq : seriesR2 q - seriesR2Literal q = F * G := by
    rw [seriesR2_def, seriesR2Literal_def]
    dsimp only [F, G]
    rw [show HahnSeries.C (-3 / 2 : ℚ) = -(3 : ℚ⸨X⸩) / 2 by
      rw [← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 3,
        ← map_ofNat (HahnSeries.C : ℚ →+* ℚ⸨X⸩) 2, ← map_neg, ← map_div₀]]
    ring
  have hsplit : F * G =
      HahnSeries.C (-9 / 8 : ℚ) * q ^ 6 +
        (HahnSeries.C (-9 / 4 : ℚ) * q ^ 6 * (G - HahnSeries.C (1 / 2 : ℚ)) +
          (F - HahnSeries.C (-9 / 4 : ℚ) * q ^ 6) * G) := by
    have h98 : HahnSeries.C (-9 / 4 : ℚ) * q ^ 6 * HahnSeries.C (1 / 2 : ℚ) =
        HahnSeries.C (-9 / 8 : ℚ) * q ^ 6 := by
      rw [mul_right_comm, ← map_mul]; congr 2; norm_num
    linear_combination h98
  have herr1 : (7 : WithTop ℤ) ≤
      (HahnSeries.C (-9 / 4 : ℚ) * q ^ 6 * (G - HahnSeries.C (1 / 2 : ℚ))).orderTop := by
    have h := hord_mul_ge (a := 6) (b := 1) (hc_ge (-9 / 4) (by norm_num) (r := 6)) hG_tail
    exact (by norm_cast : (7 : WithTop ℤ) ≤ ((6 + 1 : ℤ) : WithTop ℤ)).trans h
  have herr2 : (7 : WithTop ℤ) ≤ ((F - HahnSeries.C (-9 / 4 : ℚ) * q ^ 6) * G).orderTop := by
    dsimp only [F]
    have h := hord_mul_ge (a := 7) (b := 0) hq7_err hoG.1
    exact (by norm_cast : (7 : WithTop ℤ) ≤ ((7 + 0 : ℤ) : WithTop ℤ)).trans h
  have herr : (7 : WithTop ℤ) ≤
      (HahnSeries.C (-9 / 4 : ℚ) * q ^ 6 * (G - HahnSeries.C (1 / 2 : ℚ)) +
        (F - HahnSeries.C (-9 / 4 : ℚ) * q ^ 6) * G).orderTop :=
    (le_min herr1 herr2).trans min_orderTop_le_orderTop_add
  have hmain : (HahnSeries.C (-9 / 8 : ℚ) * q ^ 6).coeff 6 = -9 / 8 := by
    have hq6 : q ^ 6 = HahnSeries.single (6 : ℤ) (1 : ℚ) := by
      dsimp only [q]; rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]; rfl
    rw [hq6, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single_same,
      smul_eq_mul, mul_one]
  have herr_c : (HahnSeries.C (-9 / 4 : ℚ) * q ^ 6 * (G - HahnSeries.C (1 / 2 : ℚ)) +
      (F - HahnSeries.C (-9 / 4 : ℚ) * q ^ 6) * G).coeff 6 = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (by omega : (6 : ℤ) < 7)).trans_le herr)
  rw [hdiff_eq, hsplit, HahnSeries.coeff_add, hmain, herr_c, add_zero]

/-- Disproof of the literal compiled-TeX formula for Theorem 3.1 (`main.tex` line 520): replacing
`[q^2, -q^3, -q^3; q^8]_\infty` by the literal `[q^2, -q^3 - q^3; q^8]_\infty` (`seriesR2Literal`)
makes the identity false at the `q^6` coefficient. -/
theorem theorem_thrank_literal_disproof :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((ntDiffEvenSeries ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) ≠ seriesR1 q + seriesR2Literal q := by
  intro q h
  have hdiff : (seriesR2 q - seriesR2Literal q).coeff 6 = 0 := by
    have h1 := theorem_thrank
    dsimp only at h1
    rw [h] at h1
    have h2 : seriesR2 q - seriesR2Literal q = 0 := by linear_combination -h1
    rw [h2, HahnSeries.coeff_zero]
  rw [seriesR2_sub_seriesR2Literal_coeff_six] at hdiff
  norm_num at hdiff

end ErrataDisproof

end Papers.arxiv_2307_09853
