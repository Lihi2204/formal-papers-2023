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

public import Papers.arxiv_2307_09853.ThetaDissections
public import PaperLib.Combinatorics.Enumerative.CrankMoments

/-!
# Generating Functions for $M_\omega(1, 4, 2n) - M_\omega(3, 4, 2n)$ and $f_i, R_i$ Carriers

Formalizes Section 2 of `arXiv:2307.09853v1` (Lemma 2.1, `\eqref{v-1}`–`\eqref{v-2}` via
`\eqref{v-11-1}`–`\eqref{v-16}`), together with the auxiliary Laurent-series carriers
`seriesF1`–`seriesF4` (`\eqref{v-11}`, `\eqref{v-22}`) and `seriesR1`, `seriesR2`,
`seriesR2Literal` (`\eqref{thn8}`).

## Main declarations

* `Papers.arxiv_2307_09853.mOmegaMod4_4n_series`,
  `Papers.arxiv_2307_09853.mOmegaMod4_4n_add_2_series`:
  generating power series for $M_\omega(1, 4, 4n) - M_\omega(3, 4, 4n)$ and
  $M_\omega(1, 4, 4n + 2) - M_\omega(3, 4, 4n + 2)$.
* `Papers.arxiv_2307_09853.beckMOmega_sub_mod_four_eq_lambert`,
  `Papers.arxiv_2307_09853.beckMOmega_sub_mod_four_eq_phi`:
  identities `\eqref{v-11-1}` and `\eqref{v-13}` for $M_\omega(1, 4, n) - M_\omega(3, 4, n)$.
* `Papers.arxiv_2307_09853.lemma_L_1_v1`, `Papers.arxiv_2307_09853.lemma_L_1_v2`:
  Lemma 2.1 (`\label{L-1}`, `\eqref{v-1}` and `\eqref{v-2}`).
* `Papers.arxiv_2307_09853.seriesF1`, `seriesF2`, `seriesF3`, `seriesF4`,
  `mOmegaMod4_4n_eq_f1_add_f2`, `mOmegaMod4_4n_add_2_eq_f3_add_f4`:
  decompositions `\eqref{v-11}` and `\eqref{v-22}` with `substAlgHom` compatibility.
* `Papers.arxiv_2307_09853.seriesR1`, `seriesR2`, `seriesR2Literal`:
  product-quotient series $R_1(q)$, $R_2(q)$, and the literal compiled-TeX variant of $R_2(q)$.

## Source correspondence

`main.tex`: Section 2 (`\label{L-1}`, `\eqref{v-1}`–`\eqref{v-16}`,
lines 281–498), Theorem 3.1 carriers (`\eqref{thn8}`, lines 513–529), and Section 4 carriers
(`\eqref{v-11}`, `\eqref{v-22}`, lines 852–884).

## Formalization Notes

In `main.tex` line 520, the third summand inside $R_2(q)$ is
printed as `[q^2, -q^3 - q^3; q^8]_\infty` (missing a comma between the two `-q^3` arguments).
`seriesR2` records the mathematically intended `[q^2, -q^3, -q^3; q^8]_\infty`, while
`seriesR2Literal` records the literal compiled expression `[q^2, -q^3 - q^3; q^8]_\infty` for
explicit counterexample verification; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology
open PaperLib

/-! ### Section 1: Modulo-4 Generating Series and `\eqref{v-11-1}`–`\eqref{v-13}` -/

section ModFourGenFun

/-- Generating power series $\sum_{n \ge 0} (M_\omega(1, 4, 4n) - M_\omega(3, 4, 4n)) X^n$. -/
noncomputable def mOmegaMod4_4n_series (R : Type*) [Ring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Nat.Partition.beckMOmega 1 4 (4 * n) : R) - (Nat.Partition.beckMOmega 3 4 (4 * n) : R)

/-- Defining formula for `mOmegaMod4_4n_series`. -/
theorem mOmegaMod4_4n_series_def (R : Type*) [Ring R] :
    mOmegaMod4_4n_series R = PowerSeries.mk fun n ↦
      (Nat.Partition.beckMOmega 1 4 (4 * n) : R) - (Nat.Partition.beckMOmega 3 4 (4 * n) : R) := by
  rfl

@[simp, grind =]
theorem coeff_mOmegaMod4_4n_series (R : Type*) [Ring R] (n : ℕ) :
    PowerSeries.coeff n (mOmegaMod4_4n_series R) =
      (Nat.Partition.beckMOmega 1 4 (4 * n) : R) - (Nat.Partition.beckMOmega 3 4 (4 * n) : R) :=
  PowerSeries.coeff_mk n _

/-- Generating power series
$\sum_{n \ge 0} (M_\omega(1, 4, 4n + 2) - M_\omega(3, 4, 4n + 2)) X^n$. -/
noncomputable def mOmegaMod4_4n_add_2_series (R : Type*) [Ring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (Nat.Partition.beckMOmega 1 4 (4 * n + 2) : R) -
      (Nat.Partition.beckMOmega 3 4 (4 * n + 2) : R)

/-- Defining formula for `mOmegaMod4_4n_add_2_series`. -/
theorem mOmegaMod4_4n_add_2_series_def (R : Type*) [Ring R] :
    mOmegaMod4_4n_add_2_series R = PowerSeries.mk fun n ↦
      (Nat.Partition.beckMOmega 1 4 (4 * n + 2) : R) -
        (Nat.Partition.beckMOmega 3 4 (4 * n + 2) : R) := by
  rfl

@[simp, grind =]
theorem coeff_mOmegaMod4_4n_add_2_series (R : Type*) [Ring R] (n : ℕ) :
    PowerSeries.coeff n (mOmegaMod4_4n_add_2_series R) =
      (Nat.Partition.beckMOmega 1 4 (4 * n + 2) : R) -
        (Nat.Partition.beckMOmega 3 4 (4 * n + 2) : R) :=
  PowerSeries.coeff_mk n _

private lemma single_one_pow_eq {K : Type*} [Ring K] (k : ℕ) :
    (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ k = HahnSeries.single (k : ℤ) (1 : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]; rfl

private lemma coe_tsum_odd_lambert_eq_berndt :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    (((∑' n : ℕ, (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) *
        (1 + (PowerSeries.X : ℚ⟦X⟧) ^ (2 * (n + 1)))⁻¹ : ℚ⟦X⟧)) : ℚ⸨X⸩) =
      (berndtOddLambertFamily q).hsum := by
  intro q
  have hq0 : q ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hq : 0 < q.orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  let tQ : ℕ → ℚ⟦X⟧ := fun n ↦
    (PowerSeries.X : ℚ⟦X⟧) ^ (n + 1) * (1 + (PowerSeries.X : ℚ⟦X⟧) ^ (2 * (n + 1)))⁻¹
  have hdvd : ∀ d m : ℕ, d + 1 ≤ m → (PowerSeries.X : ℚ⟦X⟧) ^ (d + 1) ∣ tQ m :=
    fun d m hm ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hsQ : HasSum tQ (∑' n : ℕ, tQ n) := by
    have hs : HasSum tQ (PowerSeries.mk fun d ↦
        PowerSeries.coeff d (∑ m ∈ Finset.range (d + 1), tQ m)) := by
      rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
      intro d
      rw [PowerSeries.coeff_mk, map_sum]
      exact hasSum_sum_of_ne_finset_zero fun m hm ↦
        PowerSeries.X_pow_dvd_iff.mp
          (hdvd d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)
    rwa [hs.tsum_eq]
  have hterm : ∀ n : ℕ, ((tQ n : ℚ⟦X⟧) : ℚ⸨X⸩) = berndtOddLambertFamily q n := fun n ↦ by
    rw [berndtOddLambertFamily_apply hq]
    have hcc : PowerSeries.constantCoeff (1 + (PowerSeries.X : ℚ⟦X⟧) ^ (2 * (n + 1))) ≠ 0 := by
      simp
    have hinv : (((1 + (PowerSeries.X : ℚ⟦X⟧) ^ (2 * (n + 1)))⁻¹ : ℚ⟦X⟧) : ℚ⸨X⸩) =
        (1 + q ^ (2 * (n + 1)))⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      have hm := congrArg (HahnSeries.ofPowerSeries ℤ ℚ)
        (PowerSeries.mul_inv_cancel (1 + (PowerSeries.X : ℚ⟦X⟧) ^ (2 * (n + 1))) hcc)
      simpa only [map_mul, map_add, map_one, map_pow, PowerSeries.coe_X] using hm
    dsimp [tQ]
    rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, hinv, div_eq_mul_inv]
  ext d
  rw [PowerSeries.coeff_coe, HahnSeries.SummableFamily.coeff_hsum]
  split_ifs with hd0
  · symm
    refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    rw [← hterm n, PowerSeries.coeff_coe, ite_eq_left hd0]
  · set k : ℕ := d.natAbs
    have hk : (k : ℤ) = d := Int.natAbs_of_nonneg (not_lt.mp hd0)
    have hsum_coeff : PowerSeries.coeff k (∑' n : ℕ, tQ n) =
        ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff k (tQ n) := by
      have h1 := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hsQ k
      exact h1.unique (hasSum_sum_of_ne_finset_zero fun m hm ↦
        PowerSeries.X_pow_dvd_iff.mp
          (hdvd k m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) k (Nat.lt_succ_self k))
    have hsupp : Function.support (fun n ↦ (berndtOddLambertFamily q n).coeff d) ⊆
        Finset.range (k + 1) := fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      apply hn
      dsimp only
      rw [← hterm n, PowerSeries.coeff_coe, ite_eq_right hd0]
      exact PowerSeries.X_pow_dvd_iff.mp
        (hdvd k n (Nat.le_of_not_lt hge)) k (Nat.lt_succ_self k)
    rw [hsum_coeff, finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hterm n, PowerSeries.coeff_coe, ite_eq_right hd0]

/-- **Odd-denominator Lambert series form of $M_\omega(1, 4, n) - M_\omega(3, 4, n)$**
(`main.tex` `\eqref{v-11-1}`):
$\sum_{n \ge 0} (M_\omega(1, 4, n) - M_\omega(3, 4, n)) q^n =
-\frac{J_1 J_2}{J_4} \sum_{n=1}^\infty \frac{q^n}{1 + q^{2n}}$. -/
theorem beckMOmega_sub_mod_four_eq_lambert :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((PowerSeries.beckMOmegaSeries ℚ 1 4 : ℚ⟦X⟧) : ℚ⸨X⸩) -
      ((PowerSeries.beckMOmegaSeries ℚ 3 4 : ℚ⟦X⟧) : ℚ⸨X⸩) =
      -(jSeries 1 q * jSeries 2 q / jSeries 4 q) * (berndtOddLambertFamily q).hsum := by
  intro q
  have hj1 : jSeries 1 q = ((PowerSeries.pentagonalSeries ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    rw [jSeries_X one_pos, PowerSeries.expand_one, AlgHom.id_apply]
  have hj2 : jSeries 2 q =
      ((PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℚ) : ℚ⟦X⟧) : ℚ⸨X⸩) :=
    jSeries_X (by omega)
  have hj4 : jSeries 4 q =
      ((PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℚ) : ℚ⟦X⟧) : ℚ⸨X⸩) :=
    jSeries_X (by omega)
  rw [PowerSeries.beckMOmegaSeries_sub_mod_four_laurent, coe_tsum_odd_lambert_eq_berndt,
    ← hj1, ← hj2, ← hj4, div_eq_mul_inv]
  ring

/-- **Theta-square generating function for $M_\omega(1, 4, n) - M_\omega(3, 4, n)$**
(`main.tex` `\eqref{v-13}`):
$\sum_{n \ge 0} (M_\omega(1, 4, n) - M_\omega(3, 4, n)) q^n =
\frac{1}{4} \frac{J_1 J_2}{J_4} (1 - \varphi(q)^2)$. -/
theorem beckMOmega_sub_mod_four_eq_phi :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((PowerSeries.beckMOmegaSeries ℚ 1 4 : ℚ⟦X⟧) : ℚ⸨X⸩) -
      ((PowerSeries.beckMOmegaSeries ℚ 3 4 : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (1 / 4 : ℚ⸨X⸩) * (jSeries 1 q * jSeries 2 q / jSeries 4 q) * (1 - phiSeries q ^ 2) := by
  intro q
  have hq0 : q ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hq : 0 < q.orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  rw [beckMOmega_sub_mod_four_eq_lambert, berndtOddLambert_eq_phi_sq_sub_one hq0 hq]
  ring

end ModFourGenFun

/-! ### Section 2: 4-Dissection Extraction and Lemma 2.1 -/

section LemmaL1

open TauCeti.LaurentSeries in
private lemma coeff_four_dissect_sum {K : Type*} [Field K] (E₀ E₁ E₂ E₃ : K⸨X⸩) (k : ℤ) :
    let x : K⸨X⸩ := HahnSeries.single 1 (1 : K)
    let S4 := substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ 4)
      (by simp) (pow_ne_zero 4 PowerSeries.X_ne_zero)
    (S4 E₀ + x * S4 E₁ + x ^ 2 * S4 E₂ + x ^ 3 * S4 E₃).coeff (4 * k) = E₀.coeff k ∧
      (S4 E₀ + x * S4 E₁ + x ^ 2 * S4 E₂ + x ^ 3 * S4 E₃).coeff (4 * k + 2) = E₂.coeff k := by
  intro x S4
  have hmul_x : ∀ (j : ℕ) (F : K⸨X⸩) (d : ℤ),
      (x ^ j * F).coeff d = F.coeff (d - (j : ℤ)) := fun j F d ↦ by
    rw [single_one_pow_eq j, HahnSeries.coeff_single_mul, one_mul]
  have h1 : (x * S4 E₁).coeff (4 * k) = 0 := by
    rw [← pow_one x, hmul_x 1, Nat.cast_one]
    exact coeff_substAlgHom_X_pow_of_not_dvd (by decide : (4 : ℕ) ≠ 0) E₁ (by omega)
  have h2 : (x ^ 2 * S4 E₂).coeff (4 * k) = 0 := by
    rw [hmul_x 2, Nat.cast_ofNat]
    exact coeff_substAlgHom_X_pow_of_not_dvd (by decide : (4 : ℕ) ≠ 0) E₂ (by omega)
  have h3 : (x ^ 3 * S4 E₃).coeff (4 * k) = 0 := by
    rw [hmul_x 3, Nat.cast_ofNat]
    exact coeff_substAlgHom_X_pow_of_not_dvd (by decide : (4 : ℕ) ≠ 0) E₃ (by omega)
  have h0 : (S4 E₀).coeff (4 * k) = E₀.coeff k :=
    coeff_substAlgHom_X_pow_mul (by decide : (4 : ℕ) ≠ 0) E₀ k
  have g0 : (S4 E₀).coeff (4 * k + 2) = 0 :=
    coeff_substAlgHom_X_pow_of_not_dvd (by decide : (4 : ℕ) ≠ 0) E₀ (by omega)
  have g1 : (x * S4 E₁).coeff (4 * k + 2) = 0 := by
    rw [← pow_one x, hmul_x 1, Nat.cast_one]
    exact coeff_substAlgHom_X_pow_of_not_dvd (by decide : (4 : ℕ) ≠ 0) E₁ (by omega)
  have g2 : (x ^ 2 * S4 E₂).coeff (4 * k + 2) = E₂.coeff k := by
    rw [hmul_x 2, Nat.cast_ofNat, show 4 * k + 2 - 2 = (4 : ℕ) * k by omega]
    exact coeff_substAlgHom_X_pow_mul (by decide : (4 : ℕ) ≠ 0) E₂ k
  have g3 : (x ^ 3 * S4 E₃).coeff (4 * k + 2) = 0 := by
    rw [hmul_x 3, Nat.cast_ofNat]
    exact coeff_substAlgHom_X_pow_of_not_dvd (by decide : (4 : ℕ) ≠ 0) E₃ (by omega)
  refine ⟨?_, ?_⟩
  · simp only [HahnSeries.coeff_add, h0, h1, h2, h3, add_zero]
  · simp only [HahnSeries.coeff_add, g0, g1, g2, g3, zero_add, add_zero]

open TauCeti.LaurentSeries in
private lemma extract_four_dissect_powerSeries {K : Type*} [Field K] (P : K⟦X⟧)
    (E₀ E₁ E₂ E₃ : K⸨X⸩)
    (hP : ((P : K⟦X⟧) : K⸨X⸩) =
      substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ 4)
          (by simp) (pow_ne_zero 4 PowerSeries.X_ne_zero) E₀ +
        HahnSeries.single 1 (1 : K) *
          substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ 4)
            (by simp) (pow_ne_zero 4 PowerSeries.X_ne_zero) E₁ +
        (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 2 *
          substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ 4)
            (by simp) (pow_ne_zero 4 PowerSeries.X_ne_zero) E₂ +
        (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 3 *
          substAlgHom (K := K) (φ := (PowerSeries.X : K⟦X⟧) ^ 4)
            (by simp) (pow_ne_zero 4 PowerSeries.X_ne_zero) E₃) :
    (((PowerSeries.mk fun n ↦ PowerSeries.coeff (4 * n) P : K⟦X⟧)) : K⸨X⸩) = E₀ ∧
      (((PowerSeries.mk fun n ↦ PowerSeries.coeff (4 * n + 2) P : K⟦X⟧)) : K⸨X⸩) = E₂ := by
  refine ⟨?_, ?_⟩ <;> ext k
  · have hc := (coeff_four_dissect_sum E₀ E₁ E₂ E₃ k).1
    rw [← hP] at hc
    rw [← hc, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs with hk0 h4k0 h4k0
    · rfl
    · omega
    · omega
    · rw [PowerSeries.coeff_mk, show (4 * k).natAbs = 4 * k.natAbs by omega]
  · have hc := (coeff_four_dissect_sum E₀ E₁ E₂ E₃ k).2
    rw [← hP] at hc
    rw [← hc, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs with hk0 h4k2 h4k2
    · rfl
    · omega
    · omega
    · rw [PowerSeries.coeff_mk, show (4 * k + 2).natAbs = 4 * k.natAbs + 2 by omega]

open TauCeti.LaurentSeries in
private lemma mOmega_sub_mod_four_four_dissect_eq :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    let E₀ : ℚ⸨X⸩ :=
      1 / (4 * jSeries 1 q) * seriesA0 q * seriesB0 q * (1 - phiSeries q ^ 2) +
        q / jSeries 1 q *
          (1 / 4 * seriesA2 q * seriesB2 q * (1 - phiSeries q ^ 2) -
            seriesA2 q * seriesB1 q * psiSeries q ^ 2 +
            (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) * psiSeries (q ^ 2) ^ 2) -
        q ^ 2 / jSeries 1 q * seriesA0 q * seriesB3 q * psiSeries q ^ 2
    let E₂ : ℚ⸨X⸩ :=
      1 / (4 * jSeries 1 q) * (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) *
          (phiSeries q ^ 2 - 1) +
        1 / jSeries 1 q * seriesA0 q *
          (seriesB1 q * psiSeries q ^ 2 - seriesB0 q * psiSeries (q ^ 2) ^ 2) -
        q / jSeries 1 q * seriesA2 q * seriesB2 q * psiSeries (q ^ 2) ^ 2 +
        q ^ 2 / jSeries 1 q * seriesA2 q * seriesB3 q * psiSeries q ^ 2
    ((mOmegaMod4_4n_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) = E₀ ∧
      ((mOmegaMod4_4n_add_2_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) = E₂ := by
  intro q E₀ E₂
  have hq0 : q ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hq : 0 < q.orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hq2 : 0 < (q ^ 2).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le (orderTop_pow_ge_nat hq0 hq 2)
  let S4 := substAlgHom (K := ℚ) (φ := (PowerSeries.X : ℚ⟦X⟧) ^ 4)
    (by simp) (pow_ne_zero 4 PowerSeries.X_ne_zero)
  let E₁ : ℚ⸨X⸩ :=
    1 / (4 * jSeries 1 q) *
      ((-seriesA0 q * seriesB1 q - q ^ 2 * seriesA2 q * seriesB3 q) * (1 - phiSeries q ^ 2) -
        4 * (seriesA0 q * seriesB0 q + q * seriesA2 q * seriesB2 q) * psiSeries q ^ 2 -
        4 * q * (q * seriesA0 q * seriesB3 q + seriesA2 q * seriesB1 q) * psiSeries (q ^ 2) ^ 2)
  let E₃ : ℚ⸨X⸩ :=
    1 / (4 * jSeries 1 q) *
      ((q * seriesA0 q * seriesB3 q + seriesA2 q * seriesB1 q) * (1 - phiSeries q ^ 2) +
        4 * (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) * psiSeries q ^ 2 -
        4 * (-seriesA0 q * seriesB1 q - q ^ 2 * seriesA2 q * seriesB3 q) * psiSeries (q ^ 2) ^ 2)
  have hSq : S4 q = q ^ 4 := by
    dsimp [S4, q]
    rw [substAlgHom_single_one, PowerSeries.coe_pow, PowerSeries.coe_X]
  have hSq2 : S4 (q ^ 2) = q ^ 8 := by rw [map_pow, hSq]; ring
  have hSj1 : S4 (jSeries 1 q) = jSeries 4 q := by
    dsimp only [S4]
    rw [substAlgHom_jSeries _ _ one_pos hq]
    change jSeries 1 (S4 q) = jSeries 4 q
    rw [hSq, jSeries_def, jSeries_def, pow_one]
  have h4ne : (4 : ℚ⸨X⸩) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun f : ℚ⸨X⸩ ↦ f.coeff 0)
      (show (HahnSeries.C (4 : ℚ) : ℚ⸨X⸩) = 0 by simpa only [map_ofNat] using h0)
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
    norm_num at hc
  have hj4ne : jSeries 4 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hSA0 : S4 (seriesA0 q) = seriesA0 (q ^ 4) :=
    (substAlgHom_seriesA0 _ _ hq).trans (congrArg seriesA0 hSq)
  have hSA2 : S4 (seriesA2 q) = seriesA2 (q ^ 4) :=
    (substAlgHom_seriesA2 _ _ hq).trans (congrArg seriesA2 hSq)
  have hSB0 : S4 (seriesB0 q) = seriesB0 (q ^ 4) :=
    (substAlgHom_seriesB0 _ _ hq).trans (congrArg seriesB0 hSq)
  have hSB1 : S4 (seriesB1 q) = seriesB1 (q ^ 4) :=
    (substAlgHom_seriesB1 _ _ hq).trans (congrArg seriesB1 hSq)
  have hSB2 : S4 (seriesB2 q) = seriesB2 (q ^ 4) :=
    (substAlgHom_seriesB2 _ _ hq).trans (congrArg seriesB2 hSq)
  have hSB3 : S4 (seriesB3 q) = seriesB3 (q ^ 4) :=
    (substAlgHom_seriesB3 _ _ hq).trans (congrArg seriesB3 hSq)
  have hSphi : S4 (phiSeries q) = phiSeries (q ^ 4) :=
    (substAlgHom_phiSeries _ _ hq).trans (congrArg phiSeries hSq)
  have hSpsi : S4 (psiSeries q) = psiSeries (q ^ 4) :=
    (substAlgHom_psiSeries _ _ hq).trans (congrArg psiSeries hSq)
  have hSpsi2 : S4 (psiSeries (q ^ 2)) = psiSeries (q ^ 8) :=
    (substAlgHom_psiSeries _ _ hq2).trans (congrArg psiSeries hSq2)
  have hSE0 : S4 E₀ =
      1 / (4 * jSeries 4 q) * seriesA0 (q ^ 4) * seriesB0 (q ^ 4) * (1 - phiSeries (q ^ 4) ^ 2) +
        q ^ 4 / jSeries 4 q *
          (1 / 4 * seriesA2 (q ^ 4) * seriesB2 (q ^ 4) * (1 - phiSeries (q ^ 4) ^ 2) -
            seriesA2 (q ^ 4) * seriesB1 (q ^ 4) * psiSeries (q ^ 4) ^ 2 +
            (seriesA0 (q ^ 4) * seriesB2 (q ^ 4) + seriesA2 (q ^ 4) * seriesB0 (q ^ 4)) *
              psiSeries (q ^ 8) ^ 2) -
        (q ^ 4) ^ 2 / jSeries 4 q * seriesA0 (q ^ 4) * seriesB3 (q ^ 4) *
          psiSeries (q ^ 4) ^ 2 := by
    dsimp only [E₀]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat,
      hSA0, hSA2, hSB0, hSB1, hSB2, hSB3, hSphi, hSpsi, hSpsi2, hSj1, hSq]
  have hSE1 : S4 E₁ =
      1 / (4 * jSeries 4 q) *
        ((-seriesA0 (q ^ 4) * seriesB1 (q ^ 4) -
            (q ^ 4) ^ 2 * seriesA2 (q ^ 4) * seriesB3 (q ^ 4)) *
            (1 - phiSeries (q ^ 4) ^ 2) -
          4 * (seriesA0 (q ^ 4) * seriesB0 (q ^ 4) +
            q ^ 4 * seriesA2 (q ^ 4) * seriesB2 (q ^ 4)) * psiSeries (q ^ 4) ^ 2 -
          4 * q ^ 4 * (q ^ 4 * seriesA0 (q ^ 4) * seriesB3 (q ^ 4) +
            seriesA2 (q ^ 4) * seriesB1 (q ^ 4)) * psiSeries (q ^ 8) ^ 2) := by
    dsimp only [E₁]
    simp only [map_add, map_sub, map_neg, map_mul, map_div₀, map_pow, map_one, map_ofNat,
      hSA0, hSA2, hSB0, hSB1, hSB2, hSB3, hSphi, hSpsi, hSpsi2, hSj1, hSq]
  have hSE2 : S4 E₂ =
      1 / (4 * jSeries 4 q) *
          (seriesA0 (q ^ 4) * seriesB2 (q ^ 4) + seriesA2 (q ^ 4) * seriesB0 (q ^ 4)) *
          (phiSeries (q ^ 4) ^ 2 - 1) +
        1 / jSeries 4 q * seriesA0 (q ^ 4) *
          (seriesB1 (q ^ 4) * psiSeries (q ^ 4) ^ 2 -
            seriesB0 (q ^ 4) * psiSeries (q ^ 8) ^ 2) -
        q ^ 4 / jSeries 4 q * seriesA2 (q ^ 4) * seriesB2 (q ^ 4) * psiSeries (q ^ 8) ^ 2 +
        (q ^ 4) ^ 2 / jSeries 4 q * seriesA2 (q ^ 4) * seriesB3 (q ^ 4) *
          psiSeries (q ^ 4) ^ 2 := by
    dsimp only [E₂]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat,
      hSA0, hSA2, hSB0, hSB1, hSB2, hSB3, hSphi, hSpsi, hSpsi2, hSj1, hSq]
  have hSE3 : S4 E₃ =
      1 / (4 * jSeries 4 q) *
        ((q ^ 4 * seriesA0 (q ^ 4) * seriesB3 (q ^ 4) +
            seriesA2 (q ^ 4) * seriesB1 (q ^ 4)) * (1 - phiSeries (q ^ 4) ^ 2) +
          4 * (seriesA0 (q ^ 4) * seriesB2 (q ^ 4) +
            seriesA2 (q ^ 4) * seriesB0 (q ^ 4)) * psiSeries (q ^ 4) ^ 2 -
          4 * (-seriesA0 (q ^ 4) * seriesB1 (q ^ 4) -
            (q ^ 4) ^ 2 * seriesA2 (q ^ 4) * seriesB3 (q ^ 4)) * psiSeries (q ^ 8) ^ 2) := by
    dsimp only [E₃]
    simp only [map_add, map_sub, map_neg, map_mul, map_div₀, map_pow, map_one, map_ofNat,
      hSA0, hSA2, hSB0, hSB1, hSB2, hSB3, hSphi, hSpsi, hSpsi2, hSj1, hSq]
  set P : ℚ⟦X⟧ := PowerSeries.beckMOmegaSeries ℚ 1 4 - PowerSeries.beckMOmegaSeries ℚ 3 4
  have hphi_q : ((PowerSeries.beckMOmegaSeries ℚ 1 4 : ℚ⟦X⟧) : ℚ⸨X⸩) -
      ((PowerSeries.beckMOmegaSeries ℚ 3 4 : ℚ⟦X⟧) : ℚ⸨X⸩) =
      (1 / 4 : ℚ⸨X⸩) * (jSeries 1 q * jSeries 2 q / jSeries 4 q) * (1 - phiSeries q ^ 2) :=
    beckMOmega_sub_mod_four_eq_phi
  have hP_eq : ((P : ℚ⟦X⟧) : ℚ⸨X⸩) = S4 E₀ + q * S4 E₁ + q ^ 2 * S4 E₂ + q ^ 3 * S4 E₃ := by
    rw [PowerSeries.coe_sub, hphi_q,
      jSeries_two_eq_seriesA0_sub_q_sq_seriesA2 hq,
      jSeries_one_eq_seriesB hq, (phiSeries_sq_eq_four_dissect hq).2,
      hSE0, hSE1, hSE2, hSE3]
    field_simp [h4ne, hj4ne]
    ring
  have ⟨h0, h2⟩ := extract_four_dissect_powerSeries P E₀ E₁ E₂ E₃ hP_eq
  have hm0 : mOmegaMod4_4n_series ℚ = PowerSeries.mk fun n ↦ PowerSeries.coeff (4 * n) P := by
    ext n; simp [P]
  have hm2 : mOmegaMod4_4n_add_2_series ℚ =
      PowerSeries.mk fun n ↦ PowerSeries.coeff (4 * n + 2) P := by
    ext n; simp [P]
  rw [← hm0] at h0
  rw [← hm2] at h2
  exact ⟨h0, h2⟩

/-- **Lemma 2.1, first identity** (`main.tex` `\label{L-1}`, `\eqref{v-1}`):
generating function for $M_\omega(1, 4, 4n) - M_\omega(3, 4, 4n)$. -/
theorem lemma_L_1_v1 :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((mOmegaMod4_4n_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) =
      1 / (4 * jSeries 1 q) * seriesA0 q * seriesB0 q * (1 - phiSeries q ^ 2) +
        q / jSeries 1 q *
          (1 / 4 * seriesA2 q * seriesB2 q * (1 - phiSeries q ^ 2) -
            seriesA2 q * seriesB1 q * psiSeries q ^ 2 +
            (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) *
              psiSeries (q ^ 2) ^ 2) -
        q ^ 2 / jSeries 1 q * seriesA0 q * seriesB3 q * psiSeries q ^ 2 :=
  mOmega_sub_mod_four_four_dissect_eq.1

/-- **Lemma 2.1, second identity** (`main.tex` `\label{L-1}`, `\eqref{v-2}`):
generating function for $M_\omega(1, 4, 4n + 2) - M_\omega(3, 4, 4n + 2)$. -/
theorem lemma_L_1_v2 :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((mOmegaMod4_4n_add_2_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) =
      1 / (4 * jSeries 1 q) * (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) *
          (phiSeries q ^ 2 - 1) +
        1 / jSeries 1 q * seriesA0 q *
          (seriesB1 q * psiSeries q ^ 2 - seriesB0 q * psiSeries (q ^ 2) ^ 2) -
        q / jSeries 1 q * seriesA2 q * seriesB2 q * psiSeries (q ^ 2) ^ 2 +
        q ^ 2 / jSeries 1 q * seriesA2 q * seriesB3 q * psiSeries q ^ 2 :=
  mOmega_sub_mod_four_four_dissect_eq.2

end LemmaL1

/-! ### Section 3: Auxiliary Series `f_1, f_2, f_3, f_4` (`\eqref{v-11}`, `\eqref{v-22}`) -/

section SeriesF

/-- Auxiliary series $f_1(q)$ (`main.tex` line 857). -/
noncomputable def seriesF1 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  1 / (4 * jSeries 1 q) * seriesA0 q * seriesB0 q +
    q / (4 * jSeries 1 q) * seriesA2 q * seriesB2 q

/-- Auxiliary series $f_2(q)$ (`main.tex` lines 860–868). -/
noncomputable def seriesF2 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  -(1 / (4 * jSeries 1 q)) * seriesA0 q * seriesB0 q * phiSeries q ^ 2 -
    q / jSeries 1 q *
      (1 / 4 * seriesA2 q * seriesB2 q * phiSeries q ^ 2 +
        seriesA2 q * seriesB1 q * psiSeries q ^ 2 -
        (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) * psiSeries (q ^ 2) ^ 2) -
    q ^ 2 / jSeries 1 q * seriesA0 q * seriesB3 q * psiSeries q ^ 2

/-- Auxiliary series $f_3(q)$ (`main.tex` line 875). -/
noncomputable def seriesF3 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  -(1 / (4 * jSeries 1 q)) * (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q)

/-- Auxiliary series $f_4(q)$ (`main.tex` lines 877–883). -/
noncomputable def seriesF4 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  1 / (4 * jSeries 1 q) * (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) *
      phiSeries q ^ 2 +
    1 / jSeries 1 q * seriesA0 q *
      (seriesB1 q * psiSeries q ^ 2 - seriesB0 q * psiSeries (q ^ 2) ^ 2) -
    q / jSeries 1 q * seriesA2 q * seriesB2 q * psiSeries (q ^ 2) ^ 2 +
    q ^ 2 / jSeries 1 q * seriesA2 q * seriesB3 q * psiSeries q ^ 2

/-- Defining formula for `seriesF1`. -/
theorem seriesF1_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesF1 q = 1 / (4 * jSeries 1 q) * seriesA0 q * seriesB0 q +
      q / (4 * jSeries 1 q) * seriesA2 q * seriesB2 q := by rfl

/-- Defining formula for `seriesF2`. -/
theorem seriesF2_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesF2 q =
      -(1 / (4 * jSeries 1 q)) * seriesA0 q * seriesB0 q * phiSeries q ^ 2 -
        q / jSeries 1 q *
          (1 / 4 * seriesA2 q * seriesB2 q * phiSeries q ^ 2 +
            seriesA2 q * seriesB1 q * psiSeries q ^ 2 -
            (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) * psiSeries (q ^ 2) ^ 2) -
        q ^ 2 / jSeries 1 q * seriesA0 q * seriesB3 q * psiSeries q ^ 2 := by rfl

/-- Defining formula for `seriesF3`. -/
theorem seriesF3_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesF3 q =
      -(1 / (4 * jSeries 1 q)) * (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) := by rfl

/-- Defining formula for `seriesF4`. -/
theorem seriesF4_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesF4 q =
      1 / (4 * jSeries 1 q) * (seriesA0 q * seriesB2 q + seriesA2 q * seriesB0 q) *
          phiSeries q ^ 2 +
        1 / jSeries 1 q * seriesA0 q *
          (seriesB1 q * psiSeries q ^ 2 - seriesB0 q * psiSeries (q ^ 2) ^ 2) -
        q / jSeries 1 q * seriesA2 q * seriesB2 q * psiSeries (q ^ 2) ^ 2 +
        q ^ 2 / jSeries 1 q * seriesA2 q * seriesB3 q * psiSeries q ^ 2 := by rfl

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `seriesF1` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesF1 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesF1 q) = seriesF1 (substAlgHom hφ hφ₀ q) := by
  simp only [seriesF1_def, map_add, map_mul, map_div₀, map_one, map_ofNat,
    substAlgHom_jSeries hφ hφ₀ one_pos hq, substAlgHom_seriesA0 hφ hφ₀ hq,
    substAlgHom_seriesA2 hφ hφ₀ hq, substAlgHom_seriesB0 hφ hφ₀ hq,
    substAlgHom_seriesB2 hφ hφ₀ hq]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `seriesF2` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesF2 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesF2 q) = seriesF2 (substAlgHom hφ hφ₀ q) := by
  have hq2 : 0 < (q ^ 2).orderTop := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le (orderTop_pow_ge_nat hq0 hq 2)
  simp only [seriesF2_def, map_add, map_sub, map_neg, map_mul, map_div₀, map_pow, map_one,
    map_ofNat, substAlgHom_jSeries hφ hφ₀ one_pos hq, substAlgHom_seriesA0 hφ hφ₀ hq,
    substAlgHom_seriesA2 hφ hφ₀ hq, substAlgHom_seriesB0 hφ hφ₀ hq,
    substAlgHom_seriesB1 hφ hφ₀ hq, substAlgHom_seriesB2 hφ hφ₀ hq,
    substAlgHom_seriesB3 hφ hφ₀ hq, substAlgHom_phiSeries hφ hφ₀ hq,
    substAlgHom_psiSeries hφ hφ₀ hq, substAlgHom_psiSeries hφ hφ₀ hq2]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `seriesF3` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesF3 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesF3 q) = seriesF3 (substAlgHom hφ hφ₀ q) := by
  simp only [seriesF3_def, map_add, map_neg, map_mul, map_div₀, map_one, map_ofNat,
    substAlgHom_jSeries hφ hφ₀ one_pos hq, substAlgHom_seriesA0 hφ hφ₀ hq,
    substAlgHom_seriesA2 hφ hφ₀ hq, substAlgHom_seriesB0 hφ hφ₀ hq,
    substAlgHom_seriesB2 hφ hφ₀ hq]

open TauCeti.LaurentSeries in
/-- `substAlgHom` commutes with `seriesF4` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesF4 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesF4 q) = seriesF4 (substAlgHom hφ hφ₀ q) := by
  have hq2 : 0 < (q ^ 2).orderTop := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le (orderTop_pow_ge_nat hq0 hq 2)
  simp only [seriesF4_def, map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat,
    substAlgHom_jSeries hφ hφ₀ one_pos hq, substAlgHom_seriesA0 hφ hφ₀ hq,
    substAlgHom_seriesA2 hφ hφ₀ hq, substAlgHom_seriesB0 hφ hφ₀ hq,
    substAlgHom_seriesB1 hφ hφ₀ hq, substAlgHom_seriesB2 hφ hφ₀ hq,
    substAlgHom_seriesB3 hφ hφ₀ hq, substAlgHom_phiSeries hφ hφ₀ hq,
    substAlgHom_psiSeries hφ hφ₀ hq, substAlgHom_psiSeries hφ hφ₀ hq2]

/-- **Decomposition of $M_\omega(1, 4, 4n) - M_\omega(3, 4, 4n)$ into $f_1 + f_2$**
(`main.tex` `\eqref{v-11}`). -/
theorem mOmegaMod4_4n_eq_f1_add_f2 :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((mOmegaMod4_4n_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) = seriesF1 q + seriesF2 q := by
  intro q
  rw [lemma_L_1_v1, seriesF1_def, seriesF2_def]
  ring

/-- **Decomposition of $M_\omega(1, 4, 4n + 2) - M_\omega(3, 4, 4n + 2)$ into $f_3 + f_4$**
(`main.tex` `\eqref{v-22}`). -/
theorem mOmegaMod4_4n_add_2_eq_f3_add_f4 :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((mOmegaMod4_4n_add_2_series ℚ : ℚ⟦X⟧) : ℚ⸨X⸩) = seriesF3 q + seriesF4 q := by
  intro q
  rw [lemma_L_1_v2, seriesF3_def, seriesF4_def]
  ring

end SeriesF

/-! ### Section 4: Auxiliary Product-Quotient Series `R_1`, `R_2`, and `R_{2,\mathrm{lit}}` -/

section SeriesR

/-- Product-quotient series $R_1(q)$ in Theorem 3.1 (`main.tex` line 513). -/
noncomputable def seriesR1 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  (qBracket (-q ^ 3) (q ^ 8) ^ 2 / qBracket (-1) (q ^ 8) -
      q ^ 2 * qBracket (-q) (q ^ 8) ^ 2 / qBracket (-q ^ 4) (q ^ 8)) *
    (qBracket (q ^ 2) (q ^ 8) * jSeries 8 q ^ 3 /
      (2 * (qBracket (-q ^ 2) (q ^ 8) * qBracket (q ^ 3) (q ^ 8)) * jSeries 1 q ^ 2))

/-- Defining formula for `seriesR1`. -/
theorem seriesR1_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesR1 q =
      (qBracket (-q ^ 3) (q ^ 8) ^ 2 / qBracket (-1) (q ^ 8) -
          q ^ 2 * qBracket (-q) (q ^ 8) ^ 2 / qBracket (-q ^ 4) (q ^ 8)) *
        (qBracket (q ^ 2) (q ^ 8) * jSeries 8 q ^ 3 /
          (2 * (qBracket (-q ^ 2) (q ^ 8) * qBracket (q ^ 3) (q ^ 8)) * jSeries 1 q ^ 2)) := by
  rfl

/-- Product-quotient series $R_2(q)$ in Theorem 3.1 (`main.tex` lines 515–529, with the missing
comma in `[q^2, -q^3, -q^3; q^8]_\infty` on line 520 restored). -/
noncomputable def seriesR2 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  ((qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8)) /
        (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
          qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
      2 * (qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
        (qBracket (-1) (q ^ 8) * qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
          qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
      3 * q * (qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8)) /
        (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
          qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
      2 * q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
        (qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
          qBracket (-q ^ 4) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
      q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
        (2 * (qBracket q (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
          qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8))) +
      3 * q ^ 3 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
        (2 * (qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
          qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)))) *
    (qBracket (q ^ 2) (q ^ 8) ^ 3 * jSeries 8 q ^ 5 /
      ((qBracket (-q ^ 2) (q ^ 8) * qBracket (q ^ 3) (q ^ 8)) * jSeries 1 q ^ 2))

/-- Defining formula for `seriesR2`. -/
theorem seriesR2_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesR2 q =
      ((qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8)) /
            (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
              qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
          2 * (qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
            (qBracket (-1) (q ^ 8) * qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
              qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
          3 * q *
              (qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8)) /
            (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
              qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
          2 * q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
            (qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
              qBracket (-q ^ 4) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
          q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
            (2 * (qBracket q (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
              qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8))) +
          3 * q ^ 3 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
            (2 * (qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
              qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)))) *
        (qBracket (q ^ 2) (q ^ 8) ^ 3 * jSeries 8 q ^ 5 /
          ((qBracket (-q ^ 2) (q ^ 8) * qBracket (q ^ 3) (q ^ 8)) * jSeries 1 q ^ 2)) := by
  rfl

/-- Literal compiled-TeX variant of $R_2(q)$ (`main.tex` line 520 verbatim, with
`[q^2, -q^3 - q^3; q^8]_\infty` in the third summand). -/
noncomputable def seriesR2Literal {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  ((qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8)) /
        (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
          qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
      2 * (qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
        (qBracket (-1) (q ^ 8) * qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
          qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
      3 * q * (qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3 - q ^ 3) (q ^ 8)) /
        (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
          qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
      2 * q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
        (qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
          qBracket (-q ^ 4) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
      q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
        (2 * (qBracket q (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
          qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8))) +
      3 * q ^ 3 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
        (2 * (qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
          qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)))) *
    (qBracket (q ^ 2) (q ^ 8) ^ 3 * jSeries 8 q ^ 5 /
      ((qBracket (-q ^ 2) (q ^ 8) * qBracket (q ^ 3) (q ^ 8)) * jSeries 1 q ^ 2))

/-- Defining formula for `seriesR2Literal`. -/
theorem seriesR2Literal_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesR2Literal q =
      ((qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8)) /
            (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
              qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
          2 * (qBracket (-q ^ 3) (q ^ 8) * qBracket (-q ^ 3) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
            (qBracket (-1) (q ^ 8) * qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
              qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
          3 * q * (qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 3 - q ^ 3) (q ^ 8)) /
            (2 * (qBracket (-1) (q ^ 8) * qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
              qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8))) -
          2 * q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 4) (q ^ 8)) /
            (qBracket (-1) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) *
              qBracket (-q ^ 4) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)) -
          q ^ 2 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
            (2 * (qBracket q (q ^ 8) * qBracket q (q ^ 8) * qBracket q (q ^ 8) *
              qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8))) +
          3 * q ^ 3 * (qBracket (-q) (q ^ 8) * qBracket (-q) (q ^ 8) * qBracket (q ^ 2) (q ^ 8)) /
            (2 * (qBracket q (q ^ 8) * qBracket (q ^ 3) (q ^ 8) * qBracket (q ^ 3) (q ^ 8) *
              qBracket (q ^ 3) (q ^ 8) * qBracket (-q ^ 4) (q ^ 8)))) *
        (qBracket (q ^ 2) (q ^ 8) ^ 3 * jSeries 8 q ^ 5 /
          ((qBracket (-q ^ 2) (q ^ 8) * qBracket (q ^ 3) (q ^ 8)) * jSeries 1 q ^ 2)) := by
  rfl

end SeriesR

end Papers.arxiv_2307_09853
