module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Stewart, "On sequences of integers
   with small prime factors", arXiv:2308.02444, https://arxiv.org/abs/2308.02444. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Primorial
public import Papers.arxiv_2308_02444.Defs
public import TauCeti.NumberTheory.AbcConjecture

import Papers.arxiv_2308_02444.LinearFormLog

/-!
# Conditional Gap Lower Bound and Divergence under the abc Conjecture

This module formalizes Section 4 (Theorem 2) and the conditional gap-divergence deduction from
Section 1 of C. L. Stewart, *On sequences of integers with small prime factors*
(`main.tex`), proved under standard Lean axioms:

* `Nat.prod_primesLE_floor_lt_exp_mul` and `Nat.exists_prod_primesLE_floor_lt_exp_mul`: explicit
  primorial upper bound $\prod_{p \le x} p < e^{2 x}$ for all $x \ge 3$, deduced from the
  primorial bound $\lfloor x \rfloor_+ \# \le 4^{\lfloor x \rfloor_+}$ and $4 < e^2$;
* `Nat.exists_uniform_smoothSeq_gap_lower_bound_of_abcConjecture`,
  `Nat.exists_smoothSeq_gap_lower_bound_of_abcConjecture`, and
  `Nat.exists_isSmoothSeq_gap_lower_bound_of_abcConjecture`: assuming `TauCeti.AbcConjecture`, for
  every $\varepsilon > 0$ there exist $c_1(\varepsilon) > 0$ (depending only on $\varepsilon$) and
  an absolute constant $c_2 > 0$ such that every nondecreasing function $y : (0, \infty) \to
  [3, \infty)$ and every $i \ge 1$ satisfy
  $$n_{i+1} - n_i > \frac{c_1(\varepsilon) n_i^{1 - \varepsilon}}{\exp(c_2 y(n_{i+1}))};$$
* `Real.isLittleO_exp_mul_of_isLittleO_log`,
  `Nat.tendsto_smoothSeq_gap_atTop_of_abcConjecture`,
  `Nat.tendsto_smoothSeq_sub_atTop_of_abcConjecture`,
  `Nat.tendsto_isSmoothSeq_gap_atTop_of_abcConjecture`, and
  `Nat.tendsto_isSmoothSeq_sub_atTop_of_abcConjecture`: assuming `TauCeti.AbcConjecture`, whenever
  $y(n) = o(\log n)$ we have $\exp(c_2 y(n)) = o(n)$ and $\lim_{i \to \infty} (n_{i+1} - n_i) =
  \infty$.

## Main declarations

- `Nat.prod_primesLE_floor_lt_exp_mul`, `Nat.exists_prod_primesLE_floor_lt_exp_mul`: prime-product
  upper bound $\prod_{p \le x} p < e^{2 x}$ for $x \ge 3$.
- `Nat.exists_uniform_smoothSeq_gap_lower_bound_of_abcConjecture`: conditional lower bound on
  $n_{i+1} - n_i$ with $c_2 > 0$ absolute and $c_1 > 0$ depending only on $\varepsilon$.
- `Nat.exists_smoothSeq_gap_lower_bound_of_abcConjecture`,
  `Nat.exists_isSmoothSeq_gap_lower_bound_of_abcConjecture`: specializations of the conditional gap
  lower bound to a fixed smoothness threshold $y$ and to any sequence satisfying `Nat.IsSmoothSeq`.
- `Real.isLittleO_exp_mul_of_isLittleO_log`: subpolynomial growth $\exp(c_2 y(n)) = o(n)$ when
  $y(n) = o(\log n)$.
- `Nat.tendsto_smoothSeq_gap_atTop_of_abcConjecture`,
  `Nat.tendsto_smoothSeq_sub_atTop_of_abcConjecture`,
  `Nat.tendsto_isSmoothSeq_gap_atTop_of_abcConjecture`,
  `Nat.tendsto_isSmoothSeq_sub_atTop_of_abcConjecture`: divergence of consecutive gaps
  $n_{i+1} - n_i \to \infty$ under `TauCeti.AbcConjecture` and $y(n) = o(\log n)$.

## Source correspondence

- Section 4, Eq. `\label{26}` (lines 425–428, $\prod_{p \le y(n_{i+1})} p < e^{c_2 y(n_{i+1})}$):
  `Nat.prod_primesLE_floor_lt_exp_mul`, `Nat.exists_prod_primesLE_floor_lt_exp_mul`.
- Section 1, Theorem 2 (`\label{Theorem 2}`, Eq. `\label{8}`, lines 176–183) and Section 4, Eqs.
  `\label{24}`–`\label{26}` (lines 407–430):
  `Nat.exists_uniform_smoothSeq_gap_lower_bound_of_abcConjecture`,
  `Nat.exists_smoothSeq_gap_lower_bound_of_abcConjecture`,
  `Nat.exists_isSmoothSeq_gap_lower_bound_of_abcConjecture`.
- Section 1, Eq. `\label{5}` $\Rightarrow$ Eq. `\label{eq1}` (lines 139–142 & 185–188,
  $\exp(c_2 y(n)) = o(n)$ and $\lim_{i \to \infty} (n_{i+1} - n_i) = \infty$):
  `Real.isLittleO_exp_mul_of_isLittleO_log`,
  `Nat.tendsto_smoothSeq_gap_atTop_of_abcConjecture`,
  `Nat.tendsto_smoothSeq_sub_atTop_of_abcConjecture`,
  `Nat.tendsto_isSmoothSeq_gap_atTop_of_abcConjecture`,
  `Nat.tendsto_isSmoothSeq_sub_atTop_of_abcConjecture`.

## Formalization notes

None.
-/

public section

namespace Nat

private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hpow : (3 / 2 : ℝ) ^ 4 ≤ Real.exp (1 / 2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hhalf 4
  rw [← Real.exp_nat_mul] at hpow
  have hexp : Real.exp ((4 : ℕ) * (1 / 2 : ℝ)) = Real.exp 2 := by congr 1; norm_num
  rw [hexp] at hpow
  norm_num at hpow
  linarith

/-- For every real $x \ge 3$, the product of all primes at most $x$ is strictly less than
$e^{2 x}$. -/
theorem prod_primesLE_floor_lt_exp_mul {x : ℝ} (hx : 3 ≤ x) :
    ((∏ p ∈ Nat.primesLE ⌊x⌋₊, p : ℕ) : ℝ) < Real.exp (2 * x) := by
  have hfl_pos : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hprim : ∏ p ∈ Nat.primesLE ⌊x⌋₊, p ≤ 4 ^ ⌊x⌋₊ := by
    simpa only [primorial_eq_prod_primesLE] using primorial_le_four_pow ⌊x⌋₊
  have hcast : ((∏ p ∈ Nat.primesLE ⌊x⌋₊, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ ⌊x⌋₊ := by
    exact_mod_cast hprim
  have hpow_lt : (4 : ℝ) ^ ⌊x⌋₊ < Real.exp 2 ^ ⌊x⌋₊ :=
    pow_lt_pow_left₀ four_lt_exp_two (by norm_num) (by omega)
  have hexp_le : Real.exp 2 ^ ⌊x⌋₊ ≤ Real.exp (2 * x) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    linarith
  exact (hcast.trans_lt hpow_lt).trans_le hexp_le

/-- There exists an absolute positive constant $c_2 > 0$ such that $\prod_{p \le x} p < e^{c_2 x}$
for all $x \ge 3$. -/
theorem exists_prod_primesLE_floor_lt_exp_mul :
    ∃ c₂ > 0, ∀ {x : ℝ}, 3 ≤ x →
      ((∏ p ∈ Nat.primesLE ⌊x⌋₊, p : ℕ) : ℝ) < Real.exp (c₂ * x) :=
  ⟨2, two_pos, fun hx ↦ prod_primesLE_floor_lt_exp_mul hx⟩

/-- Assuming `TauCeti.AbcConjecture`, there exists an absolute constant $c_2 > 0$ such that for
every $\varepsilon > 0$ there is a constant $c_1 > 0$ (depending only on $\varepsilon$) with
$c_1 n_i^{1 - \varepsilon} / \exp(c_2 y(n_{i+1})) < n_{i+1} - n_i$ for every nondecreasing function
$y : (0, \infty) \to [3, \infty)$ and every $i \ge 1$, where $n_i = \mathrm{smoothSeq}\ y\ i$. -/
theorem exists_uniform_smoothSeq_gap_lower_bound_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture) :
    ∃ c₂ > 0, ∀ {ε : ℝ}, 0 < ε → ∃ c₁ > 0, ∀ (y : ℝ → ℝ),
      MonotoneOn y (Set.Ioi 0) →
      (∀ x > 0, 3 ≤ y x) →
      ∀ i ≥ 1,
        c₁ * (Nat.smoothSeq y i : ℝ) ^ (1 - ε) /
            Real.exp (c₂ * y (Nat.smoothSeq y (i + 1))) <
          (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i := by
  refine ⟨2, two_pos, fun {ε} hε ↦ ?_⟩
  obtain ⟨c, hc_pos, hc_abc⟩ := TauCeti.abcConjecture_iff_pairwise_coprime_pos.mp hAbc ε hε
  let c' : ℝ := max c 1
  have hc'_ge1 : 1 ≤ c' := le_max_right c 1
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one hc'_ge1
  let r : ℝ := 1 / (1 + ε)
  have hr_pos : 0 < r := by positivity
  have hr_le1 : r ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let c₁ : ℝ := (c' ^ r)⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr (Real.rpow_pos_of_pos hc'_pos r)
  refine ⟨c₁, hc₁_pos, fun y hy_mono hy_ge i hi ↦ ?_⟩
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  set a : ℕ := Nat.smoothSeq y i
  set b : ℕ := Nat.smoothSeq y (i + 1)
  set t : ℕ := b - a
  set g : ℕ := a.gcd b
  have ha_pos : 0 < a := Nat.smoothSeq_pos hy2 hi
  have hab : a < b := Nat.strictMono_smoothSeq hy2 (Nat.lt_succ_self i)
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have ht_pos : 0 < t := Nat.sub_pos_of_lt hab
  have hab_eq : a + t = b := Nat.add_sub_of_le hab.le
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_pos
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a b
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a b
  have hg_dvd_t : g ∣ t := (Nat.dvd_add_right hg_dvd_a).mp (hab_eq ▸ hg_dvd_b)
  set x : ℕ := a / g
  set y' : ℕ := t / g
  set z : ℕ := b / g
  have hx_mul : x * g = a := Nat.div_mul_cancel hg_dvd_a
  have hy'_mul : y' * g = t := Nat.div_mul_cancel hg_dvd_t
  have hz_mul : z * g = b := Nat.div_mul_cancel hg_dvd_b
  have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx_mul; omega
  have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hy'_mul; omega
  have hz_pos : 0 < z := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hz_mul; omega
  have hxyz : x + y' = z := by
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    rw [add_mul, hx_mul, hy'_mul, hz_mul, hab_eq]
  have hxz : x.Coprime z := Nat.coprime_div_gcd_div_gcd hg_pos
  have hxy' : x.Coprime y' := Nat.coprime_self_add_right.mp (hxyz ▸ hxz)
  have hy'z : y'.Coprime z := by
    rw [← hxyz, add_comm]
    exact Nat.coprime_self_add_right.mpr hxy'.symm
  have ha_R_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
  have hb_R_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hyb_ge3 : 3 ≤ y b := hy_ge b hb_R_pos
  have hya_ge1 : 1 ≤ y a := by linarith [hy_ge a ha_R_pos]
  have hyb_ge1 : 1 ≤ y b := by linarith
  have hya_le_yb : y a ≤ y b := hy_mono ha_R_pos hb_R_pos (Nat.cast_le.mpr hab.le)
  have ha_mem : a ∈ Nat.smoothSeqSet y := Nat.smoothSeq_mem_smoothSeqSet hy2 hi
  have hb_mem : b ∈ Nat.smoothSeqSet y := Nat.smoothSeq_mem_smoothSeqSet hy2 (by omega)
  let P_set : Finset ℕ := Nat.primesLE ⌊y b⌋₊
  have hpf_sub : (x * y' * z).primeFactors ⊆ y'.primeFactors ∪ P_set := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hp_pr, hp_dvd, _⟩
    rw [Finset.mem_union]
    rcases hp_pr.dvd_mul.mp hp_dvd with hxy_dvd | hz_dvd
    · rcases hp_pr.dvd_mul.mp hxy_dvd with hx_dvd | hy'_dvd
      · right
        have hpa : p ∣ a := hx_dvd.trans ⟨g, hx_mul.symm⟩
        have hple : (p : ℝ) ≤ y a :=
          ((Nat.mem_smoothSeqSet_iff_prime_dvd hya_ge1).mp ha_mem).2 p hp_pr hpa
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hple.trans hya_le_yb), hp_pr⟩
      · left
        exact Nat.mem_primeFactors.mpr ⟨hp_pr, hy'_dvd, hy'_pos.ne'⟩
    · right
      have hpb : p ∣ b := hz_dvd.trans ⟨g, hz_mul.symm⟩
      have hple : (p : ℝ) ≤ y b :=
        ((Nat.mem_smoothSeqSet_iff_prime_dvd hyb_ge1).mp hb_mem).2 p hp_pr hpb
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hple, hp_pr⟩
  have hone_le_union : ∀ p ∈ y'.primeFactors ∪ P_set, 1 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Nat.prime_of_mem_primeFactors hp1).one_lt.le
    · exact (Nat.prime_of_mem_primesLE hp2).one_lt.le
  have hrad_le :
      ∏ p ∈ (x * y' * z).primeFactors, p ≤ y' * ∏ p ∈ P_set, p := by
    have h1 : ∏ p ∈ (x * y' * z).primeFactors, p ≤ ∏ p ∈ y'.primeFactors ∪ P_set, p :=
      Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun p hp _ ↦ hone_le_union p hp
    have hinter_pos : 0 < ∏ p ∈ y'.primeFactors ∩ P_set, p :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
    have h2 : ∏ p ∈ y'.primeFactors ∪ P_set, p ≤
        (∏ p ∈ y'.primeFactors, p) * ∏ p ∈ P_set, p := by
      rw [← Finset.prod_union_inter]
      exact Nat.le_mul_of_pos_right _ hinter_pos
    have h3 : ∏ p ∈ y'.primeFactors, p ≤ y' :=
      Nat.le_of_dvd hy'_pos (Nat.prod_primeFactors_dvd y')
    exact h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
  set P_nat : ℕ := ∏ p ∈ P_set, p
  have hP_pos : 0 < P_nat := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos
  have hP_R_pos : (0 : ℝ) < P_nat := Nat.cast_pos.mpr hP_pos
  have habc_step : (x : ℝ) < c' * ((y' : ℝ) * P_nat) ^ (1 + ε) := by
    have hlt_z : (z : ℝ) < c * ((∏ p ∈ (x * y' * z).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) :=
      hc_abc x y' z hx_pos hy'_pos hz_pos hxy' hxz hy'z hxyz
    have hxz_lt : (x : ℝ) < z := Nat.cast_lt.mpr (by omega)
    have hrad_R :
        ((∏ p ∈ (x * y' * z).primeFactors, p : ℕ) : ℝ) ≤ (y' : ℝ) * P_nat := by
      exact_mod_cast hrad_le
    have hrpow_le :
        ((∏ p ∈ (x * y' * z).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) ≤
          ((y' : ℝ) * P_nat) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_R (by positivity)
    have hc_le : c ≤ c' := le_max_left c 1
    calc (x : ℝ) < z := hxz_lt
      _ < c * ((∏ p ∈ (x * y' * z).primeFactors, p : ℕ) : ℝ) ^ (1 + ε) := hlt_z
      _ ≤ c' * ((y' : ℝ) * P_nat) ^ (1 + ε) :=
          mul_le_mul hc_le hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc'_pos.le
  have hx_div_lt : (x : ℝ) / c' < ((y' : ℝ) * P_nat) ^ (1 + ε) := by
    rw [div_lt_iff₀ hc'_pos, mul_comm]
    exact habc_step
  have hy'P_pos : 0 < (y' : ℝ) * P_nat := mul_pos (Nat.cast_pos.mpr hy'_pos) hP_R_pos
  have hrpow_lt : ((x : ℝ) / c') ^ r < (y' : ℝ) * P_nat := by
    have h1 := Real.rpow_lt_rpow (div_nonneg (Nat.cast_nonneg x) hc'_pos.le) hx_div_lt hr_pos
    rwa [← Real.rpow_mul hy'P_pos.le, mul_one_div_cancel (by positivity : 1 + ε ≠ 0),
      Real.rpow_one] at h1
  have hg_ge1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr hg_pos
  have hg_rpow_le : (g : ℝ) ^ r ≤ g := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hg_ge1 hr_le1
  have ha_eq_gx : (a : ℝ) = (g : ℝ) * x := by
    exact_mod_cast (mul_comm g x).trans hx_mul |>.symm
  have ht_eq_gy' : (t : ℝ) = (g : ℝ) * y' := by
    exact_mod_cast (mul_comm g y').trans hy'_mul |>.symm
  have heq25 : ((a : ℝ) / c') ^ r < (t : ℝ) * P_nat := by
    calc ((a : ℝ) / c') ^ r
        = ((g : ℝ) * ((x : ℝ) / c')) ^ r := by rw [ha_eq_gx, mul_div_assoc]
      _ = (g : ℝ) ^ r * ((x : ℝ) / c') ^ r :=
          Real.mul_rpow (Nat.cast_nonneg g) (div_nonneg (Nat.cast_nonneg x) hc'_pos.le)
      _ ≤ (g : ℝ) * ((x : ℝ) / c') ^ r :=
          mul_le_mul_of_nonneg_right hg_rpow_le
            (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg x) hc'_pos.le) r)
      _ < (g : ℝ) * ((y' : ℝ) * P_nat) :=
          mul_lt_mul_of_pos_left hrpow_lt (Nat.cast_pos.mpr hg_pos)
      _ = (t : ℝ) * P_nat := by rw [← mul_assoc, ← ht_eq_gy']
  have hexp_le : 1 - ε ≤ r := by
    rw [le_div_iff₀ (by positivity : 0 < 1 + ε)]
    nlinarith [sq_nonneg ε]
  have ha_ge1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha_pos
  have ha_rpow_le : (a : ℝ) ^ (1 - ε) ≤ (a : ℝ) ^ r :=
    Real.rpow_le_rpow_of_exponent_le ha_ge1 hexp_le
  have hc₁_mul_le : c₁ * (a : ℝ) ^ (1 - ε) ≤ ((a : ℝ) / c') ^ r := by
    calc c₁ * (a : ℝ) ^ (1 - ε)
        ≤ c₁ * (a : ℝ) ^ r := mul_le_mul_of_nonneg_left ha_rpow_le hc₁_pos.le
      _ = (a : ℝ) ^ r / c' ^ r := by rw [div_eq_inv_mul]
      _ = ((a : ℝ) / c') ^ r := (Real.div_rpow (Nat.cast_nonneg a) hc'_pos.le r).symm
  have hP_lt_exp : (P_nat : ℝ) < Real.exp (2 * y b) :=
    prod_primesLE_floor_lt_exp_mul hyb_ge3
  have ht_R_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have hmain_mul : c₁ * (a : ℝ) ^ (1 - ε) < (t : ℝ) * Real.exp (2 * y b) :=
    (hc₁_mul_le.trans_lt heq25).trans (mul_lt_mul_of_pos_left hP_lt_exp ht_R_pos)
  rw [div_lt_iff₀ (Real.exp_pos _), ← Nat.cast_sub hab.le]
  exact hmain_mul

/-- Assuming `TauCeti.AbcConjecture`, for any nondecreasing function
$y : (0, \infty) \to [3, \infty)$ and any $\varepsilon > 0$, there exist constants $c_1 > 0$ and
$c_2 > 0$ such that $c_1 n_i^{1 - \varepsilon} / \exp(c_2 y(n_{i+1})) < n_{i+1} - n_i$ for all
$i \ge 1$, where $n_i = \mathrm{smoothSeq}\ y\ i$. -/
theorem exists_smoothSeq_gap_lower_bound_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture)
    (y : ℝ → ℝ) (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ i ≥ 1,
      c₁ * (Nat.smoothSeq y i : ℝ) ^ (1 - ε) /
          Real.exp (c₂ * y (Nat.smoothSeq y (i + 1))) <
        (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i := by
  obtain ⟨c₂, hc₂, hunif⟩ := exists_uniform_smoothSeq_gap_lower_bound_of_abcConjecture hAbc
  obtain ⟨c₁, hc₁, hbound⟩ := hunif hε
  exact ⟨c₁, hc₁, c₂, hc₂, hbound y hy_mono hy_ge⟩

/-- Assuming `TauCeti.AbcConjecture`, for any nondecreasing function
$y : (0, \infty) \to [3, \infty)$, any sequence $n : \mathbb{N} \to \mathbb{N}$ satisfying
`Nat.IsSmoothSeq y n`, and any $\varepsilon > 0$, there exist constants $c_1 > 0$ and $c_2 > 0$
such that $c_1 n_i^{1 - \varepsilon} / \exp(c_2 y(n_{i+1})) < n_{i+1} - n_i$ for all $i \ge 1$. -/
theorem exists_isSmoothSeq_gap_lower_bound_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture)
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {n : ℕ → ℕ} (hn : Nat.IsSmoothSeq y n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ i ≥ 1,
      c₁ * (n i : ℝ) ^ (1 - ε) / Real.exp (c₂ * y (n (i + 1))) <
        (n (i + 1) : ℝ) - n i := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  obtain ⟨c₁, hc₁, c₂, hc₂, hbound⟩ :=
    exists_smoothSeq_gap_lower_bound_of_abcConjecture hAbc y hy_mono hy_ge hε
  refine ⟨c₁, hc₁, c₂, hc₂, fun i hi ↦ ?_⟩
  rw [hn.eq_smoothSeq hy2 hi, hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]
  exact hbound i hi

end Nat

namespace Real

/-- If $y(n) = o(\log n)$ along `Filter.atTop` on $\mathbb{N}$, then $\exp(c_2 y(n)) = o(n)$ for
every $c_2 > 0$. -/
theorem isLittleO_exp_mul_of_isLittleO_log {y : ℝ → ℝ}
    (hy_o : (fun n : ℕ ↦ y n) =o[Filter.atTop] (fun n : ℕ ↦ Real.log n))
    {c₂ : ℝ} (hc₂ : 0 < c₂) :
    (fun n : ℕ ↦ Real.exp (c₂ * y n)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hbound := hy_o.bound (div_pos one_half_pos hc₂)
  filter_upwards [hbound, Filter.eventually_ge_atTop (⌈1 / ε ^ 2⌉₊ + 1)] with n hn_y hn_ge
  have hn_pos : 0 < n := by omega
  have hn_R_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_R_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg hn_R_ge1
  have hy_le : y n ≤ (1 / 2 / c₂) * Real.log n := by
    have h1 : y n ≤ ‖y n‖ := le_abs_self (y n)
    rw [Real.norm_of_nonneg hlog_nn] at hn_y
    exact h1.trans hn_y
  have hcy_le : c₂ * y n ≤ (1 / 2 : ℝ) * Real.log n := by
    have hmul := mul_le_mul_of_nonneg_left hy_le hc₂.le
    have hcancel : c₂ * (1 / 2 / c₂ * Real.log n) = (1 / 2 : ℝ) * Real.log n := by
      field_simp
    linarith
  have hexp_le : Real.exp (c₂ * y n) ≤ Real.exp ((1 / 2 : ℝ) * Real.log n) :=
    Real.exp_le_exp.mpr hcy_le
  set u : ℝ := Real.exp ((1 / 2 : ℝ) * Real.log n)
  have hu_nn : 0 ≤ u := (Real.exp_pos _).le
  have hu_sq : u ^ 2 = n := by
    calc u ^ 2 = Real.exp ((2 : ℕ) * ((1 / 2 : ℝ) * Real.log n)) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (Real.log n) := by congr 1; push_cast; ring
      _ = n := Real.exp_log hn_R_pos
  have hinv_le : 1 / ε ^ 2 ≤ (n : ℝ) := by
    have hceil : (1 / ε ^ 2 : ℝ) ≤ ⌈1 / ε ^ 2⌉₊ := Nat.le_ceil _
    have hge_R : (⌈1 / ε ^ 2⌉₊ : ℝ) ≤ n := by exact_mod_cast Nat.le_of_succ_le hn_ge
    exact hceil.trans hge_R
  have h1_le_eps : 1 ≤ ε ^ 2 * n := by
    rw [div_le_iff₀ (by positivity)] at hinv_le
    linarith
  have hu_le_eps : u ≤ ε * n := by
    have hsq_le : u ^ 2 ≤ (ε * n) ^ 2 := by
      calc u ^ 2 = 1 * (n : ℝ) := by rw [hu_sq, one_mul]
        _ ≤ (ε ^ 2 * n) * n := mul_le_mul_of_nonneg_right h1_le_eps hn_R_pos.le
        _ = (ε * n) ^ 2 := by ring
    have heps_n_nn : 0 ≤ ε * (n : ℝ) := by positivity
    nlinarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hn_R_pos.le]
  exact hexp_le.trans hu_le_eps

end Real

namespace Nat

/-- Assuming `TauCeti.AbcConjecture`, for any nondecreasing function
$y : (0, \infty) \to [3, \infty)$ satisfying $y(n) = o(\log n)$, the consecutive gaps
$(n_{i+1} : \mathbb{R}) - n_i$ of $n_i = \mathrm{smoothSeq}\ y\ i$ tend to $+\infty$ as
$i \to \infty$. -/
theorem tendsto_smoothSeq_gap_atTop_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture)
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    (hy_o : (fun n : ℕ ↦ y n) =o[Filter.atTop] (fun n : ℕ ↦ Real.log n)) :
    Filter.Tendsto
      (fun i : ℕ ↦ (Nat.smoothSeq y (i + 1) : ℝ) - Nat.smoothSeq y i)
      Filter.atTop Filter.atTop := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  obtain ⟨c₁, hc₁, c₂, hc₂, hgap⟩ :=
    exists_smoothSeq_gap_lower_bound_of_abcConjecture hAbc y hy_mono hy_ge
      (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hy_o.bound (by positivity : 0 < (1 / 8 : ℝ) / c₂))
  rw [Filter.tendsto_atTop]
  intro B
  let u : ℝ := max B 0 / c₁
  have hu_nn : 0 ≤ u := by positivity
  let K : ℕ := max (max M 2) (⌈u ^ 4⌉₊ + 1)
  refine Filter.eventually_atTop.mpr ⟨K, fun i hi ↦ ?_⟩
  have hi_M : M ≤ i := le_trans (le_trans (le_max_left M 2) (le_max_left _ _)) hi
  have hi_2 : 2 ≤ i := le_trans (le_trans (le_max_right M 2) (le_max_left _ _)) hi
  have hi_1 : 1 ≤ i := by omega
  have hi_u : ⌈u ^ 4⌉₊ + 1 ≤ i := le_trans (le_max_right _ _) hi
  set a : ℕ := Nat.smoothSeq y i
  set b : ℕ := Nat.smoothSeq y (i + 1)
  have hi_le_a : i ≤ a := Nat.le_smoothSeq hy2 i
  have ha_ge2 : 2 ≤ a := hi_2.trans hi_le_a
  have ha_pos : 0 < a := by omega
  have ha_R_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
  have hb_le_2a : b ≤ 2 * a := Nat.smoothSeq_succ_le_two_mul hy_mono hy2 hi_1
  have hb_pos : 0 < b := Nat.smoothSeq_pos hy2 (by omega)
  have hyb_le_y2a : y b ≤ y (2 * a : ℕ) :=
    hy_mono (Nat.cast_pos.mpr hb_pos) (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hb_le_2a)
  have h2a_ge_M : M ≤ 2 * a := by omega
  have hy2a_bound := hM (2 * a) h2a_ge_M
  have hlog2a_nn : 0 ≤ Real.log ((2 * a : ℕ) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hy2a_le : y (2 * a : ℕ) ≤ (1 / 8 / c₂) * Real.log ((2 * a : ℕ) : ℝ) := by
    have h1 : y (2 * a : ℕ) ≤ ‖y (2 * a : ℕ)‖ := le_abs_self _
    rw [Real.norm_of_nonneg hlog2a_nn] at hy2a_bound
    exact h1.trans hy2a_bound
  have h2a_le_sq : 2 * a ≤ a ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right a ha_ge2
  have hlog2a_le : Real.log ((2 * a : ℕ) : ℝ) ≤ 2 * Real.log a := by
    calc Real.log ((2 * a : ℕ) : ℝ)
        ≤ Real.log ((a ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr h2a_le_sq)
      _ = 2 * Real.log a := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hcyb_le : c₂ * y b ≤ (1 / 4 : ℝ) * Real.log a := by
    have hstep1 : c₂ * y b ≤ c₂ * ((1 / 8 / c₂) * Real.log ((2 * a : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hyb_le_y2a.trans hy2a_le) hc₂.le
    have hcancel :
        c₂ * ((1 / 8 / c₂) * Real.log ((2 * a : ℕ) : ℝ)) =
          (1 / 8 : ℝ) * Real.log ((2 * a : ℕ) : ℝ) := by
      field_simp
    linarith
  have hexp_le : Real.exp (c₂ * y b) ≤ (a : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos ha_R_pos, mul_comm (Real.log a)]
    exact Real.exp_le_exp.mpr hcyb_le
  have hquot_ge : c₁ * (a : ℝ) ^ (1 / 4 : ℝ) ≤
      c₁ * (a : ℝ) ^ (1 - (1 / 2 : ℝ)) / Real.exp (c₂ * y b) := by
    have hexp_sub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hexp_sub]
    have hdiv_ge :
        c₁ * (a : ℝ) ^ (1 / 2 : ℝ) / (a : ℝ) ^ (1 / 4 : ℝ) ≤
          c₁ * (a : ℝ) ^ (1 / 2 : ℝ) / Real.exp (c₂ * y b) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp_le
    have hsimp : c₁ * (a : ℝ) ^ (1 / 2 : ℝ) / (a : ℝ) ^ (1 / 4 : ℝ) =
        c₁ * (a : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_div_assoc, ← Real.rpow_sub ha_R_pos]
      norm_num
    rwa [hsimp] at hdiv_ge
  have hu4_le_a : u ^ 4 ≤ (a : ℝ) := by
    have hceil : u ^ 4 ≤ ⌈u ^ 4⌉₊ := Nat.le_ceil _
    have hge_R : (⌈u ^ 4⌉₊ : ℝ) ≤ a := by
      exact_mod_cast (Nat.le_of_succ_le hi_u).trans hi_le_a
    exact hceil.trans hge_R
  have hu_le_rpow : u ≤ (a : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hu_nn 4) hu4_le_a (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hu4_eq : (u ^ 4) ^ (1 / 4 : ℝ) = u := by
      rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu_nn]
      norm_num
    rwa [hu4_eq] at h1
  have hB_le : B ≤ c₁ * (a : ℝ) ^ (1 / 4 : ℝ) := by
    calc B ≤ max B 0 := le_max_left B 0
      _ = c₁ * u := by dsimp [u]; field_simp
      _ ≤ c₁ * (a : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hu_le_rpow hc₁.le
  exact (hB_le.trans hquot_ge).trans (hgap i hi_1).le

/-- Assuming `TauCeti.AbcConjecture`, for any nondecreasing function
$y : (0, \infty) \to [3, \infty)$ satisfying $y(n) = o(\log n)$, the natural-number gaps
$n_{i+1} - n_i$ of $n_i = \mathrm{smoothSeq}\ y\ i$ tend to $\infty$ as $i \to \infty$. -/
theorem tendsto_smoothSeq_sub_atTop_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture)
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    (hy_o : (fun n : ℕ ↦ y n) =o[Filter.atTop] (fun n : ℕ ↦ Real.log n)) :
    Filter.Tendsto
      (fun i : ℕ ↦ Nat.smoothSeq y (i + 1) - Nat.smoothSeq y i)
      Filter.atTop Filter.atTop := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  have hR := tendsto_smoothSeq_gap_atTop_of_abcConjecture hAbc hy_mono hy_ge hy_o
  rw [Filter.tendsto_atTop] at hR ⊢
  intro N
  filter_upwards [hR (N : ℝ)] with i hi
  have hmono : Nat.smoothSeq y i ≤ Nat.smoothSeq y (i + 1) :=
    (Nat.strictMono_smoothSeq hy2).monotone (Nat.le_succ i)
  rw [← Nat.cast_sub hmono] at hi
  exact Nat.cast_le.mp hi

/-- Assuming `TauCeti.AbcConjecture`, for any nondecreasing function
$y : (0, \infty) \to [3, \infty)$ satisfying $y(n) = o(\log n)$ and any sequence
$n : \mathbb{N} \to \mathbb{N}$ satisfying `Nat.IsSmoothSeq y n`, the real consecutive gaps
$(n_{i+1} : \mathbb{R}) - n_i$ tend to $+\infty$ as $i \to \infty$. -/
theorem tendsto_isSmoothSeq_gap_atTop_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture)
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {n : ℕ → ℕ} (hn : Nat.IsSmoothSeq y n)
    (hy_o : (fun m : ℕ ↦ y m) =o[Filter.atTop] (fun m : ℕ ↦ Real.log m)) :
    Filter.Tendsto (fun i : ℕ ↦ (n (i + 1) : ℝ) - n i) Filter.atTop Filter.atTop := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  refine (tendsto_smoothSeq_gap_atTop_of_abcConjecture hAbc hy_mono hy_ge hy_o).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  rw [hn.eq_smoothSeq hy2 hi, hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]

/-- Assuming `TauCeti.AbcConjecture`, for any nondecreasing function
$y : (0, \infty) \to [3, \infty)$ satisfying $y(n) = o(\log n)$ and any sequence
$n : \mathbb{N} \to \mathbb{N}$ satisfying `Nat.IsSmoothSeq y n`, the natural-number consecutive
gaps $n_{i+1} - n_i$ tend to $\infty$ as $i \to \infty$. -/
theorem tendsto_isSmoothSeq_sub_atTop_of_abcConjecture
    (hAbc : TauCeti.AbcConjecture)
    {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0)) (hy_ge : ∀ x > 0, 3 ≤ y x)
    {n : ℕ → ℕ} (hn : Nat.IsSmoothSeq y n)
    (hy_o : (fun m : ℕ ↦ y m) =o[Filter.atTop] (fun m : ℕ ↦ Real.log m)) :
    Filter.Tendsto (fun i : ℕ ↦ n (i + 1) - n i) Filter.atTop Filter.atTop := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy_ge x hx]
  refine (tendsto_smoothSeq_sub_atTop_of_abcConjecture hAbc hy_mono hy_ge hy_o).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  rw [hn.eq_smoothSeq hy2 hi, hn.eq_smoothSeq hy2 (by omega : 1 ≤ i + 1)]

end Nat

end
