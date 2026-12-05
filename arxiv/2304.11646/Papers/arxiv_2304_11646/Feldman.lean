module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent

import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fel'dman's Power-Gap Bound and Multiplicative Independence of Integer Bases

Complete formalization of Fel'dman's lower bound on $|b_1^n - b_2^\ell|$ for multiplicatively
independent integer bases $b_1, b_2 \ge 2$ via `NumberField.bakerWustholz_norm_prod_zpow_sub_one`
(deduced from `NumberField.bakerWustholz_linearForm_log`) over $\mathbb{Q}$, together with
multiplicative-independence characterizations, the $(2, 3)$ benchmark witness,
polynomial-versus-exponential growth estimates, and common-base extraction with uniform ratio
bounds in the multiplicatively dependent regime for `arXiv:2304.11646`
(`main.tex`).

## Main declarations

- **Multiplicative independence characterizations and $(2, 3)$ benchmark**:
  `irrational_log_div_iff_pow_ne_pow`, `irrational_log_div_iff_isMulIndepPair`,
  `irrational_log_two_div_log_three`, `isMulIndepPair_two_three`.
- **Fel'dman's power-gap lower bound**:
  `feldman_abs_pow_sub_pow_ge`, `feldman_abs_pow_sub_pow_ge_of_isMulIndepPair`.
- **Polynomial-versus-exponential domination**:
  `exists_rpow_max_le_pow_rpow`, `exists_rpow_max_three_le_mul_rpow`.
- **Multiplicatively dependent common-base extraction and power-gap ratio bound**:
  `exists_common_base_of_not_irrational_log_div`,
  `div_abs_pow_sub_pow_le_two_of_not_irrational`.

## Source correspondence

- Fig. 1 (`\label{fig:two-Weierstrass-functions}`, line 91) & Sec. 4, Fig. 2
  (`\label{fig:three-SDE-approximations}`, line 580):
  `irrational_log_two_div_log_three`, `isMulIndepPair_two_three`.
- Lem. 3.3 (`\label{lem:Feldman}`, lines 234–237):
  `irrational_log_div_iff_pow_ne_pow`, `irrational_log_div_iff_isMulIndepPair`,
  `feldman_abs_pow_sub_pow_ge`, `feldman_abs_pow_sub_pow_ge_of_isMulIndepPair`.
- Prop. 3.2 proof, Bound (iv), Case 2 (lines 308–318):
  `exists_rpow_max_le_pow_rpow`, `exists_rpow_max_three_le_mul_rpow`.
- Prop. 3.2 proof, Bound (iv), Case 3 (lines 320–329):
  `exists_common_base_of_not_irrational_log_div`,
  `div_abs_pow_sub_pow_le_two_of_not_irrational`.
-/

@[expose] public section

namespace Papers.arxiv_2304_11646

open PaperLib

/-! ### 1. Multiplicative independence characterizations and the $(2, 3)$ benchmark -/

/-- For integers $b_1, b_2 \ge 2$, the logarithm ratio $\log b_1 / \log b_2$ is irrational if and
only if $b_1^n \ne b_2^\ell$ for every pair of natural numbers $(n, \ell)$ with $n > 0$ or
$\ell > 0$. -/
theorem irrational_log_div_iff_pow_ne_pow {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) :
    Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ)) ↔
      ∀ n ℓ : ℕ, 0 < n ∨ 0 < ℓ → b₁ ^ n ≠ b₂ ^ ℓ := by
  have hb₁_gt : (1 : ℝ) < (b₁ : ℝ) := by exact_mod_cast (show 1 < b₁ by omega)
  have hb₂_gt : (1 : ℝ) < (b₂ : ℝ) := by exact_mod_cast (show 1 < b₂ by omega)
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := zero_lt_one.trans hb₁_gt
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := zero_lt_one.trans hb₂_gt
  have hlog₁ : 0 < Real.log (b₁ : ℝ) := Real.log_pos hb₁_gt
  have hlog₂ : 0 < Real.log (b₂ : ℝ) := Real.log_pos hb₂_gt
  constructor
  · intro hirr n ℓ hpos heq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hℓ : 0 < ℓ := hpos.resolve_left (lt_irrefl 0)
      have hgt : 1 < b₂ ^ ℓ := Nat.one_lt_pow hℓ.ne' (by omega)
      rw [pow_zero] at heq
      omega
    · have heqR : (b₁ : ℝ) ^ n = (b₂ : ℝ) ^ ℓ := by exact_mod_cast heq
      have hlog_eq : (n : ℝ) * Real.log (b₁ : ℝ) = (ℓ : ℝ) * Real.log (b₂ : ℝ) := by
        simpa only [Real.log_pow] using congr_arg Real.log heqR
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hdiv : Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ) = ((ℓ : ℤ) : ℝ) / ((n : ℤ) : ℝ) := by
        rw [Int.cast_natCast, Int.cast_natCast, div_eq_div_iff hlog₂.ne' hnR]
        linarith
      exact hirr.ne_rational (ℓ : ℤ) (n : ℤ) hdiv
  · intro hpow
    by_contra hnot
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot
    have hqR_pos : (0 : ℝ) < (q : ℝ) := hq ▸ div_pos hlog₁ hlog₂
    have hq_pos : 0 < q := Rat.cast_pos.mp hqR_pos
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    set ℓ : ℕ := q.num.natAbs
    set n : ℕ := q.den
    have hn_pos : 0 < n := q.den_pos
    have hnum_cast : (q.num : ℝ) = (ℓ : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    have hq_div : (q : ℝ) = (ℓ : ℝ) / (n : ℝ) := by
      rw [Rat.cast_def, hnum_cast]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hlog_eq : Real.log ((b₁ : ℝ) ^ n) = Real.log ((b₂ : ℝ) ^ ℓ) := by
      have hcross : Real.log (b₁ : ℝ) * (n : ℝ) = (ℓ : ℝ) * Real.log (b₂ : ℝ) :=
        (div_eq_div_iff hlog₂.ne' hnR).mp (hq.trans hq_div)
      rw [Real.log_pow, Real.log_pow]
      linarith
    have hpowR : (b₁ : ℝ) ^ n = (b₂ : ℝ) ^ ℓ :=
      Real.log_injOn_pos (pow_pos hb₁_pos n) (pow_pos hb₂_pos ℓ) hlog_eq
    have hpowN : b₁ ^ n = b₂ ^ ℓ := by exact_mod_cast hpowR
    exact hpow n ℓ (Or.inl hn_pos) hpowN

/-- For integers $b_1, b_2 \ge 2$, the logarithm ratio $\log b_1 / \log b_2$ is irrational if and
only if $(b_1, b_2)$ is a multiplicatively independent real pair (`Real.IsMulIndepPair`). -/
theorem irrational_log_div_iff_isMulIndepPair {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) :
    Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ)) ↔
      Real.IsMulIndepPair (b₁ : ℝ) (b₂ : ℝ) := by
  have hb₁_gt : (1 : ℝ) < (b₁ : ℝ) := by exact_mod_cast (show 1 < b₁ by omega)
  have hb₂_gt : (1 : ℝ) < (b₂ : ℝ) := by exact_mod_cast (show 1 < b₂ by omega)
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := zero_lt_one.trans hb₁_gt
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := zero_lt_one.trans hb₂_gt
  have hlog₂ : 0 < Real.log (b₂ : ℝ) := Real.log_pos hb₂_gt
  rw [Real.isMulIndepPair_iff]
  constructor
  · intro hirr
    refine ⟨hb₁_pos.ne', hb₂_pos.ne', fun k₁ k₂ hmul ↦ ?_⟩
    have hlog : (k₁ : ℝ) * Real.log (b₁ : ℝ) + (k₂ : ℝ) * Real.log (b₂ : ℝ) = 0 := by
      have h := congr_arg Real.log hmul
      rwa [Real.log_mul (zpow_pos hb₁_pos k₁).ne' (zpow_pos hb₂_pos k₂).ne', Real.log_zpow,
        Real.log_zpow, Real.log_one] at h
    have hk₁ : k₁ = 0 := by
      by_contra hk₁_ne
      have hk₁R : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk₁_ne
      have hdiv : Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ) = (-k₂ : ℤ) / (k₁ : ℤ) := by
        rw [Int.cast_neg, div_eq_div_iff hlog₂.ne' hk₁R]
        linarith
      exact hirr.ne_rational (-k₂) k₁ hdiv
    subst hk₁
    simp only [Int.cast_zero, zero_mul, zero_add, mul_eq_zero, hlog₂.ne', or_false,
      Int.cast_eq_zero] at hlog
    exact ⟨rfl, hlog⟩
  · rintro ⟨_, _, hindep⟩
    rw [irrational_log_div_iff_pow_ne_pow hb₁ hb₂]
    intro n ℓ hpos heq
    have heqR : (b₁ : ℝ) ^ n = (b₂ : ℝ) ^ ℓ := by exact_mod_cast heq
    have hmul : (b₁ : ℝ) ^ (n : ℤ) * (b₂ : ℝ) ^ (-(ℓ : ℤ)) = 1 := by
      rw [zpow_natCast, zpow_neg, zpow_natCast, heqR, mul_inv_cancel₀ (pow_ne_zero ℓ hb₂_pos.ne')]
    obtain ⟨hn0, hℓ0⟩ := hindep (n : ℤ) (-(ℓ : ℤ)) hmul
    omega

/-- The logarithm ratio $\log 2 / \log 3$ is irrational, since no positive power of $2$ can equal
a power of $3$ by parity. -/
theorem irrational_log_two_div_log_three :
    Irrational (Real.log (2 : ℝ) / Real.log (3 : ℝ)) := by
  change Irrational (Real.log ((2 : ℕ) : ℝ) / Real.log ((3 : ℕ) : ℝ))
  rw [irrational_log_div_iff_pow_ne_pow (by norm_num) (by norm_num)]
  intro n ℓ hpos heq
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hℓ : 0 < ℓ := hpos.resolve_left (lt_irrefl 0)
    have hgt : 1 < 3 ^ ℓ := Nat.one_lt_pow hℓ.ne' (by norm_num)
    rw [pow_zero] at heq
    omega
  · have hdvd2 : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
    rw [heq] at hdvd2
    have hdvd3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2
    omega

/-- The integer bases $2$ and $3$ form a multiplicatively independent real pair. -/
theorem isMulIndepPair_two_three : Real.IsMulIndepPair (2 : ℝ) (3 : ℝ) := by
  simpa using (irrational_log_div_iff_isMulIndepPair (b₁ := 2) (b₂ := 3)
    (by norm_num) (by norm_num)).mp irrational_log_two_div_log_three

/-! ### 2. Fel'dman's power-gap lower bound via effective Baker–Wüstholz -/

/-- **Fel'dman's lower bound on gaps between powers of multiplicatively independent bases**: for
any integers $b_1, b_2 \ge 2$ with $\log b_1 / \log b_2$ irrational, there exists a constant
$P > 0$ depending only on $b_1$ and $b_2$ such that for all integers $n, \ell \ge 1$,
\[
  \frac{\max(b_1^n, b_2^\ell)}{(\max(3, n, \ell))^P} \le |b_1^n - b_2^\ell|.
\] -/
theorem feldman_abs_pow_sub_pow_ge {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hindep : Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ))) :
    ∃ P : ℝ, 0 < P ∧ ∀ ⦃n ℓ : ℕ⦄, 1 ≤ n → 1 ≤ ℓ →
      max ((b₁ : ℝ) ^ n) ((b₂ : ℝ) ^ ℓ) / (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P ≤
        |(b₁ : ℝ) ^ n - (b₂ : ℝ) ^ ℓ| := by
  let α : Fin 2 → ℚ := ![(b₁ : ℚ), (b₂ : ℚ)]
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := by positivity
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := by positivity
  have hα_ne : ∀ i : Fin 2, α i ≠ 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp [α] <;> omega
  let C₀ : ℝ := NumberField.bakerWustholzMultConst (Rat.castHom ℂ) α
  have hC₀_pos : 0 < C₀ := NumberField.bakerWustholzMultConst_pos (Rat.castHom ℂ) α
  refine ⟨2 * C₀, by linarith, fun {n ℓ} hn hℓ ↦ ?_⟩
  set P : ℝ := 2 * C₀
  set B : ℝ := max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))
  have hB3 : (3 : ℝ) ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by linarith
  have hBe : Real.exp 1 ≤ B :=
    Real.exp_one_lt_d9.le.trans (by linarith : (2.7182818286 : ℝ) ≤ B)
  have hnB : (n : ℝ) ≤ B := (le_max_left (n : ℝ) (ℓ : ℝ)).trans (le_max_right (3 : ℝ) _)
  have hℓB : (ℓ : ℝ) ≤ B := (le_max_right (n : ℝ) (ℓ : ℝ)).trans (le_max_right (3 : ℝ) _)
  have hpow_ne : (b₁ : ℝ) ^ n ≠ (b₂ : ℝ) ^ ℓ := by
    exact_mod_cast
      (irrational_log_div_iff_pow_ne_pow hb₁ hb₂).mp hindep n ℓ (Or.inl (by omega))
  have hinv_le : ∀ (b : Fin 2 → ℤ),
      ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ max (n : ℝ) (ℓ : ℝ) →
      (B ^ P)⁻¹ ≤ (Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ)) ^
        (-C₀) := fun b hb_sup ↦ by
    have hM_le : max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ B :=
      max_le (by linarith) (hb_sup.trans (le_max_right (3 : ℝ) _))
    have hM_ge1 : 1 ≤ max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) := le_max_left _ _
    have hprod_pos :
        0 < Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) :=
      mul_pos (Real.exp_pos 1) (lt_of_lt_of_le zero_lt_one hM_ge1)
    have hprod_le :
        Real.exp 1 * max 1 ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ B ^ 2 := by
      rw [sq]
      exact mul_le_mul hBe hM_le (by positivity) hB_pos.le
    have hinv_eq : (B ^ P)⁻¹ = (B ^ 2) ^ (-C₀) := by
      rw [← Real.rpow_neg hB_pos.le, ← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le]
      congr 1; push_cast [P]; ring
    rw [hinv_eq]
    exact Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (by linarith)
  rcases lt_or_gt_of_ne hpow_ne with hlt | hgt
  · let b : Fin 2 → ℤ := ![(n : ℤ), -(ℓ : ℤ)]
    have hb_sup : ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ max (n : ℝ) (ℓ : ℝ) := by
      have hsup : (Finset.univ.sup fun i : Fin 2 ↦ (b i).natAbs) ≤ max n ℓ :=
        Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [b]
      exact (Nat.cast_le (α := ℝ)).mpr hsup |>.trans (by simp [Nat.cast_max])
    have hprod_eq : (∏ i : Fin 2, (Rat.castHom ℂ) (α i) ^ b i) =
        (((b₁ : ℝ) ^ n / (b₂ : ℝ) ^ ℓ : ℝ) : ℂ) := by
      simp [Fin.prod_univ_two, α, b, zpow_neg, div_eq_mul_inv]
    have hprod_ne : (∏ i : Fin 2, (Rat.castHom ℂ) (α i) ^ b i) ≠ 1 := by
      rw [hprod_eq, ne_eq, ← Complex.ofReal_one, Complex.ofReal_inj]
      exact div_ne_one_of_ne hpow_ne
    have hbw := NumberField.bakerWustholz_norm_prod_zpow_sub_one (Rat.castHom ℂ) α hα_ne b hprod_ne
    rw [hprod_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hbw
    have hratio : (B ^ P)⁻¹ ≤ |(b₁ : ℝ) ^ n / (b₂ : ℝ) ^ ℓ - 1| :=
      (hinv_le b hb_sup).trans hbw
    have hmul := mul_le_mul_of_nonneg_right hratio (pow_pos hb₂_pos ℓ).le
    have hrhs :
        |(b₁ : ℝ) ^ n / (b₂ : ℝ) ^ ℓ - 1| * (b₂ : ℝ) ^ ℓ = |(b₁ : ℝ) ^ n - (b₂ : ℝ) ^ ℓ| := by
      calc
        |(b₁ : ℝ) ^ n / (b₂ : ℝ) ^ ℓ - 1| * (b₂ : ℝ) ^ ℓ =
            |(b₁ : ℝ) ^ n / (b₂ : ℝ) ^ ℓ - 1| * |(b₂ : ℝ) ^ ℓ| := by
          rw [abs_of_pos (pow_pos hb₂_pos ℓ)]
        _ = |((b₁ : ℝ) ^ n / (b₂ : ℝ) ^ ℓ - 1) * (b₂ : ℝ) ^ ℓ| := (abs_mul _ _).symm
        _ = |(b₁ : ℝ) ^ n - (b₂ : ℝ) ^ ℓ| := by
          rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero ℓ hb₂_pos.ne'), one_mul]
    rw [max_eq_right hlt.le, div_eq_inv_mul, mul_comm (B ^ P)⁻¹]
    linarith
  · let b : Fin 2 → ℤ := ![-(n : ℤ), (ℓ : ℤ)]
    have hb_sup : ((Finset.univ.sup fun i ↦ (b i).natAbs : ℕ) : ℝ) ≤ max (n : ℝ) (ℓ : ℝ) := by
      have hsup : (Finset.univ.sup fun i : Fin 2 ↦ (b i).natAbs) ≤ max n ℓ :=
        Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [b]
      exact (Nat.cast_le (α := ℝ)).mpr hsup |>.trans (by simp [Nat.cast_max])
    have hprod_eq : (∏ i : Fin 2, (Rat.castHom ℂ) (α i) ^ b i) =
        (((b₂ : ℝ) ^ ℓ / (b₁ : ℝ) ^ n : ℝ) : ℂ) := by
      simp [Fin.prod_univ_two, α, b, zpow_neg, div_eq_mul_inv, mul_comm]
    have hprod_ne : (∏ i : Fin 2, (Rat.castHom ℂ) (α i) ^ b i) ≠ 1 := by
      rw [hprod_eq, ne_eq, ← Complex.ofReal_one, Complex.ofReal_inj]
      exact div_ne_one_of_ne hpow_ne.symm
    have hbw := NumberField.bakerWustholz_norm_prod_zpow_sub_one (Rat.castHom ℂ) α hα_ne b hprod_ne
    rw [hprod_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hbw
    have hratio : (B ^ P)⁻¹ ≤ |(b₂ : ℝ) ^ ℓ / (b₁ : ℝ) ^ n - 1| :=
      (hinv_le b hb_sup).trans hbw
    have hmul := mul_le_mul_of_nonneg_right hratio (pow_pos hb₁_pos n).le
    have hrhs :
        |(b₂ : ℝ) ^ ℓ / (b₁ : ℝ) ^ n - 1| * (b₁ : ℝ) ^ n = |(b₁ : ℝ) ^ n - (b₂ : ℝ) ^ ℓ| := by
      calc
        |(b₂ : ℝ) ^ ℓ / (b₁ : ℝ) ^ n - 1| * (b₁ : ℝ) ^ n =
            |(b₂ : ℝ) ^ ℓ / (b₁ : ℝ) ^ n - 1| * |(b₁ : ℝ) ^ n| := by
          rw [abs_of_pos (pow_pos hb₁_pos n)]
        _ = |((b₂ : ℝ) ^ ℓ / (b₁ : ℝ) ^ n - 1) * (b₁ : ℝ) ^ n| := (abs_mul _ _).symm
        _ = |(b₁ : ℝ) ^ n - (b₂ : ℝ) ^ ℓ| := by
          rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero n hb₁_pos.ne'), one_mul, abs_sub_comm]
    rw [max_eq_left hgt.le, div_eq_inv_mul, mul_comm (B ^ P)⁻¹]
    linarith

/-- Formulation of Fel'dman's lower bound directly under `Real.IsMulIndepPair` for integer bases
$b_1, b_2 \ge 2$. -/
theorem feldman_abs_pow_sub_pow_ge_of_isMulIndepPair {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hindep : Real.IsMulIndepPair (b₁ : ℝ) (b₂ : ℝ)) :
    ∃ P : ℝ, 0 < P ∧ ∀ ⦃n ℓ : ℕ⦄, 1 ≤ n → 1 ≤ ℓ →
      max ((b₁ : ℝ) ^ n) ((b₂ : ℝ) ^ ℓ) / (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P ≤
        |(b₁ : ℝ) ^ n - (b₂ : ℝ) ^ ℓ| :=
  feldman_abs_pow_sub_pow_ge hb₁ hb₂ ((irrational_log_div_iff_isMulIndepPair hb₁ hb₂).mpr hindep)

/-! ### 3. Polynomial-versus-exponential growth estimates -/

/-- For every integer base $b \ge 2$, exponent scale $\varepsilon > 0$, and polynomial degree
$P \in \mathbb{R}$, there exists $C > 0$ such that $(\max(3, n))^P \le C b^{\varepsilon n}$ for
all $n \in \mathbb{N}$. -/
theorem exists_rpow_max_le_pow_rpow {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (P : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (max (3 : ℝ) (n : ℝ)) ^ P ≤ C * (b : ℝ) ^ (ε * (n : ℝ)) := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt
  rcases le_or_gt P 0 with hP | hP
  · refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    have hmax1 : (1 : ℝ) ≤ max (3 : ℝ) (n : ℝ) := by linarith [le_max_left (3 : ℝ) (n : ℝ)]
    have hlhs : (max (3 : ℝ) (n : ℝ)) ^ P ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hmax1 hP
    have hrhs : 1 ≤ (b : ℝ) ^ (ε * (n : ℝ)) :=
      Real.one_le_rpow hb_gt.le (mul_nonneg hε.le (Nat.cast_nonneg n))
    linarith
  · have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt
    let α : ℝ := ε * Real.log (b : ℝ) / P
    have hα : 0 < α := div_pos (mul_pos hε hlogb) hP
    let M : ℝ := α⁻¹ * Real.exp (3 * α)
    have hM_pos : 0 < M := mul_pos (inv_pos.mpr hα) (Real.exp_pos _)
    refine ⟨M ^ P, Real.rpow_pos_of_pos hM_pos P, fun n ↦ ?_⟩
    have hmax_le : max (3 : ℝ) (n : ℝ) ≤ (n : ℝ) + 3 :=
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hexp_bound : α * ((n : ℝ) + 3) ≤ Real.exp (α * ((n : ℝ) + 3)) := by
      linarith [Real.add_one_le_exp (α * ((n : ℝ) + 3))]
    have hbase_le : max (3 : ℝ) (n : ℝ) ≤ M * Real.exp (α * (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hexp_bound (inv_pos.mpr hα).le
      rw [inv_mul_cancel_left₀ hα.ne', show α * ((n : ℝ) + 3) = 3 * α + α * (n : ℝ) by ring,
        Real.exp_add, ← mul_assoc] at hmul
      exact hmax_le.trans hmul
    have hrpow := Real.rpow_le_rpow (by linarith [le_max_left (3 : ℝ) (n : ℝ)]) hbase_le hP.le
    rw [Real.mul_rpow hM_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
    have hexp_eq : Real.exp (α * (n : ℝ) * P) = (b : ℝ) ^ (ε * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hb_pos]
      congr 1
      dsimp [α]
      field_simp [hP.ne']
    rwa [hexp_eq] at hrpow

/-- For integers $b_1, b_2 \ge 2$, $\varepsilon > 0$, and $P \ge 0$, there exists $C > 0$ such
that $(\max(3, n, \ell))^P \le C b_1^{\varepsilon n} b_2^{\varepsilon \ell}$ for all
$n, \ell \in \mathbb{N}$. -/
theorem exists_rpow_max_three_le_mul_rpow {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {ε : ℝ} (hε : 0 < ε) {P : ℝ} (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ℓ : ℕ,
      (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P ≤
        C * ((b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_rpow_max_le_pow_rpow hb₁ hε P
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_rpow_max_le_pow_rpow hb₂ hε P
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun n ℓ ↦ ?_⟩
  have h3n : (3 : ℝ) ≤ max (3 : ℝ) (n : ℝ) := le_max_left _ _
  have h3ℓ : (3 : ℝ) ≤ max (3 : ℝ) (ℓ : ℝ) := le_max_left _ _
  have hmax_prod :
      max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ)) ≤ max (3 : ℝ) (n : ℝ) * max (3 : ℝ) (ℓ : ℝ) := by
    refine max_le (by nlinarith) (max_le ?_ ?_)
    · have hn_le : (n : ℝ) ≤ max (3 : ℝ) (n : ℝ) := le_max_right _ _
      nlinarith
    · have hℓ_le : (ℓ : ℝ) ≤ max (3 : ℝ) (ℓ : ℝ) := le_max_right _ _
      nlinarith
  have hrpow :
      (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P ≤
        (max (3 : ℝ) (n : ℝ)) ^ P * (max (3 : ℝ) (ℓ : ℝ)) ^ P := by
    calc
      (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P ≤
          (max (3 : ℝ) (n : ℝ) * max (3 : ℝ) (ℓ : ℝ)) ^ P :=
        Real.rpow_le_rpow (by linarith [le_max_left (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))]) hmax_prod hP
      _ = (max (3 : ℝ) (n : ℝ)) ^ P * (max (3 : ℝ) (ℓ : ℝ)) ^ P :=
        Real.mul_rpow (by linarith) (by linarith)
  have hprod_le :
      (max (3 : ℝ) (n : ℝ)) ^ P * (max (3 : ℝ) (ℓ : ℝ)) ^ P ≤
        (C₁ * (b₁ : ℝ) ^ (ε * (n : ℝ))) * (C₂ * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) :=
    mul_le_mul (hC₁ n) (hC₂ ℓ) (Real.rpow_nonneg (by linarith) P)
      (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (by positivity) _))
  calc
    (max (3 : ℝ) (max (n : ℝ) (ℓ : ℝ))) ^ P ≤
        (C₁ * (b₁ : ℝ) ^ (ε * (n : ℝ))) * (C₂ * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) :=
      hrpow.trans hprod_le
    _ = C₁ * C₂ * ((b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) := by ring

/-! ### 4. Multiplicatively dependent common-base extraction and power-gap ratio bound -/

/-- If integers $b_1, b_2 \ge 2$ have rational logarithm ratio $\log b_1 / \log b_2$, then there
exist an integer common base $b \ge 2$ and positive exponents $q_1, q_2 \ge 1$ such that
$b_1 = b^{q_1}$ and $b_2 = b^{q_2}$. -/
theorem exists_common_base_of_not_irrational_log_div {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hdep : ¬ Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ))) :
    ∃ b q₁ q₂ : ℕ, 2 ≤ b ∧ 1 ≤ q₁ ∧ 1 ≤ q₂ ∧ b₁ = b ^ q₁ ∧ b₂ = b ^ q₂ := by
  rw [irrational_log_div_iff_pow_ne_pow hb₁ hb₂] at hdep
  push Not at hdep
  obtain ⟨k₂, k₁, hk_pos, hk_eq⟩ := hdep
  have hk₂_pos : 0 < k₂ := by
    rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
    · have hk₁ : 0 < k₁ := hk_pos.resolve_left (lt_irrefl 0)
      have hgt : 1 < b₂ ^ k₁ := Nat.one_lt_pow hk₁.ne' (by omega)
      rw [pow_zero] at hk_eq
      omega
    · exact hk₂
  have hk₁_pos : 0 < k₁ := by
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · have hgt : 1 < b₁ ^ k₂ := Nat.one_lt_pow hk₂_pos.ne' (by omega)
      rw [pow_zero] at hk_eq
      omega
    · exact hk₁
  let g : ℕ := Nat.gcd k₁ k₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k₂ hk₁_pos
  let q₁ : ℕ := k₁ / g
  let q₂ : ℕ := k₂ / g
  have hq₁_mul : q₁ * g = k₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left k₁ k₂)
  have hq₂_mul : q₂ * g = k₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right k₁ k₂)
  have hq₁_ge : 1 ≤ q₁ := by
    rcases Nat.eq_zero_or_pos q₁ with h0 | hpos
    · rw [h0, zero_mul] at hq₁_mul
      omega
    · exact hpos
  have hq₂_ge : 1 ≤ q₂ := by
    rcases Nat.eq_zero_or_pos q₂ with h0 | hpos
    · rw [h0, zero_mul] at hq₂_mul
      omega
    · exact hpos
  have hcop : Nat.Coprime q₁ q₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hpow_cop : b₁ ^ q₂ = b₂ ^ q₁ := by
    apply Nat.pow_left_injective hg_pos.ne'
    dsimp only
    rw [← pow_mul, ← pow_mul, hq₂_mul, hq₁_mul, hk_eq]
  let u : ℤ := Nat.gcdA q₁ q₂
  let v : ℤ := Nat.gcdB q₁ q₂
  have hbezout : (q₁ : ℤ) * u + (q₂ : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab q₁ q₂
    rwa [hcop.gcd_eq_one, Nat.cast_one, eq_comm] at h
  have hb₁Q_pos : (0 : ℚ) < (b₁ : ℚ) := by positivity
  have hb₂Q_pos : (0 : ℚ) < (b₂ : ℚ) := by positivity
  let r : ℚ := (b₁ : ℚ) ^ u * (b₂ : ℚ) ^ v
  have hr_pos : 0 < r := mul_pos (zpow_pos hb₁Q_pos u) (zpow_pos hb₂Q_pos v)
  have hpowQ : (b₁ : ℚ) ^ (q₂ : ℤ) = (b₂ : ℚ) ^ (q₁ : ℤ) := by
    rw [zpow_natCast, zpow_natCast]
    exact_mod_cast hpow_cop
  have hr_q₁ : r ^ q₁ = (b₁ : ℚ) := by
    calc
      r ^ q₁ = ((b₁ : ℚ) ^ u * (b₂ : ℚ) ^ v) ^ (q₁ : ℤ) := (zpow_natCast r q₁).symm
      _ = (b₁ : ℚ) ^ (u * (q₁ : ℤ)) * (b₂ : ℚ) ^ ((q₁ : ℤ) * v) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm v (q₁ : ℤ)]
      _ = (b₁ : ℚ) ^ (u * (q₁ : ℤ)) * ((b₂ : ℚ) ^ (q₁ : ℤ)) ^ v := by
        rw [zpow_mul (b₂ : ℚ) (q₁ : ℤ) v]
      _ = (b₁ : ℚ) ^ (u * (q₁ : ℤ) + (q₂ : ℤ) * v) := by
        rw [← hpowQ, ← zpow_mul, ← zpow_add₀ hb₁Q_pos.ne']
      _ = (b₁ : ℚ) := by
        rw [show u * (q₁ : ℤ) + (q₂ : ℤ) * v = 1 by linarith, zpow_one]
  have hr_q₂ : r ^ q₂ = (b₂ : ℚ) := by
    calc
      r ^ q₂ = ((b₁ : ℚ) ^ u * (b₂ : ℚ) ^ v) ^ (q₂ : ℤ) := (zpow_natCast r q₂).symm
      _ = (b₁ : ℚ) ^ ((q₂ : ℤ) * u) * (b₂ : ℚ) ^ (v * (q₂ : ℤ)) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm u (q₂ : ℤ)]
      _ = ((b₁ : ℚ) ^ (q₂ : ℤ)) ^ u * (b₂ : ℚ) ^ (v * (q₂ : ℤ)) := by
        rw [zpow_mul (b₁ : ℚ) (q₂ : ℤ) u]
      _ = (b₂ : ℚ) ^ ((q₁ : ℤ) * u + v * (q₂ : ℤ)) := by
        rw [hpowQ, ← zpow_mul, ← zpow_add₀ hb₂Q_pos.ne']
      _ = (b₂ : ℚ) := by
        rw [show (q₁ : ℤ) * u + v * (q₂ : ℤ) = 1 by linarith, zpow_one]
  let b : ℕ := r.num.natAbs
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hnum_eq : (r.num : ℚ) = (b : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have hr_div : r = (b : ℚ) / (r.den : ℚ) := by
    rw [← hnum_eq, Rat.num_div_den]
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hmulN : b ^ q₁ = b₁ * r.den ^ q₁ := by
    have hmulQ : (b : ℚ) ^ q₁ = (b₁ : ℚ) * (r.den : ℚ) ^ q₁ := by
      have h := hr_q₁
      rw [hr_div, div_pow, div_eq_iff (pow_ne_zero q₁ hden_ne)] at h
      exact h
    exact_mod_cast hmulQ
  have hdvd : r.den ∣ b :=
    (Nat.pow_dvd_pow_iff (by omega : q₁ ≠ 0)).mp ⟨b₁, by linarith⟩
  have hden_one : r.den = 1 := by
    rw [← Nat.gcd_eq_right hdvd, r.reduced.gcd_eq_one]
  have hr_nat : r = (b : ℚ) := by
    rw [hr_div, hden_one, Nat.cast_one, div_one]
  have hb₁_eq : b₁ = b ^ q₁ := by
    have h : (b : ℚ) ^ q₁ = (b₁ : ℚ) := by rwa [hr_nat] at hr_q₁
    exact_mod_cast h.symm
  have hb₂_eq : b₂ = b ^ q₂ := by
    have h : (b : ℚ) ^ q₂ = (b₂ : ℚ) := by rwa [hr_nat] at hr_q₂
    exact_mod_cast h.symm
  have hb_ge : 2 ≤ b := by
    have hb_pos : 0 < b := Int.natAbs_pos.mpr hnum_pos.ne'
    by_contra hlt
    have hb1 : b = 1 := by omega
    rw [hb1, one_pow] at hb₁_eq
    omega
  exact ⟨b, q₁, q₂, hb_ge, hq₁_ge, hq₂_ge, hb₁_eq, hb₂_eq⟩

/-- In the multiplicatively dependent case where $\log b_1 / \log b_2$ is rational for integers
$b_1, b_2 \ge 2$, every pair of exponents $(n, \ell)$ with $b_1^n \ne b_2^\ell$ satisfies
$b_2^\ell / |b_2^\ell - b_1^n| \le 2$. -/
theorem div_abs_pow_sub_pow_le_two_of_not_irrational {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hdep : ¬ Irrational (Real.log (b₁ : ℝ) / Real.log (b₂ : ℝ)))
    {n ℓ : ℕ} (hne : b₁ ^ n ≠ b₂ ^ ℓ) :
    (b₂ : ℝ) ^ ℓ / |(b₂ : ℝ) ^ ℓ - (b₁ : ℝ) ^ n| ≤ 2 := by
  obtain ⟨b, q₁, q₂, hb, _, _, rfl, rfl⟩ :=
    exists_common_base_of_not_irrational_log_div hb₁ hb₂ hdep
  have hexp_ne : q₁ * n ≠ q₂ * ℓ := by
    intro heq
    apply hne
    rw [← pow_mul, ← pow_mul, heq]
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hcast₁ : ((b ^ q₁ : ℕ) : ℝ) ^ n = (b : ℝ) ^ (q₁ * n) := by
    rw [Nat.cast_pow, ← pow_mul]
  have hcast₂ : ((b ^ q₂ : ℕ) : ℝ) ^ ℓ = (b : ℝ) ^ (q₂ * ℓ) := by
    rw [Nat.cast_pow, ← pow_mul]
  rw [hcast₁, hcast₂]
  rcases Nat.lt_or_gt_of_ne hexp_ne with hlt | hgt
  · have hsucc : 2 * (b : ℝ) ^ (q₁ * n) ≤ (b : ℝ) ^ (q₂ * ℓ) := by
      have h1 : 2 * (b : ℝ) ^ (q₁ * n) ≤ (b : ℝ) ^ (q₁ * n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hb_ge2 (pow_nonneg hb_pos.le _)
      exact h1.trans (pow_le_pow_right₀ hb_ge1 hlt)
    have hpow₂_pos : 0 < (b : ℝ) ^ (q₂ * ℓ) := pow_pos hb_pos _
    have hsub_pos : 0 < (b : ℝ) ^ (q₂ * ℓ) - (b : ℝ) ^ (q₁ * n) := by
      have hpow₁_nn : 0 ≤ (b : ℝ) ^ (q₁ * n) := pow_nonneg hb_pos.le _
      linarith
    rw [div_le_iff₀ (abs_pos.mpr hsub_pos.ne'), abs_of_pos hsub_pos]
    linarith
  · have hsucc : 2 * (b : ℝ) ^ (q₂ * ℓ) ≤ (b : ℝ) ^ (q₁ * n) := by
      have h1 : 2 * (b : ℝ) ^ (q₂ * ℓ) ≤ (b : ℝ) ^ (q₂ * ℓ + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hb_ge2 (pow_nonneg hb_pos.le _)
      exact h1.trans (pow_le_pow_right₀ hb_ge1 hgt)
    have hpow₂_pos : 0 < (b : ℝ) ^ (q₂ * ℓ) := pow_pos hb_pos _
    have hsub_pos : 0 < (b : ℝ) ^ (q₁ * n) - (b : ℝ) ^ (q₂ * ℓ) := by linarith
    rw [abs_sub_comm, div_le_iff₀ (abs_pos.mpr hsub_pos.ne'), abs_of_pos hsub_pos]
    linarith

end Papers.arxiv_2304_11646
