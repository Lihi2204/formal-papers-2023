module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05861.BinaryForms
public import Papers.arxiv_2309_05861.HalfPlaneLBounds
public import Papers.arxiv_2309_05861.ZetaOrthogonality
public import Papers.arxiv_2309_05861.ZetaTwoVar

import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2309_05861.NaturalBoundaryResidue
import Papers.arxiv_2309_05861.NaturalBoundaryStrip
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Natural Boundary on $\mathrm{Re}(s_2) = 0$ and Refutation of Global Meromorphy on $\mathbb{C}^2$

This module proves under standard Lean axioms that the two-variable zeta series studied in
Eun Hye Lee and Ramin Takloo-Bighash, *A two variable zeta function associated to the space of
binary forms of degree $d$* (`arXiv:2309.05861v3`), do not admit global meromorphic continuation to
all of $\mathbb{C} \times \mathbb{C}$, refuting the global $\mathbb{C}^2$ meromorphy claims in
Proposition 2.3 (`\label{coprime}`, line 380), Theorem 2.4 (`\label{thm:main}`, line 407), and
Theorem 1.2 (`\label{thm:main}`, line 88) under all standing hypotheses.

Building on the vertical-strip quotient representation and boundary polydisc propagation in
`Papers.arxiv_2309_05861.NaturalBoundaryStrip` and the odd-$k$ residue limits in
`Papers.arxiv_2309_05861.NaturalBoundaryResidue`, we analyze the residue as $s_2 \to z_0^+$ along
the imaginary-axis points $z_0 = i\pi / \log p_0$ ($p_0 > 5$ prime, $p_0 \equiv 3 \pmod 4$) for
both $(A, B) = (1, 1)$ (giving $\tilde\zeta_{1, 1} = Z_{1, 1}$) and $(A, B) = (4, 1)$ (giving
$Z_2 = \frac{1}{2} Z_{4, 1} = \frac{1}{2}\tilde\zeta_{4, 1}$):
1. Collapsing the $k$-series residue into a single convergent Dirichlet series
   $\sum_{N \ge 1} c_{A, p_0}(N)\,N^{-s_1}$ via dominated convergence.
2. At $N = p_0$ for $A = 1$, $c_{1, p_0}(p_0) = -L(z_0, \eta_{p_0}) \neq 0$; at $N = p_0^2$ for
   $A = 4$, $c_{4, p_0}(p_0^2) = L(z_0, \chi_{1}^{(8 p_0^2)}) - L(z_0, \chi_4^{(8 p_0^2)}) \neq 0$
   because the $\chi_4$ Euler factor at $p_0$ vanishes while the principal Euler product does not.
3. Tail dominance for large real $s_1$ shows the residue Dirichlet series is nonzero, contradicting
   global meromorphy via `IsMeromorphicOn.no_dense_imag_poles`.

## Main declarations

* `Papers.arxiv_2309_05861.not_exists_meromorphic_univ_zetaTilde_one_one`,
  `Papers.arxiv_2309_05861.exists_coprime_not_meromorphic_univ_zetaTilde`: refutation of global
  meromorphy on $\mathbb{C} \times \mathbb{C}$ for $\tilde\zeta_{1, 1}$ (Proposition 2.3).
* `Papers.arxiv_2309_05861.not_exists_meromorphic_univ_zetaTwoVar_one_one`,
  `Papers.arxiv_2309_05861.exists_coprime_not_meromorphic_univ_zetaTwoVar`: refutation of global
  meromorphy on $\mathbb{C} \times \mathbb{C}$ for $Z_{1, 1}$ (Theorem 2.4).
* `Papers.arxiv_2309_05861.not_exists_meromorphic_univ_zetaBinaryForm_two`,
  `Papers.arxiv_2309_05861.exists_deg_ge_two_not_meromorphic_univ_zetaBinaryForm`: refutation of
  global meromorphy on $\mathbb{C} \times \mathbb{C}$ for $Z_2$ (Theorem 1.2).

## Source correspondence

* Theorem 1.2 (`main.tex`, lines 88–90):
  `not_exists_meromorphic_univ_zetaBinaryForm_two`,
  `exists_deg_ge_two_not_meromorphic_univ_zetaBinaryForm`.
* Proposition 2.3 (`main.tex`, lines 380–382):
  `not_exists_meromorphic_univ_zetaTilde_one_one`,
  `exists_coprime_not_meromorphic_univ_zetaTilde`.
* Theorem 2.4 (`main.tex`, lines 407–409):
  `not_exists_meromorphic_univ_zetaTwoVar_one_one`,
  `exists_coprime_not_meromorphic_univ_zetaTwoVar`.
-/

public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset Metric Set
open scoped Topology

/-! ### 1. Boundary Residue Series `resDirCoeff`, Witnesses, and Tail Dominance -/

private lemma zetaDenom_bdry_continuousAt_and_ne_zero {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    (s₁ : ℝ) :
    ContinuousAt (fun σ : ℝ ↦ zetaDenom (↑s₁, imagPolePoint p₀ + ↑σ)) 0 ∧
      zetaDenom (↑s₁, imagPolePoint p₀) ≠ 0 := by
  let z₀ := imagPolePoint p₀
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have ht_pos : 0 < Real.pi / Real.log p₀ := div_pos Real.pi_pos hlog_pos
  have h2z₀_ne1 : 2 * z₀ ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.one_im, z₀, imagPolePoint_im] at this
    linarith
  have hcont_pow : Continuous (fun σ : ℝ ↦ 1 - (2 : ℂ) ^ (-2 * (z₀ + (σ : ℂ)))) :=
    continuous_const.sub ((continuous_const.mul (continuous_const.add
      Complex.continuous_ofReal)).const_cpow (Or.inl two_ne_zero))
  have hcont_zeta : ContinuousAt (fun σ : ℝ ↦ riemannZeta (2 * (z₀ + (σ : ℂ)))) 0 := by
    have hlin : ContinuousAt (fun σ : ℝ ↦ 2 * (z₀ + (σ : ℂ))) 0 :=
      (continuous_const.mul (continuous_const.add Complex.continuous_ofReal)).continuousAt
    have hzat : ContinuousAt riemannZeta (2 * (z₀ + ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, add_zero] using
        (differentiableAt_riemannZeta h2z₀_ne1).continuousAt
    exact ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ ↦ 2 * (z₀ + (σ : ℂ))) hzat hlin
  have hcont : ContinuousAt (fun σ : ℝ ↦ zetaDenom (↑s₁, z₀ + ↑σ)) 0 := by
    have heq : (fun σ : ℝ ↦ zetaDenom (↑s₁, z₀ + ↑σ)) =
        fun σ : ℝ ↦ (1 - (2 : ℂ) ^ (-2 * (z₀ + ↑σ))) * riemannZeta (2 * (z₀ + ↑σ)) := by
      ext σ; rw [zetaDenom_def, zetaDenom₂_def]
    rw [heq]
    exact hcont_pow.continuousAt.mul hcont_zeta
  have hne : zetaDenom (↑s₁, z₀) ≠ 0 := by
    rw [zetaDenom_def, zetaDenom₂_def]
    refine mul_ne_zero ?_ ?_
    · have hpm := two_cpow_ne_pm_one hp₀ (by omega : p₀ ≠ 2)
      have hsq : (2 : ℂ) ^ (-2 * z₀) = ((2 : ℂ) ^ (-z₀)) ^ 2 := by
        rw [show -2 * z₀ = ((2 : ℕ) : ℂ) * (-z₀) by push_cast; ring, Complex.cpow_nat_mul]
      have hz_eq : -z₀ = -(Complex.I * (Real.pi / Real.log p₀)) := by
        rw [show z₀ = imagPolePoint p₀ from rfl, imagPolePoint_def, Complex.ofReal_div]
      rw [hsq, show 1 - ((2 : ℂ) ^ (-z₀)) ^ 2 =
          (1 - (2 : ℂ) ^ (-z₀)) * (1 + (2 : ℂ) ^ (-z₀)) by ring, hz_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hpm.1.symm)
        (fun h ↦ hpm.2 (eq_neg_of_add_eq_zero_right h))
    · have hz_eq : 2 * z₀ = ((2 * (Real.pi / Real.log p₀) : ℝ) : ℂ) * Complex.I := by
        rw [show z₀ = imagPolePoint p₀ from rfl, imagPolePoint_def]
        push_cast; ring
      rw [hz_eq]
      exact riemannZeta_ne_zero_of_re_eq_zero (by positivity)
  exact ⟨hcont, hne⟩

private noncomputable def resDirCoeff (A : ℤ) (p₀ : ℕ) (z₀ : ℂ) (N : ℕ) : ℂ :=
  ∑ m : Fin 4, if 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) then
    ∑ χ : DirichletCharacter ℂ 8, wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ z₀
  else 0

private lemma resDirCoeff_zero (A : ℤ) (p₀ : ℕ) (z₀ : ℂ) :
    resDirCoeff A p₀ z₀ 0 = 0 := by
  dsimp only [resDirCoeff]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [ite_eq_right fun h ↦ absurd h.2 (by simp)]

private lemma norm_resDirCoeff_le {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hα : 2 ≤ α) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    (A : ℤ) (N : ℕ) :
    ‖resDirCoeff A p₀ (imagPolePoint p₀) N‖ ≤
      (4 * (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * (C_z * 8 ^ α * A_ω)) *
        (N : ℝ) ^ (α + 5 / 2 : ℝ) := by
  dsimp only [resDirCoeff]
  let M_res : ℝ := C_z * 8 ^ α * A_ω
  have hM_res : 0 ≤ M_res := by positivity
  have hm_bd : ∀ m : Fin 4,
      ‖if 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) then
          ∑ χ : DirichletCharacter ℂ 8,
            wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)
        else 0‖ ≤
        (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * M_res * (N : ℝ) ^ (α + 5 / 2 : ℝ) := by
    intro m
    split_ifs with h
    · have hχ_bd : ∀ χ : DirichletCharacter ℂ 8,
          ‖wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)‖ ≤
            M_res * (N : ℝ) ^ (α + 5 / 2 : ℝ) := fun χ ↦ by
        have hdiv : ((N / 2 ^ m.1 : ℕ) : ℝ) ^ (α + 5 / 2 : ℝ) ≤ (N : ℝ) ^ (α + 5 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self N (2 ^ m.1))
            (by linarith [hα])
        rw [norm_mul]
        calc ‖wCoeff A χ m‖ * ‖oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)‖
            ≤ 1 * (M_res * ((N / 2 ^ m.1 : ℕ) : ℝ) ^ (α + 5 / 2 : ℝ)) :=
              mul_le_mul (norm_wCoeff_le_one A χ m)
                (norm_oddKResCoeff_le hp₀5 hp₀ hC_z hA_ω hL_bd hω_bd χ (N / 2 ^ m.1))
                (norm_nonneg _) zero_le_one
          _ = M_res * ((N / 2 ^ m.1 : ℕ) : ℝ) ^ (α + 5 / 2 : ℝ) := one_mul _
          _ ≤ M_res * (N : ℝ) ^ (α + 5 / 2 : ℝ) := mul_le_mul_of_nonneg_left hdiv hM_res
      calc ‖∑ χ : DirichletCharacter ℂ 8,
            wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)‖
          ≤ ∑ _χ : DirichletCharacter ℂ 8, M_res * (N : ℝ) ^ (α + 5 / 2 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ hχ_bd χ)
        _ = (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * M_res * (N : ℝ) ^ (α + 5 / 2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    · rw [norm_zero]; positivity
  calc ‖∑ m : Fin 4, _‖
      ≤ ∑ m : Fin 4, ‖if 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) then
          ∑ χ : DirichletCharacter ℂ 8,
            wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)
        else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin 4,
          (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * M_res * (N : ℝ) ^ (α + 5 / 2 : ℝ) :=
        Finset.sum_le_sum fun m _ ↦ hm_bd m
    _ = (4 * (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * M_res) *
          (N : ℝ) ^ (α + 5 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma resDirCoeff_of_odd {A : ℤ} (hA : A = 1 ∨ A = 4) (p₀ : ℕ) (z₀ : ℂ)
    {N : ℕ} (hN : Odd N) :
    resDirCoeff A p₀ z₀ N =
      if A = 1 then oddKResCoeff 1 N p₀ z₀
      else oddKResCoeff 1 N p₀ z₀ - oddKResCoeff χ₄Mod8 N p₀ z₀ := by
  dsimp only [resDirCoeff]
  rw [Fin.sum_univ_four]
  have hm0 : 2 ^ 0 ∣ N ∧ Odd (N / 2 ^ 0) := ⟨one_dvd N, by simpa using hN⟩
  have hm1 : ¬ (2 ^ 1 ∣ N ∧ Odd (N / 2 ^ 1)) := fun h ↦
    (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr h.1)
  have hm2 : ¬ (2 ^ 2 ∣ N ∧ Odd (N / 2 ^ 2)) := fun h ↦
    (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr ((by decide : 2 ∣ 2 ^ 2).trans h.1))
  have hm3 : ¬ (2 ^ 3 ∣ N ∧ Odd (N / 2 ^ 3)) := fun h ↦
    (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr ((by decide : 2 ∣ 2 ^ 3).trans h.1))
  change (if 2 ^ 0 ∣ N ∧ Odd (N / 2 ^ 0) then _ else 0) +
      (if 2 ^ 1 ∣ N ∧ Odd (N / 2 ^ 1) then _ else 0) +
      (if 2 ^ 2 ∣ N ∧ Odd (N / 2 ^ 2) then _ else 0) +
      (if 2 ^ 3 ∣ N ∧ Odd (N / 2 ^ 3) then _ else 0) = _
  rw [ite_eq_left hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3,
    add_zero, add_zero, add_zero, show (0 : Fin 4).1 = 0 from rfl, pow_zero, Nat.div_one]
  rcases hA with rfl | rfl
  · rw [ite_eq_left rfl]
    simp_rw [wCoeff_one_zero]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro χ _ hχ
      rw [ite_eq_right hχ, zero_mul]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  · rw [ite_eq_right (by norm_num : (4 : ℤ) ≠ 1)]
    simp_rw [wCoeff_four_zero, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro χ _ hχ
        rw [ite_eq_right hχ, zero_mul]
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    · rw [Finset.sum_eq_single χ₄Mod8]
      · simp
      · intro χ _ hχ
        rw [ite_eq_right hχ, zero_mul]
      · intro h4; exact absurd (Finset.mem_univ χ₄Mod8) h4

private lemma summable_resDirCoeff_div {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hα : 2 ≤ α) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    (A : ℤ) {s₁ : ℝ} (hs₁ : α + 4 < s₁) :
    Summable fun N : ℕ ↦ resDirCoeff A p₀ (imagPolePoint p₀) N / (N : ℂ) ^ (s₁ : ℂ) := by
  let M_tot : ℝ := 4 * (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * (C_z * 8 ^ α * A_ω)
  have hmaj : Summable fun N : ℕ ↦ M_tot * ((N : ℝ) ^ (s₁ - (α + 5 / 2)))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left M_tot
  refine (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_).of_norm
  rcases eq_or_ne N 0 with rfl | hN
  · rw [resDirCoeff_zero, zero_div, norm_zero]
    positivity
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
    have hbd := norm_resDirCoeff_le hp₀5 hp₀ hC_z hα hA_ω hL_bd hω_bd A N
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hN_pos, Complex.ofReal_re, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg N)]
    calc ‖resDirCoeff A p₀ (imagPolePoint p₀) N‖ * (N : ℝ) ^ (-s₁)
        ≤ (M_tot * (N : ℝ) ^ (α + 5 / 2 : ℝ)) * (N : ℝ) ^ (-s₁) :=
          mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = M_tot * ((N : ℝ) ^ (α + 5 / 2 : ℝ) * (N : ℝ) ^ (-s₁)) := by ring
      _ = M_tot * ((N : ℝ) ^ (s₁ - (α + 5 / 2)))⁻¹ := by
          rw [← Real.rpow_add (Nat.cast_pos.mpr hN_pos), ← Real.rpow_neg (Nat.cast_nonneg N)]
          congr 2; ring

private lemma tsum_resDirCoeff_eq_sum_oddKResCoeff {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hα : 2 ≤ α) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    (A : ℤ) {s₁ : ℝ} (hs₁ : α + 4 < s₁) :
    (∑' N : ℕ, resDirCoeff A p₀ (imagPolePoint p₀) N / (N : ℂ) ^ (s₁ : ℂ)) =
      ∑ m : Fin 4, ∑ χ : DirichletCharacter ℂ 8,
        wCoeff A χ m * ∑' k : { k : ℕ // Odd k },
          oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) /
            (((2 ^ m.1 * k.1 : ℕ) : ℂ) ^ (s₁ : ℂ)) := by
  let M_res : ℝ := C_z * 8 ^ α * A_ω
  have hM_res : 0 ≤ M_res := by positivity
  have hodd_sum : ∀ (m : Fin 4) (χ : DirichletCharacter ℂ 8),
      Summable fun k : { k : ℕ // Odd k } ↦
        wCoeff A χ m * (oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) /
          (((2 ^ m.1 * k.1 : ℕ) : ℂ) ^ (s₁ : ℂ))) := fun m χ ↦ by
    have hs := (summable_odd_rpow_local (σ := s₁ - (α + 5 / 2)) (by linarith)).mul_left M_res
    refine (((hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm)).mul_left
      (wCoeff A χ m)
    have hpow : (2 ^ m.1 * k.1 : ℕ) ≥ k.1 := Nat.le_mul_of_pos_left k.1 (pow_pos (by decide) m.1)
    have hmul_pos : 0 < 2 ^ m.1 * k.1 := Nat.mul_pos (pow_pos (by decide) m.1) k.2.pos
    have hk_pos : (0 : ℝ) < k.1 := Nat.cast_pos.mpr k.2.pos
    have hinv_le : ((2 ^ m.1 * k.1 : ℕ) : ℝ) ^ (-s₁) ≤ (k.1 : ℝ) ^ (-s₁) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast hpow) (by linarith)
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hmul_pos, Complex.ofReal_re, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg _)]
    calc ‖oddKResCoeff χ k.1 p₀ (imagPolePoint p₀)‖ * ((2 ^ m.1 * k.1 : ℕ) : ℝ) ^ (-s₁)
        ≤ (M_res * (k.1 : ℝ) ^ (α + 5 / 2 : ℝ)) * (k.1 : ℝ) ^ (-s₁) :=
          mul_le_mul (norm_oddKResCoeff_le hp₀5 hp₀ hC_z hA_ω hL_bd hω_bd χ k.1) hinv_le
            (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ = M_res * ((k.1 : ℝ) ^ (α + 5 / 2 : ℝ) * (k.1 : ℝ) ^ (-s₁)) := by ring
      _ = M_res * (k.1 : ℝ) ^ (-(s₁ - (α + 5 / 2))) := by
          rw [← Real.rpow_add hk_pos]; congr 2; ring
  have hN_sum : ∀ m : Fin 4, Summable fun N : ℕ ↦
      if 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) then
        (∑ χ : DirichletCharacter ℂ 8,
          wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)) /
            (N : ℂ) ^ (s₁ : ℂ)
      else 0 := fun m ↦ by
    let e : { k : ℕ // Odd k } ≃ { N : ℕ // 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) } :=
      { toFun := fun k ↦ ⟨2 ^ m.1 * k.1, dvd_mul_right _ _,
          by rw [Nat.mul_div_right _ (pow_pos (by decide) m.1)]; exact k.2⟩
        invFun := fun N ↦ ⟨N.1 / 2 ^ m.1, N.2.2⟩
        left_inv := fun k ↦ Subtype.ext (Nat.mul_div_right k.1 (pow_pos (by decide) m.1))
        right_inv := fun N ↦ Subtype.ext (Nat.mul_div_cancel' N.2.1) }
    have hsum_k : Summable fun k : { k : ℕ // Odd k } ↦
        ∑ χ : DirichletCharacter ℂ 8,
          wCoeff A χ m * (oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) /
            (((2 ^ m.1 * k.1 : ℕ) : ℂ) ^ (s₁ : ℂ))) :=
      summable_sum fun χ _ ↦ hodd_sum m χ
    have hsum_sub : Summable fun N : { N : ℕ // 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) } ↦
        (∑ χ : DirichletCharacter ℂ 8,
          wCoeff A χ m * oddKResCoeff χ (N.1 / 2 ^ m.1) p₀ (imagPolePoint p₀)) /
            (N.1 : ℂ) ^ (s₁ : ℂ) := by
      refine (e.symm.summable_iff.mpr hsum_k).congr fun N ↦ ?_
      dsimp only [Function.comp_def, Equiv.coe_fn_symm_mk, e]
      rw [Nat.mul_div_cancel' N.2.1, Finset.sum_div]
      exact Finset.sum_congr rfl fun χ _ ↦ by ring
    exact (summable_subtype_iff_indicator (s := { N : ℕ | 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) })
      (f := fun N : ℕ ↦ (∑ χ : DirichletCharacter ℂ 8,
        wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)) /
          (N : ℂ) ^ (s₁ : ℂ))).mp hsum_sub |>.congr fun N ↦ by
      by_cases hN : 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1)
      · rw [Set.indicator_of_mem hN, ite_eq_left hN]
      · rw [Set.indicator_of_notMem hN, ite_eq_right hN]
  have hlhs : (fun N : ℕ ↦ resDirCoeff A p₀ (imagPolePoint p₀) N / (N : ℂ) ^ (s₁ : ℂ)) =
      fun N : ℕ ↦ ∑ m : Fin 4,
        if 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) then
          (∑ χ : DirichletCharacter ℂ 8,
            wCoeff A χ m * oddKResCoeff χ (N / 2 ^ m.1) p₀ (imagPolePoint p₀)) /
              (N : ℂ) ^ (s₁ : ℂ)
        else 0 := by
    ext N
    dsimp only [resDirCoeff]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp
  rw [hlhs, Summable.tsum_finsetSum (fun m _ ↦ hN_sum m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let e : { k : ℕ // Odd k } ≃ ↥{ N : ℕ | 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) } :=
    { toFun := fun k ↦ ⟨2 ^ m.1 * k.1, dvd_mul_right _ _,
        by rw [Nat.mul_div_right _ (pow_pos (by decide) m.1)]; exact k.2⟩
      invFun := fun N ↦ ⟨N.1 / 2 ^ m.1, N.2.2⟩
      left_inv := fun k ↦ Subtype.ext (Nat.mul_div_right k.1 (pow_pos (by decide) m.1))
      right_inv := fun N ↦ Subtype.ext (Nat.mul_div_cancel' N.2.1) }
  rw [← tsum_subtype_eq_of_support_subset (s := { N : ℕ | 2 ^ m.1 ∣ N ∧ Odd (N / 2 ^ m.1) })
    (fun N hN ↦ by by_contra hm; exact hN (ite_eq_right hm)), ← e.tsum_eq]
  have hterm : ∀ k : { k : ℕ // Odd k },
      (if 2 ^ m.1 ∣ (e k).1 ∧ Odd ((e k).1 / 2 ^ m.1) then
        (∑ χ : DirichletCharacter ℂ 8,
          wCoeff A χ m * oddKResCoeff χ ((e k).1 / 2 ^ m.1) p₀ (imagPolePoint p₀)) /
            ((e k).1 : ℂ) ^ (s₁ : ℂ)
      else 0) =
        ∑ χ : DirichletCharacter ℂ 8,
          wCoeff A χ m * (oddKResCoeff χ k.1 p₀ (imagPolePoint p₀) /
            (((2 ^ m.1 * k.1 : ℕ) : ℂ) ^ (s₁ : ℂ))) := fun k ↦ by
    have hek : (e k).1 = 2 ^ m.1 * k.1 := rfl
    rw [ite_eq_left (Set.mem_ofPred_eq.mp (e k).2), hek,
      Nat.mul_div_right k.1 (pow_pos (by decide) m.1), Finset.sum_div]
    exact Finset.sum_congr rfl fun χ _ ↦ by ring
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun χ _ ↦ hodd_sum m χ)]
  exact Finset.sum_congr rfl fun χ _ ↦ tsum_mul_left

private noncomputable def resPref (s₁ : ℝ) (p₀ : ℕ) (z₀ : ℂ) : ℂ :=
  (riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) / (1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) /
    zetaDenom₂ z₀ * (2 * Real.log p₀ : ℂ)⁻¹

private lemma resPref_ne_zero {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime) {s₁ : ℝ}
    (hs₁ : 1 < s₁) : resPref s₁ p₀ (imagPolePoint p₀) ≠ 0 := by
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have hζ₁ : riemannZeta (s₁ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hs₁)
  have hζ₂ : riemannZeta (2 * (s₁ : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have h2_ne : 1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖(2 : ℂ) ^ (-2 * (s₁ : ℂ))‖ < 1 := by
      nth_rw 1 [← Complex.ofReal_ofNat]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      have hre : (-2 * (s₁ : ℂ)).re = -2 * s₁ := by simp
      rw [hre]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [← sub_eq_zero.mp h0, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hden := (zetaDenom_bdry_continuousAt_and_ne_zero hp₀5 hp₀ s₁).2
  rw [zetaDenom_def] at hden
  exact mul_ne_zero (div_ne_zero (div_ne_zero (div_ne_zero hζ₁ hζ₂) h2_ne) hden)
    (inv_ne_zero (by exact_mod_cast (mul_pos two_pos hlog_pos).ne'))

private lemma tendsto_finset_sum_local {ι : Type*} (S : Finset ι) {α : Type*}
    {l : Filter α} (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ S, f i x) l (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s has ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr' (Eventually.of_forall fun x ↦ (Finset.sum_insert has).symm)
      |>.trans_eq (by rw [Finset.sum_insert has])

private lemma tendsto_sigma_mul_zetaNumer_div_zetaDenom {A : ℤ} (hA : A = 1 ∨ A = 4)
    {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hα : 2 ≤ α) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    {s₁ : ℝ} (hs₁ : α + 4 < s₁) :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ) *
        (zetaNumer A (↑s₁, imagPolePoint p₀ + ↑σ) / zetaDenom (↑s₁, imagPolePoint p₀ + ↑σ)))
      (𝓝[>] 0)
      (𝓝 (resPref s₁ p₀ (imagPolePoint p₀) *
        ∑' N : ℕ, resDirCoeff A p₀ (imagPolePoint p₀) N / (N : ℂ) ^ (s₁ : ℂ))) := by
  let z₀ := imagPolePoint p₀
  have hs₁_re : 0 < (s₁ : ℂ).re := by simp; linarith
  have h12_ne : 1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖(2 : ℂ) ^ (-2 * (s₁ : ℂ))‖ < 1 := by
      nth_rw 1 [← Complex.ofReal_ofNat]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      have hre : (-2 * (s₁ : ℂ)).re = -2 * s₁ := by simp
      rw [hre]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [← sub_eq_zero.mp h0, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  obtain ⟨hden_cont, hden_ne⟩ := zetaDenom_bdry_continuousAt_and_ne_zero hp₀5 hp₀ s₁
  have hden_tend : Tendsto (fun σ : ℝ ↦ zetaDenom (↑s₁, z₀ + ↑σ)) (𝓝[>] 0)
      (𝓝 (zetaDenom₂ z₀)) := by
    rw [← zetaDenom_def (↑s₁, z₀)]
    have h0 : ContinuousAt (fun σ : ℝ ↦ zetaDenom (↑s₁, z₀ + ↑σ)) 0 := hden_cont
    simpa only [Complex.ofReal_zero, add_zero] using
      h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [zetaDenom_def] at hden_ne
  have hpref_tend : Tendsto (fun σ : ℝ ↦
      (riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) / (1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) /
        zetaDenom (↑s₁, z₀ + ↑σ))
      (𝓝[>] 0)
      (𝓝 ((riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) /
        (1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) / zetaDenom₂ z₀)) :=
    tendsto_const_nhds.div hden_tend hden_ne
  have hsum_tend : Tendsto (fun σ : ℝ ↦
      ∑ χ : DirichletCharacter ℂ 8,
        ((1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) * mod8CharWeight A χ (s₁ : ℂ)) *
          ∑' k : { k : ℕ // Odd k }, (σ : ℂ) * oddKTerm χ k (↑s₁, z₀ + ↑σ))
      (𝓝[>] 0)
      (𝓝 (∑ χ : DirichletCharacter ℂ 8,
        (∑ m : Fin 4, wCoeff A χ m / ((2 ^ m.1 : ℕ) : ℂ) ^ (s₁ : ℂ)) *
          ∑' k : { k : ℕ // Odd k },
            (2 * Real.log p₀ : ℂ)⁻¹ *
              (oddKResCoeff χ k.1 p₀ z₀ / (k.1 : ℂ) ^ (s₁ : ℂ)))) := by
    refine tendsto_finset_sum_local _ _ _ fun χ _ ↦ ?_
    rw [← one_sub_two_cpow_mul_mod8CharWeight hA χ hs₁_re]
    exact tendsto_const_nhds.mul
      (tendsto_sigma_mul_tsum_oddKTerm hp₀5 hp₀ hC_z hA_ω hL_bd hω_bd χ hs₁)
  have hprod_tend := hpref_tend.mul hsum_tend
  have hlim_eq :
      ((riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) / (1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) /
        zetaDenom₂ z₀) *
      (∑ χ : DirichletCharacter ℂ 8,
        (∑ m : Fin 4, wCoeff A χ m / ((2 ^ m.1 : ℕ) : ℂ) ^ (s₁ : ℂ)) *
          ∑' k : { k : ℕ // Odd k },
            (2 * Real.log p₀ : ℂ)⁻¹ *
              (oddKResCoeff χ k.1 p₀ z₀ / (k.1 : ℂ) ^ (s₁ : ℂ))) =
      resPref s₁ p₀ z₀ * ∑' N : ℕ, resDirCoeff A p₀ z₀ N / (N : ℂ) ^ (s₁ : ℂ) := by
    have hinner : ∀ χ : DirichletCharacter ℂ 8,
        (∑ m : Fin 4, wCoeff A χ m / ((2 ^ m.1 : ℕ) : ℂ) ^ (s₁ : ℂ)) *
          ∑' k : { k : ℕ // Odd k },
            (2 * Real.log p₀ : ℂ)⁻¹ *
              (oddKResCoeff χ k.1 p₀ z₀ / (k.1 : ℂ) ^ (s₁ : ℂ)) =
        (2 * Real.log p₀ : ℂ)⁻¹ *
          ∑ m : Fin 4, wCoeff A χ m *
            ∑' k : { k : ℕ // Odd k },
              oddKResCoeff χ k.1 p₀ z₀ / (((2 ^ m.1 * k.1 : ℕ) : ℂ) ^ (s₁ : ℂ)) := fun χ ↦ by
      rw [tsum_mul_left, Finset.sum_mul]
      have hsub : ∀ m : Fin 4,
          (wCoeff A χ m / ((2 ^ m.1 : ℕ) : ℂ) ^ (s₁ : ℂ)) *
            ((2 * Real.log p₀ : ℂ)⁻¹ *
              ∑' k : { k : ℕ // Odd k }, oddKResCoeff χ k.1 p₀ z₀ / (k.1 : ℂ) ^ (s₁ : ℂ)) =
          (2 * Real.log p₀ : ℂ)⁻¹ * (wCoeff A χ m *
            ∑' k : { k : ℕ // Odd k },
              oddKResCoeff χ k.1 p₀ z₀ / (((2 ^ m.1 * k.1 : ℕ) : ℂ) ^ (s₁ : ℂ))) := fun m ↦ by
        rw [show (wCoeff A χ m / ((2 ^ m.1 : ℕ) : ℂ) ^ (s₁ : ℂ)) *
            ((2 * Real.log p₀ : ℂ)⁻¹ *
              ∑' k : { k : ℕ // Odd k }, oddKResCoeff χ k.1 p₀ z₀ / (k.1 : ℂ) ^ (s₁ : ℂ)) =
            (2 * Real.log p₀ : ℂ)⁻¹ * (wCoeff A χ m * ((((2 ^ m.1 : ℕ) : ℂ) ^ (s₁ : ℂ))⁻¹ *
              ∑' k : { k : ℕ // Odd k }, oddKResCoeff χ k.1 p₀ z₀ / (k.1 : ℂ) ^ (s₁ : ℂ))) by
          ring]
        congr 2
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have hcp : ((2 ^ m.1 * k.1 : ℕ) : ℂ) ^ (s₁ : ℂ) =
            ((2 ^ m.1 : ℕ) : ℂ) ^ (s₁ : ℂ) * (k.1 : ℂ) ^ (s₁ : ℂ) := by
          rw [Nat.cast_mul, ← Complex.ofReal_natCast (2 ^ m.1), ← Complex.ofReal_natCast k.1,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) _,
            Complex.ofReal_natCast, Complex.ofReal_natCast]
        rw [hcp]
        ring
      simp_rw [hsub, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm, tsum_resDirCoeff_eq_sum_oddKResCoeff hp₀5 hp₀ hC_z hα hA_ω hL_bd hω_bd
      A hs₁]
    dsimp only [resPref]
    ring
  rw [hlim_eq] at hprod_tend
  refine hprod_tend.congr' (Eventually.of_forall fun σ ↦ ?_)
  dsimp only
  rw [zetaNumer_def, Finset.mul_sum]
  have hfac : ∀ χ : DirichletCharacter ℂ 8,
      ((riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) / (1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) /
        zetaDenom (↑s₁, z₀ + ↑σ)) *
      (((1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) * mod8CharWeight A χ (s₁ : ℂ)) *
        ∑' k : { k : ℕ // Odd k }, (σ : ℂ) * oddKTerm χ k (↑s₁, z₀ + ↑σ)) =
      (σ : ℂ) * ((riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) *
        (mod8CharWeight A χ (s₁ : ℂ) *
          ∑' k : { k : ℕ // Odd k }, oddKTerm χ k (↑s₁, z₀ + ↑σ))) /
        zetaDenom (↑s₁, z₀ + ↑σ) := fun χ ↦ by
    rw [tsum_mul_left, show
      ((riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) / (1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) /
        zetaDenom (↑s₁, z₀ + ↑σ)) *
      (((1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) * mod8CharWeight A χ (s₁ : ℂ)) *
        ((σ : ℂ) * ∑' k : { k : ℕ // Odd k }, oddKTerm χ k (↑s₁, z₀ + ↑σ))) =
      ((1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ))) / (1 - (2 : ℂ) ^ (-2 * (s₁ : ℂ)))) *
        ((σ : ℂ) * ((riemannZeta (s₁ : ℂ) / riemannZeta (2 * (s₁ : ℂ))) *
          (mod8CharWeight A χ (s₁ : ℂ) *
            ∑' k : { k : ℕ // Odd k }, oddKTerm χ k (↑s₁, z₀ + ↑σ))) /
          zetaDenom (↑s₁, z₀ + ↑σ)) by ring, div_self h12_ne, one_mul]
  simp_rw [hfac, ← Finset.sum_div, ← Finset.mul_sum]
  ring

private lemma resDirCoeff_one_prime_ne_zero {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    (hp₀4 : p₀ % 4 = 3) :
    resDirCoeff 1 p₀ (imagPolePoint p₀) p₀ ≠ 0 := by
  have hp₀_odd : Odd p₀ := hp₀.odd_of_ne_two (by omega)
  let _ : NeZero p₀ := ⟨hp₀.ne_zero⟩
  let _ : NeZero (8 * p₀) := ⟨mul_ne_zero (by decide) hp₀.ne_zero⟩
  rw [resDirCoeff_of_odd (Or.inl rfl) p₀ (imagPolePoint p₀) hp₀_odd, ite_eq_left rfl,
    oddKResCoeff_def, dite_eq_left ⟨hp₀_odd, dvd_rfl⟩, hp₀.primeFactors, Finset.erase_singleton,
    Finset.prod_empty, div_one]
  have hjac : jacobiSym (-1) p₀ = -1 := by
    rw [jacobiSym.at_neg_one hp₀_odd, ZMod.χ₄_nat_three_mod_four hp₀4]
  rw [hjac, Int.cast_neg, Int.cast_one, neg_one_mul, neg_ne_zero]
  exact twistChar_one_LFunction_imagPolePoint_ne_zero hp₀5 hp₀ hp₀4 hp₀_odd

private lemma twistChar_chi4_sq_eq_changeLevel {p₀ : ℕ} (hp₀ : p₀.Prime) (hp₀_odd : Odd p₀) :
    twistChar χ₄Mod8 (p₀ ^ 2) hp₀_odd.pow =
      DirichletCharacter.changeLevel (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) (p₀ ^ 2)) χ₄Mod4 := by
  let _ : NeZero (8 * p₀ ^ 2) := ⟨mul_ne_zero (by decide) (pow_ne_zero 2 hp₀.ne_zero)⟩
  ext x
  let n : ℕ := (x : ZMod (8 * p₀ ^ 2)).val
  have hnx : (n : ZMod (8 * p₀ ^ 2)) = x.1 := ZMod.natCast_zmod_val x.1
  have hcop : Nat.Coprime n (8 * p₀ ^ 2) :=
    (ZMod.isUnit_iff_coprime n (8 * p₀ ^ 2)).mp (hnx.symm ▸ x.isUnit)
  have hcop_int : IsCoprime (n : ℤ) ((8 * p₀ ^ 2 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop
  have hcop8 : IsCoprime (n : ℤ) ((8 : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop.coprime_mul_right_right
  have hgcd : (n : ℤ).gcd (p₀ : ℕ) = 1 := by
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact (hcop.coprime_mul_left_right).coprime_dvd_right (dvd_pow_self p₀ (by decide))
  have hjac : jacobiSym (n : ℤ) (p₀ ^ 2) = 1 := by
    let _ : NeZero p₀ := ⟨hp₀.ne_zero⟩
    rw [sq, jacobiSym.mul_right, ← sq, jacobiSym.sq_one hgcd]
  have hL := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₄Mod4 (by decide : 4 ∣ 8) hcop8
  have hR := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₄Mod4
    (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) (p₀ ^ 2)) hcop_int
  rw [← hnx, twistChar_natCast, hjac, Int.cast_one, mul_one, χ₄Mod8_def]
  simpa only [Int.cast_natCast] using hL.trans hR.symm

private lemma resDirCoeff_four_prime_sq_ne_zero {p₀ : ℕ} (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    (hp₀4 : p₀ % 4 = 3) :
    resDirCoeff 4 p₀ (imagPolePoint p₀) (p₀ ^ 2) ≠ 0 := by
  have hp₀_odd : Odd p₀ := hp₀.odd_of_ne_two (by omega)
  have hp₀sq_odd : Odd (p₀ ^ 2) := hp₀_odd.pow
  let _ : NeZero p₀ := ⟨hp₀.ne_zero⟩
  let _ : NeZero (8 * p₀ ^ 2) := ⟨mul_ne_zero (by decide) (pow_ne_zero 2 hp₀.ne_zero)⟩
  rw [resDirCoeff_of_odd (Or.inr rfl) p₀ (imagPolePoint p₀) hp₀sq_odd,
    ite_eq_right (by norm_num : (4 : ℤ) ≠ 1),
    oddKResCoeff_def, oddKResCoeff_def,
    dite_eq_left ⟨hp₀sq_odd, dvd_pow_self p₀ (by decide)⟩,
    dite_eq_left ⟨hp₀sq_odd, dvd_pow_self p₀ (by decide)⟩,
    Nat.primeFactors_pow p₀ (by decide), hp₀.primeFactors, Finset.erase_singleton,
    Finset.prod_empty, div_one, div_one]
  have hjac : jacobiSym (-1) (p₀ ^ 2) = 1 := by
    rw [sq, jacobiSym.mul_right, ← sq, jacobiSym.at_neg_one hp₀_odd,
      ZMod.χ₄_nat_three_mod_four hp₀4]
    norm_num
  rw [hjac, Int.cast_one, one_mul, one_mul]
  have hL1_ne : (twistChar (1 : DirichletCharacter ℂ 8) (p₀ ^ 2) hp₀sq_odd).LFunction
      (imagPolePoint p₀) ≠ 0 := by
    have htriv : twistChar (1 : DirichletCharacter ℂ 8) (p₀ ^ 2) hp₀sq_odd = 1 := by
      ext x
      let n : ℕ := (x : ZMod (8 * p₀ ^ 2)).val
      have hnx : (n : ZMod (8 * p₀ ^ 2)) = x.1 := ZMod.natCast_zmod_val x.1
      have hcop : Nat.Coprime n (8 * p₀ ^ 2) :=
        (ZMod.isUnit_iff_coprime n (8 * p₀ ^ 2)).mp (hnx.symm ▸ x.isUnit)
      have hcop8 : IsUnit (n : ZMod 8) :=
        (ZMod.isUnit_iff_coprime n 8).mpr hcop.coprime_mul_right_right
      have hgcd : (n : ℤ).gcd (p₀ : ℕ) = 1 := by
        rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
        exact (hcop.coprime_mul_left_right).coprime_dvd_right (dvd_pow_self p₀ (by decide))
      have hjac_n : jacobiSym (n : ℤ) (p₀ ^ 2) = 1 := by
        rw [sq, jacobiSym.mul_right, ← sq, jacobiSym.sq_one hgcd]
      rw [← hnx, twistChar_natCast, MulChar.one_apply hcop8, one_mul, hjac_n, Int.cast_one,
        MulChar.one_apply (hnx.symm ▸ x.isUnit)]
    have hz_ne1 : imagPolePoint p₀ ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      rw [imagPolePoint_re, Complex.one_re] at this
      norm_num at this
    rw [htriv]
    change DirichletCharacter.LFunctionTrivChar (8 * p₀ ^ 2) (imagPolePoint p₀) ≠ 0
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 8 * p₀ ^ 2) hz_ne1,
      Nat.primeFactors_mul (by decide : 8 ≠ 0) (pow_ne_zero 2 hp₀.ne_zero),
      primeFactors_eight_eq, Nat.primeFactors_pow p₀ (by decide), hp₀.primeFactors,
      Finset.singleton_union, Finset.prod_insert (Finset.notMem_singleton.mpr (by omega : 2 ≠ p₀)),
      Finset.prod_singleton, prime_cpow_neg_imagPolePoint hp₀]
    norm_num
    refine ⟨?_, ?_⟩
    · have h2 := two_cpow_ne_one hp₀ (by omega : p₀ ≠ 2)
      rw [imagPolePoint_def, Complex.ofReal_div]
      exact fun h ↦ h2 (sub_eq_zero.mp h).symm
    · have hz_eq : imagPolePoint p₀ = ((Real.pi / Real.log p₀ : ℝ) : ℂ) * Complex.I := by
        rw [imagPolePoint_def]; push_cast; ring
      have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
      rw [hz_eq]
      exact riemannZeta_ne_zero_of_re_eq_zero (div_pos Real.pi_pos hlog_pos).ne'
  have hL4_zero : (twistChar χ₄Mod8 (p₀ ^ 2) hp₀sq_odd).LFunction (imagPolePoint p₀) = 0 := by
    rw [twistChar_chi4_sq_eq_changeLevel hp₀ hp₀_odd,
      DirichletCharacter.LFunction_changeLevel
        (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) (p₀ ^ 2)) χ₄Mod4 (Or.inl χ₄Mod4_ne_one)]
    have hp₀_mem : p₀ ∈ (8 * p₀ ^ 2).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp₀, dvd_mul_of_dvd_right (dvd_pow_self p₀ (by decide)) 8,
        mul_ne_zero (by decide) (pow_ne_zero 2 hp₀.ne_zero)⟩
    have hfac0 : 1 - χ₄Mod4 (p₀ : ℕ) * (p₀ : ℂ) ^ (-imagPolePoint p₀) = 0 := by
      rw [χ₄Mod4_natCast, ZMod.χ₄_nat_three_mod_four hp₀4, Int.cast_neg, Int.cast_one,
        prime_cpow_neg_imagPolePoint hp₀]
      norm_num
    rw [Finset.prod_eq_zero hp₀_mem hfac0, mul_zero]
  rw [hL4_zero, sub_zero]
  exact hL1_ne

private lemma exists_cutoff_tsum_resDirCoeff_ne_zero {A : ℤ} {p₀ : ℕ}
    (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime)
    {C_z α A_ω : ℝ} (hC_z : 0 < C_z) (hα : 2 ≤ α) (hA_ω : 0 < A_ω)
    (hL_bd : ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
      ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖η.LFunction (imagPolePoint p₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α)
    (hω_bd : ∀ n : ℕ, n ≠ 0 → (4 * (1 + Real.log p₀)) ^ n.primeFactors.card ≤
      A_ω * (n : ℝ) ^ (1 / 2 : ℝ))
    (hex : ∃ N : ℕ, resDirCoeff A p₀ (imagPolePoint p₀) N ≠ 0) :
    ∃ C_res : ℝ, α + 5 ≤ C_res ∧ ∀ s₁ : ℝ, C_res < s₁ →
      (∑' N : ℕ, resDirCoeff A p₀ (imagPolePoint p₀) N / (N : ℂ) ^ (s₁ : ℂ)) ≠ 0 := by
  classical
  let z₀ := imagPolePoint p₀
  let N₀ : ℕ := Nat.find hex
  have hN₀_ne : resDirCoeff A p₀ z₀ N₀ ≠ 0 := Nat.find_spec hex
  have hN₀_pos : 0 < N₀ := by
    by_contra h0
    have hN0 : N₀ = 0 := by omega
    rw [hN0, resDirCoeff_zero] at hN₀_ne
    exact hN₀_ne rfl
  let c₀ : ℝ := ‖resDirCoeff A p₀ z₀ N₀‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hN₀_ne
  let M_tot : ℝ := 4 * (Fintype.card (DirichletCharacter ℂ 8) : ℝ) * (C_z * 8 ^ α * A_ω)
  have hM_tot : 0 ≤ M_tot := by positivity
  let S₂ : ℝ := ∑' N : ℕ, ((N : ℝ) ^ (2 : ℝ))⁻¹
  have hS₂_sum : Summable fun N : ℕ ↦ ((N : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
  let K_tail : ℝ := M_tot * S₂ * ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 : ℝ)
  have hK_tail_nn : 0 ≤ K_tail := by positivity
  have hratio_pos : 0 < (N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ) := by positivity
  have hratio_lt1 : (N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_succ_self N₀
  obtain ⟨K_pow, hK_pow⟩ := exists_pow_lt_of_lt_one
    (div_pos (half_pos hc₀_pos) (by positivity : 0 < K_tail + 1)) hratio_lt1
  refine ⟨max (α + 5) (K_pow : ℝ), le_max_left _ _, fun s₁ hs₁ ↦ ?_⟩
  have hs₁_5 : α + 5 < s₁ := lt_of_le_of_lt (le_max_left _ _) hs₁
  have hs₁_α : α + 4 < s₁ := by linarith
  have hs₁_K : (K_pow : ℝ) < s₁ := lt_of_le_of_lt (le_max_right _ _) hs₁
  have hsum_full := summable_resDirCoeff_div hp₀5 hp₀ hC_z hα hA_ω hL_bd hω_bd A hs₁_α
  let term : ℕ → ℂ := fun N ↦ resDirCoeff A p₀ z₀ N / (N : ℂ) ^ (s₁ : ℂ)
  have hsplit : (∑' N : ℕ, term N) =
      term N₀ + ∑' N : { N : ℕ // N₀ + 1 ≤ N }, term N.1 := by
    let term_tail : ℕ → ℂ := fun N ↦ if N₀ + 1 ≤ N then term N else 0
    have hsplit_fun : term = fun N ↦ (if N = N₀ then term N₀ else 0) + term_tail N := by
      ext N
      rcases lt_trichotomy N N₀ with hlt | rfl | hgt
      · have h0 : resDirCoeff A p₀ z₀ N = 0 :=
          by_contra fun hc ↦ Nat.find_min hex hlt hc
        have hterm0 : term N = 0 := by simp [term, h0]
        rw [hterm0, ite_eq_right hlt.ne, zero_add]
        dsimp [term_tail]
        exact (ite_eq_right (by omega)).symm
      · simp [term_tail]
      · dsimp [term_tail]
        rw [ite_eq_right hgt.ne', zero_add, ite_eq_left (Nat.succ_le_of_lt hgt)]
    have hsum1 : Summable fun N : ℕ ↦ if N = N₀ then term N₀ else 0 :=
      summable_of_ne_finset_zero (s := {N₀}) fun N hN ↦
        ite_eq_right (Finset.notMem_singleton.mp hN)
    have hsum2 : Summable term_tail := by
      refine hsum_full.norm.of_norm_bounded_eventually (Eventually.of_forall fun N ↦ ?_)
      dsimp only [term_tail, term, z₀]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    have hsupp : Function.support term_tail ⊆ { N : ℕ | N₀ + 1 ≤ N } := by
      intro N hN
      by_contra hnot
      exact hN (ite_eq_right hnot)
    conv_lhs => rw [hsplit_fun]
    rw [hsum1.tsum_add hsum2, tsum_ite_eq, add_left_cancel_iff,
      ← tsum_subtype_eq_of_support_subset hsupp]
    exact tsum_congr fun N ↦ by dsimp only [term_tail]; exact ite_eq_left N.2
  have htail_bd : ‖∑' N : { N : ℕ // N₀ + 1 ≤ N }, term N.1‖ ≤
      K_tail * ((N₀ + 1 : ℕ) : ℝ) ^ (-s₁) := by
    have hsum_sub : Summable fun N : { N : ℕ // N₀ + 1 ≤ N } ↦ term N.1 :=
      hsum_full.comp_injective Subtype.val_injective
    have hbound : ∀ N : { N : ℕ // N₀ + 1 ≤ N },
        ‖term N.1‖ ≤ (M_tot * ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁)) * ((N.1 : ℝ) ^ (2 : ℝ))⁻¹ :=
      fun N ↦ by
        have hN_pos : 0 < N.1 := by omega
        have hN_ge : ((N₀ + 1 : ℕ) : ℝ) ≤ (N.1 : ℝ) := by exact_mod_cast N.2
        have hbd := norm_resDirCoeff_le hp₀5 hp₀ hC_z hα hA_ω hL_bd hω_bd A N.1
        dsimp only [term]
        rw [norm_div, Complex.norm_natCast_cpow_of_pos hN_pos, Complex.ofReal_re, div_eq_mul_inv,
          ← Real.rpow_neg (Nat.cast_nonneg N.1)]
        have hexp_neg : α + 9 / 2 - s₁ ≤ 0 := by linarith
        have hpow_le : (N.1 : ℝ) ^ (α + 9 / 2 - s₁) ≤
            ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hN_ge hexp_neg
        calc ‖resDirCoeff A p₀ z₀ N.1‖ * (N.1 : ℝ) ^ (-s₁)
            ≤ (M_tot * (N.1 : ℝ) ^ (α + 5 / 2 : ℝ)) * (N.1 : ℝ) ^ (-s₁) :=
              mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = M_tot * ((N.1 : ℝ) ^ (α + 5 / 2 : ℝ) * (N.1 : ℝ) ^ (-s₁)) := by ring
          _ = M_tot * ((N.1 : ℝ) ^ (α + 9 / 2 - s₁) * (N.1 : ℝ) ^ (-2 : ℝ)) := by
              rw [← Real.rpow_add (Nat.cast_pos.mpr hN_pos),
                ← Real.rpow_add (Nat.cast_pos.mpr hN_pos)]
              congr 2; ring
          _ = M_tot * ((N.1 : ℝ) ^ (α + 9 / 2 - s₁) * ((N.1 : ℝ) ^ (2 : ℝ))⁻¹) := by
              rw [Real.rpow_neg (Nat.cast_nonneg N.1)]
          _ ≤ M_tot * (((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁) * ((N.1 : ℝ) ^ (2 : ℝ))⁻¹) := by
              gcongr
          _ = (M_tot * ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁)) * ((N.1 : ℝ) ^ (2 : ℝ))⁻¹ := by
              ring
    have hsum_maj : Summable fun N : { N : ℕ // N₀ + 1 ≤ N } ↦
        (M_tot * ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁)) * ((N.1 : ℝ) ^ (2 : ℝ))⁻¹ :=
      (hS₂_sum.comp_injective Subtype.val_injective).mul_left _
    have hS₂_sub : (∑' N : { N : ℕ // N₀ + 1 ≤ N }, ((N.1 : ℝ) ^ (2 : ℝ))⁻¹) ≤ S₂ :=
      Summable.tsum_subtype_le (fun N : ℕ ↦ ((N : ℝ) ^ (2 : ℝ))⁻¹) { N : ℕ | N₀ + 1 ≤ N }
        (fun _ ↦ by positivity) hS₂_sum
    calc ‖∑' N : { N : ℕ // N₀ + 1 ≤ N }, term N.1‖
        ≤ ∑' N : { N : ℕ // N₀ + 1 ≤ N }, ‖term N.1‖ := norm_tsum_le_tsum_norm hsum_sub.norm
      _ ≤ ∑' N : { N : ℕ // N₀ + 1 ≤ N },
            (M_tot * ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁)) * ((N.1 : ℝ) ^ (2 : ℝ))⁻¹ :=
          hsum_sub.norm.tsum_le_tsum hbound hsum_maj
      _ = (M_tot * ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁)) *
            ∑' N : { N : ℕ // N₀ + 1 ≤ N }, ((N.1 : ℝ) ^ (2 : ℝ))⁻¹ := tsum_mul_left
      _ ≤ (M_tot * ((N₀ + 1 : ℕ) : ℝ) ^ (α + 9 / 2 - s₁)) * S₂ :=
          mul_le_mul_of_nonneg_left hS₂_sub (by positivity)
      _ = K_tail * ((N₀ + 1 : ℕ) : ℝ) ^ (-s₁) := by
          dsimp [K_tail]
          rw [show α + 9 / 2 - s₁ = (α + 9 / 2 : ℝ) + (-s₁) by ring,
            Real.rpow_add (by positivity : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ))]
          ring
  have hlead_norm : ‖term N₀‖ = c₀ * (N₀ : ℝ) ^ (-s₁) := by
    dsimp [term, c₀]
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hN₀_pos, Complex.ofReal_re, div_eq_mul_inv,
      ← Real.rpow_neg (Nat.cast_nonneg N₀)]
  have hratio_s₁ : ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁ < (c₀ / 2) / (K_tail + 1) := by
    calc ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁
        ≤ ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ (K_pow : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_lt1.le hs₁_K.le
      _ = ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ K_pow := Real.rpow_natCast _ _
      _ < (c₀ / 2) / (K_tail + 1) := hK_pow
  have htail_lt_half : ‖∑' N : { N : ℕ // N₀ + 1 ≤ N }, term N.1‖ < ‖term N₀‖ / 2 := by
    have hK_lt : K_tail * ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁ < c₀ / 2 := by
      have h1 : K_tail * (((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁) ≤
          (K_tail + 1) * (((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (K_tail + 1) * (((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁) <
          (K_tail + 1) * ((c₀ / 2) / (K_tail + 1)) :=
        mul_lt_mul_of_pos_left hratio_s₁ (by positivity)
      rw [mul_div_cancel₀ _ (by positivity : K_tail + 1 ≠ 0)] at h2
      exact lt_of_le_of_lt h1 h2
    have hpow_div : ((N₀ + 1 : ℕ) : ℝ) ^ (-s₁) =
        ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁ * (N₀ : ℝ) ^ (-s₁) := by
      have hN₀r : (0 : ℝ) < N₀ := by positivity
      have hN₁r : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := by positivity
      rw [Real.div_rpow hN₀r.le hN₁r.le, Real.rpow_neg hN₁r.le, Real.rpow_neg hN₀r.le]
      field_simp [(Real.rpow_pos_of_pos hN₀r s₁).ne', (Real.rpow_pos_of_pos hN₁r s₁).ne']
    calc ‖∑' N : { N : ℕ // N₀ + 1 ≤ N }, term N.1‖
        ≤ K_tail * ((N₀ + 1 : ℕ) : ℝ) ^ (-s₁) := htail_bd
      _ = (K_tail * ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ s₁) * (N₀ : ℝ) ^ (-s₁) := by
          rw [hpow_div]; ring
      _ < (c₀ / 2) * (N₀ : ℝ) ^ (-s₁) :=
          mul_lt_mul_of_pos_right hK_lt (Real.rpow_pos_of_pos (by positivity) _)
      _ = ‖term N₀‖ / 2 := by rw [hlead_norm]; ring
  rw [hsplit]
  intro hzero
  have hnorm_eq : ‖term N₀‖ = ‖-(∑' N : { N : ℕ // N₀ + 1 ≤ N }, term N.1)‖ := by
    rw [eq_neg_of_add_eq_zero_left hzero]
  rw [norm_neg] at hnorm_eq
  linarith [norm_nonneg (term N₀)]

/-! ### 2. Global Meromorphy Refutations for `zetaTilde`, `zetaTwoVar`, and `zetaBinaryForm` -/

private lemma not_exists_meromorphic_univ_zetaTilde_of_one_or_four {A : ℤ}
    (hA_cases : A = 1 ∨ A = 4) :
    ¬ ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F Set.univ ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTilde A 1 s₁ s₂ := by
  rintro ⟨F, hF_mero, hF_eq⟩
  refine hF_mero.no_dense_imag_poles fun ε hε ↦ ?_
  obtain ⟨p₀, hp₀5, hp₀, hp₀4, hz₀_ball, hz₀_ne⟩ :=
    exists_prime_mod_four_imagPolePoint_mem_ball hε
  let z₀ := imagPolePoint p₀
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have hz₀_re : z₀.re = 0 := imagPolePoint_re p₀
  have hz₀_im : 0 < z₀.im := by rw [imagPolePoint_im]; exact div_pos Real.pi_pos hlog_pos
  obtain ⟨C_z, α, hC_z, hα, hL_bd⟩ := exists_uniform_LFunction_bound_on_segment hz₀_re hz₀_im
  obtain ⟨A_ω, hA_ω, hω_bd⟩ :=
    TauCeti.exists_pow_card_primeFactors_le_mul_rpow (C := 4 * (1 + Real.log p₀)) (ε := 1 / 2)
      (by linarith) (by norm_num)
  have hex : ∃ N : ℕ, resDirCoeff A p₀ z₀ N ≠ 0 := by
    rcases hA_cases with rfl | rfl
    · exact ⟨p₀, resDirCoeff_one_prime_ne_zero hp₀5 hp₀ hp₀4⟩
    · exact ⟨p₀ ^ 2, resDirCoeff_four_prime_sq_ne_zero hp₀5 hp₀ hp₀4⟩
  obtain ⟨C_res, hC_res, hdir_ne⟩ :=
    exists_cutoff_tsum_resDirCoeff_ne_zero hp₀5 hp₀ hC_z hα hA_ω hL_bd hω_bd hex
  have hA_pos : 0 < A := by rcases hA_cases with rfl | rfl <;> norm_num
  have hcopA : ∀ n : ℕ, Nat.Coprime n (2 * A.natAbs) ↔ Odd n := fun n ↦ by
    rcases hA_cases with rfl | rfl
    · simp [Nat.coprime_two_right]
    · simpa [show 2 * (4 : ℤ).natAbs = 8 by decide] using coprime_eight_iff_odd n
  have hH_pos : ∀ p ∈ meroStripDomain C_res, 1 < p.2.re → zetaDenom p ≠ 0 := fun p _ hp2 ↦ by
    rw [zetaDenom_def, zetaDenom₂_def]
    refine mul_ne_zero ?_ (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith))
    intro h0
    have hnorm : ‖(2 : ℂ) ^ (-2 * p.2)‖ < 1 := by
      nth_rw 1 [← Complex.ofReal_ofNat]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      have hre : (-2 * p.2).re = -2 * p.2.re := by simp
      rw [hre]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [← sub_eq_zero.mp h0, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have heq_far : ∀ p ∈ meroStripDomain C_res, 1 < p.2.re →
      F p = zetaNumer A p / zetaDenom p := fun p hp hp2 ↦ by
    rw [meroStripDomain_def] at hp
    have hp1 : 1 < p.1.re := by linarith [hp.1, hC_res, hα]
    have hp_eq : p = (p.1, p.2) := Prod.eta p
    rw [hp_eq, hF_eq p.1 p.2 hp1 hp2, ← hp_eq]
    exact zetaTilde_eq_div_of_mod8_periodic hA_pos hcopA
      (corrCoeff_mod8_periodic_of_one_or_four hA_cases p.1) hp1 hp2
  obtain ⟨E, hE, hev_div⟩ := eventually_eq_div_on_boundary_outside_countable hF_mero
    (analyticOnNhd_zetaNumer A (by linarith)) (analyticOnNhd_zetaDenom C_res)
    hH_pos heq_far hz₀_re hz₀_im
    fun s₁ _ ↦ zetaDenom_bdry_continuousAt_and_ne_zero hp₀5 hp₀ s₁
  refine ⟨z₀, hz₀_ball, hz₀_ne, C_res + 1, E, hE, fun s₁ hs₁ hs₁E ↦ ?_⟩
  have hs₁_C_res : C_res < s₁ := by linarith
  have hs₁_α : α + 4 < s₁ := by linarith
  have hs₁_1 : 1 < s₁ := by linarith
  let L : ℂ := resPref s₁ p₀ z₀ * ∑' N : ℕ, resDirCoeff A p₀ z₀ N / (N : ℂ) ^ (s₁ : ℂ)
  refine ⟨L, mul_ne_zero (resPref_ne_zero hp₀5 hp₀ hs₁_1) (hdir_ne s₁ hs₁_C_res), ?_⟩
  have htend := tendsto_sigma_mul_zetaNumer_div_zetaDenom hA_cases hp₀5 hp₀ hC_z hα hA_ω
    hL_bd hω_bd hs₁_α
  refine htend.congr' ?_
  filter_upwards [hev_div s₁ hs₁ hs₁E] with σ hσ
  rw [hσ]

private lemma zetaTwoVar_eq_zetaTilde_of_one_or_four {A : ℤ} (hA_cases : A = 1 ∨ A = 4)
    {s₁ s₂ : ℂ} (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTwoVar A 1 s₁ s₂ = zetaTilde A 1 s₁ s₂ := by
  have hA_pos : 0 < A := by rcases hA_cases with rfl | rfl <;> norm_num
  rw [zetaTwoVar_eq_sum_divisors_zetaCoprimeFilter hA_pos one_ne_zero isCoprime_one_right hs₁ hs₂]
  have hdiv : ((1 : ℤ).natAbs.divisors) = {1} := by decide
  rw [hdiv, Finset.sum_singleton, ite_eq_left ⟨odd_one, squarefree_one⟩,
    Nat.cast_one, Complex.one_cpow, one_mul, Nat.cast_one, Int.ediv_one,
    ← zetaCoprime_eq_zetaCoprimeFilter_one,
    zetaCoprime_eq_zetaTilde_add_sum_subset hA_pos isCoprime_one_right hs₁ hs₂]
  have hsqf : oddSqfPrimes A = ∅ := by
    rw [oddSqfPrimes_def]
    rcases hA_cases with rfl | rfl
    · simp
    · have h4 : (4 : ℤ).natAbs = 2 ^ 2 := by norm_num
      rw [h4, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
      simp
  rw [hsqf, Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty, add_zero]

/-- **Refutation of Proposition 2.3** (`arXiv:2309.05861v3`, `main.tex` lines 380–382):
`\tilde\zeta_{1, 1}(s₁, s₂)` admits no meromorphic continuation to all of `ℂ × ℂ`. -/
theorem not_exists_meromorphic_univ_zetaTilde_one_one :
    ¬ ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F Set.univ ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTilde 1 1 s₁ s₂ :=
  not_exists_meromorphic_univ_zetaTilde_of_one_or_four (Or.inl rfl)

/-- Existence witness refuting global `ℂ × ℂ` meromorphy of `\tilde\zeta_{A, B}` for coprime
`A > 0` and `B` (`(A, B) = (1, 1)`). -/
theorem exists_coprime_not_meromorphic_univ_zetaTilde :
    ∃ A B : ℤ, 0 < A ∧ IsCoprime A B ∧
      ¬ ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F Set.univ ∧
        ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTilde A B s₁ s₂ :=
  ⟨1, 1, one_pos, isCoprime_one_left, not_exists_meromorphic_univ_zetaTilde_one_one⟩

/-- **Refutation of Theorem 2.4** (`arXiv:2309.05861v3`, `main.tex` lines 407–409):
`Z_{1, 1}(s₁, s₂)` admits no meromorphic continuation to all of `ℂ × ℂ`. -/
theorem not_exists_meromorphic_univ_zetaTwoVar_one_one :
    ¬ ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F Set.univ ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTwoVar 1 1 s₁ s₂ := by
  rintro ⟨F, hF_mero, hF_eq⟩
  refine not_exists_meromorphic_univ_zetaTilde_one_one ⟨F, hF_mero, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  rw [hF_eq s₁ s₂ hs₁ hs₂, zetaTwoVar_eq_zetaTilde_of_one_or_four (Or.inl rfl) hs₁ hs₂]

/-- Existence witness refuting global `ℂ × ℂ` meromorphy of `Z_{A, B}` for coprime `A > 0` and
`B` (`(A, B) = (1, 1)`). -/
theorem exists_coprime_not_meromorphic_univ_zetaTwoVar :
    ∃ A B : ℤ, 0 < A ∧ IsCoprime A B ∧
      ¬ ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F Set.univ ∧
        ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaTwoVar A B s₁ s₂ :=
  ⟨1, 1, one_pos, isCoprime_one_left, not_exists_meromorphic_univ_zetaTwoVar_one_one⟩

/-- **Refutation of Theorem 1.2** (`arXiv:2309.05861v3`, `main.tex` lines 88–90):
for binary quadratic forms (`d = 2`), `Z_2(s₁, s₂) = \frac{1}{2} Z_{4, 1}(s₁, s₂)` admits no
meromorphic continuation to all of `ℂ × ℂ`. -/
theorem not_exists_meromorphic_univ_zetaBinaryForm_two :
    ¬ ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F Set.univ ∧
      ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaBinaryForm 2 s₁ s₂ := by
  rintro ⟨F, hF_mero, hF_eq⟩
  have h2F_mero : IsMeromorphicOn (fun p ↦ (2 : ℂ) * F p) Set.univ := fun z hz ↦ by
    obtain ⟨V, hV_open, hV_conn, hzV, hVU, g, h, hg, hh, hh_ne, heq⟩ := hF_mero z hz
    refine ⟨V, hV_open, hV_conn, hzV, hVU, (fun p ↦ (2 : ℂ) * g p), h,
      (fun p hp ↦ analyticAt_const.mul (hg p hp)), hh, hh_ne, fun w hw hhw ↦ ?_⟩
    dsimp only
    rw [heq w hw hhw]
    ring
  refine not_exists_meromorphic_univ_zetaTilde_of_one_or_four (Or.inr rfl)
    ⟨fun p ↦ (2 : ℂ) * F p, h2F_mero, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  have hz2 : zetaBinaryForm 2 s₁ s₂ = (1 / 2 : ℂ) * zetaTwoVar 4 1 s₁ s₂ := by
    simpa using zetaBinaryForm_even_eq 1 s₁ s₂
  dsimp only
  rw [hF_eq s₁ s₂ hs₁ hs₂, hz2, zetaTwoVar_eq_zetaTilde_of_one_or_four (Or.inr rfl) hs₁ hs₂]
  ring

/-- Existence witness refuting global `ℂ × ℂ` meromorphy of `Z_d` for degree `d ≥ 2` (`d = 2`). -/
theorem exists_deg_ge_two_not_meromorphic_univ_zetaBinaryForm :
    ∃ d : ℕ, 2 ≤ d ∧
      ¬ ∃ F : ℂ × ℂ → ℂ, IsMeromorphicOn F Set.univ ∧
        ∀ s₁ s₂ : ℂ, 1 < s₁.re → 1 < s₂.re → F (s₁, s₂) = zetaBinaryForm d s₁ s₂ :=
  ⟨2, le_rfl, not_exists_meromorphic_univ_zetaBinaryForm_two⟩

end Papers.arxiv_2309_05861
