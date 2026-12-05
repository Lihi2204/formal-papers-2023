module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. A. Sakran, "On the Approximate
   Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
   Polynomials", arXiv:2307.09419 (2023-07-18), https://arxiv.org/abs/2307.09419.
   Original paper copyright (c) 2023 M. R. A. Sakran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
public import Papers.arxiv_2307_09419.Defs

/-!
# Discrete Gronwall Inequalities and Weighted Chebyshev–Lobatto Moments (`arXiv:2307.09419`)

Formalizes the discrete Gronwall inequalities and the weighted Chebyshev–Lobatto moment identities
from Section 3 of M. R. A. Sakran, *On the Approximate Solution of Integral Equations with
Logarithmic Kernels Using the Third Kind of Chebyshev Polynomials* (`arXiv:2307.09419v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Exponential discrete Gronwall bound for constant step size (`discrete_gronwall_le_exp_of_sum`).
2. Weakly singular logarithmic discrete Gronwall inequality on nonuniform partitions
   (`weakly_singular_log_discrete_gronwall`) absorbing local contraction weights `w₁` (`∑ w₁ ≤ θ`)
   and variable-step history weights `hStep l * M`.
3. Weighted Chebyshev–Lobatto moment sum (`chebLobattoMomentSum`), trigonometric product identity
   (`one_add_cos_div_two_mul_V_real_cos`), universal moment formula (`chebLobattoMomentSum_eq`)
   valid for all `1 ≤ ν`, `1 ≤ j`, and `r : ℕ`, direct `ν = 1` specialization
   (`chebLobattoMomentSum_one`), and the scoped three-branch specialization
   (`chebLobattoMomentSum_paper_eq`) for `ν = 1 ∨ (r ≤ ν ∧ j ≤ ν + 1)`.

## Main declarations

* Discrete Gronwall inequalities:
  `Papers.«arxiv-2307.09419».discrete_gronwall_le_exp_of_sum`,
  `Papers.«arxiv-2307.09419».weakly_singular_log_discrete_gronwall`.
* Weighted Chebyshev–Lobatto moments:
  `Papers.«arxiv-2307.09419».chebLobattoMomentSum`,
  `Papers.«arxiv-2307.09419».chebLobattoMomentSum_def`,
  `Papers.«arxiv-2307.09419».one_add_cos_div_two_mul_V_real_cos`,
  `Papers.«arxiv-2307.09419».chebLobattoMomentSum_eq`,
  `Papers.«arxiv-2307.09419».chebLobattoMomentSum_one`,
  `Papers.«arxiv-2307.09419».chebLobattoMomentSum_paper_eq`,
  `Papers.«arxiv-2307.09419».chebLobattoMomentSum_two_four_zero_ne`,
  `Papers.«arxiv-2307.09419».chebLobattoMomentSum_two_one_three_ne`.

## Source correspondence

* `main.tex` (`arXiv:2307.09419v1`, Section 3):
  - Lemma 3.1, Eqs. (27)–(28) (lines 230–240): `discrete_gronwall_le_exp_of_sum`.
  - Lemma 3.2, Eq. (29) (lines 242–254): `chebLobattoMomentSum`, `chebLobattoMomentSum_eq`,
    `chebLobattoMomentSum_one`, `chebLobattoMomentSum_paper_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_09419

open scoped Polynomial

/-! ### Section 1: Discrete Gronwall Inequalities -/

section Gronwall

/-- Exponential discrete Grönwall bound for sums starting at index `0`: if `0 ≤ h`, `0 < M`,
`0 < δ`, and `|x i| ≤ h * M * ∑ j ∈ Finset.range i, |x j| + δ` for all `1 ≤ i ≤ N`, then
`|x i| ≤ (h * M * |x 0| + δ) * Real.exp (M * (i : ℝ) * h)` for all `1 ≤ i ≤ N`. -/
theorem discrete_gronwall_le_exp_of_sum {x : ℕ → ℝ} {h M δ : ℝ} {N : ℕ}
    (hh : 0 ≤ h) (hM : 0 < M) (hδ : 0 < δ)
    (hx : ∀ i, 1 ≤ i → i ≤ N → |x i| ≤ h * M * ∑ j ∈ Finset.range i, |x j| + δ) :
    ∀ i, 1 ≤ i → i ≤ N → |x i| ≤ (h * M * |x 0| + δ) * Real.exp (M * (i : ℝ) * h) := by
  intro i hi1 hiN
  have hA : 0 ≤ h * M * |x 0| + δ := by positivity
  have hB : 0 ≤ h * M := mul_nonneg hh hM.le
  have hu : ∀ n ≤ i - 1,
      |x (n + 1)| ≤ (h * M * |x 0| + δ) + (h * M) * ∑ j ∈ Finset.range n, |x (j + 1)| := by
    intro n hn
    have h1 : 1 ≤ n + 1 := by omega
    have h2 : n + 1 ≤ N := by omega
    have hraw := hx (n + 1) h1 h2
    rw [Finset.sum_range_succ'] at hraw
    linarith
  have hgron := discrete_gronwall_exp (u := fun n ↦ |x (n + 1)|) hA hB hu
  have hi_eq : i - 1 + 1 = i := Nat.sub_add_cancel hi1
  rw [hi_eq] at hgron
  have hexp : Real.exp (h * M * ((i - 1 : ℕ) : ℝ)) ≤ Real.exp (M * (i : ℝ) * h) := by
    apply Real.exp_le_exp.mpr
    have hle : ((i - 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.sub_le i 1
    calc
      h * M * ((i - 1 : ℕ) : ℝ) ≤ h * M * (i : ℝ) := mul_le_mul_of_nonneg_left hle hB
      _ = M * (i : ℝ) * h := by ring
  exact hgron.trans (mul_le_mul_of_nonneg_left hexp hA)

/-- Weakly singular logarithmic discrete Grönwall inequality on a nonuniform mesh: if `0 ≤ θ < 1`,
`0 ≤ M`, `0 ≤ δ`, `0 ≤ X`, nonnegative step sizes `hStep` satisfy `hStep l ≤ hMax` (`l < N`),
`∑_{l < N} hStep l ≤ X`, and `4 * M * hMax ≤ (1 - θ) * Real.log 2`, nonnegative weights `w₁` satisfy
`∑_{l < i} w₁ i l ≤ θ` (`i ≤ N`), and nonnegative `e` satisfies
`e i ≤ ∑_{l < i} (w₁ i l + hStep l * M) * e l + δ` for all `i ≤ N`, then
`e i ≤ (2 / (1 - θ)) * Real.exp (4 * M / (1 - θ) * X) * δ` for all `i ≤ N`. -/
theorem weakly_singular_log_discrete_gronwall
    {e : ℕ → ℝ} {w₁ : ℕ → ℕ → ℝ} {hStep : ℕ → ℝ} {M δ θ hMax X : ℝ} {N : ℕ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hX : 0 ≤ X)
    (hh_nn : ∀ l, 0 ≤ hStep l) (hh_le : ∀ l < N, hStep l ≤ hMax)
    (hsum_le : ∑ l ∈ Finset.range N, hStep l ≤ X)
    (hsmall : 4 * M * hMax ≤ (1 - θ) * Real.log 2)
    (hw1_nn : ∀ i l, 0 ≤ w₁ i l) (hw1_sum : ∀ i ≤ N, ∑ l ∈ Finset.range i, w₁ i l ≤ θ)
    (he_nn : ∀ i ≤ N, 0 ≤ e i)
    (he : ∀ i ≤ N, e i ≤ (∑ l ∈ Finset.range i, (w₁ i l + hStep l * M) * e l) + δ) :
    ∀ i ≤ N, e i ≤ (2 / (1 - θ)) * Real.exp (4 * M / (1 - θ) * X) * δ := by
  let x : ℕ → ℝ := fun n ↦ ∑ l ∈ Finset.range n, hStep l
  let lam : ℝ := 4 * M / (1 - θ)
  let et : ℕ → ℝ := fun i ↦ Real.exp (-lam * x i) * e i
  let Emax : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ et
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hlam : 0 ≤ lam := div_nonneg (mul_nonneg (by norm_num) hM) h1θ.le
  have hx0 : x 0 = 0 := by simp [x]
  have hx_succ : ∀ n, x (n + 1) = x n + hStep n := fun n ↦ Finset.sum_range_succ hStep n
  have hx_mono : Monotone x :=
    monotone_nat_of_le_succ fun n ↦ by rw [hx_succ]; linarith [hh_nn n]
  have hx_nonneg : ∀ n, 0 ≤ x n := fun n ↦ by rw [← hx0]; exact hx_mono (Nat.zero_le n)
  have hx_le_X : ∀ i ≤ N, x i ≤ X := fun i hi ↦ (hx_mono hi).trans hsum_le
  have het_nonneg : ∀ i ≤ N, 0 ≤ et i := fun i hi ↦
    mul_nonneg (Real.exp_pos _).le (he_nn i hi)
  have hEmax_nonneg : 0 ≤ Emax :=
    (het_nonneg 0 (Nat.zero_le N)).trans
      (Finset.le_sup' et (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  have hlam_hMax : lam * hMax ≤ Real.log 2 := by
    dsimp [lam]
    rw [div_mul_eq_mul_div, div_le_iff₀ h1θ]
    linarith
  have hexp_hMax : Real.exp (lam * hMax) ≤ 2 := by
    calc
      Real.exp (lam * hMax) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlam_hMax
      _ = 2 := Real.exp_log zero_lt_two
  have h1θ_le1 : 1 - θ ≤ 1 := by linarith
  have hhalf_nonneg : 0 ≤ (1 + θ) / 2 := by linarith
  have h1_le_expX : 1 ≤ Real.exp (lam * X) := Real.one_le_exp (mul_nonneg hlam hX)
  have hEmax_step : ∀ i ∈ Finset.range (N + 1), et i ≤ ((1 + θ) / 2) * Emax + δ := by
    intro i hi
    have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · have h0 := he 0 (Nat.zero_le N)
      rw [Finset.range_zero, Finset.sum_empty, zero_add] at h0
      have het0 : et 0 ≤ δ := by
        dsimp [et]
        rw [hx0, mul_zero, Real.exp_zero, one_mul]
        exact h0
      exact het0.trans (le_add_of_nonneg_left (mul_nonneg hhalf_nonneg hEmax_nonneg))
    · have htele : lam * ∑ l ∈ Finset.range i, hStep l * Real.exp (lam * x l) ≤
          2 * Real.exp (lam * x i) := by
        have hterm : ∀ l ∈ Finset.range i, lam * (hStep l * Real.exp (lam * x l)) ≤
            2 * (Real.exp (lam * x (l + 1)) - Real.exp (lam * x l)) := by
          intro l hl
          have hli : l < i := Finset.mem_range.mp hl
          have hl_step : hStep l ≤ hMax := hh_le l (hli.trans_le hiN)
          have hexp_step : Real.exp (lam * hStep l) ≤ 2 :=
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl_step hlam)).trans hexp_hMax
          have hexp_le : lam * hStep l ≤ Real.exp (lam * hStep l) - 1 := by
            linarith [Real.add_one_le_exp (lam * hStep l)]
          have hmono : Real.exp (lam * x l) ≤ Real.exp (lam * x (l + 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx_mono (Nat.le_succ l)) hlam)
          calc
            lam * (hStep l * Real.exp (lam * x l))
              ≤ lam * (hStep l * Real.exp (lam * x (l + 1))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (hh_nn l)) hlam
            _ = Real.exp (lam * hStep l) * (Real.exp (lam * x l) * (lam * hStep l)) := by
                  rw [hx_succ, mul_add, Real.exp_add]; ring
            _ ≤ 2 * (Real.exp (lam * x l) * (Real.exp (lam * hStep l) - 1)) :=
                  mul_le_mul hexp_step (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
                    (mul_nonneg (Real.exp_pos _).le (mul_nonneg hlam (hh_nn l))) (by norm_num)
            _ = 2 * (Real.exp (lam * x (l + 1)) - Real.exp (lam * x l)) := by
                  rw [hx_succ, mul_add, Real.exp_add]; ring
        calc
          lam * ∑ l ∈ Finset.range i, hStep l * Real.exp (lam * x l)
            = ∑ l ∈ Finset.range i, lam * (hStep l * Real.exp (lam * x l)) := Finset.mul_sum ..
          _ ≤ ∑ l ∈ Finset.range i, 2 * (Real.exp (lam * x (l + 1)) - Real.exp (lam * x l)) :=
              Finset.sum_le_sum hterm
          _ = 2 * ∑ l ∈ Finset.range i, (Real.exp (lam * x (l + 1)) - Real.exp (lam * x l)) :=
              (Finset.mul_sum ..).symm
          _ = 2 * (Real.exp (lam * x i) - Real.exp (lam * x 0)) := by
              rw [Finset.sum_range_sub (fun n ↦ Real.exp (lam * x n)) i]
          _ ≤ 2 * Real.exp (lam * x i) := by linarith [Real.exp_pos (lam * x 0)]
      have hsum_step_le : M * ∑ l ∈ Finset.range i, hStep l * Real.exp (-lam * (x i - x l)) ≤
          (1 - θ) / 2 := by
        have h1 : lam * ∑ l ∈ Finset.range i, hStep l * Real.exp (-lam * (x i - x l)) ≤ 2 := by
          have hmul := mul_le_mul_of_nonneg_left htele (Real.exp_pos (-lam * x i)).le
          have hlhs : Real.exp (-lam * x i) *
                (lam * ∑ l ∈ Finset.range i, hStep l * Real.exp (lam * x l)) =
              lam * ∑ l ∈ Finset.range i, hStep l * Real.exp (-lam * (x i - x l)) := by
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            ring
          have hrhs : Real.exp (-lam * x i) * (2 * Real.exp (lam * x i)) = 2 := by
            rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
          linarith
        have hM_eq : ((1 - θ) / 4) * lam = M := by
          dsimp [lam]
          field_simp [h1θ.ne']
        calc
          M * ∑ l ∈ Finset.range i, hStep l * Real.exp (-lam * (x i - x l))
            = ((1 - θ) / 4) *
                (lam * ∑ l ∈ Finset.range i, hStep l * Real.exp (-lam * (x i - x l))) := by
              rw [← mul_assoc, hM_eq]
          _ ≤ ((1 - θ) / 4) * 2 := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (1 - θ) / 2 := by ring
      have hsplit : Real.exp (-lam * x i) *
            (∑ l ∈ Finset.range i, (w₁ i l + hStep l * M) * e l) ≤
          ((1 + θ) / 2) * Emax := by
        have hterm_le : ∀ l ∈ Finset.range i,
            Real.exp (-lam * x i) * ((w₁ i l + hStep l * M) * e l) ≤
              (w₁ i l + M * (hStep l * Real.exp (-lam * (x i - x l)))) * Emax := by
          intro l hl
          have hli : l < i := Finset.mem_range.mp hl
          have hlN : l ≤ N := hli.le.trans hiN
          have hel : et l ≤ Emax :=
            Finset.le_sup' et (Finset.mem_range.mpr (Nat.lt_succ_of_le hlN))
          have hexp_le_one : Real.exp (-lam * (x i - x l)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hxl_le : x l ≤ x i := hx_mono hli.le
            nlinarith
          have he_eq : e l = Real.exp (lam * x l) * et l := by
            dsimp [et]
            rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
          have hcomb : Real.exp (-lam * x i) * ((w₁ i l + hStep l * M) * e l) =
              (w₁ i l * Real.exp (-lam * (x i - x l)) +
                M * (hStep l * Real.exp (-lam * (x i - x l)))) * et l := by
            rw [he_eq]
            have hexp_sub : Real.exp (-lam * x i) * Real.exp (lam * x l) =
                Real.exp (-lam * (x i - x l)) := by
              rw [← Real.exp_add]
              congr 1
              ring
            calc
              Real.exp (-lam * x i) * ((w₁ i l + hStep l * M) * (Real.exp (lam * x l) * et l))
                = (w₁ i l + hStep l * M) * (Real.exp (-lam * x i) * Real.exp (lam * x l)) *
                    et l := by ring
              _ = (w₁ i l * Real.exp (-lam * (x i - x l)) +
                    M * (hStep l * Real.exp (-lam * (x i - x l)))) * et l := by
                  rw [hexp_sub]; ring
          have hw1_le : w₁ i l * Real.exp (-lam * (x i - x l)) ≤ w₁ i l :=
            mul_le_of_le_one_right (hw1_nn i l) hexp_le_one
          have hc_nonneg : 0 ≤ w₁ i l * Real.exp (-lam * (x i - x l)) +
              M * (hStep l * Real.exp (-lam * (x i - x l))) := by
            have hw := hw1_nn i l
            have hs := hh_nn l
            positivity
          rw [hcomb]
          calc
            (w₁ i l * Real.exp (-lam * (x i - x l)) +
                M * (hStep l * Real.exp (-lam * (x i - x l)))) * et l
              ≤ (w₁ i l * Real.exp (-lam * (x i - x l)) +
                  M * (hStep l * Real.exp (-lam * (x i - x l)))) * Emax :=
                mul_le_mul_of_nonneg_left hel hc_nonneg
            _ ≤ (w₁ i l + M * (hStep l * Real.exp (-lam * (x i - x l)))) * Emax :=
                mul_le_mul_of_nonneg_right (add_le_add hw1_le le_rfl) hEmax_nonneg
        calc
          Real.exp (-lam * x i) * (∑ l ∈ Finset.range i, (w₁ i l + hStep l * M) * e l)
            = ∑ l ∈ Finset.range i, Real.exp (-lam * x i) * ((w₁ i l + hStep l * M) * e l) :=
              Finset.mul_sum ..
          _ ≤ ∑ l ∈ Finset.range i,
                (w₁ i l + M * (hStep l * Real.exp (-lam * (x i - x l)))) * Emax :=
              Finset.sum_le_sum hterm_le
          _ = ((∑ l ∈ Finset.range i, w₁ i l) +
                M * ∑ l ∈ Finset.range i, hStep l * Real.exp (-lam * (x i - x l))) * Emax := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (θ + (1 - θ) / 2) * Emax :=
              mul_le_mul_of_nonneg_right (add_le_add (hw1_sum i hiN) hsum_step_le) hEmax_nonneg
          _ = ((1 + θ) / 2) * Emax := by ring
      have hexp_neg_le : Real.exp (-lam * x i) * δ ≤ δ := by
        have hexp1 : Real.exp (-lam * x i) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [hx_nonneg i]
        exact mul_le_of_le_one_left hδ hexp1
      have hei := mul_le_mul_of_nonneg_left (he i hiN) (Real.exp_pos (-lam * x i)).le
      dsimp [et]
      linarith
  have hEmax_le_self : Emax ≤ ((1 + θ) / 2) * Emax + δ :=
    Finset.sup'_le _ _ hEmax_step
  have hEmax_bound : Emax ≤ (2 / (1 - θ)) * δ := by
    have hdiff : ((1 - θ) / 2) * Emax ≤ δ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 / (1 - θ))
    have hcancel : (2 / (1 - θ)) * (((1 - θ) / 2) * Emax) = Emax := by
      field_simp [h1θ.ne']
    linarith
  intro i hiN
  rcases Nat.eq_zero_or_pos i with rfl | _
  · have h0 := he 0 (Nat.zero_le N)
    rw [Finset.range_zero, Finset.sum_empty, zero_add] at h0
    have h1_le_frac : 1 ≤ 2 / (1 - θ) := by
      rw [le_div_iff₀ h1θ]
      linarith
    have h1_le_rhs : 1 ≤ (2 / (1 - θ)) * Real.exp (4 * M / (1 - θ) * X) := by
      simpa [lam] using one_le_mul_of_one_le_of_one_le h1_le_frac h1_le_expX
    calc
      e 0 ≤ δ := h0
      _ = 1 * δ := (one_mul δ).symm
      _ ≤ (2 / (1 - θ)) * Real.exp (4 * M / (1 - θ) * X) * δ :=
          mul_le_mul_of_nonneg_right h1_le_rhs hδ
  · have he_eq : e i = Real.exp (lam * x i) * et i := by
      dsimp [et]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    have het_le : et i ≤ (2 / (1 - θ)) * δ :=
      (Finset.le_sup' et (Finset.mem_range.mpr (Nat.lt_succ_of_le hiN))).trans hEmax_bound
    have hexp_le : Real.exp (lam * x i) ≤ Real.exp (lam * X) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hx_le_X i hiN) hlam)
    rw [he_eq]
    calc
      Real.exp (lam * x i) * et i ≤ Real.exp (lam * X) * ((2 / (1 - θ)) * δ) :=
        mul_le_mul hexp_le het_le (het_nonneg i hiN) (Real.exp_pos _).le
      _ = (2 / (1 - θ)) * Real.exp (4 * M / (1 - θ) * X) * δ := by
        dsimp [lam]; ring

end Gronwall

/-! ### Section 2: Weighted Chebyshev–Lobatto Moment Identities -/

section Moments

/-- Weighted Chebyshev–Lobatto moment sum
`∑''_{k=0}^ν β_k^j * V_r(-cos(k * π / ν))`. -/
def chebLobattoMomentSum (ν j r : ℕ) : ℝ :=
  doublePrimeSum ν fun k ↦
    (chebLobattoBeta ν k) ^ j * (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)

/-- Definitional unfolding of `chebLobattoMomentSum`. -/
theorem chebLobattoMomentSum_def (ν j r : ℕ) :
    chebLobattoMomentSum ν j r =
      doublePrimeSum ν fun k ↦
        (chebLobattoBeta ν k) ^ j * (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) :=
  rfl

/-- Product identity `((1 + cos θ) / 2) * V_r(cos θ) = (cos(r * θ) + cos((r + 1) * θ)) / 2`,
valid for all `θ : ℝ` without division by `cos(θ / 2)`. -/
theorem one_add_cos_div_two_mul_V_real_cos (θ : ℝ) (r : ℕ) :
    ((1 + Real.cos θ) / 2) * (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ) =
      (Real.cos ((r : ℝ) * θ) + Real.cos (((r + 1 : ℕ) : ℝ) * θ)) / 2 := by
  have hweight : (1 + Real.cos θ) / 2 = Real.cos (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [sq (Real.cos (θ / 2))]
  rw [hweight, mul_assoc, Polynomial.Chebyshev.V_real_cos]
  have hprod := Real.two_mul_cos_mul_cos (((r : ℝ) + 1 / 2) * θ) (θ / 2)
  have h1 : (((r : ℝ) + 1 / 2) * θ - θ / 2) = (r : ℝ) * θ := by ring
  have h2 : (((r : ℝ) + 1 / 2) * θ + θ / 2) = ((r + 1 : ℕ) : ℝ) * θ := by push_cast; ring
  rw [h1, h2] at hprod
  linarith

private lemma re_exp_int_mul_I (K : ℤ) (θ : ℝ) :
    ((Complex.exp ((θ : ℂ) * Complex.I)) ^ K).re = Real.cos ((K.natAbs : ℝ) * θ) := by
  have hexp : (Complex.exp ((θ : ℂ) * Complex.I)) ^ K =
      Complex.exp (((((K : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, ← Complex.ofReal_sin,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul,
    sub_zero, add_zero]
  rcases Int.natAbs_eq K with hK | hK
  · conv_lhs => rw [hK]
    simp
  · conv_lhs => rw [hK]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]

private lemma complex_ofReal_cos_nat_mul (n : ℕ) (θ : ℝ) :
    ((Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) =
      ((Complex.exp ((θ : ℂ) * Complex.I)) ^ (n : ℤ) +
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ (-(n : ℤ))) / 2 := by
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hc : ((2 * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) =
      2 * Complex.cos (((n : ℝ) * θ : ℝ) : ℂ) := by
    push_cast; rfl
  have htwo := Complex.two_cos (((n : ℝ) * θ : ℝ) : ℂ)
  rw [← hc] at htwo
  have hp : e ^ (n : ℤ) = Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
    dsimp [e]
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hm : e ^ (-(n : ℤ)) = Complex.exp (-(((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [e]
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [← hp, ← hm] at htwo
  have h2 : (2 : ℂ) * ((Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) = e ^ (n : ℤ) + e ^ (-(n : ℤ)) := by
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using htwo
  calc
    ((Real.cos ((n : ℝ) * θ) : ℝ) : ℂ)
      = ((2 : ℂ) * ((Real.cos ((n : ℝ) * θ) : ℝ) : ℂ)) / 2 := by ring
    _ = (e ^ (n : ℤ) + e ^ (-(n : ℤ))) / 2 := by rw [h2]

private lemma one_add_cos_div_two_pow_mul_V_real_cos (θ : ℝ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    ((1 + Real.cos θ) / 2) ^ j * (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ) =
      (1 / (2 : ℝ) ^ (2 * j)) * ∑ m ∈ Finset.range (2 * j),
        (Nat.choose (2 * j - 1) m : ℝ) *
          (Real.cos ((Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) : ℝ) * θ) +
            Real.cos ((Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) : ℝ) * θ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hcos1 : (((1 + Real.cos θ) / 2 : ℝ) : ℂ) = (e + 1) ^ 2 * e⁻¹ / 4 := by
    have h1 := complex_ofReal_cos_nat_mul 1 θ
    simp only [Nat.cast_one, one_mul, zpow_one, zpow_neg] at h1
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [h1]
    field_simp [he_ne]
    ring
  have hV_c : ((((1 + Real.cos θ) / 2) * (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ) : ℝ) : ℂ) =
      (e + 1) * (e ^ (r : ℤ) + e ^ (-((r : ℤ) + 1))) / 4 := by
    rw [one_add_cos_div_two_mul_V_real_cos θ r]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    rw [complex_ofReal_cos_nat_mul r θ, complex_ofReal_cos_nat_mul (r + 1) θ]
    have hp : e ^ ((r + 1 : ℕ) : ℤ) = e * e ^ (r : ℤ) := by
      push_cast
      rw [zpow_add₀ he_ne, zpow_one]
      ring
    have hm : e * e ^ (-((r : ℤ) + 1)) = e ^ (-(r : ℤ)) := by
      calc
        e * e ^ (-((r : ℤ) + 1)) = e ^ (1 : ℤ) * e ^ (-((r : ℤ) + 1)) := by rw [zpow_one]
        _ = e ^ ((1 : ℤ) + (-((r : ℤ) + 1))) := (zpow_add₀ he_ne _ _).symm
        _ = e ^ (-(r : ℤ)) := by congr 1; ring
    have he_inv : e ^ (-((r + 1 : ℕ) : ℤ)) = e ^ (-((r : ℤ) + 1)) := by push_cast; rfl
    rw [hp, he_inv]
    dsimp only [e] at hm ⊢
    calc
      ((e ^ (r : ℤ) + e ^ (-(r : ℤ))) / 2 + (e * e ^ (r : ℤ) + e ^ (-((r : ℤ) + 1))) / 2) / 2
        = (e ^ (r : ℤ) + e ^ (-(r : ℤ)) + e * e ^ (r : ℤ) + e ^ (-((r : ℤ) + 1))) / 4 := by ring
      _ = (e ^ (r : ℤ) + e * e ^ (-((r : ℤ) + 1)) +
            e * e ^ (r : ℤ) + e ^ (-((r : ℤ) + 1))) / 4 := by
          rw [hm]
      _ = (e + 1) * (e ^ (r : ℤ) + e ^ (-((r : ℤ) + 1))) / 4 := by ring
  have hprod_c :
      ((((1 + Real.cos θ) / 2) ^ (k + 1) *
          (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ) : ℝ) : ℂ) =
        ((e + 1) ^ (2 * k + 1) *
          (e ^ ((r : ℤ) - (k : ℤ)) + e ^ (-(r : ℤ) - (k : ℤ) - 1))) /
          ((2 : ℂ) ^ (2 * (k + 1))) := by
    have hsplit_r : ((1 + Real.cos θ) / 2) ^ (k + 1) *
        (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ) =
        ((1 + Real.cos θ) / 2) ^ k *
          (((1 + Real.cos θ) / 2) * (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ)) := by ring
    rw [hsplit_r]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, hV_c, hcos1]
    have hpow_c : ((e + 1) ^ 2 * e⁻¹ / 4) ^ k =
        (e + 1) ^ (2 * k) * e ^ (-(k : ℤ)) / (2 : ℂ) ^ (2 * k) := by
      have hk_inv : (e⁻¹) ^ k = e ^ (-(k : ℤ)) := by rw [inv_pow, zpow_neg, zpow_natCast]
      have h4 : (4 : ℂ) ^ k = (2 : ℂ) ^ (2 * k) := by
        rw [show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [div_pow, mul_pow, ← pow_mul, hk_inv, h4]
    rw [hpow_c]
    have hz1 : e ^ (-(k : ℤ)) * e ^ (r : ℤ) = e ^ ((r : ℤ) - (k : ℤ)) := by
      rw [← zpow_add₀ he_ne]
      congr 1
      ring
    have hz2 : e ^ (-(k : ℤ)) * e ^ (-((r : ℤ) + 1)) = e ^ (-(r : ℤ) - (k : ℤ) - 1) := by
      rw [← zpow_add₀ he_ne]
      congr 1
      ring
    calc
      ((e + 1) ^ (2 * k) * e ^ (-(k : ℤ)) / (2 : ℂ) ^ (2 * k)) *
          ((e + 1) * (e ^ (r : ℤ) + e ^ (-((r : ℤ) + 1))) / 4)
        = ((e + 1) ^ (2 * k) * (e + 1)) *
            (e ^ (-(k : ℤ)) * e ^ (r : ℤ) + e ^ (-(k : ℤ)) * e ^ (-((r : ℤ) + 1))) /
            ((2 : ℂ) ^ (2 * k) * (2 : ℂ) ^ 2) := by norm_num; ring
      _ = ((e + 1) ^ (2 * k + 1) *
            (e ^ ((r : ℤ) - (k : ℤ)) + e ^ (-(r : ℤ) - (k : ℤ) - 1))) /
            ((2 : ℂ) ^ (2 * (k + 1))) := by
          rw [← pow_succ, hz1, hz2, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring]
  have hbinom : (e + 1) ^ (2 * k + 1) = ∑ m ∈ Finset.range (2 * (k + 1)),
      (Nat.choose (2 * (k + 1) - 1) m : ℂ) * e ^ (m : ℤ) := by
    rw [add_pow]
    have hrange : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hrange, hsub]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [mul_comm]
  rw [hbinom, Finset.sum_mul] at hprod_c
  have hre := congrArg Complex.re hprod_c
  simp only [Complex.ofReal_re] at hre
  have h2pow : ((2 : ℂ) ^ (2 * (k + 1))) = (((2 : ℝ) ^ (2 * (k + 1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [h2pow] at hre
  conv at hre =>
    rhs
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.re_sum]
  rw [hre, one_div, mul_comm ((2 : ℝ) ^ (2 * (k + 1)))⁻¹]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hterm_c :
      ((Nat.choose (2 * (k + 1) - 1) m : ℂ) * e ^ (m : ℤ) *
          (e ^ ((r : ℤ) - (k : ℤ)) + e ^ (-(r : ℤ) - (k : ℤ) - 1))).re =
        (Nat.choose (2 * (k + 1) - 1) m : ℝ) *
          ((e ^ ((m : ℤ) + (r : ℤ) - (k : ℤ))).re +
            (e ^ ((m : ℤ) - (r : ℤ) - (k : ℤ) - 1)).re) := by
    have hz1 : e ^ (m : ℤ) * e ^ ((r : ℤ) - (k : ℤ)) = e ^ ((m : ℤ) + (r : ℤ) - (k : ℤ)) := by
      rw [← zpow_add₀ he_ne]; congr 1; ring
    have hz2 : e ^ (m : ℤ) * e ^ (-(r : ℤ) - (k : ℤ) - 1) =
        e ^ ((m : ℤ) - (r : ℤ) - (k : ℤ) - 1) := by
      rw [← zpow_add₀ he_ne]; congr 1; ring
    have hdist :
        e ^ (m : ℤ) * (e ^ ((r : ℤ) - (k : ℤ)) + e ^ (-(r : ℤ) - (k : ℤ) - 1)) =
          e ^ ((m : ℤ) + (r : ℤ) - (k : ℤ)) + e ^ ((m : ℤ) - (r : ℤ) - (k : ℤ) - 1) := by
      rw [mul_add, hz1, hz2]
    rw [mul_assoc, hdist]
    have hnat : ((Nat.choose (2 * (k + 1) - 1) m : ℂ)) =
        ((Nat.choose (2 * (k + 1) - 1) m : ℝ) : ℂ) := by push_cast; rfl
    rw [hnat, Complex.re_ofReal_mul, Complex.add_re]
  rw [hterm_c, re_exp_int_mul_I, re_exp_int_mul_I]
  have ha1 : ((m : ℤ) - (r : ℤ) - (k : ℤ) - 1).natAbs =
      (((k + 1 : ℕ) : ℤ) + (r : ℤ) - (m : ℤ)).natAbs := by
    rw [← Int.natAbs_neg]
    congr 1
    push_cast
    ring
  have ha2 : ((m : ℤ) + (r : ℤ) - (k : ℤ)).natAbs =
      (((k + 1 : ℕ) : ℤ) - 1 - (r : ℤ) - (m : ℤ)).natAbs := by
    rw [← Int.natAbs_neg]
    congr 1
    push_cast
    ring
  rw [ha1, ha2]
  congr 1
  exact add_comm _ _

/-- Universal weighted Chebyshev–Lobatto moment identity valid for all `1 ≤ ν`, `1 ≤ j`, and
`r : ℕ`, expressing `chebLobattoMomentSum ν j r` as `(ν / 2^(2j))` times a binomial sum with
divisibility indicators `2 * ν ∣ Int.natAbs (j + r - m)` and
`2 * ν ∣ Int.natAbs (j - 1 - r - m)`. -/
theorem chebLobattoMomentSum_eq {ν j : ℕ} (hν : 1 ≤ ν) (hj : 1 ≤ j) (r : ℕ) :
    chebLobattoMomentSum ν j r =
      ((ν : ℝ) / (2 : ℝ) ^ (2 * j)) *
        ∑ m ∈ Finset.range (2 * j),
          ((Nat.choose (2 * j - 1) m : ℝ) *
            ((if 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0) +
              (if 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0))) := by
  rw [chebLobattoMomentSum_def, ← doublePrimeSum_reflect ν]
  have hcongr : ∀ k ≤ ν,
      (chebLobattoBeta ν (ν - k)) ^ j *
          (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν (ν - k)) =
        (1 / (2 : ℝ) ^ (2 * j)) * ∑ m ∈ Finset.range (2 * j),
          (Nat.choose (2 * j - 1) m : ℝ) *
            (Real.cos ((Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) : ℝ) *
                ((k : ℝ) * Real.pi / (ν : ℝ))) +
              Real.cos ((Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) : ℝ) *
                ((k : ℝ) * Real.pi / (ν : ℝ)))) := by
    intro k hk
    have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let θ : ℝ := (k : ℝ) * Real.pi / (ν : ℝ)
    have hangle : ((ν - k : ℕ) : ℝ) * Real.pi / (ν : ℝ) = Real.pi - θ := by
      rw [Nat.cast_sub hk]
      dsimp [θ]
      field_simp [hν0]
    have hbeta : chebLobattoBeta ν (ν - k) = (1 + Real.cos θ) / 2 := by
      rw [chebLobattoBeta_def, hangle, Real.cos_pi_sub]
      ring
    have hnode : chebLobattoNode ν (ν - k) = Real.cos θ := by
      rw [chebLobattoNode_def, hangle, Real.cos_pi_sub, neg_neg]
    rw [hbeta, hnode]
    exact one_add_cos_div_two_pow_mul_V_real_cos θ hj r
  rw [doublePrimeSum_congr hcongr, doublePrimeSum_const_mul, doublePrimeSum_sum]
  have hsum_eq :
      (∑ m ∈ Finset.range (2 * j),
        doublePrimeSum ν fun k ↦ (Nat.choose (2 * j - 1) m : ℝ) *
          (Real.cos ((Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) : ℝ) *
              ((k : ℝ) * Real.pi / (ν : ℝ))) +
            Real.cos ((Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) : ℝ) *
              ((k : ℝ) * Real.pi / (ν : ℝ))))) =
        (ν : ℝ) * ∑ m ∈ Finset.range (2 * j),
          ((Nat.choose (2 * j - 1) m : ℝ) *
            ((if 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0) +
              (if 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [doublePrimeSum_const_mul, doublePrimeSum_add,
      doublePrimeSum_cos_nat_mul hν, doublePrimeSum_cos_nat_mul hν]
    split_ifs <;> ring
  rw [hsum_eq]
  ring

/-- Direct `ν = 1` specialization of the weighted Chebyshev–Lobatto moment sum: for `1 ≤ j` and
all `r : ℕ`, `chebLobattoMomentSum 1 j r = 1 / 2`. -/
theorem chebLobattoMomentSum_one {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    chebLobattoMomentSum 1 j r = 1 / 2 := by
  have hj0 : j ≠ 0 := by omega
  have hIoo : Finset.Ioo 0 1 = ∅ := by ext k; simp; omega
  rw [chebLobattoMomentSum_def, doublePrimeSum_def, hIoo, Finset.sum_empty,
    chebLobattoBeta_zero, zero_pow hj0, chebLobattoBeta_self le_rfl, one_pow,
    chebLobattoNode_self le_rfl, Polynomial.Chebyshev.V_eval_one]
  ring

private lemma two_mul_dvd_natAbs_iff_zero_or_two_mul {ν : ℕ} (hν : 1 ≤ ν) {a : ℤ}
    (hlo : -(2 * (ν : ℤ)) < a) (hhi : a < 4 * (ν : ℤ)) :
    2 * ν ∣ a.natAbs ↔ a = 0 ∨ a = 2 * (ν : ℤ) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · left; omega
    · right; omega
    · exfalso
      have hge : 4 * ν ≤ a.natAbs := by
        rw [hk]
        calc 4 * ν = 2 * ν * 2 := by ring
          _ ≤ 2 * ν * (k + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
  · rintro (rfl | rfl)
    · simp
    · rw [show (2 * (ν : ℤ)).natAbs = 2 * ν by omega]

private lemma two_mul_dvd_natAbs_iff_zero_or_neg_two_mul {ν : ℕ} (hν : 1 ≤ ν) {a : ℤ}
    (hlo : -(4 * (ν : ℤ)) < a) (hhi : a < 2 * (ν : ℤ)) :
    2 * ν ∣ a.natAbs ↔ a = 0 ∨ a = -(2 * (ν : ℤ)) := by
  rw [← Int.natAbs_neg, two_mul_dvd_natAbs_iff_zero_or_two_mul hν (by omega) (by omega)]
  omega

private lemma sum_choose_filter_nat {n k : ℕ} (hk : k < n) :
    ∑ m ∈ Finset.range n, (Nat.choose (n - 1) m : ℝ) * (if m = k then (1 : ℝ) else 0) =
      (Nat.choose (n - 1) k : ℝ) := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hm
    simp [hm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hk) hnot

private lemma sum_choose_filter_int {n : ℕ} (K : ℤ) (hlo : 0 ≤ K) (hhi : K < (n : ℤ)) :
    ∑ m ∈ Finset.range n,
        (Nat.choose (n - 1) m : ℝ) * (if (m : ℤ) = K then (1 : ℝ) else 0) =
      (Nat.choose (n - 1) K.toNat : ℝ) := by
  have hk : K.toNat < n := by omega
  rw [← sum_choose_filter_nat hk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have heq : ((m : ℤ) = K) ↔ m = K.toNat := by omega
  simp [heq]

private lemma sum_choose_filter_zero {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ m ∈ Finset.range n, ¬ P m) :
    ∑ m ∈ Finset.range n, (Nat.choose (n - 1) m : ℝ) * (if P m then (1 : ℝ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  simp [hP m hm]

private lemma sum_moment_pos_branch {ν j r : ℕ} (hν : 2 ≤ ν) (hj1 : 1 ≤ j) (hjν : j ≤ ν + 1)
    (hrν : r ≤ ν) :
    ∑ m ∈ Finset.range (2 * j),
      ((Nat.choose (2 * j - 1) m : ℝ) *
        (if 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)) =
      (if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0) +
        (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0) +
        (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0) := by
  have hterm : ∀ m ∈ Finset.range (2 * j),
      ((Nat.choose (2 * j - 1) m : ℝ) *
        (if 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)) =
        (Nat.choose (2 * j - 1) m : ℝ) * (if m = j + r then (1 : ℝ) else 0) +
          (Nat.choose (2 * j - 1) m : ℝ) *
            (if (m : ℤ) = (j : ℤ) + (r : ℤ) - 2 * (ν : ℤ) then (1 : ℝ) else 0) := by
    intro m hm
    have hm_lt : m < 2 * j := Finset.mem_range.mp hm
    have hdvd : 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) ↔
        m = j + r ∨ (m : ℤ) = (j : ℤ) + (r : ℤ) - 2 * (ν : ℤ) := by
      rw [two_mul_dvd_natAbs_iff_zero_or_two_mul (by omega) (by omega) (by omega)]
      omega
    by_cases h1 : m = j + r
    · have h2 : (m : ℤ) ≠ (j : ℤ) + (r : ℤ) - 2 * (ν : ℤ) := by omega
      rw [ite_eq_left (hdvd.mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right h2]
      ring
    · by_cases h2 : (m : ℤ) = (j : ℤ) + (r : ℤ) - 2 * (ν : ℤ)
      · rw [ite_eq_left (hdvd.mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2]
        ring
      · have h0 : ¬ 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) := by
          rw [hdvd]; omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hs1 : ∑ m ∈ Finset.range (2 * j),
      (Nat.choose (2 * j - 1) m : ℝ) * (if m = j + r then (1 : ℝ) else 0) =
      if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0 := by
    by_cases hrj : r + 1 ≤ j
    · rw [ite_eq_left hrj, sum_choose_filter_nat (by omega),
        ← Nat.choose_symm (by omega : j + r ≤ 2 * j - 1)]
      congr 2
      omega
    · rw [ite_eq_right hrj]
      refine sum_choose_filter_zero fun m hm ↦ ?_
      have hm_lt : m < 2 * j := Finset.mem_range.mp hm
      omega
  have hs2 : ∑ m ∈ Finset.range (2 * j),
      (Nat.choose (2 * j - 1) m : ℝ) *
        (if (m : ℤ) = (j : ℤ) + (r : ℤ) - 2 * (ν : ℤ) then (1 : ℝ) else 0) =
      (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0) +
        (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0) := by
    by_cases hc1 : r = ν - 1 ∧ r + 2 ≤ j
    · have hc2 : ¬ (r = ν ∧ r ≤ j) := by omega
      rw [ite_eq_left hc1, ite_eq_right hc2, add_zero,
        sum_choose_filter_int ((j : ℤ) + (r : ℤ) - 2 * (ν : ℤ)) (by omega) (by omega)]
      congr 2
      omega
    · by_cases hc2 : r = ν ∧ r ≤ j
      · rw [ite_eq_right hc1, ite_eq_left hc2, zero_add,
          sum_choose_filter_int ((j : ℤ) + (r : ℤ) - 2 * (ν : ℤ)) (by omega) (by omega)]
        congr 2
        omega
      · rw [ite_eq_right hc1, ite_eq_right hc2, add_zero]
        refine sum_choose_filter_zero fun m _ ↦ ?_
        omega
  rw [hs1, hs2, add_assoc]

private lemma sum_moment_neg_branch {ν j r : ℕ} (hν : 2 ≤ ν) (hj1 : 1 ≤ j) (hjν : j ≤ ν + 1)
    (hrν : r ≤ ν) :
    ∑ m ∈ Finset.range (2 * j),
      ((Nat.choose (2 * j - 1) m : ℝ) *
        (if 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)) =
      (if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0) +
        (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0) +
        (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0) := by
  have hterm : ∀ m ∈ Finset.range (2 * j),
      ((Nat.choose (2 * j - 1) m : ℝ) *
        (if 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)) =
        (Nat.choose (2 * j - 1) m : ℝ) *
          (if (m : ℤ) = (j : ℤ) - 1 - (r : ℤ) then (1 : ℝ) else 0) +
          (Nat.choose (2 * j - 1) m : ℝ) *
            (if (m : ℤ) = 2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ) then (1 : ℝ) else 0) := by
    intro m hm
    have hm_lt : m < 2 * j := Finset.mem_range.mp hm
    have hdvd : 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) ↔
        (m : ℤ) = (j : ℤ) - 1 - (r : ℤ) ∨
          (m : ℤ) = 2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ) := by
      rw [two_mul_dvd_natAbs_iff_zero_or_neg_two_mul (by omega) (by omega) (by omega)]
      omega
    by_cases h1 : (m : ℤ) = (j : ℤ) - 1 - (r : ℤ)
    · have h2 : (m : ℤ) ≠ 2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ) := by omega
      rw [ite_eq_left (hdvd.mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right h2]
      ring
    · by_cases h2 : (m : ℤ) = 2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ)
      · rw [ite_eq_left (hdvd.mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2]
        ring
      · have h0 : ¬ 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) := by
          rw [hdvd]; omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hs1 : ∑ m ∈ Finset.range (2 * j),
      (Nat.choose (2 * j - 1) m : ℝ) *
        (if (m : ℤ) = (j : ℤ) - 1 - (r : ℤ) then (1 : ℝ) else 0) =
      if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0 := by
    by_cases hrj : r + 1 ≤ j
    · rw [ite_eq_left hrj, sum_choose_filter_int ((j : ℤ) - 1 - (r : ℤ)) (by omega) (by omega)]
      congr 2
      omega
    · rw [ite_eq_right hrj]
      refine sum_choose_filter_zero fun m _ ↦ ?_
      omega
  have hs2 : ∑ m ∈ Finset.range (2 * j),
      (Nat.choose (2 * j - 1) m : ℝ) *
        (if (m : ℤ) = 2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ) then (1 : ℝ) else 0) =
      (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0) +
        (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0) := by
    by_cases hc1 : r = ν - 1 ∧ r + 2 ≤ j
    · have hc2 : ¬ (r = ν ∧ r ≤ j) := by omega
      rw [ite_eq_left hc1, ite_eq_right hc2, add_zero,
        sum_choose_filter_int (2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ)) (by omega) (by omega)]
      rw [show (2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ)).toNat = (2 * j - 1) - (j - r - 2) by omega,
        Nat.choose_symm (by omega)]
    · by_cases hc2 : r = ν ∧ r ≤ j
      · rw [ite_eq_right hc1, ite_eq_left hc2, zero_add,
          sum_choose_filter_int (2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ)) (by omega) (by omega)]
        rw [show (2 * (ν : ℤ) + (j : ℤ) - 1 - (r : ℤ)).toNat = (2 * j - 1) - (j - r) by omega,
          Nat.choose_symm (by omega)]
      · rw [ite_eq_right hc1, ite_eq_right hc2, add_zero]
        refine sum_choose_filter_zero fun m hm ↦ ?_
        have hm_lt : m < 2 * j := Finset.mem_range.mp hm
        omega
  rw [hs1, hs2, add_assoc]

/-- Scoped three-branch weighted Chebyshev–Lobatto moment identity: for `1 ≤ ν`, `1 ≤ j`, and
either `ν = 1` or `(r ≤ ν ∧ j ≤ ν + 1)`, `chebLobattoMomentSum ν j r` evaluates to `1 / 2` when
`ν = 1`, `0` when `r > j ∨ (r = j ∧ r ≠ ν)`, and `(ν / 2^(2j - 1))` times
`1_{r + 1 ≤ j} C(2j - 1, j - r - 1) + δ_{r, ν - 1} 1_{r + 2 ≤ j} C(2j - 1, j - r - 2) +`
`δ_{r, ν} 1_{r ≤ j} C(2j - 1, j - r)` otherwise. -/
theorem chebLobattoMomentSum_paper_eq {ν j r : ℕ} (hν : 1 ≤ ν) (hj : 1 ≤ j)
    (hscope : ν = 1 ∨ (r ≤ ν ∧ j ≤ ν + 1)) :
    chebLobattoMomentSum ν j r =
      if ν = 1 then 1 / 2
      else if r > j ∨ (r = j ∧ r ≠ ν) then 0
      else ((ν : ℝ) / (2 : ℝ) ^ (2 * j - 1)) *
        (((if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0)) +
          (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0) +
          (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0)) := by
  by_cases hν1 : ν = 1
  · subst hν1
    simp [chebLobattoMomentSum_one hj r]
  · have hν2 : 2 ≤ ν := by omega
    rcases hscope with rfl | ⟨hrν, hjν⟩
    · exact absurd rfl hν1
    · rw [chebLobattoMomentSum_eq hν hj r]
      have hsplit :
          (∑ m ∈ Finset.range (2 * j),
            (Nat.choose (2 * j - 1) m : ℝ) *
              ((if 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0) +
                (if 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0))) =
            (∑ m ∈ Finset.range (2 * j),
              (Nat.choose (2 * j - 1) m : ℝ) *
                (if 2 * ν ∣ Int.natAbs ((j : ℤ) + (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)) +
            (∑ m ∈ Finset.range (2 * j),
              (Nat.choose (2 * j - 1) m : ℝ) *
                (if 2 * ν ∣ Int.natAbs ((j : ℤ) - 1 - (r : ℤ) - (m : ℤ)) then (1 : ℝ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hsplit, sum_moment_pos_branch hν2 hj hjν hrν, sum_moment_neg_branch hν2 hj hjν hrν]
      have hpow : (2 : ℝ) ^ (2 * j) = 2 * (2 : ℝ) ^ (2 * j - 1) := by
        conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega]
        rw [pow_succ']
      have hmain :
          ((ν : ℝ) / (2 : ℝ) ^ (2 * j)) *
            ((((if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0) +
                (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0)) +
                (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0)) +
              (((if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0) +
                (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0)) +
                (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0))) =
            ((ν : ℝ) / (2 : ℝ) ^ (2 * j - 1)) *
              ((if r + 1 ≤ j then (Nat.choose (2 * j - 1) (j - r - 1) : ℝ) else 0) +
                (if r = ν - 1 ∧ r + 2 ≤ j then (Nat.choose (2 * j - 1) (j - r - 2) : ℝ) else 0) +
                (if r = ν ∧ r ≤ j then (Nat.choose (2 * j - 1) (j - r) : ℝ) else 0)) := by
        rw [hpow]
        ring
      rw [hmain, ite_eq_right hν1]
      by_cases hzero : r > j ∨ (r = j ∧ r ≠ ν)
      · have hc1 : ¬ r + 1 ≤ j := by omega
        have hc2 : ¬ (r = ν - 1 ∧ r + 2 ≤ j) := by omega
        have hc3 : ¬ (r = ν ∧ r ≤ j) := by omega
        rw [ite_eq_left hzero, ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc3]
        ring
      · rw [ite_eq_right hzero]

/-- Witness showing that outside `j ≤ ν + 1`, the three-branch formula misses `2ν`-multiples:
at `ν = 2, j = 4, r = 0`, `chebLobattoMomentSum 2 4 0 = 9 / 16` whereas the third branch yields
`35 / 64`. -/
theorem chebLobattoMomentSum_two_four_zero_ne :
    chebLobattoMomentSum 2 4 0 = 9 / 16 ∧ (9 / 16 : ℝ) ≠ 35 / 64 := by
  refine ⟨?_, by norm_num⟩
  rw [chebLobattoMomentSum_eq (by omega) (by omega) 0]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Witness showing that outside `r ≤ ν`, the three-branch formula fails: at `ν = 2, j = 1, r = 3`,
`chebLobattoMomentSum 2 1 3 = 1` whereas the `r > j` branch would give `0`. -/
theorem chebLobattoMomentSum_two_one_three_ne :
    chebLobattoMomentSum 2 1 3 = 1 ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨?_, one_ne_zero⟩
  rw [chebLobattoMomentSum_eq (by omega) (by omega) 3]
  norm_num [Finset.sum_range_succ, Nat.choose]

end Moments

end Papers.arxiv_2307_09419
