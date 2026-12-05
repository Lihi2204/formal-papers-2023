module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "Bethe Ansatz and
   Rogers-Ramanujan-type identities", arXiv:2303.17729 (v1), https://arxiv.org/abs/2303.17729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2303_17729.BaxterEquations

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Bornology.Basic

/-!
# Auxiliary Entire Series $H(x), H'(x)$ and Semi-Infinite Matrix Products

Formalizes Eqs. (5a), (5b), (7), (8), (10), and (11) of Sergey Sergeev's *Bethe Ansatz and
Rogers-Ramanujan-type identities* (`arXiv:2303.17729v1`): the auxiliary power series
$H(x) = 1 + h_1 x + h_2 x^2 + \cdots$ and $H'(x) = 1 + h_1' / x + h_2' / x^2 + \cdots$, their
entirety / holomorphy on $\mathbb{C} \setminus \{0\}$, uniqueness among solutions of the $TH$
difference equations, and their representation as semi-infinite ordered products of $2 \times 2$
transfer matrices $L(x)$ and $L'(x)$.

## Main declarations

* `Papers.arxiv_2303_17729.auxHCoeff`: recursive Taylor coefficients $h_n$ of $H(x)$.
* `Papers.arxiv_2303_17729.auxH`: the entire auxiliary series $H(x) = \sum_{n=0}^\infty h_n x^n$.
* `Papers.arxiv_2303_17729.differentiable_auxH`: $H$ is entire on $\mathbb{C}$.
* `Papers.arxiv_2303_17729.baxterTH_auxH`: $H(x)$ satisfies Eq. (5a),
  $t(x) H(x) = H(x/q) + \gamma(x) H(q x)$.
* `Papers.arxiv_2303_17729.auxH_unique`: uniqueness of entire solutions to Eq. (5a) with
  $H(0) = 1$.
* `Papers.arxiv_2303_17729.auxHPrimeCoeff`: recursive Laurent-series coefficients $h'_n$ of
  $H'(x)$.
* `Papers.arxiv_2303_17729.auxHPrime`: the dual series $H'(x) = \widetilde{H}(x^{-1})$.
* `Papers.arxiv_2303_17729.hasSum_auxHPrime`: $H'(x) = \sum_{n=0}^\infty h'_n x^{-n}$ converges
  on $\mathbb{C} \setminus \{0\}$.
* `Papers.arxiv_2303_17729.differentiableOn_auxHPrime`: $H'$ is holomorphic on
  $\mathbb{C} \setminus \{0\}$.
* `Papers.arxiv_2303_17729.baxterTH_auxHPrime`: $H'(x)$ satisfies Eq. (5b) on
  $\mathbb{C} \setminus \{0\}$.
* `Papers.arxiv_2303_17729.auxHPrime_unique`: uniqueness of holomorphic solutions to Eq. (5b) on
  $\mathbb{C} \setminus \{0\}$ with $H'(x) \to 1$ as $x \to \infty$.
* `Papers.arxiv_2303_17729.transferL`, `Papers.arxiv_2303_17729.transferLPrime`: the
  $2 \times 2$ transfer matrices $L(x)$ and $L'(x)$ of Eq. (8).
* `Papers.arxiv_2303_17729.transferLProd`, `Papers.arxiv_2303_17729.transferLPrimeProd`:
  finite ordered matrix products $\prod_{k=0}^{K-1} L(q^k x)$ and
  $\prod_{k=K-1}^{0} L'(x / q^k)$.
* `Papers.arxiv_2303_17729.tendsto_transferLProd`,
  `Papers.arxiv_2303_17729.tendsto_transferLPrimeProd`: semi-infinite matrix product formulas
  Eqs. (10) and (11).

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Eq. (`\label{TH}`), lines 125–132: `baxterTH_auxH`, `baxterTH_auxHPrime`.
  * Eq. (7), lines 138–142: `auxHCoeff`, `auxH`, `differentiable_auxH`, `auxH_unique`,
    `auxHPrimeCoeff`, `auxHPrime`, `hasSum_auxHPrime`, `differentiableOn_auxHPrime`,
    `auxHPrime_unique`, `tendsto_auxHPrime_cobounded`.
  * Eq. (8), lines 144–152: `transferL`, `transferLPrime`.
  * Eq. (10), lines 159–162: `transferLProd`, `tendsto_transferLProd`.
  * Eq. (11), lines 164–167: `transferLPrimeProd`, `tendsto_transferLPrimeProd`.
-/

public section

namespace Papers.arxiv_2303_17729

open Complex Filter Metric Polynomial Set Topology

/-! ### Taylor coefficients and entire series $H(x)$ (Eqs. 5a, 7) -/

/-- Recursive Taylor coefficients $h_n$ of the auxiliary series $H(x) = \sum_{n=0}^\infty h_n x^n$:
$h_0 = 1$ and, for $n \ge 1$,
\[
  (1 - q^n)(1 - \omega q^{S+n} \xi^N) h_n =
    q^n \sum_{m=0}^{n-1} \bigl(t_{n-m} - \gamma_{n-m} q^m\bigr) h_m.
\] -/
noncomputable def auxHCoeff (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) (n : ℕ) : ℂ :=
  Nat.strongRecOn (motive := fun _ ↦ ℂ) n fun k ih ↦
    match k with
    | 0 => 1
    | m + 1 =>
      (q ^ (m + 1) * ∑ j ∈ (Finset.range (m + 1)).attach,
          (t.coeff (m + 1 - j.1) - (baxterGamma N S q ξ ω).coeff (m + 1 - j.1) * q ^ j.1) *
            ih j.1 (Finset.mem_range.mp j.2)) /
        ((1 - q ^ (m + 1)) * (1 - ω * q ^ (S + (m + 1)) * ξ ^ N))

/-- Value of `auxHCoeff` at $n = 0$. -/
@[simp]
theorem auxHCoeff_zero (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) :
    auxHCoeff t N S q ξ ω 0 = 1 := by
  rw [auxHCoeff, Nat.strongRecOn, WellFounded.fix_eq]

/-- Recurrence relation satisfied by `auxHCoeff` for $n \ge 1$. -/
theorem auxHCoeff_succ (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) (n : ℕ) :
    auxHCoeff t N S q ξ ω (n + 1) =
      (q ^ (n + 1) * ∑ m ∈ Finset.range (n + 1),
          (t.coeff (n + 1 - m) - (baxterGamma N S q ξ ω).coeff (n + 1 - m) * q ^ m) *
            auxHCoeff t N S q ξ ω m) /
        ((1 - q ^ (n + 1)) * (1 - ω * q ^ (S + (n + 1)) * ξ ^ N)) := by
  rw [auxHCoeff, Nat.strongRecOn, WellFounded.fix_eq]
  dsimp only
  congr 2
  exact Finset.sum_attach (Finset.range (n + 1)) fun m ↦
    (t.coeff (n + 1 - m) - (baxterGamma N S q ξ ω).coeff (n + 1 - m) * q ^ m) *
      auxHCoeff t N S q ξ ω m

/-- Cleared-denominator recurrence for `auxHCoeff` at $n \ge 1$ when
$(1 - q^n)(1 - \omega q^{S+n} \xi^N) \ne 0$. -/
theorem mul_auxHCoeff_eq {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hden : (1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N) ≠ 0) :
    (1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N) * auxHCoeff t N S q ξ ω n =
      q ^ n * ∑ m ∈ Finset.range n,
        (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
          auxHCoeff t N S q ξ ω m := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, rfl⟩
  rw [auxHCoeff_succ, mul_div_cancel₀ _ hden]

/-- The auxiliary power series $H(x) = \sum_{n=0}^\infty h_n x^n$. -/
noncomputable def auxH (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, auxHCoeff t N S q ξ ω n * x ^ n

/-- Defining series expansion of `auxH`. -/
theorem auxH_def (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) :
    auxH t N S q ξ ω x = ∑' n : ℕ, auxHCoeff t N S q ξ ω n * x ^ n := by
  rfl

/-- Evaluation of `auxH` at $x = 0$: $H(0) = 1$. -/
@[simp]
theorem auxH_zero (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) :
    auxH t N S q ξ ω 0 = 1 := by
  rw [auxH_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-! ### Uniform denominator bound and super-exponential coefficient decay -/

private lemma exists_lower_bound_denom {S N : ℕ} {q ξ ω : ℂ} (hq1 : ‖q‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 1 ≤ n →
      δ ≤ ‖(1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N)‖ := by
  have h1 : ∀ n : ℕ, 1 ≤ n → 1 - ‖q‖ ≤ ‖1 - q ^ n‖ := fun n hn ↦ by
    have hqn : ‖q ^ n‖ ≤ ‖q‖ := by
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg q) hq1.le (Nat.ne_of_gt hn)
    calc 1 - ‖q‖ ≤ 1 - ‖q ^ n‖ := by linarith
      _ = ‖(1 : ℂ)‖ - ‖q ^ n‖ := by simp
      _ ≤ ‖1 - q ^ n‖ := norm_sub_norm_le 1 (q ^ n)
  have htend : Tendsto (fun n : ℕ ↦ ‖ω * q ^ (S + n) * ξ ^ N‖) atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
    have hconst : Tendsto (fun n : ℕ ↦ ‖ω‖ * ‖q‖ ^ S * ‖ξ‖ ^ N * ‖q‖ ^ n) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    refine hconst.congr fun n ↦ ?_
    simp only [norm_mul, norm_pow, pow_add]
    ring
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)))
  have hlarge : ∀ n : ℕ, N₀ ≤ n → (1 : ℝ) / 2 ≤ ‖1 - ω * q ^ (S + n) * ξ ^ N‖ := fun n hn ↦ by
    have hb := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hb
    calc (1 : ℝ) / 2 ≤ 1 - ‖ω * q ^ (S + n) * ξ ^ N‖ := by linarith
      _ = ‖(1 : ℂ)‖ - ‖ω * q ^ (S + n) * ξ ^ N‖ := by simp
      _ ≤ ‖1 - ω * q ^ (S + n) * ξ ^ N‖ := norm_sub_norm_le 1 _
  let finSet : Finset ℕ := (Finset.range (N₀ + 1)).filter (fun n ↦ 1 ≤ n)
  let vals : Finset ℝ := insert ((1 : ℝ) / 2)
    (finSet.image fun n ↦ ‖1 - ω * q ^ (S + n) * ξ ^ N‖)
  let δ₂ : ℝ := vals.min' (Finset.insert_nonempty _ _)
  have hδ₂_pos : 0 < δ₂ := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · norm_num
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy'
      rw [Finset.mem_filter] at hn
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hres n hn.2).symm)
  have hδ₂_le : ∀ n : ℕ, 1 ≤ n → δ₂ ≤ ‖1 - ω * q ^ (S + n) * ξ ^ N‖ := fun n hn ↦ by
    by_cases hn_lt : n < N₀ + 1
    · refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, ?_, rfl⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt, hn⟩
    · refine (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (hlarge n (by omega))
  refine ⟨(1 - ‖q‖) * δ₂, mul_pos (by linarith) hδ₂_pos, fun n hn ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h1 n hn) (hδ₂_le n hn) hδ₂_pos.le (norm_nonneg _)

private def blockQuadExp (D n : ℕ) : ℕ :=
  D * ((n / D) * (n / D + 1) / 2)

private lemma blockQuadExp_zero (D : ℕ) : blockQuadExp D 0 = 0 := by
  simp [blockQuadExp]

private lemma blockQuadExp_mono {D m n : ℕ} (hmn : m ≤ n) :
    blockQuadExp D m ≤ blockQuadExp D n := by
  unfold blockQuadExp
  have hd : m / D ≤ n / D := Nat.div_le_div_right hmn
  exact Nat.mul_le_mul_left D (Nat.div_le_div_right (Nat.mul_le_mul hd (Nat.add_le_add_right hd 1)))

private lemma blockQuadExp_le_add {D n : ℕ} (hD : 1 ≤ D) :
    blockQuadExp D n ≤ n + blockQuadExp D (n - D) := by
  by_cases hnD : n < D
  · simp [blockQuadExp, Nat.div_eq_of_lt hnD]
  · have hdiv : n / D = (n - D) / D + 1 := Nat.div_eq_sub_div hD (by omega)
    set a := (n - D) / D
    have ha : a * D ≤ n - D := Nat.div_mul_le_self (n - D) D
    have hsplit : (a + 1) * (a + 2) / 2 = a * (a + 1) / 2 + (a + 1) := by
      have h2 : (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by omega)]
    unfold blockQuadExp
    rw [hdiv, Nat.add_assoc, hsplit, Nat.mul_add]
    change D * (a * (a + 1) / 2) + D * (a + 1) ≤ n + D * (a * (a + 1) / 2)
    have : D * (a + 1) = a * D + D := by ring
    omega

private lemma blockQuadExp_ge_linear {D K n : ℕ} (hD : 1 ≤ D) (hn : 4 * D * K ≤ n) :
    K * n ≤ blockQuadExp D n := by
  set a := n / D
  have ha1 : 4 * K ≤ a := by
    rw [Nat.le_div_iff_mul_le hD]
    have : 4 * K * D = 4 * D * K := by ring
    omega
  have ha2 : n ≤ D * (a + 1) := by
    have hlt : n < a * D + D := Nat.lt_div_mul_add hD
    have : a * D + D = D * (a + 1) := by ring
    omega
  have htri : 2 * K * (a + 1) ≤ a * (a + 1) := Nat.mul_le_mul_right (a + 1) (by omega)
  have htri2 : K * (a + 1) ≤ a * (a + 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : K * (a + 1) * 2 = 2 * K * (a + 1) := by ring
    omega
  unfold blockQuadExp
  change K * n ≤ D * (a * (a + 1) / 2)
  calc K * n ≤ K * (D * (a + 1)) := Nat.mul_le_mul_left K ha2
    _ = D * (K * (a + 1)) := by ring
    _ ≤ D * (a * (a + 1) / 2) := Nat.mul_le_mul_left D htri2

private lemma exists_auxHCoeff_decay_bound (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ}
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1) :
    ∃ (D : ℕ) (C : ℝ), 1 ≤ D ∧ 1 ≤ C ∧ ∀ n : ℕ,
      ‖auxHCoeff t N S q ξ ω n‖ ≤ C ^ n * ‖q‖ ^ blockQuadExp D n := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_lower_bound_denom hq1 hres
  let D : ℕ := max 1 (max t.natDegree (baxterGamma N S q ξ ω).natDegree)
  have hD : 1 ≤ D := le_max_left _ _
  let B : ℝ := ∑ j ∈ Finset.range (D + 1),
    (‖t.coeff j‖ + ‖(baxterGamma N S q ξ ω).coeff j‖)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  let C : ℝ := max 1 ((D : ℝ) * B / δ)
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨D, C, hD, hC1, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [blockQuadExp_zero]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hden_le : δ ≤ ‖(1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N)‖ := hδ n hn1
      have hden_ne : (1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N) ≠ 0 :=
        norm_pos_iff.mp (hδ_pos.trans_le hden_le)
      have hrec := mul_auxHCoeff_eq (t := t) (N := N) (S := S) (q := q) (ξ := ξ) (ω := ω)
        hn1 hden_ne
      let lo : ℕ := n - D
      have hsum_split : ∑ m ∈ Finset.range n,
          (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
            auxHCoeff t N S q ξ ω m =
          ∑ m ∈ Finset.Ico lo n,
            (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
              auxHCoeff t N S q ξ ω m := by
        rw [Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le lo) (Nat.sub_le n D)]
        have hzero : ∑ m ∈ Finset.Ico 0 lo,
            (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
              auxHCoeff t N S q ξ ω m = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_Ico] at hm
          have hgt_t : t.natDegree < n - m := by
            have : t.natDegree ≤ D := (le_max_left _ _).trans (le_max_right _ _)
            omega
          have hgt_g : (baxterGamma N S q ξ ω).natDegree < n - m := by
            have : (baxterGamma N S q ξ ω).natDegree ≤ D :=
              (le_max_right _ _).trans (le_max_right _ _)
            omega
          rw [coeff_eq_zero_of_natDegree_lt hgt_t, coeff_eq_zero_of_natDegree_lt hgt_g]
          simp
        rw [hzero, zero_add]
      have hterm_le : ∀ m ∈ Finset.Ico lo n,
          ‖(t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
            auxHCoeff t N S q ξ ω m‖ ≤
          B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo) := fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        have hcoeff_le : ‖t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m‖ ≤
            ‖t.coeff (n - m)‖ + ‖(baxterGamma N S q ξ ω).coeff (n - m)‖ := by
          calc ‖t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m‖
              ≤ ‖t.coeff (n - m)‖ + ‖(baxterGamma N S q ξ ω).coeff (n - m) * q ^ m‖ :=
                norm_sub_le _ _
            _ = ‖t.coeff (n - m)‖ + ‖(baxterGamma N S q ξ ω).coeff (n - m)‖ * ‖q‖ ^ m := by
                rw [norm_mul, norm_pow]
            _ ≤ ‖t.coeff (n - m)‖ + ‖(baxterGamma N S q ξ ω).coeff (n - m)‖ * 1 := by
                gcongr
                exact pow_le_one₀ (norm_nonneg q) hq1.le
            _ = ‖t.coeff (n - m)‖ + ‖(baxterGamma N S q ξ ω).coeff (n - m)‖ := by ring
        have hcoeff_B : ‖t.coeff (n - m)‖ + ‖(baxterGamma N S q ξ ω).coeff (n - m)‖ ≤ B :=
          Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
            (Finset.mem_range.mpr (by omega))
        have hCm : C ^ m ≤ C ^ (n - 1) := pow_le_pow_right₀ hC1 (by omega)
        have hqm : ‖q‖ ^ blockQuadExp D m ≤ ‖q‖ ^ blockQuadExp D lo :=
          pow_le_pow_of_le_one (norm_nonneg q) hq1.le (blockQuadExp_mono hm.1)
        rw [norm_mul]
        calc ‖t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m‖ *
              ‖auxHCoeff t N S q ξ ω m‖
            ≤ B * (C ^ m * ‖q‖ ^ blockQuadExp D m) :=
              mul_le_mul (hcoeff_le.trans hcoeff_B) (ih m hm.2) (norm_nonneg _) hB0
          _ ≤ B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo) := by gcongr
      have hcard : (Finset.Ico lo n).card ≤ D := by rw [Nat.card_Ico]; omega
      have hsum_norm : ‖∑ m ∈ Finset.range n,
          (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
            auxHCoeff t N S q ξ ω m‖ ≤
          (D : ℝ) * (B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo)) := by
        rw [hsum_split]
        calc ‖∑ m ∈ Finset.Ico lo n,
              (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
                auxHCoeff t N S q ξ ω m‖
            ≤ ∑ m ∈ Finset.Ico lo n,
              ‖(t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
                auxHCoeff t N S q ξ ω m‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.Ico lo n, B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo) :=
              Finset.sum_le_sum hterm_le
          _ = ((Finset.Ico lo n).card : ℝ) * (B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo)) := by
              simp
          _ ≤ (D : ℝ) * (B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo)) := by
              have hnonneg : 0 ≤ B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo) := by positivity
              gcongr
      have hDB : (D : ℝ) * B ≤ δ * C := by
        have h2 : (D : ℝ) * B ≤ C * δ := (div_le_iff₀ hδ_pos).mp (le_max_right _ _)
        linarith
      have hCpow : C ^ n = C * C ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      have hq_exp : ‖q‖ ^ (n + blockQuadExp D lo) ≤ ‖q‖ ^ blockQuadExp D n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le (blockQuadExp_le_add hD)
      have hnum_le : ‖q ^ n * ∑ m ∈ Finset.range n,
          (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
            auxHCoeff t N S q ξ ω m‖ ≤
          δ * (C ^ n * ‖q‖ ^ blockQuadExp D n) := by
        rw [norm_mul, norm_pow]
        calc ‖q‖ ^ n * ‖∑ m ∈ Finset.range n,
              (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
                auxHCoeff t N S q ξ ω m‖
            ≤ ‖q‖ ^ n * ((D : ℝ) * (B * (C ^ (n - 1) * ‖q‖ ^ blockQuadExp D lo))) := by gcongr
          _ = ((D : ℝ) * B) * C ^ (n - 1) * ‖q‖ ^ (n + blockQuadExp D lo) := by
              rw [pow_add]; ring
          _ ≤ (δ * C) * C ^ (n - 1) * ‖q‖ ^ blockQuadExp D n := by
              have hnonneg : 0 ≤ C ^ (n - 1) := by positivity
              gcongr
          _ = δ * (C ^ n * ‖q‖ ^ blockQuadExp D n) := by rw [hCpow]; ring
      have hmul_le : δ * ‖auxHCoeff t N S q ξ ω n‖ ≤ δ * (C ^ n * ‖q‖ ^ blockQuadExp D n) := by
        calc δ * ‖auxHCoeff t N S q ξ ω n‖
            ≤ ‖(1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N)‖ * ‖auxHCoeff t N S q ξ ω n‖ := by
              gcongr
          _ = ‖q ^ n * ∑ m ∈ Finset.range n,
              (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
                auxHCoeff t N S q ξ ω m‖ := by rw [← norm_mul, hrec]
          _ ≤ δ * (C ^ n * ‖q‖ ^ blockQuadExp D n) := hnum_le
      exact le_of_mul_le_mul_left hmul_le hδ_pos

private lemma exists_summable_bound_on_ball (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ}
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (n : ℕ) (x : ℂ), ‖x‖ ≤ R →
      ‖auxHCoeff t N S q ξ ω n * x ^ n‖ ≤ u n := by
  obtain ⟨D, C, hD, hC1, hbound⟩ := exists_auxHCoeff_decay_bound t N S hq1 hres
  let R₀ : ℝ := max 1 R
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  by_cases hq0 : q = 0
  · refine ⟨fun n : ℕ ↦ (C * R₀) ^ n * (0 : ℝ) ^ blockQuadExp D n, ?_, fun n x hx ↦ ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range D) fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      have hpos : 0 < blockQuadExp D n := by
        unfold blockQuadExp
        have hdiv : 1 ≤ n / D := (Nat.le_div_iff_mul_le hD).mpr (by omega)
        have htri : 1 ≤ (n / D) * (n / D + 1) / 2 := by
          rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
        exact Nat.mul_pos hD htri
      simp [zero_pow hpos.ne']
    · have hxR₀ : ‖x‖ ≤ R₀ := hx.trans (le_max_right 1 R)
      rw [norm_mul, norm_pow]
      calc ‖auxHCoeff t N S q ξ ω n‖ * ‖x‖ ^ n
          ≤ (C ^ n * ‖q‖ ^ blockQuadExp D n) * R₀ ^ n :=
            mul_le_mul (hbound n) (pow_le_pow_left₀ (norm_nonneg x) hxR₀ n) (by positivity)
              (by positivity)
        _ = (C * R₀) ^ n * (0 : ℝ) ^ blockQuadExp D n := by rw [hq0, norm_zero, mul_pow]; ring
  · have hqnorm0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hlogq_neg : Real.log ‖q‖ < 0 := Real.log_neg hqnorm0 hq1
    let M : ℝ := max 1 (C * R₀)
    have hM1 : 1 ≤ M := le_max_left _ _
    let K : ℕ := Nat.ceil (Real.log (2 * M) / (-Real.log ‖q‖)) + 1
    have hK_ge : Real.log (2 * M) / (-Real.log ‖q‖) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2M_pos : 0 < 2 * M := by positivity
    have hqK_le : ‖q‖ ^ K ≤ (2 * M)⁻¹ := by
      have h1 : Real.log (2 * M) ≤ (K : ℝ) * (-Real.log ‖q‖) :=
        (div_le_iff₀ (neg_pos.mpr hlogq_neg)).mp hK_ge
      have h2 : Real.log ‖q‖ * (K : ℝ) ≤ Real.log ((2 * M)⁻¹) := by rw [Real.log_inv]; linarith
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hqnorm0, ← Real.exp_log (inv_pos.mpr h2M_pos)]
      exact Real.exp_le_exp.mpr h2
    let u : ℕ → ℝ := fun n ↦ if n < 4 * D * K then M ^ n else ((1 : ℝ) / 2) ^ n
    refine ⟨u, ?_, fun n x hx ↦ ?_⟩
    · refine (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 : ℝ) / 2 < 1)).congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_lt_nat (4 * D * K)).subset fun n hn ↦ ?_
      by_cases hlt : n < 4 * D * K
      · exact hlt
      · exfalso
        simp only [Set.mem_ofPred_eq, u, ite_eq_right hlt, not_true_eq_false] at hn
    · have hxR₀ : ‖x‖ ≤ R₀ := hx.trans (le_max_right 1 R)
      have hbase : ‖auxHCoeff t N S q ξ ω n * x ^ n‖ ≤ M ^ n * ‖q‖ ^ blockQuadExp D n := by
        rw [norm_mul, norm_pow]
        calc ‖auxHCoeff t N S q ξ ω n‖ * ‖x‖ ^ n
            ≤ (C ^ n * ‖q‖ ^ blockQuadExp D n) * R₀ ^ n :=
              mul_le_mul (hbound n) (pow_le_pow_left₀ (norm_nonneg x) hxR₀ n) (by positivity)
                (by positivity)
          _ = (C * R₀) ^ n * ‖q‖ ^ blockQuadExp D n := by rw [mul_pow]; ring
          _ ≤ M ^ n * ‖q‖ ^ blockQuadExp D n := by gcongr; exact le_max_right _ _
      dsimp only [u]
      split_ifs with hlt
      · exact hbase.trans (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg q) hq1.le))
      · rw [not_lt] at hlt
        have hq_exp : ‖q‖ ^ blockQuadExp D n ≤ (‖q‖ ^ K) ^ n := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (blockQuadExp_ge_linear hD hlt)
        have hqK_pow : (‖q‖ ^ K) ^ n ≤ ((2 * M)⁻¹) ^ n :=
          pow_le_pow_left₀ (by positivity) hqK_le n
        calc ‖auxHCoeff t N S q ξ ω n * x ^ n‖
            ≤ M ^ n * ‖q‖ ^ blockQuadExp D n := hbase
          _ ≤ M ^ n * ((2 * M)⁻¹) ^ n := by gcongr; exact hq_exp.trans hqK_pow
          _ = ((1 : ℝ) / 2) ^ n := by
              rw [← mul_pow]
              congr 1
              have hM0 : M ≠ 0 := by linarith
              field_simp [hM0]

/-! ### Convergence, entirety, $TH$-equation, and uniqueness of $H(x)$ -/

/-- For $\lVert q \rVert < 1$ and $\omega q^{S+n} \xi^N \ne 1$ ($n \ge 1$), the series defining
`auxH t N S q ξ ω x` is summable at every $x \in \mathbb{C}$. -/
theorem summable_auxH (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ} (hq1 : ‖q‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1) (x : ℂ) :
    Summable (fun n : ℕ ↦ auxHCoeff t N S q ξ ω n * x ^ n) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_on_ball t N S hq1 hres ‖x‖
  exact Summable.of_norm_bounded hu fun n ↦ hle n x le_rfl

/-- For $\lVert q \rVert < 1$ and $\omega q^{S+n} \xi^N \ne 1$ ($n \ge 1$), the auxiliary series
$H(x) = \mathrm{auxH}\; t\; N\; S\; q\; \xi\; \omega\; x$ is an entire function on $\mathbb{C}$. -/
theorem differentiable_auxH (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ} (hq1 : ‖q‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1) :
    Differentiable ℂ (auxH t N S q ξ ω) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_bound_on_ball t N S hq1 hres R
  have hdiffOn : DifferentiableOn ℂ (auxH t N S q ξ ω) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ (differentiable_const _ |>.mul (differentiable_id.pow n)).differentiableOn)
      Metric.isOpen_ball fun n w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact hle n w hw.le
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by rw [Metric.mem_ball, dist_zero_right]; linarith
  exact hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hz_mem)

private lemma hasSum_poly_mul_auxH (P : Polynomial ℂ) (t : Polynomial ℂ) (N S : ℕ)
    {q ξ ω : ℂ} (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (c x : ℂ) :
    HasSum (fun n : ℕ ↦
        (∑ m ∈ Finset.range (n + 1), P.coeff (n - m) * c ^ m * auxHCoeff t N S q ξ ω m) * x ^ n)
      (P.eval x * auxH t N S q ξ ω (c * x)) := by
  have hH_sum := (summable_auxH t N S hq1 hres (c * x)).hasSum
  let f : ℕ → ℕ → ℂ := fun k n ↦
    if k ≤ n then P.coeff k * c ^ (n - k) * auxHCoeff t N S q ξ ω (n - k) * x ^ n else 0
  have hf_k : ∀ k ∈ Finset.range (P.natDegree + 1),
      HasSum (f k) (P.coeff k * x ^ k * auxH t N S q ξ ω (c * x)) := by
    intro k _
    have hshift : HasSum (fun m : ℕ ↦ f k (m + k))
        (P.coeff k * x ^ k * auxH t N S q ξ ω (c * x)) := by
      refine (hH_sum.mul_left (P.coeff k * x ^ k)).congr_fun fun m ↦ ?_
      simp only [f, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, pow_add, mul_pow]
      ring
    refine (Function.Injective.hasSum_iff (add_left_injective k) fun n hn ↦ ?_).mp hshift
    have hnot : ¬ k ≤ n := fun hkn ↦ hn ⟨n - k, Nat.sub_add_cancel hkn⟩
    simp [f, hnot]
  have hsum_all := hasSum_sum hf_k
  have hrhs : (∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * x ^ k * auxH t N S q ξ ω (c * x)) =
      P.eval x * auxH t N S q ξ ω (c * x) := by
    rw [← Finset.sum_mul, ← P.eval_eq_sum_range]
  rw [hrhs] at hsum_all
  refine hsum_all.congr_fun fun n ↦ ?_
  let M : ℕ := max (P.natDegree + 1) (n + 1)
  have h1 : ∑ k ∈ Finset.range (P.natDegree + 1), f k n = ∑ k ∈ Finset.range M, f k n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [f, coeff_eq_zero_of_natDegree_lt hk]
  have h2 : ∑ k ∈ Finset.range (n + 1), f k n = ∑ k ∈ Finset.range M, f k n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    simp [f, show ¬ k ≤ n by omega]
  rw [h1, ← h2]
  have h3 : ∑ k ∈ Finset.range (n + 1), f k n =
      (∑ k ∈ Finset.range (n + 1), P.coeff k * c ^ (n - k) * auxHCoeff t N S q ξ ω (n - k)) *
        x ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [f, show k ≤ n by omega]
  rw [h3]
  congr 1
  rw [← Finset.sum_range_reflect
    (fun m ↦ P.coeff (n - m) * c ^ m * auxHCoeff t N S q ξ ω m) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self (by omega)]

/-- **Eq. (5a)** (`\label{TH}`, first equation): when $q \ne 0$, $\lVert q \rVert < 1$,
$\omega q^{S+n} \xi^N \ne 1$ for all $n \ge 1$, and $t(0) = 1 + \omega q^S \xi^N$, the auxiliary
series $H(x) = \mathrm{auxH}\; t\; N\; S\; q\; \xi\; \omega\; x$ solves
\[
  t(x) H(x) = H(x/q) + \gamma(x) H(q x).
\] -/
theorem baxterTH_auxH {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (x : ℂ) :
    t.eval x * auxH t N S q ξ ω x =
      auxH t N S q ξ ω (x / q) + (baxterGamma N S q ξ ω).eval x * auxH t N S q ξ ω (q * x) := by
  have hlhs := hasSum_poly_mul_auxH t t N S hq1 hres 1 x
  simp only [one_pow, mul_one, one_mul] at hlhs
  have hrhs1 : HasSum (fun n : ℕ ↦ (auxHCoeff t N S q ξ ω n * (q⁻¹) ^ n) * x ^ n)
      (auxH t N S q ξ ω (x / q)) := by
    refine ((summable_auxH t N S hq1 hres (x / q)).hasSum).congr_fun fun n ↦ ?_
    rw [div_eq_mul_inv, mul_pow]
    ring
  have hrhs2 := hasSum_poly_mul_auxH (baxterGamma N S q ξ ω) t N S hq1 hres q x
  refine hlhs.unique ((hrhs1.add hrhs2).congr_fun fun n ↦ ?_)
  rw [← add_mul]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [ht0]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hqn0 : q ^ n ≠ 0 := pow_ne_zero n hq0
    have hden_ne : (1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N) ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr (hres n hn1).symm)
      intro h1
      have hnorm : ‖(1 : ℂ)‖ = ‖q ^ n‖ := congrArg norm h1
      rw [norm_pow, norm_one] at hnorm
      have hlt : ‖q‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hn0
      linarith
    have hrec := mul_auxHCoeff_eq (t := t) (N := N) (S := S) (q := q) (ξ := ξ) (ω := ω)
      hn1 hden_ne
    rw [Finset.sum_range_succ, Nat.sub_self, ht0,
      Finset.sum_range_succ, Nat.sub_self, coeff_zero_baxterGamma]
    apply mul_left_cancel₀ hqn0
    have hq_inv : q ^ n * (q⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have hsum_split : q ^ n * ∑ m ∈ Finset.range n, t.coeff (n - m) * auxHCoeff t N S q ξ ω m =
        (q ^ n * ∑ m ∈ Finset.range n,
          (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
            auxHCoeff t N S q ξ ω m) +
        (q ^ n * ∑ m ∈ Finset.range n,
          (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m * auxHCoeff t N S q ξ ω m) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    have hpoly_id : (1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N) +
        q ^ n * (1 + ω * q ^ S * ξ ^ N) =
        q ^ n * ((q⁻¹) ^ n + ω * q ^ S * ξ ^ N * q ^ n) := by
      rw [mul_add, mul_add, hq_inv, pow_add]
      ring
    calc q ^ n * ((∑ m ∈ Finset.range n, t.coeff (n - m) * auxHCoeff t N S q ξ ω m) +
            (1 + ω * q ^ S * ξ ^ N) * auxHCoeff t N S q ξ ω n)
        = (q ^ n * ∑ m ∈ Finset.range n,
            (t.coeff (n - m) - (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m) *
              auxHCoeff t N S q ξ ω m) +
          (q ^ n * ∑ m ∈ Finset.range n,
            (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m * auxHCoeff t N S q ξ ω m) +
          q ^ n * (1 + ω * q ^ S * ξ ^ N) * auxHCoeff t N S q ξ ω n := by
            rw [mul_add, hsum_split]; ring
      _ = ((1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N) +
            q ^ n * (1 + ω * q ^ S * ξ ^ N)) * auxHCoeff t N S q ξ ω n +
          (q ^ n * ∑ m ∈ Finset.range n,
            (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m * auxHCoeff t N S q ξ ω m) := by
            rw [add_mul, hrec]; ring
      _ = q ^ n * ((q⁻¹) ^ n + ω * q ^ S * ξ ^ N * q ^ n) * auxHCoeff t N S q ξ ω n +
          (q ^ n * ∑ m ∈ Finset.range n,
            (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m * auxHCoeff t N S q ξ ω m) := by
            rw [hpoly_id]
      _ = q ^ n * (auxHCoeff t N S q ξ ω n * (q⁻¹) ^ n +
            ((∑ m ∈ Finset.range n,
              (baxterGamma N S q ξ ω).coeff (n - m) * q ^ m * auxHCoeff t N S q ξ ω m) +
              ω * q ^ S * ξ ^ N * q ^ n * auxHCoeff t N S q ξ ω n)) := by ring

/-- **Uniqueness of $H(x)$** (Eq. 7): under $q \ne 0$, $\lVert q \rVert < 1$,
$\omega q^{S+n} \xi^N \ne 1$ ($n \ge 1$), and $t(0) = 1 + \omega q^S \xi^N$, any entire function
$H : \mathbb{C} \to \mathbb{C}$ with $H(0) = 1$ solving Eq. (5a) coincides identically with
`auxH t N S q ξ ω`. -/
theorem auxH_unique {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    (hH0 : H 0 = 1)
    (hHTH : ∀ x : ℂ, t.eval x * H x = H (x / q) + (baxterGamma N S q ξ ω).eval x * H (q * x)) :
    H = auxH t N S q ξ ω := by
  let G : ℂ → ℂ := fun x ↦ H x - auxH t N S q ξ ω x
  have hG_diff : Differentiable ℂ G := hH_diff.sub (differentiable_auxH t N S hq1 hres)
  have hG_an : AnalyticAt ℂ G 0 := hG_diff.analyticAt 0
  have hG0 : G 0 = 0 := by simp [G, hH0]
  have hG_TH : ∀ x : ℂ,
      t.eval x * G x = G (x / q) + (baxterGamma N S q ξ ω).eval x * G (q * x) := fun x ↦ by
    have h1 := hHTH x
    have h2 := baxterTH_auxH hq0 hq1 hres ht0 x
    dsimp only [G]
    linear_combination h1 - h2
  have hord_top : analyticOrderAt G 0 = ⊤ := by
    by_contra hne_top
    obtain ⟨g, hg_an, hg0, hfg⟩ := hG_an.analyticOrderAt_ne_top.mp hne_top
    set n : ℕ := analyticOrderNatAt G 0
    have hn_ne : n ≠ 0 := by
      intro hn0
      have hcast : (n : ℕ∞) = analyticOrderAt G 0 := Nat.cast_analyticOrderNatAt hne_top
      rw [hn0, Nat.cast_zero] at hcast
      exact hG_an.analyticOrderAt_ne_zero.mpr hG0 hcast.symm
    have hfg' : ∀ᶠ z in 𝓝 (0 : ℂ), G z = z ^ n * g z := by
      filter_upwards [hfg] with z hz; simpa using hz
    have hdiv_cont : ContinuousAt (fun z : ℂ ↦ z / q) 0 := continuousAt_id.div_const q
    have hmul_cont : ContinuousAt (fun z : ℂ ↦ q * z) 0 := continuousAt_const.mul continuousAt_id
    have hfg_div : ∀ᶠ z in 𝓝 (0 : ℂ), G (z / q) = (z / q) ^ n * g (z / q) := by
      have h0 : (0 : ℂ) / q = 0 := zero_div q
      exact hdiv_cont.tendsto.eventually (h0 ▸ hfg')
    have hfg_mul : ∀ᶠ z in 𝓝 (0 : ℂ), G (q * z) = (q * z) ^ n * g (q * z) := by
      have h0 : q * (0 : ℂ) = 0 := mul_zero q
      exact hmul_cont.tendsto.eventually (h0 ▸ hfg')
    have hev_nhdsNE : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        t.eval z * g z = (q⁻¹) ^ n * g (z / q) +
          (baxterGamma N S q ξ ω).eval z * (q ^ n * g (q * z)) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hfg', hfg_div, hfg_mul] with z hz1 hz2 hz3 hz0
      have hzn : z ^ n ≠ 0 := pow_ne_zero n hz0
      have hdiv_pow : (z / q) ^ n = z ^ n * (q⁻¹) ^ n := by rw [div_eq_mul_inv, mul_pow]
      have heq := hG_TH z
      rw [hz1, hz2, hz3, hdiv_pow, mul_pow] at heq
      apply mul_right_cancel₀ hzn
      linear_combination heq
    have hlhs_tend : Tendsto (fun z : ℂ ↦ t.eval z * g z) (𝓝[≠] 0) (nhds (t.eval 0 * g 0)) :=
      (t.continuous.continuousAt.mul hg_an.continuousAt).continuousWithinAt
    have hrhs_tend : Tendsto
        (fun z : ℂ ↦ (q⁻¹) ^ n * g (z / q) +
          (baxterGamma N S q ξ ω).eval z * (q ^ n * g (q * z)))
        (𝓝[≠] 0)
        (nhds ((q⁻¹) ^ n * g 0 + (baxterGamma N S q ξ ω).eval 0 * (q ^ n * g 0))) := by
      have hg_div_t : Tendsto (fun z : ℂ ↦ g (z / q)) (𝓝 0) (nhds (g 0)) :=
        hg_an.continuousAt.tendsto.comp (by simpa [zero_div] using hdiv_cont.tendsto)
      have hg_mul_t : Tendsto (fun z : ℂ ↦ g (q * z)) (𝓝 0) (nhds (g 0)) :=
        hg_an.continuousAt.tendsto.comp (by simpa [mul_zero] using hmul_cont.tendsto)
      have h1 := (tendsto_const_nhds (x := (q⁻¹) ^ n)).mul hg_div_t
      have h2 := (baxterGamma N S q ξ ω).continuous.continuousAt.tendsto.mul
        ((tendsto_const_nhds (x := q ^ n)).mul hg_mul_t)
      exact (h1.add h2).mono_left nhdsWithin_le_nhds
    have h0_eq := tendsto_nhds_unique_of_eventuallyEq hlhs_tend hrhs_tend hev_nhdsNE
    have h0_cancel : t.eval 0 = (q⁻¹) ^ n + (baxterGamma N S q ξ ω).eval 0 * q ^ n := by
      apply mul_right_cancel₀ hg0
      linear_combination h0_eq
    rw [← coeff_zero_eq_eval_zero, ht0, eval_baxterGamma] at h0_cancel
    simp only [mul_zero, sub_zero, one_pow, mul_one] at h0_cancel
    have hqn0 : q ^ n ≠ 0 := pow_ne_zero n hq0
    have hq_inv : q ^ n * (q⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    have hprod_zero : (1 - q ^ n) * (1 - ω * q ^ (S + n) * ξ ^ N) = 0 := by
      have hmul := congrArg (fun z : ℂ ↦ q ^ n * z) h0_cancel
      change q ^ n * (1 + ω * q ^ S * ξ ^ N) =
        q ^ n * ((q⁻¹) ^ n + ω * q ^ S * ξ ^ N * q ^ n) at hmul
      rw [mul_add, mul_add, hq_inv] at hmul
      rw [pow_add]
      linear_combination -hmul
    rcases mul_eq_zero.mp hprod_zero with hq1_eq | hres_eq
    · have hnorm : ‖q ^ n‖ = ‖(1 : ℂ)‖ := congrArg norm (sub_eq_zero.mp hq1_eq).symm
      rw [norm_pow, norm_one] at hnorm
      have hlt : ‖q‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg q) hq1 hn_ne
      linarith
    · exact hres n (Nat.pos_of_ne_zero hn_ne) (sub_eq_zero.mp hres_eq).symm
  have hG_ev : G =ᶠ[𝓝 (0 : ℂ)] 0 := analyticOrderAt_eq_top.mp hord_top
  have hG_zero := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z _ ↦ hG_diff.analyticAt z) isPreconnected_univ (mem_univ (0 : ℂ)) hG_ev
  funext x
  exact sub_eq_zero.mp (hG_zero (mem_univ x))

/-! ### Dual auxiliary series $H'(x)$ (Eqs. 5b, 7) -/

/-- The dual auxiliary series $H'(x) = 1 + h_1' / x + h_2' / x^2 + \cdots$, defined as
$\widetilde{H}(x^{-1})$ where $\widetilde{H}$ is the auxiliary entire series associated with the
reciprocal transfer polynomial `dualTransferPoly t ω N` and dual field $\omega^{-1}$. -/
noncomputable def auxHPrime (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) (x : ℂ) : ℂ :=
  auxH (dualTransferPoly t ω N) N S q ξ ω⁻¹ x⁻¹

/-- Defining expansion of `auxHPrime`. -/
theorem auxHPrime_def (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) :
    auxHPrime t N S q ξ ω x = auxH (dualTransferPoly t ω N) N S q ξ ω⁻¹ x⁻¹ := by
  rfl

/-- `auxHPrime` is holomorphic on $\mathbb{C} \setminus \{0\}$ whenever $\lVert q \rVert < 1$ and
$\omega^{-1} q^{S+n} \xi^N \ne 1$ for all $n \ge 1$. -/
theorem differentiableOn_auxHPrime (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ} (hq1 : ‖q‖ < 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) :
    DifferentiableOn ℂ (auxHPrime t N S q ξ ω) {0}ᶜ := by
  have hd : Differentiable ℂ (auxH (dualTransferPoly t ω N) N S q ξ ω⁻¹) :=
    differentiable_auxH (dualTransferPoly t ω N) N S hq1 hres'
  exact hd.comp_differentiableOn differentiableOn_inv

/-- As $x \to \infty$ (along `Bornology.cobounded ℂ`), $H'(x) \to 1$. -/
theorem tendsto_auxHPrime_cobounded (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ} (hq1 : ‖q‖ < 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) :
    Tendsto (auxHPrime t N S q ξ ω) (Bornology.cobounded ℂ) (nhds 1) := by
  have hcont : ContinuousAt (auxH (dualTransferPoly t ω N) N S q ξ ω⁻¹) 0 :=
    (differentiable_auxH (dualTransferPoly t ω N) N S hq1 hres' 0).continuousAt
  have htend : Tendsto (auxH (dualTransferPoly t ω N) N S q ξ ω⁻¹) (𝓝 0) (nhds 1) := by
    simpa only [auxH_zero] using hcont.tendsto
  exact htend.comp Filter.tendsto_inv₀_cobounded

/-- Recursive Laurent-series coefficients $h'_n$ of $H'(x) = \sum_{n=0}^\infty h'_n x^{-n}$. -/
noncomputable def auxHPrimeCoeff (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) (n : ℕ) : ℂ :=
  auxHCoeff (dualTransferPoly t ω N) N S q ξ ω⁻¹ n

/-- Unapplied defining formula for `auxHPrimeCoeff`. -/
theorem auxHPrimeCoeff_def (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) (n : ℕ) :
    auxHPrimeCoeff t N S q ξ ω n = auxHCoeff (dualTransferPoly t ω N) N S q ξ ω⁻¹ n := by
  rfl

/-- Constant term of `auxHPrimeCoeff`: $h'_0 = 1$. -/
@[simp]
theorem auxHPrimeCoeff_zero (t : Polynomial ℂ) (N S : ℕ) (q ξ ω : ℂ) :
    auxHPrimeCoeff t N S q ξ ω 0 = 1 :=
  auxHCoeff_zero (dualTransferPoly t ω N) N S q ξ ω⁻¹

/-- Summability of the reciprocal power series $H'(x) = \sum_{n=0}^\infty h'_n x^{-n}$ for
$x \ne 0$ when $\lVert q \rVert < 1$ and $\omega^{-1} q^{S+n} \xi^N \ne 1$ ($n \ge 1$). -/
theorem summable_auxHPrime (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ} (hq1 : ‖q‖ < 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) (x : ℂ) :
    Summable (fun n : ℕ ↦ auxHPrimeCoeff t N S q ξ ω n * (x⁻¹) ^ n) :=
  summable_auxH (dualTransferPoly t ω N) N S hq1 hres' x⁻¹

/-- **Eq. (7)** (second series, `main.tex` line 140): $H'(x) = \sum_{n=0}^\infty h'_n x^{-n}$
converges on $\mathbb{C} \setminus \{0\}$. -/
theorem hasSum_auxHPrime (t : Polynomial ℂ) (N S : ℕ) {q ξ ω : ℂ} (hq1 : ‖q‖ < 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) (x : ℂ) :
    HasSum (fun n : ℕ ↦ auxHPrimeCoeff t N S q ξ ω n * (x⁻¹) ^ n)
      (auxHPrime t N S q ξ ω x) :=
  (summable_auxHPrime t N S hq1 hres' x).hasSum

/-- **Eq. (5b)** (`\label{TH}`, second equation): when $q \ne 0$, $\lVert q \rVert < 1$,
$\omega \ne 0$, `IsTransferMatrix N S q ξ ω t`, and $\omega^{-1} q^{S+n} \xi^N \ne 1$ ($n \ge 1$),
$H'(x) = \mathrm{auxHPrime}\; t\; N\; S\; q\; \xi\; \omega\; x$ solves
\[
  t'(x) H'(x) = H'(q x) + \gamma'(x) H'(x / q)
\]
for every $x \ne 0$, where $\gamma'(x) = \omega^{-1} q^S (1 - \xi/x)^N (\xi - q/x)^N$. -/
theorem baxterTH_auxHPrime {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) {x : ℂ} (hx : x ≠ 0) :
    dualTransfer t ω N x * auxHPrime t N S q ξ ω x =
      auxHPrime t N S q ξ ω (q * x) +
        (baxterGammaPrime N S q ξ ω).eval x⁻¹ * auxHPrime t N S q ξ ω (x / q) := by
  have hdual0 : (dualTransferPoly t ω N).coeff 0 = 1 + ω⁻¹ * q ^ S * ξ ^ N :=
    coeff_zero_dualTransferPoly ht hω
  have hTH := baxterTH_auxH hq0 hq1 hres' hdual0 x⁻¹
  rw [eval_dualTransferPoly_inv (isTransferMatrix_iff.mp ht).2.1 hω hx] at hTH
  have hinv_div : x⁻¹ / q = (q * x)⁻¹ := by field_simp [hq0, hx]
  have hinv_mul : q * x⁻¹ = (x / q)⁻¹ := by field_simp [hq0, hx]
  rw [hinv_div, hinv_mul] at hTH
  simpa only [auxHPrime_def, baxterGammaPrime_def, baxterGamma_def] using hTH

/-- **Uniqueness of $H'(x)$** (Eq. 7): under $q \ne 0$, $\lVert q \rVert < 1$, $\omega \ne 0$,
`IsTransferMatrix N S q ξ ω t`, and $\omega^{-1} q^{S+n} \xi^N \ne 1$ ($n \ge 1$), any function
$H' : \mathbb{C} \to \mathbb{C}$ holomorphic on $\mathbb{C} \setminus \{0\}$ with
$H'(x) \to 1$ as $x \to \infty$ that solves Eq. (5b) on $\mathbb{C} \setminus \{0\}$ agrees with
`auxHPrime t N S q ξ ω` on $\mathbb{C} \setminus \{0\}$. -/
theorem auxHPrime_unique {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1) {H' : ℂ → ℂ}
    (hH'_diff : DifferentiableOn ℂ H' {0}ᶜ)
    (hH'_lim : Tendsto H' (Bornology.cobounded ℂ) (nhds 1))
    (hH'_TH : ∀ x : ℂ, x ≠ 0 →
      dualTransfer t ω N x * H' x =
        H' (q * x) + (baxterGammaPrime N S q ξ ω).eval x⁻¹ * H' (x / q)) :
    ∀ x : ℂ, x ≠ 0 → H' x = auxHPrime t N S q ξ ω x := by
  let H : ℂ → ℂ := fun y ↦ if y = 0 then 1 else H' y⁻¹
  have hH0 : H 0 = 1 := ite_eq_left rfl
  have hH_diff_compl : DifferentiableOn ℂ H (Set.univ \ {0}) := by
    have hcomp : DifferentiableOn ℂ (fun y : ℂ ↦ H' y⁻¹) (Set.univ \ {0}) := by
      refine hH'_diff.comp (differentiableOn_inv.mono fun y hy ↦ hy.2) fun y hy ↦ ?_
      exact inv_ne_zero hy.2
    refine hcomp.congr fun y hy ↦ ?_
    simp [H, show y ≠ 0 from hy.2]
  have hH_cont0 : ContinuousAt H 0 := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have htend : Tendsto (fun y : ℂ ↦ H' y⁻¹) (𝓝[≠] 0) (nhds 1) :=
      hH'_lim.comp Filter.tendsto_inv₀_nhdsNE_zero
    have hev := (Metric.tendsto_nhds.mp htend) ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa [H] using hε
    · simpa [H, hy0] using hy hy0
  have hH_diff : Differentiable ℂ H := by
    have huniv : DifferentiableOn ℂ H Set.univ :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp
        ⟨hH_diff_compl, hH_cont0⟩
    exact differentiableOn_univ.mp huniv
  have hdual0 : (dualTransferPoly t ω N).coeff 0 = 1 + ω⁻¹ * q ^ S * ξ ^ N :=
    coeff_zero_dualTransferPoly ht hω
  have hH_TH : ∀ y : ℂ,
      (dualTransferPoly t ω N).eval y * H y =
        H (y / q) + (baxterGamma N S q ξ ω⁻¹).eval y * H (q * y) := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp [H, ← coeff_zero_eq_eval_zero, hdual0]
    · have hy_inv : y⁻¹ ≠ 0 := inv_ne_zero hy
      have h1 : H y = H' y⁻¹ := ite_eq_right hy
      have h2 : H (y / q) = H' (q * y⁻¹) := by
        have hne : y / q ≠ 0 := div_ne_zero hy hq0
        dsimp only [H]
        rw [ite_eq_right hne]
        congr 1
        field_simp [hq0, hy]
      have h3 : H (q * y) = H' (y⁻¹ / q) := by
        have hne : q * y ≠ 0 := mul_ne_zero hq0 hy
        dsimp only [H]
        rw [ite_eq_right hne]
        congr 1
        field_simp [hq0, hy]
      have heval := eval_dualTransferPoly_inv (isTransferMatrix_iff.mp ht).2.1 hω hy_inv
      rw [inv_inv] at heval
      rw [h1, h2, h3, heval]
      simpa only [inv_inv, baxterGammaPrime_def, baxterGamma_def] using hH'_TH y⁻¹ hy_inv
  have hH_eq := auxH_unique hq0 hq1 hres' hdual0 hH_diff hH0 hH_TH
  intro x hx
  have hx_inv : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hval : H x⁻¹ = H' x := by
    simp [H, hx_inv]
  rw [← hval, hH_eq, auxHPrime_def]

/-! ### $2 \times 2$ Transfer Matrices and Semi-Infinite Products (Eqs. 8, 10, 11) -/

/-- The $2 \times 2$ transfer matrix
$L(x) = \begin{pmatrix} t(x) & -\gamma(x) \\ 1 & 0 \end{pmatrix}$ of Eq. (8). -/
noncomputable def transferL (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => t.eval x
    | 0, 1 => -(baxterGamma N S q ξ ω).eval x
    | 1, 0 => 1
    | 1, 1 => 0

/-- Defining matrix formula for `transferL`. -/
theorem transferL_def (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) :
    transferL t N S q ξ ω x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => t.eval x
        | 0, 1 => -(baxterGamma N S q ξ ω).eval x
        | 1, 0 => 1
        | 1, 1 => 0 := by
  rfl

/-- Entry evaluation of `transferL`. -/
@[simp]
theorem transferL_apply (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (i j : Fin 2) :
    transferL t N S q ξ ω x i j =
      match i, j with
      | 0, 0 => t.eval x
      | 0, 1 => -(baxterGamma N S q ξ ω).eval x
      | 1, 0 => 1
      | 1, 1 => 0 := by
  rfl

/-- The dual $2 \times 2$ transfer matrix
$L'(x) = \begin{pmatrix} t'(x) & 1 \\ -\gamma'(x) & 0 \end{pmatrix}$ of Eq. (8), where
$\gamma'(x) = \omega^{-1} q^S (1 - \xi/x)^N (\xi - q/x)^N$. -/
noncomputable def transferLPrime (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => dualTransfer t ω N x
    | 0, 1 => 1
    | 1, 0 => -(baxterGammaPrime N S q ξ ω).eval x⁻¹
    | 1, 1 => 0

/-- Defining matrix formula for `transferLPrime`. -/
theorem transferLPrime_def (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) :
    transferLPrime t N S q ξ ω x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => dualTransfer t ω N x
        | 0, 1 => 1
        | 1, 0 => -(baxterGammaPrime N S q ξ ω).eval x⁻¹
        | 1, 1 => 0 := by
  rfl

/-- Entry evaluation of `transferLPrime`. -/
@[simp]
theorem transferLPrime_apply (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (i j : Fin 2) :
    transferLPrime t N S q ξ ω x i j =
      match i, j with
      | 0, 0 => dualTransfer t ω N x
      | 0, 1 => 1
      | 1, 0 => -(baxterGammaPrime N S q ξ ω).eval x⁻¹
      | 1, 1 => 0 := by
  rfl

/-- Finite ordered product $\prod_{k=0}^{K-1} L(q^k x) = L(x) L(qx) \cdots L(q^{K-1} x)$. -/
noncomputable def transferLProd (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (K : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range K).map fun k ↦ transferL t N S q ξ ω (q ^ k * x)).prod

/-- Defining formula for `transferLProd`. -/
theorem transferLProd_def (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (K : ℕ) :
    transferLProd t N S q ξ ω x K =
      ((List.range K).map fun k ↦ transferL t N S q ξ ω (q ^ k * x)).prod := by
  rfl

/-- Value of `transferLProd` at $K = 0$. -/
@[simp]
theorem transferLProd_zero (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) :
    transferLProd t N S q ξ ω x 0 = 1 := by
  simp [transferLProd_def]

/-- Inductive step for `transferLProd`:
$\prod_{k=0}^{K} L(q^k x) = \bigl(\prod_{k=0}^{K-1} L(q^k x)\bigr) L(q^K x)$. -/
theorem transferLProd_succ (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (K : ℕ) :
    transferLProd t N S q ξ ω x (K + 1) =
      transferLProd t N S q ξ ω x K * transferL t N S q ξ ω (q ^ K * x) := by
  simp [transferLProd_def, List.range_succ]

/-- Finite reverse-ordered product
$\prod_{k=K-1}^{0} L'(x / q^k) = L'(x / q^{K-1}) \cdots L'(x / q) L'(x)$. -/
noncomputable def transferLPrimeProd (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (K : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range K).reverse.map fun k ↦ transferLPrime t N S q ξ ω (x / q ^ k)).prod

/-- Defining formula for `transferLPrimeProd`. -/
theorem transferLPrimeProd_def (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (K : ℕ) :
    transferLPrimeProd t N S q ξ ω x K =
      ((List.range K).reverse.map fun k ↦ transferLPrime t N S q ξ ω (x / q ^ k)).prod := by
  rfl

/-- Value of `transferLPrimeProd` at $K = 0$. -/
@[simp]
theorem transferLPrimeProd_zero (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) :
    transferLPrimeProd t N S q ξ ω x 0 = 1 := by
  simp [transferLPrimeProd_def]

/-- Inductive step for `transferLPrimeProd`:
$\prod_{k=K}^{0} L'(x / q^k) = L'(x / q^K) \prod_{k=K-1}^{0} L'(x / q^k)$. -/
theorem transferLPrimeProd_succ (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (K : ℕ) :
    transferLPrimeProd t N S q ξ ω x (K + 1) =
      transferLPrime t N S q ξ ω (x / q ^ K) * transferLPrimeProd t N S q ξ ω x K := by
  simp [transferLPrimeProd_def, List.range_succ]

private lemma transferL_mul_vec_auxH {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (y : ℂ) :
    t.eval y * auxH t N S q ξ ω y - (baxterGamma N S q ξ ω).eval y * auxH t N S q ξ ω (q * y) =
      auxH t N S q ξ ω (y / q) := by
  have hTH := baxterTH_auxH hq0 hq1 hres ht0 y
  linear_combination hTH

private lemma transferLProd_linear_rel {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (x : ℂ) {K : ℕ} (hK : 1 ≤ K) :
    transferLProd t N S q ξ ω x K 0 0 * auxH t N S q ξ ω (q ^ (K - 1) * x) +
        transferLProd t N S q ξ ω x K 0 1 * auxH t N S q ξ ω (q ^ K * x) =
      auxH t N S q ξ ω (x / q) ∧
    transferLProd t N S q ξ ω x K 1 0 * auxH t N S q ξ ω (q ^ (K - 1) * x) +
        transferLProd t N S q ξ ω x K 1 1 * auxH t N S q ξ ω (q ^ K * x) =
      auxH t N S q ξ ω x := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, one_mul, pow_one, transferLProd_succ, transferLProd_zero,
      transferL_apply]
    refine ⟨?_, ?_⟩
    · simpa [sub_eq_add_neg] using transferL_mul_vec_auxH hq0 hq1 hres ht0 x
    · ring
  | succ k hk ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hk_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hk_sub, transferLProd_succ]
    have hm00 : (transferLProd t N S q ξ ω x k * transferL t N S q ξ ω (q ^ k * x)) 0 0 =
        transferLProd t N S q ξ ω x k 0 0 * t.eval (q ^ k * x) +
          transferLProd t N S q ξ ω x k 0 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hm01 : (transferLProd t N S q ξ ω x k * transferL t N S q ξ ω (q ^ k * x)) 0 1 =
        -(transferLProd t N S q ξ ω x k 0 0 * (baxterGamma N S q ξ ω).eval (q ^ k * x)) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hm10 : (transferLProd t N S q ξ ω x k * transferL t N S q ξ ω (q ^ k * x)) 1 0 =
        transferLProd t N S q ξ ω x k 1 0 * t.eval (q ^ k * x) +
          transferLProd t N S q ξ ω x k 1 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hm11 : (transferLProd t N S q ξ ω x k * transferL t N S q ξ ω (q ^ k * x)) 1 1 =
        -(transferLProd t N S q ξ ω x k 1 0 * (baxterGamma N S q ξ ω).eval (q ^ k * x)) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hstep := transferL_mul_vec_auxH hq0 hq1 hres ht0 (q ^ k * x)
    have hdiv_eq : (q ^ k * x) / q = q ^ (k - 1) * x := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, rfl⟩
      simp only [Nat.succ_sub_one, pow_succ']
      field_simp [hq0]
    have hmul_eq : q * (q ^ k * x) = q ^ (k + 1) * x := by
      rw [pow_succ']
      ring
    rw [hdiv_eq, hmul_eq] at hstep
    rw [hm00, hm01, hm10, hm11]
    refine ⟨?_, ?_⟩
    · linear_combination transferLProd t N S q ξ ω x k 0 0 * hstep + ih0
    · linear_combination transferLProd t N S q ξ ω x k 1 0 * hstep + ih1

private lemma transferLProd_entry_recurrence (t : Polynomial ℂ) (N S : ℕ) (q ξ ω x : ℂ) (i : Fin 2)
    (k : ℕ) :
    transferLProd t N S q ξ ω x (k + 1) i 1 =
      -(baxterGamma N S q ξ ω).eval (q ^ k * x) * transferLProd t N S q ξ ω x k i 0 ∧
    transferLProd t N S q ξ ω x (k + 2) i 0 =
      t.eval (q ^ (k + 1) * x) * transferLProd t N S q ξ ω x (k + 1) i 0 -
        (baxterGamma N S q ξ ω).eval (q ^ k * x) * transferLProd t N S q ξ ω x k i 0 := by
  have h1 : transferLProd t N S q ξ ω x (k + 1) i 1 =
      -(baxterGamma N S q ξ ω).eval (q ^ k * x) * transferLProd t N S q ξ ω x k i 0 := by
    rw [transferLProd_succ]
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  refine ⟨h1, ?_⟩
  rw [transferLProd_succ]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, transferL_apply, mul_one]
  rw [h1]
  ring

private lemma exists_bdd_seq_of_second_order_rec {u : ℕ → ℂ} {γ₀ : ℂ} (hγ₀ : ‖γ₀‖ < 1)
    {ε η : ℕ → ℂ} (hε : Summable (fun k ↦ ‖ε k‖)) (hη : Summable (fun k ↦ ‖η k‖))
    (hrec : ∀ k : ℕ, u (k + 2) - u (k + 1) =
      γ₀ * (u (k + 1) - u k) + ε k * u (k + 1) - η k * u k) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖u k‖ ≤ M := by
  let c : ℝ := 2 / (1 - ‖γ₀‖)
  have hc_pos : 0 < c := div_pos zero_lt_two (by linarith)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hε.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 (inv_pos.mpr hc_pos)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    (hη.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds 0 (inv_pos.mpr hc_pos)))
  let K₀ : ℕ := max K₁ K₂
  let S : ℕ → ℝ := fun k ↦ ‖u k‖ + c * ‖u (k + 1) - u k‖
  let δ : ℕ → ℝ := fun k ↦ c * (‖ε k‖ + ‖η k‖)
  have hδ_nonneg : ∀ k : ℕ, 0 ≤ δ k := fun k ↦ by positivity
  have hS_step : ∀ k : ℕ, K₀ ≤ k → S (k + 1) ≤ (1 + δ k) * S k := by
    intro k hk
    have hεk : ‖ε k‖ < c⁻¹ := by
      have hb := hK₁ k ((le_max_left K₁ K₂).trans hk)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hb
    have hηk : ‖η k‖ < c⁻¹ := by
      have hb := hK₂ k ((le_max_right K₁ K₂).trans hk)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hb
    have hcε : c * ‖ε k‖ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hεk.le hc_pos.le
      rwa [mul_inv_cancel₀ hc_pos.ne'] at this
    have hc_rel : 1 + c * ‖γ₀‖ + c * ‖ε k‖ ≤ (1 + δ k) * c := by
      have h1 : 1 + c * ‖γ₀‖ = c - 1 := by
        dsimp only [c]
        have hne : 1 - ‖γ₀‖ ≠ 0 := by linarith
        field_simp [hne]
        ring
      have h2 : 0 ≤ δ k * c := by positivity
      linarith
    have hu1 : ‖u (k + 1)‖ ≤ ‖u k‖ + ‖u (k + 1) - u k‖ := by
      calc ‖u (k + 1)‖ = ‖u k + (u (k + 1) - u k)‖ := by ring_nf
        _ ≤ ‖u k‖ + ‖u (k + 1) - u k‖ := norm_add_le _ _
    have hdu : ‖u (k + 2) - u (k + 1)‖ ≤
        ‖γ₀‖ * ‖u (k + 1) - u k‖ + (‖ε k‖ + ‖η k‖) * ‖u k‖ + ‖ε k‖ * ‖u (k + 1) - u k‖ := by
      rw [hrec k]
      calc ‖γ₀ * (u (k + 1) - u k) + ε k * u (k + 1) - η k * u k‖
          ≤ ‖γ₀ * (u (k + 1) - u k) + ε k * u (k + 1)‖ + ‖η k * u k‖ := norm_sub_le _ _
        _ ≤ ‖γ₀ * (u (k + 1) - u k)‖ + ‖ε k * u (k + 1)‖ + ‖η k * u k‖ := by
            linarith [norm_add_le (γ₀ * (u (k + 1) - u k)) (ε k * u (k + 1))]
        _ = ‖γ₀‖ * ‖u (k + 1) - u k‖ + ‖ε k‖ * ‖u (k + 1)‖ + ‖η k‖ * ‖u k‖ := by
            simp only [norm_mul]
        _ ≤ ‖γ₀‖ * ‖u (k + 1) - u k‖ + ‖ε k‖ * (‖u k‖ + ‖u (k + 1) - u k‖) +
              ‖η k‖ * ‖u k‖ := by gcongr
        _ = ‖γ₀‖ * ‖u (k + 1) - u k‖ + (‖ε k‖ + ‖η k‖) * ‖u k‖ +
              ‖ε k‖ * ‖u (k + 1) - u k‖ := by ring
    dsimp only [S]
    calc ‖u (k + 1)‖ + c * ‖u (k + 2) - u (k + 1)‖
        ≤ (‖u k‖ + ‖u (k + 1) - u k‖) +
            c * (‖γ₀‖ * ‖u (k + 1) - u k‖ + (‖ε k‖ + ‖η k‖) * ‖u k‖ +
              ‖ε k‖ * ‖u (k + 1) - u k‖) := by gcongr
      _ = (1 + δ k) * ‖u k‖ + (1 + c * ‖γ₀‖ + c * ‖ε k‖) * ‖u (k + 1) - u k‖ := by
          dsimp only [δ]
          ring
      _ ≤ (1 + δ k) * ‖u k‖ + ((1 + δ k) * c) * ‖u (k + 1) - u k‖ := by
          gcongr
      _ = (1 + δ k) * (‖u k‖ + c * ‖u (k + 1) - u k‖) := by ring
  have hδ_sum : Summable δ := (hε.add hη).mul_left c
  have hS_partial : ∀ m : ℕ, S (K₀ + m) ≤ S K₀ * Real.exp (∑ j ∈ Finset.range m, δ (K₀ + j)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := hS_step (K₀ + m) (Nat.le_add_right K₀ m)
      have h1_le : 1 + δ (K₀ + m) ≤ Real.exp (δ (K₀ + m)) := by
        linarith [Real.add_one_le_exp (δ (K₀ + m))]
      have hS_nonneg : 0 ≤ S (K₀ + m) := by dsimp only [S]; positivity
      rw [← Nat.add_assoc, Finset.sum_range_succ, Real.exp_add]
      calc S (K₀ + m + 1) ≤ (1 + δ (K₀ + m)) * S (K₀ + m) := hstep
        _ ≤ Real.exp (δ (K₀ + m)) * (S K₀ * Real.exp (∑ j ∈ Finset.range m, δ (K₀ + j))) :=
            mul_le_mul h1_le ih hS_nonneg (Real.exp_nonneg _)
        _ = S K₀ * (Real.exp (∑ j ∈ Finset.range m, δ (K₀ + j)) * Real.exp (δ (K₀ + m))) := by
            ring
  have hS_tail : ∀ m : ℕ, S (K₀ + m) ≤ S K₀ * Real.exp (∑' j : ℕ, δ j) := by
    intro m
    have hsum_le : ∑ j ∈ Finset.range m, δ (K₀ + j) ≤ ∑' j : ℕ, δ j := by
      have hico : ∑ j ∈ Finset.range m, δ (K₀ + j) = ∑ i ∈ Finset.Ico K₀ (K₀ + m), δ i := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp
      rw [hico]
      exact hδ_sum.sum_le_tsum (Finset.Ico K₀ (K₀ + m)) fun j _ ↦ hδ_nonneg j
    have hS0 : 0 ≤ S K₀ := by dsimp only [S]; positivity
    exact (hS_partial m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) hS0)
  let normU : ℕ → ℝ := fun k ↦ ‖u k‖
  let B_init : ℝ := ((Finset.range (K₀ + 1)).image normU).max'
    (Finset.image_nonempty.mpr (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K₀)))
  let M : ℝ := max 1 (max B_init (S K₀ * Real.exp (∑' j : ℕ, δ j)))
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k < K₀ + 1
  · have hle : normU k ≤ B_init :=
      Finset.le_max' _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hge : K₀ ≤ k := by omega
    have huk : ‖u k‖ ≤ S k := by
      dsimp only [S]
      linarith [mul_nonneg hc_pos.le (norm_nonneg (u (k + 1) - u k))]
    have htail := hS_tail (k - K₀)
    rw [Nat.add_sub_of_le hge] at htail
    exact (huk.trans htail).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma tendsto_of_second_order_rec {u : ℕ → ℂ} {γ₀ : ℂ} (hγ₀ : ‖γ₀‖ < 1)
    {ε η : ℕ → ℂ} (hε : Summable (fun k ↦ ‖ε k‖)) (hη : Summable (fun k ↦ ‖η k‖))
    (hrec : ∀ k : ℕ, u (k + 2) - u (k + 1) =
      γ₀ * (u (k + 1) - u k) + ε k * u (k + 1) - η k * u k) :
    ∃ L : ℂ, Tendsto u atTop (nhds L) := by
  obtain ⟨M, _, hu_bdd⟩ := exists_bdd_seq_of_second_order_rec hγ₀ hε hη hrec
  let d : ℕ → ℂ := fun k ↦ u (k + 1) - u k
  let r : ℕ → ℝ := fun k ↦ M * (‖ε k‖ + ‖η k‖)
  have hr_sum : Summable r := (hε.add hη).mul_left M
  have hr_nonneg : ∀ k : ℕ, 0 ≤ r k := fun k ↦ by
    have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hu_bdd 0)
    positivity
  have hd_step : ∀ k : ℕ, ‖d (k + 1)‖ ≤ ‖γ₀‖ * ‖d k‖ + r k := by
    intro k
    dsimp only [d, r]
    rw [hrec k]
    calc ‖γ₀ * (u (k + 1) - u k) + ε k * u (k + 1) - η k * u k‖
        ≤ ‖γ₀ * (u (k + 1) - u k) + ε k * u (k + 1)‖ + ‖η k * u k‖ := norm_sub_le _ _
      _ ≤ ‖γ₀ * (u (k + 1) - u k)‖ + ‖ε k * u (k + 1)‖ + ‖η k * u k‖ := by
          linarith [norm_add_le (γ₀ * (u (k + 1) - u k)) (ε k * u (k + 1))]
      _ = ‖γ₀‖ * ‖u (k + 1) - u k‖ + ‖ε k‖ * ‖u (k + 1)‖ + ‖η k‖ * ‖u k‖ := by
          simp only [norm_mul]
      _ ≤ ‖γ₀‖ * ‖u (k + 1) - u k‖ + ‖ε k‖ * M + ‖η k‖ * M := by
          gcongr
          · exact hu_bdd (k + 1)
          · exact hu_bdd k
      _ = ‖γ₀‖ * ‖u (k + 1) - u k‖ + M * (‖ε k‖ + ‖η k‖) := by ring
  have h1γ : 0 < 1 - ‖γ₀‖ := by linarith
  have hd_norm_sum : Summable (fun k ↦ ‖d k‖) := by
    refine summable_of_sum_range_le (c := (‖d 0‖ + ∑' k : ℕ, r k) / (1 - ‖γ₀‖))
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hsum1 : ∑ k ∈ Finset.range N, ‖d (k + 1)‖ ≤
        ‖γ₀‖ * (∑ k ∈ Finset.range N, ‖d k‖) + ∑ k ∈ Finset.range N, r k := by
      calc ∑ k ∈ Finset.range N, ‖d (k + 1)‖
          ≤ ∑ k ∈ Finset.range N, (‖γ₀‖ * ‖d k‖ + r k) :=
            Finset.sum_le_sum fun k _ ↦ hd_step k
        _ = ‖γ₀‖ * (∑ k ∈ Finset.range N, ‖d k‖) + ∑ k ∈ Finset.range N, r k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : (∑ k ∈ Finset.range N, ‖d k‖) + ‖d N‖ =
        ‖d 0‖ + ∑ k ∈ Finset.range N, ‖d (k + 1)‖ := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ']
      ring
    have hr_le : ∑ k ∈ Finset.range N, r k ≤ ∑' k : ℕ, r k :=
      hr_sum.sum_le_tsum (Finset.range N) fun k _ ↦ hr_nonneg k
    rw [le_div_iff₀ h1γ]
    nlinarith [norm_nonneg (d N)]
  have hd_sum : Summable d := hd_norm_sum.of_norm
  refine ⟨u 0 + ∑' k : ℕ, d k, ?_⟩
  have htel : ∀ K : ℕ, u K = u 0 + ∑ k ∈ Finset.range K, d k := fun K ↦ by
    rw [eq_add_of_sub_eq (Finset.sum_range_sub u K).symm, add_comm]
  have htend := (tendsto_const_nhds (x := u 0)).add hd_sum.hasSum.tendsto_sum_nat
  exact htend.congr fun K ↦ (htel K).symm

private lemma summable_norm_poly_eval_pow_mul_sub (P : Polynomial ℂ) {q : ℂ} (hq1 : ‖q‖ < 1)
    (x : ℂ) :
    Summable (fun k : ℕ ↦ ‖P.eval (q ^ k * x) - P.eval 0‖) := by
  let C : ℝ := ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), ‖P.coeff j‖ * ‖x‖ ^ j
  have hgeom : Summable (fun k : ℕ ↦ C * ‖q‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left C
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hsub : P.eval (q ^ k * x) - P.eval 0 =
      ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff j * (q ^ k * x) ^ j := by
    rw [P.eval_eq_sum_range, ← coeff_zero_eq_eval_zero, Finset.sum_range_eq_add_Ico _
      (Nat.zero_lt_succ _)]
    simp
  rw [hsub]
  calc ‖∑ j ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff j * (q ^ k * x) ^ j‖
      ≤ ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), ‖P.coeff j * (q ^ k * x) ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico 1 (P.natDegree + 1), ‖P.coeff j‖ * ‖x‖ ^ j * ‖q‖ ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [norm_mul, norm_pow, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k j, pow_mul]
        have hqj : (‖q‖ ^ j) ^ k ≤ ‖q‖ ^ k :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_of_le_one (norm_nonneg q) hq1.le (Nat.ne_of_gt hj.1)) k
        calc ‖P.coeff j‖ * ((‖q‖ ^ j) ^ k * ‖x‖ ^ j)
            ≤ ‖P.coeff j‖ * (‖q‖ ^ k * ‖x‖ ^ j) := by gcongr
          _ = ‖P.coeff j‖ * ‖x‖ ^ j * ‖q‖ ^ k := by ring
    _ = C * ‖q‖ ^ k := by rw [← Finset.sum_mul]

/-- **Eq. (10)**: when $q \ne 0$, $\lVert q \rVert < 1$, $\lVert \omega q^S \xi^N \rVert < 1$,
$\omega q^{S+n} \xi^N \ne 1$ ($n \ge 1$), and $t(0) = 1 + \omega q^S \xi^N$, the finite ordered
matrix products $\prod_{k=0}^{K-1} L(q^k x)$ converge entrywise as $K \to \infty$ to
\[
  \frac{1}{1 - \omega q^S \xi^N}
  \begin{pmatrix} H(x/q) \\ H(x) \end{pmatrix} (1, -\omega q^S \xi^N).
\] -/
theorem tendsto_transferLProd {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hγ₀ : ‖ω * q ^ S * ξ ^ N‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht0 : t.coeff 0 = 1 + ω * q ^ S * ξ ^ N) (x : ℂ) :
    Tendsto (transferLProd t N S q ξ ω x) atTop
      (nhds (Matrix.of fun i j : Fin 2 ↦
        (1 - ω * q ^ S * ξ ^ N)⁻¹ *
          (match i with | 0 => auxH t N S q ξ ω (x / q) | 1 => auxH t N S q ξ ω x) *
          (match j with | 0 => 1 | 1 => -(ω * q ^ S * ξ ^ N)))) := by
  let γ₀ : ℂ := ω * q ^ S * ξ ^ N
  have ht_eval0 : t.eval 0 = 1 + γ₀ := by rw [← coeff_zero_eq_eval_zero, ht0]
  have hγ_eval0 : (baxterGamma N S q ξ ω).eval 0 = γ₀ := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_baxterGamma]
  have hcol0_tend : ∀ i : Fin 2, ∃ Lᵢ : ℂ,
      Tendsto (fun K : ℕ ↦ transferLProd t N S q ξ ω x K i 0) atTop (nhds Lᵢ) := fun i ↦ by
    refine tendsto_of_second_order_rec hγ₀
      ((summable_norm_poly_eval_pow_mul_sub t hq1 x).comp_injective (add_left_injective 1))
      (summable_norm_poly_eval_pow_mul_sub (baxterGamma N S q ξ ω) hq1 x) fun k ↦ ?_
    have hrec := (transferLProd_entry_recurrence t N S q ξ ω x i k).2
    have hq_shift : q ^ (k + 1) * x = q ^ (1 + k) * x := by rw [add_comm]
    rw [hrec, hq_shift, ht_eval0, hγ_eval0]
    ring
  obtain ⟨L₀, hL₀⟩ := hcol0_tend 0
  obtain ⟨L₁, hL₁⟩ := hcol0_tend 1
  have hqK : Tendsto (fun K : ℕ ↦ q ^ K * x) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).mul_const x
  have hγ_tend : Tendsto (fun K : ℕ ↦ -(baxterGamma N S q ξ ω).eval (q ^ K * x)) atTop
      (nhds (-γ₀)) := by
    simpa [hγ_eval0] using
      ((baxterGamma N S q ξ ω).continuous.continuousAt.tendsto.comp hqK).neg
  have hL01 : Tendsto (fun K : ℕ ↦ transferLProd t N S q ξ ω x (K + 1) 0 1) atTop
      (nhds (-γ₀ * L₀)) :=
    (hγ_tend.mul hL₀).congr fun K ↦ (transferLProd_entry_recurrence t N S q ξ ω x 0 K).1.symm
  have hL11 : Tendsto (fun K : ℕ ↦ transferLProd t N S q ξ ω x (K + 1) 1 1) atTop
      (nhds (-γ₀ * L₁)) :=
    (hγ_tend.mul hL₁).congr fun K ↦ (transferLProd_entry_recurrence t N S q ξ ω x 1 K).1.symm
  have hH_cont : Continuous (auxH t N S q ξ ω) := (differentiable_auxH t N S hq1 hres).continuous
  have hH_q : Tendsto (fun K : ℕ ↦ auxH t N S q ξ ω (q ^ K * x)) atTop (nhds 1) := by
    simpa only [Function.comp_def, auxH_zero] using hH_cont.continuousAt.tendsto.comp hqK
  have hH_q1 : Tendsto (fun K : ℕ ↦ auxH t N S q ξ ω (q ^ (K + 1) * x)) atTop (nhds 1) :=
    (tendsto_add_atTop_iff_nat 1).mpr hH_q
  have hL₀_succ := (tendsto_add_atTop_iff_nat 1).mpr hL₀
  have hL₁_succ := (tendsto_add_atTop_iff_nat 1).mpr hL₁
  have hrel0 := (hL₀_succ.mul hH_q).add (hL01.mul hH_q1)
  have hrel0_const : Tendsto
      (fun K : ℕ ↦ transferLProd t N S q ξ ω x (K + 1) 0 0 * auxH t N S q ξ ω (q ^ K * x) +
        transferLProd t N S q ξ ω x (K + 1) 0 1 * auxH t N S q ξ ω (q ^ (K + 1) * x))
      atTop (nhds (auxH t N S q ξ ω (x / q))) :=
    tendsto_const_nhds.congr fun K ↦ by
      simpa using (transferLProd_linear_rel hq0 hq1 hres ht0 x (Nat.succ_pos K)).1.symm
  have hrel1 := (hL₁_succ.mul hH_q).add (hL11.mul hH_q1)
  have hrel1_const : Tendsto
      (fun K : ℕ ↦ transferLProd t N S q ξ ω x (K + 1) 1 0 * auxH t N S q ξ ω (q ^ K * x) +
        transferLProd t N S q ξ ω x (K + 1) 1 1 * auxH t N S q ξ ω (q ^ (K + 1) * x))
      atTop (nhds (auxH t N S q ξ ω x)) :=
    tendsto_const_nhds.congr fun K ↦ by
      simpa using (transferLProd_linear_rel hq0 hq1 hres ht0 x (Nat.succ_pos K)).2.symm
  have heq0 := tendsto_nhds_unique hrel0 hrel0_const
  have heq1 := tendsto_nhds_unique hrel1 hrel1_const
  have hden0 : 1 - γ₀ ≠ 0 := by
    intro h
    have hn : ‖γ₀‖ = 1 := by simpa using congrArg norm (sub_eq_zero.mp h).symm
    linarith
  have hL₀_val : L₀ = (1 - γ₀)⁻¹ * auxH t N S q ξ ω (x / q) := by
    apply mul_left_cancel₀ hden0
    have hmul : (1 - γ₀) * L₀ = auxH t N S q ξ ω (x / q) := by linear_combination heq0
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hden0, one_mul]
  have hL₁_val : L₁ = (1 - γ₀)⁻¹ * auxH t N S q ξ ω x := by
    apply mul_left_cancel₀ hden0
    have hmul : (1 - γ₀) * L₁ = auxH t N S q ξ ω x := by linear_combination heq1
    rw [hmul, ← mul_assoc, mul_inv_cancel₀ hden0, one_mul]
  change Tendsto (fun K i j ↦ transferLProd t N S q ξ ω x K i j) atTop
    (nhds fun i j ↦
      (1 - ω * q ^ S * ξ ^ N)⁻¹ *
        (match i with | 0 => auxH t N S q ξ ω (x / q) | 1 => auxH t N S q ξ ω x) *
        (match j with | 0 => 1 | 1 => -(ω * q ^ S * ξ ^ N)))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  fin_cases i <;> fin_cases j
  · simpa [hL₀_val] using hL₀
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hval01 : -γ₀ * L₀ = (1 - ω * q ^ S * ξ ^ N)⁻¹ * auxH t N S q ξ ω (x / q) *
        -(ω * q ^ S * ξ ^ N) := by
      dsimp only [γ₀]; rw [hL₀_val]; ring
    simpa [← hval01] using hL01
  · simpa [hL₁_val] using hL₁
  · rw [← tendsto_add_atTop_iff_nat 1]
    have hval11 : -γ₀ * L₁ = (1 - ω * q ^ S * ξ ^ N)⁻¹ * auxH t N S q ξ ω x *
        -(ω * q ^ S * ξ ^ N) := by
      dsimp only [γ₀]; rw [hL₁_val]; ring
    simpa [← hval11] using hL11

private lemma transferLPrime_eq_transpose {t : Polynomial ℂ} {N S : ℕ} (hdeg : t.natDegree ≤ N)
    {q ξ ω : ℂ} (hω : ω ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    transferLPrime t N S q ξ ω y =
      Matrix.transpose (transferL (dualTransferPoly t ω N) N S q ξ ω⁻¹ y⁻¹) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, eval_dualTransferPoly_inv hdeg hω hy,
      baxterGammaPrime_def, baxterGamma_def]

private lemma transferLPrimeProd_eq_transpose {t : Polynomial ℂ} {N S : ℕ} (hdeg : t.natDegree ≤ N)
    {q ξ ω : ℂ} (hq0 : q ≠ 0) (hω : ω ≠ 0) {x : ℂ} (hx : x ≠ 0) (K : ℕ) :
    transferLPrimeProd t N S q ξ ω x K =
      Matrix.transpose (transferLProd (dualTransferPoly t ω N) N S q ξ ω⁻¹ x⁻¹ K) := by
  induction K with
  | zero => simp [Matrix.transpose_one]
  | succ k ih =>
    rw [transferLPrimeProd_succ, transferLProd_succ, Matrix.transpose_mul, ih]
    congr 1
    have hne : x / q ^ k ≠ 0 := div_ne_zero hx (pow_ne_zero k hq0)
    rw [transferLPrime_eq_transpose hdeg hω hne]
    congr 2
    field_simp [hq0, hx]

/-- **Eq. (11)**: when $q \ne 0$, $\lVert q \rVert < 1$, $\omega \ne 0$,
$\lVert \omega^{-1} q^S \xi^N \rVert < 1$, $\omega^{-1} q^{S+n} \xi^N \ne 1$ ($n \ge 1$),
`IsTransferMatrix N S q ξ ω t`, and $x \ne 0$, the finite reverse-ordered matrix products
$\prod_{k=K-1}^{0} L'(x / q^k)$ converge entrywise as $K \to \infty$ to
\[
  \frac{1}{1 - \omega^{-1} q^S \xi^N}
  \begin{pmatrix} 1 \\ -\omega^{-1} q^S \xi^N \end{pmatrix} \bigl(H'(q x), H'(x)\bigr).
\] -/
theorem tendsto_transferLPrimeProd {t : Polynomial ℂ} {N S : ℕ} {q ξ ω : ℂ} (hq0 : q ≠ 0)
    (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (hγ₀' : ‖ω⁻¹ * q ^ S * ξ ^ N‖ < 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (ht : IsTransferMatrix N S q ξ ω t) {x : ℂ} (hx : x ≠ 0) :
    Tendsto (transferLPrimeProd t N S q ξ ω x) atTop
      (nhds (Matrix.of fun i j : Fin 2 ↦
        (1 - ω⁻¹ * q ^ S * ξ ^ N)⁻¹ *
          (match i with | 0 => 1 | 1 => -(ω⁻¹ * q ^ S * ξ ^ N)) *
          (match j with | 0 => auxHPrime t N S q ξ ω (q * x) | 1 => auxHPrime t N S q ξ ω x))) := by
  have hdual0 : (dualTransferPoly t ω N).coeff 0 = 1 + ω⁻¹ * q ^ S * ξ ^ N :=
    coeff_zero_dualTransferPoly ht hω
  have hbase := tendsto_transferLProd (t := dualTransferPoly t ω N) (N := N) (S := S)
    (q := q) (ξ := ξ) (ω := ω⁻¹) hq0 hq1 hγ₀' hres' hdual0 x⁻¹
  change Tendsto (fun K i j ↦
      transferLProd (dualTransferPoly t ω N) N S q ξ ω⁻¹ x⁻¹ K i j) atTop
    (nhds fun i j ↦
      (1 - ω⁻¹ * q ^ S * ξ ^ N)⁻¹ *
        (match i with
          | 0 => auxH (dualTransferPoly t ω N) N S q ξ ω⁻¹ (x⁻¹ / q)
          | 1 => auxH (dualTransferPoly t ω N) N S q ξ ω⁻¹ x⁻¹) *
        (match j with | 0 => 1 | 1 => -(ω⁻¹ * q ^ S * ξ ^ N))) at hbase
  have htrans_eq : (fun K i j ↦ transferLPrimeProd t N S q ξ ω x K i j) =
      fun K i j ↦ transferLProd (dualTransferPoly t ω N) N S q ξ ω⁻¹ x⁻¹ K j i := by
    funext K i j
    exact congrFun (congrFun (transferLPrimeProd_eq_transpose
      (isTransferMatrix_iff.mp ht).2.1 hq0 hω hx K) i) j
  change Tendsto (fun K i j ↦ transferLPrimeProd t N S q ξ ω x K i j) atTop
    (nhds fun i j ↦
      (1 - ω⁻¹ * q ^ S * ξ ^ N)⁻¹ *
        (match i with | 0 => 1 | 1 => -(ω⁻¹ * q ^ S * ξ ^ N)) *
        (match j with | 0 => auxHPrime t N S q ξ ω (q * x) | 1 => auxHPrime t N S q ξ ω x))
  rw [htrans_eq, tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  have hentry := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hbase) j)) i
  have hinv_div : x⁻¹ / q = (q * x)⁻¹ := by field_simp [hq0, hx]
  convert hentry using 2
  fin_cases i <;> fin_cases j <;> simp [auxHPrime_def, hinv_div] <;> ring

end Papers.arxiv_2303_17729
