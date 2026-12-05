module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, Péter Koltai,
"Coherent set identification via direct low rank maximum likelihood estimation",
arXiv:2308.07663 (v1), https://arxiv.org/abs/2308.07663.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_07663.Projection
public import Papers.arxiv_2308_07663.WeightedPinsker
public import Papers.arxiv_2308_07663.DBMR
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Frobenius–KL Divergence Bounds and Repaired Coherence Lower Bound

This module formalizes Section 6 (`Theorem 17`, `Remark 18(b, d)`, `Corollary 19`) and Appendix E
($\sum_{i < r} \sigma_i(\widetilde{\Lambda})^2 = \|\widetilde{\Lambda}\|_F^2$) of
`arXiv:2308.07663v1` (*Coherent set identification via direct low rank maximum likelihood
estimation* by Robert M. Polzin, Ilja Klebanov, Nikolas Nüsken, and Péter Koltai) under
standard Lean axioms:

1. **A priori and a posteriori constants**: `kappaPrior`, `kappaPostOne`, `kappaUnweightedOne`,
   `kappaPostTwoEReal`, `kappaUnweightedTwoEReal`, and `kappaPost`, with positivity,
   monotonicity, `1/2`-bounds, and Remark 18(b) comparisons.
2. **Frobenius–KL bounds and zero-gap optimality**: exact decomposition of
   $\|\widetilde{P} - \widetilde{\Lambda}\|_F^2$, bounds in `ℝ≥0∞` and `ℝ`, the empirical KL
   identity for $\hat{\ell}(\widehat{P}, \mathrm{Id}_n) - \hat{\ell}(\lambda, \Gamma)$, Eq. (33)
   chains, and Remark 18(d) zero-gap vanishing when $\lambda \Gamma = \widehat{P}$.
3. **Corollary 19 counterexample, Appendix E identity, and repaired bounds**: $2 \times 2$
   counterexample for arbitrary left stochastic $\lambda$, Appendix E singular-value Frobenius norm
   identity, zero-column-safe `HasDBMRSupport` bridges, and repaired coherence lower bounds for
   DBMR solutions $\Lambda = (\mathrm{dbmrLambda}\,N\,\Gamma) \Gamma$.

## Source correspondence

- `\label{thm:Frob_DBMR_bound}`, `\label{rem:Frob_DBMR_bound}`
  (`bibliography.tex`, lines 1066–1224).
- `\label{cor:relating_objectives}` (`bibliography.tex`, lines 1228–1253).
- Appendix E norm-squared identity (`bibliography.tex`, line 2295).

## Formalization Notes

- In Remark 18(b) (`bibliography.tex`, lines 1190–1204), $\kappa_q^{(2)} \ge \kappa^{(2)}$ holds
  when $\alpha_j \le 1$ for all $j$ (`kappaUnweightedTwoEReal_le_kappaPostTwoEReal`), whereas for
  $\alpha_j > 1$ multiplying by $1 - \alpha_j < 0$ reverses the sign; nonetheless
  `max_kappaUnweighted_le_kappaPost` holds unconditionally.
- In Corollary 19 (`\label{cor:relating_objectives}`, `bibliography.tex`, lines 1228–1253), the
  lower bound on $\mathcal{C}_r(\Lambda)$ is stated for arbitrary left stochastic $\lambda$ and
  hard affiliation $\Gamma$, but its proof uses the Pythagorean identity requiring
  $\lambda = \mathrm{dbmrLambda}\,N\,\Gamma$. It fails for `erratumCor19CountMatrix`,
  `erratumCor19Lam`, and $\Gamma = I_2$ (`counterexample_cor19_relating_objectives`), and holds
  for DBMR solutions (`degreeOfCoherence_dbmr_ge_of_kappaPost`,
  `degreeOfCoherence_dbmr_ge_of_kappaPrior`).
-/

public section

namespace Papers.arxiv_2308_07663

open Function Matrix ProbabilityTheory InformationTheory Real BigOperators
open NNReal ENNReal
open scoped Matrix.Norms.Frobenius

/-! ### 1. A priori and a posteriori constants -/

section Constants

variable {m n : Type*} [Fintype m] [Nonempty m]

/-- A priori Frobenius–KL constant $\kappa^{\mathrm{pr}} = \frac{1}{2} \min_i q_i$. -/
noncomputable def kappaPrior (q : m → ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty q) / 2

theorem kappaPrior_def (q : m → ℝ) :
    kappaPrior q = (Finset.univ.inf' Finset.univ_nonempty q) / 2 := by
  unfold kappaPrior; rfl

/-- Positivity of $\kappa^{\mathrm{pr}}$ for a strictly positive probability distribution $q$. -/
theorem kappaPrior_pos {q : m → ℝ} (hq : IsPosProbDist q) : 0 < kappaPrior q := by
  rw [kappaPrior_def]
  exact half_pos ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hq.pos i)

variable [Fintype n] [Nonempty n]

/-- First a posteriori Frobenius–KL constant
$\kappa_q^{(1)} = \frac{1}{2} \min_j \mathfrak{B}_q(P_{\bullet j} - \Lambda_{\bullet j})$. -/
noncomputable def kappaPostOne (q : m → ℝ) (P Λ : Matrix m n ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty fun j ↦ qBalancedness q (P.col j - Λ.col j)) / 2

theorem kappaPostOne_def (q : m → ℝ) (P Λ : Matrix m n ℝ) :
    kappaPostOne q P Λ =
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ qBalancedness q (P.col j - Λ.col j)) / 2 := by
  unfold kappaPostOne; rfl

/-- Comparison $\kappa^{\mathrm{pr}} \le \kappa_q^{(1)}$ for strictly positive $q$. -/
theorem kappaPrior_le_kappaPostOne {q : m → ℝ} (hq : IsPosProbDist q) (P Λ : Matrix m n ℝ) :
    kappaPrior q ≤ kappaPostOne q P Λ := by
  rw [kappaPrior_def, kappaPostOne_def]
  exact div_le_div_of_nonneg_right
    (Finset.le_inf' _ _ fun j _ ↦ inf_le_qBalancedness hq (P.col j - Λ.col j)) (by positivity)

/-- Strict positivity of $\kappa_q^{(1)}$ for strictly positive $q$. -/
theorem kappaPostOne_pos {q : m → ℝ} (hq : IsPosProbDist q) (P Λ : Matrix m n ℝ) :
    0 < kappaPostOne q P Λ :=
  lt_of_lt_of_le (kappaPrior_pos hq) (kappaPrior_le_kappaPostOne hq P Λ)

/-- Upper bound $\kappa_q^{(1)} \le 1 / 2$ for strictly positive $q$. -/
theorem kappaPostOne_le_half {q : m → ℝ} (hq : IsPosProbDist q) (P Λ : Matrix m n ℝ) :
    kappaPostOne q P Λ ≤ 1 / 2 := by
  obtain ⟨j₀⟩ := ‹Nonempty n›
  rw [kappaPostOne_def]
  exact div_le_div_of_nonneg_right
    ((Finset.inf'_le (fun j ↦ qBalancedness q (P.col j - Λ.col j))
      (Finset.mem_univ j₀)).trans (qBalancedness_le_one hq _)) (by positivity)

/-- Self-evaluation $\kappa_q^{(1)}(P, P) = 1 / 2$. -/
theorem kappaPostOne_self (q : m → ℝ) (P : Matrix m n ℝ) : kappaPostOne q P P = 1 / 2 := by
  simp [kappaPostOne_def]

/-- First unweighted a posteriori constant
$\kappa^{(1)} = \frac{m}{2}(\min_i q_i)\min_j \mathfrak{B}(P_{\bullet j} - \Lambda_{\bullet j})$.
-/
noncomputable def kappaUnweightedOne (q : m → ℝ) (P Λ : Matrix m n ℝ) : ℝ :=
  (Fintype.card m : ℝ) * kappaPrior q *
    (Finset.univ.inf' Finset.univ_nonempty fun j ↦ vecBalancedness (P.col j - Λ.col j))

theorem kappaUnweightedOne_def (q : m → ℝ) (P Λ : Matrix m n ℝ) :
    kappaUnweightedOne q P Λ = (Fintype.card m : ℝ) * kappaPrior q *
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ vecBalancedness (P.col j - Λ.col j)) := by
  unfold kappaUnweightedOne; rfl

/-- Comparison $\kappa^{(1)} \le \kappa_q^{(1)}$ for strictly positive $q$. -/
theorem kappaUnweightedOne_le_kappaPostOne {q : m → ℝ} (hq : IsPosProbDist q)
    (P Λ : Matrix m n ℝ) : kappaUnweightedOne q P Λ ≤ kappaPostOne q P Λ := by
  rw [kappaUnweightedOne_def, kappaPrior_def, kappaPostOne_def]
  have hqmin : 0 < Finset.univ.inf' Finset.univ_nonempty q :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hq.pos i
  rw [show (Fintype.card m : ℝ) * (Finset.univ.inf' Finset.univ_nonempty q / 2) *
      (Finset.univ.inf' Finset.univ_nonempty fun l ↦ vecBalancedness (P.col l - Λ.col l)) =
    ((Fintype.card m : ℝ) * Finset.univ.inf' Finset.univ_nonempty q *
      (Finset.univ.inf' Finset.univ_nonempty fun l ↦
        vecBalancedness (P.col l - Λ.col l))) / 2 by ring]
  refine div_le_div_of_nonneg_right (Finset.le_inf' _ _ fun j _ ↦ ?_) (by positivity)
  exact (mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ j))
    (mul_nonneg (Nat.cast_nonneg _) hqmin.le)).trans
    (card_mul_inf_mul_vecBalancedness_le_qBalancedness hq (P.col j - Λ.col j))

/-- Second a posteriori constant $\kappa_q^{(2)}$ in `EReal`, taking value $\bot$ when any
$\alpha(P_{\bullet j}, \Lambda_{\bullet j}) = \infty$. -/
noncomputable def kappaPostTwoEReal (q : m → ℝ) (P Λ : Matrix m n ℝ) : EReal :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦
    if pinskerAlpha (P.col j) (Λ.col j) = ⊤ then ⊥
    else (((qBalancedness q (P.col j) *
      (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal)) / 2 : ℝ) : EReal)

theorem kappaPostTwoEReal_def (q : m → ℝ) (P Λ : Matrix m n ℝ) :
    kappaPostTwoEReal q P Λ = Finset.univ.inf' Finset.univ_nonempty fun j ↦
      if pinskerAlpha (P.col j) (Λ.col j) = ⊤ then ⊥
      else (((qBalancedness q (P.col j) *
        (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal)) / 2 : ℝ) : EReal) := by
  unfold kappaPostTwoEReal; rfl

/-- Second unweighted a posteriori constant $\kappa^{(2)}$ in `EReal`, taking value $\bot$ when
any $\alpha(P_{\bullet j}, \Lambda_{\bullet j}) = \infty$. -/
noncomputable def kappaUnweightedTwoEReal (q : m → ℝ) (P Λ : Matrix m n ℝ) : EReal :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦
    if pinskerAlpha (P.col j) (Λ.col j) = ⊤ then ⊥
    else ((((Fintype.card m : ℝ) * kappaPrior q * vecBalancedness (P.col j) *
      (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal)) : ℝ) : EReal)

theorem kappaUnweightedTwoEReal_def (q : m → ℝ) (P Λ : Matrix m n ℝ) :
    kappaUnweightedTwoEReal q P Λ = Finset.univ.inf' Finset.univ_nonempty fun j ↦
      if pinskerAlpha (P.col j) (Λ.col j) = ⊤ then ⊥
      else ((((Fintype.card m : ℝ) * kappaPrior q * vecBalancedness (P.col j) *
        (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal)) : ℝ) : EReal) := by
  unfold kappaUnweightedTwoEReal; rfl

/-- Comparison $\kappa^{(2)} \le \kappa_q^{(2)}$ when $\alpha(P_{\bullet j}, \Lambda_{\bullet j})
\le 1$ for every column $j$. -/
theorem kappaUnweightedTwoEReal_le_kappaPostTwoEReal {q : m → ℝ} (hq : IsPosProbDist q)
    (P Λ : Matrix m n ℝ) (hα : ∀ j, pinskerAlpha (P.col j) (Λ.col j) ≤ 1) :
    kappaUnweightedTwoEReal q P Λ ≤ kappaPostTwoEReal q P Λ := by
  rw [kappaUnweightedTwoEReal_def, kappaPostTwoEReal_def]
  refine Finset.le_inf' _ _ fun j _ ↦ ?_
  have hnt : pinskerAlpha (P.col j) (Λ.col j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hα j)
  have h1ma : 0 ≤ 1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hα j))
  refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
  simp only [hnt, ↓reduceIte, EReal.coe_le_coe_iff, kappaPrior_def]
  rw [show (Fintype.card m : ℝ) * (Finset.univ.inf' Finset.univ_nonempty q / 2) *
      vecBalancedness (P.col j) * (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal) =
    ((Fintype.card m : ℝ) * Finset.univ.inf' Finset.univ_nonempty q * vecBalancedness (P.col j)) *
      (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal) / 2 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (card_mul_inf_mul_vecBalancedness_le_qBalancedness hq (P.col j))
      h1ma) (by positivity)

/-- Combined a posteriori constant $\kappa^{\mathrm{post}} =
\max(\kappa_q^{(1)}, \kappa_q^{(2)})$. -/
noncomputable def kappaPost (q : m → ℝ) (P Λ : Matrix m n ℝ) : ℝ :=
  max (kappaPostOne q P Λ) (kappaPostTwoEReal q P Λ).toReal

theorem kappaPost_def (q : m → ℝ) (P Λ : Matrix m n ℝ) :
    kappaPost q P Λ = max (kappaPostOne q P Λ) (kappaPostTwoEReal q P Λ).toReal := by
  unfold kappaPost; rfl

/-- Comparison $\kappa^{\mathrm{pr}} \le \kappa^{\mathrm{post}}$ for strictly positive $q$. -/
theorem kappaPrior_le_kappaPost {q : m → ℝ} (hq : IsPosProbDist q) (P Λ : Matrix m n ℝ) :
    kappaPrior q ≤ kappaPost q P Λ :=
  (kappaPrior_le_kappaPostOne hq P Λ).trans (le_max_left _ _)

/-- Strict positivity of $\kappa^{\mathrm{post}}$ for strictly positive $q$. -/
theorem kappaPost_pos {q : m → ℝ} (hq : IsPosProbDist q) (P Λ : Matrix m n ℝ) :
    0 < kappaPost q P Λ :=
  lt_of_lt_of_le (kappaPrior_pos hq) (kappaPrior_le_kappaPost hq P Λ)

private theorem ereal_toReal_le_of_le_coe {x : EReal} {c : ℝ} (hc : 0 ≤ c) (h : x ≤ (c : EReal)) :
    x.toReal ≤ c := by
  cases x with
  | bot => simpa using hc
  | top => exact absurd (top_le_iff.mp h) (EReal.coe_ne_top c)
  | coe r => simpa using h

/-- Upper bound $\kappa^{\mathrm{post}} \le 1 / 2$ for strictly positive $q$. -/
theorem kappaPost_le_half {q : m → ℝ} (hq : IsPosProbDist q) (P Λ : Matrix m n ℝ) :
    kappaPost q P Λ ≤ 1 / 2 := by
  rw [kappaPost_def]
  refine max_le (kappaPostOne_le_half hq P Λ) (ereal_toReal_le_of_le_coe (by positivity) ?_)
  obtain ⟨j₀⟩ := ‹Nonempty n›
  rw [kappaPostTwoEReal_def]
  refine (Finset.inf'_le _ (Finset.mem_univ j₀)).trans ?_
  by_cases htop : pinskerAlpha (P.col j₀) (Λ.col j₀) = ⊤
  · simp [htop]
  · simp only [htop, ↓reduceIte, EReal.coe_le_coe_iff]
    have hqb := qBalancedness_le_one hq (P.col j₀)
    have hqb_nn := (qBalancedness_pos hq (P.col j₀)).le
    have h1ma : 1 - (pinskerAlpha (P.col j₀) (Λ.col j₀)).toReal ≤ 1 :=
      sub_le_self 1 ENNReal.toReal_nonneg
    nlinarith

/-- Self-evaluation $\kappa^{\mathrm{post}}(P, P) = 1 / 2$ for strictly positive $q$. -/
theorem kappaPost_self {q : m → ℝ} (hq : IsPosProbDist q) (P : Matrix m n ℝ) :
    kappaPost q P P = 1 / 2 :=
  le_antisymm (kappaPost_le_half hq P P) ((kappaPostOne_self q P).symm.trans_le (le_max_left _ _))

/-- Unconditional four-constant bound $\max(\kappa^{(1)}, \kappa^{(2)}) \le
\kappa^{\mathrm{post}}$ for strictly positive $q$. -/
theorem max_kappaUnweighted_le_kappaPost {q : m → ℝ} (hq : IsPosProbDist q) (P Λ : Matrix m n ℝ) :
    max (kappaUnweightedOne q P Λ) (kappaUnweightedTwoEReal q P Λ).toReal ≤ kappaPost q P Λ := by
  refine max_le ((kappaUnweightedOne_le_kappaPostOne hq P Λ).trans (le_max_left _ _)) ?_
  by_cases hα : ∀ j, pinskerAlpha (P.col j) (Λ.col j) ≤ 1
  · have hle := kappaUnweightedTwoEReal_le_kappaPostTwoEReal hq P Λ hα
    have hnn : (0 : EReal) ≤ kappaUnweightedTwoEReal q P Λ := by
      rw [kappaUnweightedTwoEReal_def]
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      have hnt : pinskerAlpha (P.col j) (Λ.col j) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (hα j)
      have h1ma : 0 ≤ 1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal :=
        sub_nonneg.mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hα j))
      simp only [hnt, ↓reduceIte, EReal.coe_nonneg]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (kappaPrior_pos hq).le)
        (vecBalancedness_pos _).le) h1ma
    have hnb : kappaUnweightedTwoEReal q P Λ ≠ ⊥ := fun hb ↦ by
      rw [hb] at hnn; exact absurd hnn (by decide)
    have hnt : kappaPostTwoEReal q P Λ ≠ ⊤ := by
      obtain ⟨j₀⟩ := ‹Nonempty n›
      have hj₀ : pinskerAlpha (P.col j₀) (Λ.col j₀) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (hα j₀)
      have hle_j₀ : kappaPostTwoEReal q P Λ ≤
          (((qBalancedness q (P.col j₀) *
            (1 - (pinskerAlpha (P.col j₀) (Λ.col j₀)).toReal)) / 2 : ℝ) : EReal) := by
        rw [kappaPostTwoEReal_def]
        exact (Finset.inf'_le _ (Finset.mem_univ j₀)).trans (by simp [hj₀])
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle_j₀
    exact (EReal.toReal_le_toReal hle hnb hnt).trans (le_max_right _ _)
  · push Not at hα; obtain ⟨j₀, hj₀⟩ := hα
    have hneg : (kappaUnweightedTwoEReal q P Λ).toReal ≤ 0 := by
      by_cases htop : pinskerAlpha (P.col j₀) (Λ.col j₀) = ⊤
      · have hbot : kappaUnweightedTwoEReal q P Λ = ⊥ :=
          le_bot_iff.mp ((Finset.inf'_le _ (Finset.mem_univ j₀)).trans (by simp [htop]))
        simp [hbot]
      · have hlt : 1 < (pinskerAlpha (P.col j₀) (Λ.col j₀)).toReal := by
          rw [← ENNReal.ofReal_one] at hj₀
          exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) htop).mp hj₀
        have hle0 : kappaUnweightedTwoEReal q P Λ ≤ (0 : EReal) := by
          rw [kappaUnweightedTwoEReal_def]
          refine (Finset.inf'_le _ (Finset.mem_univ j₀)).trans ?_
          simp only [htop, ↓reduceIte, EReal.coe_nonpos]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (kappaPrior_pos hq).le)
              (vecBalancedness_pos _).le) (by linarith)
        exact ereal_toReal_le_of_le_coe le_rfl hle0
    exact hneg.trans (kappaPost_pos hq P Λ).le

end Constants

/-! ### 2. Frobenius–KL bounds and Remark 18(d) zero-gap optimality -/

section FrobeniusKLBounds

variable {m n r : Type*}

/-- Exact columnwise $q$-weighted decomposition of $\|\widetilde{P} - \widetilde{\Lambda}\|_F^2$
for nonnegative $p$ and strictly positive $q$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_sq
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {p : n → ℝ} {q : m → ℝ} (hp : ∀ j, 0 ≤ p j) (hq : ∀ i, 0 < q i) (P Λ : Matrix m n ℝ) :
    ‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2 =
      ∑ j, p j * ∑ i, (P i j - Λ i j) ^ 2 / q i := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sub_apply, rescaledTransitionMatrix_apply]
  rw [show (√(q i))⁻¹ * P i j * √(p j) - (√(q i))⁻¹ * Λ i j * √(p j) =
      (√(q i))⁻¹ * (P i j - Λ i j) * √(p j) by ring,
    mul_pow, mul_pow, inv_pow, Real.sq_sqrt (hq i).le, Real.sq_sqrt (hp j)]
  ring

private theorem two_mul_div_ennreal_two_mul_le {d : ℝ≥0∞} {denom κ : ℝ}
    (hle : 2 * κ ≤ denom) :
    2 * d / ENNReal.ofReal denom ≤ (ENNReal.ofReal κ)⁻¹ * d := by
  calc
    2 * d / ENNReal.ofReal denom = (2 * d) * (ENNReal.ofReal denom)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (2 * d) * (ENNReal.ofReal (2 * κ))⁻¹ :=
      mul_le_mul_right (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hle)) _
    _ = (2 * d) * ((2 : ℝ≥0∞) * ENNReal.ofReal κ)⁻¹ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
    _ = (2 * (2 : ℝ≥0∞)⁻¹) * ((ENNReal.ofReal κ)⁻¹ * d) := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; ring
    _ = (ENNReal.ofReal κ)⁻¹ * d := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Extended a posteriori Frobenius–KL bound with $\kappa^{\mathrm{post}}$ in `ℝ≥0∞`. -/
theorem ofReal_frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPost
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {p : n → ℝ} {q : m → ℝ} {P Λ : Matrix m n ℝ}
    (hp : IsProbDist p) (hq : IsPosProbDist q)
    (hP : IsLeftStochastic P) (hΛ : IsLeftStochastic Λ) :
    ENNReal.ofReal (‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2) ≤
      (ENNReal.ofReal (kappaPost q P Λ))⁻¹ *
        ∑ j, ENNReal.ofReal (p j) * discreteKLDivENNReal (P.col j) (Λ.col j) := by
  set κ := kappaPost q P Λ
  have hκ_pos : 0 < κ := kappaPost_pos hq P Λ
  rw [frobenius_norm_sub_rescaledTransitionMatrix_sq hp.nonneg hq.pos P Λ,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hp.nonneg j)
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hq.pos i).le),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [ENNReal.ofReal_mul (hp.nonneg j),
    show ∑ i, (P i j - Λ i j) ^ 2 / q i = ∑ i, |P.col j i - Λ.col j i| ^ 2 / q i from
      Finset.sum_congr rfl fun i _ ↦ by simp only [Matrix.col_apply, sq_abs],
    mul_left_comm]
  refine mul_le_mul_right ?_ _
  by_cases hbr : κ = kappaPostOne q P Λ
  · have hle : 2 * κ ≤ qBalancedness q (P.col j - Λ.col j) := by
      rw [hbr, kappaPostOne_def]
      have := Finset.inf'_le (fun l ↦ qBalancedness q (P.col l - Λ.col l)) (Finset.mem_univ j)
      linarith
    exact (ofReal_sum_sub_sq_div_le_weighted_l2_pinsker_hoelder
      (hP.col_isProbDist j) (hΛ.col_isProbDist j) hq).trans
      (two_mul_div_ennreal_two_mul_le hle)
  · have hlt : kappaPostOne q P Λ < (kappaPostTwoEReal q P Λ).toReal := by
      rcases le_total (kappaPostOne q P Λ) (kappaPostTwoEReal q P Λ).toReal with hle | hge
      · exact lt_of_le_of_ne hle fun heq ↦ hbr (by simp [κ, kappaPost_def, ← heq])
      · exact absurd (by simp [κ, kappaPost_def, max_eq_left hge]) hbr
    have htwo_eq : κ = (kappaPostTwoEReal q P Λ).toReal := by
      simp [κ, kappaPost_def, max_eq_right hlt.le]
    have htwo_pos : 0 < (kappaPostTwoEReal q P Λ).toReal :=
      (kappaPostOne_pos hq P Λ).trans hlt
    have htwo_nb : kappaPostTwoEReal q P Λ ≠ ⊥ := fun hb ↦ by
      rw [hb, EReal.toReal_bot] at htwo_pos; exact lt_irrefl 0 htwo_pos
    have htwo_nt : kappaPostTwoEReal q P Λ ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.toReal_top] at htwo_pos; exact lt_irrefl 0 htwo_pos
    have hle_term : (κ : EReal) ≤
        if pinskerAlpha (P.col j) (Λ.col j) = ⊤ then ⊥
        else (((qBalancedness q (P.col j) *
          (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal)) / 2 : ℝ) : EReal) := by
      rw [htwo_eq, EReal.coe_toReal htwo_nt htwo_nb, kappaPostTwoEReal_def]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    have hnt_j : pinskerAlpha (P.col j) (Λ.col j) ≠ ⊤ := fun htop ↦ by
      simp only [htop, ↓reduceIte] at hle_term
      exact absurd ((EReal.coe_pos.mpr hκ_pos).trans_le hle_term) (by decide)
    simp only [hnt_j, ↓reduceIte, EReal.coe_le_coe_iff] at hle_term
    have h1ma_pos : 0 < 1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal :=
      (mul_pos_iff_of_pos_left (qBalancedness_pos hq (P.col j))).mp (by linarith)
    have hα_lt : pinskerAlpha (P.col j) (Λ.col j) < 1 := by
      rw [← ENNReal.ofReal_toReal hnt_j, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
    have hle2 : 2 * κ ≤
        qBalancedness q (P.col j) * (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal) := by
      have hlt2 : κ ≤
          qBalancedness q (P.col j) * (1 - (pinskerAlpha (P.col j) (Λ.col j)).toReal) / 2 := by
        simpa only [Matrix.col_def] using hle_term
      linarith
    exact (ofReal_sum_sub_sq_div_le_weighted_l2_pinsker_taylor
      (hP.col_isProbDist j) (hΛ.col_isProbDist j) hq hα_lt).trans
      (two_mul_div_ennreal_two_mul_le hle2)

/-- Extended a priori Frobenius–KL bound with $\kappa^{\mathrm{pr}}$ in `ℝ≥0∞`. -/
theorem ofReal_frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPrior
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {p : n → ℝ} {q : m → ℝ} {P Λ : Matrix m n ℝ}
    (hp : IsProbDist p) (hq : IsPosProbDist q)
    (hP : IsLeftStochastic P) (hΛ : IsLeftStochastic Λ) :
    ENNReal.ofReal (‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2) ≤
      (ENNReal.ofReal (kappaPrior q))⁻¹ *
        ∑ j, ENNReal.ofReal (p j) * discreteKLDivENNReal (P.col j) (Λ.col j) :=
  (ofReal_frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPost hp hq hP hΛ).trans
    (mul_le_mul_left (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal
      (kappaPrior_le_kappaPost hq P Λ))) _)

private theorem emp_col_kl_term_nonneg [Fintype m] [Fintype n] {p : n → ℝ}
    {P Λ : Matrix m n ℝ} (hp : IsProbDist p) (hP : IsLeftStochastic P) (hΛ : IsLeftStochastic Λ)
    (habs : ∀ j, p j ≠ 0 → IsVecAbsCont (P.col j) (Λ.col j)) (j : n) :
    0 ≤ p j * discreteKLDiv (P.col j) (Λ.col j) := by
  by_cases hpj : p j = 0
  · simp [hpj]
  · refine mul_nonneg (hp.nonneg j) (discreteKLDiv_nonneg (hP.col_isProbDist j).nonneg
      (hΛ.col_isProbDist j).nonneg (hP.col_isProbDist j).sum_eq_one
      (hΛ.col_isProbDist j).sum_eq_one fun i hΛ0 ↦ by_contra fun hP0 ↦
        isVecAbsCont_iff.mp (habs j hpj) i hP0 hΛ0)

/-- Real a posteriori Frobenius–KL bound with $\kappa^{\mathrm{post}}$ under columnwise
absolute continuity on the support of $p$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPost
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {p : n → ℝ} {q : m → ℝ} {P Λ : Matrix m n ℝ}
    (hp : IsProbDist p) (hq : IsPosProbDist q) (hP : IsLeftStochastic P) (hΛ : IsLeftStochastic Λ)
    (habs : ∀ j, p j ≠ 0 → IsVecAbsCont (P.col j) (Λ.col j)) :
    ‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2 ≤
      (kappaPost q P Λ)⁻¹ * ∑ j, p j * discreteKLDiv (P.col j) (Λ.col j) := by
  have henn := ofReal_frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPost hp hq hP hΛ
  have hsum_eq : ∑ j, ENNReal.ofReal (p j) * discreteKLDivENNReal (P.col j) (Λ.col j) =
      ENNReal.ofReal (∑ j, p j * discreteKLDiv (P.col j) (Λ.col j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ emp_col_kl_term_nonneg hp hP hΛ habs j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hpj : p j = 0
    · simp [hpj]
    · rw [discreteKLDivENNReal_of_isVecAbsCont (habs j hpj), ← ENNReal.ofReal_mul (hp.nonneg j)]
  have hκ := kappaPost_pos hq P Λ
  rw [hsum_eq, ← ENNReal.ofReal_inv_of_pos hκ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le)] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr hκ.le)
    (Finset.sum_nonneg fun j _ ↦ emp_col_kl_term_nonneg hp hP hΛ habs j))).mp henn

/-- Real a priori Frobenius–KL bound with $\kappa^{\mathrm{pr}}$ under columnwise absolute
continuity on the support of $p$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPrior
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {p : n → ℝ} {q : m → ℝ} {P Λ : Matrix m n ℝ}
    (hp : IsProbDist p) (hq : IsPosProbDist q) (hP : IsLeftStochastic P) (hΛ : IsLeftStochastic Λ)
    (habs : ∀ j, p j ≠ 0 → IsVecAbsCont (P.col j) (Λ.col j)) :
    ‖rescaledTransitionMatrix p q P - rescaledTransitionMatrix p q Λ‖ ^ 2 ≤
      (kappaPrior q)⁻¹ * ∑ j, p j * discreteKLDiv (P.col j) (Λ.col j) :=
  (frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPost hp hq hP hΛ habs).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ (kappaPrior_pos hq) (kappaPrior_le_kappaPost hq P Λ))
      (Finset.sum_nonneg fun j _ ↦ emp_col_kl_term_nonneg hp hP hΛ habs j))

/-- Identity connecting the $p$-weighted columnwise KL divergence to the relaxed DBMR
log-likelihood gap: $\sum_j \hat{p}_j \mathrm{D_{KL}}(\widehat{P}_{\bullet j} \|
(\lambda \Gamma)_{\bullet j}) = S^{-1} (\hat{\ell}(\widehat{P}, \mathrm{Id}_n) -
\hat{\ell}(\lambda, \Gamma))$. -/
theorem sum_empInputDist_mul_discreteKLDiv_eq [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam)
    {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) (hsupp : HasDBMRSupport N lam Γ) :
    ∑ j, empInputDist N j * discreteKLDiv ((empTransitionMatrix N).col j) ((lam * Γ).col j) =
      (sampleSize N)⁻¹ * (dbmrObjectiveReal N (empTransitionMatrix N) 1 -
        dbmrObjectiveReal N lam Γ) := by
  by_cases hn : Nonempty n
  · have hp := hN.isPosProbDist_empInputDist
    have hlog := hsupp.hasLogSupport hN.nonneg hlam.nonneg hΓ.isLeftStochastic
    have hsum : discreteKLDiv (jointDist (empInputDist N) (empTransitionMatrix N))
          (jointDist (empInputDist N) (lam * Γ)) =
        ∑ j, empInputDist N j *
          discreteKLDiv ((empTransitionMatrix N).col j) ((lam * Γ).col j) := by
      rw [discreteKLDiv_def, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [discreteKLDiv_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [jointDist_apply, Matrix.col_apply]
      have hpj : empInputDist N j ≠ 0 := hp.ne_zero j
      by_cases hNij : N i j = 0
      · have hP0 : empTransitionMatrix N i j = 0 := by
          rw [empTransitionMatrix_apply, hNij, zero_div]
        simp only [hP0, zero_mul, ↓reduceIte, mul_zero]
      · have hPij : empTransitionMatrix N i j ≠ 0 :=
          (hasLogSupport_iff.mp (hasLogSupport_empTransitionMatrix hN) i j hNij).ne'
        have hne : empTransitionMatrix N i j * empInputDist N j ≠ 0 := mul_ne_zero hPij hpj
        simp only [hne, hPij, ↓reduceIte, mul_div_mul_right _ _ hpj]
        ring
    rw [← hsum, discreteKLDiv_jointDist_emp hN hlog, one_div,
      dbmrObjectiveReal_empTransitionMatrix_one,
      dbmrObjectiveReal_eq_logLikelihoodReal_of_isHardAffiliation N lam hΓ, logLikelihoodReal_def]
  · rw [not_nonempty_iff] at hn; simp [dbmrObjectiveReal_def]

private theorem hasLogSupport_col_absCont [Fintype m] {N Λ : Matrix m n ℝ}
    (hsupp : HasLogSupport N Λ) (j : n) :
    IsVecAbsCont ((empTransitionMatrix N).col j) (Λ.col j) :=
  isVecAbsCont_iff.mpr fun i hi ↦ by
    simp only [Matrix.col_apply, empTransitionMatrix_apply] at hi
    simp only [Matrix.col_apply]
    exact (hasLogSupport_iff.mp hsupp i j fun hN0 ↦ hi (by simp [hN0])).ne'

/-- A posteriori Frobenius–KL and DBMR-objective chain with $\kappa^{\mathrm{post}}$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_sq_le_dbmr_kappaPost
    [Fintype m] [Fintype n] [Fintype r] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam)
    {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) (hsupp : HasDBMRSupport N lam Γ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam * Γ)‖ ^ 2 ≤
        (kappaPost (empOutputDist N) (empTransitionMatrix N) (lam * Γ))⁻¹ *
          ∑ j, empInputDist N j *
            discreteKLDiv ((empTransitionMatrix N).col j) ((lam * Γ).col j) ∧
      (kappaPost (empOutputDist N) (empTransitionMatrix N) (lam * Γ))⁻¹ *
          ∑ j, empInputDist N j *
            discreteKLDiv ((empTransitionMatrix N).col j) ((lam * Γ).col j) =
        (kappaPost (empOutputDist N) (empTransitionMatrix N) (lam * Γ) * sampleSize N)⁻¹ *
          (dbmrObjectiveReal N (empTransitionMatrix N) 1 - dbmrObjectiveReal N lam Γ) := by
  have hlog := hsupp.hasLogSupport hN.nonneg hlam.nonneg hΓ.isLeftStochastic
  refine ⟨frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPost
    hN.isPosProbDist_empInputDist.isProbDist hN.isPosProbDist_empOutputDist
    hN.isLeftStochastic_empTransitionMatrix (hlam.mul hΓ.isLeftStochastic)
    (fun j _ ↦ hasLogSupport_col_absCont hlog j), ?_⟩
  rw [sum_empInputDist_mul_discreteKLDiv_eq hN hlam hΓ hsupp, mul_inv]; ring

/-- A priori Frobenius–KL and DBMR-objective chain with $\kappa^{\mathrm{pr}}$. -/
theorem frobenius_norm_sub_rescaledTransitionMatrix_sq_le_dbmr_kappaPrior
    [Fintype m] [Fintype n] [Fintype r] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {lam : Matrix m r ℝ} (hlam : IsLeftStochastic lam)
    {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) (hsupp : HasDBMRSupport N lam Γ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam * Γ)‖ ^ 2 ≤
        (kappaPrior (empOutputDist N))⁻¹ *
          ∑ j, empInputDist N j *
            discreteKLDiv ((empTransitionMatrix N).col j) ((lam * Γ).col j) ∧
      (kappaPrior (empOutputDist N))⁻¹ *
          ∑ j, empInputDist N j *
            discreteKLDiv ((empTransitionMatrix N).col j) ((lam * Γ).col j) =
        (kappaPrior (empOutputDist N) * sampleSize N)⁻¹ *
          (dbmrObjectiveReal N (empTransitionMatrix N) 1 - dbmrObjectiveReal N lam Γ) := by
  have hlog := hsupp.hasLogSupport hN.nonneg hlam.nonneg hΓ.isLeftStochastic
  refine ⟨frobenius_norm_sub_rescaledTransitionMatrix_sq_le_kappaPrior
    hN.isPosProbDist_empInputDist.isProbDist hN.isPosProbDist_empOutputDist
    hN.isLeftStochastic_empTransitionMatrix (hlam.mul hΓ.isLeftStochastic)
    (fun j _ ↦ hasLogSupport_col_absCont hlog j), ?_⟩
  rw [sum_empInputDist_mul_discreteKLDiv_eq hN hlam hΓ hsupp, mul_inv]; ring

/-- Zero-gap optimality: when $\lambda \Gamma = \widehat{P}$, both the Frobenius approximation
error $\|\widetilde{P} - \widetilde{\Lambda}\|_F^2$ and the DBMR objective gap vanish. -/
theorem frobenius_norm_sub_and_dbmrObjectiveReal_sub_eq_zero_of_mul_eq
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n]
    {N : Matrix m n ℝ} {lam : Matrix m r ℝ} {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ)
    (heq : lam * Γ = empTransitionMatrix N) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N) -
        rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (lam * Γ)‖ ^ 2 = 0 ∧
      dbmrObjectiveReal N (empTransitionMatrix N) 1 - dbmrObjectiveReal N lam Γ = 0 := by
  rw [heq, sub_self, norm_zero, sq, mul_zero,
    dbmrObjectiveReal_eq_logLikelihoodReal_of_isHardAffiliation N lam hΓ, logLikelihoodReal_def,
    heq, ← dbmrObjectiveReal_empTransitionMatrix_one, sub_self]
  exact ⟨rfl, rfl⟩

end FrobeniusKLBounds

/-! ### 3. Corollary 19 counterexample, Appendix E identity, and repaired bounds -/

section Corollary19AndErratum

variable {m n r : Type*}

/-- Explicit $2 \times 2$ count matrix $N = \begin{pmatrix} 9 & 1 \\ 1 & 9 \end{pmatrix}$ for
the coherence lower-bound counterexample. -/
def erratumCor19CountMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![9, 1; 1, 9]

theorem erratumCor19CountMatrix_def :
    erratumCor19CountMatrix = !![9, 1; 1, 9] := by
  unfold erratumCor19CountMatrix; rfl

/-- Explicit $2 \times 2$ left stochastic matrix
$\lambda = \begin{pmatrix} 7/10 & 3/10 \\ 3/10 & 7/10 \end{pmatrix}$ for the coherence
lower-bound counterexample. -/
noncomputable def erratumCor19Lam : Matrix (Fin 2) (Fin 2) ℝ := !![7 / 10, 3 / 10; 3 / 10, 7 / 10]

theorem erratumCor19Lam_def :
    erratumCor19Lam = !![7 / 10, 3 / 10; 3 / 10, 7 / 10] := by
  unfold erratumCor19Lam; rfl

/-- Counterexample showing that the coherence lower bound fails for arbitrary left stochastic
$\lambda \ne \mathrm{dbmrLambda}\,N\,\Gamma$: even with $\Gamma = I_2$ of full rank,
$(\lambda \Gamma) \hat{p} = \hat{q}$, and `HasDBMRSupport N lam Γ`,
$\mathcal{C}_2(\hat{p}, \lambda \Gamma) = 7/5 < \frac{1}{\kappa^{\mathrm{post}} S}
(\hat{\ell}(\lambda, \Gamma) - \hat{\ell}(\widehat{P}, \mathrm{Id}_2)) +
\|\widetilde{P}\|_F^2$. -/
theorem counterexample_cor19_relating_objectives :
    let N := erratumCor19CountMatrix
    let lam := erratumCor19Lam
    let Γ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P := empTransitionMatrix N
    let p := empInputDist N
    let q := empOutputDist N
    IsPosCountMatrix N ∧ IsLeftStochastic lam ∧ IsHardAffiliation Γ ∧ Γ.rank = 2 ∧
      HasDBMRSupport N lam Γ ∧ (lam * Γ).mulVec p = q ∧
      kappaPost q P (lam * Γ) = 1 / 2 ∧ degreeOfCoherence 2 p (lam * Γ) = 7 / 5 ∧
      ‖rescaledTransitionMatrix p q P‖ ^ 2 = 41 / 25 ∧
      degreeOfCoherence 2 p (lam * Γ) <
        (kappaPost q P (lam * Γ) * sampleSize N)⁻¹ *
          (dbmrObjectiveReal N lam Γ - dbmrObjectiveReal N P 1) +
        ‖rescaledTransitionMatrix p q P‖ ^ 2 := by
  dsimp only
  set N := erratumCor19CountMatrix; set lam := erratumCor19Lam
  set Γ : Matrix (Fin 2) (Fin 2) ℝ := 1; set P := empTransitionMatrix N
  set p := empInputDist N; set q := empOutputDist N
  have hN : IsPosCountMatrix N := by
    rw [isPosCountMatrix_iff]; refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [N, erratumCor19CountMatrix_def]
    · fin_cases i <;> norm_num [rowCount_def, Fin.sum_univ_two, N, erratumCor19CountMatrix_def]
    · fin_cases j <;> norm_num [colCount_def, Fin.sum_univ_two, N, erratumCor19CountMatrix_def]
  have hlam : IsLeftStochastic lam := by
    rw [isLeftStochastic_iff]; refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [lam, erratumCor19Lam_def]
    · fin_cases j <;> norm_num [Fin.sum_univ_two, lam, erratumCor19Lam_def]
  have hΓ : IsHardAffiliation Γ :=
    (show Γ = affiliationOfAssignment (id : Fin 2 → Fin 2) by
      ext k j; simp [Γ, Matrix.one_apply]) ▸ isHardAffiliation_affiliationOfAssignment id
  have hsupp : HasDBMRSupport N lam Γ := hasDBMRSupport_iff.mpr fun i j k _ ↦ by
    fin_cases i <;> fin_cases k <;> norm_num [lam, erratumCor19Lam_def]
  have hp_eq : ∀ j : Fin 2, p j = 1 / 2 := fun j ↦ by
    fin_cases j <;> norm_num [p, empInputDist_apply, colCount_def, sampleSize_def,
      Fin.sum_univ_two, N, erratumCor19CountMatrix_def]
  have hq_eq : ∀ i : Fin 2, q i = 1 / 2 := fun i ↦ by
    fin_cases i <;> norm_num [q, empOutputDist_apply, rowCount_def, sampleSize_def,
      Fin.sum_univ_two, N, erratumCor19CountMatrix_def]
  have hmul_eq : (lam * Γ).mulVec p = q := by
    ext i; fin_cases i <;> simp [Γ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp_eq, hq_eq,
      lam, erratumCor19Lam_def] <;> norm_num
  have hP_eq : P = !![9 / 10, 1 / 10; 1 / 10, 9 / 10] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, empTransitionMatrix_apply,
      colCount_def, Fin.sum_univ_two, N, erratumCor19CountMatrix_def]
  have hresc : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, rescaledTransitionMatrix p q M = M := fun M ↦ by
    have hsqrt : √(1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j; rw [rescaledTransitionMatrix_apply, hp_eq j, hq_eq i,
      mul_right_comm ((√(1 / 2 : ℝ))⁻¹), mul_comm (√(1 / 2 : ℝ))⁻¹, mul_inv_cancel₀ hsqrt, one_mul]
  have hκ : kappaPost q P (lam * Γ) = 1 / 2 := by
    refine le_antisymm (kappaPost_le_half hN.isPosProbDist_empOutputDist P (lam * Γ))
      (le_trans ?_ (le_max_left _ _))
    rw [kappaPostOne_def]
    refine div_le_div_of_nonneg_right (Finset.le_inf' _ _ fun j _ ↦ ?_) (by positivity)
    have hne : P.col j - (lam * Γ).col j ≠ 0 := fun h0 ↦ by
      have h00 := congr_fun h0 0
      fin_cases j <;> simp [hP_eq, Γ, lam, erratumCor19Lam_def] at h00 <;>
        norm_num at h00
    rw [qBalancedness_of_ne_zero q hne,
      one_le_div (qLinfNorm_pos_of_ne_zero hN.isPosProbDist_empOutputDist.pos hne)]
    have hl1 : l1Norm (P.col j - (lam * Γ).col j) = 2 / 5 := by
      rw [l1Norm_def, Fin.sum_univ_two]
      fin_cases j <;> simp [hP_eq, Γ, lam, erratumCor19Lam_def] <;> norm_num
    rw [hl1, qLinfNorm_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [hP_eq, Γ, lam, erratumCor19Lam_def, empOutputDist_apply,
        rowCount_def, sampleSize_def, Fin.sum_univ_two, N, erratumCor19CountMatrix_def,
        Matrix.mul_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num
  have hC2 : degreeOfCoherence 2 p (lam * Γ) = 7 / 5 := by
    have hML : rescaledTransitionMatrix p ((lam * Γ).mulVec p) (lam * Γ) = lam := by
      rw [hmul_eq, hresc, Matrix.mul_one]
    have hσ0 : matrixSingularValues (rescaledTransitionMatrix p ((lam * Γ).mulVec p) (lam * Γ))
        0 = 1 := by
      rw [hmul_eq]; exact matrixSingularValues_rescaledTransitionMatrix_zero
        (hlam.mul hΓ.isLeftStochastic) hN.isPosProbDist_empInputDist.isProbDist hmul_eq
        hN.isPosProbDist_empOutputDist.pos
    have hfrob_lam : ‖rescaledTransitionMatrix p ((lam * Γ).mulVec p) (lam * Γ)‖ ^ 2 =
        29 / 25 := by
      rw [hML, frobenius_norm_sq_eq_sum, Fin.sum_univ_two]
      simp [Fin.sum_univ_two, lam, erratumCor19Lam_def]; norm_num
    have hσ1 : matrixSingularValues (rescaledTransitionMatrix p ((lam * Γ).mulVec p) (lam * Γ))
        1 = 2 / 5 := by
      have hsum := frobenius_norm_sq_eq_sum_sq_matrixSingularValues
        (rescaledTransitionMatrix p ((lam * Γ).mulVec p) (lam * Γ))
      rw [Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_one, hfrob_lam, hσ0] at hsum
      have hsq : (matrixSingularValues (rescaledTransitionMatrix p ((lam * Γ).mulVec p)
          (lam * Γ)) 1) ^ 2 = (2 / 5 : ℝ) ^ 2 := by linarith
      exact (sq_eq_sq₀ (matrixSingularValues_nonneg _ 1) (by norm_num)).mp hsq
    rw [degreeOfCoherence_def, Finset.sum_range_succ, Finset.sum_range_one, hσ0, hσ1]; norm_num
  have hfrob_P : ‖rescaledTransitionMatrix p q P‖ ^ 2 = 41 / 25 := by
    rw [hresc, hP_eq, frobenius_norm_sq_eq_sum, Fin.sum_univ_two]; simp [Fin.sum_univ_two]; norm_num
  have hS : sampleSize N = 20 := by
    norm_num [sampleSize_def, Fin.sum_univ_two, N, erratumCor19CountMatrix_def]
  have hobj_lam : dbmrObjectiveReal N lam Γ = 18 * Real.log (7 / 10) + 2 * Real.log (3 / 10) := by
    simp [dbmrObjectiveReal_def, Fin.sum_univ_two, Γ, N, erratumCor19CountMatrix_def,
      lam, erratumCor19Lam_def]; ring
  have hobj_P : dbmrObjectiveReal N P 1 = 18 * Real.log (9 / 10) + 2 * Real.log (1 / 10) := by
    simp [dbmrObjectiveReal_def, Fin.sum_univ_two, hP_eq, N, erratumCor19CountMatrix_def]; ring
  have hexp_bound : Real.exp (2 / 25 : ℝ) ≤ 25 / 23 := by
    have h1 := Real.add_one_le_exp (-(2 / 25 : ℝ))
    rw [Real.exp_neg] at h1
    have h2 : (23 / 25 : ℝ) ≤ (Real.exp (2 / 25 : ℝ))⁻¹ := by linarith
    calc
      Real.exp (2 / 25 : ℝ) = ((Real.exp (2 / 25 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (23 / 25 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 25 / 23 := by norm_num
  have hlog3_gt : 27 / 25 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num),
      show Real.exp (27 / 25 : ℝ) = Real.exp 1 * Real.exp (2 / 25 : ℝ) by
        rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (2 / 25 : ℝ)]
  have hlog97_le : Real.log (9 / 7) ≤ 260 / 1029 := by
    have hcub := log_one_add_le_cubic (x := (2 / 7 : ℝ)) (by norm_num)
    norm_num at hcub; exact hcub
  have hlt : degreeOfCoherence 2 p (lam * Γ) <
      (kappaPost q P (lam * Γ) * sampleSize N)⁻¹ *
        (dbmrObjectiveReal N lam Γ - dbmrObjectiveReal N P 1) +
      ‖rescaledTransitionMatrix p q P‖ ^ 2 := by
    rw [hC2, hκ, hS, hfrob_P, hobj_lam, hobj_P,
      show 18 * Real.log (7 / 10) + 2 * Real.log (3 / 10) -
          (18 * Real.log (9 / 10) + 2 * Real.log (1 / 10)) =
        2 * (Real.log (3 / 10) - Real.log (1 / 10)) -
          18 * (Real.log (9 / 10) - Real.log (7 / 10)) by ring,
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    norm_num; linarith
  exact ⟨hN, hlam, hΓ, by change (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2; simp,
    hsupp, hmul_eq, hκ, hC2, hfrob_P, hlt⟩

/-- Squared Frobenius norm of the rescaled DBMR matrix as the sum of its $r$ leading squared
singular values. -/
theorem frobenius_norm_sq_rescaledTransitionMatrix_dbmr_eq
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n]
    (N : Matrix m n ℝ) (Γ : Matrix r n ℝ) :
    ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)‖ ^ 2 =
      ∑ i ∈ Finset.range (Fintype.card r),
        (matrixSingularValues
          (rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
            (dbmrLambda N Γ * Γ)) i) ^ 2 :=
  frobenius_norm_sq_eq_sum_range_sq_matrixSingularValues_of_rank_le _
    (rank_rescaledTransitionMatrix_dbmr_le N Γ)

private theorem dbmr_denom_pos [Fintype m] [Fintype n] {N : Matrix m n ℝ} (hN : IsPosCountMatrix N)
    {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) {i : m} {j : n} {k : r}
    (hne : N i j * Γ k j ≠ 0) : 0 < ∑ i', ∑ j', Γ k j' * N i' j' :=
  have hpos : 0 < Γ k j * N i j := by
    rw [mul_comm]; exact (mul_nonneg (hN.nonneg i j) (hΓ_nn k j)).lt_of_ne' hne
  lt_of_lt_of_le hpos (le_trans (Finset.single_le_sum (fun j' _ ↦
    mul_nonneg (hΓ_nn k j') (hN.nonneg i j')) (Finset.mem_univ j))
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      mul_nonneg (hΓ_nn k j') (hN.nonneg i' j')) (Finset.mem_univ i)))

/-- Zero-column-safe DBMR support for `dbmrLambda`: positivity of $\lambda_{ik}$ whenever
$N_{ij} \Gamma_{kj} \ne 0$, without requiring every cluster $k$ to be active. -/
theorem hasDBMRSupport_dbmrLambda_no_row [Fintype m] [Fintype n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) :
    HasDBMRSupport N (dbmrLambda N Γ) Γ := hasDBMRSupport_iff.mpr fun i j k hne ↦ by
  have hpos : 0 < Γ k j * N i j := by
    rw [mul_comm]; exact (mul_nonneg (hN.nonneg i j) (hΓ_nn k j)).lt_of_ne' hne
  rw [dbmrLambda_apply]
  exact div_pos (lt_of_lt_of_le hpos (Finset.single_le_sum
    (fun j' _ ↦ mul_nonneg (hΓ_nn k j') (hN.nonneg i j')) (Finset.mem_univ j)))
    (dbmr_denom_pos hN hΓ_nn hne)

/-- Zero-column-safe DBMR support for `dbmrLambdaStoch`. -/
theorem hasDBMRSupport_dbmrLambdaStoch [Fintype m] [Fintype n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) :
    HasDBMRSupport N (dbmrLambdaStoch N Γ) Γ := hasDBMRSupport_iff.mpr fun i j k hne ↦ by
  rw [dbmrLambdaStoch_apply, ite_eq_right_iff.mpr fun h ↦
    absurd h (dbmr_denom_pos hN hΓ_nn hne).ne']
  exact hasDBMRSupport_iff.mp (hasDBMRSupport_dbmrLambda_no_row hN hΓ_nn) i j k hne

/-- Objective equivalence `dbmrObjectiveReal N (dbmrLambdaStoch N Γ) Γ =
dbmrObjectiveReal N (dbmrLambda N Γ) Γ`. -/
theorem dbmrObjectiveReal_dbmrLambdaStoch [Fintype m] [Fintype n] [Fintype r]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ_nn : ∀ k j, 0 ≤ Γ k j) :
    dbmrObjectiveReal N (dbmrLambdaStoch N Γ) Γ = dbmrObjectiveReal N (dbmrLambda N Γ) Γ := by
  rw [dbmrObjectiveReal_def, dbmrObjectiveReal_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h0 : N i j * Γ k j = 0
  · simp [h0]
  · simp [h0, dbmrLambdaStoch_apply, (dbmr_denom_pos hN hΓ_nn h0).ne']

private theorem degreeOfCoherence_dbmr_ge_of_bound
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq m] [DecidableEq n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ)
    {κ : ℝ} (hbound : ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
        (empTransitionMatrix N) - rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
        (dbmrLambda N Γ * Γ)‖ ^ 2 ≤
      (κ * sampleSize N)⁻¹ *
        (dbmrObjectiveReal N (empTransitionMatrix N) 1 -
          dbmrObjectiveReal N (dbmrLambda N Γ) Γ)) :
    (κ * sampleSize N)⁻¹ *
        (dbmrObjectiveReal N (dbmrLambda N Γ) Γ -
          dbmrObjectiveReal N (empTransitionMatrix N) 1) +
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
        (empTransitionMatrix N)‖ ^ 2 ≤
      degreeOfCoherence (Fintype.card r) (empInputDist N) (dbmrLambda N Γ * Γ) := by
  have hpyth := frobenius_norm_sub_rescaledTransitionMatrix_dbmr_sq hN hΓ
  have hdiff_le : (κ * sampleSize N)⁻¹ *
      (dbmrObjectiveReal N (dbmrLambda N Γ) Γ - dbmrObjectiveReal N (empTransitionMatrix N) 1) +
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (empTransitionMatrix N)‖ ^ 2 ≤
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)‖ ^ 2 := by
    have hneg : (κ * sampleSize N)⁻¹ *
        (dbmrObjectiveReal N (dbmrLambda N Γ) Γ -
          dbmrObjectiveReal N (empTransitionMatrix N) 1) =
        -((κ * sampleSize N)⁻¹ * (dbmrObjectiveReal N (empTransitionMatrix N) 1 -
          dbmrObjectiveReal N (dbmrLambda N Γ) Γ)) := by ring
    linarith
  have hσ_le : ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
      (dbmrLambda N Γ * Γ)‖ ^ 2 ≤
      degreeOfCoherence (Fintype.card r) (empInputDist N) (dbmrLambda N Γ * Γ) := by
    rw [frobenius_norm_sq_rescaledTransitionMatrix_dbmr_eq N Γ,
      ← degreeOfCoherenceWithOutput_eq_degreeOfCoherence (Fintype.card r)
        (dbmrLambda_mul_mulVec_empInputDist hN hΓ), degreeOfCoherenceWithOutput_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h0 := matrixSingularValues_nonneg
      (rescaledTransitionMatrix (empInputDist N) (empOutputDist N) (dbmrLambda N Γ * Γ)) i
    have h1 := matrixSingularValues_rescaledTransitionMatrix_dbmr_le_one hN hΓ i
    nlinarith
  exact hdiff_le.trans hσ_le

/-- Repaired a posteriori coherence lower bound for the optimal DBMR solution
$\Lambda = (\mathrm{dbmrLambda}\,N\,\Gamma) \Gamma$ with $\kappa^{\mathrm{post}}$. -/
theorem degreeOfCoherence_dbmr_ge_of_kappaPost
    [Fintype m] [Fintype n] [Fintype r] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    (kappaPost (empOutputDist N) (empTransitionMatrix N) (dbmrLambda N Γ * Γ) *
        sampleSize N)⁻¹ *
        (dbmrObjectiveReal N (dbmrLambda N Γ) Γ -
          dbmrObjectiveReal N (empTransitionMatrix N) 1) +
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
        (empTransitionMatrix N)‖ ^ 2 ≤
      degreeOfCoherence (Fintype.card r) (empInputDist N) (dbmrLambda N Γ * Γ) := by
  have hchain := frobenius_norm_sub_rescaledTransitionMatrix_sq_le_dbmr_kappaPost hN
    (isLeftStochastic_dbmrLambdaStoch hN hΓ.isLeftStochastic.nonneg) hΓ
    (hasDBMRSupport_dbmrLambdaStoch hN hΓ.isLeftStochastic.nonneg)
  have hbound := hchain.1.trans_eq hchain.2
  rw [dbmrLambdaStoch_mul_eq_dbmrLambda_mul_of_isHardAffiliation hN hΓ,
    dbmrObjectiveReal_dbmrLambdaStoch hN hΓ.isLeftStochastic.nonneg] at hbound
  exact degreeOfCoherence_dbmr_ge_of_bound hN hΓ hbound

/-- Repaired a priori coherence lower bound for the optimal DBMR solution
$\Lambda = (\mathrm{dbmrLambda}\,N\,\Gamma) \Gamma$ with $\kappa^{\mathrm{pr}}$. -/
theorem degreeOfCoherence_dbmr_ge_of_kappaPrior
    [Fintype m] [Fintype n] [Fintype r] [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n]
    {N : Matrix m n ℝ} (hN : IsPosCountMatrix N) {Γ : Matrix r n ℝ} (hΓ : IsHardAffiliation Γ) :
    (kappaPrior (empOutputDist N) * sampleSize N)⁻¹ *
        (dbmrObjectiveReal N (dbmrLambda N Γ) Γ -
          dbmrObjectiveReal N (empTransitionMatrix N) 1) +
      ‖rescaledTransitionMatrix (empInputDist N) (empOutputDist N)
        (empTransitionMatrix N)‖ ^ 2 ≤
      degreeOfCoherence (Fintype.card r) (empInputDist N) (dbmrLambda N Γ * Γ) := by
  have hchain := frobenius_norm_sub_rescaledTransitionMatrix_sq_le_dbmr_kappaPrior hN
    (isLeftStochastic_dbmrLambdaStoch hN hΓ.isLeftStochastic.nonneg) hΓ
    (hasDBMRSupport_dbmrLambdaStoch hN hΓ.isLeftStochastic.nonneg)
  have hbound := hchain.1.trans_eq hchain.2
  rw [dbmrLambdaStoch_mul_eq_dbmrLambda_mul_of_isHardAffiliation hN hΓ,
    dbmrObjectiveReal_dbmrLambdaStoch hN hΓ.isLeftStochastic.nonneg] at hbound
  exact degreeOfCoherence_dbmr_ge_of_bound hN hΓ hbound

end Corollary19AndErratum

end Papers.arxiv_2308_07663
