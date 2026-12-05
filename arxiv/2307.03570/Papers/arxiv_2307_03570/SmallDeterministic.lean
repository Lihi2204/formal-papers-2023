module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Oliu-Barton, "Absorbing games with
   irrational values", arXiv:2307.03570, https://arxiv.org/abs/2307.03570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.AbsorbingGame.LimitValue

import PaperLib.Probability.Control.AbsorbingGame.ShapleySnow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Rationality of Limit Values for Small Deterministic Absorbing Games

This module formalizes Lemma 1 and Theorem 1 from Miquel Oliu-Barton, *Absorbing games with
irrational values* (`arXiv:2307.03570`), under standard Lean axioms:

1. **Lemma 1 (`exists_auxMatrix_submatrix_det_poly` & `auxMatrix_fullSupport_det_poly`)**:
   for every finite nonempty absorbing game $G$ and $\lambda \in (0, 1]$, there exist optimal
   stationary strategies $(x^*, y^*)$ and a square minor of the auxiliary matrix $W_\lambda(z)$
   whose determinant polynomial $P(z)$ vanishes at $z = v_\lambda(G)$ and satisfies
   $\deg P \ge 1$ and $P \ne 0$ (and equals the full determinant when an optimal strategy has
   full support).
2. **Theorem 1 (`rational_deterministic_limitValue_rat`)**: every finite nonempty rational
   deterministic absorbing game $G$ with $\min(|I|, |J|) < 3$ has rational limit value
   $v(G) \in \mathbb{Q}$.
-/

public section

namespace Papers.arxiv_2307_03570

open Convexity Filter Finset Matrix Polynomial PaperLib.ProbabilityTheory Topology

/-! ### 1. Lemma 1: Shapley--Snow Auxiliary Matrix Polynomials -/

/-- **Lemma 1 (Shapley--Snow Submatrix Polynomial for Absorbing Games)**: for any finite nonempty
absorbing game $G$ and discount factor $\lambda \in (0, 1]$, there exist an optimal stationary
strategy pair $(x^*, y^*) \in \Delta_I \times \Delta_J$, an integer
$1 \le r \le \min(|I|, |J|)$, and embeddings $e_I \colon \mathrm{Fin}\,r \hookrightarrow I$,
$e_J \colon \mathrm{Fin}\,r \hookrightarrow J$ containing $\mathrm{supp}(x^*)$ and
$\mathrm{supp}(y^*)$ such that the auxiliary minor polynomial
$P(z) = \det(W_\lambda(z)_{e_I, e_J})$ vanishes at $z = v_\lambda(G)$ and satisfies
$\deg P \ge 1$ and $P \ne 0$. -/
theorem exists_auxMatrix_submatrix_det_poly
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (G : AbsorbingGame I J) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1) :
    ∃ (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) (r : ℕ)
      (eI : Fin r ↪ I) (eJ : Fin r ↪ J),
      G.IsOptimalStationary lam x y ∧
      1 ≤ r ∧ r ≤ min (Fintype.card I) (Fintype.card J) ∧
      (∀ i, 0 < x.weights i → i ∈ Set.range eI) ∧
      (∀ j, 0 < y.weights j → j ∈ Set.range eJ) ∧
      let P : Polynomial ℝ :=
        (Matrix.of fun (a b : Fin r) ↦
          Polynomial.C
            (lam * G.g (eI a) (eJ b) + (1 - lam) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
          Polynomial.C (lam + (1 - lam) * G.q (eI a) (eJ b)) * Polynomial.X).det
      P.eval (G.discountedValue lam) = 0 ∧ 1 ≤ P.natDegree ∧ P ≠ 0 :=
  G.exists_shapleySnow_auxMatrix_submatrix hlam

/-- **Lemma 1 (Full-Support Auxiliary Determinant Polynomial)**: when $I = J$ is finite and
nonempty and every optimal stationary row strategy (or every optimal stationary column strategy)
of $G$ at $\lambda \in (0, 1]$ has full support on $I$, then $\det W_\lambda(v_\lambda(G)) = 0$
and $P(z) = \det W_\lambda(z)$ satisfies $P(v_\lambda(G)) = 0$, $\deg P \ge 1$, and $P \ne 0$. -/
theorem auxMatrix_fullSupport_det_poly
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (G : AbsorbingGame I I) {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 1)
    (hsupp :
      (∀ (x y : StdSimplex ℝ I), G.IsOptimalStationary lam x y → ∀ i, 0 < x.weights i) ∨
      (∀ (x y : StdSimplex ℝ I), G.IsOptimalStationary lam x y → ∀ j, 0 < y.weights j)) :
    (G.auxMatrix lam (G.discountedValue lam)).det = 0 ∧
      let P : Polynomial ℝ :=
        (Matrix.of fun (i j : I) ↦
          Polynomial.C (lam * G.g i j + (1 - lam) * G.q i j * G.w i j) -
            Polynomial.C (lam + (1 - lam) * G.q i j) * Polynomial.X).det
      P.eval (G.discountedValue lam) = 0 ∧ 1 ≤ P.natDegree ∧ P ≠ 0 :=
  G.shapleySnow_auxMatrix_fullSupport hlam hsupp

/-! ### 2. Subsequence extraction along $\lambda_n = 1/(n+1)$ -/

private noncomputable def invSuccSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma invSuccSeq_mem_Ioc (n : ℕ) : invSuccSeq n ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨by unfold invSuccSeq; positivity, ?_⟩
  unfold invSuccSeq
  have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_le_one_of_le₀ hge (by linarith)

private lemma tendsto_invSuccSeq :
    Filter.Tendsto invSuccSeq Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Filter.Eventually.of_forall fun n ↦ (invSuccSeq_mem_Ioc n).1⟩

private lemma exists_constant_minor_subseq
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (G : AbsorbingGame I J) (hsmall : min (Fintype.card I) (Fintype.card J) < 3) :
    ∃ (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J) (φ : ℕ → ℕ),
      1 ≤ r ∧ r < 3 ∧ StrictMono φ ∧ ∀ n : ℕ,
        let lam := invSuccSeq (φ n)
        let P : Polynomial ℝ :=
          (Matrix.of fun (a b : Fin r) ↦
            Polynomial.C (lam * G.g (eI a) (eJ b) +
              (1 - lam) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
            Polynomial.C (lam + (1 - lam) * G.q (eI a) (eJ b)) * Polynomial.X).det
        P.eval (G.discountedValue lam) = 0 ∧ 1 ≤ P.natDegree := by
  have hstep : ∀ n : ℕ, ∃ (r : ℕ) (eI : Fin r ↪ I) (eJ : Fin r ↪ J), 1 ≤ r ∧ r < 3 ∧
      let lam := invSuccSeq n
      let P : Polynomial ℝ :=
        (Matrix.of fun (a b : Fin r) ↦
          Polynomial.C (lam * G.g (eI a) (eJ b) +
            (1 - lam) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
          Polynomial.C (lam + (1 - lam) * G.q (eI a) (eJ b)) * Polynomial.X).det
      P.eval (G.discountedValue lam) = 0 ∧ 1 ≤ P.natDegree := fun n ↦ by
    obtain ⟨_, _, r, eI, eJ, _, hr1, hr_le, _, _, hPeval, hPdeg, _⟩ :=
      G.exists_shapleySnow_auxMatrix_submatrix (invSuccSeq_mem_Ioc n)
    exact ⟨r, eI, eJ, hr1, lt_of_le_of_lt hr_le hsmall, hPeval, hPdeg⟩
  choose rSeq eISeq eJSeq hr1Seq hr3Seq hPSeq using hstep
  let Triple := Σ r : Fin 3, (Fin r ↪ I) × (Fin r ↪ J)
  let seq : ℕ → Triple := fun n ↦ ⟨⟨rSeq n, hr3Seq n⟩, eISeq n, eJSeq n⟩
  obtain ⟨τ, hτ_inf⟩ := Finite.exists_infinite_fiber seq
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hτ_inf))
  obtain ⟨⟨r, hr3⟩, eI, eJ⟩ := τ
  have hr1 : 1 ≤ r := by
    have h0r : rSeq (φ 0) = r := congrArg (fun t : Triple ↦ t.1.1) (hφ_eq 0)
    rw [← h0r]; exact hr1Seq (φ 0)
  refine ⟨r, eI, eJ, φ, hr1, hr3, hφ_mono, fun n ↦ ?_⟩
  have hn : seq (φ n) = ⟨⟨r, hr3⟩, eI, eJ⟩ := hφ_eq n
  have hspec := hPSeq (φ n)
  have hr_eq : rSeq (φ n) = r := congrArg (fun t : Triple ↦ t.1.1) hn
  subst hr_eq; cases hn; exact hspec

/-! ### 3. Bivariate $2 \times 2$ rational minor polynomial and specialization -/

private noncomputable def twoByTwoConstEntry (g q w : Fin 2 → Fin 2 → ℚ) (a b : Fin 2) :
    Polynomial ℚ :=
  Polynomial.X * Polynomial.C (g a b) + (1 - Polynomial.X) * Polynomial.C (q a b * w a b)

private noncomputable def twoByTwoSlopeEntry (q : Fin 2 → Fin 2 → ℚ) (a b : Fin 2) :
    Polynomial ℚ :=
  Polynomial.X + (1 - Polynomial.X) * Polynomial.C (q a b)

private lemma twoByTwoConstEntry_eq_linear (g q w : Fin 2 → Fin 2 → ℚ) (a b : Fin 2) :
    twoByTwoConstEntry g q w a b =
      Polynomial.C (q a b * w a b) + Polynomial.C (g a b - q a b * w a b) * Polynomial.X := by
  unfold twoByTwoConstEntry; simp only [map_sub, map_mul]; ring

private lemma twoByTwoSlopeEntry_eq_linear (q : Fin 2 → Fin 2 → ℚ) (a b : Fin 2) :
    twoByTwoSlopeEntry q a b = Polynomial.C (q a b) + Polynomial.C (1 - q a b) * Polynomial.X := by
  unfold twoByTwoSlopeEntry; simp only [map_sub, map_one]; ring

private lemma coeff_one_linear_mul (a₀ a₁ b₀ b₁ : ℚ) :
    ((Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
      (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X)).coeff 1 = a₀ * b₁ + a₁ * b₀ := by
  have h : (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
      (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) =
      Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X +
        Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 := by
    simp only [map_add, map_mul]; ring
  rw [h]; simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]; norm_num

private noncomputable def twoByTwoCoeff₀ (g q w : Fin 2 → Fin 2 → ℚ) : Polynomial ℚ :=
  twoByTwoConstEntry g q w 0 0 * twoByTwoConstEntry g q w 1 1 -
    twoByTwoConstEntry g q w 0 1 * twoByTwoConstEntry g q w 1 0

private noncomputable def twoByTwoCoeff₁ (g q w : Fin 2 → Fin 2 → ℚ) : Polynomial ℚ :=
  -(twoByTwoConstEntry g q w 0 0 * twoByTwoSlopeEntry q 1 1 +
      twoByTwoSlopeEntry q 0 0 * twoByTwoConstEntry g q w 1 1 -
      twoByTwoConstEntry g q w 0 1 * twoByTwoSlopeEntry q 1 0 -
      twoByTwoSlopeEntry q 0 1 * twoByTwoConstEntry g q w 1 0)

private noncomputable def twoByTwoCoeff₂ (q : Fin 2 → Fin 2 → ℚ) : Polynomial ℚ :=
  twoByTwoSlopeEntry q 0 0 * twoByTwoSlopeEntry q 1 1 -
    twoByTwoSlopeEntry q 0 1 * twoByTwoSlopeEntry q 1 0

private lemma twoByTwoCoeff₀_coeff_one (g q w : Fin 2 → Fin 2 → ℚ) :
    (twoByTwoCoeff₀ g q w).coeff 1 =
      (q 0 0 * w 0 0 * (g 1 1 - q 1 1 * w 1 1) + (g 0 0 - q 0 0 * w 0 0) * (q 1 1 * w 1 1)) -
        (q 0 1 * w 0 1 * (g 1 0 - q 1 0 * w 1 0) + (g 0 1 - q 0 1 * w 0 1) * (q 1 0 * w 1 0)) := by
  unfold twoByTwoCoeff₀
  simp only [twoByTwoConstEntry_eq_linear, Polynomial.coeff_sub, coeff_one_linear_mul]

private lemma twoByTwoCoeff₁_coeff_one (g q w : Fin 2 → Fin 2 → ℚ) :
    (twoByTwoCoeff₁ g q w).coeff 1 =
      -((q 0 0 * w 0 0 * (1 - q 1 1) + (g 0 0 - q 0 0 * w 0 0) * q 1 1) +
        (q 0 0 * (g 1 1 - q 1 1 * w 1 1) + (1 - q 0 0) * (q 1 1 * w 1 1)) -
        (q 0 1 * w 0 1 * (1 - q 1 0) + (g 0 1 - q 0 1 * w 0 1) * q 1 0) -
        (q 0 1 * (g 1 0 - q 1 0 * w 1 0) + (1 - q 0 1) * (q 1 0 * w 1 0))) := by
  unfold twoByTwoCoeff₁
  simp only [twoByTwoConstEntry_eq_linear, twoByTwoSlopeEntry_eq_linear, Polynomial.coeff_neg,
    Polynomial.coeff_sub, Polynomial.coeff_add, coeff_one_linear_mul]

private lemma twoByTwoCoeff₂_coeff_one (q : Fin 2 → Fin 2 → ℚ) :
    (twoByTwoCoeff₂ q).coeff 1 =
      (q 0 0 * (1 - q 1 1) + (1 - q 0 0) * q 1 1) -
        (q 0 1 * (1 - q 1 0) + (1 - q 0 1) * q 1 0) := by
  unfold twoByTwoCoeff₂
  simp only [twoByTwoSlopeEntry_eq_linear, Polynomial.coeff_sub, coeff_one_linear_mul]

private lemma twoByTwoMinorPoly_eval_eq (g q w : Fin 2 → Fin 2 → ℚ) (lam z : ℝ) :
    ((Matrix.of fun (a b : Fin 2) ↦
        Polynomial.C (lam * (g a b : ℝ) + (1 - lam) * (q a b : ℝ) * (w a b : ℝ)) -
        Polynomial.C (lam + (1 - lam) * (q a b : ℝ)) * Polynomial.X).det).eval z =
      ((twoByTwoCoeff₀ g q w).map (algebraMap ℚ ℝ)).eval lam +
        ((twoByTwoCoeff₁ g q w).map (algebraMap ℚ ℝ)).eval lam * z +
        ((twoByTwoCoeff₂ q).map (algebraMap ℚ ℝ)).eval lam * z ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, twoByTwoCoeff₀, twoByTwoCoeff₁, twoByTwoCoeff₂, Polynomial.map_neg,
    Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_neg,
    Polynomial.eval_add]
  have hconst : ∀ a b : Fin 2,
      ((twoByTwoConstEntry g q w a b).map (algebraMap ℚ ℝ)).eval lam =
        lam * (g a b : ℝ) + (1 - lam) * (q a b : ℝ) * (w a b : ℝ) := fun a b ↦ by
    simp [twoByTwoConstEntry]; ring
  have hslope : ∀ a b : Fin 2,
      ((twoByTwoSlopeEntry q a b).map (algebraMap ℚ ℝ)).eval lam =
        lam + (1 - lam) * (q a b : ℝ) := fun a b ↦ by
    simp [twoByTwoSlopeEntry]
  rw [hconst 0 0, hconst 1 1, hconst 0 1, hconst 1 0,
    hslope 0 0, hslope 1 1, hslope 0 1, hslope 1 0]
  ring

private lemma exists_specialized_rat_poly_twoByTwo (g q w : Fin 2 → Fin 2 → ℚ)
    (lamSeqSub vSeqSub : ℕ → ℝ) (v : ℝ)
    (hlam_ne : ∀ n, lamSeqSub n ≠ 0)
    (hlam_tendsto : Filter.Tendsto lamSeqSub Filter.atTop (nhds 0))
    (hv_tendsto : Filter.Tendsto vSeqSub Filter.atTop (nhds v))
    (hne : twoByTwoCoeff₀ g q w ≠ 0 ∨ twoByTwoCoeff₁ g q w ≠ 0 ∨ twoByTwoCoeff₂ q ≠ 0)
    (hvanish : ∀ n : ℕ,
      ((twoByTwoCoeff₀ g q w).map (algebraMap ℚ ℝ)).eval (lamSeqSub n) +
        ((twoByTwoCoeff₁ g q w).map (algebraMap ℚ ℝ)).eval (lamSeqSub n) * (vSeqSub n) +
        ((twoByTwoCoeff₂ q).map (algebraMap ℚ ℝ)).eval (lamSeqSub n) * (vSeqSub n) ^ 2 = 0) :
    ∃ (d : ℕ) (R : Polynomial ℚ) (Q₀ Q₁ Q₂ : Polynomial ℚ),
      R ≠ 0 ∧ (∀ m : ℕ, R.coeff (m + 3) = 0) ∧ Polynomial.aeval v R = 0 ∧
      (∀ p ∈ ({twoByTwoCoeff₀ g q w, twoByTwoCoeff₁ g q w, twoByTwoCoeff₂ q} :
        Finset (Polynomial ℚ)), p ≠ 0 → d ≤ p.rootMultiplicity 0) ∧
      Polynomial.X ^ d * Q₀ = twoByTwoCoeff₀ g q w ∧
      Polynomial.X ^ d * Q₁ = twoByTwoCoeff₁ g q w ∧
      Polynomial.X ^ d * Q₂ = twoByTwoCoeff₂ q ∧
      R.coeff 0 = Q₀.eval 0 ∧ R.coeff 1 = Q₁.eval 0 ∧ R.coeff 2 = Q₂.eval 0 := by
  classical
  let S : Finset (Polynomial ℚ) :=
    ({twoByTwoCoeff₀ g q w, twoByTwoCoeff₁ g q w, twoByTwoCoeff₂ q} : Finset _).filter (· ≠ 0)
  have hS_ne : S.Nonempty := by
    rcases hne with h0 | h1 | h2
    · exact ⟨twoByTwoCoeff₀ g q w, Finset.mem_filter.mpr ⟨by simp, h0⟩⟩
    · exact ⟨twoByTwoCoeff₁ g q w, Finset.mem_filter.mpr ⟨by simp, h1⟩⟩
    · exact ⟨twoByTwoCoeff₂ q, Finset.mem_filter.mpr ⟨by simp, h2⟩⟩
  let d : ℕ := S.inf' hS_ne fun p ↦ p.rootMultiplicity 0
  have hd_le : ∀ p ∈ ({twoByTwoCoeff₀ g q w, twoByTwoCoeff₁ g q w, twoByTwoCoeff₂ q} :
      Finset (Polynomial ℚ)), p ≠ 0 → d ≤ p.rootMultiplicity 0 := fun p hp hp0 ↦
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hp, hp0⟩)
  have hd_dvd : ∀ p ∈ ({twoByTwoCoeff₀ g q w, twoByTwoCoeff₁ g q w, twoByTwoCoeff₂ q} :
      Finset (Polynomial ℚ)), (Polynomial.X : Polynomial ℚ) ^ d ∣ p := fun p hp ↦ by
    by_cases hp0 : p = 0
    · simp [hp0]
    · simpa using (Polynomial.le_rootMultiplicity_iff hp0).mp (hd_le p hp hp0)
  let Q₀ : Polynomial ℚ := twoByTwoCoeff₀ g q w / Polynomial.X ^ d
  let Q₁ : Polynomial ℚ := twoByTwoCoeff₁ g q w / Polynomial.X ^ d
  let Q₂ : Polynomial ℚ := twoByTwoCoeff₂ q / Polynomial.X ^ d
  have hQ₀ : Polynomial.X ^ d * Q₀ = twoByTwoCoeff₀ g q w :=
    EuclideanDomain.mul_div_cancel' (pow_ne_zero d Polynomial.X_ne_zero) (hd_dvd _ (by simp))
  have hQ₁ : Polynomial.X ^ d * Q₁ = twoByTwoCoeff₁ g q w :=
    EuclideanDomain.mul_div_cancel' (pow_ne_zero d Polynomial.X_ne_zero) (hd_dvd _ (by simp))
  have hQ₂ : Polynomial.X ^ d * Q₂ = twoByTwoCoeff₂ q :=
    EuclideanDomain.mul_div_cancel' (pow_ne_zero d Polynomial.X_ne_zero) (hd_dvd _ (by simp))
  let R : Polynomial ℚ :=
    Polynomial.C (Q₀.eval 0) + Polynomial.C (Q₁.eval 0) * Polynomial.X +
      Polynomial.C (Q₂.eval 0) * Polynomial.X ^ 2
  have hR_coeffs : R.coeff 0 = Q₀.eval 0 ∧ R.coeff 1 = Q₁.eval 0 ∧ R.coeff 2 = Q₂.eval 0 :=
    ⟨by simp [R], by simp [R], by simp [R, Polynomial.coeff_X_pow]⟩
  have hR_ne : R ≠ 0 := by
    obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne fun p ↦ p.rootMultiplicity 0
    obtain ⟨hp₀_in, hp₀_ne⟩ := Finset.mem_filter.mp hp₀_mem
    have hnot_succ : ¬ (Polynomial.X : Polynomial ℚ) ^ (d + 1) ∣ p₀ := by
      intro hdvd
      have hle : d + 1 ≤ p₀.rootMultiplicity 0 :=
        (Polynomial.le_rootMultiplicity_iff hp₀_ne).mpr (by simpa using hdvd)
      change d = p₀.rootMultiplicity 0 at hp₀_eq
      omega
    have hnot_x : ∀ Q : Polynomial ℚ, Polynomial.X ^ d * Q = p₀ → Q.eval 0 ≠ 0 := by
      intro Q hQ hev
      apply hnot_succ
      obtain ⟨q', hq'⟩ :=
        Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hev)
      exact ⟨q', by rw [← hQ, hq', pow_succ, mul_assoc]⟩
    intro hR0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₀_in
    rcases hp₀_in with rfl | rfl | rfl
    · exact hnot_x Q₀ hQ₀ (by rw [← hR_coeffs.1, hR0, Polynomial.coeff_zero])
    · exact hnot_x Q₁ hQ₁ (by rw [← hR_coeffs.2.1, hR0, Polynomial.coeff_zero])
    · exact hnot_x Q₂ hQ₂ (by rw [← hR_coeffs.2.2, hR0, Polynomial.coeff_zero])
  have hvanish_Q : ∀ n : ℕ, (Q₀.map (algebraMap ℚ ℝ)).eval (lamSeqSub n) +
      (Q₁.map (algebraMap ℚ ℝ)).eval (lamSeqSub n) * (vSeqSub n) +
      (Q₂.map (algebraMap ℚ ℝ)).eval (lamSeqSub n) * (vSeqSub n) ^ 2 = 0 := fun n ↦ by
    have h0 := hvanish n; rw [← hQ₀, ← hQ₁, ← hQ₂] at h0
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X] at h0
    have hfac : lamSeqSub n ^ d * ((Q₀.map (algebraMap ℚ ℝ)).eval (lamSeqSub n) +
        (Q₁.map (algebraMap ℚ ℝ)).eval (lamSeqSub n) * (vSeqSub n) +
        (Q₂.map (algebraMap ℚ ℝ)).eval (lamSeqSub n) * (vSeqSub n) ^ 2) = 0 := by
      linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero d (hlam_ne n))
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (Q₀.map (algebraMap ℚ ℝ)).eval p.1 + (Q₁.map (algebraMap ℚ ℝ)).eval p.1 * p.2 +
        (Q₂.map (algebraMap ℚ ℝ)).eval p.1 * p.2 ^ 2) :=
    (((Q₀.map (algebraMap ℚ ℝ)).continuous.comp (continuous_fst (X := ℝ) (Y := ℝ))).add
      (((Q₁.map (algebraMap ℚ ℝ)).continuous.comp
        (continuous_fst (X := ℝ) (Y := ℝ))).mul continuous_snd)).add
      (((Q₂.map (algebraMap ℚ ℝ)).continuous.comp
        (continuous_fst (X := ℝ) (Y := ℝ))).mul (continuous_snd.pow 2))
  have hlim0 : (Q₀.map (algebraMap ℚ ℝ)).eval 0 + (Q₁.map (algebraMap ℚ ℝ)).eval 0 * v +
      (Q₂.map (algebraMap ℚ ℝ)).eval 0 * v ^ 2 = 0 :=
    tendsto_nhds_unique ((hcont.tendsto (0, v)).comp (hlam_tendsto.prodMk_nhds hv_tendsto))
      (tendsto_const_nhds.congr fun n ↦ (hvanish_Q n).symm)
  have haeval_v : Polynomial.aeval v R = 0 := by
    simpa [R, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.eval_map,
      Polynomial.coeff_zero_eq_eval_zero] using hlim0
  exact ⟨d, R, Q₀, Q₁, Q₂, hR_ne, fun m ↦ by simp [R], haeval_v, hd_le, hQ₀, hQ₁, hQ₂,
    hR_coeffs.1, hR_coeffs.2.1, hR_coeffs.2.2⟩

/-! ### 4. Rationality of real roots across all 16 deterministic $2 \times 2$ patterns -/

private lemma rat_of_coeff_two_eq_zero {R : Polynomial ℚ} {v : ℝ}
    (hR_ne : R ≠ 0) (hR_deg : ∀ m : ℕ, R.coeff (m + 3) = 0)
    (hR2 : R.coeff 2 = 0) (hv : Polynomial.aeval v R = 0) :
    v ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X := by
    ext n; rcases n with _ | _ | _ | m <;> simp [hR2, hR_deg]
  have hR1_ne : R.coeff 1 ≠ 0 := by
    intro h1
    have hR0 : R.coeff 0 = 0 := by
      have hv0 := hv; rw [hR_eq, h1] at hv0
      simp only [map_zero, zero_mul, add_zero, Polynomial.aeval_C] at hv0
      exact (algebraMap ℚ ℝ).injective (hv0.trans (map_zero _).symm)
    apply hR_ne; rw [hR_eq, hR0, h1]; simp
  have hv_lin : (R.coeff 0 : ℝ) + (R.coeff 1 : ℝ) * v = 0 := by
    have hv0 := hv; rw [hR_eq] at hv0; simpa [Polynomial.aeval_C, Polynomial.aeval_X] using hv0
  refine ⟨-R.coeff 0 / R.coeff 1, ?_⟩
  push_cast; rw [div_eq_iff (Rat.cast_ne_zero.mpr hR1_ne)]; linarith

private lemma rat_of_quad_split {R : Polynomial ℚ} {v : ℝ}
    (hR_deg : ∀ m : ℕ, R.coeff (m + 3) = 0) (hv : Polynomial.aeval v R = 0)
    (hsplit : ∃ (s a b : ℚ), s ≠ 0 ∧
      R.coeff 0 = s * (a * b) ∧ R.coeff 1 = s * (-(a + b)) ∧ R.coeff 2 = s) :
    v ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨s, a, b, hs, hc0, hc1, hc2⟩ := hsplit
  have hR_eq : R = Polynomial.C (R.coeff 0) + Polynomial.C (R.coeff 1) * Polynomial.X +
      Polynomial.C (R.coeff 2) * Polynomial.X ^ 2 := by
    ext n; rcases n with _ | _ | _ | m <;> simp [Polynomial.coeff_X_pow, hR_deg]
  have hv_quad : (s : ℝ) * (((a : ℝ) - v) * ((b : ℝ) - v)) = 0 := by
    have hv0 := hv; rw [hR_eq, hc0, hc1, hc2] at hv0
    simp only [map_add, map_mul, map_neg, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] at hv0
    change (s : ℝ) * ((a : ℝ) * (b : ℝ)) + (s : ℝ) * -((a : ℝ) + (b : ℝ)) * v +
      (s : ℝ) * v ^ 2 = 0 at hv0
    linear_combination hv0
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hv_quad).resolve_left (Rat.cast_ne_zero.mpr hs)) with
    ha | hb
  · exact ⟨a, by linarith⟩
  · exact ⟨b, by linarith⟩

private lemma twoByTwo_root_rat (g q w : Fin 2 → Fin 2 → ℚ)
    (hq : ∀ a b : Fin 2, q a b = 0 ∨ q a b = 1)
    {d : ℕ} {R : Polynomial ℚ} {Q₀ Q₁ Q₂ : Polynomial ℚ} {v : ℝ}
    (hR_ne : R ≠ 0) (hR_deg : ∀ m : ℕ, R.coeff (m + 3) = 0) (hv : Polynomial.aeval v R = 0)
    (hd_le : ∀ p ∈ ({twoByTwoCoeff₀ g q w, twoByTwoCoeff₁ g q w, twoByTwoCoeff₂ q} :
      Finset (Polynomial ℚ)), p ≠ 0 → d ≤ p.rootMultiplicity 0)
    (hQ₀ : Polynomial.X ^ d * Q₀ = twoByTwoCoeff₀ g q w)
    (hQ₁ : Polynomial.X ^ d * Q₁ = twoByTwoCoeff₁ g q w)
    (hQ₂ : Polynomial.X ^ d * Q₂ = twoByTwoCoeff₂ q)
    (hr0 : R.coeff 0 = Q₀.eval 0) (hr1 : R.coeff 1 = Q₁.eval 0) (hr2 : R.coeff 2 = Q₂.eval 0) :
    v ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hd0_of_p2 : (twoByTwoCoeff₂ q).eval 0 ≠ 0 → d = 0 := fun hp2 ↦ by
    have hp2_ne : twoByTwoCoeff₂ q ≠ 0 := fun h0 ↦ hp2 (by simp [h0])
    have hle := hd_le _ (by simp) hp2_ne
    have hrm := Polynomial.rootMultiplicity_eq_zero hp2
    omega
  have hR_d0 : d = 0 → R.coeff 0 = (twoByTwoCoeff₀ g q w).eval 0 ∧
      R.coeff 1 = (twoByTwoCoeff₁ g q w).eval 0 ∧ R.coeff 2 = (twoByTwoCoeff₂ q).eval 0 :=
    fun hd0 ↦ ⟨by rw [hr0, ← hQ₀, hd0]; simp, by rw [hr1, ← hQ₁, hd0]; simp,
      by rw [hr2, ← hQ₂, hd0]; simp⟩
  have hd1_of_zero : (twoByTwoCoeff₀ g q w).eval 0 = 0 → (twoByTwoCoeff₁ g q w).eval 0 = 0 →
      (twoByTwoCoeff₂ q).eval 0 = 0 → (twoByTwoCoeff₂ q).coeff 1 ≠ 0 → d = 1 := by
    intro h0 h1 h2 hc1
    have hge1 : 1 ≤ d := by
      by_contra hd0; obtain ⟨c0, c1, c2⟩ := hR_d0 (by omega)
      apply hR_ne; ext k; rcases k with _ | _ | _ | m <;> simp [c0, c1, c2, h0, h1, h2, hR_deg]
    have hle1 : d ≤ 1 := by
      have hp2_ne : twoByTwoCoeff₂ q ≠ 0 := fun h0p ↦ by simp [h0p] at hc1
      have hle := hd_le _ (by simp) hp2_ne
      have hnot_dvd : ¬ (Polynomial.X - Polynomial.C (0 : ℚ)) ^ 2 ∣ twoByTwoCoeff₂ q := by
        simp only [map_zero, sub_zero]; rintro ⟨f, hf⟩
        have hc := congr_arg (fun p : Polynomial ℚ ↦ p.coeff 1) hf
        rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero] at hc
        exact hc1 hc
      have hlt2 : (twoByTwoCoeff₂ q).rootMultiplicity 0 < 2 := by
        by_contra hge2; push Not at hge2
        exact hnot_dvd ((Polynomial.le_rootMultiplicity_iff hp2_ne).mp hge2)
      omega
    omega
  have hR_d1 : d = 1 → R.coeff 0 = (twoByTwoCoeff₀ g q w).coeff 1 ∧
      R.coeff 1 = (twoByTwoCoeff₁ g q w).coeff 1 ∧ R.coeff 2 = (twoByTwoCoeff₂ q).coeff 1 :=
    fun hd1 ↦ ⟨by
        have hc := congr_arg (fun p : Polynomial ℚ ↦ p.coeff 1) hQ₀
        rwa [hd1, pow_one, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, ← hr0] at hc,
      by
        have hc := congr_arg (fun p : Polynomial ℚ ↦ p.coeff 1) hQ₁
        rwa [hd1, pow_one, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, ← hr1] at hc,
      by
        have hc := congr_arg (fun p : Polynomial ℚ ↦ p.coeff 1) hQ₂
        rwa [hd1, pow_one, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, ← hr2] at hc⟩
  have hcase_p2_zero : twoByTwoCoeff₂ q = 0 → v ∈ Set.range ((↑) : ℚ → ℝ) := fun hp2 ↦ by
    refine rat_of_coeff_two_eq_zero hR_ne hR_deg ?_ hv
    have h2 := hQ₂; rw [hp2, mul_eq_zero] at h2
    rcases h2 with hpow | hQ20
    · exact False.elim (pow_ne_zero d Polynomial.X_ne_zero hpow)
    · rw [hr2, hQ20, Polynomial.eval_zero]
  have hcase_d0_diag : (twoByTwoCoeff₂ q).eval 0 ≠ 0 →
      (twoByTwoCoeff₀ g q w).eval 0 = w 0 0 * w 1 1 →
      (twoByTwoCoeff₁ g q w).eval 0 = -(w 0 0 + w 1 1) →
      (twoByTwoCoeff₂ q).eval 0 = 1 → v ∈ Set.range ((↑) : ℚ → ℝ) := by
    intro hp2 hc0 hc1 hc2; obtain ⟨c0, c1, c2⟩ := hR_d0 (hd0_of_p2 hp2)
    exact rat_of_quad_split hR_deg hv
      ⟨1, w 0 0, w 1 1, one_ne_zero, by simp [c0, hc0], by simp [c1, hc1], by simp [c2, hc2]⟩
  have hcase_d0_anti : (twoByTwoCoeff₂ q).eval 0 ≠ 0 →
      (twoByTwoCoeff₀ g q w).eval 0 = -(w 0 1 * w 1 0) →
      (twoByTwoCoeff₁ g q w).eval 0 = w 0 1 + w 1 0 →
      (twoByTwoCoeff₂ q).eval 0 = -1 → v ∈ Set.range ((↑) : ℚ → ℝ) := by
    intro hp2 hc0 hc1 hc2; obtain ⟨c0, c1, c2⟩ := hR_d0 (hd0_of_p2 hp2)
    refine rat_of_quad_split hR_deg hv
      ⟨-1, w 0 1, w 1 0, by norm_num, by simp [c0, hc0], ?_, by simp [c2, hc2]⟩
    rw [c1, hc1]; ring
  have hcase_d1 : ∀ (s a b : ℚ), s ≠ 0 →
      (twoByTwoCoeff₀ g q w).eval 0 = 0 → (twoByTwoCoeff₁ g q w).eval 0 = 0 →
      (twoByTwoCoeff₂ q).eval 0 = 0 → (twoByTwoCoeff₀ g q w).coeff 1 = s * (a * b) →
      (twoByTwoCoeff₁ g q w).coeff 1 = s * (-(a + b)) →
      (twoByTwoCoeff₂ q).coeff 1 = s → v ∈ Set.range ((↑) : ℚ → ℝ) := by
    intro s a b hs h0 h1 h2 hc0 hc1 hc2
    obtain ⟨c0, c1, c2⟩ := hR_d1 (hd1_of_zero h0 h1 h2 (hc2 ▸ hs))
    exact rat_of_quad_split hR_deg hv ⟨s, a, b, hs, c0.trans hc0, c1.trans hc1, c2.trans hc2⟩
  rcases hq 0 0 with h00 | h00 <;> rcases hq 0 1 with h01 | h01 <;>
    rcases hq 1 0 with h10 | h10 <;> rcases hq 1 1 with h11 | h11
  · exact hcase_p2_zero (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d1 1 (g 0 0) (w 1 1) one_ne_zero
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *]) (by simp [twoByTwoCoeff₀_coeff_one, *])
      (by simp [twoByTwoCoeff₁_coeff_one, *]) (by simp [twoByTwoCoeff₂_coeff_one, *])
  · exact hcase_d1 (-1) (g 0 1) (w 1 0) (by norm_num)
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *]) (by simp [twoByTwoCoeff₀_coeff_one, *])
      (by simp [twoByTwoCoeff₁_coeff_one, *]; ring) (by simp [twoByTwoCoeff₂_coeff_one, *])
  · exact hcase_p2_zero (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d1 (-1) (w 0 1) (g 1 0) (by norm_num)
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *]) (by simp [twoByTwoCoeff₀_coeff_one, *])
      (by simp [twoByTwoCoeff₁_coeff_one, *]; ring) (by simp [twoByTwoCoeff₂_coeff_one, *])
  · exact hcase_p2_zero (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d0_anti (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *]; ring)
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d0_anti (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *]; ring)
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d1 1 (w 0 0) (g 1 1) one_ne_zero
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *]) (by simp [twoByTwoCoeff₀_coeff_one, *])
      (by simp [twoByTwoCoeff₁_coeff_one, *]) (by simp [twoByTwoCoeff₂_coeff_one, *])
  · exact hcase_d0_diag (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_p2_zero (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d0_diag (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_p2_zero (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d0_diag (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_d0_anti (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
      (by simp [twoByTwoCoeff₀, twoByTwoConstEntry, *])
      (by simp [twoByTwoCoeff₁, twoByTwoConstEntry, twoByTwoSlopeEntry, *]; ring)
      (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])
  · exact hcase_p2_zero (by simp [twoByTwoCoeff₂, twoByTwoSlopeEntry, *])

/-! ### 5. Theorem 1: Rationality of limit values for small deterministic games -/

/-- **Theorem 1 (Rationality of Limit Values for Small Deterministic Absorbing Games)**:
every finite nonempty rational deterministic absorbing game $G$ with $\min(|I|, |J|) < 3$ has
rational limit value $v(G) \in \mathbb{Q}$. -/
theorem rational_deterministic_limitValue_rat
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (G : AbsorbingGame I J)
    (hrat : G.IsRational) (hdet : G.IsDeterministic)
    (hsmall : min (Fintype.card I) (Fintype.card J) < 3) :
    G.limitValue ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨r, eI, eJ, φ, hr1, hr3, hφ_mono, hminor⟩ := exists_constant_minor_subseq G hsmall
  have hlam_sub :
      Filter.Tendsto (fun n ↦ invSuccSeq (φ n)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_invSuccSeq.comp hφ_mono.tendsto_atTop
  have hv_sub :
      Filter.Tendsto (fun n ↦ G.discountedValue (invSuccSeq (φ n)))
        Filter.atTop (nhds G.limitValue) :=
    G.tendsto_discountedValue_limitValue.comp hlam_sub
  rw [G.isRational_iff] at hrat
  rw [G.isDeterministic_iff] at hdet
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with rfl | rfl
  · let i₀ : I := eI 0
    let j₀ : J := eJ 0
    obtain ⟨g₀, hg₀⟩ := (hrat i₀ j₀).1
    obtain ⟨w₀, hw₀⟩ := (hrat i₀ j₀).2.2
    have hvan : ∀ n : ℕ,
        invSuccSeq (φ n) * G.g i₀ j₀ +
          (1 - invSuccSeq (φ n)) * G.q i₀ j₀ * G.w i₀ j₀ -
        (invSuccSeq (φ n) + (1 - invSuccSeq (φ n)) * G.q i₀ j₀) *
          G.discountedValue (invSuccSeq (φ n)) = 0 := fun n ↦ by
      have h0 := (hminor n).1; rw [Matrix.det_fin_one] at h0; simpa [i₀, j₀] using h0
    rcases hdet i₀ j₀ with hq0 | hq1
    · have hv_eq : ∀ n : ℕ, G.discountedValue (invSuccSeq (φ n)) = (g₀ : ℝ) := fun n ↦ by
        have hn := hvan n; rw [hq0, ← hg₀] at hn
        have hmul : invSuccSeq (φ n) * ((g₀ : ℝ) - G.discountedValue (invSuccSeq (φ n))) = 0 := by
          linarith
        have hdiff : (g₀ : ℝ) - G.discountedValue (invSuccSeq (φ n)) = 0 :=
          (mul_eq_zero.mp hmul).resolve_left (invSuccSeq_mem_Ioc (φ n)).1.ne'
        linarith
      have hconst : Filter.Tendsto (fun _ : ℕ ↦ (g₀ : ℝ)) Filter.atTop (nhds (g₀ : ℝ)) :=
        tendsto_const_nhds
      exact ⟨g₀, tendsto_nhds_unique (hconst.congr fun n ↦ (hv_eq n).symm) hv_sub⟩
    · have hv_eq : ∀ n : ℕ, G.discountedValue (invSuccSeq (φ n)) =
          invSuccSeq (φ n) * (g₀ : ℝ) + (1 - invSuccSeq (φ n)) * (w₀ : ℝ) := fun n ↦ by
        have hn := hvan n; rw [hq1, ← hg₀, ← hw₀] at hn; linarith
      have hlim_rhs : Filter.Tendsto
          (fun n ↦ invSuccSeq (φ n) * (g₀ : ℝ) + (1 - invSuccSeq (φ n)) * (w₀ : ℝ))
          Filter.atTop (nhds (w₀ : ℝ)) := by
        have h0 : Filter.Tendsto
            (fun n ↦ invSuccSeq (φ n) * (g₀ : ℝ) + (1 - invSuccSeq (φ n)) * (w₀ : ℝ))
            Filter.atTop (nhds ((0 : ℝ) * (g₀ : ℝ) + (1 - 0) * (w₀ : ℝ))) :=
          ((tendsto_nhdsWithin_iff.mp hlam_sub).1.mul_const _).add
            ((tendsto_const_nhds.sub (tendsto_nhdsWithin_iff.mp hlam_sub).1).mul_const _)
        simpa using h0
      exact ⟨w₀, tendsto_nhds_unique (hlim_rhs.congr fun n ↦ (hv_eq n).symm) hv_sub⟩
  · choose gq hgq using fun p : Fin 2 × Fin 2 ↦ (hrat (eI p.1) (eJ p.2)).1
    choose wq hwq using fun p : Fin 2 × Fin 2 ↦ (hrat (eI p.1) (eJ p.2)).2.2
    let g : Fin 2 → Fin 2 → ℚ := fun a b ↦ gq (a, b)
    let w : Fin 2 → Fin 2 → ℚ := fun a b ↦ wq (a, b)
    let q : Fin 2 → Fin 2 → ℚ := fun a b ↦ if G.q (eI a) (eJ b) = 0 then 0 else 1
    have hq_bool : ∀ a b : Fin 2, q a b = 0 ∨ q a b = 1 := fun a b ↦ by
      dsimp only [q]; split_ifs <;> simp
    have hq_real : ∀ a b : Fin 2, (q a b : ℝ) = G.q (eI a) (eJ b) := fun a b ↦ by
      dsimp only [q]; rcases hdet (eI a) (eJ b) with hq0 | hq1
      · simp [hq0]
      · simp [hq1]
    have heval_eq : ∀ (n : ℕ) (z : ℝ),
        ((Matrix.of fun (a b : Fin 2) ↦
          Polynomial.C (invSuccSeq (φ n) * G.g (eI a) (eJ b) +
            (1 - invSuccSeq (φ n)) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
          Polynomial.C (invSuccSeq (φ n) + (1 - invSuccSeq (φ n)) * G.q (eI a) (eJ b)) *
            Polynomial.X).det).eval z =
        ((twoByTwoCoeff₀ g q w).map (algebraMap ℚ ℝ)).eval (invSuccSeq (φ n)) +
          ((twoByTwoCoeff₁ g q w).map (algebraMap ℚ ℝ)).eval (invSuccSeq (φ n)) * z +
          ((twoByTwoCoeff₂ q).map (algebraMap ℚ ℝ)).eval (invSuccSeq (φ n)) * z ^ 2 := fun n z ↦ by
      rw [← twoByTwoMinorPoly_eval_eq g q w]; congr 2; ext a b
      simp only [Matrix.of_apply, g, w, hgq (a, b), hwq (a, b), hq_real a b]
    have hne : twoByTwoCoeff₀ g q w ≠ 0 ∨ twoByTwoCoeff₁ g q w ≠ 0 ∨ twoByTwoCoeff₂ q ≠ 0 := by
      by_contra hall; push Not at hall; obtain ⟨h0, h1, h2⟩ := hall
      have hdeg0 := (hminor 0).2
      have hpoly0 : (Matrix.of fun (a b : Fin 2) ↦
          Polynomial.C (invSuccSeq (φ 0) * G.g (eI a) (eJ b) +
            (1 - invSuccSeq (φ 0)) * G.q (eI a) (eJ b) * G.w (eI a) (eJ b)) -
          Polynomial.C (invSuccSeq (φ 0) + (1 - invSuccSeq (φ 0)) * G.q (eI a) (eJ b)) *
            Polynomial.X).det = 0 :=
        Polynomial.funext fun z ↦ by rw [heval_eq 0 z, h0, h1, h2]; simp
      rw [hpoly0, Polynomial.natDegree_zero] at hdeg0; omega
    obtain ⟨d, R, Q₀, Q₁, Q₂, hR_ne, hR_deg, haeval_v, hd_le, hQ₀, hQ₁, hQ₂, hr0, hr1, hr2⟩ :=
      exists_specialized_rat_poly_twoByTwo g q w
        (fun n ↦ invSuccSeq (φ n)) (fun n ↦ G.discountedValue (invSuccSeq (φ n))) G.limitValue
        (fun n ↦ (invSuccSeq_mem_Ioc (φ n)).1.ne')
        (tendsto_nhdsWithin_iff.mp hlam_sub).1 hv_sub hne
        (fun n ↦ by rw [← heval_eq n]; exact (hminor n).1)
    exact twoByTwo_root_rat g q w hq_bool hR_ne hR_deg haeval_v hd_le hQ₀ hQ₁ hQ₂ hr0 hr1 hr2

end Papers.arxiv_2307_03570
