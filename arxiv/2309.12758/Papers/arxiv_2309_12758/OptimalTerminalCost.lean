module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v1, https://arxiv.org/abs/2309.12758v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Papers.arxiv_2309_12758.Defs

import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Optimal Terminal Cost (Appendix B) and Concrete Two-State Benchmarks (Section 6.1)

This module formalizes Appendix B (Lemma B.1, `\label{lem:optP}`) and the Section 6.1 two-state
benchmark system of Robert D. McAllister and Peyman Mohajerin Esfahani, *Distributionally Robust
Model Predictive Control: Closed-loop Guarantees and Scalable Algorithms*, `arXiv:2309.12758v1`
(`paper.tex`, `1225-1262` and `1032-1116`), together with genuine counterexamples for Appendix B
and a joint two-state DARE / $\mathcal{Q}$ non-vacuity benchmark, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».not_exists_lyapunov_terminal_of_unstabilizable_fin_one`: scalar
  counterexample ($A = [2], B = [0], Q = R = [1]$) showing that without $(A, B)$ stabilizable,
  the feasible set of Lemma B.1 is empty and no $P \succ 0$ solves the DARE `\eqref{eq:dare}`.
- `Papers.«arxiv-2309.12758».not_posSemidef_uninverted_gain_fin_one`: scalar counterexample
  ($A = B = Q = [1], R = P^\star = [2]$) refuting the uninverted typographical gain
  $-(R + B' P B) B' P A$ in `paper.tex:1236` while confirming `dareGain`.
- `Papers.«arxiv-2309.12758».schurStable_zero_of_posSemidef_sub`: if $A_{\mathrm{cl}}$ is Schur
  stable, $S \succeq 0$, and $A_{\mathrm{cl}}' S A_{\mathrm{cl}} \succeq S$, then $S = 0$
  (`\eqref{eq:S}`, `paper.tex:1257-1260`).
- `Papers.«arxiv-2309.12758».optimal_terminal_cost_dare`: repaired Lemma B.1 (`\label{lem:optP}`),
  establishing existence, uniqueness, Loewner dominance $P \succeq P^\star$, and trace optimality
  $\mathrm{tr}(G' P^\star G \Sigma) \le \mathrm{tr}(G' P G \Sigma)$ of the stabilizing DARE
  solution $P^\star = \mathrm{loewnerLim}(\mathrm{riccatiIter}\,A\,B\,Q\,R\,0)$.
- `Papers.«arxiv-2309.12758».exists_lyapunov_terminal_iff_isStabilizable`: under $Q, R \succ 0$,
  existence of $(P, K_f)$ with $P \succ 0$ and $P - Q - K_f' R K_f \succeq
  (A + B K_f)' P (A + B K_f)$ is equivalent to `Matrix.IsStabilizable A B`.
- `Papers.«arxiv-2309.12758».section6_smallScale_benchmark`: concrete $2 \times 2$ benchmark from
  Section 6.1 (`paper.tex:1032-1115`), satisfying Assumptions 2.1, 2.2, 3.1, and 3.2 with
  $0 \in \partial \mathbb{U}$, $d \in \mathcal{D}$, $\Sigma \in \mathbb{B}_d \setminus
  \{\widehat{\Sigma}\}$, and $[1, 1]' \in \mathcal{X}$, while refuting Assumption 3.3
  (`DARETerminalCost`) for all $(P', \mathbb{X}_f')$.
- `Papers.«arxiv-2309.12758».dare_twoState_benchmark`: concrete $2 \times 2$ benchmark satisfying
  Assumptions 2.1, 2.2, 3.1, 3.2, and 3.3 simultaneously with bounded feasible set $\mathcal{X}$,
  $d \in \mathcal{D}$, and an explicit i.i.d. sequence measure in
  $\mathcal{Q} \cap \mathcal{P}_d^\infty$.

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v1`):

- Appendix B, Lemma B.1 (`\label{lem:optP}`, `paper.tex:1229-1261`):
  `not_exists_lyapunov_terminal_of_unstabilizable_fin_one`,
  `not_posSemidef_uninverted_gain_fin_one`, `schurStable_zero_of_posSemidef_sub`,
  `optimal_terminal_cost_dare`, `exists_lyapunov_terminal_iff_isStabilizable`.
- Section 6.1 (`paper.tex:1032-1115`): `exampleA`, `exampleB`, `exampleG`, `exampleU`, `exampleW`,
  `exampleZ`, `exampleXf`, `exampleQ`, `exampleR`, `exampleP`, `exampleD`, `exampleTrueCov`,
  `section6_smallScale_benchmark`.
- Joint Assumptions 2.1–3.3 and $\mathcal{Q}$ witness: `benchA`, `benchB`, `benchG`, `benchQ`,
  `benchR`, `benchP`, `benchU`, `benchW`, `benchXf`, `benchZ`, `benchD`, `benchStepDist`,
  `benchIIDMeasure`, `dare_twoState_benchmark`.

## Formalization notes

Lemma B.1 (`\label{lem:optP}`, `paper.tex:1229-1237`) omits the hypothesis that $(A, B)$ is
stabilizable (refuted by `not_exists_lyapunov_terminal_of_unstabilizable_fin_one`) and omits the
matrix inverse exponent ${}^{-1}$ in $K_f := -(R + B' P B)^{-1} B' P A$ at `paper.tex:1236`
(refuted by `not_posSemidef_uninverted_gain_fin_one`); also `paper.tex:1236, 1242` write
$G \in \mathbb{R}^{m \times q}$ instead of $G \in \mathbb{R}^{n \times q}$. See
`Papers/arxiv-2309.12758/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2309_12758

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators MatrixOrder ENNReal

/-! ### Appendix B: Optimal terminal cost (`\label{lem:optP}`) and counterexamples -/

private theorem fin_one_inv_apply (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  simp

private theorem transpose_mul_mul_posSemidef {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (B : Matrix (Fin n) (Fin m) ℝ) : (Bᵀ * A * B).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

private theorem fin_one_entry_pos_of_posDef {P : Matrix (Fin 1) (Fin 1) ℝ} (hP : P.PosDef) :
    0 < P 0 0 := by
  have he : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num at h0
  have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 he
  simpa [Matrix.mulVec, dotProduct] using hp

private theorem fin_one_entry_nonneg_of_posSemidef {M : Matrix (Fin 1) (Fin 1) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M 0 0 := by
  have hm := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (fun _ : Fin 1 ↦ (1 : ℝ))
  simpa [Matrix.mulVec, dotProduct] using hm

/-- Counterexample 1 for Lemma B.1 (`\label{lem:optP}`, `paper.tex:1229-1237`): on
$\mathbb{R}^1$ with $A = [2]$, $B = [0]$, and $Q = R = [1] \succ 0$, the pair $(A, B)$ is not
stabilizable, no $P \succ 0$ satisfies the DARE `\eqref{eq:dare}`, and no $(P, K_f)$ with
$P \succ 0$ satisfies $P - Q - K_f' R K_f \succeq (A + B K_f)' P (A + B K_f)$. -/
theorem not_exists_lyapunov_terminal_of_unstabilizable_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    Q.PosDef ∧ R.PosDef ∧ ¬ Matrix.IsStabilizable A B ∧
      (¬ ∃ P : Matrix (Fin 1) (Fin 1) ℝ,
        P.PosDef ∧ P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q) ∧
      ¬ ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (Kf : Matrix (Fin 1) (Fin 1) ℝ),
        P.PosDef ∧ (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef := by
  dsimp only
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · rw [Matrix.isStabilizable_iff]
    rintro ⟨K, hschur⟩
    simp only [Matrix.zero_mul, sub_zero] at hschur
    rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap] at hschur
    rcases hschur with ⟨P, Q', hP, hQ', hstein⟩
    have hP0 := fin_one_entry_pos_of_posDef hP
    have hQ0 := fin_one_entry_pos_of_posDef hQ'
    have h := congr_fun (congr_fun hstein.symm 0) 0
    rw [Matrix.steinLinearMap_apply] at h
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    linarith
  · rintro ⟨P, hP, hdare⟩
    have hP0 := fin_one_entry_pos_of_posDef hP
    have hd0 := congr_fun (congr_fun hdare 0) 0
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at hd0
    linarith
  · rintro ⟨P, Kf, hP, hpsd⟩
    have hP0 := fin_one_entry_pos_of_posDef hP
    have h0 := fin_one_entry_nonneg_of_posSemidef hpsd
    simp only [Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at h0
    nlinarith [sq_nonneg (Kf 0 0)]

/-- Counterexample 2 for Lemma B.1 (`\label{lem:optP}`, `paper.tex:1236`): on $\mathbb{R}^1$ with
controllable $(A, B) = ([1], [1])$, $Q = [1]$, $R = [2]$, and DARE solution $P^\star = [2]$, the
true LQR gain `dareGain` satisfies the Lyapunov inequality while the typographical gain
$-(R + B' P^\star B) B' P^\star A$ (missing ${}^{-1}$) violates it. -/
theorem not_posSemidef_uninverted_gain_fin_one :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let Pstar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    Q.PosDef ∧ R.PosDef ∧ Matrix.IsStabilizable A B ∧ Pstar.PosDef ∧
      Pstar = Aᵀ * Pstar * A -
        Aᵀ * Pstar * B * (R + Bᵀ * Pstar * B)⁻¹ * (Bᵀ * Pstar * A) + Q ∧
      (Pstar - Q - (dareGain A B R Pstar)ᵀ * R * dareGain A B R Pstar -
        (A + B * dareGain A B R Pstar)ᵀ * Pstar *
          (A + B * dareGain A B R Pstar)).PosSemidef ∧
      ¬ (let Kf_typo := -(R + Bᵀ * Pstar * B) * (Bᵀ * Pstar * A)
         (Pstar - Q - Kf_typoᵀ * R * Kf_typo -
           (A + B * Kf_typo)ᵀ * Pstar * (A + B * Kf_typo)).PosSemidef) := by
  dsimp only
  have hA1 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  have h2 : (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) = (2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  have htwo_pos : (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)).PosDef := by
    rw [h2]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  refine ⟨Matrix.PosDef.one, htwo_pos, ?_, htwo_pos, ?_, ?_, ?_⟩
  · rw [Matrix.isStabilizable_iff]
    refine ⟨1, ?_⟩
    rw [hA1]
    simpa using (Matrix.isSchurStable_zero : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsSchurStable)
  · ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, fin_one_inv_apply]
    norm_num
  · have hzero :
        (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) - 1 -
          (dareGain (Matrix.of fun _ _ ↦ 1) 1 (Matrix.of fun _ _ ↦ 2)
              (Matrix.of fun _ _ ↦ 2))ᵀ *
            (Matrix.of fun _ _ ↦ 2) *
            dareGain (Matrix.of fun _ _ ↦ 1) 1 (Matrix.of fun _ _ ↦ 2)
              (Matrix.of fun _ _ ↦ 2) -
          ((Matrix.of fun _ _ ↦ 1) +
              1 * dareGain (Matrix.of fun _ _ ↦ 1) 1 (Matrix.of fun _ _ ↦ 2)
                (Matrix.of fun _ _ ↦ 2))ᵀ *
            (Matrix.of fun _ _ ↦ 2) *
            ((Matrix.of fun _ _ ↦ 1) +
              1 * dareGain (Matrix.of fun _ _ ↦ 1) 1 (Matrix.of fun _ _ ↦ 2)
                (Matrix.of fun _ _ ↦ 2)) = 0 := by
      ext i j; fin_cases i; fin_cases j
      rw [dareGain_def]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq, Matrix.zero_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, fin_one_inv_apply]
      norm_num
    rw [hzero]
    exact Matrix.PosSemidef.zero
  · intro hpsd
    have h0 := fin_one_entry_nonneg_of_posSemidef hpsd
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at h0
    norm_num at h0

private theorem isObservable_sqrt_of_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    Matrix.IsObservable A (CFC.sqrt Q) ∧ (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
  have hQpsd : Q.PosSemidef := hQ.posSemidef
  have hsqrt_psd : (CFC.sqrt Q).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
  have hsqrt_symm : (CFC.sqrt Q)ᵀ = CFC.sqrt Q := hsqrt_psd.isHermitian
  have hsq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    calc
      (CFC.sqrt Q)ᵀ * CFC.sqrt Q = CFC.sqrt Q * (CFC.sqrt Q)ᵀ := by rw [hsqrt_symm]
      _ = Q := hQpsd.sqrt_mul_transpose_sqrt
  refine ⟨Matrix.isObservable_iff_forall_eq_zero.mpr fun x hx ↦ ?_, hsq⟩
  have hx0 : CFC.sqrt Q *ᵥ x = 0 := by simpa using hx 0
  have hQx : Q *ᵥ x = 0 := by rw [← hsq, ← Matrix.mulVec_mulVec, hx0, Matrix.mulVec_zero]
  by_contra hne
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hQ).2 hne
  rw [hQx, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

private theorem posDef_and_isSchurStable_of_lyapunov {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {Kf : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hLyap : (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef) :
    P.PosDef ∧ (A + B * Kf).IsSchurStable := by
  have hKRK : (Kfᵀ * R * Kf).PosSemidef := transpose_mul_mul_posSemidef hR.posSemidef Kf
  have hAPA : ((A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef :=
    transpose_mul_mul_posSemidef hP (A + B * Kf)
  have hPQ : (P - Q).PosSemidef := by
    have heq : P - Q = (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)) +
        Kfᵀ * R * Kf + (A + B * Kf)ᵀ * P * (A + B * Kf) := by abel
    rw [heq]
    exact (hLyap.add hKRK).add hAPA
  have hP_pd : P.PosDef := Matrix.posDef_of_posDef_of_posSemidef_sub hQ hPQ
  have hstein_sub : (Matrix.steinLinearMap (A + B * Kf) P - Q).PosSemidef := by
    rw [Matrix.steinLinearMap_apply]
    have heq : P - (A + B * Kf)ᵀ * P * (A + B * Kf) - Q =
        (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)) + Kfᵀ * R * Kf := by abel
    rw [heq]
    exact hLyap.add hKRK
  have hstein_pd : (Matrix.steinLinearMap (A + B * Kf) P).PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub hQ hstein_sub
  exact ⟨hP_pd, Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨P, Matrix.steinLinearMap (A + B * Kf) P, hP_pd, hstein_pd, rfl⟩⟩

/-- Equation `\eqref{eq:S}` step in the proof of Lemma B.1 (`paper.tex:1257-1260`): if
$A_{\mathrm{cl}}$ is Schur stable, $S \succeq 0$, and $A_{\mathrm{cl}}' S A_{\mathrm{cl}} - S
\succeq 0$, then $S = 0$. -/
theorem schurStable_zero_of_posSemidef_sub {n : ℕ} {Acl S : Matrix (Fin n) (Fin n) ℝ}
    (hAcl : Acl.IsSchurStable) (hS : S.PosSemidef)
    (hsub : (Aclᵀ * S * Acl - S).PosSemidef) : S = 0 := by
  have hstein : Matrix.steinLinearMap Acl (-S) = Aclᵀ * S * Acl - S := by
    rw [Matrix.steinLinearMap_apply]
    simp only [Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hneg_psd : (-S).PosSemidef := by
    rw [hAcl.eq_steinSeries_of_steinLinearMap_eq hstein]
    exact hAcl.posSemidef_steinSeries hsub
  have hle2 : S ≤ 0 := by
    have h0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ -S := Matrix.PosSemidef.nonneg hneg_psd
    simpa using neg_le_neg h0
  exact le_antisymm hle2 (Matrix.PosSemidef.nonneg hS)

/-- **Repaired Lemma B.1: Optimal Terminal Cost** (`\label{lem:optP}`, `paper.tex:1229-1261`).
For $Q, R \succ 0$ and $(A, B)$ stabilizable, $P^\star :=
\mathrm{loewnerLim}(\mathrm{riccatiIter}\,A\,B\,Q\,R\,0)$ is the unique stabilizing positive
semidefinite solution to the DARE `\eqref{eq:dare}`; moreover $P^\star \succ 0$, the LQR gain
$K_f^\star := \mathrm{dareGain}(A, B, R, P^\star) = -(R + B' P^\star B)^{-1} B' P^\star A$ renders
$A + B K_f^\star$ Schur stable and satisfies the Lyapunov inequality with equality, every feasible
pair $(P, K_f)$ satisfies $A + B K_f$ Schur stable and $P \succeq P^\star$, and consequently
$\mathrm{tr}(G' P^\star G \Sigma)$ is the minimum of $\mathrm{tr}(G' P G \Sigma)$ over all
feasible $(P, K_f)$ simultaneously for every $G \in \mathbb{R}^{n \times q}$ and $\Sigma \succeq
0$. -/
theorem optimal_terminal_cost_dare {n m q : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) :
    let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
    Pstar.PosDef ∧
      Pstar = Aᵀ * Pstar * A -
        Aᵀ * Pstar * B * (R + Bᵀ * Pstar * B)⁻¹ * (Bᵀ * Pstar * A) + Q ∧
      (A + B * dareGain A B R Pstar).IsSchurStable ∧
      (∃! P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧
        P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q ∧
        (A + B * dareGain A B R P).IsSchurStable) ∧
      (Pstar - Q - (dareGain A B R Pstar)ᵀ * R * dareGain A B R Pstar -
        (A + B * dareGain A B R Pstar)ᵀ * Pstar *
          (A + B * dareGain A B R Pstar)).PosSemidef ∧
      (∀ (P : Matrix (Fin n) (Fin n) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ),
        P.PosSemidef →
        (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef →
        P.PosDef ∧ (A + B * Kf).IsSchurStable ∧ (P - Pstar).PosSemidef) ∧
      (∀ (G : Matrix (Fin n) (Fin q) ℝ) (Sigma : Matrix (Fin q) (Fin q) ℝ),
        Sigma.PosSemidef →
        IsLeast
          ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ (Gᵀ * P * G * Sigma).trace) ''
            {P | ∃ Kf : Matrix (Fin m) (Fin n) ℝ, P.PosDef ∧
              (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef})
          ((Gᵀ * Pstar * G * Sigma).trace)) := by
  dsimp only
  let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
  obtain ⟨hobs, hsq⟩ := isObservable_sqrt_of_posDef A hQ
  have hPstar_pd : Pstar.PosDef := by
    change (Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)).PosDef
    rw [← hsq]
    exact Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR hstab hobs
  have hdare_stab : Matrix.IsStabilizingDARE A B Q R Pstar := by
    change Matrix.IsStabilizingDARE A B Q R (Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0))
    rw [← hsq]
    exact Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstab hobs.isDetectable
  have hricc_iff : ∀ P : Matrix (Fin n) (Fin n) ℝ,
      Matrix.riccatiStep A B Q R P = P ↔
        P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q := by
    intro P
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
    constructor <;> intro h
    · calc
        P = Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) := h.symm
        _ = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q := by abel
    · calc
        Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A)
            = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q := by abel
        _ = P := h.symm
  have hgain_eq : ∀ P : Matrix (Fin n) (Fin n) ℝ,
      A + B * dareGain A B R P = A - B * Matrix.lqrGain A B R P := fun P ↦ by
    rw [dareGain_eq_neg_lqrGain, Matrix.mul_neg, sub_eq_add_neg]
  rcases Matrix.isStabilizingDARE_iff.mp hdare_stab with ⟨hPstar_psd, hPstar_ricc, hPstar_schur⟩
  have hPstar_dare : Pstar = Aᵀ * Pstar * A -
      Aᵀ * Pstar * B * (R + Bᵀ * Pstar * B)⁻¹ * (Bᵀ * Pstar * A) + Q :=
    (hricc_iff Pstar).mp hPstar_ricc
  have hPstar_cl : (A + B * dareGain A B R Pstar).IsSchurStable := by
    rw [hgain_eq]; exact hPstar_schur
  have hPstar_lyap : (Pstar - Q - (dareGain A B R Pstar)ᵀ * R * dareGain A B R Pstar -
      (A + B * dareGain A B R Pstar)ᵀ * Pstar *
        (A + B * dareGain A B R Pstar)).PosSemidef := by
    have hjoseph := Matrix.riccatiStep_eq_joseph A B hQ.posSemidef hR hPstar_psd
    rw [hPstar_ricc] at hjoseph
    have hRgain : (dareGain A B R Pstar)ᵀ * R * dareGain A B R Pstar =
        (Matrix.lqrGain A B R Pstar)ᵀ * R * Matrix.lqrGain A B R Pstar := by
      rw [dareGain_eq_neg_lqrGain, transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg]
    rw [hgain_eq, hRgain]
    have hzero : Pstar - Q - (Matrix.lqrGain A B R Pstar)ᵀ * R * Matrix.lqrGain A B R Pstar -
        (A - B * Matrix.lqrGain A B R Pstar)ᵀ * Pstar *
          (A - B * Matrix.lqrGain A B R Pstar) = 0 := by
      calc
        Pstar - Q - (Matrix.lqrGain A B R Pstar)ᵀ * R * Matrix.lqrGain A B R Pstar -
              (A - B * Matrix.lqrGain A B R Pstar)ᵀ * Pstar *
                (A - B * Matrix.lqrGain A B R Pstar)
            = Pstar - (Q + (Matrix.lqrGain A B R Pstar)ᵀ * R * Matrix.lqrGain A B R Pstar +
                (A - B * Matrix.lqrGain A B R Pstar)ᵀ * Pstar *
                  (A - B * Matrix.lqrGain A B R Pstar)) := by abel
        _ = 0 := sub_eq_zero.mpr hjoseph
    rw [hzero]; exact Matrix.PosSemidef.zero
  have huniq : ∃! P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧
      P = Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * (Bᵀ * P * A) + Q ∧
      (A + B * dareGain A B R P).IsSchurStable := by
    refine ⟨Pstar, ⟨hPstar_psd, hPstar_dare, hPstar_cl⟩, fun P ⟨hP1, hP2, hP3⟩ ↦ ?_⟩
    refine Matrix.eq_of_isStabilizingDARE hQ.posSemidef hR (Matrix.isStabilizingDARE_iff.mpr
      ⟨hP1, (hricc_iff P).mpr hP2, ?_⟩) hdare_stab
    rwa [← hgain_eq]
  have hdom : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ),
      P.PosSemidef →
      (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef →
      P.PosDef ∧ (A + B * Kf).IsSchurStable ∧ (P - Pstar).PosSemidef := by
    intro P Kf hP hLyap
    obtain ⟨hP_pd, hAcl⟩ := posDef_and_isSchurStable_of_lyapunov hQ hR hP hLyap
    have hcomp :=
      Matrix.lqr_matrix_joseph_completion_of_squares A B hQ.posSemidef hR hPstar_psd (-Kf)
    rw [hPstar_ricc] at hcomp
    simp only [Matrix.mul_neg, sub_neg_eq_add, transpose_neg, Matrix.neg_mul, neg_neg] at hcomp
    have hhess_psd : (Matrix.lqrControlHessian B R Pstar).PosSemidef := by
      rw [Matrix.lqrControlHessian_def]
      exact hR.posSemidef.add (transpose_mul_mul_posSemidef hPstar_psd B)
    have hPstar_ineq :
        ((A + B * Kf)ᵀ * Pstar * (A + B * Kf) - (Pstar - Q - Kfᵀ * R * Kf)).PosSemidef := by
      have heq : (A + B * Kf)ᵀ * Pstar * (A + B * Kf) - (Pstar - Q - Kfᵀ * R * Kf) =
          (-Kf - Matrix.lqrGain A B R Pstar)ᵀ * Matrix.lqrControlHessian B R Pstar *
            (-Kf - Matrix.lqrGain A B R Pstar) := by
        calc
          (A + B * Kf)ᵀ * Pstar * (A + B * Kf) - (Pstar - Q - Kfᵀ * R * Kf)
              = (Q + Kfᵀ * R * Kf + (A + B * Kf)ᵀ * Pstar * (A + B * Kf)) - Pstar := by abel
          _ = (Pstar + (-Kf - Matrix.lqrGain A B R Pstar)ᵀ * Matrix.lqrControlHessian B R Pstar *
                (-Kf - Matrix.lqrGain A B R Pstar)) - Pstar := by rw [hcomp]
          _ = (-Kf - Matrix.lqrGain A B R Pstar)ᵀ * Matrix.lqrControlHessian B R Pstar *
                (-Kf - Matrix.lqrGain A B R Pstar) := by abel
      rw [heq]
      exact transpose_mul_mul_posSemidef hhess_psd _
    have hstein_diff : (Matrix.steinLinearMap (A + B * Kf) (P - Pstar)).PosSemidef := by
      rw [Matrix.steinLinearMap_apply]
      have heq : (P - Pstar) - (A + B * Kf)ᵀ * (P - Pstar) * (A + B * Kf) =
          (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)) +
            ((A + B * Kf)ᵀ * Pstar * (A + B * Kf) - (Pstar - Q - Kfᵀ * R * Kf)) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [heq]
      exact hLyap.add hPstar_ineq
    have hdiff_eq :
        P - Pstar =
          Matrix.steinSeries (A + B * Kf) (Matrix.steinLinearMap (A + B * Kf) (P - Pstar)) :=
      hAcl.eq_steinSeries_of_steinLinearMap_eq rfl
    have hdiff_psd : (P - Pstar).PosSemidef := by
      rw [hdiff_eq]
      exact hAcl.posSemidef_steinSeries hstein_diff
    exact ⟨hP_pd, hAcl, hdiff_psd⟩
  refine ⟨hPstar_pd, hPstar_dare, hPstar_cl, huniq, hPstar_lyap, hdom, ?_⟩
  intro G Sigma hSigma
  refine ⟨⟨Pstar, ⟨dareGain A B R Pstar, hPstar_pd, hPstar_lyap⟩, rfl⟩, ?_⟩
  rintro _ ⟨P, ⟨Kf, hP_pd, hLyap⟩, rfl⟩
  have hdiff_psd : (P - Pstar).PosSemidef := (hdom P Kf hP_pd.posSemidef hLyap).2.2
  have htr_nonneg : 0 ≤ (Gᵀ * (P - Pstar) * G * Sigma).trace :=
    Matrix.PosSemidef.trace_mul_nonneg (transpose_mul_mul_posSemidef hdiff_psd G) hSigma
  have htr_sub : (Gᵀ * (P - Pstar) * G * Sigma).trace =
      (Gᵀ * P * G * Sigma).trace - (Gᵀ * Pstar * G * Sigma).trace := by
    have hmat : Gᵀ * (P - Pstar) * G * Sigma = Gᵀ * P * G * Sigma - Gᵀ * Pstar * G * Sigma := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hmat, Matrix.trace_sub]
  linarith

/-- Under $Q, R \succ 0$, the Lyapunov feasible set in Lemma B.1 (`\label{lem:optP}`,
`paper.tex:1231-1234`) is nonempty if and only if $(A, B)$ is stabilizable. -/
theorem exists_lyapunov_terminal_iff_isStabilizable {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) :
    (∃ (P : Matrix (Fin n) (Fin n) ℝ) (Kf : Matrix (Fin m) (Fin n) ℝ),
      P.PosDef ∧ (P - Q - Kfᵀ * R * Kf - (A + B * Kf)ᵀ * P * (A + B * Kf)).PosSemidef) ↔
      Matrix.IsStabilizable A B := by
  constructor
  · rintro ⟨P, Kf, hP, hLyap⟩
    have hschur := (posDef_and_isSchurStable_of_lyapunov hQ hR hP.posSemidef hLyap).2
    rw [Matrix.isStabilizable_iff]
    exact ⟨-Kf, by simpa [Matrix.mul_neg, sub_eq_add_neg] using hschur⟩
  · intro hstab
    obtain ⟨hPstar_pd, _, _, _, hlyap, _, _⟩ :=
      optimal_terminal_cost_dare (q := 0) A B Q R hQ hR hstab
    exact ⟨_, _, hPstar_pd, hlyap⟩

/-! ### Shared two-dimensional Gelbrich and finite-support measure helpers -/

private noncomputable def symmFiveDirac (p₀ p : ℝ≥0∞) (a b : DistSpace 2) :
    Measure (DistSpace 2) :=
  p₀ • Measure.dirac 0 + p • Measure.dirac a + p • Measure.dirac (-a) +
    p • Measure.dirac b + p • Measure.dirac (-b)

private theorem symmFiveDirac_props {W : Set (DistSpace 2)} (hW_meas : MeasurableSet W)
    {p₀ p : ℝ≥0∞} (hp_sum : p₀ + 4 * p = 1) {a b : DistSpace 2}
    (h0W : (0 : DistSpace 2) ∈ W) (haW : a ∈ W) (hnaW : -a ∈ W)
    (hbW : b ∈ W) (hnbW : -b ∈ W) :
    let μ := symmFiveDirac p₀ p a b
    μ ∈ zeroMeanMeasures W ∧ MemLp id 2 μ ∧
      secondMomentMatrix μ =
        Matrix.of fun i j ↦ 2 * p.toReal * (a.ofLp i * a.ofLp j + b.ofLp i * b.ofLp j) := by
  dsimp only
  let μ := symmFiveDirac p₀ p a b
  have hp0_ne : p₀ ≠ ⊤ := by
    intro htop
    simp [htop] at hp_sum
  have hp_ne : p ≠ ⊤ := by
    intro htop
    have h4 : 4 * (⊤ : ℝ≥0∞) = ⊤ := ENNReal.mul_top (by norm_num)
    rw [htop, h4, add_top] at hp_sum
    exact ENNReal.top_ne_one hp_sum
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, symmFiveDirac, add_apply, smul_apply, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    calc
      p₀ + p + p + p + p = p₀ + 4 * p := by ring
      _ = 1 := hp_sum
  have hWc : μ Wᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hW_meas]
    simp only [μ, symmFiveDirac, add_apply, smul_apply,
      Measure.dirac_apply' _ hW_meas, Set.indicator_of_mem h0W, Set.indicator_of_mem haW,
      Set.indicator_of_mem hnaW, Set.indicator_of_mem hbW, Set.indicator_of_mem hnbW,
      Pi.one_apply, smul_eq_mul, mul_one]
    calc
      p₀ + p + p + p + p = p₀ + 4 * p := by ring
      _ = 1 := hp_sum
  have hmemLp : MemLp (id : DistSpace 2 → DistSpace 2) 2 μ :=
    ((((memLp_dirac eNorm_lt_top).smul_measure hp0_ne).add_measure
        ((memLp_dirac eNorm_lt_top).smul_measure hp_ne)).add_measure
      ((memLp_dirac eNorm_lt_top).smul_measure hp_ne)).add_measure
      ((memLp_dirac eNorm_lt_top).smul_measure hp_ne) |>.add_measure
      ((memLp_dirac eNorm_lt_top).smul_measure hp_ne)
  have hint_fn : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : DistSpace 2 → E),
      Integrable f μ ∧
        (∫ w, f w ∂μ =
          p₀.toReal • f 0 + p.toReal • f a + p.toReal • f (-a) +
            p.toReal • f b + p.toReal • f (-b)) := by
    intro E _ _ _ f
    have i0 : Integrable f (p₀ • Measure.dirac 0) :=
      (integrable_dirac eNorm_lt_top).smul_measure hp0_ne
    have ia : Integrable f (p • Measure.dirac a) :=
      (integrable_dirac eNorm_lt_top).smul_measure hp_ne
    have ina : Integrable f (p • Measure.dirac (-a)) :=
      (integrable_dirac eNorm_lt_top).smul_measure hp_ne
    have ib : Integrable f (p • Measure.dirac b) :=
      (integrable_dirac eNorm_lt_top).smul_measure hp_ne
    have inb : Integrable f (p • Measure.dirac (-b)) :=
      (integrable_dirac eNorm_lt_top).smul_measure hp_ne
    refine ⟨(((i0.add_measure ia).add_measure ina).add_measure ib).add_measure inb, ?_⟩
    simp only [μ, symmFiveDirac]
    rw [integral_add_measure (((i0.add_measure ia).add_measure ina).add_measure ib) inb,
      integral_add_measure ((i0.add_measure ia).add_measure ina) ib,
      integral_add_measure (i0.add_measure ia) ina,
      integral_add_measure i0 ia]
    simp [integral_smul_measure, integral_dirac]
  have hmean : ∫ w, w ∂μ = 0 := by
    have hid := (hint_fn (id : DistSpace 2 → DistSpace 2)).2
    simp only [id_eq, smul_zero, smul_neg, zero_add] at hid
    rw [hid]
    abel
  have hint_id : Integrable (id : DistSpace 2 → DistSpace 2) μ :=
    (hint_fn (id : DistSpace 2 → DistSpace 2)).1
  refine ⟨mem_zeroMeanMeasures_iff.mpr ⟨hprob, hWc, hint_id, hmean⟩, hmemLp, ?_⟩
  ext i j
  rw [secondMomentMatrix_apply, (hint_fn (fun w : DistSpace 2 ↦ w.ofLp i * w.ofLp j)).2]
  simp only [Matrix.of_apply, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, smul_eq_mul,
    WithLp.ofLp_neg, Pi.neg_apply]
  ring

private theorem cfc_sqrt_hundredth_smul {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt ((1 / 100 : ℝ) • S) = (1 / 10 : ℝ) • CFC.sqrt S := by
  have h100 : 0 ≤ (1 / 100 : ℝ) • S :=
    Matrix.nonneg_iff_posSemidef.mpr (hS.smul (by norm_num : (0 : ℝ) ≤ 1 / 100))
  have hsqrt_psd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have h10 : 0 ≤ (1 / 10 : ℝ) • CFC.sqrt S :=
    Matrix.nonneg_iff_posSemidef.mpr (hsqrt_psd.smul (by norm_num : (0 : ℝ) ≤ 1 / 10))
  rw [CFC.sqrt_eq_iff _ _ h100 h10]
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := hsqrt_psd.isHermitian
  have hsq : CFC.sqrt S * CFC.sqrt S = S := by
    calc
      CFC.sqrt S * CFC.sqrt S = CFC.sqrt S * (CFC.sqrt S)ᵀ := by rw [hsymm]
      _ = S := hS.sqrt_mul_transpose_sqrt
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  norm_num

private theorem cfc_sqrt_hundredth_one :
    CFC.sqrt ((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1 : 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    Matrix.nonneg_iff_posSemidef.mpr Matrix.PosDef.one.posSemidef
  have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [CFC.sqrt_eq_iff _ _ h1 h1, mul_one]
  rw [cfc_sqrt_hundredth_smul Matrix.PosDef.one.posSemidef, hsqrt1]

private theorem compatible_tenth_hundredth_of_closedBall_subset {W : Set (DistSpace 2)}
    (hW_meas : MeasurableSet W) (hball : Metric.closedBall (0 : DistSpace 2) 1 ⊆ W) :
    ((1 / 10 : ℝ), (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      compatibleAmbiguityParams W := by
  rw [mem_compatibleAmbiguityParams_iff]
  have hShat_psd : ((1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)).posSemidef
  refine ⟨by norm_num, hShat_psd, fun S hS_mem ↦ ?_⟩
  rcases Optimization.mem_gelbrichCovBall_iff_trace (by norm_num) hShat_psd |>.mp hS_mem with
    ⟨hS, htr_ineq⟩
  dsimp only at htr_ineq
  rw [cfc_sqrt_hundredth_one] at htr_ineq
  have hprod :
      ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * S *
        ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (1 / 100 : ℝ) • S := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
    norm_num
  rw [hprod, cfc_sqrt_hundredth_smul hS] at htr_ineq
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr_ineq
  let K := CFC.sqrt S
  have hK_psd : K.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hK_symm : Kᵀ = K := hK_psd.isHermitian
  have hKKT : K * Kᵀ = S := hS.sqrt_mul_transpose_sqrt
  have hS_tr_eq : S.trace = K 0 0 ^ 2 + K 0 1 ^ 2 + K 1 0 ^ 2 + K 1 1 ^ 2 := by
    rw [← hKKT]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply]
    ring
  have hK_tr_sq : K.trace ^ 2 ≤ 2 * S.trace := by
    rw [hS_tr_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (K 0 0 - K 1 1), sq_nonneg (K 0 1), sq_nonneg (K 1 0)]
  have hS_tr_nonneg : 0 ≤ S.trace := by
    rw [hS_tr_eq]
    positivity
  have hS_tr_bound : 2 * S.trace ≤ 1 := by
    have htr_ineq' : (1 / 100 : ℝ) * 2 + S.trace - 2 * ((1 / 10 : ℝ) * K.trace) ≤
        (1 / 10 : ℝ) ^ 2 := by
      simpa [K] using htr_ineq
    have hlin : S.trace + 1 / 100 ≤ (1 / 5 : ℝ) * K.trace := by linarith
    have hsq1 : (S.trace + 1 / 100) ^ 2 ≤ ((1 / 5 : ℝ) * K.trace) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlin 2
    nlinarith
  let v : Fin 2 → DistSpace 2 := fun k ↦ WithLp.toLp 2 fun i ↦ Real.sqrt 2 * K i k
  have hv_ball : ∀ k : Fin 2, v k ∈ Metric.closedBall (0 : DistSpace 2) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : (∑ i : Fin 2, ‖(v k).ofLp i‖ ^ 2) ≤ 1 := by
      simp only [v, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have h0 : K 0 0 ^ 2 + K 1 0 ^ 2 ≤ S.trace := by
          rw [hS_tr_eq]
          nlinarith [sq_nonneg (K 0 1), sq_nonneg (K 1 1)]
        linarith
      · have h1 : K 0 1 ^ 2 + K 1 1 ^ 2 ≤ S.trace := by
          rw [hS_tr_eq]
          nlinarith [sq_nonneg (K 0 0), sq_nonneg (K 1 0)]
        linarith
    exact Real.sqrt_le_one.mpr hsum
  have hnv_ball : ∀ k : Fin 2, -v k ∈ Metric.closedBall (0 : DistSpace 2) 1 := fun k ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball k
  have h0_ball : (0 : DistSpace 2) ∈ Metric.closedBall (0 : DistSpace 2) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hp_sum : (0 : ℝ≥0∞) + 4 * (1 / 4 : ℝ≥0∞) = 1 := by
    have h4 : (4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
    rw [zero_add, ← ENNReal.toReal_eq_toReal_iff' h4 (by simp)]
    simp
  obtain ⟨hzm, hmlp, hcov⟩ := symmFiveDirac_props hW_meas hp_sum (hball h0_ball)
    (hball (hv_ball 0)) (hball (hnv_ball 0)) (hball (hv_ball 1)) (hball (hnv_ball 1))
  refine ⟨symmFiveDirac 0 (1 / 4) (v 0) (v 1), hzm, hmlp, ?_⟩
  rw [hcov, ← hKKT]
  have htoReal : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by norm_num
  ext i j
  simp only [Matrix.of_apply, htoReal, v, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two]
  calc
    2 * (1 / 4 : ℝ) * (Real.sqrt 2 * K i 0 * (Real.sqrt 2 * K j 0) +
        Real.sqrt 2 * K i 1 * (Real.sqrt 2 * K j 1))
        = (Real.sqrt 2 ^ 2 / 2) * (K i 0 * K j 0 + K i 1 * K j 1) := by ring
    _ = K i 0 * K j 0 + K i 1 * K j 1 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-! ### Section 6.1: Concrete two-state benchmark system (`paper.tex:1032-1115`) -/

/-- State matrix $A = \begin{bmatrix} 0.9 & 0 \\ 0.2 & 0.8 \end{bmatrix}$ from Section 6.1
(`paper.tex:1036-1039`). -/
noncomputable def exampleA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 9 / 10
    | 0, 1 => 0
    | 1, 0 => 1 / 5
    | 1, 1 => 4 / 5

theorem exampleA_def :
    exampleA = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 9 / 10
      | 0, 1 => 0
      | 1, 0 => 1 / 5
      | 1, 1 => 4 / 5 := by
  rfl

/-- Input matrix $B = I_2$ from Section 6.1 (`paper.tex:1040-1042`). -/
def exampleB : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem exampleB_def : exampleB = 1 := by rfl

/-- Disturbance matrix $G = I_2$ from Section 6.1 (`paper.tex:1040-1042`). -/
def exampleG : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem exampleG_def : exampleG = 1 := by rfl

/-- Input constraint set $\mathbb{U} = \{u \in \mathbb{R}^2 \mid |u|_\infty \le 1, u_2 \ge 0\}$
with origin on the boundary (`paper.tex:1044`). -/
def exampleU : Set (InputSpace 2) :=
  {u | |u.ofLp 0| ≤ 1 ∧ |u.ofLp 1| ≤ 1 ∧ 0 ≤ u.ofLp 1}

theorem exampleU_def :
    exampleU = {u | |u.ofLp 0| ≤ 1 ∧ |u.ofLp 1| ≤ 1 ∧ 0 ≤ u.ofLp 1} := by rfl

/-- Disturbance support $\mathbb{W} = \{w \in \mathbb{R}^2 \mid |w|_\infty \le 1\}$
(`paper.tex:1044`). -/
def exampleW : Set (DistSpace 2) :=
  {w | |w.ofLp 0| ≤ 1 ∧ |w.ofLp 1| ≤ 1}

theorem exampleW_def : exampleW = {w | |w.ofLp 0| ≤ 1 ∧ |w.ofLp 1| ≤ 1} := by rfl

/-- Joint state-input constraint set $\mathbb{Z} = \mathbb{R}^2 \times \mathbb{U}$ in Section 6.1
(`paper.tex:1044`). -/
def exampleZ : Set (StateSpace 2 × InputSpace 2) :=
  Set.univ ×ˢ exampleU

theorem exampleZ_def : exampleZ = Set.univ ×ˢ exampleU := by rfl

/-- Unconstrained terminal state set $\mathbb{X}_f = \mathbb{R}^2$ in Section 6.1
(`paper.tex:1060`). -/
def exampleXf : Set (StateSpace 2) :=
  Set.univ

theorem exampleXf_def : exampleXf = Set.univ := by rfl

/-- Stage state cost $Q = \mathrm{diag}(0.1, 10)$ from Section 6.1 (`paper.tex:1052-1054`). -/
noncomputable def exampleQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 10
    | 1, 1 => 10
    | _, _ => 0

theorem exampleQ_def :
    exampleQ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / 10
      | 1, 1 => 10
      | _, _ => 0 := by rfl

/-- Stage input cost $R = \mathrm{diag}(10, 0.1)$ from Section 6.1 (`paper.tex:1056-1058`). -/
noncomputable def exampleR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 10
    | 1, 1 => 1 / 10
    | _, _ => 0

theorem exampleR_def :
    exampleR = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 10
      | 1, 1 => 1 / 10
      | _, _ => 0 := by rfl

/-- Exact positive-definite solution $P \succ 0$ to the open-loop Lyapunov equation
$A' P A - P = -Q$ in Section 6.1 (`paper.tex:1060`). -/
noncomputable def exampleP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 43630 / 1197
    | 0, 1 => 1000 / 63
    | 1, 0 => 1000 / 63
    | 1, 1 => 250 / 9

theorem exampleP_def :
    exampleP = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 43630 / 1197
      | 0, 1 => 1000 / 63
      | 1, 0 => 1000 / 63
      | 1, 1 => 250 / 9 := by rfl

/-- DRMPC ambiguity parameter $d = (0.1, 0.01 I_2)$ from Section 6.1 (`paper.tex:1046-1050`). -/
noncomputable def exampleD : AmbiguityParam 2 :=
  (1 / 10, (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem exampleD_def :
    exampleD = (1 / 10, (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl

/-- True closed-loop disturbance covariance $\Sigma = \begin{bmatrix} 0.01 & 0.01 \\ 0.01 & 0.035
\end{bmatrix}$ from Section 6.1 (`paper.tex:1109-1112`). -/
noncomputable def exampleTrueCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / 100
    | 0, 1 => 1 / 100
    | 1, 0 => 1 / 100
    | 1, 1 => 7 / 200

theorem exampleTrueCov_def :
    exampleTrueCov = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / 100
      | 0, 1 => 1 / 100
      | 1, 0 => 1 / 100
      | 1, 1 => 7 / 200 := by rfl

private theorem closedBall_one_subset_exampleW :
    Metric.closedBall (0 : DistSpace 2) 1 ⊆ exampleW := by
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hw
  have hsq : ∑ i : Fin 2, ‖w.ofLp i‖ ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ∑ i : Fin 2, ‖w.ofLp i‖ ^ 2 := by positivity
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (∑ i : Fin 2, ‖w.ofLp i‖ ^ 2)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hsq
  refine ⟨?_, ?_⟩
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w.ofLp 1)], by nlinarith [sq_nonneg (w.ofLp 1)]⟩
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg (w.ofLp 0)], by nlinarith [sq_nonneg (w.ofLp 0)]⟩

private theorem isClosed_exampleW : IsClosed exampleW := by
  have h0 : Continuous fun w : DistSpace 2 ↦ |w.ofLp 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h1 : Continuous fun w : DistSpace 2 ↦ |w.ofLp 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)

private theorem isClosed_exampleU : IsClosed exampleU := by
  have h0 : Continuous fun u : InputSpace 2 ↦ |u.ofLp 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h1 : Continuous fun u : InputSpace 2 ↦ |u.ofLp 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have h2 : Continuous fun u : InputSpace 2 ↦ u.ofLp 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (isClosed_le h0 continuous_const).inter
    ((isClosed_le h1 continuous_const).inter (isClosed_le continuous_const h2))

private theorem posDef_fin_two_of_quad {M : Matrix (Fin 2) (Fin 2) ℝ} (hH : M.IsHermitian)
    (hq : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < a * (M 0 0 * a + M 0 1 * b) + b * (M 1 0 * a + M 1 1 * b)) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i; fin_cases i <;> simp [h]
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hq (x 0) (x 1) hne

/-- **Section 6.1 Small-Scale Benchmark Verification** (`paper.tex:1032-1115`).
For every horizon $N \in \mathbb{N}$, the concrete $2 \times 2$ DRMPC formulation in Section 6.1 has
$0 \in \partial \mathbb{U}$, satisfies $P \succ 0$ with $A' P A - P = -Q$, satisfies Assumptions
2.1 (`DynamicsRegularities`), 2.2 (`PosSemidefCost`), 3.1 (`TerminalCostConstraint`), and 3.2
(`PosDefStageCost`), satisfies $d = (0.1, 0.01 I_2) \in \mathcal{D}$, contains the mismatched
true covariance $\Sigma \in \mathbb{B}_d \setminus \{\widehat{\Sigma}\}$ and initial condition
$[1, 1]' \in \mathcal{X}$, and admits **no** $(P', \mathbb{X}_f')$ satisfying Assumption 3.3
(`DARETerminalCost`). -/
theorem section6_smallScale_benchmark {N : ℕ} :
    (0 : InputSpace 2) ∈ frontier exampleU ∧
      (exampleP.PosDef ∧ exampleAᵀ * exampleP * exampleA - exampleP = -exampleQ) ∧
      DynamicsRegularities exampleU exampleW exampleZ exampleXf ∧
      PosSemidefCost exampleQ exampleR exampleP ∧
      TerminalCostConstraint exampleA exampleB exampleG exampleQ exampleR exampleP exampleZ
        exampleXf exampleW ∧
      PosDefStageCost exampleA exampleB exampleG exampleQ exampleZ exampleXf exampleW N ∧
      exampleD ∈ compatibleAmbiguityParams exampleW ∧
      (exampleTrueCov ∈ MeasureTheory.gelbrichCovBall exampleD.2 exampleD.1 ∧
        exampleTrueCov ≠ exampleD.2) ∧
      (WithLp.toLp 2 ![1, 1] : StateSpace 2) ∈
        feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N ∧
      ¬ ∃ (P' : Matrix (Fin 2) (Fin 2) ℝ) (Xf' : Set (StateSpace 2)),
        DARETerminalCost exampleA exampleB exampleG exampleQ exampleR P' exampleZ Xf'
          exampleW := by
  have h0U : (0 : InputSpace 2) ∈ exampleU := by simp [exampleU_def]
  have h0W : (0 : DistSpace 2) ∈ exampleW := by simp [exampleW_def]
  have hP_pd : exampleP.PosDef := by
    refine posDef_fin_two_of_quad ?_ fun a b hab ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleP_def]
    · simp only [exampleP_def, Matrix.of_apply]
      rcases hab with ha | hb
      · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        nlinarith [sq_nonneg (b + 4 / 7 * a)]
      · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
        nlinarith [sq_nonneg (a + 180 / 4363 * b)]
  have hQ_pd : exampleQ.PosDef := by
    refine posDef_fin_two_of_quad ?_ fun a b hab ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleQ_def]
    · simp only [exampleQ_def, Matrix.of_apply]
      rcases hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have hR_pd : exampleR.PosDef := by
    refine posDef_fin_two_of_quad ?_ fun a b hab ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleR_def]
    · simp only [exampleR_def, Matrix.of_apply]
      rcases hab with ha | hb
      · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
      · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  have hLyapP : exampleAᵀ * exampleP * exampleA - exampleP = -exampleQ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [exampleA_def, exampleP_def, exampleQ_def, Matrix.mul_apply, Fin.sum_univ_two,
        Function.swap] <;>
      norm_num
  have hfront : (0 : InputSpace 2) ∈ frontier exampleU := by
    refine ⟨subset_closure h0U, fun hint ↦ ?_⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨r, hr, hball⟩
    let u : InputSpace 2 := WithLp.toLp 2 ![0, -r / 2]
    have hu_mem : u ∈ Metric.ball (0 : InputSpace 2) r := by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
      have hsq : (-r / 2) ^ 2 = (r / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
      linarith
    have huU := (hball hu_mem).2.2
    simp only [u, Matrix.cons_val_one, Matrix.cons_val_fin_one] at huU
    linarith
  have hconvU : Convex ℝ exampleU := by
    rintro u ⟨hu0, hu1, hu2⟩ v ⟨hv0, hv1, hv2⟩ a b ha hb hab
    simp only [exampleU_def, Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, by positivity⟩
    · calc
        |a * u.ofLp 0 + b * v.ofLp 0| ≤ |a * u.ofLp 0| + |b * v.ofLp 0| := abs_add_le _ _
        _ = a * |u.ofLp 0| + b * |v.ofLp 0| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith
        _ = 1 := by linarith
    · calc
        |a * u.ofLp 1 + b * v.ofLp 1| ≤ |a * u.ofLp 1| + |b * v.ofLp 1| := abs_add_le _ _
        _ = a * |u.ofLp 1| + b * |v.ofLp 1| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith
        _ = 1 := by linarith
  have hconvW : Convex ℝ exampleW := by
    rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ a b ha hb hab
    simp only [exampleW_def, Set.mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc
        |a * u.ofLp 0 + b * v.ofLp 0| ≤ |a * u.ofLp 0| + |b * v.ofLp 0| := abs_add_le _ _
        _ = a * |u.ofLp 0| + b * |v.ofLp 0| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith
        _ = 1 := by linarith
    · calc
        |a * u.ofLp 1 + b * v.ofLp 1| ≤ |a * u.ofLp 1| + |b * v.ofLp 1| := abs_add_le _ _
        _ = a * |u.ofLp 1| + b * |v.ofLp 1| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith
        _ = 1 := by linarith
  have hbddW : Bornology.IsBounded exampleW := by
    refine (Metric.isBounded_closedBall (x := (0 : DistSpace 2)) (r := 2)).subset
      fun w ⟨hw0, hw1⟩ ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin 2, ‖w.ofLp i‖ ^ 2 ≤ 2 ^ 2 := by
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (w.ofLp 0), sq_abs (w.ofLp 1), abs_nonneg (w.ofLp 0), abs_nonneg (w.ofLp 1)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
  have hbddU : Bornology.IsBounded exampleU :=
    hbddW.subset fun _ ⟨h0, h1, _⟩ ↦ ⟨h0, h1⟩
  have hintW : (0 : DistSpace 2) ∈ interior exampleW :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans
      closedBall_one_subset_exampleW, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hdyn : DynamicsRegularities exampleU exampleW exampleZ exampleXf := by
    rw [dynamicsRegularities_iff]
    exact ⟨Set.Subset.rfl, isClosed_exampleU, hconvU, h0U, hbddU, isClosed_exampleW, hconvW, h0W,
      hbddW, hintW, isClosed_univ.prod isClosed_exampleU, convex_univ.prod hconvU,
      ⟨trivial, h0U⟩, isClosed_univ, convex_univ, trivial⟩
  have hcost : PosSemidefCost exampleQ exampleR exampleP :=
    posSemidefCost_iff.mpr ⟨hQ_pd.posSemidef, hR_pd.posSemidef, hP_pd.posSemidef⟩
  have hterm : TerminalCostConstraint exampleA exampleB exampleG exampleQ exampleR exampleP
      exampleZ exampleXf exampleW := by
    rw [terminalCostConstraint_iff]
    refine ⟨hP_pd.posSemidef, by simp [exampleXf_def], 0, ?_, ?_, fun _ _ _ _ ↦ trivial⟩
    · have hz : exampleP - exampleQ - (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * exampleR * 0 -
          (exampleA + exampleB * 0)ᵀ * exampleP * (exampleA + exampleB * 0) = 0 := by
        simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero, add_zero]
        calc
          exampleP - exampleQ - exampleAᵀ * exampleP * exampleA
              = -(exampleAᵀ * exampleP * exampleA - exampleP) - exampleQ := by abel
          _ = -(-exampleQ) - exampleQ := by rw [hLyapP]
          _ = 0 := by abel
      rw [hz]; exact Matrix.PosSemidef.zero
    · intro x _
      simp [exampleZ_def, h0U]
  have htrack : PosDefStageCost exampleA exampleB exampleG exampleQ exampleZ exampleXf
      exampleW N := posDefStageCost_iff.mpr ⟨hQ_pd, Or.inr rfl⟩
  have hcompat : exampleD ∈ compatibleAmbiguityParams exampleW := by
    rw [exampleD_def]
    exact compatible_tenth_hundredth_of_closedBall_subset isClosed_exampleW.measurableSet
      closedBall_one_subset_exampleW
  have htrue_cov :
      exampleTrueCov ∈ MeasureTheory.gelbrichCovBall exampleD.2 exampleD.1 ∧
        exampleTrueCov ≠ exampleD.2 := by
    have htrue_pd : exampleTrueCov.PosDef := by
      refine posDef_fin_two_of_quad ?_ fun a b hab ↦ ?_
      · ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleTrueCov_def]
      · simp only [exampleTrueCov_def, Matrix.of_apply]
        rcases hab with ha | hb
        · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (a + 2 * b)]
        · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (a + b)]
    refine ⟨(Optimization.mem_gelbrichCovBall_iff_trace (by norm_num [exampleD_def])
        (by rw [exampleD_def]; exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef)).mpr
        ⟨htrue_pd.posSemidef, ?_⟩, ?_⟩
    · rw [exampleD_def, cfc_sqrt_hundredth_one]
      have hprod :
          ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * exampleTrueCov *
            ((1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (1 / 100 : ℝ) • exampleTrueCov := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]; norm_num
      rw [hprod, cfc_sqrt_hundredth_smul htrue_pd.posSemidef]
      dsimp only [exampleD_def]
      let K := CFC.sqrt exampleTrueCov
      have hK_psd : K.PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg exampleTrueCov)
      have hK_symm : Kᵀ = K := hK_psd.isHermitian
      have hK2 : K * K = exampleTrueCov := by
        calc
          K * K = K * Kᵀ := by rw [hK_symm]
          _ = exampleTrueCov := htrue_pd.posSemidef.sqrt_mul_transpose_sqrt
      have hdet_sq : K.det ^ 2 = 1 / 4000 := by
        have hd := congr_arg Matrix.det hK2
        rw [Matrix.det_mul] at hd
        have hdet_true : exampleTrueCov.det = 1 / 4000 := by
          simp [exampleTrueCov_def, Matrix.det_fin_two]; norm_num
        nlinarith
      have hK_det_nn : 0 ≤ K.det := hK_psd.det_nonneg
      have hK_det_lb : 79 / 5000 ≤ K.det := by nlinarith
      have htr_id : K.trace ^ 2 = (K * K).trace + 2 * K.det := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.det_fin_two]
        ring
      have htrue_tr : exampleTrueCov.trace = 9 / 200 := by
        simp [exampleTrueCov_def, Matrix.trace, Fin.sum_univ_two]; norm_num
      have hK_tr_nn : 0 ≤ K.trace := by
        have h00 : 0 ≤ K 0 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK_psd).2 ![1, 0]
        have h11 : 0 ≤ K 1 1 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp hK_psd).2 ![0, 1]
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; linarith
      rw [hK2, htrue_tr] at htr_id
      have hK_tr_lb : 11 / 40 ≤ K.trace := by nlinarith
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, htrue_tr]
      have htr_le : (1 / 100 : ℝ) * 2 + 9 / 200 - 2 * ((1 / 10 : ℝ) * K.trace) ≤
          (1 / 10 : ℝ) ^ 2 := by linarith
      simpa [smul_eq_mul] using htr_le
    · intro heq
      have h01 := congr_fun (congr_fun heq 0) 1
      simp [exampleTrueCov_def, exampleD_def] at h01
  have hfeas : (WithLp.toLp 2 ![1, 1] : StateSpace 2) ∈
      feasibleSet exampleA exampleB exampleG exampleZ exampleXf exampleW N := by
    rw [mem_feasibleSet_iff]
    refine ⟨0, mem_feasiblePolicies_iff.mpr ⟨by simp, fun w _ ↦ ⟨fun k ↦ ?_, trivial⟩⟩⟩
    have hu0 : policyInput (0 : PolicyParam N 2 2) w k = 0 := by
      ext i
      simp [policyInput_def, policyInputStacked_def]
    rw [hu0]
    exact ⟨trivial, h0U⟩
  have hno_dare : ¬ ∃ (P' : Matrix (Fin 2) (Fin 2) ℝ) (Xf' : Set (StateSpace 2)),
      DARETerminalCost exampleA exampleB exampleG exampleQ exampleR P' exampleZ Xf' exampleW := by
    rintro ⟨P', Xf', hdare⟩
    rcases dareTerminalCost_iff.mp hdare with ⟨hR', hP', _, hZ_mem, _, hint⟩
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint) with ⟨r, hr, hball⟩
    let K := dareGain exampleA exampleB exampleR P'
    have hK_row1 : ∀ j : Fin 2, K 1 j = 0 := by
      intro j
      let ej : StateSpace 2 := PiLp.single 2 j (r / 2)
      have hej_norm : ‖ej‖ < r := by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      have hpos_mem : ej ∈ Xf' := hball (by simpa [Metric.mem_ball, dist_zero_right] using hej_norm)
      have hneg_mem : -ej ∈ Xf' :=
        hball (by simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hej_norm)
      have h1 := (hZ_mem ej hpos_mem).2.2.2
      have h2 := (hZ_mem (-ej) hneg_mem).2.2.2
      have hlin1 : (K.toEuclideanLin ej).ofLp 1 = (r / 2) * K 1 j := by
        rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
        simp only [ej, PiLp.ofLp_single, Matrix.mulVec_single, Pi.smul_apply,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.col_apply]
        ring
      have hlin2 : (K.toEuclideanLin (-ej)).ofLp 1 = -((r / 2) * K 1 j) := by
        rw [map_neg, WithLp.ofLp_neg, Pi.neg_apply, hlin1]
      rw [hlin1] at h1
      rw [hlin2] at h2
      nlinarith
    have hH_unit : IsUnit (exampleR + P') := by
      have h := Matrix.isUnit_lqrControlHessian exampleB hR' hP'.posSemidef
      simpa [Matrix.lqrControlHessian_def, exampleB_def] using h
    let v : Fin 2 → ℝ := fun m ↦ (exampleR + P')⁻¹ 1 m
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hinv := Matrix.nonsing_inv_mul (exampleR + P')
        ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit)
      have h11 := congr_fun (congr_fun hinv 1) 1
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_two] at h11
      have hv00 : v 0 = 0 := congr_fun hv0 0
      have hv01 : v 1 = 0 := congr_fun hv0 1
      change v 0 * (exampleR + P') 0 1 + v 1 * (exampleR + P') 1 1 = 1 at h11
      rw [hv00, hv01] at h11
      norm_num at h11
    have hK_eq : K = -(exampleR + P')⁻¹ * (P' * exampleA) := by
      change dareGain exampleA exampleB exampleR P' = -(exampleR + P')⁻¹ * (P' * exampleA)
      rw [dareGain_def, exampleB_def]
      simp
    let u : Fin 2 → ℝ := fun k ↦ v 0 * P' 0 k + v 1 * P' 1 k
    have huA : ∀ j : Fin 2, u 0 * exampleA 0 j + u 1 * exampleA 1 j = 0 := by
      intro j
      have hj := hK_row1 j
      rw [hK_eq] at hj
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two] at hj
      dsimp only [u, v]
      linarith
    have hu1 : u 1 = 0 := by
      have h := huA 1
      simp only [exampleA_def, Matrix.of_apply] at h
      linarith
    have hu0 : u 0 = 0 := by
      have h := huA 0
      simp only [exampleA_def, Matrix.of_apply, hu1] at h
      linarith
    have hPsymm : P'ᵀ = P' := hP'.posSemidef.isHermitian
    have hP01 : P' 0 1 = P' 1 0 := congr_fun (congr_fun hPsymm 1) 0
    have hPv : P' *ᵥ v = 0 := by
      ext k; fin_cases k
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, Fin.zero_eta]
        calc
          P' 0 0 * v 0 + P' 0 1 * v 1 = v 0 * P' 0 0 + v 1 * P' 1 0 := by rw [hP01]; ring
          _ = 0 := hu0
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, Fin.mk_one]
        calc
          P' 1 0 * v 0 + P' 1 1 * v 1 = v 0 * P' 0 1 + v 1 * P' 1 1 := by rw [hP01]; ring
          _ = 0 := hu1
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP').2 hv_ne
    rw [hPv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hfront, ⟨hP_pd, hLyapP⟩, hdyn, hcost, hterm, htrack, hcompat, htrue_cov, hfeas, hno_dare⟩

/-! ### Joint two-state DARE and $\mathcal{Q}$ non-vacuity benchmark -/

/-- Benchmark $2 \times 2$ state matrix $A = \frac{1}{2} I_2$. -/
noncomputable def benchA : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • 1

theorem benchA_def : benchA = (1 / 2 : ℝ) • 1 := by rfl

/-- Benchmark $2 \times 2$ input matrix $B = I_2$. -/
def benchB : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem benchB_def : benchB = 1 := by rfl

/-- Benchmark $2 \times 2$ disturbance matrix $G = \frac{1}{4} I_2$. -/
noncomputable def benchG : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • 1

theorem benchG_def : benchG = (1 / 4 : ℝ) • 1 := by rfl

/-- Benchmark $2 \times 2$ stage state cost $Q = \frac{7}{4} I_2 \succ 0$. -/
noncomputable def benchQ : Matrix (Fin 2) (Fin 2) ℝ :=
  (7 / 4 : ℝ) • 1

theorem benchQ_def : benchQ = (7 / 4 : ℝ) • 1 := by rfl

/-- Benchmark $2 \times 2$ stage input cost $R = 2 I_2 \succ 0$. -/
noncomputable def benchR : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • 1

theorem benchR_def : benchR = (2 : ℝ) • 1 := by rfl

/-- Benchmark $2 \times 2$ exact stabilizing DARE solution $P^\star = 2 I_2 \succ 0$. -/
noncomputable def benchP : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • 1

theorem benchP_def : benchP = (2 : ℝ) • 1 := by rfl

/-- Benchmark input constraint ball $\mathbb{U} = \overline{B}_2(0, 1) \subseteq \mathbb{R}^2$. -/
noncomputable def benchU : Set (InputSpace 2) :=
  Metric.closedBall 0 1

theorem benchU_def : benchU = Metric.closedBall 0 1 := by rfl

/-- Benchmark disturbance support $\mathbb{W} = \overline{B}_2(0, 1) \subseteq \mathbb{R}^2$. -/
noncomputable def benchW : Set (DistSpace 2) :=
  Metric.closedBall 0 1

theorem benchW_def : benchW = Metric.closedBall 0 1 := by rfl

/-- Benchmark terminal set $\mathbb{X}_f = \overline{B}_2(0, 1) \subseteq \mathbb{R}^2$. -/
noncomputable def benchXf : Set (StateSpace 2) :=
  Metric.closedBall 0 1

theorem benchXf_def : benchXf = Metric.closedBall 0 1 := by rfl

/-- Benchmark joint state-input constraint set $\mathbb{Z} = \mathbb{X}_f \times \mathbb{U}$. -/
noncomputable def benchZ : Set (StateSpace 2 × InputSpace 2) :=
  benchXf ×ˢ benchU

theorem benchZ_def : benchZ = benchXf ×ˢ benchU := by rfl

/-- Benchmark compatible Gelbrich parameter $d = (0.1, 0.01 I_2)$. -/
noncomputable def benchD : AmbiguityParam 2 :=
  (1 / 10, (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

theorem benchD_def :
    benchD = (1 / 10, (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rfl

/-- Single-stage 5-atom symmetric disturbance law $\nu_0$ on $\mathbb{R}^2$ with atom $0$ of mass
$1/2$ and covariance $0.01 I_2 \succ 0$. -/
noncomputable def benchStepDist : Measure (DistSpace 2) :=
  symmFiveDirac (1 / 2) (1 / 8) (WithLp.toLp 2 ![1 / 5, 0]) (WithLp.toLp 2 ![0, 1 / 5])

theorem benchStepDist_def :
    benchStepDist =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 8 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![1 / 5, 0]) +
        (1 / 8 : ℝ≥0∞) • Measure.dirac (-WithLp.toLp 2 ![1 / 5, 0]) +
        (1 / 8 : ℝ≥0∞) • Measure.dirac (WithLp.toLp 2 ![0, 1 / 5]) +
        (1 / 8 : ℝ≥0∞) • Measure.dirac (-WithLp.toLp 2 ![0, 1 / 5]) := by rfl

/-- Infinite-horizon i.i.d. disturbance sequence distribution $\bigotimes_{k \in \mathbb{N}} \nu_0$
witnessing $\mathcal{Q} \cap \mathcal{P}_d^\infty$. -/
noncomputable def benchIIDMeasure : Measure (ℕ → DistSpace 2) :=
  Measure.infinitePi fun _ : ℕ ↦ benchStepDist

theorem benchIIDMeasure_def :
    benchIIDMeasure = Measure.infinitePi fun _ : ℕ ↦ benchStepDist := by rfl

private theorem smul_one_toEuclideanLin {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin x = c • x := by
  ext i
  rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
  simp [Matrix.smul_mulVec]

/-- **Joint Two-State DARE and $\mathcal{Q}$ Benchmark** (`dare_twoState_benchmark`).
For every horizon $N \ge 1$, the concrete $2 \times 2$ system `(benchA, benchB, benchG)` with
`(benchQ, benchR, benchP)` simultaneously satisfies `DynamicsRegularities`, `PosSemidefCost`,
`DARETerminalCost`, `TerminalCostConstraint`, bounded feasible set $\mathcal{X}$,
`PosDefStageCost`, nontrivial feasible state $[1/2, 1/2]' \in \mathbb{X}_f \subseteq \mathcal{X}$,
strictly positive Gelbrich parameter $d \in \mathcal{D}$ (`d.1 > 0`, `d.2.PosDef`), and an
explicit i.i.d. sequence law `benchIIDMeasure` in
$\mathcal{Q} \cap \mathcal{P}_d^\infty$ with positive-definite marginal covariance. -/
theorem dare_twoState_benchmark {N : ℕ} (hN : 1 ≤ N) :
    DynamicsRegularities benchU benchW benchZ benchXf ∧
      PosSemidefCost benchQ benchR benchP ∧
      DARETerminalCost benchA benchB benchG benchQ benchR benchP benchZ benchXf benchW ∧
      TerminalCostConstraint benchA benchB benchG benchQ benchR benchP benchZ benchXf benchW ∧
      Bornology.IsBounded (feasibleSet benchA benchB benchG benchZ benchXf benchW N) ∧
      PosDefStageCost benchA benchB benchG benchQ benchZ benchXf benchW N ∧
      ((WithLp.toLp 2 ![1 / 2, 1 / 2] : StateSpace 2) ≠ 0 ∧
        (WithLp.toLp 2 ![1 / 2, 1 / 2] : StateSpace 2) ∈ benchXf ∧
        (WithLp.toLp 2 ![1 / 2, 1 / 2] : StateSpace 2) ∈
          feasibleSet benchA benchB benchG benchZ benchXf benchW N) ∧
      (0 < benchD.1 ∧ benchD.2.PosDef ∧ benchD ∈ compatibleAmbiguityParams benchW) ∧
      (benchIIDMeasure ∈ iidSmallBallMeasures benchW ∧
        benchIIDMeasure ∈ infiniteAmbiguitySet benchW benchD ∧
        (secondMomentMatrix benchStepDist).PosDef) := by
  have h0_ball : ∀ {d : ℕ}, (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hint_ball : ∀ {d : ℕ}, (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (Metric.closedBall 0 1) :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩
  have hdyn : DynamicsRegularities benchU benchW benchZ benchXf := by
    rw [dynamicsRegularities_iff, benchU_def, benchW_def, benchZ_def, benchXf_def]
    refine ⟨Set.prod_mono (Set.subset_univ _) Set.Subset.rfl, Metric.isClosed_closedBall,
      convex_closedBall 0 1, h0_ball, Metric.isBounded_closedBall, Metric.isClosed_closedBall,
      convex_closedBall 0 1, h0_ball, Metric.isBounded_closedBall, hint_ball,
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall,
      (convex_closedBall 0 1).prod (convex_closedBall 0 1), ⟨h0_ball, h0_ball⟩,
      Metric.isClosed_closedBall, convex_closedBall 0 1, h0_ball⟩
  have hQ_pd : benchQ.PosDef := by
    rw [benchQ_def]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 7 / 4)
  have hR_pd : benchR.PosDef := by
    rw [benchR_def]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hP_pd : benchP.PosDef := by
    rw [benchP_def]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hcost : PosSemidefCost benchQ benchR benchP :=
    posSemidefCost_iff.mpr ⟨hQ_pd.posSemidef, hR_pd.posSemidef, hP_pd.posSemidef⟩
  have hinv4 : ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.inv_def, Matrix.adjugate_fin_two] <;>
      norm_num
  have hhess4 : benchR + benchBᵀ * benchP * benchB =
      (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [benchR_def, benchB_def, benchP_def] <;> norm_num
  have hgain : dareGain benchA benchB benchR benchP =
      (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [dareGain_def, hhess4, hinv4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchA_def, benchB_def, benchP_def, Matrix.mul_apply] <;> norm_num
  have hAcl : benchA + benchB * dareGain benchA benchB benchR benchP =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgain]
    ext i j; fin_cases i <;> fin_cases j <;> simp [benchA_def, benchB_def] <;> norm_num
  have hdare_eq : benchP = benchAᵀ * benchP * benchA -
      benchAᵀ * benchP * benchB * (benchR + benchBᵀ * benchP * benchB)⁻¹ *
        (benchBᵀ * benchP * benchA) + benchQ := by
    rw [hhess4, hinv4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [benchA_def, benchB_def, benchP_def, benchQ_def] <;> norm_num
  have hdare :
      DARETerminalCost benchA benchB benchG benchQ benchR benchP benchZ benchXf benchW := by
    rw [dareTerminalCost_iff]
    refine ⟨hR_pd, hP_pd, hdare_eq, ?_, ?_, by rw [benchXf_def]; exact hint_ball⟩
    · intro x hx
      rw [benchZ_def]
      refine ⟨hx, ?_⟩
      rw [hgain, smul_one_toEuclideanLin, benchU_def, Metric.mem_closedBall, dist_zero_right,
        norm_smul, Real.norm_eq_abs]
      have hx1 : ‖x‖ ≤ 1 := by simpa [benchXf_def, Metric.mem_closedBall, dist_zero_right] using hx
      nlinarith [norm_nonneg x, show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num]
    · intro x hx w hw
      rw [hAcl, benchG_def, smul_one_toEuclideanLin, smul_one_toEuclideanLin, benchXf_def,
        Metric.mem_closedBall, dist_zero_right]
      have hx1 : ‖x‖ ≤ 1 := by simpa [benchXf_def, Metric.mem_closedBall, dist_zero_right] using hx
      have hw1 : ‖w‖ ≤ 1 := by simpa [benchW_def, Metric.mem_closedBall, dist_zero_right] using hw
      calc
        ‖(1 / 4 : ℝ) • x + (1 / 4 : ℝ) • w‖ ≤ ‖(1 / 4 : ℝ) • x‖ + ‖(1 / 4 : ℝ) • w‖ :=
          norm_add_le _ _
        _ = (1 / 4) * ‖x‖ + (1 / 4) * ‖w‖ := by simp [norm_smul]
        _ ≤ 1 := by linarith
  have hterm : TerminalCostConstraint benchA benchB benchG benchQ benchR benchP benchZ benchXf
      benchW := hdare.terminalCostConstraint hcost
  have hfeas_sub : feasibleSet benchA benchB benchG benchZ benchXf benchW N ⊆ benchXf := by
    intro x hx
    rcases mem_feasibleSet_iff.mp hx with ⟨θ, hθ⟩
    rcases mem_feasiblePolicies_iff.mp hθ with ⟨_, hw_all⟩
    have h0W : ∀ _ : Fin N, (0 : DistSpace 2) ∈ benchW := fun _ ↦ by
      rw [benchW_def]; exact h0_ball
    have hz := (hw_all 0 h0W).1 ⟨0, hN⟩
    have h0_eq : (⟨0, hN⟩ : Fin N).castSucc = 0 := by ext; simp
    rw [h0_eq, openLoopState_zero, benchZ_def] at hz
    exact hz.1
  have hbdd_feas : Bornology.IsBounded
      (feasibleSet benchA benchB benchG benchZ benchXf benchW N) :=
    (by rw [benchXf_def]; exact Metric.isBounded_closedBall : Bornology.IsBounded benchXf).subset
      hfeas_sub
  have htrack : PosDefStageCost benchA benchB benchG benchQ benchZ benchXf benchW N :=
    posDefStageCost_iff.mpr ⟨hQ_pd, Or.inl hbdd_feas⟩
  have hXf_sub : benchXf ⊆ feasibleSet benchA benchB benchG benchZ benchXf benchW N := by
    intro x hx
    rw [mem_feasibleSet_iff]
    refine ⟨0, mem_feasiblePolicies_iff.mpr ⟨by simp, fun w hw ↦ ?_⟩⟩
    have hu0 : ∀ k : Fin N, policyInput (0 : PolicyParam N 2 2) w k = 0 := fun k ↦ by
      ext i; simp [policyInput_def, policyInputStacked_def]
    have htraj : ∀ k : Fin (N + 1),
        openLoopState benchA benchB benchG x (policyInput (0 : PolicyParam N 2 2) w) w k ∈
          benchXf := by
      intro k
      induction k using Fin.induction with
      | zero => simpa using hx
      | succ j ih =>
        rw [openLoopState_castSucc_succ, hu0 j, map_zero, add_zero, benchA_def, benchG_def,
          smul_one_toEuclideanLin, smul_one_toEuclideanLin, benchXf_def, Metric.mem_closedBall,
          dist_zero_right]
        have hj1 : ‖openLoopState benchA benchB benchG x
            (policyInput (0 : PolicyParam N 2 2) w) w j.castSucc‖ ≤ 1 := by
          simpa [benchXf_def, Metric.mem_closedBall, dist_zero_right] using ih
        have hw1 : ‖w j‖ ≤ 1 := by
          simpa [benchW_def, Metric.mem_closedBall, dist_zero_right] using hw j
        calc
          ‖(1 / 2 : ℝ) • openLoopState benchA benchB benchG x
                (policyInput (0 : PolicyParam N 2 2) w) w j.castSucc +
              (1 / 4 : ℝ) • w j‖
              ≤ ‖(1 / 2 : ℝ) • openLoopState benchA benchB benchG x
                  (policyInput (0 : PolicyParam N 2 2) w) w j.castSucc‖ +
                ‖(1 / 4 : ℝ) • w j‖ := norm_add_le _ _
          _ = (1 / 2) * ‖openLoopState benchA benchB benchG x
                (policyInput (0 : PolicyParam N 2 2) w) w j.castSucc‖ +
              (1 / 4) * ‖w j‖ := by simp [norm_smul]
          _ ≤ 1 := by linarith
    refine ⟨fun k ↦ ?_, htraj (Fin.last N)⟩
    rw [hu0 k, benchZ_def]
    exact ⟨htraj k.castSucc, by rw [benchU_def]; exact h0_ball⟩
  let x₀ : StateSpace 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx₀_ne : x₀ ≠ 0 := by
    intro h
    have h0 : x₀.ofLp 0 = 0 := by rw [h]; rfl
    simp [x₀] at h0
  have hx₀_Xf : x₀ ∈ benchXf := by
    rw [benchXf_def, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simp [x₀, Fin.sum_univ_two]
    norm_num
  have hD_pd : benchD.2.PosDef := by
    rw [benchD_def]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 100)
  have hD_compat : benchD ∈ compatibleAmbiguityParams benchW := by
    rw [benchD_def, benchW_def]
    exact compatible_tenth_hundredth_of_closedBall_subset Metric.isClosed_closedBall.measurableSet
      Set.Subset.rfl
  let a₀ : DistSpace 2 := WithLp.toLp 2 ![1 / 5, 0]
  let b₀ : DistSpace 2 := WithLp.toLp 2 ![0, 1 / 5]
  have ha₀_W : a₀ ∈ benchW := by
    rw [benchW_def, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simp [a₀, Fin.sum_univ_two]; norm_num
  have hna₀_W : -a₀ ∈ benchW := by
    simpa [benchW_def, Metric.mem_closedBall, dist_zero_right] using ha₀_W
  have hb₀_W : b₀ ∈ benchW := by
    rw [benchW_def, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    simp [b₀, Fin.sum_univ_two]; norm_num
  have hnb₀_W : -b₀ ∈ benchW := by
    simpa [benchW_def, Metric.mem_closedBall, dist_zero_right] using hb₀_W
  have hp_sum : (1 / 2 : ℝ≥0∞) + 4 * (1 / 8 : ℝ≥0∞) = 1 := by
    have h4 : (4 : ℝ≥0∞) * (1 / 8 : ℝ≥0∞) = 1 / 2 := by
      rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
      simp; norm_num
    rw [h4]
    exact ENNReal.add_halves 1
  have hW_meas : MeasurableSet benchW := by
    rw [benchW_def]; exact Metric.isClosed_closedBall.measurableSet
  obtain ⟨hstep_zm, hstep_mlp, hstep_cov⟩ := symmFiveDirac_props hW_meas hp_sum
    (by rw [benchW_def]; exact h0_ball) ha₀_W hna₀_W hb₀_W hnb₀_W
  have hstep_cov_eq : secondMomentMatrix benchStepDist = benchD.2 := by
    rw [benchStepDist_def]
    change secondMomentMatrix (symmFiveDirac (1 / 2) (1 / 8) a₀ b₀) = benchD.2
    rw [hstep_cov, benchD_def]
    have htoReal : ((1 / 8 : ℝ≥0∞)).toReal = 1 / 8 := by norm_num
    rw [htoReal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a₀, b₀] <;> norm_num
  have hstep_prob : IsProbabilityMeasure benchStepDist :=
    (mem_zeroMeanMeasures_iff.mp hstep_zm).1
  have hiid_prob : IsProbabilityMeasure benchIIDMeasure :=
    ⟨by
      rw [benchIIDMeasure_def, ← Set.pi_univ (Set.univ : Set ℕ),
        @Measure.infinitePi_pi_univ _ _ _ (fun _ ↦ benchStepDist) (fun _ ↦ hstep_prob) _
          (fun _ : ℕ ↦ (Set.univ : Set (DistSpace 2))) (fun _ ↦ MeasurableSet.univ)]
      simp [@IsProbabilityMeasure.measure_univ _ _ benchStepDist hstep_prob]⟩
  have hiid_eval : ∀ k : ℕ, benchIIDMeasure.map (fun w ↦ w k) = benchStepDist := fun k ↦ by
    rw [benchIIDMeasure_def]
    exact @Measure.infinitePi_map_eval _ _ _ (fun _ ↦ benchStepDist) (fun _ ↦ hstep_prob) k
  have hiid_indep : iIndepFun (fun (k : ℕ) (w : ℕ → DistSpace 2) ↦ w k) benchIIDMeasure := by
    rw [benchIIDMeasure_def]
    exact @ProbabilityTheory.iIndepFun_infinitePi _ _ _ (fun _ ↦ DistSpace 2) _
      (fun _ ↦ benchStepDist) (fun _ ↦ hstep_prob) (fun k w ↦ w) (fun _ ↦ measurable_id)
  have hiid_supp : benchIIDMeasure (Set.univ.pi fun _ : ℕ ↦ benchW)ᶜ = 0 := by
    have hmeas_pi : MeasurableSet (Set.univ.pi fun _ : ℕ ↦ benchW) :=
      MeasurableSet.univ_pi fun _ ↦ hW_meas
    rw [prob_compl_eq_zero_iff hmeas_pi, benchIIDMeasure_def,
      @Measure.infinitePi_pi_univ _ _ _ (fun _ ↦ benchStepDist) (fun _ ↦ hstep_prob) _ _
        (fun _ ↦ hW_meas)]
    have hW1 : benchStepDist benchW = 1 :=
      (prob_compl_eq_zero_iff hW_meas).mp (mem_zeroMeanMeasures_iff.mp hstep_zm).2.1
    simp [hW1]
  have hstep_gelb : benchStepDist ∈ gelbrichAmbiguitySet benchW benchD := by
    rw [mem_gelbrichAmbiguitySet_iff, hstep_cov_eq]
    exact ⟨hstep_zm, hstep_mlp,
      MeasureTheory.self_mem_gelbrichCovBall hD_pd.posSemidef (by norm_num [benchD_def])⟩
  have hiid_amb : benchIIDMeasure ∈ infiniteAmbiguitySet benchW benchD := by
    rw [mem_infiniteAmbiguitySet_iff]
    refine ⟨hiid_prob, hiid_supp, hiid_indep, fun k ↦ ?_⟩
    rw [hiid_eval k]
    exact hstep_gelb
  have hiid_Q : benchIIDMeasure ∈ iidSmallBallMeasures benchW := by
    rw [mem_iidSmallBallMeasures_iff]
    refine ⟨isAdmissibleDisturbanceSeq_iff.mpr ⟨hiid_prob, hiid_supp, hiid_indep, fun k ↦ ?_⟩,
      fun k ↦ by rw [hiid_eval k, hiid_eval 0], ?_, fun ε hε ↦ ?_⟩
    · rw [hiid_eval k]; exact hstep_zm
    · have hmeas0 : Measurable fun w : ℕ → DistSpace 2 ↦ w 0 := measurable_pi_apply 0
      have hmlp_map : MemLp id 2 (benchIIDMeasure.map fun w ↦ w 0) := by
        rw [hiid_eval 0]; exact hstep_mlp
      exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas0.aemeasurable).mp hmlp_map
    · have hball_meas : MeasurableSet {z : DistSpace 2 | ‖z‖ ≤ ε} :=
        (isClosed_le continuous_norm continuous_const).measurableSet
      have hmap_eq : benchIIDMeasure {w | ‖w 0‖ ≤ ε} = benchStepDist {z | ‖z‖ ≤ ε} := by
        rw [← hiid_eval 0, Measure.map_apply (measurable_pi_apply 0) hball_meas]
        rfl
      rw [hmap_eq, benchStepDist_def]
      simp only [add_apply, smul_apply, Measure.dirac_apply' _ hball_meas]
      have h0_mem : (0 : DistSpace 2) ∈ {z : DistSpace 2 | ‖z‖ ≤ ε} := by
        simp [le_of_lt hε]
      rw [Set.indicator_of_mem h0_mem, Pi.one_apply, smul_eq_mul, mul_one]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
        (by simp only [add_assoc]; exact le_self_add)
  refine ⟨hdyn, hcost, hdare, hterm, hbdd_feas, htrack, ⟨hx₀_ne, hx₀_Xf, hXf_sub hx₀_Xf⟩,
    ⟨by simp [benchD_def], hD_pd, hD_compat⟩, ⟨hiid_Q, hiid_amb, ?_⟩⟩
  rw [hstep_cov_eq]
  exact hD_pd

end Papers.arxiv_2309_12758
