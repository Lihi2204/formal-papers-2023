module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import Papers.arxiv_2304_04092.MRS3Reduction

/-!
# MRS^3 Minimal-Residual Solver, Global GMRES Equivalence, and Algorithm Errata

This module formalizes the corrected finite-state MRS^3 solver from Section 3.2
(`\label{sec:idemasolver_solving}`, Algorithm `\ref{algo:sss_solver}`) of R. Idema and C. Vuik,
*A comparison of Krylov methods for Shifted Skew-Symmetric Systems* (`arXiv:2304.04092`), together
with its step-by-step invariants, odd-step breakdown obstruction for `\alpha = 0`, global
coincidence with GMRES across all shifts `\alpha \in \mathbb{R}`, positive benchmarks on
`Fin 2` and `Fin 3`, and concrete Lean counterexamples documenting two errata in the published
pseudocode.

## Main declarations

- **MRS^3 algorithm & invariants**: `Mrs3Iterate`, `mrs3Init`, `mrs3Step`, `mrs3Seq`,
  `mrs3Seq_eq_of_eps_eq_zero`, step-by-step invariants `mrs3Seq_invariants_of_ne_zero`, odd-step
  breakdown impossibility `lanczosBeta_succ_ne_zero_of_odd`, nonvanishing
  `ZSeq_ne_zero_of_lanczosBeta`, and pre-breakdown minimal residual optimality
  `mrs3Seq_minimalResidual_of_ne_zero`.
- **Global GMRES equivalence (`\alpha \in \mathbb{R}`)**: `isGMRESSeq_mrs3Seq`,
  `mrs3Seq_x_eq_gmresIterate`, and `norm_residual_mrs3Seq`.
- **Algorithm errata & positive benchmarks**: `mrs3RawUpdate`, `erratum_algo_eps_no_abs`,
  `erratum_algo_givens_order`, and positive benchmarks `mrs3_positive_benchmarks` on `Fin 2`
  (`\alpha = 0`, `\alpha = 2`) and `Fin 3` (`\alpha = 1`).

## Source correspondence

Corresponds to `mrs3paper.tex` (`arXiv:2304.04092`, Section 3.2):
- Algorithm `\ref{algo:sss_solver}`: `Mrs3Iterate`, `mrs3Init`, `mrs3Step`, `mrs3Seq`,
  `mrs3Seq_invariants_of_ne_zero`, `lanczosBeta_succ_ne_zero_of_odd`, `ZSeq_ne_zero_of_lanczosBeta`,
  `mrs3Seq_minimalResidual_of_ne_zero`, `isGMRESSeq_mrs3Seq`, `mrs3Seq_x_eq_gmresIterate`,
  `norm_residual_mrs3Seq`.

## Formalization Notes

1. **Missing absolute value in stopping condition (Algorithm `\ref{algo:sss_solver}`, line 981)**:
   The pseudocode tests `While \varepsilon > \tau` without `|\cdot|`. Because `\varepsilon_j \le 0`
   for every step `j \ge 1` (whenever `\beta_k \ge 0`), any tolerance `\tau \ge 0` causes the
   uncorrected loop to terminate immediately after iteration `1` even when
   `\|\mathbf{r}_1\|_2 > \tau`. Witnessed on `finTwoShiftedWitness` (`\alpha = 2`,
   `\mathbf{b} = \mathbf{e}_0`, `\mathbf{x}_0 = \mathbf{0}`, `\tau = 1/4`) in
   `erratum_algo_eps_no_abs`.
2. **Incorrect Givens rotation order (Algorithm `\ref{algo:sss_solver}`, lines 991--993)**:
   The pseudocode computes `G_j = GivensRotation(\mathbf{u}_j, j, j + 1)` from the unrotated
   vector `[\mathbf{0}_{j-2}, \beta_j, \alpha, -\beta_{j+1}]^T` before applying `G_{j-1} G_{j-2}`.
   For `j \ge 2`, `G_{j-1}` modifies row `j`, so `G_j` must be formed from
   `G_{j-1} G_{j-2} [\mathbf{0}_{j-2}, \beta_j, \alpha, -\beta_{j+1}]^T` in order to annihilate row
   `j + 1`. Witnessed at `j = 2` on `1 + finThreeLanczosSkewWitness` (`\alpha = 1`,
   `\mathbf{b} = \mathbf{e}_0`) in `erratum_algo_givens_order`.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2304_04092

/-! ### 1. MRS^3 Algorithm and Global GMRES Equivalence -/

section Mrs3Algorithm

private lemma inv_toEuclideanLin_apply {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

/-- Finite short-recurrence iterate of the MRS^3 solver. -/
@[ext]
structure Mrs3Iterate (I : Type*) where
  /-- Current approximate solution `\mathbf{x}_j`. -/
  x : EuclideanSpace ℝ I
  /-- Previous normalized Lanczos vector `\mathbf{q}_{j-1}`. -/
  qPrev : EuclideanSpace ℝ I
  /-- Current unnormalized Lanczos residual `\mathbf{p}_j`. -/
  pCurr : EuclideanSpace ℝ I
  /-- Current Lanczos subdiagonal norm `\beta_j = \|\mathbf{p}_j\|_2`. -/
  βCurr : ℝ
  /-- Givens cosine `c_{j-2}` (`1` before step 2). -/
  cPrev2 : ℝ
  /-- Givens sine `s_{j-2}` (`0` before step 2). -/
  sPrev2 : ℝ
  /-- Givens cosine `c_{j-1}` (`1` before step 1). -/
  cPrev1 : ℝ
  /-- Givens sine `s_{j-1}` (`0` before step 1). -/
  sPrev1 : ℝ
  /-- Two-term direction vector `\mathbf{w}_{j-2}`. -/
  wPrev2 : EuclideanSpace ℝ I
  /-- Two-term direction vector `\mathbf{w}_{j-1}`. -/
  wPrev1 : EuclideanSpace ℝ I
  /-- Rotated residual scalar `\varepsilon_j` (`-\|\mathbf{r}_0\|_2` initially). -/
  ε : ℝ

/-- Initial iterate of the MRS^3 solver for `A x = b` from initial guess `x₀`. -/
def mrs3Init {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) : Mrs3Iterate I :=
  let r₀ := b - A.toEuclideanLin x₀
  ⟨x₀, 0, r₀, ‖r₀‖, 1, 0, 1, 0, 0, 0, -‖r₀‖⟩

/-- Definitional expansion of `mrs3Init`. -/
theorem mrs3Init_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    mrs3Init A b x₀ = let r₀ := b - A.toEuclideanLin x₀
      ⟨x₀, 0, r₀, ‖r₀‖, 1, 0, 1, 0, 0, 0, -‖r₀‖⟩ := by rfl

/-- Single iteration of the corrected MRS^3 solver (applying `G_{j-1} G_{j-2}` before forming
`G_j`, and freezing the iterate once `\varepsilon = 0`). -/
def mrs3Step {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (α : ℝ) (st : Mrs3Iterate I) : Mrs3Iterate I :=
  if st.ε = 0 then st
  else
    let qCurr := -(st.βCurr)⁻¹ • st.pCurr
    let pNext := S.toEuclideanLin qCurr - st.βCurr • st.qPrev
    let βNext := ‖pNext‖
    let u0 := st.sPrev2 * st.βCurr
    let u2Mid := -st.sPrev1 * (st.cPrev2 * st.βCurr) + st.cPrev1 * α
    let cCurr := Matrix.givensCos u2Mid (-βNext)
    let sCurr := Matrix.givensSin u2Mid (-βNext)
    let u2 := cCurr * u2Mid + sCurr * (-βNext)
    let wCurr := u2⁻¹ • (qCurr - u0 • st.wPrev2)
    ⟨st.x + (cCurr * st.ε) • wCurr, qCurr, pNext, βNext,
      st.cPrev1, st.sPrev1, cCurr, sCurr, st.wPrev1, wCurr, -sCurr * st.ε⟩

/-- Definitional expansion of `mrs3Step`. -/
theorem mrs3Step_def {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (α : ℝ) (st : Mrs3Iterate I) :
    mrs3Step S α st = if st.ε = 0 then st else
      let qCurr := -(st.βCurr)⁻¹ • st.pCurr
      let pNext := S.toEuclideanLin qCurr - st.βCurr • st.qPrev
      let βNext := ‖pNext‖
      let u0 := st.sPrev2 * st.βCurr
      let u2Mid := -st.sPrev1 * (st.cPrev2 * st.βCurr) + st.cPrev1 * α
      let cCurr := Matrix.givensCos u2Mid (-βNext)
      let sCurr := Matrix.givensSin u2Mid (-βNext)
      let u2 := cCurr * u2Mid + sCurr * (-βNext)
      let wCurr := u2⁻¹ • (qCurr - u0 • st.wPrev2)
      ⟨st.x + (cCurr * st.ε) • wCurr, qCurr, pNext, βNext,
        st.cPrev1, st.sPrev1, cCurr, sCurr, st.wPrev1, wCurr, -sCurr * st.ε⟩ := by rfl

/-- Sequence of iterates `mrs3Seq A \alpha b x₀ k` generated by the corrected MRS^3 algorithm on
`A x = b` with shift `\alpha` and initial guess `x₀`. -/
def mrs3Seq {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (α : ℝ) (b x₀ : EuclideanSpace ℝ I) : ℕ → Mrs3Iterate I
  | 0 => mrs3Init A b x₀
  | k + 1 => mrs3Step (A - α • 1) α (mrs3Seq A α b x₀ k)

/-- Definitional expansion of `mrs3Seq`. -/
theorem mrs3Seq_def {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (α : ℝ) (b x₀ : EuclideanSpace ℝ I) :
    mrs3Seq A α b x₀ = fun k ↦ match k with
      | 0 => mrs3Init A b x₀
      | k + 1 => mrs3Step (A - α • 1) α (mrs3Seq A α b x₀ k) := by funext k; cases k <;> rfl

@[simp, grind =]
theorem mrs3Seq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (α : ℝ) (b x₀ : EuclideanSpace ℝ I) :
    mrs3Seq A α b x₀ 0 = mrs3Init A b x₀ := by rfl

@[simp, grind =]
theorem mrs3Seq_succ {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (α : ℝ) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    mrs3Seq A α b x₀ (k + 1) = mrs3Step (A - α • 1) α (mrs3Seq A α b x₀ k) := by rfl

private lemma mrs3Step_of_eps_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (α : ℝ) {st : Mrs3Iterate I} (h : st.ε = 0) :
    mrs3Step S α st = st := by
  rw [mrs3Step_def]; split_ifs; rfl

/-- Once `\varepsilon_m = 0`, all subsequent states `mrs3Seq A \alpha b x₀ k` (`m \le k`) remain
frozen at step `m`. -/
theorem mrs3Seq_eq_of_eps_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (α : ℝ) (b x₀ : EuclideanSpace ℝ I) {m k : ℕ}
    (hmk : m ≤ k) (hm : (mrs3Seq A α b x₀ m).ε = 0) :
    mrs3Seq A α b x₀ k = mrs3Seq A α b x₀ m := by
  induction k, hmk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [mrs3Seq_succ, ih, mrs3Step_of_eps_eq_zero _ _ hm]

section Invariants

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma givensCos_sin_rot_of_sq_eq {u b z : ℝ} (hsum : ‖u‖ ^ 2 + ‖b‖ ^ 2 = z)
    (hne : ¬(u = 0 ∧ b = 0)) :
    Matrix.givensCos u b = u / Real.sqrt z ∧
      Matrix.givensSin u b = b / Real.sqrt z ∧
      Matrix.givensCos u b * u + Matrix.givensSin u b * b = Real.sqrt z := by
  have hsum' : u ^ 2 + b ^ 2 = z := by simpa [Real.norm_eq_abs] using hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.givensCos_def]; split_ifs with h
    · exact absurd h hne
    · simp [hsum']
  · rw [Matrix.givensSin_def]; split_ifs with h
    · exact absurd h hne
    · simp [hsum']
  · rw [Matrix.givensCos_mul_add_givensSin_mul, hsum, RCLike.ofReal_real_eq_id, id_eq]

private lemma mrs3Step_givensParams (α : ℝ) (β : ℕ → ℝ) (k : ℕ)
    (hZ : ∀ t, 2 ≤ t → t ≤ k + 2 → ZSeq α β t ≠ 0) :
    let c2 := if k < 2 then 1 else givensCosSeq α β (k - 1)
    let s1 := if k < 1 then 0 else givensSinSeq α β k
    let c1 := if k < 1 then 1 else givensCosSeq α β k
    let u2Mid := -s1 * (c2 * β (k + 1)) + c1 * α
    Matrix.givensCos u2Mid (-β (k + 2)) = givensCosSeq α β (k + 1) ∧
      Matrix.givensSin u2Mid (-β (k + 2)) = givensSinSeq α β (k + 1) ∧
      Matrix.givensCos u2Mid (-β (k + 2)) * u2Mid +
          Matrix.givensSin u2Mid (-β (k + 2)) * (-β (k + 2)) = Real.sqrt (ZSeq α β (k + 2)) := by
  intro c2 s1 c1 u2Mid
  have hzk2 : ZSeq α β (k + 2) ≠ 0 := hZ (k + 2) (by omega) le_rfl
  cases k with
  | zero =>
    have hu2 : u2Mid = α := by simp [u2Mid, c1, s1]
    have hsum : ‖α‖ ^ 2 + ‖-β 2‖ ^ 2 = ZSeq α β 2 := by
      rw [ZSeq_two, ZSeq_one]; simp [Real.norm_eq_abs]
    have hne : ¬(α = 0 ∧ -β 2 = 0) := by
      rintro ⟨h1, h2⟩; apply hzk2; rw [ZSeq_two, ZSeq_one, h1]; simp [show β 2 = 0 by linarith]
    obtain ⟨hc, hs, hr⟩ := givensCos_sin_rot_of_sq_eq hsum hne
    rw [hu2]
    refine ⟨?_, ?_, hr⟩
    · rw [hc, givensCosSeq_one]; split_ifs with hz0
      · exact absurd hz0 hzk2
      · rfl
    · rw [hs, givensSinSeq_def]; split_ifs with hz0
      · exact absurd hz0 hzk2
      · rfl
  | succ k' =>
    cases k' with
    | zero =>
      have hz2 : ZSeq α β 2 ≠ 0 := hZ 2 (le_refl 2) (by omega)
      have hz2_pos : 0 < ZSeq α β 2 := lt_of_le_of_ne (ZSeq_nonneg α β _) hz2.symm
      have hu2 : u2Mid = Real.sqrt (ZSeq α β 2) := by
        have hc1' : c1 = α / Real.sqrt (ZSeq α β 2) := by
          simp only [c1, show ¬((0 + 1 : ℕ) < 1) by decide, ↓reduceIte, zero_add, givensCosSeq_one]
          split_ifs with hz0
          · exact absurd hz0 hz2
          · rfl
        have hs1' : s1 = -β 2 / Real.sqrt (ZSeq α β 2) := by
          simp only [s1, show ¬((0 + 1 : ℕ) < 1) by decide, ↓reduceIte, zero_add,
            givensSinSeq_def, show (1 + 1 : ℕ) = 2 from rfl]
          split_ifs with hz0
          · exact absurd hz0 hz2
          · rfl
        have hc2' : c2 = 1 := by simp [c2]
        rw [show u2Mid = -s1 * (c2 * β 2) + c1 * α from rfl, hc1', hs1', hc2']
        have hnum : -(-β 2 / Real.sqrt (ZSeq α β 2)) * (1 * β 2) +
            (α / Real.sqrt (ZSeq α β 2)) * α = ZSeq α β 2 / Real.sqrt (ZSeq α β 2) := by
          rw [ZSeq_two, ZSeq_one]; ring
        rw [hnum, Real.div_sqrt]
      have hr3 : RSeq α β 3 = ZSeq α β 2 := RSeq_three_eq_ZSeq_two α β
      have hsum : ‖u2Mid‖ ^ 2 + ‖-β 3‖ ^ 2 = ZSeq α β 3 := by
        rw [hu2, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hz2_pos.le, Real.norm_eq_abs, sq_abs,
          neg_sq, ← hr3, ← ZSeq_eq_RSeq_add α β (by omega)]
      have hne : ¬(u2Mid = 0 ∧ -β 3 = 0) := by
        rintro ⟨h1, h2⟩; apply hzk2
        have h1' : ZSeq α β 2 = 0 := by rw [hu2] at h1; exact (Real.sqrt_eq_zero hz2_pos.le).mp h1
        rw [ZSeq_three, h1', zero_add]; simp [show β 3 = 0 by linarith]
      obtain ⟨hc, hs, hr⟩ := givensCos_sin_rot_of_sq_eq hsum hne
      refine ⟨?_, ?_, hr⟩
      · rw [hc, givensCosSeq_even α β (by decide)]; split_ifs with hz0
        · exact absurd hz0 hzk2
        · rw [hu2, ← hr3, Real.sqrt_div (RSeq_nonneg α β _)]
      · rw [hs, givensSinSeq_def]; split_ifs with hz0
        · exact absurd hz0 hzk2
        · rfl
    | succ m =>
      have hnot2 : ¬(m + 2 < 2) := by omega
      have hnot1 : ¬(m + 2 < 1) := by omega
      have hZ_prev : ∀ t, 2 ≤ t → t ≤ m + 3 → ZSeq α β t ≠ 0 := fun t ht1 ht2 ↦ hZ t ht1 (by omega)
      have hu2 : u2Mid = (if Even (m + 3) then 1 else if 0 ≤ α then 1 else -1) *
          Real.sqrt (RSeq α β (m + 4)) := by
        have hform := neg_beta_mul_givensCosSeq_mul_givensSinSeq_add_alpha_mul_givensCosSeq α β
          (j := m + 3) (by omega) hZ_prev
        rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega,
          show m + 3 + 1 = m + 4 by omega] at hform
        rw [← hform]
        simp only [u2Mid, c2, c1, s1, hnot2, hnot1, ↓reduceIte, show m + 2 - 1 = m + 1 by omega]
        ring
      set sgn : ℝ := if Even (m + 3) then 1 else if 0 ≤ α then 1 else -1
      have hsgn_sq : sgn ^ 2 = 1 := by simp only [sgn]; split_ifs <;> norm_num
      have hsum : ‖u2Mid‖ ^ 2 + ‖-β (m + 4)‖ ^ 2 = ZSeq α β (m + 4) := by
        rw [hu2, Real.norm_eq_abs, sq_abs, mul_pow, hsgn_sq, one_mul,
          Real.sq_sqrt (RSeq_nonneg α β _), Real.norm_eq_abs, sq_abs, neg_sq,
          ← ZSeq_eq_RSeq_add α β (by omega)]
      have hne : ¬(u2Mid = 0 ∧ -β (m + 4) = 0) := by
        rintro ⟨h1, h2⟩; apply hzk2
        have hu_sq : u2Mid ^ 2 + (-β (m + 4)) ^ 2 = 0 := by rw [h1, h2]; norm_num
        have hnorm_sq : ‖u2Mid‖ ^ 2 + ‖-β (m + 4)‖ ^ 2 = 0 := by
          simpa [Real.norm_eq_abs] using hu_sq
        linarith [hsum]
      obtain ⟨hc, hs, hr⟩ := givensCos_sin_rot_of_sq_eq hsum hne
      refine ⟨?_, ?_, hr⟩
      · rw [hc, hu2, givensCosSeq_def, show m + 2 + 1 + 1 = m + 4 from rfl,
          show m + 2 + 1 = m + 3 from rfl]
        split_ifs with hz0 he hα
        · exact absurd hz0 hzk2
        · rw [Real.sqrt_div (RSeq_nonneg α β _)]; simp only [sgn, he, ↓reduceIte]; ring
        · rw [Real.sqrt_div (RSeq_nonneg α β _)]
          simp only [sgn, he, hα, ↓reduceIte]; ring
        · rw [Real.sqrt_div (RSeq_nonneg α β _)]
          simp only [sgn, he, hα, ↓reduceIte]; ring
      · rw [hs, givensSinSeq_def, show m + 2 + 1 + 1 = m + 4 from rfl]
        split_ifs with hz0
        · exact absurd hz0 hzk2
        · rfl

/-- Exact step-by-step invariants matching `mrs3Seq` against `lanczosP`, `lanczosBeta`, `lanczosQ`,
`givensCosSeq`, `givensSinSeq`, `mrs3VecW`, `mrs3StepMu`, and `mrs3ResScalar` up to the happy
breakdown boundary (`\beta_t \ne 0` for `1 \le t \le k` and `Z_t \ne 0` for `2 \le t \le k + 1`). -/
theorem mrs3Seq_invariants_of_ne_zero (A : Matrix I I ℝ) (α : ℝ) (b x₀ : EuclideanSpace ℝ I) :
    ∀ k : ℕ,
      (∀ t, 1 ≤ t → t ≤ k → lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀) t ≠ 0) →
      (∀ t, 2 ≤ t → t ≤ k + 1 →
        ZSeq α (lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀)) t ≠ 0) →
      let S := A - α • 1
      let r₀ := b - A.toEuclideanLin x₀
      let β := lanczosBeta S r₀
      let st := mrs3Seq A α b x₀ k
      st.x = x₀ + ∑ i : Fin k, mrs3StepMu α β ‖r₀‖ ((i : ℕ) + 1) • mrs3VecW S α r₀ ((i : ℕ) + 1) ∧
        st.qPrev = lanczosQ S r₀ k ∧
        st.pCurr = lanczosP S r₀ (k + 1) ∧
        st.βCurr = β (k + 1) ∧
        st.cPrev2 = (if k < 2 then 1 else givensCosSeq α β (k - 1)) ∧
        st.sPrev2 = (if k < 2 then 0 else givensSinSeq α β (k - 1)) ∧
        st.cPrev1 = (if k < 1 then 1 else givensCosSeq α β k) ∧
        st.sPrev1 = (if k < 1 then 0 else givensSinSeq α β k) ∧
        st.wPrev2 = (if k < 1 then 0 else mrs3VecW S α r₀ (k - 1)) ∧
        st.wPrev1 = mrs3VecW S α r₀ k ∧
        st.ε = mrs3ResScalar α β ‖r₀‖ k
  | 0, _, _ => by simp [mrs3Seq_zero, mrs3Init_def, lanczosBeta_one]
  | k + 1, hβ, hZ => by
    intro S r₀ β st
    obtain ⟨ih_x, ih_q, ih_p, ih_β, ih_c2, ih_s2, ih_c1, ih_s1, ih_w2, ih_w1, ih_eps⟩ :=
      mrs3Seq_invariants_of_ne_zero A α b x₀ k (fun t ht1 ht2 ↦ hβ t ht1 (by omega))
        (fun t ht1 ht2 ↦ hZ t ht1 (by omega))
    have heps_ne : (mrs3Seq A α b x₀ k).ε ≠ 0 := by
      rw [ih_eps]
      exact mrs3ResScalar_ne_zero α β (by
        have h1 := hβ 1 (le_refl 1) (by omega)
        rwa [← lanczosBeta_one S r₀]) k (fun t ht1 ht2 ↦ hβ t (by omega) ht2)
        (fun t ht1 ht2 ↦ hZ t ht1 (by omega))
    obtain ⟨hcos, hsin, hu2⟩ := mrs3Step_givensParams α β k hZ
    set c2s := (mrs3Seq A α b x₀ k).cPrev2
    set s2s := (mrs3Seq A α b x₀ k).sPrev2
    set c1s := (mrs3Seq A α b x₀ k).cPrev1
    set s1s := (mrs3Seq A α b x₀ k).sPrev1
    set u2Mid := -s1s * (c2s * β (k + 1)) + c1s * α
    set cCurr := Matrix.givensCos u2Mid (-β (k + 2))
    set sCurr := Matrix.givensSin u2Mid (-β (k + 2))
    set u2 := cCurr * u2Mid + sCurr * (-β (k + 2))
    set wCurr := u2⁻¹ • (lanczosQ S r₀ (k + 1) -
      (s2s * β (k + 1)) • (mrs3Seq A α b x₀ k).wPrev2)
    have hcCurr : cCurr = givensCosSeq α β (k + 1) := by
      have hc := hcos; rw [← ih_c2, ← ih_s1, ← ih_c1] at hc; exact hc
    have hsCurr : sCurr = givensSinSeq α β (k + 1) := by
      have hs := hsin; rw [← ih_c2, ← ih_s1, ← ih_c1] at hs; exact hs
    have hu2_eq : u2 = Real.sqrt (ZSeq α β (k + 2)) := by
      have hu := hu2; rw [← ih_c2, ← ih_s1, ← ih_c1] at hu; exact hu
    have hw : (Real.sqrt (ZSeq α β (k + 2)))⁻¹ • (lanczosQ S r₀ (k + 1) -
        (s2s * β (k + 1)) • (mrs3Seq A α b x₀ k).wPrev2) = mrs3VecW S α r₀ (k + 1) := by
      rw [ih_s2, ih_w2]
      dsimp only [S, r₀, β]
      cases k with
      | zero => simp [mrs3VecW_one]
      | succ k' =>
        cases k' with
        | zero => simp [mrs3VecW_two]
        | succ m =>
          have hz_m2 :
              ZSeq α (lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀)) (m + 2) ≠ 0 :=
            hZ (m + 2) (by omega) (by omega)
          have hsin_m :
              givensSinSeq α (lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀)) (m + 1) =
                -lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀) (m + 2) /
                  Real.sqrt
                    (ZSeq α (lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀)) (m + 2)) := by
            rw [givensSinSeq_def, show m + 1 + 1 = m + 2 from rfl]
            split_ifs with h0
            · exact absurd h0 hz_m2
            · rfl
          have hnot2 : ¬(m + 2 < 2) := by omega
          have hnot1 : ¬(m + 2 < 1) := by omega
          simp only [hnot2, hnot1, ↓reduceIte, show m + 2 - 1 = m + 1 by omega, hsin_m,
            div_mul_eq_mul_div, show m + 2 + 1 = m + 3 by omega,
            show m + 2 + 2 = m + 4 by omega, mrs3VecW_add_three]
    have hwCurr : wCurr = mrs3VecW S α r₀ (k + 1) := by
      dsimp only [wCurr]; rw [hu2_eq]; exact hw
    have hstep : st = ⟨(mrs3Seq A α b x₀ k).x + (cCurr * (mrs3Seq A α b x₀ k).ε) • wCurr,
        lanczosQ S r₀ (k + 1), lanczosP S r₀ (k + 2), β (k + 2),
        c1s, s1s, cCurr, sCurr, (mrs3Seq A α b x₀ k).wPrev1, wCurr,
        -sCurr * (mrs3Seq A α b x₀ k).ε⟩ := by
      dsimp only [st]
      rw [mrs3Seq_succ, mrs3Step_def]
      split_ifs with h0
      · exact absurd h0 heps_ne
      · dsimp only [S, r₀, β]
        rw [ih_q, ih_p, ih_β, ← lanczosQ_succ (A - α • 1) (b - A.toEuclideanLin x₀) k,
          ← lanczosP_add_two (A - α • 1) (b - A.toEuclideanLin x₀) k,
          ← lanczosBeta_def (A - α • 1) (b - A.toEuclideanLin x₀) (k + 2)]
    rw [hstep]
    refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hwCurr, ?_⟩
    · dsimp only [S, r₀, β] at hcCurr hwCurr ih_x ih_eps ⊢
      rw [hcCurr, hwCurr, ih_x, ih_eps, add_assoc]
      congr 1
      rw [Fin.sum_univ_castSucc, Fin.val_last, mrs3StepMu_succ]
      simp
    · simpa [Nat.succ_lt_succ_iff] using ih_c1
    · simpa [Nat.succ_lt_succ_iff] using ih_s1
    · simp [hcCurr]
    · simp [hsCurr]
    · dsimp only [S, r₀]; simp [ih_w1]
    · dsimp only [S, r₀, β] at hsCurr ih_eps ⊢
      rw [hsCurr, ih_eps, mrs3ResScalar_succ]

/-- **Odd-step breakdown obstruction (`\alpha = 0`)**: if `S` is skew-symmetric and invertible,
then SSS Lanczos cannot experience happy breakdown at any odd step `2 * m + 1`
(`\beta_{2 m + 2} \ne 0` whenever `\beta_1, \dots, \beta_{2 m + 1} \ne 0`). -/
theorem lanczosBeta_succ_ne_zero_of_odd {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (hunit : IsUnit S) (p₁ : EuclideanSpace ℝ I) (m : ℕ)
    (hβ : ∀ k, 1 ≤ k → k ≤ 2 * m + 1 → lanczosBeta S p₁ k ≠ 0) :
    lanczosBeta S p₁ (2 * m + 2) ≠ 0 := by
  intro h0
  set j : ℕ := 2 * m + 1
  set Q := lanczosMatQ S p₁ j
  set T := (extendedRitz 0 (lanczosBeta S p₁) j).topSquare
  have hTQ : Qᵀ * S * Q = T := by
    have h := transpose_lanczosMatQ_mul_mul 0 hS hβ
    simpa [j, Q, T] using h
  have hT_skew : IsSkewSymm T := hTQ ▸ hS.conjTranspose_mul_mul Q
  have hdet_neg : T.det = -T.det := by
    calc T.det = Tᵀ.det := (Matrix.det_transpose T).symm
      _ = (-T).det := by rw [hT_skew.transpose_eq]
      _ = (-1 : ℝ) ^ Fintype.card (Fin j) * T.det := Matrix.det_neg T
      _ = -T.det := by simp [j, pow_add, pow_mul]
  have hdet0 : T.det = 0 := by linarith
  have hT_nunit : ¬ IsUnit T := fun hu ↦ ((Matrix.isUnit_iff_isUnit_det T).mp hu).ne_zero hdet0
  have hT_ninj : ¬ Function.Injective T.mulVec := by
    rwa [Matrix.mulVec_injective_iff_isUnit]
  obtain ⟨y₁, y₂, heq, hne⟩ : ∃ y₁ y₂ : Fin j → ℝ, T *ᵥ y₁ = T *ᵥ y₂ ∧ y₁ ≠ y₂ := by
    by_contra h; push Not at h; exact hT_ninj fun a b hab ↦ h a b hab
  set y : Fin j → ℝ := y₁ - y₂
  have hy_ne : y ≠ 0 := sub_ne_zero.mpr hne
  have hTy : T *ᵥ y = 0 := by simp [y, Matrix.mulVec_sub, heq]
  have hSQ : S * Q = Q * T := by
    have h := mul_lanczosMatQ_eq_topSquare 0 S p₁ (j := j) h0
    simpa [j, Q, T] using h
  have hSQy : S *ᵥ (Q *ᵥ y) = 0 := by
    rw [Matrix.mulVec_mulVec, hSQ, ← Matrix.mulVec_mulVec, hTy, Matrix.mulVec_zero]
  have hQy_ne : Q *ᵥ y ≠ 0 := fun hQ0 ↦ hy_ne (by
    calc y = (1 : Matrix (Fin j) (Fin j) ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
      _ = (Qᵀ * Q) *ᵥ y := by rw [transpose_lanczosMatQ_mul_self hS hβ]
      _ = Qᵀ *ᵥ (Q *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hQ0, Matrix.mulVec_zero])
  exact hQy_ne (Matrix.mulVec_injective_iff_isUnit.mpr hunit (by rw [hSQy, Matrix.mulVec_zero]))

/-- Nonvanishing of `ZSeq α (lanczosBeta S p₁) t` for `2 ≤ t ≤ k + 1` whenever `S` is
skew-symmetric, `α • 1 + S` is invertible, and `β_1, …, β_k ≠ 0`. -/
theorem ZSeq_ne_zero_of_lanczosBeta (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (hunit : IsUnit (α • (1 : Matrix I I ℝ) + S)) (p₁ : EuclideanSpace ℝ I) {k : ℕ}
    (hβ : ∀ t, 1 ≤ t → t ≤ k → lanczosBeta S p₁ t ≠ 0) :
    ∀ t, 2 ≤ t → t ≤ k + 1 → ZSeq α (lanczosBeta S p₁) t ≠ 0 := by
  intro t ht2 htk
  by_cases hα : α ≠ 0
  · exact (ZSeq_pos_of_alpha_ne_zero hα _ (by omega)).ne'
  · push Not at hα
    have hunitS : IsUnit S := by simpa [hα] using hunit
    rcases le_or_gt t k with hle | hgt
    · exact (ZSeq_pos_of_ne_zero α _ ht2 (fun m hm1 hm2 ↦ hβ m (by omega) (by omega))
        (Or.inr (Or.inr (hβ t (by omega) hle)))).ne'
    · have hteq : t = k + 1 := by omega
      subst hteq
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hodd : Odd (k + 1) := by rw [hm]; exact ⟨m, by omega⟩
        exact (ZSeq_pos_of_ne_zero α _ ht2 (fun s hs1 hs2 ↦ hβ s (by omega) (by omega))
          (Or.inr (Or.inl ⟨hodd, by omega⟩))).ne'
      · have hk_eq : k = 2 * m + 1 := by omega
        have hβ_next : lanczosBeta S p₁ (2 * m + 2) ≠ 0 :=
          lanczosBeta_succ_ne_zero_of_odd hS hunitS p₁ m (fun s hs1 hs2 ↦ hβ s hs1 (by omega))
        rw [show k + 1 = 2 * m + 2 by omega]
        exact (ZSeq_pos_of_ne_zero α _ (by omega) (fun s hs1 hs2 ↦ hβ s (by omega) (by omega))
          (Or.inr (Or.inr hβ_next))).ne'

/-- Pre-breakdown minimal-residual optimality, Krylov membership, and residual scalar identity for
`mrs3Seq A α b x₀ j` when `IsShiftedSkewSymm A α`, `IsUnit A`, and `β_1, …, β_j ≠ 0`. -/
theorem mrs3Seq_minimalResidual_of_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I) {j : ℕ}
    (hβ : ∀ k, 1 ≤ k → k ≤ j → lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀) k ≠ 0) :
    let st := mrs3Seq A α b x₀ j
    st.x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ∧
      st.ε = mrs3ResScalar α (lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀))
        ‖b - A.toEuclideanLin x₀‖ j ∧
      ‖b - A.toEuclideanLin st.x‖ = |st.ε| ∧
      ∀ y : EuclideanSpace ℝ I,
        y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j →
          ‖b - A.toEuclideanLin st.x‖ ≤ ‖b - A.toEuclideanLin y‖ := by
  have hS : IsSkewSymm (A - α • 1) := isShiftedSkewSymm_iff_sub_isSkewSymm.mp hA
  have hA_eq : α • (1 : Matrix I I ℝ) + (A - α • 1) = A := add_sub_cancel _ _
  have hunit' : IsUnit (α • (1 : Matrix I I ℝ) + (A - α • 1)) := by rwa [hA_eq]
  have hZ := ZSeq_ne_zero_of_lanczosBeta α hS hunit' (b - A.toEuclideanLin x₀) hβ
  have hinv := mrs3Seq_invariants_of_ne_zero A α b x₀ j hβ hZ
  have hsum := sum_mrs3StepMu_smul_mrs3VecW_eq α hS b x₀ (j := j)
    (by simpa [hA_eq] using hβ) (by simpa [hA_eq] using hZ)
  rcases hsum with ⟨_, _, hres, hmem, hmin⟩
  rw [hA_eq] at hres hmem hmin
  dsimp only at hinv hres hmem hmin
  refine ⟨?_, hinv.2.2.2.2.2.2.2.2.2.2, ?_, fun y hy ↦ ?_⟩
  · rwa [hinv.1]
  · rw [hinv.1, hinv.2.2.2.2.2.2.2.2.2.2, hres]
  · rw [hinv.1]; exact hmin y hy

private lemma mrs3ResScalar_eq_zero_of_le (α : ℝ) (β : ℕ → ℝ) (ρ₀ : ℝ) :
    ∀ {m k : ℕ}, m ≤ k → mrs3ResScalar α β ρ₀ m = 0 → mrs3ResScalar α β ρ₀ k = 0
  | m, k, hmk, hm => by
    induction k, hmk using Nat.le_induction with
    | base => exact hm
    | succ k _ ih => rw [mrs3ResScalar_succ, ih, mul_zero]

private lemma mrs3Seq_global_props {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    let β := lanczosBeta (A - α • 1) r₀
    let st := mrs3Seq A α b x₀ k
    st.x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧
      (∀ y : EuclideanSpace ℝ I, y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k →
        ‖b - A.toEuclideanLin st.x‖ ≤ ‖b - A.toEuclideanLin y‖) ∧
      st.ε = mrs3ResScalar α β ‖r₀‖ k ∧
      ‖b - A.toEuclideanLin st.x‖ = |st.ε| := by
  intro r₀ β st
  by_cases hβ : ∀ t, 1 ≤ t → t ≤ k → β t ≠ 0
  · obtain ⟨hmem, heps, hnorm, hmin⟩ := mrs3Seq_minimalResidual_of_ne_zero hA hunit b x₀ hβ
    exact ⟨hmem, hmin, heps, hnorm⟩
  · push Not at hβ
    classical
    let t₀ := Nat.find hβ
    have ht₀ : 1 ≤ t₀ ∧ t₀ ≤ k ∧ β t₀ = 0 := Nat.find_spec hβ
    have hprev : ∀ s, 1 ≤ s → s < t₀ → β s ≠ 0 := fun s hs1 hlt h0 ↦
      Nat.find_min hβ hlt ⟨hs1, hlt.le.trans ht₀.2.1, h0⟩
    rcases eq_or_lt_of_le ht₀.1 with ht1 | ht2
    · have hr0 : r₀ = 0 := by
        have h1 : β 1 = 0 := ht1 ▸ ht₀.2.2
        simpa [β, lanczosBeta_one] using h1
      have hε0 : (mrs3Seq A α b x₀ 0).ε = 0 := by
        change (mrs3Init A b x₀).ε = 0
        rw [mrs3Init_def]
        dsimp only
        change -‖r₀‖ = 0
        rw [hr0, norm_zero, neg_zero]
      have hst : st = mrs3Seq A α b x₀ 0 := mrs3Seq_eq_of_eps_eq_zero A α b x₀ (Nat.zero_le k) hε0
      have hx0 : st.x = x₀ := by rw [hst, mrs3Seq_zero, mrs3Init_def]
      have hrs : mrs3ResScalar α β ‖r₀‖ k = 0 :=
        mrs3ResScalar_eq_zero_of_le α β ‖r₀‖ (Nat.zero_le k) (by simp [hr0])
      rw [hx0, sub_self]
      refine ⟨Submodule.zero_mem _, fun y _ ↦ ?_, by rw [hst, hε0, hrs], ?_⟩
      · change ‖r₀‖ ≤ _; rw [hr0, norm_zero]; exact norm_nonneg _
      · change ‖r₀‖ = |st.ε|; rw [hst, hε0, hr0, norm_zero, abs_zero]
    · set m : ℕ := t₀ - 2
      have hm_eq : m + 2 = t₀ := by omega
      have hmk : m + 1 ≤ k := by omega
      obtain ⟨hmem, heps, hnorm, _⟩ := mrs3Seq_minimalResidual_of_ne_zero hA hunit b x₀
        (j := m + 1) (fun s hs1 hs2 ↦ hprev s hs1 (by omega))
      have hrs_m1 : mrs3ResScalar α β ‖r₀‖ (m + 1) = 0 :=
        mrs3ResScalar_succ_eq_zero_of_beta_eq_zero α β ‖r₀‖ (hm_eq ▸ ht₀.2.2)
      have heps_m1 : (mrs3Seq A α b x₀ (m + 1)).ε = 0 := by rw [heps, hrs_m1]
      have hst : st = mrs3Seq A α b x₀ (m + 1) := mrs3Seq_eq_of_eps_eq_zero A α b x₀ hmk heps_m1
      have hnorm0 : ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ (m + 1)).x‖ = 0 := by
        rw [hnorm, heps_m1, abs_zero]
      have hrs_k : mrs3ResScalar α β ‖r₀‖ k = 0 :=
        mrs3ResScalar_eq_zero_of_le α β ‖r₀‖ hmk hrs_m1
      rw [hst]
      refine ⟨Module.End.krylovSubspace_mono A.toEuclideanLin r₀ hmk hmem,
        fun y _ ↦ by rw [hnorm0]; exact norm_nonneg _,
        by rw [heps_m1, hrs_k],
        by rw [hnorm, heps_m1]⟩

/-- Global `Matrix.IsGMRESSeq` equivalence for `mrs3Seq` across all shifts `\alpha \in \mathbb{R}`
whenever `A` is shifted skew-symmetric and invertible. -/
theorem isGMRESSeq_mrs3Seq {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I) :
    A.IsGMRESSeq b x₀ (fun k ↦ (mrs3Seq A α b x₀ k).x) := by
  rw [Matrix.isGMRESSeq_iff]
  refine ⟨rfl, fun k ↦ ?_⟩
  obtain ⟨hmem, hmin, _, _⟩ := mrs3Seq_global_props hA hunit b x₀ k
  exact ⟨hmem, hmin⟩

/-- Global iterate coincidence `(mrs3Seq A α b x₀ k).x = A.gmresIterate b x₀ k` for all
`\alpha \in \mathbb{R}` whenever `A` is shifted skew-symmetric and invertible. -/
theorem mrs3Seq_x_eq_gmresIterate {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (mrs3Seq A α b x₀ k).x = A.gmresIterate b x₀ k := by
  have hseq := isGMRESSeq_mrs3Seq hA hunit b x₀
  have hseq2 := (Matrix.isGMRESSeq_iff.mp hseq).2
  set xm := (mrs3Seq A α b x₀ k).x
  set xg := A.gmresIterate b x₀ k
  set r₀ := b - A.toEuclideanLin x₀
  set u := b - A.toEuclideanLin xm
  set v := b - A.toEuclideanLin xg
  have hnorm_eq : ‖u‖ = ‖v‖ := hseq.norm_residual_eq_gmresIterate hunit k
  have hmid_mem : (2⁻¹ : ℝ) • (xm + xg) - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k := by
    have hdiff : (2⁻¹ : ℝ) • (xm + xg) - x₀ = (2⁻¹ : ℝ) • ((xm - x₀) + (xg - x₀)) := by
      simp only [smul_add]; module
    rw [hdiff]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hseq2 k).1
      (Matrix.gmresIterate_sub_mem_krylovSubspace hunit b x₀ k))
  have hmid_le : ‖u‖ ≤ ‖b - A.toEuclideanLin ((2⁻¹ : ℝ) • (xm + xg))‖ := (hseq2 k).2 _ hmid_mem
  have huv_add : u + v = (2 : ℝ) • (b - A.toEuclideanLin ((2⁻¹ : ℝ) • (xm + xg))) := by
    simp only [u, v, map_smul, map_add]; module
  have hnorm_add : 2 * ‖u‖ ≤ ‖u + v‖ := by
    rw [huv_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hmid_le (by norm_num)
  have hpar := parallelogram_law_with_norm ℝ u v
  have hsq_add : 4 * ‖u‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hnorm_add 2]
  have huv_zero : u - v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by have hnv : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by rw [hnorm_eq]
        linarith [hpar, hsq_add, hnv]) (sq_nonneg _)))
  have hA_diff : A.toEuclideanLin (xm - xg) = 0 := by
    have hsub : u - v = A.toEuclideanLin xg - A.toEuclideanLin xm := by simp only [u, v]; abel
    rw [huv_zero, eq_comm, sub_eq_zero] at hsub
    rw [map_sub, sub_eq_zero, hsub]
  exact sub_eq_zero.mp (calc
    xm - xg = A⁻¹.toEuclideanLin (A.toEuclideanLin (xm - xg)) :=
      (inv_toEuclideanLin_apply hunit (xm - xg)).1.symm
    _ = 0 := by rw [hA_diff, map_zero])

/-- Global residual norm and rotated scalar identity for `mrs3Seq` across all
`\alpha \in \mathbb{R}` whenever `A` is shifted skew-symmetric and invertible. -/
theorem norm_residual_mrs3Seq {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (mrs3Seq A α b x₀ k).ε = mrs3ResScalar α (lanczosBeta (A - α • 1) (b - A.toEuclideanLin x₀))
        ‖b - A.toEuclideanLin x₀‖ k ∧
      ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ k).x‖ = |(mrs3Seq A α b x₀ k).ε| :=
  ⟨(mrs3Seq_global_props hA hunit b x₀ k).2.2.1, (mrs3Seq_global_props hA hunit b x₀ k).2.2.2⟩

end Invariants

end Mrs3Algorithm

/-! ### 2. Source Algorithm Errata Counterexamples and Benchmarks -/

section ErrataAndBenchmarks

/-- Uncorrected column update from the published `MRS^3` algorithm at 0-based step `m` (1-based
`j = m + 1`): forms `G_j` from the unrotated `(j, j + 1)` pair `(\alpha, -\beta_{j+1})` before
applying `G_{j-1} G_{j-2}` to `[\mathbf{0}_{j-2}, \beta_j, \alpha, -\beta_{j+1}]^T`. -/
def mrs3RawUpdate (α : ℝ) (β : ℕ → ℝ) (m : ℕ) : Fin (m + 2) → ℝ :=
  let u0 := ritzCol α β (Fin.last m : Fin (m + 1))
  let Gprev2 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    if h : 2 ≤ m then givensStepMat (m + 2) α β (m - 2) (by omega) else 1
  let Gprev1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    if h : 1 ≤ m then givensStepMat (m + 2) α β (m - 1) (by omega) else 1
  let GRaw : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    Matrix.givensMatrix ⟨m, by omega⟩ ⟨m + 1, by omega⟩
      (Matrix.givensCos α (-β (m + 2))) (Matrix.givensSin α (-β (m + 2)))
  (GRaw * Gprev1 * Gprev2) *ᵥ u0

/-- Definitional expansion of `mrs3RawUpdate`. -/
theorem mrs3RawUpdate_def (α : ℝ) (β : ℕ → ℝ) (m : ℕ) :
    mrs3RawUpdate α β m =
      let u0 := ritzCol α β (Fin.last m : Fin (m + 1))
      let Gprev2 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        if h : 2 ≤ m then givensStepMat (m + 2) α β (m - 2) (by omega) else 1
      let Gprev1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        if h : 1 ≤ m then givensStepMat (m + 2) α β (m - 1) (by omega) else 1
      let GRaw : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        Matrix.givensMatrix ⟨m, by omega⟩ ⟨m + 1, by omega⟩
          (Matrix.givensCos α (-β (m + 2))) (Matrix.givensSin α (-β (m + 2)))
      (GRaw * Gprev1 * Gprev2) *ᵥ u0 := by rfl

private lemma e0_mrs3_step1 (α : ℝ) :
    let r₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let β := lanczosBeta finTwoSkewWitness r₀
    ‖r₀‖ = 1 ∧ β 1 = 1 ∧ β 2 = 1 ∧ β 3 = 0 ∧
      ZSeq α β 2 = α ^ 2 + 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hr0_norm : ‖e0‖ = 1 := by simp [e0]
  have hβ1 : lanczosBeta finTwoSkewWitness e0 1 = 1 := by
    rw [lanczosBeta_one, hr0_norm]
  have hq1 : lanczosQ finTwoSkewWitness e0 1 = -e0 := by
    rw [lanczosQ_succ, lanczosP_one, hβ1, inv_one, neg_smul, one_smul]
  have hp2 : lanczosP finTwoSkewWitness e0 2 = -e1 := by
    rw [lanczosP_add_two, lanczosQ_zero, smul_zero, sub_zero, hq1, map_neg]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [e0, e1, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hp2_norm : ‖-e1‖ = 1 := by simp [e1]
  have hβ2 : lanczosBeta finTwoSkewWitness e0 2 = 1 := by
    rw [lanczosBeta_def, hp2, hp2_norm]
  have hq2 : lanczosQ finTwoSkewWitness e0 2 = e1 := by
    rw [lanczosQ_succ, hβ2, hp2, inv_one, neg_smul, one_smul, neg_neg]
  have hp3 : lanczosP finTwoSkewWitness e0 3 = 0 := by
    rw [lanczosP_add_two, hq1, hq2, hβ2, one_smul]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [e0, e1, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hβ3 : lanczosBeta finTwoSkewWitness e0 3 = 0 := by
    rw [lanczosBeta_def, hp3, norm_zero]
  have hZ2 : ZSeq α (lanczosBeta finTwoSkewWitness e0) 2 = α ^ 2 + 1 := by
    rw [ZSeq_two, ZSeq_one, hβ2, one_pow]
  exact ⟨hr0_norm, hβ1, hβ2, hβ3, hZ2⟩

/-- **Unsigned stopping-test counterexample**: on `finTwoShiftedWitness = 2 • I +
finTwoSkewWitness` (`\alpha = 2`) with `\mathbf{b} = \mathbf{e}_0`, `\mathbf{x}_0 = \mathbf{0}`,
and tolerance `\tau = 1 / 4`, the true residual norm at step 1 is `1 / \sqrt{5} > 1 / 4`, yet the
scalar `\varepsilon_1 = -1 / \sqrt{5} < 0 < 1 / 4` fails the unsigned test `\varepsilon > \tau`. -/
theorem erratum_algo_eps_no_abs :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let st1 := mrs3Seq finTwoShiftedWitness 2 e0 0 1
    let τ : ℝ := 1 / 4
    ‖e0 - finTwoShiftedWitness.toEuclideanLin st1.x‖ = 1 / Real.sqrt 5 ∧
      τ < ‖e0 - finTwoShiftedWitness.toEuclideanLin st1.x‖ ∧
      st1.ε = -1 / Real.sqrt 5 ∧
      ¬ (st1.ε > τ) := by
  intro e0 st1 τ
  obtain ⟨hr0, _, hβ2, _, hZ2⟩ := e0_mrs3_step1 2
  have hS : finTwoShiftedWitness - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      finTwoSkewWitness := by rw [finTwoShiftedWitness_def]; simp
  have hnr := norm_residual_mrs3Seq isShiftedSkewSymm_finTwoShiftedWitness
    isUnit_finTwoShiftedWitness e0 0 1
  have hr0_eq : e0 - finTwoShiftedWitness.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) = e0 := by
    simp
  have hs1 : givensSinSeq 2 (lanczosBeta finTwoSkewWitness e0) 1 = -1 / Real.sqrt 5 := by
    rw [givensSinSeq_def, show (1 + 1 : ℕ) = 2 from rfl, hZ2, show (2 : ℝ) ^ 2 + 1 = 5 by norm_num]
    split_ifs with h0
    · norm_num at h0
    · rw [hβ2]
  have hε1 : st1.ε = -1 / Real.sqrt 5 := by
    have h1 := hnr.1
    dsimp only [st1] at h1 ⊢
    rw [hS, hr0_eq, hr0, mrs3ResScalar_succ, mrs3ResScalar_zero, hs1] at h1
    rw [h1]; ring
  have hnorm1 : ‖e0 - finTwoShiftedWitness.toEuclideanLin st1.x‖ = 1 / Real.sqrt 5 := by
    rw [hnr.2, hε1, abs_div, abs_neg, abs_one, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  have hgt : τ < 1 / Real.sqrt 5 := by
    have hlt : Real.sqrt 5 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hpos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    nlinarith [τ]
  have hle : ¬ (st1.ε > τ) := by
    have hpos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hneg : st1.ε < 0 := by rw [hε1]; exact div_neg_of_neg_of_pos (by norm_num) hpos
    dsimp only [τ]; linarith
  exact ⟨hnorm1, hnorm1 ▸ hgt, hε1, hle⟩

/-- **Givens-order counterexample**: on `(1 : ℝ) • 1 + finThreeLanczosSkewWitness` (`\alpha = 1`,
`\mathbf{b} = \mathbf{e}_0`) at step `j = 2` (`m = 1`), the uncorrected Givens update
`mrs3RawUpdate` leaves bottom entry `(2 \sqrt{2} - 2) / \sqrt{5} \ne 0`, whereas the corrected
order gives `rotatedRitz 1 \beta 2 2 1 = 0`. -/
theorem erratum_algo_givens_order :
    let S := finThreeLanczosSkewWitness
    let p₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let β := lanczosBeta S p₁
    (mrs3RawUpdate 1 β 1) 2 = (2 * Real.sqrt 2 - 2) / Real.sqrt 5 ∧
      (mrs3RawUpdate 1 β 1) 2 ≠ 0 ∧
      rotatedRitz 1 β 2 2 1 = 0 := by
  intro S p₁ β
  have hp1_norm : ‖p₁‖ = 1 := by simp [p₁]
  have hq1 : lanczosQ S p₁ 1 = EuclideanSpace.single 0 (-1) := by
    rw [lanczosQ_succ, lanczosBeta_one, hp1_norm, lanczosP_one]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [p₁, EuclideanSpace.single]
  have hp2 : lanczosP S p₁ 2 = EuclideanSpace.single 1 (-1) := by
    rw [lanczosP_add_two, lanczosQ_zero, smul_zero, sub_zero, hq1]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [S, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hβ2 : lanczosBeta S p₁ 2 = 1 := by rw [lanczosBeta_def, hp2]; simp
  have hq2 : lanczosQ S p₁ 2 = EuclideanSpace.single 1 1 := by
    rw [lanczosQ_succ, show (1 + 1 : ℕ) = 2 from rfl, hβ2, hp2]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hp3 : lanczosP S p₁ 3 = EuclideanSpace.single 2 2 := by
    rw [lanczosP_add_two, hq1, hq2, show (1 + 1 : ℕ) = 2 from rfl, hβ2, one_smul]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [S, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hβ3 : lanczosBeta S p₁ 3 = 2 := by rw [lanczosBeta_def, hp3]; simp
  have hZ2 : ZSeq 1 (lanczosBeta S p₁) 2 = 2 := by
    rw [ZSeq_two, ZSeq_one, hβ2]; norm_num
  have hc1 : givensCosSeq 1 β 1 = 1 / Real.sqrt 2 := by
    dsimp only [β]
    rw [givensCosSeq_one, hZ2]
    split_ifs with h0
    · norm_num at h0
    · rfl
  have hs1 : givensSinSeq 1 β 1 = -1 / Real.sqrt 2 := by
    dsimp only [β]
    rw [givensSinSeq_def, show (1 + 1 : ℕ) = 2 from rfl, hZ2]
    split_ifs with h0
    · norm_num at h0
    · rw [hβ2]
  have hne_raw : ¬((1 : ℝ) = 0 ∧ (-β 3 : ℝ) = 0) := by rintro ⟨h1, _⟩; norm_num at h1
  have hc_raw : Matrix.givensCos 1 (-β 3) = 1 / Real.sqrt 5 := by
    dsimp only [β]
    rw [Matrix.givensCos_def]; split_ifs with h
    · exact absurd h hne_raw
    · simp [hβ3]; norm_num
  have hs_raw : Matrix.givensSin 1 (-β 3) = -2 / Real.sqrt 5 := by
    dsimp only [β]
    rw [Matrix.givensSin_def]; split_ifs with h
    · exact absurd h hne_raw
    · simp [hβ3]; norm_num
  have hraw : (mrs3RawUpdate 1 β 1) 2 = (2 * Real.sqrt 2 - 2) / Real.sqrt 5 := by
    rw [mrs3RawUpdate_def]
    simp only [show ¬(2 ≤ (1 : ℕ)) by decide, show (1 : ℕ) ≤ 1 by decide, ↓reduceDIte,
      Matrix.mul_one, show (1 : ℕ) + 2 = 3 from rfl, ← Matrix.mulVec_mulVec]
    set v1 := givensStepMat 3 1 β 0 (by decide) *ᵥ ritzCol 1 β (Fin.last 1 : Fin 2)
    have hu0_0 : ritzCol 1 β (Fin.last 1 : Fin 2) 0 = 1 := by
      have h : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
      dsimp only [β]
      rw [ritzCol_apply, h, extendedRitz_apply_superdiag 1 (lanczosBeta S p₁) (by decide),
        Fin.val_zero, hβ2]
    have hu0_1 : ritzCol 1 β (Fin.last 1 : Fin 2) 1 = 1 := by
      have h : (1 : Fin 3) = (Fin.last 1 : Fin 2).castSucc := rfl
      rw [ritzCol_apply, h, extendedRitz_apply_castSucc]
    have hu0_2 : ritzCol 1 β (Fin.last 1 : Fin 2) 2 = -2 := by
      have h : (2 : Fin 3) = (Fin.last 1 : Fin 2).succ := rfl
      dsimp only [β]
      rw [ritzCol_apply, h, extendedRitz_apply_succ, Fin.val_last, hβ3]
    have hv1_1 : v1 1 = Real.sqrt 2 := by
      have h1 : (1 : Fin 3) = ⟨0 + 1, by decide⟩ := rfl
      dsimp only [v1]
      rw [h1, givensStepMat_mulVec_snd, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
        show (⟨0 + 1, by decide⟩ : Fin 3) = 1 from rfl, hu0_0, hu0_1, hc1, hs1]
      have hmul : -(-1 / Real.sqrt 2) * 1 + 1 / Real.sqrt 2 * 1 = 2 / Real.sqrt 2 := by ring
      rw [hmul, Real.div_sqrt]
    have hv1_2 : v1 2 = -2 := by
      dsimp only [v1]
      rw [givensStepMat_mulVec_of_ne 3 1 β (by decide) _ (by decide) (by decide), hu0_2]
    change (Matrix.givensMatrix (1 : Fin 3) 2 (Matrix.givensCos 1 (-β 3))
        (Matrix.givensSin 1 (-β 3)) *ᵥ v1) 2 = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.givensMatrix_def]
    simp only [Matrix.of_apply, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, hc_raw, hs_raw,
      hv1_1, hv1_2, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      star_trivial]
    ring
  have hraw_ne : (mrs3RawUpdate 1 β 1) 2 ≠ 0 := by
    rw [hraw]
    refine div_ne_zero ?_ (Real.sqrt_pos.mpr (by norm_num)).ne'
    intro h0
    have h21 : Real.sqrt 2 = 1 := by linarith
    have h2 : (2 : ℝ) = 1 := by
      have := congrArg (· ^ 2) h21
      rwa [Real.sq_sqrt (by norm_num), one_pow] at this
    norm_num at h2
  have hrot0 : rotatedRitz 1 β 2 2 1 = 0 := by
    have hZ : ∀ k, 2 ≤ k → k ≤ 2 → ZSeq 1 β k ≠ 0 := fun k hk1 hk2 ↦ by
      have : k = 2 := by omega
      subst this; dsimp only [β]; rw [hZ2]; norm_num
    exact rotatedRitz_bottom_row_of_hZ 1 β 2 hZ 1
  exact ⟨hraw, hraw_ne, hrot0⟩

/-- Positive `MRS^3` benchmarks on `Fin 2` (`\alpha = 0` and `\alpha = 2`) and `Fin 3`
(`\alpha = 1`), confirming GMRES coincidence, step-1 skew-symmetric stagnation, and exact finite
termination. -/
theorem mrs3_positive_benchmarks (b₂ x₂₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ((mrs3Seq finTwoSkewWitness 0 b₂ x₂₀ k).x = finTwoSkewWitness.gmresIterate b₂ x₂₀ k ∧
      (mrs3Seq finTwoSkewWitness 0 e0 0 1).x = 0 ∧
      ‖e0 - finTwoSkewWitness.toEuclideanLin (mrs3Seq finTwoSkewWitness 0 e0 0 1).x‖ = 1 ∧
      ‖e0 - finTwoSkewWitness.toEuclideanLin (mrs3Seq finTwoSkewWitness 0 e0 0 2).x‖ = 0) ∧
    ((mrs3Seq finTwoShiftedWitness 2 b₂ x₂₀ k).x = finTwoShiftedWitness.gmresIterate b₂ x₂₀ k ∧
      ‖e0 - finTwoShiftedWitness.toEuclideanLin
        (mrs3Seq finTwoShiftedWitness 2 e0 0 2).x‖ = 0) ∧
    (let A₃ := (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + finThreeLanczosSkewWitness
      let b₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      ‖b₃ - A₃.toEuclideanLin (mrs3Seq A₃ 1 b₃ 0 3).x‖ = 0 ∧
        (mrs3Seq A₃ 1 b₃ 0 3).ε = 0) := by
  intro e0
  have hunit0 : IsUnit finTwoSkewWitness := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp
  have hgmres0 := isGMRESSeq_mrs3Seq isShiftedSkewSymm_finTwoSkewWitness_zero hunit0 e0 0
  have hx1_0 : (mrs3Seq finTwoSkewWitness 0 e0 0 1).x = 0 := by
    obtain ⟨_, _, _, _, hZ2⟩ := e0_mrs3_step1 0
    have hS : finTwoSkewWitness - (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        finTwoSkewWitness := by simp
    have hβnz : ∀ t, 1 ≤ t → t ≤ 1 →
        lanczosBeta (finTwoSkewWitness - (0 : ℝ) • 1)
          (e0 - finTwoSkewWitness.toEuclideanLin 0) t ≠ 0 := fun t ht1 ht2 ↦ by
      have : t = 1 := by omega
      subst this; simp [e0]
    have hZnz : ∀ t, 2 ≤ t → t ≤ 2 →
        ZSeq 0 (lanczosBeta (finTwoSkewWitness - (0 : ℝ) • 1)
          (e0 - finTwoSkewWitness.toEuclideanLin 0)) t ≠ 0 := fun t ht1 ht2 ↦ by
      have : t = 2 := by omega
      subst this
      intro h0
      simp only [hS, map_zero, sub_zero] at h0
      rw [hZ2] at h0
      norm_num at h0
    have hinv := mrs3Seq_invariants_of_ne_zero finTwoSkewWitness 0 e0 0 1 hβnz hZnz
    have hc1 : givensCosSeq 0 (lanczosBeta finTwoSkewWitness e0) 1 = 0 := by
      rw [givensCosSeq_one, hZ2]; norm_num
    rw [hinv.1, zero_add, Fin.sum_univ_one]
    simp [mrs3StepMu_succ, hc1]
  have hnr1_0 :
      ‖e0 - finTwoSkewWitness.toEuclideanLin (mrs3Seq finTwoSkewWitness 0 e0 0 1).x‖ = 1 := by
    rw [hx1_0, map_zero, sub_zero]
    exact (e0_mrs3_step1 0).1
  have hnr2_0 :
      ‖e0 - finTwoSkewWitness.toEuclideanLin (mrs3Seq finTwoSkewWitness 0 e0 0 2).x‖ = 0 := by
    rw [hgmres0.norm_residual_eq_gmresIterate hunit0 2,
      Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hunit0 e0 0 (by simp),
      norm_zero]
  have hnr2_2 : ‖e0 - finTwoShiftedWitness.toEuclideanLin
      (mrs3Seq finTwoShiftedWitness 2 e0 0 2).x‖ = 0 := by
    rw [(isGMRESSeq_mrs3Seq isShiftedSkewSymm_finTwoShiftedWitness isUnit_finTwoShiftedWitness
        e0 0).norm_residual_eq_gmresIterate isUnit_finTwoShiftedWitness 2,
      Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le
        isUnit_finTwoShiftedWitness e0 0 (by simp), norm_zero]
  have hA₃ : IsShiftedSkewSymm
      ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + finThreeLanczosSkewWitness) 1 :=
    isShiftedSkewSymm_smul_one_add 1 isSkewSymm_finThreeLanczosSkewWitness
  have hunit3 : IsUnit
      ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + finThreeLanczosSkewWitness) :=
    hA₃.isUnit_of_ne_zero one_ne_zero
  let b₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hnr3 : ‖b₃ - ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      finThreeLanczosSkewWitness).toEuclideanLin
      (mrs3Seq ((1 : ℝ) • 1 + finThreeLanczosSkewWitness) 1 b₃ 0 3).x‖ = 0 := by
    rw [(isGMRESSeq_mrs3Seq hA₃ hunit3 b₃ 0).norm_residual_eq_gmresIterate hunit3 3,
      Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hunit3 b₃ 0 (by simp), norm_zero]
  have hε3 : (mrs3Seq ((1 : ℝ) • 1 + finThreeLanczosSkewWitness) 1 b₃ 0 3).ε = 0 := by
    have hnr := (norm_residual_mrs3Seq hA₃ hunit3 b₃ 0 3).2
    rw [hnr3, eq_comm, abs_eq_zero] at hnr
    exact hnr
  exact ⟨⟨mrs3Seq_x_eq_gmresIterate isShiftedSkewSymm_finTwoSkewWitness_zero hunit0 b₂ x₂₀ k,
      hx1_0, hnr1_0, hnr2_0⟩,
    ⟨mrs3Seq_x_eq_gmresIterate isShiftedSkewSymm_finTwoShiftedWitness isUnit_finTwoShiftedWitness
      b₂ x₂₀ k, hnr2_2⟩,
    hnr3, hε3⟩

end ErrataAndBenchmarks

end Papers.arxiv_2304_04092
