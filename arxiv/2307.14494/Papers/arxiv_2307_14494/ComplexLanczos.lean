module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, Vladimir Rokhlin, "Finding
   roots of complex analytic functions via generalized colleague matrices", arXiv:2307.14494,
   https://arxiv.org/abs/2307.14494, DOI: https://doi.org/10.1007/s10444-024-10174-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14494.ComplexBilinear

/-!
# Complex Symmetric Lanczos Orthogonalization

This module formalizes the three-term complex Lanczos recurrence and establishes the exact
$w$-self-adjointness hypothesis required for complex $w$-orthonormality in Section 2.3 of
Hanwen Zhang and Vladimir Rokhlin, *Finding roots of complex analytic functions via generalized
colleague matrices* (`arXiv:2307.14494`), under standard Lean axioms.

## Main declarations

* `Complex.lanczosVec`, `Complex.lanczosAlpha`, `Complex.lanczosResidual`, `Complex.lanczosBeta`:
  constructive complex Lanczos iteration from weights $w$, starting vector $b$, and matrix $Z$.
* `Complex.exists_counterexample_lanczos_unsymmetric_weights`: three-dimensional counterexample
  showing that unweighted symmetry $Z = Z^T$ with non-constant weights does not suffice for complex
  orthonormality of the three-term Lanczos recurrence.
* `Complex.isComplexOrthonormal_of_lanczos_recurrence`, `Complex.isComplexOrthonormal_lanczosVec`,
  `Complex.lanczosVec_three_term_recurrence`, `Complex.exists_lanczos_orthonormal_three_term`:
  branch-independent and constructive complex Lanczos three-term orthogonality theorems under
  $w$-self-adjointness.

## Source correspondence

* Section 2.3 (`\label{eq:mult}`–`\label{eq:initial}`, `main.tex:294-337`).

## Formalization Notes

* `\label{lem:lanczos}` (`main.tex:315-337`) assumes unweighted symmetry $Z = Z^T$ instead of
  $w$-self-adjointness $(W Z)^T = W Z$ (`W = Matrix.diagonal w`). See
  `Complex.exists_counterexample_lanczos_unsymmetric_weights` and `README.md#formalization-notes`.
-/

public section

namespace Complex

open scoped Matrix

/-- Internal recursion state `(q_{j-1}, q_j, β_j)` of the complex Lanczos iteration. -/
private noncomputable def lanczosState {m : ℕ} (w b : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) : ℕ → (Fin m → ℂ) × (Fin m → ℂ) × ℂ
  | 0 => (0, (weightedQuasiNorm w b)⁻¹ • b, 0)
  | j + 1 =>
    let s := lanczosState w b Z j
    let qPrev := s.1
    let qCurr := s.2.1
    let betaPrev := s.2.2
    let alphaCurr := weightedBilin w qCurr (Z *ᵥ qCurr)
    let resCurr := Z *ᵥ qCurr - betaPrev • qPrev - alphaCurr • qCurr
    let betaCurr := weightedQuasiNorm w resCurr
    (qCurr, betaCurr⁻¹ • resCurr, betaCurr)

/-- Constructive complex Lanczos vector sequence $q_j \in \mathbb{C}^m$ initialized by
$q_0 = [b]_w^{-1} b$ and updated by $q_{j+1} = \beta_{j+1}^{-1} v_j$. -/
noncomputable def lanczosVec {m : ℕ} (w b : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) : Fin m → ℂ :=
  (lanczosState w b Z j).2.1

/-- Constructive complex Lanczos diagonal recurrence coefficient
$\alpha_{j+1} = [q_j, Z q_j]_w$ (0-indexed at $j \in \mathbb{N}$). -/
noncomputable def lanczosAlpha {m : ℕ} (w b : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) : ℂ :=
  weightedBilin w (lanczosVec w b Z j) (Z *ᵥ lanczosVec w b Z j)

/-- Constructive unnormalized Lanczos residual vector
$v_j = Z q_j - \beta_j q_{j-1} - \alpha_{j+1} q_j$ (with $\beta_0 q_{-1} = 0$ at $j = 0$). -/
noncomputable def lanczosResidual {m : ℕ} (w b : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) : Fin m → ℂ :=
  Z *ᵥ lanczosVec w b Z j -
    (lanczosState w b Z j).2.2 • (lanczosState w b Z j).1 -
    lanczosAlpha w b Z j • lanczosVec w b Z j

/-- Constructive complex Lanczos off-diagonal recurrence coefficient $\beta_{j+1} = [v_j]_w$
(0-indexed at $j \in \mathbb{N}$). -/
noncomputable def lanczosBeta {m : ℕ} (w b : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) : ℂ :=
  weightedQuasiNorm w (lanczosResidual w b Z j)

@[simp, grind =]
theorem lanczosVec_zero {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    lanczosVec w b Z 0 = (weightedQuasiNorm w b)⁻¹ • b := by
  rfl

@[simp, grind =]
theorem lanczosVec_succ {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosVec w b Z (j + 1) = (lanczosBeta w b Z j)⁻¹ • lanczosResidual w b Z j := by
  rfl

theorem lanczosVec_def {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosVec w b Z j =
      if j = 0 then (weightedQuasiNorm w b)⁻¹ • b
      else (lanczosBeta w b Z (j - 1))⁻¹ • lanczosResidual w b Z (j - 1) := by
  cases j with
  | zero => simp
  | succ k => simp

theorem lanczosAlpha_def {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosAlpha w b Z j = weightedBilin w (lanczosVec w b Z j) (Z *ᵥ lanczosVec w b Z j) := by
  rfl

@[simp, grind =]
theorem lanczosAlpha_apply {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosAlpha w b Z j = weightedBilin w (lanczosVec w b Z j) (Z *ᵥ lanczosVec w b Z j) := by
  rfl

@[simp, grind =]
theorem lanczosResidual_zero {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) :
    lanczosResidual w b Z 0 =
      Z *ᵥ lanczosVec w b Z 0 - lanczosAlpha w b Z 0 • lanczosVec w b Z 0 := by
  simp [lanczosResidual, lanczosState]

@[simp, grind =]
theorem lanczosResidual_succ {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosResidual w b Z (j + 1) =
      Z *ᵥ lanczosVec w b Z (j + 1) -
        lanczosBeta w b Z j • lanczosVec w b Z j -
        lanczosAlpha w b Z (j + 1) • lanczosVec w b Z (j + 1) := by
  rfl

theorem lanczosResidual_def {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosResidual w b Z j =
      Z *ᵥ lanczosVec w b Z j -
        (if j = 0 then 0 else lanczosBeta w b Z (j - 1) • lanczosVec w b Z (j - 1)) -
        lanczosAlpha w b Z j • lanczosVec w b Z j := by
  cases j with
  | zero => simp
  | succ k => simp

theorem lanczosBeta_def {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosBeta w b Z j = weightedQuasiNorm w (lanczosResidual w b Z j) := by
  rfl

@[simp, grind =]
theorem lanczosBeta_apply {m : ℕ} (w b : Fin m → ℂ) (Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ) :
    lanczosBeta w b Z j = weightedQuasiNorm w (lanczosResidual w b Z j) := by
  rfl

/-- Counterexample showing that unweighted symmetry $Z = Z^T$ without $w$-symmetry
$(\mathrm{diag}(w)\, Z)^T = \mathrm{diag}(w)\, Z$ fails to preserve complex $w$-orthogonality in the
three-term Lanczos process: for $m = 3$, $n = 2$, $w = (1, 2, 1)^T$, $b = (1, 0, 0)^T$, and the
symmetric tridiagonal adjacency matrix $Z$ on $\{0, 1, 2\}$, no breakdown occurs, yet
$[q_0, q_2]_w \ne 0$ and no $w$-orthonormal three-term recurrence sequence starting along $b$
exists for any choice of square-root branches. -/
theorem exists_counterexample_lanczos_unsymmetric_weights :
    ∃ (w b : Fin 3 → ℂ) (Z : Matrix (Fin 3) (Fin 3) ℂ),
      Z.IsSymm ∧
      weightedQuasiNorm w b ≠ 0 ∧
      lanczosBeta w b Z 0 ≠ 0 ∧
      lanczosBeta w b Z 1 ≠ 0 ∧
      weightedBilin w (lanczosVec w b Z 0) (lanczosVec w b Z 2) ≠ 0 ∧
      ¬ ∃ (q : Fin 3 → Fin 3 → ℂ) (α β : Fin 2 → ℂ) (bNorm : ℂ),
          bNorm ^ 2 = weightedNormSq w b ∧
          bNorm ≠ 0 ∧
          q 0 = bNorm⁻¹ • b ∧
          IsComplexOrthonormal w q ∧
          Z *ᵥ q 0 = α 0 • q 0 + β 0 • q 1 ∧
          Z *ᵥ q 1 = β 0 • q 0 + α 1 • q 1 + β 1 • q 2 := by
  let w : Fin 3 → ℂ := ![1, 2, 1]
  let b : Fin 3 → ℂ := ![1, 0, 0]
  let Z : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℂ)
      else 0
  have hwb : weightedNormSq w b = 1 := by
    simp [weightedNormSq_def, weightedBilin_def, Fin.sum_univ_three, w, b]
  have hq0 : lanczosVec w b Z 0 = ![1, 0, 0] := by
    simp [lanczosVec_zero, weightedQuasiNorm_def, hwb, b]
  have hZq0 : Z *ᵥ lanczosVec w b Z 0 = ![0, 1, 0] := by
    rw [hq0]; ext i; fin_cases i <;> simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hα0 : lanczosAlpha w b Z 0 = 0 := by
    rw [lanczosAlpha_apply, hZq0, hq0]; simp [weightedBilin_def, Fin.sum_univ_three, w]
  have hv0 : lanczosResidual w b Z 0 = ![0, 1, 0] := by
    rw [lanczosResidual_zero, hZq0, hα0, zero_smul, sub_zero]
  let β0 : ℂ := lanczosBeta w b Z 0
  have hβ0_sq : β0 ^ 2 = 2 := by
    change weightedQuasiNorm w (lanczosResidual w b Z 0) ^ 2 = 2
    rw [weightedQuasiNorm_sq, hv0]
    simp [weightedNormSq_def, weightedBilin_def, Fin.sum_univ_three, w]
  have hβ0_ne : β0 ≠ 0 := by intro h0; rw [h0] at hβ0_sq; norm_num at hβ0_sq
  have hq1 : lanczosVec w b Z 1 = ![0, β0⁻¹, 0] := by
    rw [lanczosVec_succ, hv0]; ext i; fin_cases i <;> simp [β0]
  have hZq1 : Z *ᵥ lanczosVec w b Z 1 = ![β0⁻¹, 0, β0⁻¹] := by
    rw [hq1]; ext i; fin_cases i <;> simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hα1 : lanczosAlpha w b Z 1 = 0 := by
    rw [lanczosAlpha_apply, hZq1, hq1]; simp [weightedBilin_def, Fin.sum_univ_three, w]
  have hv1 : lanczosResidual w b Z 1 = ![β0⁻¹ - β0, 0, β0⁻¹] := by
    rw [lanczosResidual_succ, hZq1, hq0, hα1, zero_smul, sub_zero]
    ext i; fin_cases i <;> simp [β0]
  have hdiff : β0⁻¹ - β0 = -β0⁻¹ := by
    apply mul_left_cancel₀ hβ0_ne
    calc β0 * (β0⁻¹ - β0) = β0 * β0⁻¹ - β0 ^ 2 := by ring
      _ = 1 - 2 := by rw [mul_inv_cancel₀ hβ0_ne, hβ0_sq]
      _ = -(β0 * β0⁻¹) := by rw [mul_inv_cancel₀ hβ0_ne]; ring
      _ = β0 * (-β0⁻¹) := by ring
  have hv1_norm : weightedNormSq w (lanczosResidual w b Z 1) = 1 := by
    rw [hv1, hdiff]
    simp only [weightedNormSq_def, weightedBilin_def, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, w]
    calc 1 * -β0⁻¹ * -β0⁻¹ + 2 * 0 * 0 + 1 * β0⁻¹ * β0⁻¹ = 2 * (β0 ^ 2)⁻¹ := by ring
      _ = 2 * (2 : ℂ)⁻¹ := by rw [hβ0_sq]
      _ = 1 := by norm_num
  have hβ1 : lanczosBeta w b Z 1 = 1 := by
    rw [lanczosBeta_apply, weightedQuasiNorm_def, hv1_norm, complexSqrt_one]
  refine ⟨w, b, Z, ?_, ?_, hβ0_ne, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Z]
  · rw [ne_eq, weightedQuasiNorm_eq_zero_iff, hwb]; exact one_ne_zero
  · rw [hβ1]; exact one_ne_zero
  · have hq2 : lanczosVec w b Z 2 = ![-β0⁻¹, 0, β0⁻¹] := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, lanczosVec_succ, hβ1, inv_one, one_smul, hv1, hdiff]
    rw [hq0, hq2]
    simp only [weightedBilin_def, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, w, mul_zero, zero_mul, add_zero, one_mul]
    exact neg_ne_zero.mpr (inv_ne_zero hβ0_ne)
  · rintro ⟨q, α, β, bNorm, hbNorm_sq, _, hq0', horth, hrec0, hrec1⟩
    rw [hwb] at hbNorm_sq
    have hq0_vec : q 0 = ![bNorm⁻¹, 0, 0] := by
      rw [hq0']; ext i; fin_cases i <;> simp [b]
    have hZq0' : Z *ᵥ q 0 = ![0, bNorm⁻¹, 0] := by
      rw [hq0_vec]; ext i; fin_cases i <;> simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hα0' : α 0 = 0 := by
      have hp := congr_arg (weightedBilin w (q 0)) hrec0
      rw [weightedBilin_add_right, weightedBilin_smul_right, weightedBilin_smul_right,
        horth.apply_self 0, horth.apply_ne (by decide : (0 : Fin 3) ≠ 1), hZq0', hq0_vec] at hp
      simpa [weightedBilin_def, Fin.sum_univ_three, w] using hp.symm
    have hβ0q1 : β 0 • q 1 = ![0, bNorm⁻¹, 0] := by
      have h := hrec0; rw [hα0', zero_smul, zero_add, hZq0'] at h; exact h.symm
    have hβ0_sq_two : β 0 ^ 2 = 2 := by
      have hn := congr_arg (weightedNormSq w) hβ0q1
      rw [weightedNormSq_smul, weightedNormSq_def, horth.apply_self 1, mul_one] at hn
      rw [hn]
      simp only [weightedNormSq_def, weightedBilin_def, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, w]
      calc
        1 * 0 * 0 + 2 * bNorm⁻¹ * bNorm⁻¹ + 1 * 0 * 0 = 2 * (bNorm ^ 2)⁻¹ := by ring
        _ = 2 * (1 : ℂ)⁻¹ := by rw [hbNorm_sq]
        _ = 2 := by norm_num
    have hq0_Zq1 : weightedBilin w (q 0) (Z *ᵥ q 1) = β 0 := by
      rw [hrec1, weightedBilin_add_right, weightedBilin_add_right, weightedBilin_smul_right,
        weightedBilin_smul_right, weightedBilin_smul_right, horth.apply_self 0,
        horth.apply_ne (by decide : (0 : Fin 3) ≠ 1),
        horth.apply_ne (by decide : (0 : Fin 3) ≠ 2)]
      ring
    have hβ0_sq_one : β 0 ^ 2 = 1 := by
      have hZsmul : Z *ᵥ (β 0 • q 1) = ![bNorm⁻¹, 0, bNorm⁻¹] := by
        rw [hβ0q1]
        ext i
        fin_cases i <;> simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      calc
        β 0 ^ 2 = β 0 * weightedBilin w (q 0) (Z *ᵥ q 1) := by rw [hq0_Zq1, sq]
        _ = weightedBilin w (q 0) (β 0 • (Z *ᵥ q 1)) := (weightedBilin_smul_right _ _ _ _).symm
        _ = weightedBilin w (q 0) (Z *ᵥ (β 0 • q 1)) := by rw [Matrix.mulVec_smul]
        _ = (bNorm ^ 2)⁻¹ := by
          rw [hq0_vec, hZsmul]
          simp only [weightedBilin_def, Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, w]
          ring
        _ = 1 := by rw [hbNorm_sq, inv_one]
    have h21 : (2 : ℂ) = 1 := hβ0_sq_two.symm.trans hβ0_sq_one
    norm_num at h21

private lemma lanczos_orth_lt {m n : ℕ} {w : Fin m → ℂ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : ∀ u v : Fin m → ℂ, weightedBilin w (Z *ᵥ u) v = weightedBilin w u (Z *ᵥ v))
    {q : Fin (n + 1) → Fin m → ℂ} {α β : Fin n → ℂ}
    (hunit : ∀ i : Fin (n + 1), weightedBilin w (q i) (q i) = 1)
    (hα : ∀ j : Fin n, α j = weightedBilin w (q j.castSucc) (Z *ᵥ q j.castSucc))
    (hq_succ : ∀ j : Fin n,
      q j.succ =
        (β j)⁻¹ •
          (Z *ᵥ q j.castSucc -
            (if hj : 1 ≤ (j : ℕ) then
              β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
            else 0) -
            α j • q j.castSucc))
    (hrec : ∀ j : Fin n,
      Z *ᵥ q j.castSucc =
        (if hj : 1 ≤ (j : ℕ) then
          β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
        else 0) +
        α j • q j.castSucc +
        β j • q j.succ) :
    ∀ k : ℕ, ∀ hk : k < n + 1, ∀ i : ℕ, ∀ _ : i < k,
      weightedBilin w (q ⟨i, by omega⟩) (q ⟨k, hk⟩) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk i hi
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j < n := by omega
    let jFin : Fin n := ⟨j, hj⟩
    have hsucc_eq : (⟨j + 1, hk⟩ : Fin (n + 1)) = jFin.succ := rfl
    rw [hsucc_eq, hq_succ jFin, weightedBilin_smul_right]
    suffices hres :
        weightedBilin w (q ⟨i, by omega⟩)
          (Z *ᵥ q jFin.castSucc -
            (if hj1 : 1 ≤ (jFin : ℕ) then
              β ⟨(jFin : ℕ) - 1, by omega⟩ • q ⟨(jFin : ℕ) - 1, by omega⟩
            else 0) -
            α jFin • q jFin.castSucc) = 0 by
      rw [hres, mul_zero]
    rw [weightedBilin_sub_right, weightedBilin_sub_right, weightedBilin_smul_right]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hij_eq | hij
    · subst i
      have hprev :
          weightedBilin w (q jFin.castSucc)
            (if hj1 : 1 ≤ (jFin : ℕ) then
              β ⟨(jFin : ℕ) - 1, by omega⟩ • q ⟨(jFin : ℕ) - 1, by omega⟩
            else 0) = 0 := by
        split_ifs with hj1
        · have hj1_nat : 1 ≤ j := hj1
          rw [weightedBilin_smul_right, weightedBilin_comm]
          have horth_jm1 := ih j (by omega) (by omega) (j - 1) (by omega)
          change weightedBilin w (q ⟨j - 1, by omega⟩) (q jFin.castSucc) = 0 at horth_jm1
          rw [horth_jm1, mul_zero]
        · simp
      change weightedBilin w (q jFin.castSucc) (Z *ᵥ q jFin.castSucc) -
          weightedBilin w (q jFin.castSucc)
            (if hj1 : 1 ≤ (jFin : ℕ) then
              β ⟨(jFin : ℕ) - 1, by omega⟩ • q ⟨(jFin : ℕ) - 1, by omega⟩
            else 0) -
          α jFin * weightedBilin w (q jFin.castSucc) (q jFin.castSucc) = 0
      rw [← hα jFin, hprev, hunit jFin.castSucc, mul_one, sub_zero, sub_self]
    · let iFin : Fin n := ⟨i, by omega⟩
      have hij_orth : weightedBilin w (q iFin.castSucc) (q jFin.castSucc) = 0 :=
        ih j (by omega) (by omega) i hij
      have hZ_swap :
          weightedBilin w (q iFin.castSucc) (Z *ᵥ q jFin.castSucc) =
            weightedBilin w (Z *ᵥ q iFin.castSucc) (q jFin.castSucc) := by
        rw [weightedBilin_comm, hZ, weightedBilin_comm]
      have hj1 : 1 ≤ (jFin : ℕ) := by change 1 ≤ j; omega
      have hprev_i :
          weightedBilin w
            (if hi1 : 1 ≤ (iFin : ℕ) then
              β ⟨(iFin : ℕ) - 1, by omega⟩ • q ⟨(iFin : ℕ) - 1, by omega⟩
            else 0)
            (q jFin.castSucc) = 0 := by
        split_ifs with hi1
        · rw [weightedBilin_smul_left]
          have horth_im1 := ih j (by omega) (by omega) (i - 1) (by omega)
          change weightedBilin w (q ⟨i - 1, by omega⟩) (q jFin.castSucc) = 0 at horth_im1
          rw [horth_im1, mul_zero]
        · simp
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with hij1 | hij2
      · have hi_jm1 : i = j - 1 := by omega
        have hisucc : iFin.succ = jFin.castSucc := by
          ext
          simpa [iFin, jFin, Fin.val_succ, Fin.val_castSucc] using hij1
        have hiFin_eq : iFin = ⟨(jFin : ℕ) - 1, by omega⟩ := by
          ext
          exact hi_jm1
        have hfirst :
            weightedBilin w (q iFin.castSucc) (Z *ᵥ q jFin.castSucc) = β iFin := by
          rw [hZ_swap, hrec iFin, weightedBilin_add_left, weightedBilin_add_left,
            weightedBilin_smul_left, weightedBilin_smul_left, hprev_i, hij_orth, hisucc,
            hunit jFin.castSucc]
          ring
        have hsecond :
            weightedBilin w (q iFin.castSucc)
              (if hj1' : 1 ≤ (jFin : ℕ) then
                β ⟨(jFin : ℕ) - 1, by omega⟩ • q ⟨(jFin : ℕ) - 1, by omega⟩
              else 0) = β iFin := by
          simp only [hj1, ↓reduceDIte, weightedBilin_smul_right, ← hiFin_eq]
          have hq_eq : (⟨(jFin : ℕ) - 1, by omega⟩ : Fin (n + 1)) = iFin.castSucc := by
            ext
            exact hi_jm1.symm
          rw [hq_eq, hunit iFin.castSucc, mul_one]
        change weightedBilin w (q iFin.castSucc) (Z *ᵥ q jFin.castSucc) -
            weightedBilin w (q iFin.castSucc)
              (if hj1' : 1 ≤ (jFin : ℕ) then
                β ⟨(jFin : ℕ) - 1, by omega⟩ • q ⟨(jFin : ℕ) - 1, by omega⟩
              else 0) -
            α jFin * weightedBilin w (q iFin.castSucc) (q jFin.castSucc) = 0
        rw [hfirst, hsecond, hij_orth, mul_zero, sub_self, sub_zero]
      · have hisucc_orth : weightedBilin w (q iFin.succ) (q jFin.castSucc) = 0 :=
          ih j (by omega) (by omega) (i + 1) hij2
        have hfirst :
            weightedBilin w (q iFin.castSucc) (Z *ᵥ q jFin.castSucc) = 0 := by
          rw [hZ_swap, hrec iFin, weightedBilin_add_left, weightedBilin_add_left,
            weightedBilin_smul_left, weightedBilin_smul_left, hprev_i, hij_orth, hisucc_orth]
          ring
        have hsecond :
            weightedBilin w (q iFin.castSucc)
              (if hj1' : 1 ≤ (jFin : ℕ) then
                β ⟨(jFin : ℕ) - 1, by omega⟩ • q ⟨(jFin : ℕ) - 1, by omega⟩
              else 0) = 0 := by
          simp only [hj1, ↓reduceDIte, weightedBilin_smul_right]
          have horth_jm1 := ih (j - 1) (by omega) (by omega) i (by omega)
          change weightedBilin w (q iFin.castSucc)
            (q ⟨(jFin : ℕ) - 1, by omega⟩) = 0 at horth_jm1
          rw [horth_jm1, mul_zero]
        change weightedBilin w (q iFin.castSucc) (Z *ᵥ q jFin.castSucc) -
            weightedBilin w (q iFin.castSucc)
              (if hj1' : 1 ≤ (jFin : ℕ) then
                β ⟨(jFin : ℕ) - 1, by omega⟩ • q ⟨(jFin : ℕ) - 1, by omega⟩
              else 0) -
            α jFin * weightedBilin w (q iFin.castSucc) (q jFin.castSucc) = 0
        rw [hfirst, hsecond, hij_orth, mul_zero, sub_self, sub_zero]

/-- Branch-independent complex symmetric Lanczos theorem: for any $w$-self-adjoint matrix $Z$ and
any nonzero choices of square-root branches $b_{\mathrm{norm}}$ for $[b, b]_w$ and $\beta_j$ for the
squared residual quasi-norms, the resulting vectors $q_0, \ldots, q_n \in \mathbb{C}^m$ are complex
$w$-orthonormal, satisfy the three-term recurrence, and obey $n + 1 \le m$. -/
theorem isComplexOrthonormal_of_lanczos_recurrence {m n : ℕ} {w b : Fin m → ℂ}
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : ∀ u v : Fin m → ℂ, weightedBilin w (Z *ᵥ u) v = weightedBilin w u (Z *ᵥ v))
    {q : Fin (n + 1) → Fin m → ℂ} {α β : Fin n → ℂ} {bNorm : ℂ}
    (hbNorm_sq : bNorm ^ 2 = weightedNormSq w b) (hbNorm : bNorm ≠ 0)
    (hq0 : q 0 = bNorm⁻¹ • b)
    (hα : ∀ j : Fin n, α j = weightedBilin w (q j.castSucc) (Z *ᵥ q j.castSucc))
    (hβ_sq : ∀ j : Fin n,
      β j ^ 2 =
        weightedNormSq w
          (Z *ᵥ q j.castSucc -
            (if hj : 1 ≤ (j : ℕ) then
              β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
            else 0) -
            α j • q j.castSucc))
    (hβ_ne : ∀ j : Fin n, β j ≠ 0)
    (hq_succ : ∀ j : Fin n,
      q j.succ =
        (β j)⁻¹ •
          (Z *ᵥ q j.castSucc -
            (if hj : 1 ≤ (j : ℕ) then
              β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
            else 0) -
            α j • q j.castSucc)) :
    IsComplexOrthonormal w q ∧
      (∀ j : Fin n,
        Z *ᵥ q j.castSucc =
          (if hj : 1 ≤ (j : ℕ) then
            β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
          else 0) +
          α j • q j.castSucc +
          β j • q j.succ) ∧
      n + 1 ≤ m := by
  have hrec : ∀ j : Fin n,
      Z *ᵥ q j.castSucc =
        (if hj : 1 ≤ (j : ℕ) then
          β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
        else 0) +
        α j • q j.castSucc +
        β j • q j.succ := by
    intro j
    have hsmul : β j • q j.succ =
        Z *ᵥ q j.castSucc -
          (if hj : 1 ≤ (j : ℕ) then
            β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
          else 0) -
          α j • q j.castSucc := by
      rw [hq_succ j, smul_smul, mul_inv_cancel₀ (hβ_ne j), one_smul]
    rw [hsmul]
    abel
  have hunit : ∀ i : Fin (n + 1), weightedBilin w (q i) (q i) = 1 := by
    refine Fin.cases ?_ (fun j ↦ ?_)
    · rw [hq0, ← weightedNormSq_def, weightedNormSq_smul, ← hbNorm_sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 hbNorm)]
    · rw [hq_succ j, ← weightedNormSq_def, weightedNormSq_smul, ← hβ_sq j, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 (hβ_ne j))]
  have horth_lt := lanczos_orth_lt hZ hunit hα hq_succ hrec
  have horth : IsComplexOrthonormal w q := by
    refine isComplexOrthonormal_iff.mpr ⟨hunit, fun a b hab ↦ ?_⟩
    rcases lt_trichotomy (a : ℕ) (b : ℕ) with hlt | heq | hgt
    · exact horth_lt b b.isLt a hlt
    · exact absurd (Fin.ext heq) hab
    · rw [weightedBilin_comm]
      exact horth_lt a a.isLt b hgt
  exact ⟨horth, hrec, horth.card_le⟩

private lemma lanczosResidual_eq_sub {m n : ℕ} (w b : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) (j : Fin n) :
    lanczosResidual w b Z j =
      Z *ᵥ lanczosVec w b Z j.castSucc -
        (if _ : 1 ≤ (j : ℕ) then
          lanczosBeta w b Z ((j : ℕ) - 1) • lanczosVec w b Z ((j : ℕ) - 1)
        else 0) -
        lanczosAlpha w b Z j • lanczosVec w b Z j.castSucc := by
  rw [Fin.val_castSucc, lanczosResidual_def]
  congr 2
  by_cases hj0 : (j : ℕ) = 0
  · simp [hj0]
  · simp [hj0, Nat.one_le_iff_ne_zero.mpr hj0]

/-- Provided the complex Lanczos iteration does not break down through step $n$ and $Z$ is
$w$-self-adjoint, the constructively generated vectors $q_0, \ldots, q_n \in \mathbb{C}^m$ are
complex $w$-orthonormal. -/
theorem isComplexOrthonormal_lanczosVec {m n : ℕ} {w b : Fin m → ℂ}
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : ∀ u v : Fin m → ℂ, weightedBilin w (Z *ᵥ u) v = weightedBilin w u (Z *ᵥ v))
    (hb : weightedNormSq w b ≠ 0)
    (hβ : ∀ j < n, lanczosBeta w b Z j ≠ 0) :
    IsComplexOrthonormal w (fun i : Fin (n + 1) ↦ lanczosVec w b Z i) := by
  refine (isComplexOrthonormal_of_lanczos_recurrence hZ
    (q := fun i : Fin (n + 1) ↦ lanczosVec w b Z i)
    (α := fun j : Fin n ↦ lanczosAlpha w b Z j)
    (β := fun j : Fin n ↦ lanczosBeta w b Z j)
    (bNorm := weightedQuasiNorm w b)
    (weightedQuasiNorm_sq w b)
    ((weightedQuasiNorm_eq_zero_iff w b).not.mpr hb)
    rfl
    (fun j ↦ by simp [Fin.val_castSucc])
    (fun j ↦ by rw [lanczosBeta_apply, weightedQuasiNorm_sq, lanczosResidual_eq_sub])
    (fun j ↦ hβ j j.isLt)
    (fun j ↦ by rw [Fin.val_succ, lanczosVec_succ, lanczosResidual_eq_sub])).1

/-- Provided $\beta_{j+1} \ne 0$ for $j < n$, the constructive Lanczos vectors satisfy the
three-term recurrence $Z q_j = \beta_j q_{j-1} + \alpha_{j+1} q_j + \beta_{j+1} q_{j+1}$ (with
$\beta_0 q_{-1} = 0$ at $j = 0$). -/
theorem lanczosVec_three_term_recurrence {m n : ℕ} {w b : Fin m → ℂ}
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hβ : ∀ j < n, lanczosBeta w b Z j ≠ 0) (j : Fin n) :
    let q : Fin (n + 1) → Fin m → ℂ := fun i ↦ lanczosVec w b Z i
    Z *ᵥ q j.castSucc =
      (if hj : 1 ≤ (j : ℕ) then
        lanczosBeta w b Z ((j : ℕ) - 1) • q ⟨(j : ℕ) - 1, by omega⟩
      else 0) +
      lanczosAlpha w b Z j • q j.castSucc +
      lanczosBeta w b Z j • q j.succ := by
  intro q
  have hsmul : lanczosBeta w b Z j • q j.succ = lanczosResidual w b Z j := by
    change lanczosBeta w b Z j • lanczosVec w b Z ((j : ℕ) + 1) = lanczosResidual w b Z j
    rw [lanczosVec_succ, smul_smul, mul_inv_cancel₀ (hβ j j.isLt), one_smul]
  rw [hsmul, lanczosResidual_eq_sub]
  change Z *ᵥ q j.castSucc =
    (if hj : 1 ≤ (j : ℕ) then
      lanczosBeta w b Z ((j : ℕ) - 1) • q ⟨(j : ℕ) - 1, by omega⟩
    else 0) +
    lanczosAlpha w b Z j • q j.castSucc +
    (Z *ᵥ q j.castSucc -
      (if hj : 1 ≤ (j : ℕ) then
        lanczosBeta w b Z ((j : ℕ) - 1) • q ⟨(j : ℕ) - 1, by omega⟩
      else 0) -
      lanczosAlpha w b Z j • q j.castSucc)
  abel

/-- Repaired complex symmetric Lanczos theorem: given $b, w \in \mathbb{C}^m$ and a $w$-self-adjoint
matrix $Z \in \mathbb{C}^{m \times m}$ such that the complex Lanczos orthogonalization does not
break down through step $n$, we have $n + 1 \le m$ and there exist complex $w$-orthonormal vectors
$q_0, \ldots, q_n \in \mathbb{C}^m$ and coefficient vectors $\alpha, \beta \in \mathbb{C}^n$
satisfying $q_0 = [b]_w^{-1} b$ and the three-term recurrence
$Z q_j = \beta_j q_{j-1} + \alpha_{j+1} q_j + \beta_{j+1} q_{j+1}$ for $0 \le j < n$. -/
theorem exists_lanczos_orthonormal_three_term {m n : ℕ} {w b : Fin m → ℂ}
    {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : ∀ u v : Fin m → ℂ, weightedBilin w (Z *ᵥ u) v = weightedBilin w u (Z *ᵥ v))
    (hb : weightedNormSq w b ≠ 0)
    (hβ : ∀ j < n, lanczosBeta w b Z j ≠ 0) :
    n + 1 ≤ m ∧
      ∃ (q : Fin (n + 1) → Fin m → ℂ) (α β : Fin n → ℂ),
        IsComplexOrthonormal w q ∧
        q 0 = (weightedQuasiNorm w b)⁻¹ • b ∧
        ∀ j : Fin n,
          Z *ᵥ q j.castSucc =
            (if hj : 1 ≤ (j : ℕ) then
              β ⟨(j : ℕ) - 1, by omega⟩ • q ⟨(j : ℕ) - 1, by omega⟩
            else 0) +
            α j • q j.castSucc +
            β j • q j.succ := by
  have horth := isComplexOrthonormal_lanczosVec hZ hb hβ
  refine ⟨horth.card_le,
    fun i ↦ lanczosVec w b Z i,
    fun j ↦ lanczosAlpha w b Z j,
    fun j ↦ lanczosBeta w b Z j,
    horth,
    lanczosVec_zero w b Z,
    fun j ↦ lanczosVec_three_term_recurrence hβ j⟩

end Complex


end
