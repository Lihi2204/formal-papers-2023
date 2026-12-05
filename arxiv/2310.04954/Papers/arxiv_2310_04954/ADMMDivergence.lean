module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Yong Wang, Hing Cheung So, "A framework
   to generate sparsity-inducing regularizers for enhanced low-rank matrix completion",
   arXiv:2310.04954, https://arxiv.org/abs/2310.04954. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Optimization.MatrixCompletion.SingularValueProx
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2310_04954.ADMMSubproblems
public import Papers.arxiv_2310_04954.InstancesHOW
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2310_04954.LRMCFormulations

/-!
# Counterexample to Unguarded ADMM Convergence (Proposition 2)

Formalization under standard Lean axioms of the compiling counterexample to the unguarded form of
Proposition 2 (`\label{Covergence-proof}`) in Section 3.2 of Zhi-Yong Wang and Hing Cheung So,
*"A framework to generate sparsity-inducing regularizers for enhanced low-rank matrix completion"*
(`arXiv:2310.04954v1`).

When Algorithm 1 updates `ρ^{k+1} = μ * ρ^k` (`μ > 1`) with proximal threshold `λ_k = 1 / ρ^k`
while holding secondary shape parameters (such as `σ = 1` in `howProx`) fixed, the singular-value
shrinkage residual does not decay as `O(1 / ρ^k)`, causing the dual multipliers `Λ^k` to diverge
geometrically and the primal residual `‖X - M^{k+1} - E^{k+1}‖_F ^ 2` to fail to converge to `0`.

## Main declarations

- `Papers.«arxiv-2310.04954».gsvtUpdate_single_zero`: exact closed-form action of `gsvtUpdate` on a
  rank-1 single-entry matrix `Matrix.single 0 0 d` (`0 ≤ d`).
- `Papers.«arxiv-2310.04954».proposition2_counterexample_unbounded_and_nonconvergent`: explicit
  counterexample on `X₀ = diag(1, 0)` with `Ω₀ = {p | p ≠ (1, 1)}` and fixed-shape HOW proximity
  operator `howProx 1`.

## Source correspondence

- **Section 3.2, Proposition 2 (`\label{Covergence-proof}`) counterexample**:
  `proposition2_counterexample_unbounded_and_nonconvergent`.

## Formalization notes

See `README.md#formalization-notes` (Item 3).
-/

@[expose] public section

namespace Papers.arxiv_2310_04954

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma howProx_eq_of_le {σ lam x : ℝ} (hlam : 0 ≤ lam) (hx : lam ≤ x) :
    howProx σ lam x = x - x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) := by
  rcases eq_or_lt_of_le (hlam.trans hx) with rfl | hxpos
  · have hlam0 : lam = 0 := le_antisymm hx hlam
    subst hlam0
    simp
  · have hexp : Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg σ)
      nlinarith
    have hnonneg : 0 ≤ x - x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) := by
      nlinarith
    rw [howProx_apply, abs_of_pos hxpos, Real.sign_of_pos hxpos,
      max_eq_right hnonneg, mul_one]

private def eyeThinFactor (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i k ↦ if i.1 = k.1 then 1 else 0

private lemma eyeThinFactor_transpose_mul_self (p q : ℕ) (hpq : q ≤ p) :
    (eyeThinFactor p q)ᵀ * eyeThinFactor p q = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eyeThinFactor, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (a := ⟨a.1, lt_of_lt_of_le a.2 hpq⟩)]
  · by_cases hab : a = b
    · subst hab
      simp
    · simp [hab, Fin.val_injective.ne hab]
  · intro i _ hne
    simp [show i.1 ≠ a.1 from fun h ↦ hne (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma eyeThinFactor_col0 {p q : ℕ} [NeZero p] (h0 : 0 < q) (i : Fin p) :
    eyeThinFactor p q i ⟨0, h0⟩ = if i = 0 then 1 else 0 := by
  rw [eyeThinFactor, Matrix.of_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi]

/-- Exact action of `gsvtUpdate Q` on the single-entry matrix `Matrix.single 0 0 d` when
`0 ≤ d` and `Q 0 = 0`. -/
theorem gsvtUpdate_single_zero {m n : ℕ} [NeZero m] [NeZero n] {d : ℝ} (hd : 0 ≤ d)
    {Q : ℝ → ℝ} (hQ : Q 0 = 0) :
    gsvtUpdate Q (Matrix.single (0 : Fin m) (0 : Fin n) d) =
      Matrix.single (0 : Fin m) (0 : Fin n) (Q d) := by
  let A : Matrix (Fin m) (Fin n) ℝ := Matrix.single (0 : Fin m) (0 : Fin n) d
  let D := Matrix.canonicalThinSVD A
  have hD : D.IsOrderedThinSVD A := Matrix.isOrderedThinSVD_canonicalThinSVD A
  have h0 : 0 < min m n := Nat.lt_min.2 ⟨NeZero.pos m, NeZero.pos n⟩
  let k₀ : Fin (min m n) := ⟨0, h0⟩
  let U₀ := eyeThinFactor m (min m n)
  let s₀ : Fin (min m n) → ℝ := fun k ↦ if k.1 = 0 then d else 0
  let V₀ := eyeThinFactor n (min m n)
  let D₀ : Matrix.CompactSVD m n (min m n) := ⟨U₀, s₀, V₀⟩
  have hA₀ : A = D₀.eval := by
    ext i j
    rw [Matrix.CompactSVD.eval_apply, Finset.sum_eq_single (a := k₀)]
    · dsimp only [D₀, U₀, V₀, s₀, k₀, A]
      rw [eyeThinFactor_col0, eyeThinFactor_col0, Matrix.single_apply]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj
        simp
      · subst hi
        simp [hj, Ne.symm hj]
      · subst hj
        simp [hi, Ne.symm hi]
      · simp [hi, Ne.symm hi]
    · intro k _ hk
      dsimp only [D₀, s₀]
      split_ifs with h
      · exact absurd (Fin.ext h) hk
      · ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hD₀ : D₀.IsOrderedThinSVD A :=
    ⟨⟨Matrix.isOrthonormalCols_iff.mpr (eyeThinFactor_transpose_mul_self m _ (min_le_left m n)),
      Matrix.isOrthonormalCols_iff.mpr (eyeThinFactor_transpose_mul_self n _ (min_le_right m n)),
      fun k ↦ by dsimp only [D₀, s₀]; split_ifs <;> [exact hd; exact le_rfl], hA₀⟩,
      fun a b hab ↦ by
        dsimp only [D₀, s₀]
        split_ifs with hb ha ha
        · exact le_rfl
        · exact absurd (Nat.le_zero.1 (hb ▸ hab)) ha
        · exact hd
        · exact le_rfl⟩
  have hs_eq : D.s = s₀ := hD.singularValues_unique hD₀
  rw [gsvtUpdate_def, Matrix.spectralThreshold_eq_sum_vecMulVec, Finset.sum_eq_single (a := k₀)]
  · have hsk₀ : D.s k₀ = d := by rw [hs_eq]; simp [s₀, k₀]
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · rw [hsk₀, hQ, zero_smul]
      ext i j
      rw [Matrix.zero_apply, Matrix.single_apply]
      split_ifs <;> rfl
    · have hsimple : ∀ j ≠ k₀, D.s j ≠ D.s k₀ := fun j hj ↦ by
        rw [hs_eq]
        simp [s₀, k₀, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h), hd_pos.ne]
      have hcol : Matrix.vecMulVec (fun i ↦ D.U i k₀) (fun j ↦ D.V j k₀) =
          Matrix.vecMulVec (fun i ↦ D₀.U i k₀) (fun j ↦ D₀.V j k₀) :=
        (hD.1.vecMulVec_col_eq_of_simple_pos hD₀.1 k₀ (by rwa [hsk₀]) hs_eq hsimple).symm
      change Q (D.s k₀) • Matrix.vecMulVec (fun i ↦ D.U i k₀) (fun j ↦ D.V j k₀) = _
      rw [hcol, hsk₀]
      ext i j
      rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Matrix.single_apply]
      dsimp only [D₀, U₀, V₀, k₀]
      rw [eyeThinFactor_col0, eyeThinFactor_col0]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj
        simp
      · subst hi
        simp [hj, Ne.symm hj]
      · subst hj
        simp [hi, Ne.symm hi]
      · simp [hi, Ne.symm hi]
  · intro k _ hk
    have hsk : D.s k = 0 := by
      rw [hs_eq]
      dsimp only [s₀]
      split_ifs with h
      · exact absurd (Fin.ext h) hk
      · rfl
    rw [hsk, hQ, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma frobenius_norm_single_zero {m n : ℕ} [NeZero m] [NeZero n] (c : ℝ) :
    ‖Matrix.single (0 : Fin m) (0 : Fin n) c‖ = |c| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg c)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, sq_abs]
  rw [Finset.sum_eq_single (a := (0 : Fin m))]
  · rw [Finset.sum_eq_single (a := (0 : Fin n))]
    · rw [Matrix.single_apply]
      simp [sq]
    · intro j _ hj
      simp [hj.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma mul_exp_one_sub_sq_le_one {d : ℝ} (hd : 1 ≤ d) :
    d * Real.exp (1 - d ^ 2) ≤ 1 := by
  have hd_pos : 0 < d := by linarith
  have hlog : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos hd_pos
  have hle : Real.log d + (1 - d ^ 2) ≤ 0 := by nlinarith
  calc
    d * Real.exp (1 - d ^ 2)
        = Real.exp (Real.log d) * Real.exp (1 - d ^ 2) := by rw [Real.exp_log hd_pos]
    _ = Real.exp (Real.log d + (1 - d ^ 2)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hle
    _ = 1 := Real.exp_zero

private noncomputable def counterexLSeq : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let r : ℝ := 21 / 20
    let d : ℝ := 1 + counterexLSeq k / r ^ k
    r ^ k * d * Real.exp ((1 / r ^ k) ^ 2 - d ^ 2)

private noncomputable def counterexMSeq (k : ℕ) : ℝ :=
  let r : ℝ := 21 / 20
  let d : ℝ := 1 + counterexLSeq k / r ^ k
  d - d * Real.exp ((1 / r ^ k) ^ 2 - d ^ 2)

private lemma counterex_d_bounds (k : ℕ) :
    let r : ℝ := 21 / 20
    1 ≤ 1 + counterexLSeq k / r ^ k ∧ 1 + counterexLSeq k / r ^ k ≤ 2 := by
  intro r
  induction k with
  | zero => simp [counterexLSeq]
  | succ k ih =>
    let d : ℝ := 1 + counterexLSeq k / r ^ k
    have hrk_pos : 0 < r ^ k := pow_pos (by norm_num [r]) k
    have hsucc :
        1 + counterexLSeq (k + 1) / r ^ (k + 1) =
          1 + (20 / 21) * (d * Real.exp ((1 / r ^ k) ^ 2 - d ^ 2)) := by
      simp only [counterexLSeq, r, d]
      rw [pow_succ]
      field_simp [hrk_pos.ne']
      ring
    rw [hsucc]
    have hexp_pos : 0 < d * Real.exp ((1 / r ^ k) ^ 2 - d ^ 2) :=
      mul_pos (by linarith [ih.1]) (Real.exp_pos _)
    have hinv_le : (1 / r ^ k) ^ 2 ≤ 1 := by
      have h1 : (1 : ℝ) ≤ r ^ k := one_le_pow₀ (by norm_num [r])
      have h2 : (1 / r ^ k) ≤ 1 := div_le_one_of_le₀ h1 hrk_pos.le
      have h0 : 0 ≤ 1 / r ^ k := by positivity
      nlinarith
    have hexp_le : d * Real.exp ((1 / r ^ k) ^ 2 - d ^ 2) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (by linarith [ih.1])) (mul_exp_one_sub_sq_le_one ih.1)
    exact ⟨by linarith, by linarith⟩

private lemma counterex_step_M_E_Λ (m_prev l_prev : ℝ) (k_idx : ℕ)
    (hd : 1 ≤ 1 + l_prev / (21 / 20 : ℝ) ^ k_idx) :
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let Ω₀ : Set (Fin 2 × Fin 2) := {p | p ≠ (1, 1)}
    let P : ℝ → ℝ → ℝ := fun lam ↦ howProx 1 lam
    let r : ℝ := 21 / 20
    let st_prev : AdmmIterState 2 2 :=
      { M := Matrix.single 0 0 m_prev, E := 0, Λ := Matrix.single 0 0 l_prev, ρ := r ^ k_idx }
    let st_next := admmStep Ω₀ X₀ r P st_prev
    st_next.M = Matrix.single 0 0
      ((1 + l_prev / r ^ k_idx) -
        (1 + l_prev / r ^ k_idx) *
          Real.exp ((1 / r ^ k_idx) ^ 2 - (1 + l_prev / r ^ k_idx) ^ 2)) ∧
    st_next.E = 0 ∧
    st_next.Λ = Matrix.single 0 0
      (r ^ k_idx * (1 + l_prev / r ^ k_idx) *
        Real.exp ((1 / r ^ k_idx) ^ 2 - (1 + l_prev / r ^ k_idx) ^ 2)) := by
  intro X₀ Ω₀ P r st_prev st_next
  let d : ℝ := 1 + l_prev / r ^ k_idx
  have hrk_pos : 0 < r ^ k_idx := pow_pos (by norm_num [r]) k_idx
  have hX₀_eq : X₀ = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X₀]
  have hD : X₀ - st_prev.E + (1 / st_prev.ρ) • st_prev.Λ =
      Matrix.single (0 : Fin 2) (0 : Fin 2) d := by
    rw [hX₀_eq]
    ext i j
    simp only [st_prev, d, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs <;> ring
  have hM_eq : st_next.M =
      Matrix.single 0 0 (d - d * Real.exp ((1 / r ^ k_idx) ^ 2 - d ^ 2)) := by
    rw [admmStep_M, hD]
    have hlam_le : 1 / st_prev.ρ ≤ d := by
      rw [show st_prev.ρ = r ^ k_idx from rfl]
      exact (div_le_one_of_le₀ (one_le_pow₀ (by norm_num [r])) hrk_pos.le).trans hd
    rw [gsvtUpdate_single_zero (d := d) (by linarith)
      (howProx_zero_right 1 (1 / st_prev.ρ))]
    have hprox := howProx_eq_of_le (σ := 1) (by positivity) hlam_le
    simp only [sq, one_mul, div_one] at hprox ⊢
    rw [show st_prev.ρ = r ^ k_idx from rfl, hprox]
  have hE_eq : st_next.E = 0 := by
    rw [admmStep_E, hM_eq]
    ext i j
    fin_cases i <;> fin_cases j
    · exact eUpdate_apply_mem _ _ _ (by simp [Ω₀])
    · exact eUpdate_apply_mem _ _ _ (by simp [Ω₀])
    · exact eUpdate_apply_mem _ _ _ (by simp [Ω₀])
    · rw [eUpdate_apply_notMem _ _ _ (by simp [Ω₀])]
      simp [st_prev]
  have hΛ_eq : st_next.Λ =
      Matrix.single 0 0 (r ^ k_idx * d * Real.exp ((1 / r ^ k_idx) ^ 2 - d ^ 2)) := by
    rw [admmStep_Λ, hM_eq, hE_eq, hX₀_eq]
    ext i j
    dsimp only [st_prev]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply, smul_eq_mul,
      Matrix.single_apply, Matrix.single_apply, Matrix.single_apply, Matrix.single_apply,
      Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.ext_iff, Fin.val_zero]
    · simp only [↓reduceIte, and_self, sub_zero]
      have hdl : l_prev = r ^ k_idx * (d - 1) := by
        dsimp [d]
        field_simp [hrk_pos.ne']
        ring
      rw [hdl]
      ring
    all_goals simp
  exact ⟨hM_eq, hE_eq, hΛ_eq⟩

private lemma counterex_runAdmm_state (k : ℕ) :
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let Ω₀ : Set (Fin 2 × Fin 2) := {p | p ≠ (1, 1)}
    let P : ℝ → ℝ → ℝ := fun lam ↦ howProx 1 lam
    let st := runAdmm Ω₀ X₀ 1 (21 / 20) P k
    st.ρ = (21 / 20 : ℝ) ^ k ∧
      st.E = 0 ∧
      st.Λ = Matrix.single (0 : Fin 2) (0 : Fin 2) (counterexLSeq k) ∧
      ∃ m_val : ℝ, st.M = Matrix.single (0 : Fin 2) (0 : Fin 2) m_val := by
  intro X₀ Ω₀ P
  induction k with
  | zero =>
    refine ⟨by simp, by simp, ?_, 0, ?_⟩ <;> ext i j <;>
      simp [counterexLSeq, Matrix.single_apply]
  | succ k ih =>
    rcases ih with ⟨hρ, hE, hΛ, m_val, hM⟩
    have hstep := counterex_step_M_E_Λ m_val (counterexLSeq k) k (counterex_d_bounds k).1
    have hst_eq : runAdmm Ω₀ X₀ 1 (21 / 20) P k =
        { M := Matrix.single 0 0 m_val, E := 0,
          Λ := Matrix.single 0 0 (counterexLSeq k), ρ := (21 / 20 : ℝ) ^ k } := by
      ext i j
      · exact congrFun (congrFun hM i) j
      · exact congrFun (congrFun hE i) j
      · exact congrFun (congrFun hΛ i) j
      · exact hρ
    rw [runAdmm_succ, hst_eq]
    refine ⟨by simp [pow_succ, mul_comm], hstep.2.1, hstep.2.2, _, hstep.1⟩

private lemma counterex_runAdmm_succ_M (k : ℕ) :
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let Ω₀ : Set (Fin 2 × Fin 2) := {p | p ≠ (1, 1)}
    let P : ℝ → ℝ → ℝ := fun lam ↦ howProx 1 lam
    (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).M =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (counterexMSeq k) := by
  intro X₀ Ω₀ P
  rcases counterex_runAdmm_state k with ⟨hρ, hE, hΛ, m_val, hM⟩
  have hstep := counterex_step_M_E_Λ m_val (counterexLSeq k) k (counterex_d_bounds k).1
  have hst_eq : runAdmm Ω₀ X₀ 1 (21 / 20) P k =
      { M := Matrix.single 0 0 m_val, E := 0,
        Λ := Matrix.single 0 0 (counterexLSeq k), ρ := (21 / 20 : ℝ) ^ k } := by
    ext i j
    · exact congrFun (congrFun hM i) j
    · exact congrFun (congrFun hE i) j
    · exact congrFun (congrFun hΛ i) j
    · exact hρ
  rw [runAdmm_succ, hst_eq]
  exact hstep.1

/-- Counterexample to unguarded ADMM convergence when the penalty parameter increases
geometrically while holding regularizer shape parameters fixed: for the HOW proximity operator with
fixed shape parameter `σ = 1` (`P lam = howProx 1 lam`), `X₀ = diag(1, 0)`,
`Ω₀ = {p | p ≠ (1, 1)}`, `ρ₀ = 1`, and `μ = 21 / 20`:
1. `maskProj Ω₀ᶜ X₀ = 0` and `(1, 1) ∈ Ω₀ᶜ`,
2. `Real.exp (-4) * (21 / 20) ^ k ≤ ‖Λ^{k+1}‖_F` for all `k`, so `{‖Λ^k‖_F}` is unbounded,
3. `‖X₀ - M^{k+1} - E^{k+1}‖_F ^ 2` does not converge to `0` as `k → ∞`. -/
theorem proposition2_counterexample_unbounded_and_nonconvergent :
    let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
    let Ω₀ : Set (Fin 2 × Fin 2) := {p | p ≠ (1, 1)}
    let P : ℝ → ℝ → ℝ := fun lam ↦ howProx 1 lam
    (maskProj Ω₀ᶜ X₀ = 0 ∧ ((1 : Fin 2), (1 : Fin 2)) ∈ Ω₀ᶜ) ∧
    ((∀ k : ℕ, Real.exp (-4) * (21 / 20 : ℝ) ^ k ≤
        ‖(runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).Λ‖) ∧
      ¬ BddAbove (Set.range fun k ↦ ‖(runAdmm Ω₀ X₀ 1 (21 / 20) P k).Λ‖)) ∧
    ¬ Filter.Tendsto
        (fun k ↦ ‖X₀ - (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).M -
          (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).E‖ ^ 2)
        Filter.atTop (nhds 0) := by
  intro X₀ Ω₀ P
  have hmask : maskProj Ω₀ᶜ X₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω₀, X₀]
  have hmem : ((1 : Fin 2), (1 : Fin 2)) ∈ Ω₀ᶜ := by simp [Ω₀]
  have hnorm_lower : ∀ k : ℕ, Real.exp (-4) * (21 / 20 : ℝ) ^ k ≤
      ‖(runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).Λ‖ := by
    intro k
    have hΛ := (counterex_runAdmm_state (k + 1)).2.2.1
    change (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).Λ =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (counterexLSeq (k + 1)) at hΛ
    rw [hΛ, frobenius_norm_single_zero]
    let r : ℝ := 21 / 20
    let d : ℝ := 1 + counterexLSeq k / r ^ k
    have hd : 1 ≤ d ∧ d ≤ 2 := counterex_d_bounds k
    have hnonneg : 0 ≤ counterexLSeq (k + 1) := by
      dsimp only [counterexLSeq]
      exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num [r]) k) (by linarith [hd.1]))
        (Real.exp_pos _).le
    rw [abs_of_nonneg hnonneg]
    dsimp only [counterexLSeq]
    have hexp_ge : Real.exp (-4) ≤ Real.exp ((1 / r ^ k) ^ 2 - d ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (1 / r ^ k), hd.1, hd.2])
    have hrk_nonneg : 0 ≤ r ^ k := pow_nonneg (by norm_num [r]) k
    have hmul1 : r ^ k * 1 ≤ r ^ k * d := mul_le_mul_of_nonneg_left hd.1 hrk_nonneg
    have hmul2 :
        r ^ k * 1 * Real.exp (-4) ≤ r ^ k * d * Real.exp ((1 / r ^ k) ^ 2 - d ^ 2) :=
      mul_le_mul hmul1 hexp_ge (Real.exp_pos _).le (mul_nonneg hrk_nonneg (by linarith [hd.1]))
    dsimp only [r, d] at hmul2
    linarith
  have hunbdd : ¬ BddAbove (Set.range fun k ↦ ‖(runAdmm Ω₀ X₀ 1 (21 / 20) P k).Λ‖) := by
    rintro ⟨B, hB⟩
    have hpow_unbdd : Filter.Tendsto (fun k : ℕ ↦ (21 / 20 : ℝ) ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.1 hpow_unbdd ((B + 1) / Real.exp (-4))).exists
    have hle1 : Real.exp (-4) * (21 / 20 : ℝ) ^ k ≤ B :=
      (hnorm_lower k).trans (hB ⟨k + 1, rfl⟩)
    have hle2 : B + 1 ≤ Real.exp (-4) * (21 / 20 : ℝ) ^ k := by
      rw [← div_le_iff₀' (Real.exp_pos (-4))]
      exact hk
    linarith
  have hnot_tendsto :
      ¬ Filter.Tendsto
          (fun k ↦ ‖X₀ - (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).M -
            (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).E‖ ^ 2)
          Filter.atTop (nhds 0) := by
    intro htend
    have hres_eq : ∀ k : ℕ,
        ‖X₀ - (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).M -
          (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).E‖ ^ 2 =
        (1 - counterexMSeq k) ^ 2 := by
      intro k
      have hM : (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).M =
          Matrix.single (0 : Fin 2) (0 : Fin 2) (counterexMSeq k) :=
        counterex_runAdmm_succ_M k
      have hE : (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).E = 0 :=
        (counterex_runAdmm_state (k + 1)).2.1
      have hsub : X₀ - (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).M -
          (runAdmm Ω₀ X₀ 1 (21 / 20) P (k + 1)).E =
          Matrix.single (0 : Fin 2) (0 : Fin 2) (1 - counterexMSeq k) := by
        rw [hM, hE]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [X₀]
      rw [hsub, frobenius_norm_single_zero, sq_abs]
    simp_rw [hres_eq] at htend
    have hr_tend : Filter.Tendsto (fun k : ℕ ↦ 1 - counterexMSeq k) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop] at htend ⊢
      intro ε hε
      have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
      obtain ⟨N, hN⟩ := htend (ε ^ 2) hε2
      refine ⟨N, fun k hk ↦ ?_⟩
      have hk1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk1
      rw [Real.dist_eq, sub_zero]
      exact (sq_lt_sq₀ (abs_nonneg _) hε.le).1 (by rwa [sq_abs])
    let r : ℝ := 21 / 20
    let d : ℕ → ℝ := fun k ↦ 1 + counterexLSeq k / r ^ k
    let u : ℕ → ℝ := fun k ↦ d k - 1
    have hu_nonneg : ∀ k, 0 ≤ u k := fun k ↦ by dsimp [u, d]; linarith [(counterex_d_bounds k).1]
    have hu_le_one : ∀ k, u k ≤ 1 := fun k ↦ by dsimp [u, d]; linarith [(counterex_d_bounds k).2]
    have hu_rec : ∀ k, u (k + 1) = (20 / 21) * u k + (20 / 21) * (1 - counterexMSeq k) := by
      intro k
      have h1 : u k + (1 - counterexMSeq k) =
          d k * Real.exp ((1 / r ^ k) ^ 2 - d k ^ 2) := by
        dsimp [u, d, counterexMSeq]
        ring
      have h2 : u (k + 1) = (20 / 21) * (d k * Real.exp ((1 / r ^ k) ^ 2 - d k ^ 2)) := by
        dsimp [u, d, counterexLSeq, r]
        have hp : (21 / 20 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        rw [add_sub_cancel_left, pow_succ]
        field_simp [hp]
        rw [pow_succ]
        ring
      rw [h2, ← h1]
      ring
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hr_tend) (ε / 42) (by positivity)
      have hpow : Filter.Tendsto (fun j : ℕ ↦ (20 / 21 : ℝ) ^ j) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hpow) (ε / 2) (by positivity)
      have hbound : ∀ j : ℕ, u (K + j) ≤ (20 / 21 : ℝ) ^ j + ε / 2 := by
        intro j
        induction j with
        | zero =>
          simp only [add_zero, pow_zero]
          linarith [hu_le_one K]
        | succ j ih =>
          rw [show K + (j + 1) = (K + j) + 1 by ring, hu_rec]
          have hr_le : 1 - counterexMSeq (K + j) ≤ ε / 42 := by
            have := hK (K + j) (Nat.le_add_right K j)
            rw [Real.dist_eq, sub_zero] at this
            exact (le_abs_self _).trans this.le
          have hstep :
              (20 / 21 : ℝ) * u (K + j) + (20 / 21) * (1 - counterexMSeq (K + j)) ≤
                (20 / 21) * ((20 / 21 : ℝ) ^ j + ε / 2) + (20 / 21) * (ε / 42) := by gcongr
          have halg :
              (20 / 21 : ℝ) * ((20 / 21 : ℝ) ^ j + ε / 2) + (20 / 21) * (ε / 42) ≤
                (20 / 21 : ℝ) ^ (j + 1) + ε / 2 := by
            rw [pow_succ]
            linarith
          exact hstep.trans halg
      refine ⟨K + J, fun k hk ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hp_lt : (20 / 21 : ℝ) ^ (J + j) < ε / 2 := by
        have := hJ (J + j) (Nat.le_add_right J j)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by norm_num) _)] at this
      have hu_lt : u (K + (J + j)) < ε := by linarith [hbound (J + j)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg _)]
      rwa [add_assoc]
    have hd_tend : Filter.Tendsto d Filter.atTop (nhds 1) := by
      have heq : d = fun k ↦ u k + 1 := funext fun k ↦ by dsimp [u]; ring
      rw [heq]
      simpa using hu_tend.add_const (1 : ℝ)
    have hinv_tend : Filter.Tendsto (fun k : ℕ ↦ (1 / r ^ k) ^ 2) Filter.atTop (nhds 0) := by
      have heq : (fun k : ℕ ↦ (1 / r ^ k) ^ 2) = fun k : ℕ ↦ (400 / 441 : ℝ) ^ k := by
        ext k
        rw [one_div, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, ← inv_pow]
        norm_num [r]
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hr_tend2 : Filter.Tendsto (fun k : ℕ ↦ 1 - counterexMSeq k)
        Filter.atTop (nhds (Real.exp (-1))) := by
      have heq : (fun k : ℕ ↦ 1 - counterexMSeq k) =
          fun k : ℕ ↦ 1 - d k + d k * Real.exp ((1 / r ^ k) ^ 2 - d k ^ 2) := by
        ext k
        dsimp [counterexMSeq, d, r]
        ring
      rw [heq]
      have hexp_tend : Filter.Tendsto
          (fun k : ℕ ↦ Real.exp ((1 / r ^ k) ^ 2 - d k ^ 2))
          Filter.atTop (nhds (Real.exp (0 - 1 ^ 2))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (hinv_tend.sub (hd_tend.pow 2))
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hd_tend).add (hd_tend.mul hexp_tend)
    exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique hr_tend2 hr_tend)
  exact ⟨⟨hmask, hmem⟩, ⟨hnorm_lower, hunbdd⟩, hnot_tendsto⟩

end Papers.arxiv_2310_04954
