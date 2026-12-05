module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v1),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16257.Defs
public import Papers.arxiv_2305_16257.KernelPresentations
public import Papers.arxiv_2305_16257.FIFOPushNorm
public import Papers.arxiv_2305_16257.FIFOPushUnnorm
public import Papers.arxiv_2305_16257.SurrogateRegret
public import Papers.arxiv_2305_16257.MatrixSpectralBounds
public import Papers.arxiv_2305_16257.ApproxRelaxation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Online Algorithms and Theorem 5.1 (`arXiv:2305.16257v1`)

Formalizes Section 3.2 (Algorithm 1 `Relaxation`), Section 5.1 (Theorem 5.1), and Appendix C.1–C.2
(Algorithm A.2), together with entrywise nonnegativity and trace preservation `tr(M_ε) ≤ tr(M)` for
Kernel 3 and Kernel 4 approximations of Zhou, Sun, and Babanezhad (`arXiv:2305.16257v1`) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.16257».onlinePrefix`, `onlineGrads`, `onlineScores`, `onlinePredictions`,
  `onlineLoopEnergy`, `relaxationScore`, `fastONLScore`, `fastONLPracticalState`,
  `fastONLKernel3Mat`, `fastONLKernel4Mat`: exact iterative realizations of Algorithms 1, 3, and
  A.2, with equivalence `fastONLPracticalState_eq_of_isSymm` in the symmetric regime.
* `Papers.«arxiv-2305.16257».basicKernelNorm_nonneg`, `basicKernelUnnormScaled_nonneg`,
  `basicKernelUnnorm_nonneg`, `trace_fastONLKernel3Mat_le`, `trace_fastONLKernel4Mat_le`:
  entrywise kernel nonnegativity and trace comparison `tr(M_ε) ≤ tr(M)`.
* `Papers.«arxiv-2305.16257».theorem_5_1_kernelInv3`, `theorem_5_1_kernelInv3_of_smooth_labels`,
  `theorem_5_1_kernelInv4`, `theorem_5_1_kernelInv4_of_smooth_labels`, `theorem_5_1_binary`:
  `Relaxation` regret bounds `D √(2 n^{1 + γ})` (`thm:regret-analysis-relaxation`).

## Source correspondence

* `main.tex:246-260, 282-283`, `appendix.tex:817-830` (`algo:relaxation`, `algo:relaxation-repeat`).
* `main.tex:430-440`, `appendix.tex:880-957` (`thm:regret-analysis-relaxation`).
* `main.tex:446-462`, `appendix.tex:1029-1046` (`algo:fast-onl`, `algo:fast-onc-approx`).
-/

public section

namespace Papers.arxiv_2305_16257

open Matrix BigOperators

/-! ### 1. Algorithms 1 (`Relaxation`), 3 (`FastONL`), and A.2 (`Practical FastONL`) -/

/-- Single-column linear coupling `G^{t-1} M_{:, v_t}` (`main.tex:252`, `appendix.tex:1038`). -/
noncomputable def histGradCol {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ ∑ u : V, histGradMatrix v t.castSucc hist i u * M u (v t)

/-- Unfolding identity for `histGradCol`. -/
theorem histGradCol_def {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) (i : Fin k) :
    histGradCol M v t hist i = ∑ u : V, histGradMatrix v t.castSucc hist i u * M u (v t) := by
  rfl

/-- For symmetric `M`, `histGradColRow` equals `2 • histGradCol`. -/
theorem histGradColRow_eq_two_smul_histGradCol {k n : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (v : Fin n → V) (t : Fin n)
    (hist : Fin t.val → Fin k → ℝ) :
    histGradColRow M v t hist = (2 : ℝ) • histGradCol M v t hist := by
  ext i
  rw [histGradColRow_def, Pi.smul_apply, smul_eq_mul, histGradCol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hMu : M (v t) u = M u (v t) := (congr_fun (congr_fun hM.eq (v t)) u).symm
  rw [hMu]; ring

/-- Score rule `ψ_t = - G^{t-1} M_{:, v_t} / √(Q_{t-1} + D^2 T_t)` of Algorithm 1
(`Relaxation`, `main.tex:252`). -/
noncomputable def relaxationScore {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (D : ℝ) (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) : Fin k → ℝ :=
  -((1 / approxRelaxation M D v t.castSucc hist) • histGradCol M v t hist)

/-- Unfolding identity for `relaxationScore`. -/
theorem relaxationScore_def {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (D : ℝ) (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) :
    relaxationScore M D v t hist =
      -((1 / approxRelaxation M D v t.castSucc hist) • histGradCol M v t hist) := by rfl

/-- When `M` is symmetric, the halved approximate score rule coincides with Algorithm 1's
`relaxationScore`. -/
theorem approxHalvedScore_of_isSymm {k n : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (D : ℝ) (v : Fin n → V) (t : Fin n)
    (hist : Fin t.val → Fin k → ℝ) :
    approxHalvedScore M D v t hist = relaxationScore M D v t hist := by
  rw [approxHalvedScore_def, relaxationScore_def, histGradColRow_eq_two_smul_histGradCol hM,
    smul_smul]
  congr 2; ring

/-- Halved approximate score rule `ψ_t` specialized to `D = √k` as in Algorithm 3 (`FastONL`,
`main.tex:455`, with the repaired `1/2` factor). -/
noncomputable def fastONLScore {k n : ℕ} {V : Type*} [Fintype V] (Mε : Matrix V V ℝ)
    (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) : Fin k → ℝ :=
  approxHalvedScore Mε (Real.sqrt (k : ℝ)) v t hist

/-- Unfolding identity for `fastONLScore`. -/
theorem fastONLScore_def {k n : ℕ} {V : Type*} [Fintype V] (Mε : Matrix V V ℝ)
    (v : Fin n → V) (t : Fin n) (hist : Fin t.val → Fin k → ℝ) :
    fastONLScore Mε v t hist = approxHalvedScore Mε (Real.sqrt (k : ℝ)) v t hist := by rfl

/-- Prefix gradient trajectory produced iteratively by executing a causal score rule `score` on
true labels `y` (`main.tex:251-257, 453-459`). -/
noncomputable def onlinePrefix {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) : (m : ℕ) → m ≤ n → Fin m → Fin k → ℝ
  | 0, _ => Fin.elim0
  | m + 1, hm =>
      let prev := onlinePrefix score y m (Nat.le_of_succ_le hm)
      let tFin : Fin n := ⟨m, hm⟩
      Fin.snoc prev (surrogateSubgrad (score tFin prev) (y tFin))

/-- Full online subgradient sequence `∇_0, …, ∇_{n-1}` generated by `score`. -/
noncomputable def onlineGrads {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) : Fin n → Fin k → ℝ :=
  onlinePrefix score y n le_rfl

/-- Unfolding identity for `onlineGrads`. -/
theorem onlineGrads_def {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ) (y : Fin n → Fin k) :
    onlineGrads score y = onlinePrefix score y n le_rfl := by rfl

/-- Sequence of round scores `ψ_t` emitted by executing `score` online against `y`. -/
noncomputable def onlineScores {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) (t : Fin n) : Fin k → ℝ :=
  score t (onlinePrefix score y t.val (Nat.le_of_lt t.isLt))

/-- Unfolding identity for `onlineScores`. -/
theorem onlineScores_def {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) (t : Fin n) :
    onlineScores score y t = score t (onlinePrefix score y t.val (Nat.le_of_lt t.isLt)) := by rfl

/-- Sequence of simplex-projected prediction distributions `q_t(ψ_t) : PMF (Fin k)`
(`main.tex:253`). -/
noncomputable def onlinePredictions {k n : ℕ} [NeZero k]
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) (t : Fin n) : PMF (Fin k) :=
  simplexProjPMF (onlineScores score y t)

/-- Unfolding identity for `onlinePredictions`. -/
theorem onlinePredictions_def {k n : ℕ} [NeZero k]
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) (t : Fin n) :
    onlinePredictions score y t = simplexProjPMF (onlineScores score y t) := by rfl

private lemma onlinePrefix_prefix {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ) (y : Fin n → Fin k) :
    ∀ (m : ℕ) (hm : m ≤ n) (t : ℕ) (ht : t ≤ m) (j : Fin t),
      onlinePrefix score y m hm ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩ =
        onlinePrefix score y t (ht.trans hm) j
  | 0, _, _, ht, j => Fin.elim0 ⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩
  | m + 1, hm, t, ht, j => by
      by_cases htm : t = m + 1
      · subst htm; rfl
      · have htm' : t ≤ m := by omega
        have hlt : j.val < m := Nat.lt_of_lt_of_le j.isLt htm'
        have hcast : (⟨j.val, Nat.lt_of_lt_of_le j.isLt ht⟩ : Fin (m + 1)) =
            Fin.castSucc ⟨j.val, hlt⟩ := Fin.ext rfl
        rw [onlinePrefix, hcast, Fin.snoc_castSucc]
        exact onlinePrefix_prefix score y m (Nat.le_of_succ_le hm) t htm' j

/-- Each prefix `onlinePrefix score y t.val _` agrees with the restriction of `onlineGrads`. -/
theorem onlinePrefix_eq_onlineGrads_take {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) (t : Fin n) :
    onlinePrefix score y t.val (Nat.le_of_lt t.isLt) =
      fun j ↦ onlineGrads score y ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ := by
  ext j i
  rw [onlineGrads_def]
  exact congr_fun (onlinePrefix_prefix score y n le_rfl t.val (Nat.le_of_lt t.isLt) j).symm i

/-- Consistency of `onlineScores` with the restricted gradient history of `onlineGrads`. -/
theorem onlineScores_eq {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) (t : Fin n) :
    onlineScores score y t =
      score t (fun j ↦ onlineGrads score y ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩) := by
  rw [onlineScores_def, onlinePrefix_eq_onlineGrads_take]

/-- Consistency `onlineGrads score y t = surrogateSubgrad (onlineScores score y t) (y t)`. -/
theorem onlineGrads_apply_eq {k n : ℕ}
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ)
    (y : Fin n → Fin k) (t : Fin n) :
    onlineGrads score y t = surrogateSubgrad (onlineScores score y t) (y t) := by
  have h1 := onlinePrefix_prefix score y n le_rfl (t.val + 1) t.isLt (Fin.last t.val)
  have hidx : (⟨(Fin.last t.val).val, Nat.lt_of_lt_of_le (Fin.last t.val).isLt t.isLt⟩ :
      Fin n) = t := Fin.ext rfl
  rw [onlineGrads_def, show onlinePrefix score y n le_rfl t =
      onlinePrefix score y n le_rfl ⟨(Fin.last t.val).val, _⟩ from congr_arg _ hidx.symm, h1,
    onlinePrefix, Fin.snoc_last, onlineScores_def]

/-- Scalar state `(A_m, T_m)` updated in the `for`-loops of Algorithm 1 (`main.tex:250, 255-256`)
and Algorithm 3 (`main.tex:450, 452, 457-458`). -/
noncomputable def onlineLoopEnergy {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (v : Fin n → V) (grads : Fin n → Fin k → ℝ) : (m : ℕ) → m ≤ n → ℝ × ℝ
  | 0, _ => (0, ∑ j : Fin n, M (v j) (v j))
  | m + 1, hm =>
      let prev := onlineLoopEnergy M v grads m (Nat.le_of_succ_le hm)
      let tFin : Fin n := ⟨m, hm⟩
      let hist : Fin tFin.val → Fin k → ℝ :=
        fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt tFin.isLt⟩
      let vVec := histGradColRow M v tFin hist
      (prev.1 + dotProduct (grads tFin) vVec + M (v tFin) (v tFin) * l2VecNorm (grads tFin) ^ 2,
        prev.2 - M (v tFin) (v tFin))

/-- Exact loop invariant identifying `(A_m, T_m)` of Algorithms 1 and 3 (`main.tex:250-256,
450-458`) with `(approxQuad M v m hist, tailDiagSum M v m)`. -/
theorem onlineLoopEnergy_eq {k n : ℕ} {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (v : Fin n → V) (grads : Fin n → Fin k → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (onlineLoopEnergy M v grads m hm).1 =
        approxQuad M v ⟨m, Nat.lt_succ_of_le hm⟩
          (fun j ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) ∧
      (onlineLoopEnergy M v grads m hm).2 =
        tailDiagSum M v ⟨m, Nat.lt_succ_of_le hm⟩
  | 0, hm => by
      dsimp only [onlineLoopEnergy]
      change 0 = approxQuad M v 0 (fun j ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) ∧
        ∑ j : Fin n, M (v j) (v j) = tailDiagSum M v 0
      rw [approxQuad_zero, tailDiagSum_zero]
      exact ⟨rfl, rfl⟩
  | m + 1, hm => by
      obtain ⟨ihA, ihT⟩ := onlineLoopEnergy_eq M v grads m (Nat.le_of_succ_le hm)
      let tFin : Fin n := ⟨m, hm⟩
      let hist : Fin tFin.val → Fin k → ℝ :=
        fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt tFin.isLt⟩
      have hsnoc : Fin.snoc hist (grads tFin) =
          (fun j : Fin (m + 1) ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) := by
        ext j i
        by_cases hj : j.val < m
        · have : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]; rfl
        · have hjm : j.val = m := by omega
          have : j = Fin.last m := Fin.ext hjm
          rw [this, Fin.snoc_last]; rfl
      refine ⟨?_, ?_⟩
      · dsimp only [onlineLoopEnergy]
        have hRHS : approxQuad M v ⟨m + 1, Nat.lt_succ_of_le hm⟩
            (fun j ↦ grads ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) =
            approxQuad M v tFin.succ (Fin.snoc hist (grads tFin)) := by
          change approxQuad M v tFin.succ _ = _
          rw [hsnoc]
        rw [hRHS, approxQuad_snoc, show approxQuad M v tFin.castSucc hist =
            (onlineLoopEnergy M v grads m (Nat.le_of_succ_le hm)).1 from ihA.symm]
      · dsimp only [onlineLoopEnergy]
        have ht : tailDiagSum M v tFin.castSucc =
            M (v tFin) (v tFin) + tailDiagSum M v tFin.succ := tailDiagSum_castSucc M v tFin
        change (onlineLoopEnergy M v grads m (Nat.le_of_succ_le hm)).2 - M (v tFin) (v tFin) =
          tailDiagSum M v tFin.succ
        rw [show (onlineLoopEnergy M v grads m (Nat.le_of_succ_le hm)).2 =
            tailDiagSum M v tFin.castSucc from ihT, ht]
        ring

/-- Practical online loop state `(A_m, T_m, hist)` of Algorithm A.2 (`algo:fast-onc-approx`,
`appendix.tex:1029-1046`) using upper parameter `Γ` and single-column kernel estimates
`(M_ε)_{:, v_t}`. -/
noncomputable def fastONLPracticalState {k n : ℕ} {V : Type*} [Fintype V] (Mε : Matrix V V ℝ)
    (v : Fin n → V) (y : Fin n → Fin k) (Γ : ℝ) :
    (m : ℕ) → m ≤ n → ℝ × ℝ × (Fin m → Fin k → ℝ)
  | 0, _ => (0, Γ, Fin.elim0)
  | m + 1, hm =>
      let prev := fastONLPracticalState Mε v y Γ m (Nat.le_of_succ_le hm)
      let tFin : Fin n := ⟨m, hm⟩
      let colVec := histGradCol Mε v tFin prev.2.2
      let ψt := -((1 / Real.sqrt (prev.1 + (k : ℝ) * prev.2.1)) • colVec)
      let gt := surrogateSubgrad ψt (y tFin)
      (prev.1 + 2 * dotProduct gt colVec + Mε (v tFin) (v tFin) * l2VecNorm gt ^ 2,
        prev.2.1 - Mε (v tFin) (v tFin), Fin.snoc prev.2.2 gt)

/-- Tail diagonal tracker `T_m = Γ - ∑_{j < m} M_ε(v_j, v_j)` for Algorithm A.2. -/
theorem fastONLPracticalState_snd_fst {k n : ℕ} {V : Type*} [Fintype V] (Mε : Matrix V V ℝ)
    (v : Fin n → V) (y : Fin n → Fin k) (Γ : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (fastONLPracticalState Mε v y Γ m hm).2.1 =
        Γ - ∑ j : Fin m, Mε (v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
          (v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩)
  | 0, _ => by simp [fastONLPracticalState]
  | m + 1, hm => by
      have ih := fastONLPracticalState_snd_fst Mε v y Γ m (Nat.le_of_succ_le hm)
      dsimp only [fastONLPracticalState]
      rw [ih, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

private lemma fastONLPracticalState_inv {k n : ℕ} {V : Type*} [Fintype V] {Mε : Matrix V V ℝ}
    (hSymm : Mε.IsSymm) (v : Fin n → V) (y : Fin n → Fin k) {Γ : ℝ}
    (hΓ : Γ = ∑ j : Fin n, Mε (v j) (v j)) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (fastONLPracticalState Mε v y Γ m hm).2.2 = onlinePrefix (fastONLScore Mε v) y m hm ∧
      (fastONLPracticalState Mε v y Γ m hm).1 =
        approxQuad Mε v ⟨m, Nat.lt_succ_of_le hm⟩ (onlinePrefix (fastONLScore Mε v) y m hm) ∧
      (fastONLPracticalState Mε v y Γ m hm).2.1 = tailDiagSum Mε v ⟨m, Nat.lt_succ_of_le hm⟩
  | 0, hm => by
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only [fastONLPracticalState]
        symm
        rw [approxQuad_def, quadSmoothness_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hr0 : histGradMatrix v ⟨0, Nat.lt_succ_of_le hm⟩
            (onlinePrefix (fastONLScore Mε v) y 0 hm) i = 0 := by
          classical
          ext u; rw [histGradMatrix_apply]
          exact Finset.sum_eq_zero fun j ↦ False.elim (Nat.not_lt_zero j.val j.isLt)
        rw [hr0, mulVec_zero, dotProduct_zero]
      · dsimp only [fastONLPracticalState]
        change Γ = tailDiagSum Mε v 0
        rw [tailDiagSum_zero, hΓ]
  | m + 1, hm => by
      obtain ⟨ihH, ihA, ihT⟩ :=
        fastONLPracticalState_inv hSymm v y hΓ m (Nat.le_of_succ_le hm)
      let tFin : Fin n := ⟨m, hm⟩
      let prev := fastONLPracticalState Mε v y Γ m (Nat.le_of_succ_le hm)
      have ihA' : prev.1 = approxQuad Mε v tFin.castSucc prev.2.2 := by
        change prev.1 = approxQuad Mε v ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ prev.2.2
        rw [ihA, ihH]
      have ihT' : prev.2.1 = tailDiagSum Mε v tFin.castSucc := ihT
      have hψ : -((1 / Real.sqrt (prev.1 + (k : ℝ) * prev.2.1)) •
            histGradCol Mε v tFin prev.2.2) =
          fastONLScore Mε v tFin (onlinePrefix (fastONLScore Mε v) y m (Nat.le_of_succ_le hm)) := by
        rw [fastONLScore_def, approxHalvedScore_def, approxRelaxation_def,
          Real.sq_sqrt (Nat.cast_nonneg k), ← ihH, ← ihA', ← ihT',
          histGradColRow_eq_two_smul_histGradCol hSymm, smul_smul]
        congr 2; ring
      have hH_succ : (fastONLPracticalState Mε v y Γ (m + 1) hm).2.2 =
          onlinePrefix (fastONLScore Mε v) y (m + 1) hm := by
        dsimp only [fastONLPracticalState, onlinePrefix]
        exact congrArg₂ (@Fin.snoc m (fun _ ↦ Fin k → ℝ)) ihH
          (congrArg (fun z ↦ surrogateSubgrad z (y tFin)) hψ)
      refine ⟨hH_succ, ?_, ?_⟩
      · dsimp only [fastONLPracticalState]
        have hRHS : approxQuad Mε v ⟨m + 1, Nat.lt_succ_of_le hm⟩
            (onlinePrefix (fastONLScore Mε v) y (m + 1) hm) =
            approxQuad Mε v tFin.succ
              (Fin.snoc prev.2.2 (surrogateSubgrad
                (-((1 / Real.sqrt (prev.1 + (k : ℝ) * prev.2.1)) • histGradCol Mε v tFin prev.2.2))
                (y tFin))) := by
          change approxQuad Mε v tFin.succ _ = _
          rw [← hH_succ]
          rfl
        change prev.1 + 2 * dotProduct (surrogateSubgrad
              (-((1 / Real.sqrt (prev.1 + (k : ℝ) * prev.2.1)) • histGradCol Mε v tFin prev.2.2))
              (y tFin)) (histGradCol Mε v tFin prev.2.2) +
            Mε (v tFin) (v tFin) * l2VecNorm (surrogateSubgrad
              (-((1 / Real.sqrt (prev.1 + (k : ℝ) * prev.2.1)) • histGradCol Mε v tFin prev.2.2))
              (y tFin)) ^ 2 =
          approxQuad Mε v ⟨m + 1, Nat.lt_succ_of_le hm⟩
            (onlinePrefix (fastONLScore Mε v) y (m + 1) hm)
        rw [hRHS, approxQuad_snoc, ← ihA', histGradColRow_eq_two_smul_histGradCol hSymm,
          dotProduct_smul, smul_eq_mul]
      · dsimp only [fastONLPracticalState]
        change prev.2.1 - Mε (v tFin) (v tFin) = tailDiagSum Mε v tFin.succ
        rw [ihT', tailDiagSum_castSucc Mε v tFin]
        ring

/-- When `M_ε` is symmetric and `Γ = ∑ t, M_ε(v_t, v_t)`, Algorithm A.2 (`fastONLPracticalState`)
produces the exact same gradient history and `(A_m, T_m)` state as Algorithm 3 (`fastONLScore`). -/
theorem fastONLPracticalState_eq_of_isSymm {k n : ℕ} {V : Type*} [Fintype V]
    {Mε : Matrix V V ℝ} (hSymm : Mε.IsSymm) (v : Fin n → V) (y : Fin n → Fin k) {Γ : ℝ}
    (hΓ : Γ = ∑ j : Fin n, Mε (v j) (v j)) (m : ℕ) (hm : m ≤ n) :
    (fastONLPracticalState Mε v y Γ m hm).2.2 = onlinePrefix (fastONLScore Mε v) y m hm ∧
      ((fastONLPracticalState Mε v y Γ m hm).1,
        (fastONLPracticalState Mε v y Γ m hm).2.1) =
        onlineLoopEnergy Mε v (onlineGrads (fastONLScore Mε v) y) m hm := by
  obtain ⟨hH, hA, hT⟩ := fastONLPracticalState_inv hSymm v y hΓ m hm
  obtain ⟨hLA, hLT⟩ :=
    onlineLoopEnergy_eq Mε v (onlineGrads (fastONLScore Mε v) y) m hm
  have hprefix : onlinePrefix (fastONLScore Mε v) y m hm =
      fun j : Fin m ↦ onlineGrads (fastONLScore Mε v) y
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := by
    ext j i
    rw [onlineGrads_def]
    exact congr_fun (onlinePrefix_prefix (fastONLScore Mε v) y n le_rfl m hm j).symm i
  refine ⟨hH, Prod.ext ?_ ?_⟩
  · rw [hA, hprefix, ← hLA]
  · rw [hT, ← hLT]

/-- Approximate Kernel 3 matrix `M_ε = c • (D^{-1/2} X_ε D^{1/2})` produced by Type-`L`
`FIFOPush` (`tab:graph-kernel-approximation`). -/
noncomputable def fastONLKernel3Mat {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    (β lam ε : ℝ) : Matrix V V ℝ :=
  let n : ℝ := (Fintype.card V : ℝ)
  let α : ℝ := (n + lam - β * n) / (n + lam)
  let c : ℝ := 2 * lam * n / (n + lam - β * n)
  c • (G.invSqrtDegDiag * fifoPushNormEstMat G ε α * G.sqrtDegDiag)

/-- Unfolding identity for `fastONLKernel3Mat`. -/
theorem fastONLKernel3Mat_def {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    (β lam ε : ℝ) :
    fastONLKernel3Mat G β lam ε =
      (2 * lam * (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ))) •
        (G.invSqrtDegDiag * fifoPushNormEstMat G ε
          (((Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ)) /
            ((Fintype.card V : ℝ) + lam)) * G.sqrtDegDiag) := by
  rfl

/-- Approximate Kernel 4 matrix `M_ε = (2λ) • (S^{-1/2} X_ε S^{1/2})` produced by Type-`ℒ`
`FIFOPush` (`tab:graph-kernel-approximation`). -/
noncomputable def fastONLKernel4Mat {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    (s : V → ℝ) (β lam ε : ℝ) : Matrix V V ℝ :=
  let n : ℝ := (Fintype.card V : ℝ)
  let α : ℝ := (n * β + lam) / n
  (2 * lam) • (invSqrtDiag s * fifoPushUnnormScaledEstMat G s ε α * sqrtDiag s)

/-- Unfolding identity for `fastONLKernel4Mat`. -/
theorem fastONLKernel4Mat_def {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    (s : V → ℝ) (β lam ε : ℝ) :
    fastONLKernel4Mat G s β lam ε =
      (2 * lam) • (invSqrtDiag s * fifoPushUnnormScaledEstMat G s ε
        (((Fintype.card V : ℝ) * β + lam) / (Fintype.card V : ℝ)) * sqrtDiag s) := by
  rfl

/-! ### 2. Entrywise Kernel Nonnegativity and Trace Preservation `tr(M_ε) ≤ tr(M)` -/

/-- Entrywise nonnegativity `0 ≤ X_L(i, j)` for `α ∈ (0, 1)` under `G.HasPosDegrees`. -/
theorem basicKernelNorm_nonneg {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    (hG : G.HasPosDegrees) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (i j : V) :
    0 ≤ G.basicKernelNorm α i j := by
  classical
  have : Nonempty V := ⟨i⟩
  let x : V → ℝ := fun k ↦ G.basicKernelNorm α i k
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  by_contra! hlt
  have hxk : x k₀ < 0 := (hk₀ j (Finset.mem_univ j)).trans_lt hlt
  have hinv := G.basicKernelNorm_mul_one_sub_smul_weight_mul_invDegDiag hG hα
  have hent := congr_fun (congr_fun hinv i) k₀
  have hcol : ∀ u : V, (G.weight * G.invDegDiag) u k₀ = G.weight u k₀ * (G.weightedDeg k₀)⁻¹ := by
    intro u
    rw [Matrix.mul_apply, G.invDegDiag_def]
    refine (Finset.sum_eq_single k₀
      (fun v _ hv ↦ by rw [invDiag_apply_of_ne G.weightedDeg hv, mul_zero])
      (absurd (Finset.mem_univ k₀))).trans ?_
    rw [invDiag_apply_self]
  have hlhs : (G.basicKernelNorm α *
      ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag))) i k₀ =
      x k₀ - (1 - α) * ∑ u : V, x u * G.weight u k₀ * (G.weightedDeg k₀)⁻¹ := by
    rw [Matrix.mul_apply]
    have hsum : ∑ u : V, G.basicKernelNorm α i u *
        ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag)) u k₀ =
        ∑ u : V, (if u = k₀ then x u else 0) -
          ∑ u : V, (1 - α) * (x u * G.weight u k₀ * (G.weightedDeg k₀)⁻¹) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hcol u]
      change x u * ((if u = k₀ then (1 : ℝ) else 0) -
          (1 - α) * (G.weight u k₀ * (G.weightedDeg k₀)⁻¹)) = _
      split_ifs <;> ring
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hrhs_nn : 0 ≤ (α • (1 : Matrix V V ℝ)) i k₀ := by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> linarith [hα.1]
  have hD0 := G.hasPosDegrees_iff.mp hG k₀
  have hsum_w : ∑ u : V, G.weight u k₀ = G.weightedDeg k₀ := by
    rw [G.weightedDeg_def]; exact Finset.sum_congr rfl fun u _ ↦ G.weight_comm u k₀
  have hsum_ge : x k₀ * G.weightedDeg k₀ ≤ ∑ u : V, x u * G.weight u k₀ := by
    rw [← hsum_w, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_right (hk₀ u (Finset.mem_univ u)) (G.weight_nonneg u k₀)
  have hdiv : x k₀ ≤ ∑ u : V, x u * G.weight u k₀ * (G.weightedDeg k₀)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hsum_ge (inv_nonneg.mpr hD0.le)
    rw [mul_assoc, mul_inv_cancel₀ hD0.ne', mul_one, Finset.sum_mul] at this
    exact this
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hup : x k₀ - (1 - α) * ∑ u : V, x u * G.weight u k₀ * (G.weightedDeg k₀)⁻¹ ≤ α * x k₀ := by
    nlinarith
  linarith [mul_neg_of_pos_of_neg hα.1 hxk]

/-- Entrywise nonnegativity `0 ≤ (α I + ℒ S⁻¹)⁻¹(i, j)` for `0 < α` and `∀ u, 0 < s u`. -/
theorem basicKernelUnnormScaled_nonneg {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    {α : ℝ} (hα : 0 < α) {s : V → ℝ} (hs : ∀ u, 0 < s u) (i j : V) :
    0 ≤ G.basicKernelUnnormScaled α s i j := by
  classical
  have : Nonempty V := ⟨i⟩
  let x : V → ℝ := fun k ↦ G.basicKernelUnnormScaled α s i k
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  by_contra! hlt
  have hxk : x k₀ < 0 := (hk₀ j (Finset.mem_univ j)).trans_lt hlt
  have hinv := G.basicKernelUnnormScaled_mul_smul_one_add_unnormLaplacian_mul_invDiag hα hs
  have hent := congr_fun (congr_fun hinv i) k₀
  have hsk := hs k₀
  have hcol_ul : ∀ u : V, (G.unnormLaplacian * invDiag s) u k₀ =
      G.unnormLaplacian u k₀ * (s k₀)⁻¹ := by
    intro u; rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single k₀ (fun v _ hv ↦ by rw [invDiag_apply_of_ne s hv, mul_zero])
      (absurd (Finset.mem_univ k₀))).trans ?_
    rw [invDiag_apply_self]
  have hdiag : (G.unnormLaplacian * invDiag s) k₀ k₀ = G.weightedDeg k₀ * (s k₀)⁻¹ := by
    rw [hcol_ul, G.unnormLaplacian_apply_self]
  have hoff : ∀ u, u ≠ k₀ → (G.unnormLaplacian * invDiag s) u k₀ =
      -G.weight u k₀ * (s k₀)⁻¹ := fun u huk ↦ by
    rw [hcol_ul, G.unnormLaplacian_apply_of_ne huk]
  have hsum_w : ∑ u ∈ Finset.univ.erase k₀, G.weight u k₀ = G.weightedDeg k₀ := by
    rw [G.weightedDeg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
      show G.weight k₀ k₀ = 0 from G.weight_diag_zero k₀, zero_add]
    exact Finset.sum_congr rfl fun u _ ↦ G.weight_comm u k₀
  have hrow : (G.basicKernelUnnormScaled α s *
      (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s)) i k₀ =
      α * x k₀ + (G.weightedDeg k₀ * x k₀ -
        ∑ u ∈ Finset.univ.erase k₀, x u * G.weight u k₀) * (s k₀)⁻¹ := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hdiag_term : G.basicKernelUnnormScaled α s i k₀ *
        (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s) k₀ k₀ =
        α * x k₀ + G.weightedDeg k₀ * x k₀ * (s k₀)⁻¹ := by
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one, hdiag]
      change x k₀ * (α + G.weightedDeg k₀ * (s k₀)⁻¹) = _
      ring
    have hrest : ∑ u ∈ Finset.univ.erase k₀, G.basicKernelUnnormScaled α s i u *
        (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s) u k₀ =
        -(∑ u ∈ Finset.univ.erase k₀, x u * G.weight u k₀) * (s k₀)⁻¹ := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne := Finset.ne_of_mem_erase hu
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne, mul_zero,
        zero_add, hoff u hne]
      change x u * (-G.weight u k₀ * (s k₀)⁻¹) = _
      ring
    rw [hdiag_term, hrest]; ring
  have hge : G.weightedDeg k₀ * x k₀ ≤ ∑ u ∈ Finset.univ.erase k₀, x u * G.weight u k₀ := by
    rw [← hsum_w, Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ ↦ by
      rw [mul_comm (x u)]
      exact mul_le_mul_of_nonneg_left (hk₀ u (Finset.mem_univ u)) (G.weight_nonneg u k₀)
  have hnonpos : (G.weightedDeg k₀ * x k₀ -
      ∑ u ∈ Finset.univ.erase k₀, x u * G.weight u k₀) * (s k₀)⁻¹ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) (inv_nonneg.mpr hsk.le)
  have hrhs_nn : 0 ≤ (1 : Matrix V V ℝ) i k₀ := by
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  rw [← hent, hrow] at hrhs_nn
  linarith [mul_neg_of_pos_of_neg hα hxk]

/-- Entrywise nonnegativity `0 ≤ X_ℒ(i, j)` for `0 < α`. -/
theorem basicKernelUnnorm_nonneg {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    {α : ℝ} (hα : 0 < α) (i j : V) : 0 ≤ G.basicKernelUnnorm α i j := by
  rw [← G.basicKernelUnnormScaled_one α]
  exact basicKernelUnnormScaled_nonneg G hα (fun _ ↦ one_pos) i j

private lemma diag_conj_apply_self {V : Type*} [Fintype V] {s : V → ℝ} (hs : ∀ u, 0 < s u)
    (A : Matrix V V ℝ) (i : V) : (invSqrtDiag s * A * sqrtDiag s) i i = A i i := by
  classical
  rw [invSqrtDiag_def, sqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hs i)), one_mul]

/-- Entrywise diagonal and trace comparison `tr(M_ε) ≤ tr(M)` for Kernel 3. -/
theorem trace_fastONLKernel3Mat_le {V : Type*} [Nonempty V] [Fintype V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees) {β lam ε : ℝ} (hlam : 0 < lam)
    (hβ0 : 0 < β) (hβ1 : β * (Fintype.card V : ℝ) < (Fintype.card V : ℝ) + lam) (hε : 0 < ε) :
    (∀ i, 0 ≤ fastONLKernel3Mat G β lam ε i i ∧
        fastONLKernel3Mat G β lam ε i i ≤ regularizedKernel (G.kernelInv3 β) lam i i) ∧
      (fastONLKernel3Mat G β lam ε).trace ≤ (regularizedKernel (G.kernelInv3 β) lam).trace := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden : 0 < (Fintype.card V : ℝ) + lam := by linarith
  have hnum : 0 < (Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ) := sub_pos.mpr hβ1
  set α : ℝ := ((Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ)) /
    ((Fintype.card V : ℝ) + lam)
  set c : ℝ := 2 * lam * (Fintype.card V : ℝ) /
    ((Fintype.card V : ℝ) + lam - β * (Fintype.card V : ℝ))
  have hα : α ∈ Set.Ioo 0 1 := ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith)⟩
  have hc : 0 < c := div_pos (by positivity) hnum
  have hM := regularizedKernel_kernelInv3 G hG hlam hβ0 hβ1
  have hinv := basicKernelNorm_eq_estMat_add_mul_resMat (G := G) ε hG hα
  have hdiag : ∀ i : V, 0 ≤ fastONLKernel3Mat G β lam ε i i ∧
      fastONLKernel3Mat G β lam ε i i ≤ regularizedKernel (G.kernelInv3 β) lam i i := by
    intro i
    have hMii : regularizedKernel (G.kernelInv3 β) lam i i = c * G.basicKernelNorm α i i := by
      rw [hM, Matrix.smul_apply, smul_eq_mul, G.invSqrtDegDiag_def, G.sqrtDegDiag_def,
        diag_conj_apply_self (G.hasPosDegrees_iff.mp hG)]
    have hMεii : fastONLKernel3Mat G β lam ε i i = c * fifoPushNormEstMat G ε α i i := by
      rw [fastONLKernel3Mat_def, Matrix.smul_apply, smul_eq_mul, G.invSqrtDegDiag_def,
        G.sqrtDegDiag_def, diag_conj_apply_self (G.hasPosDegrees_iff.mp hG)]
    have hdiff : 0 ≤ (G.basicKernelNorm α * fifoPushNormResMat G ε α) i i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (basicKernelNorm_nonneg G hG hα i k)
        (fifoPushNormResMat_nonneg hG hα hε k i)
    have hle : fifoPushNormEstMat G ε α i i ≤ G.basicKernelNorm α i i := by
      have hsub := congr_fun (congr_fun hinv i) i
      simp only [Matrix.add_apply] at hsub
      linarith
    rw [hMεii, hMii]
    exact ⟨mul_nonneg hc.le (fifoPushNormEstMat_nonneg hG hα hε i i),
      mul_le_mul_of_nonneg_left hle hc.le⟩
  exact ⟨hdiag, Finset.sum_le_sum fun i _ ↦ (hdiag i).2⟩

/-- Entrywise diagonal and trace comparison `tr(M_ε) ≤ tr(M)` for Kernel 4. -/
theorem trace_fastONLKernel4Mat_le {V : Type*} [Nonempty V] [Fintype V]
    (G : EdgeWeightedGraph V) (hG : G.HasPosDegrees) {β lam ε : ℝ} {s : V → ℝ}
    (hlam : 0 < lam) (hs : ∀ u, 0 < s u)
    (hα_num : 0 < (Fintype.card V : ℝ) * β + lam) (hε : 0 < ε) :
    (∀ i, 0 ≤ fastONLKernel4Mat G s β lam ε i i ∧
        fastONLKernel4Mat G s β lam ε i i ≤ regularizedKernel (G.kernelInv4 β s) lam i i) ∧
      (fastONLKernel4Mat G s β lam ε).trace ≤ (regularizedKernel (G.kernelInv4 β s) lam).trace := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set α : ℝ := ((Fintype.card V : ℝ) * β + lam) / (Fintype.card V : ℝ)
  have hα : 0 < α := div_pos hα_num hn
  have hM := regularizedKernel_kernelInv4 G hlam hs hα_num
  have hinv := basicKernelUnnormScaled_eq_estMat_add_resMat (G := G) (sScale := s) hG hs hα hε
  have hdiag : ∀ i : V, 0 ≤ fastONLKernel4Mat G s β lam ε i i ∧
      fastONLKernel4Mat G s β lam ε i i ≤ regularizedKernel (G.kernelInv4 β s) lam i i := by
    intro i
    have hMii : regularizedKernel (G.kernelInv4 β s) lam i i =
        (2 * lam) * G.basicKernelUnnormScaled α s i i := by
      rw [hM, Matrix.smul_apply, smul_eq_mul, diag_conj_apply_self hs]
    have hMεii : fastONLKernel4Mat G s β lam ε i i =
        (2 * lam) * fifoPushUnnormScaledEstMat G s ε α i i := by
      rw [fastONLKernel4Mat_def, Matrix.smul_apply, smul_eq_mul, diag_conj_apply_self hs]
    have hdiff : 0 ≤ (G.basicKernelUnnormScaled α s *
        fifoPushUnnormScaledResMat G s ε α) i i := by
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (basicKernelUnnormScaled_nonneg G hα hs i k)
        (fifoPushUnnormScaledResMat_nonneg hG hs hα hε k i)
    have hle : fifoPushUnnormScaledEstMat G s ε α i i ≤ G.basicKernelUnnormScaled α s i i := by
      have hsub := congr_fun (congr_fun hinv i) i
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsub
      nlinarith
    rw [hMεii, hMii]
    exact ⟨mul_nonneg (by positivity) (fifoPushUnnormScaledEstMat_nonneg hG hs hα hε i i),
      mul_le_mul_of_nonneg_left hle (by positivity)⟩
  exact ⟨hdiag, Finset.sum_le_sum fun i _ ↦ (hdiag i).2⟩

/-! ### 3. General Relaxation Regret and Theorem 5.1 (`main.tex:282-283, 430-440`) -/

/-- General unparameterized upper bound `xᵀ M x ≤ 2 n (xᵀ x)` and `tr(M) ≤ 2 n^2` for any
positive semidefinite `K⁻¹` (`main.tex:283` worst-case `O(n)` regret discussion). -/
theorem dotProduct_regularizedKernel_mulVec_le_two_card {V : Type*} [Fintype V] [Nonempty V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (x : V → ℝ) :
    dotProduct x (regularizedKernel Kinv lam *ᵥ x) ≤
        2 * (Fintype.card V : ℝ) * dotProduct x x ∧
      (regularizedKernel Kinv lam).trace ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM := regularizedKernel_posDef hK hlam
  let M := regularizedKernel Kinv lam
  have hquad : ∀ z : V → ℝ, dotProduct z (M *ᵥ z) ≤ 2 * (Fintype.card V : ℝ) * dotProduct z z := by
    intro z
    let y := M *ᵥ z
    have hMy : M⁻¹ *ᵥ y = z := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM.isUnit),
        one_mulVec]
    have hlow : (1 / (2 * (Fintype.card V : ℝ))) * dotProduct y y ≤ dotProduct z y := by
      have hMinv : dotProduct y (M⁻¹ *ᵥ y) = (1 / (2 * lam)) * dotProduct y (Kinv *ᵥ y) +
          (1 / (2 * (Fintype.card V : ℝ))) * dotProduct y y := by
        rw [regularizedKernel_inv_eq hK hlam, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
      have hK_nn : 0 ≤ dotProduct y (Kinv *ᵥ y) := by
        simpa using hK.dotProduct_mulVec_nonneg y
      have hzy : dotProduct z y = dotProduct y (M⁻¹ *ᵥ y) := by
        rw [hMy, dotProduct_comm]
      nlinarith [div_nonneg one_pos.le (by positivity : 0 ≤ 2 * lam)]
    have hzy_nn : 0 ≤ dotProduct z y := by
      simpa [y] using hM.posSemidef.dotProduct_mulVec_nonneg z
    have hzz_nn : 0 ≤ dotProduct z z := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hcs : (dotProduct z y) ^ 2 ≤ dotProduct z z * dotProduct y y := by
      simpa [sq] using (Matrix.PosDef.one (n := V) (R := ℝ)).star_dotProduct_mulVec_mul_le z y
    have hzy_le : dotProduct z y ≤ 2 * (Fintype.card V : ℝ) * dotProduct z z := by
      rcases eq_or_lt_of_le hzy_nn with h0 | hpos
      · rw [← h0]; positivity
      · have h1 :=
            mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 / (2 * (Fintype.card V : ℝ)))
        have h2 := mul_le_mul_of_nonneg_right hlow hzz_nn
        nlinarith [one_div_mul_cancel (show 2 * (Fintype.card V : ℝ) ≠ 0 by positivity)]
    exact hzy_le
  have htr : M.trace ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues]
    calc (∑ i : V, hM.isHermitian.eigenvalues i)
        ≤ ∑ _i : V, 2 * (Fintype.card V : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hv := hquad (⇑(hM.isHermitian.eigenvectorBasis i))
          have hnorm : dotProduct (⇑(hM.isHermitian.eigenvectorBasis i))
              (⇑(hM.isHermitian.eigenvectorBasis i)) = 1 := by
            have h := congr_arg (· ^ 2) (hM.isHermitian.eigenvectorBasis.orthonormal.1 i)
            rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
              star_trivial, one_pow] at h
          rw [hnorm, mul_one] at hv
          have hev := hM.isHermitian.eigenvalues_eq i
          simpa only [RCLike.re_to_real, star_trivial] using hev ▸ hv
      _ = 2 * (Fintype.card V : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]; ring
  exact ⟨hquad x, htr⟩

/-- General `Relaxation` regret bound `≤ D √tr(M)` for any positive semidefinite kernel inverse
`K⁻¹ ≽ 0` and regularization `λ > 0`. -/
theorem relaxation_scaledOnlineRegret_le {k n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [NeZero k] (hk : 2 ≤ k) {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ}
    (hlam : 0 < lam) (e : Fin n ≃ V) (y : Fin n → Fin k) {D : ℝ}
    (hD : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ D)
    (hFne : {F : Matrix (Fin k) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    let M := regularizedKernel Kinv lam
    let q := onlinePredictions (relaxationScore M D e) y
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤ D * Real.sqrt M.trace ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        D * Real.sqrt M.trace := by
  intro M q
  have hM_pos : M.PosDef := regularizedKernel_posDef hK hlam
  have hM_symm : M.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM_pos.isHermitian.eq
  have hsym : symMat M = M := symMat_of_isSymm hM_symm
  let score := relaxationScore (k := k) M D e
  let grads := onlineGrads score y
  let ψ := onlineScores score y
  have hgrads : ∀ t, l2VecNorm (grads t) ≤ D := fun t ↦ by
    dsimp only [grads]; rw [onlineGrads_apply_eq]; exact hD (ψ t) (y t)
  have hD_nn : 0 ≤ D :=
    (by rw [l2VecNorm_def]; exact norm_nonneg _ : 0 ≤ l2VecNorm (surrogateSubgrad 0 0)).trans
      (hD 0 0)
  have hscore_eq : ∀ t : Fin n, ψ t = approxHalvedScore M D e t
      (fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩) := fun t ↦ by
    dsimp only [ψ, score, grads]
    rw [onlineScores_eq, approxHalvedScore_of_isSymm hM_symm]
  have hψ_grad : ∀ t : Fin n, surrogateSubgrad (ψ t) (y t) = grads t := fun t ↦
    (onlineGrads_apply_eq score y t).symm
  have htele := sum_dotProduct_approxHalvedScore_le (hsym ▸ hM_pos.posSemidef) e grads hgrads
  rw [approxRelaxation_zero_equiv M hD_nn e Fin.elim0, approxRelaxation_last] at htele
  have hreg1 : scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤
      D * Real.sqrt M.trace := by
    have hcomb := scaledOnlineRegret_le_sum_subgrad_add_sqrt_quadSmoothness_equiv hk hK hlam ψ e y
      hFne
    have hsum_eq : (∑ t : Fin n, dotProduct (surrogateSubgrad (ψ t) (y t)) (ψ t)) =
        ∑ t : Fin n, dotProduct (grads t) (approxHalvedScore M D e t
          (fun j ↦ grads ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩)) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hψ_grad t, hscore_eq t]
    have hagg_eq : (Matrix.of fun i u ↦ surrogateSubgrad (ψ (e.symm u)) (y (e.symm u)) i) =
        aggGradMatrix grads e := by
      rw [aggGradMatrix_of_equiv]; congr 1; ext i u; rw [hψ_grad (e.symm u)]
    have hq_eq : q = fun t ↦ simplexProjPMF (ψ t) := rfl
    rw [hsum_eq, hagg_eq, ← hq_eq] at hcomb
    dsimp only [M] at htele hcomb ⊢
    linarith
  exact ⟨hreg1, (scaledOnlineRegret_paper_scale_le (by omega) Kinv lam e q y).trans hreg1⟩

/-- If the true label matrix `Y` lies in `ℱ_{λ,β}`, then any `scaledOnlineRegret` bound yields the
same bound on total expected 0-1 mistakes `∑_t 𝔼 ℓ(q_t, y_t)`. -/
theorem sum_expectedZeroOneLoss_le_of_isSmoothLabeling {k n : ℕ} {V : Type*} [Fintype V]
    {s lam B : ℝ} {Kinv : Matrix V V ℝ} (e : Fin n ≃ V) (q : Fin n → PMF (Fin k))
    (y : Fin n → Fin k)
    (hY : IsSmoothLabeling Kinv lam (Matrix.of fun i u ↦ oneHot (y (e.symm u)) i))
    (hreg : scaledOnlineRegret s Kinv lam e q y ≤ B) :
    (∑ t, expectedZeroOneLoss (q t) (oneHot (y t))) ≤ B := by
  set Y : Matrix (Fin k) V ℝ := Matrix.of fun i u ↦ oneHot (y (e.symm u)) i
  have hY0 : ∑ t, zeroOneLoss (fun i ↦ Y i (e t)) (oneHot (y t)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hcol : (fun i ↦ Y i (e t)) = oneHot (y t) := by ext i; simp [Y]
    rw [hcol, zeroOneLoss_oneHot]; simp
  have hinf0 : sInf ((fun F : Matrix (Fin k) V ℝ ↦
      ∑ t, zeroOneLoss (fun i ↦ F i (e t)) (oneHot (y t))) ''
      {F | IsSmoothLabeling Kinv lam F}) = 0 := by
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ Finset.sum_nonneg
      fun t _ ↦ (isSmoothLabeling_iff.mp hF).1.zeroOneLoss_col_nonneg (e t) (y t))
    exact csInf_le ⟨0, fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ Finset.sum_nonneg fun t _ ↦
      (isSmoothLabeling_iff.mp hF).1.zeroOneLoss_col_nonneg (e t) (y t)⟩ ⟨Y, hY, hY0⟩
  rw [scaledOnlineRegret_def, hinf0, mul_zero, sub_zero] at hreg
  exact hreg

private lemma posSemidef_kernelInv3_of_mem_Ioo {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : (G.kernelInv3 β).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    change (G.kernelInv3 β)ᴴ = G.kernelInv3 β
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, G.kernelInv3_def, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul, ← G.normAdj_def, G.isSymm_normAdj.eq]) fun x ↦ ?_
  rw [star_trivial, G.kernelInv3_def, ← G.normAdj_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hxx : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [G.dotProduct_normAdj_mulVec_le x]

/-- **Theorem 5.1 (Kernel 3)** (`thm:regret-analysis-relaxation`, `main.tex:430-437`,
`appendix.tex:880-941`): for `2 ≤ n = |V|`, `γ ∈ (0, 1)`, `λ = n^γ`, `β = n^{γ - 1}`, and
`k ≥ 2`, `Relaxation` achieves regret at most `D √(2 n^{1 + γ})` whenever `‖∇_t‖_2 ≤ D`. -/
theorem theorem_5_1_kernelInv3 {k n : ℕ} {V : Type*} [Fintype V] [NeZero k]
    (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (e : Fin n ≃ V) (y : Fin n → Fin k) {D : ℝ}
    (hD : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ D)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling (G.kernelInv3 ((Fintype.card V : ℝ) ^ (γ - 1)))
        ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let Kinv := G.kernelInv3 (nV ^ (γ - 1))
    let q := onlinePredictions (relaxationScore (regularizedKernel Kinv lam) D e) y
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤
        D * Real.sqrt (2 * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        D * Real.sqrt (2 * nV ^ (1 + γ)) := by
  intro nV lam Kinv q
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 < nV := Nat.one_lt_cast.mpr (by omega)
  have hβ0 : 0 ≤ nV ^ (γ - 1) := (Real.rpow_pos_of_pos hn _).le
  have hβ1 : nV ^ (γ - 1) ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg hn1 (sub_neg.mpr hγ.2)).le
  have hK : Kinv.PosSemidef := posSemidef_kernelInv3_of_mem_Ioo G hβ0 hβ1
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hD_nn : 0 ≤ D :=
    (by rw [l2VecNorm_def]; exact norm_nonneg _ : 0 ≤ l2VecNorm (surrogateSubgrad 0 0)).trans
      (hD 0 0)
  have hbase := relaxation_scaledOnlineRegret_le hk hK hlam e y hD hFne
  have htr := trace_regularizedKernel_kernelInv3_rpow_le G hcard γ
  have hsqrt : D * Real.sqrt (regularizedKernel Kinv lam).trace ≤
      D * Real.sqrt (2 * nV ^ (1 + γ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htr) hD_nn
  exact ⟨hbase.1.trans hsqrt, hbase.2.trans hsqrt⟩

/-- True-label smoothness specialization of **Theorem 5.1 (Kernel 3)** (`main.tex:431`), where
`Y ∈ ℱ_{λ, β}` witnesses `ℱ_{λ, β}.Nonempty` and makes `min_{F ∈ ℱ} ∑ ℓ = 0`, bounding expected
0-1 mistakes directly by `D √(2 n^{1 + γ})`. -/
theorem theorem_5_1_kernelInv3_of_smooth_labels {k : ℕ} {V : Type*} [Fintype V] [NeZero k]
    (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (e : Fin (Fintype.card V) ≃ V)
    (y : Fin (Fintype.card V) → Fin k) {D : ℝ}
    (hD : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ D)
    (hY : IsSmoothLabeling (G.kernelInv3 ((Fintype.card V : ℝ) ^ (γ - 1)))
      ((Fintype.card V : ℝ) ^ γ) (Matrix.of fun i u ↦ oneHot (y (e.symm u)) i)) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let Kinv := G.kernelInv3 (nV ^ (γ - 1))
    let q := onlinePredictions (relaxationScore (regularizedKernel Kinv lam) D e) y
    (∑ t, expectedZeroOneLoss (q t) (oneHot (y t))) ≤ D * Real.sqrt (2 * nV ^ (1 + γ)) :=
  sum_expectedZeroOneLoss_le_of_isSmoothLabeling e _ y hY
    (theorem_5_1_kernelInv3 hk G hcard hγ e y hD ⟨_, hY⟩).1

/-- **Theorem 5.1 (Kernel 4)** (`thm:regret-analysis-relaxation`, `main.tex:430-437`,
`appendix.tex:942-956`): for `2 ≤ n = |V|`, `γ ∈ (0, 1)`, `λ = n^γ`, `β = 1 - λ / n`, and
`k ≥ 2`, `Relaxation` achieves regret at most `D √(2 n^{1 + γ})` whenever `‖∇_t‖_2 ≤ D`. -/
theorem theorem_5_1_kernelInv4 {k n : ℕ} {V : Type*} [Fintype V] [NeZero k]
    (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (s : V → ℝ) (e : Fin n ≃ V) (y : Fin n → Fin k) {D : ℝ}
    (hD : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ D)
    (hFne : {F : Matrix (Fin k) V ℝ |
      IsSmoothLabeling (G.kernelInv4 (1 - (Fintype.card V : ℝ) ^ γ / (Fintype.card V : ℝ)) s)
        ((Fintype.card V : ℝ) ^ γ) F}.Nonempty) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let Kinv := G.kernelInv4 (1 - lam / nV) s
    let q := onlinePredictions (relaxationScore (regularizedKernel Kinv lam) D e) y
    scaledOnlineRegret (2 * (1 - 1 / (k : ℝ))) Kinv lam e q y ≤
        D * Real.sqrt (2 * nV ^ (1 + γ)) ∧
      scaledOnlineRegret ((2 * (k : ℝ) - 1) / (k : ℝ)) Kinv lam e q y ≤
        D * Real.sqrt (2 * nV ^ (1 + γ)) := by
  intro nV lam Kinv q
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn : 0 < nV := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 < nV := Nat.one_lt_cast.mpr (by omega)
  have hlam : 0 < lam := Real.rpow_pos_of_pos hn γ
  have hlam_lt : lam < nV := by
    calc lam = nV ^ γ := rfl
      _ < nV ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn1 hγ.2
      _ = nV := Real.rpow_one nV
  have hβ : 0 < 1 - lam / nV := sub_pos.mpr ((div_lt_one hn).mpr hlam_lt)
  have hK : Kinv.PosSemidef := by
    dsimp only [Kinv]; rw [G.kernelInv4_def]
    exact (G.posDef_shift_conj_unnormLaplacian hβ s).posSemidef
  have hD_nn : 0 ≤ D :=
    (by rw [l2VecNorm_def]; exact norm_nonneg _ : 0 ≤ l2VecNorm (surrogateSubgrad 0 0)).trans
      (hD 0 0)
  have hbase := relaxation_scaledOnlineRegret_le hk hK hlam e y hD hFne
  have htr := trace_regularizedKernel_kernelInv4_rpow_le G hcard γ s
  have hsqrt : D * Real.sqrt (regularizedKernel Kinv lam).trace ≤
      D * Real.sqrt (2 * nV ^ (1 + γ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htr) hD_nn
  exact ⟨hbase.1.trans hsqrt, hbase.2.trans hsqrt⟩

/-- True-label smoothness specialization of **Theorem 5.1 (Kernel 4)** (`main.tex:431`). -/
theorem theorem_5_1_kernelInv4_of_smooth_labels {k : ℕ} {V : Type*} [Fintype V] [NeZero k]
    (hk : 2 ≤ k) (G : EdgeWeightedGraph V) (hcard : 2 ≤ Fintype.card V)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 1) (s : V → ℝ) (e : Fin (Fintype.card V) ≃ V)
    (y : Fin (Fintype.card V) → Fin k) {D : ℝ}
    (hD : ∀ (ψ : Fin k → ℝ) (c : Fin k), l2VecNorm (surrogateSubgrad ψ c) ≤ D)
    (hY : IsSmoothLabeling
      (G.kernelInv4 (1 - (Fintype.card V : ℝ) ^ γ / (Fintype.card V : ℝ)) s)
      ((Fintype.card V : ℝ) ^ γ) (Matrix.of fun i u ↦ oneHot (y (e.symm u)) i)) :
    let nV : ℝ := (Fintype.card V : ℝ)
    let lam : ℝ := nV ^ γ
    let Kinv := G.kernelInv4 (1 - lam / nV) s
    let q := onlinePredictions (relaxationScore (regularizedKernel Kinv lam) D e) y
    (∑ t, expectedZeroOneLoss (q t) (oneHot (y t))) ≤ D * Real.sqrt (2 * nV ^ (1 + γ)) :=
  sum_expectedZeroOneLoss_le_of_isSmoothLabeling e _ y hY
    (theorem_5_1_kernelInv4 hk G hcard hγ s e y hD ⟨_, hY⟩).1

/-- Binary (`k = 2`) specialization of **Theorem 5.1** (`main.tex:436`) recovering unscaled
`onlineRegret`: at `D = 2` (Remark 5.2) `onlineRegret ≤ 2 √(2 n^{1 + γ})`, and at the sharp
binary gradient bound `D = 1 / √2` `onlineRegret ≤ √(n^{1 + γ})`. -/
theorem theorem_5_1_binary {n : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    {Kinv : Matrix V V ℝ} (hK : Kinv.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (e : Fin n ≃ V) (y : Fin n → Fin 2)
    (hFne : {F : Matrix (Fin 2) V ℝ | IsSmoothLabeling Kinv lam F}.Nonempty) :
    let M := regularizedKernel Kinv lam
    onlineRegret Kinv lam e (onlinePredictions (relaxationScore M (1 / Real.sqrt 2) e) y) y ≤
        (1 / Real.sqrt 2) * Real.sqrt M.trace ∧
      onlineRegret Kinv lam e (onlinePredictions (relaxationScore M 2 e) y) y ≤
        2 * Real.sqrt M.trace := by
  intro M
  have h1 := (relaxation_scaledOnlineRegret_le (le_refl 2) hK hlam e y
    l2VecNorm_surrogateSubgrad_le_fin_two hFne).1
  have h2 := (relaxation_scaledOnlineRegret_le (le_refl 2) hK hlam e y
    (fun ψ c ↦ l2VecNorm_surrogateSubgrad_le_two (le_refl 2) ψ c) hFne).1
  simp only [Nat.cast_ofNat] at h1 h2
  rw [scaledOnlineRegret_fin_two_eq_onlineRegret] at h1 h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2305_16257
