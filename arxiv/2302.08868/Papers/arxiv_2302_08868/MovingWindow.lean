module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "Richardson Approach or
   Direct Methods? What to Apply in the Ill-Conditioned Least Squares Problem",
   arXiv:2302.08868, https://arxiv.org/abs/2302.08868. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2302_08868.SpectralBridges

/-!
# Moving-Window Harmonic Least Squares and Rank-Two Update

Formalization of Section 1 of Alexander Stotsky, "Richardson Approach or Direct Methods? What to
Apply in the Ill-Conditioned Least Squares Problem" (`arXiv:2302.08868`):

1. **Harmonic regressor** (`harmonicCoord`, `harmonicRegressorVec`, `harmonicRegressor`):
   constant squared Euclidean norm `h + 1`.
2. **Orthogonal shift matrix** (`windowShiftMatrix`): `Ωᵀ * Ω = 1`, `Ω * Ωᵀ = 1`, `IsUnit Ω`,
   and `Ω *ᵥ φ_k = φ_{k + 1}`.
3. **Moving-window least squares and rank-two update** (`windowRhs`, `windowRhsDiff`,
   `windowInfoMatrix`, `windowRankTwoUpdate`, `windowDesignMatrix`, `windowTargetVec`):
   recurrences `b_k = b_{k - 1} + d_k` and `A_k = A_{k - 1} + R_k`, symmetry, positive
   semidefiniteness, zero trace of `R_k`, variational and normal-equation equivalences, uniqueness
   under positive definiteness, signal-plus-noise error decomposition, and `A_k = Ω A_{k-1} Ωᵀ`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2302_08868

/-! ### 1. Harmonic Regressor and Constant Euclidean Norm -/

section HarmonicRegressor

private def evenOddEquiv (h : ℕ) : Fin (h + 1) × Fin 2 ≃ Fin (2 * (h + 1)) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨i.val % 2, Nat.mod_lt _ two_pos⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

private lemma evenOddEquiv_apply (h : ℕ) (r : Fin (h + 1)) (a : Fin 2) :
    evenOddEquiv h (r, a) = ⟨2 * r.val + a.val, by omega⟩ := rfl

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (h : ℕ)
    (f : Fin (2 * (h + 1)) → M) :
    (∑ i : Fin (2 * (h + 1)), f i) =
      ∑ r : Fin (h + 1), (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
  rw [← (evenOddEquiv h).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ ↦ Fin.sum_univ_two _

private lemma div_two_add_one_fin {h : ℕ} (r : Fin (h + 1)) :
    (⟨(2 * r.val + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin (h + 1)) = r :=
  Fin.ext (by dsimp; omega)

/-- The `i`-th coordinate of the real harmonic regressor with frequencies `q : Fin (h + 1) → ℝ`
at step `k : ℕ`, pairing `cos (q r * k)` at `2 * r` with `sin (q r * k)` at `2 * r + 1`. -/
noncomputable def harmonicCoord (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ)
    (i : Fin (2 * (h + 1))) : ℝ :=
  if i.val % 2 = 0 then Real.cos (q ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ * k)
  else Real.sin (q ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ * k)

/-- Definitional formula for `harmonicCoord`. -/
theorem harmonicCoord_def (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) (i : Fin (2 * (h + 1))) :
    harmonicCoord h q k i =
      if i.val % 2 = 0 then Real.cos (q ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ * k)
      else Real.sin (q ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩ * k) := by
  unfold harmonicCoord; rfl

/-- The harmonic regressor coordinate vector `Fin (2 * (h + 1)) → ℝ` at step `k`. -/
noncomputable def harmonicRegressorVec (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    Fin (2 * (h + 1)) → ℝ := harmonicCoord h q k

/-- Definitional formula for `harmonicRegressorVec`. -/
theorem harmonicRegressorVec_def (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    harmonicRegressorVec h q k = harmonicCoord h q k := by
  unfold harmonicRegressorVec; rfl

/-- Even-indexed entry `(2 * r)` of `harmonicRegressorVec` equals `cos (q r * k)`. -/
@[simp, grind =]
theorem harmonicRegressorVec_two_mul (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) (r : Fin (h + 1)) :
    harmonicRegressorVec h q k ⟨2 * r.val, by omega⟩ = Real.cos (q r * k) := by
  rw [harmonicRegressorVec_def, harmonicCoord_def]; simp

/-- Odd-indexed entry `(2 * r + 1)` of `harmonicRegressorVec` equals `sin (q r * k)`. -/
@[simp, grind =]
theorem harmonicRegressorVec_two_mul_add_one (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ)
    (r : Fin (h + 1)) :
    harmonicRegressorVec h q k ⟨2 * r.val + 1, by omega⟩ = Real.sin (q r * k) := by
  rw [harmonicRegressorVec_def, harmonicCoord_def, div_two_add_one_fin]
  split_ifs <;> dsimp at * ; omega

/-- The harmonic regressor as an element of `EuclideanSpace ℝ (Fin (2 * (h + 1)))`. -/
noncomputable def harmonicRegressor (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin (2 * (h + 1))) := WithLp.toLp 2 (harmonicRegressorVec h q k)

/-- Definitional formula for `harmonicRegressor`. -/
theorem harmonicRegressor_def (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    harmonicRegressor h q k = WithLp.toLp 2 (harmonicRegressorVec h q k) := by
  unfold harmonicRegressor; rfl

/-- Underlying coordinate function of `harmonicRegressor`. -/
@[simp, grind =]
theorem ofLp_harmonicRegressor (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    (harmonicRegressor h q k).ofLp = harmonicRegressorVec h q k := by
  rw [harmonicRegressor_def]

/-- Coordinate evaluation of `harmonicRegressor`. -/
@[simp, grind =]
theorem harmonicRegressor_apply (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) (i : Fin (2 * (h + 1))) :
    harmonicRegressor h q k i = harmonicRegressorVec h q k i := by
  rw [harmonicRegressor_def]

/-- The squared Euclidean dot product of `harmonicRegressorVec` with itself is `h + 1`. -/
theorem dotProduct_harmonicRegressorVec_self (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    dotProduct (harmonicRegressorVec h q k) (harmonicRegressorVec h q k) = (h + 1 : ℝ) := by
  rw [dotProduct, sum_fin_two_mul]
  simp_rw [harmonicRegressorVec_two_mul, harmonicRegressorVec_two_mul_add_one, ← sq,
    Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]

/-- The squared Euclidean norm of `harmonicRegressor h q k` is `h + 1`. -/
theorem norm_harmonicRegressor_sq (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    ‖harmonicRegressor h q k‖ ^ 2 = (h + 1 : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hdot := dotProduct_harmonicRegressorVec_self h q k
  rw [dotProduct] at hdot
  simpa only [ofLp_harmonicRegressor, sq] using hdot

end HarmonicRegressor

/-! ### 2. Orthogonal Time-Shift Matrix `Ω` -/

section WindowShiftMatrix

/-- Block-diagonal `2 × 2` rotation matrix advancing the harmonic regressor by one time step:
each diagonal `2 × 2` block is `[[cos (q r), -sin (q r)], [sin (q r), cos (q r)]]`. -/
noncomputable def windowShiftMatrix (h : ℕ) (q : Fin (h + 1) → ℝ) :
    Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ :=
  Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then
      let θ := q ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      if i.val % 2 = 0 then if j.val % 2 = 0 then Real.cos θ else -Real.sin θ
      else if j.val % 2 = 0 then Real.sin θ else Real.cos θ
    else 0

/-- Definitional formula for `windowShiftMatrix`. -/
theorem windowShiftMatrix_def (h : ℕ) (q : Fin (h + 1) → ℝ) :
    windowShiftMatrix h q = Matrix.of fun i j ↦
      if i.val / 2 = j.val / 2 then
        let θ := q ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
        if i.val % 2 = 0 then if j.val % 2 = 0 then Real.cos θ else -Real.sin θ
        else if j.val % 2 = 0 then Real.sin θ else Real.cos θ
      else 0 := by
  unfold windowShiftMatrix; rfl

/-- Off-block entries of `windowShiftMatrix` vanish. -/
@[simp, grind =]
theorem windowShiftMatrix_of_div_ne (h : ℕ) (q : Fin (h + 1) → ℝ)
    {i j : Fin (2 * (h + 1))} (hij : i.val / 2 ≠ j.val / 2) :
    windowShiftMatrix h q i j = 0 := by
  rw [windowShiftMatrix_def, Matrix.of_apply, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hij heq))]

/-- Top-left entry of the `r`-th `2 × 2` rotation block of `windowShiftMatrix`. -/
@[simp, grind =]
theorem windowShiftMatrix_two_mul_two_mul (h : ℕ) (q : Fin (h + 1) → ℝ) (r : Fin (h + 1)) :
    windowShiftMatrix h q ⟨2 * r.val, by omega⟩ ⟨2 * r.val, by omega⟩ = Real.cos (q r) := by
  rw [windowShiftMatrix_def, Matrix.of_apply]; simp

/-- Top-right entry of the `r`-th `2 × 2` rotation block of `windowShiftMatrix`. -/
@[simp, grind =]
theorem windowShiftMatrix_two_mul_two_mul_add_one (h : ℕ) (q : Fin (h + 1) → ℝ)
    (r : Fin (h + 1)) :
    windowShiftMatrix h q ⟨2 * r.val, by omega⟩ ⟨2 * r.val + 1, by omega⟩ = -Real.sin (q r) := by
  rw [windowShiftMatrix_def, Matrix.of_apply]
  split_ifs <;> dsimp at * <;> first | omega | simp

/-- Bottom-left entry of the `r`-th `2 × 2` rotation block of `windowShiftMatrix`. -/
@[simp, grind =]
theorem windowShiftMatrix_two_mul_add_one_two_mul (h : ℕ) (q : Fin (h + 1) → ℝ)
    (r : Fin (h + 1)) :
    windowShiftMatrix h q ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ = Real.sin (q r) := by
  rw [windowShiftMatrix_def, Matrix.of_apply, div_two_add_one_fin]
  split_ifs <;> dsimp at * <;> omega

/-- Bottom-right entry of the `r`-th `2 × 2` rotation block of `windowShiftMatrix`. -/
@[simp, grind =]
theorem windowShiftMatrix_two_mul_add_one_two_mul_add_one (h : ℕ) (q : Fin (h + 1) → ℝ)
    (r : Fin (h + 1)) :
    windowShiftMatrix h q ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val + 1, by omega⟩ =
      Real.cos (q r) := by
  rw [windowShiftMatrix_def, Matrix.of_apply, div_two_add_one_fin]
  split_ifs <;> dsimp at * ; omega

private lemma windowShiftMatrix_row0_zero {h : ℕ} (q : Fin (h + 1) → ℝ)
    {r₁ r₂ : Fin (h + 1)} (b : Fin 2) (hne : r₁ ≠ r₂) :
    windowShiftMatrix h q ⟨2 * r₁.val, by omega⟩ ⟨2 * r₂.val + b.val, by omega⟩ = 0 :=
  windowShiftMatrix_of_div_ne h q (by have := Fin.val_ne_of_ne hne; dsimp; omega)

private lemma windowShiftMatrix_row1_zero {h : ℕ} (q : Fin (h + 1) → ℝ)
    {r₁ r₂ : Fin (h + 1)} (b : Fin 2) (hne : r₁ ≠ r₂) :
    windowShiftMatrix h q ⟨2 * r₁.val + 1, by omega⟩ ⟨2 * r₂.val + b.val, by omega⟩ = 0 :=
  windowShiftMatrix_of_div_ne h q (by have := Fin.val_ne_of_ne hne; dsimp; omega)

private lemma windowShiftMatrix_col0_zero {h : ℕ} (q : Fin (h + 1) → ℝ)
    {r₁ r₂ : Fin (h + 1)} (a : Fin 2) (hne : r₁ ≠ r₂) :
    windowShiftMatrix h q ⟨2 * r₁.val + a.val, by omega⟩ ⟨2 * r₂.val, by omega⟩ = 0 :=
  windowShiftMatrix_of_div_ne h q (by have := Fin.val_ne_of_ne hne; dsimp; omega)

private lemma windowShiftMatrix_col1_zero {h : ℕ} (q : Fin (h + 1) → ℝ)
    {r₁ r₂ : Fin (h + 1)} (a : Fin 2) (hne : r₁ ≠ r₂) :
    windowShiftMatrix h q ⟨2 * r₁.val + a.val, by omega⟩ ⟨2 * r₂.val + 1, by omega⟩ = 0 :=
  windowShiftMatrix_of_div_ne h q (by have := Fin.val_ne_of_ne hne; dsimp; omega)

/-- Left orthogonality `Ωᵀ * Ω = 1` of the harmonic shift matrix `windowShiftMatrix`. -/
theorem windowShiftMatrix_transpose_mul_self (h : ℕ) (q : Fin (h + 1) → ℝ) :
    (windowShiftMatrix h q)ᵀ * windowShiftMatrix h q = 1 := by
  ext i j
  obtain ⟨⟨r₁, a⟩, hi⟩ := (evenOddEquiv h).surjective i
  obtain ⟨⟨r₂, b⟩, hj⟩ := (evenOddEquiv h).surjective j
  subst hi hj
  rw [evenOddEquiv_apply, evenOddEquiv_apply, Matrix.mul_apply, sum_fin_two_mul]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_eq_single r₁
    (fun r _ hne ↦ by
      rw [windowShiftMatrix_row0_zero q a hne, windowShiftMatrix_row1_zero q a hne,
        zero_mul, zero_mul, add_zero])
    (fun hm ↦ False.elim (hm (Finset.mem_univ r₁)))]
  by_cases hr : r₁ = r₂
  · subst hr
    fin_cases a <;> fin_cases b <;>
      simp only [add_zero, windowShiftMatrix_two_mul_two_mul,
        windowShiftMatrix_two_mul_two_mul_add_one, windowShiftMatrix_two_mul_add_one_two_mul,
        windowShiftMatrix_two_mul_add_one_two_mul_add_one]
    · rw [Matrix.one_apply_eq]; nlinarith [Real.cos_sq_add_sin_sq (q r₁)]
    · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]; ring
    · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]; ring
    · rw [Matrix.one_apply_eq]; nlinarith [Real.cos_sq_add_sin_sq (q r₁)]
  · rw [windowShiftMatrix_row0_zero q b hr, windowShiftMatrix_row1_zero q b hr,
      mul_zero, mul_zero, add_zero, Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))]

/-- Right orthogonality `Ω * Ωᵀ = 1` of the harmonic shift matrix `windowShiftMatrix`. -/
theorem windowShiftMatrix_mul_transpose_self (h : ℕ) (q : Fin (h + 1) → ℝ) :
    windowShiftMatrix h q * (windowShiftMatrix h q)ᵀ = 1 :=
  _root_.mul_eq_one_comm.mp (windowShiftMatrix_transpose_mul_self h q)

/-- The harmonic shift matrix `windowShiftMatrix` is invertible (`IsUnit`). -/
theorem isUnit_windowShiftMatrix (h : ℕ) (q : Fin (h + 1) → ℝ) :
    IsUnit (windowShiftMatrix h q) :=
  isUnit_iff_exists_inv.mpr ⟨(windowShiftMatrix h q)ᵀ, windowShiftMatrix_mul_transpose_self h q⟩

/-- Applying `windowShiftMatrix h q` advances the harmonic regressor from step `k` to `k + 1`:
`Ω *ᵥ φ_k = φ_{k + 1}`. -/
theorem windowShiftMatrix_mulVec_harmonicRegressorVec (h : ℕ) (q : Fin (h + 1) → ℝ) (k : ℕ) :
    windowShiftMatrix h q *ᵥ harmonicRegressorVec h q k = harmonicRegressorVec h q (k + 1) := by
  ext i
  obtain ⟨⟨r₁, a⟩, hi⟩ := (evenOddEquiv h).surjective i
  subst hi
  rw [evenOddEquiv_apply, Matrix.mulVec, dotProduct, sum_fin_two_mul]
  rw [Finset.sum_eq_single r₁
    (fun r _ hne ↦ by
      rw [windowShiftMatrix_col0_zero q a hne.symm, windowShiftMatrix_col1_zero q a hne.symm,
        zero_mul, zero_mul, add_zero])
    (fun hm ↦ False.elim (hm (Finset.mem_univ r₁)))]
  rw [harmonicRegressorVec_two_mul, harmonicRegressorVec_two_mul_add_one]
  fin_cases a
  · simp only [add_zero, windowShiftMatrix_two_mul_two_mul,
      windowShiftMatrix_two_mul_two_mul_add_one, harmonicRegressorVec_two_mul, Nat.cast_add,
      Nat.cast_one]
    rw [mul_add, mul_one, Real.cos_add]; ring
  · simp only [windowShiftMatrix_two_mul_add_one_two_mul,
      windowShiftMatrix_two_mul_add_one_two_mul_add_one, harmonicRegressorVec_two_mul_add_one,
      Nat.cast_add, Nat.cast_one]
    rw [mul_add, mul_one, Real.sin_add]; ring

end WindowShiftMatrix

/-! ### 3. Moving-Window Least Squares, Information Matrix, and Rank-Two Update -/

section MovingWindowLeastSquares

/-- Moving-window right-hand side vector `b_k = ∑_{j = k + 1 - w}^{k} y_j φ_j`. -/
noncomputable def windowRhs (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ) :
    Fin (2 * (h + 1)) → ℝ := ∑ j ∈ Finset.Icc (k + 1 - w) k, y j • harmonicRegressorVec h q j

/-- Definitional formula for `windowRhs`. -/
theorem windowRhs_def (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ) :
    windowRhs h q y w k = ∑ j ∈ Finset.Icc (k + 1 - w) k, y j • harmonicRegressorVec h q j := by
  unfold windowRhs; rfl

/-- Coordinate evaluation of `windowRhs`. -/
@[simp, grind =]
theorem windowRhs_apply (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ)
    (i : Fin (2 * (h + 1))) :
    windowRhs h q y w k i = ∑ j ∈ Finset.Icc (k + 1 - w) k, y j * harmonicRegressorVec h q j i := by
  simp [windowRhs_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Moving-window right-hand side increment `d_k = y_k φ_k - y_{k - w} φ_{k - w}`. -/
noncomputable def windowRhsDiff (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ) :
    Fin (2 * (h + 1)) → ℝ :=
  y k • harmonicRegressorVec h q k - y (k - w) • harmonicRegressorVec h q (k - w)

/-- Definitional formula for `windowRhsDiff`. -/
theorem windowRhsDiff_def (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ) :
    windowRhsDiff h q y w k =
      y k • harmonicRegressorVec h q k - y (k - w) • harmonicRegressorVec h q (k - w) := by
  unfold windowRhsDiff; rfl

/-- Coordinate evaluation of `windowRhsDiff`. -/
@[simp, grind =]
theorem windowRhsDiff_apply (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ) (w k : ℕ)
    (i : Fin (2 * (h + 1))) :
    windowRhsDiff h q y w k i =
      y k * harmonicRegressorVec h q k i - y (k - w) * harmonicRegressorVec h q (k - w) i := by
  simp [windowRhsDiff_def]

/-- Moving-window information matrix `A_k = ∑_{j = k + 1 - w}^{k} φ_j φ_jᵀ`. -/
noncomputable def windowInfoMatrix (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ :=
  ∑ j ∈ Finset.Icc (k + 1 - w) k,
    Matrix.vecMulVec (harmonicRegressorVec h q j) (harmonicRegressorVec h q j)

/-- Definitional formula for `windowInfoMatrix`. -/
theorem windowInfoMatrix_def (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowInfoMatrix h q w k =
      ∑ j ∈ Finset.Icc (k + 1 - w) k,
        Matrix.vecMulVec (harmonicRegressorVec h q j) (harmonicRegressorVec h q j) := by
  unfold windowInfoMatrix; rfl

/-- Entry evaluation of `windowInfoMatrix`. -/
@[simp, grind =]
theorem windowInfoMatrix_apply (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (i₁ i₂ : Fin (2 * (h + 1))) :
    windowInfoMatrix h q w k i₁ i₂ =
      ∑ j ∈ Finset.Icc (k + 1 - w) k,
        harmonicRegressorVec h q j i₁ * harmonicRegressorVec h q j i₂ := by
  simp [windowInfoMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Rank-two moving-window update matrix `R_k = φ_k φ_kᵀ - φ_{k - w} φ_{k - w}ᵀ`. -/
noncomputable def windowRankTwoUpdate (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    Matrix (Fin (2 * (h + 1))) (Fin (2 * (h + 1))) ℝ :=
  Matrix.vecMulVec (harmonicRegressorVec h q k) (harmonicRegressorVec h q k) -
    Matrix.vecMulVec (harmonicRegressorVec h q (k - w)) (harmonicRegressorVec h q (k - w))

/-- Definitional formula for `windowRankTwoUpdate`. -/
theorem windowRankTwoUpdate_def (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowRankTwoUpdate h q w k =
      Matrix.vecMulVec (harmonicRegressorVec h q k) (harmonicRegressorVec h q k) -
        Matrix.vecMulVec (harmonicRegressorVec h q (k - w)) (harmonicRegressorVec h q (k - w)) := by
  unfold windowRankTwoUpdate; rfl

/-- Entry evaluation of `windowRankTwoUpdate`. -/
@[simp, grind =]
theorem windowRankTwoUpdate_apply (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (i₁ i₂ : Fin (2 * (h + 1))) :
    windowRankTwoUpdate h q w k i₁ i₂ =
      harmonicRegressorVec h q k i₁ * harmonicRegressorVec h q k i₂ -
        harmonicRegressorVec h q (k - w) i₁ * harmonicRegressorVec h q (k - w) i₂ := by
  simp [windowRankTwoUpdate_def, Matrix.vecMulVec_apply]

/-- Moving-window design matrix of size `w × 2(h + 1)` whose `m`-th row is `φ_{k + 1 - w + m}`. -/
noncomputable def windowDesignMatrix (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    Matrix (Fin w) (Fin (2 * (h + 1))) ℝ :=
  Matrix.of fun m : Fin w ↦ harmonicRegressorVec h q (k + 1 - w + m.val)

/-- Definitional formula for `windowDesignMatrix`. -/
theorem windowDesignMatrix_def (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    windowDesignMatrix h q w k =
      Matrix.of fun m : Fin w ↦ harmonicRegressorVec h q (k + 1 - w + m.val) := by
  unfold windowDesignMatrix; rfl

/-- Entry evaluation of `windowDesignMatrix`. -/
@[simp, grind =]
theorem windowDesignMatrix_apply (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ)
    (m : Fin w) (i : Fin (2 * (h + 1))) :
    windowDesignMatrix h q w k m i = harmonicRegressorVec h q (k + 1 - w + m.val) i := by
  rw [windowDesignMatrix_def, Matrix.of_apply]

/-- Moving-window target vector `y_{k + 1 - w}, ..., y_k` in `EuclideanSpace ℝ (Fin w)`. -/
def windowTargetVec (y : ℕ → ℝ) (w k : ℕ) : EuclideanSpace ℝ (Fin w) :=
  WithLp.toLp 2 (fun m : Fin w ↦ y (k + 1 - w + m.val))

/-- Definitional formula for `windowTargetVec`. -/
theorem windowTargetVec_def (y : ℕ → ℝ) (w k : ℕ) :
    windowTargetVec y w k = WithLp.toLp 2 (fun m : Fin w ↦ y (k + 1 - w + m.val)) := by
  unfold windowTargetVec; rfl

/-- Underlying coordinate function of `windowTargetVec`. -/
@[simp, grind =]
theorem ofLp_windowTargetVec (y : ℕ → ℝ) (w k : ℕ) :
    (windowTargetVec y w k).ofLp = fun m : Fin w ↦ y (k + 1 - w + m.val) := by
  rw [windowTargetVec_def]

/-- Coordinate evaluation of `windowTargetVec`. -/
@[simp, grind =]
theorem windowTargetVec_apply (y : ℕ → ℝ) (w k : ℕ) (m : Fin w) :
    windowTargetVec y w k m = y (k + 1 - w + m.val) := by
  rw [windowTargetVec_def]

private lemma sum_Icc_window_succ {M : Type*} [AddCommGroup M] (f : ℕ → M)
    {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k) :
    (∑ j ∈ Finset.Icc (k + 1 - w) k, f j) =
      (∑ j ∈ Finset.Icc ((k - 1) + 1 - w) (k - 1), f j) + (f k - f (k - w)) := by
  have hs1 := Finset.sum_insert (f := f) (by simp only [Finset.mem_Icc, not_and]; omega :
    k - w ∉ Finset.Icc (k + 1 - w) k)
  have hs2 := Finset.sum_insert (f := f) (by simp only [Finset.mem_Icc, not_and]; omega :
    k ∉ Finset.Icc (k - w) (k - 1))
  rw [show insert (k - w) (Finset.Icc (k + 1 - w) k) = Finset.Icc (k - w) k by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega] at hs1
  rw [show insert k (Finset.Icc (k - w) (k - 1)) = Finset.Icc (k - w) k by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, add_comm] at hs2
  rw [show (k - 1) + 1 - w = k - w by omega]
  exact (eq_sub_of_add_eq' (hs1.symm.trans hs2)).trans (add_sub_assoc _ _ _)

/-- Recursive update of the moving-window right-hand side vector: `b_k = b_{k - 1} + d_k`. -/
theorem windowRhs_succ_eq (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ)
    {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k) :
    windowRhs h q y w k = windowRhs h q y w (k - 1) + windowRhsDiff h q y w k := by
  simpa only [windowRhs_def, windowRhsDiff_def] using
    sum_Icc_window_succ (fun j ↦ y j • harmonicRegressorVec h q j) hw hk

/-- Recursive rank-two update of the moving-window information matrix: `A_k = A_{k - 1} + R_k`. -/
theorem windowInfoMatrix_succ_eq (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hw : 1 ≤ w) (hk : w + 1 ≤ k) :
    windowInfoMatrix h q w k = windowInfoMatrix h q w (k - 1) + windowRankTwoUpdate h q w k := by
  simpa only [windowInfoMatrix_def, windowRankTwoUpdate_def] using
    sum_Icc_window_succ
      (fun j ↦ Matrix.vecMulVec (harmonicRegressorVec h q j) (harmonicRegressorVec h q j)) hw hk

/-- The moving-window information matrix `windowInfoMatrix h q w k` is symmetric. -/
theorem windowInfoMatrix_isSymm (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowInfoMatrix h q w k).IsSymm := by
  ext i₁ i₂; simp only [Matrix.transpose_apply, windowInfoMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The moving-window information matrix `windowInfoMatrix h q w k` is positive semidefinite. -/
theorem windowInfoMatrix_posSemidef (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowInfoMatrix h q w k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (windowInfoMatrix_isSymm h q w k)) fun x ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec, windowInfoMatrix_apply]
  refine (Finset.sum_nonneg fun j (_ : j ∈ Finset.Icc (k + 1 - w) k) ↦
    sq_nonneg (∑ i : Fin (2 * (h + 1)), x i * harmonicRegressorVec h q j i)).trans_eq ?_
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring

/-- The rank-two update matrix `windowRankTwoUpdate h q w k` is symmetric. -/
theorem windowRankTwoUpdate_isSymm (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowRankTwoUpdate h q w k).IsSymm := by
  ext i₁ i₂; simp only [Matrix.transpose_apply, windowRankTwoUpdate_apply]; ring

/-- The trace of the rank-two update matrix `windowRankTwoUpdate h q w k` is `0`. -/
theorem windowRankTwoUpdate_trace (h : ℕ) (q : Fin (h + 1) → ℝ) (w k : ℕ) :
    (windowRankTwoUpdate h q w k).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, windowRankTwoUpdate_apply, Finset.sum_sub_distrib]
  rw [← dotProduct, ← dotProduct, dotProduct_harmonicRegressorVec_self h q k,
    dotProduct_harmonicRegressorVec_self h q (k - w), sub_self]

private lemma sum_fin_window_eq_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {w k : ℕ} (hk : w ≤ k) :
    (∑ m : Fin w, f (k + 1 - w + m.val)) = ∑ j ∈ Finset.Icc (k + 1 - w) k, f j := by
  refine Finset.sum_bij (fun m _ ↦ k + 1 - w + m.val)
    (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun m₁ _ m₂ _ heq ↦ Fin.ext (by omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  exact ⟨⟨j - (k + 1 - w), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- The Gram matrix `Φ_kᵀ * Φ_k` of the moving-window design matrix equals
`windowInfoMatrix h q w k`. -/
theorem windowDesignMatrix_transpose_mul_self (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (windowDesignMatrix h q w k)ᵀ * windowDesignMatrix h q w k = windowInfoMatrix h q w k := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, windowDesignMatrix_apply,
    windowInfoMatrix_apply]
  exact sum_fin_window_eq_sum_Icc
    (fun j ↦ harmonicRegressorVec h q j i₁ * harmonicRegressorVec h q j i₂) hk

/-- Applying `Φ_kᵀ` to the moving-window target vector yields `windowRhs h q y w k`. -/
theorem windowDesignMatrix_transpose_mulVec (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ)
    {w k : ℕ} (hk : w ≤ k) :
    (windowDesignMatrix h q w k)ᵀ *ᵥ (windowTargetVec y w k).ofLp = windowRhs h q y w k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, windowDesignMatrix_apply,
    ofLp_windowTargetVec, windowRhs_apply]
  exact (sum_fin_window_eq_sum_Icc (fun j ↦ harmonicRegressorVec h q j i * y j) hk).trans
    (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

private lemma norm_sq_windowDesignMatrix_sub_windowTargetVec (h : ℕ) (q : Fin (h + 1) → ℝ)
    (y : ℕ → ℝ) {w k : ℕ} (hk : w ≤ k) (θ : Fin (2 * (h + 1)) → ℝ) :
    ‖(windowDesignMatrix h q w k).toEuclideanLin (WithLp.toLp 2 θ) -
        windowTargetVec y w k‖ ^ 2 =
      ∑ j ∈ Finset.Icc (k + 1 - w) k,
        (y j - dotProduct (harmonicRegressorVec h q j) θ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ m : Fin w,
      (((windowDesignMatrix h q w k).toEuclideanLin (WithLp.toLp 2 θ) -
        windowTargetVec y w k) m) ^ 2 =
      (y (k + 1 - w + m.val) -
        dotProduct (harmonicRegressorVec h q (k + 1 - w + m.val)) θ) ^ 2 := fun m ↦ by
    simp only [PiLp.sub_apply, Matrix.toLpLin_apply, windowTargetVec_apply,
      Matrix.mulVec, dotProduct, windowDesignMatrix_apply]
    ring
  simp_rw [hterm]
  exact sum_fin_window_eq_sum_Icc (fun j ↦ (y j - dotProduct (harmonicRegressorVec h q j) θ) ^ 2) hk

/-- Variational equivalence: `θ` is a Euclidean least-squares solution for
`windowDesignMatrix h q w k` and `windowTargetVec y w k` if and only if `θ` minimizes the
moving-window squared error `∑_{j = k + 1 - w}^{k} (y_j - φ_jᵀ θ')^2` over all `θ'`. -/
theorem windowLeastSquares_iff_sum_sq_min (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ)
    {w k : ℕ} (hk : w ≤ k) (θ : EuclideanSpace ℝ (Fin (2 * (h + 1)))) :
    (windowDesignMatrix h q w k).IsLeastSquaresSol (windowTargetVec y w k) θ ↔
      ∀ θ' : Fin (2 * (h + 1)) → ℝ,
        ∑ j ∈ Finset.Icc (k + 1 - w) k,
          (y j - dotProduct (harmonicRegressorVec h q j) θ.ofLp) ^ 2 ≤
        ∑ j ∈ Finset.Icc (k + 1 - w) k,
          (y j - dotProduct (harmonicRegressorVec h q j) θ') ^ 2 := by
  rw [Matrix.isLeastSquaresSol_iff]
  simp_rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [show θ = WithLp.toLp 2 θ.ofLp from (WithLp.toLp_ofLp 2 θ).symm,
    norm_sq_windowDesignMatrix_sub_windowTargetVec h q y hk θ.ofLp]
  refine ⟨fun hmin θ' ↦ ?_, fun hmin z ↦ ?_⟩
  · simpa only [WithLp.ofLp_toLp,
      norm_sq_windowDesignMatrix_sub_windowTargetVec h q y hk θ'] using hmin (WithLp.toLp 2 θ')
  · rw [norm_sq_windowDesignMatrix_sub_windowTargetVec h q y hk z.ofLp]; exact hmin z.ofLp

/-- Characterization of moving-window Euclidean least-squares solutions via the normal equations
`A_k *ᵥ θ = b_k` for `w ≤ k`. -/
theorem windowLeastSquares_iff_normal_eq (h : ℕ) (q : Fin (h + 1) → ℝ) (y : ℕ → ℝ)
    {w k : ℕ} (hk : w ≤ k) (θ : EuclideanSpace ℝ (Fin (2 * (h + 1)))) :
    (windowDesignMatrix h q w k).IsLeastSquaresSol (windowTargetVec y w k) θ ↔
      windowInfoMatrix h q w k *ᵥ θ.ofLp = windowRhs h q y w k := by
  have htfae :=
    ((windowDesignMatrix h q w k).isLeastSquaresSol_tfae (windowTargetVec y w k) θ).out 1 2
  rw [htfae, ← (WithLp.ofLp_injective 2).eq_iff]
  change ((windowDesignMatrix h q w k)ᵀ * windowDesignMatrix h q w k) *ᵥ θ.ofLp =
      (windowDesignMatrix h q w k)ᵀ *ᵥ (windowTargetVec y w k).ofLp ↔
    windowInfoMatrix h q w k *ᵥ θ.ofLp = windowRhs h q y w k
  rw [windowDesignMatrix_transpose_mul_self h q hk,
    windowDesignMatrix_transpose_mulVec h q y hk]

/-- Uniqueness of the moving-window least-squares solution when the information matrix
`windowInfoMatrix h q w k` is positive definite (`w ≤ k`). -/
theorem windowLeastSquares_unique_of_posDef {h : ℕ} {q : Fin (h + 1) → ℝ} {y : ℕ → ℝ}
    {w k : ℕ} (hk : w ≤ k) (hpos : (windowInfoMatrix h q w k).PosDef)
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin (2 * (h + 1)))}
    (h₁ : (windowDesignMatrix h q w k).IsLeastSquaresSol (windowTargetVec y w k) θ₁)
    (h₂ : (windowDesignMatrix h q w k).IsLeastSquaresSol (windowTargetVec y w k) θ₂) :
    θ₁ = θ₂ := by
  rw [windowLeastSquares_iff_normal_eq h q y hk] at h₁ h₂
  exact WithLp.ofLp_injective 2
    (Matrix.mulVec_injective_iff_isUnit.mpr hpos.isUnit (h₁.trans h₂.symm))

/-- Signal-plus-noise decomposition of the moving-window right-hand side vector: when
`y_j = φ_jᵀ θ_* + ξ_j` on `Finset.Icc (k + 1 - w) k`, `b_k(y) = A_k *ᵥ θ_* + b_k(ξ)`. -/
theorem windowRhs_signal_plus_noise (h : ℕ) (q : Fin (h + 1) → ℝ) (y ξ : ℕ → ℝ)
    (θ_star : Fin (2 * (h + 1)) → ℝ) (w k : ℕ)
    (hy : ∀ j ∈ Finset.Icc (k + 1 - w) k,
      y j = dotProduct (harmonicRegressorVec h q j) θ_star + ξ j) :
    windowRhs h q y w k = windowInfoMatrix h q w k *ᵥ θ_star + windowRhs h q ξ w k := by
  ext i
  simp only [Pi.add_apply, windowRhs_apply, Matrix.mulVec, dotProduct, windowInfoMatrix_apply]
  have h1 : ∀ j ∈ Finset.Icc (k + 1 - w) k, y j * harmonicRegressorVec h q j i =
      (∑ i₂ : Fin (2 * (h + 1)),
        harmonicRegressorVec h q j i * harmonicRegressorVec h q j i₂ * θ_star i₂) +
        ξ j * harmonicRegressorVec h q j i := fun j hj ↦ by
    rw [hy j hj, add_mul, dotProduct, Finset.sum_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i₂ _ ↦ by ring)
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i₂ _ ↦ (Finset.sum_mul _ _ _).symm)

/-- Direct-inversion estimation error under the signal-plus-noise model: when
`y_j = φ_jᵀ θ_* + ξ_j` on the window and `A_k` is invertible,
`A_k⁻¹ *ᵥ b_k(y) - θ_* = A_k⁻¹ *ᵥ b_k(ξ)`. -/
theorem windowInfoMatrix_inv_mulVec_signal_plus_noise (h : ℕ) (q : Fin (h + 1) → ℝ) (y ξ : ℕ → ℝ)
    (θ_star : Fin (2 * (h + 1)) → ℝ) (w k : ℕ)
    (hunit : IsUnit (windowInfoMatrix h q w k))
    (hy : ∀ j ∈ Finset.Icc (k + 1 - w) k,
      y j = dotProduct (harmonicRegressorVec h q j) θ_star + ξ j) :
    (windowInfoMatrix h q w k)⁻¹ *ᵥ windowRhs h q y w k - θ_star =
      (windowInfoMatrix h q w k)⁻¹ *ᵥ windowRhs h q ξ w k := by
  rw [windowRhs_signal_plus_noise h q y ξ θ_star w k hy, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec, add_sub_cancel_left]

private lemma mul_vecMulVec_mul_transpose {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    M * Matrix.vecMulVec v v * M.transpose = Matrix.vecMulVec (M *ᵥ v) (M *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Orthogonal time-shift conjugacy of the moving-window information matrix:
`A_k = Ω * A_{k - 1} * Ωᵀ` for `w + 1 ≤ k`. -/
theorem windowInfoMatrix_succ_eq_conj (h : ℕ) (q : Fin (h + 1) → ℝ)
    {w k : ℕ} (hk : w + 1 ≤ k) :
    windowInfoMatrix h q w k =
      windowShiftMatrix h q * windowInfoMatrix h q w (k - 1) * (windowShiftMatrix h q)ᵀ := by
  rw [windowInfoMatrix_def, windowInfoMatrix_def, Finset.mul_sum, Finset.sum_mul,
    show (k - 1) + 1 - w = k - w by omega]
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
      by have := (Finset.mem_Icc.mp hj).2; omega⟩)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have := (Finset.mem_Icc.mp hj₁).1; have := (Finset.mem_Icc.mp hj₂).1; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
      by have := (Finset.mem_Icc.mp hj).2; omega⟩, by omega⟩) (fun j hj ↦ ?_)
  have : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
  have hm := mul_vecMulVec_mul_transpose (windowShiftMatrix h q) (harmonicRegressorVec h q (j - 1))
  rw [windowShiftMatrix_mulVec_harmonicRegressorVec, show (j - 1) + 1 = j by omega] at hm
  exact hm.symm

end MovingWindowLeastSquares

end Papers.arxiv_2302_08868

end
