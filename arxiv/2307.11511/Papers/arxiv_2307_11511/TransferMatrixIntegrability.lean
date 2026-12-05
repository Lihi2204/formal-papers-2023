module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v1), https://arxiv.org/abs/2307.11511v1, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11511.TransferMatrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

/-!
# Integrability, Regularity, and Asymptotics of the $D^{(2)}_3$ Transfer Matrix

This module establishes three core algebraic and analytic properties of the twisted transfer
matrix `transferMat γ φ₁ φ₂ L u` of the length-`L` $D^{(2)}_3$ spin chain under standard Lean
axioms:

* Quantum integrability: the RTT relation for `auxSiteOp` and `monodromy`, together with
  transfer-matrix commutativity `Commute (transferMat γ φ₁ φ₂ L u) (transferMat γ φ₁ φ₂ L v)` for
  all spectral parameters `u, v : ℂ` (via braiding unitarity away from zeros of `ξ` and
  continuity of `rMat` and `transferMat`).
* Regularity at `u = 0`: identification of `transferMat γ φ₁ φ₂ L 0` with `(xi γ 0) ^ L` times
  the twisted one-site translation operator `shiftOp φ₁ φ₂ L`, its explicit inverse `shiftOpInv`,
  the $L$-th power identity `(shiftOp φ₁ φ₂ L) ^ L = tensorPow L (kMat φ₁ φ₂)` in exponential
  form, and commutation with `h1Chain L` and `h2Chain L`.
* Large-$u$ asymptotics: convergence of the rescaled diagonal blocks of `monodromy γ L u` and of
  `exp (-2 * L * u + 4 * L * I * γ) • transferMat γ φ₁ φ₂ L u` as `u.re → +∞`.

## Main declarations

* `liftAuxA`, `liftAuxB`, `partialTraceLeft_liftAuxA_mul_liftAuxB`: lifting operators to two
  auxiliary spaces and their partial-trace factorization.
* `continuous_rMat`, `continuous_transferMat`: continuity in the spectral parameter.
* `rtt_auxSiteOp`, `rtt_monodromy`, `transferMat_commute`: RTT relations and mutual commutativity
  of transfer matrices.
* `cyclicShift`, `shiftOp`, `shiftOpInv`, `transferMat_zero`, `transferMat_zero_inv_eq`,
  `shiftOp_pow_length`, `shiftOp_commute_h1`, `shiftOp_commute_h2`: one-site translation operator
  and regularity at `u = 0`.
* `rMatInfDiag`, `monodromy_scaled_diag_tendsto`, `transferMat_scaled_tendsto`: large-$u$
  asymptotic limits.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v1`, Section 2.2 Eq. `\eqref{TT}`,
  Section 2.4 Eq. `\eqref{onesiteshift}`, Section 5, and Appendix B Eq. `\eqref{transfasym}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_11511

open Complex Matrix
open scoped Kronecker Topology BigOperators

/-! ### Auxiliary-space lifts and partial-trace factorization -/

/-- Lift an operator on `m × n` to `(m × m) × n` acting on the first auxiliary factor `m` and
the quantum space `n`, and as the identity on the second auxiliary factor `m`. -/
def liftAuxA {m n R : Type*} [Zero R] [DecidableEq m] (A : Matrix (m × n) (m × n) R) :
    Matrix ((m × m) × n) ((m × m) × n) R :=
  Matrix.of fun p q ↦ if p.1.2 = q.1.2 then A (p.1.1, p.2) (q.1.1, q.2) else 0

/-- Lift an operator on `m × n` to `(m × m) × n` acting on the second auxiliary factor `m` and
the quantum space `n`, and as the identity on the first auxiliary factor `m`. -/
def liftAuxB {m n R : Type*} [Zero R] [DecidableEq m] (B : Matrix (m × n) (m × n) R) :
    Matrix ((m × m) × n) ((m × m) × n) R :=
  Matrix.of fun p q ↦ if p.1.1 = q.1.1 then B (p.1.2, p.2) (q.1.2, q.2) else 0

theorem liftAuxA_def {m n R : Type*} [Zero R] [DecidableEq m] (A : Matrix (m × n) (m × n) R) :
    liftAuxA A =
      Matrix.of fun p q ↦ if p.1.2 = q.1.2 then A (p.1.1, p.2) (q.1.1, q.2) else 0 := by rfl

theorem liftAuxB_def {m n R : Type*} [Zero R] [DecidableEq m] (B : Matrix (m × n) (m × n) R) :
    liftAuxB B =
      Matrix.of fun p q ↦ if p.1.1 = q.1.1 then B (p.1.2, p.2) (q.1.2, q.2) else 0 := by rfl

@[simp]
theorem liftAuxA_apply {m n R : Type*} [Zero R] [DecidableEq m] (A : Matrix (m × n) (m × n) R)
    (a b : m) (σ : n) (c d : m) (τ : n) :
    liftAuxA A ((a, b), σ) ((c, d), τ) = if b = d then A (a, σ) (c, τ) else 0 := by rfl

@[simp]
theorem liftAuxB_apply {m n R : Type*} [Zero R] [DecidableEq m] (B : Matrix (m × n) (m × n) R)
    (a b : m) (σ : n) (c d : m) (τ : n) :
    liftAuxB B ((a, b), σ) ((c, d), τ) = if a = c then B (b, σ) (d, τ) else 0 := by rfl

@[simp]
theorem liftAuxA_one {m n R : Type*} [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    liftAuxA (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [liftAuxA_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp]
theorem liftAuxB_one {m n R : Type*} [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    liftAuxB (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [liftAuxB_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

@[simp]
theorem liftAuxA_mul {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (A B : Matrix (m × n) (m × n) R) :
    liftAuxA (A * B) = liftAuxA A * liftAuxA B := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [liftAuxA_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hbd : b = d
  · subst hbd; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single b (fun y _ hy ↦ Finset.sum_eq_zero fun ρ _ ↦ by
      simp [hy.symm]) (by simp)]
    simp
  · simp only [hbd, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hby : b = y
    · subst hby; simp [hbd]
    · simp [hby]

@[simp]
theorem liftAuxB_mul {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [NonUnitalNonAssocSemiring R] (A B : Matrix (m × n) (m × n) R) :
    liftAuxB (A * B) = liftAuxB A * liftAuxB B := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [liftAuxB_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hac : a = c
  · subst hac; simp only [↓reduceIte]
    rw [Finset.sum_eq_single a (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun ρ _ ↦ by simp [hx.symm]) (by simp)]
    simp
  · simp only [hac, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hax : a = x
    · subst hax; simp [hac]
    · simp [hax]

private theorem liftAuxA_mul_liftAuxB_apply {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [NonUnitalNonAssocSemiring R] (A B : Matrix (m × n) (m × n) R)
    (a b c d : m) (σ τ : n) :
    (liftAuxA A * liftAuxB B) ((a, b), σ) ((c, d), τ) =
      ∑ ρ : n, A (a, σ) (c, ρ) * B (b, ρ) (d, τ) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftAuxA_apply, liftAuxB_apply]
  rw [Finset.sum_eq_single c
    (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun ρ _ ↦ by simp [hx])
    (by simp),
    Finset.sum_eq_single b (fun y _ hy ↦ Finset.sum_eq_zero fun ρ _ ↦ by simp [hy.symm])
      (by simp)]
  simp

private theorem liftAuxB_mul_liftAuxA_apply {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [NonUnitalNonAssocSemiring R] (B A : Matrix (m × n) (m × n) R)
    (a b c d : m) (σ τ : n) :
    (liftAuxB B * liftAuxA A) ((a, b), σ) ((c, d), τ) =
      ∑ ρ : n, B (b, σ) (d, ρ) * A (a, ρ) (c, τ) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, liftAuxB_apply, liftAuxA_apply]
  rw [Finset.sum_eq_single a
    (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun ρ _ ↦ by simp [hx.symm])
    (by simp),
    Finset.sum_eq_single d (fun y _ hy ↦ Finset.sum_eq_zero fun ρ _ ↦ by simp [hy]) (by simp)]
  simp

theorem partialTraceLeft_liftAuxA_mul_liftAuxB {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Semiring R] (A B : Matrix (m × n) (m × n) R) :
    Matrix.partialTraceLeft (liftAuxA A * liftAuxB B) =
      Matrix.partialTraceLeft A * Matrix.partialTraceLeft B := by
  ext σ τ
  simp only [Matrix.partialTraceLeft_apply, Fintype.sum_prod_type]
  simp_rw [liftAuxA_mul_liftAuxB_apply]
  calc ∑ a : m, ∑ b : m, ∑ ρ : n, A (a, σ) (a, ρ) * B (b, ρ) (b, τ)
      = ∑ a : m, ∑ ρ : n, ∑ b : m, A (a, σ) (a, ρ) * B (b, ρ) (b, τ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ρ : n, ∑ a : m, ∑ b : m, A (a, σ) (a, ρ) * B (b, ρ) (b, τ) := Finset.sum_comm
    _ = ∑ ρ : n, (∑ a : m, A (a, σ) (a, ρ)) * (∑ b : m, B (b, ρ) (b, τ)) := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = (Matrix.partialTraceLeft A * Matrix.partialTraceLeft B) σ τ := by
        simp only [Matrix.mul_apply, Matrix.partialTraceLeft_apply]

private theorem partialTraceLeft_liftAuxB_mul_liftAuxA {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Semiring R] (B A : Matrix (m × n) (m × n) R) :
    Matrix.partialTraceLeft (liftAuxB B * liftAuxA A) =
      Matrix.partialTraceLeft B * Matrix.partialTraceLeft A := by
  ext σ τ
  simp only [Matrix.partialTraceLeft_apply, Fintype.sum_prod_type]
  simp_rw [liftAuxB_mul_liftAuxA_apply]
  calc ∑ a : m, ∑ b : m, ∑ ρ : n, B (b, σ) (b, ρ) * A (a, ρ) (a, τ)
      = ∑ a : m, ∑ ρ : n, ∑ b : m, B (b, σ) (b, ρ) * A (a, ρ) (a, τ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ρ : n, ∑ b : m, ∑ a : m, B (b, σ) (b, ρ) * A (a, ρ) (a, τ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ ρ : n, (∑ b : m, B (b, σ) (b, ρ)) * (∑ a : m, A (a, ρ) (a, τ)) := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = (Matrix.partialTraceLeft B * Matrix.partialTraceLeft A) σ τ := by
        simp only [Matrix.mul_apply, Matrix.partialTraceLeft_apply]

private theorem liftAuxA_kronecker_one {m n R : Type*} [MulZeroOneClass R] [DecidableEq m]
    [DecidableEq n] (K : Matrix m m R) :
    liftAuxA (K ⊗ₖ (1 : Matrix n n R)) =
      (K ⊗ₖ (1 : Matrix m m R)) ⊗ₖ (1 : Matrix n n R) := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [liftAuxA_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem liftAuxB_kronecker_one {m n R : Type*} [MulZeroOneClass R] [DecidableEq m]
    [DecidableEq n] (K : Matrix m m R) :
    liftAuxB (K ⊗ₖ (1 : Matrix n n R)) =
      ((1 : Matrix m m R) ⊗ₖ K) ⊗ₖ (1 : Matrix n n R) := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [liftAuxB_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

private theorem commute_liftAuxA_kronecker_one_liftAuxB {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (K : Matrix m m R) (Y : Matrix (m × n) (m × n) R) :
    Commute (liftAuxA (K ⊗ₖ (1 : Matrix n n R))) (liftAuxB Y) := by
  rw [Commute, SemiconjBy]
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  rw [liftAuxA_mul_liftAuxB_apply, liftAuxB_mul_liftAuxA_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [hρ.symm]) (by simp),
    Finset.sum_eq_single τ (fun ρ _ hρ ↦ by simp [hρ]) (by simp)]
  simp [mul_comm]

private theorem commute_liftAuxB_kronecker_one_liftAuxA {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (K : Matrix m m R) (X : Matrix (m × n) (m × n) R) :
    Commute (liftAuxB (K ⊗ₖ (1 : Matrix n n R))) (liftAuxA X) := by
  rw [Commute, SemiconjBy]
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  rw [liftAuxB_mul_liftAuxA_apply, liftAuxA_mul_liftAuxB_apply]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [hρ.symm]) (by simp),
    Finset.sum_eq_single τ (fun ρ _ hρ ↦ by simp [hρ]) (by simp)]
  simp [mul_comm]

/-! ### Continuity in the spectral parameter -/

private theorem continuous_rEntryJ (q : ℂ) (a b c d : Fin 6) :
    Continuous (fun x : ℂ ↦ rEntryJ q x a b c d) := by
  rw [funext fun x ↦ rEntryJ_def q x a b c d]
  dsimp only
  by_cases h1 : a = c ∧ b = d
  · simp only [eq_true h1, ↓reduceIte]; split_ifs <;> fun_prop
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (!isMidSpin a && !isMidSpin b && decide (b ≠ barSpin a)) = true
    · simp only [h2, ↓reduceIte]; split_ifs <;> fun_prop
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (!isMidSpin a && isMidSpin b) = true
      · simp only [h3, ↓reduceIte]; split_ifs <;> fun_prop
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (isMidSpin a && !isMidSpin b) = true
        · simp only [h4, ↓reduceIte]; split_ifs <;> fun_prop
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (isMidSpin a && isMidSpin b) = true
          · simp only [h5, ↓reduceIte]; split_ifs <;> fun_prop
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (isMidSpin c && isMidSpin d) = true
            · simp only [h6, ↓reduceIte]; split_ifs <;> fun_prop
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> fun_prop

/-- The $D^{(2)}_3$ R-matrix `rMat γ u` is continuous in the spectral parameter `u : ℂ`. -/
theorem continuous_rMat (γ : ℂ) : Continuous (rMat γ) := by
  refine continuous_matrix fun ⟨a, b⟩ ⟨c, d⟩ ↦ ?_
  simp only [rMat_apply]
  exact ((Complex.continuous_exp.comp (by fun_prop)).mul
    ((continuous_rEntryJ (Complex.exp (Complex.I * γ)) a b c d).comp Complex.continuous_exp))

private theorem continuous_auxSiteOp (L : ℕ) (i : Fin L) :
    Continuous (auxSiteOp L i) := by
  refine continuous_matrix fun ⟨a, σ⟩ ⟨c, τ⟩ ↦ ?_
  simp only [auxSiteOp_apply]
  split_ifs
  · exact (continuous_apply (c, τ i)).comp (continuous_apply (a, σ i))
  · exact continuous_const

private theorem continuous_monodromy (γ : ℂ) (L : ℕ) : Continuous (monodromy γ L) := by
  have hfold : ∀ xs : List (ℂ → Matrix (Fin 6 × (Fin L → Fin 6))
      (Fin 6 × (Fin L → Fin 6)) ℂ),
      (∀ f ∈ xs, Continuous f) →
      Continuous (fun u ↦ (xs.map fun f ↦ f u).foldl (· * ·) 1) := by
    intro xs hxs
    induction xs using List.reverseRecOn with
    | nil => simpa using continuous_const
    | append_singleton xs f ih =>
      simp only [List.map_append, List.map_singleton, List.foldl_concat]
      exact (ih fun g hg ↦ hxs g (by simp [hg])).matrix_mul (hxs f (by simp))
  have hmap : ∀ u : ℂ, monodromy γ L u =
      ((List.ofFn (fun k : Fin L ↦ fun w ↦ auxSiteOp L (Fin.rev k) (rMat γ w))).map
        fun f ↦ f u).foldl (· * ·) 1 := fun u ↦ by
    rw [monodromy_def, List.map_ofFn]; rfl
  rw [show monodromy γ L = fun u ↦ ((List.ofFn (fun k : Fin L ↦ fun w ↦
    auxSiteOp L (Fin.rev k) (rMat γ w))).map fun f ↦ f u).foldl (· * ·) 1 from funext hmap]
  refine hfold _ fun f hf ↦ ?_
  rcases List.mem_ofFn.mp hf with ⟨k, rfl⟩
  exact (continuous_auxSiteOp L (Fin.rev k)).comp (continuous_rMat γ)

/-- The twisted transfer matrix `transferMat γ φ₁ φ₂ L u` is continuous in `u : ℂ`. -/
theorem continuous_transferMat (γ φ₁ φ₂ : ℂ) (L : ℕ) :
    Continuous (transferMat γ φ₁ φ₂ L) := by
  refine continuous_matrix fun σ τ ↦ ?_
  simp only [transferMat_apply]
  exact continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul
    ((continuous_pi_iff.mp ((continuous_pi_iff.mp (continuous_monodromy γ L)) (a, σ))) (a, τ))

/-! ### RTT relation and transfer-matrix commutativity -/

private def splitAux2Equiv (L : ℕ) (i : Fin L) :
    (Fin 6 × Fin 6) × (Fin L → Fin 6) ≃
      (Fin 6 × Fin 6 × Fin 6) × ({j : Fin L // j ≠ i} → Fin 6) where
  toFun p := ((p.1.1, p.1.2, p.2 i), fun j ↦ p.2 j.1)
  invFun q := ((q.1.1, q.1.2.1), fun j ↦ if h : j = i then q.1.2.2 else q.2 ⟨j, h⟩)
  left_inv p := Prod.ext rfl (funext fun j ↦ by by_cases h : j = i <;> simp [h])
  right_inv q := Prod.ext (Prod.ext rfl (Prod.ext rfl (by simp)))
    (funext fun ⟨j, hj⟩ ↦ by simp [hj])

private theorem reindex_mul_eq {α β R : Type*} [Fintype α] [Fintype β]
    [NonAssocSemiring R] (e : α ≃ β) (X Y : Matrix α α R) :
    Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private theorem reindex_kronecker_one_split2 (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Matrix.reindex (splitAux2Equiv L i) (splitAux2Equiv L i)
      (R ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) =
      op12 R ⊗ₖ (1 : Matrix ({j : Fin L // j ≠ i} → Fin 6)
        ({j : Fin L // j ≠ i} → Fin 6) ℂ) := by
  ext ⟨⟨a, b, s⟩, σ⟩ ⟨⟨c, d, t⟩, τ⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitAux2Equiv, Equiv.coe_fn_symm_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply, op12_apply]
  by_cases hst : s = t <;> by_cases hστ : σ = τ
  · subst hst; subst hστ; simp
  · subst hst
    have hne : (fun j : Fin L ↦ if h : j = i then s else σ ⟨j, h⟩) ≠
        (fun j : Fin L ↦ if h : j = i then s else τ ⟨j, h⟩) := by
      intro h; apply hστ; refine funext fun ⟨j, hj⟩ ↦ ?_
      have hj' := congrFun h j
      simpa [hj] using hj'
    simp [hστ, hne]
  · have hne : (fun j : Fin L ↦ if h : j = i then s else σ ⟨j, h⟩) ≠
        (fun j : Fin L ↦ if h : j = i then t else τ ⟨j, h⟩) := by
      intro h; apply hst; simpa using congrFun h i
    simp [hst, hne]
  · have hne : (fun j : Fin L ↦ if h : j = i then s else σ ⟨j, h⟩) ≠
        (fun j : Fin L ↦ if h : j = i then t else τ ⟨j, h⟩) := by
      intro h; apply hst; simpa using congrFun h i
    simp [hst, hne]

private theorem reindex_liftAuxA_auxSiteOp (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Matrix.reindex (splitAux2Equiv L i) (splitAux2Equiv L i)
      (liftAuxA (auxSiteOp L i R)) =
      op13 R ⊗ₖ (1 : Matrix ({j : Fin L // j ≠ i} → Fin 6)
        ({j : Fin L // j ≠ i} → Fin 6) ℂ) := by
  ext ⟨⟨a, b, s⟩, σ⟩ ⟨⟨c, d, t⟩, τ⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitAux2Equiv, Equiv.coe_fn_symm_mk,
    liftAuxA_apply, auxSiteOp_apply, ↓reduceDIte, Matrix.kroneckerMap_apply, op13_apply,
    Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ
    have hp : ∀ j : Fin L, j ≠ i →
        (if h : j = i then s else σ ⟨j, h⟩) = (if h : j = i then t else σ ⟨j, h⟩) :=
      fun j hj ↦ by simp [hj]
    simp only [↓reduceIte, mul_one, ite_eq_left_iff.mpr fun hn ↦ absurd hp hn]
  · have hn : ¬ (∀ j : Fin L, (hj : j ≠ i) →
        (if h : j = i then s else σ ⟨j, h⟩) = (if h : j = i then t else τ ⟨j, h⟩)) :=
      fun H ↦ hστ (funext fun ⟨j, hj⟩ ↦ by simpa [hj] using H j hj)
    simp [hστ, hn]

private theorem reindex_liftAuxB_auxSiteOp (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Matrix.reindex (splitAux2Equiv L i) (splitAux2Equiv L i)
      (liftAuxB (auxSiteOp L i R)) =
      op23 R ⊗ₖ (1 : Matrix ({j : Fin L // j ≠ i} → Fin 6)
        ({j : Fin L // j ≠ i} → Fin 6) ℂ) := by
  ext ⟨⟨a, b, s⟩, σ⟩ ⟨⟨c, d, t⟩, τ⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitAux2Equiv, Equiv.coe_fn_symm_mk,
    liftAuxB_apply, auxSiteOp_apply, ↓reduceDIte, Matrix.kroneckerMap_apply, op23_apply,
    Matrix.one_apply]
  by_cases hστ : σ = τ
  · subst hστ
    have hp : ∀ j : Fin L, j ≠ i →
        (if h : j = i then s else σ ⟨j, h⟩) = (if h : j = i then t else σ ⟨j, h⟩) :=
      fun j hj ↦ by simp [hj]
    simp only [↓reduceIte, mul_one, ite_eq_left_iff.mpr fun hn ↦ absurd hp hn]
  · have hn : ¬ (∀ j : Fin L, (hj : j ≠ i) →
        (if h : j = i then s else σ ⟨j, h⟩) = (if h : j = i then t else τ ⟨j, h⟩)) :=
      fun H ↦ hστ (funext fun ⟨j, hj⟩ ↦ by simpa [hj] using H j hj)
    simp [hστ, hn]

/-- Single-site RTT intertwining relation for `auxSiteOp`. -/
theorem rtt_auxSiteOp (γ : ℂ) (L : ℕ) (i : Fin L) (u v : ℂ) :
    (rMat γ (u - v) ⊗ₖ 1) * liftAuxA (auxSiteOp L i (rMat γ u)) *
        liftAuxB (auxSiteOp L i (rMat γ v)) =
      liftAuxB (auxSiteOp L i (rMat γ v)) * liftAuxA (auxSiteOp L i (rMat γ u)) *
        (rMat γ (u - v) ⊗ₖ 1) := by
  apply (Matrix.reindex (splitAux2Equiv L i) (splitAux2Equiv L i)).injective
  simp only [reindex_mul_eq, reindex_kronecker_one_split2, reindex_liftAuxA_auxSiteOp,
    reindex_liftAuxB_auxSiteOp]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one, rMat_ybe γ u v]

private theorem commute_liftAuxA_liftAuxB_auxSiteOp (L : ℕ) {i j : Fin L} (hij : i ≠ j)
    (R₁ R₂ : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Commute (liftAuxA (auxSiteOp L i R₁)) (liftAuxB (auxSiteOp L j R₂)) := by
  rw [Commute, SemiconjBy]
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  rw [liftAuxA_mul_liftAuxB_apply, liftAuxB_mul_liftAuxA_apply]
  by_cases hrest : ∀ k : Fin L, k ≠ i → k ≠ j → σ k = τ k
  · let ρ₁ : Fin L → Fin 6 := Function.update σ i (τ i)
    let ρ₂ : Fin L → Fin 6 := Function.update σ j (τ j)
    have h1a : ∀ k ≠ i, σ k = ρ₁ k := fun k hk ↦ (Function.update_of_ne hk (τ i) σ).symm
    have h1b : ∀ k ≠ j, ρ₁ k = τ k := fun k hk ↦
      if hki : k = i then hki ▸ by simp [ρ₁] else by simp [ρ₁, hki, hrest k hki hk]
    have h2a : ∀ k ≠ j, σ k = ρ₂ k := fun k hk ↦ (Function.update_of_ne hk (τ j) σ).symm
    have h2b : ∀ k ≠ i, ρ₂ k = τ k := fun k hk ↦
      if hkj : k = j then hkj ▸ by simp [ρ₂] else by simp [ρ₂, hkj, hrest k hk hkj]
    rw [Finset.sum_eq_single ρ₁ (fun ρ _ hρ ↦ by
      by_cases p1 : ∀ k ≠ i, σ k = ρ k <;> by_cases p2 : ∀ k ≠ j, ρ k = τ k
      · exact absurd (funext fun k ↦ if hki : k = i then hki ▸ by simp [ρ₁, p2 i hij]
          else by simp [ρ₁, hki, (p1 k hki).symm]) hρ
      all_goals simp [p1, p2]) (by simp),
      Finset.sum_eq_single ρ₂ (fun ρ _ hρ ↦ by
      by_cases p1 : ∀ k ≠ j, σ k = ρ k <;> by_cases p2 : ∀ k ≠ i, ρ k = τ k
      · exact absurd (funext fun k ↦ if hkj : k = j then hkj ▸ by simp [ρ₂, p2 j hij.symm]
          else by simp [ρ₂, hkj, (p1 k hkj).symm]) hρ
      all_goals simp [p1, p2]) (by simp)]
    simp only [auxSiteOp_apply]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1b hn, ite_eq_left_iff.mpr fun hn ↦ absurd h1a hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h2a hn, ite_eq_left_iff.mpr fun hn ↦ absurd h2b hn]
    simp only [ρ₁, ρ₂, Function.update_self, Function.update_of_ne hij.symm,
      Function.update_of_ne hij]
    rw [mul_comm]
  · rw [Finset.sum_eq_zero (fun ρ _ ↦ by
      by_cases p1 : ∀ k ≠ i, σ k = ρ k <;> by_cases p2 : ∀ k ≠ j, ρ k = τ k
      · exact absurd (fun k hki hkj ↦ (p1 k hki).trans (p2 k hkj)) hrest
      all_goals simp [p1, p2]),
      Finset.sum_eq_zero (fun ρ _ ↦ by
      by_cases p1 : ∀ k ≠ j, σ k = ρ k <;> by_cases p2 : ∀ k ≠ i, ρ k = τ k
      · exact absurd (fun k hki hkj ↦ (p1 k hkj).trans (p2 k hki)) hrest
      all_goals simp [p1, p2])]

private theorem foldl_mul_cons_eq' {α : Type*} [Monoid α] (a : α) (xs : List α) :
    xs.foldl (· * ·) a = a * xs.foldl (· * ·) 1 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, one_mul]; rw [ih (a * x), ih x, mul_assoc]

private theorem commute_foldl_mul {α : Type*} [Monoid α] {x : α} {xs : List α}
    (hx : ∀ y ∈ xs, Commute x y) : Commute x (xs.foldl (· * ·) 1) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, one_mul, foldl_mul_cons_eq']
    exact (hx y List.mem_cons_self).mul_right (ih fun z hz ↦ hx z (List.mem_cons_of_mem y hz))

/-- Global RTT intertwining relation for the monodromy matrix `monodromy`. -/
theorem rtt_monodromy (γ : ℂ) (L : ℕ) (u v : ℂ) :
    (rMat γ (u - v) ⊗ₖ 1) * liftAuxA (monodromy γ L u) * liftAuxB (monodromy γ L v) =
      liftAuxB (monodromy γ L v) * liftAuxA (monodromy γ L u) * (rMat γ (u - v) ⊗ₖ 1) := by
  let R := rMat γ (u - v) ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)
  have hlist : ∀ xs : List (Fin L), xs.Nodup →
      R * liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1) *
          liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1) =
        liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1) *
          liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1) * R := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.foldl_cons, one_mul]
      rw [foldl_mul_cons_eq' (auxSiteOp L x (rMat γ u)),
        foldl_mul_cons_eq' (auxSiteOp L x (rMat γ v)), liftAuxA_mul, liftAuxB_mul]
      have hCommA : Commute (liftAuxA (auxSiteOp L x (rMat γ u)))
          (liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1)) := by
        have hmap : liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1) =
            (xs.map fun i ↦ liftAuxB (auxSiteOp L i (rMat γ v))).foldl (· * ·) 1 := by
          clear hnd ih; induction xs using List.reverseRecOn with
          | nil => simp
          | append_singleton ys y ihy =>
            simp only [List.map_append, List.map_singleton, List.foldl_concat, liftAuxB_mul, ihy]
        rw [hmap]
        refine commute_foldl_mul fun Y hY ↦ ?_
        rcases List.mem_map.mp hY with ⟨y, hy, rfl⟩
        exact commute_liftAuxA_liftAuxB_auxSiteOp L (fun h ↦ hnd.1 (by subst h; exact hy)) _ _
      have hCommB : Commute (liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1))
          (liftAuxB (auxSiteOp L x (rMat γ v))) := by
        have hmap : liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1) =
            (xs.map fun i ↦ liftAuxA (auxSiteOp L i (rMat γ u))).foldl (· * ·) 1 := by
          clear hnd ih hCommA; induction xs using List.reverseRecOn with
          | nil => simp
          | append_singleton ys y ihy =>
            simp only [List.map_append, List.map_singleton, List.foldl_concat, liftAuxA_mul, ihy]
        rw [hmap]
        refine (commute_foldl_mul fun X hX ↦ ?_).symm
        rcases List.mem_map.mp hX with ⟨y, hy, rfl⟩
        exact (commute_liftAuxA_liftAuxB_auxSiteOp L
          (fun h ↦ hnd.1 (by subst h; exact hy)) _ _).symm
      have hR : rMat γ (u - v) ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) = R := rfl
      calc R * (liftAuxA (auxSiteOp L x (rMat γ u)) *
              liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1)) *
            (liftAuxB (auxSiteOp L x (rMat γ v)) *
              liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1))
          = R * liftAuxA (auxSiteOp L x (rMat γ u)) *
              (liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1) *
                liftAuxB (auxSiteOp L x (rMat γ v))) *
              liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1) := by
            simp only [Matrix.mul_assoc]
        _ = (R * liftAuxA (auxSiteOp L x (rMat γ u)) * liftAuxB (auxSiteOp L x (rMat γ v))) *
              liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1) *
              liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1) := by
            rw [hCommB.eq]; simp only [Matrix.mul_assoc]
        _ = liftAuxB (auxSiteOp L x (rMat γ v)) * liftAuxA (auxSiteOp L x (rMat γ u)) *
              (R * liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1) *
                liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1)) := by
            rw [← hR, rtt_auxSiteOp γ L x u v, hR]; simp only [Matrix.mul_assoc]
        _ = liftAuxB (auxSiteOp L x (rMat γ v)) *
              (liftAuxA (auxSiteOp L x (rMat γ u)) *
                liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1)) *
              liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1) * R := by
            rw [ih hnd.2]; simp only [Matrix.mul_assoc]
        _ = liftAuxB (auxSiteOp L x (rMat γ v)) *
              liftAuxB ((xs.map fun i ↦ auxSiteOp L i (rMat γ v)).foldl (· * ·) 1) *
              (liftAuxA (auxSiteOp L x (rMat γ u)) *
                liftAuxA ((xs.map fun i ↦ auxSiteOp L i (rMat γ u)).foldl (· * ·) 1)) * R := by
            rw [hCommA.eq]; simp only [Matrix.mul_assoc]
  have hrev : List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k) (rMat γ u)) =
      ((List.finRange L).map Fin.rev).map fun i ↦ auxSiteOp L i (rMat γ u) := by
    refine List.ext_getElem (by simp) fun k hk _ ↦ by simp
  have hrev' : List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k) (rMat γ v)) =
      ((List.finRange L).map Fin.rev).map fun i ↦ auxSiteOp L i (rMat γ v) := by
    refine List.ext_getElem (by simp) fun k hk _ ↦ by simp
  rw [monodromy_def, monodromy_def, hrev, hrev']
  exact hlist ((List.finRange L).map Fin.rev) ((List.nodup_finRange L).map Fin.rev_injective)

private theorem partialTraceLeft_kronecker_one_comm' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y) =
      Matrix.partialTraceLeft (Y * (A ⊗ₖ (1 : Matrix n n ℂ))) := by
  ext σ τ
  simp only [Matrix.partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [hρ.symm]) (by simp),
    Finset.sum_eq_single τ (fun ρ _ hρ ↦ by simp [hρ]) (by simp)]
  simp [mul_comm]

private theorem transferMat_commute_of_xi_ne_zero (γ φ₁ φ₂ : ℂ) (L : ℕ) {u v : ℂ}
    (hxi : xi γ (u - v) * xi γ (v - u) ≠ 0) :
    Commute (transferMat γ φ₁ φ₂ L u) (transferMat γ φ₁ φ₂ L v) := by
  let I_q : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ := 1
  let R : Matrix ((Fin 6 × Fin 6) × (Fin L → Fin 6)) ((Fin 6 × Fin 6) × (Fin L → Fin 6)) ℂ :=
    rMat γ (u - v) ⊗ₖ I_q
  let R' : Matrix ((Fin 6 × Fin 6) × (Fin L → Fin 6)) ((Fin 6 × Fin 6) × (Fin L → Fin 6)) ℂ :=
    swap21 (rMat γ (v - u)) ⊗ₖ I_q
  let K : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ := kMat φ₁ φ₂ ⊗ₖ I_q
  let KA := liftAuxA K; let KB := liftAuxB K
  let TA := liftAuxA (monodromy γ L u); let TB := liftAuxB (monodromy γ L v)
  let c : ℂ := xi γ (u - v) * xi γ (v - u)
  have hRR' : R * R' = c • 1 := by
    rw [show R * R' = (rMat γ (u - v) * swap21 (rMat γ (-(u - v)))) ⊗ₖ (I_q * I_q) by
      simp only [R, R', show -(u - v) = v - u by ring, ← Matrix.mul_kronecker_mul],
      rMat_unitarity γ (u - v), mul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one,
      show -(u - v) = v - u by ring]
  have hR'R : R' * R = c • 1 := by
    have hu := congrArg swap21 (rMat_unitarity γ (v - u))
    simp only [swap21_mul, swap21_swap21, swap21_smul, swap21_one,
      show -(v - u) = u - v by ring, mul_comm (xi γ (v - u)) (xi γ (u - v))] at hu
    rw [show R' * R = (swap21 (rMat γ (v - u)) * rMat γ (u - v)) ⊗ₖ (I_q * I_q) by
      simp only [R, R', ← Matrix.mul_kronecker_mul], hu, mul_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]
  have hKAKB : KA * KB = (kMat φ₁ φ₂ ⊗ₖ kMat φ₁ φ₂) ⊗ₖ I_q := by
    dsimp only [KA, KB, K]
    rw [liftAuxA_kronecker_one, liftAuxB_kronecker_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one]
  have hRKK : Commute R (KA * KB) := by
    rw [Commute, SemiconjBy, hKAKB]
    dsimp only [R]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      (rMat_commute_kMat_kronecker γ (u - v) φ₁ φ₂).eq]
  have hKBTA : Commute KB TA := commute_liftAuxB_kronecker_one_liftAuxA (kMat φ₁ φ₂) _
  have hKATB : Commute KA TB := commute_liftAuxA_kronecker_one_liftAuxB (kMat φ₁ φ₂) _
  have hKAKB_comm : Commute KA KB := commute_liftAuxA_kronecker_one_liftAuxB (kMat φ₁ φ₂) _
  have hMain : R * ((KA * KB) * (TA * TB)) * R' = c • ((KA * KB) * (TB * TA)) := by
    calc R * ((KA * KB) * (TA * TB)) * R'
        = (KA * KB) * (R * TA * TB) * R' := by
          rw [← Matrix.mul_assoc R, hRKK.eq]; simp only [Matrix.mul_assoc]
      _ = (KA * KB) * (TB * TA * R) * R' := by rw [rtt_monodromy γ L u v]
      _ = ((KA * KB) * (TB * TA)) * (R * R') := by simp only [Matrix.mul_assoc]
      _ = c • ((KA * KB) * (TB * TA)) := by rw [hRR', Matrix.mul_smul, mul_one]
  have hTr := congrArg Matrix.partialTraceLeft hMain
  rw [Matrix.mul_assoc R ((KA * KB) * (TA * TB)) R',
    partialTraceLeft_kronecker_one_comm' (rMat γ (u - v)) (((KA * KB) * (TA * TB)) * R'),
    Matrix.mul_assoc ((KA * KB) * (TA * TB)) R' R, hR'R, Matrix.mul_smul, mul_one,
    Matrix.partialTraceLeft_smul, Matrix.partialTraceLeft_smul] at hTr
  have hLHS : Matrix.partialTraceLeft ((KA * KB) * (TA * TB)) =
      transferMat γ φ₁ φ₂ L u * transferMat γ φ₁ φ₂ L v := by
    have hmul : (KA * KB) * (TA * TB) =
        liftAuxA (K * monodromy γ L u) * liftAuxB (K * monodromy γ L v) := by
      rw [liftAuxA_mul, liftAuxB_mul]
      calc (KA * KB) * (TA * TB) = KA * (KB * TA) * TB := by simp only [Matrix.mul_assoc]
        _ = (KA * TA) * (KB * TB) := by rw [hKBTA.eq]; simp only [Matrix.mul_assoc]
    rw [hmul, partialTraceLeft_liftAuxA_mul_liftAuxB, ← transferMat_def, ← transferMat_def]
  have hRHS : Matrix.partialTraceLeft ((KA * KB) * (TB * TA)) =
      transferMat γ φ₁ φ₂ L v * transferMat γ φ₁ φ₂ L u := by
    have hmul : (KA * KB) * (TB * TA) =
        liftAuxB (K * monodromy γ L v) * liftAuxA (K * monodromy γ L u) := by
      rw [liftAuxB_mul, liftAuxA_mul]
      calc (KA * KB) * (TB * TA) = KB * (KA * TB) * TA := by
            rw [hKAKB_comm.eq]; simp only [Matrix.mul_assoc]
        _ = (KB * TB) * (KA * TA) := by rw [hKATB.eq]; simp only [Matrix.mul_assoc]
    rw [hmul, partialTraceLeft_liftAuxB_mul_liftAuxA, ← transferMat_def, ← transferMat_def]
  rw [hLHS, hRHS] at hTr
  exact smul_right_injective (Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) hxi hTr

private theorem complex_sinh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    Complex.sinh z ≠ 0 := by
  intro h
  have h1 : Complex.exp z = Complex.exp (-z) := by
    rw [Complex.sinh, div_eq_zero_iff] at h
    rcases h with hsub | h2
    · exact sub_eq_zero.mp hsub
    · norm_num at h2
  have hnorm := congrArg norm h1
  simp only [Complex.norm_exp, Complex.neg_re] at hnorm
  have hre : z.re = -z.re := Real.exp_injective hnorm
  apply hz
  linarith

private theorem exists_nat_add_inv_ne (a c : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, a + ((n : ℝ) + 1)⁻¹ ≠ c := by
  by_cases h : c ≤ a
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    linarith
  · push Not at h
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hn)
    rw [one_div] at hN
    linarith

/-- Quantum integrability `\eqref{TT}`: transfer matrices at arbitrary spectral parameters `u`
and `v` commute. -/
theorem transferMat_commute (γ φ₁ φ₂ : ℂ) (L : ℕ) (u v : ℂ) :
    Commute (transferMat γ φ₁ φ₂ L u) (transferMat γ φ₁ φ₂ L v) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_add_inv_ne (u.re - v.re) (-(2 * Complex.I * γ).re)
  obtain ⟨N₂, hN₂⟩ := exists_nat_add_inv_ne (u.re - v.re) (-(4 * Complex.I * γ).re)
  obtain ⟨N₃, hN₃⟩ := exists_nat_add_inv_ne (u.re - v.re) ((2 * Complex.I * γ).re)
  obtain ⟨N₄, hN₄⟩ := exists_nat_add_inv_ne (u.re - v.re) ((4 * Complex.I * γ).re)
  let N := max N₁ (max N₂ (max N₃ N₄))
  let seq : ℕ → ℂ := fun n ↦ u + Complex.ofReal (((n : ℝ) + 1)⁻¹)
  have hcomm : ∀ n ≥ N,
      transferMat γ φ₁ φ₂ L (seq n) * transferMat γ φ₁ φ₂ L v =
        transferMat γ φ₁ φ₂ L v * transferMat γ φ₁ φ₂ L (seq n) := fun n hn ↦ by
    have hre : (seq n).re = u.re + ((n : ℝ) + 1)⁻¹ := by
      dsimp only [seq]; rw [Complex.add_re, Complex.ofReal_re]
    have h1 : (seq n - v + 2 * Complex.I * γ).re ≠ 0 := by
      have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
      rw [Complex.add_re, Complex.sub_re, hre]; exact fun h ↦ hn1 (by linarith)
    have h2 : (seq n - v + 4 * Complex.I * γ).re ≠ 0 := by
      have hn2 := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
      rw [Complex.add_re, Complex.sub_re, hre]; exact fun h ↦ hn2 (by linarith)
    have h3 : (v - seq n + 2 * Complex.I * γ).re ≠ 0 := by
      have hn3 := hN₃ n
        (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn)
      rw [Complex.add_re, Complex.sub_re, hre]; exact fun h ↦ hn3 (by linarith)
    have h4 : (v - seq n + 4 * Complex.I * γ).re ≠ 0 := by
      have hn4 := hN₄ n
        (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          hn)
      rw [Complex.add_re, Complex.sub_re, hre]; exact fun h ↦ hn4 (by linarith)
    have hxi : xi γ (seq n - v) * xi γ (v - seq n) ≠ 0 := by
      simp only [xi_def]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (complex_sinh_ne_zero_of_re_ne_zero h1))
          (complex_sinh_ne_zero_of_re_ne_zero h2))
        (mul_ne_zero (mul_ne_zero (by norm_num) (complex_sinh_ne_zero_of_re_ne_zero h3))
          (complex_sinh_ne_zero_of_re_ne_zero h4))
    exact (transferMat_commute_of_xi_ne_zero γ φ₁ φ₂ L hxi).eq
  have hseq : Filter.Tendsto seq Filter.atTop (𝓝 u) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
      simp_rw [← one_div]; exact tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [seq] using
      tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
  have ht1 : Filter.Tendsto
      (fun n ↦ transferMat γ φ₁ φ₂ L (seq n) * transferMat γ φ₁ φ₂ L v)
      Filter.atTop (𝓝 (transferMat γ φ₁ φ₂ L u * transferMat γ φ₁ φ₂ L v)) :=
    ((continuous_transferMat γ φ₁ φ₂ L).continuousAt.tendsto.comp hseq).mul tendsto_const_nhds
  have ht2 : Filter.Tendsto
      (fun n ↦ transferMat γ φ₁ φ₂ L v * transferMat γ φ₁ φ₂ L (seq n))
      Filter.atTop (𝓝 (transferMat γ φ₁ φ₂ L v * transferMat γ φ₁ φ₂ L u)) :=
    tendsto_const_nhds.mul ((continuous_transferMat γ φ₁ φ₂ L).continuousAt.tendsto.comp hseq)
  have ht1' : Filter.Tendsto
      (fun n ↦ transferMat γ φ₁ φ₂ L (seq n) * transferMat γ φ₁ φ₂ L v)
      Filter.atTop (𝓝 (transferMat γ φ₁ φ₂ L v * transferMat γ φ₁ φ₂ L u)) :=
    ht2.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ (hcomm n hn).symm⟩)
  exact tendsto_nhds_unique ht1 ht1'

/-! ### Regularity at `u = 0` and twisted one-site translation operator -/

/-- Cyclic left shift of spin indices `j ↦ (j + 1) mod L`. -/
def cyclicShift (L : ℕ) (σ : Fin L → Fin 6) : Fin L → Fin 6 :=
  fun j ↦ σ ⟨(j.val + 1) % L, Nat.mod_lt _ j.pos⟩

theorem cyclicShift_def (L : ℕ) (σ : Fin L → Fin 6) :
    cyclicShift L σ = fun j ↦ σ ⟨(j.val + 1) % L, Nat.mod_lt _ j.pos⟩ := by rfl

@[simp]
theorem cyclicShift_apply (L : ℕ) (σ : Fin L → Fin 6) (j : Fin L) :
    cyclicShift L σ j = σ ⟨(j.val + 1) % L, Nat.mod_lt _ j.pos⟩ := by rfl

private def cyclicShiftInv (L : ℕ) (σ : Fin L → Fin 6) : Fin L → Fin 6 :=
  fun j ↦ σ ⟨(j.val + L - 1) % L, Nat.mod_lt _ j.pos⟩

private theorem mod_sub_add_one (a L : ℕ) (hL : 0 < L) (ha : a < L) :
    ((a + L - 1) % L + 1) % L = a := by
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : (0 + L - 1) % L = L - 1 := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show L - 1 + 1 = L by omega, Nat.mod_self]
  · have h1 : (a + L - 1) % L = a - 1 := by
      rw [show a + L - 1 = (a - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]

private theorem mod_add_one_sub (a L : ℕ) (hL : 0 < L) (ha : a < L) :
    ((a + 1) % L + L - 1) % L = a := by
  by_cases ha1 : a + 1 < L
  · rw [Nat.mod_eq_of_lt ha1, show a + 1 + L - 1 = a + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]
  · have heq : a + 1 = L := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private theorem cyclicShift_inv_left (L : ℕ) (σ : Fin L → Fin 6) :
    cyclicShiftInv L (cyclicShift L σ) = σ := by
  funext j
  simp only [cyclicShiftInv, cyclicShift_apply]
  exact congrArg σ (Fin.ext (mod_sub_add_one j.val L j.pos j.isLt))

private theorem cyclicShift_inv_right (L : ℕ) (σ : Fin L → Fin 6) :
    cyclicShift L (cyclicShiftInv L σ) = σ := by
  funext j
  simp only [cyclicShift_apply, cyclicShiftInv]
  exact congrArg σ (Fin.ext (mod_add_one_sub j.val L j.pos j.isLt))

private theorem cyclicShift_injective (L : ℕ) : Function.Injective (cyclicShift L) :=
  fun σ τ h ↦ by simpa [cyclicShift_inv_left] using congrArg (cyclicShiftInv L) h

private theorem cyclicShift_iterate_apply (L k : ℕ) (σ : Fin L → Fin 6) (j : Fin L) :
    (cyclicShift L)^[k] σ j = σ ⟨(j.val + k) % L, Nat.mod_lt _ j.pos⟩ := by
  induction k generalizing σ j with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', cyclicShift_apply, ih]
    refine congrArg σ (Fin.ext ?_); dsimp only
    rw [Nat.mod_add_mod, add_assoc, add_comm 1 k]

private theorem cyclicShift_iterate_length (L : ℕ) (σ : Fin L → Fin 6) :
    (cyclicShift L)^[L] σ = σ := by
  funext j
  rw [cyclicShift_iterate_apply]
  refine congrArg σ (Fin.ext ?_); dsimp only
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Twisted one-site translation operator `e^{i P}` of Eq. `\eqref{onesiteshift}`. -/
noncomputable def shiftOp (φ₁ φ₂ : ℂ) (L : ℕ) :
    Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦
    if hL : 0 < L then
      (if τ = cyclicShift L σ then kMat φ₁ φ₂ (σ ⟨0, hL⟩) (σ ⟨0, hL⟩) else 0)
    else (if σ = τ then 1 else 0)

theorem shiftOp_def (φ₁ φ₂ : ℂ) (L : ℕ) :
    shiftOp φ₁ φ₂ L =
      Matrix.of fun σ τ ↦
        if hL : 0 < L then
          (if τ = cyclicShift L σ then kMat φ₁ φ₂ (σ ⟨0, hL⟩) (σ ⟨0, hL⟩) else 0)
        else (if σ = τ then 1 else 0) := by rfl

@[simp]
theorem shiftOp_apply (φ₁ φ₂ : ℂ) (L : ℕ) (σ τ : Fin L → Fin 6) :
    shiftOp φ₁ φ₂ L σ τ =
      if hL : 0 < L then
        (if τ = cyclicShift L σ then
          Complex.exp (Complex.I * φ₁ * h1Weight (σ ⟨0, hL⟩) +
            Complex.I * φ₂ * h2Weight (σ ⟨0, hL⟩)) else 0)
      else (if σ = τ then 1 else 0) := by
  simp [shiftOp]

private theorem shiftOp_apply_kMat (φ₁ φ₂ : ℂ) {L : ℕ} (hL : 0 < L) (σ τ : Fin L → Fin 6) :
    shiftOp φ₁ φ₂ L σ τ =
      if τ = cyclicShift L σ then kMat φ₁ φ₂ (σ ⟨0, hL⟩) (σ ⟨0, hL⟩) else 0 := by
  simp [shiftOp, hL]

/-- Explicit inverse `e^{-i P}` of the twisted one-site translation operator `shiftOp`. -/
noncomputable def shiftOpInv (φ₁ φ₂ : ℂ) (L : ℕ) :
    Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦
    if hL : 0 < L then
      (if σ = cyclicShift L τ then kMat (-φ₁) (-φ₂) (τ ⟨0, hL⟩) (τ ⟨0, hL⟩) else 0)
    else (if σ = τ then 1 else 0)

theorem shiftOpInv_def (φ₁ φ₂ : ℂ) (L : ℕ) :
    shiftOpInv φ₁ φ₂ L =
      Matrix.of fun σ τ ↦
        if hL : 0 < L then
          (if σ = cyclicShift L τ then kMat (-φ₁) (-φ₂) (τ ⟨0, hL⟩) (τ ⟨0, hL⟩) else 0)
        else (if σ = τ then 1 else 0) := by rfl

@[simp]
theorem shiftOpInv_apply (φ₁ φ₂ : ℂ) (L : ℕ) (σ τ : Fin L → Fin 6) :
    shiftOpInv φ₁ φ₂ L σ τ =
      if hL : 0 < L then
        (if σ = cyclicShift L τ then
          Complex.exp (Complex.I * (-φ₁) * h1Weight (τ ⟨0, hL⟩) +
            Complex.I * (-φ₂) * h2Weight (τ ⟨0, hL⟩)) else 0)
      else (if σ = τ then 1 else 0) := by
  simp [shiftOpInv]

private theorem shiftOpInv_apply_kMat (φ₁ φ₂ : ℂ) {L : ℕ} (hL : 0 < L) (σ τ : Fin L → Fin 6) :
    shiftOpInv φ₁ φ₂ L σ τ =
      if σ = cyclicShift L τ then kMat (-φ₁) (-φ₂) (τ ⟨0, hL⟩) (τ ⟨0, hL⟩) else 0 := by
  simp [shiftOpInv, hL]

private theorem kMat_diag_mul_inv (φ₁ φ₂ : ℂ) (a : Fin 6) :
    kMat φ₁ φ₂ a a * kMat (-φ₁) (-φ₂) a a = 1 := by
  fin_cases a <;> simp [← Complex.exp_add]

theorem shiftOp_mul_shiftOpInv (φ₁ φ₂ : ℂ) (L : ℕ) :
    shiftOp φ₁ φ₂ L * shiftOpInv φ₁ φ₂ L = 1 := by
  ext σ τ
  by_cases hL : 0 < L
  · simp only [Matrix.mul_apply, shiftOp_apply_kMat φ₁ φ₂ hL, shiftOpInv_apply_kMat φ₁ φ₂ hL,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (cyclicShift L σ) (fun ρ _ hρ ↦ by simp [hρ]) (by simp)]
    simp only [↓reduceIte]
    by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte, kMat_diag_mul_inv]
    · have hc : cyclicShift L σ ≠ cyclicShift L τ := fun h ↦ hστ (cyclicShift_injective L h)
      simp [hc, hστ]
  · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
    subst hL0
    have hst : σ = τ := Subsingleton.elim σ τ
    subst hst
    rw [Matrix.mul_apply, Finset.sum_eq_single σ
      (fun ρ _ hρ ↦ absurd (Subsingleton.elim ρ σ) hρ) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [shiftOp_apply, shiftOpInv_apply]

theorem shiftOpInv_mul_shiftOp (φ₁ φ₂ : ℂ) (L : ℕ) :
    shiftOpInv φ₁ φ₂ L * shiftOp φ₁ φ₂ L = 1 := by
  ext σ τ
  by_cases hL : 0 < L
  · simp only [Matrix.mul_apply, shiftOpInv_apply_kMat φ₁ φ₂ hL, shiftOp_apply_kMat φ₁ φ₂ hL,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (cyclicShiftInv L σ)
      (fun ρ _ hρ ↦ by
        have hne : σ ≠ cyclicShift L ρ := fun h ↦ hρ (by rw [h, cyclicShift_inv_left])
        simp [hne])
      (by simp)]
    have hinv : σ = cyclicShift L (cyclicShiftInv L σ) := (cyclicShift_inv_right L σ).symm
    simp only [eq_true hinv, ↓reduceIte]
    by_cases hστ : σ = τ
    · subst hστ; simp only [eq_true hinv, ↓reduceIte]; rw [mul_comm, kMat_diag_mul_inv]
    · have hne : τ ≠ cyclicShift L (cyclicShiftInv L σ) :=
        fun hn ↦ hστ (hinv.trans hn.symm)
      simp only [eq_false hne, eq_false hστ, ↓reduceIte, mul_zero]
  · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
    subst hL0
    have hst : σ = τ := Subsingleton.elim σ τ
    subst hst
    rw [Matrix.mul_apply, Finset.sum_eq_single σ
      (fun ρ _ hρ ↦ absurd (Subsingleton.elim ρ σ) hρ) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [shiftOp_apply, shiftOpInv_apply]

theorem isUnit_shiftOp (φ₁ φ₂ : ℂ) (L : ℕ) : IsUnit (shiftOp φ₁ φ₂ L) :=
  ⟨⟨shiftOp φ₁ φ₂ L, shiftOpInv φ₁ φ₂ L, shiftOp_mul_shiftOpInv φ₁ φ₂ L,
    shiftOpInv_mul_shiftOp φ₁ φ₂ L⟩, rfl⟩

theorem shiftOp_inv_eq (φ₁ φ₂ : ℂ) (L : ℕ) :
    (shiftOp φ₁ φ₂ L)⁻¹ = shiftOpInv φ₁ φ₂ L :=
  Matrix.inv_eq_right_inv (shiftOp_mul_shiftOpInv φ₁ φ₂ L)

private theorem foldl_smul_list {α : Type*} [Fintype α] [DecidableEq α] (c : ℂ)
    (xs : List (Matrix α α ℂ)) :
    (xs.map fun X ↦ c • X).foldl (· * ·) 1 = c ^ xs.length • xs.foldl (· * ·) 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs X ih =>
    simp only [List.map_append, List.map_singleton, List.foldl_concat, List.length_append,
      List.length_singleton, ih, smul_mul_smul_comm, ← pow_succ]

private theorem foldl_auxSiteOp_permMat_apply (L m : ℕ) (hm1 : 1 ≤ m) (hmL : m ≤ L)
    (a : Fin 6) (σ : Fin L → Fin 6) (c : Fin 6) (τ : Fin L → Fin 6) :
    ((List.range m).map (fun k ↦
      if hk : k < L then auxSiteOp L ⟨L - 1 - k, by omega⟩ (permMat (Fin 6) ℂ)
      else (1 : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ))).foldl (· * ·)
        (1 : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) (a, σ) (c, τ) =
      if a = τ ⟨L - 1, by omega⟩ ∧ c = σ ⟨L - m, by omega⟩ ∧
          (∀ j : Fin L, j.val < L - m → σ j = τ j) ∧
          (∀ j : Fin L, L - m ≤ j.val → ∀ hj2 : j.val + 1 < L,
            σ ⟨j.val + 1, hj2⟩ = τ j) then 1 else 0 := by
  induction m generalizing c τ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [List.range_succ]
      simp only [List.range_zero, List.nil_append, List.map_singleton, (by omega : 0 < L),
        ↓reduceDIte, List.foldl_cons, List.foldl_nil, Matrix.one_mul, Nat.sub_zero,
        auxSiteOp_apply, permMat_apply]
      have hiff : ((∀ j : Fin L, j ≠ ⟨L - 1, by omega⟩ → σ j = τ j) ∧
          a = τ ⟨L - 1, by omega⟩ ∧ σ ⟨L - 1, by omega⟩ = c) ↔
          (a = τ ⟨L - 1, by omega⟩ ∧ c = σ ⟨L - 1, by omega⟩ ∧
            (∀ j : Fin L, j.val < L - 1 → σ j = τ j) ∧
            (∀ j : Fin L, L - 1 ≤ j.val → ∀ hj2 : j.val + 1 < L,
              σ ⟨j.val + 1, hj2⟩ = τ j)) := by
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3.symm, fun j hj ↦ h1 j (by intro h; simp [h] at hj),
          fun j hj1 hj2 ↦ by omega⟩, fun ⟨h2, h3, h1, _⟩ ↦
          ⟨fun j hj ↦ h1 j (by
            have := j.isLt; have : j.val ≠ L - 1 := fun hv ↦ hj (Fin.ext hv); omega),
            h2, h3.symm⟩⟩
      by_cases hp : ∀ j : Fin L, j ≠ ⟨L - 1, by omega⟩ → σ j = τ j
      · by_cases hq : a = τ ⟨L - 1, by omega⟩ ∧ σ ⟨L - 1, by omega⟩ = c
        · simp only [eq_true hp, eq_true hq, eq_true (hiff.mp ⟨hp, hq⟩), ↓reduceIte]
        · have hf : ¬ (a = τ ⟨L - 1, by omega⟩ ∧ c = σ ⟨L - 1, by omega⟩ ∧
              (∀ j : Fin L, j.val < L - 1 → σ j = τ j) ∧
              (∀ j : Fin L, L - 1 ≤ j.val → ∀ hj2 : j.val + 1 < L,
                σ ⟨j.val + 1, hj2⟩ = τ j)) := fun H ↦ hq (hiff.mpr H).2
          simp only [eq_true hp, eq_false hq, eq_false hf, ↓reduceIte]
      · have hf : ¬ (a = τ ⟨L - 1, by omega⟩ ∧ c = σ ⟨L - 1, by omega⟩ ∧
            (∀ j : Fin L, j.val < L - 1 → σ j = τ j) ∧
            (∀ j : Fin L, L - 1 ≤ j.val → ∀ hj2 : j.val + 1 < L,
              σ ⟨j.val + 1, hj2⟩ = τ j)) := fun H ↦ hp (hiff.mpr H).1
        simp only [eq_false hp, eq_false hf, ↓reduceIte]
    | succ m =>
      have hm1' : 1 ≤ m + 1 := by omega
      have hmL' : m + 1 ≤ L := by omega
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_concat]
      simp only [(by omega : m + 1 < L), ↓reduceDIte, Matrix.mul_apply, Fintype.sum_prod_type,
        ih hm1' hmL', auxSiteOp_apply, permMat_apply]
      let idx : Fin L := ⟨L - 1 - (m + 1), by omega⟩
      let b₀ : Fin 6 := σ ⟨L - (m + 1), by omega⟩
      let ρ₀ : Fin L → Fin 6 := Function.update τ idx c
      have hind : L - (m + 1 + 1) = L - 1 - (m + 1) := by omega
      have hidx_eq : (⟨L - (m + 1 + 1), by omega⟩ : Fin L) = idx := Fin.ext hind
      by_cases hcond : a = τ ⟨L - 1, by omega⟩ ∧ c = σ ⟨L - (m + 1 + 1), by omega⟩ ∧
          (∀ j : Fin L, j.val < L - (m + 1 + 1) → σ j = τ j) ∧
          (∀ j : Fin L, L - (m + 1 + 1) ≤ j.val → ∀ hj2 : j.val + 1 < L,
            σ ⟨j.val + 1, hj2⟩ = τ j)
      · rcases hcond with ⟨ha, hc, hlt, hge⟩
        have hidx_ne : ⟨L - 1, by omega⟩ ≠ idx := by
          intro h; have hv := congrArg Fin.val h; simp [idx] at hv; omega
        have hP1 : a = ρ₀ ⟨L - 1, by omega⟩ ∧ b₀ = σ ⟨L - (m + 1), by omega⟩ ∧
            (∀ j : Fin L, j.val < L - (m + 1) → σ j = ρ₀ j) ∧
            (∀ j : Fin L, L - (m + 1) ≤ j.val → ∀ hj2 : j.val + 1 < L,
              σ ⟨j.val + 1, hj2⟩ = ρ₀ j) := by
          refine ⟨by simpa [ρ₀, hidx_ne] using ha, rfl, fun j hj ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
          · by_cases hji : j = idx
            · subst hji; simpa [ρ₀, hind] using hc.symm
            · simp [ρ₀, hji, hlt j (by
                have : j.val ≠ idx.val := fun hv ↦ hji (Fin.ext hv); dsimp [idx] at this; omega)]
          · have hjne : j ≠ idx := by
              intro h; have hv := congrArg Fin.val h; simp [idx] at hv; omega
            simp [ρ₀, hjne, hge j (by omega) hj2]
        have hP2 : (∀ j : Fin L, j ≠ idx → ρ₀ j = τ j) ∧ b₀ = τ idx ∧ ρ₀ idx = c := by
          refine ⟨fun j hj ↦ Function.update_of_ne hj c τ, ?_, Function.update_self idx c τ⟩
          have hstep := hge idx (by simp [idx]; omega) (by simp [idx]; omega)
          simpa [b₀, idx, (by omega : L - 1 - (m + 1) + 1 = L - (m + 1))] using hstep
        dsimp only [idx] at hP2
        have hPcond : a = τ ⟨L - 1, by omega⟩ ∧ c = σ ⟨L - (m + 1 + 1), by omega⟩ ∧
            (∀ j : Fin L, j.val < L - (m + 1 + 1) → σ j = τ j) ∧
            (∀ j : Fin L, L - (m + 1 + 1) ≤ j.val → ∀ hj2 : j.val + 1 < L,
              σ ⟨j.val + 1, hj2⟩ = τ j) := ⟨ha, hc, hlt, hge⟩
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hPcond hn]
        rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ Finset.sum_eq_zero fun ρ _ ↦ by
          rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1.2.1 hb, zero_mul]) (by simp),
          Finset.sum_eq_single ρ₀ (fun ρ _ hρ ↦ by
            by_cases h2 : ∀ j : Fin L, j ≠ idx → ρ j = τ j
            · by_cases h3 : b₀ = τ idx ∧ ρ idx = c
              · exact absurd (funext fun j ↦ if hj : j = idx then hj ▸
                  h3.2.trans (Function.update_self idx c τ).symm else by simp [ρ₀, hj, h2 j hj]) hρ
              · dsimp only [idx] at h2 h3
                simp only [eq_true h2, eq_false h3, ↓reduceIte, mul_zero]
            · dsimp only [idx] at h2
              simp only [eq_false h2, ↓reduceIte, mul_zero]) (by simp)]
        simp only [eq_true hP1, eq_true hP2.1, eq_true (And.intro hP2.2.1 hP2.2.2),
          ↓reduceIte, mul_one]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hcond]
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun ρ _ ↦ ?_
        by_cases h1 : a = ρ ⟨L - 1, by omega⟩ ∧ b = σ ⟨L - (m + 1), by omega⟩ ∧
            (∀ j : Fin L, j.val < L - (m + 1) → σ j = ρ j) ∧
            (∀ j : Fin L, L - (m + 1) ≤ j.val → ∀ hj2 : j.val + 1 < L,
              σ ⟨j.val + 1, hj2⟩ = ρ j)
        · by_cases h2 : ∀ j : Fin L, j ≠ idx → ρ j = τ j
          · by_cases h3 : b = τ idx ∧ ρ idx = c
            · exfalso; apply hcond
              have hidx_ne : ⟨L - 1, by omega⟩ ≠ idx := by
                intro h; have hv := congrArg Fin.val h; simp [idx] at hv; omega
              refine ⟨?_, ?_, fun j hj ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
              · rw [h1.1, h2 ⟨L - 1, by omega⟩ hidx_ne]
              · rw [hidx_eq, h1.2.2.1 idx (by simp [idx]; omega), h3.2]
              · have hjne : j ≠ idx := by
                  intro h; have hv := congrArg Fin.val h; simp [idx] at hv; omega
                exact (h1.2.2.1 j (by omega)).trans (h2 j hjne)
              · by_cases hji : j = idx
                · subst hji; simpa [idx, (by omega : L - 1 - (m + 1) + 1 = L - (m + 1)),
                    ← h1.2.1] using h3.1
                · have hjgt : L - (m + 1) ≤ j.val := by
                    have : j.val ≠ idx.val := fun hv ↦ hji (Fin.ext hv)
                    dsimp [idx] at this; omega
                  exact (h1.2.2.2 j hjgt hj2).trans (h2 j hji)
            · dsimp only [idx] at h2 h3
              simp only [eq_true h2, eq_false h3, ↓reduceIte, mul_zero]
          · dsimp only [idx] at h2
            simp only [eq_false h2, ↓reduceIte, mul_zero]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]

/-- Regularity at `u = 0`: `transferMat γ φ₁ φ₂ L 0 = (xi γ 0) ^ L • shiftOp φ₁ φ₂ L` for
`1 ≤ L`. -/
theorem transferMat_zero (γ φ₁ φ₂ : ℂ) (L : ℕ) (hL : 1 ≤ L) :
    transferMat γ φ₁ φ₂ L 0 = (xi γ 0) ^ L • shiftOp φ₁ φ₂ L := by
  have hlist :
      List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k) (rMat γ 0)) =
        ((List.range L).map fun k ↦
          if hk : k < L then auxSiteOp L ⟨L - 1 - k, by omega⟩ (permMat (Fin 6) ℂ)
          else 1).map fun X ↦ xi γ 0 • X := by
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    have hkL : k < L := by simpa using hk
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, hkL, ↓reduceDIte,
      rMat_regularity, auxSiteOp_smul]
    congr 2; exact Fin.ext (by simp [Fin.val_rev]; omega)
  have hmon : monodromy γ L 0 = (xi γ 0) ^ L •
      ((List.range L).map fun k ↦
        if hk : k < L then auxSiteOp L ⟨L - 1 - k, by omega⟩ (permMat (Fin 6) ℂ)
        else (1 : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ)).foldl
          (· * ·) (1 : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) := by
    rw [monodromy_def, hlist, foldl_smul_list]; simp
  ext σ τ
  simp only [transferMat_apply, hmon, Matrix.smul_apply, smul_eq_mul,
    foldl_auxSiteOp_permMat_apply L L hL le_rfl, Nat.sub_self,
    shiftOp_apply_kMat φ₁ φ₂ (by omega : 0 < L)]
  rw [Finset.sum_eq_single (σ ⟨0, by omega⟩)
    (fun a _ ha ↦ by
      have hf : ¬ (a = τ ⟨L - 1, by omega⟩ ∧ a = σ ⟨0, by omega⟩ ∧
          (∀ j : Fin L, j.val < 0 → σ j = τ j) ∧
          (∀ j : Fin L, 0 ≤ j.val → ∀ hj2 : j.val + 1 < L,
            σ ⟨j.val + 1, hj2⟩ = τ j)) := fun h ↦ ha h.2.1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf]; simp)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hiff : (σ ⟨0, by omega⟩ = τ ⟨L - 1, by omega⟩ ∧
        σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ ∧
        (∀ j : Fin L, j.val < 0 → σ j = τ j) ∧
        (∀ j : Fin L, 0 ≤ j.val → ∀ hj2 : j.val + 1 < L,
          σ ⟨j.val + 1, hj2⟩ = τ j)) ↔ τ = cyclicShift L σ := by
    constructor
    · rintro ⟨h0, _, _, hstep⟩
      funext j; rw [cyclicShift_apply]
      by_cases hj : j.val + 1 < L
      · exact (hstep j (Nat.zero_le _) hj).symm.trans
          (congrArg σ (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hj])))
      · have hjL : j.val = L - 1 := by omega
        have hmod : (j.val + 1) % L = 0 := by rw [hjL, Nat.sub_add_cancel hL, Nat.mod_self]
        calc τ j = τ ⟨L - 1, by omega⟩ := congrArg τ (Fin.ext hjL)
          _ = σ ⟨0, by omega⟩ := h0.symm
          _ = σ ⟨(j.val + 1) % L, Nat.mod_lt _ j.pos⟩ := congrArg σ (Fin.ext hmod.symm)
    · intro heq; subst heq
      refine ⟨?_, rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun j _ hj ↦ ?_⟩
      · rw [cyclicShift_apply]
        exact congrArg σ (Fin.ext (by dsimp only; rw [Nat.sub_add_cancel hL, Nat.mod_self]))
      · rw [cyclicShift_apply]
        exact congrArg σ (Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt hj]))
  by_cases hcs : τ = cyclicShift L σ
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr hcs) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd hcs hn]; ring
  · have hf : ¬ _ := fun H ↦ hcs (hiff.mp H)
    rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hf,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy hcs]; ring

theorem transferMat_zero_inv_eq (γ φ₁ φ₂ : ℂ) (L : ℕ) (hL : 1 ≤ L) (hxi : xi γ 0 ≠ 0) :
    (transferMat γ φ₁ φ₂ L 0)⁻¹ = ((xi γ 0) ^ L)⁻¹ • shiftOpInv φ₁ φ₂ L := by
  refine Matrix.inv_eq_right_inv ?_
  rw [transferMat_zero γ φ₁ φ₂ L hL, smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero L hxi),
    one_smul, shiftOp_mul_shiftOpInv]

theorem transferMat_zero_mul_inv (γ φ₁ φ₂ : ℂ) (L : ℕ) (hL : 1 ≤ L) (hxi : xi γ 0 ≠ 0) :
    transferMat γ φ₁ φ₂ L 0 * (transferMat γ φ₁ φ₂ L 0)⁻¹ = 1 := by
  rw [transferMat_zero_inv_eq γ φ₁ φ₂ L hL hxi, transferMat_zero γ φ₁ φ₂ L hL,
    smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero L hxi), one_smul, shiftOp_mul_shiftOpInv]

theorem inv_mul_transferMat_zero (γ φ₁ φ₂ : ℂ) (L : ℕ) (hL : 1 ≤ L) (hxi : xi γ 0 ≠ 0) :
    (transferMat γ φ₁ φ₂ L 0)⁻¹ * transferMat γ φ₁ φ₂ L 0 = 1 := by
  rw [transferMat_zero_inv_eq γ φ₁ φ₂ L hL hxi, transferMat_zero γ φ₁ φ₂ L hL,
    smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero L hxi), one_smul, shiftOpInv_mul_shiftOp]

private theorem tensorPow_diagonal_exp (L : ℕ) (w : Fin 6 → ℂ) :
    tensorPow L (Matrix.diagonal fun b ↦ Complex.exp (w b)) =
      NormedSpace.exp (Matrix.diagonal fun σ : Fin L → Fin 6 ↦ ∑ i : Fin L, w (σ i)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  ext σ τ
  simp only [tensorPow_apply, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h; simp only [↓reduceIte, ← Complex.exp_eq_exp_ℂ, Complex.exp_sum]
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Exponential formula for `tensorPow L (kMat φ₁ φ₂)` in terms of `h1Chain L` and `h2Chain L`. -/
theorem tensorPow_kMat_eq_exp (φ₁ φ₂ : ℂ) (L : ℕ) :
    tensorPow L (kMat φ₁ φ₂) =
      NormedSpace.exp ((Complex.I * φ₁) • h1Chain L + (Complex.I * φ₂) • h2Chain L) := by
  have hdiag : (Complex.I * φ₁) • h1Chain L + (Complex.I * φ₂) • h2Chain L =
      Matrix.diagonal fun σ : Fin L → Fin 6 ↦
        ∑ i : Fin L, (Complex.I * φ₁ * h1Weight (σ i) + Complex.I * φ₂ * h2Weight (σ i)) := by
    ext σ τ
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1Chain_eq_diagonal,
      h2Chain_eq_diagonal, Matrix.diagonal_apply]
    split_ifs
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    · ring
  rw [hdiag, ← tensorPow_diagonal_exp L
    (fun a ↦ Complex.I * φ₁ * h1Weight a + Complex.I * φ₂ * h2Weight a), kMat_def]

private theorem shiftOp_pow_apply (φ₁ φ₂ : ℂ) {L : ℕ} (hL : 0 < L) (k : ℕ)
    (σ τ : Fin L → Fin 6) :
    ((shiftOp φ₁ φ₂ L) ^ k) σ τ =
      if τ = (cyclicShift L)^[k] σ then
        ∏ r : Fin k,
          kMat φ₁ φ₂ (σ ⟨r.val % L, Nat.mod_lt _ hL⟩) (σ ⟨r.val % L, Nat.mod_lt _ hL⟩)
      else 0 := by
  induction k generalizing τ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Function.iterate_zero, id_eq, Finset.univ_eq_empty,
      Finset.prod_empty]
    exact if_congr eq_comm rfl rfl
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single ((cyclicShift L)^[k] σ)
      (fun ρ _ hρ ↦ by simp [ih, hρ]) (by simp)]
    have hsucc : cyclicShift L ((cyclicShift L)^[k] σ) = (cyclicShift L)^[k + 1] σ :=
      (Function.iterate_succ_apply' (cyclicShift L) k σ).symm
    rw [ih, ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn, shiftOp_apply_kMat φ₁ φ₂ hL, hsucc]
    by_cases hτ : τ = (cyclicShift L)^[k + 1] σ
    · simp only [hτ, ↓reduceIte, cyclicShift_iterate_apply, zero_add, Fin.prod_univ_castSucc,
        Fin.val_castSucc, Fin.val_last]
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hτ,
        ite_eq_right_iff.mpr fun hy ↦ absurd hy hτ, mul_zero]

/-- $L$-fold shift identity (Eq. (5.5)): `(shiftOp φ₁ φ₂ L) ^ L = tensorPow L (kMat φ₁ φ₂)`. -/
theorem shiftOp_pow_length (φ₁ φ₂ : ℂ) (L : ℕ) :
    (shiftOp φ₁ φ₂ L) ^ L = tensorPow L (kMat φ₁ φ₂) := by
  by_cases hL : 0 < L
  · ext σ τ
    rw [shiftOp_pow_apply φ₁ φ₂ hL L σ τ, cyclicShift_iterate_length, tensorPow_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      congr 2 <;> exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hστ]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hστ
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kMat_apply, hi])).symm
  · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
    subst hL0; ext σ τ
    have hst : σ = τ := Subsingleton.elim σ τ
    subst hst; simp

/-- Exponential $L$-fold shift identity: `(shiftOp φ₁ φ₂ L) ^ L` equals
`NormedSpace.exp ((I * φ₁) • h1Chain L + (I * φ₂) • h2Chain L)`. -/
theorem shiftOp_pow_length_eq_exp (φ₁ φ₂ : ℂ) (L : ℕ) :
    (shiftOp φ₁ φ₂ L) ^ L =
      NormedSpace.exp ((Complex.I * φ₁) • h1Chain L + (Complex.I * φ₂) • h2Chain L) := by
  rw [shiftOp_pow_length, tensorPow_kMat_eq_exp]

private theorem sum_cyclicShift_eq (L : ℕ) (w : Fin 6 → ℂ) (σ : Fin L → Fin 6) :
    ∑ i : Fin L, w (cyclicShift L σ i) = ∑ i : Fin L, w (σ i) := by
  let e : Fin L ≃ Fin L :=
    { toFun := fun i ↦ ⟨(i.val + 1) % L, Nat.mod_lt _ i.pos⟩
      invFun := fun i ↦ ⟨(i.val + L - 1) % L, Nat.mod_lt _ i.pos⟩
      left_inv := fun i ↦ Fin.ext (mod_add_one_sub i.val L i.pos i.isLt)
      right_inv := fun i ↦ Fin.ext (mod_sub_add_one i.val L i.pos i.isLt) }
  exact Fintype.sum_equiv e (fun i ↦ w (cyclicShift L σ i)) (fun i ↦ w (σ i)) fun _ ↦ rfl

private theorem shiftOp_commute_diag (φ₁ φ₂ : ℂ) (L : ℕ) (w : Fin 6 → ℂ) :
    Commute (shiftOp φ₁ φ₂ L) (Matrix.diagonal fun σ : Fin L → Fin 6 ↦ ∑ i : Fin L, w (σ i)) := by
  rw [Commute, SemiconjBy]; ext σ τ
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hL : 0 < L
  · simp only [shiftOp_apply_kMat φ₁ φ₂ hL]
    split_ifs with h
    · subst h; rw [sum_cyclicShift_eq, mul_comm]
    · simp
  · have hL0 : L = 0 := Nat.eq_zero_of_not_pos hL
    subst hL0; simp [mul_comm]

theorem shiftOp_commute_h1 (φ₁ φ₂ : ℂ) (L : ℕ) : Commute (shiftOp φ₁ φ₂ L) (h1Chain L) := by
  rw [h1Chain_eq_diagonal]; exact shiftOp_commute_diag φ₁ φ₂ L h1Weight

theorem shiftOp_commute_h2 (φ₁ φ₂ : ℂ) (L : ℕ) : Commute (shiftOp φ₁ φ₂ L) (h2Chain L) := by
  rw [h2Chain_eq_diagonal]; exact shiftOp_commute_diag φ₁ φ₂ L h2Weight

/-! ### Large-`u` asymptotics of the monodromy and transfer matrices -/

/-- Asymptotic diagonal limit block `R_∞^{(a)}(γ)` of the rescaled R-matrix as `u.re → +∞`. -/
noncomputable def rMatInfDiag (γ : ℂ) (a : Fin 6) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal fun b ↦
    Complex.exp
      (if a = 0 then -2 * Complex.I * γ * h1Weight b
      else if a = 1 then -2 * Complex.I * γ * h2Weight b
      else if a = 4 then 2 * Complex.I * γ * h2Weight b
      else if a = 5 then 2 * Complex.I * γ * h1Weight b
      else 0)

theorem rMatInfDiag_def (γ : ℂ) (a : Fin 6) :
    rMatInfDiag γ a =
      Matrix.diagonal fun b ↦
        Complex.exp
          (if a = 0 then -2 * Complex.I * γ * h1Weight b
          else if a = 1 then -2 * Complex.I * γ * h2Weight b
          else if a = 4 then 2 * Complex.I * γ * h2Weight b
          else if a = 5 then 2 * Complex.I * γ * h1Weight b
          else 0) := by rfl

@[simp]
theorem rMatInfDiag_apply (γ : ℂ) (a b d : Fin 6) :
    rMatInfDiag γ a b d =
      if b = d then
        Complex.exp
          (if a = 0 then -2 * Complex.I * γ * h1Weight b
          else if a = 1 then -2 * Complex.I * γ * h2Weight b
          else if a = 4 then 2 * Complex.I * γ * h2Weight b
          else if a = 5 then 2 * Complex.I * γ * h1Weight b
          else 0)
      else 0 := by
  simp only [rMatInfDiag, Matrix.diagonal_apply]

private def AsympLowerTriangular {L : ℕ}
    (X : ℂ → Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ)
    (Xinf : Fin 6 → Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) : Prop :=
  (∃ C : ℝ, ∀ u : ℂ, 0 ≤ u.re → ∀ p q, ‖X u p q‖ ≤ C) ∧
  (∀ (a c : Fin 6) (σ τ : Fin L → Fin 6), a < c →
    Filter.Tendsto (fun u : ℂ ↦ X u (a, σ) (c, τ)) (Filter.comap Complex.re Filter.atTop) (𝓝 0)) ∧
  (∀ (a : Fin 6) (σ τ : Fin L → Fin 6),
    Filter.Tendsto (fun u : ℂ ↦ X u (a, σ) (a, τ))
      (Filter.comap Complex.re Filter.atTop) (𝓝 (Xinf a σ τ)))

private theorem bounded_mul_tendsto_zero {f g : ℂ → ℂ}
    (hf : ∃ C : ℝ, ∀ u : ℂ, 0 ≤ u.re → ‖f u‖ ≤ C)
    (hg : Filter.Tendsto g (Filter.comap Complex.re Filter.atTop) (𝓝 0)) :
    Filter.Tendsto (fun u : ℂ ↦ f u * g u) (Filter.comap Complex.re Filter.atTop) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  let C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hre : ∀ᶠ u : ℂ in Filter.comap Complex.re Filter.atTop, (0 : ℝ) ≤ u.re :=
    Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (0 : ℝ))
  have hgd := hg (ε / C') (div_pos hε hC')
  filter_upwards [hre, hgd] with u hu hgu
  rw [dist_zero_right] at hgu ⊢
  calc ‖f u * g u‖ = ‖f u‖ * ‖g u‖ := norm_mul _ _
    _ ≤ C' * ‖g u‖ := mul_le_mul_of_nonneg_right ((hC u hu).trans (le_max_left C 1))
        (norm_nonneg _)
    _ < C' * (ε / C') := mul_lt_mul_of_pos_left hgu hC'
    _ = ε := mul_div_cancel₀ ε hC'.ne'

private theorem tendsto_zero_mul_bounded {f g : ℂ → ℂ}
    (hf : Filter.Tendsto f (Filter.comap Complex.re Filter.atTop) (𝓝 0))
    (hg : ∃ C : ℝ, ∀ u : ℂ, 0 ≤ u.re → ‖g u‖ ≤ C) :
    Filter.Tendsto (fun u : ℂ ↦ f u * g u) (Filter.comap Complex.re Filter.atTop) (𝓝 0) := by
  simpa only [mul_comm] using bounded_mul_tendsto_zero hg hf

private theorem asympLowerTriangular_one (L : ℕ) :
    AsympLowerTriangular (fun _ : ℂ ↦ (1 : Matrix (Fin 6 × (Fin L → Fin 6))
        (Fin 6 × (Fin L → Fin 6)) ℂ)) (fun _ ↦ 1) := by
  refine ⟨⟨1, fun _ _ p q ↦ ?_⟩, fun a c σ τ hac ↦ ?_, fun a σ τ ↦ ?_⟩
  · simp only [Matrix.one_apply]; split_ifs <;> norm_num
  · simp only [Matrix.one_apply, Prod.mk.injEq, ne_of_lt hac, false_and, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [Matrix.one_apply, Prod.mk.injEq, true_and]; exact tendsto_const_nhds

private theorem asympLowerTriangular_mul {L : ℕ}
    {X Y : ℂ → Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ}
    {Xinf Yinf : Fin 6 → Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ}
    (hX : AsympLowerTriangular X Xinf) (hY : AsympLowerTriangular Y Yinf) :
    AsympLowerTriangular (fun u ↦ X u * Y u) (fun a ↦ Xinf a * Yinf a) := by
  rcases hX with ⟨⟨CX, hCX⟩, hXu, hXd⟩
  rcases hY with ⟨⟨CY, hCY⟩, hYu, hYd⟩
  refine ⟨⟨(Fintype.card (Fin 6 × (Fin L → Fin 6)) : ℝ) * (max CX 0 * max CY 0),
      fun u hu p q ↦ ?_⟩, fun a c σ τ hac ↦ ?_, fun a σ τ ↦ ?_⟩
  · calc ‖(X u * Y u) p q‖
        = ‖∑ r, X u p r * Y u r q‖ := by rfl
      _ ≤ ∑ r, ‖X u p r * Y u r q‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin 6 × (Fin L → Fin 6), max CX 0 * max CY 0 := Finset.sum_le_sum fun r _ ↦
          (norm_mul _ _).le.trans (mul_le_mul ((hCX u hu p r).trans (le_max_left CX 0))
            ((hCY u hu r q).trans (le_max_left CY 0)) (norm_nonneg _) (le_max_right CX 0))
      _ = (Fintype.card (Fin 6 × (Fin L → Fin 6)) : ℝ) * (max CX 0 * max CY 0) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [show (0 : ℂ) = ∑ _ : Fin 6, ∑ _ : Fin L → Fin 6, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun b _ ↦ tendsto_finsetSum _ fun ρ _ ↦ ?_
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact tendsto_zero_mul_bounded (hXu a b σ ρ hab) ⟨CY, fun u hu ↦ hCY u hu (b, ρ) (c, τ)⟩
    · exact bounded_mul_tendsto_zero ⟨CX, fun u hu ↦ hCX u hu (a, σ) (a, ρ)⟩ (hYu a c ρ τ hac)
    · exact bounded_mul_tendsto_zero ⟨CX, fun u hu ↦ hCX u hu (a, σ) (b, ρ)⟩
        (hYu b c ρ τ (hba.trans hac))
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [show ∑ ρ : Fin L → Fin 6, Xinf a σ ρ * Yinf a ρ τ =
        ∑ b : Fin 6, if b = a then ∑ ρ : Fin L → Fin 6, Xinf a σ ρ * Yinf a ρ τ else 0 by simp]
    refine tendsto_finsetSum _ fun b _ ↦ ?_
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hab),
        show (0 : ℂ) = ∑ _ : Fin L → Fin 6, (0 : ℂ) by simp]
      exact tendsto_finsetSum _ fun ρ _ ↦
        tendsto_zero_mul_bounded (hXu a b σ ρ hab) ⟨CY, fun u hu ↦ hCY u hu (b, ρ) (a, τ)⟩
    · simp only [↓reduceIte]
      exact tendsto_finsetSum _ fun ρ _ ↦ (hXd a σ ρ).mul (hYd a ρ τ)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hba),
        show (0 : ℂ) = ∑ _ : Fin L → Fin 6, (0 : ℂ) by simp]
      exact tendsto_finsetSum _ fun ρ _ ↦
        bounded_mul_tendsto_zero ⟨CX, fun u hu ↦ hCX u hu (a, σ) (b, ρ)⟩ (hYu b a ρ τ hba)

private theorem asympLowerTriangular_auxSiteOp (γ : ℂ) (L : ℕ) (i : Fin L) :
    AsympLowerTriangular
      (fun u : ℂ ↦ auxSiteOp L i (Complex.exp (-2 * u + 4 * Complex.I * γ) • rMat γ u))
      (fun a ↦ siteOp L i (rMatInfDiag γ a)) := by
  obtain ⟨C, hC⟩ := rMat_scaled_lower_bounded γ
  refine ⟨⟨max C 0, fun u hu ⟨a, σ⟩ ⟨c, τ⟩ ↦ ?_⟩, fun a c σ τ hac ↦ ?_, fun a σ τ ↦ ?_⟩
  · simp only [auxSiteOp_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact (hC u hu a (σ i) c (τ i)).trans (le_max_left C 0)
    · simp [le_max_right C 0]
  · simp only [auxSiteOp_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · exact rMat_scaled_upper_tendsto γ hac
    · exact tendsto_const_nhds
  · simp only [auxSiteOp_apply, Matrix.smul_apply, smul_eq_mul, siteOp_apply]
    split_ifs with h
    · simpa [rMatInfDiag_apply] using rMat_scaled_diag_tendsto γ a (σ i) (τ i)
    · exact tendsto_const_nhds

private theorem tensorPow_eq_prod_rev_siteOp (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    tensorPow L M = (List.ofFn (fun k : Fin L ↦ siteOp L (Fin.rev k) M)).foldl (· * ·) 1 := by
  have h := congrArg Matrix.transpose (tensorPow_eq_prod_siteOp L Mᵀ)
  rw [tensorPow_transpose, Matrix.transpose_transpose] at h
  have htr : ∀ xs : List (Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ),
      (xs.foldl (· * ·) 1)ᵀ = (xs.reverse.map Matrix.transpose).foldl (· * ·) 1 := by
    intro xs
    have hgen : ∀ acc : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ,
        (xs.foldl (· * ·) acc)ᵀ = (xs.reverse.map Matrix.transpose).foldl (· * ·) 1 * accᵀ := by
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
          List.foldl_concat]
        rw [ih (acc * x), Matrix.transpose_mul, Matrix.mul_assoc]
    simpa using hgen 1
  rw [h, htr, List.map_reverse, List.map_ofFn, Function.comp_def]
  simp only [siteOp_transpose, Matrix.transpose_transpose]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hiL : i < L := by simpa using hi
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  congr 1; ext; simp only [Fin.val_rev]; omega

/-- Large-`u` asymptotic limit of each diagonal block `(a, a)` of the rescaled monodromy matrix
`exp (-2 * L * u + 4 * L * I * γ) * monodromy γ L u` (Appendix B). -/
theorem monodromy_scaled_diag_tendsto (γ : ℂ) (L : ℕ) (a : Fin 6) (σ τ : Fin L → Fin 6) :
    Filter.Tendsto
      (fun u : ℂ ↦
        Complex.exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * Complex.I * γ) *
          monodromy γ L u (a, σ) (a, τ))
      (Filter.comap Complex.re Filter.atTop)
      (𝓝 (tensorPow L (rMatInfDiag γ a) σ τ)) := by
  have hscale : ∀ u : ℂ,
      Complex.exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * Complex.I * γ) • monodromy γ L u =
        (List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k)
          (Complex.exp (-2 * u + 4 * Complex.I * γ) • rMat γ u))).foldl (· * ·) 1 := by
    intro u; rw [monodromy_def]
    have hmap : List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k)
          (Complex.exp (-2 * u + 4 * Complex.I * γ) • rMat γ u)) =
        (List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k) (rMat γ u))).map
          fun X ↦ Complex.exp (-2 * u + 4 * Complex.I * γ) • X := by
      refine List.ext_getElem (by simp) fun k hk _ ↦ by simp [auxSiteOp_smul]
    rw [hmap, foldl_smul_list, List.length_ofFn, ← Complex.exp_nat_mul]; congr 2; ring
  have hfold : ∀ (xs : List (Fin L)),
      AsympLowerTriangular
        (fun u : ℂ ↦ (xs.map fun i ↦ auxSiteOp L i
          (Complex.exp (-2 * u + 4 * Complex.I * γ) • rMat γ u)).foldl (· * ·) 1)
        (fun a ↦ (xs.map fun i ↦ siteOp L i (rMatInfDiag γ a)).foldl (· * ·) 1) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => simpa using asympLowerTriangular_one L
    | append_singleton xs i ih =>
      simp only [List.map_append, List.map_singleton, List.foldl_concat]
      exact asympLowerTriangular_mul ih (asympLowerTriangular_auxSiteOp γ L i)
  have hrev := hfold (List.ofFn Fin.rev)
  have heq1 : ∀ u : ℂ,
      ((List.ofFn (Fin.rev : Fin L → Fin L)).map fun i ↦ auxSiteOp L i
        (Complex.exp (-2 * u + 4 * Complex.I * γ) • rMat γ u)).foldl (· * ·) 1 =
      Complex.exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * Complex.I * γ) • monodromy γ L u := fun u ↦ by
    rw [hscale u, List.map_ofFn]; rfl
  have heq2 : ∀ b : Fin 6,
      ((List.ofFn (Fin.rev : Fin L → Fin L)).map fun i ↦
        siteOp L i (rMatInfDiag γ b)).foldl (· * ·) 1 =
      tensorPow L (rMatInfDiag γ b) := fun b ↦ by
    rw [tensorPow_eq_prod_rev_siteOp, List.map_ofFn]; rfl
  simpa only [heq1, heq2, Matrix.smul_apply, smul_eq_mul] using hrev.2.2 a σ τ

private theorem tensorPow_rMatInfDiag_eq (γ : ℂ) (L : ℕ) :
    tensorPow L (rMatInfDiag γ 0) = NormedSpace.exp ((-2 * Complex.I * γ) • h1Chain L) ∧
    tensorPow L (rMatInfDiag γ 1) = NormedSpace.exp ((-2 * Complex.I * γ) • h2Chain L) ∧
    tensorPow L (rMatInfDiag γ 2) = 1 ∧
    tensorPow L (rMatInfDiag γ 3) = 1 ∧
    tensorPow L (rMatInfDiag γ 4) = NormedSpace.exp ((2 * Complex.I * γ) • h2Chain L) ∧
    tensorPow L (rMatInfDiag γ 5) = NormedSpace.exp ((2 * Complex.I * γ) • h1Chain L) := by
  have hh1 : ∀ c : ℂ, c • h1Chain L = Matrix.diagonal fun σ : Fin L → Fin 6 ↦
      ∑ i : Fin L, c * h1Weight (σ i) := fun c ↦ by
    ext σ τ
    simp only [Matrix.smul_apply, smul_eq_mul, h1Chain_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [Finset.mul_sum]
  have hh2 : ∀ c : ℂ, c • h2Chain L = Matrix.diagonal fun σ : Fin L → Fin 6 ↦
      ∑ i : Fin L, c * h2Weight (σ i) := fun c ↦ by
    ext σ τ
    simp only [Matrix.smul_apply, smul_eq_mul, h2Chain_eq_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [Finset.mul_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh1, ← tensorPow_diagonal_exp L (fun b ↦ (-2 * Complex.I * γ) * h1Weight b)]; congr 1
  · rw [hh2, ← tensorPow_diagonal_exp L (fun b ↦ (-2 * Complex.I * γ) * h2Weight b)]; congr 1
  · rw [show rMatInfDiag γ 2 = 1 by ext a b; simp [Matrix.one_apply], tensorPow_one]
  · rw [show rMatInfDiag γ 3 = 1 by ext a b; simp [Matrix.one_apply], tensorPow_one]
  · rw [hh2, ← tensorPow_diagonal_exp L (fun b ↦ (2 * Complex.I * γ) * h2Weight b)]; congr 1
  · rw [hh1, ← tensorPow_diagonal_exp L (fun b ↦ (2 * Complex.I * γ) * h1Weight b)]; congr 1

/-- Large-`u` asymptotic behavior `\eqref{transfasym}` of the twisted transfer matrix as
`u.re → +∞`. -/
theorem transferMat_scaled_tendsto (γ φ₁ φ₂ : ℂ) (L : ℕ) :
    Filter.Tendsto
      (fun u : ℂ ↦
        Complex.exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * Complex.I * γ) •
          transferMat γ φ₁ φ₂ L u)
      (Filter.comap Complex.re Filter.atTop)
      (𝓝 (2 • 1 +
        Complex.exp (Complex.I * φ₁) • NormedSpace.exp ((-2 * Complex.I * γ) • h1Chain L) +
        Complex.exp (-Complex.I * φ₁) • NormedSpace.exp ((2 * Complex.I * γ) • h1Chain L) +
        Complex.exp (Complex.I * φ₂) • NormedSpace.exp ((-2 * Complex.I * γ) • h2Chain L) +
        Complex.exp (-Complex.I * φ₂) • NormedSpace.exp ((2 * Complex.I * γ) • h2Chain L))) := by
  refine tendsto_pi_nhds.mpr fun σ ↦ tendsto_pi_nhds.mpr fun τ ↦ ?_
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := tensorPow_rMatInfDiag_eq γ L
  have hlim : (2 • (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) +
        Complex.exp (Complex.I * φ₁) • NormedSpace.exp ((-2 * Complex.I * γ) • h1Chain L) +
        Complex.exp (-Complex.I * φ₁) • NormedSpace.exp ((2 * Complex.I * γ) • h1Chain L) +
        Complex.exp (Complex.I * φ₂) • NormedSpace.exp ((-2 * Complex.I * γ) • h2Chain L) +
        Complex.exp (-Complex.I * φ₂) • NormedSpace.exp ((2 * Complex.I * γ) • h2Chain L)) σ τ =
      ∑ a : Fin 6, kMat φ₁ φ₂ a a * tensorPow L (rMatInfDiag γ a) σ τ := by
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kMat_apply, ↓reduceIte,
      h1Weight_eq_apply, h2Weight_eq_apply, two_smul]
    norm_num; ring_nf
  rw [hlim]
  have hfun : ∀ u : ℂ,
      (Complex.exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * Complex.I * γ) •
        transferMat γ φ₁ φ₂ L u) σ τ =
      ∑ a : Fin 6, kMat φ₁ φ₂ a a *
        (Complex.exp (-2 * (L : ℂ) * u + 4 * (L : ℂ) * Complex.I * γ) *
          monodromy γ L u (a, σ) (a, τ)) := fun u ↦ by
    simp only [Matrix.smul_apply, smul_eq_mul, transferMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hfun]
  exact tendsto_finsetSum Finset.univ fun a _ ↦
    tendsto_const_nhds.mul (monodromy_scaled_diag_tendsto γ L a σ τ)

end Papers.arxiv_2307_11511
