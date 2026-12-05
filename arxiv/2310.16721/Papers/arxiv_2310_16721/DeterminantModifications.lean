module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasia Budzik, "Giant Gravitons and
   non-conformal vacua in twisted holography", arXiv:2310.16721 (v1),
   https://arxiv.org/abs/2310.16721v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2310_16721.SaddleAndSpectralCurve
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Single-Trace Observables, Determinant Modifications, and Brane Excitations

Formalization of Section 2.3.1 and Section 2.3.3 of Kasia Budzik,
"Giant Gravitons and non-conformal vacua in twisted holography" (`arXiv:2310.16721v1`).

## Main declarations

* `singleTraceSaddleObservable`: saddle-point expectation value
  `-N Tr((-ρ⁻¹ (μ - u)(ζ - z)⁻¹)ⁿ)` for a single-trace insertion in the presence of `k`
  determinant operators (Equation `(2.15)`).
* `detVariation`, `hasDerivAt_det_add_smul`: first-order determinant variation
  `Tr(adj(X) W) = d/dt|_{t=0} det(X + t W)` representing polarized determinant modifications
  `εε(X, ..., X, W)` (Equations `(2.21)`, `(2.23)`).
* `sl2ActPlus`, `sl2ActMinus`, `sl2ActZero`: the `sl(2, ℂ)` global symmetry algebra generators
  `a⁽²⁾_{0,1}`, `a⁽²⁾_{0,-1}`, `a⁽²⁾_{0,0}` acting on `(X, Y)` and satisfying the `sl(2)`
  commutation relations (Equation `(2.22)`).
* `dualBraneGround`, `dualBraneUpperDeform`, `dualBraneLowerDeform`: the background Giant
  Graviton brane `g(a) = diag(a, a⁻¹) ∈ SL(2, ℂ)` and its two holomorphic deformation families
  `δg` with `δb ~ n a^{1-2p}` and `δc ~ n a^{-1-2p}` (Equations `(2.27)`–`(2.29)`).

## Source correspondence

* Section 2.3.1, Equations `(2.14)`, `(2.15)`: `singleTraceSaddleObservable`,
  `singleTraceSaddleObservable_zero`, `singleTraceSaddleObservable_one`,
  `singleTraceSaddleObservable_one_diagonal`.
* Section 2.3.3, Equations `(2.21)`, `(2.22)`, `(2.23)`, `(2.25)`,
  `(2.26)`, `(2.27)`, `(2.28)`, `(2.29)`: `detVariation`, `hasDerivAt_det_add_smul`,
  `sl2ActPlus`, `sl2ActMinus`, `sl2ActZero`, `sl2Act_comm_plus_minus`, `sl2Act_comm_zero_plus`,
  `sl2Act_comm_zero_minus`, `dualBraneGround`, `dualBraneUpperDeform`, `dualBraneLowerDeform`,
  `braneModeUpper`, `braneModeLower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_16721

open Matrix

section SingleTraceObservable

/-- Saddle-point single-trace observable `-N Tr((-ρ⁻¹ (μ - u)(ζ - z)⁻¹)ⁿ)`
(Equation `(2.15)`). -/
noncomputable def singleTraceSaddleObservable {k : ℕ} (N z u : ℂ)
    (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) (n : ℕ) : ℂ :=
  -(N • ((-ρ⁻¹) * ((μ - u • (1 : Matrix (Fin k) (Fin k) ℂ)) *
    (ζ - z • (1 : Matrix (Fin k) (Fin k) ℂ))⁻¹)) ^ n).trace

theorem singleTraceSaddleObservable_def {k : ℕ} (N z u : ℂ)
    (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) (n : ℕ) :
    singleTraceSaddleObservable N z u ζ μ ρ n =
      -(N • ((-ρ⁻¹) * ((μ - u • (1 : Matrix (Fin k) (Fin k) ℂ)) *
        (ζ - z • (1 : Matrix (Fin k) (Fin k) ℂ))⁻¹)) ^ n).trace :=
  rfl

@[simp]
theorem singleTraceSaddleObservable_zero {k : ℕ} (N z u : ℂ)
    (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) :
    singleTraceSaddleObservable N z u ζ μ ρ 0 = -(N * (k : ℂ)) := by
  simp [singleTraceSaddleObservable, Matrix.trace_one]

@[simp]
theorem singleTraceSaddleObservable_one {k : ℕ} (N z u : ℂ)
    (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) :
    singleTraceSaddleObservable N z u ζ μ ρ 1 =
      N * (ρ⁻¹ * ((μ - u • (1 : Matrix (Fin k) (Fin k) ℂ)) *
        (ζ - z • (1 : Matrix (Fin k) (Fin k) ℂ))⁻¹)).trace := by
  simp [singleTraceSaddleObservable]

/-- Evaluation of `singleTraceSaddleObservable` at `n = 1` when `ζ = diag(zVec)` and
`μ = diag(uVec)` with `zVec i ≠ z` for all `i`. -/
theorem singleTraceSaddleObservable_one_diagonal {k : ℕ} (N z u : ℂ)
    (zVec uVec : Fin k → ℂ) (hz : ∀ i : Fin k, zVec i ≠ z)
    (ρ : Matrix (Fin k) (Fin k) ℂ) :
    singleTraceSaddleObservable N z u (Matrix.diagonal zVec) (Matrix.diagonal uVec) ρ 1 =
      N * ∑ i : Fin k, ρ⁻¹ i i * ((uVec i - u) / (zVec i - z)) := by
  have hdiag_sub :
      Matrix.diagonal zVec - z • (1 : Matrix (Fin k) (Fin k) ℂ) =
        Matrix.diagonal (fun i ↦ zVec i - z) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hμ_sub :
      Matrix.diagonal uVec - u • (1 : Matrix (Fin k) (Fin k) ℂ) =
        Matrix.diagonal (fun i ↦ uVec i - u) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hinv :
      (Matrix.diagonal (fun i ↦ zVec i - z))⁻¹ =
        Matrix.diagonal (fun i ↦ (zVec i - z)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))]
    · simp [hij]
  rw [singleTraceSaddleObservable_one, hdiag_sub, hμ_sub, hinv, Matrix.diagonal_mul_diagonal]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, div_eq_mul_inv]

end SingleTraceObservable

section DeterminantModifications

/-- First-order determinant variation `Tr(adj(X) W)` corresponding to the polarized
determinant modification `1 / (N - 1)! εε(X, ..., X, W)` (Equations `(2.21)`, `(2.23)`). -/
def detVariation {N : ℕ} (X W : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (X.adjugate * W).trace

theorem detVariation_def {N : ℕ} (X W : Matrix (Fin N) (Fin N) ℂ) :
    detVariation X W = (X.adjugate * W).trace :=
  rfl

theorem detVariation_add_right {N : ℕ} (X W₁ W₂ : Matrix (Fin N) (Fin N) ℂ) :
    detVariation X (W₁ + W₂) = detVariation X W₁ + detVariation X W₂ := by
  simp [detVariation, mul_add, Matrix.trace_add]

theorem detVariation_smul_right {N : ℕ} (c : ℂ) (X W : Matrix (Fin N) (Fin N) ℂ) :
    detVariation X (c • W) = c * detVariation X W := by
  simp [detVariation, Matrix.trace_smul]

@[simp]
theorem detVariation_self {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    detVariation X X = (N : ℂ) * X.det := by
  simp [detVariation, Matrix.adjugate_mul, Matrix.trace_smul, Matrix.trace_one, mul_comm]

@[simp]
theorem detVariation_one {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    detVariation (1 : Matrix (Fin N) (Fin N) ℂ) W = W.trace := by
  simp [detVariation]

/-- Decomposition of an arbitrary `N × N` matrix `W` into elementary matrix units `Eᵢⱼ`. -/
lemma matrix_eq_sum_single {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) :
    W = ∑ i : Fin N, ∑ j : Fin N, W i j • Matrix.single i j (1 : ℂ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hjc
      simp [hjc]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  · intro i _ hir
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hir]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℂ → ℂ) (f' : ι → ℂ) (x : ℂ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert hfa.mul hfs using 1
    rw [add_left_cancel_iff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert (by simp [ha]), mul_left_comm]

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (f' : ι → ℂ) (x : ℂ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℂ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_det_add_smul_aux {N : ℕ} (X M : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℂ ↦ (X + t • M).det)
      (∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
        ∑ p : Fin N, M (σ p) p * ∏ r ∈ Finset.univ.erase p, X (σ r) r) 0 := by
  have hfun : (fun t : ℂ ↦ (X + t • M).det) =
      fun t : ℂ ↦ ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℂ) * ∏ p : Fin N, (X (σ p) p + t * M (σ p) p) := by
    ext t
    simp [Matrix.det_apply, Units.smul_def]
  rw [hfun]
  refine hasDerivAt_finset_sum Finset.univ _ _ 0 fun σ _ ↦ ?_
  have hprod := hasDerivAt_finset_prod Finset.univ
    (fun p t ↦ X (σ p) p + t * M (σ p) p) (fun p ↦ M (σ p) p) 0 fun p _ ↦ by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (M (σ p) p)).const_add (X (σ p) p)
  simpa using hprod.const_mul (Equiv.Perm.sign σ : ℂ)

/-- Jacobi's general directional derivative formula: `d/dt|_{t=0} det(X + t W) = Tr(adj(X) W)`. -/
theorem hasDerivAt_det_add_smul {N : ℕ} (X W : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℂ ↦ (X + t • W).det) (detVariation X W) 0 := by
  have hadj : ∀ i j : Fin N,
      X.adjugate j i =
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
          ∑ p : Fin N, (Matrix.single i j (1 : ℂ)) (σ p) p *
            ∏ r ∈ Finset.univ.erase p, X (σ r) r := by
    intro i j
    exact (hasDerivAt_det_add_smul_single X i j).unique
      (hasDerivAt_det_add_smul_aux X (Matrix.single i j 1))
  have hswap : ∀ (f : Fin N → Fin N → Equiv.Perm (Fin N) → Fin N → ℂ),
      (∑ i : Fin N, ∑ j : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ p : Fin N, f i j σ p) =
      ∑ σ : Equiv.Perm (Fin N), ∑ p : Fin N, ∑ i : Fin N, ∑ j : Fin N, f i j σ p := by
    intro f
    calc
      (∑ i : Fin N, ∑ j : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ p : Fin N, f i j σ p)
          = ∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N, ∑ p : Fin N, f i j σ p := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ i : Fin N, ∑ j : Fin N, ∑ p : Fin N, f i j σ p :=
            Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ p : Fin N, ∑ i : Fin N, ∑ j : Fin N, f i j σ p := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            calc
              (∑ i : Fin N, ∑ j : Fin N, ∑ p : Fin N, f i j σ p)
                  = ∑ i : Fin N, ∑ p : Fin N, ∑ j : Fin N, f i j σ p := by
                    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
              _ = ∑ p : Fin N, ∑ i : Fin N, ∑ j : Fin N, f i j σ p := Finset.sum_comm
  have htr :
      detVariation X W =
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
          ∑ p : Fin N, W (σ p) p * ∏ r ∈ Finset.univ.erase p, X (σ r) r := by
    calc
      detVariation X W
          = ∑ i : Fin N, ∑ j : Fin N, W i j * X.adjugate j i := by
            simp only [detVariation, Matrix.trace, Matrix.diag, Matrix.mul_apply]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ i : Fin N, ∑ j : Fin N, W i j *
            ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
              ∑ p : Fin N, (Matrix.single i j (1 : ℂ)) (σ p) p *
                ∏ r ∈ Finset.univ.erase p, X (σ r) r := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hadj i j]
      _ = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
            ∑ p : Fin N,
              (∑ i : Fin N, ∑ j : Fin N, W i j * (Matrix.single i j (1 : ℂ)) (σ p) p) *
              ∏ r ∈ Finset.univ.erase p, X (σ r) r := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [hswap fun i j σ p ↦
              W i j * ((Equiv.Perm.sign σ : ℂ) *
                ((Matrix.single i j (1 : ℂ)) (σ p) p * ∏ r ∈ Finset.univ.erase p, X (σ r) r))]
            refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun p _ ↦
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℂ) *
            ∑ p : Fin N, W (σ p) p * ∏ r ∈ Finset.univ.erase p, X (σ r) r := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            congr 1
            have hW := congr_fun (congr_fun (matrix_eq_sum_single W) (σ p)) p
            simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hW.symm
  rw [htr]
  exact hasDerivAt_det_add_smul_aux X W

/-- Action of the raising generator `a⁽²⁾_{0, 1}` on symplectic-boson matrix pairs `(X, Y)`
(Equation `(2.22)`). -/
def sl2ActPlus {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ :=
  (P.2, 0)

/-- Action of the lowering generator `a⁽²⁾_{0, -1}` on symplectic-boson matrix pairs `(X, Y)`
(Equation `(2.22)`). -/
def sl2ActMinus {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ :=
  (0, P.1)

/-- Action of the Cartan generator `a⁽²⁾_{0, 0}` on symplectic-boson matrix pairs `(X, Y)`
(Equation `(2.22)`). -/
def sl2ActZero {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ :=
  (P.1, -P.2)

/-- `sl(2)` commutator `[a⁽²⁾_{0, 1}, a⁽²⁾_{0, -1}] = a⁽²⁾_{0, 0}`. -/
theorem sl2Act_comm_plus_minus {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :
    sl2ActPlus (sl2ActMinus P) - sl2ActMinus (sl2ActPlus P) = sl2ActZero P := by
  ext <;> simp [sl2ActPlus, sl2ActMinus, sl2ActZero]

/-- `sl(2)` commutator `[a⁽²⁾_{0, 0}, a⁽²⁾_{0, 1}] = 2 a⁽²⁾_{0, 1}`. -/
theorem sl2Act_comm_zero_plus {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :
    sl2ActZero (sl2ActPlus P) - sl2ActPlus (sl2ActZero P) = (2 : ℂ) • sl2ActPlus P := by
  ext <;> simp [sl2ActPlus, sl2ActZero, two_smul]

/-- `sl(2)` commutator `[a⁽²⁾_{0, 0}, a⁽²⁾_{0, -1}] = -2 a⁽²⁾_{0, -1}`. -/
theorem sl2Act_comm_zero_minus {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ) :
    sl2ActZero (sl2ActMinus P) - sl2ActMinus (sl2ActZero P) = (-2 : ℂ) • sl2ActMinus P := by
  ext
  · simp [sl2ActMinus, sl2ActZero]
  · simp [sl2ActMinus, sl2ActZero]
    ring

/-- First-order determinant modification `[a⁽²⁾_{0, 1}, det X(0)]` equals `Tr(adj(X) Y)`,
the polarized determinant `1 / (N - 1)! εε(X, ..., X, Y)` (Equation `(2.23)`). -/
theorem detVariation_sl2ActPlus {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    detVariation X (sl2ActPlus (X, Y)).1 = (X.adjugate * Y).trace :=
  rfl

end DeterminantModifications

section BraneExcitations

/-- Unperturbed Giant Graviton brane `g(a) = diag(a, a⁻¹) ∈ SL(2, ℂ)` dual to
`det X(0) det Y(∞)` (Equation `(2.27)`). -/
noncomputable def dualBraneGround {a : ℂ} (ha : a ≠ 0) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => a⁻¹, by
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply, mul_inv_cancel₀ ha]⟩

/-- First family of Giant Graviton brane excitations `g + δg` with upper-triangular
perturbation `δb` (Equation `(2.28)`). -/
noncomputable def dualBraneUpperDeform {a : ℂ} (ha : a ≠ 0) (δb : ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => δb
      | 1, 0 => 0
      | 1, 1 => a⁻¹, by
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply, mul_inv_cancel₀ ha]⟩

/-- Second family of Giant Graviton brane excitations `g + δg` with lower-triangular
perturbation `δc` (Equation `(2.29)`). -/
noncomputable def dualBraneLowerDeform {a : ℂ} (ha : a ≠ 0) (δc : ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => 0
      | 1, 0 => δc
      | 1, 1 => a⁻¹, by
    rw [Matrix.det_fin_two]
    simp [Matrix.of_apply, mul_inv_cancel₀ ha]⟩

@[simp]
theorem dualBraneUpperDeform_zero {a : ℂ} (ha : a ≠ 0) :
    dualBraneUpperDeform ha 0 = dualBraneGround ha := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualBraneUpperDeform, dualBraneGround, Matrix.of_apply]

@[simp]
theorem dualBraneLowerDeform_zero {a : ℂ} (ha : a ≠ 0) :
    dualBraneLowerDeform ha 0 = dualBraneGround ha := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualBraneLowerDeform, dualBraneGround, Matrix.of_apply]

/-- Mode profile `δb(a) = n a^{1 - 2p}` for the first brane excitation family
(Equation `(2.28)`). -/
noncomputable def braneModeUpper (n : ℂ) (p : ℤ) (a : ℂ) : ℂ :=
  n * a ^ (1 - 2 * p)

/-- Mode profile `δc(a) = n a^{-1 - 2p}` for the second brane excitation family
(Equation `(2.29)`). -/
noncomputable def braneModeLower (n : ℂ) (p : ℤ) (a : ℂ) : ℂ :=
  n * a ^ (-1 - 2 * p)

theorem dualBraneUpperDeform_sub_ground {a : ℂ} (ha : a ≠ 0) (δb : ℂ) :
    (dualBraneUpperDeform ha δb : Matrix (Fin 2) (Fin 2) ℂ) -
      (dualBraneGround ha : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.single 0 1 δb := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualBraneUpperDeform, dualBraneGround, Matrix.of_apply]

theorem dualBraneLowerDeform_sub_ground {a : ℂ} (ha : a ≠ 0) (δc : ℂ) :
    (dualBraneLowerDeform ha δc : Matrix (Fin 2) (Fin 2) ℂ) -
      (dualBraneGround ha : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.single 1 0 δc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualBraneLowerDeform, dualBraneGround, Matrix.of_apply]

end BraneExcitations

end Papers.arxiv_2310_16721

end
