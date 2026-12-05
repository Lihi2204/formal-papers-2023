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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Complex Weighted Bilinear Forms and Complex Orthonormal Systems

This module formalizes the complex symmetric bilinear form $[u, v]_w = \sum_{j=1}^m w_j u_j v_j$
(without complex conjugation), the complex quasi-norm $[u]_w = \sqrt{[u, u]_w}$, complex
orthonormality, linear independence of complex orthonormal systems, and $w$-self-adjointness
criteria from Section 2.3 of Hanwen Zhang and Vladimir Rokhlin, *Finding roots of complex analytic
functions via generalized colleague matrices* (`arXiv:2307.14494`), under standard Lean axioms.

## Main declarations

* `Complex.complexSqrt`: principal-branch complex square root satisfying `complexSqrt z ^ 2 = z`.
* `Complex.weightedBilin`, `Complex.weightedNormSq`, `Complex.weightedQuasiNorm`: the complex
  weighted bilinear form $[u, v]_w$, squared quasi-norm $[u, u]_w$, and quasi-norm $[u]_w$, together
  with the nonzero isotropic witness `Complex.exists_ne_zero_weightedNormSq_eq_zero`.
* `Complex.IsComplexOrthonormal`: complex $w$-orthonormality of $q_0, \ldots, q_{k-1} \in
  \mathbb{C}^m$, with linear independence (`Complex.IsComplexOrthonormal.linearIndependent`) and
  dimension bound $k \le m$ (`Complex.IsComplexOrthonormal.card_le`).
* `Complex.weightedBilin_mulVec_eq_iff_isSymm`, `Complex.weightedBilin_diagonal_mulVec_symm`,
  `Complex.weightedBilin_const_mulVec_symm`: characterization of $w$-self-adjointness
  $[Z u, v]_w = [u, Z v]_w$ via `(Matrix.diagonal w * Z).IsSymm`.

## Source correspondence

* Section 2.3 (`\label{eq:com_prod}`, `main.tex:278-292`).

## Formalization Notes

None.
-/


public section

namespace Complex

open scoped Matrix

/-! ### Principal-branch complex square root -/

/-- Principal-branch complex square root defined via `Complex.exp (Complex.log z / 2)` for
`z ≠ 0` and `0` at `0`. Every `z : ℂ` satisfies `complexSqrt z ^ 2 = z`. -/
noncomputable def complexSqrt (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log z / 2)

theorem complexSqrt_def (z : ℂ) :
    complexSqrt z = if z = 0 then 0 else Complex.exp (Complex.log z / 2) := by
  rfl

@[simp, grind =]
theorem complexSqrt_zero : complexSqrt 0 = 0 := by
  simp [complexSqrt]

@[simp, grind =]
theorem complexSqrt_one : complexSqrt 1 = 1 := by
  simp [complexSqrt]

@[simp, grind =]
theorem complexSqrt_sq (z : ℂ) : complexSqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [complexSqrt, hz, ↓reduceIte, sq, ← Complex.exp_add, add_halves]
    exact Complex.exp_log hz

@[simp, grind =]
theorem complexSqrt_eq_zero_iff {z : ℂ} : complexSqrt z = 0 ↔ z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [complexSqrt, hz, Complex.exp_ne_zero]

/-! ### Complex weighted bilinear form and quasi-norm -/

/-- Complex symmetric weighted bilinear form $[u, v]_w = \sum_{j=0}^{m-1} w_j u_j v_j$ on
$\mathbb{C}^m$ without complex conjugation. -/
def weightedBilin {m : ℕ} (w u v : Fin m → ℂ) : ℂ :=
  ∑ j : Fin m, w j * u j * v j

theorem weightedBilin_def {m : ℕ} (w u v : Fin m → ℂ) :
    weightedBilin w u v = ∑ j : Fin m, w j * u j * v j := by
  rfl

/-- Symmetry $[u, v]_w = [v, u]_w$ of the complex weighted bilinear form. -/
theorem weightedBilin_comm {m : ℕ} (w u v : Fin m → ℂ) :
    weightedBilin w u v = weightedBilin w v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_zero_left {m : ℕ} (w v : Fin m → ℂ) :
    weightedBilin w 0 v = 0 := by
  simp [weightedBilin]

@[simp, grind =]
theorem weightedBilin_zero_right {m : ℕ} (w u : Fin m → ℂ) :
    weightedBilin w u 0 = 0 := by
  simp [weightedBilin]

@[simp, grind =]
theorem weightedBilin_add_left {m : ℕ} (w u₁ u₂ v : Fin m → ℂ) :
    weightedBilin w (u₁ + u₂) v = weightedBilin w u₁ v + weightedBilin w u₂ v := by
  simp only [weightedBilin, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_add_right {m : ℕ} (w u v₁ v₂ : Fin m → ℂ) :
    weightedBilin w u (v₁ + v₂) = weightedBilin w u v₁ + weightedBilin w u v₂ := by
  simp only [weightedBilin, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_sub_left {m : ℕ} (w u₁ u₂ v : Fin m → ℂ) :
    weightedBilin w (u₁ - u₂) v = weightedBilin w u₁ v - weightedBilin w u₂ v := by
  simp only [weightedBilin, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_sub_right {m : ℕ} (w u v₁ v₂ : Fin m → ℂ) :
    weightedBilin w u (v₁ - v₂) = weightedBilin w u v₁ - weightedBilin w u v₂ := by
  simp only [weightedBilin, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_neg_left {m : ℕ} (w u v : Fin m → ℂ) :
    weightedBilin w (-u) v = -weightedBilin w u v := by
  simp [weightedBilin, ← Finset.sum_neg_distrib]

@[simp, grind =]
theorem weightedBilin_neg_right {m : ℕ} (w u v : Fin m → ℂ) :
    weightedBilin w u (-v) = -weightedBilin w u v := by
  simp [weightedBilin, ← Finset.sum_neg_distrib]

@[simp, grind =]
theorem weightedBilin_smul_left {m : ℕ} (w : Fin m → ℂ) (c : ℂ) (u v : Fin m → ℂ) :
    weightedBilin w (c • u) v = c * weightedBilin w u v := by
  simp only [weightedBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_smul_right {m : ℕ} (w : Fin m → ℂ) (c : ℂ) (u v : Fin m → ℂ) :
    weightedBilin w u (c • v) = c * weightedBilin w u v := by
  simp only [weightedBilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem weightedBilin_sum_left {m : ℕ} {ι : Type*} (w : Fin m → ℂ) (s : Finset ι)
    (f : ι → Fin m → ℂ) (v : Fin m → ℂ) :
    weightedBilin w (∑ i ∈ s, f i) v = ∑ i ∈ s, weightedBilin w (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
theorem weightedBilin_sum_right {m : ℕ} {ι : Type*} (w : Fin m → ℂ) (u : Fin m → ℂ)
    (s : Finset ι) (f : ι → Fin m → ℂ) :
    weightedBilin w u (∑ i ∈ s, f i) = ∑ i ∈ s, weightedBilin w u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Squared complex weighted quasi-norm $[u, u]_w = \sum_{j=0}^{m-1} w_j u_j^2$. -/
def weightedNormSq {m : ℕ} (w u : Fin m → ℂ) : ℂ :=
  weightedBilin w u u

theorem weightedNormSq_def {m : ℕ} (w u : Fin m → ℂ) :
    weightedNormSq w u = weightedBilin w u u := by
  rfl

@[simp, grind =]
theorem weightedNormSq_zero {m : ℕ} (w : Fin m → ℂ) :
    weightedNormSq w 0 = 0 := by
  simp [weightedNormSq]

@[simp, grind =]
theorem weightedNormSq_smul {m : ℕ} (w : Fin m → ℂ) (c : ℂ) (u : Fin m → ℂ) :
    weightedNormSq w (c • u) = c ^ 2 * weightedNormSq w u := by
  simp [weightedNormSq, sq, mul_assoc]

/-- Complex weighted quasi-norm $[u]_w = \sqrt{\sum_{j=0}^{m-1} w_j u_j^2}$. -/
noncomputable def weightedQuasiNorm {m : ℕ} (w u : Fin m → ℂ) : ℂ :=
  complexSqrt (weightedNormSq w u)

theorem weightedQuasiNorm_def {m : ℕ} (w u : Fin m → ℂ) :
    weightedQuasiNorm w u = complexSqrt (weightedNormSq w u) := by
  rfl

@[simp, grind =]
theorem weightedQuasiNorm_zero {m : ℕ} (w : Fin m → ℂ) :
    weightedQuasiNorm w 0 = 0 := by
  simp [weightedQuasiNorm]

@[simp, grind =]
theorem weightedQuasiNorm_sq {m : ℕ} (w u : Fin m → ℂ) :
    weightedQuasiNorm w u ^ 2 = weightedNormSq w u := by
  simp [weightedQuasiNorm]

@[simp, grind =]
theorem weightedQuasiNorm_eq_zero_iff {m : ℕ} (w u : Fin m → ℂ) :
    weightedQuasiNorm w u = 0 ↔ weightedNormSq w u = 0 := by
  simp [weightedQuasiNorm]

/-- Unlike the Hermitian inner product, the unweighted complex bilinear form admits nonzero
isotropic vectors $u \in \mathbb{C}^2$ with $[u, u]_1 = 0$, such as $u = (1, i)^T$. -/
theorem exists_ne_zero_weightedNormSq_eq_zero :
    ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ weightedNormSq (fun _ ↦ 1) u = 0 := by
  refine ⟨![1, Complex.I], ?_, ?_⟩
  · intro h
    have h0 : (![1, Complex.I] : Fin 2 → ℂ) 0 = 0 := congr_fun h 0
    norm_num at h0
  · simp [weightedNormSq, weightedBilin, Fin.sum_univ_two]

/-- Complex $w$-orthonormality of a family $q : \mathrm{Fin}\, k \to \mathbb{C}^m$: each vector has
unit bilinear self-pairing $[q_i, q_i]_w = 1$ and distinct vectors satisfy $[q_i, q_j]_w = 0$. -/
def IsComplexOrthonormal {m k : ℕ} (w : Fin m → ℂ) (q : Fin k → Fin m → ℂ) : Prop :=
  (∀ i : Fin k, weightedBilin w (q i) (q i) = 1) ∧
    Pairwise fun i j ↦ weightedBilin w (q i) (q j) = 0

theorem isComplexOrthonormal_def {m k : ℕ} (w : Fin m → ℂ) (q : Fin k → Fin m → ℂ) :
    IsComplexOrthonormal w q =
      ((∀ i : Fin k, weightedBilin w (q i) (q i) = 1) ∧
        Pairwise fun i j ↦ weightedBilin w (q i) (q j) = 0) := by
  rfl

@[simp, grind =]
theorem isComplexOrthonormal_iff {m k : ℕ} {w : Fin m → ℂ} {q : Fin k → Fin m → ℂ} :
    IsComplexOrthonormal w q ↔
      (∀ i : Fin k, weightedBilin w (q i) (q i) = 1) ∧
        Pairwise fun i j ↦ weightedBilin w (q i) (q j) = 0 := by
  rfl

/-- Every vector in a complex $w$-orthonormal family satisfies $[q_i, q_i]_w = 1$. -/
theorem IsComplexOrthonormal.apply_self {m k : ℕ} {w : Fin m → ℂ} {q : Fin k → Fin m → ℂ}
    (hq : IsComplexOrthonormal w q) (i : Fin k) :
    weightedBilin w (q i) (q i) = 1 :=
  hq.1 i

/-- Every vector in a complex $w$-orthonormal family has unit quasi-norm $[q_i]_w = 1$. -/
theorem IsComplexOrthonormal.weightedQuasiNorm_eq_one {m k : ℕ} {w : Fin m → ℂ}
    {q : Fin k → Fin m → ℂ} (hq : IsComplexOrthonormal w q) (i : Fin k) :
    weightedQuasiNorm w (q i) = 1 := by
  simp [weightedQuasiNorm, weightedNormSq, hq.apply_self i]

/-- Distinct vectors in a complex $w$-orthonormal family are $w$-orthogonal. -/
theorem IsComplexOrthonormal.apply_ne {m k : ℕ} {w : Fin m → ℂ} {q : Fin k → Fin m → ℂ}
    (hq : IsComplexOrthonormal w q) {i j : Fin k} (hij : i ≠ j) :
    weightedBilin w (q i) (q j) = 0 :=
  hq.2 hij

/-- Although a pair of $w$-orthogonal vectors need not be linearly independent when isotropic, any
complex $w$-orthonormal family (where $[q_i, q_i]_w = 1$ for all $i$) is linearly independent over
$\mathbb{C}$. -/
theorem IsComplexOrthonormal.linearIndependent {m k : ℕ} {w : Fin m → ℂ}
    {q : Fin k → Fin m → ℂ} (hq : IsComplexOrthonormal w q) :
    LinearIndependent ℂ q := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hpair : weightedBilin w (∑ i : Fin k, c i • q i) (q j) = 0 := by
    rw [hc, weightedBilin_zero_left]
  rw [weightedBilin_sum_left] at hpair
  have hterm : ∀ i : Fin k,
      weightedBilin w (c i • q i) (q j) = if i = j then c j else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp [hq.apply_self i]
    · simp [hij, hq.apply_ne hij]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
  exact hpair

/-- A complex $w$-orthonormal family of $k$ vectors in $\mathbb{C}^m$ has size $k \le m$. -/
theorem IsComplexOrthonormal.card_le {m k : ℕ} {w : Fin m → ℂ} {q : Fin k → Fin m → ℂ}
    (hq : IsComplexOrthonormal w q) :
    k ≤ m := by
  simpa using hq.linearIndependent.fintype_card_le_finrank

/-! ### Weighted symmetry and complex symmetric Lanczos orthogonalization -/

/-- A matrix $Z \in \mathbb{C}^{m \times m}$ is self-adjoint with respect to $[u, v]_w$, i.e.,
$[Z u, v]_w = [u, Z v]_w$ for all $u, v \in \mathbb{C}^m$, if and only if the weighted matrix
$\mathrm{diag}(w)\, Z$ is complex symmetric. -/
theorem weightedBilin_mulVec_eq_iff_isSymm {m : ℕ} (w : Fin m → ℂ)
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    (∀ u v : Fin m → ℂ, weightedBilin w (Z *ᵥ u) v = weightedBilin w u (Z *ᵥ v)) ↔
      (Matrix.diagonal w * Z).IsSymm := by
  constructor
  · intro h
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    have hij := h (Pi.single i 1) (Pi.single j 1)
    have hL : weightedBilin w (Z *ᵥ Pi.single i 1) (Pi.single j 1) = w j * Z j i := by
      simp [weightedBilin, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hR : weightedBilin w (Pi.single i 1) (Z *ᵥ Pi.single j 1) = w i * Z i j := by
      simp [weightedBilin, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    rw [hL, hR] at hij
    simpa [Matrix.diagonal_mul] using hij
  · intro hSymm u v
    have hentry : ∀ i j : Fin m, w i * Z i j = w j * Z j i := fun i j ↦ by
      simpa [Matrix.diagonal_mul] using hSymm.apply j i
    simp only [weightedBilin, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    calc w i * (Z i j * u j) * v i = (w i * Z i j) * u j * v i := by ring
      _ = (w j * Z j i) * u j * v i := by rw [hentry i j]
      _ = w j * u j * (Z j i * v i) := by ring

/-- Every diagonal matrix $\mathrm{diag}(z)$ is $w$-self-adjoint for arbitrary complex weights
$w \in \mathbb{C}^m$. -/
theorem weightedBilin_diagonal_mulVec_symm {m : ℕ} (w z u v : Fin m → ℂ) :
    weightedBilin w (Matrix.diagonal z *ᵥ u) v = weightedBilin w u (Matrix.diagonal z *ᵥ v) := by
  simp only [weightedBilin, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When the weight vector is constant, any complex symmetric matrix $Z = Z^T$ is self-adjoint
with respect to $[u, v]_w$. -/
theorem weightedBilin_const_mulVec_symm {m : ℕ} {c : ℂ} {Z : Matrix (Fin m) (Fin m) ℂ}
    (hZ : Z.IsSymm) (u v : Fin m → ℂ) :
    weightedBilin (fun _ ↦ c) (Z *ᵥ u) v = weightedBilin (fun _ ↦ c) u (Z *ᵥ v) := by
  refine (weightedBilin_mulVec_eq_iff_isSymm (fun _ ↦ c) Z).mpr ?_ u v
  exact Matrix.IsSymm.ext fun i j ↦ by simp [Matrix.diagonal_mul, hZ.apply i j]


end Complex

end
