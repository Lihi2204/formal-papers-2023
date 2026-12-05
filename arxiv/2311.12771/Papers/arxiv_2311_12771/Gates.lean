module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, Dominic Widdows,
   "Mod2VQLS: a Variational Quantum Algorithm for Solving Systems of Linear Equations Modulo 2",
   arXiv:2311.12771 (v1), https://arxiv.org/abs/2311.12771v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_12771.Register

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Single-Qubit and Two-Qubit Quantum Gates and Matrix Bridges

This module formalizes the single-qubit and two-qubit quantum gates from Section 2 of
`arXiv:2311.12771v1` (`\label{sec:intro_gates}`, Figures 1 and 2) on `QuantumInformation.QubitSpace`
under standard Lean axioms, together with canonical `Matrix.toEuclideanLin` bridges to their
explicit $2 \times 2$ and $4 \times 4$ matrices:

- **Hadamard gate** $H = \frac{1}{\sqrt{2}}\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$:
  involution, unitarity, 1-qubit matrix correspondence via `singleQubitSpaceEquiv`, and uniform
  superposition $H^{\otimes n}|0\rangle^{\otimes n} = 2^{-n/2}\sum_{x \in \mathbb{F}_2^n}|x\rangle$
  with equal Born probability $2^{-n}$.
- **$R_Y(\theta)$ rotation** $\begin{bmatrix} \cos(\theta/2) & -\sin(\theta/2) \\
  \sin(\theta/2) & \cos(\theta/2) \end{bmatrix} = \cos(\theta/2)I - i\sin(\theta/2)Y$:
  orthogonality, multi-qubit operator `ryOp`, unitarity, commutation on distinct qubits, and
  1-qubit matrix correspondence.
- **Controlled-NOT ($\mathrm{CNOT}$)** and **Controlled-$Z$ ($\mathrm{CZ}$)** gates:
  $4 \times 4$ matrices, multi-qubit operators `cnotOp` and `czOp`, binary addition action
  $\mathrm{CNOT}|y, z\rangle = |y, y \oplus z\rangle$, control-target symmetry of $\mathrm{CZ}$,
  involutive and unitary properties, and 2-qubit matrix correspondences via `twoQubitSpaceEquiv`.

## Main declarations

- `Papers.arxiv_2311_12771.hadamardMat`, `Papers.arxiv_2311_12771.hadamardOp`,
  `Papers.arxiv_2311_12771.singleQubitSpaceEquiv_hadamardOp`,
  `Papers.arxiv_2311_12771.hadamardLayer`, `Papers.arxiv_2311_12771.hadamardLayer_ket_zero`,
  `Papers.arxiv_2311_12771.normSq_inner_hadamardLayer_ket_zero`.
- `Papers.arxiv_2311_12771.ryMat`, `Papers.arxiv_2311_12771.ryMat_eq_cos_sub_sin_pauliYMat`,
  `Papers.arxiv_2311_12771.ryOp`, `Papers.arxiv_2311_12771.singleQubitSpaceEquiv_ryOp`.
- `Papers.arxiv_2311_12771.twoQubitSpaceEquiv`, `Papers.arxiv_2311_12771.cnotMat`,
  `Papers.arxiv_2311_12771.cnotOp`, `Papers.arxiv_2311_12771.cnotOp_ketF2`,
  `Papers.arxiv_2311_12771.cnotOp_twoQubit_ketF2`,
  `Papers.arxiv_2311_12771.twoQubitSpaceEquiv_cnotOp`.
- `Papers.arxiv_2311_12771.czMat`, `Papers.arxiv_2311_12771.czOp`,
  `Papers.arxiv_2311_12771.czOp_comm_indices`,
  `Papers.arxiv_2311_12771.twoQubitSpaceEquiv_czOp`.

## Source correspondence

- `linear_systems_mod_2.tex`, Section 2,
  Figure 1, Figure 2, and Relation (1) (`arXiv:2311.12771v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2311_12771

open QuantumInformation

/-! ### 1. Hadamard and $R_Y(\theta)$ single-qubit gates -/

section SingleQubitGates

private lemma sum_eq_of_pair_sum_eq {k : ℕ} (j : Fin k) (f g : (Fin k → Bool) → ℂ)
    (hpair : ∀ u : Fin k → Bool,
      f (Function.update u j false) + f (Function.update u j true) =
        g (Function.update u j false) + g (Function.update u j true)) :
    ∑ u : Fin k → Bool, f u = ∑ u : Fin k → Bool, g u := by
  have hflip : ∀ h : (Fin k → Bool) → ℂ,
      (2 : ℂ) * ∑ u : Fin k → Bool, h u =
        ∑ u : Fin k → Bool, (h (Function.update u j false) + h (Function.update u j true)) := by
    intro h
    have hinv : ∑ u : Fin k → Bool, h (bitFlip j u) = ∑ u : Fin k → Bool, h u :=
      Equiv.sum_comp (bitFlipEquiv j) h
    symm
    calc
      ∑ u : Fin k → Bool, (h (Function.update u j false) + h (Function.update u j true))
        = ∑ u : Fin k → Bool, (h u + h (bitFlip j u)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          cases hu : u j
          · have h1 : Function.update u j false = u := by rw [← hu, Function.update_eq_self]
            have h2 : Function.update u j true = bitFlip j u := by simp [bitFlip_apply, hu]
            rw [h1, h2]
          · have h1 : Function.update u j false = bitFlip j u := by simp [bitFlip_apply, hu]
            have h2 : Function.update u j true = u := by rw [← hu, Function.update_eq_self]
            rw [h1, h2, add_comm]
      _ = (∑ u : Fin k → Bool, h u) + ∑ u : Fin k → Bool, h (bitFlip j u) :=
          Finset.sum_add_distrib
      _ = (2 : ℂ) * ∑ u : Fin k → Bool, h u := by rw [hinv, ← two_mul]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [hflip f, hflip g]
  exact Finset.sum_congr rfl fun u _ ↦ hpair u

/-- The single-qubit Hadamard matrix
$\frac{1}{\sqrt{2}}\begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$. -/
noncomputable def hadamardMat : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2 : ℝ) • Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => (1 : ℝ)
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -1

lemma hadamardMat_def :
    hadamardMat = (1 / Real.sqrt 2 : ℝ) • Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => (1 : ℝ)
      | 0, 1 => 1
      | 1, 0 => 1
      | 1, 1 => -1 := by rfl

/-- The Hadamard matrix is self-inverse: $H^2 = I_2$. -/
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamardMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)] <;>
    norm_num

/-- Multi-qubit Hadamard gate $H_j$ acting on the $j$-th qubit of `QubitSpace k`. -/
noncomputable def hadamardOp {k : ℕ} (j : Fin k) : QubitSpace k →ₗ[ℂ] QubitSpace k where
  toFun ψ := WithLp.toLp 2 fun w ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (ψ.ofLp (Function.update w j false) +
        (if w j then (-1 : ℂ) else 1) * ψ.ofLp (Function.update w j true))
  map_add' φ ψ := by
    ext w
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext w
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
lemma hadamardOp_apply {k : ℕ} (j : Fin k) (ψ : QubitSpace k) (w : Fin k → Bool) :
    (hadamardOp j ψ).ofLp w =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (ψ.ofLp (Function.update w j false) +
          (if w j then (-1 : ℂ) else 1) * ψ.ofLp (Function.update w j true)) := by rfl

private lemma inv_sqrt_two_complex_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, hr]
  norm_num

/-- Under `singleQubitSpaceEquiv`, `hadamardOp 0` coincides with `hadamardMat` acting on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem singleQubitSpaceEquiv_hadamardOp :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ hadamardOp 0 ∘ₗ
      singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (hadamardMat.map Complex.ofReal) := by
  ext ψ i
  fin_cases i <;>
    simp [finTwoEquiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hadamardMat_def] <;>
    ring

/-- $H_j$ is self-inverse: $H_j \circ H_j = \mathrm{id}$. -/
theorem hadamardOp_comp_self {k : ℕ} (j : Fin k) :
    (hadamardOp j : QubitSpace k →ₗ[ℂ] QubitSpace k) ∘ₗ hadamardOp j = LinearMap.id := by
  ext ψ w
  simp only [LinearMap.comp_apply, hadamardOp_apply, LinearMap.id_apply,
    Function.update_idem, Function.update_self, Bool.false_eq_true, ↓reduceIte,
    one_mul, neg_one_mul]
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc : c * c = (1 / 2 : ℂ) := inv_sqrt_two_complex_mul_self
  have hw : Function.update w j (w j) = w := Function.update_eq_self j w
  cases hwj : w j
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have halg : c * (c * (ψ.ofLp (Function.update w j false) + ψ.ofLp (Function.update w j true)) +
          c * (ψ.ofLp (Function.update w j false) + -ψ.ofLp (Function.update w j true))) =
        (c * c) * 2 * ψ.ofLp (Function.update w j false) := by ring
    rw [halg, hc, ← hwj, hw]
    ring
  · simp only [↓reduceIte, neg_one_mul]
    have halg : c * (c * (ψ.ofLp (Function.update w j false) + ψ.ofLp (Function.update w j true)) +
          -(c * (ψ.ofLp (Function.update w j false) + -ψ.ofLp (Function.update w j true)))) =
        (c * c) * 2 * ψ.ofLp (Function.update w j true) := by ring
    rw [halg, hc, ← hwj, hw]
    ring

/-- $H_j$ preserves inner products on `QubitSpace k`. -/
theorem inner_hadamardOp {k : ℕ} (j : Fin k) (φ ψ : QubitSpace k) :
    ⟪hadamardOp j φ, hadamardOp j ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine sum_eq_of_pair_sum_eq j _ _ fun u ↦ ?_
  simp only [hadamardOp_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte,
    Function.update_idem, map_mul, map_add, map_neg, Complex.conj_ofReal, one_mul, neg_one_mul]
  set c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc : c * c = (1 / 2 : ℂ) := inv_sqrt_two_complex_mul_self
  have halg :
      (c * (ψ.ofLp (Function.update u j false) + ψ.ofLp (Function.update u j true))) *
          (c * (starRingEnd ℂ (φ.ofLp (Function.update u j false)) +
            starRingEnd ℂ (φ.ofLp (Function.update u j true)))) +
        (c * (ψ.ofLp (Function.update u j false) + -ψ.ofLp (Function.update u j true))) *
          (c * (starRingEnd ℂ (φ.ofLp (Function.update u j false)) +
            -starRingEnd ℂ (φ.ofLp (Function.update u j true)))) =
      (c * c) * 2 *
        (ψ.ofLp (Function.update u j false) *
            starRingEnd ℂ (φ.ofLp (Function.update u j false)) +
          ψ.ofLp (Function.update u j true) *
            starRingEnd ℂ (φ.ofLp (Function.update u j true))) := by ring
  rw [halg, hc]
  ring

private lemma update_false_ne_of_ne_pair {k : ℕ} (j : Fin k) (u w : Fin k → Bool)
    (hw : w j = false) (huw : u ≠ w) (hut : u ≠ Function.update w j true) :
    Function.update u j false ≠ w ∧ Function.update u j true ≠ Function.update w j true := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases huj : u j
    · apply huw
      rwa [← huj, Function.update_eq_self] at h
    · apply hut
      rw [← h]
      ext i
      by_cases hi : i = j
      · subst hi; simp [huj]
      · simp [hi]
  · cases huj : u j
    · apply huw
      have h' := congrArg (fun f ↦ Function.update f j false) h
      simp only [Function.update_idem] at h'
      have hw' : Function.update w j false = w := by rw [← hw, Function.update_eq_self]
      have hu' : Function.update u j false = u := by rw [← huj, Function.update_eq_self]
      rwa [hw', hu'] at h'
    · have hu' : Function.update u j true = u := by rw [← huj, Function.update_eq_self]
      exact hut (hu'.symm.trans h)

/-- Action of $H_j$ on $|w\rangle$ when $w_j = \mathrm{false}$:
$H_j |w\rangle = \frac{1}{\sqrt{2}}(|w\rangle + |\mathrm{bitFlip}(j, w)\rangle)$. -/
theorem hadamardOp_ket_false {k : ℕ} (j : Fin k) (w : Fin k → Bool) (hw : w j = false) :
    hadamardOp j (ket w) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • (ket w + ket (bitFlip j w)) := by
  ext u
  simp only [hadamardOp_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    ket_apply, smul_eq_mul, bitFlip_apply, hw, Bool.not_false]
  congr 1
  by_cases huw : u = w
  · subst huw
    have hw' : Function.update u j false = u := by rw [← hw, Function.update_eq_self]
    have hne1 : Function.update u j true ≠ u := fun h ↦ by
      have h0 := congrFun h j; simp only [Function.update_self, hw] at h0; cases h0
    have hne2 : u ≠ Function.update u j true := Ne.symm hne1
    simp [hw, hw', hne1, hne2]
  · by_cases hut : u = Function.update w j true
    · subst hut
      have hw' : Function.update (Function.update w j true) j false = w := by
        simp [Function.update_idem, ← hw]
      have hne : Function.update w j true ≠ w := fun h ↦ by
        have h0 := congrFun h j; simp only [Function.update_self, hw] at h0; cases h0
      simp [hw', hne]
    · obtain ⟨h1, _⟩ := update_false_ne_of_ne_pair j u w hw huw hut
      have h2 : Function.update u j true ≠ w := fun h ↦ by
        have h0 := congrFun h j; simp only [Function.update_self, hw] at h0; cases h0
      simp [huw, hut, h1, h2]

/-- Layer of Hadamard gates $H^{\otimes n} = \prod_{j=0}^{n-1} H_j$ on `QubitSpace n`. -/
noncomputable def hadamardLayer (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.finRange n).foldr (fun j acc ↦ hadamardOp j ∘ₗ acc) LinearMap.id

lemma hadamardLayer_def (n : ℕ) :
    hadamardLayer n =
      (List.finRange n).foldr (fun j acc ↦ hadamardOp j ∘ₗ acc) LinearMap.id := by rfl

/-- $H^{\otimes n}$ preserves inner products on `QubitSpace n`. -/
theorem inner_hadamardLayer (n : ℕ) (φ ψ : QubitSpace n) :
    ⟪hadamardLayer n φ, hadamardLayer n ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hfold : ∀ (l : List (Fin n)) (a b : QubitSpace n),
      ⟪(l.foldr (fun j acc ↦ hadamardOp j ∘ₗ acc) LinearMap.id) a,
        (l.foldr (fun j acc ↦ hadamardOp j ∘ₗ acc) LinearMap.id) b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro l a b
    induction l with
    | nil => rfl
    | cons j t ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply]
      rw [inner_hadamardOp, ih]
  exact hfold (List.finRange n) φ ψ

private lemma hadamardLayer_fold_coord {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (w : Fin n → Bool) :
    ((l.foldr (fun j acc ↦ hadamardOp j ∘ₗ acc) LinearMap.id) (ketF2 0)).ofLp w =
      (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ l.length) *
        (if ∀ j ∉ l, w j = false then 1 else 0) := by
  classical
  induction l generalizing w with
  | nil =>
    simp only [List.foldr_nil, LinearMap.id_apply, ketF2_apply, List.length_nil, pow_zero,
      one_mul, List.not_mem_nil, not_false_eq_true, forall_true_left]
    by_cases hw : w = vecToBits 0
    · subst hw; simp
    · have hex : ¬∀ j : Fin n, w j = false := fun hall ↦ hw (by ext j; simp [hall j])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, ite_eq_right_iff.mpr fun h ↦ absurd h hex]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons, LinearMap.comp_apply, hadamardOp_apply, List.length_cons, pow_succ']
    have hvanish : ¬∀ j ∉ t, Function.update w a true j = false := fun hall ↦ by
      have h0 := hall a hl.1; simp at h0
    have hiff : (∀ j ∉ t, Function.update w a false j = false) ↔
        (∀ j ∉ a :: t, w j = false) := by
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · have hja : j ≠ a := fun h' ↦ hj (h' ▸ List.mem_cons_self)
        have hjt : j ∉ t := fun h' ↦ hj (List.mem_cons_of_mem a h')
        simpa [Function.update_of_ne hja] using h j hjt
      · by_cases hja : j = a
        · subst hja; simp
        · rw [Function.update_of_ne hja]
          exact h j (fun hm ↦ (List.mem_cons.mp hm).elim (fun h1 ↦ hja h1) (fun h2 ↦ hj h2))
    rw [ih hl.2 (Function.update w a false), ih hl.2 (Function.update w a true),
      ite_eq_right_iff.mpr fun h ↦ absurd h hvanish]
    simp only [mul_zero, add_zero, mul_assoc]
    congr 2
    by_cases hcond : ∀ j ∉ a :: t, w j = false
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hcond) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hcond,
        ite_eq_right_iff.mpr fun h ↦ absurd h hcond]

/-- Applying $H^{\otimes n}$ to $|0\rangle^{\otimes n}$ produces the uniform superposition
$(1/\sqrt{2})^n \sum_{x \in \mathbb{F}_2^n} |x\rangle$. -/
theorem hadamardLayer_ket_zero (n : ℕ) :
    hadamardLayer n (ketF2 0) =
      ∑ x : Fin n → ZMod 2, (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) • ketF2 x := by
  rw [eq_sum_ketF2 (hadamardLayer n (ketF2 0))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [hadamardLayer_def, hadamardLayer_fold_coord (List.finRange n) (List.nodup_finRange n)]
  have hall : ∀ j ∉ List.finRange n, vecToBits x j = false :=
    fun j hj ↦ absurd (List.mem_finRange j) hj
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, mul_one, List.length_finRange,
    Complex.ofReal_pow]

/-- Measuring $H^{\otimes n}|0\rangle^{\otimes n}$ in the computational basis observes every
binary vector $x \in \mathbb{F}_2^n$ with equal Born probability $2^{-n}$. -/
theorem normSq_inner_hadamardLayer_ket_zero {n : ℕ} (x : Fin n → ZMod 2) :
    Complex.normSq ⟪ketF2 x, hadamardLayer n (ketF2 0)⟫_ℂ = (1 / 2 : ℝ) ^ n := by
  rw [inner_ketF2_left, hadamardLayer_def,
    hadamardLayer_fold_coord (List.finRange n) (List.nodup_finRange n)]
  have hall : ∀ j ∉ List.finRange n, vecToBits x j = false :=
    fun j hj ↦ absurd (List.mem_finRange j) hj
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, mul_one, List.length_finRange,
    map_pow, Complex.normSq_ofReal]
  have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  rw [hsq]

/-- Single-qubit $Y$-rotation matrix
$R_Y(\theta) = \begin{bmatrix} \cos(\theta/2) & -\sin(\theta/2) \\
\sin(\theta/2) & \cos(\theta/2) \end{bmatrix}$. -/
noncomputable def ryMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => Real.cos (θ / 2)
    | 0, 1 => -Real.sin (θ / 2)
    | 1, 0 => Real.sin (θ / 2)
    | 1, 1 => Real.cos (θ / 2)

lemma ryMat_def (θ : ℝ) :
    ryMat θ = Matrix.of fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => Real.cos (θ / 2)
      | 0, 1 => -Real.sin (θ / 2)
      | 1, 0 => Real.sin (θ / 2)
      | 1, 1 => Real.cos (θ / 2) := by rfl

/-- Euler-Pauli decomposition $R_Y(\theta) = \cos(\theta/2) I_2 - i \sin(\theta/2) Y$ matching
$R_Y(\theta) = \exp(-i\frac{\theta}{2}Y)$ since $Y^2 = I_2$. -/
theorem ryMat_eq_cos_sub_sin_pauliYMat (θ : ℝ) :
    (ryMat θ).map Complex.ofReal =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliYMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryMat_def, pauliYMat_apply_zero_zero, pauliYMat_apply_zero_one,
      pauliYMat_apply_one_zero, pauliYMat_apply_one_one] <;>
    ring_nf <;>
    simp [Complex.I_sq]

/-- Orthogonality of $R_Y(\theta)$: $R_Y(\theta) R_Y(\theta)^\top = I_2$. -/
theorem ryMat_mul_transpose (θ : ℝ) : ryMat θ * (ryMat θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ryMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  · ring
  · ring
  · have h := Real.sin_sq_add_cos_sq (θ / 2)
    simp only [sq] at h
    linarith

/-- Multi-qubit $Y$-rotation gate $R_Y^j(\theta)$ acting on the $j$-th qubit of `QubitSpace k`. -/
noncomputable def ryOp {k : ℕ} (j : Fin k) (θ : ℝ) : QubitSpace k →ₗ[ℂ] QubitSpace k where
  toFun ψ := WithLp.toLp 2 fun w ↦
    if w j then
      (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update w j false) +
        (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update w j true)
    else
      (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update w j false) -
        (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update w j true)
  map_add' φ ψ := by
    ext w
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ψ := by
    ext w
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

@[simp]
lemma ryOp_apply {k : ℕ} (j : Fin k) (θ : ℝ) (ψ : QubitSpace k) (w : Fin k → Bool) :
    (ryOp j θ ψ).ofLp w =
      if w j then
        (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update w j false) +
          (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update w j true)
      else
        (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update w j false) -
          (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update w j true) := by rfl

/-- Under `singleQubitSpaceEquiv`, `ryOp 0 θ` coincides with `ryMat θ` acting on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem singleQubitSpaceEquiv_ryOp (θ : ℝ) :
    singleQubitSpaceEquiv.toLinearMap ∘ₗ ryOp 0 θ ∘ₗ
      singleQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin ((ryMat θ).map Complex.ofReal) := by
  ext ψ i
  fin_cases i
  · simp [finTwoEquiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ryMat_def]
    ring
  · simp [finTwoEquiv, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      ryMat_def]

/-- $R_Y^j(\theta)$ preserves inner products on `QubitSpace k`. -/
theorem inner_ryOp {k : ℕ} (j : Fin k) (θ : ℝ) (φ ψ : QubitSpace k) :
    ⟪ryOp j θ φ, ryOp j θ ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine sum_eq_of_pair_sum_eq j _ _ fun u ↦ ?_
  simp only [ryOp_apply, Function.update_self, Bool.false_eq_true, ↓reduceIte,
    Function.update_idem, map_sub, map_add, map_mul, Complex.conj_ofReal]
  have htrig : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  calc
    _ = ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) *
          (ψ.ofLp (Function.update u j false) *
              starRingEnd ℂ (φ.ofLp (Function.update u j false)) +
            ψ.ofLp (Function.update u j true) *
              starRingEnd ℂ (φ.ofLp (Function.update u j true))) := by ring
    _ = _ := by rw [htrig, one_mul]

/-- Action of $R_Y^j(\theta)$ on $|w\rangle$ when $w_j = \mathrm{false}$:
$R_Y^j(\theta)|w\rangle = \cos(\theta/2)|w\rangle +
\sin(\theta/2)|\mathrm{bitFlip}(j, w)\rangle$. -/
theorem ryOp_ket_false {k : ℕ} (j : Fin k) (θ : ℝ) (w : Fin k → Bool) (hw : w j = false) :
    ryOp j θ (ket w) =
      (Real.cos (θ / 2) : ℂ) • ket w + (Real.sin (θ / 2) : ℂ) • ket (bitFlip j w) := by
  ext u
  simp only [ryOp_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    ket_apply, smul_eq_mul, bitFlip_apply, hw, Bool.not_false]
  by_cases huw : u = w
  · subst huw
    have hw' : Function.update u j false = u := by rw [← hw, Function.update_eq_self]
    have hne1 : Function.update u j true ≠ u := fun h ↦ by
      have h0 := congrFun h j; simp only [Function.update_self, hw] at h0; cases h0
    have hne2 : u ≠ Function.update u j true := Ne.symm hne1
    simp [hw, hw', hne1, hne2]
  · by_cases hut : u = Function.update w j true
    · subst hut
      have hw' : Function.update (Function.update w j true) j false = w := by
        simp [Function.update_idem, ← hw]
      have hne : Function.update w j true ≠ w := fun h ↦ by
        have h0 := congrFun h j; simp only [Function.update_self, hw] at h0; cases h0
      simp [hw', hne]
    · obtain ⟨h1, _⟩ := update_false_ne_of_ne_pair j u w hw huw hut
      have h2 : Function.update u j true ≠ w := fun h ↦ by
        have h0 := congrFun h j; simp only [Function.update_self, hw] at h0; cases h0
      simp [huw, hut, h1, h2]

/-- Single-qubit $Y$-rotations on distinct qubits commute:
$R_Y^i(\alpha) \circ R_Y^j(\beta) = R_Y^j(\beta) \circ R_Y^i(\alpha)$ for $i \ne j$. -/
theorem ryOp_comm_of_ne {k : ℕ} {i j : Fin k} (hij : i ≠ j) (α β : ℝ) :
    (ryOp i α : QubitSpace k →ₗ[ℂ] QubitSpace k) ∘ₗ ryOp j β = ryOp j β ∘ₗ ryOp i α := by
  ext ψ w
  simp only [LinearMap.comp_apply, ryOp_apply]
  have hup : ∀ a b : Bool,
      Function.update (Function.update w i a) j b = Function.update (Function.update w j b) i a :=
    fun a b ↦ Function.update_comm hij a b w
  simp only [Function.update_of_ne hij, Function.update_of_ne hij.symm, hup]
  cases w i <;> cases w j <;> simp <;> ring

end SingleQubitGates

/-! ### 2. Two-qubit CNOT and CZ gates and $4 \times 4$ matrix bridges -/

section TwoQubitGates

/-- Linear isometric equivalence `QubitSpace 2 ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4)` induced by
`QuantumInformation.twoQubitIndexEquiv` (`|00⟩, |01⟩, |10⟩, |11⟩ ↦ e₀, e₁, e₂, e₃`). -/
noncomputable def twoQubitSpaceEquiv : QubitSpace 2 ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoQubitIndexEquiv

lemma twoQubitSpaceEquiv_def :
    twoQubitSpaceEquiv = LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoQubitIndexEquiv := by rfl

@[simp]
lemma twoQubitSpaceEquiv_apply (ψ : QubitSpace 2) (r : Fin 4) :
    (twoQubitSpaceEquiv ψ).ofLp r = ψ.ofLp (twoQubitIndexEquiv.symm r) := by rfl

@[simp]
lemma twoQubitSpaceEquiv_symm_apply (v : EuclideanSpace ℂ (Fin 4)) (w : Fin 2 → Bool) :
    (twoQubitSpaceEquiv.symm v).ofLp w = v.ofLp (twoQubitIndexEquiv w) := by
  rw [twoQubitSpaceEquiv_def, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- Standard $4 \times 4$ two-qubit controlled-NOT matrix. -/
def cnotMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 1
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 0

lemma cnotMat_def :
    cnotMat = Matrix.of fun (i j : Fin 4) ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 0 | 2, 3 => 1
      | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 0 := by rfl

/-- `cnotMat` is self-inverse: $\mathrm{CNOT}^2 = I_4$. -/
theorem cnotMat_mul_self : cnotMat * cnotMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cnotMat_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Bitstring permutation induced by $\mathrm{CNOT}(c, t)$: flips bit $t$ iff bit $c$ is `true`. -/
def cnotPerm {k : ℕ} (c t : Fin k) (w : Fin k → Bool) : Fin k → Bool :=
  if w c then bitFlip t w else w

lemma cnotPerm_def {k : ℕ} (c t : Fin k) (w : Fin k → Bool) :
    cnotPerm c t w = if w c then bitFlip t w else w := by rfl

/-- `cnotPerm c t` leaves every coordinate $r \ne t$ unchanged. -/
theorem cnotPerm_apply_of_ne {k : ℕ} (c t : Fin k) (w : Fin k → Bool) {r : Fin k} (hr : r ≠ t) :
    cnotPerm c t w r = w r := by
  rw [cnotPerm_def]
  split_ifs
  · exact bitFlip_ne w hr
  · rfl

/-- `cnotPerm c t` replaces target coordinate $t$ by `xor (w c) (w t)`. -/
theorem cnotPerm_apply_target {k : ℕ} (c t : Fin k) (w : Fin k → Bool) :
    cnotPerm c t w t = xor (w c) (w t) := by
  rw [cnotPerm_def]
  cases hwc : w c <;> cases hwt : w t <;> simp [bitFlip_same, hwt]

/-- `cnotPerm c t` is an involution whenever $c \ne t$. -/
theorem cnotPerm_involutive {k : ℕ} {c t : Fin k} (hct : c ≠ t) :
    Function.Involutive (cnotPerm c t) := by
  intro w
  have hc : (if w c then bitFlip t w else w) c = w c := cnotPerm_apply_of_ne c t w hct
  simp only [cnotPerm_def, hc]
  cases hwc : w c <;> simp

/-- Permutation equivalence `Equiv.Perm (Fin k → Bool)` induced by $\mathrm{CNOT}(c, t)$ for
$c \ne t$. -/
def cnotEquiv {k : ℕ} {c t : Fin k} (hct : c ≠ t) : Equiv.Perm (Fin k → Bool) :=
  (cnotPerm_involutive hct).toPerm

@[simp]
lemma cnotEquiv_apply {k : ℕ} {c t : Fin k} (hct : c ≠ t) (w : Fin k → Bool) :
    cnotEquiv hct w = cnotPerm c t w := by rfl

/-- Multi-qubit controlled-NOT gate $\mathrm{CNOT}(c, t)$ on `QubitSpace k` ($c \ne t$). -/
def cnotOp {k : ℕ} {c t : Fin k} (_hct : c ≠ t) : QubitSpace k →ₗ[ℂ] QubitSpace k where
  toFun ψ := WithLp.toLp 2 fun w ↦ ψ.ofLp (cnotPerm c t w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
lemma cnotOp_apply {k : ℕ} {c t : Fin k} (hct : c ≠ t) (ψ : QubitSpace k) (w : Fin k → Bool) :
    (cnotOp hct ψ).ofLp w = ψ.ofLp (cnotPerm c t w) := by rfl

/-- Action of $\mathrm{CNOT}(c, t)$ on a computational basis ket:
$\mathrm{CNOT}(c, t)|w\rangle = |\mathrm{cnotPerm}(c, t, w)\rangle$. -/
theorem cnotOp_ket {k : ℕ} {c t : Fin k} (hct : c ≠ t) (w : Fin k → Bool) :
    cnotOp hct (ket w) = ket (cnotPerm c t w) := by
  ext u
  rw [cnotOp_apply, ket_apply, ket_apply]
  congr 1
  exact propext ((cnotPerm_involutive hct).eq_iff)

/-- Action of $\mathrm{CNOT}(c, t)$ on $\mathbb{F}_2^k$ computational basis states: adds control
coordinate $x_c$ into target coordinate $x_t$ modulo $2$. -/
theorem cnotOp_ketF2 {k : ℕ} {c t : Fin k} (hct : c ≠ t) (x : Fin k → ZMod 2) :
    cnotOp hct (ketF2 x) = ketF2 (x + x c • Pi.single t 1) := by
  rw [ketF2_def, cnotOp_ket, ketF2_def]
  congr 1
  ext r
  by_cases hrt : r = t
  · subst hrt
    rw [cnotPerm_apply_target, vecToBits_add]
    simp [Bool.xor_comm]
  · rw [cnotPerm_apply_of_ne c t _ hrt, vecToBits_add]
    simp [hrt]

/-- Two-qubit binary-addition action $\mathrm{CNOT}|y, z\rangle = |y, y \oplus z\rangle$ for
$y, z \in \mathbb{F}_2$. -/
theorem cnotOp_twoQubit_ketF2 (y z : ZMod 2) :
    cnotOp (by decide : (0 : Fin 2) ≠ 1) (ketF2 ![y, z]) = ketF2 ![y, y + z] := by
  rw [cnotOp_ketF2]
  congr 1
  ext i
  fin_cases i <;> simp [add_comm]

/-- Under `twoQubitSpaceEquiv`, `cnotOp (0 ≠ 1)` coincides with `cnotMat` acting on
`EuclideanSpace ℂ (Fin 4)`. -/
theorem twoQubitSpaceEquiv_cnotOp :
    twoQubitSpaceEquiv.toLinearMap ∘ₗ cnotOp (by decide : (0 : Fin 2) ≠ 1) ∘ₗ
      twoQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (cnotMat.map Complex.ofReal) := by
  ext v r
  have hsymm : ∀ (s : Fin 4) (q : Fin 2),
      twoQubitIndexEquiv.symm s q =
        match s, q with
        | 0, _ => false
        | 1, 0 => false | 1, 1 => true
        | 2, 0 => true | 2, 1 => false
        | 3, _ => true := by
    intro s q; rw [twoQubitIndexEquiv_symm_apply]; fin_cases s <;> fin_cases q <;> decide
  have hprod : ∀ b₀ b₁ : Bool,
      finTwoProdEquiv (finTwoEquiv.symm b₀, finTwoEquiv.symm b₁) =
        match b₀, b₁ with
        | false, false => 0 | false, true => 1 | true, false => 2 | true, true => 3 := by
    intro b₀ b₁; cases b₀ <;> cases b₁ <;> decide
  have hperm : ∀ s : Fin 4,
      cnotPerm 0 1 (twoQubitIndexEquiv.symm s) =
        fun q : Fin 2 ↦ if q = 0 then twoQubitIndexEquiv.symm s 0 else
          xor (twoQubitIndexEquiv.symm s 0) (twoQubitIndexEquiv.symm s 1) := by
    intro s; ext q; fin_cases q
    · exact cnotPerm_apply_of_ne 0 1 _ (by decide)
    · exact cnotPerm_apply_target 0 1 _
  fin_cases r <;>
    simp [twoQubitSpaceEquiv_apply, twoQubitSpaceEquiv_symm_apply, hperm, hsymm, hprod,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, cnotMat_def]

/-- $\mathrm{CNOT}(c, t)$ is self-inverse: $\mathrm{CNOT}(c, t) \circ \mathrm{CNOT}(c, t) =
\mathrm{id}$. -/
theorem cnotOp_comp_self {k : ℕ} {c t : Fin k} (hct : c ≠ t) :
    (cnotOp hct : QubitSpace k →ₗ[ℂ] QubitSpace k) ∘ₗ cnotOp hct = LinearMap.id := by
  ext ψ w
  simp [cnotPerm_involutive hct w]

/-- $\mathrm{CNOT}(c, t)$ preserves inner products on `QubitSpace k`. -/
theorem inner_cnotOp {k : ℕ} {c t : Fin k} (hct : c ≠ t) (φ ψ : QubitSpace k) :
    ⟪cnotOp hct φ, cnotOp hct ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, cnotOp_apply]
  exact Equiv.sum_comp (cnotEquiv hct)
    (fun w ↦ ψ.ofLp w * starRingEnd ℂ (φ.ofLp w))

/-- Standard $4 \times 4$ two-qubit controlled-$Z$ matrix. -/
def czMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => -1

lemma czMat_def :
    czMat = Matrix.of fun (i j : Fin 4) ↦
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0
      | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0 | 3, 3 => -1 := by rfl

/-- `czMat` is self-inverse: $\mathrm{CZ}^2 = I_4$. -/
theorem czMat_mul_self : czMat * czMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [czMat_def, Matrix.mul_apply, Fin.sum_univ_four]

/-- Multi-qubit controlled-$Z$ gate $\mathrm{CZ}(c, t)$ on `QubitSpace k`. -/
def czOp {k : ℕ} (c t : Fin k) : QubitSpace k →ₗ[ℂ] QubitSpace k :=
  diagBasisOp fun w ↦ if w c && w t then -1 else 1

@[simp]
lemma czOp_apply {k : ℕ} (c t : Fin k) (ψ : QubitSpace k) (w : Fin k → Bool) :
    (czOp c t ψ).ofLp w = ((if w c && w t then (-1 : ℝ) else 1 : ℝ) : ℂ) * ψ.ofLp w := by rfl

/-- Under `twoQubitSpaceEquiv`, `czOp 0 1` coincides with `czMat` acting on
`EuclideanSpace ℂ (Fin 4)`. -/
theorem twoQubitSpaceEquiv_czOp :
    twoQubitSpaceEquiv.toLinearMap ∘ₗ czOp 0 1 ∘ₗ
      twoQubitSpaceEquiv.symm.toLinearMap =
      Matrix.toEuclideanLin (czMat.map Complex.ofReal) := by
  ext v r
  have hsymm : ∀ (s : Fin 4) (q : Fin 2),
      twoQubitIndexEquiv.symm s q =
        match s, q with
        | 0, _ => false
        | 1, 0 => false | 1, 1 => true
        | 2, 0 => true | 2, 1 => false
        | 3, _ => true := by
    intro s q; rw [twoQubitIndexEquiv_symm_apply]; fin_cases s <;> fin_cases q <;> decide
  have hprod : ∀ b₀ b₁ : Bool,
      finTwoProdEquiv (finTwoEquiv.symm b₀, finTwoEquiv.symm b₁) =
        match b₀, b₁ with
        | false, false => 0 | false, true => 1 | true, false => 2 | true, true => 3 := by
    intro b₀ b₁; cases b₀ <;> cases b₁ <;> decide
  fin_cases r <;>
    simp [twoQubitSpaceEquiv_apply, twoQubitSpaceEquiv_symm_apply, hsymm, hprod,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, czMat_def]

/-- $\mathrm{CZ}(c, t)$ is symmetric in control and target qubits:
$\mathrm{CZ}(c, t) = \mathrm{CZ}(t, c)$. -/
theorem czOp_comm_indices {k : ℕ} (c t : Fin k) : czOp c t = czOp t c := by
  ext ψ w
  simp [Bool.and_comm]

/-- $\mathrm{CZ}(c, t)$ is self-inverse:
$\mathrm{CZ}(c, t) \circ \mathrm{CZ}(c, t) = \mathrm{id}$. -/
theorem czOp_comp_self {k : ℕ} (c t : Fin k) :
    (czOp c t : QubitSpace k →ₗ[ℂ] QubitSpace k) ∘ₗ czOp c t = LinearMap.id := by
  ext ψ w
  simp only [LinearMap.comp_apply, czOp_apply, LinearMap.id_apply]
  cases w c <;> cases w t <;> simp

/-- $\mathrm{CZ}(c, t)$ preserves inner products on `QubitSpace k`. -/
theorem inner_czOp {k : ℕ} (c t : Fin k) (φ ψ : QubitSpace k) :
    ⟪czOp c t φ, czOp c t ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, czOp_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  cases w c <;> cases w t <;> simp

end TwoQubitGates

end Papers.arxiv_2311_12771
