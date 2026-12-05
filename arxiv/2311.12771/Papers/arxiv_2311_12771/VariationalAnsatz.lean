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

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Papers.arxiv_2311_12771.MatVecCircuit

/-!
# Overlap Cost Function, Rotations Ansatz, and Brickwork Ansatz

This module formalizes the Mod2VQLS cost objective and the two variational ansatze introduced in
Section 4, Section 4.1, and Section 4.2 of `arXiv:2311.12771v1` under standard Lean axioms:

1. **Rank-1 Ising / overlap cost function** (Relation (3)):
   defined via `LinearMap.trace` as
   $\widehat{C}(\psi) = \mathrm{Re}\,\mathrm{tr}(|\psi\rangle\langle\psi|(\mathrm{id} -
   I_n \otimes |b\rangle\langle b|))$, with proofs of the trace-to-expectation identity
   $\mathrm{tr}(|\psi\rangle\langle\psi| M) = \langle\psi|M|\psi\rangle$ and the normalized
   overlap formula
   $\widehat{C}(\psi) = 1 - \sum_{x \in \mathbb{F}_2^n} |\langle x, b \mid \psi\rangle|^2$.
2. **Rotations ansatz and Theorem 2** (Relations (4)–(5) and Section 4.1):
   $V(\theta) = \prod_{j=1}^n R_Y^j(\theta_j)$, state expansion
   $|\psi(\theta)\rangle = \sum_{x \in \mathbb{F}_2^n} \alpha_x(\theta)|x\rangle|Ax\rangle$, and
   explicit cost $\widehat{C}(\theta) = 1 - \sum_{x \in A^{-1}(b)} \alpha_x(\theta)^2$.
3. **Brickwork ansatz** (Section 4.2, Figures 5 and 6): initial $R_Y$ rotation layer followed by
   `depth` alternating layers of even/periodic-odd $\mathrm{CZ}$ entanglers and independent
   per-qubit $R_Y$ rotations.

## Main declarations

- `Papers.arxiv_2311_12771.ketBra`, `Papers.arxiv_2311_12771.targetProjector`,
  `Papers.arxiv_2311_12771.trace_ketBra_comp`, `Papers.arxiv_2311_12771.mod2Cost`,
  `Papers.arxiv_2311_12771.mod2Cost_eq_inner_complement`,
  `Papers.arxiv_2311_12771.mod2Cost_eq_one_sub_sum_normSq`.
- `Papers.arxiv_2311_12771.rotationsAnsatz`, `Papers.arxiv_2311_12771.rotationsAmplitude`,
  `Papers.arxiv_2311_12771.rotationsVariationalState`,
  `Papers.arxiv_2311_12771.rotationsVariationalState_eq`, `Papers.arxiv_2311_12771.solutionSet`,
  `Papers.arxiv_2311_12771.rotationsCost`, `Papers.arxiv_2311_12771.rotationsCost_eq`.
- `Papers.arxiv_2311_12771.brickworkCzLayer`, `Papers.arxiv_2311_12771.brickworkAnsatz`,
  `Papers.arxiv_2311_12771.brickworkVariationalState`,
  `Papers.arxiv_2311_12771.brickworkCost_bounds`.

## Source correspondence

- `linear_systems_mod_2.tex`, Section 4,
  Relation (3), Section 4.1 (`\label{subsec:rotations}`,
  Relations (4)–(5) and Theorem 2), and Section 4.2 (`\label{subsec:brickwork}`, Figures 5 and 6)
  (`arXiv:2311.12771v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2311_12771

open QuantumInformation

/-! ### 1. Rank-1 trace / overlap cost function $\widehat{C}$ -/

section CostFunction

/-- Rank-1 outer-product operator $|\psi\rangle\langle\psi| : \varphi \mapsto
\langle\psi, \varphi\rangle \psi$ on `QubitSpace k`. -/
noncomputable def ketBra {k : ℕ} (ψ : QubitSpace k) : QubitSpace k →ₗ[ℂ] QubitSpace k where
  toFun φ := ⟪ψ, φ⟫_ℂ • ψ
  map_add' φ₁ φ₂ := by simp [inner_add_right, add_smul]
  map_smul' c φ := by simp [inner_smul_right, mul_smul]

@[simp]
lemma ketBra_apply {k : ℕ} (ψ φ : QubitSpace k) :
    ketBra ψ φ = ⟪ψ, φ⟫_ℂ • ψ := by rfl

@[simp]
lemma ketBra_zero {k : ℕ} : ketBra (0 : QubitSpace k) = 0 := by
  ext φ w
  simp

/-- Trace of $|\psi\rangle\langle\psi| \circ M$ equals the inner product $\langle\psi, M\psi\rangle$
for every linear operator $M$ on `QubitSpace k`. -/
theorem trace_ketBra_comp {k : ℕ} (ψ : QubitSpace k) (M : QubitSpace k →ₗ[ℂ] QubitSpace k) :
    LinearMap.trace ℂ (QubitSpace k) (ketBra ψ ∘ₗ M) = ⟪ψ, M ψ⟫_ℂ := by
  have hcomm : LinearMap.trace ℂ (QubitSpace k) (ketBra ψ ∘ₗ M) =
      LinearMap.trace ℂ (QubitSpace k) (M ∘ₗ ketBra ψ) :=
    LinearMap.trace_mul_comm (R := ℂ) (M := QubitSpace k) (ketBra ψ) M
  rw [hcomm, LinearMap.trace_eq_sum_inner (M ∘ₗ ketBra ψ)
    (EuclideanSpace.basisFun (Fin k → Bool) ℂ)]
  simp only [LinearMap.comp_apply, ketBra_apply, map_smul, inner_smul_right, ← ket_eq_basisFun,
    inner_ket_right, inner_ket_left]
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _

/-- Orthogonal projector $I_n \otimes |b\rangle\langle b| = \sum_{x \in \mathbb{F}_2^n}
|x, b\rangle\langle x, b|$ onto $(n + m)$-qubit states whose ancilla register equals $|b\rangle$. -/
noncomputable def targetProjector {n m : ℕ} (b : Fin m → ZMod 2) :
    QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) where
  toFun ψ := ∑ x : Fin n → ZMod 2, ⟪ketAppend x b, ψ⟫_ℂ • ketAppend x b
  map_add' φ ψ := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [inner_smul_right, RingHom.id_apply, mul_smul, Finset.smul_sum]

@[simp]
lemma targetProjector_apply {n m : ℕ} (b : Fin m → ZMod 2) (ψ : QubitSpace (n + m)) :
    targetProjector b ψ = ∑ x : Fin n → ZMod 2, ⟪ketAppend x b, ψ⟫_ℂ • ketAppend x b := by rfl

/-- Coordinatewise action of $I_n \otimes |b\rangle\langle b|$ on `QubitSpace (n + m)`. -/
theorem targetProjector_apply_ofLp {n m : ℕ} (b : Fin m → ZMod 2)
    (ψ : QubitSpace (n + m)) (w : Fin (n + m) → Bool) :
    (targetProjector b ψ).ofLp w = if rightBits w = vecToBits b then ψ.ofLp w else 0 := by
  simp only [targetProjector_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, inner_ketAppend_left, ketAppend_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hy : rightBits w = vecToBits b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, Finset.sum_eq_single (bitsToVec (leftBits w))]
    · have hw : w = appendBits (vecToBits (bitsToVec (leftBits w))) (vecToBits b) := by
        rw [vecToBits_bitsToVec, ← hy, appendBits_left_right]
      rw [← hw]
      simp
    · intro x _ hx
      have hne : w ≠ appendBits (vecToBits x) (vecToBits b) := fun hw ↦ hx <| by
        rw [← bitsToVec_vecToBits x]
        exact congrArg bitsToVec (by rw [hw, leftBits_appendBits])
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hne : w ≠ appendBits (vecToBits x) (vecToBits b) :=
      fun hw ↦ hy (by rw [hw, rightBits_appendBits])
    simp [hne]

/-- Expectation $\langle\psi | (I_n \otimes |b\rangle\langle b|) | \psi\rangle =
\sum_{x \in \mathbb{F}_2^n} |\langle x, b \mid \psi\rangle|^2$. -/
theorem inner_targetProjector_self {n m : ℕ} (b : Fin m → ZMod 2) (ψ : QubitSpace (n + m)) :
    ⟪ψ, targetProjector b ψ⟫_ℂ =
      ∑ x : Fin n → ZMod 2, (Complex.normSq ⟪ketAppend x b, ψ⟫_ℂ : ℂ) := by
  simp only [targetProjector_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_conj]

/-- Overlap cost function $\widehat{C}(\psi) =
\mathrm{Re}\,\mathrm{tr}\big(|\psi\rangle\langle\psi|(\mathrm{id} - I_n \otimes
|b\rangle\langle b|)\big)$ measuring the projection of $|\psi\rangle$ orthogonal to ancilla state
$|b\rangle$. -/
noncomputable def mod2Cost {n m : ℕ} (b : Fin m → ZMod 2) (ψ : QubitSpace (n + m)) : ℝ :=
  (LinearMap.trace ℂ (QubitSpace (n + m))
    (ketBra ψ ∘ₗ (LinearMap.id - targetProjector b))).re

lemma mod2Cost_def {n m : ℕ} (b : Fin m → ZMod 2) (ψ : QubitSpace (n + m)) :
    mod2Cost b ψ = (LinearMap.trace ℂ (QubitSpace (n + m))
      (ketBra ψ ∘ₗ (LinearMap.id - targetProjector b))).re := by rfl

/-- `mod2Cost` vanishes at the zero vector $\psi = 0$. -/
@[simp]
theorem mod2Cost_zero {n m : ℕ} (b : Fin m → ZMod 2) :
    mod2Cost b (0 : QubitSpace (n + m)) = 0 := by
  simp [mod2Cost_def]

/-- Complex trace identity $\mathrm{tr}(|\psi\rangle\langle\psi|(\mathrm{id} - \mathcal{H})) =
\langle\psi|(\mathrm{id} - \mathcal{H})|\psi\rangle = (\widehat{C}(\psi) : \mathbb{C})$ for every
state $\psi \in \mathrm{QubitSpace}(n + m)$. -/
theorem mod2Cost_eq_inner_complement {n m : ℕ} (b : Fin m → ZMod 2)
    (ψ : QubitSpace (n + m)) :
    LinearMap.trace ℂ (QubitSpace (n + m))
        (ketBra ψ ∘ₗ (LinearMap.id - targetProjector b)) =
      ⟪ψ, ψ - targetProjector b ψ⟫_ℂ ∧
    (mod2Cost b ψ : ℂ) = ⟪ψ, ψ - targetProjector b ψ⟫_ℂ := by
  have htr : LinearMap.trace ℂ (QubitSpace (n + m))
      (ketBra ψ ∘ₗ (LinearMap.id - targetProjector b)) = ⟪ψ, ψ - targetProjector b ψ⟫_ℂ := by
    rw [trace_ketBra_comp, LinearMap.sub_apply, LinearMap.id_apply]
  refine ⟨htr, ?_⟩
  have hreal : ⟪ψ, ψ - targetProjector b ψ⟫_ℂ =
      (((‖ψ‖ ^ 2 - ∑ x : Fin n → ZMod 2, Complex.normSq ⟪ketAppend x b, ψ⟫_ℂ) : ℝ) : ℂ) := by
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, inner_targetProjector_self,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sum]
    rfl
  rw [mod2Cost_def, htr, hreal, Complex.ofReal_re]

/-- For any normalized state $|\psi\rangle$, $\widehat{C}(\psi) = 1 -
\sum_{x \in \mathbb{F}_2^n} |\langle x, b \mid \psi\rangle|^2$. -/
theorem mod2Cost_eq_one_sub_sum_normSq {n m : ℕ} (b : Fin m → ZMod 2)
    {ψ : QubitSpace (n + m)} (hψ : IsNormalizedState ψ) :
    mod2Cost b ψ = 1 - ∑ x : Fin n → ZMod 2, Complex.normSq ⟪ketAppend x b, ψ⟫_ℂ := by
  have h1 : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (isNormalizedState_iff ψ).mp hψ]
    norm_num
  apply Complex.ofReal_injective
  rw [(mod2Cost_eq_inner_complement b ψ).2, inner_sub_right, h1, inner_targetProjector_self,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]

/-- Non-negativity $\widehat{C}(\psi) \ge 0$ for every state
$\psi \in \mathrm{QubitSpace}(n + m)$. -/
theorem mod2Cost_nonneg {n m : ℕ} (b : Fin m → ZMod 2) (ψ : QubitSpace (n + m)) :
    0 ≤ mod2Cost b ψ := by
  have hnorm : ∑ w : Fin (n + m) → Bool, Complex.normSq (ψ.ofLp w) = ‖ψ‖ ^ 2 := by
    simp only [Complex.normSq_eq_norm_sq, ← PiLp.norm_sq_eq_of_L2]
  have heq : mod2Cost b ψ =
      ‖ψ‖ ^ 2 - ∑ x : Fin n → ZMod 2, Complex.normSq ⟪ketAppend x b, ψ⟫_ℂ := by
    apply Complex.ofReal_injective
    rw [(mod2Cost_eq_inner_complement b ψ).2, inner_sub_right, inner_self_eq_norm_sq_to_K,
      inner_targetProjector_self, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_sum]
    rfl
  rw [heq, sub_nonneg]
  calc
    ∑ x : Fin n → ZMod 2, Complex.normSq ⟪ketAppend x b, ψ⟫_ℂ
      = ∑ x : Fin n → ZMod 2,
          Complex.normSq (ψ.ofLp (appendBits (vecEquivBits n x) (vecToBits b))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [inner_ketAppend_left, vecEquivBits_apply]
    _ = ∑ u : Fin n → Bool, Complex.normSq (ψ.ofLp (appendBits u (vecToBits b))) :=
          Equiv.sum_comp (vecEquivBits n)
            (fun u ↦ Complex.normSq (ψ.ofLp (appendBits u (vecToBits b))))
    _ ≤ ∑ p : (Fin n → Bool) × (Fin m → Bool),
          Complex.normSq (ψ.ofLp (appendBitsEquiv n m p)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun u _ ↦ ?_
          simpa only [appendBitsEquiv_apply] using Finset.single_le_sum
            (fun (z : Fin m → Bool) _ ↦ Complex.normSq_nonneg (ψ.ofLp (appendBits u z)))
            (Finset.mem_univ (vecToBits b))
    _ = ∑ w : Fin (n + m) → Bool, Complex.normSq (ψ.ofLp w) :=
          (appendBitsEquiv n m).sum_comp (fun w ↦ Complex.normSq (ψ.ofLp w))
    _ = ‖ψ‖ ^ 2 := hnorm

/-- Upper bound $\widehat{C}(\psi) \le 1$ for any normalized state $|\psi\rangle$. -/
theorem mod2Cost_le_one {n m : ℕ} (b : Fin m → ZMod 2)
    {ψ : QubitSpace (n + m)} (hψ : IsNormalizedState ψ) :
    mod2Cost b ψ ≤ 1 := by
  rw [mod2Cost_eq_one_sub_sum_normSq b hψ]
  linarith [Finset.sum_nonneg (s := Finset.univ)
    (fun (x : Fin n → ZMod 2) _ ↦ Complex.normSq_nonneg ⟪ketAppend x b, ψ⟫_ℂ)]

end CostFunction

/-! ### 2. Rotations ansatz $V(\theta)$ and explicit variational cost -/

section RotationsAnsatz

/-- Rotations ansatz $V(\theta) = \prod_{j=1}^n R_Y^j(\theta_j)$ on `QubitSpace n`. -/
noncomputable def rotationsAnsatz {n : ℕ} (θ : Fin n → ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.finRange n).foldr (fun j acc ↦ ryOp j (θ j) ∘ₗ acc) LinearMap.id

lemma rotationsAnsatz_def {n : ℕ} (θ : Fin n → ℝ) :
    rotationsAnsatz θ =
      (List.finRange n).foldr (fun j acc ↦ ryOp j (θ j) ∘ₗ acc) LinearMap.id := by rfl

/-- $V(\theta)$ preserves inner products on `QubitSpace n`. -/
theorem inner_rotationsAnsatz {n : ℕ} (θ : Fin n → ℝ) (φ ψ : QubitSpace n) :
    ⟪rotationsAnsatz θ φ, rotationsAnsatz θ ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hfold : ∀ (l : List (Fin n)) (a b : QubitSpace n),
      ⟪(l.foldr (fun j acc ↦ ryOp j (θ j) ∘ₗ acc) LinearMap.id) a,
        (l.foldr (fun j acc ↦ ryOp j (θ j) ∘ₗ acc) LinearMap.id) b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro l a b
    induction l with
    | nil => rfl
    | cons j t ih =>
      simp only [List.foldr_cons, LinearMap.comp_apply]
      rw [inner_ryOp, ih]
  rw [rotationsAnsatz_def]
  exact hfold (List.finRange n) φ ψ

/-- Computational basis amplitude $\alpha_x(\theta) = \prod_{j=1}^n
\cos(\theta_j/2)^{1 - x_j}\sin(\theta_j/2)^{x_j}$ of the Rotations ansatz. -/
noncomputable def rotationsAmplitude {n : ℕ} (x : Fin n → ZMod 2) (θ : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, if x j = 0 then Real.cos (θ j / 2) else Real.sin (θ j / 2)

lemma rotationsAmplitude_def {n : ℕ} (x : Fin n → ZMod 2) (θ : Fin n → ℝ) :
    rotationsAmplitude x θ =
      ∏ j : Fin n, if x j = 0 then Real.cos (θ j / 2) else Real.sin (θ j / 2) := by rfl

/-- Power-product form $\alpha_x(\theta) = \prod_{j=1}^n \cos(\theta_j/2)^{1 - x_j}
\sin(\theta_j/2)^{x_j}$. -/
theorem rotationsAmplitude_eq_pow {n : ℕ} (x : Fin n → ZMod 2) (θ : Fin n → ℝ) :
    rotationsAmplitude x θ =
      ∏ j : Fin n, Real.cos (θ j / 2) ^ (1 - (x j).val) * Real.sin (θ j / 2) ^ (x j).val := by
  rw [rotationsAmplitude_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (x j) with hxj | hxj
  · simp [hxj]
  · have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp [hxj, hv1]

private lemma rotationsAnsatz_fold_coord {n : ℕ} (θ : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) (w : Fin n → Bool) :
    ((l.foldr (fun j acc ↦ ryOp j (θ j) ∘ₗ acc) LinearMap.id) (ketF2 0)).ofLp w =
      ((∏ j ∈ l.toFinset, if w j then Real.sin (θ j / 2) else Real.cos (θ j / 2) : ℝ) : ℂ) *
        (if ∀ j ∉ l, w j = false then 1 else 0) := by
  classical
  induction l generalizing w with
  | nil =>
    simp only [List.foldr_nil, LinearMap.id_apply, ketF2_apply, List.toFinset_nil,
      Finset.prod_empty, Complex.ofReal_one, one_mul, List.not_mem_nil, not_false_eq_true,
      forall_true_left]
    by_cases hw : w = vecToBits 0
    · subst hw; simp
    · have hex : ¬∀ j : Fin n, w j = false := fun hall ↦ hw (by ext j; simp [hall j])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, ite_eq_right_iff.mpr fun h ↦ absurd h hex]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.foldr_cons, LinearMap.comp_apply, ryOp_apply, List.toFinset_cons]
    rw [Finset.prod_insert (List.mem_toFinset.not.mpr hl.1), Complex.ofReal_mul]
    have hprod_eq :
        (∏ j ∈ t.toFinset,
            if Function.update w a false j then Real.sin (θ j / 2) else Real.cos (θ j / 2)) =
          ∏ j ∈ t.toFinset, if w j then Real.sin (θ j / 2) else Real.cos (θ j / 2) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hja : j ≠ a := fun h ↦ hl.1 (h ▸ List.mem_toFinset.mp hj)
      simp [Function.update_of_ne hja]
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
      ite_eq_right_iff.mpr fun h ↦ absurd h hvanish, mul_zero, mul_zero, hprod_eq]
    have hite : (if ∀ j ∉ t, Function.update w a false j = false then (1 : ℂ) else 0) =
        if ∀ j ∉ a :: t, w j = false then 1 else 0 := by
      by_cases hcond : ∀ j ∉ a :: t, w j = false
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hcond) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hcond,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    rw [hite]
    cases hwa : w a <;> simp

/-- Action of $V(\theta)$ on $|0\rangle^{\otimes n}$:
$V(\theta)|0\rangle^{\otimes n} = \sum_{x \in \mathbb{F}_2^n} \alpha_x(\theta)|x\rangle$. -/
theorem rotationsAnsatz_ket_zero {n : ℕ} (θ : Fin n → ℝ) :
    rotationsAnsatz θ (ketF2 0) =
      ∑ x : Fin n → ZMod 2, (rotationsAmplitude x θ : ℂ) • ketF2 x := by
  rw [eq_sum_ketF2 (rotationsAnsatz θ (ketF2 0))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  rw [rotationsAnsatz_def, rotationsAnsatz_fold_coord θ (List.finRange n) (List.nodup_finRange n)]
  have hall : ∀ j ∉ List.finRange n, vecToBits x j = false :=
    fun j hj ↦ absurd (List.mem_finRange j) hj
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, mul_one]
  congr 1
  rw [rotationsAmplitude_def]
  have hfin : (List.finRange n).toFinset = Finset.univ := by ext j; simp
  rw [hfin]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rcases zmod_two_eq_zero_or_one (x j) with hxj | hxj <;> simp [hxj]

/-- Variational quantum state $|\psi(\theta)\rangle =
\mathcal{A}(V(\theta) \otimes I_m)|0\rangle^{\otimes(n+m)}$ prepared by the Rotations ansatz. -/
noncomputable def rotationsVariationalState {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (θ : Fin n → ℝ) : QubitSpace (n + m) :=
  matVecCircuit A (liftLeftOp (rotationsAnsatz θ) (ketAppend 0 0))

lemma rotationsVariationalState_def {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (θ : Fin n → ℝ) :
    rotationsVariationalState A θ =
      matVecCircuit A (liftLeftOp (rotationsAnsatz θ) (ketAppend 0 0)) := by rfl

/-- $|\psi(\theta)\rangle$ is normalized for every $\theta \in \mathbb{R}^n$. -/
theorem isNormalizedState_rotationsVariationalState {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (θ : Fin n → ℝ) :
    IsNormalizedState (rotationsVariationalState A θ) := by
  rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hinner : ⟪rotationsVariationalState A θ, rotationsVariationalState A θ⟫_ℂ = 1 := by
    rw [rotationsVariationalState_def, inner_matVecCircuit,
      inner_liftLeftOp (inner_rotationsAnsatz θ)]
    have h0 := (isNormalizedState_iff _).mp
      (isNormalizedState_ketAppend (0 : Fin n → ZMod 2) (0 : Fin m → ZMod 2))
    rw [inner_self_eq_norm_sq_to_K, h0]
    norm_num
  rw [hinner]
  norm_num

/-- Computational-basis expansion of the Rotations variational state:
$|\psi(\theta)\rangle = \sum_{x \in \mathbb{F}_2^n} \alpha_x(\theta)|x\rangle|Ax\rangle$. -/
theorem rotationsVariationalState_eq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (θ : Fin n → ℝ) :
    rotationsVariationalState A θ =
      ∑ x : Fin n → ZMod 2, (rotationsAmplitude x θ : ℂ) • ketAppend x (A.mulVec x) := by
  rw [rotationsVariationalState_def, liftLeftOp_ketAppend, rotationsAnsatz_ket_zero]
  have hcoord : ∀ x : Fin n → ZMod 2,
      (∑ y : Fin n → ZMod 2, (rotationsAmplitude y θ : ℂ) • ketF2 y).ofLp (vecToBits x) =
        (rotationsAmplitude x θ : ℂ) := by
    intro x
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : vecToBits x ≠ vecToBits y := by
        simpa only [vecEquivBits_apply] using (vecEquivBits n).injective.ne hyx.symm
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ x) hnot
  simp_rw [hcoord, map_sum, map_smul, matVecCircuit_ket_zero]

/-- Solution set $A^{-1}(b) = \{x \in \mathbb{F}_2^n \mid Ax = b\}$ of a binary linear system. -/
def solutionSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦ A.mulVec x = b

lemma solutionSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) :
    solutionSet A b = Finset.univ.filter fun x ↦ A.mulVec x = b := by rfl

@[simp]
lemma mem_solutionSet_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    x ∈ solutionSet A b ↔ A.mulVec x = b := by
  simp [solutionSet_def]

/-- Variational cost $\widehat{C}(\theta) = \widehat{C}(|\psi(\theta)\rangle)$ for the Rotations
ansatz. -/
noncomputable def rotationsCost {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (θ : Fin n → ℝ) : ℝ :=
  mod2Cost b (rotationsVariationalState A θ)

lemma rotationsCost_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (θ : Fin n → ℝ) :
    rotationsCost A b θ = mod2Cost b (rotationsVariationalState A θ) := by rfl

/-- Explicit cost formula for the Rotations ansatz:
$\widehat{C}(\theta) = 1 - \sum_{x \in A^{-1}(b)} \alpha_x(\theta)^2$. -/
theorem rotationsCost_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (θ : Fin n → ℝ) :
    rotationsCost A b θ = 1 - ∑ x ∈ solutionSet A b, rotationsAmplitude x θ ^ 2 := by
  rw [rotationsCost_def,
    mod2Cost_eq_one_sub_sum_normSq b (isNormalizedState_rotationsVariationalState A θ)]
  congr 1
  have hinner : ∀ x : Fin n → ZMod 2,
      ⟪ketAppend x b, rotationsVariationalState A θ⟫_ℂ =
        if A.mulVec x = b then (rotationsAmplitude x θ : ℂ) else 0 := by
    intro x
    rw [rotationsVariationalState_eq, inner_sum]
    simp_rw [inner_smul_right, inner_ketAppend_ketAppend]
    by_cases hxb : A.mulVec x = b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxb h, Finset.sum_eq_single x]
      · simp [hxb]
      · intro y _ hyx
        have hne : ¬(x = y ∧ b = A.mulVec y) := fun h ↦ hyx h.1.symm
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ x) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxb]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : ¬(x = y ∧ b = A.mulVec y) := by
        rintro ⟨rfl, rfl⟩
        exact hxb rfl
      simp [hne]
  have hterm : ∀ x : Fin n → ZMod 2,
      Complex.normSq ⟪ketAppend x b, rotationsVariationalState A θ⟫_ℂ =
        if A.mulVec x = b then rotationsAmplitude x θ ^ 2 else 0 := by
    intro x
    rw [hinner x]
    by_cases hxb : A.mulVec x = b
    · simp [hxb, Complex.normSq_ofReal, sq]
    · simp [hxb]
  simp_rw [hterm]
  rw [← Finset.sum_filter, ← solutionSet_def]

/-- Non-negativity $0 \le \widehat{C}(\theta)$ for all $\theta \in \mathbb{R}^n$. -/
theorem rotationsCost_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (θ : Fin n → ℝ) :
    0 ≤ rotationsCost A b θ := by
  rw [rotationsCost_def]
  exact mod2Cost_nonneg b (rotationsVariationalState A θ)

/-- Upper bound $\widehat{C}(\theta) \le 1$ for all $\theta \in \mathbb{R}^n$. -/
theorem rotationsCost_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (θ : Fin n → ℝ) :
    rotationsCost A b θ ≤ 1 := by
  rw [rotationsCost_def]
  exact mod2Cost_le_one b (isNormalizedState_rotationsVariationalState A θ)

end RotationsAnsatz

/-! ### 3. Brickwork variational ansatz -/

section BrickworkAnsatz

/-- Alternating $\mathrm{CZ}$ entangling layer of index `d` on `n` qubits: even `d` applies
$\mathrm{CZ}(2r, 2r + 1)$ for $2r + 1 < n$; odd `d` applies $\mathrm{CZ}(2r + 1, (2r + 2) \bmod n)$
for $2r + 1 < n$ (including the periodic wrap-around pair $(n - 1, 0)$ for even $n \ge 4$). -/
def brickworkCzLayer (n d : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.finRange n).foldr (fun i acc ↦
    if h : i.val % 2 = d % 2 ∧ i.val + 1 < n then
      czOp i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∘ₗ acc
    else if hwrap : d % 2 = 1 ∧ 2 ≤ n ∧ i.val % 2 = 1 ∧ i.val + 1 = n then
      czOp i ⟨0, by omega⟩ ∘ₗ acc
    else acc) LinearMap.id

lemma brickworkCzLayer_def (n d : ℕ) :
    brickworkCzLayer n d =
      (List.finRange n).foldr (fun i acc ↦
        if h : i.val % 2 = d % 2 ∧ i.val + 1 < n then
          czOp i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∘ₗ acc
        else if hwrap : d % 2 = 1 ∧ 2 ≤ n ∧ i.val % 2 = 1 ∧ i.val + 1 = n then
          czOp i ⟨0, by omega⟩ ∘ₗ acc
        else acc) LinearMap.id := by rfl

/-- `brickworkCzLayer` preserves inner products on `QubitSpace n`. -/
theorem inner_brickworkCzLayer (n d : ℕ) (φ ψ : QubitSpace n) :
    ⟪brickworkCzLayer n d φ, brickworkCzLayer n d ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hfold : ∀ (l : List (Fin n)) (a b : QubitSpace n),
      ⟪(l.foldr (fun i acc ↦
          if h : i.val % 2 = d % 2 ∧ i.val + 1 < n then
            czOp i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∘ₗ acc
          else if hwrap : d % 2 = 1 ∧ 2 ≤ n ∧ i.val % 2 = 1 ∧ i.val + 1 = n then
            czOp i ⟨0, by omega⟩ ∘ₗ acc
          else acc) LinearMap.id) a,
        (l.foldr (fun i acc ↦
          if h : i.val % 2 = d % 2 ∧ i.val + 1 < n then
            czOp i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∘ₗ acc
          else if hwrap : d % 2 = 1 ∧ 2 ≤ n ∧ i.val % 2 = 1 ∧ i.val + 1 = n then
            czOp i ⟨0, by omega⟩ ∘ₗ acc
          else acc) LinearMap.id) b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro l a b
    induction l with
    | nil => rfl
    | cons i t ih =>
      simp only [List.foldr_cons]
      split_ifs
      · simp only [LinearMap.comp_apply]; rw [inner_czOp, ih]
      · simp only [LinearMap.comp_apply]; rw [inner_czOp, ih]
      · exact ih
  rw [brickworkCzLayer_def]
  exact hfold (List.finRange n) φ ψ

/-- Depth-`depth` brickwork variational ansatz on `n` qubits: an initial per-qubit $R_Y$ rotation
layer `initParams : Fin n → ℝ` followed by `depth` alternating layers of `brickworkCzLayer` and
independent per-qubit $R_Y$ rotations `layerParams d : Fin n → ℝ` (total $(\mathrm{depth} + 1)n$
parameters). -/
noncomputable def brickworkAnsatz (n depth : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin depth → Fin n → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.finRange depth).foldl
    (fun acc d ↦ rotationsAnsatz (layerParams d) ∘ₗ brickworkCzLayer n d.val ∘ₗ acc)
    (rotationsAnsatz initParams)

lemma brickworkAnsatz_def (n depth : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin depth → Fin n → ℝ) :
    brickworkAnsatz n depth initParams layerParams =
      (List.finRange depth).foldl
        (fun acc d ↦ rotationsAnsatz (layerParams d) ∘ₗ brickworkCzLayer n d.val ∘ₗ acc)
        (rotationsAnsatz initParams) := by rfl

/-- At `depth = 0`, `brickworkAnsatz` reduces to `rotationsAnsatz initParams`. -/
@[simp]
theorem brickworkAnsatz_zero (n : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin 0 → Fin n → ℝ) :
    brickworkAnsatz n 0 initParams layerParams = rotationsAnsatz initParams := by
  simp [brickworkAnsatz_def]

/-- `brickworkAnsatz` preserves inner products on `QubitSpace n`. -/
theorem inner_brickworkAnsatz (n depth : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin depth → Fin n → ℝ) (φ ψ : QubitSpace n) :
    ⟪brickworkAnsatz n depth initParams layerParams φ,
      brickworkAnsatz n depth initParams layerParams ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hfold : ∀ (l : List (Fin depth)) (U : QubitSpace n →ₗ[ℂ] QubitSpace n),
      (∀ a b, ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ) →
      ∀ a b : QubitSpace n,
        ⟪(l.foldl (fun acc d ↦ rotationsAnsatz (layerParams d) ∘ₗ
            brickworkCzLayer n d.val ∘ₗ acc) U) a,
          (l.foldl (fun acc d ↦ rotationsAnsatz (layerParams d) ∘ₗ
            brickworkCzLayer n d.val ∘ₗ acc) U) b⟫_ℂ = ⟪a, b⟫_ℂ := by
    intro l U hU
    induction l generalizing U with
    | nil => exact hU
    | cons d t ih =>
      refine ih _ fun a b ↦ ?_
      simp only [LinearMap.comp_apply]
      rw [inner_rotationsAnsatz, inner_brickworkCzLayer, hU]
  rw [brickworkAnsatz_def]
  exact hfold (List.finRange depth) (rotationsAnsatz initParams)
    (inner_rotationsAnsatz initParams) φ ψ

/-- Full Mod2VQLS variational state prepared by the Brickwork ansatz and matrix-vector circuit
$\mathcal{A}$. -/
noncomputable def brickworkVariationalState {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (depth : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin depth → Fin n → ℝ) : QubitSpace (n + m) :=
  matVecCircuit A (liftLeftOp (brickworkAnsatz n depth initParams layerParams) (ketAppend 0 0))

lemma brickworkVariationalState_def {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (depth : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin depth → Fin n → ℝ) :
    brickworkVariationalState A depth initParams layerParams =
      matVecCircuit A
        (liftLeftOp (brickworkAnsatz n depth initParams layerParams) (ketAppend 0 0)) := by rfl

/-- `brickworkVariationalState` is a normalized quantum state for all parameter values. -/
theorem isNormalizedState_brickworkVariationalState {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (depth : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin depth → Fin n → ℝ) :
    IsNormalizedState (brickworkVariationalState A depth initParams layerParams) := by
  rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  have hinner :
      ⟪brickworkVariationalState A depth initParams layerParams,
        brickworkVariationalState A depth initParams layerParams⟫_ℂ = 1 := by
    rw [brickworkVariationalState_def, inner_matVecCircuit,
      inner_liftLeftOp (inner_brickworkAnsatz n depth initParams layerParams)]
    have h0 := (isNormalizedState_iff _).mp
      (isNormalizedState_ketAppend (0 : Fin n → ZMod 2) (0 : Fin m → ZMod 2))
    rw [inner_self_eq_norm_sq_to_K, h0]
    norm_num
  rw [hinner]
  norm_num

/-- Bounds $0 \le \widehat{C}(|\psi_{\mathrm{brick}}\rangle) \le 1$ for the Brickwork ansatz. -/
theorem brickworkCost_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (depth : ℕ) (initParams : Fin n → ℝ)
    (layerParams : Fin depth → Fin n → ℝ) :
    0 ≤ mod2Cost b (brickworkVariationalState A depth initParams layerParams) ∧
      mod2Cost b (brickworkVariationalState A depth initParams layerParams) ≤ 1 :=
  ⟨mod2Cost_nonneg b _,
   mod2Cost_le_one b (isNormalizedState_brickworkVariationalState A depth initParams layerParams)⟩

end BrickworkAnsatz

end Papers.arxiv_2311_12771
