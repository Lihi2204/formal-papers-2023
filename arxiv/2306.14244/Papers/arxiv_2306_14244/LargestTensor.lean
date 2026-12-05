module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14244.InclusionExclusion

/-!
# Largest H-Eigenvalues and Spectral Radii of Principal Subtensors

Formalizes Section 4.1 (Theorems 4.1–4.2, Corollary 4.1, and Examples 4.1–4.4, lines 494–727 of
`main.tex`) from Hongying Lin, Lu Zheng, and Bo Zhou, *Largest and
Least H-Eigenvalues of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`).

## Main declarations

- **Theorem 4.1 (`\label{bound-1}`)**: `maxHEigenvalue_principalSubtensor_bounds_of_even`,
  `maxHEigenvalue_principalSubtensor_bounds_of_isNonneg`,
  `maxHEigenvalue_principalSubtensor_bounds`.
- **Examples 4.1 & 4.2**: `example41Tensor`, `example41Tensor_apply`, `isSymmetric_example41Tensor`,
  `isZeroDiagonal_example41Tensor`, `interlacingRemainder_example41Tensor`,
  `example41Tensor_principalSubtensor_bounds`, `example42Tensor`, `example42Tensor_apply`,
  `isSymmetric_example42Tensor`, `isZeroDiagonal_example42Tensor`,
  `interlacingRemainder_example42Tensor`, `example42Tensor_lowerBound_expr`.
- **Theorem 4.2 (`\label{bound-10}`) & Example 4.3**: `spectralRadius_principalSubtensor_bounds`,
  `example43Tensor`, `example43Tensor_apply`, `isSymmetric_example43Tensor`,
  `isNonneg_example43Tensor`, `isZeroDiagonal_example43Tensor`,
  `interlacingRemainder_example43Tensor`, `example43Tensor_principalSubtensor_bounds`.
- **Corollary 4.1 (`\label{bound-1+}`) & Example 4.4 (`\eqref{eq22-6-14}`)**:
  `spectralRadius_principalSubtensor_lt_of_isWeaklyIrreducible`,
  `spectralRadius_and_isEigenvector_uniformVec_of_rowSum_eq`,
  `spectralRadius_principalSubtensor_bounds_of_rowSum_eq`, `example44Tensor`,
  `example44Tensor_apply`, `isSymmetric_example44Tensor`, `isNonneg_example44Tensor`,
  `isZeroDiagonal_example44Tensor`, `isWeaklyIrreducible_example44Tensor`, `rowSum_example44Tensor`,
  `spectralRadius_example44Tensor`, `spectralRadius_principalSubtensor_example44Tensor`,
  `rowSum_lowerBound_example44Tensor`.

## Source correspondence

- `main.tex` lines 494–585 (`\label{bound-1}`), lines 587–625
  (Examples 4.1–4.2), lines 630–677 (`\label{bound-10}`, Example 4.3), and lines 682–727
  (`\label{bound-1+}`, Example 4.4, `\eqref{eq22-6-14}`).

## Formalization notes

- **Theorem 4.1 (`\label{bound-1}`, lines 494–501, `arXiv:2306.14244v1`)**: When `k` is odd and `𝒯`
  is nonnegative, `(-x)^{[k-1]} = x^{[k-1]}` implies that negating a unit nonnegative eigenvector
  `x` for `λ_max(𝒯)` yields another unit H-eigenvector `-x` for `λ_max(𝒯)` with
  `𝒯(-x)^k = -λ_max(𝒯)`. The steps `𝒯 x^k = λ_max(𝒯)` (line 564) and `λ_max(𝒯_I) ≥ 𝒯_I x^k` via
  Lemma 2.2 (`\label{RQ}`, line 561) require `x ∈ Hypermatrix.unitSphereNonneg k V` (stated
  explicitly in Theorem 4.2, line 632), whereas for even `k` any `x ∈ lpNormSphere k V` suffices.
  Also, Example 4.2 (lines 607–625) evaluates the remainder on an odd-order (`k = 3`) tensor with
  negative entry `t_{123} = -1/12`, where the algebraic remainder identity holds unconditionally.
- **Example 4.3 (line 672, `arXiv:2306.14244v1`)**: Line 672 writes `t_{331} x_3^2 x_1` where
  `t_{331} = 0` and `t_{332} = 1/18`; line 673 substitutes `1/18 * 0.5866^2 * 0.84`, matching
  `t_{332} x_3^2 x_2` (`x 2 ^ 2 * x 1` in `0`-indexed `Fin 3`).
-/

public section

namespace Papers.arxiv_2306_14244

open scoped Finset

/-! ### Section 1: Principal subtensor bounds for `maxHEigenvalue` (Theorem 4.1) -/

section Theorem41

variable {k : ℕ} {V : Type*}

private lemma eval_extendByZero_eq [Fintype V] (A : Hypermatrix k V ℝ) (I : Finset V)
    (y : I → ℝ) : A.eval (extendByZero I y) = (principalSubtensor A I).eval y := by
  have hsub := Hypermatrix.eval_sub A (zeroOutside A I) (extendByZero I y)
  rw [eval_sub_zeroOutside_extendByZero, eval_zeroOutside_extendByZero] at hsub; linarith

/-- Lower and upper interlacing bounds on `maxHEigenvalue (principalSubtensor A I)` for a
zero-diagonal symmetric tensor `A` of even order `k ≥ 2` and any unit H-eigenvector
`x ∈ lpNormSphere k V` associated with `maxHEigenvalue A`. -/
theorem maxHEigenvalue_principalSubtensor_bounds_of_even [Fintype V] [DecidableEq V]
    (hk_even : Even k) (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A)
    (hSym : A.IsSymmetric) {x : V → ℝ} (hx_sph : x ∈ lpNormSphere k V)
    (hx_eig : A.IsEigenvector (maxHEigenvalue A) x) {I : Finset V} (hI : I.Nonempty) :
    maxHEigenvalue A * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) -
        interlacingRemainder A I x ≤ maxHEigenvalue (principalSubtensor A I) ∧
      maxHEigenvalue (principalSubtensor A I) ≤ maxHEigenvalue A := by
  have : Nonempty I := hI.to_subtype
  have : Nonempty V := ⟨hI.choose⟩
  refine ⟨?_, ?_⟩
  · have hx_lp : x ∈ Hypermatrix.lpUnitSphere k V :=
      (lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even) ▸ hx_sph
    have heval := eval_zeroOutside_eq_of_isEigenvector hk hSym hx_eig
      (Hypermatrix.mem_lpUnitSphere_iff.mp hx_lp) I
    have hle : (zeroOutside A I).eval x ≤ maxHEigenvalue (zeroOutside A I) :=
      (isGreatest_eval_lpNormSphere hk_even hk (isSymmetric_zeroOutside hSym I)).2 ⟨x, hx_sph, rfl⟩
    rw [maxHEigenvalue_principalSubtensor_eq_zeroOutside hk hZero hSym (Or.inl hk_even) hI]
    linarith
  · obtain ⟨y, hy_sph, _, hy_eq⟩ :=
      exists_max_isEigenvector hk_even hk (isSymmetric_principalSubtensor hSym I)
    have hy_lp : y ∈ Hypermatrix.lpUnitSphere k I :=
      (lpNormSphere_eq_lpUnitSphere_of_even (V := I) hk_even) ▸ hy_sph
    have hz_sph : extendByZero I y ∈ lpNormSphere k V :=
      (lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even).symm ▸
        extendByZero_mem_lpUnitSphere (by omega) hy_lp
    calc maxHEigenvalue (principalSubtensor A I)
        = (principalSubtensor A I).eval y := hy_eq.symm
      _ = A.eval (extendByZero I y) := (eval_extendByZero_eq A I y).symm
      _ ≤ maxHEigenvalue A :=
          (isGreatest_eval_lpNormSphere hk_even hk hSym).2 ⟨extendByZero I y, hz_sph, rfl⟩

/-- Lower and upper interlacing bounds on `maxHEigenvalue (principalSubtensor A I)` for a
zero-diagonal symmetric nonnegative tensor `A` of order `k ≥ 2` and any unit nonnegative
H-eigenvector `x ∈ Hypermatrix.unitSphereNonneg k V` associated with `maxHEigenvalue A`. -/
theorem maxHEigenvalue_principalSubtensor_bounds_of_isNonneg [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric)
    (hNonneg : A.IsNonneg) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : A.IsEigenvector (maxHEigenvalue A) x) {I : Finset V} (hI : I.Nonempty) :
    maxHEigenvalue A * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) -
        interlacingRemainder A I x ≤ maxHEigenvalue (principalSubtensor A I) ∧
      maxHEigenvalue (principalSubtensor A I) ≤ maxHEigenvalue A := by
  have : Nonempty I := hI.to_subtype
  have : Nonempty V := ⟨hI.choose⟩
  refine ⟨?_, ?_⟩
  · have heval := eval_zeroOutside_eq_of_isEigenvector hk hSym hx_eig hx_sph.2 I
    have hle : (zeroOutside A I).eval x ≤ maxHEigenvalue (zeroOutside A I) :=
      (isGreatest_eval_unitSphereNonneg_maxHEigenvalue hk (isSymmetric_zeroOutside hSym I)
        (isNonneg_zeroOutside hNonneg I)).2 ⟨x, hx_sph, rfl⟩
    rw [maxHEigenvalue_principalSubtensor_eq_zeroOutside hk hZero hSym (Or.inr hNonneg) hI]
    linarith
  · obtain ⟨⟨y, hy_sph, hy_eq⟩, _⟩ := isGreatest_eval_unitSphereNonneg_maxHEigenvalue hk
      (isSymmetric_principalSubtensor hSym I) (isNonneg_principalSubtensor hNonneg I)
    have hz_sph := extendByZero_mem_unitSphereNonneg (by omega) hy_sph
    calc maxHEigenvalue (principalSubtensor A I)
        = (principalSubtensor A I).eval y := hy_eq.symm
      _ = A.eval (extendByZero I y) := (eval_extendByZero_eq A I y).symm
      _ ≤ maxHEigenvalue A := (isGreatest_eval_unitSphereNonneg_maxHEigenvalue hk hSym hNonneg).2
          ⟨extendByZero I y, hz_sph, rfl⟩

/-- Unified lower and upper interlacing bounds on `maxHEigenvalue (principalSubtensor A I)` for a
zero-diagonal symmetric tensor `A` (`2 ≤ k`) that is either of even order with
`x ∈ lpNormSphere k V` or entrywise nonnegative with `x ∈ Hypermatrix.unitSphereNonneg k V`. -/
theorem maxHEigenvalue_principalSubtensor_bounds [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric)
    {x : V → ℝ}
    (hCond : (Even k ∧ x ∈ lpNormSphere k V) ∨
      (A.IsNonneg ∧ x ∈ Hypermatrix.unitSphereNonneg k V))
    (hx_eig : A.IsEigenvector (maxHEigenvalue A) x) {I : Finset V} (hI : I.Nonempty) :
    maxHEigenvalue A * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) -
        interlacingRemainder A I x ≤ maxHEigenvalue (principalSubtensor A I) ∧
      maxHEigenvalue (principalSubtensor A I) ≤ maxHEigenvalue A := by
  rcases hCond with ⟨hk_even, hx_sph⟩ | ⟨hNonneg, hx_sph⟩
  · exact maxHEigenvalue_principalSubtensor_bounds_of_even hk_even hk hZero hSym hx_sph hx_eig hI
  · exact maxHEigenvalue_principalSubtensor_bounds_of_isNonneg hk hZero hSym hNonneg hx_sph hx_eig
      hI

end Theorem41

/-! ### Section 2: Concrete symmetric tensors and remainder reductions (Examples 4.1 and 4.2) -/

section Examples41And42

private lemma card_filter_comp_perm {k : ℕ} {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm (Fin k)) (m : Fin k → V) (v : V) :
    #(Finset.univ.filter (fun j : Fin k ↦ m (σ j) = v)) =
      #(Finset.univ.filter (fun j : Fin k ↦ m j = v)) :=
  Finset.card_bij (fun j _ ↦ σ j)
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)

private lemma tuple3_eta {V : Type*} (idx : Fin 3 → V) : idx = ![idx 0, idx 1, idx 2] :=
  funext fun j ↦ by fin_cases j <;> rfl
private lemma tuple4_eta {V : Type*} (idx : Fin 4 → V) : idx = ![idx 0, idx 1, idx 2, idx 3] :=
  funext fun j ↦ by fin_cases j <;> rfl
private lemma forall_fin3_vec {n : ℕ} {P : (Fin 3 → Fin n) → Prop}
    (h : ∀ a b c : Fin n, P ![a, b, c]) (idx : Fin 3 → Fin n) : P idx := by
  rw [tuple3_eta idx]; exact h (idx 0) (idx 1) (idx 2)
private lemma forall_fin4_vec {n : ℕ} {P : (Fin 4 → Fin n) → Prop}
    (h : ∀ a b c d : Fin n, P ![a, b, c, d]) (idx : Fin 4 → Fin n) : P idx := by
  rw [tuple4_eta idx]; exact h (idx 0) (idx 1) (idx 2) (idx 3)

private lemma sliceSum_eq_zero_of_forall {k : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix k V ℝ} {I : Finset V} {t : ℕ} (x : V → ℝ)
    (h0 : ∀ idx : Fin k → V, (∀ r : Fin k, r.1 < t → idx r ∉ I) → A idx = 0) :
    sliceSum A I t x = 0 := by
  classical
  rw [sliceSum_apply]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  by_cases h : ∀ r : Fin k, r.1 < t → idx r ∉ I
  · rw [ite_eq_left h, h0 idx h, zero_mul]
  · exact ite_eq_right h

private lemma sliceSum_eq_single_of_forall {k : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix k V ℝ} {I : Finset V} {t : ℕ} (x : V → ℝ) (m₀ : Fin k → V)
    (hm₀ : ∀ r : Fin k, r.1 < t → m₀ r ∉ I)
    (h0 : ∀ idx : Fin k → V, (∀ r : Fin k, r.1 < t → idx r ∉ I) → idx ≠ m₀ → A idx = 0) :
    sliceSum A I t x = A m₀ * ∏ j : Fin k, x (m₀ j) := by
  classical
  rw [sliceSum_apply, Finset.sum_eq_single m₀]
  · exact ite_eq_left hm₀
  · intro idx _ hne
    by_cases h : ∀ r : Fin k, r.1 < t → idx r ∉ I
    · rw [ite_eq_left h, h0 idx h hne, zero_mul]
    · exact ite_eq_right h
  · exact fun h ↦ absurd (Finset.mem_univ m₀) h

private lemma interlacingRemainder_three_intDiv {n : ℕ} {f : (Fin 3 → Fin n) → ℤ} {d : ℝ}
    {I : Finset (Fin n)} (x : Fin n → ℝ) (a b : Fin n) (ha : a ∉ I)
    (h2 : ∀ u v w : Fin n, u ∉ I → v ∉ I → ![u, v, w] ≠ ![a, a, b] → f ![u, v, w] = 0)
    (h3 : ∀ u v w : Fin n, u ∉ I → v ∉ I → w ∉ I → f ![u, v, w] = 0) :
    interlacingRemainder (fun m ↦ (f m : ℝ) / d) I x =
      -3 * ((f ![a, a, b] : ℝ) / d) * x a ^ 2 * x b := by
  have hm₀ : ∀ r : Fin 3, r.1 < 2 → (![a, a, b] : Fin 3 → Fin n) r ∉ I := fun r hr ↦ by
    fin_cases r; exacts [ha, ha, absurd hr (by decide)]
  have hs2 := sliceSum_eq_single_of_forall (A := fun m ↦ (f m : ℝ) / d) (I := I) (t := 2)
    x ![a, a, b] hm₀ (forall_fin3_vec fun u v w h hne ↦ by
      rw [h2 u v w (h 0 (by decide)) (h 1 (by decide)) hne, Int.cast_zero, zero_div])
  have hs3 := sliceSum_eq_zero_of_forall (A := fun m ↦ (f m : ℝ) / d) (I := I) (t := 3) x
    (forall_fin3_vec fun u v w h ↦ by
      rw [h3 u v w (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)), Int.cast_zero, zero_div])
  have hprod : (∏ j : Fin 3, x (![a, a, b] j)) = x a ^ 2 * x b := by
    rw [Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  rw [interlacingRemainder_def, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hs2, hs3, hprod, hc32]; ring

private def example41Int (m : Fin 4 → Fin 3) : ℤ :=
  let c (v : Fin 3) : ℕ := #(Finset.univ.filter (fun j : Fin 4 ↦ m j = v))
  if c 0 = 2 ∧ c 1 = 2 then -2 else if c 0 = 1 ∧ c 1 = 3 then 1
  else if c 1 = 3 ∧ c 2 = 1 then 2 else 0

/-- Symmetric zero-diagonal order-`4` tensor on `Fin 3` taking value `-1` on permutations of
`(0, 0, 1, 1)`, `1 / 2` on permutations of `(0, 1, 1, 1)`, `1` on permutations of `(2, 1, 1, 1)`,
and `0` otherwise. -/
noncomputable def example41Tensor : Hypermatrix 4 (Fin 3) ℝ := fun m ↦ (example41Int m : ℝ) / 2

/-- Explicit entry formula for `example41Tensor`. -/
theorem example41Tensor_apply (m : Fin 4 → Fin 3) :
    example41Tensor m =
      let c (v : Fin 3) : ℕ := #(Finset.univ.filter (fun j : Fin 4 ↦ m j = v))
      if c 0 = 2 ∧ c 1 = 2 then -1 else if c 0 = 1 ∧ c 1 = 3 then 1 / 2
      else if c 1 = 3 ∧ c 2 = 1 then 1 else 0 := by
  change (example41Int m : ℝ) / 2 = _; dsimp only [example41Int]; split_ifs <;> norm_num

/-- `example41Tensor` is symmetric under all index permutations of `Fin 4`. -/
theorem isSymmetric_example41Tensor : example41Tensor.IsSymmetric := fun σ m ↦ by
  rw [example41Tensor_apply, example41Tensor_apply]
  simp only [Function.comp_apply, card_filter_comp_perm]

/-- `example41Tensor` has zero main diagonal. -/
theorem isZeroDiagonal_example41Tensor : IsZeroDiagonal example41Tensor := by
  rw [isZeroDiagonal_iff]
  have hint : ∀ i : Fin 3, example41Int (fun _ ↦ i) = 0 := by decide
  exact fun i ↦ by change (example41Int _ : ℝ) / 2 = 0; rw [hint i, Int.cast_zero, zero_div]

/-- For `I = {1, 2}` on `Fin 3`, the interlacing remainder of `example41Tensor` reduces to the
single `j = 1` term `(-1)^1 * (Nat.choose 4 2) * example41Tensor ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2`
(equal to `6 * x 0 ^ 2 * x 1 ^ 2`). -/
theorem interlacingRemainder_example41Tensor (x : Fin 3 → ℝ) :
    interlacingRemainder example41Tensor ({1, 2} : Finset (Fin 3)) x =
      (-1 : ℝ) ^ 1 * (Nat.choose 4 2 : ℝ) * example41Tensor ![0, 0, 1, 1] * x 0 ^ 2 * x 1 ^ 2 ∧
    interlacingRemainder example41Tensor ({1, 2} : Finset (Fin 3)) x =
      6 * x 0 ^ 2 * x 1 ^ 2 := by
  have h2 : ∀ a b c d : Fin 3, a ∉ ({1, 2} : Finset (Fin 3)) → b ∉ ({1, 2} : Finset (Fin 3)) →
      ![a, b, c, d] ≠ ![0, 0, 1, 1] → example41Int ![a, b, c, d] = 0 := by decide
  have h3 : ∀ a b c d : Fin 3, a ∉ ({1, 2} : Finset (Fin 3)) → b ∉ ({1, 2} : Finset (Fin 3)) →
      c ∉ ({1, 2} : Finset (Fin 3)) → example41Int ![a, b, c, d] = 0 := by decide
  have hs2 := sliceSum_eq_single_of_forall (A := example41Tensor) (I := {1, 2}) (t := 2) x
    ![0, 0, 1, 1] (by decide) (forall_fin4_vec fun a b c d h hne ↦ by
      change (example41Int _ : ℝ) / 2 = 0
      rw [h2 a b c d (h 0 (by decide)) (h 1 (by decide)) hne, Int.cast_zero, zero_div])
  have hs_ge3 (t : ℕ) (ht : 3 ≤ t) :
      sliceSum example41Tensor ({1, 2} : Finset (Fin 3)) t x = 0 :=
    sliceSum_eq_zero_of_forall x (forall_fin4_vec fun a b c d h ↦ by
      change (example41Int _ : ℝ) / 2 = 0
      rw [h3 a b c d (h 0 (by omega)) (h 1 (by omega)) (h 2 (by omega)), Int.cast_zero, zero_div])
  have hev : example41Tensor ![0, 0, 1, 1] = -1 := by
    change (example41Int ![0, 0, 1, 1] : ℝ) / 2 = -1
    rw [show example41Int ![0, 0, 1, 1] = -2 by decide]; norm_num
  have hprod : (∏ j : Fin 4, x (![0, 0, 1, 1] j)) = x 0 ^ 2 * x 1 ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  have hc42 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  have hrem : interlacingRemainder example41Tensor ({1, 2} : Finset (Fin 3)) x =
      (-1 : ℝ) ^ 1 * (Nat.choose 4 2 : ℝ) * example41Tensor ![0, 0, 1, 1] *
        x 0 ^ 2 * x 1 ^ 2 := by
    rw [interlacingRemainder_def, show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    rw [hs2, hs_ge3 3 (by decide), hs_ge3 4 (by decide), hprod]; ring
  exact ⟨hrem, by rw [hrem, hc42, hev]; ring⟩

/-- Explicit subtensor bounds for `example41Tensor` on `I = {1, 2}` for any unit H-eigenvector
`x ∈ lpNormSphere 4 (Fin 3)` corresponding to `maxHEigenvalue example41Tensor`. -/
theorem example41Tensor_principalSubtensor_bounds {x : Fin 3 → ℝ}
    (hx_sph : x ∈ lpNormSphere 4 (Fin 3))
    (hx_eig : example41Tensor.IsEigenvector (maxHEigenvalue example41Tensor) x) :
    maxHEigenvalue example41Tensor * (1 - 4 * x 0 ^ 4) - 6 * x 0 ^ 2 * x 1 ^ 2 ≤
        maxHEigenvalue (principalSubtensor example41Tensor ({1, 2} : Finset (Fin 3))) ∧
      maxHEigenvalue (principalSubtensor example41Tensor ({1, 2} : Finset (Fin 3))) ≤
        maxHEigenvalue example41Tensor := by
  have hb := maxHEigenvalue_principalSubtensor_bounds_of_even (by decide : Even 4)
    (by decide : 2 ≤ 4) isZeroDiagonal_example41Tensor isSymmetric_example41Tensor hx_sph hx_eig
    (by decide : ({1, 2} : Finset (Fin 3)).Nonempty)
  rw [show Finset.univ \ ({1, 2} : Finset (Fin 3)) = {0} by decide, Finset.sum_singleton,
    (interlacingRemainder_example41Tensor x).2, show ((4 : ℕ) : ℝ) = 4 by norm_num] at hb
  exact hb

private def example42Int (m : Fin 3 → Fin 5) : ℤ :=
  let c (v : Fin 5) : ℕ := #(Finset.univ.filter (fun j : Fin 3 ↦ m j = v))
  if c 0 = 2 ∧ c 1 = 1 then 12
  else if (c 0 = 1 ∧ c 1 = 2) ∨ (c 1 = 2 ∧ c 2 = 1) then 3
  else if (c 0 = 2 ∧ c 2 = 1) ∨ (c 3 = 2 ∧ c 4 = 1) then 6
  else if c 1 = 1 ∧ c 2 = 2 then 2 else if c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 then -3 else 0

/-- Symmetric zero-diagonal order-`3` tensor on `Fin 5` taking value `1 / 3` on permutations of
`(0, 0, 1)`, `1 / 12` on permutations of `(0, 1, 1)` and `(1, 1, 2)`, `1 / 6` on permutations of
`(0, 0, 2)` and `(3, 3, 4)`, `1 / 18` on permutations of `(1, 2, 2)`, `-1 / 12` on permutations of
`(0, 1, 2)`, and `0` otherwise. -/
noncomputable def example42Tensor : Hypermatrix 3 (Fin 5) ℝ := fun m ↦ (example42Int m : ℝ) / 36

/-- Explicit entry formula for `example42Tensor`. -/
theorem example42Tensor_apply (m : Fin 3 → Fin 5) :
    example42Tensor m =
      let c (v : Fin 5) : ℕ := #(Finset.univ.filter (fun j : Fin 3 ↦ m j = v))
      if c 0 = 2 ∧ c 1 = 1 then 1 / 3
      else if (c 0 = 1 ∧ c 1 = 2) ∨ (c 1 = 2 ∧ c 2 = 1) then 1 / 12
      else if (c 0 = 2 ∧ c 2 = 1) ∨ (c 3 = 2 ∧ c 4 = 1) then 1 / 6
      else if c 1 = 1 ∧ c 2 = 2 then 1 / 18
      else if c 0 = 1 ∧ c 1 = 1 ∧ c 2 = 1 then -1 / 12 else 0 := by
  change (example42Int m : ℝ) / 36 = _; dsimp only [example42Int]; split_ifs <;> norm_num

/-- `example42Tensor` is symmetric under all index permutations of `Fin 3`. -/
theorem isSymmetric_example42Tensor : example42Tensor.IsSymmetric := fun σ m ↦ by
  rw [example42Tensor_apply, example42Tensor_apply]
  simp only [Function.comp_apply, card_filter_comp_perm]

/-- `example42Tensor` has zero main diagonal. -/
theorem isZeroDiagonal_example42Tensor : IsZeroDiagonal example42Tensor := by
  rw [isZeroDiagonal_iff]
  have hint : ∀ i : Fin 5, example42Int (fun _ ↦ i) = 0 := by decide
  exact fun i ↦ by change (example42Int _ : ℝ) / 36 = 0; rw [hint i, Int.cast_zero, zero_div]

/-- For `I = {0, 1, 3}` on `Fin 5` (`Finset.univ \ I = {2, 4}`), the interlacing remainder of
`example42Tensor` equals `-3 * (1 / 18) * x 2 ^ 2 * x 1` for every `x : Fin 5 → ℝ`. -/
theorem interlacingRemainder_example42Tensor (x : Fin 5 → ℝ) :
    interlacingRemainder example42Tensor ({0, 1, 3} : Finset (Fin 5)) x =
      -3 * (1 / 18 : ℝ) * x 2 ^ 2 * x 1 := by
  have h := interlacingRemainder_three_intDiv (f := example42Int) (d := 36)
    (I := ({0, 1, 3} : Finset (Fin 5))) x 2 1 (by decide) (by decide) (by decide)
  change interlacingRemainder (fun m ↦ (example42Int m : ℝ) / 36) _ x = _
  rw [h, show example42Int ![2, 2, 1] = 2 by decide]; norm_num

/-- Algebraic reduction of the lower-bound expression of `example42Tensor` on `I = {0, 1, 3}` for
any `x : Fin 5 → ℝ` (and its specialization when `x 4 = 0`). -/
theorem example42Tensor_lowerBound_expr (x : Fin 5 → ℝ) :
    maxHEigenvalue example42Tensor *
        (1 - (3 : ℝ) * ∑ i ∈ Finset.univ \ ({0, 1, 3} : Finset (Fin 5)), x i ^ 3) -
      interlacingRemainder example42Tensor ({0, 1, 3} : Finset (Fin 5)) x =
      maxHEigenvalue example42Tensor * (1 - 3 * (x 2 ^ 3 + x 4 ^ 3)) -
        (-1 : ℝ) ^ 1 * (Nat.choose 3 2 : ℝ) * example42Tensor ![2, 2, 1] * x 2 ^ 2 * x 1 ∧
    (x 4 = 0 →
      maxHEigenvalue example42Tensor *
          (1 - (3 : ℝ) * ∑ i ∈ Finset.univ \ ({0, 1, 3} : Finset (Fin 5)), x i ^ 3) -
        interlacingRemainder example42Tensor ({0, 1, 3} : Finset (Fin 5)) x =
        maxHEigenvalue example42Tensor * (1 - 3 * x 2 ^ 3) +
          3 * (1 / 18 : ℝ) * x 2 ^ 2 * x 1) := by
  have hev : example42Tensor ![2, 2, 1] = 1 / 18 := by
    change (example42Int ![2, 2, 1] : ℝ) / 36 = 1 / 18
    rw [show example42Int ![2, 2, 1] = 2 by decide]; norm_num
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by exact_mod_cast (by decide : Nat.choose 3 2 = 3)
  rw [show Finset.univ \ ({0, 1, 3} : Finset (Fin 5)) = {2, 4} by decide,
    Finset.sum_pair (by decide : (2 : Fin 5) ≠ 4), interlacingRemainder_example42Tensor, hev, hc32]
  exact ⟨by ring, fun hx4 ↦ by rw [hx4]; ring⟩

end Examples41And42

/-! ### Section 3: Spectral radius bounds for nonnegative subtensors (Theorem 4.2 & Example 4.3) -/

section Theorem42AndExample43

variable {k : ℕ} {V : Type*}

/-- Lower and upper bounds on `(principalSubtensor A I).spectralRadius` for a symmetric,
nonnegative, zero-diagonal tensor `A` (`2 ≤ k`), a unit nonnegative H-eigenvector
`x ∈ Hypermatrix.unitSphereNonneg k V` associated with `maxHEigenvalue A`, and a nonempty index
subset `I : Finset V` with `∑ i ∈ I, x i ^ k ≠ 0`. -/
theorem spectralRadius_principalSubtensor_bounds [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric)
    (hNonneg : A.IsNonneg) {x : V → ℝ} (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V)
    (hx_eig : A.IsEigenvector (maxHEigenvalue A) x) {I : Finset V} (hI : I.Nonempty)
    (hsum_ne : ∑ i ∈ I, x i ^ k ≠ 0) :
    (maxHEigenvalue A * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) -
        interlacingRemainder A I x) / (∑ i ∈ I, x i ^ k) ≤
        (principalSubtensor A I).spectralRadius ∧
      (principalSubtensor A I).spectralRadius ≤ A.spectralRadius := by
  have : Nonempty I := hI.to_subtype
  have : Nonempty V := ⟨hI.choose⟩
  have hSymP := isSymmetric_principalSubtensor hSym I
  have hNonnegP := isNonneg_principalSubtensor hNonneg I
  refine ⟨?_, ?_⟩
  · have hsum_pos : 0 < ∑ i ∈ I, x i ^ k :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx_sph.1 i) k) hsum_ne.symm
    have hy_nn : restrictVec I x ∈ Hypermatrix.nonnegOrthant I := fun i ↦ by
      rw [restrictVec_apply]; exact hx_sph.1 i.1
    have hray := Hypermatrix.eval_le_spectralRadius_mul_sum_pow hk hSymP hNonnegP hy_nn
    have hsum_coe : (∑ i : I, (restrictVec I x i) ^ k) = ∑ i ∈ I, x i ^ k := by
      simpa [restrictVec_apply] using Finset.sum_coe_sort I (fun v ↦ x v ^ k)
    rw [hsum_coe, ← eval_zeroOutside_eq_eval_principalSubtensor,
      eval_zeroOutside_eq_of_isEigenvector hk hSym hx_eig hx_sph.2 I] at hray
    exact (div_le_iff₀ hsum_pos).mpr hray
  · have hhi := (maxHEigenvalue_principalSubtensor_bounds_of_isNonneg hk hZero hSym hNonneg
      hx_sph hx_eig hI).2
    rwa [maxHEigenvalue_eq_spectralRadius_of_isNonneg hk hNonnegP,
      maxHEigenvalue_eq_spectralRadius_of_isNonneg hk hNonneg] at hhi

private def example43Int (m : Fin 3 → Fin 3) : ℤ :=
  let c (v : Fin 3) : ℕ := #(Finset.univ.filter (fun j : Fin 3 ↦ m j = v))
  if c 0 = 2 ∧ c 1 = 1 then 12
  else if (c 0 = 1 ∧ c 1 = 2) ∨ (c 1 = 2 ∧ c 2 = 1) then 3
  else if c 0 = 2 ∧ c 2 = 1 then 6 else if c 1 = 1 ∧ c 2 = 2 then 2 else 0

/-- Symmetric nonnegative zero-diagonal order-`3` tensor on `Fin 3` taking value `1 / 3` on
permutations of `(0, 0, 1)`, `1 / 12` on permutations of `(0, 1, 1)` and `(1, 1, 2)`, `1 / 6` on
permutations of `(0, 0, 2)`, `1 / 18` on permutations of `(1, 2, 2)`, and `0` otherwise. -/
noncomputable def example43Tensor : Hypermatrix 3 (Fin 3) ℝ := fun m ↦ (example43Int m : ℝ) / 36

/-- Explicit entry formula for `example43Tensor`. -/
theorem example43Tensor_apply (m : Fin 3 → Fin 3) :
    example43Tensor m =
      let c (v : Fin 3) : ℕ := #(Finset.univ.filter (fun j : Fin 3 ↦ m j = v))
      if c 0 = 2 ∧ c 1 = 1 then 1 / 3
      else if (c 0 = 1 ∧ c 1 = 2) ∨ (c 1 = 2 ∧ c 2 = 1) then 1 / 12
      else if c 0 = 2 ∧ c 2 = 1 then 1 / 6 else if c 1 = 1 ∧ c 2 = 2 then 1 / 18 else 0 := by
  change (example43Int m : ℝ) / 36 = _; dsimp only [example43Int]; split_ifs <;> norm_num

/-- `example43Tensor` is symmetric under all index permutations of `Fin 3`. -/
theorem isSymmetric_example43Tensor : example43Tensor.IsSymmetric := fun σ m ↦ by
  rw [example43Tensor_apply, example43Tensor_apply]
  simp only [Function.comp_apply, card_filter_comp_perm]

/-- `example43Tensor` is entrywise nonnegative. -/
theorem isNonneg_example43Tensor : example43Tensor.IsNonneg :=
  forall_fin3_vec fun a b c ↦ by
    have hint : ∀ a b c : Fin 3, 0 ≤ example43Int ![a, b, c] := by decide
    have hnn : (0 : ℝ) ≤ (example43Int ![a, b, c] : ℝ) := by exact_mod_cast hint a b c
    exact div_nonneg hnn (by norm_num)

/-- `example43Tensor` has zero main diagonal. -/
theorem isZeroDiagonal_example43Tensor : IsZeroDiagonal example43Tensor := by
  rw [isZeroDiagonal_iff]
  have hint : ∀ i : Fin 3, example43Int (fun _ ↦ i) = 0 := by decide
  exact fun i ↦ by change (example43Int _ : ℝ) / 36 = 0; rw [hint i, Int.cast_zero, zero_div]

/-- For `I = {0, 1}` on `Fin 3`, the interlacing remainder of `example43Tensor` equals
`-3 * (1 / 18) * x 2 ^ 2 * x 1` for every `x : Fin 3 → ℝ`. -/
theorem interlacingRemainder_example43Tensor (x : Fin 3 → ℝ) :
    interlacingRemainder example43Tensor ({0, 1} : Finset (Fin 3)) x =
      -3 * (1 / 18 : ℝ) * x 2 ^ 2 * x 1 := by
  have h := interlacingRemainder_three_intDiv (f := example43Int) (d := 36)
    (I := ({0, 1} : Finset (Fin 3))) x 2 1 (by decide) (by decide) (by decide)
  change interlacingRemainder (fun m ↦ (example43Int m : ℝ) / 36) _ x = _
  rw [h, show example43Int ![2, 2, 1] = 2 by decide]; norm_num

/-- Spectral radius bounds for `principalSubtensor example43Tensor {0, 1}` for any unit nonnegative
eigenvector `x` of `example43Tensor` associated with `maxHEigenvalue example43Tensor` satisfying
`x 0 ^ 3 + x 1 ^ 3 ≠ 0`. -/
theorem example43Tensor_principalSubtensor_bounds {x : Fin 3 → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg 3 (Fin 3))
    (hx_eig : example43Tensor.IsEigenvector (maxHEigenvalue example43Tensor) x)
    (hsum : x 0 ^ 3 + x 1 ^ 3 ≠ 0) :
    (maxHEigenvalue example43Tensor * (1 - 3 * x 2 ^ 3) +
        3 * (1 / 18 : ℝ) * x 2 ^ 2 * x 1) / (x 0 ^ 3 + x 1 ^ 3) ≤
        (principalSubtensor example43Tensor ({0, 1} : Finset (Fin 3))).spectralRadius ∧
      (principalSubtensor example43Tensor ({0, 1} : Finset (Fin 3))).spectralRadius ≤
        example43Tensor.spectralRadius := by
  have hsumI : ∑ i ∈ ({0, 1} : Finset (Fin 3)), x i ^ 3 = x 0 ^ 3 + x 1 ^ 3 :=
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)
  have hb := spectralRadius_principalSubtensor_bounds (by decide : 2 ≤ 3)
    isZeroDiagonal_example43Tensor isSymmetric_example43Tensor isNonneg_example43Tensor
    hx_sph hx_eig (by decide : ({0, 1} : Finset (Fin 3)).Nonempty) (hsumI ▸ hsum)
  rw [show Finset.univ \ ({0, 1} : Finset (Fin 3)) = {2} by decide, Finset.sum_singleton, hsumI,
    interlacingRemainder_example43Tensor] at hb
  exact ⟨by convert hb.1 using 2; ring, hb.2⟩

end Theorem42AndExample43

/-! ### Section 4: Strict subtensor inequality & constant row sums (Corollary 4.1 & Example 4.4) -/

section Corollary41AndExample44

variable {k : ℕ} {V : Type*}

/-- Strict upper inequality and Rayleigh-type lower bound on
`(principalSubtensor A I).spectralRadius` for a weakly irreducible, symmetric, nonnegative,
zero-diagonal tensor `A` (`2 ≤ k`), a unit positive eigenvector `x` for `A.spectralRadius`, and any
nonempty proper index subset `I ⊂ Finset.univ`. -/
theorem spectralRadius_principalSubtensor_lt_of_isWeaklyIrreducible [Fintype V] [DecidableEq V]
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric)
    (hNonneg : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) {x : V → ℝ}
    (hx_sph : x ∈ Hypermatrix.unitSphereNonneg k V) (hx_pos : x ∈ Hypermatrix.posOrthant V)
    (hx_eig : A.IsEigenvector A.spectralRadius x) {I : Finset V} (hI : I.Nonempty)
    (hI_ne : I ≠ Finset.univ) :
    (A.spectralRadius * (1 - (k : ℝ) * ∑ i ∈ Finset.univ \ I, x i ^ k) -
        interlacingRemainder A I x) / (∑ i ∈ I, x i ^ k) ≤
        (principalSubtensor A I).spectralRadius ∧
      (principalSubtensor A I).spectralRadius < A.spectralRadius := by
  have : Nonempty I := hI.to_subtype
  have : Nonempty V := ⟨hI.choose⟩
  have hsum_pos : 0 < ∑ i ∈ I, x i ^ k := Finset.sum_pos (fun i _ ↦ pow_pos (hx_pos i) k) hI
  have hmax_eq : maxHEigenvalue A = A.spectralRadius :=
    maxHEigenvalue_eq_spectralRadius_of_isNonneg hk hNonneg
  have hb := spectralRadius_principalSubtensor_bounds hk hZero hSym hNonneg hx_sph
    (hmax_eq.symm ▸ hx_eig) hI hsum_pos.ne'
  rw [hmax_eq] at hb
  refine ⟨hb.1, lt_of_le_of_ne hb.2 fun hEq ↦ ?_⟩
  let y : I → ℝ := Hypermatrix.principalEigenvector hk (principalSubtensor A I)
  have hy_sph : y ∈ Hypermatrix.unitSphereNonneg k I :=
    Hypermatrix.principalEigenvector_mem_unitSphereNonneg hk (principalSubtensor A I)
  have hy_eval : (principalSubtensor A I).spectralRadius = (principalSubtensor A I).eval y :=
    Hypermatrix.spectralRadius_eq_eval_principalEigenvector hk
      (isSymmetric_principalSubtensor hSym I) (isNonneg_principalSubtensor hNonneg I)
  let z : V → ℝ := extendByZero I y
  have hz_sph : z ∈ Hypermatrix.unitSphereNonneg k V :=
    extendByZero_mem_unitSphereNonneg (by omega) hy_sph
  have hz_eval : A.eval z = A.spectralRadius := by rw [eval_extendByZero_eq, ← hy_eval, hEq]
  have hz_max : IsMaxOn A.eval (Hypermatrix.unitSphereNonneg k V) z := fun w hw ↦ by
    rw [hz_eval]; exact Hypermatrix.eval_le_spectralRadius hk hSym hNonneg hw
  have hz_pos : z ∈ Hypermatrix.posOrthant V :=
    Hypermatrix.mem_posOrthant_of_isMaxOn_unitSphereNonneg hk hNonneg hIrr hz_sph hz_max
  have ⟨v, hv⟩ : ∃ v : V, v ∉ I := by
    by_contra hall; push Not at hall; exact hI_ne (Finset.eq_univ_iff_forall.mpr hall)
  linarith [hz_pos v, show z v = 0 from extendByZero_notMem I y hv]

/-- If every row sum of a nonnegative tensor `A` (`2 ≤ k`, `[Nonempty V]`) equals `r`, then
`A.spectralRadius = r` and `Hypermatrix.uniformVec k V` is a unit positive H-eigenvector of `A`
corresponding to `A.spectralRadius`. -/
theorem spectralRadius_and_isEigenvector_uniformVec_of_rowSum_eq [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hNonneg : A.IsNonneg) {r : ℝ}
    (hRow : ∀ i : V, rowSum A i = r) :
    A.spectralRadius = r ∧ A.IsEigenvector A.spectralRadius (Hypermatrix.uniformVec k V) := by
  have h1_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have h1_eig : A.IsEigenvector r 1 := ⟨h1_ne, funext fun i ↦ by
    rw [← rowSum_def, hRow i, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, Pi.one_apply,
      one_pow, mul_one]⟩
  have hr_eq : r = A.spectralRadius :=
    Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega)
      hNonneg (fun _ ↦ zero_lt_one) h1_eig
  refine ⟨hr_eq.symm, ?_⟩
  have hc_pos : 0 < (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have hunif : Hypermatrix.uniformVec k V =
      ((Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) • (1 : V → ℝ) :=
    funext fun _ ↦ by simp [Hypermatrix.uniformVec_apply]
  rw [← hr_eq, hunif]; exact h1_eig.smul (by omega) hc_pos.ne'

/-- Constant-row-sum subtensor spectral radius inequality: if a weakly irreducible, symmetric,
nonnegative, zero-diagonal tensor `A` (`2 ≤ k`) has constant row sum `r`, then
`A.spectralRadius = r`, `Hypermatrix.uniformVec k V` is a unit positive eigenvector for
`A.spectralRadius`, and for every nonempty proper `I ⊂ Finset.univ`,
`(A.spectralRadius * (|V| - k(|V| - #I)) - ∑_{j=1}^{k-1} (-1)^j C(k, j+1) sliceSum A I (j+1) 1) / #I
  ≤ (principalSubtensor A I).spectralRadius < A.spectralRadius`. -/
theorem spectralRadius_principalSubtensor_bounds_of_rowSum_eq [Fintype V]
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric)
    (hNonneg : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) {r : ℝ}
    (hRow : ∀ i : V, rowSum A i = r) {I : Finset V} (hI : I.Nonempty)
    (hI_ne : I ≠ Finset.univ) :
    A.spectralRadius = r ∧
      A.IsEigenvector A.spectralRadius (Hypermatrix.uniformVec k V) ∧
      (A.spectralRadius *
          ((Fintype.card V : ℝ) - (k : ℝ) * ((Fintype.card V : ℝ) - (#I : ℝ))) -
        ∑ j ∈ Finset.Icc 1 (k - 1),
          (-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ) * sliceSum A I (j + 1) 1) / (#I : ℝ) ≤
        (principalSubtensor A I).spectralRadius ∧
      (principalSubtensor A I).spectralRadius < A.spectralRadius := by
  classical
  have : Nonempty V := ⟨hI.choose⟩
  obtain ⟨hrho, hx_eig⟩ := spectralRadius_and_isEigenvector_uniformVec_of_rowSum_eq hk hNonneg hRow
  let x : V → ℝ := Hypermatrix.uniformVec k V
  have hcor := spectralRadius_principalSubtensor_lt_of_isWeaklyIrreducible hk hZero hSym hNonneg
    hIrr (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))
    Hypermatrix.uniformVec_mem_posOrthant hx_eig hI hI_ne
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hI_pos : 0 < (#I : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hxpow : ∀ v : V, x v ^ k = n⁻¹ := fun v ↦ by
    simp only [x, Hypermatrix.uniformVec_apply, n, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    rw [div_mul_cancel₀ (-1) (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_neg_one]
  have hsumI : ∑ i ∈ I, x i ^ k = (#I : ℝ) / n := by
    simp_rw [hxpow]; rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hsum_out : ∑ i ∈ Finset.univ \ I, x i ^ k = (n - (#I : ℝ)) / n := by
    simp_rw [hxpow]
    rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (Finset.card_le_univ I), div_eq_mul_inv]
  have hslice_x : ∀ t : ℕ, sliceSum A I t x = n⁻¹ * sliceSum A I t 1 := fun t ↦ by
    rw [sliceSum_apply, sliceSum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    by_cases ht : ∀ q : Fin k, q.1 < t → idx q ∉ I
    · rw [ite_eq_left ht, ite_eq_left ht]
      have hprod_x : (∏ j : Fin k, x (idx j)) = n⁻¹ := (Finset.prod_congr rfl fun _ _ ↦ rfl).trans
        ((Finset.prod_const (x (Classical.arbitrary V))).trans (by simp [hxpow]))
      rw [hprod_x]; simp only [Pi.one_apply, Finset.prod_const_one, mul_one]; ring
    · rw [ite_eq_right ht, ite_eq_right ht, mul_zero]
  have hrem_x : interlacingRemainder A I x = n⁻¹ * interlacingRemainder A I 1 := by
    rw [interlacingRemainder_def, interlacingRemainder_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hslice_x (j + 1)]; ring
  refine ⟨hrho, hx_eig, ?_, hcor.2⟩
  have hlo := hcor.1
  rw [hsum_out, hsumI, hrem_x, interlacingRemainder_def] at hlo
  exact le_trans (le_of_eq (by field_simp [hn_pos.ne', hI_pos.ne'])) hlo

private def example44Int (m : Fin 3 → Fin 3) : ℤ :=
  let c (v : Fin 3) : ℕ := #(Finset.univ.filter (fun j : Fin 3 ↦ m j = v))
  if (c 0 = 2 ∧ c 1 = 1) ∨ (c 1 = 1 ∧ c 2 = 2) then 2
  else if (c 0 = 2 ∧ c 2 = 1) ∨ (c 1 = 2 ∧ c 2 = 1) then 1 else 0

/-- Weakly irreducible, symmetric, nonnegative, zero-diagonal order-`3` tensor on `Fin 3` with
constant row sum `1`, taking value `1 / 3` on permutations of `(0, 0, 1)` and `(1, 2, 2)`, `1 / 6`
on permutations of `(0, 0, 2)` and `(1, 1, 2)`, and `0` otherwise. -/
noncomputable def example44Tensor : Hypermatrix 3 (Fin 3) ℝ := fun m ↦ (example44Int m : ℝ) / 6

private lemma example44Tensor_eq_div (m : Fin 3 → Fin 3) :
    example44Tensor m = (example44Int m : ℝ) / 6 := rfl

/-- Explicit entry formula for `example44Tensor`. -/
theorem example44Tensor_apply (m : Fin 3 → Fin 3) :
    example44Tensor m =
      let c (v : Fin 3) : ℕ := #(Finset.univ.filter (fun j : Fin 3 ↦ m j = v))
      if (c 0 = 2 ∧ c 1 = 1) ∨ (c 1 = 1 ∧ c 2 = 2) then 1 / 3
      else if (c 0 = 2 ∧ c 2 = 1) ∨ (c 1 = 2 ∧ c 2 = 1) then 1 / 6 else 0 := by
  rw [example44Tensor_eq_div]; dsimp only [example44Int]; split_ifs <;> norm_num

/-- `example44Tensor` is symmetric under all index permutations of `Fin 3`. -/
theorem isSymmetric_example44Tensor : example44Tensor.IsSymmetric := fun σ m ↦ by
  rw [example44Tensor_apply, example44Tensor_apply]
  simp only [Function.comp_apply, card_filter_comp_perm]

/-- `example44Tensor` is entrywise nonnegative. -/
theorem isNonneg_example44Tensor : example44Tensor.IsNonneg :=
  forall_fin3_vec fun a b c ↦ by
    have hint : ∀ a b c : Fin 3, 0 ≤ example44Int ![a, b, c] := by decide
    have hnn : (0 : ℝ) ≤ (example44Int ![a, b, c] : ℝ) := by exact_mod_cast hint a b c
    exact div_nonneg hnn (by norm_num)

/-- `example44Tensor` has zero main diagonal. -/
theorem isZeroDiagonal_example44Tensor : IsZeroDiagonal example44Tensor := by
  rw [isZeroDiagonal_iff]
  have hint : ∀ i : Fin 3, example44Int (fun _ ↦ i) = 0 := by decide
  exact fun i ↦ by rw [example44Tensor_eq_div, hint i, Int.cast_zero, zero_div]

/-- `example44Tensor` is weakly irreducible. -/
theorem isWeaklyIrreducible_example44Tensor : example44Tensor.IsWeaklyIrreducible := by
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos (by decide : 0 < 3)]
  intro J ⟨a, ha⟩ hJ
  have ⟨b, hb⟩ : ∃ b : Fin 3, b ∉ J := by
    by_contra hall; push Not at hall; exact hJ (Set.eq_univ_iff_forall.mpr hall)
  have hpos_pair : ∀ u v : Fin 3, u ≠ v →
      0 < example44Int ![u, u, v] ∨ 0 < example44Int ![u, v, v] := by decide
  rcases hpos_pair a b (fun hEq ↦ hb (hEq ▸ ha)) with h1 | h2
  · have hpos : (0 : ℝ) < (example44Int ![a, a, b] : ℝ) := by exact_mod_cast h1
    exact ⟨![a, a, b], div_pos hpos (by norm_num), ha, 2, hb⟩
  · have hpos : (0 : ℝ) < (example44Int ![a, b, b] : ℝ) := by exact_mod_cast h2
    exact ⟨![a, b, b], div_pos hpos (by norm_num), ha, 2, hb⟩

private lemma sum_fin2_pi {V : Type*} [Fintype V] (f : (Fin 2 → V) → ℝ) :
    (∑ m : Fin 2 → V, f m) = ∑ a : V, ∑ b : V, f ![a, b] := by
  rw [← Equiv.sum_comp (Hypermatrix.equivCons (r := 1)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
  exact Finset.sum_congr rfl fun b _ ↦ congrArg f (funext fun j ↦ by fin_cases j <;> rfl)

/-- Every row sum of `example44Tensor` equals `1`. -/
theorem rowSum_example44Tensor (i : Fin 3) : rowSum example44Tensor i = 1 := by
  rw [rowSum_apply_succ, sum_fin2_pi]
  have hcons : ∀ j a b : Fin 3, example44Tensor (Fin.cons j ![a, b]) =
      (example44Int ![j, a, b] : ℝ) * 6⁻¹ := fun j a b ↦ by
    rw [show Fin.cons j ![a, b] = ![j, a, b] from funext fun r ↦ by fin_cases r <;> rfl]
    exact div_eq_mul_inv _ _
  simp_rw [hcons, ← Finset.sum_mul]
  have hint : ∀ j : Fin 3, (∑ a : Fin 3, ∑ b : Fin 3, example44Int ![j, a, b]) = 6 := by decide
  have hcast : (∑ a : Fin 3, ∑ b : Fin 3, (example44Int ![i, a, b] : ℝ)) = 6 :=
    by exact_mod_cast hint i
  rw [hcast]; norm_num

/-- `example44Tensor` has spectral radius `1`, with unit positive eigenvector
`Hypermatrix.uniformVec 3 (Fin 3)`. -/
theorem spectralRadius_example44Tensor :
    example44Tensor.spectralRadius = 1 ∧
      example44Tensor.IsEigenvector 1 (Hypermatrix.uniformVec 3 (Fin 3)) := by
  obtain ⟨hrho, heig⟩ := spectralRadius_and_isEigenvector_uniformVec_of_rowSum_eq
    (by decide : 2 ≤ 3) isNonneg_example44Tensor rowSum_example44Tensor
  exact ⟨hrho, hrho ▸ heig⟩

/-- For `I = {0, 1}` on `Fin 3`, `(principalSubtensor example44Tensor I).spectralRadius` equals
`4 ^ (1 / 3) / 3`. -/
theorem spectralRadius_principalSubtensor_example44Tensor :
    (principalSubtensor example44Tensor ({0, 1} : Finset (Fin 3))).spectralRadius =
      (4 : ℝ) ^ ((1 : ℝ) / 3) / 3 := by
  set I01 : Finset (Fin 3) := {0, 1}
  have : Nonempty I01 := ⟨⟨0, by decide⟩⟩
  set α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  have hα3 : α ^ 3 = 2 := by
    rw [← Real.rpow_natCast α 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h4_eq : (4 : ℝ) ^ ((1 : ℝ) / 3) = α ^ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
  let y_ext : Fin 3 → ℝ := ![α, 1, 0]
  let y : I01 → ℝ := restrictVec I01 y_ext
  have hy_pos : y ∈ Hypermatrix.posOrthant I01 := by
    rintro ⟨v, hv⟩; dsimp only [y]; rw [restrictVec_apply]
    fin_cases v; exacts [hα_pos, zero_lt_one, absurd hv (by decide)]
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 ⟨1, by decide⟩
    dsimp [y, y_ext, restrictVec_apply] at h1; norm_num at h1
  have hcons : ∀ j a b : Fin 3, Fin.cons j ![a, b] = ![j, a, b] := fun _ _ _ ↦
    funext fun r ↦ by fin_cases r <;> rfl
  have hin (a b c : Fin 3) (h : a ∈ I01 ∧ b ∈ I01 ∧ c ∈ I01) :
      ∀ j : Fin 3, (![a, b, c] j) ∈ I01 := fun j ↦ by fin_cases j <;> simp [h]
  have hentries : example44Int ![0, 0, 0] = 0 ∧ example44Int ![0, 0, 1] = 2 ∧
      example44Int ![0, 1, 0] = 2 ∧ example44Int ![0, 1, 1] = 0 ∧
      example44Int ![1, 0, 0] = 2 ∧ example44Int ![1, 0, 1] = 0 ∧
      example44Int ![1, 1, 0] = 0 ∧ example44Int ![1, 1, 1] = 0 := by decide
  have hy_eig : (principalSubtensor example44Tensor I01).IsEigenvector
      ((4 : ℝ) ^ ((1 : ℝ) / 3) / 3) y := by
    refine ⟨hy_ne, funext fun ⟨v, hv⟩ ↦ ?_⟩
    rw [← contract_zeroOutside_mem_of_vanish (by decide : 1 ≤ 3) example44Tensor I01 y_ext ⟨v, hv⟩,
      Hypermatrix.contract_apply_succ, sum_fin2_pi]
    simp_rw [Fin.sum_univ_three, Fin.prod_univ_two, hcons, zeroOutside_apply]
    simp only [Fin.isValue, y, y_ext, restrictVec_apply, Pi.smul_apply, smul_eq_mul,
      Hypermatrix.powVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero]
    fin_cases v
    · dsimp only [Fin.zero_eta]
      rw [ite_eq_left (hin 0 0 0 (by decide)), ite_eq_left (hin 0 0 1 (by decide)),
        ite_eq_left (hin 0 1 0 (by decide)), ite_eq_left (hin 0 1 1 (by decide))]
      simp only [Fin.isValue, Matrix.cons_val_zero, example44Tensor_eq_div, hentries,
        Int.cast_zero, Int.cast_ofNat, zero_div, h4_eq]
      linear_combination -(1 / 3 : ℝ) * α * hα3
    · dsimp only [Fin.mk_one]
      rw [ite_eq_left (hin 1 0 0 (by decide)), ite_eq_left (hin 1 0 1 (by decide)),
        ite_eq_left (hin 1 1 0 (by decide)), ite_eq_left (hin 1 1 1 (by decide))]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, example44Tensor_eq_div,
        hentries, Int.cast_zero, Int.cast_ofNat, zero_div, h4_eq]; ring
    · exact absurd hv (by decide)
  exact (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant (by decide : 2 ≤ 3)
    (isSymmetric_principalSubtensor isSymmetric_example44Tensor I01)
    (isNonneg_principalSubtensor isNonneg_example44Tensor I01) hy_pos hy_eig).symm

/-- For `example44Tensor` and `I = {0, 1}`, the constant-row-sum lower bound equals `1 / 2`,
strictly below `(principalSubtensor example44Tensor {0, 1}).spectralRadius = 4 ^ (1 / 3) / 3`,
which in turn is strictly below `example44Tensor.spectralRadius = 1`. -/
theorem rowSum_lowerBound_example44Tensor :
    (example44Tensor.spectralRadius *
        ((Fintype.card (Fin 3) : ℝ) -
          (3 : ℝ) * ((Fintype.card (Fin 3) : ℝ) - (#({0, 1} : Finset (Fin 3)) : ℝ))) -
      ∑ j ∈ Finset.Icc 1 (3 - 1),
        (-1 : ℝ) ^ j * (Nat.choose 3 (j + 1) : ℝ) *
          sliceSum example44Tensor ({0, 1} : Finset (Fin 3)) (j + 1) 1) /
        (#({0, 1} : Finset (Fin 3)) : ℝ) = 1 / 2 ∧
    (1 / 2 : ℝ) <
      (principalSubtensor example44Tensor ({0, 1} : Finset (Fin 3))).spectralRadius ∧
    (principalSubtensor example44Tensor ({0, 1} : Finset (Fin 3))).spectralRadius <
      example44Tensor.spectralRadius := by
  have hrem1 : interlacingRemainder example44Tensor ({0, 1} : Finset (Fin 3)) 1 = -1 := by
    have h := interlacingRemainder_three_intDiv (f := example44Int) (d := 6)
      (I := ({0, 1} : Finset (Fin 3))) (1 : Fin 3 → ℝ) 2 1 (by decide) (by decide) (by decide)
    change interlacingRemainder (fun m ↦ (example44Int m : ℝ) / 6) _ 1 = -1
    rw [h, show example44Int ![2, 2, 1] = 2 by decide]; norm_num
  have hcardI : (#({0, 1} : Finset (Fin 3)) : ℝ) = 2 :=
    by exact_mod_cast (by decide : #({0, 1} : Finset (Fin 3)) = 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [← interlacingRemainder_def, hrem1, spectralRadius_example44Tensor.1, Fintype.card_fin,
      hcardI]; norm_num
  · rw [spectralRadius_principalSubtensor_example44Tensor]
    set β : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3)
    have hβ_nn : 0 ≤ β := Real.rpow_nonneg (by norm_num) _
    have hβ3 : β ^ 3 = 4 := by
      rw [← Real.rpow_natCast β 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    by_contra hle; push Not at hle
    have hpow_le : β ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hβ_nn (by linarith) 3
    rw [hβ3] at hpow_le; norm_num at hpow_le
  · exact (spectralRadius_principalSubtensor_bounds_of_rowSum_eq (by decide : 2 ≤ 3)
      isZeroDiagonal_example44Tensor isSymmetric_example44Tensor isNonneg_example44Tensor
      isWeaklyIrreducible_example44Tensor rowSum_example44Tensor
      (by decide : ({0, 1} : Finset (Fin 3)).Nonempty)
      (by decide : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ)).2.2.2

end Corollary41AndExample44

end Papers.arxiv_2306_14244
