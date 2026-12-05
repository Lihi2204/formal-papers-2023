module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangular Matrix Multiplication Exponents

This module formalizes the rectangular matrix multiplication exponent `ω(p, q, r)` and the
derived clique-exponent functions `β(ℓ)` and `γ(ℓ)` used throughout Section 4
(`main.tex:585–667, 845–920`) of Chen, Dumitrescu, and Lingas, *"Finding Small Complete
Subgraphs Efficiently"* (`arXiv:2308.11146`), built directly on `CslibFrontier`'s arithmetic
circuit and bilinear tensor rank library (`Cslib.Circuits.Arithmetic.MatrixMultiplication`,
`Cslib.Tensor`).

## Main definitions

* `Papers.arxiv_2308_11146.ComputesRectMatMul`: an arithmetic circuit over `K` computing
  `(P × Q) × (Q × R)` matrix multiplication.
* `Papers.arxiv_2308_11146.RectAdmissibleExponent`: `τ` is admissible for exponent triple
  `(p, q, r)` when `⌈n^p⌉ × ⌈n^q⌉` by `⌈n^q⌉ × ⌈n^r⌉` matrix multiplication admits arithmetic
  circuits of size `O(n^{τ + ε})` for every `ε > 0`.
* `Papers.arxiv_2308_11146.rectOmega`: the rectangular matrix multiplication exponent
  `ω(p, q, r) = sInf {τ | RectAdmissibleExponent K p q r τ}`.
* `Papers.arxiv_2308_11146.beta`: `β(ℓ) = ω(⌊ℓ/3⌋, ⌈(ℓ-1)/3⌉, ⌈ℓ/3⌉)` (`eq:beta`,
  `main.tex:636`).
* `Papers.arxiv_2308_11146.gamma`: `γ(ℓ) = ⌊ℓ/3⌋ ω + (ℓ mod 3)` (`eq:gamma`, `main.tex:637`).

## Main results

* `Papers.arxiv_2308_11146.rectOmega_one_one_one`: `ω(1, 1, 1) = ω` (exact coincidence with
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega`).
* `Papers.arxiv_2308_11146.exists_rectCircuit_of_le`: zero-padded circuit construction for
  dimensions `(P, Q, R) ≤ (P', Q', R')`.
* `Papers.arxiv_2308_11146.pairwise_mul_le_of_rank_mm`: every bilinear algorithm of rank `r`
  for `Tensor.mm U V W` with `1 ≤ U, V, W` satisfies `U * V, V * W, U * W ≤ r`.
* `Papers.arxiv_2308_11146.rectAdmissibleExponent_of_rank`: rectangular Strassen block recursion
  from any bilinear algorithm `Tensor.Rank r₀ (Tensor.mm U V W)`.
-/

namespace Papers.arxiv_2308_11146

open Cslib Cslib.Circuits Cslib.Tensor Cslib.Circuits.Arithmetic.MatrixMultiplication

public section

/-! ### 1. Rectangular Matrix Multiplication Circuits and Exponents -/

section Defs

variable (K : Type*) [CommSemiring K]

/-- Entry `t` of a `P × Q` matrix in row-major order via `finProdFinEquiv`. -/
@[expose] def rectEntry {P Q : ℕ} (A : Matrix (Fin P) (Fin Q) K) (t : Fin (P * Q)) : K :=
  A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

/-- Input encoding for rectangular `(P × Q) × (Q × R)` matrix multiplication: entries of `A`
followed by entries of `B`. -/
@[expose] def rectMatrixInputs {P Q R : ℕ} (A : Matrix (Fin P) (Fin Q) K)
    (B : Matrix (Fin Q) (Fin R) K) : Fin (P * Q + Q * R) → K :=
  Fin.append (rectEntry K A) (rectEntry K B)

/-- Arithmetic circuit `C` computes exact `(P × Q) × (Q × R)` matrix multiplication over `K`. -/
@[expose] def ComputesRectMatMul {P Q R : ℕ}
    (C : Circuit (arithSignature K) (P * Q + Q * R) (P * R)) : Prop :=
  ∀ (A : Matrix (Fin P) (Fin Q) K) (B : Matrix (Fin Q) (Fin R) K),
    C.eval (arithInterpretation K) (rectMatrixInputs K A B) = rectEntry K (A * B)

/-- `τ` is an admissible exponent for rectangular `(n^p × n^q) × (n^q × n^r)` matrix
multiplication: for every `ε > 0`, circuits of size `O(n^{τ + ε})` compute exact
`(⌈n^p⌉ × ⌈n^q⌉) × (⌈n^q⌉ × ⌈n^r⌉)` matrix multiplication for all `n ≥ 1`. -/
@[expose] def RectAdmissibleExponent (p q r τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    let P := Nat.ceil ((n : ℝ) ^ p)
    let Q := Nat.ceil ((n : ℝ) ^ q)
    let R := Nat.ceil ((n : ℝ) ^ r)
    ∃ C : Circuit (arithSignature K) (P * Q + Q * R) (P * R),
      ComputesRectMatMul K C ∧ (C.size : ℝ) ≤ c * (n : ℝ) ^ (τ + ε)

/-- **Rectangular matrix multiplication exponent** `ω(p, q, r)` (`main.tex:587–588`): the infimum
of all admissible exponents `τ` for `(n^p × n^q) × (n^q × n^r)` matrix multiplication over `K`. -/
@[expose] noncomputable def rectOmega (p q r : ℝ) : ℝ :=
  sInf {τ : ℝ | RectAdmissibleExponent K p q r τ}

/-- Eisenbrand–Grandoni refined-triangle exponent (`eq:beta`, `main.tex:636`):
`β(ℓ) = ω(⌊ℓ / 3⌋, ⌈(ℓ - 1) / 3⌉, ⌈ℓ / 3⌉)`. -/
@[expose] noncomputable def beta (ℓ : ℕ) : ℝ :=
  rectOmega K ((ℓ / 3 : ℕ) : ℝ) ((((ℓ - 1) + 2) / 3 : ℕ) : ℝ) (((ℓ + 2) / 3 : ℕ) : ℝ)

/-- Nešetřil–Poljak triangle-method exponent (`eq:gamma`, `main.tex:637`):
`γ(ℓ) = ⌊ℓ / 3⌋ * ω + (ℓ mod 3)`. -/
@[expose] noncomputable def gamma (ℓ : ℕ) : ℝ :=
  ((ℓ / 3 : ℕ) : ℝ) * omega K + ((ℓ % 3 : ℕ) : ℝ)

omit [CommSemiring K] in
/-- Row-major evaluation of `rectEntry` at `finProdFinEquiv (i, j)`. -/
@[simp] theorem rectEntry_finProdFinEquiv {P Q : ℕ} (A : Matrix (Fin P) (Fin Q) K)
    (i : Fin P) (j : Fin Q) :
    rectEntry K A (finProdFinEquiv (i, j)) = A i j := by
  simp [rectEntry]

omit [CommSemiring K] in
/-- Left-block projection of `rectMatrixInputs`. -/
@[simp] theorem rectMatrixInputs_castAdd {P Q R : ℕ} (A : Matrix (Fin P) (Fin Q) K)
    (B : Matrix (Fin Q) (Fin R) K) (t : Fin (P * Q)) :
    rectMatrixInputs K A B (Fin.castAdd (Q * R) t) =
      A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
  simp [rectMatrixInputs, rectEntry]

omit [CommSemiring K] in
/-- Right-block projection of `rectMatrixInputs`. -/
@[simp] theorem rectMatrixInputs_natAdd {P Q R : ℕ} (A : Matrix (Fin P) (Fin Q) K)
    (B : Matrix (Fin Q) (Fin R) K) (t : Fin (Q * R)) :
    rectMatrixInputs K A B (Fin.natAdd (P * Q) t) =
      B (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 := by
  simp [rectMatrixInputs, rectEntry]

/-- Characterization of `beta` in terms of `rectOmega`. -/
theorem beta_eq_rectOmega (ℓ : ℕ) :
    beta K ℓ =
      rectOmega K ((ℓ / 3 : ℕ) : ℝ) ((((ℓ - 1) + 2) / 3 : ℕ) : ℝ) (((ℓ + 2) / 3 : ℕ) : ℝ) := by
  rfl

/-- Characterization of `gamma` in terms of `omega`. -/
theorem gamma_eq_mul_omega_add_mod (ℓ : ℕ) :
    gamma K ℓ = ((ℓ / 3 : ℕ) : ℝ) * omega K + ((ℓ % 3 : ℕ) : ℝ) := by
  rfl

end Defs

variable {K : Type*}

/-- Admissibility is monotone in the exponent `τ`. -/
theorem RectAdmissibleExponent.mono [CommSemiring K] {p q r τ τ' : ℝ}
    (h : RectAdmissibleExponent K p q r τ) (hτ : τ ≤ τ') :
    RectAdmissibleExponent K p q r τ' := by
  intro ε hε
  obtain ⟨c, hc, hC⟩ := h ε hε
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨C, hcomp, hsize⟩ := hC n hn
  refine ⟨C, hcomp, hsize.trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-- Exact coincidence of `RectAdmissibleExponent K 1 1 1` with `CslibFrontier`'s square
`AdmissibleExponent K`. -/
theorem rectAdmissibleExponent_one_one_one_iff [CommSemiring K] (τ : ℝ) :
    RectAdmissibleExponent K 1 1 1 τ ↔ AdmissibleExponent K τ := by
  have hceil : ∀ n : ℕ, Nat.ceil ((n : ℝ) ^ (1 : ℝ)) = n := fun n ↦ by
    rw [Real.rpow_one, Nat.ceil_natCast]
  constructor
  · intro h ε hε
    obtain ⟨c, hc, hC⟩ := h ε hε
    refine ⟨c, hc, fun n hn ↦ ?_⟩
    have h1 := hC n hn
    dsimp only at h1
    rw [hceil n] at h1
    exact h1
  · intro h ε hε
    obtain ⟨c, hc, hC⟩ := h ε hε
    refine ⟨c, hc, fun n hn ↦ ?_⟩
    dsimp only
    rw [hceil n]
    exact hC n hn

/-- **Exact coincidence with `CslibFrontier`'s `omega`**: `ω(1, 1, 1) = ω`. -/
theorem rectOmega_one_one_one (K : Type*) [CommSemiring K] :
    rectOmega K 1 1 1 = omega K := by
  simp only [rectOmega, omega, rectAdmissibleExponent_one_one_one_iff]

/-! ### 2. Rectangular Circuit Synthesis, Padding, and Block Recursion -/

section RectCircuitHelpers

variable [CommSemiring K]

private def rectLeftMatrix {P Q R : ℕ} (x : Fin (P * Q + Q * R) → K) :
    Matrix (Fin P) (Fin Q) K :=
  Matrix.of fun i j ↦ x (Fin.castAdd (Q * R) (finProdFinEquiv (i, j)))

private def rectRightMatrix {P Q R : ℕ} (x : Fin (P * Q + Q * R) → K) :
    Matrix (Fin Q) (Fin R) K :=
  Matrix.of fun j k ↦ x (Fin.natAdd (P * Q) (finProdFinEquiv (j, k)))

private def rectMatMulFun (P Q R : ℕ) (t : Fin (P * R)) (x : Fin (P * Q + Q * R) → K) : K :=
  rectEntry K (rectLeftMatrix x * rectRightMatrix x) t

omit [CommSemiring K] in
private lemma rectLeftMatrix_inputs {P Q R : ℕ}
    (A : Matrix (Fin P) (Fin Q) K) (B : Matrix (Fin Q) (Fin R) K) :
    rectLeftMatrix (rectMatrixInputs K A B) = A := by
  ext i j
  simp only [rectLeftMatrix, Matrix.of_apply, rectMatrixInputs, Fin.append_left, rectEntry,
    Equiv.symm_apply_apply]

omit [CommSemiring K] in
private lemma rectRightMatrix_inputs {P Q R : ℕ}
    (A : Matrix (Fin P) (Fin Q) K) (B : Matrix (Fin Q) (Fin R) K) :
    rectRightMatrix (rectMatrixInputs K A B) = B := by
  ext j k
  simp only [rectRightMatrix, Matrix.of_apply, rectMatrixInputs, Fin.append_right, rectEntry,
    Equiv.symm_apply_apply]

omit [CommSemiring K] in
private lemma rectLeftMatrix_mem_inputs {P Q R : ℕ} (i : Fin P) (j : Fin Q) :
    (fun x : Fin (P * Q + Q * R) → K ↦ rectLeftMatrix x i j) ∈ inputs (P * Q + Q * R) :=
  ⟨Fin.castAdd (Q * R) (finProdFinEquiv (i, j)), rfl⟩

omit [CommSemiring K] in
private lemma rectRightMatrix_mem_inputs {P Q R : ℕ} (j : Fin Q) (k : Fin R) :
    (fun x : Fin (P * Q + Q * R) → K ↦ rectRightMatrix x j k) ∈ inputs (P * Q + Q * R) :=
  ⟨Fin.natAdd (P * Q) (finProdFinEquiv (j, k)), rfl⟩

private lemma exists_computesRectMatMul_of_synthesis {P Q R cost : ℕ}
    (h : Synthesis (arithInterpretation K) (inputs (P * Q + Q * R))
      (Set.range (rectMatMulFun P Q R)) cost) :
    ∃ C : Circuit (arithSignature K) (P * Q + Q * R) (P * R),
      ComputesRectMatMul K C ∧ C.size ≤ cost := by
  obtain ⟨C, hC, hsize⟩ := h.exists_circuit_outputs
  refine ⟨C, fun A B ↦ ?_, hsize⟩
  rw [hC]
  funext t
  simp only [rectMatMulFun, rectLeftMatrix_inputs, rectRightMatrix_inputs]

private lemma synthesis_zero_rect {m : ℕ} {s : Set ((Fin m → K) → K)} :
    Synthesis (arithInterpretation K) s {fun _ ↦ (0 : K)} 1 :=
  Synthesis.arith_const (constant := id) (0 : K)

private lemma synthesis_const_mul_rect {m : ℕ} {s : Set ((Fin m → K) → K)} (a : K)
    {f : (Fin m → K) → K} (hf : f ∈ s) :
    Synthesis (arithInterpretation K) s {fun x ↦ a * f x} 2 :=
  Synthesis.combine (Synthesis.arith_const (constant := id) a) (Synthesis.of_mem hf)
    (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))

private def HasRectCircuit (P Q R s : ℕ) : Prop :=
  ∃ C : Circuit (arithSignature K) (P * Q + Q * R) (P * R),
    ComputesRectMatMul K C ∧ C.size ≤ s

private lemma HasRectCircuit.congr {P Q R P' Q' R' s : ℕ}
    (hP : P = P') (hQ : Q = Q') (hR : R = R')
    (hC : HasRectCircuit (K := K) P Q R s) :
    HasRectCircuit (K := K) P' Q' R' s := by
  subst hP; subst hQ; subst hR; exact hC

/-- Trivial rectangular matrix multiplication circuit of size at most `2 * P * Q * R + 1`. -/
theorem exists_rectCircuit_trivial (P Q R : ℕ) :
    ∃ C : Circuit (arithSignature K) (P * Q + Q * R) (P * R),
      ComputesRectMatMul K C ∧ C.size ≤ 2 * P * Q * R + 1 := by
  refine exists_computesRectMatMul_of_synthesis (P := P) (Q := Q) (R := R) ?_
  have h0 : (fun _ ↦ (0 : K)) ∈ inputs (P * Q + Q * R) ∪ {fun _ ↦ (0 : K)} :=
    Set.mem_union_right _ rfl
  have hentry (t : Fin (P * R)) :
      Synthesis (arithInterpretation K) (inputs (P * Q + Q * R) ∪ {fun _ ↦ (0 : K)})
        {rectMatMulFun P Q R t} (Q * 2) := by
    have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin Q))
      (fun j x ↦ rectLeftMatrix x (finProdFinEquiv.symm t).1 j *
        rectRightMatrix x j (finProdFinEquiv.symm t).2) (fun _ ↦ 1) h0 fun j _ ↦
      Synthesis.arith_mul (Set.mem_union_left _ (rectLeftMatrix_mem_inputs _ _))
        (Set.mem_union_left _ (rectRightMatrix_mem_inputs _ _))
    refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) (by simp)
    funext x
    simp only [rectMatMulFun, rectEntry, Matrix.mul_apply]
  have := synthesis_zero_rect.trans (Synthesis.family _ _ hentry)
  refine this.mono Set.Subset.rfl Set.Subset.rfl ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : 1 + P * R * (Q * 2) = 2 * P * Q * R + 1 := by ring
  omega

/-- Zero padding of a rectangular `P × Q` matrix to size `P' × Q'`. -/
private def padRectMatrix {P Q : ℕ} (P' Q' : ℕ) (A : Matrix (Fin P) (Fin Q) K) :
    Matrix (Fin P') (Fin Q') K :=
  Matrix.of fun i j ↦ if h : i.val < P ∧ j.val < Q then A ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

private lemma padRectMatrix_castLE {P Q P' Q' : ℕ} (hP : P ≤ P') (hQ : Q ≤ Q')
    (A : Matrix (Fin P) (Fin Q) K) (i : Fin P) (j : Fin Q) :
    padRectMatrix P' Q' A (Fin.castLE hP i) (Fin.castLE hQ j) = A i j := by
  rw [padRectMatrix, Matrix.of_apply, dite_eq_left ⟨i.isLt, j.isLt⟩]
  rfl

private lemma padRectMatrix_mul {P Q R P' Q' R' : ℕ} (hP : P ≤ P') (hQ : Q ≤ Q') (hR : R ≤ R')
    (A : Matrix (Fin P) (Fin Q) K) (B : Matrix (Fin Q) (Fin R) K) (i : Fin P) (k : Fin R) :
    (padRectMatrix P' Q' A * padRectMatrix Q' R' B) (Fin.castLE hP i) (Fin.castLE hR k) =
      (A * B) i k := by
  simp only [Matrix.mul_apply]
  symm
  calc ∑ j : Fin Q, A i j * B j k
      = ∑ j : Fin Q, padRectMatrix P' Q' A (Fin.castLE hP i) (Fin.castLE hQ j) *
          padRectMatrix Q' R' B (Fin.castLE hQ j) (Fin.castLE hR k) := by
        simp only [padRectMatrix_castLE]
    _ = ∑ j ∈ (Finset.univ : Finset (Fin Q)).map (Fin.castLEEmb hQ),
          padRectMatrix P' Q' A (Fin.castLE hP i) j *
            padRectMatrix Q' R' B j (Fin.castLE hR k) := by
        rw [Finset.sum_map]; rfl
    _ = ∑ j : Fin Q', padRectMatrix P' Q' A (Fin.castLE hP i) j *
          padRectMatrix Q' R' B j (Fin.castLE hR k) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hjQ : ¬ j.val < Q := fun h ↦ hj (Finset.mem_map.2 ⟨⟨j.val, h⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)
        simp [padRectMatrix, hjQ]

/-- **Rectangular zero-padding**: a circuit of size `s` for `(P' × Q') × (Q' × R')` yields a
circuit of size at most `s + 1` for `(P × Q) × (Q × R)` whenever `P ≤ P'`, `Q ≤ Q'`, `R ≤ R'`. -/
theorem exists_rectCircuit_of_le {P Q R P' Q' R' s : ℕ}
    (hP : P ≤ P') (hQ : Q ≤ Q') (hR : R ≤ R')
    {C : Circuit (arithSignature K) (P' * Q' + Q' * R') (P' * R')}
    (hC : ComputesRectMatMul K C) (hs : C.size ≤ s) :
    ∃ C' : Circuit (arithSignature K) (P * Q + Q * R) (P * R),
      ComputesRectMatMul K C' ∧ C'.size ≤ s + 1 := by
  classical
  refine exists_computesRectMatMul_of_synthesis (P := P) (Q := Q) (R := R) ?_
  let g : Fin (P' * Q' + Q' * R') → (Fin (P * Q + Q * R) → K) → K := fun i x ↦
    rectMatrixInputs K (padRectMatrix P' Q' (rectLeftMatrix x))
      (padRectMatrix Q' R' (rectRightMatrix x)) i
  have hg : ∀ i, g i ∈ inputs (P * Q + Q * R) ∪ {fun _ ↦ (0 : K)} := by
    intro i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · by_cases h : (finProdFinEquiv.symm i).1.val < P ∧ (finProdFinEquiv.symm i).2.val < Q
      · refine Set.mem_union_left _ ?_
        convert rectLeftMatrix_mem_inputs (K := K) (P := P) (Q := Q) (R := R)
          ⟨_, h.1⟩ ⟨_, h.2⟩ using 1
        funext x
        simp only [g, rectMatrixInputs, Fin.append_left, rectEntry, padRectMatrix,
          Matrix.of_apply, dite_eq_left h]
      · exact Or.inr (funext fun x ↦ by
          simp only [g, rectMatrixInputs, Fin.append_left, rectEntry, padRectMatrix,
            Matrix.of_apply, dite_eq_right h])
    · by_cases h : (finProdFinEquiv.symm i).1.val < Q ∧ (finProdFinEquiv.symm i).2.val < R
      · refine Set.mem_union_left _ ?_
        convert rectRightMatrix_mem_inputs (K := K) (P := P) (Q := Q) (R := R)
          ⟨_, h.1⟩ ⟨_, h.2⟩ using 1
        funext x
        simp only [g, rectMatrixInputs, Fin.append_right, rectEntry, padRectMatrix,
          Matrix.of_apply, dite_eq_left h]
      · exact Or.inr (funext fun x ↦ by
          simp only [g, rectMatrixInputs, Fin.append_right, rectEntry, padRectMatrix,
            Matrix.of_apply, dite_eq_right h])
  have := synthesis_zero_rect.comp (Synthesis.circuit (I := arithInterpretation K) C g hg)
  refine this.mono Set.Subset.rfl ?_ (by omega)
  rintro _ ⟨t, rfl⟩
  refine Set.mem_union_right _ ⟨finProdFinEquiv (Fin.castLE hP (finProdFinEquiv.symm t).1,
    Fin.castLE hR (finProdFinEquiv.symm t).2), ?_⟩
  funext x
  beta_reduce
  have h1 : (fun i ↦ g i x) =
      rectMatrixInputs K (padRectMatrix P' Q' (rectLeftMatrix x))
        (padRectMatrix Q' R' (rectRightMatrix x)) := rfl
  rw [h1, hC]
  simp only [rectMatMulFun, rectEntry, Equiv.symm_apply_apply]
  exact padRectMatrix_mul hP hQ hR (rectLeftMatrix x) (rectRightMatrix x) _ _

/-- The trivial exponent `p + q + r` is always admissible for `p, q, r ≥ 0`. -/
theorem rectAdmissibleExponent_sum {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    RectAdmissibleExponent K p q r (p + q + r) := by
  intro ε hε
  refine ⟨17, by norm_num, fun n hn ↦ ?_⟩
  dsimp only
  set P := Nat.ceil ((n : ℝ) ^ p)
  set Q := Nat.ceil ((n : ℝ) ^ q)
  set R := Nat.ceil ((n : ℝ) ^ r)
  obtain ⟨C, hcomp, hsize⟩ := exists_rectCircuit_trivial (K := K) P Q R
  refine ⟨C, hcomp, ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (1 : ℝ) ≤ (n : ℝ) ^ p := Real.one_le_rpow hn1 hp
  have hnq : (1 : ℝ) ≤ (n : ℝ) ^ q := Real.one_le_rpow hn1 hq
  have hnr : (1 : ℝ) ≤ (n : ℝ) ^ r := Real.one_le_rpow hn1 hr
  have hP : (P : ℝ) ≤ 2 * (n : ℝ) ^ p := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ p)).le
    linarith
  have hQ : (Q : ℝ) ≤ 2 * (n : ℝ) ^ q := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ q)).le
    linarith
  have hR : (R : ℝ) ≤ 2 * (n : ℝ) ^ r := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ r)).le
    linarith
  have hPQR : (P : ℝ) * Q * R ≤ 8 * (n : ℝ) ^ (p + q + r) := by
    have hprod : (n : ℝ) ^ p * (n : ℝ) ^ q * (n : ℝ) ^ r = (n : ℝ) ^ (p + q + r) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    rw [← hprod]
    have h1 : (P : ℝ) * Q ≤ (2 * (n : ℝ) ^ p) * (2 * (n : ℝ) ^ q) :=
      mul_le_mul hP hQ (Nat.cast_nonneg _) (by positivity)
    have h2 : (P : ℝ) * Q * R ≤ ((2 * (n : ℝ) ^ p) * (2 * (n : ℝ) ^ q)) * (2 * (n : ℝ) ^ r) :=
      mul_le_mul h1 hR (Nat.cast_nonneg _) (by positivity)
    linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (p + q + r) := Real.one_le_rpow hn1 (by linarith)
  have hmono : (n : ℝ) ^ (p + q + r) ≤ (n : ℝ) ^ (p + q + r + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc (C.size : ℝ) ≤ ((2 * P * Q * R + 1 : ℕ) : ℝ) := by exact_mod_cast hsize
    _ = 2 * ((P : ℝ) * Q * R) + 1 := by push_cast; ring
    _ ≤ 16 * (n : ℝ) ^ (p + q + r) + 1 := by linarith
    _ ≤ 17 * (n : ℝ) ^ (p + q + r) := by linarith
    _ ≤ 17 * (n : ℝ) ^ (p + q + r + ε) := by linarith

/-! ### 3. Rectangular Block Recursion -/

private lemma bil_unit_rect {r : ℕ} (u w : Fin r → K) (ν : Fin r) :
    (unit r : Tensor K _ _ _).bil u w ν = u ν * w ν := by
  simp [Tensor.bil, unit_apply, ite_and, ite_mul, Finset.sum_ite_eq']

private lemma exists_rect_encoders {U V W r : ℕ} (hr : Rank r (mm U V W : Tensor K _ _ _)) :
    ∃ (α : Matrix (Fin r) (Fin U × Fin V) K) (β : Matrix (Fin r) (Fin V × Fin W) K)
      (γ : Matrix (Fin U × Fin W) (Fin r) K),
      ∀ (A : Fin U × Fin V → K) (B : Fin V × Fin W → K) (c : Fin U × Fin W),
        ∑ j, A (c.1, j) * B (j, c.2) =
          ∑ ν, γ c ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y)) := by
  obtain ⟨α, β, γ, h⟩ := hr
  refine ⟨α, β, γ, fun A B c ↦ ?_⟩
  have := congrFun (congrArg (fun T : Tensor K _ _ _ ↦ T.bil A B) h) c
  simp only [bil_restrict, bil_mm, Matrix.mulVec, dotProduct, bil_unit_rect] at this
  exact this.symm

private def rectEncodeLeft {U V P Q r : ℕ} (α : Matrix (Fin r) (Fin U × Fin V) K) (ν : Fin r)
    (A : Matrix (Fin (U * P)) (Fin (V * Q)) K) : Matrix (Fin P) (Fin Q) K :=
  Matrix.of fun a l ↦ ∑ p : Fin U × Fin V,
    α ν p * A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l))

private def rectEncodeRight {V W Q R r : ℕ} (β : Matrix (Fin r) (Fin V × Fin W) K) (ν : Fin r)
    (B : Matrix (Fin (V * Q)) (Fin (W * R)) K) : Matrix (Fin Q) (Fin R) K :=
  Matrix.of fun l b ↦ ∑ q : Fin V × Fin W,
    β ν q * B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b))

private lemma rect_mul_apply_eq_sum_encode {U V W P Q R r : ℕ}
    {α : Matrix (Fin r) (Fin U × Fin V) K} {β : Matrix (Fin r) (Fin V × Fin W) K}
    {γ : Matrix (Fin U × Fin W) (Fin r) K}
    (hid : ∀ (A : Fin U × Fin V → K) (B : Fin V × Fin W → K) (c : Fin U × Fin W),
      ∑ j, A (c.1, j) * B (j, c.2) = ∑ ν, γ c ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y)))
    (A : Matrix (Fin (U * P)) (Fin (V * Q)) K) (B : Matrix (Fin (V * Q)) (Fin (W * R)) K)
    (i : Fin U) (k : Fin W) (a : Fin P) (b : Fin R) :
    (A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
      ∑ ν, γ (i, k) ν * (rectEncodeLeft α ν A * rectEncodeRight β ν B) a b := by
  have h1 : (A * B) (finProdFinEquiv (i, a)) (finProdFinEquiv (k, b)) =
      ∑ l : Fin Q, ∑ j : Fin V, A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, l)) *
        B (finProdFinEquiv (j, l)) (finProdFinEquiv (k, b)) := by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have h2 : ∀ ν, (rectEncodeLeft α ν A * rectEncodeRight β ν B) a b =
      ∑ l : Fin Q, (∑ p, α ν p * A (finProdFinEquiv (p.1, a)) (finProdFinEquiv (p.2, l))) *
        (∑ q, β ν q * B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b))) := fun ν ↦ by
    simp only [Matrix.mul_apply, rectEncodeLeft, rectEncodeRight, Matrix.of_apply]
  simp only [h1, h2]
  conv_rhs => enter [2, ν]; rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ hid (fun p ↦ A (finProdFinEquiv (p.1, a))
    (finProdFinEquiv (p.2, l))) (fun q ↦ B (finProdFinEquiv (q.1, l)) (finProdFinEquiv (q.2, b)))
    (i, k)

private def rectEncInputs {U V W P Q R r : ℕ}
    (α : Matrix (Fin r) (Fin U × Fin V) K) (β : Matrix (Fin r) (Fin V × Fin W) K)
    (ν : Fin r) (i : Fin (P * Q + Q * R))
    (x : Fin (U * P * (V * Q) + V * Q * (W * R)) → K) : K :=
  rectMatrixInputs K (rectEncodeLeft α ν (rectLeftMatrix x))
    (rectEncodeRight β ν (rectRightMatrix x)) i

private lemma synthesis_rectEncInputs_left {U V W P Q R r : ℕ}
    (α : Matrix (Fin r) (Fin U × Fin V) K) (β : Matrix (Fin r) (Fin V × Fin W) K)
    (ν : Fin r) (i : Fin (P * Q)) :
    Synthesis (arithInterpretation K)
      (inputs (U * P * (V * Q) + V * Q * (W * R)) ∪ {fun _ ↦ (0 : K)})
      {rectEncInputs α β ν (Fin.castAdd (Q * R) i)}
      (∑ _p : Fin U × Fin V, (2 + 1)) := by
  have h0 : (fun _ ↦ (0 : K)) ∈
      inputs (U * P * (V * Q) + V * Q * (W * R)) ∪ {fun _ ↦ (0 : K)} :=
    Set.mem_union_right _ rfl
  have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin U × Fin V))
    (fun p x ↦ α ν p * rectLeftMatrix x (finProdFinEquiv (p.1, (finProdFinEquiv.symm i).1))
      (finProdFinEquiv (p.2, (finProdFinEquiv.symm i).2))) (fun _ ↦ 2) h0 fun p _ ↦
      synthesis_const_mul_rect (α ν p) (Set.mem_union_left _ (rectLeftMatrix_mem_inputs _ _))
  refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
  funext x
  simp only [rectEncInputs, rectMatrixInputs, Fin.append_left, rectEntry, rectEncodeLeft,
    Matrix.of_apply]

private lemma synthesis_rectEncInputs_right {U V W P Q R r : ℕ}
    (α : Matrix (Fin r) (Fin U × Fin V) K) (β : Matrix (Fin r) (Fin V × Fin W) K)
    (ν : Fin r) (i : Fin (Q * R)) :
    Synthesis (arithInterpretation K)
      (inputs (U * P * (V * Q) + V * Q * (W * R)) ∪ {fun _ ↦ (0 : K)})
      {rectEncInputs α β ν (Fin.natAdd (P * Q) i)}
      (∑ _q : Fin V × Fin W, (2 + 1)) := by
  have h0 : (fun _ ↦ (0 : K)) ∈
      inputs (U * P * (V * Q) + V * Q * (W * R)) ∪ {fun _ ↦ (0 : K)} :=
    Set.mem_union_right _ rfl
  have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin V × Fin W))
    (fun q x ↦ β ν q * rectRightMatrix x (finProdFinEquiv (q.1, (finProdFinEquiv.symm i).1))
      (finProdFinEquiv (q.2, (finProdFinEquiv.symm i).2))) (fun _ ↦ 2) h0 fun q _ ↦
      synthesis_const_mul_rect (β ν q) (Set.mem_union_left _ (rectRightMatrix_mem_inputs _ _))
  refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
  funext x
  simp only [rectEncInputs, rectMatrixInputs, Fin.append_right, rectEntry, rectEncodeRight,
    Matrix.of_apply]

private def rectBlockProd {U V W P Q R r : ℕ}
    (α : Matrix (Fin r) (Fin U × Fin V) K) (β : Matrix (Fin r) (Fin V × Fin W) K)
    (ν : Fin r) (t : Fin (P * R)) (x : Fin (U * P * (V * Q) + V * Q * (W * R)) → K) : K :=
  rectEntry K (rectEncodeLeft α ν (rectLeftMatrix x) * rectEncodeRight β ν (rectRightMatrix x)) t

private lemma synthesis_rectBlockProd {U V W P Q R r : ℕ}
    {α : Matrix (Fin r) (Fin U × Fin V) K} {β : Matrix (Fin r) (Fin V × Fin W) K}
    (ν : Fin r) {C : Circuit (arithSignature K) (P * Q + Q * R) (P * R)}
    (hC : ComputesRectMatMul K C)
    {s : Set ((Fin (U * P * (V * Q) + V * Q * (W * R)) → K) → K)}
    (hs : ∀ i, rectEncInputs α β ν i ∈ s) :
    Synthesis (arithInterpretation K) s (Set.range (rectBlockProd α β ν)) C.size := by
  have := Synthesis.circuit (I := arithInterpretation K) C (rectEncInputs α β ν) hs
  refine this.mono Set.Subset.rfl (le_of_eq ?_) le_rfl
  congr 1 with t x : 2
  simp only [rectBlockProd]
  rw [← congrFun (hC (rectEncodeLeft α ν (rectLeftMatrix x))
    (rectEncodeRight β ν (rectRightMatrix x))) t]
  rfl

private lemma rectMatMulFun_eq_sum {U V W P Q R r : ℕ}
    {α : Matrix (Fin r) (Fin U × Fin V) K} {β : Matrix (Fin r) (Fin V × Fin W) K}
    {γ : Matrix (Fin U × Fin W) (Fin r) K}
    (hid : ∀ (A : Fin U × Fin V → K) (B : Fin V × Fin W → K) (c : Fin U × Fin W),
      ∑ j, A (c.1, j) * B (j, c.2) = ∑ ν, γ c ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y)))
    (t : Fin (U * P * (W * R))) (x : Fin (U * P * (V * Q) + V * Q * (W * R)) → K) :
    rectMatMulFun (U * P) (V * Q) (W * R) t x =
      ∑ ν, γ ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1,
          (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1) ν *
        rectBlockProd α β ν (finProdFinEquiv
          ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2,
           (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2)) x := by
  simp only [rectMatMulFun, rectBlockProd, rectEntry, Equiv.symm_apply_apply]
  conv_lhs =>
    rw [← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).1,
        ← finProdFinEquiv.apply_symm_apply (finProdFinEquiv.symm t).2]
  exact rect_mul_apply_eq_sum_encode hid _ _ _ _ _ _

private lemma synthesis_rectMatMulFun_decode {U V W P Q R r : ℕ}
    {α : Matrix (Fin r) (Fin U × Fin V) K} {β : Matrix (Fin r) (Fin V × Fin W) K}
    {γ : Matrix (Fin U × Fin W) (Fin r) K}
    (hid : ∀ (A : Fin U × Fin V → K) (B : Fin V × Fin W → K) (c : Fin U × Fin W),
      ∑ j, A (c.1, j) * B (j, c.2) = ∑ ν, γ c ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y)))
    {s : Set ((Fin (U * P * (V * Q) + V * Q * (W * R)) → K) → K)}
    (h0 : (fun _ ↦ (0 : K)) ∈ s)
    (hbp : ∀ ν t, rectBlockProd (P := P) (Q := Q) (R := R) α β ν t ∈ s) :
    Synthesis (arithInterpretation K) s
      (Set.range (rectMatMulFun (U * P) (V * Q) (W * R)))
      (∑ _t : Fin (U * P * (W * R)), ∑ _ν : Fin r, (2 + 1)) := by
  refine Synthesis.family _ _ fun t ↦ ?_
  have := Synthesis.arith_sum (constant := id) (Finset.univ : Finset (Fin r))
    (fun ν x ↦ γ ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).1,
        (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1) ν *
      rectBlockProd α β ν (finProdFinEquiv
        ((finProdFinEquiv.symm (finProdFinEquiv.symm t).1).2,
         (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2)) x) (fun _ ↦ 2) h0 fun ν _ ↦
      synthesis_const_mul_rect _ (hbp ν _)
  refine this.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
  funext x
  exact rectMatMulFun_eq_sum hid t x

private lemma synthesis_chain5 {σ : Signature} {U : Type*} {I : Interpretation σ U} {n : ℕ}
    {s₀ s₁ s₂L s₂R s₃ s₄ : Set ((Fin n → U) → U)} {c₀ c₁L c₁R c₂ c₃ : ℕ}
    (h₀ : Synthesis I s₀ s₁ c₀)
    (h₁L : Synthesis I (s₀ ∪ s₁) s₂L c₁L)
    (h₁R : Synthesis I (s₀ ∪ s₁) s₂R c₁R)
    (h₂ : Synthesis I (s₀ ∪ (s₁ ∪ (s₂L ∪ s₂R))) s₃ c₂)
    (h₃ : Synthesis I (s₀ ∪ (s₁ ∪ (s₂L ∪ s₂R) ∪ s₃)) s₄ c₃) :
    Synthesis I s₀ s₄ (c₀ + (c₁L + c₁R) + c₂ + c₃) :=
  (((h₀.comp (h₁L.union h₁R)).comp h₂).comp h₃).mono Set.Subset.rfl Set.subset_union_right le_rfl

private lemma rectCircuit_mul_cost_le {U V W P Q R r c s : ℕ} (hc : c ≤ s) :
    1 + (r * (P * Q) * (U * V * 3) + r * (Q * R) * (V * W * 3)) +
      r * c + U * P * (W * R) * (r * 3) ≤
    r * s + 3 * r * (U * P * (V * Q) + V * Q * (W * R) + U * P * (W * R)) + 1 := by
  have h1 : r * (P * Q) * (U * V * 3) = 3 * r * (U * P * (V * Q)) := by ring
  have h2 : r * (Q * R) * (V * W * 3) = 3 * r * (V * Q * (W * R)) := by ring
  have h3 : U * P * (W * R) * (r * 3) = 3 * r * (U * P * (W * R)) := by ring
  have h4 : r * c ≤ r * s := Nat.mul_le_mul_left r hc
  have h5 : 3 * r * (U * P * (V * Q) + V * Q * (W * R) + U * P * (W * R)) =
      3 * r * (U * P * (V * Q)) + 3 * r * (V * Q * (W * R)) + 3 * r * (U * P * (W * R)) := by
    simp only [mul_add]
  rw [h1, h2, h3, h5]
  omega

/-- **Rectangular block step**: combining a rank-`r` bilinear algorithm for `mm U V W` with a
size-`s` circuit for `(P, Q, R)` produces a circuit for `(U*P, V*Q, W*R)` of size at most
`r * s + 3 * r * (U*P*(V*Q) + V*Q*(W*R) + U*P*(W*R)) + 1`. -/
private lemma hasRectCircuit_mul {U V W P Q R r s : ℕ}
    {α : Matrix (Fin r) (Fin U × Fin V) K} {β : Matrix (Fin r) (Fin V × Fin W) K}
    {γ : Matrix (Fin U × Fin W) (Fin r) K}
    (hid : ∀ (A : Fin U × Fin V → K) (B : Fin V × Fin W → K) (c : Fin U × Fin W),
      ∑ j, A (c.1, j) * B (j, c.2) = ∑ ν, γ c ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y)))
    (hm : HasRectCircuit (K := K) P Q R s) :
    HasRectCircuit (K := K) (U * P) (V * Q) (W * R)
      (r * s + 3 * r * (U * P * (V * Q) + V * Q * (W * R) + U * P * (W * R)) + 1) := by
  classical
  obtain ⟨C, hC, hs⟩ := hm
  refine exists_computesRectMatMul_of_synthesis (P := U * P) (Q := V * Q) (R := W * R) ?_
  let s₀ := inputs (U * P * (V * Q) + V * Q * (W * R)) (U := K)
  let s₁ : Set ((Fin (U * P * (V * Q) + V * Q * (W * R)) → K) → K) := {fun _ ↦ 0}
  let s₂L := Set.range fun p : Fin r × Fin (P * Q) ↦
    rectEncInputs α β p.1 (Fin.castAdd (Q * R) p.2)
  let s₂R := Set.range fun p : Fin r × Fin (Q * R) ↦
    rectEncInputs α β p.1 (Fin.natAdd (P * Q) p.2)
  let s₃ : Set ((Fin (U * P * (V * Q) + V * Q * (W * R)) → K) → K) :=
    ⋃ ν, Set.range (rectBlockProd (P := P) (Q := Q) (R := R) α β ν)
  have hS₀ : Synthesis (arithInterpretation K) s₀ s₁ 1 :=
    synthesis_zero_rect (K := K) (m := U * P * (V * Q) + V * Q * (W * R))
  have hS₁L : Synthesis (arithInterpretation K) (s₀ ∪ s₁) s₂L (r * (P * Q) * (U * V * 3)) :=
    (Synthesis.family
      (fun p : Fin r × Fin (P * Q) ↦ rectEncInputs α β p.1 (Fin.castAdd (Q * R) p.2))
      (fun _ ↦ ∑ _q : Fin U × Fin V, (2 + 1))
      fun p ↦ synthesis_rectEncInputs_left α β p.1 p.2).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
  have hS₁R : Synthesis (arithInterpretation K) (s₀ ∪ s₁) s₂R (r * (Q * R) * (V * W * 3)) :=
    (Synthesis.family
      (fun p : Fin r × Fin (Q * R) ↦ rectEncInputs α β p.1 (Fin.natAdd (P * Q) p.2))
      (fun _ ↦ ∑ _q : Fin V × Fin W, (2 + 1))
      fun p ↦ synthesis_rectEncInputs_right α β p.1 p.2).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
  have henc : ∀ ν i, rectEncInputs α β ν i ∈ s₀ ∪ (s₁ ∪ (s₂L ∪ s₂R)) := by
    intro ν i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact Or.inr (Or.inr (Or.inl ⟨(ν, j), rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(ν, j), rfl⟩))
  have hS₂ : Synthesis (arithInterpretation K) (s₀ ∪ (s₁ ∪ (s₂L ∪ s₂R))) s₃ (r * C.size) :=
    (Synthesis.iUnion
      (fun ν : Fin r ↦ Set.range (rectBlockProd (P := P) (Q := Q) (R := R) α β ν))
      (fun _ ↦ C.size)
      fun ν ↦ synthesis_rectBlockProd ν hC (henc ν)).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
  have h0 : (fun _ ↦ (0 : K)) ∈ s₀ ∪ (s₁ ∪ (s₂L ∪ s₂R) ∪ s₃) :=
    Or.inr (Or.inl (Or.inl rfl))
  have hbp : ∀ ν t, rectBlockProd (P := P) (Q := Q) (R := R) α β ν t ∈
      s₀ ∪ (s₁ ∪ (s₂L ∪ s₂R) ∪ s₃) := fun ν t ↦
    Or.inr (Or.inr (Set.mem_iUnion.2 ⟨ν, t, rfl⟩))
  have hS₃ : Synthesis (arithInterpretation K) (s₀ ∪ (s₁ ∪ (s₂L ∪ s₂R) ∪ s₃))
      (Set.range (rectMatMulFun (U * P) (V * Q) (W * R))) (U * P * (W * R) * (r * 3)) :=
    (synthesis_rectMatMulFun_decode hid h0 hbp).mono Set.Subset.rfl Set.Subset.rfl (by simp)
  exact (synthesis_chain5 hS₀ hS₁L hS₁R hS₂ hS₃).mono Set.Subset.rfl Set.Subset.rfl
    (rectCircuit_mul_cost_le hs)

end RectCircuitHelpers

/-! ### 4. Bilinear Rank Lower Bounds and Rectangular Block Recursion Theorem -/

section RankLowerAndRecursion

variable [Field K]

/-- Every bilinear algorithm of rank `r` for `mm U V W` with `1 ≤ V` satisfies `U * W ≤ r`
(since the output space `K^{U × W}` lies in the range of the decoder `γ : K^r → K^{U × W}`). -/
theorem mul_le_of_rank_mm {U V W r : ℕ} (hV : 1 ≤ V)
    (hr : Rank r (mm U V W : Tensor K _ _ _)) : U * W ≤ r := by
  classical
  obtain ⟨α, β, γ, hid⟩ := exists_rect_encoders hr
  have hsurj : LinearMap.range γ.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f = ∑ c : Fin U × Fin W, f c • Pi.single c (1 : K) := by
      ext c
      simp [Pi.single_apply]
    rw [hf]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
    let v0 : Fin V := ⟨0, hV⟩
    let A : Fin U × Fin V → K := fun x ↦ if x = (c.1, v0) then 1 else 0
    let B : Fin V × Fin W → K := fun y ↦ if y = (v0, c.2) then 1 else 0
    refine ⟨fun ν ↦ (∑ x, α ν x * A x) * (∑ y, β ν y * B y), ?_⟩
    funext c'
    change ∑ ν, γ c' ν * ((∑ x, α ν x * A x) * (∑ y, β ν y * B y)) =
      Pi.single (M := fun _ ↦ K) c (1 : K) c'
    rw [← hid A B c']
    simp only [A, B, Prod.mk.injEq, mul_ite, mul_one, mul_zero, Pi.single_apply]
    by_cases h1 : c'.1 = c.1 <;> by_cases h2 : c'.2 = c.2
    · have hc : c' = c := Prod.ext h1 h2
      simp [hc]
    · have hc : c' ≠ c := fun h ↦ h2 (congrArg Prod.snd h)
      simp [h2, hc]
    · have hc : c' ≠ c := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h1, hc]
    · have hc : c' ≠ c := fun h ↦ h1 (congrArg Prod.fst h)
      simp [h2, hc]
  have hfin := LinearMap.finrank_range_le γ.mulVecLin
  rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hfin
  exact hfin

/-- All three pairwise dimension products `U * V`, `V * W`, `U * W` are bounded by `r` whenever
`Tensor.Rank r (Tensor.mm U V W)` and `1 ≤ U, V, W`. -/
theorem pairwise_mul_le_of_rank_mm {U V W r : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hr : Rank r (mm U V W : Tensor K _ _ _)) :
    U * V ≤ r ∧ V * W ≤ r ∧ U * W ≤ r := by
  have hUW : U * W ≤ r := mul_le_of_rank_mm hV hr
  have h13 : Rank r (mm U W V : Tensor K _ _ _) := by
    have h := hr.swap13
    rw [swap13_mm] at h
    exact h.of_isRestriction (isRestriction_of_reindex _ _ _ _)
  have hUV : U * V ≤ r := mul_le_of_rank_mm hW h13
  have h12 : Rank r (mm W V U : Tensor K _ _ _) := by
    have h := hr.swap12
    rw [swap12_mm] at h
    exact h.of_isRestriction (isRestriction_of_reindex _ _ _ _)
  have h1213 : Rank r (mm W U V : Tensor K _ _ _) := by
    have h := h12.swap13
    rw [swap13_mm] at h
    exact h.of_isRestriction (isRestriction_of_reindex _ _ _ _)
  have hWV : W * V ≤ r := mul_le_of_rank_mm hU h1213
  exact ⟨hUV, by simpa [mul_comm] using hWV, hUW⟩

/-- **Rectangular block recursion**: any bilinear algorithm `Tensor.Rank r₀ (Tensor.mm U V W)`
with `1 ≤ U, V, W` and base `B > 1` satisfying `B^p ≤ U`, `B^q ≤ V`, `B^r ≤ W`, and `r₀ ≤ B^τ`
implies `RectAdmissibleExponent K p q r τ`. -/
theorem rectAdmissibleExponent_of_rank {U V W r₀ : ℕ} {B p q r τ : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hB : 1 < B)
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hW1 : 1 ≤ W)
    (hU : B ^ p ≤ U) (hV : B ^ q ≤ V) (hW : B ^ r ≤ W)
    (hrank : Rank r₀ (mm U V W : Tensor K _ _ _)) (hτ : (r₀ : ℝ) ≤ B ^ τ) :
    RectAdmissibleExponent K p q r τ := by
  classical
  obtain ⟨α, β, γ, hid⟩ := exists_rect_encoders hrank
  obtain ⟨hUV, hVW, hUW⟩ := pairwise_mul_le_of_rank_mm hU1 hV1 hW1 hrank
  have hr₀1 : (1 : ℝ) ≤ r₀ := by
    have : 1 ≤ U * W := Nat.mul_le_mul hU1 hW1
    exact_mod_cast this.trans hUW
  have hB0 : 0 < B := by linarith
  have hlogB : 0 < Real.log B := Real.log_pos hB
  have hτ0 : 0 ≤ τ := by
    by_contra hneg
    push Not at hneg
    have hlt : B ^ τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB hneg
    linarith
  intro ε hε
  set R : ℝ := B ^ (τ + ε) with hR_def
  have hrR : (r₀ : ℝ) < R :=
    hτ.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hB (by linarith))
  have hR1 : 1 ≤ R := hr₀1.trans hrR.le
  have hR0 : 0 < R := by linarith
  have hRr : 0 < R - r₀ := by linarith
  have hUVR : (U : ℝ) * V ≤ R := by
    have : ((U * V : ℕ) : ℝ) ≤ r₀ := by exact_mod_cast hUV
    push_cast at this; linarith
  have hVWR : (V : ℝ) * W ≤ R := by
    have : ((V * W : ℕ) : ℝ) ≤ r₀ := by exact_mod_cast hVW
    push_cast at this; linarith
  have hUWR : (U : ℝ) * W ≤ R := by
    have : ((U * W : ℕ) : ℝ) ≤ r₀ := by exact_mod_cast hUW
    push_cast at this; linarith
  set Cc : ℝ := (9 * (r₀ : ℝ) + 1) * R / (R - r₀) + 3 with hCc_def
  have hCc3 : 3 ≤ Cc := le_add_of_nonneg_left (div_nonneg (by positivity) hRr.le)
  have hCc0 : 0 < Cc := by linarith
  have hCcR : (9 * (r₀ : ℝ) + 1) * R ≤ Cc * (R - r₀) := by
    rw [hCc_def, add_mul _ (3 : ℝ), div_mul_cancel₀ _ hRr.ne']
    linarith
  -- Step 1: circuits for `(U^j, V^j, W^j)` of size `≤ Cc * R^j`.
  have step : ∀ j : ℕ, ∃ s : ℕ,
      HasRectCircuit (K := K) (U ^ j) (V ^ j) (W ^ j) s ∧ (s : ℝ) ≤ Cc * R ^ j := by
    intro j
    induction j with
    | zero =>
      obtain ⟨C, hC, hCs⟩ := exists_rectCircuit_trivial (K := K) 1 1 1
      refine ⟨3, HasRectCircuit.congr (pow_zero U).symm (pow_zero V).symm (pow_zero W).symm
        ⟨C, hC, hCs.trans (by norm_num)⟩, ?_⟩
      simpa using hCc3
    | succ j ih =>
      obtain ⟨s, hs, hsR⟩ := ih
      refine ⟨_, HasRectCircuit.congr (pow_succ' U j).symm (pow_succ' V j).symm
        (pow_succ' W j).symm (hasRectCircuit_mul hid hs), ?_⟩
      have h1 : ((U : ℝ) * (U : ℝ) ^ j) * ((V : ℝ) * (V : ℝ) ^ j) ≤ R ^ (j + 1) := by
        rw [show ((U : ℝ) * (U : ℝ) ^ j) * ((V : ℝ) * (V : ℝ) ^ j) =
          ((U : ℝ) * V) ^ (j + 1) by ring]
        exact pow_le_pow_left₀ (by positivity) hUVR _
      have h2 : ((V : ℝ) * (V : ℝ) ^ j) * ((W : ℝ) * (W : ℝ) ^ j) ≤ R ^ (j + 1) := by
        rw [show ((V : ℝ) * (V : ℝ) ^ j) * ((W : ℝ) * (W : ℝ) ^ j) =
          ((V : ℝ) * W) ^ (j + 1) by ring]
        exact pow_le_pow_left₀ (by positivity) hVWR _
      have h3 : ((U : ℝ) * (U : ℝ) ^ j) * ((W : ℝ) * (W : ℝ) ^ j) ≤ R ^ (j + 1) := by
        rw [show ((U : ℝ) * (U : ℝ) ^ j) * ((W : ℝ) * (W : ℝ) ^ j) =
          ((U : ℝ) * W) ^ (j + 1) by ring]
        exact pow_le_pow_left₀ (by positivity) hUWR _
      have h4 : (1 : ℝ) ≤ R ^ (j + 1) := one_le_pow₀ hR1
      have h5 : (r₀ : ℝ) * (s : ℝ) ≤ (r₀ : ℝ) * (Cc * R ^ j) := by gcongr
      have h6 : (r₀ : ℝ) * (Cc * R ^ j) + (9 * (r₀ : ℝ) + 1) * R ^ (j + 1) ≤ Cc * R ^ (j + 1) := by
        have := mul_le_mul_of_nonneg_left hCcR (pow_nonneg hR0.le j)
        rw [pow_succ]
        nlinarith
      have hsum :
          (((r₀ * s + 3 * r₀ * (U * U ^ j * (V * V ^ j) + V * V ^ j * (W * W ^ j) +
            U * U ^ j * (W * W ^ j)) + 1 : ℕ) : ℝ)) =
          (r₀ : ℝ) * (s : ℝ) + 3 * (r₀ : ℝ) *
            (((U : ℝ) * (U : ℝ) ^ j) * ((V : ℝ) * (V : ℝ) ^ j) +
             ((V : ℝ) * (V : ℝ) ^ j) * ((W : ℝ) * (W : ℝ) ^ j) +
             ((U : ℝ) * (U : ℝ) ^ j) * ((W : ℝ) * (W : ℝ) ^ j)) + 1 := by
        push_cast; ring
      rw [hsum]
      nlinarith
  -- Step 2: pad arbitrary `n ≥ 1` to `j = ⌊log_B n⌋ + 1`.
  refine ⟨Cc * B ^ (τ + ε) + 1, by positivity, fun n hn ↦ ?_⟩
  dsimp only
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  set j : ℕ := Nat.floor (Real.log (n : ℝ) / Real.log B) + 1 with hj_def
  have hlt_j : Real.log (n : ℝ) / Real.log B < (j : ℝ) := by
    rw [hj_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hn_le_Bj : (n : ℝ) ≤ B ^ j := by
    have hlog_lt : Real.log (n : ℝ) < Real.log (B ^ j) := by
      rw [Real.log_pow]
      exact (div_lt_iff₀ hlogB).mp hlt_j
    exact le_of_lt ((Real.log_lt_log_iff hn0 (pow_pos hB0 j)).mp hlog_lt)
  have hBj_le : B ^ j ≤ B * (n : ℝ) := by
    have hfl : (Nat.floor (Real.log (n : ℝ) / Real.log B) : ℝ) ≤
        Real.log (n : ℝ) / Real.log B := Nat.floor_le (div_nonneg hlogn hlogB.le)
    have hlog_le : Real.log (B ^ (Nat.floor (Real.log (n : ℝ) / Real.log B))) ≤
        Real.log (n : ℝ) := by
      rw [Real.log_pow]
      exact (le_div_iff₀ hlogB).mp hfl
    have hpow_le : B ^ (Nat.floor (Real.log (n : ℝ) / Real.log B)) ≤ (n : ℝ) :=
      (Real.log_le_log_iff (pow_pos hB0 _) hn0).mp hlog_le
    rw [hj_def, pow_succ']
    exact mul_le_mul_of_nonneg_left hpow_le hB0.le
  have hP_le : Nat.ceil ((n : ℝ) ^ p) ≤ U ^ j := by
    rw [Nat.ceil_le]
    calc (n : ℝ) ^ p ≤ (B ^ j) ^ p := Real.rpow_le_rpow hn0.le hn_le_Bj hp
      _ = (B ^ p) ^ j := by
          rw [← Real.rpow_natCast B j, ← Real.rpow_mul hB0.le, mul_comm,
              Real.rpow_mul hB0.le, Real.rpow_natCast]
      _ ≤ (U : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hU j
      _ = ((U ^ j : ℕ) : ℝ) := by push_cast; rfl
  have hQ_le : Nat.ceil ((n : ℝ) ^ q) ≤ V ^ j := by
    rw [Nat.ceil_le]
    calc (n : ℝ) ^ q ≤ (B ^ j) ^ q := Real.rpow_le_rpow hn0.le hn_le_Bj hq
      _ = (B ^ q) ^ j := by
          rw [← Real.rpow_natCast B j, ← Real.rpow_mul hB0.le, mul_comm,
              Real.rpow_mul hB0.le, Real.rpow_natCast]
      _ ≤ (V : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hV j
      _ = ((V ^ j : ℕ) : ℝ) := by push_cast; rfl
  have hR_le : Nat.ceil ((n : ℝ) ^ r) ≤ W ^ j := by
    rw [Nat.ceil_le]
    calc (n : ℝ) ^ r ≤ (B ^ j) ^ r := Real.rpow_le_rpow hn0.le hn_le_Bj hr
      _ = (B ^ r) ^ j := by
          rw [← Real.rpow_natCast B j, ← Real.rpow_mul hB0.le, mul_comm,
              Real.rpow_mul hB0.le, Real.rpow_natCast]
      _ ≤ (W : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hW j
      _ = ((W ^ j : ℕ) : ℝ) := by push_cast; rfl
  obtain ⟨s, ⟨C₀, hC₀, hC₀s⟩, hsR⟩ := step j
  obtain ⟨C, hC, hCs⟩ := exists_rectCircuit_of_le hP_le hQ_le hR_le hC₀ hC₀s
  refine ⟨C, hC, ?_⟩
  have hRj : R ^ j = (B ^ j) ^ (τ + ε) := by
    rw [hR_def, ← Real.rpow_mul_natCast hB0.le, mul_comm,
        Real.rpow_natCast_mul hB0.le]
  have hBj_rpow : (B ^ j) ^ (τ + ε) ≤ (B * (n : ℝ)) ^ (τ + ε) :=
    Real.rpow_le_rpow (pow_nonneg hB0.le j) hBj_le (by linarith)
  have hn_rpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (τ + ε) := Real.one_le_rpow hn1 (by linarith)
  calc (C.size : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hCs
    _ ≤ Cc * R ^ j + 1 := by linarith
    _ ≤ Cc * (B * (n : ℝ)) ^ (τ + ε) + 1 := by
        rw [hRj]; exact add_le_add (mul_le_mul_of_nonneg_left hBj_rpow hCc0.le) le_rfl
    _ = Cc * B ^ (τ + ε) * (n : ℝ) ^ (τ + ε) + 1 := by
        rw [Real.mul_rpow hB0.le hn0.le]; ring
    _ ≤ (Cc * B ^ (τ + ε) + 1) * (n : ℝ) ^ (τ + ε) := by
        have : 0 ≤ Cc * B ^ (τ + ε) := by positivity
        nlinarith

end RankLowerAndRecursion

end

end Papers.arxiv_2308_11146
