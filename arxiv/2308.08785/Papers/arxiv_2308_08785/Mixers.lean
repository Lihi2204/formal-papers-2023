module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningyi Xie, Xinwei Lee, Dongsheng Cai,
   Yoshiyuki Saito, Nobuyoshi Asai, Hoong Chuin Lau, "A Feasibility-Preserved Quantum
   Approximate Solver for the Capacitated Vehicle Routing Problem", arXiv:2308.08785,
   https://arxiv.org/abs/2308.08785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08785.AOA
public import CslibFrontier.Foundations.Quantum.Clifford
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partialized Swap Mixers for Permutation Matrices (`main.tex:706-747`)

Formalization of Section 3.5.1 of Xie, Lee, Cai, Saito, Asai, and Lau
(`arXiv:2308.08785`, `main.tex:706-747`), covering the Partialized Mixer for permutation-matrix
encodings (`hadfield2019quantum`) and the X-mixer for unconstrained decision bits:

1. Raising/lowering operators $S^{\pm} = X \pm iY$ (`main.tex:724`) and their normalized
   counterparts $\sigma^{\pm} = \frac{1}{2}(X \pm iY)$ built directly on `Cslib.Quantum.pauliX`
   and `Cslib.Quantum.pauliY`.
2. Four-qubit swap terms $H_{S, \{i,j\}, \{u,v\}}$, partial row-swap Hamiltonians
   $H_{PS, \{i,j\}}$, complete-graph mixer $H_{\mathrm{complete}}$, ring mixer $H_{\mathrm{ring}}$,
   and decision-bit X-mixer $\sum_t X_{y_t}$ (`main.tex:721-735, 742`).
3. Exact row-swap action on permutation matrices (`partialSwapHamiltonian_mulVec_ket`,
   `normPartialSwapHamiltonian_mulVec_ket`) and a concrete $N = 2$ disproof of the literal
   printed equation $H_{PS, \{i,j\}}|x_i, x_j\rangle = |x_i, x_j\rangle$ at `main.tex:717`
   together with the factor-$16$ normalization shift from `main.tex:724`
   (`partialSwapHamiltonian_discrepancy_self`).
4. Feasibility preservation of every individual 4-qubit swap term
   (`swapTermHamiltonian_preserves_feasibleX`), the exact Partialized Mixer $U_M^{(PM)}(\beta)$
   (`main.tex:742`), and its first-order Trotterization (`main.tex:743`), proving
   $r_{\mathrm{feas}} = 1$ for both exact and Trotterized Partialized-Mixer CVRP AOA.

## Main definitions

- `pauliPlus`, `pauliMinus`, `sigmaPlus`, `sigmaMinus`: ladder operators $S^\pm = X \pm iY$ and
  $\sigma^\pm = \frac{1}{2}(X \pm iY)$.
- `singleEntryOp`, `singleDecisionOp`: single-qubit operator embeddings on `PermBits N` and
  `DecisionBits N`.
- `swapTermHamiltonian`, `normSwapTermHamiltonian`, `partialSwapHamiltonian`,
  `normPartialSwapHamiltonian`: 4-qubit swap and row-swap Hamiltonians (`main.tex:722-724`).
- `completeMixerHamiltonian`, `ringMixerHamiltonian`, `xMixerHamiltonian`: complete, ring,
  and X-mixer Hamiltonians (`main.tex:732-733, 742`).
- `partializedMixer`, `trotterPartializedMixer`: exact and Trotterized Partialized Mixer
  unitaries $U_M^{(PM)}(\beta)$ (`main.tex:742-743`).

## Main results

- `normPartialSwapHamiltonian_mulVec_ket`: $H_{PS, \{i,j\}}^{\mathrm{norm}} |x\rangle =
  |\mathrm{swapRows}_{i,j}(x)\rangle$ for every $x \in F_x$ and $i \neq j$.
- `partialSwapHamiltonian_mulVec_ket`: $H_{PS, \{i,j\}} |x\rangle =
  16 \cdot |\mathrm{swapRows}_{i,j}(x)\rangle$ under the literal unnormalized $S^\pm = X \pm iY$.
- `partialSwapHamiltonian_discrepancy_self`: concrete $N = 2$ counterexample refuting the
  literal equation $H_{PS, \{i,j\}}|x_i, x_j\rangle = |x_i, x_j\rangle$ (`main.tex:717`) and
  recording the factor-of-$16$ scale from `main.tex:724`.
- `swapTermHamiltonian_preserves_feasibleX`: every 4-qubit term $H_{S, \{i,j\}, \{u,v\}}$
  preserves `feasibleX N`.
- `partializedMixer_preserves_feasible`, `trotterPartializedMixer_preserves_feasible`: both
  exact and Trotterized Partialized Mixers preserve `feasibleSet N`.
- `cvrpUE_partializedAOA_feasibilityRatio_eq_one`,
  `cvrpUE_trotterPartializedAOA_feasibilityRatio_eq_one`: end-to-end $r_{\mathrm{feas}} = 1$
  and exact ancilla uncomputation for both Partialized-Mixer variants.
-/

public section

namespace Papers.arxiv_2308_08785

open Cslib.Quantum
open scoped Matrix

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

/-! ### Ladder Operators $S^\pm = X \pm iY$ and $\sigma^\pm = \frac{1}{2}(X \pm iY)$ -/

/-- Literal ladder operator $S^+ := X + iY$ from `main.tex:724` (equals $2|0\rangle\langle 1|$). -/
noncomputable def pauliPlus : Matrix Bool Bool ℂ :=
  Cslib.Quantum.pauliX + Complex.I • Cslib.Quantum.pauliY

/-- Literal ladder operator $S^- := X - iY$ from `main.tex:724` (equals $2|1\rangle\langle 0|$). -/
noncomputable def pauliMinus : Matrix Bool Bool ℂ :=
  Cslib.Quantum.pauliX - Complex.I • Cslib.Quantum.pauliY

/-- Normalized ladder operator $\sigma^+ := \frac{1}{2}(X + iY) = |0\rangle\langle 1|$. -/
noncomputable def sigmaPlus : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • pauliPlus

/-- Normalized ladder operator $\sigma^- := \frac{1}{2}(X - iY) = |1\rangle\langle 0|$. -/
noncomputable def sigmaMinus : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • pauliMinus

theorem pauliPlus_apply (r c : Bool) :
    pauliPlus r c = if r = false ∧ c = true then 2 else 0 := by
  unfold pauliPlus
  cases r <;> cases c <;> simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply]
  ring

theorem pauliMinus_apply (r c : Bool) :
    pauliMinus r c = if r = true ∧ c = false then 2 else 0 := by
  unfold pauliMinus
  cases r <;> cases c <;> simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply]
  ring

theorem sigmaPlus_apply (r c : Bool) :
    sigmaPlus r c = if r = false ∧ c = true then 1 else 0 := by
  unfold sigmaPlus
  rw [Matrix.smul_apply, pauliPlus_apply, smul_eq_mul]
  cases r <;> cases c <;> norm_num

theorem sigmaMinus_apply (r c : Bool) :
    sigmaMinus r c = if r = true ∧ c = false then 1 else 0 := by
  unfold sigmaMinus
  rw [Matrix.smul_apply, pauliMinus_apply, smul_eq_mul]
  cases r <;> cases c <;> norm_num

theorem pauliPlus_conjTranspose : pauliPlusᴴ = pauliMinus := by
  ext r c
  rw [Matrix.conjTranspose_apply, pauliPlus_apply, pauliMinus_apply]
  cases r <;> cases c <;> simp

theorem sigmaPlus_conjTranspose : sigmaPlusᴴ = sigmaMinus := by
  ext r c
  rw [Matrix.conjTranspose_apply, sigmaPlus_apply, sigmaMinus_apply]
  cases r <;> cases c <;> simp

/-! ### Single-Qubit Embeddings on `PermBits N` and `DecisionBits N` -/

/-- Lift a single-qubit operator `A : Matrix Bool Bool ℂ` to entry `(r, c)` of `PermBits N`. -/
def singleEntryOp {N : ℕ} (p : Fin N × Fin N) (A : Matrix Bool Bool ℂ) :
    Matrix (PermBits N) (PermBits N) ℂ :=
  fun x' x ↦
    if ∀ r c : Fin N, (r, c) ≠ p → x' r c = x r c then
      A (x' p.1 p.2) (x p.1 p.2)
    else 0

/-- Lift a single-qubit operator `A : Matrix Bool Bool ℂ` to coordinate `m` of `DecisionBits N`. -/
def singleDecisionOp {N : ℕ} (m : Fin (N - 1)) (A : Matrix Bool Bool ℂ) :
    Matrix (DecisionBits N) (DecisionBits N) ℂ :=
  fun y' y ↦
    if ∀ k : Fin (N - 1), k ≠ m → y' k = y k then A (y' m) (y m) else 0

theorem singleEntryOp_conjTranspose {N : ℕ} (p : Fin N × Fin N) (A : Matrix Bool Bool ℂ) :
    (singleEntryOp p A)ᴴ = singleEntryOp p Aᴴ := by
  ext x' x
  simp only [Matrix.conjTranspose_apply, singleEntryOp]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 fun r c hrc ↦ (h1 r c hrc).symm).elim
  · exact (h1 fun r c hrc ↦ (h2 r c hrc).symm).elim
  · simp

theorem singleDecisionOp_isHermitian {N : ℕ} (m : Fin (N - 1)) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (singleDecisionOp m A).IsHermitian := by
  ext y' y
  simp only [Matrix.conjTranspose_apply, singleDecisionOp]
  split_ifs with h1 h2 h2
  · exact congrFun (congrFun hA.eq (y' m)) (y m)
  · exact (h2 fun k hk ↦ (h1 k hk).symm).elim
  · exact (h1 fun k hk ↦ (h2 k hk).symm).elim
  · simp

private lemma singleEntryOp_mul_singleEntryOp {N : ℕ} {p₁ p₂ : Fin N × Fin N} (hne : p₁ ≠ p₂)
    (A₁ A₂ : Matrix Bool Bool ℂ) (x' x : PermBits N) :
    (singleEntryOp p₁ A₁ * singleEntryOp p₂ A₂) x' x =
      if ∀ r c : Fin N, (r, c) ≠ p₁ → (r, c) ≠ p₂ → x' r c = x r c then
        A₁ (x' p₁.1 p₁.2) (x p₁.1 p₁.2) * A₂ (x' p₂.1 p₂.2) (x p₂.1 p₂.2)
      else 0 := by
  rw [Matrix.mul_apply]
  let z₀ : PermBits N := fun r c ↦ if (r, c) = p₁ then x p₁.1 p₁.2 else x' r c
  split_ifs with hagree
  · have hsum : ∑ z : PermBits N, singleEntryOp p₁ A₁ x' z * singleEntryOp p₂ A₂ z x =
        singleEntryOp p₁ A₁ x' z₀ * singleEntryOp p₂ A₂ z₀ x := by
      refine Finset.sum_eq_single z₀ ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
      intro z _ hz
      unfold singleEntryOp
      split_ifs with h1 h2
      · exfalso
        apply hz
        funext r c
        by_cases hrc : (r, c) = p₁
        · have hr : r = p₁.1 := congrArg Prod.fst hrc
          have hc : c = p₁.2 := congrArg Prod.snd hrc
          subst hr; subst hc
          simpa [z₀] using h2 p₁.1 p₁.2 hne
        · simp only [z₀, hrc, ↓reduceIte]
          exact (h1 r c hrc).symm
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    rw [hsum]
    unfold singleEntryOp
    have hz1 : ∀ r c : Fin N, (r, c) ≠ p₁ → x' r c = z₀ r c := by
      intro r c hrc; simp only [z₀, hrc, ↓reduceIte]
    have hz2 : ∀ r c : Fin N, (r, c) ≠ p₂ → z₀ r c = x r c := by
      intro r c hrc
      by_cases h1 : (r, c) = p₁
      · have hr : r = p₁.1 := congrArg Prod.fst h1
        have hc : c = p₁.2 := congrArg Prod.snd h1
        subst hr; subst hc
        simp [z₀]
      · simp only [z₀, h1, ↓reduceIte]
        exact hagree r c h1 hrc
    have hp1 : z₀ p₁.1 p₁.2 = x p₁.1 p₁.2 := by simp [z₀]
    have hp2 : z₀ p₂.1 p₂.2 = x' p₂.1 p₂.2 := by simp [z₀, hne.symm]
    rw [ite_true_eq hz1, ite_true_eq hz2, hp1, hp2]
  · refine Finset.sum_eq_zero fun z _ ↦ ?_
    unfold singleEntryOp
    split_ifs with h1 h2
    · exact (hagree fun r c hc1 hc2 ↦ (h1 r c hc1).trans (h2 r c hc2)).elim
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

private lemma singleEntryOp_four_apply {N : ℕ} {i j u v : Fin N} (hij : i ≠ j) (huv : u ≠ v)
    (A₁ A₂ A₃ A₄ : Matrix Bool Bool ℂ) (x' x : PermBits N) :
    (singleEntryOp (i, u) A₁ * singleEntryOp (j, v) A₂ *
      singleEntryOp (i, v) A₃ * singleEntryOp (j, u) A₄) x' x =
    if ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) → (r, c) ≠ (i, v) → (r, c) ≠ (j, u) →
        x' r c = x r c then
      A₁ (x' i u) (x i u) * A₂ (x' j v) (x j v) *
        A₃ (x' i v) (x i v) * A₄ (x' j u) (x j u)
    else 0 := by
  have h12 : (i, u) ≠ (j, v) := fun h ↦ hij (congrArg Prod.fst h)
  have h34 : (i, v) ≠ (j, u) := fun h ↦ hij (congrArg Prod.fst h)
  have h13 : (i, u) ≠ (i, v) := fun h ↦ huv (congrArg Prod.snd h)
  have h14 : (i, u) ≠ (j, u) := fun h ↦ hij (congrArg Prod.fst h)
  have h23 : (j, v) ≠ (i, v) := fun h ↦ hij (congrArg Prod.fst h).symm
  have h24 : (j, v) ≠ (j, u) := fun h ↦ huv (congrArg Prod.snd h).symm
  rw [Matrix.mul_assoc (singleEntryOp (i, u) A₁ * singleEntryOp (j, v) A₂)]
  rw [Matrix.mul_apply]
  let z₀ : PermBits N := fun r c ↦
    if (r, c) = (i, u) ∨ (r, c) = (j, v) then x r c else x' r c
  split_ifs with hagree
  · have hsum : ∑ z : PermBits N,
        (singleEntryOp (i, u) A₁ * singleEntryOp (j, v) A₂) x' z *
          (singleEntryOp (i, v) A₃ * singleEntryOp (j, u) A₄) z x =
        (singleEntryOp (i, u) A₁ * singleEntryOp (j, v) A₂) x' z₀ *
          (singleEntryOp (i, v) A₃ * singleEntryOp (j, u) A₄) z₀ x := by
      refine Finset.sum_eq_single z₀ ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
      intro z _ hz
      rw [singleEntryOp_mul_singleEntryOp h12, singleEntryOp_mul_singleEntryOp h34]
      split_ifs with h1 h2
      · exfalso
        apply hz
        funext r c
        by_cases hrc : (r, c) = (i, u) ∨ (r, c) = (j, v)
        · simp only [z₀, hrc, ↓reduceIte]
          rcases hrc with hEq | hEq
          · have hr : r = i := congrArg Prod.fst hEq
            have hc : c = u := congrArg Prod.snd hEq
            subst hr; subst hc
            exact h2 r c h13 h14
          · have hr : r = j := congrArg Prod.fst hEq
            have hc : c = v := congrArg Prod.snd hEq
            subst hr; subst hc
            exact h2 r c h23 h24
        · simp only [z₀, hrc, ↓reduceIte]
          push Not at hrc
          exact (h1 r c hrc.1 hrc.2).symm
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    rw [hsum, singleEntryOp_mul_singleEntryOp h12, singleEntryOp_mul_singleEntryOp h34]
    have hz1 : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) → x' r c = z₀ r c := by
      intro r c hc1 hc2
      simp only [z₀, hc1, hc2, or_self, ↓reduceIte]
    have hz2 : ∀ r c : Fin N, (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → z₀ r c = x r c := by
      intro r c hc3 hc4
      by_cases hq : (r, c) = (i, u) ∨ (r, c) = (j, v)
      · simp only [z₀, hq, ↓reduceIte]
      · simp only [z₀, hq, ↓reduceIte]
        push Not at hq
        exact hagree r c hq.1 hq.2 hc3 hc4
    have hz_iu : z₀ i u = x i u := by simp [z₀]
    have hz_jv : z₀ j v = x j v := by simp [z₀]
    have hz_iv : z₀ i v = x' i v := by simp only [z₀, h13.symm, h23.symm, or_self, ↓reduceIte]
    have hz_ju : z₀ j u = x' j u := by simp only [z₀, h14.symm, h24.symm, or_self, ↓reduceIte]
    rw [ite_true_eq hz1, ite_true_eq hz2, hz_iu, hz_jv, hz_iv, hz_ju]
    ring
  · refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [singleEntryOp_mul_singleEntryOp h12, singleEntryOp_mul_singleEntryOp h34]
    split_ifs with h1 h2
    · exact (hagree fun r c hc1 hc2 hc3 hc4 ↦ (h1 r c hc1 hc2).trans (h2 r c hc3 hc4)).elim
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-! ### Partialized Swap Hamiltonians (`main.tex:721-735`) -/

/-- Literal 4-qubit swap term $H_{S, \{i,j\}, \{u,v\}}$ from `main.tex:723` using
$S^\pm = X \pm iY$ (`main.tex:724`). -/
noncomputable def swapTermHamiltonian {N : ℕ} (i j u v : Fin N) :
    Matrix (PermBits N) (PermBits N) ℂ :=
  singleEntryOp (i, u) pauliPlus * singleEntryOp (j, v) pauliPlus *
    singleEntryOp (i, v) pauliMinus * singleEntryOp (j, u) pauliMinus +
  singleEntryOp (i, u) pauliMinus * singleEntryOp (j, v) pauliMinus *
    singleEntryOp (i, v) pauliPlus * singleEntryOp (j, u) pauliPlus

/-- Normalized 4-qubit swap term using $\sigma^\pm = \frac{1}{2}(X \pm iY)$, so that
$H_{S, \{i,j\}, \{u,v\}} = 16 \cdot H_{S, \{i,j\}, \{u,v\}}^{\mathrm{norm}}$. -/
noncomputable def normSwapTermHamiltonian {N : ℕ} (i j u v : Fin N) :
    Matrix (PermBits N) (PermBits N) ℂ :=
  singleEntryOp (i, u) sigmaPlus * singleEntryOp (j, v) sigmaPlus *
    singleEntryOp (i, v) sigmaMinus * singleEntryOp (j, u) sigmaMinus +
  singleEntryOp (i, u) sigmaMinus * singleEntryOp (j, v) sigmaMinus *
    singleEntryOp (i, v) sigmaPlus * singleEntryOp (j, u) sigmaPlus

private lemma ite_four_mul {P₁ P₂ P₃ P₄ : Prop} [Decidable P₁] [Decidable P₂]
    [Decidable P₃] [Decidable P₄] (a : ℂ) :
    (if P₁ then a else 0) * (if P₂ then a else 0) *
      (if P₃ then a else 0) * (if P₄ then a else 0) =
      if P₁ ∧ P₂ ∧ P₃ ∧ P₄ then a ^ 4 else 0 := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂ <;> by_cases h3 : P₃ <;> by_cases h4 : P₄ <;>
    simp [h1, h2, h3, h4]
  ring

theorem swapTermHamiltonian_apply {N : ℕ} {i j u v : Fin N} (hij : i ≠ j) (huv : u ≠ v)
    (x' x : PermBits N) :
    swapTermHamiltonian i j u v x' x =
      if ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) → (r, c) ≠ (i, v) → (r, c) ≠ (j, u) →
          x' r c = x r c then
        (if (x' i u = false ∧ x i u = true) ∧ (x' j v = false ∧ x j v = true) ∧
            (x' i v = true ∧ x i v = false) ∧ (x' j u = true ∧ x j u = false) then 16 else 0) +
        (if (x' i u = true ∧ x i u = false) ∧ (x' j v = true ∧ x j v = false) ∧
            (x' i v = false ∧ x i v = true) ∧ (x' j u = false ∧ x j u = true) then 16 else 0)
      else 0 := by
  unfold swapTermHamiltonian
  rw [Matrix.add_apply, singleEntryOp_four_apply hij huv, singleEntryOp_four_apply hij huv]
  by_cases h : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
      (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x' r c = x r c
  · rw [ite_true_eq h, ite_true_eq h, ite_true_eq h]
    simp only [pauliPlus_apply, pauliMinus_apply, ite_four_mul]
    norm_num
  · rw [ite_false_eq h, ite_false_eq h, ite_false_eq h, add_zero]

theorem normSwapTermHamiltonian_apply {N : ℕ} {i j u v : Fin N} (hij : i ≠ j) (huv : u ≠ v)
    (x' x : PermBits N) :
    normSwapTermHamiltonian i j u v x' x =
      if ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) → (r, c) ≠ (i, v) → (r, c) ≠ (j, u) →
          x' r c = x r c then
        (if (x' i u = false ∧ x i u = true) ∧ (x' j v = false ∧ x j v = true) ∧
            (x' i v = true ∧ x i v = false) ∧ (x' j u = true ∧ x j u = false) then 1 else 0) +
        (if (x' i u = true ∧ x i u = false) ∧ (x' j v = true ∧ x j v = false) ∧
            (x' i v = false ∧ x i v = true) ∧ (x' j u = false ∧ x j u = true) then 1 else 0)
      else 0 := by
  unfold normSwapTermHamiltonian
  rw [Matrix.add_apply, singleEntryOp_four_apply hij huv, singleEntryOp_four_apply hij huv]
  by_cases h : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
      (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x' r c = x r c
  · rw [ite_true_eq h, ite_true_eq h, ite_true_eq h]
    simp only [sigmaPlus_apply, sigmaMinus_apply, ite_four_mul]
    norm_num
  · rw [ite_false_eq h, ite_false_eq h, ite_false_eq h, add_zero]

theorem swapTermHamiltonian_eq_sixteen_mul_norm {N : ℕ} {i j u v : Fin N}
    (hij : i ≠ j) (huv : u ≠ v) :
    swapTermHamiltonian i j u v = (16 : ℂ) • normSwapTermHamiltonian i j u v := by
  ext x' x
  rw [Matrix.smul_apply, smul_eq_mul, swapTermHamiltonian_apply hij huv,
    normSwapTermHamiltonian_apply hij huv]
  by_cases h : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
      (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x' r c = x r c
  · rw [ite_true_eq h, ite_true_eq h, mul_add]
    split_ifs <;> norm_num
  · rw [ite_false_eq h, ite_false_eq h, mul_zero]

theorem swapTermHamiltonian_isHermitian {N : ℕ} {i j u v : Fin N}
    (hij : i ≠ j) (huv : u ≠ v) :
    (swapTermHamiltonian i j u v).IsHermitian := by
  ext x' x
  rw [Matrix.conjTranspose_apply, swapTermHamiltonian_apply hij huv,
    swapTermHamiltonian_apply hij huv]
  by_cases h : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
      (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x' r c = x r c
  · have h' : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
        (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x r c = x' r c :=
      fun r c h1 h2 h3 h4 ↦ (h r c h1 h2 h3 h4).symm
    rw [ite_true_eq h', ite_true_eq h]
    have ha : ((x i u = false ∧ x' i u = true) ∧ (x j v = false ∧ x' j v = true) ∧
        (x i v = true ∧ x' i v = false) ∧ (x j u = true ∧ x' j u = false)) ↔
        ((x' i u = true ∧ x i u = false) ∧ (x' j v = true ∧ x j v = false) ∧
        (x' i v = false ∧ x i v = true) ∧ (x' j u = false ∧ x j u = true)) := by tauto
    have hb : ((x i u = true ∧ x' i u = false) ∧ (x j v = true ∧ x' j v = false) ∧
        (x i v = false ∧ x' i v = true) ∧ (x j u = false ∧ x' j u = true)) ↔
        ((x' i u = false ∧ x i u = true) ∧ (x' j v = false ∧ x j v = true) ∧
        (x' i v = true ∧ x i v = false) ∧ (x' j u = true ∧ x j u = false)) := by tauto
    simp only [ha, hb]
    split_ifs <;> norm_num
  · have h' : ¬(∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
        (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x r c = x' r c) :=
      fun hc ↦ h fun r c h1 h2 h3 h4 ↦ (hc r c h1 h2 h3 h4).symm
    rw [ite_false_eq h', ite_false_eq h, star_zero]

theorem normSwapTermHamiltonian_isHermitian {N : ℕ} {i j u v : Fin N}
    (hij : i ≠ j) (huv : u ≠ v) :
    (normSwapTermHamiltonian i j u v).IsHermitian := by
  ext x' x
  rw [Matrix.conjTranspose_apply, normSwapTermHamiltonian_apply hij huv,
    normSwapTermHamiltonian_apply hij huv]
  by_cases h : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
      (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x' r c = x r c
  · have h' : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
        (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x r c = x' r c :=
      fun r c h1 h2 h3 h4 ↦ (h r c h1 h2 h3 h4).symm
    rw [ite_true_eq h', ite_true_eq h]
    have ha : ((x i u = false ∧ x' i u = true) ∧ (x j v = false ∧ x' j v = true) ∧
        (x i v = true ∧ x' i v = false) ∧ (x j u = true ∧ x' j u = false)) ↔
        ((x' i u = true ∧ x i u = false) ∧ (x' j v = true ∧ x j v = false) ∧
        (x' i v = false ∧ x i v = true) ∧ (x' j u = false ∧ x j u = true)) := by tauto
    have hb : ((x i u = true ∧ x' i u = false) ∧ (x j v = true ∧ x' j v = false) ∧
        (x i v = false ∧ x' i v = true) ∧ (x j u = false ∧ x' j u = true)) ↔
        ((x' i u = false ∧ x i u = true) ∧ (x' j v = false ∧ x j v = true) ∧
        (x' i v = true ∧ x i v = false) ∧ (x' j u = true ∧ x j u = false)) := by tauto
    simp only [ha, hb]
    split_ifs <;> norm_num
  · have h' : ¬(∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
        (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x r c = x' r c) :=
      fun hc ↦ h fun r c h1 h2 h3 h4 ↦ (hc r c h1 h2 h3 h4).symm
    rw [ite_false_eq h', ite_false_eq h, star_zero]

private lemma sum_fin_split_pair {N : ℕ} {a b : Fin N} (hab : a ≠ b) (f : Fin N → ℕ) :
    ∑ k : Fin N, f k = f a + f b + ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ a ∧ k ≠ b), f k := by
  have hunion : (Finset.univ : Finset (Fin N)) =
      {a, b} ∪ Finset.univ.filter (fun k ↦ k ≠ a ∧ k ≠ b) := by
    ext k; simp; tauto
  have hdisj : Disjoint ({a, b} : Finset (Fin N))
      (Finset.univ.filter (fun k ↦ k ≠ a ∧ k ≠ b)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk2
    rcases hk1 with rfl | rfl <;> tauto
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj, Finset.sum_pair hab]

/-- Every individual 4-qubit swap term $H_{S, \{i,j\}, \{u,v\}}$ ($i \neq j, u \neq v$)
preserves the feasible permutation-matrix set $F_x$ (`main.tex:709-711, 723, 743`). -/
theorem swapTermHamiltonian_preserves_feasibleX {N : ℕ} {i j u v : Fin N}
    (hij : i ≠ j) (huv : u ≠ v) :
    PreservesFeasible (feasibleX N) (swapTermHamiltonian i j u v) := by
  refine PreservesFeasible.of_forall fun x' x hne ↦ ?_
  rw [swapTermHamiltonian_apply hij huv]
  by_cases hagree : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
      (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x' r c = x r c
  · rw [ite_true_eq hagree]
    have hpreserve : ∀ (hflip :
        ((x' i u = false ∧ x i u = true) ∧ (x' j v = false ∧ x j v = true) ∧
          (x' i v = true ∧ x i v = false) ∧ (x' j u = true ∧ x j u = false)) ∨
        ((x' i u = true ∧ x i u = false) ∧ (x' j v = true ∧ x j v = false) ∧
          (x' i v = false ∧ x i v = true) ∧ (x' j u = false ∧ x j u = true))),
        IsPermMatrix x' ↔ IsPermMatrix x := by
      intro hflip
      have hrow : ∀ r : Fin N, ∑ c : Fin N, bitNat (x' r c) = ∑ c : Fin N, bitNat (x r c) := by
        intro r
        by_cases hri : r = i
        · subst r
          rw [sum_fin_split_pair huv, sum_fin_split_pair huv]
          have hrest : ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ u ∧ c ≠ v), bitNat (x' i c) =
              ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ u ∧ c ≠ v), bitNat (x i c) := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [hagree i c (fun h ↦ hc.1 (congrArg Prod.snd h))
              (fun h ↦ hij (congrArg Prod.fst h))
              (fun h ↦ hc.2 (congrArg Prod.snd h))
              (fun h ↦ hij (congrArg Prod.fst h))]
          rw [hrest]
          rcases hflip with ⟨⟨h1, h2⟩, _, ⟨h5, h6⟩, _⟩ | ⟨⟨h1, h2⟩, _, ⟨h5, h6⟩, _⟩ <;>
            simp [h1, h2, h5, h6]
        · by_cases hrj : r = j
          · subst r
            rw [sum_fin_split_pair huv, sum_fin_split_pair huv]
            have hrest : ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ u ∧ c ≠ v), bitNat (x' j c) =
                ∑ c ∈ Finset.univ.filter (fun c ↦ c ≠ u ∧ c ≠ v), bitNat (x j c) := by
              refine Finset.sum_congr rfl fun c hc ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              rw [hagree j c (fun h ↦ hij (congrArg Prod.fst h).symm)
                (fun h ↦ hc.2 (congrArg Prod.snd h))
                (fun h ↦ hij (congrArg Prod.fst h).symm)
                (fun h ↦ hc.1 (congrArg Prod.snd h))]
            rw [hrest]
            rcases hflip with ⟨_, ⟨h3, h4⟩, _, ⟨h7, h8⟩⟩ | ⟨_, ⟨h3, h4⟩, _, ⟨h7, h8⟩⟩ <;>
              simp [h3, h4, h7, h8]
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [hagree r c (fun h ↦ hri (congrArg Prod.fst h))
              (fun h ↦ hrj (congrArg Prod.fst h))
              (fun h ↦ hri (congrArg Prod.fst h))
              (fun h ↦ hrj (congrArg Prod.fst h))]
      have hcol : ∀ c : Fin N, ∑ r : Fin N, bitNat (x' r c) = ∑ r : Fin N, bitNat (x r c) := by
        intro c
        by_cases hcu : c = u
        · subst c
          rw [sum_fin_split_pair hij, sum_fin_split_pair hij]
          have hrest : ∑ r ∈ Finset.univ.filter (fun r ↦ r ≠ i ∧ r ≠ j), bitNat (x' r u) =
              ∑ r ∈ Finset.univ.filter (fun r ↦ r ≠ i ∧ r ≠ j), bitNat (x r u) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            rw [hagree r u (fun h ↦ hr.1 (congrArg Prod.fst h))
              (fun h ↦ hr.2 (congrArg Prod.fst h))
              (fun h ↦ hr.1 (congrArg Prod.fst h))
              (fun h ↦ hr.2 (congrArg Prod.fst h))]
          rw [hrest]
          rcases hflip with ⟨⟨h1, h2⟩, _, _, ⟨h7, h8⟩⟩ | ⟨⟨h1, h2⟩, _, _, ⟨h7, h8⟩⟩ <;>
            simp [h1, h2, h7, h8]
        · by_cases hcv : c = v
          · subst c
            rw [sum_fin_split_pair hij, sum_fin_split_pair hij]
            have hrest : ∑ r ∈ Finset.univ.filter (fun r ↦ r ≠ i ∧ r ≠ j), bitNat (x' r v) =
                ∑ r ∈ Finset.univ.filter (fun r ↦ r ≠ i ∧ r ≠ j), bitNat (x r v) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              rw [hagree r v (fun h ↦ hr.1 (congrArg Prod.fst h))
                (fun h ↦ hr.2 (congrArg Prod.fst h))
                (fun h ↦ hr.1 (congrArg Prod.fst h))
                (fun h ↦ hr.2 (congrArg Prod.fst h))]
            rw [hrest]
            rcases hflip with ⟨_, ⟨h3, h4⟩, ⟨h5, h6⟩, _⟩ | ⟨_, ⟨h3, h4⟩, ⟨h5, h6⟩, _⟩ <;>
              simp [h3, h4, h5, h6]
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [hagree r c (fun h ↦ hcu (congrArg Prod.snd h))
              (fun h ↦ hcv (congrArg Prod.snd h))
              (fun h ↦ hcv (congrArg Prod.snd h))
              (fun h ↦ hcu (congrArg Prod.snd h))]
      constructor <;> rintro ⟨hr, hc⟩ <;> refine ⟨fun r ↦ ?_, fun c ↦ ?_⟩
      · rw [← hrow r]; exact hr r
      · rw [← hcol c]; exact hc c
      · rw [hrow r]; exact hr r
      · rw [hcol c]; exact hc c
    have hnot1 : ¬((x' i u = false ∧ x i u = true) ∧ (x' j v = false ∧ x j v = true) ∧
        (x' i v = true ∧ x i v = false) ∧ (x' j u = true ∧ x j u = false)) := by
      intro h1
      have hiff := hpreserve (Or.inl h1)
      apply hne
      exact propext
        (not_congr (mem_feasibleX_iff.trans (hiff.symm.trans mem_feasibleX_iff.symm)))
    have hnot2 : ¬((x' i u = true ∧ x i u = false) ∧ (x' j v = true ∧ x j v = false) ∧
        (x' i v = false ∧ x i v = true) ∧ (x' j u = false ∧ x j u = true)) := by
      intro h2
      have hiff := hpreserve (Or.inr h2)
      apply hne
      exact propext
        (not_congr (mem_feasibleX_iff.trans (hiff.symm.trans mem_feasibleX_iff.symm)))
    rw [ite_false_eq hnot1, ite_false_eq hnot2, add_zero]
  · rw [ite_false_eq hagree]

/-- Partial row-swap Hamiltonian $H_{PS, \{i,j\}} := \sum_{u < v} H_{S, \{i,j\}, \{u,v\}}$
(`main.tex:722`). -/
noncomputable def partialSwapHamiltonian {N : ℕ} (i j : Fin N) :
    Matrix (PermBits N) (PermBits N) ℂ :=
  ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u < v),
    swapTermHamiltonian i j u v

/-- Normalized partial row-swap Hamiltonian
$H_{PS, \{i,j\}}^{\mathrm{norm}} := \sum_{u < v} H_{S, \{i,j\}, \{u,v\}}^{\mathrm{norm}}$. -/
noncomputable def normPartialSwapHamiltonian {N : ℕ} (i j : Fin N) :
    Matrix (PermBits N) (PermBits N) ℂ :=
  ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u < v),
    normSwapTermHamiltonian i j u v

/-- Row-swapping operation on a binary matrix `x : PermBits N`: exchanges rows `i` and `j`. -/
def swapRows {N : ℕ} (x : PermBits N) (i j : Fin N) : PermBits N :=
  fun r c ↦ if r = i then x j c else if r = j then x i c else x r c

theorem partialSwapHamiltonian_eq_sixteen_mul_norm {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    partialSwapHamiltonian i j = (16 : ℂ) • normPartialSwapHamiltonian i j := by
  unfold partialSwapHamiltonian normPartialSwapHamiltonian
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have huv : u ≠ v := ne_of_lt (Finset.mem_filter.mp hv).2
  exact swapTermHamiltonian_eq_sixteen_mul_norm hij huv

theorem partialSwapHamiltonian_isHermitian {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (partialSwapHamiltonian i j).IsHermitian := by
  unfold partialSwapHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  exact (swapTermHamiltonian_isHermitian hij (ne_of_lt (Finset.mem_filter.mp hv).2)).eq

theorem partialSwapHamiltonian_preserves_feasibleX {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    PreservesFeasible (feasibleX N) (partialSwapHamiltonian i j) :=
  PreservesFeasible.sum _ _ fun _ _ ↦
    PreservesFeasible.sum _ _ fun _ hv ↦
      swapTermHamiltonian_preserves_feasibleX hij (ne_of_lt (Finset.mem_filter.mp hv).2)

/-- Exact row-swap action of the normalized partial swap Hamiltonian on any permutation matrix
$x \in F_x$ (`main.tex:715`, repaired from `main.tex:717, 724`):
$H_{PS, \{i,j\}}^{\mathrm{norm}} |x\rangle = |\mathrm{swapRows}_{i,j}(x)\rangle$. -/
theorem normPartialSwapHamiltonian_mulVec_ket {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : PermBits N} (hx : IsPermMatrix x) :
    normPartialSwapHamiltonian i j *ᵥ (ket x).ofLp = (ket (swapRows x i j)).ofLp := by
  let σ := permOfMatrix x hx
  let u₀ : Fin N := σ i
  let v₀ : Fin N := σ j
  have huv₀ : u₀ ≠ v₀ := fun h ↦ hij (σ.injective h)
  have hx_i : ∀ c : Fin N, x i c = decide (c = u₀) := fun c ↦ by
    cases hv : x i c with
    | true =>
      have := (permOfMatrix_spec hx i c).mp hv
      simp [u₀, σ, this]
    | false =>
      have hne : c ≠ u₀ := fun h ↦ by
        have htrue := (permOfMatrix_spec hx i c).mpr h.symm
        rw [htrue] at hv; exact Bool.noConfusion hv
      simp [hne]
  have hx_j : ∀ c : Fin N, x j c = decide (c = v₀) := fun c ↦ by
    cases hv : x j c with
    | true =>
      have := (permOfMatrix_spec hx j c).mp hv
      simp [v₀, σ, this]
    | false =>
      have hne : c ≠ v₀ := fun h ↦ by
        have htrue := (permOfMatrix_spec hx j c).mpr h.symm
        rw [htrue] at hv; exact Bool.noConfusion hv
      simp [hne]
  funext x'
  rw [Matrix.mulVec, dotProduct]
  have hsum : ∑ c : PermBits N, normPartialSwapHamiltonian i j x' c * (ket x).ofLp c =
      normPartialSwapHamiltonian i j x' x := by
    have h1 : ∑ c : PermBits N, normPartialSwapHamiltonian i j x' c * (ket x).ofLp c =
        normPartialSwapHamiltonian i j x' x * (ket x).ofLp x := by
      refine Finset.sum_eq_single x ?_ (fun h ↦ (h (Finset.mem_univ _)).elim)
      intro c _ hc
      rw [ket_apply]
      simp [hc]
    rw [h1, ket_apply]
    simp
  rw [hsum, ket_apply]
  unfold normPartialSwapHamiltonian
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply]
  have hterm : ∀ u : Fin N, ∀ v ∈ Finset.univ.filter (fun v : Fin N ↦ u < v),
      normSwapTermHamiltonian i j u v x' x =
        if (u = u₀ ∧ v = v₀ ∨ u = v₀ ∧ v = u₀) ∧ x' = swapRows x i j then 1 else 0 := by
    intro u v hv
    have hlt : u < v := (Finset.mem_filter.mp hv).2
    have huv : u ≠ v := ne_of_lt hlt
    rw [normSwapTermHamiltonian_apply hij huv]
    by_cases hpair : u = u₀ ∧ v = v₀ ∨ u = v₀ ∧ v = u₀
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hiu : x i u₀ = true := by simp [hx_i]
        have hjv : x j v₀ = true := by simp [hx_j]
        have hiv : x i v₀ = false := by simp [hx_i, huv₀.symm]
        have hju : x j u₀ = false := by simp [hx_j, huv₀]
        by_cases hx' : x' = swapRows x i j
        · subst hx'
          have hagree : ∀ r c : Fin N, (r, c) ≠ (i, u₀) → (r, c) ≠ (j, v₀) →
              (r, c) ≠ (i, v₀) → (r, c) ≠ (j, u₀) → swapRows x i j r c = x r c := by
            intro r c h1 h2 h3 h4
            unfold swapRows
            by_cases hri : r = i
            · subst hri
              have hcu : c ≠ u₀ := fun h ↦ h1 (by subst h; rfl)
              have hcv : c ≠ v₀ := fun h ↦ h3 (by subst h; rfl)
              simp [hx_i, hx_j, hcu, hcv]
            · by_cases hrj : r = j
              · subst hrj
                have hcu : c ≠ u₀ := fun h ↦ h4 (by subst h; rfl)
                have hcv : c ≠ v₀ := fun h ↦ h2 (by subst h; rfl)
                simp [hri, hx_i, hx_j, hcu, hcv]
              · simp [hri, hrj]
          have hs_iu : swapRows x i j i u₀ = false := by simp [swapRows, hju]
          have hs_jv : swapRows x i j j v₀ = false := by simp [swapRows, hij.symm, hiv]
          have hs_iv : swapRows x i j i v₀ = true := by simp [swapRows, hjv]
          have hs_ju : swapRows x i j j u₀ = true := by simp [swapRows, hij.symm, hiu]
          rw [ite_true_eq hagree]
          simp [hiu, hjv, hiv, hju, hs_iu, hs_jv, hs_iv, hs_ju]
        · simp only [true_or, true_and, hx', ↓reduceIte]
          by_cases hagree : ∀ r c : Fin N, (r, c) ≠ (i, u₀) → (r, c) ≠ (j, v₀) →
              (r, c) ≠ (i, v₀) → (r, c) ≠ (j, u₀) → x' r c = x r c
          · rw [ite_true_eq hagree]
            simp only [hiu, hjv, hiv, hju, Bool.false_eq_true,
              Bool.true_eq_false, and_false, ↓reduceIte, add_zero]
            split_ifs with hmatch
            · exfalso
              apply hx'
              funext r c
              by_cases hri : r = i
              · subst r
                by_cases hcu : c = u₀
                · subst hcu; simp [swapRows, hmatch.1.1, hju]
                · by_cases hcv : c = v₀
                  · subst hcv; simp [swapRows, hmatch.2.2.1.1, hjv]
                  · rw [hagree i c (fun h ↦ hcu (congrArg Prod.snd h))
                      (fun h ↦ hij (congrArg Prod.fst h))
                      (fun h ↦ hcv (congrArg Prod.snd h))
                      (fun h ↦ hij (congrArg Prod.fst h))]
                    simp [swapRows, hx_i, hx_j, hcu, hcv]
              · by_cases hrj : r = j
                · subst r
                  by_cases hcu : c = u₀
                  · subst hcu; simp [swapRows, hri, hmatch.2.2.2.1, hiu]
                  · by_cases hcv : c = v₀
                    · subst hcv; simp [swapRows, hri, hmatch.2.1.1, hiv]
                    · rw [hagree j c (fun h ↦ hri (congrArg Prod.fst h))
                        (fun h ↦ hcv (congrArg Prod.snd h))
                        (fun h ↦ hri (congrArg Prod.fst h))
                        (fun h ↦ hcu (congrArg Prod.snd h))]
                      simp [swapRows, hri, hx_i, hx_j, hcu, hcv]
                · rw [hagree r c (fun h ↦ hri (congrArg Prod.fst h))
                    (fun h ↦ hrj (congrArg Prod.fst h))
                    (fun h ↦ hri (congrArg Prod.fst h))
                    (fun h ↦ hrj (congrArg Prod.fst h))]
                  simp [swapRows, hri, hrj]
            · rfl
          · rw [ite_false_eq hagree]
      · have hiu : x i v₀ = false := by simp [hx_i, huv₀.symm]
        have hjv : x j u₀ = false := by simp [hx_j, huv₀]
        have hiv : x i u₀ = true := by simp [hx_i]
        have hju : x j v₀ = true := by simp [hx_j]
        by_cases hx' : x' = swapRows x i j
        · subst hx'
          have hagree : ∀ r c : Fin N, (r, c) ≠ (i, v₀) → (r, c) ≠ (j, u₀) →
              (r, c) ≠ (i, u₀) → (r, c) ≠ (j, v₀) → swapRows x i j r c = x r c := by
            intro r c h1 h2 h3 h4
            unfold swapRows
            by_cases hri : r = i
            · subst hri
              have hcv : c ≠ v₀ := fun h ↦ h1 (by subst h; rfl)
              have hcu : c ≠ u₀ := fun h ↦ h3 (by subst h; rfl)
              simp [hx_i, hx_j, hcu, hcv]
            · by_cases hrj : r = j
              · subst hrj
                have hcu : c ≠ u₀ := fun h ↦ h2 (by subst h; rfl)
                have hcv : c ≠ v₀ := fun h ↦ h4 (by subst h; rfl)
                simp [hri, hx_i, hx_j, hcu, hcv]
              · simp [hri, hrj]
          have hs_iv : swapRows x i j i v₀ = true := by simp [swapRows, hju]
          have hs_ju : swapRows x i j j u₀ = true := by simp [swapRows, hij.symm, hiv]
          have hs_iu : swapRows x i j i u₀ = false := by simp [swapRows, hjv]
          have hs_jv : swapRows x i j j v₀ = false := by simp [swapRows, hij.symm, hiu]
          rw [ite_true_eq hagree]
          simp [hiu, hjv, hiv, hju, hs_iu, hs_jv, hs_iv, hs_ju]
        · simp only [or_true, true_and, hx', ↓reduceIte]
          by_cases hagree : ∀ r c : Fin N, (r, c) ≠ (i, v₀) → (r, c) ≠ (j, u₀) →
              (r, c) ≠ (i, u₀) → (r, c) ≠ (j, v₀) → x' r c = x r c
          · rw [ite_true_eq hagree]
            simp only [hiu, hjv, hiv, hju, Bool.false_eq_true,
              Bool.true_eq_false, and_false, ↓reduceIte, zero_add]
            split_ifs with hmatch
            · exfalso
              apply hx'
              funext r c
              by_cases hri : r = i
              · subst r
                by_cases hcu : c = u₀
                · subst hcu; simp [swapRows, hmatch.2.2.1.1, hjv]
                · by_cases hcv : c = v₀
                  · subst hcv; simp [swapRows, hmatch.1.1, hju]
                  · rw [hagree i c (fun h ↦ hcv (congrArg Prod.snd h))
                      (fun h ↦ hij (congrArg Prod.fst h))
                      (fun h ↦ hcu (congrArg Prod.snd h))
                      (fun h ↦ hij (congrArg Prod.fst h))]
                    simp [swapRows, hx_i, hx_j, hcu, hcv]
              · by_cases hrj : r = j
                · subst r
                  by_cases hcu : c = u₀
                  · subst hcu; simp [swapRows, hri, hmatch.2.1.1, hiv]
                  · by_cases hcv : c = v₀
                    · subst hcv; simp [swapRows, hri, hmatch.2.2.2.1, hiu]
                    · rw [hagree j c (fun h ↦ hri (congrArg Prod.fst h))
                        (fun h ↦ hcu (congrArg Prod.snd h))
                        (fun h ↦ hri (congrArg Prod.fst h))
                        (fun h ↦ hcv (congrArg Prod.snd h))]
                      simp [swapRows, hri, hx_i, hx_j, hcu, hcv]
                · rw [hagree r c (fun h ↦ hri (congrArg Prod.fst h))
                    (fun h ↦ hrj (congrArg Prod.fst h))
                    (fun h ↦ hri (congrArg Prod.fst h))
                    (fun h ↦ hrj (congrArg Prod.fst h))]
                  simp [swapRows, hri, hrj]
            · rfl
          · rw [ite_false_eq hagree]
    · simp only [hpair, false_and, ↓reduceIte]
      have h1 : ¬(x i u = true ∧ x j v = true) := by
        rintro ⟨h1, h2⟩
        rw [hx_i, decide_eq_true_eq] at h1
        rw [hx_j, decide_eq_true_eq] at h2
        exact hpair (Or.inl ⟨h1, h2⟩)
      have h2 : ¬(x i v = true ∧ x j u = true) := by
        rintro ⟨h1, h2⟩
        rw [hx_i, decide_eq_true_eq] at h1
        rw [hx_j, decide_eq_true_eq] at h2
        exact hpair (Or.inr ⟨h2, h1⟩)
      by_cases hagree : ∀ r c : Fin N, (r, c) ≠ (i, u) → (r, c) ≠ (j, v) →
          (r, c) ≠ (i, v) → (r, c) ≠ (j, u) → x' r c = x r c
      · rw [ite_true_eq hagree]
        have hn1 : ¬((x' i u = false ∧ x i u = true) ∧ (x' j v = false ∧ x j v = true) ∧
            (x' i v = true ∧ x i v = false) ∧ (x' j u = true ∧ x j u = false)) :=
          fun h ↦ h1 ⟨h.1.2, h.2.1.2⟩
        have hn2 : ¬((x' i u = true ∧ x i u = false) ∧ (x' j v = true ∧ x j v = false) ∧
            (x' i v = false ∧ x i v = true) ∧ (x' j u = false ∧ x j u = true)) :=
          fun h ↦ h2 ⟨h.2.2.1.2, h.2.2.2.2⟩
        rw [ite_false_eq hn1, ite_false_eq hn2, add_zero]
      · rw [ite_false_eq hagree]
  have hsum_eq : ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u < v),
        normSwapTermHamiltonian i j u v x' x =
      ∑ u : Fin N, ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u < v),
        if (u = u₀ ∧ v = v₀ ∨ u = v₀ ∧ v = u₀) ∧ x' = swapRows x i j then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ hterm u v hv
  rw [hsum_eq]
  rcases lt_or_gt_of_ne huv₀ with hlt | hgt
  · have hinner : ∀ u : Fin N, (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u < v),
        if (u = u₀ ∧ v = v₀ ∨ u = v₀ ∧ v = u₀) ∧ x' = swapRows x i j then (1 : ℂ) else 0) =
        if u = u₀ ∧ x' = swapRows x i j then 1 else 0 := by
      intro u
      by_cases hu : u = u₀
      · subst hu
        have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u₀ < v),
              (if (u₀ = u₀ ∧ v = v₀ ∨ u₀ = v₀ ∧ v = u₀) ∧ x' = swapRows x i j then (1 : ℂ) else 0)
            = ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u₀ < v),
              if v = v₀ then (if x' = swapRows x i j then (1 : ℂ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ by
            by_cases hv : v = v₀
            · subst hv; simp
            · simp [hv, huv₀]
        rw [hcongr, Finset.sum_ite_eq']
        simp [hlt]
      · simp only [hu, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hltv : u < v := (Finset.mem_filter.mp hv).2
        have hnot : ¬(u = v₀ ∧ v = u₀) := fun ⟨h1, h2⟩ ↦
          not_lt_of_gt hlt (h1 ▸ h2 ▸ hltv)
        simp [hnot]
    simp_rw [hinner]
    by_cases hx' : x' = swapRows x i j <;> simp [hx']
  · have hinner : ∀ u : Fin N, (∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ u < v),
        if (u = u₀ ∧ v = v₀ ∨ u = v₀ ∧ v = u₀) ∧ x' = swapRows x i j then (1 : ℂ) else 0) =
        if u = v₀ ∧ x' = swapRows x i j then 1 else 0 := by
      intro u
      by_cases hu : u = v₀
      · subst hu
        have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ v₀ < v),
              (if (v₀ = u₀ ∧ v = v₀ ∨ v₀ = v₀ ∧ v = u₀) ∧ x' = swapRows x i j then (1 : ℂ) else 0)
            = ∑ v ∈ Finset.univ.filter (fun v : Fin N ↦ v₀ < v),
              if v = u₀ then (if x' = swapRows x i j then (1 : ℂ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ by
            by_cases hv : v = u₀
            · subst hv; simp
            · simp [hv, huv₀.symm]
        rw [hcongr, Finset.sum_ite_eq']
        simp [hgt]
      · simp only [hu, false_and, ↓reduceIte]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hltv : u < v := (Finset.mem_filter.mp hv).2
        have hnot : ¬(u = u₀ ∧ v = v₀) := fun ⟨h1, h2⟩ ↦
          not_lt_of_gt hgt (h1 ▸ h2 ▸ hltv)
        simp [hnot]
    simp_rw [hinner]
    by_cases hx' : x' = swapRows x i j <;> simp [hx']

/-- Exact row-swap action of the literal unnormalized partial swap Hamiltonian (`main.tex:722-724`):
$H_{PS, \{i,j\}} |x\rangle = 16 \cdot |\mathrm{swapRows}_{i,j}(x)\rangle$. -/
theorem partialSwapHamiltonian_mulVec_ket {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : PermBits N} (hx : IsPermMatrix x) :
    partialSwapHamiltonian i j *ᵥ (ket x).ofLp =
      (16 : ℂ) • (ket (swapRows x i j)).ofLp := by
  rw [partialSwapHamiltonian_eq_sixteen_mul_norm hij, Matrix.smul_mulVec,
    normPartialSwapHamiltonian_mulVec_ket hij hx]

/-- Concrete $N = 2$ disproof of the literal printed equation
$H_{PS, \{i,j\}} |x_i, x_j\rangle = |x_i, x_j\rangle$ at `main.tex:717` and verification of the
factor-$16$ normalization shift from $S^\pm = X \pm iY$ at `main.tex:724`:
for the $2 \times 2$ identity permutation matrix $x = I_2 \in F_x$,
1. $H_{PS, \{0,1\}} |x\rangle = 16 |\mathrm{swapRows}_{0,1}(x)\rangle \neq |x\rangle$,
2. $H_{PS, \{0,1\}} |x\rangle \neq |\mathrm{swapRows}_{0,1}(x)\rangle$, whereas
3. $H_{PS, \{0,1\}}^{\mathrm{norm}} |x\rangle = |\mathrm{swapRows}_{0,1}(x)\rangle$. -/
theorem partialSwapHamiltonian_discrepancy_self :
    let x : PermBits 2 := matrixOfPerm (1 : Equiv.Perm (Fin 2))
    let i : Fin 2 := ⟨0, by decide⟩
    let j : Fin 2 := ⟨1, by decide⟩
    IsPermMatrix x ∧
    partialSwapHamiltonian i j *ᵥ (ket x).ofLp ≠ (ket x).ofLp ∧
    partialSwapHamiltonian i j *ᵥ (ket x).ofLp ≠ (ket (swapRows x i j)).ofLp ∧
    normPartialSwapHamiltonian i j *ᵥ (ket x).ofLp = (ket (swapRows x i j)).ofLp := by
  intro x i j
  have hx : IsPermMatrix x := matrixOfPerm_isPermMatrix (1 : Equiv.Perm (Fin 2))
  have hij : i ≠ j := by decide
  have hne_swap : swapRows x i j ≠ x := by
    intro h
    have h00 := congrFun (congrFun h i) i
    simp only [swapRows, ↓reduceIte, x, matrixOfPerm_apply, Equiv.Perm.one_apply] at h00
    simp [i, j] at h00
  refine ⟨hx, ?_, ?_, normPartialSwapHamiltonian_mulVec_ket hij hx⟩
  · intro hEq
    have hmul := partialSwapHamiltonian_mulVec_ket hij hx
    rw [hmul] at hEq
    have hval := congrFun hEq x
    simp only [Pi.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, hne_swap.symm, mul_zero] at hval
    exact zero_ne_one hval
  · intro hEq
    have hmul := partialSwapHamiltonian_mulVec_ket hij hx
    rw [hmul] at hEq
    have hval := congrFun hEq (swapRows x i j)
    simp only [Pi.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hval
    norm_num at hval

/-! ### Complete, Ring, X, and Partialized Mixers (`main.tex:730-747`) -/

/-- Complete-graph permutation mixer $H_{\mathrm{complete}} := \sum_{i < j} H_{PS, \{i,j\}}$
(`main.tex:732`). -/
noncomputable def completeMixerHamiltonian (N : ℕ) : Matrix (PermBits N) (PermBits N) ℂ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
    partialSwapHamiltonian i j

/-- Cyclic successor index `(i + 1) mod N` for the ring mixer (`main.tex:733`). -/
def ringNext {N : ℕ} (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem ringNext_ne_self {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : ringNext i ≠ i := by
  intro h
  have hval : (i.val + 1) % N = i.val := congrArg Fin.val h
  have hi := i.isLt
  by_cases hlast : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlast] at hval; omega
  · have hEq : i.val + 1 = N := by omega
    rw [hEq, Nat.mod_self] at hval; omega

/-- Ring permutation mixer $H_{\mathrm{ring}} := \sum_{i=1}^N H_{PS, \{i, i+1\}}$
(`main.tex:733`; vanishes for $N < 2$ where no pair of distinct rows exists). -/
noncomputable def ringMixerHamiltonian (N : ℕ) : Matrix (PermBits N) (PermBits N) ℂ :=
  if 2 ≤ N then ∑ i : Fin N, partialSwapHamiltonian i (ringNext i) else 0

/-- Unconstrained X-mixer Hamiltonian $\sum_{m=1}^{N-1} X_{y_m}$ on register $y$
(`main.tex:738, 742`). -/
noncomputable def xMixerHamiltonian (N : ℕ) : Matrix (DecisionBits N) (DecisionBits N) ℂ :=
  ∑ m : Fin (N - 1), singleDecisionOp m Cslib.Quantum.pauliX

theorem completeMixerHamiltonian_isHermitian (N : ℕ) :
    (completeMixerHamiltonian N).IsHermitian := by
  unfold completeMixerHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun _ hj ↦ ?_
  exact (partialSwapHamiltonian_isHermitian (ne_of_lt (Finset.mem_filter.mp hj).2)).eq

theorem completeMixerHamiltonian_preserves_feasibleX (N : ℕ) :
    PreservesFeasible (feasibleX N) (completeMixerHamiltonian N) :=
  PreservesFeasible.sum _ _ fun _ _ ↦
    PreservesFeasible.sum _ _ fun _ hj ↦
      partialSwapHamiltonian_preserves_feasibleX (ne_of_lt (Finset.mem_filter.mp hj).2)

theorem ringMixerHamiltonian_isHermitian (N : ℕ) :
    (ringMixerHamiltonian N).IsHermitian := by
  unfold ringMixerHamiltonian
  by_cases hN : 2 ≤ N
  · simp only [hN, ↓reduceIte]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (partialSwapHamiltonian_isHermitian (ringNext_ne_self hN i).symm).eq
  · simp [hN, Matrix.isHermitian_zero]

theorem ringMixerHamiltonian_preserves_feasibleX (N : ℕ) :
    PreservesFeasible (feasibleX N) (ringMixerHamiltonian N) := by
  unfold ringMixerHamiltonian
  by_cases hN : 2 ≤ N
  · simp only [hN, ↓reduceIte]
    exact PreservesFeasible.sum _ _ fun i _ ↦
      partialSwapHamiltonian_preserves_feasibleX (ringNext_ne_self hN i).symm
  · simp [hN, PreservesFeasible.zero]

theorem xMixerHamiltonian_isHermitian (N : ℕ) :
    (xMixerHamiltonian N).IsHermitian := by
  unfold xMixerHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact (singleDecisionOp_isHermitian m Cslib.Quantum.pauliX_isHermitian).eq

/-- Exact Partialized Mixer unitary
$U_M^{(PM)}(\beta) := e^{-i\beta H_{\mathrm{ring}}} \otimes e^{-i\beta \sum_{t=2}^N X_{y_t}}$
(`main.tex:742`). -/
noncomputable def partializedMixer (N : ℕ) (β : ℝ) : Matrix.unitaryGroup (Encoding N) ℂ :=
  tensorUnitary
    (hamiltonianEvolution (ringMixerHamiltonian N) (ringMixerHamiltonian_isHermitian N) β)
    (hamiltonianEvolution (xMixerHamiltonian N) (xMixerHamiltonian_isHermitian N) β)

/-- List of ordered index triples `(i, u, v)` with `u < v` appearing in the first-order
Trotterized Partialized Mixer (`main.tex:743`). -/
def trotterSwapPairs (N : ℕ) : List (Fin N × Fin N × Fin N) :=
  (List.finRange N).flatMap fun i ↦
    (List.finRange N).flatMap fun u ↦
      ((List.finRange N).filter fun v ↦ u < v).map fun v ↦ (i, u, v)

private lemma list_sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := hB a List.mem_cons_self
    have h2 := ih fun x hx ↦ hB x (List.mem_cons_of_mem a hx)
    omega

/-- Upper bound on the number of 4-qubit exponentials in the Trotterized Partialized Mixer
(`main.tex:743, 746`): at most $N^3$ swap-term exponentials. -/
theorem trotterSwapPairs_length_le (N : ℕ) :
    (trotterSwapPairs N).length ≤ N ^ 3 := by
  unfold trotterSwapPairs
  have hinner : ∀ u : Fin N, ((List.finRange N).filter fun v ↦ u < v).length ≤ N := fun u ↦
    (List.length_filter_le _ _).trans (by rw [List.length_finRange])
  have houter : ∀ i : Fin N,
      ((List.finRange N).flatMap fun u ↦
        ((List.finRange N).filter fun v ↦ u < v).map fun v ↦ (i, u, v)).length ≤ N * N := by
    intro i
    rw [List.length_flatMap]
    calc
      ((List.finRange N).map fun u ↦
          (((List.finRange N).filter fun v ↦ u < v).map fun v ↦ (i, u, v)).length).sum
          ≤ (List.finRange N).length * N :=
            list_sum_map_le_mul _ _ N fun u _ ↦ by simpa using hinner u
      _ = N * N := by rw [List.length_finRange]
  rw [List.length_flatMap]
  calc
    ((List.finRange N).map fun i ↦
        ((List.finRange N).flatMap fun u ↦
          ((List.finRange N).filter fun v ↦ u < v).map fun v ↦ (i, u, v)).length).sum
        ≤ (List.finRange N).length * (N * N) :=
          list_sum_map_le_mul _ _ (N * N) fun i _ ↦ houter i
    _ = N ^ 3 := by rw [List.length_finRange]; ring

/-- First-order Trotterized ring mixer on register $x$ (`main.tex:743`):
$\prod_{i=1}^N \prod_{u < v} e^{-i\beta H_{S, \{i, i+1\}, \{u, v\}}}$. -/
noncomputable def trotterRingMixer (N : ℕ) (β : ℝ) : Matrix.unitaryGroup (PermBits N) ℂ :=
  if hN : 2 ≤ N then
    ((trotterSwapPairs N).map fun t ↦
      if huv : t.2.1 < t.2.2 then
        hamiltonianEvolution (swapTermHamiltonian t.1 (ringNext t.1) t.2.1 t.2.2)
          (swapTermHamiltonian_isHermitian (ringNext_ne_self hN t.1).symm (ne_of_lt huv)) β
      else 1).prod
  else 1

/-- First-order Trotterized X-mixer on register $y$ (`main.tex:743`):
$\prod_{m=1}^{N-1} e^{-i\beta X_{y_m}}$. -/
noncomputable def trotterXMixer (N : ℕ) (β : ℝ) : Matrix.unitaryGroup (DecisionBits N) ℂ :=
  ((List.finRange (N - 1)).map fun m ↦
    hamiltonianEvolution (singleDecisionOp m Cslib.Quantum.pauliX)
      (singleDecisionOp_isHermitian m Cslib.Quantum.pauliX_isHermitian) β).prod

/-- Trotterized Partialized Mixer unitary (`main.tex:743`). -/
noncomputable def trotterPartializedMixer (N : ℕ) (β : ℝ) :
    Matrix.unitaryGroup (Encoding N) ℂ :=
  tensorUnitary (trotterRingMixer N β) (trotterXMixer N β)

private lemma tensorUnitary_preserves_feasibleSet {N : ℕ}
    (Ux : Matrix.unitaryGroup (PermBits N) ℂ) (Uy : Matrix.unitaryGroup (DecisionBits N) ℂ)
    (hUx : PreservesFeasible (feasibleX N) (Ux : Matrix (PermBits N) (PermBits N) ℂ)) :
    PreservesFeasible (feasibleSet N)
      (tensorUnitary Ux Uy : Matrix (Encoding N) (Encoding N) ℂ) := by
  refine PreservesFeasible.of_forall fun ⟨x', y'⟩ ⟨x, y⟩ hne ↦ ?_
  rw [tensorUnitary_apply]
  have hne_x : (x ∉ feasibleX N) ≠ (x' ∉ feasibleX N) := by
    intro hEq
    apply hne
    have hiff : ((x, y) ∉ feasibleSet N) ↔ (x ∉ feasibleX N) :=
      not_congr (mem_feasibleSet_iff.trans mem_feasibleX_iff.symm)
    have hiff' : ((x', y') ∉ feasibleSet N) ↔ (x' ∉ feasibleX N) :=
      not_congr (mem_feasibleSet_iff.trans mem_feasibleX_iff.symm)
    exact propext (hiff.trans ((eq_iff_iff.mp hEq).trans hiff'.symm))
  rw [hUx.apply hne_x, zero_mul]

/-- The exact Partialized Mixer $U_M^{(PM)}(\beta)$ preserves the CVRP feasible set $F$
(`main.tex:709-711, 742`). -/
theorem partializedMixer_preserves_feasible (N : ℕ) (β : ℝ) :
    PreservesFeasible (feasibleSet N)
      (partializedMixer N β : Matrix (Encoding N) (Encoding N) ℂ) :=
  tensorUnitary_preserves_feasibleSet _ _
    (PreservesFeasible.hamiltonianEvolution (ringMixerHamiltonian_isHermitian N)
      (ringMixerHamiltonian_preserves_feasibleX N) β)

/-- The Trotterized Partialized Mixer preserves the CVRP feasible set $F$ (`main.tex:743`),
because every individual 4-qubit exponential $e^{-i\beta H_{S, \{i,i+1\}, \{u,v\}}}$ preserves
`feasibleX N`. -/
theorem trotterPartializedMixer_preserves_feasible (N : ℕ) (β : ℝ) :
    PreservesFeasible (feasibleSet N)
      (trotterPartializedMixer N β : Matrix (Encoding N) (Encoding N) ℂ) := by
  refine tensorUnitary_preserves_feasibleSet _ _ ?_
  unfold trotterRingMixer
  by_cases hN : 2 ≤ N
  · simp only [hN, ↓reduceDIte]
    suffices ∀ l : List (Matrix.unitaryGroup (PermBits N) ℂ),
        (∀ U ∈ l, PreservesFeasible (feasibleX N) (U : Matrix (PermBits N) (PermBits N) ℂ)) →
        PreservesFeasible (feasibleX N) (l.prod : Matrix (PermBits N) (PermBits N) ℂ) by
      refine this _ fun U hU ↦ ?_
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hU
      by_cases huv : t.2.1 < t.2.2
      · simp only [huv, ↓reduceDIte]
        exact PreservesFeasible.hamiltonianEvolution _
          (swapTermHamiltonian_preserves_feasibleX (ringNext_ne_self hN t.1).symm (ne_of_lt huv)) β
      · simp only [huv, ↓reduceDIte]
        exact PreservesFeasible.one (feasibleX N)
    intro l
    induction l with
    | nil =>
      intro _
      exact PreservesFeasible.one (feasibleX N)
    | cons U Us ih =>
      intro hmem
      rw [List.prod_cons]
      exact (hmem U (List.mem_cons_self)).mul
        (ih fun V hV ↦ hmem V (List.mem_cons_of_mem U hV))
  · simp only [hN, ↓reduceDIte]
    exact PreservesFeasible.one (feasibleX N)

/-- End-to-end 6-register CVRP AOA with exact Partialized Mixer (`main.tex:742`):
achieves $r_{\mathrm{feas}} = 1$ and exact ancilla uncomputation at every depth $p$. -/
theorem cvrpUE_partializedAOA_feasibilityRatio_eq_one {N : ℕ} (hN : 0 < N)
    (inst : CVRPInstance N) (p : ℕ) (γ β : Fin p → ℝ) :
    let ideal := aoaState p (phaseSepDiag (encodingCost hN inst))
      (partializedMixer N) (uniformFeasibleState (feasibleSet N)) γ β
    let full := aoaState p (phaseSepUE hN inst)
      (fun b ↦ liftToUE (partializedMixer N b))
      (embedZeroAncilla (uniformFeasibleState (feasibleSet N))) γ β
    full = embedZeroAncilla ideal ∧
    feasibilityRatio (feasibleSet N) ideal = 1 :=
  ⟨cvrpUE_aoaState_eq_embed hN inst p _ (partializedMixer_preserves_feasible N) γ β,
   aoaState_feasibilityRatio_eq_one p _ _
     (fun _ ↦ phaseSepDiag_preserves_feasible _ _ _)
     (partializedMixer_preserves_feasible N)
     (uniformFeasibleState_norm (feasibleSet_nonempty N))
     (uniformFeasibleState_supportedIn _) γ β⟩

/-- End-to-end 6-register CVRP AOA with Trotterized Partialized Mixer (`main.tex:743`):
achieves $r_{\mathrm{feas}} = 1$ and exact ancilla uncomputation at every depth $p$. -/
theorem cvrpUE_trotterPartializedAOA_feasibilityRatio_eq_one {N : ℕ} (hN : 0 < N)
    (inst : CVRPInstance N) (p : ℕ) (γ β : Fin p → ℝ) :
    let ideal := aoaState p (phaseSepDiag (encodingCost hN inst))
      (trotterPartializedMixer N) (uniformFeasibleState (feasibleSet N)) γ β
    let full := aoaState p (phaseSepUE hN inst)
      (fun b ↦ liftToUE (trotterPartializedMixer N b))
      (embedZeroAncilla (uniformFeasibleState (feasibleSet N))) γ β
    full = embedZeroAncilla ideal ∧
    feasibilityRatio (feasibleSet N) ideal = 1 :=
  ⟨cvrpUE_aoaState_eq_embed hN inst p _ (trotterPartializedMixer_preserves_feasible N) γ β,
   aoaState_feasibilityRatio_eq_one p _ _
     (fun _ ↦ phaseSepDiag_preserves_feasible _ _ _)
     (trotterPartializedMixer_preserves_feasible N)
     (uniformFeasibleState_norm (feasibleSet_nonempty N))
     (uniformFeasibleState_supportedIn _) γ β⟩

end Papers.arxiv_2308_08785

end
