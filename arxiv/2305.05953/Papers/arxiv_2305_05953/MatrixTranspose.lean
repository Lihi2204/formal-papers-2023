module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze Yu Zhang, Weibo Gao, "Quantum Fourier
   Transform for Image Processing", arXiv:2305.05953, https://arxiv.org/abs/2305.05953. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2305_05953.QFT

import CslibFrontier.Computability.Circuit.Quantum.Code
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# Quantum Matrix Transpose Algorithms (CNOT, SWAP, and Rectangular Padding)

Formalization of Sections 5.1–5.3 of Ze Yu Zhang and Weibo Gao, *Quantum Fourier Transform for
Image Processing* (`arXiv:2305.05953`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2305_05953.encodeMatrix` and
  `Papers.arxiv_2305_05953.IsTransposeEncoding`: encoding an `N × N` matrix into quantum state
  amplitudes along a basis bijection `B : Fin N × Fin N ≃ α`, and compatibility with an
  involution `τ` (`τ (B (r, s)) = B (s, r)`).
* `Papers.arxiv_2305_05953.cnotPairMap` and
  `Papers.arxiv_2305_05953.cnotTransposeCircuit`: parallel bipartite CNOT circuit on `2m`
  qubits (§5.1).
* `Papers.arxiv_2305_05953.swapGate`, `Papers.arxiv_2305_05953.cswapGate`,
  `Papers.arxiv_2305_05953.swapPairMap`, `Papers.arxiv_2305_05953.swapTransposeCircuit`,
  `Papers.arxiv_2305_05953.u3Gate`, and `Papers.arxiv_2305_05953.cswapTransposeCircuit`:
  SWAP and `U₃`-controlled Fredkin SWAP matrix-transposition circuits (§5.2).
* `Papers.arxiv_2305_05953.padMatrixToSquare` and
  `Papers.arxiv_2305_05953.minSquareQubitHalf`: minimal power-of-two zero-padding for general
  rectangular matrices (§5.3).

## Main results

* `Papers.arxiv_2305_05953.exists_transposeEncoding_of_involution`: every involution on an
  `N²`-element basis with `N` fixed points admits a transpose-compatible matrix encoding.
* `Papers.arxiv_2305_05953.cnotTranspose_exists_encoding`: for every `m`, `cnotTransposeCircuit m`
  uses `m` bipartite CNOT gates, fixes `2^m` states, and transposes every `2^m × 2^m` matrix
  under a transpose-compatible encoding (§5.1).
* `Papers.arxiv_2305_05953.u3Gate_zero_zero_zero`, `Papers.arxiv_2305_05953.u3Gate_pi_zero_pi`,
  `Papers.arxiv_2305_05953.cswapTranspose_disabled`, and
  `Papers.arxiv_2305_05953.cswapTranspose_enabled`: `U₃(0, 0, 0) = I` disables and
  `U₃(π, 0, π) = X` enables the controlled-SWAP transposition circuit (§5.2).
* `Papers.arxiv_2305_05953.padMatrixToSquare_transpose_extract` and
  `Papers.arxiv_2305_05953.rectangular_cnot_transpose`: zero-padding a rectangular `r × c`
  matrix into `2^m × 2^m`, transposing, and extracting recovers `Eᵀ` while preserving Frobenius
  norm (§5.3).
-/

public section

namespace Papers.arxiv_2305_05953

open Matrix Finset ZMod Cslib.Quantum
open scoped Real Kronecker

/-! ### Abstract Involution-Based Quantum Matrix Transposition -/

/-- Encode an `N × N` matrix `A` into state amplitudes via basis bijection
`B : Fin N × Fin N ≃ α` (§5.1, §5.2). -/
noncomputable def encodeMatrix {α : Type*} {N : ℕ} (B : Fin N × Fin N ≃ α)
    (A : Matrix (Fin N) (Fin N) ℂ) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun x ↦ A (B.symm x).1 (B.symm x).2

/-- Entry formula for `encodeMatrix`. -/
theorem encodeMatrix_apply {α : Type*} {N : ℕ} (B : Fin N × Fin N ≃ α)
    (A : Matrix (Fin N) (Fin N) ℂ) (r s : Fin N) :
    (encodeMatrix B A).ofLp (B (r, s)) = A r s := by
  simp [encodeMatrix]

/-- Squared Euclidean norm of `encodeMatrix B A` equals the squared Frobenius norm of `A`. -/
theorem norm_sq_encodeMatrix {α : Type*} [Fintype α] {N : ℕ} (B : Fin N × Fin N ≃ α)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖encodeMatrix B A‖ ^ 2 = ∑ r : Fin N, ∑ s : Fin N, ‖A r s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← B.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ ?_
  rw [encodeMatrix_apply]

/-- A matrix-to-basis encoding `B : Fin N × Fin N ≃ α` is **transpose-compatible** with a basis
map `τ : α → α` if `τ` sends every `(r, s)` basis state to the symmetric `(s, r)` basis state
(§5.1, §5.2). -/
public def IsTransposeEncoding {α : Type*} {N : ℕ} (τ : α → α) (B : Fin N × Fin N ≃ α) : Prop :=
  ∀ r s : Fin N, τ (B (r, s)) = B (s, r)

/-- Semantic characterization of `IsTransposeEncoding`. -/
theorem isTransposeEncoding_iff {α : Type*} {N : ℕ} {τ : α → α} {B : Fin N × Fin N ≃ α} :
    IsTransposeEncoding τ B ↔ ∀ r s : Fin N, τ (B (r, s)) = B (s, r) := by
  rfl

/-- Applying a transpose-compatible involution `τ` to `B (r, s)` yields `B (s, r)`. -/
theorem IsTransposeEncoding.apply {α : Type*} {N : ℕ} {τ : α → α} {B : Fin N × Fin N ≃ α}
    (hB : IsTransposeEncoding τ B) (r s : Fin N) : τ (B (r, s)) = B (s, r) :=
  hB r s

/-- Any circuit acting on computational basis states by an involution `τ` reads amplitudes at `τ y`.
-/
theorem circuit_eval_apply_of_involutive {n : ℕ} (C : Circuit n)
    {τ : (Fin n → Bool) → Fin n → Bool} (hτ : Function.Involutive τ)
    (hket : ∀ x, C.eval (ket x) = ket (τ x)) (ψ : Qubits n) (y : Fin n → Bool) :
    (C.eval ψ).ofLp y = ψ.ofLp (τ y) := by
  have hsum : ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := (sum_smul_ket ψ).symm
  conv_lhs => rw [hsum, map_sum]
  simp only [_root_.map_smul, hket, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hiff (x : Fin n → Bool) : y = τ x ↔ x = τ y :=
    ⟨fun h ↦ by rw [h, hτ], fun h ↦ by rw [h, hτ]⟩
  simp only [hiff, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **Circuit Matrix Transposition Theorem**: if a circuit `C` realizes an involution `τ` on basis
states and `B` is transpose-compatible with `τ`, then `C.eval` maps `encodeMatrix B A` to
`encodeMatrix B Aᵀ` (§5.1, §5.2). -/
theorem eval_encodeMatrix_eq_transpose {n N : ℕ} (C : Circuit n)
    {τ : (Fin n → Bool) → Fin n → Bool} (hτ : Function.Involutive τ)
    (hket : ∀ x, C.eval (ket x) = ket (τ x)) {B : Fin N × Fin N ≃ (Fin n → Bool)}
    (hB : IsTransposeEncoding τ B) (A : Matrix (Fin N) (Fin N) ℂ) :
    C.eval (encodeMatrix B A) = encodeMatrix B Aᵀ := by
  ext y
  obtain ⟨⟨r, s⟩, rfl⟩ := B.surjective y
  rw [circuit_eval_apply_of_involutive C hτ hket, hB r s, encodeMatrix_apply, encodeMatrix_apply]
  rfl

/-- Computational-basis measurement probability at `B (r, s)` after transposition equals
`‖A s r‖²` (§5.1.1). -/
theorem measureProb_eval_encodeMatrix_singleton {n N : ℕ} (C : Circuit n)
    {τ : (Fin n → Bool) → Fin n → Bool} (hτ : Function.Involutive τ)
    (hket : ∀ x, C.eval (ket x) = ket (τ x)) {B : Fin N × Fin N ≃ (Fin n → Bool)}
    (hB : IsTransposeEncoding τ B) (A : Matrix (Fin N) (Fin N) ℂ) (r s : Fin N) :
    measureProb (C.eval (encodeMatrix B A)) {B (r, s)} = ‖A s r‖ ^ 2 := by
  rw [eval_encodeMatrix_eq_transpose C hτ hket hB A, measureProb, sum_singleton,
    encodeMatrix_apply]
  rfl

/-- **Existence of Transpose-Compatible Encodings**: any involution `τ` on an `N²`-element finite
type with exactly `N` fixed points admits a bijection `B : Fin N × Fin N ≃ α` satisfying
`τ (B (r, s)) = B (s, r)` (§5.1, §5.2). -/
theorem exists_transposeEncoding_of_involution {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} {τ : α → α} (hτ : Function.Involutive τ) (hcard : Fintype.card α = N * N)
    (hfix : (univ.filter fun x ↦ τ x = x).card = N) :
    ∃ B : Fin N × Fin N ≃ α, IsTransposeEncoding τ B := by
  classical
  let e0 : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let F : Finset α := univ.filter fun x ↦ τ x = x
  let U : Finset α := univ.filter fun x ↦ e0 x < e0 (τ x)
  let L : Finset α := univ.filter fun x ↦ e0 (τ x) < e0 x
  have hFU : Disjoint F U := by
    rw [Finset.disjoint_left]
    intro x hxF hxU
    simp only [F, U, mem_filter, mem_univ, true_and] at hxF hxU
    rw [hxF] at hxU
    exact lt_irrefl _ hxU
  have hFL : Disjoint F L := by
    rw [Finset.disjoint_left]
    intro x hxF hxL
    simp only [F, L, mem_filter, mem_univ, true_and] at hxF hxL
    rw [hxF] at hxL
    exact lt_irrefl _ hxL
  have hUL : Disjoint U L := by
    rw [Finset.disjoint_left]
    intro x hxU hxL
    simp only [U, L, mem_filter, mem_univ, true_and] at hxU hxL
    exact lt_asymm hxU hxL
  have hFUL : F ∪ U ∪ L = univ := by
    ext x
    simp only [F, U, L, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy (e0 x) (e0 (τ x)) with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl (e0.injective heq).symm)
    · exact Or.inr hgt
  have hcard_UL : U.card = L.card := by
    refine Finset.card_bij (fun x _ ↦ τ x) ?_ ?_ ?_
    · intro x hx
      simp only [U, L, mem_filter, mem_univ, true_and] at hx ⊢
      rwa [hτ x]
    · intro x _ y _ hxy
      exact hτ.injective hxy
    · intro y hy
      refine ⟨τ y, ?_, hτ y⟩
      simp only [U, L, mem_filter, mem_univ, true_and] at hy ⊢
      rwa [hτ y]
  have hsum_α : F.card + U.card + L.card = N * N := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hFL, hUL⟩)
    have h2 := Finset.card_union_of_disjoint hFU
    rw [hFUL, card_univ, hcard] at h1
    omega
  let D : Finset (Fin N × Fin N) := univ.filter fun p ↦ p.1 = p.2
  let P : Finset (Fin N × Fin N) := univ.filter fun p ↦ p.1 < p.2
  let Q : Finset (Fin N × Fin N) := univ.filter fun p ↦ p.2 < p.1
  have hDP : Disjoint D P := by
    rw [Finset.disjoint_left]
    intro p hD hP
    simp only [D, P, mem_filter, mem_univ, true_and] at hD hP
    exact lt_irrefl _ (hD ▸ hP)
  have hDQ : Disjoint D Q := by
    rw [Finset.disjoint_left]
    intro p hD hQ
    simp only [D, Q, mem_filter, mem_univ, true_and] at hD hQ
    exact lt_irrefl _ (hD ▸ hQ)
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hP hQ
    simp only [P, Q, mem_filter, mem_univ, true_and] at hP hQ
    exact lt_asymm hP hQ
  have hDPQ : D ∪ P ∪ Q = univ := by
    ext ⟨r, s⟩
    simp only [D, P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases lt_trichotomy r s with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl heq)
    · exact Or.inr hgt
  have hcard_D : D.card = N := by
    have hbij : D.card = (univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _) ?_ ?_
      · intro ⟨r₁, s₁⟩ h1 ⟨r₂, s₂⟩ h2 hrs
        simp only [D, mem_filter, mem_univ, true_and] at h1 h2
        exact Prod.ext hrs (h1.symm.trans (hrs.trans h2))
      · intro r _
        exact ⟨(r, r), by simp [D], rfl⟩
    simpa using hbij
  have hcard_PQ : P.card = Q.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨r, s⟩ h
      simpa [P, Q] using h
    · intro ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ h
      cases h; rfl
    · intro ⟨r, s⟩ h
      exact ⟨(s, r), by simpa [P, Q] using h, rfl⟩
  have hsum_P : D.card + P.card + Q.card = N * N := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDQ, hPQ⟩)
    have h2 := Finset.card_union_of_disjoint hDP
    rw [hDPQ, card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    omega
  have hPU_card : P.card = U.card := by
    have hF_card : F.card = N := hfix
    omega
  let eF : Fin N ≃ {x : α // x ∈ F} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hfix)).symm
  let eP : {p : Fin N × Fin N // p ∈ P} ≃ {x : α // x ∈ U} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hPU_card])
  let f : Fin N × Fin N → α := fun p ↦
    if h1 : p.1 = p.2 then (eF p.1).1
    else if h2 : p.1 < p.2 then (eP ⟨p, by simp [P, h2]⟩).1
    else τ (eP ⟨(p.2, p.1), by
      simp only [P, mem_filter, mem_univ, true_and]
      exact lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)⟩).1
  have hf_mem_F (r : Fin N) : f (r, r) ∈ F := by
    simp [f]
  have hf_mem_U {r s : Fin N} (h : r < s) : f (r, s) ∈ U := by
    have hne : r ≠ s := ne_of_lt h
    simp [f, hne, h]
  have hf_mem_L {r s : Fin N} (h : s < r) : f (r, s) ∈ L := by
    have hne : r ≠ s := ne_of_gt h
    have hnot : ¬ r < s := not_lt_of_gt h
    have hxU : (eP ⟨(s, r), by simp [P, h]⟩).1 ∈ U := (eP ⟨(s, r), by simp [P, h]⟩).2
    simp only [f, hne, hnot, ↓reduceDIte]
    simp only [U, L, mem_filter, mem_univ, true_and] at hxU ⊢
    rwa [hτ]
  have hf_inj : Function.Injective f := by
    intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
    rcases lt_trichotomy r₁ s₁ with h1 | rfl | h1 <;>
      rcases lt_trichotomy r₂ s₂ with h2 | rfl | h2
    · have hne1 : r₁ ≠ s₁ := ne_of_lt h1
      have hne2 : r₂ ≠ s₂ := ne_of_lt h2
      simp only [f, hne1, h1, hne2, h2, ↓reduceDIte] at heq
      have hsub := eP.injective (Subtype.ext heq)
      exact congrArg Subtype.val hsub
    · exact absurd (heq ▸ hf_mem_U h1) (Finset.disjoint_left.mp hFU (hf_mem_F r₂))
    · exact absurd (heq ▸ hf_mem_U h1) (Finset.disjoint_right.mp hUL (hf_mem_L h2))
    · exact absurd (heq ▸ hf_mem_F r₁) (Finset.disjoint_right.mp hFU (hf_mem_U h2))
    · simp only [f, ↓reduceDIte] at heq
      have hr := eF.injective (Subtype.ext heq)
      exact Prod.ext hr hr
    · exact absurd (heq ▸ hf_mem_F r₁) (Finset.disjoint_right.mp hFL (hf_mem_L h2))
    · exact absurd (heq ▸ hf_mem_L h1) (Finset.disjoint_left.mp hUL (hf_mem_U h2))
    · exact absurd (heq ▸ hf_mem_L h1) (Finset.disjoint_left.mp hFL (hf_mem_F r₂))
    · have hne1 : r₁ ≠ s₁ := ne_of_gt h1
      have hne2 : r₂ ≠ s₂ := ne_of_gt h2
      have hnot1 : ¬ r₁ < s₁ := not_lt_of_gt h1
      have hnot2 : ¬ r₂ < s₂ := not_lt_of_gt h2
      simp only [f, hne1, hnot1, hne2, hnot2, ↓reduceDIte] at heq
      have hsub := eP.injective (Subtype.ext (hτ.injective heq))
      have hpair : (s₁, r₁) = (s₂, r₂) := congrArg Subtype.val hsub
      exact Prod.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair)
  have hf_bij : Function.Bijective f := by
    have hcard_eq : Fintype.card (Fin N × Fin N) = Fintype.card α := by
      rw [Fintype.card_prod, Fintype.card_fin, hcard]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun r s ↦ ?_⟩
  change τ (f (r, s)) = f (s, r)
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have hne1 : r ≠ s := ne_of_lt hlt
    have hne2 : s ≠ r := ne_of_gt hlt
    have hnot : ¬ s < r := not_lt_of_gt hlt
    simp [f, hne1, hlt, hne2, hnot]
  · have hmem := hf_mem_F r
    simp only [F, mem_filter, mem_univ, true_and] at hmem
    exact hmem
  · have hne1 : r ≠ s := ne_of_gt hgt
    have hne2 : s ≠ r := ne_of_lt hgt
    have hnot : ¬ r < s := not_lt_of_gt hgt
    simp only [f, hne1, hnot, hne2, hgt, ↓reduceDIte]
    exact hτ _

/-! ### Section 5.1: C-NOT Matrix Transpose -/

/-- The parallel bipartite CNOT involution on `2m` qubits: for each `k ∈ Fin m`, qubit `2k`
controls qubit `2k + 1` (§5.1). -/
public def cnotPairMap (m : ℕ) (x : Fin (2 * m) → Bool) : Fin (2 * m) → Bool :=
  fun i ↦ if i.val % 2 = 0 then x i else x i ^^ x ⟨i.val - 1, by omega⟩

/-- Entry formula for `cnotPairMap`. -/
theorem cnotPairMap_apply (m : ℕ) (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    cnotPairMap m x i = if i.val % 2 = 0 then x i else x i ^^ x ⟨i.val - 1, by omega⟩ := by
  rfl

/-- `cnotPairMap m` is an involution (§5.1, line 451). -/
theorem cnotPairMap_involutive (m : ℕ) : Function.Involutive (cnotPairMap m) := by
  intro x
  funext i
  by_cases h : i.val % 2 = 0
  · simp [cnotPairMap, h]
  · have hprev : (i.val - 1) % 2 = 0 := by omega
    simp [cnotPairMap, h, hprev]

/-- Fixed points of `cnotPairMap m` are exactly those bitstrings with all control bits `2k` equal
to `false` (§5.1, line 450). -/
theorem cnotPairMap_fixed_iff (m : ℕ) (x : Fin (2 * m) → Bool) :
    cnotPairMap m x = x ↔ ∀ k : Fin m, x ⟨2 * k.val, by omega⟩ = false := by
  constructor
  · intro hfix k
    have h1 := congrFun hfix ⟨2 * k.val + 1, by omega⟩
    have hodd : (2 * k.val + 1) % 2 ≠ 0 := by omega
    simp only [cnotPairMap, hodd, ↓reduceIte, Nat.add_sub_cancel] at h1
    cases hctrl : x ⟨2 * k.val, by omega⟩ <;> simp [hctrl] at h1 ⊢
  · intro hzero
    funext i
    by_cases h : i.val % 2 = 0
    · simp [cnotPairMap, h]
    · have hk : (i.val - 1) / 2 < m := by omega
      have heq : (⟨i.val - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * ((i.val - 1) / 2), by omega⟩ := by
        ext; dsimp; omega
      simp only [cnotPairMap, h, ↓reduceIte, heq, hzero ⟨(i.val - 1) / 2, hk⟩, Bool.xor_false]

/-- Exactly `2^m = N` computational basis states are fixed by `cnotPairMap m` (§5.1, line 451). -/
theorem card_fixedPoints_cnotPairMap (m : ℕ) :
    (univ.filter fun x : Fin (2 * m) → Bool ↦ cnotPairMap m x = x).card = 2 ^ m := by
  let e : {x : Fin (2 * m) → Bool // cnotPairMap m x = x} ≃ (Fin m → Bool) :=
    { toFun := fun ⟨x, _⟩ k ↦ x ⟨2 * k.val + 1, by omega⟩
      invFun := fun f ↦
        ⟨fun i ↦ if i.val % 2 = 0 then false else f ⟨i.val / 2, by omega⟩, by
          rw [cnotPairMap_fixed_iff]
          intro k
          have heven : (2 * k.val) % 2 = 0 := by omega
          simp [heven]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext i
        by_cases h : i.val % 2 = 0
        · have hk : i.val / 2 < m := by omega
          have heq : i = ⟨2 * (i.val / 2), by omega⟩ := by ext; dsimp; omega
          simp only [h, ↓reduceIte]
          rw [heq, (cnotPairMap_fixed_iff m x).mp hx ⟨i.val / 2, hk⟩]
        · simp only [h, ↓reduceIte]
          congr 1
          ext; dsimp; omega
      right_inv := fun f ↦ by
        funext k
        have hodd : (2 * k.val + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]
        congr 1
        ext; dsimp; omega }
  have hcard : (univ.filter fun x : Fin (2 * m) → Bool ↦ cnotPairMap m x = x).card =
      Fintype.card (Fin m → Bool) := by
    have h1 := Fintype.card_congr e
    simpa [Fintype.card_subtype] using h1
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private def cnotPairWires (m : ℕ) (k : Fin m) : Fin 2 ↪ Fin (2 * m) :=
  ⟨![⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.ext_iff] at hab
      omega
    · simp only [Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.ext_iff] at hab
      omega
    · rfl⟩

/-- Single CNOT gate placed on control qubit `2k` and target qubit `2k + 1` (§5.1). -/
noncomputable def cnotPairGate (m : ℕ) (k : Fin m) : PlacedGate (2 * m) :=
  ⟨2, Gate.cnot, cnotPairWires m k⟩

/-- Basis-state action of `cnotPairGate m k`: flips target qubit `2k + 1` controlled by `2k`. -/
theorem cnotPairGate_eval_ket (m : ℕ) (k : Fin m) (x : Fin (2 * m) → Bool) :
    (cnotPairGate m k).eval (ket x) =
      ket (Function.update x ⟨2 * k.val + 1, by omega⟩
        (x ⟨2 * k.val + 1, by omega⟩ ^^ x ⟨2 * k.val, by omega⟩)) := by
  have hstep :=
    PlacedGate.eval_ofPerm_ket_of_update
      (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ Function.update z 1 (z 1 ^^ z 0))
        (fun z ↦ by funext i; fin_cases i <;> simp [Function.update]))
      (cnotPairWires m k) 1 (fun z ↦ z 1 ^^ z 0) (fun _ ↦ rfl) x
  exact hstep

/-- **The C-NOT Matrix Transpose Circuit** on `2m` qubits: `m` parallel bipartite CNOT gates
on disjoint qubit pairs `(2k, 2k + 1)` (§5.1, Fig. 34 & Fig. 35). -/
noncomputable def cnotTransposeCircuit (m : ℕ) : Circuit (2 * m) :=
  (List.finRange m).map (cnotPairGate m)

/-- `cnotTransposeCircuit m` has gate count `m` (= `n / 2` for `n = 2m` qubits). -/
theorem cnotTransposeCircuit_length (m : ℕ) : (cnotTransposeCircuit m).length = m := by
  simp [cnotTransposeCircuit]

/-- `cnotTransposeCircuit m` uses exclusively bipartite 2-qubit CNOT gates (§5.1, line 603). -/
theorem cnotTransposeCircuit_isOver_cnot (m : ℕ) :
    Circuit.IsOver {⟨2, Gate.cnot⟩} (cnotTransposeCircuit m) := by
  intro g hg
  simp only [cnotTransposeCircuit, List.mem_map, List.mem_finRange, true_and] at hg
  obtain ⟨k, rfl⟩ := hg
  rfl

/-- Basis-state action of `cnotTransposeCircuit m`: implements `cnotPairMap m` (§5.1). -/
theorem cnotTransposeCircuit_eval_ket (m : ℕ) (x : Fin (2 * m) → Bool) :
    (cnotTransposeCircuit m).eval (ket x) = ket (cnotPairMap m x) := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ m),
      Circuit.eval (((List.finRange m).take r).map (cnotPairGate m)) (ket x) =
        ket (fun i : Fin (2 * m) ↦
          if i.val < 2 * r ∧ i.val % 2 ≠ 0 then x i ^^ x ⟨i.val - 1, by omega⟩ else x i) by
    have hm := h m le_rfl
    rw [List.take_of_length_le (by simp)] at hm
    refine hm.trans ?_
    congr 1
    funext i
    by_cases hmod : i.val % 2 = 0
    · simp [cnotPairMap, hmod]
    · simp [cnotPairMap, hmod, i.isLt]
  intro r hr
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have htake : (List.finRange m).take (r + 1) =
        (List.finRange m).take r ++ [⟨r, hr⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append, ih hr',
      Circuit.eval_cons, Circuit.eval_nil, cnotPairGate_eval_ket]
    congr 1
    funext i
    by_cases hi : i = ⟨2 * r + 1, by omega⟩
    · subst hi
      have hlt : ¬ (2 * r + 1 < 2 * r) := by omega
      have hlt2 : 2 * r + 1 < 2 * (r + 1) := by omega
      have heven : (2 * r) % 2 = 0 := by omega
      simp [Function.update_self, hlt, hlt2, heven]
    · rw [Function.update_of_ne hi]
      have hval : i.val ≠ 2 * r + 1 := fun h ↦ hi (Fin.ext h)
      by_cases hmod : i.val % 2 = 0
      · simp [hmod]
      · have hlt_iff : i.val < 2 * r ↔ i.val < 2 * (r + 1) := by omega
        simp [hmod, hlt_iff]

/-- **Main C-NOT Matrix Transpose Theorem (§5.1)**:
For every `m : ℕ` (`N = 2^m`, `n = 2m` qubits), there exists a transpose-compatible matrix
encoding `B : Fin (2^m) × Fin (2^m) ≃ (Fin (2 * m) → Bool)` such that `cnotTransposeCircuit m`
transposes every `2^m × 2^m` matrix `A`. -/
theorem cnotTranspose_exists_encoding (m : ℕ) :
    ∃ B : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool),
      IsTransposeEncoding (cnotPairMap m) B ∧
        ∀ A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ,
          (cnotTransposeCircuit m).eval (encodeMatrix B A) = encodeMatrix B Aᵀ := by
  have hcard : Fintype.card (Fin (2 * m) → Bool) = 2 ^ m * 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add, two_mul]
  obtain ⟨B, hB⟩ := exists_transposeEncoding_of_involution (cnotPairMap_involutive m) hcard
    (card_fixedPoints_cnotPairMap m)
  exact ⟨B, hB, fun A ↦
    eval_encodeMatrix_eq_transpose (cnotTransposeCircuit m) (cnotPairMap_involutive m)
      (cnotTransposeCircuit_eval_ket m) hB A⟩

/-! ### Section 5.2: SWAP Matrix Transpose, `U₃` Switch Gate, and Controlled-SWAP Circuit -/

/-- The 2-qubit **SWAP** gate `|a, b⟩ ↦ |b, a⟩` (§5.2). -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun z ↦ ![z 1, z 0]) fun z ↦ by
    funext i; fin_cases i <;> rfl

/-- The 3-qubit **controlled-SWAP (Fredkin)** gate `|c, a, b⟩ ↦ |c, b, a⟩` if `c = 1`, else
`|c, a, b⟩` (§5.2). -/
noncomputable def cswapGate : Gate 3 :=
  Gate.ofInvolutive (fun z ↦ if z 0 then ![z 0, z 2, z 1] else z) fun z ↦ by
    funext i
    by_cases h0 : z 0
    · fin_cases i <;> simp [h0]
    · simp [h0]

/-- Adjacent-pair SWAP involution on `2m` qubits: swaps qubit `2k` and `2k + 1` for each
`k ∈ Fin m` (§5.2, Fig. 41 & matrix `D`). -/
public def swapPairMap (m : ℕ) (x : Fin (2 * m) → Bool) : Fin (2 * m) → Bool :=
  fun i ↦ if h : i.val % 2 = 0 then x ⟨i.val + 1, by omega⟩ else x ⟨i.val - 1, by omega⟩

/-- Entry formula for `swapPairMap`. -/
theorem swapPairMap_apply (m : ℕ) (x : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    swapPairMap m x i =
      if h : i.val % 2 = 0 then x ⟨i.val + 1, by omega⟩ else x ⟨i.val - 1, by omega⟩ := by
  rfl

/-- `swapPairMap m` is an involution (§5.2). -/
theorem swapPairMap_involutive (m : ℕ) : Function.Involutive (swapPairMap m) := by
  intro x
  funext i
  by_cases h : i.val % 2 = 0
  · have hodd : (i.val + 1) % 2 ≠ 0 := by omega
    simp [swapPairMap, h, hodd]
  · have heven : (i.val - 1) % 2 = 0 := by omega
    have hadd : i.val - 1 + 1 = i.val := by omega
    simp [swapPairMap, h, heven, hadd]

/-- Fixed points of `swapPairMap m` are bitstrings with `x (2k) = x (2k + 1)` for all `k`. -/
theorem swapPairMap_fixed_iff (m : ℕ) (x : Fin (2 * m) → Bool) :
    swapPairMap m x = x ↔ ∀ k : Fin m, x ⟨2 * k.val, by omega⟩ = x ⟨2 * k.val + 1, by omega⟩ := by
  constructor
  · intro hfix k
    have h0 := congrFun hfix ⟨2 * k.val, by omega⟩
    have heven : (2 * k.val) % 2 = 0 := by omega
    simpa [swapPairMap, heven] using h0.symm
  · intro heq
    funext i
    by_cases h : i.val % 2 = 0
    · have hk : i.val / 2 < m := by omega
      have h1 := heq ⟨i.val / 2, hk⟩
      have hi1 : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m)) = i := by ext; dsimp; omega
      have hi2 : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨i.val + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hi1, hi2] at h1
      simp [swapPairMap, h, h1.symm]
    · have hk : i.val / 2 < m := by omega
      have h1 := heq ⟨i.val / 2, hk⟩
      have hi1 : (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m)) = ⟨i.val - 1, by omega⟩ := by
        ext; dsimp; omega
      have hi2 : (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m)) = i := by ext; dsimp; omega
      rw [hi1, hi2] at h1
      simp [swapPairMap, h, h1]

/-- Exactly `2^m = N` computational basis states are fixed by `swapPairMap m` (§5.2). -/
theorem card_fixedPoints_swapPairMap (m : ℕ) :
    (univ.filter fun x : Fin (2 * m) → Bool ↦ swapPairMap m x = x).card = 2 ^ m := by
  let e : {x : Fin (2 * m) → Bool // swapPairMap m x = x} ≃ (Fin m → Bool) :=
    { toFun := fun ⟨x, _⟩ k ↦ x ⟨2 * k.val, by omega⟩
      invFun := fun f ↦
        ⟨fun i ↦ f ⟨i.val / 2, by omega⟩, by
          rw [swapPairMap_fixed_iff]
          intro k
          congr 1
          ext; dsimp; omega⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        funext i
        dsimp only
        have hk : i.val / 2 < m := by omega
        by_cases h : i.val % 2 = 0
        · congr 1; ext; dsimp; omega
        · rw [(swapPairMap_fixed_iff m x).mp hx ⟨i.val / 2, hk⟩]
          congr 1; ext; dsimp; omega
      right_inv := fun f ↦ by
        funext k
        dsimp only
        congr 1; ext; dsimp; omega }
  have hcard : (univ.filter fun x : Fin (2 * m) → Bool ↦ swapPairMap m x = x).card =
      Fintype.card (Fin m → Bool) := by
    have h1 := Fintype.card_congr e
    simpa [Fintype.card_subtype] using h1
  rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private def swapWires {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij hab | exact absurd hij hab.symm⟩

/-- Single SWAP gate placed on qubits `(a, b)` with `a ≠ b`. -/
noncomputable def placedSwap {n : ℕ} (a b : Fin n) (hab : a ≠ b) : PlacedGate n :=
  ⟨2, swapGate, swapWires a b hab⟩

/-- Basis-state action of `placedSwap a b hab`: exchanges bits `a` and `b`. -/
theorem placedSwap_eval_ket {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → Bool) :
    (placedSwap a b hab).eval (ket x) =
      ket (fun i ↦ if i = a then x b else if i = b then x a else x i) := by
  have hstep := PlacedGate.eval_ofPerm_ket
    (Function.Involutive.toPerm (fun z : Fin 2 → Bool ↦ ![z 1, z 0])
      (fun z ↦ by funext i; fin_cases i <;> rfl))
    (swapWires a b hab) x
  change (placedSwap a b hab).eval (ket x) = _ at hstep
  rw [hstep]
  congr 1
  funext i
  by_cases ha : i = a
  · have h1 : i = swapWires a b hab 0 := ha
    rw [h1, splitEquiv_symm_apply_wire]
    change x b = if a = a then x b else if a = b then x a else x a
    simp
  · by_cases hb : i = b
    · have h1 : i = swapWires a b hab 1 := hb
      rw [h1, splitEquiv_symm_apply_wire]
      change x a = if b = a then x b else if b = b then x a else x b
      simp [hab.symm]
    · have hnot : ¬ ∃ k : Fin 2, swapWires a b hab k = i := by
        rintro ⟨k, hk⟩
        fin_cases k
        · exact ha hk.symm
        · exact hb hk.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_apply_snd]
      simp [ha, hb]

/-- Adjacent-pair SWAP circuit on `2m` qubits (§5.2, Fig. 41). -/
noncomputable def swapTransposeCircuit (m : ℕ) : Circuit (2 * m) :=
  (List.finRange m).map fun k ↦
    placedSwap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ (by simp [Fin.ext_iff])

/-- Basis-state action of `swapTransposeCircuit m`: implements `swapPairMap m` (§5.2). -/
theorem swapTransposeCircuit_eval_ket (m : ℕ) (x : Fin (2 * m) → Bool) :
    (swapTransposeCircuit m).eval (ket x) = ket (swapPairMap m x) := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ m),
      Circuit.eval (n := 2 * m) (((List.finRange m).take r).map fun k : Fin m ↦
        placedSwap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          (by simp [Fin.ext_iff])) (ket x) =
        ket (fun i : Fin (2 * m) ↦
          if i.val < 2 * r then swapPairMap m x i else x i) by
    have hm := h m le_rfl
    rw [List.take_of_length_le (by simp)] at hm
    refine hm.trans ?_
    congr 1
    funext i
    simp [i.isLt]
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have htake : (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [⟨r, hr⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append, ih hr',
      Circuit.eval_cons, Circuit.eval_nil, placedSwap_eval_ket]
    congr 1
    funext i
    by_cases h0 : i = ⟨2 * r, by omega⟩
    · subst h0
      have hlt : 2 * r < 2 * (r + 1) := by omega
      have hlt' : ¬ (2 * r + 1 < 2 * r) := by omega
      have heven : (2 * r) % 2 = 0 := by omega
      simp [hlt, hlt', swapPairMap, heven]
    · by_cases h1 : i = ⟨2 * r + 1, by omega⟩
      · subst h1
        have hlt : 2 * r + 1 < 2 * (r + 1) := by omega
        simp [h0, hlt, swapPairMap]
      · have hv0 : i.val ≠ 2 * r := fun heq ↦ h0 (Fin.ext heq)
        have hv1 : i.val ≠ 2 * r + 1 := fun heq ↦ h1 (Fin.ext heq)
        have hiff : i.val < 2 * r ↔ i.val < 2 * (r + 1) := by omega
        simp [h0, h1, hiff]

/-- **Main Adjacent-Pair SWAP Matrix Transpose Theorem (§5.2)**:
For every `m : ℕ` (`N = 2^m`), there exists a transpose-compatible encoding `D` such that
`swapTransposeCircuit m` transposes every `2^m × 2^m` matrix `A`. -/
theorem swapTranspose_exists_encoding (m : ℕ) :
    ∃ D : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool),
      IsTransposeEncoding (swapPairMap m) D ∧
        ∀ A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ,
          (swapTransposeCircuit m).eval (encodeMatrix D A) = encodeMatrix D Aᵀ := by
  have hcard : Fintype.card (Fin (2 * m) → Bool) = 2 ^ m * 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add, two_mul]
  obtain ⟨D, hD⟩ := exists_transposeEncoding_of_involution (swapPairMap_involutive m) hcard
    (card_fixedPoints_swapPairMap m)
  exact ⟨D, hD, fun A ↦
    eval_encodeMatrix_eq_transpose (swapTransposeCircuit m) (swapPairMap_involutive m)
      (swapTransposeCircuit_eval_ket m) hD A⟩

/-- Matrix of the single-qubit Qiskit `U₃(θ, φ, λ)` gate (§5.2, line 642). -/
private noncomputable def u3Matrix (θ φ lam : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, false => (Real.cos (θ / 2) : ℂ)
    | false, true => -Complex.exp (lam * Complex.I) * (Real.sin (θ / 2) : ℂ)
    | true, false => Complex.exp (φ * Complex.I) * (Real.sin (θ / 2) : ℂ)
    | true, true => Complex.exp ((φ + lam) * Complex.I) * (Real.cos (θ / 2) : ℂ)

private theorem u3Matrix_mem_unitaryGroup (θ φ lam : ℝ) :
    u3Matrix θ φ lam ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hcs : ((Real.cos (θ / 2) : ℂ) ^ 2) + ((Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hexp_mul (a : ℝ) : Complex.exp (a * Complex.I) * Complex.exp (-(a * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hstar_exp (a : ℝ) :
      (starRingEnd ℂ) (Complex.exp (a * Complex.I)) = Complex.exp (-(a * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hstar_add :
      (starRingEnd ℂ) (Complex.exp (((φ : ℂ) + (lam : ℂ)) * Complex.I)) =
        Complex.exp (-(((φ : ℂ) + (lam : ℂ)) * Complex.I)) := by
    rw [← Complex.ofReal_add]
    exact hstar_exp (φ + lam)
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases b <;> cases c
  · simp only [u3Matrix, Matrix.of_apply, Matrix.star_apply, Complex.star_def, star_mul',
      star_neg, Complex.conj_ofReal, ↓reduceIte, hstar_exp]
    calc
      -Complex.exp (lam * Complex.I) * (Real.sin (θ / 2) : ℂ) *
            (-Complex.exp (-(lam * Complex.I)) * (Real.sin (θ / 2) : ℂ)) +
          (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)
        = (Real.cos (θ / 2) : ℂ) ^ 2 +
            (Complex.exp (lam * Complex.I) * Complex.exp (-(lam * Complex.I))) *
              (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
      _ = 1 := by rw [hexp_mul, one_mul, hcs]
  · simp only [u3Matrix, Matrix.of_apply, Matrix.star_apply, Bool.false_eq_true, ↓reduceIte,
      star_mul', Complex.star_def, Complex.conj_ofReal, hstar_exp, hstar_add]
    have hcomb : Complex.exp (lam * Complex.I) * Complex.exp (-((φ + lam) * Complex.I)) =
        Complex.exp (-(φ * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      -Complex.exp (lam * Complex.I) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (-(((φ : ℂ) + (lam : ℂ)) * Complex.I)) * (Real.cos (θ / 2) : ℂ)) +
          (Real.cos (θ / 2) : ℂ) * (Complex.exp (-(φ * Complex.I)) * (Real.sin (θ / 2) : ℂ))
        = (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (-(φ * Complex.I)) -
              Complex.exp (lam * Complex.I) * Complex.exp (-((φ + lam) * Complex.I))) := by
          push_cast; ring
      _ = 0 := by rw [hcomb, sub_self, mul_zero]
  · simp only [u3Matrix, Matrix.of_apply, Matrix.star_apply, Bool.true_eq_false, ↓reduceIte,
      star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, hstar_exp]
    have hcomb : Complex.exp ((φ + lam) * Complex.I) * Complex.exp (-(lam * Complex.I)) =
        Complex.exp (φ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      Complex.exp (((φ : ℂ) + (lam : ℂ)) * Complex.I) * (Real.cos (θ / 2) : ℂ) *
            (-Complex.exp (-(lam * Complex.I)) * (Real.sin (θ / 2) : ℂ)) +
          Complex.exp (φ * Complex.I) * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)
        = (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) *
            (Complex.exp (φ * Complex.I) -
              Complex.exp ((φ + lam) * Complex.I) * Complex.exp (-(lam * Complex.I))) := by
          push_cast; ring
      _ = 0 := by rw [hcomb, sub_self, mul_zero]
  · simp only [u3Matrix, Matrix.of_apply, Matrix.star_apply, ↓reduceIte, star_mul',
      Complex.star_def, Complex.conj_ofReal, hstar_exp, hstar_add]
    calc
      Complex.exp (((φ : ℂ) + (lam : ℂ)) * Complex.I) * (Real.cos (θ / 2) : ℂ) *
            (Complex.exp (-(((φ : ℂ) + (lam : ℂ)) * Complex.I)) * (Real.cos (θ / 2) : ℂ)) +
          Complex.exp (φ * Complex.I) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (-(φ * Complex.I)) * (Real.sin (θ / 2) : ℂ))
        = (Complex.exp ((φ + lam) * Complex.I) * Complex.exp (-((φ + lam) * Complex.I))) *
            (Real.cos (θ / 2) : ℂ) ^ 2 +
            (Complex.exp (φ * Complex.I) * Complex.exp (-(φ * Complex.I))) *
              (Real.sin (θ / 2) : ℂ) ^ 2 := by
          push_cast; ring
      _ = 1 := by
          rw [← Complex.ofReal_add, hexp_mul, hexp_mul, one_mul, one_mul, hcs]

/-- The single-qubit unitary gate `U₃(θ, φ, λ)` (§5.2, line 642). -/
noncomputable def u3Gate (θ φ lam : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨u3Matrix θ φ lam, u3Matrix_mem_unitaryGroup θ φ lam⟩

/-- When `(θ, φ, λ) = (0, 0, 0)`, `U₃(0, 0, 0)` is the identity gate (§5.2, line 642). -/
theorem u3Gate_zero_zero_zero : u3Gate 0 0 0 = 1 := by
  apply Subtype.ext
  ext b c
  cases b <;> cases c <;> simp [u3Gate, u3Matrix]

/-- When `(θ, φ, λ) = (π, 0, π)`, `U₃(π, 0, π)` is the Pauli `X` gate (§5.2, line 642). -/
theorem u3Gate_pi_zero_pi :
    (u3Gate π 0 π : Matrix Bool Bool ℂ) = Cslib.Quantum.pauliX := by
  ext b c
  cases b <;> cases c <;>
    simp [u3Gate, u3Matrix, Cslib.Quantum.pauliX_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.exp_pi_mul_I]

/-- Action of `u3Gate 0 0 0` on `|0⟩` leaves the switch qubit in `|0⟩` (§5.2). -/
theorem unitaryEquiv_u3Gate_zero_ket_false :
    unitaryEquiv (u3Gate 0 0 0) (ket false) = ket false := by
  rw [u3Gate_zero_zero_zero, unitaryEquiv_one]

/-- Action of `u3Gate π 0 π` on `|0⟩` flips the switch qubit to `|1⟩` (§5.2). -/
theorem unitaryEquiv_u3Gate_pi_ket_false :
    unitaryEquiv (u3Gate π 0 π) (ket false) = ket true := by
  ext b
  rw [unitaryEquiv_apply, u3Gate_pi_zero_pi, Cslib.Quantum.pauliX_mulVec, ket_apply, ket_apply]
  cases b <;> rfl

private def cswapWires {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 3 ↪ Fin (n + 1) :=
  ⟨![0, a.succ, b.succ], by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij (Fin.succ_ne_zero _).symm
      | exact absurd hij (Fin.succ_ne_zero _)
      | exact absurd (Fin.succ_injective _ hij) hab
      | exact absurd (Fin.succ_injective _ hij) hab.symm⟩

/-- Single controlled-SWAP (Fredkin) gate controlled by qubit `0`, swapping `Fin.succ a` and
`Fin.succ b`. -/
noncomputable def placedCSwap {n : ℕ} (a b : Fin n) (hab : a ≠ b) : PlacedGate (n + 1) :=
  ⟨3, cswapGate, cswapWires a b hab⟩

/-- Basis-state action of `placedCSwap a b hab`: swaps `a.succ` and `b.succ` iff control qubit `0`
is `true`. -/
theorem placedCSwap_eval_ket {n : ℕ} (a b : Fin n) (hab : a ≠ b) (y : Fin (n + 1) → Bool) :
    (placedCSwap a b hab).eval (ket y) =
      ket (if y 0 then
        fun i ↦ if i = a.succ then y b.succ else if i = b.succ then y a.succ else y i
      else y) := by
  have hstep := PlacedGate.eval_ofPerm_ket
    (Function.Involutive.toPerm (fun z : Fin 3 → Bool ↦ if z 0 then ![z 0, z 2, z 1] else z)
      (fun z ↦ by
        funext i
        by_cases h0 : z 0
        · fin_cases i <;> simp [h0]
        · simp [h0]))
    (cswapWires a b hab) y
  change (placedCSwap a b hab).eval (ket y) = _ at hstep
  rw [hstep]
  congr 1
  funext i
  by_cases hctrl : y 0
  · simp only [hctrl, ↓reduceIte]
    by_cases h0 : i = 0
    · have hw : i = cswapWires a b hab 0 := h0
      rw [hw, splitEquiv_symm_apply_wire]
      change (if y 0 then ![y 0, y b.succ, y a.succ] else y ∘ cswapWires a b hab) 0 =
        if (0 : Fin (n + 1)) = a.succ then y b.succ else if (0 : Fin (n + 1)) = b.succ then y a.succ
        else y 0
      simp [hctrl, (Fin.succ_ne_zero _).symm]
    · by_cases ha : i = a.succ
      · have hw : i = cswapWires a b hab 1 := ha
        rw [hw, splitEquiv_symm_apply_wire]
        change (if y 0 then ![y 0, y b.succ, y a.succ] else y ∘ cswapWires a b hab) 1 =
          if a.succ = a.succ then y b.succ else if a.succ = b.succ then y a.succ else y a.succ
        simp [hctrl]
      · by_cases hb : i = b.succ
        · have hw : i = cswapWires a b hab 2 := hb
          rw [hw, splitEquiv_symm_apply_wire]
          change (if y 0 then ![y 0, y b.succ, y a.succ] else y ∘ cswapWires a b hab) 2 =
            if b.succ = a.succ then y b.succ else if b.succ = b.succ then y a.succ else y b.succ
          have hba : b.succ ≠ a.succ := fun h ↦ hab (Fin.succ_injective _ h).symm
          simp [hctrl, hba]
        · have hnot : ¬ ∃ k : Fin 3, cswapWires a b hab k = i := by
            rintro ⟨k, hk⟩
            fin_cases k
            · exact h0 hk.symm
            · exact ha hk.symm
            · exact hb hk.symm
          rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_apply_snd]
          simp [ha, hb]
  · simp only [hctrl, Bool.false_eq_true, ↓reduceIte]
    have hfix : (Function.Involutive.toPerm
        (fun z : Fin 3 → Bool ↦ if z 0 then ![z 0, z 2, z 1] else z)
        (fun z ↦ by
          funext k
          by_cases h0 : z 0
          · fin_cases k <;> simp [h0]
          · simp [h0])) (y ∘ cswapWires a b hab) = y ∘ cswapWires a b hab := by
      change (if y 0 then ![y 0, y b.succ, y a.succ] else y ∘ cswapWires a b hab) =
        y ∘ cswapWires a b hab
      simp [hctrl]
    rw [hfix]
    exact congrFun ((splitEquiv (cswapWires a b hab)).symm_apply_apply y) i

/-- **Controlled-SWAP Matrix Transpose Circuit** on `2m + 1` qubits (wire `0` = switch control
qubit prepared by `U₃`; wires `1..2m` = `2m` data qubits; §5.2, Fig. 40 & Fig. 41). -/
noncomputable def cswapTransposeCircuit (m : ℕ) : Circuit (2 * m + 1) :=
  (List.finRange m).map fun k ↦
    placedCSwap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩ (by simp [Fin.ext_iff])

/-- Basis-state action of `cswapTransposeCircuit m`: identity when wire `0` is `false`, and
`swapPairMap m` on the data wires when wire `0` is `true` (§5.2). -/
theorem cswapTransposeCircuit_eval_ket (m : ℕ) (y : Fin (2 * m + 1) → Bool) :
    (cswapTransposeCircuit m).eval (ket y) =
      ket (Fin.cons (y 0) (if y 0 then swapPairMap m (y ∘ Fin.succ) else y ∘ Fin.succ)) := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ m),
      Circuit.eval (n := 2 * m + 1) (((List.finRange m).take r).map fun k : Fin m ↦
        placedCSwap ⟨2 * k.val, by omega⟩ ⟨2 * k.val + 1, by omega⟩
          (by simp [Fin.ext_iff])) (ket y) =
        ket (Fin.cons (y 0) fun i : Fin (2 * m) ↦
          if y 0 ∧ i.val < 2 * r then swapPairMap m (y ∘ Fin.succ) i else y i.succ) by
    have hm := h m le_rfl
    rw [List.take_of_length_le (by simp)] at hm
    refine hm.trans ?_
    congr 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · by_cases h0 : y 0 <;> simp [h0]
  intro r hr
  induction r with
  | zero =>
    simp only [List.take_zero, List.map_nil, Circuit.eval_nil]
    congr 1
    funext j
    refine Fin.cases rfl (fun i ↦ by simp) j
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have htake : (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [⟨r, hr⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append, ih hr',
      Circuit.eval_cons, Circuit.eval_nil, placedCSwap_eval_ket]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · by_cases h0 : y 0 <;> simp [h0]
    · by_cases h0 : y 0
      · simp only [Fin.cons_zero, h0, ↓reduceIte, Fin.cons_succ, true_and]
        by_cases ha : i = ⟨2 * r, by omega⟩
        · subst ha
          have hlt : 2 * r < 2 * (r + 1) := by omega
          have hlt' : ¬ (2 * r + 1 < 2 * r) := by omega
          have heven : (2 * r) % 2 = 0 := by omega
          simp [hlt, hlt', swapPairMap, heven]
        · by_cases hb : i = ⟨2 * r + 1, by omega⟩
          · subst hb
            have hlt : 2 * r + 1 < 2 * (r + 1) := by omega
            simp [hlt, swapPairMap]
          · have hv0 : i.val ≠ 2 * r := fun heq ↦ ha (Fin.ext heq)
            have hv1 : i.val ≠ 2 * r + 1 := fun heq ↦ hb (Fin.ext heq)
            have hiff : i.val < 2 * r ↔ i.val < 2 * (r + 1) := by omega
            have hne1 : i.succ ≠ ⟨2 * r + 1, by omega⟩ :=
              fun h ↦ hv0 (by simpa [Fin.ext_iff] using h)
            have hne2 : i.succ ≠ ⟨2 * r + 1 + 1, by omega⟩ :=
              fun h ↦ hv1 (by simpa [Fin.ext_iff] using h)
            simp [hne1, hne2, hiff]
      · simp [h0]

/-- Product embedding of a switch qubit state `ctrl` and a `2m`-qubit data state `ψ` into
`Qubits (2 * m + 1)`. -/
noncomputable def embedSwitch (m : ℕ) (ctrl : EuclideanSpace ℂ Bool) (ψ : Qubits (2 * m)) :
    Qubits (2 * m + 1) :=
  WithLp.toLp 2 fun y ↦ ctrl.ofLp (y 0) * ψ.ofLp (y ∘ Fin.succ)

/-- **Controlled-SWAP Switch Disabled (`U₃(0, 0, 0) = I`, §5.2 line 642)**:
When the switch qubit is prepared with `U₃(0, 0, 0)`, the controlled-SWAP circuit leaves the
encoded matrix unchanged. -/
theorem cswapTranspose_disabled (m : ℕ) (D : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool))
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (cswapTransposeCircuit m).eval
        (embedSwitch m (unitaryEquiv (u3Gate 0 0 0) (ket false)) (encodeMatrix D A)) =
      embedSwitch m (ket false) (encodeMatrix D A) := by
  rw [unitaryEquiv_u3Gate_zero_ket_false]
  let τ : (Fin (2 * m + 1) → Bool) → Fin (2 * m + 1) → Bool :=
    fun y ↦ Fin.cons (y 0) (if y 0 then swapPairMap m (y ∘ Fin.succ) else y ∘ Fin.succ)
  have hτ : Function.Involutive τ := by
    intro y
    funext j
    refine Fin.cases (by simp [τ]) (fun i ↦ ?_) j
    by_cases h0 : y 0
    · simp only [τ, Fin.cons_zero, h0, ↓reduceIte, Fin.cons_succ]
      exact congrFun (swapPairMap_involutive m (y ∘ Fin.succ)) i
    · simp [τ, h0]
  ext y
  rw [circuit_eval_apply_of_involutive (cswapTransposeCircuit m) hτ
    (cswapTransposeCircuit_eval_ket m)]
  change (ket false).ofLp (τ y 0) * (encodeMatrix D A).ofLp (τ y ∘ Fin.succ) =
    (ket false).ofLp (y 0) * (encodeMatrix D A).ofLp (y ∘ Fin.succ)
  by_cases h0 : y 0
  · simp [τ, h0]
  · simp [τ, h0]

/-- **Controlled-SWAP Switch Enabled (`U₃(π, 0, π) = X`, §5.2 line 642)**:
When the switch qubit is prepared with `U₃(π, 0, π)`, the controlled-SWAP circuit transposes
every encoded `2^m × 2^m` matrix `A` to `Aᵀ`. -/
theorem cswapTranspose_enabled (m : ℕ) {D : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool)}
    (hD : IsTransposeEncoding (swapPairMap m) D)
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (cswapTransposeCircuit m).eval
        (embedSwitch m (unitaryEquiv (u3Gate π 0 π) (ket false)) (encodeMatrix D A)) =
      embedSwitch m (ket true) (encodeMatrix D Aᵀ) := by
  rw [unitaryEquiv_u3Gate_pi_ket_false]
  let τ : (Fin (2 * m + 1) → Bool) → Fin (2 * m + 1) → Bool :=
    fun y ↦ Fin.cons (y 0) (if y 0 then swapPairMap m (y ∘ Fin.succ) else y ∘ Fin.succ)
  have hτ : Function.Involutive τ := by
    intro y
    funext j
    refine Fin.cases (by simp [τ]) (fun i ↦ ?_) j
    by_cases h0 : y 0
    · simp only [τ, Fin.cons_zero, h0, ↓reduceIte, Fin.cons_succ]
      exact congrFun (swapPairMap_involutive m (y ∘ Fin.succ)) i
    · simp [τ, h0]
  ext y
  rw [circuit_eval_apply_of_involutive (cswapTransposeCircuit m) hτ
    (cswapTransposeCircuit_eval_ket m)]
  change (ket true).ofLp (τ y 0) * (encodeMatrix D A).ofLp (τ y ∘ Fin.succ) =
    (ket true).ofLp (y 0) * (encodeMatrix D Aᵀ).ofLp (y ∘ Fin.succ)
  by_cases h0 : y 0
  · obtain ⟨⟨r, s⟩, hrs⟩ := D.surjective (y ∘ Fin.succ)
    have hsucc : Fin.cons true (swapPairMap m (y ∘ Fin.succ)) ∘ Fin.succ =
        swapPairMap m (y ∘ Fin.succ) := by
      funext i; simp
    simp only [τ, Fin.cons_zero, h0, ket_apply, ↓reduceIte, one_mul]
    rw [hsucc, ← hrs, hD r s, encodeMatrix_apply, encodeMatrix_apply]
    rfl
  · simp [τ, h0]

/-! ### Section 5.3: General Rectangular Matrix Transpose via Zero-Padding -/

/-- Zero-pad an `r × c` matrix `E` into the top-left corner of an `N × N` matrix (§5.3). -/
public def padMatrixToSquare {r c : ℕ} (N : ℕ)
    (E : Matrix (Fin r) (Fin c) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    if hi : i.val < r then if hj : j.val < c then E ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0

/-- Minimal half-qubit count `m` such that `max r c ≤ 2^m` (giving `2m` total qubits, §5.3). -/
public def minSquareQubitHalf (r c : ℕ) : ℕ :=
  Nat.clog 2 (max r c)

/-- Equation lemma for `minSquareQubitHalf`. -/
theorem minSquareQubitHalf_eq (r c : ℕ) : minSquareQubitHalf r c = Nat.clog 2 (max r c) := by
  rfl

/-- `r ≤ 2 ^ minSquareQubitHalf r c`. -/
theorem le_two_pow_minSquareQubitHalf_left (r c : ℕ) : r ≤ 2 ^ minSquareQubitHalf r c :=
  le_trans (le_max_left r c) (Nat.le_pow_clog (by decide) (max r c))

/-- `c ≤ 2 ^ minSquareQubitHalf r c`. -/
theorem le_two_pow_minSquareQubitHalf_right (r c : ℕ) : c ≤ 2 ^ minSquareQubitHalf r c :=
  le_trans (le_max_right r c) (Nat.le_pow_clog (by decide) (max r c))

/-- Extracting the top-left `c × r` block of `(padMatrixToSquare N E)ᵀ` yields `Eᵀ` (§5.3). -/
theorem padMatrixToSquare_transpose_extract {r c N : ℕ} (hr : r ≤ N) (hc : c ≤ N)
    (E : Matrix (Fin r) (Fin c) ℂ) (j : Fin c) (i : Fin r) :
    (padMatrixToSquare N E)ᵀ (Fin.castLE hc j) (Fin.castLE hr i) = Eᵀ j i := by
  simp [padMatrixToSquare, i.isLt, j.isLt]

/-- Zero-padding an `r × c` matrix into `N × N` preserves squared Frobenius norm (§5.3). -/
theorem norm_sq_padMatrixToSquare {r c N : ℕ} (hr : r ≤ N) (hc : c ≤ N)
    (E : Matrix (Fin r) (Fin c) ℂ) :
    ∑ i : Fin N, ∑ j : Fin N, ‖padMatrixToSquare N E i j‖ ^ 2 =
      ∑ i : Fin r, ∑ j : Fin c, ‖E i j‖ ^ 2 := by
  have hrow (i : Fin N) :
      ∑ j : Fin N, ‖padMatrixToSquare N E i j‖ ^ 2 =
        if hi : i.val < r then ∑ j : Fin c, ‖E ⟨i.val, hi⟩ j‖ ^ 2 else 0 := by
    by_cases hi : i.val < r
    · simp only [hi, ↓reduceDIte]
      have hsub : (univ.image (Fin.castLE hc) : Finset (Fin N)) ⊆ univ := subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hc h)]
        refine sum_congr rfl fun j _ ↦ ?_
        simp [padMatrixToSquare, hi, j.isLt]
      · intro j _ hj
        have hge : ¬ j.val < c := by
          intro hlt
          exact hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        simp [padMatrixToSquare, hi, hge]
    · simp only [hi, ↓reduceDIte]
      refine sum_eq_zero fun j _ ↦ ?_
      simp [padMatrixToSquare, hi]
  simp_rw [hrow]
  have hsub : (univ.image (Fin.castLE hr) : Finset (Fin N)) ⊆ univ := subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hr h)]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  · intro i _ hi
    have hge : ¬ i.val < r := by
      intro hlt
      exact hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
    simp [hge]

/-- **General Rectangular Quantum Transpose Theorem (§5.3)**:
Embedding an `r × c` matrix `E` into `2^m × 2^m` (`m = minSquareQubitHalf r c`), applying
`cnotTransposeCircuit m` (under its transpose-compatible encoding `B`), and reading the top-left
`c × r` block recovers `Eᵀ`. -/
theorem rectangular_cnot_transpose {r c : ℕ} (E : Matrix (Fin r) (Fin c) ℂ) :
    let m := minSquareQubitHalf r c
    ∃ B : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool),
      ∀ (j : Fin c) (i : Fin r),
        ((cnotTransposeCircuit m).eval
          (encodeMatrix B (padMatrixToSquare (2 ^ m) E))).ofLp
          (B (Fin.castLE (le_two_pow_minSquareQubitHalf_right r c) j,
              Fin.castLE (le_two_pow_minSquareQubitHalf_left r c) i)) =
          Eᵀ j i := by
  intro m
  obtain ⟨B, _, htrans⟩ := cnotTranspose_exists_encoding m
  refine ⟨B, fun j i ↦ ?_⟩
  rw [htrans, encodeMatrix_apply,
    padMatrixToSquare_transpose_extract (le_two_pow_minSquareQubitHalf_left r c)
      (le_two_pow_minSquareQubitHalf_right r c)]

end Papers.arxiv_2305_05953
