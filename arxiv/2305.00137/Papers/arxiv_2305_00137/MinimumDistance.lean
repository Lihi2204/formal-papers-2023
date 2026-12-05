module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CharacteristicFunction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Minimum Distance of 2D-SC Codes via Characteristic Functions

Formalization of the remaining portion of Section IV.B (`Characteristic Function`, Theorem 3
`theo: distances`, and Example 5, formalized as `example7_*`) of Siyi Yang and Robert Calderbank,
*Spatially-Coupled QLDPC Codes* (`arXiv:2305.00137v6`): codeword and stabilizer indicator
characteristic functions, commutation/stabilizer algebraic bridges, cyclic Pauli weight, Theorem 3
(`scMinDistance`), and Example 5 (toric codeword is a stabilizer). Note that eq. (39) writes
$\langle U^{L_1}, V^{L_2}\rangle$ as a slip for $\langle U^{L_1}-1, V^{L_2}-1\rangle$
(cf. `SC_QLDPC_QuantumJournal.tex:718`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators Matrix
open QuantumInformation PaperLib

/-! ### Section 1: Codeword and stabilizer indicator characteristic functions -/

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem cyclic_coeff_sum {ι : Type*} {L₁ L₂ : ℕ} (s : Finset ι)
    (f : ι → CyclicBiLaurent L₁ L₂) (p : ZMod L₁ × ZMod L₂) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.coeff_zero]
  | @insert a s has _ => simp [Finset.sum_insert has]

private theorem fin_natCast_zmod_inj {L : ℕ} (a b : Fin L) :
    ((a : ℕ) : ZMod L) = ((b : ℕ) : ZMod L) ↔ a = b := by
  have : NeZero L := ⟨by have := a.isLt; omega⟩
  refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ by rw [h]⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv

private theorem fin_sum2_coeff {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂ → ZMod 2)
    (i₀ : Fin L₁) (j₀ : Fin L₂) :
    (∑ i : Fin L₁, ∑ j : Fin L₂,
      (AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (f i j) :
        CyclicBiLaurent L₁ L₂)).coeff ((i₀ : ZMod L₁), (j₀ : ZMod L₂)) = f i₀ j₀ := by
  rw [cyclic_coeff_sum, Finset.sum_eq_single i₀]
  · rw [cyclic_coeff_sum, Finset.sum_eq_single j₀]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro j _ hj
      have hne : (j : ZMod L₂) ≠ (j₀ : ZMod L₂) := fun e ↦ hj ((fin_natCast_zmod_inj j j₀).mp e)
      simp [AddMonoidAlgebra.coeff_single, hne]
    · intro hm; exact absurd (Finset.mem_univ j₀) hm
  · intro i _ hi; rw [cyclic_coeff_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (i : ZMod L₁) ≠ (i₀ : ZMod L₁) := fun e ↦ hi ((fin_natCast_zmod_inj i i₀).mp e)
    simp [AddMonoidAlgebra.coeff_single, hne]
  · intro hm; exact absurd (Finset.mem_univ i₀) hm

private theorem cyclicBiLaurent_ext_fin {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {x y : CyclicBiLaurent L₁ L₂}
    (h : ∀ (i : Fin L₁) (j : Fin L₂),
      x.coeff ((i : ZMod L₁), (j : ZMod L₂)) = y.coeff ((i : ZMod L₁), (j : ZMod L₂))) :
    x = y := by
  have : NeZero L₁ := ⟨by omega⟩; have : NeZero L₂ := ⟨by omega⟩
  refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun ⟨p₁, p₂⟩ ↦ ?_)
  simpa using h ⟨p₁.val, p₁.val_lt⟩ ⟨p₂.val, p₂.val_lt⟩

/-- Characteristic function $\mathbf{c}(U,V) \in \mathcal{P}^n[U,V]/\langle U^{L_1}-1,
V^{L_2}-1\rangle$ of a 2D-SC Pauli codeword `c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol`. -/
noncomputable def codewordCharFunc (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) : CyclicPauliMatrix L₁ L₂ 1 n :=
  (Matrix.of fun (_ : Fin 1) (k : Fin n) ↦
    ∑ i : Fin L₁, ∑ j : Fin L₂,
      AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (c (i, j, k)).xBit,
   Matrix.of fun (_ : Fin 1) (k : Fin n) ↦
    ∑ i : Fin L₁, ∑ j : Fin L₂,
      AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (c (i, j, k)).zBit)

@[simp] theorem codewordCharFunc_fst_apply (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) (a : Fin 1) (k : Fin n) :
    (codewordCharFunc L₁ L₂ c).1 a k =
      ∑ i : Fin L₁, ∑ j : Fin L₂,
        AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (c (i, j, k)).xBit := by rfl

@[simp] theorem codewordCharFunc_snd_apply (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) (a : Fin 1) (k : Fin n) :
    (codewordCharFunc L₁ L₂ c).2 a k =
      ∑ i : Fin L₁, ∑ j : Fin L₂,
        AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (c (i, j, k)).zBit := by rfl

theorem codewordCharFunc_coeff_fst (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) (i : Fin L₁) (j : Fin L₂) (k : Fin n) :
    ((codewordCharFunc L₁ L₂ c).1 0 k).coeff ((i : ZMod L₁), (j : ZMod L₂)) =
      (c (i, j, k)).xBit := fin_sum2_coeff (fun u v ↦ (c (u, v, k)).xBit) i j

theorem codewordCharFunc_coeff_snd (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) (i : Fin L₁) (j : Fin L₂) (k : Fin n) :
    ((codewordCharFunc L₁ L₂ c).2 0 k).coeff ((i : ZMod L₁), (j : ZMod L₂)) =
      (c (i, j, k)).zBit := fin_sum2_coeff (fun u v ↦ (c (u, v, k)).zBit) i j

/-- Extract the 2D-indexed Pauli codeword from a cyclic codeword characteristic function. -/
noncomputable def cyclicToCodeword (L₁ L₂ : ℕ) {n : ℕ}
    (cUV : CyclicPauliMatrix L₁ L₂ 1 n) : Fin L₁ × Fin L₂ × Fin n → PauliSymbol :=
  fun p ↦ PauliSymbol.ofBits
    ((cUV.1 0 p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)))
    ((cUV.2 0 p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)))

@[simp] theorem cyclicToCodeword_codewordCharFunc (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) :
    cyclicToCodeword L₁ L₂ (codewordCharFunc L₁ L₂ c) = c := by
  ext ⟨i, j, k⟩
  change PauliSymbol.ofBits
    (((codewordCharFunc L₁ L₂ c).1 0 k).coeff ((i : ZMod L₁), (j : ZMod L₂)))
    (((codewordCharFunc L₁ L₂ c).2 0 k).coeff ((i : ZMod L₁), (j : ZMod L₂))) = c (i, j, k)
  rw [codewordCharFunc_coeff_fst, codewordCharFunc_coeff_snd, PauliSymbol.ofBits_xBit_zBit]

theorem codewordCharFunc_cyclicToCodeword {L₁ L₂ n : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (cUV : CyclicPauliMatrix L₁ L₂ 1 n) :
    codewordCharFunc L₁ L₂ (cyclicToCodeword L₁ L₂ cUV) = cUV := by
  rcases cUV with ⟨cX, cZ⟩
  refine Prod.ext (Matrix.ext fun a k ↦ ?_) (Matrix.ext fun a k ↦ ?_) <;>
    obtain rfl : a = 0 := Subsingleton.elim a 0
  · exact cyclicBiLaurent_ext_fin hL₁ hL₂ fun i j ↦ by
      rw [codewordCharFunc_coeff_fst]; simp [cyclicToCodeword]
  · exact cyclicBiLaurent_ext_fin hL₁ hL₂ fun i j ↦ by
      rw [codewordCharFunc_coeff_snd]; simp [cyclicToCodeword]

theorem codewordCharFunc_injective (L₁ L₂ : ℕ) {n : ℕ} :
    Function.Injective (codewordCharFunc L₁ L₂ (n := n)) := fun _ _ h ↦ by
  simpa using congrArg (cyclicToCodeword L₁ L₂) h

/-- Characteristic function of a flattened Pauli vector `c : Fin (L₁ * L₂ * n) → PauliSymbol`. -/
noncomputable def codewordCharFuncFlat (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin (L₁ * L₂ * n) → PauliSymbol) : CyclicPauliMatrix L₁ L₂ 1 n :=
  codewordCharFunc L₁ L₂ (c ∘ flatten2DEquiv L₁ L₂ n)

theorem codewordCharFuncFlat_def (L₁ L₂ : ℕ) {n : ℕ} (c : Fin (L₁ * L₂ * n) → PauliSymbol) :
    codewordCharFuncFlat L₁ L₂ c = codewordCharFunc L₁ L₂ (c ∘ flatten2DEquiv L₁ L₂ n) := by rfl

/-- Polynomial lift of `codewordCharFunc L₁ L₂ c` in `PauliLaurentMatrix 1 n`. -/
noncomputable def codewordBiLaurentCharFunc (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) : PauliLaurentMatrix 1 n :=
  (Matrix.of fun (_ : Fin 1) (k : Fin n) ↦ ∑ i : Fin L₁, ∑ j : Fin L₂,
      LaurentPolynomial.C (LaurentPolynomial.C (c (i, j, k)).xBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ),
   Matrix.of fun (_ : Fin 1) (k : Fin n) ↦ ∑ i : Fin L₁, ∑ j : Fin L₂,
      LaurentPolynomial.C (LaurentPolynomial.C (c (i, j, k)).zBit) *
        LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ))

theorem codewordBiLaurentCharFunc_toCyclic (L₁ L₂ : ℕ) {n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) :
    ((codewordBiLaurentCharFunc L₁ L₂ c).1.map (biLaurentToCyclic L₁ L₂),
     (codewordBiLaurentCharFunc L₁ L₂ c).2.map (biLaurentToCyclic L₁ L₂)) =
      codewordCharFunc L₁ L₂ c := by
  refine Prod.ext (Matrix.ext fun a k ↦ ?_) (Matrix.ext fun a k ↦ ?_) <;>
    simp [codewordBiLaurentCharFunc, codewordCharFunc_fst_apply, codewordCharFunc_snd_apply,
      map_sum, biLaurentToCyclic_C_C_mul_monomial, Int.cast_natCast]

/-- Characteristic vector $\mathbf{s}(U,V) \in (\mathbb{F}_2[U,V]/\langle U^{L_1}-1,
V^{L_2}-1\rangle)^{1 \times r}$ of a stabilizer indicator vector. -/
noncomputable def syndromeCharFunc (L₁ L₂ : ℕ) {r : ℕ}
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2) : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂) :=
  Matrix.of fun (_ : Fin 1) (a : Fin r) ↦
    ∑ i : Fin L₁, ∑ j : Fin L₂, AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (s (i, j, a))

@[simp] theorem syndromeCharFunc_apply (L₁ L₂ : ℕ) {r : ℕ}
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2) (x : Fin 1) (a : Fin r) :
    syndromeCharFunc L₁ L₂ s x a = ∑ i : Fin L₁, ∑ j : Fin L₂,
      AddMonoidAlgebra.single ((i : ZMod L₁), (j : ZMod L₂)) (s (i, j, a)) := by rfl

theorem syndromeCharFunc_coeff (L₁ L₂ : ℕ) {r : ℕ}
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2) (i : Fin L₁) (j : Fin L₂) (a : Fin r) :
    (syndromeCharFunc L₁ L₂ s 0 a).coeff ((i : ZMod L₁), (j : ZMod L₂)) = s (i, j, a) :=
  fin_sum2_coeff (fun u v ↦ s (u, v, a)) i j

/-- Extract the 2D-indexed indicator vector from a `1 × r` cyclic characteristic row vector. -/
noncomputable def cyclicToSyndrome (L₁ L₂ : ℕ) {r : ℕ}
    (sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂)) : Fin L₁ × Fin L₂ × Fin r → ZMod 2 :=
  fun p ↦ (sUV 0 p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂))

@[simp] theorem cyclicToSyndrome_syndromeCharFunc (L₁ L₂ : ℕ) {r : ℕ}
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2) :
    cyclicToSyndrome L₁ L₂ (syndromeCharFunc L₁ L₂ s) = s := by
  ext ⟨i, j, a⟩
  change (syndromeCharFunc L₁ L₂ s 0 a).coeff ((i : ZMod L₁), (j : ZMod L₂)) = s (i, j, a)
  rw [syndromeCharFunc_coeff]

theorem syndromeCharFunc_cyclicToSyndrome {L₁ L₂ r : ℕ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂)) :
    syndromeCharFunc L₁ L₂ (cyclicToSyndrome L₁ L₂ sUV) = sUV := by
  refine Matrix.ext fun a b ↦ ?_; obtain rfl : a = 0 := Subsingleton.elim a 0
  refine cyclicBiLaurent_ext_fin hL₁ hL₂ fun i j ↦ ?_; rw [syndromeCharFunc_coeff]; rfl

/-- Stabilizer action $\mathbf{s}(U,V)\mathbf{F}(U^{-1},V^{-1})$ in `CyclicPauliMatrix`. -/
noncomputable def cyclicStabilizerAction {L₁ L₂ r n : ℕ}
    (sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂))
    (F : CyclicPauliMatrix L₁ L₂ r n) : CyclicPauliMatrix L₁ L₂ 1 n :=
  (sUV * F.invUV.1, sUV * F.invUV.2)

@[simp] theorem cyclicStabilizerAction_fst {L₁ L₂ r n : ℕ}
    (sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂)) (F : CyclicPauliMatrix L₁ L₂ r n) :
    (cyclicStabilizerAction sUV F).1 = sUV * F.invUV.1 := by rfl

@[simp] theorem cyclicStabilizerAction_snd {L₁ L₂ r n : ℕ}
    (sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂)) (F : CyclicPauliMatrix L₁ L₂ r n) :
    (cyclicStabilizerAction sUV F).2 = sUV * F.invUV.2 := by rfl

/-- Characteristic function $\mathbf{s}(U,V)\mathbf{F}(U^{-1},V^{-1})$ associated with a
stabilizer indicator vector `s : Fin L₁ × Fin L₂ × Fin r → ZMod 2`. -/
noncomputable def stabilizerCharFunc (L₁ L₂ : ℕ) {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2) : CyclicPauliMatrix L₁ L₂ 1 n :=
  cyclicStabilizerAction (syndromeCharFunc L₁ L₂ s) (cyclicCharFunc L₁ L₂ H)

theorem stabilizerCharFunc_def (L₁ L₂ : ℕ) {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2) :
    stabilizerCharFunc L₁ L₂ H s =
      cyclicStabilizerAction (syndromeCharFunc L₁ L₂ s) (cyclicCharFunc L₁ L₂ H) := by rfl

/-! ### Section 2: Algebraic bridges (commutation and stabilizer membership) -/

private theorem fin_sub_zmod_eq {L : ℕ} [NeZero L] (x y : Fin L) :
    (((x - y : Fin L) : ℕ) : ZMod L) = ((x : ℕ) : ZMod L) - ((y : ℕ) : ZMod L) := by
  have hadd : ∀ a b : Fin L, (((a + b : Fin L) : ℕ) : ZMod L) =
      ((a : ℕ) : ZMod L) + ((b : ℕ) : ZMod L) := fun a b ↦ by
    rw [Fin.val_add, ← Nat.cast_add, ZMod.natCast_mod]
  have h := hadd (x - y) y; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm

private theorem single_mul_single_coeff {L₁ L₂ : ℕ} (p₁ p₂ q : ZMod L₁ × ZMod L₂)
    (a b : ZMod 2) :
    ((AddMonoidAlgebra.single p₁ a * AddMonoidAlgebra.single p₂ b :
      CyclicBiLaurent L₁ L₂)).coeff q = if p₁ + p₂ = q then a * b else 0 := by
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem fin_biSum_mul_coeff {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] {L₁ L₂ : ℕ}
    (p : ι₁ → ι₂ → ZMod L₁ × ZMod L₂) (a : ι₁ → ι₂ → ZMod 2)
    (q : κ₁ → κ₂ → ZMod L₁ × ZMod L₂) (b : κ₁ → κ₂ → ZMod 2) (t : ZMod L₁ × ZMod L₂) :
    ((∑ i₁ : ι₁, ∑ i₂ : ι₂, (AddMonoidAlgebra.single (p i₁ i₂) (a i₁ i₂) :
        CyclicBiLaurent L₁ L₂)) *
      ∑ k₁ : κ₁, ∑ k₂ : κ₂, AddMonoidAlgebra.single (q k₁ k₂) (b k₁ k₂)).coeff t =
      ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂,
        if p i₁ i₂ + q k₁ k₂ = t then a i₁ i₂ * b k₁ k₂ else 0 := by
  rw [Finset.sum_mul]; simp_rw [Finset.sum_mul, Finset.mul_sum, cyclic_coeff_sum,
    single_mul_single_coeff]

private theorem fin_biSum_mul_coeff_comm {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] {L₁ L₂ : ℕ}
    (p : ι₁ → ι₂ → ZMod L₁ × ZMod L₂) (a : ι₁ → ι₂ → ZMod 2)
    (q : κ₁ → κ₂ → ZMod L₁ × ZMod L₂) (b : κ₁ → κ₂ → ZMod 2) (t : ZMod L₁ × ZMod L₂) :
    ((∑ i₁ : ι₁, ∑ i₂ : ι₂, (AddMonoidAlgebra.single (p i₁ i₂) (a i₁ i₂) :
        CyclicBiLaurent L₁ L₂)) *
      ∑ k₁ : κ₁, ∑ k₂ : κ₂, AddMonoidAlgebra.single (q k₁ k₂) (b k₁ k₂)).coeff t =
      ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ i₁ : ι₁, ∑ i₂ : ι₂,
        if p i₁ i₂ + q k₁ k₂ = t then a i₁ i₂ * b k₁ k₂ else 0 := by
  rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul, cyclic_coeff_sum,
    single_mul_single_coeff]

private theorem add_zmod_eq_iff_sub_val {m L : ℕ} (hmL : m < L) (u : Fin (m + 1)) (c i : Fin L) :
    ((u : ZMod L) + (c : ZMod L) = (i : ZMod L)) ↔ u.val = (i - c : Fin L).val := by
  have : NeZero L := ⟨by omega⟩
  have hz : ((u : ZMod L) + (c : ZMod L) = (i : ZMod L)) ↔
      ((u : ℕ) : ZMod L) = (((i - c : Fin L) : ℕ) : ZMod L) := by
    rw [fin_sub_zmod_eq]; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hz]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (i - c).isLt] at hv

private theorem sub_zmod_eq_iff_sub_val {m L : ℕ} (hmL : m < L) (u : Fin (m + 1)) (c i : Fin L) :
    ((i : ZMod L) + -(u : ZMod L) = (c : ZMod L)) ↔ u.val = (i - c : Fin L).val := by
  have : NeZero L := ⟨by omega⟩
  have hz : ((i : ZMod L) + -(u : ZMod L) = (c : ZMod L)) ↔
      ((u : ZMod L) + (c : ZMod L) = (i : ZMod L)) :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  exact hz.trans (add_zmod_eq_iff_sub_val hmL u c i)

/-- Exact coefficient correspondence between `cyclicSymplectic (cyclicCharFunc L₁ L₂ H)
(codewordCharFunc L₁ L₂ c)` and the block symplectic inner product against `twoDimSCMatrixTB`. -/
theorem cyclicSymplectic_codewordCharFunc_coeff {L₁ L₂ r n m₁ m₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol)
    (a : Fin r) (i₁ : Fin L₁) (i₂ : Fin L₂) :
    (cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (codewordCharFunc L₁ L₂ c) a 0).coeff
        ((i₁ : ZMod L₁), (i₂ : ZMod L₂)) =
      pauliBlockSymplectic (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
        (Matrix.of fun (_ : Fin 1) ↦ c) (i₁, i₂, a) 0 := by
  have hadd_c : ∀ (p q : CyclicBiLaurent L₁ L₂) (r : ZMod L₁ × ZMod L₂),
      (p + q).coeff r = p.coeff r + q.coeff r := fun _ _ _ ↦ rfl
  rw [cyclicSymplectic_def, Matrix.add_apply, hadd_c, Matrix.mul_apply, Matrix.mul_apply,
    cyclic_coeff_sum, cyclic_coeff_sum, ← Finset.sum_add_distrib]
  have hk_eq : ∀ k : Fin n,
      (((cyclicCharFunc L₁ L₂ H).1 a k * (codewordCharFunc L₁ L₂ c).2ᵀ k 0).coeff
          ((i₁ : ZMod L₁), (i₂ : ZMod L₂)) +
        ((cyclicCharFunc L₁ L₂ H).2 a k * (codewordCharFunc L₁ L₂ c).1ᵀ k 0).coeff
          ((i₁ : ZMod L₁), (i₂ : ZMod L₂))) =
      ∑ c₁ : Fin L₁, ∑ c₂ : Fin L₂,
        (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H (i₁, i₂, a) (c₁, c₂, k)).symplecticInner
          (c (c₁, c₂, k)) := fun k ↦ by
    rw [Matrix.transpose_apply, Matrix.transpose_apply, cyclicCharFunc_fst_apply,
      cyclicCharFunc_snd_apply, codewordCharFunc_snd_apply, codewordCharFunc_fst_apply,
      fin_biSum_mul_coeff_comm
        (fun (u₁ : Fin (m₁ + 1)) (u₂ : Fin (m₂ + 1)) ↦ ((u₁ : ZMod L₁), (u₂ : ZMod L₂)))
        (fun u₁ u₂ ↦ (H u₁ u₂ a k).xBit)
        (fun (c₁ : Fin L₁) (c₂ : Fin L₂) ↦ ((c₁ : ZMod L₁), (c₂ : ZMod L₂)))
        (fun c₁ c₂ ↦ (c (c₁, c₂, k)).zBit),
      fin_biSum_mul_coeff_comm
        (fun (u₁ : Fin (m₁ + 1)) (u₂ : Fin (m₂ + 1)) ↦ ((u₁ : ZMod L₁), (u₂ : ZMod L₂)))
        (fun u₁ u₂ ↦ (H u₁ u₂ a k).zBit)
        (fun (c₁ : Fin L₁) (c₂ : Fin L₂) ↦ ((c₁ : ZMod L₁), (c₂ : ZMod L₂)))
        (fun c₁ c₂ ↦ (c (c₁, c₂, k)).xBit)]
    simp_rw [Prod.mk_add_mk, Prod.mk.injEq, add_zmod_eq_iff_sub_val hm₁,
      add_zmod_eq_iff_sub_val hm₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
    have hcombine :
        (∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1),
          ((if u₁.val = (i₁ - c₁ : Fin L₁).val ∧ u₂.val = (i₂ - c₂ : Fin L₂).val then
              (H u₁ u₂ a k).xBit * (c (c₁, c₂, k)).zBit else 0) +
            if u₁.val = (i₁ - c₁ : Fin L₁).val ∧ u₂.val = (i₂ - c₂ : Fin L₂).val then
              (H u₁ u₂ a k).zBit * (c (c₁, c₂, k)).xBit else 0)) =
        ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1),
          if u₁.val = (i₁ - c₁ : Fin L₁).val ∧ u₂.val = (i₂ - c₂ : Fin L₂).val then
            (H u₁ u₂ a k).symplecticInner (c (c₁, c₂, k)) else 0 := by
      refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
      split_ifs <;> simp [PauliSymbol.symplecticInner_def]
    rw [hcombine]
    by_cases hu₁ : ((i₁ - c₁ : Fin L₁) : ℕ) ≤ m₁ <;>
      by_cases hu₂ : ((i₂ - c₂ : Fin L₂) : ℕ) ≤ m₂
    · rw [Finset.sum_eq_single ⟨(i₁ - c₁ : Fin L₁).val, Nat.lt_succ_of_le hu₁⟩]
      · rw [Finset.sum_eq_single ⟨(i₂ - c₂ : Fin L₂).val, Nat.lt_succ_of_le hu₂⟩]
        · simp [twoDimSCMatrixTB_apply, hu₁, hu₂]
        · intro u₂ _ hne; simp [show u₂.val ≠ (i₂ - c₂ : Fin L₂).val from fun h ↦ hne (Fin.ext h)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u₁ _ hne; exact Finset.sum_eq_zero fun u₂ _ ↦ by
          simp [show u₁.val ≠ (i₁ - c₁ : Fin L₁).val from fun h ↦ hne (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
        simp [show u₂.val ≠ (i₂ - c₂ : Fin L₂).val by omega]]
      simp [twoDimSCMatrixTB_apply, hu₁, hu₂, PauliSymbol.symplecticInner_def]
    · rw [Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
        simp [show u₁.val ≠ (i₁ - c₁ : Fin L₁).val by omega]]
      simp [twoDimSCMatrixTB_apply, hu₁, PauliSymbol.symplecticInner_def]
    · rw [Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
        simp [show u₁.val ≠ (i₁ - c₁ : Fin L₁).val by omega]]
      simp [twoDimSCMatrixTB_apply, hu₁, PauliSymbol.symplecticInner_def]
  simp_rw [hk_eq]; rw [pauliBlockSymplectic_apply]; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- A 2D-SC codeword commutes with all checks of `twoDimSCMatrixTB m₁ m₂ L₁ L₂ H` iff
`cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (codewordCharFunc L₁ L₂ c) = 0`. -/
theorem codeword_comm_iff_cyclicSymplectic_eq_zero {L₁ L₂ r n m₁ m₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) :
    pauliBlockSymplectic (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H) (Matrix.of fun (_ : Fin 1) ↦ c) = 0 ↔
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (codewordCharFunc L₁ L₂ c) = 0 := by
  constructor
  · intro hblk
    refine Matrix.ext fun a b ↦ ?_; obtain rfl : b = 0 := Subsingleton.elim b 0
    refine cyclicBiLaurent_ext_fin (by omega) (by omega) fun i₁ i₂ ↦ ?_
    rw [cyclicSymplectic_codewordCharFunc_coeff hm₁ hm₂]
    simpa using congrFun (congrFun hblk (i₁, i₂, a)) 0
  · intro hcyc; ext ⟨i₁, i₂, a⟩ b; obtain rfl : b = 0 := Subsingleton.elim b 0
    rw [← cyclicSymplectic_codewordCharFunc_coeff hm₁ hm₂, hcyc]; simp [AddMonoidAlgebra.coeff_zero]

private theorem pauliMatrixSymplectic_flatten_row_eq_zero_iff {L₁ L₂ r n : ℕ}
    (P : Matrix (Fin L₁ × Fin L₂ × Fin r) (Fin L₁ × Fin L₂ × Fin n) PauliSymbol)
    (c : Fin (L₁ * L₂ * n) → PauliSymbol) :
    pauliMatrixSymplectic (flatten2DMatrix P) (Matrix.of fun (_ : Fin 1) ↦ c) = 0 ↔
      pauliBlockSymplectic P (Matrix.of fun (_ : Fin 1) ↦ c ∘ flatten2DEquiv L₁ L₂ n) = 0 := by
  rw [← pauliBlockSymplectic_eq_pauliMatrixSymplectic]
  have h1 : flatten2DMatrix P =
      Matrix.reindex (flatten2DEquiv L₁ L₂ r) (flatten2DEquiv L₁ L₂ n) P := by
    ext i j; simp [flatten2DMatrix_apply]
  have h2 : Matrix.of (fun (_ : Fin 1) ↦ c) =
      Matrix.reindex (Equiv.refl (Fin 1)) (flatten2DEquiv L₁ L₂ n)
        (Matrix.of fun (_ : Fin 1) ↦ c ∘ flatten2DEquiv L₁ L₂ n) := by
    ext _ j; simp [Matrix.reindex_apply]
  rw [h1, h2, pauliBlockSymplectic_reindex]
  constructor
  · intro h; ext i j
    simpa [Matrix.reindex_apply] using congrFun (congrFun h (flatten2DEquiv L₁ L₂ r i)) j
  · intro h; rw [h]; ext i j; simp

private theorem pauliMatrixSymplectic_row_eq_zero_iff_comm {R N : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol) (c : Fin N → PauliSymbol) :
    pauliMatrixSymplectic M (Matrix.of fun (_ : Fin 1) ↦ c) = 0 ↔
      ∀ i : Fin R, pauliOp (M i) ∘ₗ pauliOp c = pauliOp c ∘ₗ pauliOp (M i) := by
  constructor
  · intro hmat i
    exact (pauliMatrixSymplectic_apply_eq_zero_iff_comm M (Matrix.of fun (_ : Fin 1) ↦ c) i 0).mp
      (by rw [hmat]; rfl)
  · intro hcomm; ext i j; obtain rfl : j = 0 := Subsingleton.elim j 0
    exact (pauliMatrixSymplectic_apply_eq_zero_iff_comm M (Matrix.of fun (_ : Fin 1) ↦ c) i 0).mpr
      (hcomm i)

/-- Operator-level commutation equivalence: `pauliOp c` commutes with every check operator of the
2D-SC code iff `cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (codewordCharFuncFlat L₁ L₂ c) = 0`. -/
theorem codewordFlat_comm_iff_cyclicSymplectic_eq_zero {L₁ L₂ r n m₁ m₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (c : Fin (L₁ * L₂ * n) → PauliSymbol) :
    (let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
     ∀ i : Fin (L₁ * L₂ * r), pauliOp (M i) ∘ₗ pauliOp c = pauliOp c ∘ₗ pauliOp (M i)) ↔
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) (codewordCharFuncFlat L₁ L₂ c) = 0 := by
  dsimp only
  rw [← pauliMatrixSymplectic_row_eq_zero_iff_comm, pauliMatrixSymplectic_flatten_row_eq_zero_iff,
    codeword_comm_iff_cyclicSymplectic_eq_zero hm₁ hm₂ H, codewordCharFuncFlat_def]

/-- Any Pauli operator commuting with all generators preserves the stabilizer code subspace. -/
theorem pauliOp_preserves_stabilizerCode_of_comm {N R : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol) (c : Fin N → PauliSymbol)
    (hcomm : ∀ i : Fin R, pauliOp (M i) ∘ₗ pauliOp c = pauliOp c ∘ₗ pauliOp (M i))
    {ψ : QubitSpace N} (hψ : ψ ∈ stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i)))) :
    pauliOp c ψ ∈ stabilizerCode (generatedGroup (fun i ↦ pauliOp (M i))) := by
  rw [mem_stabilizerCode_generatedGroup_iff] at hψ ⊢; intro i
  calc pauliOp (M i) (pauliOp c ψ) = (pauliOp c ∘ₗ pauliOp (M i)) ψ := by rw [← hcomm i]; rfl
    _ = pauliOp c ψ := by change pauliOp c (pauliOp (M i) ψ) = _; rw [hψ i]

private theorem sum_pauliSymbol_xBit {ι : Type*} [Fintype ι] (s : ι → ZMod 2)
    (f : ι → PauliSymbol) : (∑ i : ι, (s i).val • f i).xBit = ∑ i : ι, s i * (f i).xBit := by
  classical
  have hx : ∀ t : Finset ι, (∑ i ∈ t, (s i).val • f i).xBit = ∑ i ∈ t, s i * (f i).xBit := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, PauliSymbol.xBit_add, ih, Finset.sum_insert hat]
      rcases zmod2_cases (s a) with h | h <;> simp [h, ZMod.val_one]
  exact hx Finset.univ

private theorem sum_pauliSymbol_zBit {ι : Type*} [Fintype ι] (s : ι → ZMod 2)
    (f : ι → PauliSymbol) : (∑ i : ι, (s i).val • f i).zBit = ∑ i : ι, s i * (f i).zBit := by
  classical
  have hz : ∀ t : Finset ι, (∑ i ∈ t, (s i).val • f i).zBit = ∑ i ∈ t, s i * (f i).zBit := by
    intro t; induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, PauliSymbol.zBit_add, ih, Finset.sum_insert hat]
      rcases zmod2_cases (s a) with h | h <;> simp [h, ZMod.val_one]
  exact hz Finset.univ

private theorem stabilizerCharFunc_coeff_component {L₁ L₂ r m₁ m₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2)
    (b : Fin (m₁ + 1) → Fin (m₂ + 1) → Fin r → ZMod 2)
    (f : Fin r → CyclicBiLaurent L₁ L₂)
    (hf : ∀ a, f a = ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1),
      AddMonoidAlgebra.single ((-(u₁ : ZMod L₁)), (-(u₂ : ZMod L₂))) (b u₁ u₂ a))
    (c₁ : Fin L₁) (c₂ : Fin L₂) :
    (∑ a : Fin r, syndromeCharFunc L₁ L₂ s 0 a * f a).coeff ((c₁ : ZMod L₁), (c₂ : ZMod L₂)) =
      ∑ q : Fin L₁ × Fin L₂ × Fin r, s q *
        (if h1 : ((q.1 - c₁ : Fin L₁) : ℕ) ≤ m₁ then
          if h2 : ((q.2.1 - c₂ : Fin L₂) : ℕ) ≤ m₂ then
            b ⟨(q.1 - c₁ : Fin L₁).val, Nat.lt_succ_of_le h1⟩
              ⟨(q.2.1 - c₂ : Fin L₂).val, Nat.lt_succ_of_le h2⟩ q.2.2
          else 0 else 0) := by
  rw [cyclic_coeff_sum]
  have hcomp : ∀ a : Fin r,
      (syndromeCharFunc L₁ L₂ s 0 a * f a).coeff ((c₁ : ZMod L₁), (c₂ : ZMod L₂)) =
        ∑ i₁ : Fin L₁, ∑ i₂ : Fin L₂, ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1),
          if u₁.val = (i₁ - c₁ : Fin L₁).val ∧ u₂.val = (i₂ - c₂ : Fin L₂).val then
            s (i₁, i₂, a) * b u₁ u₂ a else 0 := fun a ↦ by
    rw [syndromeCharFunc_apply, hf a,
      fin_biSum_mul_coeff
        (fun (i₁ : Fin L₁) (i₂ : Fin L₂) ↦ ((i₁ : ZMod L₁), (i₂ : ZMod L₂)))
        (fun i₁ i₂ ↦ s (i₁, i₂, a))
        (fun (u₁ : Fin (m₁ + 1)) (u₂ : Fin (m₂ + 1)) ↦ (-(u₁ : ZMod L₁), -(u₂ : ZMod L₂)))
        (fun u₁ u₂ ↦ b u₁ u₂ a)]
    simp_rw [Prod.mk_add_mk, Prod.mk.injEq, sub_zmod_eq_iff_sub_val hm₁,
      sub_zmod_eq_iff_sub_val hm₂]
  simp_rw [hcomp, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hu₁ : ((i₁ - c₁ : Fin L₁) : ℕ) ≤ m₁ <;> by_cases hu₂ : ((i₂ - c₂ : Fin L₂) : ℕ) ≤ m₂
  · rw [Finset.sum_eq_single ⟨(i₁ - c₁ : Fin L₁).val, Nat.lt_succ_of_le hu₁⟩]
    · rw [Finset.sum_eq_single ⟨(i₂ - c₂ : Fin L₂).val, Nat.lt_succ_of_le hu₂⟩]
      · simp [hu₁, hu₂]
      · intro u₂ _ hne; simp [show u₂.val ≠ (i₂ - c₂ : Fin L₂).val from fun h ↦ hne (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro u₁ _ hne; exact Finset.sum_eq_zero fun u₂ _ ↦ by
        simp [show u₁.val ≠ (i₁ - c₁ : Fin L₁).val from fun h ↦ hne (Fin.ext h)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hu₁, hu₂, ↓reduceDIte, mul_zero]
    exact Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
      simp [show u₂.val ≠ (i₂ - c₂ : Fin L₂).val by omega]
  · simp only [hu₁, ↓reduceDIte, mul_zero]
    exact Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
      simp [show u₁.val ≠ (i₁ - c₁ : Fin L₁).val by omega]
  · simp only [hu₁, ↓reduceDIte, mul_zero]
    exact Finset.sum_eq_zero fun u₁ _ ↦ Finset.sum_eq_zero fun u₂ _ ↦ by
      simp [show u₁.val ≠ (i₁ - c₁ : Fin L₁).val by omega]

/-- For `m₁ < L₁` and `m₂ < L₂`, `stabilizerCharFunc L₁ L₂ H s` equals `codewordCharFunc` of the
`ZMod 2`-linear combination of rows of `twoDimSCMatrixTB m₁ m₂ L₁ L₂ H` with indicator `s`. -/
theorem stabilizerCharFunc_eq_codewordCharFunc {L₁ L₂ r n m₁ m₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (s : Fin L₁ × Fin L₂ × Fin r → ZMod 2) :
    stabilizerCharFunc L₁ L₂ H s =
      codewordCharFunc L₁ L₂ (fun p ↦ ∑ q, (s q).val • twoDimSCMatrixTB m₁ m₂ L₁ L₂ H q p) := by
  have h1 : 0 < L₁ := by omega
  have h2 : 0 < L₂ := by omega
  refine Prod.ext (Matrix.ext fun a k ↦ ?_) (Matrix.ext fun a k ↦ ?_) <;>
    obtain rfl : a = 0 := Subsingleton.elim a 0
  · refine cyclicBiLaurent_ext_fin h1 h2 fun c₁ c₂ ↦ ?_
    rw [codewordCharFunc_coeff_fst, sum_pauliSymbol_xBit, stabilizerCharFunc_def,
      cyclicStabilizerAction_fst, Matrix.mul_apply]
    have hM : ∀ b : Fin r, (cyclicCharFunc L₁ L₂ H).invUV.1 b k =
        ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1),
          AddMonoidAlgebra.single ((-(u₁ : ZMod L₁)), (-(u₂ : ZMod L₂))) (H u₁ u₂ b k).xBit :=
      fun b ↦ by simp only [CyclicPauliMatrix.invUV_fst, Matrix.map_apply, cyclicCharFunc_fst_apply,
        map_sum, cyclicInv_single, Prod.neg_mk]
    rw [stabilizerCharFunc_coeff_component hm₁ hm₂ s (fun u₁ u₂ b ↦ (H u₁ u₂ b k).xBit) _ hM]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [twoDimSCMatrixTB_apply]; split_ifs <;> simp
  · refine cyclicBiLaurent_ext_fin h1 h2 fun c₁ c₂ ↦ ?_
    rw [codewordCharFunc_coeff_snd, sum_pauliSymbol_zBit, stabilizerCharFunc_def,
      cyclicStabilizerAction_snd, Matrix.mul_apply]
    have hM : ∀ b : Fin r, (cyclicCharFunc L₁ L₂ H).invUV.2 b k =
        ∑ u₁ : Fin (m₁ + 1), ∑ u₂ : Fin (m₂ + 1),
          AddMonoidAlgebra.single ((-(u₁ : ZMod L₁)), (-(u₂ : ZMod L₂))) (H u₁ u₂ b k).zBit :=
      fun b ↦ by simp only [CyclicPauliMatrix.invUV_snd, Matrix.map_apply, cyclicCharFunc_snd_apply,
        map_sum, cyclicInv_single, Prod.neg_mk]
    rw [stabilizerCharFunc_coeff_component hm₁ hm₂ s (fun u₁ u₂ b ↦ (H u₁ u₂ b k).zBit) _ hM]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [twoDimSCMatrixTB_apply]; split_ifs <;> simp

/-- Algebraic stabilizer equivalence: a codeword `c` lies in the `ZMod 2`-row span of
`twoDimSCMatrixTB` iff `codewordCharFunc L₁ L₂ c` has the form `s(U,V) F(U⁻¹,V⁻¹)`. -/
theorem codeword_in_rowSpan_iff_stabilizerCharFunc {L₁ L₂ r n m₁ m₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) :
    (∃ s : Fin L₁ × Fin L₂ × Fin r → ZMod 2,
        c = fun p ↦ ∑ q, (s q).val • twoDimSCMatrixTB m₁ m₂ L₁ L₂ H q p) ↔
      (∃ sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂),
        codewordCharFunc L₁ L₂ c = cyclicStabilizerAction sUV (cyclicCharFunc L₁ L₂ H)) := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨syndromeCharFunc L₁ L₂ s, (stabilizerCharFunc_eq_codewordCharFunc hm₁ hm₂ H s).symm⟩
  · rintro ⟨sUV, hs⟩; refine ⟨cyclicToSyndrome L₁ L₂ sUV, ?_⟩
    have hs' : stabilizerCharFunc L₁ L₂ H (cyclicToSyndrome L₁ L₂ sUV) =
        cyclicStabilizerAction sUV (cyclicCharFunc L₁ L₂ H) := by
      rw [stabilizerCharFunc_def, syndromeCharFunc_cyclicToSyndrome (by omega) (by omega)]
    rw [stabilizerCharFunc_eq_codewordCharFunc hm₁ hm₂ H] at hs'
    exact codewordCharFunc_injective L₁ L₂ (hs.trans hs'.symm)

private theorem i_pow_mod4 (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private theorem generatedGroup_pauliOp_decomp {N R : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol) {g : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hg : g ∈ generatedGroup (fun i ↦ pauliOp (M i))) :
    ∃ (s : Fin R → ZMod 2) (k : Fin 4),
      g = (Complex.I ^ (k : ℕ)) • pauliOp (fun col ↦ ∑ i : Fin R, (s i).val • M i col) := by
  classical
  refine Submonoid.closure_induction ?_ ?_ ?_ hg
  · rintro _ ⟨i, rfl⟩; refine ⟨Pi.single i 1, 0, ?_⟩
    simp only [Fin.val_zero, pow_zero, one_smul]; congr 1; funext col
    rw [Finset.sum_eq_single i]
    · simp [ZMod.val_one]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · refine ⟨0, 0, ?_⟩
    have h0 : (fun col ↦ ∑ i : Fin R, ((0 : Fin R → ZMod 2) i).val • M i col) = 0 := by
      funext col; exact Finset.sum_eq_zero fun i _ ↦ by simp
    change LinearMap.id = _
    rw [h0]; simp only [Fin.val_zero, pow_zero, one_smul, pauliOp_def]
    simp only [Pi.zero_apply, PauliSymbol.zero_eq_I, PauliSymbol.xBit_I, PauliSymbol.zBit_I]
    exact pauliE_zero_zero.symm
  · rintro _ _ _ _ ⟨s₁, k₁, rfl⟩ ⟨s₂, k₂, rfl⟩
    let v₁ := fun col ↦ ∑ i : Fin R, (s₁ i).val • M i col
    let v₂ := fun col ↦ ∑ i : Fin R, (s₂ i).val • M i col
    rcases pauliE_comp_pauliE_exists_phase (fun col ↦ (v₁ col).xBit) (fun col ↦ (v₁ col).zBit)
      (fun col ↦ (v₂ col).xBit) (fun col ↦ (v₂ col).zBit) with ⟨k₃, hk₃⟩
    refine ⟨s₁ + s₂, ⟨((k₁ : ℕ) + (k₂ : ℕ) + (k₃ : ℕ)) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
    have hsum : ∀ col : Fin N, v₁ col + v₂ col = ∑ i : Fin R, ((s₁ + s₂) i).val • M i col :=
      fun col ↦ PauliSymbol.ext
        (by rw [PauliSymbol.xBit_add, sum_pauliSymbol_xBit, sum_pauliSymbol_xBit,
            sum_pauliSymbol_xBit, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [add_mul])
        (by rw [PauliSymbol.zBit_add, sum_pauliSymbol_zBit, sum_pauliSymbol_zBit,
            sum_pauliSymbol_zBit, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [add_mul])
    have hx : (fun col ↦ (v₁ col).xBit) + (fun col ↦ (v₂ col).xBit) =
        fun col ↦ (∑ i : Fin R, ((s₁ + s₂) i).val • M i col).xBit :=
      funext fun col ↦ by rw [Pi.add_apply, ← hsum col, PauliSymbol.xBit_add]
    have hz : (fun col ↦ (v₁ col).zBit) + (fun col ↦ (v₂ col).zBit) =
        fun col ↦ (∑ i : Fin R, ((s₁ + s₂) i).val • M i col).zBit :=
      funext fun col ↦ by rw [Pi.add_apply, ← hsum col, PauliSymbol.zBit_add]
    change ((Complex.I ^ (k₁ : ℕ)) • pauliOp v₁) ∘ₗ ((Complex.I ^ (k₂ : ℕ)) • pauliOp v₂) = _
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, pauliOp_def]
    rw [hk₃, smul_smul, smul_smul, ← i_pow_mod4, pow_add, pow_add, hx, hz]; congr 1; ring

private theorem generatedGroup_comp_self_of_comm {N R : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol) (hsymp : pauliMatrixSymplectic M M = 0)
    {g : QubitSpace N →ₗ[ℂ] QubitSpace N}
    (hg : g ∈ generatedGroup (fun i ↦ pauliOp (M i))) : g ∘ₗ g = LinearMap.id := by
  have hcomm_g : ∀ h ∈ generatedGroup (fun i ↦ pauliOp (M i)),
      ∀ i : Fin R, h ∘ₗ pauliOp (M i) = pauliOp (M i) ∘ₗ h := fun h hh i ↦ by
    refine Submonoid.closure_induction ?_ rfl ?_ hh
    · rintro _ ⟨j, rfl⟩
      exact (pauliMatrixSymplectic_apply_eq_zero_iff_comm M M j i).mp (by rw [hsymp]; rfl)
    · intro x y _ _ hx hy; change (x ∘ₗ y) ∘ₗ pauliOp (M i) = pauliOp (M i) ∘ₗ (x ∘ₗ y)
      rw [LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]
  have hcomm_all : ∀ x ∈ generatedGroup (fun i ↦ pauliOp (M i)),
      ∀ y ∈ generatedGroup (fun i ↦ pauliOp (M i)), x ∘ₗ y = y ∘ₗ x := fun x hx y hy ↦ by
    refine Submonoid.closure_induction ?_ rfl ?_ hy
    · rintro _ ⟨i, rfl⟩; exact hcomm_g x hx i
    · intro a b _ _ ha hb; change x ∘ₗ (a ∘ₗ b) = (a ∘ₗ b) ∘ₗ x
      rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc]
  refine Submonoid.closure_induction ?_ rfl ?_ hg
  · rintro _ ⟨i, rfl⟩; dsimp only; rw [pauliOp_def, pauliE_comp_self]
  · intro x y hx hy hx2 hy2; change (x ∘ₗ y) ∘ₗ (x ∘ₗ y) = LinearMap.id
    calc (x ∘ₗ y) ∘ₗ (x ∘ₗ y) = x ∘ₗ ((y ∘ₗ x) ∘ₗ y) := by simp only [LinearMap.comp_assoc]
      _ = x ∘ₗ ((x ∘ₗ y) ∘ₗ y) := by rw [hcomm_all y hy x hx]
      _ = (x ∘ₗ x) ∘ₗ (y ∘ₗ y) := by simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by rw [hx2, hy2, LinearMap.id_comp]

private theorem generatedGroup_has_rowSpan_pm_one {N R : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol) (hsymp : pauliMatrixSymplectic M M = 0)
    (s : Fin R → ZMod 2) :
    ∃ α : ℂ, (α = 1 ∨ α = -1) ∧
      α • pauliOp (fun col ↦ ∑ i : Fin R, (s i).val • M i col) ∈
        generatedGroup (fun i ↦ pauliOp (M i)) := by
  classical
  have hprod : ∀ u : Finset (Fin R),
      ∃ g ∈ generatedGroup (fun i ↦ pauliOp (M i)), ∃ k : Fin 4,
        g = (Complex.I ^ (k : ℕ)) • pauliOp (fun col ↦ ∑ i ∈ u, M i col) := by
    intro u; induction u using Finset.induction_on with
    | empty => refine ⟨LinearMap.id, Submonoid.one_mem _, 0, ?_⟩
               simp only [Finset.sum_empty, Fin.val_zero, pow_zero, one_smul, pauliOp_def]
               exact pauliE_zero_zero.symm
    | @insert a u hau ih =>
      rcases ih with ⟨g, hg, k₁, rfl⟩
      let w := fun col ↦ ∑ i ∈ u, M i col
      rcases pauliE_comp_pauliE_exists_phase (fun col ↦ (M a col).xBit) (fun col ↦ (M a col).zBit)
        (fun col ↦ (w col).xBit) (fun col ↦ (w col).zBit) with ⟨k₂, hk₂⟩
      refine ⟨pauliOp (M a) ∘ₗ ((Complex.I ^ (k₁ : ℕ)) • pauliOp w),
        Submonoid.mul_mem _ (Submonoid.subset_closure ⟨a, rfl⟩) hg,
        ⟨((k₁ : ℕ) + (k₂ : ℕ)) % 4, Nat.mod_lt _ (by omega)⟩, ?_⟩
      have hx : (fun col ↦ (M a col).xBit) + (fun col ↦ (w col).xBit) =
          fun col ↦ (∑ i ∈ insert a u, M i col).xBit :=
        funext fun col ↦ by rw [Pi.add_apply, Finset.sum_insert hau, PauliSymbol.xBit_add]
      have hz : (fun col ↦ (M a col).zBit) + (fun col ↦ (w col).zBit) =
          fun col ↦ (∑ i ∈ insert a u, M i col).zBit :=
        funext fun col ↦ by rw [Pi.add_apply, Finset.sum_insert hau, PauliSymbol.zBit_add]
      simp only [LinearMap.comp_smul, pauliOp_def]
      rw [hk₂, smul_smul, ← i_pow_mod4, pow_add, hx, hz]
  let t : Finset (Fin R) := Finset.univ.filter fun i ↦ s i = 1
  rcases hprod t with ⟨g, hg, k, hk⟩
  have hveq : (fun col ↦ ∑ i ∈ t, M i col) = fun col ↦ ∑ i : Fin R, (s i).val • M i col := by
    funext col; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ s i = 1)]
    have h1 : ∑ i ∈ t, (s i).val • M i col = ∑ i ∈ t, M i col :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2, ZMod.val_one]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬s i = 1), (s i).val • M i col = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [(zmod2_cases (s i)).resolve_right (Finset.mem_filter.mp hi).2]
    rw [h1, h0, add_zero]
  rw [hveq] at hk
  have hsq := generatedGroup_comp_self_of_comm M hsymp hg
  rw [hk, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, pauliOp_def,
    pauliE_comp_self] at hsq
  have h1 : Complex.I ^ (k : ℕ) * Complex.I ^ (k : ℕ) = 1 := by
    have h0 := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
      (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) hsq
    simpa [ket_apply] using h0
  refine ⟨Complex.I ^ (k : ℕ), ?_, by rw [← hk]; exact hg⟩
  fin_cases k
  · exact Or.inl (by simp)
  · exfalso; simp [Complex.I_mul_I] at h1; norm_num at h1
  · exact Or.inr (by simp [Complex.I_sq])
  · exfalso; have h3 : Complex.I ^ (3 : ℕ) = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq]; ring
    simp [h3, Complex.I_mul_I] at h1; norm_num at h1

/-- For any commuting Pauli matrix `M`, `pauliOp c` belongs (up to scalar phase) to
`generatedGroup (fun i ↦ pauliOp (M i))` iff `c` lies in the `ZMod 2`-row span of `M`
(and the scalar is necessarily `±1`). -/
theorem mem_generatedGroup_any_phase_iff_rowSpan {N R : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol) (hsymp : pauliMatrixSymplectic M M = 0)
    (c : Fin N → PauliSymbol) :
    (∃ α : ℂ, α • pauliOp c ∈ generatedGroup (fun i ↦ pauliOp (M i))) ↔
      (∃ s : Fin R → ZMod 2, c = fun col ↦ ∑ i : Fin R, (s i).val • M i col) := by
  constructor
  · rintro ⟨α, hmem⟩; rcases generatedGroup_pauliOp_decomp M hmem with ⟨s, k, hprod⟩
    have hα0 : α ≠ 0 := by
      rintro rfl; have hsq := generatedGroup_comp_self_of_comm M hsymp hmem
      rw [zero_smul] at hsq
      have h0 := congrArg (fun T : QubitSpace N →ₗ[ℂ] QubitSpace N ↦
        (T (ket (fun _ ↦ false))).ofLp (fun _ ↦ false)) hsq
      simp [ket_apply] at h0
    have hE : pauliOp c =
        (α⁻¹ * Complex.I ^ (k : ℕ)) • pauliOp (fun col ↦ ∑ i : Fin R, (s i).val • M i col) := by
      simpa [smul_smul, inv_mul_cancel₀ hα0] using congrArg (α⁻¹ • ·) hprod
    rw [pauliOp_def, pauliOp_def] at hE
    rcases pauliE_injective_up_to_phase hE with ⟨hx, hz, _⟩
    exact ⟨s, funext fun col ↦ PauliSymbol.ext (congrFun hx col) (congrFun hz col)⟩
  · rintro ⟨s, rfl⟩; rcases generatedGroup_has_rowSpan_pm_one M hsymp s with ⟨α, _, hmem⟩
    exact ⟨α, hmem⟩

theorem mem_generatedGroup_phase_iff_rowSpan {N R : ℕ}
    (M : Matrix (Fin R) (Fin N) PauliSymbol) (hsymp : pauliMatrixSymplectic M M = 0)
    (c : Fin N → PauliSymbol) :
    (∃ α : ℂ, (α = 1 ∨ α = -1) ∧ α • pauliOp c ∈ generatedGroup (fun i ↦ pauliOp (M i))) ↔
      (∃ s : Fin R → ZMod 2, c = fun col ↦ ∑ i : Fin R, (s i).val • M i col) :=
  ⟨fun ⟨α, _, hmem⟩ ↦ (mem_generatedGroup_any_phase_iff_rowSpan M hsymp c).mp ⟨α, hmem⟩,
   fun ⟨s, hs⟩ ↦ hs ▸ generatedGroup_has_rowSpan_pm_one M hsymp s⟩

/-- Operator-level stabilizer equivalence: for `m₁ < L₁, m₂ < L₂` and a commuting 2D-SC check
matrix `M`, `pauliOp c` belongs (up to phase) to the stabilizer group iff
`codewordCharFuncFlat L₁ L₂ c = stabilizerCharFunc L₁ L₂ H s`. -/
theorem codewordFlat_mem_stabilizer_iff {L₁ L₂ r n m₁ m₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hsymp : pauliMatrixSymplectic (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H))
      (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)) = 0)
    (c : Fin (L₁ * L₂ * n) → PauliSymbol) :
    (let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
     ∃ α : ℂ, α • pauliOp c ∈ generatedGroup (fun i ↦ pauliOp (M i))) ↔
      (∃ sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂),
        codewordCharFuncFlat L₁ L₂ c = cyclicStabilizerAction sUV (cyclicCharFunc L₁ L₂ H)) := by
  dsimp only
  set M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
  rw [mem_generatedGroup_any_phase_iff_rowSpan M hsymp, codewordCharFuncFlat_def,
    ← codeword_in_rowSpan_iff_stabilizerCharFunc hm₁ hm₂ H]
  constructor
  · rintro ⟨s, rfl⟩; refine ⟨fun q ↦ s (flatten2DEquiv L₁ L₂ r q), funext fun p ↦ ?_⟩
    simp only [Function.comp_apply]
    rw [← Fintype.sum_equiv (flatten2DEquiv L₁ L₂ r) _ _ (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [M, flatten2DMatrix_apply]
  · rintro ⟨s, hs⟩; refine ⟨fun i ↦ s ((flatten2DEquiv L₁ L₂ r).symm i), funext fun col ↦ ?_⟩
    have hp := congrFun hs ((flatten2DEquiv L₁ L₂ n).symm col)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hp
    rw [hp, ← Fintype.sum_equiv (flatten2DEquiv L₁ L₂ r) _ _ (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [M, flatten2DMatrix_apply]

/-! ### Section 3: Cyclic Pauli weight and Theorem 3 (`scMinDistance`) -/

/-- Cyclic Pauli weight: number of nonzero Pauli coordinates `(i, j, k)` in
`Fin L₁ × Fin L₂ × Fin n`. -/
noncomputable def cyclicPauliWeight {L₁ L₂ n : ℕ} (cUV : CyclicPauliMatrix L₁ L₂ 1 n) : ℕ :=
  (Finset.univ.filter fun p : Fin L₁ × Fin L₂ × Fin n ↦
    (cUV.1 0 p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)) ≠ 0 ∨
    (cUV.2 0 p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)) ≠ 0).card

theorem cyclicPauliWeight_def {L₁ L₂ n : ℕ} (cUV : CyclicPauliMatrix L₁ L₂ 1 n) :
    cyclicPauliWeight cUV = (Finset.univ.filter fun p : Fin L₁ × Fin L₂ × Fin n ↦
      (cUV.1 0 p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)) ≠ 0 ∨
      (cUV.2 0 p.2.2).coeff ((p.1 : ZMod L₁), (p.2.1 : ZMod L₂)) ≠ 0).card := by rfl

private theorem pauliSymbol_ne_I_iff_bits (p : PauliSymbol) :
    p ≠ .I ↔ p.xBit ≠ 0 ∨ p.zBit ≠ 0 := by cases p <;> decide

/-- `cyclicPauliWeight (codewordCharFunc L₁ L₂ c)` equals `pauliWeight c`. -/
theorem cyclicPauliWeight_codewordCharFunc {L₁ L₂ n : ℕ}
    (c : Fin L₁ × Fin L₂ × Fin n → PauliSymbol) :
    cyclicPauliWeight (codewordCharFunc L₁ L₂ c) = pauliWeight c := by
  rw [cyclicPauliWeight_def, pauliWeight_def]; congr 1; ext ⟨i, j, k⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, codewordCharFunc_coeff_fst,
    codewordCharFunc_coeff_snd, ← pauliSymbol_ne_I_iff_bits]

/-- `cyclicPauliWeight (codewordCharFuncFlat L₁ L₂ c)` equals `pauliWeight c`. -/
theorem cyclicPauliWeight_codewordCharFuncFlat {L₁ L₂ n : ℕ}
    (c : Fin (L₁ * L₂ * n) → PauliSymbol) :
    cyclicPauliWeight (codewordCharFuncFlat L₁ L₂ c) = pauliWeight c := by
  rw [codewordCharFuncFlat_def, cyclicPauliWeight_codewordCharFunc, pauliWeight_comp_equiv]

/-- Minimum distance `scMinDistance H L₁ L₂` (Theorem 3, eq. (39)) defined over
`CyclicPauliMatrix L₁ L₂ 1 n` (`U^{L₁} = V^{L₂} = 1`). -/
noncomputable def scMinDistance {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) (L₁ L₂ : ℕ) : ℕ :=
  sInf { w : ℕ | ∃ cUV : CyclicPauliMatrix L₁ L₂ 1 n,
    cyclicSymplectic (cyclicCharFunc L₁ L₂ H) cUV = 0 ∧
    (∀ sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂),
      cUV ≠ cyclicStabilizerAction sUV (cyclicCharFunc L₁ L₂ H)) ∧
    cyclicPauliWeight cUV = w }

theorem scMinDistance_def {r n m₁ m₂ : ℕ}
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) (L₁ L₂ : ℕ) :
    scMinDistance H L₁ L₂ = sInf { w : ℕ | ∃ cUV : CyclicPauliMatrix L₁ L₂ 1 n,
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) cUV = 0 ∧
      (∀ sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂),
        cUV ≠ cyclicStabilizerAction sUV (cyclicCharFunc L₁ L₂ H)) ∧
      cyclicPauliWeight cUV = w } := by rfl

private theorem exists_logical_notMem_rowSpan {R N : ℕ} (hRN : R < N)
    (M : Matrix (Fin R) (Fin N) PauliSymbol) :
    ∃ c : Fin N → PauliSymbol, pauliMatrixSymplectic M (Matrix.of fun (_ : Fin 1) ↦ c) = 0 ∧
      (∀ s : Fin R → ZMod 2, c ≠ fun col ↦ ∑ i : Fin R, (s i).val • M i col) ∧
      0 < pauliWeight c := by
  classical
  let V := (Fin N → ZMod 2) × (Fin N → ZMod 2); let W := Fin R → ZMod 2
  let syn : V → W := fun v i ↦ ∑ k : Fin N, ((M i k).xBit * v.2 k + (M i k).zBit * v.1 k)
  let rowSpan : W → V := fun s ↦
    (fun k ↦ ∑ i : Fin R, s i * (M i k).xBit, fun k ↦ ∑ i : Fin R, s i * (M i k).zBit)
  have hsyn_sub : ∀ u v : V, syn (u - v) = syn u - syn v := fun u v ↦ by
    ext i
    have h1 : ∀ k, (u - v).1 k = u.1 k - v.1 k := fun _ ↦ rfl
    have h2 : ∀ k, (u - v).2 k = u.2 k - v.2 k := fun _ ↦ rfl
    dsimp only [W]
    simp only [syn, Pi.sub_apply, h1, h2, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hcardV : Fintype.card V = 2 ^ (2 * N) := by
    simp [V, Fintype.card_prod, ZMod.card, two_mul, pow_add]
  have hcardW : Fintype.card W = 2 ^ R := by simp [W, ZMod.card]
  have hfiber_sum : ∑ y : W, (Finset.univ.filter fun v : V ↦ syn v = y).card = 2 ^ (2 * N) := by
    rw [← hcardV, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := syn) (s := Finset.univ) (t := Finset.univ)
      fun v _ ↦ Finset.mem_univ _).symm
  have hbig : ∃ y : W, 2 ^ R < (Finset.univ.filter fun v : V ↦ syn v = y).card := by
    by_contra hnone; push Not at hnone
    have hle : (2 ^ (2 * N) : ℕ) ≤ 2 ^ (2 * R) := by
      calc 2 ^ (2 * N) = ∑ y : W, (Finset.univ.filter fun v : V ↦ syn v = y).card :=
            hfiber_sum.symm
        _ ≤ ∑ _ : W, 2 ^ R := Finset.sum_le_sum fun y _ ↦ hnone y
        _ = 2 ^ R * 2 ^ R := by simp [hcardW]
        _ = 2 ^ (2 * R) := by rw [← pow_add, two_mul]
    have hlt : (2 ^ (2 * R) : ℕ) < 2 ^ (2 * N) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  rcases hbig with ⟨y, hy⟩
  rcases Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hy) with ⟨v₀, hv₀⟩
  have hv₀' : syn v₀ = y := (Finset.mem_filter.mp hv₀).2
  let kerSyn : Finset V := Finset.univ.filter fun v : V ↦ syn v = 0
  have hker_gt : 2 ^ R < kerSyn.card := by
    refine lt_of_lt_of_le hy (Finset.card_le_card_of_injOn (fun v ↦ v - v₀) ?_ ?_)
    · intro v hv; exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [hsyn_sub, (Finset.mem_filter.mp hv).2, hv₀', sub_self]⟩
    · intro u _ v _ huv; exact sub_left_inj.mp huv
  let imgSpan : Finset V := Finset.univ.image rowSpan
  have himg_le : imgSpan.card ≤ 2 ^ R := Finset.card_image_le.trans_eq (by simp [W, ZMod.card])
  rcases Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt himg_le hker_gt) with
    ⟨v, hv_ker, hv_nmem⟩
  let c : Fin N → PauliSymbol := fun k ↦ PauliSymbol.ofBits (v.1 k) (v.2 k)
  refine ⟨c, ?_, ?_, ?_⟩
  · ext i j; obtain rfl : j = 0 := Subsingleton.elim j 0
    have hi := congrFun (Finset.mem_filter.mp hv_ker).2 i
    rw [Pi.zero_apply] at hi
    simpa [c, syn, pauliMatrixSymplectic_apply, PauliSymbol.symplecticInner_def] using hi
  · intro s hs; apply hv_nmem
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, Prod.ext (funext fun k ↦ ?_)
      (funext fun k ↦ ?_)⟩
    · simpa [c, rowSpan, sum_pauliSymbol_xBit] using
        (congrArg PauliSymbol.xBit (congrFun hs k)).symm
    · simpa [c, rowSpan, sum_pauliSymbol_zBit] using
        (congrArg PauliSymbol.zBit (congrFun hs k)).symm
  · have hcne : c ≠ 0 := by
      intro hc0; apply hv_nmem
      refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, Prod.ext (funext fun k ↦ ?_)
        (funext fun k ↦ ?_)⟩
      · have hkx := congrArg PauliSymbol.xBit (congrFun hc0 k)
        simp only [c, Pi.zero_apply, PauliSymbol.zero_eq_I, PauliSymbol.xBit_I,
          PauliSymbol.xBit_ofBits] at hkx
        dsimp only [rowSpan]; simp [show ∀ i : Fin R, (0 : W) i = 0 from fun _ ↦ rfl, hkx]
      · have hkz := congrArg PauliSymbol.zBit (congrFun hc0 k)
        simp only [c, Pi.zero_apply, PauliSymbol.zero_eq_I, PauliSymbol.zBit_I,
          PauliSymbol.zBit_ofBits] at hkz
        dsimp only [rowSpan]; simp [show ∀ i : Fin R, (0 : W) i = 0 from fun _ ↦ rfl, hkz]
    have hexk : ∃ k : Fin N, c k ≠ .I := by
      by_contra hnone; push Not at hnone
      exact hcne (funext fun k ↦ (hnone k).trans PauliSymbol.zero_eq_I.symm)
    rcases hexk with ⟨k₀, hk₀⟩
    rw [pauliWeight_def]
    exact Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩

/-- **Theorem 3 (non-vacuity & positivity)**: whenever `m₁ < L₁`, `m₂ < L₂`, and `r < n`, the
set of non-stabilizer commuting characteristic functions is nonempty, its minimum distance is
attained (`scMinDistance H L₁ L₂ ∈ S`), and `0 < scMinDistance H L₁ L₂`. -/
theorem theorem3_min_distance_nonempty {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂) (hrn : r < n)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol) :
    let S : Set ℕ := { w : ℕ | ∃ cUV : CyclicPauliMatrix L₁ L₂ 1 n,
      cyclicSymplectic (cyclicCharFunc L₁ L₂ H) cUV = 0 ∧
      (∀ sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂),
        cUV ≠ cyclicStabilizerAction sUV (cyclicCharFunc L₁ L₂ H)) ∧
      cyclicPauliWeight cUV = w }
    S.Nonempty ∧ scMinDistance H L₁ L₂ ∈ S ∧ 0 < scMinDistance H L₁ L₂ := by
  intro S
  have h1 : 0 < L₁ := by omega
  have h2 : 0 < L₂ := by omega
  have hRN : L₁ * L₂ * r < L₁ * L₂ * n := Nat.mul_lt_mul_of_pos_left hrn (Nat.mul_pos h1 h2)
  let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
  rcases exists_logical_notMem_rowSpan hRN M with ⟨cFlat, hsymp_c, hnot_span, _⟩
  have hcomm : ∀ i : Fin (L₁ * L₂ * r),
      pauliOp (M i) ∘ₗ pauliOp cFlat = pauliOp cFlat ∘ₗ pauliOp (M i) :=
    (pauliMatrixSymplectic_row_eq_zero_iff_comm M cFlat).mp hsymp_c
  have hcyc_comm : cyclicSymplectic (cyclicCharFunc L₁ L₂ H)
      (codewordCharFuncFlat L₁ L₂ cFlat) = 0 :=
    (codewordFlat_comm_iff_cyclicSymplectic_eq_zero hm₁ hm₂ H cFlat).mp hcomm
  have hc_blk_not : ∀ s : Fin L₁ × Fin L₂ × Fin r → ZMod 2,
      (cFlat ∘ flatten2DEquiv L₁ L₂ n) ≠
        fun p ↦ ∑ q, (s q).val • twoDimSCMatrixTB m₁ m₂ L₁ L₂ H q p := fun s hs ↦ by
    apply hnot_span (fun i ↦ s ((flatten2DEquiv L₁ L₂ r).symm i))
    funext col; have hp := congrFun hs ((flatten2DEquiv L₁ L₂ n).symm col)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hp
    rw [hp, ← Fintype.sum_equiv (flatten2DEquiv L₁ L₂ r) _ _ (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun q _ ↦ by
      dsimp only [M]; rw [flatten2DMatrix_apply, Equiv.symm_apply_apply]
  have hcyc_not : ∀ sUV : Matrix (Fin 1) (Fin r) (CyclicBiLaurent L₁ L₂),
      codewordCharFuncFlat L₁ L₂ cFlat ≠
        cyclicStabilizerAction sUV (cyclicCharFunc L₁ L₂ H) := fun sUV hs ↦ by
    rcases (codeword_in_rowSpan_iff_stabilizerCharFunc hm₁ hm₂ H _).mpr ⟨sUV, hs⟩ with ⟨s, hs'⟩
    exact hc_blk_not s hs'
  have hne : S.Nonempty := ⟨pauliWeight cFlat, codewordCharFuncFlat L₁ L₂ cFlat,
    hcyc_comm, hcyc_not, cyclicPauliWeight_codewordCharFuncFlat cFlat⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  rw [← scMinDistance_def] at hmem
  rcases hmem with ⟨cUV, hc_comm, hc_not, hc_wt⟩
  have hpos : 0 < scMinDistance H L₁ L₂ := by
    rw [← hc_wt]; by_contra hle
    have hwt0 : cyclicPauliWeight cUV = 0 := by omega
    rw [cyclicPauliWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hwt0
    have hc0 : cUV = cyclicStabilizerAction 0 (cyclicCharFunc L₁ L₂ H) := by
      rcases cUV with ⟨cX, cZ⟩
      refine Prod.ext (Matrix.ext fun a k ↦ ?_) (Matrix.ext fun a k ↦ ?_) <;>
        obtain rfl : a = 0 := Subsingleton.elim a 0
      · refine cyclicBiLaurent_ext_fin h1 h2 fun i₁ i₂ ↦ ?_
        have hp := hwt0 (Finset.mem_univ (i₁, i₂, k)); push Not at hp
        simp [cyclicStabilizerAction_fst, AddMonoidAlgebra.coeff_zero, hp.1]
      · refine cyclicBiLaurent_ext_fin h1 h2 fun i₁ i₂ ↦ ?_
        have hp := hwt0 (Finset.mem_univ (i₁, i₂, k)); push Not at hp
        simp [cyclicStabilizerAction_snd, AddMonoidAlgebra.coeff_zero, hp.2]
    exact hc_not 0 hc0
  exact ⟨hne, ⟨cUV, hc_comm, hc_not, hc_wt⟩, hpos⟩

/-- **Theorem 3 (`pauliWeight` equivalence)**: for `m₁ < L₁, m₂ < L₂` and a commuting 2D-SC
parity-check matrix `M`, `scMinDistance H L₁ L₂` equals the minimum `pauliWeight` over all
Pauli vectors `c` on `QubitSpace (L₁ * L₂ * n)` commuting with every stabilizer generator and not
in the stabilizer group (up to phase). -/
theorem theorem3_min_distance_eq {r n m₁ m₂ L₁ L₂ : ℕ}
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂)
    (H : Fin (m₁ + 1) → Fin (m₂ + 1) → Matrix (Fin r) (Fin n) PauliSymbol)
    (hsymp : pauliMatrixSymplectic (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H))
      (flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)) = 0) :
    scMinDistance H L₁ L₂ =
      sInf { w : ℕ | ∃ c : Fin (L₁ * L₂ * n) → PauliSymbol,
        let M := flatten2DMatrix (twoDimSCMatrixTB m₁ m₂ L₁ L₂ H)
        (∀ i : Fin (L₁ * L₂ * r), pauliOp (M i) ∘ₗ pauliOp c = pauliOp c ∘ₗ pauliOp (M i)) ∧
        (∀ α : ℂ, α • pauliOp c ∉ generatedGroup (fun i ↦ pauliOp (M i))) ∧
        pauliWeight c = w } := by
  have h1 : 0 < L₁ := by omega
  have h2 : 0 < L₂ := by omega
  rw [scMinDistance_def]; refine congrArg sInf (Set.ext fun w ↦ ⟨?_, ?_⟩)
  · rintro ⟨cUV, hcomm, hnot, rfl⟩
    let c : Fin (L₁ * L₂ * n) → PauliSymbol :=
      cyclicToCodeword L₁ L₂ cUV ∘ (flatten2DEquiv L₁ L₂ n).symm
    have hcUV : codewordCharFuncFlat L₁ L₂ c = cUV := by
      rw [codewordCharFuncFlat_def]
      have hcomp : c ∘ flatten2DEquiv L₁ L₂ n = cyclicToCodeword L₁ L₂ cUV := funext fun p ↦ by
        simp [c]
      rw [hcomp]; exact codewordCharFunc_cyclicToCodeword h1 h2 cUV
    refine ⟨c, ?_, ?_, ?_⟩
    · rw [codewordFlat_comm_iff_cyclicSymplectic_eq_zero hm₁ hm₂ H c, hcUV]; exact hcomm
    · intro α hmem
      rcases (codewordFlat_mem_stabilizer_iff hm₁ hm₂ H hsymp c).mp ⟨α, hmem⟩ with ⟨sUV, hsUV⟩
      rw [hcUV] at hsUV; exact hnot sUV hsUV
    · rw [← cyclicPauliWeight_codewordCharFuncFlat c, hcUV]
  · rintro ⟨c, hcomm, hnot, rfl⟩
    refine ⟨codewordCharFuncFlat L₁ L₂ c, ?_, ?_, cyclicPauliWeight_codewordCharFuncFlat c⟩
    · exact (codewordFlat_comm_iff_cyclicSymplectic_eq_zero hm₁ hm₂ H c).mp hcomm
    · intro sUV hsUV
      rcases (codewordFlat_mem_stabilizer_iff hm₁ hm₂ H hsymp c).mpr ⟨sUV, hsUV⟩ with ⟨α, hmem⟩
      exact hnot α hmem

/-! ### Section 4: Example 5 (toric code codeword is a stabilizer; `example7_*`) -/

/-- Bivariate Laurent characteristic function $\mathbf{c}(U,V) = [XUV + YU + ZV, XU + YV + Z]$
of Example 5 (`SC_QLDPC_QuantumJournal.tex:766`; `example7_*`;
`(f_X, f_Y, f_Z) = (UV, U, V)`, `(g_X, g_Y, g_Z) = (U, V, 1)`). -/
noncomputable def example7BiLaurent : PauliLaurentMatrix 1 2 :=
  let m := LaurentPolynomial.monomial (ZMod 2)
  (Matrix.of ![![m 1 1 + m 1 0, m 1 0 + m 0 1]], Matrix.of ![![m 1 0 + m 0 1, m 0 1 + 1]])

/-- Stabilizer indicator Laurent vector $\mathbf{s}(U,V) = [UV, UV]$ of Example 5
(`SC_QLDPC_QuantumJournal.tex:768`, formalized as `example7SyndromeBiLaurent`). -/
noncomputable def example7SyndromeBiLaurent : Matrix (Fin 1) (Fin 2) BiLaurentF2 :=
  let m := LaurentPolynomial.monomial (ZMod 2)
  Matrix.of ![![m 1 1, m 1 1]]

private theorem biLaurent_two_eq_zero' : (2 : BiLaurentF2) = 0 := by
  have h1 : (1 : BiLaurentF2) = LaurentPolynomial.C (LaurentPolynomial.C (1 : ZMod 2)) := rfl
  have h0 : (0 : BiLaurentF2) = LaurentPolynomial.C (LaurentPolynomial.C (0 : ZMod 2)) := by simp
  rw [show (2 : BiLaurentF2) = 1 + 1 by ring, h1, ← map_add, ← map_add,
    show (1 + 1 : ZMod 2) = 0 by decide, h0]

private theorem biLaurent_add_self (x : BiLaurentF2) : x + x = 0 := by
  rw [← two_mul, biLaurent_two_eq_zero', zero_mul]

private theorem charFunc_toric_fst_snd :
    let m := LaurentPolynomial.monomial (ZMod 2)
    (charFunc toricComponents).1 = Matrix.of ![![1 + m 0 1, m 0 1 + m 1 0], ![0, 0]] ∧
    (charFunc toricComponents).2 = Matrix.of ![![0, 0], ![m 0 1 + m 1 0, m 1 0 + m 1 1]] := by
  have hcf1 : ∀ a b, (charFunc toricComponents).1 a b =
      ∑ i : Fin 2, ∑ j : Fin 2,
        LaurentPolynomial.C (LaurentPolynomial.C (toricComponents i j a b).xBit) *
          LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := fun _ _ ↦ rfl
  have hcf2 : ∀ a b, (charFunc toricComponents).2 a b =
      ∑ i : Fin 2, ∑ j : Fin 2,
        LaurentPolynomial.C (LaurentPolynomial.C (toricComponents i j a b).zBit) *
          LaurentPolynomial.monomial (ZMod 2) (i : ℤ) (j : ℤ) := fun _ _ ↦ rfl
  refine ⟨Matrix.ext fun a b ↦ ?_, Matrix.ext fun a b ↦ ?_⟩
  · rw [hcf1]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two, toricComponents_def, toricA_def, toricB_def, toricC_def, toricD_def]
  · rw [hcf2]
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two, toricComponents_def, toricA_def, toricB_def, toricC_def, toricD_def]

/-- Verification of eq. (43) (`eqn: exam dis condi`, `SC_QLDPC_QuantumJournal.tex:752-763`) for
Example 5 (`example7BiLaurent`): $\langle \mathbf{F}(U,V), \mathbf{c}(U,V) \rangle_s = 0$ in
`BiLaurentF2`. -/
theorem example7_biLaurent_symplectic_eq_zero :
    laurentSymplectic (charFunc toricComponents) example7BiLaurent = 0 := by
  rw [laurentSymplectic_def, charFunc_toric_fst_snd.1, charFunc_toric_fst_snd.2]
  dsimp only [example7BiLaurent]
  refine Matrix.ext fun a b ↦ ?_; obtain rfl : b = 0 := Subsingleton.elim b 0
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
  revert a; rw [Fin.forall_fin_two]; constructor
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    trans ((1 + LaurentPolynomial.monomial (ZMod 2) 0 1) *
        (LaurentPolynomial.monomial (ZMod 2) 1 0 + LaurentPolynomial.monomial (ZMod 2) 0 1) +
        (1 + LaurentPolynomial.monomial (ZMod 2) 0 1) *
        (LaurentPolynomial.monomial (ZMod 2) 1 0 + LaurentPolynomial.monomial (ZMod 2) 0 1))
    · ring
    · exact biLaurent_add_self _
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
    trans ((LaurentPolynomial.monomial (ZMod 2) 0 1 + LaurentPolynomial.monomial (ZMod 2) 1 0) *
        (LaurentPolynomial.monomial (ZMod 2) 1 1 + LaurentPolynomial.monomial (ZMod 2) 1 0) +
        (LaurentPolynomial.monomial (ZMod 2) 0 1 + LaurentPolynomial.monomial (ZMod 2) 1 0) *
        (LaurentPolynomial.monomial (ZMod 2) 1 1 + LaurentPolynomial.monomial (ZMod 2) 1 0))
    · ring
    · exact biLaurent_add_self _

/-- Verification of Example 5's stabilizer identity (`SC_QLDPC_QuantumJournal.tex:768`, cf.
eq. (37)) in `BiLaurentF2`: $\mathbf{c}(U,V) = \mathbf{s}(U,V)\mathbf{F}(U^{-1},V^{-1})$. -/
theorem example7_biLaurent_eq_syndrome_mul :
    example7BiLaurent =
      (example7SyndromeBiLaurent * (charFunc toricComponents).invUV.1,
       example7SyndromeBiLaurent * (charFunc toricComponents).invUV.2) := by
  refine Prod.ext (Matrix.ext fun a b ↦ ?_) (Matrix.ext fun a b ↦ ?_) <;>
    obtain rfl : a = 0 := Subsingleton.elim a 0 <;>
    dsimp only [example7BiLaurent, example7SyndromeBiLaurent]
  · rw [Matrix.mul_apply, Fin.sum_univ_two, PauliLaurentMatrix.invUV_fst,
      charFunc_toric_fst_snd.1]
    revert b; rw [Fin.forall_fin_two]; constructor
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_zero, map_one, biLaurentInv_monomial, mul_zero, add_zero, mul_add, mul_one,
        LaurentPolynomial.monomial_mul_monomial]
      norm_num
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_zero, biLaurentInv_monomial, mul_zero, add_zero, mul_add,
        LaurentPolynomial.monomial_mul_monomial]
      norm_num
  · rw [Matrix.mul_apply, Fin.sum_univ_two, PauliLaurentMatrix.invUV_snd,
      charFunc_toric_fst_snd.2]
    revert b; rw [Fin.forall_fin_two]; constructor
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_zero, biLaurentInv_monomial, mul_zero, zero_add, mul_add,
        LaurentPolynomial.monomial_mul_monomial]
      norm_num
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, map_zero, biLaurentInv_monomial, mul_zero, zero_add, mul_add,
        LaurentPolynomial.monomial_mul_monomial]
      norm_num

/-- Explicit $d \times d$ toric codeword corresponding to Example 5's characteristic function
`[XUV + YU + ZV, XU + YV + Z]` (`SC_QLDPC_QuantumJournal.tex:766`). -/
def example7ToricCodeword (d : ℕ) : Fin d × Fin d × Fin 2 → PauliSymbol
  | (i, j, k) =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (if k = 0 then .I else .Z)
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then (if k = 0 then .Y else .X)
    else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then (if k = 0 then .Z else .Y)
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then (if k = 0 then .X else .I)
    else .I

private theorem example7ToricCodeword_coeff (d : ℕ) (hd : 2 ≤ d) (k : Fin 2) :
    ((codewordCharFunc d d (example7ToricCodeword d)).1 0 k =
        (example7BiLaurent.1.map (biLaurentToCyclic d d)) 0 k) ∧
    ((codewordCharFunc d d (example7ToricCodeword d)).2 0 k =
        (example7BiLaurent.2.map (biLaurentToCyclic d d)) 0 k) := by
  have hd0 : 0 < d := by omega
  have hmono : ∀ (a b : ℕ) (ha : a < d) (hb : b < d) (i j : Fin d),
      (biLaurentToCyclic d d (LaurentPolynomial.monomial (ZMod 2) (a : ℤ) (b : ℤ))).coeff
          ((i : ZMod d), (j : ZMod d)) =
        if (i : ℕ) = a ∧ (j : ℕ) = b then 1 else 0 := fun a b ha hb i j ↦ by
    have ha' : ((⟨a, ha⟩ : Fin d) : ℕ) = a := rfl
    have hb' : ((⟨b, hb⟩ : Fin d) : ℕ) = b := rfl
    have hiff : (((a : ℕ) : ZMod d) = (i : ZMod d) ∧ ((b : ℕ) : ZMod d) = (j : ZMod d)) ↔
        ((i : ℕ) = a ∧ (j : ℕ) = b) := by
      rw [← ha', ← hb', fin_natCast_zmod_inj, fin_natCast_zmod_inj, Fin.ext_iff, Fin.ext_iff]
      tauto
    rw [biLaurentToCyclic_monomial, Int.cast_natCast, Int.cast_natCast,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [Prod.mk.injEq, hiff]
  have h11 : ∀ i j : Fin d,
      (biLaurentToCyclic d d (LaurentPolynomial.monomial (ZMod 2) 1 1)).coeff
          ((i : ZMod d), (j : ZMod d)) =
        if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 else 0 := fun i j ↦ by
    simpa using hmono 1 1 (by omega) (by omega) i j
  have h10 : ∀ i j : Fin d,
      (biLaurentToCyclic d d (LaurentPolynomial.monomial (ZMod 2) 1 0)).coeff
          ((i : ZMod d), (j : ZMod d)) =
        if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 else 0 := fun i j ↦ by
    simpa using hmono 1 0 (by omega) hd0 i j
  have h01 : ∀ i j : Fin d,
      (biLaurentToCyclic d d (LaurentPolynomial.monomial (ZMod 2) 0 1)).coeff
          ((i : ZMod d), (j : ZMod d)) =
        if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0 := fun i j ↦ by
    simpa using hmono 0 1 hd0 (by omega) i j
  have h1_coeff : ∀ (i j : Fin d),
      (biLaurentToCyclic d d 1).coeff ((i : ZMod d), (j : ZMod d)) =
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0 := fun i j ↦ by
    rw [← LaurentPolynomial.monomial_zero_zero]
    exact hmono 0 0 hd0 hd0 i j
  have coeff_add : ∀ (p q : CyclicBiLaurent d d) (r : ZMod d × ZMod d),
      (p + q).coeff r = p.coeff r + q.coeff r := fun _ _ _ ↦ rfl
  refine ⟨cyclicBiLaurent_ext_fin hd0 hd0 fun i j ↦ ?_,
    cyclicBiLaurent_ext_fin hd0 hd0 fun i j ↦ ?_⟩
  · rw [codewordCharFunc_coeff_fst]
    dsimp only [example7BiLaurent]
    rw [Matrix.map_apply, Matrix.of_apply]
    revert k; rw [Fin.forall_fin_two]; constructor
    · simp only [Matrix.cons_val_zero, map_add]
      rw [coeff_add, h11 i j, h10 i j]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ 1) with
        hi | hi | ⟨hi0, hi1⟩ <;>
        rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 1) with
          hj | hj | ⟨hj0, hj1⟩ <;>
        simp [example7ToricCodeword, *]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
      rw [coeff_add, h10 i j, h01 i j]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ 1) with
        hi | hi | ⟨hi0, hi1⟩ <;>
        rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 1) with
          hj | hj | ⟨hj0, hj1⟩ <;>
        simp [example7ToricCodeword, *]
  · rw [codewordCharFunc_coeff_snd]
    dsimp only [example7BiLaurent]
    rw [Matrix.map_apply, Matrix.of_apply]
    revert k; rw [Fin.forall_fin_two]; constructor
    · simp only [Matrix.cons_val_zero, map_add]
      rw [coeff_add, h10 i j, h01 i j]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ 1) with
        hi | hi | ⟨hi0, hi1⟩ <;>
        rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 1) with
          hj | hj | ⟨hj0, hj1⟩ <;>
        simp [example7ToricCodeword, *]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
      rw [coeff_add, h01 i j, h1_coeff i j]
      rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) ≠ 0 ∧ (i : ℕ) ≠ 1) with
        hi | hi | ⟨hi0, hi1⟩ <;>
        rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) ≠ 0 ∧ (j : ℕ) ≠ 1) with
          hj | hj | ⟨hj0, hj1⟩ <;>
        simp [example7ToricCodeword, *]

/-- **Example 5 (`SC_QLDPC_QuantumJournal.tex:743-769`, formalized as `example7_*`)**: for
every $d \ge 2$, the $d \times d$ toric codeword `example7ToricCodeword d` with characteristic
function $\mathbf{c}(U,V) = [XUV+YU+ZV, XU+YV+Z]$ satisfies eq. (43) (`eqn: exam dis condi`)
$\langle \mathbf{F}(U,V), \mathbf{c}(U,V)\rangle_s = 0$, equals
$\mathbf{s}(U,V)\mathbf{F}(U^{-1},V^{-1})$ for $\mathbf{s}(U,V) = [UV, UV]$
(`SC_QLDPC_QuantumJournal.tex:768`), and its Pauli operator is the negative of the product of
the $(1,1)$ face and vertex stabilizers, hence belongs (up to sign $-1$) to the toric
stabilizer group. -/
theorem example7_toric_codeword_is_stabilizer (d : ℕ) (hd : 2 ≤ d) :
    let c := example7ToricCodeword d
    let s : Fin d × Fin d × Fin 2 → ZMod 2 :=
      fun p ↦ if (p.1 : ℕ) = 1 ∧ (p.2.1 : ℕ) = 1 then 1 else 0
    let M := flatten2DMatrix (twoDimSCMatrixTB 1 1 d d toricComponents)
    let cFlat := c ∘ (flatten2DEquiv d d 2).symm
    let gX := pauliOp (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 0)))
    let gZ := pauliOp (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 1)))
    codewordCharFunc d d c =
      (example7BiLaurent.1.map (biLaurentToCyclic d d),
       example7BiLaurent.2.map (biLaurentToCyclic d d)) ∧
    cyclicSymplectic (cyclicCharFunc d d toricComponents) (codewordCharFunc d d c) = 0 ∧
    codewordCharFunc d d c = stabilizerCharFunc d d toricComponents s ∧
    gX ∘ₗ gZ = -pauliOp cFlat ∧
    (-1 : ℂ) • pauliOp cFlat ∈ generatedGroup (fun i ↦ pauliOp (M i)) := by
  intro c s M cFlat gX gZ
  have hd0 : 0 < d := by omega
  have hc_eq : codewordCharFunc d d c =
      (example7BiLaurent.1.map (biLaurentToCyclic d d),
       example7BiLaurent.2.map (biLaurentToCyclic d d)) := by
    refine Prod.ext (Matrix.ext fun a k ↦ ?_) (Matrix.ext fun a k ↦ ?_) <;>
      obtain rfl : a = 0 := Subsingleton.elim a 0
    · exact (example7ToricCodeword_coeff d hd k).1
    · exact (example7ToricCodeword_coeff d hd k).2
  have hcyc0 : cyclicSymplectic (cyclicCharFunc d d toricComponents)
      (codewordCharFunc d d c) = 0 := by
    have hmap : cyclicSymplectic (cyclicCharFunc d d toricComponents)
          (example7BiLaurent.1.map (biLaurentToCyclic d d),
           example7BiLaurent.2.map (biLaurentToCyclic d d)) =
        (laurentSymplectic (charFunc toricComponents) example7BiLaurent).map
          (biLaurentToCyclic d d) := by
      have hcf : cyclicCharFunc d d toricComponents =
          ((charFunc toricComponents).1.map (biLaurentToCyclic d d),
           (charFunc toricComponents).2.map (biLaurentToCyclic d d)) :=
        Prod.ext (cyclicCharFunc_fst _) (cyclicCharFunc_snd _)
      rw [hcf, ← map_biLaurentToCyclic_laurentSymplectic]
    rw [hc_eq, hmap, example7_biLaurent_symplectic_eq_zero]; ext a b; simp
  have hs_eq : syndromeCharFunc d d s = example7SyndromeBiLaurent.map (biLaurentToCyclic d d) := by
    refine Matrix.ext fun a b ↦ ?_; obtain rfl : a = 0 := Subsingleton.elim a 0
    refine cyclicBiLaurent_ext_fin hd0 hd0 fun i j ↦ ?_
    rw [syndromeCharFunc_coeff]
    dsimp only [example7SyndromeBiLaurent]
    rw [Matrix.map_apply, Matrix.of_apply]
    have h1' : ((⟨1, by omega⟩ : Fin d) : ℕ) = 1 := rfl
    have hiff : (((1 : ℤ) : ZMod d) = (i : ZMod d) ∧ ((1 : ℤ) : ZMod d) = (j : ZMod d)) ↔
        ((i : ℕ) = 1 ∧ (j : ℕ) = 1) := by
      rw [Int.cast_one, ← Nat.cast_one, ← h1', fin_natCast_zmod_inj, fin_natCast_zmod_inj,
        Fin.ext_iff, Fin.ext_iff]; tauto
    revert b; rw [Fin.forall_fin_two]; constructor
    · simp only [Matrix.cons_val_zero, biLaurentToCyclic_monomial,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq, hiff, s]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, biLaurentToCyclic_monomial,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.mk.injEq, hiff, s]
  have hstab_eq : codewordCharFunc d d c = stabilizerCharFunc d d toricComponents s := by
    rw [hc_eq, stabilizerCharFunc_def, cyclicStabilizerAction, hs_eq, cyclicCharFunc_invUV,
      example7_biLaurent_eq_syndrome_mul]
    congr 1 <;> · ext a k; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hrow_add : ∀ p : Fin d × Fin d × Fin 2,
      twoDimSCMatrixTB 1 1 d d toricComponents (⟨1, by omega⟩, ⟨1, by omega⟩, 0) p +
      twoDimSCMatrixTB 1 1 d d toricComponents (⟨1, by omega⟩, ⟨1, by omega⟩, 1) p = c p := by
    intro p
    have hc_span := (stabilizerCharFunc_eq_codewordCharFunc (by omega : 1 < d) (by omega : 1 < d)
      toricComponents s).symm.trans hstab_eq.symm
    have hp := congrFun (codewordCharFunc_injective d d hc_span) p
    let q0 : Fin d × Fin d × Fin 2 := (⟨1, by omega⟩, ⟨1, by omega⟩, 0)
    let q1 : Fin d × Fin d × Fin 2 := (⟨1, by omega⟩, ⟨1, by omega⟩, 1)
    have hq01 : q0 ≠ q1 := fun h ↦ by have := congrArg (fun x ↦ x.2.2) h; simp [q0, q1] at this
    rw [← hp, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin d × Fin d × Fin 2 ↦ s q = 1)]
    have hfilt : Finset.univ.filter (fun q : Fin d × Fin d × Fin 2 ↦ s q = 1) = {q0, q1} := by
      ext ⟨a, b, r⟩; fin_cases r <;> simp [s, q0, q1, Fin.ext_iff]
    have hzero : ∑ q ∈ Finset.univ.filter (fun q : Fin d × Fin d × Fin 2 ↦ ¬s q = 1),
        (s q).val • twoDimSCMatrixTB 1 1 d d toricComponents q p = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by
        simp [(zmod2_cases (s q)).resolve_right (Finset.mem_filter.mp hq).2]
    rw [hfilt, Finset.sum_pair hq01, hzero, add_zero]; simp [s, q0, q1, ZMod.val_one]
  have hx_gX : ∀ col, (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 0)) col).zBit = 0 :=
    fun col ↦ by
      obtain ⟨⟨c₁, c₂, k⟩, rfl⟩ := (flatten2DEquiv d d 2).surjective col
      simp only [M, flatten2DMatrix_apply, Equiv.symm_apply_apply, toricComponents_def,
        example2_twoDimSCMatrixTB]
      split_ifs <;> fin_cases k <;> simp [toricA_def, toricB_def, toricC_def, toricD_def]
  have hz_gZ : ∀ col, (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 1)) col).xBit = 0 :=
    fun col ↦ by
      obtain ⟨⟨c₁, c₂, k⟩, rfl⟩ := (flatten2DEquiv d d 2).surjective col
      simp only [M, flatten2DMatrix_apply, Equiv.symm_apply_apply, toricComponents_def,
        example2_twoDimSCMatrixTB]
      split_ifs <;> fin_cases k <;> simp [toricA_def, toricB_def, toricC_def, toricD_def]
  have hprod_eq : gX ∘ₗ gZ = -pauliOp cFlat := by
    have hpauliE : ∀ {N : ℕ} (a b : Fin N → ZMod 2),
        pauliE a b = (Complex.I ^ (∑ k : Fin N, (a k).val * (b k).val)) • pauliD a b :=
      fun _ _ ↦ rfl
    have ha_X : gX = pauliD
        (fun col ↦ (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 0)) col).xBit) 0 := by
      change pauliOp _ = _; rw [pauliOp_def, hpauliE]; simp [hx_gX]; rfl
    have hb_Z : gZ = pauliD 0
        (fun col ↦ (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 1)) col).zBit) := by
      change pauliOp _ = _; rw [pauliOp_def, hpauliE]; simp [hz_gZ]; rfl
    rw [ha_X, hb_Z, pauliD_comp_pauliD, zero_dotProduct, ZMod.val_zero, pow_zero, one_smul,
      add_zero, zero_add]
    have hx_c : (fun col ↦ (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 0)) col).xBit) =
        fun col ↦ (cFlat col).xBit := funext fun col ↦ by
      obtain ⟨p, rfl⟩ := (flatten2DEquiv d d 2).surjective col
      have h := congrArg PauliSymbol.xBit (hrow_add p)
      have hz0 : (twoDimSCMatrixTB 1 1 d d toricComponents
          (⟨1, by omega⟩, ⟨1, by omega⟩, 1) p).xBit = 0 := by
        simpa [M, flatten2DMatrix_apply] using hz_gZ (flatten2DEquiv d d 2 p)
      simp only [PauliSymbol.xBit_add, hz0, add_zero] at h
      simpa [M, cFlat, flatten2DMatrix_apply] using h
    have hz_c : (fun col ↦ (M (flatten2DEquiv d d 2 (⟨1, by omega⟩, ⟨1, by omega⟩, 1)) col).zBit) =
        fun col ↦ (cFlat col).zBit := funext fun col ↦ by
      obtain ⟨p, rfl⟩ := (flatten2DEquiv d d 2).surjective col
      have h := congrArg PauliSymbol.zBit (hrow_add p)
      have hx0 : (twoDimSCMatrixTB 1 1 d d toricComponents
          (⟨1, by omega⟩, ⟨1, by omega⟩, 0) p).zBit = 0 := by
        simpa [M, flatten2DMatrix_apply] using hx_gX (flatten2DEquiv d d 2 p)
      simp only [PauliSymbol.zBit_add, hx0, zero_add] at h
      simpa [M, cFlat, flatten2DMatrix_apply] using h
    have hy_term : ∀ p : PauliSymbol, p.xBit.val * p.zBit.val = if p = .Y then 1 else 0 := by
      intro p; cases p <;> decide
    have hdot_c : (∑ col : Fin (d * d * 2), (cFlat col).xBit.val * (cFlat col).zBit.val) = 2 := by
      rw [← Fintype.sum_equiv (flatten2DEquiv d d 2) _ _ (fun _ ↦ rfl)]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, cFlat, hy_term, Finset.sum_boole]
      let p₁ : Fin d × Fin d × Fin 2 := (⟨1, by omega⟩, ⟨0, hd0⟩, 0)
      let p₂ : Fin d × Fin d × Fin 2 := (⟨0, hd0⟩, ⟨1, by omega⟩, 1)
      have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg (fun x ↦ x.2.2) h; simp [p₁, p₂] at this
      have hfilt : Finset.univ.filter (fun p : Fin d × Fin d × Fin 2 ↦ c p = .Y) = {p₁, p₂} := by
        ext ⟨i, j, k⟩
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h ↦ ?_, fun h ↦ ⟨Finset.mem_univ _, ?_⟩⟩
        · have hk := h.2
          fin_cases k <;> dsimp only [c, example7ToricCodeword] at hk <;>
            split_ifs at hk <;> simp_all [p₁, p₂, Fin.ext_iff]
        · rcases h with h | h <;> rw [h] <;> simp [c, example7ToricCodeword, p₁, p₂]
      rw [hfilt, Finset.card_pair hp12]; norm_num
    rw [hx_c, hz_c, pauliOp_def, hpauliE, hdot_c, Complex.I_sq, neg_one_smul, neg_neg]
  have hmem : (-1 : ℂ) • pauliOp cFlat ∈ generatedGroup (fun i ↦ pauliOp (M i)) := by
    rw [neg_one_smul, ← hprod_eq]
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨_, rfl⟩)
      (Submonoid.subset_closure ⟨_, rfl⟩)
  exact ⟨hc_eq, hcyc0, hstab_eq, hprod_eq, hmem⟩

end Papers.arxiv_2305_00137
