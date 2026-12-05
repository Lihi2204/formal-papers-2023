module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# The Algebra `U(sl₃)`, Gelfand–Tsetlin Representation, and `SO(3)` Automorphisms

Formalization of Sections 2 and 3 of Crampé–Gaboriaud–Poulain d'Andecy–Vinet
(`rotation-su3_v2.tex`) using standard Lean axioms: `sl₃`
generators, Gelfand–Tsetlin matrices and `⋆`-transposition, `gtLieHom` / `gtUsl3Rep`, highest-weight
and `(H, Y, J)` actions, Schur's lemma, Casimir eigenvalues, canonical bijection with
`TauCeti.GTPattern 3`, `SO(3)` inner automorphisms, Euler decomposition, and change-of-basis theory.
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators
open Matrix Finset
open Sl3GTPattern (l11_def l21_def l22_def)

public section
noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### `sl₃` Generators and Basis Expansion (Section 2) -/

private theorem sl3E_val_eq (K : Type*) [Field K] [CharZero K] (i j : Fin 3) :
    (sl3E K i j).1 = Matrix.single i j (1 : K) -
      if i = j then (3 : K)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) K) else 0 := by
  rw [sl3E_val]; split_ifs with h; · subst h; simp
  · simp

/-- The diagonal generators of `sl₃` sum to zero: `e₁₁ + e₂₂ + e₃₃ = 0`. -/
theorem sl3E_sum_diag (K : Type*) [Field K] [CharZero K] : ∑ i : Fin 3, sl3E K i i = 0 := by
  apply Subtype.ext; ext a b
  rw [Submodule.coe_sum (LieAlgebra.SpecialLinear.sl (Fin 3) K).toSubmodule]
  simp only [Matrix.sum_apply, Fin.sum_univ_three, sl3E_val_eq]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- Commutation relations `[e_{ij}, e_{kl}] = δ_{jk} e_{il} - δ_{il} e_{kj}` in `sl₃(K)`. -/
theorem sl3E_bracket (K : Type*) [Field K] [CharZero K] (i j k l : Fin 3) :
    ⁅sl3E K i j, sl3E K k l⁆ =
      (if j = k then sl3E K i l else 0) - (if i = l then sl3E K k j else 0) := by
  apply Subtype.ext
  change (sl3E K i j).1 * (sl3E K k l).1 - (sl3E K k l).1 * (sl3E K i j).1 =
    ((if j = k then sl3E K i l else 0) - (if i = l then sl3E K k j else 0)).1
  rw [sl3E_val_eq, sl3E_val_eq]
  have hLHS :
      (Matrix.single i j (1 : K) - if i = j then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) *
      (Matrix.single k l (1 : K) - if k = l then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) -
      (Matrix.single k l (1 : K) - if k = l then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) *
      (Matrix.single i j (1 : K) - if i = j then (3 : K)⁻¹ • (1 : Matrix _ _ K) else 0) =
      Matrix.single i j (1 : K) * Matrix.single k l (1 : K) -
        Matrix.single k l (1 : K) * Matrix.single i j (1 : K) := by
    split_ifs <;> simp only [sub_zero, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] <;> abel
  rw [hLHS]; ext a b
  have hsmul : ∀ p q r s : Fin 3, (Matrix.single p q (1 : K) * Matrix.single r s (1 : K)) a b =
      if q = r then Matrix.single p s (1 : K) a b else 0 := fun p q r s => by
    rw [Matrix.mul_apply]; by_cases hqr : q = r
    · subst hqr; rw [Finset.sum_eq_single q]
      · simp [Matrix.single_apply]; split_ifs <;> simp_all
      · intro x _ hx; simp [Ne.symm hx]
      · exact fun h => absurd (Finset.mem_univ q) h
    · simp only [hqr, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases hxq : x = q; · subst hxq; simp [Matrix.single_apply, Ne.symm hqr]
        · simp [Matrix.single_apply, Ne.symm hxq]
  simp only [Matrix.sub_apply, hsmul]
  by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [hjk, hil, sl3E_val_eq, eq_comm]

/-- Expansion of any element of `sl₃(K)` in the generators `sl3E K i j`. -/
theorem sl3_eq_sum_sl3E (K : Type*) [Field K] [CharZero K] (X : Sl3 K) :
    X = ∑ i : Fin 3, ∑ j : Fin 3, X.1 i j • sl3E K i j := by
  apply Subtype.ext; have htr : Matrix.trace X.1 = 0 := X.2
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, X.1 i j • sl3E K i j).1 =
      ∑ i : Fin 3, ∑ j : Fin 3, X.1 i j • (sl3E K i j).1 := by
    simp only [Submodule.coe_sum (LieAlgebra.SpecialLinear.sl (Fin 3) K).toSubmodule]; rfl
  rw [hsum]; ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sl3E_val_eq]
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.single_apply] <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr <;>
    linear_combination (3 : K)⁻¹ * htr

/-! ### Normalization Positivity, Weighted Adjoint, and `⋆`-Transposition -/

private theorem d21_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) : Λ.d21_22 = Λ.k21 + (w.b - Λ.k22) :=
    rfl
private theorem d21_11_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) : Λ.d21_11 = Λ.d21_22 - Λ.k11 := rfl
private theorem d31_21_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) : Λ.d31_21 = w.a - Λ.k21 := rfl
private theorem d32_22_eq {w : Sl3Weight} (Λ : Sl3GTPattern w) : Λ.d32_22 = w.b - Λ.k22 := rfl
private theorem cast_d21_22 {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    (Λ.d21_22 : ℝ) = Λ.l21 - Λ.l22 := by
  have := Λ.hk22; simp only [d21_22_eq, l21_def, l22_def, Sl3Weight.l32_def,
    Sl3Weight.l33_def, Nat.cast_add, Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat]; ring
private theorem cast_d21_11 {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    (Λ.d21_11 : ℝ) = Λ.l21 - Λ.l11 := by
  have h : Λ.k11 ≤ Λ.d21_22 := Λ.hk11
  simp only [d21_11_eq, Nat.cast_sub h, cast_d21_22, l11_def]; ring
private theorem cast_d31_21 {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    (Λ.d31_21 : ℝ) = w.l31 - Λ.l21 := by
  have := Λ.hk21; simp only [d31_21_eq, Nat.cast_sub this, Sl3Weight.l31_def,
    Sl3Weight.l32_def, l21_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
private theorem cast_d32_22 {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    (Λ.d32_22 : ℝ) = w.l32 - Λ.l22 := by
  have := Λ.hk22; simp only [d32_22_eq, Nat.cast_sub this, Sl3Weight.l32_def,
    Sl3Weight.l33_def, l22_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
private theorem cast_a_d32 {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    ((w.a + Λ.d32_22 : ℕ) : ℝ) = w.l31 - Λ.l22 := by
  rw [Nat.cast_add, cast_d32_22]
  simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
private theorem cast_k21_b {w : Sl3Weight} (Λ : Sl3GTPattern w) :
    ((Λ.k21 + w.b : ℕ) : ℝ) = Λ.l21 - w.l33 := by
  simp only [Nat.cast_add, l21_def, Sl3Weight.l32_def, Sl3Weight.l33_def,
    Nat.cast_mul, Nat.cast_ofNat]; ring
private theorem denom_pos {w : Sl3Weight} (Λ : Sl3GTPattern w) : 0 < Λ.l21 - Λ.l22 + 1 := by
  rw [← cast_d21_22]; positivity

/-- Positivity of the squared normalization weight `(N_Λ)²`. -/
theorem gtNormSq_pos (w : Sl3Weight) (Λ : Sl3GTPattern w) : 0 < gtNormSq w Λ := by
  rw [gtNormSq_def]; positivity

/-- The weighted adjoint `M⋆` with entries `(M⋆)_{Λ,Λ'} = (N_{Λ'}² / N_Λ²) M_{Λ',Λ}`. -/
def weightedStar (w : Sl3Weight) (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  Matrix.of fun Λ Λ' => (gtNormSq w Λ' / gtNormSq w Λ) * M Λ' Λ
theorem weightedStar_def (w : Sl3Weight) (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ)
    (Λ Λ' : Sl3GTPattern w) :
    weightedStar w M Λ Λ' = (gtNormSq w Λ' / gtNormSq w Λ) * M Λ' Λ := by rfl
@[simp] theorem weightedStar_zero (w : Sl3Weight) :
    weightedStar w (0 : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) = 0 := by
  ext Λ Λ'; simp [weightedStar_def]
@[simp] theorem weightedStar_one (w : Sl3Weight) :
    weightedStar w (1 : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) = 1 := by
  ext Λ Λ'; simp only [weightedStar_def, Matrix.one_apply]
  by_cases h : Λ = Λ'; · subst h; simp [(gtNormSq_pos w Λ).ne']
  · simp [h, Ne.symm h]
@[simp] theorem weightedStar_sub (w : Sl3Weight)
    (A B : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    weightedStar w (A - B) = weightedStar w A - weightedStar w B := by
  ext Λ Λ'; simp [weightedStar_def, mul_sub]
@[simp] theorem weightedStar_neg (w : Sl3Weight) (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    weightedStar w (-A) = -weightedStar w A := by ext Λ Λ'; simp [weightedStar_def]
@[simp] theorem weightedStar_smul (w : Sl3Weight) (c : ℝ)
    (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    weightedStar w (c • A) = c • weightedStar w A := by ext Λ Λ'; simp [weightedStar_def]; ring
@[simp] theorem weightedStar_sum {ι : Type*} (w : Sl3Weight) (s : Finset ι)
    (f : ι → Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    weightedStar w (∑ i ∈ s, f i) = ∑ i ∈ s, weightedStar w (f i) := by
  ext Λ Λ'; simp [weightedStar_def, Matrix.sum_apply, Finset.mul_sum]
@[simp] theorem weightedStar_mul (w : Sl3Weight)
    (A B : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    weightedStar w (A * B) = weightedStar w B * weightedStar w A := by
  ext Λ Λ'; simp only [weightedStar_def, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have hM := (gtNormSq_pos w M).ne'; have hΛ := (gtNormSq_pos w Λ).ne'; field_simp

private theorem gtMat_star_01 (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    gtNormSq w Λ' * gtMat w 0 1 Λ' Λ = gtNormSq w Λ * gtMat w 1 0 Λ Λ' := by
  simp only [gtMat_def]; split_ifs with h1 h2 h2
  · rw [← cast_d21_11, show Λ.l11 - Λ.l22 = Λ.k11 by simp [l11_def], gtNormSq_def, gtNormSq_def,
      show Λ.d21_11 = Λ'.d21_11 + 1 by
        have := Λ.hk11; have := Λ'.hk11; have := Λ.hk22
        simp only [d21_11_eq, d21_22_eq] at *; omega,
      show Λ'.d21_22 = Λ.d21_22 by simp [d21_22_eq, h1.1, h1.2.1],
      show Λ'.d31_21 = Λ.d31_21 by simp [d31_21_eq, h1.1],
      show Λ'.d32_22 = Λ.d32_22 by simp [d32_22_eq, h1.2.1], h1.1, h1.2.1, h1.2.2]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp
  · exact absurd ⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩ h2
  · exact absurd ⟨h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩ h1
  · ring
private theorem gtMat_star_12 (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    gtNormSq w Λ' * gtMat w 1 2 Λ' Λ = gtNormSq w Λ * gtMat w 2 1 Λ Λ' := by
  simp only [gtMat_def]; split_ifs with h1 h2 h2 h3 h4 h4
  all_goals try (exfalso; omega)
  · rw [← cast_d31_21, ← cast_d21_22, ← cast_d21_22, ← cast_d21_11, ← cast_k21_b,
      show Λ'.l21 - w.l32 = Λ'.k21 by simp, gtNormSq_def, gtNormSq_def,
      show Λ'.d21_11 = Λ.d21_11 + 1 by
        have := Λ.hk11; have := Λ.hk22
        simp only [d21_11_eq, d21_22_eq] at *; omega,
      show Λ.d31_21 = Λ'.d31_21 + 1 by have := Λ'.hk21; simp only [d31_21_eq] at *; omega,
      show Λ'.d32_22 = Λ.d32_22 by simp [d32_22_eq, h1.2.1],
      h1.1, h1.2.1, h1.2.2, show Λ.k21 + 1 + w.b + 1 = (Λ.k21 + w.b + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
  · rw [← cast_a_d32, ← cast_d21_22, ← cast_d21_22, ← cast_d32_22,
      show Λ'.l11 - Λ'.l22 = Λ'.k11 by simp, show Λ'.l22 - w.l33 = Λ'.k22 by simp,
      gtNormSq_def, gtNormSq_def,
      show Λ'.d21_11 = Λ.d21_11 by
        have := Λ.hk11; have := Λ'.hk22
        simp only [d21_11_eq, d21_22_eq] at *; omega,
      show Λ'.d31_21 = Λ.d31_21 by simp [d31_21_eq, h3.1],
      show Λ.d32_22 = Λ'.d32_22 + 1 by have := Λ'.hk22; simp only [d32_22_eq] at *; omega,
      h3.1, h3.2.1, ← h3.2.2, show w.a + (Λ'.d32_22 + 1) + 1 = (w.a + Λ'.d32_22 + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
  · ring
private theorem gtMat_star_02 (w : Sl3Weight) (Λ' Λ : Sl3GTPattern w) :
    gtNormSq w Λ' * gtMat w 0 2 Λ' Λ = gtNormSq w Λ * gtMat w 2 0 Λ Λ' := by
  simp only [gtMat_def]; split_ifs with h1 h2 h2 h3 h4 h4
  all_goals try (exfalso; omega)
  · rw [show Λ.l11 - Λ.l22 = Λ.k11 by simp, ← cast_d31_21, ← cast_d21_22, ← cast_d21_22,
      ← cast_k21_b, show Λ'.l21 - w.l32 = Λ'.k21 by simp, gtNormSq_def, gtNormSq_def,
      show Λ'.d21_11 = Λ.d21_11 by
        have := Λ.hk11; have := Λ.hk22
        simp only [d21_11_eq, d21_22_eq] at *; omega,
      show Λ.d31_21 = Λ'.d31_21 + 1 by have := Λ'.hk21; simp only [d31_21_eq] at *; omega,
      show Λ'.d32_22 = Λ.d32_22 by simp [d32_22_eq, h1.2.1],
      h1.1, h1.2.1, h1.2.2, show Λ.k21 + 1 + w.b + 1 = (Λ.k21 + w.b + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
  · rw [← cast_d21_11, ← cast_a_d32, ← cast_d21_22, ← cast_d21_22, ← cast_d32_22,
      show Λ'.l22 - w.l33 = Λ'.k22 by simp, gtNormSq_def, gtNormSq_def,
      show Λ.d21_11 = Λ'.d21_11 + 1 by
        have := Λ'.hk11; have := Λ'.hk22
        simp only [d21_11_eq, d21_22_eq] at *; omega,
      show Λ'.d31_21 = Λ.d31_21 by simp [d31_21_eq, h3.1],
      show Λ.d32_22 = Λ'.d32_22 + 1 by have := Λ'.hk22; simp only [d32_22_eq] at *; omega,
      h3.1, h3.2.1, h3.2.2, show w.a + (Λ'.d32_22 + 1) + 1 = (w.a + Λ'.d32_22 + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp; ring
  · ring

/-- `⋆`-transposition of the GT action matrices:
`N_{Λ'}² (e_{ij})_{Λ',Λ} = N_Λ² (e_{ji})_{Λ,Λ'}`. -/
theorem gtMat_star_transpose (w : Sl3Weight) (i j : Fin 3) (Λ' Λ : Sl3GTPattern w) :
    gtNormSq w Λ' * gtMat w i j Λ' Λ = gtNormSq w Λ * gtMat w j i Λ Λ' :=
  match i, j with
  | 0, 1 => gtMat_star_01 w Λ' Λ | 0, 2 => gtMat_star_02 w Λ' Λ | 1, 2 => gtMat_star_12 w Λ' Λ
  | 1, 0 => (gtMat_star_01 w Λ Λ').symm | 2, 0 => (gtMat_star_02 w Λ Λ').symm
  | 2, 1 => (gtMat_star_12 w Λ Λ').symm
  | 0, 0 | 1, 1 | 2, 2 => by
    by_cases h : Λ' = Λ
    · subst h; rfl
    · simp [gtMat_def, h, Ne.symm h]

@[simp] theorem weightedStar_gtMat (w : Sl3Weight) (i j : Fin 3) :
    weightedStar w (gtMat w i j) = gtMat w j i := by
  ext Λ Λ'; rw [weightedStar_def, div_mul_eq_mul_div, gtMat_star_transpose,
    mul_div_cancel_left₀ _ (gtNormSq_pos w Λ).ne']

/-! ### Gelfand–Tsetlin Representation of `sl₃` and `U(sl₃)` (Section 2) -/

/-- The diagonal GT action matrices sum to zero: `e₁₁ + e₂₂ + e₃₃ = 0`. -/
theorem gtMat_sum_diag (w : Sl3Weight) : ∑ i : Fin 3, gtMat w i i = 0 := by
  ext Λ' Λ; simp only [Matrix.sum_apply, Fin.sum_univ_three, gtMat_def, Matrix.zero_apply]
  split_ifs <;> ring

private theorem sum_gt_single {w : Sl3Weight} (f : Sl3GTPattern w → ℝ) (M₀ : Sl3GTPattern w)
    (h : ∀ M, f M ≠ 0 → M.k21 = M₀.k21 ∧ M.k22 = M₀.k22 ∧ M.k11 = M₀.k11) :
    ∑ M : Sl3GTPattern w, f M = f M₀ :=
  Finset.sum_eq_single M₀ (fun M _ hne => by
    by_contra hf; obtain ⟨h1, h2, h3⟩ := h M hf; exact hne (Sl3GTPattern.ext h1 h2 h3))
    (fun habs => absurd (Finset.mem_univ M₀) habs)
private theorem sum_gt_split {w : Sl3Weight} (f : Sl3GTPattern w → ℝ)
    (p : Sl3GTPattern w → Prop) [DecidablePred p] :
    ∑ M, f M = (∑ M, if p M then f M else 0) + ∑ M, if ¬p M then f M else 0 := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun M _ => by split_ifs <;> simp
private theorem dite_eq_of_zero {P : Prop} [Decidable P] {f : P → ℝ} {g : ℝ}
    (ht : ∀ h : P, f h = g) (hf : ¬P → g = 0) : (if h : P then f h else 0) = g := by
  split_ifs with h <;> first | exact ht h | exact (hf h).symm
private theorem dite_eq_zero {P : Prop} [Decidable P] {f : P → ℝ} (ht : ∀ h : P, f h = 0) :
    (if h : P then f h else 0) = 0 := by split_ifs with h <;> first | exact ht h | rfl
private theorem mul_gtMat_01 {w : Sl3Weight} (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ)
    (Λ' Λ : Sl3GTPattern w) :
    (A * gtMat w 0 1) Λ' Λ = if h : Λ.k11 < Λ.d21_22 then
      A Λ' ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩ *
        ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)) else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22, Λ.k11 + 1, Λ.hk21, Λ.hk22, h⟩
    rw [sum_gt_single _ M₀ fun M hM => by
      simp only [gtMat_def] at hM; split_ifs at hM <;> first | omega | simp_all]
    simp [gtMat_def, M₀]
  · exact Finset.sum_eq_zero fun M _ => by
      have := M.hk11; simp only [gtMat_def,
        d21_22_eq] at *; split_ifs <;> first | omega | simp
private theorem mul_gtMat_10 {w : Sl3Weight} (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ)
    (Λ' Λ : Sl3GTPattern w) :
    (A * gtMat w 1 0) Λ' Λ = if h : 0 < Λ.k11 then
      A Λ' ⟨Λ.k21, Λ.k22, Λ.k11 - 1, Λ.hk21, Λ.hk22, by have := Λ.hk11; omega⟩ else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22, Λ.k11 - 1, Λ.hk21, Λ.hk22, by have := Λ.hk11; omega⟩
    rw [sum_gt_single _ M₀ fun M hM => by
      simp only [gtMat_def] at hM; split_ifs at hM with hc
      · exact ⟨hc.1, hc.2.1, by simp [M₀]; omega⟩
      · simp at hM]
    simp only [gtMat_def]; split_ifs with hc
    · simp [M₀]
    · exact absurd ⟨rfl, rfl, by simp [M₀]; omega⟩ hc
  · exact Finset.sum_eq_zero fun M _ => by simp only [gtMat_def]; split_ifs <;> first | omega | simp
private theorem gtMat_01_val {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1) :
    gtMat w 0 1 Λ' Λ = (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc
private theorem gtMat_10_val {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 + 1 = Λ.k11) : gtMat w 1 0 Λ' Λ = 1 := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc
private theorem gtMat_12_a {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11) :
    gtMat w 1 2 Λ' Λ = (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc
private theorem gtMat_12_b {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 + 1 = Λ.k11) :
    gtMat w 1 2 Λ' Λ = (w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hc => absurd h hc]
private theorem gtMat_21_a {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11) :
    gtMat w 2 1 Λ' Λ =
      (Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc
private theorem gtMat_21_b {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1) :
    gtMat w 2 1 Λ' Λ =
      (Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hc => absurd h hc]
private theorem gtMat_02_a {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1) :
    gtMat w 0 2 Λ' Λ = (Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; exact ite_eq_left_iff.mpr fun hc => absurd h hc
private theorem gtMat_02_b {w : Sl3Weight} {Λ' Λ : Sl3GTPattern w}
    (h : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 = Λ.k11) :
    gtMat w 0 2 Λ' Λ = -((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1) := by
  rw [gtMat_def]; dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun hc => absurd h hc]
private theorem l21_sub_l11_zero {w : Sl3Weight} {Λ : Sl3GTPattern w} (h : ¬Λ.k11 < Λ.d21_22) :
    Λ.l21 - Λ.l11 = 0 := by
  rw [← cast_d21_11]; have : Λ.d21_11 = 0 := by
    have := Λ.hk11; simp only [d21_11_eq, d21_22_eq] at *; omega
  simp [this]

private theorem mul_gtMat_12 {w : Sl3Weight} (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ)
    (Λ' Λ : Sl3GTPattern w) :
    (A * gtMat w 1 2) Λ' Λ =
      (if h1 : Λ.k21 < w.a then
        A Λ' ⟨Λ.k21 + 1, Λ.k22, Λ.k11, h1, Λ.hk22, by have := Λ.hk11; omega⟩ *
          ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) else 0) +
      (if h2 : Λ.k22 < w.b ∧ 0 < Λ.k11 then
        A Λ' ⟨Λ.k21, Λ.k22 + 1, Λ.k11 - 1, Λ.hk21, h2.1, by have := Λ.hk11; omega⟩ *
          ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) else 0) := by
  rw [Matrix.mul_apply, sum_gt_split _ (fun M => M.k21 = Λ.k21 + 1)]; congr 1
  · split_ifs with h1
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21 + 1, Λ.k22, Λ.k11, h1, Λ.hk22, by have := Λ.hk11; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        by_cases hm : M.k21 = Λ.k21 + 1
        · simp only [hm, ↓reduceIte, gtMat_def] at hM
          split_ifs at hM with hc1 hc2 <;> first | exact ⟨hm, hc1.2.1, hc1.2.2⟩ | omega | simp at hM
        · simp [hm] at hM]
      simp [gtMat_12_a (by simp [M₀] : M₀.k21 = Λ.k21 + 1 ∧ M₀.k22 = Λ.k22 ∧ M₀.k11 = Λ.k11), M₀]
    · exact Finset.sum_eq_zero fun M _ => by
        have := M.hk21; simp only [gtMat_def]; split_ifs <;> first | omega | simp
  · split_ifs with h2
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22 + 1, Λ.k11 - 1, Λ.hk21, h2.1,
        by have := Λ.hk11; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        by_cases hm : M.k21 = Λ.k21 + 1
        · simp [hm] at hM
        · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
          split_ifs at hM with hc1 hc2 <;>
            first | exact hc1.1.elim | exact ⟨hc2.1, hc2.2.1, by simp [M₀]; omega⟩ | simp at hM]
      simp [gtMat_12_b (by simp [M₀]; omega : M₀.k21 = Λ.k21 ∧ M₀.k22 = Λ.k22 + 1 ∧
        M₀.k11 + 1 = Λ.k11), M₀]
    · exact Finset.sum_eq_zero fun M _ => by
        have := M.hk22; simp only [gtMat_def]; split_ifs <;> first | omega | simp

private theorem mul_gtMat_21 {w : Sl3Weight} (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ)
    (Λ' Λ : Sl3GTPattern w) :
    (A * gtMat w 2 1) Λ' Λ =
      (if h1 : 0 < Λ.k21 ∧ Λ.k11 < Λ.d21_22 then
        A Λ' ⟨Λ.k21 - 1, Λ.k22, Λ.k11, by have := Λ.hk21; omega, Λ.hk22,
          by simp only [d21_22_eq] at h1; omega⟩ *
          ((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1)) else 0) +
      (if h2 : 0 < Λ.k22 then
        A Λ' ⟨Λ.k21, Λ.k22 - 1, Λ.k11 + 1, Λ.hk21, by have := Λ.hk22; omega,
          by have := Λ.hk11; have := Λ.hk22; omega⟩ *
          ((Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) /
            (Λ.l21 - Λ.l22 + 1)) else 0) := by
  rw [Matrix.mul_apply, sum_gt_split _ (fun M => M.k21 + 1 = Λ.k21)]; congr 1
  · split_ifs with h1
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21 - 1, Λ.k22, Λ.k11, by have := Λ.hk21; omega, Λ.hk22,
        by simp only [d21_22_eq] at h1; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        by_cases hm : M.k21 + 1 = Λ.k21
        · simp only [hm, ↓reduceIte, gtMat_def] at hM
          split_ifs at hM with hc1 hc2 <;>
            first | exact ⟨by simp [M₀]; omega, hc1.2.1, hc1.2.2⟩ | omega | simp at hM
        · simp [hm] at hM]
      have hm : M₀.k21 + 1 = Λ.k21 := by simp [M₀]; omega
      simp [gtMat_21_a (⟨hm, rfl, rfl⟩ : M₀.k21 + 1 = Λ.k21 ∧ M₀.k22 = Λ.k22 ∧ M₀.k11 = Λ.k11),
        hm, M₀]
    · exact Finset.sum_eq_zero fun M _ => by
        have := M.hk11; simp only [gtMat_def, d21_22_eq] at *
        split_ifs <;> first | omega | simp
  · split_ifs with h2
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22 - 1, Λ.k11 + 1, Λ.hk21, by have := Λ.hk22; omega,
        by have := Λ.hk11; have := Λ.hk22; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        by_cases hm : M.k21 + 1 = Λ.k21
        · simp [hm] at hM
        · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
          split_ifs at hM with hc1 hc2 <;>
            first | exact hc1.1.elim | exact ⟨hc2.1, by simp [M₀]; omega, hc2.2.2⟩ | simp at hM]
      simp [gtMat_21_b (by simp [M₀]; omega : M₀.k21 = Λ.k21 ∧ M₀.k22 + 1 = Λ.k22 ∧
        M₀.k11 = Λ.k11 + 1), M₀]
    · exact Finset.sum_eq_zero fun M _ => by
        simp only [gtMat_def]; split_ifs <;> first | omega | simp

private theorem mul_gtMat_02 {w : Sl3Weight} (A : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ)
    (Λ' Λ : Sl3GTPattern w) :
    (A * gtMat w 0 2) Λ' Λ =
      (if h1 : Λ.k21 < w.a then
        A Λ' ⟨Λ.k21 + 1, Λ.k22, Λ.k11 + 1, h1, Λ.hk22, by have := Λ.hk11; omega⟩ *
          ((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) else 0) +
      (if h2 : Λ.k22 < w.b ∧ Λ.k11 < Λ.d21_22 then
        A Λ' ⟨Λ.k21, Λ.k22 + 1, Λ.k11, Λ.hk21, h2.1,
          by simp only [d21_22_eq] at h2; omega⟩ *
          (-((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1)) else 0) := by
  rw [Matrix.mul_apply, sum_gt_split _ (fun M => M.k21 = Λ.k21 + 1)]; congr 1
  · split_ifs with h1
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21 + 1, Λ.k22, Λ.k11 + 1, h1, Λ.hk22, by have := Λ.hk11; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        by_cases hm : M.k21 = Λ.k21 + 1
        · simp only [hm, ↓reduceIte, gtMat_def] at hM
          split_ifs at hM with hc1 hc2 <;> first | exact ⟨hm, hc1.2.1, hc1.2.2⟩ | omega | simp at hM
        · simp [hm] at hM]
      simp [gtMat_02_a (by simp [M₀] : M₀.k21 = Λ.k21 + 1 ∧ M₀.k22 = Λ.k22 ∧
        M₀.k11 = Λ.k11 + 1), M₀]
    · exact Finset.sum_eq_zero fun M _ => by
        have := M.hk21; simp only [gtMat_def]; split_ifs <;> first | omega | simp
  · split_ifs with h2
    · let M₀ : Sl3GTPattern w := ⟨Λ.k21, Λ.k22 + 1, Λ.k11, Λ.hk21, h2.1,
        by simp only [d21_22_eq] at h2; omega⟩
      rw [sum_gt_single _ M₀ fun M hM => by
        by_cases hm : M.k21 = Λ.k21 + 1
        · simp [hm] at hM
        · simp only [hm, not_false_eq_true, ↓reduceIte, gtMat_def] at hM
          split_ifs at hM with hc1 hc2 <;>
            first | exact hc1.1.elim | exact ⟨hc2.1, hc2.2.1, hc2.2.2⟩ | simp at hM]
      simp [gtMat_02_b (by simp [M₀] : M₀.k21 = Λ.k21 ∧ M₀.k22 = Λ.k22 + 1 ∧ M₀.k11 = Λ.k11), M₀]
    · exact Finset.sum_eq_zero fun M _ => by
        have := M.hk22; have := M.hk11; simp only [gtMat_def, d21_22_eq] at *
        split_ifs <;> first | omega | simp

private theorem gtMat_comm_diag (w : Sl3Weight) (i k l : Fin 3) :
    gtMat w i i * gtMat w k l - gtMat w k l * gtMat w i i =
      (if i = k then gtMat w i l else 0) - (if i = l then gtMat w k i else 0) := by
  let dv (p : Fin 3) (Λ : Sl3GTPattern w) : ℝ :=
    match p with | 0 => Λ.l11 | 1 => Λ.l21 + Λ.l22 - Λ.l11 | 2 => -(Λ.l21 + Λ.l22)
  have hdiag : gtMat w i i = Matrix.diagonal (dv i) := by
    ext Λ' Λ; by_cases h : Λ' = Λ
    · subst h; fin_cases i <;> simp [gtMat_def, dv]
    · fin_cases i <;> simp [gtMat_def, h]
  have hshift : ∀ Λ' Λ, gtMat w k l Λ' Λ ≠ 0 →
      (Λ'.l11 - Λ.l11 = (if k = 0 then 1 else 0) - (if l = 0 then 1 else 0)) ∧
      ((Λ'.l21 + Λ'.l22) - (Λ.l21 + Λ.l22) =
        (if l = 2 then 1 else 0) - (if k = 2 then 1 else 0)) := fun Λ' Λ hne => by
    have st : ∀ {x y : ℕ}, x + 1 = y → (x : ℝ) - (y : ℝ) = -1 := fun {x y} h => by
      linarith [show (x : ℝ) + 1 = y by exact_mod_cast h]
    fin_cases k <;> fin_cases l <;> simp only [gtMat_def] at hne <;>
      split_ifs at hne <;> (try exact absurd rfl hne) <;> rename_i h
    · subst h; simp
    · simp [h.1, h.2.1, h.2.2]
    · simp [h.1, h.2.1, h.2.2]
    · simp [h.1, h.2.1, h.2.2]
    · simp [h.1, h.2.1]; linarith [st h.2.2]
    · subst h; simp
    · simp [h.1, h.2.1, h.2.2]
    · simp [h.1, h.2.1]; linarith [st h.2.2]
    · simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def, Sl3Weight.l33_def,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Fin.zero_eta, zero_sub, l21_def, Sl3Weight.l32_def, h.2.1]
      exact ⟨by linarith [st h.2.2], by linarith [st h.1]⟩
    · simp [h.1, h.2.2]; linarith [st h.2.1]
    · simp [h.2.1, h.2.2]; linarith [st h.1]
    · simp only [Sl3GTPattern.l11_def, Sl3GTPattern.l22_def, Sl3Weight.l33_def,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Fin.mk_one, one_ne_zero, sub_self, l21_def,
        Sl3Weight.l32_def, zero_sub, h.1, h.2.2]
      exact ⟨by linarith [st h.2.1], by linarith [st h.2.1]⟩
    · subst h; simp
  rw [hdiag]; ext Λ' Λ; simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h0 : gtMat w k l Λ' Λ = 0
  · split_ifs <;> subst_vars <;> simp [h0]
  · obtain ⟨hs1, hs2⟩ := hshift Λ' Λ h0
    have hsum : ∀ x : Fin 3, (if x = 0 then (1 : ℝ) else 0) + (if x = 1 then 1 else 0) +
        (if x = 2 then 1 else 0) = 1 := fun x => by fin_cases x <;> simp
    have hd : dv i Λ' - dv i Λ = (if i = k then (1 : ℝ) else 0) - (if i = l then 1 else 0) := by
      fin_cases i <;> dsimp only [dv]
      · simpa [eq_comm] using hs1
      · change _ = (if (1 : Fin 3) = k then (1 : ℝ) else 0) - (if (1 : Fin 3) = l then 1 else 0)
        have := hsum k; have := hsum l; simp only [eq_comm] at this ⊢; linarith
      · change _ = (if (2 : Fin 3) = k then (1 : ℝ) else 0) - (if (2 : Fin 3) = l then 1 else 0)
        simp only [eq_comm] at hs2 ⊢; linarith
    rw [show dv i Λ' * gtMat w k l Λ' Λ - gtMat w k l Λ' Λ * dv i Λ =
      (dv i Λ' - dv i Λ) * gtMat w k l Λ' Λ by ring, hd]
    by_cases hik : i = k <;> by_cases hil : i = l
    · subst hik hil; simp
    · subst hik; simp [hil]
    · subst hil; simp [hik]
    · simp [hik, hil]

private theorem gtMat_comm_01_10 (w : Sl3Weight) :
    gtMat w 0 1 * gtMat w 1 0 - gtMat w 1 0 * gtMat w 0 1 = gtMat w 0 0 - gtMat w 1 1 := by
  ext Λ' Λ; rw [Matrix.sub_apply, mul_gtMat_10, mul_gtMat_01, Matrix.sub_apply]
  by_cases heq : Λ' = Λ
  · subst heq
    rw [dite_eq_of_zero (g := (Λ'.l21 - (Λ'.l11 - 1)) * (Λ'.l11 - Λ'.l22))
        (fun h => by rw [gtMat_01_val (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def,
          Nat.cast_sub h]; push_cast; ring) (fun h => by simp [show Λ'.k11 = 0 by omega]),
      dite_eq_of_zero (g := (Λ'.l21 - Λ'.l11) * (Λ'.l11 - Λ'.l22 + 1))
        (fun _ => by rw [gtMat_10_val (by dsimp; omega), one_mul])
        (fun h => by rw [l21_sub_l11_zero h, zero_mul])]
    simp only [gtMat_def, ↓reduceIte]; ring
  · rw [dite_eq_zero fun _ => by
          simp only [gtMat_def]; split_ifs <;> first | (exfalso; apply heq; ext <;> omega) | rfl,
        dite_eq_zero fun _ => by
          simp only [gtMat_def]; split_ifs <;> first | (exfalso; apply heq; ext <;> omega) | ring]
    simp [gtMat_def, heq]

private theorem gtMat_comm_01_21 (w : Sl3Weight) :
    gtMat w 0 1 * gtMat w 2 1 - gtMat w 2 1 * gtMat w 0 1 = 0 := by
  ext Λ' Λ; rw [Matrix.sub_apply, mul_gtMat_21, mul_gtMat_01, Matrix.zero_apply]
  have hd := (denom_pos Λ).ne'
  by_cases h1 : Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1
  · have hlt : Λ.k11 < Λ.d21_22 := by
      have := Λ'.hk11; simp only [d21_22_eq] at *; omega
    rw [dite_eq_of_zero (g := ((Λ.l21 - 1 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)) *
          ((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1)))
        (fun h => by rw [gtMat_01_val (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def,
          Nat.cast_sub h.1]; push_cast; ring) (fun h => absurd ⟨by omega, hlt⟩ h),
      dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
      dite_eq_of_zero (g := ((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - (Λ.l11 + 1)) /
          (Λ.l21 - Λ.l22 + 1)) * ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)))
        (fun _ => by rw [gtMat_21_a (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                     push_cast; ring) (fun h => absurd hlt h)]
    field_simp; ring
  · by_cases h2 : Λ'.k21 = Λ.k21 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 2
    · rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
        dite_eq_of_zero (g := ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 2)) *
          ((Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)))
          (fun h => by rw [gtMat_01_val (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def,
            Nat.cast_sub h]; push_cast; ring) (fun h => absurd (by omega) h),
        dite_eq_of_zero (g := ((Λ.l11 + 1 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) /
          (Λ.l21 - Λ.l22 + 1)) * ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)))
          (fun _ => by rw [gtMat_21_b (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                       push_cast; ring) (fun h => by rw [l21_sub_l11_zero h]; ring)]
      field_simp; ring
    · repeat rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring]
      ring

private theorem gtMat_comm_01_12 (w : Sl3Weight) :
    gtMat w 0 1 * gtMat w 1 2 - gtMat w 1 2 * gtMat w 0 1 = gtMat w 0 2 := by
  ext Λ' Λ; rw [Matrix.sub_apply, mul_gtMat_12, mul_gtMat_01]
  have hd := (denom_pos Λ).ne'
  by_cases h1 : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1
  · have hka : Λ.k21 < w.a := by have := Λ'.hk21; omega
    rw [dite_eq_of_zero (g := ((Λ.l21 + 1 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)) *
          ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)))
        (fun _ => by rw [gtMat_01_val (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                     push_cast; ring) (fun h => absurd hka h),
      dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
      dite_eq_of_zero (g := ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) *
          ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)))
        (fun _ => by rw [gtMat_12_a (by dsimp; omega)]; simp)
        (fun h => by rw [l21_sub_l11_zero h]; ring)]
    rw [gtMat_02_a h1]; field_simp; ring
  · by_cases h2 : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 = Λ.k11
    · have hkb : Λ.k22 < w.b := by have := Λ'.hk22; omega
      have hlt : Λ.k11 < Λ.d21_22 := by
        have := Λ'.hk11; simp only [d21_22_eq] at *; omega
      rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs; first | omega | ring,
        dite_eq_of_zero (g := ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22)) *
          ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)))
          (fun h => by rw [gtMat_01_val (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def,
            Nat.cast_sub h.2]; push_cast; ring) (fun h => by simp [show Λ.k11 = 0 by omega]),
        dite_eq_of_zero (g := ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)) *
          ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)))
          (fun _ => by rw [gtMat_12_b (by dsimp; omega)]; simp) (fun h => absurd hlt h)]
      rw [gtMat_02_b h2]; field_simp; ring
    · repeat rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring]
      simp [gtMat_def, h1, h2]

private theorem gtMat_comm_01_02 (w : Sl3Weight) :
    gtMat w 0 1 * gtMat w 0 2 - gtMat w 0 2 * gtMat w 0 1 = 0 := by
  ext Λ' Λ; rw [Matrix.sub_apply, mul_gtMat_02, mul_gtMat_01, Matrix.zero_apply]
  have hd := (denom_pos Λ).ne'
  by_cases h1 : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 2
  · have hka : Λ.k21 < w.a := by have := Λ'.hk21; omega
    rw [dite_eq_of_zero (g := ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 2)) *
          ((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)))
        (fun _ => by rw [gtMat_01_val (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                     push_cast; ring) (fun h => absurd hka h),
      dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
      dite_eq_of_zero (g := ((Λ.l11 + 1 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)) *
          ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)))
        (fun _ => by rw [gtMat_02_a (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                     push_cast; ring) (fun h => by rw [l21_sub_l11_zero h]; ring)]
    field_simp; ring
  · by_cases h2 : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 = Λ.k11 + 1
    · have hkb : Λ.k22 < w.b := by have := Λ'.hk22; omega
      have hlt : Λ.k11 < Λ.d21_22 := by
        have := Λ'.hk11; simp only [d21_22_eq] at *; omega
      rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
        dite_eq_of_zero (g := ((Λ.l21 - (Λ.l11 + 1)) * (Λ.l11 - Λ.l22 + 1)) *
          (-((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1)))
          (fun _ => by rw [gtMat_01_val (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                       push_cast; ring) (fun h => absurd ⟨hkb, hlt⟩ h),
        dite_eq_of_zero (g := (-((Λ.l21 - (Λ.l11 + 1)) * (w.l31 - Λ.l22 + 1)) /
          (Λ.l21 - Λ.l22 + 1)) * ((Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)))
          (fun _ => by rw [gtMat_02_b (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                       push_cast; ring) (fun h => absurd hlt h)]
      field_simp; ring
    · repeat rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring]
      ring

private theorem gtMat_comm_12_21 (w : Sl3Weight) :
    gtMat w 1 2 * gtMat w 2 1 - gtMat w 2 1 * gtMat w 1 2 = gtMat w 1 1 - gtMat w 2 2 := by
  ext Λ' Λ; rw [Matrix.sub_apply, mul_gtMat_21, mul_gtMat_12, Matrix.sub_apply]
  have hd1 := (denom_pos Λ).ne'; have hd2 : Λ.l21 - Λ.l22 + 2 ≠ 0 := by
    have := denom_pos Λ; linarith
  have h31 : w.l31 = -w.l32 - w.l33 := by
    simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
  by_cases heq : Λ' = Λ
  · subst heq
    rw [dite_eq_of_zero (g := ((w.l31 - (Λ'.l21 - 1)) / (Λ'.l21 - Λ'.l22)) *
          ((Λ'.l21 - w.l32) * (Λ'.l21 - w.l33 + 1) * (Λ'.l21 - Λ'.l11) / (Λ'.l21 - Λ'.l22 + 1)))
        (fun h => by rw [gtMat_12_a (by dsimp; omega)]; simp only [l21_def, l22_def,
          Nat.cast_sub h.1]; push_cast; ring)
        (fun h => by rcases not_and_or.mp h with h0 | h0
                     · simp [show Λ'.k21 = 0 by omega]
                     · rw [l21_sub_l11_zero h0]; ring),
      dite_eq_of_zero (g := ((w.l31 - (Λ'.l22 - 1) + 1) / (Λ'.l21 - Λ'.l22 + 2)) *
          ((Λ'.l11 - Λ'.l22 + 1) * (w.l32 - Λ'.l22 + 1) * (Λ'.l22 - w.l33) /
            (Λ'.l21 - Λ'.l22 + 1)))
        (fun h => by rw [gtMat_12_b (by dsimp; omega)]; simp only [l21_def, l22_def,
          Nat.cast_sub h]; push_cast; ring) (fun h => by simp [show Λ'.k22 = 0 by omega]),
      dite_eq_of_zero (g := ((Λ'.l21 + 1 - w.l32) * (Λ'.l21 + 1 - w.l33 + 1) *
          (Λ'.l21 + 1 - Λ'.l11) / (Λ'.l21 - Λ'.l22 + 2)) *
          ((w.l31 - Λ'.l21) / (Λ'.l21 - Λ'.l22 + 1)))
        (fun _ => by rw [gtMat_21_a (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                     push_cast; ring)
        (fun h => by rw [← cast_d31_21]; have : Λ'.d31_21 = 0 := by
                       have := Λ'.hk21; simp only [d31_21_eq] at *; omega
                     simp [this]),
      dite_eq_of_zero (g := ((Λ'.l11 - Λ'.l22) * (w.l32 - Λ'.l22) * (Λ'.l22 + 1 - w.l33) /
          (Λ'.l21 - Λ'.l22)) * ((w.l31 - Λ'.l22 + 1) / (Λ'.l21 - Λ'.l22 + 1)))
        (fun h => by rw [gtMat_21_b (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def,
          Nat.cast_sub h.2]; push_cast; ring)
        (fun h => by rcases not_and_or.mp h with h0 | h0
                     · rw [← cast_d32_22]; have : Λ'.d32_22 = 0 := by
                         have := Λ'.hk22; simp only [d32_22_eq] at *; omega
                       simp [this]
                     · simp [show Λ'.k11 = 0 by omega])]
    simp only [gtMat_def, ↓reduceIte]; by_cases hd0 : Λ'.l21 - Λ'.l22 = 0
    · have h0 : Λ'.d21_22 = 0 := Nat.cast_eq_zero.mp (by rw [cast_d21_22, hd0])
      have hk : Λ'.k21 = 0 ∧ Λ'.k22 = w.b ∧ Λ'.k11 = 0 := by
        have := Λ'.hk22; have := Λ'.hk11; simp only [d21_22_eq] at *; omega
      have hl21 : Λ'.l21 = w.l32 := by simp [hk.1]
      have hl22 : Λ'.l22 = w.l32 := by linarith
      have hl11 : Λ'.l11 = w.l32 := by rw [l11_def, hl22, hk.2.2]; simp
      rw [hd0, hl21, hl22, hl11, h31]; simp only [div_zero, zero_mul, zero_add, add_zero]
      field_simp; ring
    · rw [h31]; field_simp; ring
  · by_cases h1 : Λ'.k21 + 1 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 + 1 = Λ.k11
    · have hkb : Λ.k22 < w.b := by have := Λ'.hk22; omega
      have hlt : Λ.k11 < Λ.d21_22 := by
        have := Λ'.hk11; simp only [d21_22_eq] at *; omega
      have hd0 : Λ.l21 - Λ.l22 ≠ 0 := by
        rw [← cast_d21_22]; exact Nat.cast_ne_zero.mpr (by simp only [d21_22_eq]; omega)
      rw [dite_eq_of_zero (g := ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22)) *
            ((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) / (Λ.l21 - Λ.l22 + 1)))
          (fun h => by rw [gtMat_12_b (by dsimp; omega)]; simp only [l21_def, l22_def,
            Nat.cast_sub h.1]; push_cast; ring) (fun h => absurd ⟨by omega, hlt⟩ h),
        dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
        dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
        dite_eq_of_zero (g := ((Λ.l21 - w.l32) * (Λ.l21 - w.l33 + 1) * (Λ.l21 - Λ.l11) /
            (Λ.l21 - Λ.l22)) * ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)))
          (fun h => by rw [gtMat_21_a (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def,
            Nat.cast_sub h.2]; push_cast; ring) (fun h => absurd ⟨hkb, by omega⟩ h)]
      simp only [gtMat_def, heq, ↓reduceIte, sub_self]; field_simp; ring
    · by_cases h2 : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 + 1 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1
      · have hka : Λ.k21 < w.a := by have := Λ'.hk21; omega
        rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
          dite_eq_of_zero (g := ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 2)) *
            ((Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) / (Λ.l21 - Λ.l22 + 1)))
            (fun h => by rw [gtMat_12_a (by dsimp; omega)]; simp only [l21_def, l22_def,
              Nat.cast_sub h]; push_cast; ring) (fun h => absurd (by omega) h),
          dite_eq_of_zero (g := ((Λ.l11 - Λ.l22 + 1) * (w.l32 - Λ.l22 + 1) * (Λ.l22 - w.l33) /
            (Λ.l21 - Λ.l22 + 2)) * ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)))
            (fun _ => by rw [gtMat_21_b (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                         push_cast; ring) (fun h => absurd hka h),
          dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring]
        simp only [gtMat_def, heq, ↓reduceIte, sub_self]; field_simp; ring
      · repeat rw [dite_eq_zero fun _ => by
          simp only [gtMat_def]; split_ifs <;>
            first | omega | (exfalso; apply heq; ext <;> omega) | ring]
        simp [gtMat_def, heq]

private theorem gtMat_comm_12_02 (w : Sl3Weight) :
    gtMat w 1 2 * gtMat w 0 2 - gtMat w 0 2 * gtMat w 1 2 = 0 := by
  ext Λ' Λ; rw [Matrix.sub_apply, mul_gtMat_02, mul_gtMat_12, Matrix.zero_apply]
  have hd1 := (denom_pos Λ).ne'; have hd2 : Λ.l21 - Λ.l22 + 2 ≠ 0 := by
    have := denom_pos Λ; linarith
  by_cases h2 : Λ'.k21 = Λ.k21 + 1 ∧ Λ'.k22 = Λ.k22 + 1 ∧ Λ'.k11 = Λ.k11
  · have hk1 : Λ.k21 < w.a := by have := Λ'.hk21; omega
    have hk2 : Λ.k22 < w.b := by have := Λ'.hk22; omega
    have hd0 : Λ.l21 - Λ.l22 ≠ 0 := by
      rw [← cast_d21_22]; exact Nat.cast_ne_zero.mpr (by simp only [d21_22_eq]; omega)
    rw [dite_eq_of_zero (g := ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 2)) *
          ((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)))
        (fun _ => by
          rw [gtMat_12_b (by dsimp; omega)]; simp only [l21_def, l22_def]; push_cast; ring)
        (fun h => absurd hk1 h),
      dite_eq_of_zero (g := ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22)) *
          (-((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1)))
        (fun _ => by
          rw [gtMat_12_a (by dsimp; omega)]; simp only [l21_def, l22_def]; push_cast; ring)
        (fun h => by rcases not_and_or.mp h with h0 | h0
                     · exact absurd hk2 h0
                     · rw [l21_sub_l11_zero h0]; ring),
      dite_eq_of_zero (g := (-((Λ.l21 + 1 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 2)) *
          ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)))
        (fun _ => by
          rw [gtMat_02_b (by dsimp; omega)]
          simp only [l11_def, l21_def, l22_def]; push_cast; ring) (fun h => absurd hk1 h),
      dite_eq_of_zero (g := ((Λ.l11 - Λ.l22) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22)) *
          ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)))
        (fun h => by
          rw [gtMat_02_a (by dsimp; omega)]
          simp only [l11_def, l21_def, l22_def, Nat.cast_sub h.2]; push_cast; ring)
        (fun h => by simp [show Λ.k11 = 0 by omega])]
    field_simp; ring
  · by_cases h3 : Λ'.k21 = Λ.k21 + 2 ∧ Λ'.k22 = Λ.k22 ∧ Λ'.k11 = Λ.k11 + 1
    · have hka : Λ.k21 < w.a := by have := Λ'.hk21; omega
      rw [dite_eq_of_zero (g := ((w.l31 - (Λ.l21 + 1)) / (Λ.l21 - Λ.l22 + 2)) *
            ((Λ.l11 - Λ.l22 + 1) * (w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)))
          (fun _ => by rw [gtMat_12_a (by dsimp; omega)]; simp only [l21_def, l22_def]
                       push_cast; ring) (fun h => absurd hka h),
        dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
        dite_eq_of_zero (g := ((Λ.l11 - Λ.l22 + 1) * (w.l31 - (Λ.l21 + 1)) / (Λ.l21 - Λ.l22 + 2)) *
            ((w.l31 - Λ.l21) / (Λ.l21 - Λ.l22 + 1)))
          (fun _ => by rw [gtMat_02_a (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def]
                       push_cast; ring) (fun h => absurd hka h),
        dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring]
      field_simp; ring
    · by_cases h4 : Λ'.k21 = Λ.k21 ∧ Λ'.k22 = Λ.k22 + 2 ∧ Λ'.k11 + 1 = Λ.k11
      · have hkb : Λ.k22 < w.b := by have := Λ'.hk22; omega
        have hlt : Λ.k11 < Λ.d21_22 := by
          have := Λ'.hk11; have := Λ'.hk22; simp only [d21_22_eq] at *; omega
        have hd0 : Λ.l21 - Λ.l22 ≠ 0 := by
          rw [← cast_d21_22]; exact Nat.cast_ne_zero.mpr (by simp only [d21_22_eq]; omega)
        rw [dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
          dite_eq_of_zero (g := ((w.l31 - (Λ.l22 + 1) + 1) / (Λ.l21 - Λ.l22)) *
            (-((Λ.l21 - Λ.l11) * (w.l31 - Λ.l22 + 1)) / (Λ.l21 - Λ.l22 + 1)))
            (fun _ => by rw [gtMat_12_b (by dsimp; omega)]; simp only [l21_def, l22_def]
                         push_cast; ring) (fun h => absurd ⟨hkb, hlt⟩ h),
          dite_eq_zero fun _ => by simp only [gtMat_def]; split_ifs <;> first | omega | ring,
          dite_eq_of_zero (g := (-((Λ.l21 - Λ.l11) * (w.l31 - (Λ.l22 + 1) + 1)) /
            (Λ.l21 - Λ.l22)) * ((w.l31 - Λ.l22 + 1) / (Λ.l21 - Λ.l22 + 1)))
            (fun h => by rw [gtMat_02_b (by dsimp; omega)]; simp only [l11_def, l21_def, l22_def,
              Nat.cast_sub h.2]; push_cast; ring) (fun h => absurd ⟨hkb, by omega⟩ h)]
        field_simp; ring
      · repeat rw [dite_eq_zero fun _ => by
          simp only [gtMat_def]; split_ifs <;> first | omega | ring]
        ring

private theorem mat_jacobi {n : Type*} [Fintype n] (A B C : Matrix n n ℝ) :
    A * (B * C - C * B) - (B * C - C * B) * A = ((A * B - B * A) * C - C * (A * B - B * A)) +
      (B * (A * C - C * A) - (A * C - C * A) * B) := by noncomm_ring
private theorem star_comm {w : Sl3Weight} {i j k l : Fin 3}
    {R : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ}
    (h : gtMat w i j * gtMat w k l - gtMat w k l * gtMat w i j = R) :
    gtMat w l k * gtMat w j i - gtMat w j i * gtMat w l k = weightedStar w R := by
  simpa only [weightedStar_sub, weightedStar_mul, weightedStar_gtMat] using
    congrArg (weightedStar w) h
private theorem comm_swap {w : Sl3Weight} {i j k l : Fin 3}
    (h : gtMat w k l * gtMat w i j - gtMat w i j * gtMat w k l =
      (if l = i then gtMat w k j else 0) - (if k = j then gtMat w i l else 0)) :
    gtMat w i j * gtMat w k l - gtMat w k l * gtMat w i j =
      (if j = k then gtMat w i l else 0) - (if i = l then gtMat w k j else 0) := by
  calc _ = -(gtMat w k l * gtMat w i j - gtMat w i j * gtMat w k l) := by abel
    _ = -((if l = i then gtMat w k j else 0) - (if k = j then gtMat w i l else 0)) := by rw [h]
    _ = _ := by by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [hjk, hil, eq_comm]

/-- The GT matrices satisfy the `sl₃` commutation relations. -/
theorem gtMat_comm (w : Sl3Weight) (i j k l : Fin 3) :
    gtMat w i j * gtMat w k l - gtMat w k l * gtMat w i j =
      (if j = k then gtMat w i l else 0) - (if i = l then gtMat w k j else 0) := by
  by_cases hij : i = j; · subst hij; exact gtMat_comm_diag w i k l
  by_cases hkl : k = l; · subst hkl; exact comm_swap (gtMat_comm_diag w k i j)
  by_cases hsame : i = k ∧ j = l; · rcases hsame with ⟨rfl, rfl⟩; simp [hij, Ne.symm hij]
  have sz : ∀ {a b c d : Fin 3}, gtMat w a b * gtMat w c d - gtMat w c d * gtMat w a b = 0 →
      gtMat w b a * gtMat w d c - gtMat w d c * gtMat w b a = 0 := fun h => by
    have h' := star_comm h; rw [weightedStar_zero] at h'
    rw [← neg_eq_zero]; convert h' using 1; abel
  have h01_10 := gtMat_comm_01_10 w; have h12_21 := gtMat_comm_12_21 w
  have h01_21 := gtMat_comm_01_21 w; have h01_12 := gtMat_comm_01_12 w
  have h01_02 := gtMat_comm_01_02 w; have h12_02 := gtMat_comm_12_02 w
  have h10_12 := sz h01_21; have h10_20 := sz h01_02; have h21_20 := sz h12_02
  have h21_10 : gtMat w 2 1 * gtMat w 1 0 - gtMat w 1 0 * gtMat w 2 1 = gtMat w 2 0 := by
    simpa only [weightedStar_gtMat] using star_comm h01_12
  have h02_10 : gtMat w 0 2 * gtMat w 1 0 - gtMat w 1 0 * gtMat w 0 2 = -gtMat w 1 2 := by
    have hj := mat_jacobi (gtMat w 1 0) (gtMat w 0 1) (gtMat w 1 2)
    have hd1 := gtMat_comm_diag w 1 1 2; have hd0 := gtMat_comm_diag w 0 1 2
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero] at hd1 hd0
    rw [h01_12, h10_12, show gtMat w 1 0 * gtMat w 0 1 - gtMat w 0 1 * gtMat w 1 0 =
        gtMat w 1 1 - gtMat w 0 0 by rw [← neg_sub (gtMat w 0 1 * gtMat w 1 0), h01_10]; abel,
      show (gtMat w 1 1 - gtMat w 0 0) * gtMat w 1 2 - gtMat w 1 2 * (gtMat w 1 1 - gtMat w 0 0) =
        gtMat w 1 2 by
        calc _ = (gtMat w 1 1 * gtMat w 1 2 - gtMat w 1 2 * gtMat w 1 1) -
              (gtMat w 0 0 * gtMat w 1 2 - gtMat w 1 2 * gtMat w 0 0) := by noncomm_ring
          _ = gtMat w 1 2 := by rw [hd1, hd0]; abel] at hj
    simp only [mul_zero, zero_mul, sub_self, add_zero] at hj; rw [← hj]; abel
  have h02_21 : gtMat w 0 2 * gtMat w 2 1 - gtMat w 2 1 * gtMat w 0 2 = gtMat w 0 1 := by
    have hj := mat_jacobi (gtMat w 2 1) (gtMat w 0 1) (gtMat w 1 2)
    have hd2 := gtMat_comm_diag w 2 0 1; have hd1 := gtMat_comm_diag w 1 0 1
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub] at hd2 hd1
    rw [h01_12, show gtMat w 2 1 * gtMat w 0 1 - gtMat w 0 1 * gtMat w 2 1 = 0 by
        rw [← neg_eq_zero]; convert h01_21 using 1; abel,
      show gtMat w 2 1 * gtMat w 1 2 - gtMat w 1 2 * gtMat w 2 1 = gtMat w 2 2 - gtMat w 1 1 by
        rw [← neg_sub (gtMat w 1 2 * gtMat w 2 1), h12_21]; abel,
      show gtMat w 0 1 * (gtMat w 2 2 - gtMat w 1 1) - (gtMat w 2 2 - gtMat w 1 1) * gtMat w 0 1 =
        -gtMat w 0 1 by
        calc _ = -((gtMat w 2 2 * gtMat w 0 1 - gtMat w 0 1 * gtMat w 2 2) -
              (gtMat w 1 1 * gtMat w 0 1 - gtMat w 0 1 * gtMat w 1 1)) := by noncomm_ring
          _ = -gtMat w 0 1 := by rw [hd2, hd1]; abel] at hj
    simp only [zero_mul, mul_zero, sub_self, zero_add] at hj
    rw [← neg_neg (gtMat w 0 1), ← hj]; abel
  have h20_01 : gtMat w 2 0 * gtMat w 0 1 - gtMat w 0 1 * gtMat w 2 0 = gtMat w 2 1 := by
    have h := star_comm h02_10; rw [weightedStar_neg, weightedStar_gtMat] at h
    rw [← neg_neg (gtMat w 2 1), ← h]; abel
  have h20_12 : gtMat w 2 0 * gtMat w 1 2 - gtMat w 1 2 * gtMat w 2 0 = -gtMat w 1 0 := by
    have h := star_comm h02_21; rw [weightedStar_gtMat] at h; rw [← h]; abel
  have h02_20 : gtMat w 0 2 * gtMat w 2 0 - gtMat w 2 0 * gtMat w 0 2 =
      gtMat w 0 0 - gtMat w 2 2 := by
    have hj := mat_jacobi (gtMat w 0 2) (gtMat w 2 1) (gtMat w 1 0)
    rw [h21_10, h02_21, h02_10] at hj
    calc _ = (gtMat w 0 1 * gtMat w 1 0 - gtMat w 1 0 * gtMat w 0 1) +
          (gtMat w 1 2 * gtMat w 2 1 - gtMat w 2 1 * gtMat w 1 2) := by rw [hj]; noncomm_ring
      _ = gtMat w 0 0 - gtMat w 2 2 := by rw [h01_10, h12_21]; abel
  have h15 : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → 3 * a.val + b.val < 3 * c.val + d.val →
      gtMat w a b * gtMat w c d - gtMat w c d * gtMat w a b =
        (if b = c then gtMat w a d else 0) - (if a = d then gtMat w c b else 0) := by
    intro a b c d hab hcd hlt
    fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;>
      fin_cases c <;> fin_cases d <;> (try exact absurd rfl hcd) <;>
      (try exact absurd hlt (by decide))
    · simpa using h01_02
    · simpa using h01_10
    · simpa using h01_12
    · exact comm_swap (by simpa using h20_01)
    · simpa using h01_21
    · simpa using h02_10
    · exact comm_swap (by simpa using h12_02)
    · simpa using h02_20
    · simpa using h02_21
    · simpa using h10_12
    · simpa using h10_20
    · exact comm_swap (by simpa using h21_10)
    · exact comm_swap (by simpa using h20_12)
    · simpa using h12_21
    · exact comm_swap (by simpa using h21_20)
  rcases lt_or_gt_of_ne (show 3 * i.val + j.val ≠ 3 * k.val + l.val by
    intro h; apply hsame; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩) with hlt | hgt
  · exact h15 i j k l hij hkl hlt
  · exact comm_swap (h15 k l i j hkl hij hgt)

private def gtLinMap (w : Sl3Weight) :
    Sl3 ℝ →ₗ[ℝ] Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ where
  toFun X := ∑ i : Fin 3, ∑ j : Fin 3, X.1 i j • gtMat w i j
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r X := by simp [mul_smul, Finset.smul_sum]
private theorem gtLinMap_sl3E (w : Sl3Weight) (i j : Fin 3) :
    gtLinMap w (sl3E ℝ i j) = gtMat w i j := by
  change (∑ a : Fin 3, ∑ b : Fin 3, (sl3E ℝ i j).1 a b • gtMat w a b) = gtMat w i j
  simp only [sl3E_val_eq]; by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, sub_smul, Finset.sum_sub_distrib]
    have h1 : (∑ a : Fin 3, ∑ b : Fin 3, Matrix.single i i (1 : ℝ) a b • gtMat w a b) =
        gtMat w i i := by fin_cases i <;> simp [Fin.sum_univ_three, Matrix.single_apply]
    have h2 : (∑ a : Fin 3, ∑ b : Fin 3, (if a = b then (3 : ℝ)⁻¹ else 0) • gtMat w a b) = 0 := by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.smul_sum, gtMat_sum_diag, smul_zero]
    rw [h1, h2, sub_zero]
  · simp only [hij, ↓reduceIte, sub_zero]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, Matrix.single_apply]

/-- The `sl₃` Lie algebra homomorphism sending `e_{ij}` to `gtMat w i j`. -/
def gtLieHom (w : Sl3Weight) : Sl3 ℝ →ₗ⁅ℝ⁆ Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  { gtLinMap w with
    map_lie' := fun {X Y} => by
      change gtLinMap w ⁅X, Y⁆ = gtLinMap w X * gtLinMap w Y - gtLinMap w Y * gtLinMap w X
      conv_lhs => rw [sl3_eq_sum_sl3E ℝ X, sl3_eq_sum_sl3E ℝ Y]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, sl3E_bracket, map_sub]
      have hterm : ∀ i j k l : Fin 3,
          gtLinMap w (if j = k then sl3E ℝ i l else 0) -
            gtLinMap w (if i = l then sl3E ℝ k j else 0) =
            gtMat w i j * gtMat w k l - gtMat w k l * gtMat w i j := fun i j k l => by
        rw [gtMat_comm]; split_ifs <;> simp [gtLinMap_sl3E]
      simp_rw [hterm]
      simp only [gtLinMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
      congr 1
      · conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, k, 2, i]; rw [Finset.sum_comm]
        conv_lhs => enter [2, k]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [smul_smul, smul_smul, mul_comm (X.1 _ _)] }
@[simp] theorem gtLieHom_sl3E (w : Sl3Weight) (i j : Fin 3) :
    gtLieHom w (sl3E ℝ i j) = gtMat w i j := gtLinMap_sl3E w i j

/-- The `U(sl₃)` algebra representation induced by `gtLieHom`. -/
def gtUsl3Rep (w : Sl3Weight) : Usl3 ℝ →ₐ[ℝ] Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ :=
  UniversalEnvelopingAlgebra.lift ℝ (gtLieHom w)
@[simp] theorem gtUsl3Rep_uE (w : Sl3Weight) (i j : Fin 3) :
    gtUsl3Rep w (uE ℝ i j) = gtMat w i j := by
  rw [gtUsl3Rep, uE_def, UniversalEnvelopingAlgebra.lift_ι_apply, gtLieHom_sl3E]

/-! ### Highest-Weight Vector, Diagonal `(H, Y, J)` Action, Schur's Lemma, and Casimirs -/

/-- Diagonal action on the highest-weight vector: `e_{ii} ξ_max = λ_{3,i} ξ_max`. -/
theorem gtMat_diag_highest (w : Sl3Weight) (i : Fin 3) (Λ' : Sl3GTPattern w) :
    gtMat w i i Λ' (Sl3GTPattern.highest w) =
      if Λ' = Sl3GTPattern.highest w then ![w.l31, w.l32, w.l33] i else 0 := by
  fin_cases i <;> simp only [gtMat_def, l11_def, l21_def, l22_def, Sl3GTPattern.highest_k21,
    Sl3GTPattern.highest_k22, Sl3GTPattern.highest_k11, Sl3Weight.l31_def, Sl3Weight.l32_def,
    Sl3Weight.l33_def] <;> split_ifs <;> simp <;> ring

/-- Raising operators annihilate the highest-weight vector: `e_{ij} ξ_max = 0` for `i < j`. -/
theorem gtMat_upper_highest (w : Sl3Weight) {i j : Fin 3} (hij : i < j) (Λ' : Sl3GTPattern w) :
    gtMat w i j Λ' (Sl3GTPattern.highest w) = 0 := by
  have h1 := Λ'.hk21; have h2 := Λ'.hk22
  fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
  · simp only [gtMat_def, ← cast_d21_11]; split_ifs <;> simp [d21_11_eq,
      d21_22_eq]
  · simp only [gtMat_def, Sl3GTPattern.highest_k21, Sl3GTPattern.highest_k22]
    split_ifs <;> first | omega | rfl
  · simp only [gtMat_def, Sl3GTPattern.highest_k21, Sl3GTPattern.highest_k22]
    split_ifs <;> first | omega | rfl

/-- Diagonal action of `H = e₁₁ - e₂₂`: `H ξ_Λ = (2 λ₁₁ - λ₂₁ - λ₂₂) ξ_Λ`. -/
theorem gtUsl3Rep_uH (w : Sl3Weight) :
    gtUsl3Rep w (uH ℝ) = Matrix.diagonal (fun Λ => 2 * Λ.l11 - Λ.l21 - Λ.l22) := by
  rw [uH_def, map_sub, gtUsl3Rep_uE, gtUsl3Rep_uE]; ext Λ' Λ
  simp only [Matrix.sub_apply, gtMat_def, Matrix.diagonal_apply]; split_ifs <;> simp_all; ring

/-- Diagonal action of `Y = (1/3)(e₁₁ + e₂₂ - 2 e₃₃)`: `Y ξ_Λ = (λ₂₁ + λ₂₂) ξ_Λ`. -/
theorem gtUsl3Rep_uY (w : Sl3Weight) :
    gtUsl3Rep w (uY ℝ) = Matrix.diagonal (fun Λ => Λ.l21 + Λ.l22) := by
  rw [uY_def, map_smul, map_sub, map_add, map_smul, gtUsl3Rep_uE, gtUsl3Rep_uE, gtUsl3Rep_uE]
  ext Λ' Λ; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, gtMat_def,
    Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> simp_all; ring

/-- Diagonal action of the `sl₂` Casimir `J`:
`J ξ_Λ = (1/4)(λ₂₁ - λ₂₂)(λ₂₁ - λ₂₂ + 2) ξ_Λ`. -/
theorem gtUsl3Rep_uJ (w : Sl3Weight) :
    gtUsl3Rep w (uJ ℝ) =
      Matrix.diagonal (fun Λ => (1 / 4 : ℝ) * (Λ.l21 - Λ.l22) * (Λ.l21 - Λ.l22 + 2)) := by
  rw [uJ_def, map_add, map_smul, map_add, map_pow, map_smul, map_mul,
    gtUsl3Rep_uH, gtUsl3Rep_uE, gtUsl3Rep_uE]
  have h10_01 : gtMat w 1 0 * gtMat w 0 1 =
      Matrix.diagonal (fun Λ => (Λ.l21 - Λ.l11) * (Λ.l11 - Λ.l22 + 1)) := by
    ext Λ' Λ; rw [mul_gtMat_01, Matrix.diagonal_apply]
    by_cases heq : Λ' = Λ
    · subst heq; simp only [↓reduceIte]
      exact dite_eq_of_zero (fun _ => by simp [gtMat_def]) (fun h => by
        rw [← cast_d21_11]; have : Λ'.d21_11 = 0 := by
          have := Λ'.hk11; simp only [d21_11_eq, d21_22_eq] at *; omega
        simp [this])
    · simp only [heq, ↓reduceIte]; split_ifs with h
      · simp only [gtMat_def]; split_ifs <;> first | (exfalso; apply heq; ext <;> omega) | ring
      · rfl
  rw [h10_01]; ext Λ' Λ
  simp only [Matrix.add_apply, Matrix.smul_apply, sq, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring

/-- Joint eigenvalues of `(H, Y, J)` uniquely determine the GT pattern `Λ`. -/
theorem eq_of_HYJ_eigenvalues_eq {w : Sl3Weight} {Λ Λ' : Sl3GTPattern w}
    (hH : 2 * Λ.l11 - Λ.l21 - Λ.l22 = 2 * Λ'.l11 - Λ'.l21 - Λ'.l22)
    (hY : Λ.l21 + Λ.l22 = Λ'.l21 + Λ'.l22)
    (hJ : (1 / 4 : ℝ) * (Λ.l21 - Λ.l22) * (Λ.l21 - Λ.l22 + 2) =
      (1 / 4 : ℝ) * (Λ'.l21 - Λ'.l22) * (Λ'.l21 - Λ'.l22 + 2)) : Λ = Λ' := by
  have hd1 : 0 ≤ Λ.l21 - Λ.l22 := by rw [← cast_d21_22]; positivity
  have hd2 : 0 ≤ Λ'.l21 - Λ'.l22 := by rw [← cast_d21_22]; positivity
  have hdiff : Λ.l21 - Λ.l22 = Λ'.l21 - Λ'.l22 := by
    rcases mul_eq_zero.mp (show ((Λ.l21 - Λ.l22) - (Λ'.l21 - Λ'.l22)) *
      ((Λ.l21 - Λ.l22) + (Λ'.l21 - Λ'.l22) + 2) = 0 by linarith) with h | h <;> linarith
  have hl21 : Λ.l21 = Λ'.l21 := by linarith
  have hl22 : Λ.l22 = Λ'.l22 := by linarith
  have hl11 : Λ.l11 = Λ'.l11 := by linarith
  simp only [l21_def, l22_def, l11_def] at hl21 hl22 hl11
  ext <;> exact Nat.cast_injective (R := ℝ) (by linarith)

/-- Schur's lemma for the Gelfand–Tsetlin representation: any matrix commuting with all
`gtMat w i j` is a scalar multiple of the identity. -/
theorem schur_gtRep {w : Sl3Weight} {M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ}
    (hM : ∀ i j : Fin 3, M * gtMat w i j = gtMat w i j * M) :
    ∃ c : ℝ, M = c • (1 : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) := by
  have hU : ∀ u : Usl3 ℝ, M * gtUsl3Rep w u = gtUsl3Rep w u * M := fun u =>
    TauCeti.UniversalEnvelopingAlgebra.induction_ι (R := ℝ) (L := Sl3 ℝ)
      (fun x => by
        rw [sl3_eq_sum_sl3E ℝ x]
        simp only [map_sum, map_smul, ← uE_def, gtUsl3Rep_uE, Finset.mul_sum, Finset.sum_mul,
          mul_smul_comm, smul_mul_assoc]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM i j])
      (fun r => by simp [Algebra.algebraMap_eq_smul_one])
      (fun a b ha hb => by simp only [map_add, mul_add, add_mul, ha, hb])
      (fun a b ha hb => by rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]) u
  have hdc : ∀ d : Sl3GTPattern w → ℝ, M * Matrix.diagonal d = Matrix.diagonal d * M →
      ∀ Λ' Λ, M Λ' Λ ≠ 0 → d Λ = d Λ' := fun d hd Λ' Λ hne => by
    have he := congrFun (congrFun hd Λ') Λ; simp only [Matrix.mul_diagonal,
      Matrix.diagonal_mul] at he
    rcases mul_eq_zero.mp (show M Λ' Λ * (d Λ - d Λ') = 0 by linarith) with h0 | h0
    · exact absurd h0 hne
    · linarith
  have hH := hU (uH ℝ); rw [gtUsl3Rep_uH] at hH
  have hY := hU (uY ℝ); rw [gtUsl3Rep_uY] at hY
  have hJ := hU (uJ ℝ); rw [gtUsl3Rep_uJ] at hJ
  let d : Sl3GTPattern w → ℝ := fun Λ => M Λ Λ
  have hMd : M = Matrix.diagonal d := by
    ext Λ' Λ; by_cases h : Λ' = Λ
    · subst h; simp [d]
    · simp only [Matrix.diagonal_apply, h, ↓reduceIte]; by_contra h0
      exact h (eq_of_HYJ_eigenvalues_eq (hdc _ hH Λ' Λ h0).symm
        (hdc _ hY Λ' Λ h0).symm (hdc _ hJ Λ' Λ h0).symm)
  have hstep : ∀ i j Λ' Λ, gtMat w i j Λ' Λ ≠ 0 → d Λ' = d Λ := fun i j Λ' Λ hne => by
    have he := congrFun (congrFun (hM i j) Λ') Λ
    rw [hMd, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    rcases mul_eq_zero.mp (show (d Λ' - d Λ) * gtMat w i j Λ' Λ = 0 by linarith) with h0 | h0
    · linarith
    · exact absurd h0 hne
  have hk11 : ∀ (k21 k22 k11 : ℕ) (h1 : k21 ≤ w.a) (h2 : k22 ≤ w.b)
      (h3 : k11 ≤ k21 + (w.b - k22)),
      d ⟨k21, k22, k11, h1, h2, h3⟩ = d ⟨k21, k22, 0, h1, h2, Nat.zero_le _⟩ := by
    intro k21 k22 k11; induction k11 with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro h1 h2 h3; have h3' : n ≤ k21 + (w.b - k22) := by omega
      rw [← hstep 1 0 ⟨k21, k22, n, h1, h2, h3'⟩ ⟨k21, k22, n + 1, h1, h2, h3⟩
        (by simp [gtMat_def]), ih h1 h2 h3']
  have hk21 : ∀ (k21 k22 : ℕ) (h1 : k21 ≤ w.a) (h2 : k22 ≤ w.b),
      d ⟨k21, k22, 0, h1, h2, Nat.zero_le _⟩ = d ⟨0, k22, 0, Nat.zero_le _, h2, Nat.zero_le _⟩ := by
    intro k21 k22; induction k21 with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro h1 h2; have h1' : n ≤ w.a := by omega
      let Λ : Sl3GTPattern w := ⟨n, k22, 0, h1', h2, Nat.zero_le _⟩
      let Λ' : Sl3GTPattern w := ⟨n + 1, k22, 0, h1, h2, Nat.zero_le _⟩
      have hg : gtMat w 1 2 Λ' Λ ≠ 0 := by
        simp only [gtMat_def, Λ, Λ', ← cast_d31_21]
        have : 0 < Λ.d31_21 := by simp [Λ, d31_21_eq]; omega
        exact div_ne_zero (Nat.cast_ne_zero.mpr this.ne') (denom_pos Λ).ne'
      rw [hstep 1 2 Λ' Λ hg, ih h1' h2]
  have hk22 : ∀ (k22 : ℕ) (h2 : k22 ≤ w.b),
      d ⟨0, k22, 0, Nat.zero_le _, h2, Nat.zero_le _⟩ =
        d ⟨0, 0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ := by
    intro k22; induction k22 with
    | zero => intro _; rfl
    | succ n ih =>
      intro h2; have h2' : n ≤ w.b := by omega
      have h1le : 1 ≤ 0 + (w.b - n) := by omega
      let Λ : Sl3GTPattern w := ⟨0, n, 1, Nat.zero_le _, h2', h1le⟩
      let Λ' : Sl3GTPattern w := ⟨0, n + 1, 0, Nat.zero_le _, h2, Nat.zero_le _⟩
      have hg : gtMat w 1 2 Λ' Λ ≠ 0 := by
        rw [gtMat_12_b (by simp [Λ, Λ']), ← cast_a_d32]
        exact div_ne_zero (by positivity) (denom_pos Λ).ne'
      rw [hstep 1 2 Λ' Λ hg, hk11 0 n 1 _ h2' h1le, ih h2']
  refine ⟨d ⟨0, 0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, ?_⟩
  rw [hMd]; ext Λ' Λ
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · subst h; rcases Λ' with ⟨k21, k22, k11, h1, h2, h3⟩; rw [hk11, hk21, hk22, mul_one]
  · simp

private theorem uC2_comm_gtMat (w : Sl3Weight) (a b : Fin 3) :
    gtUsl3Rep w (uC2 ℝ) * gtMat w a b = gtMat w a b * gtUsl3Rep w (uC2 ℝ) := by
  simp only [uC2_def, map_sum, map_mul, gtUsl3Rep_uE]; refine sub_eq_zero.mp ?_
  calc _ = ∑ i : Fin 3, ∑ j : Fin 3,
            (gtMat w i j * (gtMat w j i * gtMat w a b - gtMat w a b * gtMat w j i) +
              (gtMat w i j * gtMat w a b - gtMat w a b * gtMat w i j) * gtMat w j i) := by
          simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by noncomm_ring
    _ = 0 := by
          simp_rw [gtMat_comm]; simp only [mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
            Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; abel
private theorem uC3_comm_gtMat (w : Sl3Weight) (a b : Fin 3) :
    gtUsl3Rep w (uC3 ℝ) * gtMat w a b = gtMat w a b * gtUsl3Rep w (uC3 ℝ) := by
  simp only [uC3_def, map_sum, map_mul, gtUsl3Rep_uE]; refine sub_eq_zero.mp ?_
  calc _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            (gtMat w i j * gtMat w j k * (gtMat w k i * gtMat w a b - gtMat w a b * gtMat w k i) +
            gtMat w i j * (gtMat w j k * gtMat w a b - gtMat w a b * gtMat w j k) * gtMat w k i +
            (gtMat w i j * gtMat w a b -
              gtMat w a b * gtMat w i j) * gtMat w j k * gtMat w k i) := by
            simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by noncomm_ring
    _ = 0 := by
            simp_rw [gtMat_comm]; simp only [mul_sub, sub_mul, mul_ite, mul_zero, ite_mul, zero_mul,
              Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
              Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; abel
private theorem gtMat_mv_diag (w : Sl3Weight) (i : Fin 3) :
    (gtMat w i i).mulVec (Pi.single (Sl3GTPattern.highest w) (1 : ℝ)) =
      (![w.l31, w.l32, w.l33] i) • Pi.single (Sl3GTPattern.highest w) (1 : ℝ) := by
  ext Λ'; simp [Matrix.mulVec, dotProduct, gtMat_diag_highest, Pi.single_apply]
private theorem gtMat_mv_upper (w : Sl3Weight) {i j : Fin 3} (hij : i < j) :
    (gtMat w i j).mulVec (Pi.single (Sl3GTPattern.highest w) (1 : ℝ)) = 0 := by
  ext Λ'; simp [Matrix.mulVec, dotProduct, gtMat_upper_highest w hij, Pi.single_apply]
private theorem gtMat_mv_pair (w : Sl3Weight) {i j : Fin 3} (hij : i < j) :
    (gtMat w i j * gtMat w j i).mulVec (Pi.single (Sl3GTPattern.highest w) (1 : ℝ)) =
      (![w.l31, w.l32, w.l33] i - ![w.l31, w.l32, w.l33] j) •
        Pi.single (Sl3GTPattern.highest w) (1 : ℝ) := by
  have hcomm := gtMat_comm w i j j i; simp only [↓reduceIte] at hcomm
  rw [show gtMat w i j * gtMat w j i = gtMat w j i * gtMat w i j + (gtMat w i i - gtMat w j j) by
      rw [sub_eq_iff_eq_add.mp hcomm, add_comm],
    Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    gtMat_mv_upper w hij, Matrix.mulVec_zero, zero_add, gtMat_mv_diag, gtMat_mv_diag, sub_smul]
/-- Quadratic Casimir eigenvalue in the GT representation (eq. `Casimir-spec`). -/
theorem gtUsl3Rep_uC2 (w : Sl3Weight) :
    gtUsl3Rep w (uC2 ℝ) =
      (2 * (w.l31 ^ 2 + w.l31 * w.l32 + w.l32 ^ 2 + 2 * w.l31 + w.l32)) •
        (1 : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) := by
  obtain ⟨c, hc⟩ := schur_gtRep (uC2_comm_gtMat w)
  set v : Sl3GTPattern w → ℝ := Pi.single (Sl3GTPattern.highest w) 1
  have hdiag : ∀ i : Fin 3, (gtMat w i i * gtMat w i i).mulVec v =
      (![w.l31, w.l32, w.l33] i ^ 2) • v := fun i => by
    rw [← Matrix.mulVec_mulVec, gtMat_mv_diag, Matrix.mulVec_smul, gtMat_mv_diag, smul_smul, sq]
  have hpair : ∀ {i j : Fin 3}, i < j → (gtMat w i j * gtMat w j i).mulVec v =
      (![w.l31, w.l32, w.l33] i - ![w.l31, w.l32, w.l33] j) • v := fun h => gtMat_mv_pair w h
  have hu : ∀ i j : Fin 3, j < i → (gtMat w i j * gtMat w j i).mulVec v = 0 := fun i j hji => by
    rw [← Matrix.mulVec_mulVec, gtMat_mv_upper w hji, Matrix.mulVec_zero]
  have hC2v : (gtUsl3Rep w (uC2 ℝ)).mulVec v =
      (2 * (w.l31 ^ 2 + w.l31 * w.l32 + w.l32 ^ 2 + 2 * w.l31 + w.l32)) • v := by
    rw [uC2_def]; simp only [map_sum, map_mul, gtUsl3Rep_uE]
    simp only [Fin.sum_univ_three, Matrix.add_mulVec]
    rw [hdiag 0, hdiag 1, hdiag 2, hpair (by decide : (0 : Fin 3) < 1),
      hpair (by decide : (0 : Fin 3) < 2), hpair (by decide : (1 : Fin 3) < 2),
      hu 1 0 (by decide), hu 2 0 (by decide), hu 2 1 (by decide)]
    simp only [add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ← add_smul]
    congr 1; simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
  have h1 := congrFun hC2v (Sl3GTPattern.highest w); rw [hc] at h1
  rw [hc, show c = 2 * (w.l31 ^ 2 + w.l31 * w.l32 + w.l32 ^ 2 + 2 * w.l31 + w.l32) by
    simpa [v, Matrix.smul_mulVec] using h1]
/-- Cubic Casimir eigenvalue in the GT representation (eq. `Casimir-spec`). -/
theorem gtUsl3Rep_uC3 (w : Sl3Weight) :
    gtUsl3Rep w (uC3 ℝ) =
      (3 * w.l31 * (1 - w.l32) * (2 + w.l31 + w.l32)) •
        (1 : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) := by
  obtain ⟨c, hc⟩ := schur_gtRep (uC3_comm_gtMat w)
  set v : Sl3GTPattern w → ℝ := Pi.single (Sl3GTPattern.highest w) 1
  have hdiag := gtMat_mv_diag w
  have hup : ∀ {i j : Fin 3}, i < j → (gtMat w i j).mulVec v = 0 := fun h => gtMat_mv_upper w h
  have hpair : ∀ {i j : Fin 3}, i < j → (gtMat w i j * gtMat w j i).mulVec v =
      (![w.l31, w.l32, w.l33] i - ![w.l31, w.l32, w.l33] j) • v := fun h => gtMat_mv_pair w h
  have hlt : ∀ i j k : Fin 3, k < i → (gtMat w i j * gtMat w j k * gtMat w k i).mulVec v = 0 :=
    fun i j k hki => by rw [← Matrix.mulVec_mulVec, hup hki, Matrix.mulVec_zero]
  have hsame : ∀ i j : Fin 3, (gtMat w i j * gtMat w j i * gtMat w i i).mulVec v =
      if j < i then 0 else if j = i then (![w.l31, w.l32, w.l33] i ^ 3) • v
      else (![w.l31, w.l32, w.l33] i *
        (![w.l31, w.l32, w.l33] i - ![w.l31, w.l32, w.l33] j)) • v := by
    intro i j; rw [← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]; split_ifs with h1 h2
    · rw [← Matrix.mulVec_mulVec, hup h1, Matrix.mulVec_zero, smul_zero]
    · subst h2; rw [← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul, hdiag, smul_smul, smul_smul]
      congr 1; ring
    · rw [hpair (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)), smul_smul]
  have hmid : ∀ {i k : Fin 3}, i < k → (gtMat w i k * gtMat w k k * gtMat w k i).mulVec v =
      ((![w.l31, w.l32, w.l33] k + 1) *
        (![w.l31, w.l32, w.l33] i - ![w.l31, w.l32, w.l33] k)) • v := by
    intro i k hik; have hc1 := gtMat_comm w k k k i
    simp only [↓reduceIte, hik.ne', sub_zero] at hc1
    have hkk : gtMat w k k * gtMat w k i = gtMat w k i * gtMat w k k + gtMat w k i := by
      rw [sub_eq_iff_eq_add.mp hc1, add_comm]
    rw [mul_assoc, hkk, mul_add, Matrix.add_mulVec, ← mul_assoc, ← Matrix.mulVec_mulVec,
      hdiag, Matrix.mulVec_smul, hpair hik, smul_smul, ← add_smul]; congr 1; ring
  have hleft : ∀ {i k : Fin 3}, i < k → (gtMat w i i * gtMat w i k * gtMat w k i).mulVec v =
      (![w.l31, w.l32, w.l33] i * (![w.l31, w.l32, w.l33] i - ![w.l31, w.l32, w.l33] k)) • v := by
    intro i k hik; rw [mul_assoc, ← Matrix.mulVec_mulVec, hpair hik, Matrix.mulVec_smul, hdiag,
      smul_smul]; congr 1; ring
  have h021 : (gtMat w 0 2 * gtMat w 2 1 * gtMat w 1 0).mulVec v = (w.l31 - w.l32) • v := by
    have hc1 := gtMat_comm w 0 2 2 1; have hc2 := gtMat_comm w 0 2 1 0
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub] at hc1 hc2
    rw [show gtMat w 0 2 * gtMat w 2 1 = gtMat w 2 1 * gtMat w 0 2 + gtMat w 0 1 by
        rw [sub_eq_iff_eq_add.mp hc1, add_comm],
      add_mul, Matrix.add_mulVec, mul_assoc,
      show gtMat w 0 2 * gtMat w 1 0 = gtMat w 1 0 * gtMat w 0 2 - gtMat w 1 2 by
        rw [sub_eq_iff_eq_add.mp hc2]; abel,
      mul_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hup (by decide : (0 : Fin 3) < 2), Matrix.mulVec_zero, Matrix.mulVec_zero,
      ← Matrix.mulVec_mulVec, hup (by decide : (1 : Fin 3) < 2), Matrix.mulVec_zero,
      sub_zero, zero_add]
    exact hpair (by decide : (0 : Fin 3) < 1)
  have h012 : (gtMat w 0 1 * gtMat w 1 2 * gtMat w 2 0).mulVec v = (w.l31 - w.l32) • v := by
    have hc1 := gtMat_comm w 1 2 2 0; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
      sub_zero] at hc1
    rw [mul_assoc, show gtMat w 1 2 * gtMat w 2 0 = gtMat w 2 0 * gtMat w 1 2 + gtMat w 1 0 by
      rw [sub_eq_iff_eq_add.mp hc1, add_comm], mul_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hup (by decide : (1 : Fin 3) < 2), Matrix.mulVec_zero,
      Matrix.mulVec_zero, zero_add]
    exact hpair (by decide : (0 : Fin 3) < 1)
  have h102 : (gtMat w 1 0 * gtMat w 0 2 * gtMat w 2 1).mulVec v = 0 := by
    have hc1 := gtMat_comm w 0 2 2 1; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
      sub_zero] at hc1
    rw [mul_assoc, show gtMat w 0 2 * gtMat w 2 1 = gtMat w 2 1 * gtMat w 0 2 + gtMat w 0 1 by
      rw [sub_eq_iff_eq_add.mp hc1, add_comm], mul_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hup (by decide : (0 : Fin 3) < 2), Matrix.mulVec_zero,
      Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hup (by decide : (0 : Fin 3) < 1),
      Matrix.mulVec_zero, add_zero]
  have hC3v : (gtUsl3Rep w (uC3 ℝ)).mulVec v =
      (3 * w.l31 * (1 - w.l32) * (2 + w.l31 + w.l32)) • v := by
    rw [uC3_def]; simp only [map_sum, map_mul, gtUsl3Rep_uE]
    simp only [Fin.sum_univ_three, Matrix.add_mulVec]
    rw [hsame 0 0, hsame 0 1, hsame 0 2, hsame 1 0, hsame 1 1, hsame 1 2, hsame 2 0, hsame 2 1,
      hsame 2 2, hlt 1 0 0 (by decide), hlt 1 1 0 (by decide), hlt 1 2 0 (by decide),
      hlt 2 0 0 (by decide), hlt 2 1 0 (by decide), hlt 2 2 0 (by decide), hlt 2 0 1 (by decide),
      hlt 2 1 1 (by decide), hlt 2 2 1 (by decide), hleft (by decide : (0 : Fin 3) < 1),
      hmid (by decide : (0 : Fin 3) < 1), h021, hleft (by decide : (0 : Fin 3) < 2), h012,
      hmid (by decide : (0 : Fin 3) < 2), h102, hleft (by decide : (1 : Fin 3) < 2),
      hmid (by decide : (1 : Fin 3) < 2)]
    simp only [Fin.isValue, Fin.reduceLT, Fin.reduceEq, ↓reduceIte, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ← add_smul]
    congr 1; simp only [Sl3Weight.l31_def, Sl3Weight.l32_def, Sl3Weight.l33_def]; push_cast; ring
  have h1 := congrFun hC3v (Sl3GTPattern.highest w); rw [hc] at h1
  rw [hc, show c = 3 * w.l31 * (1 - w.l32) * (2 + w.l31 + w.l32) by
    simpa [v, Matrix.smul_mulVec] using h1]

/-! ### Canonical Bijection with `TauCeti.GTPattern 3` -/

private theorem equivOne_symm_entry (x : ℤ) : TauCeti.GTPattern.equivOne.symm ![x] 0 1 = x := by
  have h := TauCeti.GTPattern.equivOne.apply_symm_apply ![x]
  rw [TauCeti.GTPattern.equivOne_apply] at h
  simpa [TauCeti.GTPattern.topRow_apply] using congrFun h 0

/-- Canonical bijection between `Sl3GTPattern w` and `TauCeti.GTPattern 3` with top row
`(a + b, b, 0)`. -/
def sl3GTPatternEquivTauCeti (w : Sl3Weight) :
    Sl3GTPattern w ≃ { P : TauCeti.GTPattern 3 // P.topRow = ![(w.a + w.b : ℤ), (w.b : ℤ), 0] } :=
  { toFun := fun Λ =>
      let p1 := TauCeti.GTPattern.equivOne.symm ![(Λ.k22 + Λ.k11 : ℤ)]
      have h12 : TauCeti.Interlaces ![(w.b + Λ.k21 : ℤ), (Λ.k22 : ℤ)] p1.topRow := by
        rw [TauCeti.interlaces_iff]; intro i; fin_cases i; have := Λ.hk11; have := Λ.hk22
        simp [p1, TauCeti.GTPattern.topRow_apply, equivOne_symm_entry]; omega
      let p2 := p1.extend ![(w.b + Λ.k21 : ℤ), (Λ.k22 : ℤ)] h12
      have h23 : TauCeti.Interlaces ![(w.a + w.b : ℤ), (w.b : ℤ), 0] p2.topRow := by
        rw [TauCeti.interlaces_iff, TauCeti.GTPattern.topRow_extend]
        intro i; fin_cases i <;> (have := Λ.hk21; have := Λ.hk22; simp; omega)
      ⟨p2.extend ![(w.a + w.b : ℤ), (w.b : ℤ), 0] h23, TauCeti.GTPattern.topRow_extend _ _ _⟩
    invFun := fun ⟨P, hP⟩ =>
      have ht0 : P 0 3 = (w.a + w.b : ℤ) := by
        simpa [TauCeti.GTPattern.topRow_apply] using congrFun hP 0
      have ht1 : P 1 3 = (w.b : ℤ) := by simpa [TauCeti.GTPattern.topRow_apply] using congrFun hP 1
      have ht2 : P 2 3 = 0 := by simpa [TauCeti.GTPattern.topRow_apply] using congrFun hP 2
      have h02_hi : P 0 2 ≤ P 0 3 := P.entry_le_entry_succ_row (by omega) (by omega)
      have h02_lo : P 1 3 ≤ P 0 2 := P.entry_succ_succ_le_entry (by omega)
      have h12_hi : P 1 2 ≤ P 1 3 := P.entry_le_entry_succ_row (by omega) (by omega)
      have h12_lo : P 2 3 ≤ P 1 2 := P.entry_succ_succ_le_entry (by omega)
      have h01_hi : P 0 1 ≤ P 0 2 := P.entry_le_entry_succ_row (by omega) (by omega)
      have h01_lo : P 1 2 ≤ P 0 1 := P.entry_succ_succ_le_entry (by omega)
      ⟨(P 0 2 - w.b).toNat, (P 1 2).toNat, (P 0 1 - P 1 2).toNat, by omega, by omega, by omega⟩
    left_inv := fun Λ => by
      ext <;> simp [TauCeti.GTPattern.extend_apply_of_ne, TauCeti.GTPattern.extend_apply_top,
        equivOne_symm_entry]
    right_inv := fun ⟨P, hP⟩ => by
      apply Subtype.ext; apply TauCeti.GTPattern.ext; intro i j
      have ht0 : P 0 3 = (w.a + w.b : ℤ) := by
        simpa [TauCeti.GTPattern.topRow_apply] using congrFun hP 0
      have ht1 : P 1 3 = (w.b : ℤ) := by simpa [TauCeti.GTPattern.topRow_apply] using congrFun hP 1
      have ht2 : P 2 3 = 0 := by simpa [TauCeti.GTPattern.topRow_apply] using congrFun hP 2
      have h02_lo : P 1 3 ≤ P 0 2 := P.entry_succ_succ_le_entry (i := 0) (j := 2) (by omega)
      have h12_lo : P 2 3 ≤ P 1 2 := P.entry_succ_succ_le_entry (i := 1) (j := 2) (by omega)
      have h01_lo : P 1 2 ≤ P 0 1 := P.entry_succ_succ_le_entry (i := 0) (j := 1) (by omega)
      by_cases hzero : 3 < j ∨ j ≤ i
      · rw [TauCeti.GTPattern.entry_eq_zero _ hzero, P.entry_eq_zero hzero]
      · rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
        · have hi : i = 0 := by omega
          subst hi; simp [TauCeti.GTPattern.extend_apply_of_ne, equivOne_symm_entry]; omega
        · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [TauCeti.GTPattern.extend_apply_of_ne,
              TauCeti.GTPattern.extend_apply_top] <;> omega
        · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [TauCeti.GTPattern.extend_apply_top, ht0, ht1, ht2] }

/-! ### `SO(3)` Inner Automorphisms and Change-of-Basis Theory (Section 3) -/
private theorem so3_mul_transpose (R : SO3) : R.1 * R.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
private theorem so3_transpose_mul (R : SO3) : R.1ᵀ * R.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
/-- Conjugation automorphism `X ↦ R X Rᵀ` on `sl₃(ℝ)` for `R ∈ SO(3)`. -/
def conjSO3 (R : SO3) : Sl3 ℝ →ₗ⁅ℝ⁆ Sl3 ℝ :=
  { toFun := fun X => ⟨R.1 * X.1 * R.1ᵀ, by
      change Matrix.trace (R.1 * X.1 * R.1ᵀ) = 0
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, so3_transpose_mul, Matrix.one_mul]; exact X.2⟩
    map_add' := fun X Y => by apply Subtype.ext; simp [mul_add, add_mul]
    map_smul' := fun r X => by apply Subtype.ext; simp
    map_lie' := fun {X Y} => by
      apply Subtype.ext
      change R.1 * (X.1 * Y.1 - Y.1 * X.1) * R.1ᵀ =
        (R.1 * X.1 * R.1ᵀ) * (R.1 * Y.1 * R.1ᵀ) - (R.1 * Y.1 * R.1ᵀ) * (R.1 * X.1 * R.1ᵀ)
      have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
          (R.1 * A * R.1ᵀ) * (R.1 * B * R.1ᵀ) = R.1 * (A * B) * R.1ᵀ := fun A B => by
        calc _ = R.1 * A * (R.1ᵀ * R.1) * B * R.1ᵀ := by simp [Matrix.mul_assoc]
          _ = R.1 * (A * B) * R.1ᵀ := by rw [so3_transpose_mul]; simp [Matrix.mul_assoc]
      rw [hmul, hmul, mul_sub, sub_mul] }
theorem conjSO3_sl3E (R : SO3) (i j : Fin 3) :
    conjSO3 R (sl3E ℝ i j) = ∑ k : Fin 3, ∑ l : Fin 3, (R.1 k i * R.1 l j) • sl3E ℝ k l := by
  apply Subtype.ext
  have hsum : (∑ k : Fin 3, ∑ l : Fin 3, (R.1 k i * R.1 l j) • sl3E ℝ k l).1 =
      ∑ k : Fin 3, ∑ l : Fin 3, (R.1 k i * R.1 l j) • (sl3E ℝ k l).1 := by
    simp only [Submodule.coe_sum (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ).toSubmodule]; rfl
  rw [hsum]; ext a b
  have htr : ∑ k : Fin 3, R.1 k i * R.1 k j = if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (so3_transpose_mul R) i) j
  have hrr : (R.1 * R.1ᵀ) a b = if a = b then 1 else 0 := by
    simpa [Matrix.one_apply] using congrFun (congrFun (so3_mul_transpose R) a) b
  have hs : (R.1 * Matrix.single i j (1 : ℝ) * R.1ᵀ) a b = R.1 a i * R.1 b j := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]
  have hL : (conjSO3 R (sl3E ℝ i j)).1 a b =
      R.1 a i * R.1 b j - if i = j then (3 : ℝ)⁻¹ * (if a = b then 1 else 0) else 0 := by
    change (R.1 * (sl3E ℝ i j).1 * R.1ᵀ) a b = _; rw [sl3E_val_eq]; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hrr, hs]
    · simp [hij, hs]
  have hR : (∑ k : Fin 3, ∑ l : Fin 3, (R.1 k i * R.1 l j) • (sl3E ℝ k l).1) a b =
      R.1 a i * R.1 b j - if a = b then (3 : ℝ)⁻¹ * (if i = j then 1 else 0) else 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sl3E_val_eq,
      Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]; congr 1
    · fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, Matrix.single_apply]
    · have hinner : ∀ k l : Fin 3,
          (if k = l then (3 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) else 0) a b =
            if k = l ∧ a = b then (3 : ℝ)⁻¹ else 0 := fun k l => by split_ifs <;> simp_all
      simp_rw [hinner]; by_cases hab : a = b
      · simp only [hab, and_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ← Finset.sum_mul, htr]; split_ifs <;> ring
      · simp [hab]
  rw [hL, hR]; split_ifs <;> ring
theorem conjSO3_mul (R R' : SO3) : conjSO3 (R * R') = (conjSO3 R).comp (conjSO3 R') := by
  refine LieHom.ext fun X => Subtype.ext ?_
  change (R.1 * R'.1) * X.1 * (R.1 * R'.1)ᵀ = R.1 * (R'.1 * X.1 * R'.1ᵀ) * R.1ᵀ
  simp [Matrix.transpose_mul, Matrix.mul_assoc]
/-- Inner automorphism `Ψ_R : U(sl₃) →ₐ[ℝ] U(sl₃)` associated to `R ∈ SO(3)`. -/
def psiR (R : SO3) : Usl3 ℝ →ₐ[ℝ] Usl3 ℝ :=
  UniversalEnvelopingAlgebra.lift ℝ ((UniversalEnvelopingAlgebra.ι ℝ).comp (conjSO3 R))
/-- Explicit action of `Ψ_R` on generators: `Ψ_R(e_{ij}) = ∑_{k,l} R_{ki} R_{lj} e_{kl}`. -/
theorem psiR_uE (R : SO3) (i j : Fin 3) :
    psiR R (uE ℝ i j) = ∑ k : Fin 3, ∑ l : Fin 3, (R.1 k i * R.1 l j) • uE ℝ k l := by
  rw [psiR, uE_def, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, conjSO3_sl3E]
  simp only [map_sum, map_smul, uE_def]
/-- Composition law `Ψ_{R R'} = Ψ_R ∘ Ψ_{R'}`. -/
theorem psiR_mul (R R' : SO3) : psiR (R * R') = (psiR R).comp (psiR R') := by
  apply UniversalEnvelopingAlgebra.hom_ext; ext X; simp [psiR, conjSO3_mul]
/-- The GT representation intertwines `Ψ_R(e_{ij})` with `psiGtMat w R i j`. -/
theorem gtUsl3Rep_psiR_uE (w : Sl3Weight) (R : SO3) (i j : Fin 3) :
    gtUsl3Rep w (psiR R (uE ℝ i j)) = psiGtMat w R i j := by
  rw [psiR_uE, psiGtMat_def]; simp only [map_sum, map_smul, gtUsl3Rep_uE]
/-- Conjugation identity `R^y_θ = T R^z_θ T⁻¹` in `SO(3)`. -/
theorem rotY_eq_conj_rotZ (θ : ℝ) : rotY θ = rotT * rotZ θ * rotT⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [rotY_val, rotZ_val, rotT_val, rotYMat_def, rotZMat_def,
    rotTMat_def, Matrix.mul_apply, Fin.sum_univ_three]
/-- Full Euler decomposition `S = R^z_χ T R^z_θ T⁻¹ R^z_φ`. -/
theorem eulerRot_eq_decomp (χ θ φ : ℝ) :
    eulerRot χ θ φ = rotZ χ * rotT * rotZ θ * rotT⁻¹ * rotZ φ := by
  rw [eulerRot_def, rotY_eq_conj_rotZ]; simp [mul_assoc]
@[simp] theorem psiGtMat_one (w : Sl3Weight) (i j : Fin 3) : psiGtMat w 1 i j = gtMat w i j := by
  rw [psiGtMat_def]; simp only [Submonoid.coe_one,
    Matrix.one_apply]; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem weightedStar_psiGtMat (w : Sl3Weight) (R : SO3) (i j : Fin 3) :
    weightedStar w (psiGtMat w R i j) = psiGtMat w R j i := by
  rw [psiGtMat_def, psiGtMat_def, weightedStar_sum]
  simp_rw [weightedStar_sum, weightedStar_smul, weightedStar_gtMat]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
/-- Weighted orthogonality is equivalent to `M⋆ M = 1`. -/
theorem isWeightedOrthogonal_iff_weightedStar_mul (w : Sl3Weight)
    (M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ) :
    IsWeightedOrthogonal w M ↔ weightedStar w M * M = 1 := by
  rw [isWeightedOrthogonal_iff]
  have hsum : ∀ Λ Λ'' : Sl3GTPattern w, (weightedStar w M * M) Λ Λ'' =
      (∑ Λ' : Sl3GTPattern w, gtNormSq w Λ' * M Λ' Λ * M Λ' Λ'') / gtNormSq w Λ := fun Λ Λ'' => by
    simp only [Matrix.mul_apply, weightedStar_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun Λ' _ => by ring
  constructor
  · intro h; ext Λ Λ''; rw [hsum, h Λ Λ'', Matrix.one_apply]
    split_ifs; · exact div_self (gtNormSq_pos w Λ).ne'
    · exact zero_div _
  · intro h Λ Λ''
    have he := congrFun (congrFun h Λ) Λ''; rw [hsum, Matrix.one_apply] at he
    have hpos := (gtNormSq_pos w Λ).ne'
    split_ifs at he ⊢; · exact (div_eq_one_iff_eq hpos).mp he
    · exact (div_eq_zero_iff.mp he).resolve_right hpos
/-- Change-of-basis matrices intertwine the full `U(sl₃)` action under `Ψ_R`. -/
theorem isChangeOfBasis_gtUsl3Rep {w : Sl3Weight} {R : SO3}
    {M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ}
    (hM : IsChangeOfBasis w R M) (u : Usl3 ℝ) :
    M * gtUsl3Rep w (psiR R u) = gtUsl3Rep w u * M := by
  have hM' := (isChangeOfBasis_iff w R M).mp hM
  refine TauCeti.UniversalEnvelopingAlgebra.induction_ι (R := ℝ) (L := Sl3 ℝ) ?_ ?_ ?_ ?_ u
  · intro x; rw [sl3_eq_sum_sl3E ℝ x]
    simp only [map_sum, map_smul, ← uE_def, gtUsl3Rep_psiR_uE, gtUsl3Rep_uE,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM' i j]
  · intro r; simp [Algebra.algebraMap_eq_smul_one]
  · intro a b ha hb; simp only [map_add, mul_add, add_mul, ha, hb]
  · intro a b ha hb; rw [map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
/-- Composition of change-of-basis matrices: `R₁ * R₂` corresponds to `M₂ * M₁`. -/
theorem isChangeOfBasis_mul {w : Sl3Weight} {R₁ R₂ : SO3}
    {M₁ M₂ : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ}
    (h₁ : IsChangeOfBasis w R₁ M₁) (h₂ : IsChangeOfBasis w R₂ M₂) :
    IsChangeOfBasis w (R₁ * R₂) (M₂ * M₁) := by
  rw [isChangeOfBasis_iff]; intro i j
  rw [← gtUsl3Rep_psiR_uE, psiR_mul, AlgHom.comp_apply, Matrix.mul_assoc,
    isChangeOfBasis_gtUsl3Rep h₁, ← Matrix.mul_assoc, gtUsl3Rep_psiR_uE,
    (isChangeOfBasis_iff w R₂ M₂).mp h₂ i j, Matrix.mul_assoc]
/-- Weighted adjoint gives the change-of-basis matrix for the inverse rotation `R⁻¹`. -/
theorem isChangeOfBasis_weightedStar {w : Sl3Weight} {R : SO3}
    {M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ} (hM : IsChangeOfBasis w R M) :
    IsChangeOfBasis w R⁻¹ (weightedStar w M) := by
  have hstar : ∀ k l : Fin 3, weightedStar w M * gtMat w k l =
      psiGtMat w R k l * weightedStar w M := fun k l => by
    have h := congrArg (weightedStar w) ((isChangeOfBasis_iff w R M).mp hM l k)
    simpa only [weightedStar_mul, weightedStar_psiGtMat, weightedStar_gtMat] using h.symm
  rw [isChangeOfBasis_iff]; intro i j; rw [psiGtMat_def, Finset.mul_sum]
  simp_rw [Finset.mul_sum, mul_smul_comm, hstar, ← smul_mul_assoc, ← Finset.sum_mul]
  have h1 : (∑ k : Fin 3, ∑ l : Fin 3, ((R⁻¹).1 k i * (R⁻¹).1 l j) • psiGtMat w R k l) =
      gtUsl3Rep w (psiR R (psiR R⁻¹ (uE ℝ i j))) := by
    rw [psiR_uE, map_sum, map_sum]; simp only [map_sum, map_smul, gtUsl3Rep_psiR_uE]
  rw [h1, ← AlgHom.comp_apply (psiR R) (psiR R⁻¹), ← psiR_mul, mul_inv_cancel,
    gtUsl3Rep_psiR_uE, psiGtMat_one]
/-- Schur orthogonality criterion: a change-of-basis matrix `M` is weighted orthogonal if a single
column `Λ₀` has unit weighted norm. -/
theorem isWeightedOrthogonal_of_isChangeOfBasis_of_col {w : Sl3Weight} {R : SO3}
    {M : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ} (hM : IsChangeOfBasis w R M)
    (Λ₀ : Sl3GTPattern w)
    (hcol : ∑ Λ' : Sl3GTPattern w, gtNormSq w Λ' * M Λ' Λ₀ * M Λ' Λ₀ = gtNormSq w Λ₀) :
    IsWeightedOrthogonal w M := by
  have h1 : IsChangeOfBasis w (R * R⁻¹) (weightedStar w M * M) :=
    isChangeOfBasis_mul hM (isChangeOfBasis_weightedStar hM)
  rw [mul_inv_cancel] at h1
  obtain ⟨c, hc⟩ := schur_gtRep fun i j => by
    simpa [psiGtMat_one] using (isChangeOfBasis_iff w 1 _).mp h1 i j
  have hc1 : c = 1 := by
    have he := congrFun (congrFun hc Λ₀) Λ₀
    simp only [Matrix.mul_apply, weightedStar_def, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at he
    have hsum : (∑ Λ' : Sl3GTPattern w, gtNormSq w Λ' / gtNormSq w Λ₀ * M Λ' Λ₀ * M Λ' Λ₀) =
        (∑ Λ' : Sl3GTPattern w, gtNormSq w Λ' * M Λ' Λ₀ * M Λ' Λ₀) / gtNormSq w Λ₀ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun Λ' _ => by ring
    rw [hsum, hcol, div_self (gtNormSq_pos w Λ₀).ne'] at he; exact he.symm
  rw [isWeightedOrthogonal_iff_weightedStar_mul, hc, hc1, one_smul]
/-- Uniqueness up to sign: any two weighted-orthogonal change-of-basis matrices for `R ∈ SO(3)`
agree up to a global sign. -/
theorem isChangeOfBasis_eq_or_neg {w : Sl3Weight} {R : SO3}
    {M₁ M₂ : Matrix (Sl3GTPattern w) (Sl3GTPattern w) ℝ}
    (hM₁ : IsChangeOfBasis w R M₁) (hO₁ : IsWeightedOrthogonal w M₁)
    (hM₂ : IsChangeOfBasis w R M₂) (hO₂ : IsWeightedOrthogonal w M₂) :
    M₂ = M₁ ∨ M₂ = -M₁ := by
  have h1 : IsChangeOfBasis w (R * R⁻¹) (weightedStar w M₁ * M₂) :=
    isChangeOfBasis_mul hM₂ (isChangeOfBasis_weightedStar hM₁)
  rw [mul_inv_cancel] at h1
  obtain ⟨c, hc⟩ := schur_gtRep fun i j => by
    simpa [psiGtMat_one] using (isChangeOfBasis_iff w 1 _).mp h1 i j
  have hinv₁ := (isWeightedOrthogonal_iff_weightedStar_mul w M₁).mp hO₁
  have hinv₁' := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hinv₁
  have hM₂_eq : M₂ = c • M₁ := by
    calc M₂ = (M₁ * weightedStar w M₁) * M₂ := by rw [hinv₁', Matrix.one_mul]
      _ = M₁ * (weightedStar w M₁ * M₂) := by rw [Matrix.mul_assoc]
      _ = c • M₁ := by rw [hc, Matrix.mul_smul, Matrix.mul_one]
  have hinv₂ := (isWeightedOrthogonal_iff_weightedStar_mul w M₂).mp hO₂
  rw [hM₂_eq, weightedStar_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv₁] at hinv₂
  have hsq : c * c = 1 := by
    simpa using congrFun (congrFun hinv₂ (Sl3GTPattern.highest w)) (Sl3GTPattern.highest w)
  rcases mul_eq_zero.mp (show (c - 1) * (c + 1) = 0 by linarith) with h | h
  · left; rw [show c = 1 by linarith, one_smul] at hM₂_eq; exact hM₂_eq
  · right; rw [show c = -1 by linarith, neg_one_smul] at hM₂_eq; exact hM₂_eq
end
end
end Papers.arxiv_2308_12809
