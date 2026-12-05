module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v1), https://arxiv.org/abs/2304.03467v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03467.EvenBirational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Even Periodic Reduction: Extended Affine Weyl Representations and Theorem 1

This module formalizes Sections 3.1 and 3.2 and proves Theorem 1 of Nakazono
(`arXiv:2304.03467v1`, `main.tex`, lines 1032–1451), deriving the
higher-order $q$-Painlev\'e system $q\mathrm{P}^{(2N)}(A_6^{(1)})$ from birational representations
of $\widetilde{W}((A_1 \times A_1)^{(1)})$ (for $N = 1$) and
$\widetilde{W}((A_{2N-1} \rtimes A_1)^{(1)})$ (for all $N \ge 1$).

## Main declarations

- `Papers.arxiv_2304_03467.evenBiratS_isLiftable`,
  `Papers.arxiv_2304_03467.evenBiratPi_sq_conj_evenBiratS_last`:
  Coxeter and wrap-around extended affine Weyl relations for the birational generators.
- `Papers.arxiv_2304_03467.evenBiratRep`,
  `Papers.arxiv_2304_03467.evenBiratRepN1`:
  birational representations of $\widetilde{W}((A_{2N-1} \rtimes A_1)^{(1)})$ and
  $\widetilde{W}((A_1 \times A_1)^{(1)})$ on `RatFun K (EvenVar N)`.
- `Papers.arxiv_2304_03467.jnsA0`, `Papers.arxiv_2304_03467.jnsA1`,
  `Papers.arxiv_2304_03467.jnsB`, `Papers.arxiv_2304_03467.jnsQ`,
  `Papers.arxiv_2304_03467.jnsF0`, `Papers.arxiv_2304_03467.jnsF1`,
  `Papers.arxiv_2304_03467.jnsF2`:
  JNS2015 correspondence variables and their explicit Weyl actions.
- `Papers.arxiv_2304_03467.evenBiratRep_tGen_evenA`,
  `Papers.arxiv_2304_03467.evenBiratRep_tHat0_evenA`,
  `Papers.arxiv_2304_03467.evenBiratRep_tHat0_evenB`,
  `Papers.arxiv_2304_03467.evenBiratRep_tHat0_evenQ`,
  `Papers.arxiv_2304_03467.evenBiratRep_tHat0_evenF`:
  translation actions $T_1, \dots, T_{2N}$ and shift action $\hat{T}_0 = \pi^{-2N}$.
- `Papers.arxiv_2304_03467.theorem_symmetry_n_even`,
  `Papers.arxiv_2304_03467.theorem_symmetry_n_even_N1`:
  Main Theorem 1 deriving `IsQP2NA6Step`.

## Source correspondence

- `main.tex` (`arXiv:2304.03467v1`):
  - Theorem 1 (`\label{theorem:symmetry_n=even}`, lines 328–330): `theorem_symmetry_n_even`,
    `theorem_symmetry_n_even_N1`.
  - Section 3.1 (`\label{lemma:n=2_f_Weyl}`, JNS2015 Remark, `\eqref{eqn:T0_f_n=2}`,
    lines 1032–1230).
  - Section 3.2 (`\label{lemma:n=even_f_Weyl}`, lines 1235–1451).

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2304_03467

section CoxeterAndWeylRelations

private lemma evenSExp_succ_adj (N : ℕ) (hN2 : 2 ≤ N) (k : Fin (2 * N - 1))
    (hk : k.1 + 1 < 2 * N - 1) : evenSExp N ⟨k.1 + 1, by omega⟩ ⟨k.1 + 2, by omega⟩ = 1 := by
  have h1 : (k.1 + 1 + 1) % (2 * N) = k.1 + 2 := Nat.mod_eq_of_lt (by omega)
  have h2 : (k.1 + 2 + 1) % (2 * N) ≠ k.1 + 1 := by
    rw [evenModSucc_eq_ite (show k.1 + 2 < 2 * N by omega)]; split_ifs <;> omega
  simp [evenSExp_def, h1, h2]

private lemma evenSExp_zero_of_not_adj {N : ℕ} {k l : Fin (2 * N - 1)}
    (hkl : k ≠ l) (h1 : k.1 + 1 ≠ l.1) (h2 : l.1 + 1 ≠ k.1) :
    evenSExp N ⟨k.1 + 1, by omega⟩ ⟨l.1 + 1, by omega⟩ = 0 := by
  have := k.isLt; have := l.isLt; have hkv : k.1 ≠ l.1 := fun h ↦ hkl (Fin.ext h)
  have ha : (k.1 + 1 + 1) % (2 * N) ≠ l.1 + 1 := by
    rw [evenModSucc_eq_ite (show k.1 + 1 < 2 * N by omega)]; split_ifs <;> omega
  have hb : (l.1 + 1 + 1) % (2 * N) ≠ k.1 + 1 := by
    rw [evenModSucc_eq_ite (show l.1 + 1 < 2 * N by omega)]; split_ifs <;> omega
  simp [evenSExp_def, ha, hb]

private lemma evenBiratS_commute_of_not_adj (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    {k l : Fin (2 * N - 1)} (hkl : k ≠ l) (h1 : k.1 + 1 ≠ l.1) (h2 : l.1 + 1 ≠ k.1) :
    evenBiratS K N hN k * evenBiratS K N hN l = evenBiratS K N hN l * evenBiratS K N hN k := by
  have hkv : k.1 ≠ l.1 := fun h ↦ hkl (Fin.ext h)
  have hik_ne : (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨l.1 + 1, by omega⟩ := fun h ↦
    hkv (by have := congrArg Fin.val h; dsimp at this; omega)
  have hkl0 := evenSExp_zero_of_not_adj hkl h1 h2
  have hlk0 : evenSExp N ⟨l.1 + 1, by omega⟩ ⟨k.1 + 1, by omega⟩ = 0 := by
    rw [evenSExp_symm]; exact hkl0
  have hsk_al : evenBiratS K N hN k (evenA K N ⟨l.1 + 1, by omega⟩) =
      evenA K N ⟨l.1 + 1, by omega⟩ := by rw [evenBiratS_evenA]; simp [hik_ne.symm, hkl0]
  have hsl_ak : evenBiratS K N hN l (evenA K N ⟨k.1 + 1, by omega⟩) =
      evenA K N ⟨k.1 + 1, by omega⟩ := by rw [evenBiratS_evenA]; simp [hik_ne, hlk0]
  refine evenBirat_ext (fun j ↦ ?_) (by simp) (fun j ↦ ?_)
  · simp only [AlgEquiv.mul_apply]
    by_cases hjk : j = ⟨k.1 + 1, by omega⟩
    · rw [hjk, hsl_ak, evenBiratS_evenA]; simp [hsl_ak]
    · by_cases hjl : j = ⟨l.1 + 1, by omega⟩
      · rw [hjl, hsk_al, evenBiratS_evenA]; simp [hsk_al]
      · rw [evenBiratS_evenA, evenBiratS_evenA]
        simp only [hjk, hjl, ↓reduceIte, map_mul, map_pow, hsk_al, hsl_ak]
        rw [evenBiratS_evenA, evenBiratS_evenA]; simp only [hjk, hjl, ↓reduceIte]; ring
  · simp only [AlgEquiv.mul_apply]
    have hdisj : ∀ (u v : Fin (2 * N - 1)), u.1 ≠ v.1 → u.1 + 1 ≠ v.1 → v.1 + 1 ≠ u.1 →
        evenBiratS K N hN u (evenF K N ⟨v.1, by omega⟩) = evenF K N ⟨v.1, by omega⟩ ∧
        evenBiratS K N hN u (evenF K N ⟨v.1 + 1, by omega⟩) = evenF K N ⟨v.1 + 1, by omega⟩ := by
      intro u v huv ha hb; constructor <;> rw [evenBiratS_evenF]
      · simp [show (⟨v.1, by omega⟩ : Fin (2 * N)) ≠ ⟨u.1, by omega⟩ by intro h; simp at h; omega,
          show (⟨v.1, by omega⟩ : Fin (2 * N)) ≠ ⟨u.1 + 1, by omega⟩ by intro h; simp at h; omega]
      · simp [show (⟨v.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨u.1, by omega⟩ by
            intro h; simp at h; omega,
          show (⟨v.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨u.1 + 1, by omega⟩ by
            intro h; simp at h; omega]
    obtain ⟨hsk_fl0, hsk_fl1⟩ := hdisj k l hkv h1 h2
    obtain ⟨hsl_fk0, hsl_fk1⟩ := hdisj l k hkv.symm h2 h1
    by_cases hjk0 : j = ⟨k.1, by omega⟩
    · rw [hjk0, hsl_fk0, evenBiratS_evenF]; simp [hsl_fk0, hsl_fk1, hsl_ak]
    · by_cases hjk1 : j = ⟨k.1 + 1, by omega⟩
      · rw [hjk1, hsl_fk1, evenBiratS_evenF]
        simp [show (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1, by omega⟩ by intro h; simp at h,
          hsl_fk0, hsl_fk1, hsl_ak]
      · by_cases hjl0 : j = ⟨l.1, by omega⟩
        · rw [hjl0, hsk_fl0, evenBiratS_evenF]; simp [hsk_fl0, hsk_fl1, hsk_al]
        · by_cases hjl1 : j = ⟨l.1 + 1, by omega⟩
          · rw [hjl1, hsk_fl1, evenBiratS_evenF]
            simp [show (⟨l.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨l.1, by omega⟩ by intro h; simp at h,
              hsk_fl0, hsk_fl1, hsk_al]
          · rw [evenBiratS_evenF, evenBiratS_evenF]; simp only [hjk0, hjk1, hjl0, hjl1, ↓reduceIte]
            rw [evenBiratS_evenF, evenBiratS_evenF]; simp [hjk0, hjk1, hjl0, hjl1]

private lemma braid_s2s1_fst_alg {F : Type*} [Field F] (A B x y z : F) (hB : B - y * z ≠ 0) :
    x * (1 - (A * B) * x * (y * (1 - B * y * z) / (B - y * z))) /
        ((A * B) - x * (y * (1 - B * y * z) / (B - y * z))) =
      x * (B * (1 - A * x * y) - y * z * (1 - A * B ^ 2 * x * y)) /
        ((A * B ^ 2 - x * y) - B * y * z * (A - x * y)) := by
  have hden : A * B - x * (y * (1 - B * y * z) / (B - y * z)) =
      ((A * B ^ 2 - x * y) - B * y * z * (A - x * y)) / (B - y * z) := by
    rw [eq_div_iff hB, sub_mul, mul_assoc x, div_mul_cancel₀ _ hB]; ring
  have hnum : 1 - (A * B) * x * (y * (1 - B * y * z) / (B - y * z)) =
      (B * (1 - A * x * y) - y * z * (1 - A * B ^ 2 * x * y)) / (B - y * z) := by
    rw [eq_div_iff hB, sub_mul, mul_assoc (A * B * x), div_mul_cancel₀ _ hB]; ring
  rw [hnum, hden, ← mul_div_assoc, div_div_div_cancel_right₀ hB]

private lemma braid_s1s2_snd_alg {F : Type*} [Field F] (A B x y z : F) (hA : 1 - A * x * y ≠ 0) :
    z * ((A * B) - (y * (A - x * y) / (1 - A * x * y)) * z) /
        (1 - (A * B) * (y * (A - x * y) / (1 - A * x * y)) * z) =
      z * (A * (B - y * z) - x * y * (A ^ 2 * B - y * z)) /
        ((1 - A ^ 2 * B * y * z) - A * x * y * (1 - B * y * z)) := by
  have hden : 1 - (A * B) * (y * (A - x * y) / (1 - A * x * y)) * z =
      ((1 - A ^ 2 * B * y * z) - A * x * y * (1 - B * y * z)) / (1 - A * x * y) := by
    rw [eq_div_iff hA, sub_mul, mul_right_comm _ z, mul_assoc (A * B), div_mul_cancel₀ _ hA]; ring
  have hnum : (A * B) - (y * (A - x * y) / (1 - A * x * y)) * z =
      (A * (B - y * z) - x * y * (A ^ 2 * B - y * z)) / (1 - A * x * y) := by
    rw [eq_div_iff hA, sub_mul, mul_comm _ z, mul_assoc z, div_mul_cancel₀ _ hA]; ring
  rw [hnum, hden, ← mul_div_assoc, div_div_div_cancel_right₀ hA]

private lemma braid_s1_inv_fst_alg {F : Type*} [Field F] (A B x y z : F)
    (hA : A ≠ 0) (hAsub : A - x * y ≠ 0) (h1A : 1 - A * x * y ≠ 0) :
    let x' := x * (1 - A * x * y) / (A - x * y)
    let y' := y * (A - x * y) / (1 - A * x * y)
    x' * (A * B * (1 - A⁻¹ * x' * y') - y' * z * (1 - A⁻¹ * (A * B) ^ 2 * x' * y')) =
      x * (B * (1 - A * x * y) - y * z * (1 - A * B ^ 2 * x * y)) ∧
    (A⁻¹ * (A * B) ^ 2 - x' * y') - A * B * y' * z * (A⁻¹ - x' * y') =
      (A * B ^ 2 - x * y) - B * y * z * (A - x * y) := by
  intro x' y'
  have hxy : x' * y' = x * y := by
    dsimp only [x', y']; rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hAsub h1A)]; ring
  rw [mul_assoc A⁻¹, hxy, mul_assoc (A⁻¹ * (A * B) ^ 2), hxy]
  refine ⟨?_, by dsimp only [y']; field_simp [hA, h1A]⟩
  have h1 : 1 - A⁻¹ * (x * y) = (A - x * y) / A := by field_simp
  have h2 : 1 - A⁻¹ * (A * B) ^ 2 * (x * y) = 1 - A * B ^ 2 * x * y := by field_simp
  rw [mul_sub, h1, h2, show x' * (y' * z * (1 - A * B ^ 2 * x * y)) =
      (x' * y') * z * (1 - A * B ^ 2 * x * y) by ring, hxy]
  dsimp only [x']; field_simp [hA, hAsub]

private lemma braid_s2_inv_snd_alg {F : Type*} [Field F] (A B x y z : F)
    (hB : B ≠ 0) (hBsub : B - y * z ≠ 0) (h1B : 1 - B * y * z ≠ 0) :
    let y' := y * (1 - B * y * z) / (B - y * z)
    let z' := z * (B - y * z) / (1 - B * y * z)
    z' * (A * B * (B⁻¹ - y' * z') - x * y' * ((A * B) ^ 2 * B⁻¹ - y' * z')) =
      z * (A * (B - y * z) - x * y * (A ^ 2 * B - y * z)) ∧
    (1 - (A * B) ^ 2 * B⁻¹ * y' * z') - A * B * x * y' * (1 - B⁻¹ * y' * z') =
      (1 - A ^ 2 * B * y * z) - A * x * y * (1 - B * y * z) := by
  intro y' z'
  have hyz : y' * z' = y * z := by
    dsimp only [y', z']; rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hBsub h1B)]; ring
  rw [mul_assoc ((A * B) ^ 2 * B⁻¹), hyz, mul_assoc B⁻¹, hyz]
  refine ⟨?_, by dsimp only [y']; field_simp [hB, hBsub]⟩
  have h1 : B⁻¹ - y * z = (1 - B * y * z) / B := by field_simp
  have h2 : (A * B) ^ 2 * B⁻¹ - y * z = A ^ 2 * B - y * z := by field_simp
  rw [mul_sub, h1, h2, show z' * (x * y' * (A ^ 2 * B - y * z)) =
      (y' * z') * x * (A ^ 2 * B - y * z) by ring, hyz]
  have hz' : z' * (A * B * ((1 - B * y * z) / B)) = z * A * (B - y * z) := by
    dsimp only [z']; rw [← mul_div_assoc (A * B), div_mul_div_comm,
      div_eq_iff (mul_ne_zero h1B hB)]; ring
  rw [hz']; ring

private lemma evenBiratS_braid (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) (hk : k.1 + 1 < 2 * N - 1) :
    evenBiratS K N hN k * evenBiratS K N hN ⟨k.1 + 1, hk⟩ * evenBiratS K N hN k =
      evenBiratS K N hN ⟨k.1 + 1, hk⟩ * evenBiratS K N hN k *
        evenBiratS K N hN ⟨k.1 + 1, hk⟩ := by
  have hN2 : 2 ≤ N := by omega
  set k' : Fin (2 * N - 1) := ⟨k.1 + 1, hk⟩
  set s1 := evenBiratS K N hN k; set s2 := evenBiratS K N hN k'
  set j0 : Fin (2 * N) := ⟨k.1, by omega⟩
  set i1 : Fin (2 * N) := ⟨k.1 + 1, by omega⟩; set i2 : Fin (2 * N) := ⟨k.1 + 2, by omega⟩
  have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h01 : j0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, i1] at this; omega
  have h02 : j0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, i2] at this; omega
  have hexp12 : evenSExp N i1 i2 = 1 := evenSExp_succ_adj N hN2 k hk
  have hexp21 : evenSExp N i2 i1 = 1 := by rw [evenSExp_symm]; exact hexp12
  have hs1_a1 : s1 (evenA K N i1) = (evenA K N i1)⁻¹ := by rw [evenBiratS_evenA]; simp [i1]
  have hs1_a2 : s1 (evenA K N i2) = evenA K N i2 * evenA K N i1 := by
    rw [evenBiratS_evenA]; simp [i1, i2, h12.symm, hexp12]
  have hs2_a2 : s2 (evenA K N i2) = (evenA K N i2)⁻¹ := by rw [evenBiratS_evenA]; simp [k', i2]
  have hs2_a1 : s2 (evenA K N i1) = evenA K N i1 * evenA K N i2 := by
    rw [evenBiratS_evenA]; simp [k', i1, i2, h12, hexp21]
  have ha1 := evenA_ne_zero K N i1; have ha2 := evenA_ne_zero K N i2
  refine evenBirat_ext (fun j ↦ ?_) (by simp [s1, s2]) (fun j ↦ ?_)
  · simp only [AlgEquiv.mul_apply]
    by_cases hj1 : j = i1
    · simp only [hj1, hs1_a1, hs1_a2, hs2_a1, hs2_a2, map_inv₀, map_mul]; field_simp
    · by_cases hj2 : j = i2
      · simp only [hj2, hs1_a1, hs1_a2, hs2_a1, hs2_a2, map_inv₀, map_mul]; field_simp
      · have hs1_j : s1 (evenA K N j) = evenA K N j * evenA K N i1 ^ evenSExp N i1 j := by
          rw [evenBiratS_evenA]; simp [i1, hj1]
        have hs2_j : s2 (evenA K N j) = evenA K N j * evenA K N i2 ^ evenSExp N i2 j := by
          rw [evenBiratS_evenA]; simp [k', i2, hj2]
        have h1c : (evenA K N i1)⁻¹ * (evenA K N i2 * evenA K N i1) = evenA K N i2 := by field_simp
        have h2c : (evenA K N i2)⁻¹ * (evenA K N i1 * evenA K N i2) = evenA K N i1 := by field_simp
        simp only [hs1_j, hs2_j, map_mul, map_pow, hs1_a1, hs1_a2, hs2_a1, hs2_a2, h1c, h2c]; ring
  · set A := evenA K N i1 ^ (2 * N); set B := evenA K N i2 ^ (2 * N)
    set x := evenF K N j0; set y := evenF K N i1; set z := evenF K N i2
    have hAsub := evenA_pow_sub_mul_ne_zero K N i1 j0 i1
    have h1A := one_sub_evenA_pow_mul_ne_zero K N i1 j0 i1
    have hBsub := evenA_pow_sub_mul_ne_zero K N i2 i1 i2
    have h1B := one_sub_evenA_pow_mul_ne_zero K N i2 i1 i2
    have hs1_A : s1 A = A⁻¹ := by rw [map_pow, hs1_a1, inv_pow]
    have hs1_B : s1 B = A * B := by rw [map_pow, hs1_a2, mul_pow]; ring
    have hs2_A : s2 A = A * B := by rw [map_pow, hs2_a1, mul_pow]
    have hs2_B : s2 B = B⁻¹ := by rw [map_pow, hs2_a2, inv_pow]
    have h10 : (⟨k.1 + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1, by omega⟩ := h01.symm
    have h21 : (⟨k.1 + 2, by omega⟩ : Fin (2 * N)) ≠ ⟨k.1 + 1, by omega⟩ := h12.symm
    have hs1_x : s1 x = x * (1 - A * x * y) / (A - x * y) := by
      dsimp only [s1, x, y, A, j0, i1]; rw [evenBiratS_evenF]; simp only [↓reduceIte]
    have hs1_y : s1 y = y * (A - x * y) / (1 - A * x * y) := by
      dsimp only [s1, x, y, A, j0, i1]; rw [evenBiratS_evenF]; simp only [h10, ↓reduceIte]
    have hs1_z : s1 z = z := by rw [evenBiratS_evenF]; simp [z, j0, i1, i2, h02.symm, h12.symm]
    have hs2_x : s2 x = x := by rw [evenBiratS_evenF]; simp [x, k', j0, i1, i2, h01, h02]
    have hs2_y : s2 y = y * (1 - B * y * z) / (B - y * z) := by
      dsimp only [s2, y, z, B, k', i1, i2]; rw [evenBiratS_evenF]; simp only [↓reduceIte]
    have hs2_z : s2 z = z * (B - y * z) / (1 - B * y * z) := by
      dsimp only [s2, y, z, B, k', i1, i2]; rw [evenBiratS_evenF]; simp only [h21, ↓reduceIte]
    have hbraid_x : (s1 * s2 * s1) x = (s2 * s1 * s2) x := by
      have hs2s1 : s2 (s1 x) = x * (B * (1 - A * x * y) - y * z * (1 - A * B ^ 2 * x * y)) /
          ((A * B ^ 2 - x * y) - B * y * z * (A - x * y)) := by
        rw [hs1_x]; simp only [map_div₀, map_mul, map_sub, map_one, hs2_A, hs2_x, hs2_y]
        exact braid_s2s1_fst_alg A B x y z hBsub
      simp only [AlgEquiv.mul_apply, hs2_x, hs2s1, map_div₀]
      obtain ⟨hnum, hden⟩ := braid_s1_inv_fst_alg A B x y z (pow_ne_zero _ ha1) hAsub h1A
      simp only [map_mul, map_sub, map_one, map_pow, hs1_A, hs1_B, hs1_x, hs1_y, hs1_z]
      rw [hnum, hden]
    have hbraid_z : (s1 * s2 * s1) z = (s2 * s1 * s2) z := by
      have hs1s2 : s1 (s2 z) = z * (A * (B - y * z) - x * y * (A ^ 2 * B - y * z)) /
          ((1 - A ^ 2 * B * y * z) - A * x * y * (1 - B * y * z)) := by
        rw [hs2_z]; simp only [map_div₀, map_mul, map_sub, map_one, hs1_B, hs1_y, hs1_z]
        exact braid_s1s2_snd_alg A B x y z h1A
      simp only [AlgEquiv.mul_apply, hs1_z, hs1s2]; symm; rw [map_div₀]
      obtain ⟨hnum, hden⟩ := braid_s2_inv_snd_alg A B x y z (pow_ne_zero _ ha2) hBsub h1B
      simp only [map_mul, map_sub, map_one, map_pow, hs2_A, hs2_B, hs2_x, hs2_y, hs2_z]
      rw [hnum, hden]
    by_cases hj0 : j = j0
    · rw [hj0]; exact hbraid_x
    · by_cases hj2 : j = i2
      · rw [hj2]; exact hbraid_z
      · by_cases hj1 : j = i1
        · rw [hj1]
          have hxy : s1 (x * y) = x * y := by
            rw [map_mul, hs1_x, hs1_y, div_mul_div_comm, mul_mul_mul_comm,
              mul_comm (1 - A * x * y), mul_div_cancel_right₀ _ (mul_ne_zero hAsub h1A)]
          have hyz : s2 (y * z) = y * z := by
            rw [map_mul, hs2_y, hs2_z, div_mul_div_comm, mul_mul_mul_comm,
              mul_comm (1 - B * y * z), mul_div_cancel_right₀ _ (mul_ne_zero hBsub h1B)]
          have hprod : (s1 * s2 * s1) (x * y * z) = (s2 * s1 * s2) (x * y * z) := by
            have h1 : s1 (x * y * z) = x * y * z := by rw [map_mul, hxy, hs1_z]
            have h2 : s2 (x * y * z) = x * y * z := by
              rw [mul_assoc, map_mul, hs2_x, hyz, ← mul_assoc]
            simp only [AlgEquiv.mul_apply, h1, h2]
          simp only [map_mul, hbraid_x, hbraid_z] at hprod
          have hzx : (s2 * s1 * s2) x * (s2 * s1 * s2) z ≠ 0 :=
            mul_ne_zero (EmbeddingLike.map_ne_zero_iff.mpr (evenF_ne_zero K N j0))
              (EmbeddingLike.map_ne_zero_iff.mpr (evenF_ne_zero K N i2))
          exact mul_left_cancel₀ hzx (by linear_combination hprod)
        · have hs1_j : s1 (evenF K N j) = evenF K N j := by
            rw [evenBiratS_evenF]; simp [j0, i1, hj0, hj1]
          have hs2_j : s2 (evenF K N j) = evenF K N j := by
            rw [evenBiratS_evenF]; simp [k', i1, i2, hj1, hj2]
          simp only [AlgEquiv.mul_apply, hs1_j, hs2_j]

private lemma braid_cube_of_eq {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (h : a * b * a = b * a * b) : (a * b) ^ 3 = 1 := by
  calc
    (a * b) ^ 3 = (a * b * a) * (b * a * b) := by rw [pow_succ, sq]; simp only [mul_assoc]
    _ = (b * a * b) * (b * a * b) := by rw [h]
    _ = b * (a * ((b * b) * (a * b))) := by simp only [mul_assoc]
    _ = b * ((a * a) * b) := by rw [hb, one_mul]; simp only [mul_assoc]
    _ = 1 := by rw [ha, one_mul, hb]

/-- The birational generators `evenBiratS` satisfy the Coxeter relations of type $A_{2N-1}$. -/
theorem evenBiratS_isLiftable (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (2 * N - 1)) (evenBiratS K N hN) := by
  intro k l
  change (evenBiratS K N hN k * evenBiratS K N hN l) ^
      (if k = l then 1 else if l.1 + 1 = k.1 ∨ k.1 + 1 = l.1 then 3 else 2) = 1
  split_ifs with hkl hadj
  · subst hkl; rw [pow_one, evenBiratS_mul_self]
  · rcases hadj with hlk | hkl'
    · have hl_lt : l.1 + 1 < 2 * N - 1 := by omega
      rw [show k = ⟨l.1 + 1, hl_lt⟩ from Fin.ext hlk.symm]
      exact braid_cube_of_eq (evenBiratS_mul_self K N hN _) (evenBiratS_mul_self K N hN _)
        (evenBiratS_braid K N hN l hl_lt).symm
    · have hk_lt : k.1 + 1 < 2 * N - 1 := by omega
      rw [show l = ⟨k.1 + 1, hk_lt⟩ from Fin.ext hkl'.symm]
      exact braid_cube_of_eq (evenBiratS_mul_self K N hN _) (evenBiratS_mul_self K N hN _)
        (evenBiratS_braid K N hN k hk_lt)
  · push Not at hadj
    have hcomm := evenBiratS_commute_of_not_adj K N hN hkl hadj.2 hadj.1
    rw [sq, mul_assoc, ← mul_assoc (evenBiratS K N hN l), ← hcomm, mul_assoc,
      evenBiratS_mul_self, mul_one, evenBiratS_mul_self]

private lemma evenF_prod_split_ends (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (∏ j : Fin (2 * N), evenF K N j) =
      evenF K N ⟨0, by omega⟩ * (∏ k : Fin (2 * N - 2), evenF K N ⟨k.1 + 1, by omega⟩) *
        evenF K N ⟨2 * N - 1, by omega⟩ := by
  rw [prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega),
    prod_fin_split_last (show 2 * N - 1 = (2 * N - 2) + 1 by omega)]
  have hlast : (⟨2 * N - 2 + 1, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := by
    ext; dsimp; omega
  rw [hlast, mul_assoc]

private lemma evenW1_midProd (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratW1 K N (∏ k : Fin (2 * N - 2), evenF K N ⟨k.1 + 1, by omega⟩) =
      ∏ k : Fin (2 * N - 2), evenF K N ⟨k.1 + 1, by omega⟩ := by
  rw [map_prod]; refine Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
  rw [evenBiratW1_evenF]; congr 1; ext; simp only [Fin.val_rev, Fin.revPerm_apply]; omega

private lemma evenS0_U_ne_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenF K N ⟨0, by omega⟩ * (∏ k : Fin (2 * N - 2), evenF K N ⟨k.1 + 1, by omega⟩) +
      evenPiCoeffW1 K N ≠ 0 := by
  let P : MvPolynomial (EvenVar N) K :=
    MvPolynomial.X (Sum.inr (Sum.inr ⟨0, by omega⟩)) *
        (∏ k : Fin (2 * N - 2), MvPolynomial.X (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩))) +
      MvPolynomial.X (Sum.inr (Sum.inl ())) *
        ∏ j : Fin (2 * N - 1), MvPolynomial.X (Sum.inl ⟨j.1 + 1, by omega⟩) ^ (j.1 + 1)
  have hP : P ≠ 0 := mvPolynomial_ne_zero_of_eval_ne_zero P (evalEven 0 0 1) (by simp [P])
  simpa [P, evenPiCoeffW1_def, evenA_def, evenB_def, evenF_def,
    MvPolynomial.fractionRingX_apply] using algebraMap_mvPolynomial_ne_zero P hP

private lemma evenS0_denom_ne_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenF K N ⟨2 * N - 1, by omega⟩ * (∏ k : Fin (2 * N - 2), evenF K N ⟨k.1 + 1, by omega⟩) +
      evenA K N ⟨0, by omega⟩ ^ (2 * N) *
        (evenF K N ⟨0, by omega⟩ * (∏ k : Fin (2 * N - 2), evenF K N ⟨k.1 + 1, by omega⟩) +
          evenPiCoeffW1 K N) ≠ 0 := by
  let P : MvPolynomial (EvenVar N) K :=
    MvPolynomial.X (Sum.inr (Sum.inr ⟨2 * N - 1, by omega⟩)) *
        (∏ k : Fin (2 * N - 2), MvPolynomial.X (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩))) +
      MvPolynomial.X (Sum.inl ⟨0, by omega⟩) ^ (2 * N) *
        (MvPolynomial.X (Sum.inr (Sum.inr ⟨0, by omega⟩)) *
            (∏ k : Fin (2 * N - 2), MvPolynomial.X (Sum.inr (Sum.inr ⟨k.1 + 1, by omega⟩))) +
          MvPolynomial.X (Sum.inr (Sum.inl ())) *
            ∏ j : Fin (2 * N - 1), MvPolynomial.X (Sum.inl ⟨j.1 + 1, by omega⟩) ^ (j.1 + 1))
  have hP : P ≠ 0 := mvPolynomial_ne_zero_of_eval_ne_zero P (evalEven 0 0 1) (by
    simp [P, zero_pow (show 2 * N ≠ 0 by omega)])
  simpa [P, evenPiCoeffW1_def, evenA_def, evenB_def, evenF_def,
    MvPolynomial.fractionRingX_apply] using algebraMap_mvPolynomial_ne_zero P hP

private lemma evenBiratW1_commute_s0 (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    let s0 := (evenBiratPi K N hN)⁻¹ * evenBiratS K N hN ⟨0, by omega⟩ * evenBiratPi K N hN
    evenBiratW1 K N * s0 = s0 * evenBiratW1 K N := by
  intro s0
  have h1_inv : (⟨(1 + (2 * N - 1)) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) =
      ⟨0, by omega⟩ := by ext; dsimp only; rw [show 1 + (2 * N - 1) = 2 * N by omega, Nat.mod_self]
  set f0 := evenF K N ⟨0, by omega⟩; set fl := evenF K N ⟨2 * N - 1, by omega⟩
  set Qm := ∏ k : Fin (2 * N - 2), evenF K N ⟨k.1 + 1, by omega⟩
  set D := evenPiCoeffW1 K N; set A0 := evenA K N ⟨0, by omega⟩ ^ (2 * N)
  set U := f0 * Qm + D; set V := fl * Qm
  have hf0 : f0 ≠ 0 := evenF_ne_zero K N _; have hfl : fl ≠ 0 := evenF_ne_zero K N _
  have hQm : Qm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ evenF_ne_zero K N _
  have hA0 : A0 ≠ 0 := pow_ne_zero _ (evenA_ne_zero K N _)
  have hU : U ≠ 0 := evenS0_U_ne_zero K N hN; have hV : V ≠ 0 := mul_ne_zero hfl hQm
  have hden : V + A0 * U ≠ 0 := evenS0_denom_ne_zero K N hN
  have hpi_inv_f0 : (evenBiratPi K N hN)⁻¹ f0 = -(U / (f0 * V)) := by
    rw [evenBiratPi_inv_evenF_zero, evenF_prod_split_ends K N hN]
    change -(fl⁻¹) - D / (f0 * Qm * fl) = -(U / (f0 * V))
    dsimp only [U, V]; field_simp; ring
  have hpi_inv_f1 : (evenBiratPi K N hN)⁻¹ (evenF K N ⟨1, by omega⟩) = f0 :=
    evenBiratPi_inv_evenF_succ K N hN ⟨0, by omega⟩
  have hpi_inv_f01 : (evenBiratPi K N hN)⁻¹ f0 * f0 = -(U / V) := by
    rw [hpi_inv_f0]; field_simp
  have hpi_f0 : evenBiratPi K N hN f0 = evenF K N ⟨1, by omega⟩ :=
    evenBiratPi_evenF_lt K N hN ⟨0, by omega⟩ (by dsimp; omega)
  have hs0_f0 : s0 f0 = f0 * (A0 * V + U) / (V + A0 * U) := by
    dsimp only [s0]; rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hpi_f0, evenBiratS_evenF]
    have hne : (⟨1, by omega⟩ : Fin (2 * N)) ≠ ⟨0, by omega⟩ := fun h ↦ by simp at h
    simp only [hne, ↓reduceIte, map_div₀, map_mul, map_sub, map_one, map_pow,
      evenBiratPi_inv_evenA, h1_inv, hpi_inv_f1]
    change f0 * (A0 - (evenBiratPi K N hN)⁻¹ f0 * f0) /
        (1 - A0 * (evenBiratPi K N hN)⁻¹ f0 * f0) = f0 * (A0 * V + U) / (V + A0 * U)
    rw [mul_assoc A0, hpi_inv_f01]; field_simp [hV, hden]; ring
  have hs0_fl : s0 fl = fl * (A0 * V + f0 * Qm + A0 ^ 2 * D) / (V + A0 * U) := by
    dsimp only [s0]; rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    change (evenBiratPi K N hN)⁻¹ (evenBiratS K N hN ⟨0, by omega⟩
      (evenBiratPi K N hN (evenF K N ⟨2 * N - 1, by omega⟩))) = _
    rw [evenBiratPi_evenF_last, map_sub, map_neg, map_div₀, map_inv₀, evenBiratS_evenPiCoeff,
      evenBiratS_evenF_prod]
    simp only [↓reduceIte]
    rw [evenBiratS_evenF]; simp only [↓reduceIte]
    have hpi_inv_P : (evenBiratPi K N hN)⁻¹ (∏ j : Fin (2 * N), evenF K N j) = -(U / V) * Qm := by
      rw [prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega), map_mul, map_prod]
      have htail : (∏ k : Fin (2 * N - 1),
          (evenBiratPi K N hN)⁻¹ (evenF K N ⟨k.1 + 1, by omega⟩)) = f0 * Qm := by
        rw [Finset.prod_congr rfl fun k _ ↦ evenBiratPi_inv_evenF_succ K N hN k,
          prod_fin_split_zero (show 2 * N - 1 = (2 * N - 2) + 1 by omega)]
      rw [htail, hpi_inv_f0]; field_simp
    simp only [map_sub, map_neg, map_div₀, map_inv₀, map_mul, map_one, map_pow,
      evenBiratPi_inv_evenA, h1_inv, evenBiratPi_inv_evenPiCoeff, hpi_inv_P, hpi_inv_f1]
    change -(A0 * D / (-(U / V) * Qm)) -
        ((evenBiratPi K N hN)⁻¹ f0 * (1 - A0 * (evenBiratPi K N hN)⁻¹ f0 * f0) /
          (A0 - (evenBiratPi K N hN)⁻¹ f0 * f0))⁻¹ =
        fl * (A0 * V + f0 * Qm + A0 ^ 2 * D) / (V + A0 * U)
    rw [mul_assoc A0, hpi_inv_f01, hpi_inv_f0]
    have h1 : A0 - -(U / V) = (A0 * V + U) / V := by field_simp; ring
    have h2 : 1 - A0 * -(U / V) = (V + A0 * U) / V := by field_simp; ring
    have hnum_ne : A0 * V + U ≠ 0 := by
      have hstep := EmbeddingLike.map_ne_zero_iff (f := (evenBiratPi K N hN)⁻¹).mpr
        (evenA_pow_sub_mul_ne_zero K N ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩)
      rw [map_sub, map_pow, map_mul, evenBiratPi_inv_evenA, h1_inv, hpi_inv_f1] at hstep
      change A0 - (evenBiratPi K N hN)⁻¹ f0 * f0 ≠ 0 at hstep
      rw [hpi_inv_f01, h1] at hstep; exact fun h0 ↦ hstep (by rw [h0, zero_div])
    rw [h1, h2]; field_simp [hU, hV, hQm, hf0, hden, hnum_ne]; dsimp only [U, V]; ring
  have hw1_s0_f0 : evenBiratW1 K N (s0 f0) = s0 fl := by
    have hw1_A0 : evenBiratW1 K N A0 = A0⁻¹ := by
      rw [map_pow, evenBiratW1_evenA, inv_pow, show finNeg (⟨0, by omega⟩ : Fin (2 * N)) =
        ⟨0, by omega⟩ by ext; simp]
    have hw1_f0 : evenBiratW1 K N f0 = fl := by
      rw [evenBiratW1_evenF]; congr 1
    have hw1_fl : evenBiratW1 K N fl = f0 := by
      rw [evenBiratW1_evenF]; congr 1; ext; simp only [Fin.val_rev]; omega
    have hw1_Qm : evenBiratW1 K N Qm = Qm := evenW1_midProd K N hN
    have hw1_D : evenBiratW1 K N D = A0 * D := by
      rw [evenBiratW1_evenPiCoeffW1 K N hN, evenPiCoeff_eq_pow_mul_w1]
    rw [hs0_f0, hs0_fl]; dsimp only [U, V]
    simp only [map_div₀, map_mul, map_add, hw1_A0, hw1_f0, hw1_fl, hw1_Qm, hw1_D]
    have hden' : f0 * Qm + A0⁻¹ * (fl * Qm + A0 * D) ≠ 0 := by
      have hrew : f0 * Qm + A0⁻¹ * (fl * Qm + A0 * D) = (V + A0 * U) / A0 := by
        dsimp only [U, V]; field_simp; ring
      rw [hrew]; exact div_ne_zero hden hA0
    rw [div_eq_div_iff hden' hden]; field_simp; ring
  refine evenBirat_ext (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [AlgEquiv.mul_apply (evenBiratW1 K N) s0, AlgEquiv.mul_apply s0 (evenBiratW1 K N)]
    dsimp only [s0]
    rw [evenBiratW1_evenA, evenS0_evenA, map_inv₀, evenS0_evenA]
    have h0 : finNeg (⟨0, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := by ext; simp
    have hiff : finNeg j = ⟨0, by omega⟩ ↔ j = ⟨0, by omega⟩ :=
      ⟨fun h ↦ by rw [← finNeg_finNeg j, h, h0], fun h ↦ by rw [h, h0]⟩
    by_cases hj : j = ⟨0, by omega⟩
    · rw [hj, h0]; simp [h0]
    · simp only [hj, mt hiff.mp hj, ↓reduceIte, map_mul, map_pow, evenBiratW1_evenA, h0, mul_inv,
        inv_pow]
      have hexp := evenSExp_finNeg N ⟨0, by omega⟩ j; rw [h0] at hexp; rw [hexp]
  · rw [AlgEquiv.mul_apply (evenBiratW1 K N) s0, AlgEquiv.mul_apply s0 (evenBiratW1 K N)]
    dsimp only [s0]
    have hs0_q : ((evenBiratPi K N hN)⁻¹ * evenBiratS K N hN ⟨0, by omega⟩ * evenBiratPi K N hN)
        (evenQ K N) = evenQ K N := by simp [AlgEquiv.mul_apply]
    rw [evenBiratW1_evenB, evenS0_evenB, map_mul, map_pow, hs0_q, evenS0_evenB, evenBiratW1_evenB]
  · simp only [AlgEquiv.mul_apply, evenBiratW1_evenF]
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0,
        show Fin.rev (⟨0, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ by ext; simp]
      exact hw1_s0_f0
    · by_cases hjl : j.1 = 2 * N - 1
      · rw [show j = ⟨2 * N - 1, by omega⟩ from Fin.ext hjl,
          show Fin.rev (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ by ext; simp; omega,
          ← hw1_s0_f0]
        exact DFunLike.congr_fun (evenBiratW1_mul_self K N) (s0 f0)
      · have hmid : ∀ u : Fin (2 * N), u.1 ≠ 0 → u.1 ≠ 2 * N - 1 →
            s0 (evenF K N u) = evenF K N u := by
          intro u hu0 hul; have hlt : u.1 + 1 < 2 * N := by omega
          dsimp only [s0]; simp only [AlgEquiv.mul_apply]
          rw [evenBiratPi_evenF_lt K N hN u hlt, evenBiratS_evenF]
          simp only [show (⟨u.1 + 1, hlt⟩ : Fin (2 * N)) ≠ ⟨0, by omega⟩ by intro h; simp at h,
            show (⟨u.1 + 1, hlt⟩ : Fin (2 * N)) ≠ ⟨1, by omega⟩ by intro h; simp at h; omega,
            ↓reduceIte]
          exact evenBiratPi_inv_evenF_succ K N hN ⟨u.1, by omega⟩
        rw [hmid j hj0 hjl, hmid (Fin.rev j) (by simp; omega) (by simp; omega), evenBiratW1_evenF]

/-- Wrap-around conjugation $\pi^2 s_{2N-1} \pi^{-2} = s_1$. -/
theorem evenBiratPi_sq_conj_evenBiratS_last (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratPi K N hN ^ 2 * evenBiratS K N hN ⟨2 * N - 2, by omega⟩ *
      (evenBiratPi K N hN ^ 2)⁻¹ = evenBiratS K N hN ⟨0, by omega⟩ := by
  set π := evenBiratPi K N hN; set w1 := evenBiratW1 K N
  set s1 := evenBiratS K N hN ⟨0, by omega⟩; set sl := evenBiratS K N hN ⟨2 * N - 2, by omega⟩
  have hw1_mul : w1 * w1 = 1 := evenBiratW1_mul_self K N
  have hpiw1 : (π * w1) * (π * w1) = 1 := by rw [← sq]; exact evenBiratPi_mul_w1_sq K N hN
  have hw1_pi : w1 * π⁻¹ = π * w1 := by
    calc w1 * π⁻¹ = ((π * w1) * (π * w1)) * w1 * π⁻¹ := by rw [hpiw1, one_mul]
      _ = π * w1 := by simp only [mul_assoc, hw1_mul, mul_one, mul_inv_cancel]
  have hw1_s1 : w1 * s1 * w1 = sl := by
    have hrev : Fin.rev (⟨0, by omega⟩ : Fin (2 * N - 1)) = ⟨2 * N - 2, by omega⟩ := by
      ext; simp only [Fin.val_rev]; omega
    simpa [w1, s1, sl, evenBiratW1_inv, hrev] using evenBiratW1_conj_evenBiratS K N hN ⟨0, by omega⟩
  have hcomm := evenBiratW1_commute_s0 K N hN
  have hconj : π * sl * π⁻¹ = π⁻¹ * s1 * π := by
    calc π * sl * π⁻¹ = (π * w1) * s1 * (w1 * π⁻¹) := by rw [← hw1_s1]; simp only [mul_assoc]
      _ = (w1 * π⁻¹) * s1 * (π * w1) := by rw [hw1_pi]
      _ = (w1 * (π⁻¹ * s1 * π)) * w1 := by simp only [mul_assoc]
      _ = π⁻¹ * s1 * π := by rw [hcomm, mul_assoc, hw1_mul, mul_one]
  rw [sq, mul_inv_rev]
  calc π * π * sl * (π⁻¹ * π⁻¹) = π * (π * sl * π⁻¹) * π⁻¹ := by simp only [mul_assoc]
    _ = π * (π⁻¹ * s1 * π) * π⁻¹ := by rw [hconj]
    _ = s1 := by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

end CoxeterAndWeylRelations

section BirationalRepresentations

/-- Birational representation of $\widetilde{W}((A_{2N-1} \rtimes A_1)^{(1)})$ (`1 ≤ N`) on
`RatFun K (EvenVar N)` constructed from `{evenBiratS, evenBiratW1, evenBiratPi}`
(Lemma `\label{lemma:n=even_f_Weyl}`). -/
noncomputable def evenBiratRep (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    ExtendedAffineAnSemidirectA1Group (2 * N) →*
      (RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N)) :=
  liftFromReducedGens (n := 2 * N) (by omega)
    (evenBiratS K N hN) (evenBiratW1 K N) (evenBiratPi K N hN)
    (evenBiratS_isLiftable K N hN) (evenBiratW1_sq K N)
    (evenBiratW1_conj_evenBiratS K N hN)
    ⟨evenBiratPi_conj_evenBiratS_succ K N hN, evenBiratPi_sq_conj_evenBiratS_last K N hN⟩
    (evenBiratPi_mul_w1_sq K N hN)

/-- Birational representation of $\widetilde{W}((A_1 \times A_1)^{(1)})$ on `RatFun K (EvenVar 1)`
(Lemma `\label{lemma:n=2_f_Weyl}`). -/
noncomputable def evenBiratRepN1 (K : Type*) [Field K] :
    ExtendedAffineA1ProdA1Group →* (RatFun K (EvenVar 1) ≃ₐ[K] RatFun K (EvenVar 1)) :=
  (evenBiratRep K 1 le_rfl).comp extendedAffineAnSemidirectA1Group_two_mulEquiv.symm.toMonoidHom

/-- Value of `evenBiratRep` on $s_{k+1}$ (`k : Fin (2 * N - 1)`). -/
@[simp] theorem evenBiratRep_sGen_succ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N - 1)) :
    evenBiratRep K N hN (sGen ⟨k.1 + 1, by omega⟩) = evenBiratS K N hN k :=
  liftFromReducedGens_sGen_succ _ _ _ _ _ _ _ _ _ k _

/-- Value of `evenBiratRep` on $s_0 = \pi^{-1} s_1 \pi$. -/
@[simp] theorem evenBiratRep_sGen_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (sGen ⟨0, by omega⟩) =
      (evenBiratPi K N hN)⁻¹ * evenBiratS K N hN ⟨0, by omega⟩ * evenBiratPi K N hN :=
  liftFromReducedGens_sGen_zero _ _ _ _ _ _ _ _ _ _

/-- Value of `evenBiratRep` on $w_1$. -/
@[simp] theorem evenBiratRep_wGen_one (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (wGen 1) = evenBiratW1 K N :=
  liftFromReducedGens_wGen_one _ _ _ _ _ _ _ _ _

/-- Value of `evenBiratRep` on $w_0 = \pi^2 w_1$. -/
@[simp] theorem evenBiratRep_wGen_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (wGen 0) = evenBiratPi K N hN ^ 2 * evenBiratW1 K N :=
  liftFromReducedGens_wGen_zero _ _ _ _ _ _ _ _ _

/-- Value of `evenBiratRep` on $r = \pi w_1$. -/
@[simp] theorem evenBiratRep_rGen (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (rGen (2 * N)) = evenBiratR K N hN := by
  dsimp only [evenBiratRep]
  rw [liftFromReducedGens_rGen, evenBiratPi_def, mul_assoc, evenBiratW1_mul_self, mul_one]

/-- Value of `evenBiratRep` on $\pi$. -/
@[simp] theorem evenBiratRep_piGen (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (piGen (2 * N)) = evenBiratPi K N hN :=
  liftFromReducedGens_piGen _ _ _ _ _ _ _ _ _

/-- Action of `evenBiratRep (sGen i)` on $a_j$ for all $i, j \in \mathbb{Z}/(2N)\mathbb{Z}$
(`\eqref{eqns:WA2N-1_para}`). -/
theorem evenBiratRep_sGen_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (i j : Fin (2 * N)) :
    evenBiratRep K N hN (sGen i) (evenA K N j) =
      if j = i then (evenA K N i)⁻¹
      else evenA K N j * evenA K N i ^ evenSExp N i j := by
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, evenBiratRep_sGen_zero]; exact evenS0_evenA K N hN j
  · rw [show i = ⟨(i.1 - 1) + 1, by omega⟩ by ext; dsimp; omega,
      evenBiratRep_sGen_succ K N hN ⟨i.1 - 1, by omega⟩, evenBiratS_evenA]

/-- Action of `evenBiratRep (sGen i)` on $b$ for all $i \in \mathbb{Z}/(2N)\mathbb{Z}$. -/
@[simp] theorem evenBiratRep_sGen_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N)) : evenBiratRep K N hN (sGen i) (evenB K N) = evenB K N := by
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, evenBiratRep_sGen_zero]; exact evenS0_evenB K N hN
  · rw [show i = ⟨(i.1 - 1) + 1, by omega⟩ by ext; dsimp; omega,
      evenBiratRep_sGen_succ K N hN ⟨i.1 - 1, by omega⟩, evenBiratS_evenB]

/-- Action of `evenBiratRep (sGen i)` on $q$ for all $i \in \mathbb{Z}/(2N)\mathbb{Z}$. -/
@[simp] theorem evenBiratRep_sGen_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N)) : evenBiratRep K N hN (sGen i) (evenQ K N) = evenQ K N := by
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, evenBiratRep_sGen_zero]; simp [AlgEquiv.mul_apply]
  · rw [show i = ⟨(i.1 - 1) + 1, by omega⟩ by ext; dsimp; omega,
      evenBiratRep_sGen_succ K N hN ⟨i.1 - 1, by omega⟩, evenBiratS_evenQ]

/-- Action of `evenBiratRepN1` on $s_i$ (`i : Fin 2`, Lemma `\label{lemma:n=2_f_Weyl}`). -/
@[simp] theorem evenBiratRepN1_s (K : Type*) [Field K] (i : Fin 2) :
    evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.s i) = evenBiratRep K 1 le_rfl (sGen i) := by
  dsimp [evenBiratRepN1]
  rw [← extendedAffineAnSemidirectA1Group_two_mulEquiv_sGen i, MulEquiv.symm_apply_apply]

/-- Action of `evenBiratRepN1` on $w_j$ (`j : Fin 2`). -/
@[simp] theorem evenBiratRepN1_w (K : Type*) [Field K] (j : Fin 2) :
    evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.w j) = evenBiratRep K 1 le_rfl (wGen j) := by
  dsimp [evenBiratRepN1]
  rw [← extendedAffineAnSemidirectA1Group_two_mulEquiv_wGen j, MulEquiv.symm_apply_apply]

/-- Action of `evenBiratRepN1` on $r$. -/
@[simp] theorem evenBiratRepN1_r (K : Type*) [Field K] :
    evenBiratRepN1 K ExtendedAffineA1ProdA1Group.r = evenBiratR K 1 le_rfl := by
  dsimp [evenBiratRepN1]
  rw [← extendedAffineAnSemidirectA1Group_two_mulEquiv_rGen, MulEquiv.symm_apply_apply,
    evenBiratRep_rGen]

/-- Ratio derivation from $\omega_0, \dots, \omega_{2N}$ to $f_j = \omega_{j-1}/\omega_j$
(`main.tex:1115-1127, 1340-1358`) for the generators $s_i$, $\pi$, and $w_1$. -/
theorem omega_ratio_derivation {F : Type*} [Field F] {N : ℕ} (hN : 1 ≤ N)
    (a : Fin (2 * N) → F) (C : F) (ω : Fin (2 * N + 1) → F)
    (hω : ∀ j, ω j ≠ 0)
    (ha : ∀ i : Fin (2 * N - 1),
      a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * ω ⟨i.1 + 2, by omega⟩ - ω ⟨i.1, by omega⟩ ≠ 0)
    (hb : ∀ i : Fin (2 * N - 1),
      ω ⟨i.1 + 2, by omega⟩ - a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * ω ⟨i.1, by omega⟩ ≠ 0)
    (hdenπ : C * ω ⟨2 * N, by omega⟩ + ω ⟨1, by omega⟩ ≠ 0) :
    let f : Fin (2 * N) → F := fun j ↦ ω ⟨j.1, by omega⟩ / ω ⟨j.1 + 1, by omega⟩
    (∀ i : Fin (2 * N - 1),
      let ω'i := ω ⟨i.1 + 1, by omega⟩ *
        (a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * ω ⟨i.1 + 2, by omega⟩ - ω ⟨i.1, by omega⟩) /
        (ω ⟨i.1 + 2, by omega⟩ - a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * ω ⟨i.1, by omega⟩)
      ω ⟨i.1, by omega⟩ / ω'i =
        f ⟨i.1, by omega⟩ *
          (1 - a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * f ⟨i.1, by omega⟩ * f ⟨i.1 + 1, by omega⟩) /
          (a ⟨i.1 + 1, by omega⟩ ^ (2 * N) - f ⟨i.1, by omega⟩ * f ⟨i.1 + 1, by omega⟩) ∧
      ω'i / ω ⟨i.1 + 2, by omega⟩ =
        f ⟨i.1 + 1, by omega⟩ *
          (a ⟨i.1 + 1, by omega⟩ ^ (2 * N) - f ⟨i.1, by omega⟩ * f ⟨i.1 + 1, by omega⟩) /
          (1 - a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * f ⟨i.1, by omega⟩ * f ⟨i.1 + 1, by omega⟩)) ∧
    ((-(ω ⟨0, by omega⟩ * ω ⟨2 * N, by omega⟩) /
        (C * ω ⟨2 * N, by omega⟩ + ω ⟨1, by omega⟩) ≠ 0) ∧
      ω ⟨2 * N, by omega⟩ / (-(ω ⟨0, by omega⟩ * ω ⟨2 * N, by omega⟩) /
        (C * ω ⟨2 * N, by omega⟩ + ω ⟨1, by omega⟩)) =
      -(C / (∏ k : Fin (2 * N), f k)) - (f ⟨0, by omega⟩)⁻¹) ∧
    (∀ j : Fin (2 * N),
      (ω ⟨2 * N - j.1, by omega⟩)⁻¹ / (ω ⟨2 * N - (j.1 + 1), by omega⟩)⁻¹ = f (Fin.rev j)) := by
  intro f
  have hprod_f : (∏ k : Fin (2 * N), f k) = ω ⟨0, by omega⟩ / ω ⟨2 * N, by omega⟩ := by
    have htele : ∀ m (hm : m ≤ 2 * N),
        (∏ k : Fin m, ω ⟨k.1, by omega⟩ / ω ⟨k.1 + 1, by omega⟩) =
          ω ⟨0, by omega⟩ / ω ⟨m, by omega⟩ := by
      intro m hm; induction m with
      | zero => rw [Fin.prod_univ_zero, div_self (hω ⟨0, by omega⟩)]
      | succ m ih =>
        rw [Fin.prod_univ_castSucc]; dsimp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]; have := hω ⟨m, by omega⟩; have := hω ⟨m + 1, by omega⟩; field_simp
    exact htele (2 * N) le_rfl
  refine ⟨fun i ↦ ?_, ?_, fun j ↦ ?_⟩
  · dsimp only [f]
    have h0 := hω ⟨i.1, by omega⟩; have h1 := hω ⟨i.1 + 1, by omega⟩
    have h2 := hω ⟨i.1 + 2, by omega⟩; have hha := ha i; have hhb := hb i
    have hd1 : a ⟨i.1 + 1, by omega⟩ ^ (2 * N) - (ω ⟨i.1, by omega⟩ / ω ⟨i.1 + 1, by omega⟩) *
        (ω ⟨i.1 + 1, by omega⟩ / ω ⟨i.1 + 2, by omega⟩) ≠ 0 := by
      have hrew : a ⟨i.1 + 1, by omega⟩ ^ (2 * N) - (ω ⟨i.1, by omega⟩ / ω ⟨i.1 + 1, by omega⟩) *
          (ω ⟨i.1 + 1, by omega⟩ / ω ⟨i.1 + 2, by omega⟩) =
          (a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * ω ⟨i.1 + 2, by omega⟩ - ω ⟨i.1, by omega⟩) /
            ω ⟨i.1 + 2, by omega⟩ := by field_simp
      rw [hrew]; exact div_ne_zero hha h2
    have hd2 : 1 - a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * (ω ⟨i.1, by omega⟩ / ω ⟨i.1 + 1, by omega⟩) *
        (ω ⟨i.1 + 1, by omega⟩ / ω ⟨i.1 + 2, by omega⟩) ≠ 0 := by
      have hrew : 1 - a ⟨i.1 + 1, by omega⟩ ^ (2 * N) *
          (ω ⟨i.1, by omega⟩ / ω ⟨i.1 + 1, by omega⟩) *
          (ω ⟨i.1 + 1, by omega⟩ / ω ⟨i.1 + 2, by omega⟩) =
          (ω ⟨i.1 + 2, by omega⟩ - a ⟨i.1 + 1, by omega⟩ ^ (2 * N) * ω ⟨i.1, by omega⟩) /
            ω ⟨i.1 + 2, by omega⟩ := by field_simp
      rw [hrew]; exact div_ne_zero hhb h2
    constructor <;> field_simp [h0, h1, h2, hha, hhb, hd1, hd2]
  · rw [hprod_f]; dsimp only [f]
    have h0 := hω ⟨0, by omega⟩; have h1 := hω ⟨1, by omega⟩; have hl := hω ⟨2 * N, by omega⟩
    refine ⟨div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h0 hl)) hdenπ, ?_⟩
    field_simp [h0, h1, hl]; ring
  · dsimp only [f]
    rw [show (⟨(Fin.rev j).1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N - (j.1 + 1), by omega⟩ by
          ext; simp only [Fin.val_rev],
        show (⟨(Fin.rev j).1 + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N - j.1, by omega⟩ by
          ext; simp only [Fin.val_rev]; omega, inv_div_inv]

end BirationalRepresentations

section JNS2015Correspondence

/-- JNS2015 parameter ${\bm a}_0 = a_0^4$ (`main.tex:1144`). -/
noncomputable def jnsA0 (K : Type*) [Field K] : RatFun K (EvenVar 1) := evenA K 1 0 ^ 4
/-- JNS2015 parameter ${\bm a}_1 = a_1^4$ (`main.tex:1145`). -/
noncomputable def jnsA1 (K : Type*) [Field K] : RatFun K (EvenVar 1) := evenA K 1 1 ^ 4
/-- JNS2015 parameter ${\bm b} = -a_0^6 a_1^4 b^2$ (`main.tex:1146`). -/
noncomputable def jnsB (K : Type*) [Field K] : RatFun K (EvenVar 1) :=
  -(evenA K 1 0 ^ 6 * evenA K 1 1 ^ 4 * evenB K 1 ^ 2)
/-- JNS2015 parameter ${\bm q} = q^4$ (`main.tex:1147`). -/
noncomputable def jnsQ (K : Type*) [Field K] : RatFun K (EvenVar 1) := evenQ K 1 ^ 4
/-- JNS2015 variable ${\bm f}_0 = a_0^{-2} a_1^{-1} b^{-1} f_2$ (`main.tex:1148`). -/
noncomputable def jnsF0 (K : Type*) [Field K] : RatFun K (EvenVar 1) :=
  (evenA K 1 0 ^ 2)⁻¹ * (evenA K 1 1)⁻¹ * (evenB K 1)⁻¹ * evenF K 1 1
/-- JNS2015 variable ${\bm f}_1 = a_1^{-1} b^{-1} f_1$ (`main.tex:1149`). -/
noncomputable def jnsF1 (K : Type*) [Field K] : RatFun K (EvenVar 1) :=
  (evenA K 1 1)⁻¹ * (evenB K 1)⁻¹ * evenF K 1 0
/-- JNS2015 variable ${\bm f}_2 = a_0^2 a_1^2 b^2 / (f_1 f_2)$ (`main.tex:1150`). -/
noncomputable def jnsF2 (K : Type*) [Field K] : RatFun K (EvenVar 1) :=
  evenA K 1 0 ^ 2 * evenA K 1 1 ^ 2 * evenB K 1 ^ 2 / (evenF K 1 0 * evenF K 1 1)

private lemma evenQ_one_eq (K : Type*) [Field K] : evenQ K 1 = evenA K 1 0 * evenA K 1 1 := by
  rw [evenQ_def]; simp [Fin.prod_univ_two]

private lemma evenPiCoeff_one_eq (K : Type*) [Field K] :
    evenPiCoeff K 1 le_rfl = evenB K 1 * evenA K 1 0 ^ 2 * evenA K 1 1 := by
  rw [evenPiCoeff_def]; simp

/-- Parameter constraint ${\bm a}_0 {\bm a}_1 = {\bm q}$ in the JNS2015 correspondence. -/
theorem jnsA0_mul_jnsA1 (K : Type*) [Field K] : jnsA0 K * jnsA1 K = jnsQ K := by
  rw [jnsA0, jnsA1, jnsQ, evenQ_one_eq, mul_pow]

/-- Normalization constraint ${\bm f}_0 {\bm f}_1 {\bm f}_2 = 1$ in the JNS2015 correspondence. -/
theorem jnsF0_mul_jnsF1_mul_jnsF2 (K : Type*) [Field K] : jnsF0 K * jnsF1 K * jnsF2 K = 1 := by
  have := evenA_ne_zero K 1 0; have := evenA_ne_zero K 1 1; have := evenB_ne_zero K 1
  have := evenF_ne_zero K 1 0; have := evenF_ne_zero K 1 1
  dsimp only [jnsF0, jnsF1, jnsF2]; field_simp

/-- Explicit action of ${\bm s}_1 = s_1$ on the JNS2015 parameters and variables
(`main.tex:1135-1156`). -/
theorem evenBiratRepN1_s1_jns (K : Type*) [Field K] :
    let σ := evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.s 1)
    σ (jnsA0 K) = jnsA0 K * jnsA1 K ^ 2 ∧ σ (jnsA1 K) = (jnsA1 K)⁻¹ ∧
    σ (jnsB K) = jnsA1 K * jnsB K ∧ σ (jnsQ K) = jnsQ K ∧
    σ (jnsF0 K) = jnsF0 K * (jnsQ K * jnsF2 K + jnsB K) /
      (jnsA1 K * (jnsA0 K * jnsF2 K + jnsB K)) ∧
    σ (jnsF1 K) = jnsF1 K * (jnsA1 K * (jnsA0 K * jnsF2 K + jnsB K)) /
      (jnsQ K * jnsF2 K + jnsB K) ∧
    σ (jnsF2 K) = jnsF2 K := by
  intro σ
  have hσ : σ = evenBiratS K 1 le_rfl ⟨0, by decide⟩ :=
    (evenBiratRepN1_s K 1).trans (evenBiratRep_sGen_succ K 1 le_rfl ⟨0, by decide⟩)
  have ha0 := evenA_ne_zero K 1 0; have ha1 := evenA_ne_zero K 1 1; have hb := evenB_ne_zero K 1
  have hf0 := evenF_ne_zero K 1 0; have hf1 := evenF_ne_zero K 1 1
  have hd1 := evenA_pow_sub_mul_ne_zero K 1 1 0 1
  have hd2 := one_sub_evenA_pow_mul_ne_zero K 1 1 0 1
  have hs_a0 : σ (evenA K 1 0) = evenA K 1 0 * evenA K 1 1 ^ 2 := by
    rw [hσ, evenBiratS_evenA]; simp [evenSExp_def]
  have hs_a1 : σ (evenA K 1 1) = (evenA K 1 1)⁻¹ := by rw [hσ, evenBiratS_evenA]; simp
  have hs_b : σ (evenB K 1) = evenB K 1 := by rw [hσ, evenBiratS_evenB]
  have hs_q : σ (evenQ K 1) = evenQ K 1 := by rw [hσ, evenBiratS_evenQ]
  have hs_f0 : σ (evenF K 1 0) = evenF K 1 0 * (1 - evenA K 1 1 ^ 2 * evenF K 1 0 * evenF K 1 1) /
      (evenA K 1 1 ^ 2 - evenF K 1 0 * evenF K 1 1) := by rw [hσ, evenBiratS_evenF]; rfl
  have hs_f1 : σ (evenF K 1 1) = evenF K 1 1 * (evenA K 1 1 ^ 2 - evenF K 1 0 * evenF K 1 1) /
      (1 - evenA K 1 1 ^ 2 * evenF K 1 0 * evenF K 1 1) := by rw [hσ, evenBiratS_evenF]; simp
  have hqB : jnsQ K * jnsF2 K + jnsB K = evenA K 1 0 ^ 6 * evenA K 1 1 ^ 4 * evenB K 1 ^ 2 *
      (evenA K 1 1 ^ 2 - evenF K 1 0 * evenF K 1 1) / (evenF K 1 0 * evenF K 1 1) := by
    dsimp only [jnsQ, jnsF2, jnsB]; rw [evenQ_one_eq]; field_simp; ring
  have ha0B : jnsA0 K * jnsF2 K + jnsB K = evenA K 1 0 ^ 6 * evenA K 1 1 ^ 2 * evenB K 1 ^ 2 *
      (1 - evenA K 1 1 ^ 2 * evenF K 1 0 * evenF K 1 1) / (evenF K 1 0 * evenF K 1 1) := by
    dsimp only [jnsA0, jnsF2, jnsB]; field_simp; ring
  refine ⟨by dsimp only [jnsA0, jnsA1]; rw [map_pow, hs_a0]; ring,
    by dsimp only [jnsA1]; rw [map_pow, hs_a1, inv_pow],
    by dsimp only [jnsB, jnsA1]; simp only [map_neg, map_mul, map_pow, hs_a0, hs_a1, hs_b]
       field_simp,
    by dsimp only [jnsQ]; rw [map_pow, hs_q],
    by rw [hqB, ha0B]; dsimp only [jnsF0, jnsA1]
       simp only [map_mul, map_inv₀, map_pow, hs_a0, hs_a1, hs_b, hs_f1]
       field_simp [ha0, ha1, hb, hf0, hf1, hd1, hd2],
    by rw [hqB, ha0B]; dsimp only [jnsF1, jnsA1]
       simp only [map_mul, map_inv₀, hs_a1, hs_b, hs_f0]
       field_simp [ha0, ha1, hb, hf0, hf1, hd1, hd2],
    by dsimp only [jnsF2]; simp only [map_div₀, map_mul, map_pow, hs_a0, hs_a1, hs_b, hs_f0, hs_f1]
       field_simp [ha0, ha1, hb, hf0, hf1, hd1, hd2]⟩

/-- Explicit action of ${\bm w}_1 = w_1$ on the JNS2015 parameters and variables
(`main.tex:1135-1156`). -/
theorem evenBiratRepN1_w1_jns (K : Type*) [Field K] :
    let σ := evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.w 1)
    σ (jnsA0 K) = (jnsA0 K)⁻¹ ∧ σ (jnsA1 K) = (jnsA1 K)⁻¹ ∧
    σ (jnsB K) = (jnsA0 K * jnsQ K)⁻¹ * jnsB K ∧ σ (jnsQ K) = (jnsQ K)⁻¹ ∧
    σ (jnsF0 K) = jnsF1 K ∧ σ (jnsF1 K) = jnsF0 K ∧ σ (jnsF2 K) = jnsF2 K := by
  intro σ
  have hσ : σ = evenBiratW1 K 1 := (evenBiratRepN1_w K 1).trans (evenBiratRep_wGen_one K 1 le_rfl)
  have ha0 := evenA_ne_zero K 1 0; have ha1 := evenA_ne_zero K 1 1; have hb := evenB_ne_zero K 1
  have hf0 := evenF_ne_zero K 1 0; have hf1 := evenF_ne_zero K 1 1
  have hw_a0 : σ (evenA K 1 0) = (evenA K 1 0)⁻¹ := by rw [hσ, evenBiratW1_evenA]; rfl
  have hw_a1 : σ (evenA K 1 1) = (evenA K 1 1)⁻¹ := by rw [hσ, evenBiratW1_evenA]; rfl
  have hw_b : σ (evenB K 1) = evenQ K 1 ^ 2 * evenB K 1 := by rw [hσ, evenBiratW1_evenB]
  have hw_q : σ (evenQ K 1) = (evenQ K 1)⁻¹ := by rw [hσ, evenBiratW1_evenQ]
  have hw_f0 : σ (evenF K 1 0) = evenF K 1 1 := by rw [hσ, evenBiratW1_evenF]; rfl
  have hw_f1 : σ (evenF K 1 1) = evenF K 1 0 := by rw [hσ, evenBiratW1_evenF]; rfl
  refine ⟨by dsimp only [jnsA0]; rw [map_pow, hw_a0, inv_pow],
    by dsimp only [jnsA1]; rw [map_pow, hw_a1, inv_pow],
    by dsimp only [jnsB, jnsA0, jnsQ]
       simp only [map_neg, map_mul, map_pow, hw_a0, hw_a1, hw_b, evenQ_one_eq]; field_simp,
    by dsimp only [jnsQ]; rw [map_pow, hw_q, inv_pow],
    by dsimp only [jnsF0, jnsF1]
       simp only [map_mul, map_inv₀, map_pow, hw_a0, hw_a1, hw_b, hw_f1, evenQ_one_eq]; field_simp,
    by dsimp only [jnsF0, jnsF1]
       simp only [map_mul, map_inv₀, hw_a1, hw_b, hw_f0, evenQ_one_eq]; field_simp,
    by dsimp only [jnsF2]
       simp only [map_div₀, map_mul, map_pow, hw_a0, hw_a1, hw_b, hw_f0, hw_f1, evenQ_one_eq]
       field_simp⟩

/-- Explicit action of ${\bm \pi} = r$ on the JNS2015 parameters and variables
(`main.tex:1135-1156`). -/
theorem evenBiratRepN1_r_jns (K : Type*) [Field K] :
    let σ := evenBiratRepN1 K ExtendedAffineA1ProdA1Group.r
    σ (jnsA0 K) = (jnsA1 K)⁻¹ ∧ σ (jnsA1 K) = (jnsA0 K)⁻¹ ∧
    σ (jnsB K) = (jnsQ K)⁻¹ * jnsB K ∧ σ (jnsQ K) = (jnsQ K)⁻¹ ∧
    σ (jnsF0 K) = jnsF0 K ∧ σ (jnsF1 K) = jnsA0 K * jnsF2 K * (jnsF0 K + 1) / jnsB K ∧
    σ (jnsF2 K) = jnsB K * jnsF1 K / (jnsA0 K * (jnsF0 K + 1)) := by
  intro σ
  have hσ : σ = evenBiratR K 1 le_rfl := evenBiratRepN1_r K
  have ha0 := evenA_ne_zero K 1 0; have ha1 := evenA_ne_zero K 1 1; have hb := evenB_ne_zero K 1
  have hf0 := evenF_ne_zero K 1 0; have hf1 := evenF_ne_zero K 1 1
  have hr_a0 : σ (evenA K 1 0) = (evenA K 1 1)⁻¹ := by rw [hσ, evenBiratR_evenA]; rfl
  have hr_a1 : σ (evenA K 1 1) = (evenA K 1 0)⁻¹ := by rw [hσ, evenBiratR_evenA]; rfl
  have hr_b : σ (evenB K 1) = evenQ K 1 ^ 3 * evenB K 1 := by rw [hσ, evenBiratR_evenB]
  have hr_q : σ (evenQ K 1) = (evenQ K 1)⁻¹ := by rw [hσ, evenBiratR_evenQ]
  have hr_f0 : σ (evenF K 1 0) = -(evenF K 1 0)⁻¹ - evenB K 1 * evenA K 1 0 ^ 2 * evenA K 1 1 /
      (evenF K 1 0 * evenF K 1 1) := by
    rw [hσ]; change evenBiratR K 1 le_rfl (evenF K 1 ⟨0, by decide⟩) = _
    rw [evenBiratR_evenF_zero K 1 le_rfl, evenPiCoeff_one_eq]; simp [Fin.prod_univ_two]
  have hr_f1 : σ (evenF K 1 1) = evenF K 1 1 := by
    rw [hσ]; exact evenBiratR_evenF_succ K 1 le_rfl ⟨0, by decide⟩
  have hnum : evenF K 1 1 + evenA K 1 0 ^ 2 * evenA K 1 1 * evenB K 1 ≠ 0 := by
    let P : MvPolynomial (EvenVar 1) K := MvPolynomial.X (Sum.inr (Sum.inr 1)) +
      MvPolynomial.X (Sum.inl 0) ^ 2 * MvPolynomial.X (Sum.inl 1) *
        MvPolynomial.X (Sum.inr (Sum.inl ()))
    have hP : P ≠ 0 := mvPolynomial_ne_zero_of_eval_ne_zero P (evalEven 0 0 1) (by
      simp only [P, map_add, map_mul, map_pow, MvPolynomial.eval_X, evalEven_inl, evalEven_inr_inl,
        evalEven_inr_inr]; simp)
    simpa [P, evenA_def, evenB_def, evenF_def, MvPolynomial.fractionRingX_apply] using
      algebraMap_mvPolynomial_ne_zero P hP
  have hrew : jnsF0 K + 1 = (evenF K 1 1 + evenA K 1 0 ^ 2 * evenA K 1 1 * evenB K 1) /
      (evenA K 1 0 ^ 2 * evenA K 1 1 * evenB K 1) := by dsimp only [jnsF0]; field_simp
  refine ⟨by dsimp only [jnsA0, jnsA1]; rw [map_pow, hr_a0, inv_pow],
    by dsimp only [jnsA0, jnsA1]; rw [map_pow, hr_a1, inv_pow],
    by dsimp only [jnsB, jnsQ]
       simp only [map_neg, map_mul, map_pow, hr_a0, hr_a1, hr_b, evenQ_one_eq]; field_simp,
    by dsimp only [jnsQ]; rw [map_pow, hr_q, inv_pow],
    by dsimp only [jnsF0]
       simp only [map_mul, map_inv₀, map_pow, hr_a0, hr_a1, hr_b, hr_f1, evenQ_one_eq]; field_simp,
    by dsimp only [jnsF1, jnsA0, jnsF2, jnsF0, jnsB]
       simp only [map_mul, map_inv₀, hr_a1, hr_b, hr_f0, evenQ_one_eq]; field_simp; ring,
    by rw [hrew]; dsimp only [jnsF2, jnsB, jnsF1, jnsA0]
       simp only [map_div₀, map_mul, map_pow, hr_a0, hr_a1, hr_b, hr_f0, hr_f1, evenQ_one_eq]
       field_simp [ha0, ha1, hb, hf0, hf1, hnum]; rw [← div_neg]; congr 1; ring⟩

/-- Parameter and variable action of ${\bm s}_0 = r s_1 r$ and ${\bm w}_0 = r w_1 r$ in the
JNS2015 correspondence (`main.tex:1135-1156`). -/
theorem evenBiratRepN1_s0_w0_jns (K : Type*) [Field K] :
    let σ0 := evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.s 0)
    let ω0 := evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.w 0)
    (σ0 (jnsA0 K) = (jnsA0 K)⁻¹ ∧ σ0 (jnsA1 K) = jnsA0 K ^ 2 * jnsA1 K ∧
      σ0 (jnsB K) = (jnsA0 K)⁻¹ * jnsB K ∧ σ0 (jnsQ K) = jnsQ K) ∧
    (ω0 (jnsA0 K) = (jnsA0 K)⁻¹ ∧ ω0 (jnsA1 K) = (jnsA1 K)⁻¹ ∧
      ω0 (jnsB K) = (jnsA0 K)⁻¹ * jnsB K ∧ ω0 (jnsQ K) = (jnsQ K)⁻¹ ∧
      ω0 (jnsF0 K) = jnsA0 K * jnsF2 K * (jnsF0 K + 1) / jnsB K) := by
  intro σ0 ω0
  have hrr : ExtendedAffineA1ProdA1Group.r * ExtendedAffineA1ProdA1Group.r = 1 := by
    rw [← sq]; exact ExtendedAffineA1ProdA1Group.r_sq
  have hσ0 : σ0 = evenBiratRepN1 K ExtendedAffineA1ProdA1Group.r *
      evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.s 1) *
      evenBiratRepN1 K ExtendedAffineA1ProdA1Group.r := by
    rw [← map_mul, ← map_mul, ExtendedAffineA1ProdA1Group.r_mul_s_one, mul_assoc, hrr, mul_one]
  have hω0 : ω0 = evenBiratRepN1 K ExtendedAffineA1ProdA1Group.r *
      evenBiratRepN1 K (ExtendedAffineA1ProdA1Group.w 1) *
      evenBiratRepN1 K ExtendedAffineA1ProdA1Group.r := by
    rw [← map_mul, ← map_mul, ExtendedAffineA1ProdA1Group.r_mul_w_one, mul_assoc, hrr, mul_one]
  obtain ⟨hs1_a0, hs1_a1, hs1_b, hs1_q, _, _, _⟩ := evenBiratRepN1_s1_jns K
  obtain ⟨hw1_a0, hw1_a1, hw1_b, hw1_q, hw1_f0, _, _⟩ := evenBiratRepN1_w1_jns K
  obtain ⟨hr_a0, hr_a1, hr_b, hr_q, hr_f0, hr_f1, _⟩ := evenBiratRepN1_r_jns K
  have hA0 : jnsA0 K ≠ 0 := pow_ne_zero 4 (evenA_ne_zero K 1 0)
  have hA1 : jnsA1 K ≠ 0 := pow_ne_zero 4 (evenA_ne_zero K 1 1)
  have hQ : jnsQ K ≠ 0 := pow_ne_zero 4 (evenQ_ne_zero K 1)
  refine ⟨⟨by simp only [hσ0, AlgEquiv.mul_apply, hr_a0, map_inv₀, hs1_a1, inv_inv, hr_a1],
    by simp only [hσ0, AlgEquiv.mul_apply, hr_a1, map_inv₀, hs1_a0, map_mul, map_pow, hr_a0,
        mul_inv, inv_pow, inv_inv]; ring,
    by simp only [hσ0, AlgEquiv.mul_apply, hr_b, map_mul, map_inv₀, hs1_q, hs1_b, hr_q, hr_a1,
        inv_inv]; field_simp,
    by simp only [hσ0, AlgEquiv.mul_apply, hr_q, map_inv₀, hs1_q, inv_inv]⟩,
    ⟨by simp only [hω0, AlgEquiv.mul_apply, hr_a0, map_inv₀, hw1_a1, inv_inv, hr_a1],
    by simp only [hω0, AlgEquiv.mul_apply, hr_a1, map_inv₀, hw1_a0, inv_inv, hr_a0],
    by simp only [hω0, AlgEquiv.mul_apply, hr_b, map_mul, map_inv₀, hw1_q, hw1_b, hr_q, hr_a0,
        inv_inv]; rw [← jnsA0_mul_jnsA1 K]; field_simp,
    by simp only [hω0, AlgEquiv.mul_apply, hr_q, map_inv₀, hw1_q, inv_inv],
    by simp only [hω0, AlgEquiv.mul_apply, hr_f0, hw1_f0, hr_f1]⟩⟩

end JNS2015Correspondence

section TranslationsAndShift

/-- Identification of `evenBiratRep (tHat0Gen (2 * N))` with $(\pi^{2N})^{-1}$. -/
theorem evenBiratRep_tHat0_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (tHat0Gen (2 * N)) = (evenBiratPi K N hN ^ (2 * N))⁻¹ := by
  rw [tHat0Gen_def, map_inv, map_pow, evenBiratRep_piGen]

/-- Action of $\hat{T}_0 = \pi^{-2N}$ on $a_j$: $\hat{T}_0(a_j) = a_j$ (`main.tex:1379`). -/
@[simp] theorem evenBiratRep_tHat0_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N)) :
    evenBiratRep K N hN (tHat0Gen (2 * N)) (evenA K N j) = evenA K N j := by
  rw [evenBiratRep_tHat0_eq]
  change (evenBiratPi K N hN ^ (2 * N)).symm (evenA K N j) = evenA K N j
  rw [AlgEquiv.symm_apply_eq, evenBiratPi_pow_evenA]; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]

/-- Action of $\hat{T}_0 = \pi^{-2N}$ on $b$: $\hat{T}_0(b) = q^{-2N} b$ (`main.tex:1379`). -/
@[simp] theorem evenBiratRep_tHat0_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (tHat0Gen (2 * N)) (evenB K N) = (evenQ K N ^ (2 * N))⁻¹ * evenB K N := by
  rw [evenBiratRep_tHat0_eq]
  change (evenBiratPi K N hN ^ (2 * N)).symm (evenB K N) = _
  rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, map_pow, evenBiratPi_pow_evenQ,
    evenBiratPi_pow_evenB, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (evenQ_ne_zero K N)),
    one_mul]

/-- Action of $\hat{T}_0 = \pi^{-2N}$ on $q$: $\hat{T}_0(q) = q$ (`main.tex:1379`). -/
@[simp] theorem evenBiratRep_tHat0_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (tHat0Gen (2 * N)) (evenQ K N) = evenQ K N := by
  rw [evenBiratRep_tHat0_eq]
  change (evenBiratPi K N hN ^ (2 * N)).symm (evenQ K N) = _
  rw [AlgEquiv.symm_apply_eq, evenBiratPi_pow_evenQ]

/-- Action of $\hat{T}_0$ on `evenPiCoeff`: $\hat{T}_0(C) = q^{-2N} C$. -/
theorem evenBiratRep_tHat0_evenPiCoeff (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN (tHat0Gen (2 * N)) (evenPiCoeff K N hN) =
      (evenQ K N ^ (2 * N))⁻¹ * evenPiCoeff K N hN := by
  rw [evenPiCoeff_def, map_mul, map_mul, map_pow, map_prod,
    evenBiratRep_tHat0_evenB, evenBiratRep_tHat0_evenA]
  rw [Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, evenBiratRep_tHat0_evenA]]; ring

private noncomputable def evenSChain (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (m : ℕ) (hm : m ≤ 2 * N - 1) : RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N) :=
  ((List.range m).map (fun k ↦
    if hk : k < m then evenBiratS K N hN ⟨m - 1 - k, by omega⟩ else 1)).prod

private lemma evenSChain_succ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (m : ℕ) (hm : m + 1 ≤ 2 * N - 1) :
    evenSChain K N hN (m + 1) hm =
      evenBiratS K N hN ⟨m, by omega⟩ * evenSChain K N hN m (by omega) := by
  unfold evenSChain
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_zero]
  congr 1; congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk
  simp only [Function.comp_apply, show k + 1 < m + 1 by omega, hk, ↓reduceDIte]
  congr 1; ext; dsimp; omega

private lemma evenSChain_full_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    evenBiratRep K N hN
        (((List.range (2 * N - 1)).map (fun k ↦ sGen ⟨2 * N - 1 - k, by omega⟩)).prod) =
      evenSChain K N hN (2 * N - 1) le_rfl := by
  rw [map_list_prod, List.map_map]; unfold evenSChain; congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk; simp only [Function.comp_apply, hk, ↓reduceDIte]
  rw [show (⟨2 * N - 1 - k, by omega⟩ : Fin (2 * N)) =
      ⟨(⟨2 * N - 1 - 1 - k, by omega⟩ : Fin (2 * N - 1)).1 + 1, by omega⟩ by ext; dsimp; omega,
    evenBiratRep_sGen_succ]

/-- Action of the lattice translations $T_{i+1}$ (`tGen _ i`) on $q$: $T_{i+1}(q) = q$
(`main.tex:1169-1170, 1377`). -/
@[simp] theorem evenBiratRep_tGen_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N)) :
    evenBiratRep K N hN (tGen (n := 2 * N) (by omega) i) (evenQ K N) = evenQ K N := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [tGen_zero, map_mul, evenBiratRep_piGen, evenSChain_full_eq, AlgEquiv.mul_apply]
    have hq : ∀ k (hk : k ≤ 2 * N - 1), evenSChain K N hN k hk (evenQ K N) = evenQ K N := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk => rw [evenSChain_succ, AlgEquiv.mul_apply, ihk (by omega), evenBiratS_evenQ]
    rw [hq (2 * N - 1) le_rfl, evenBiratPi_evenQ]
  | succ m ih =>
    rw [tGen_succ, map_mul, map_mul, map_inv, evenBiratRep_piGen, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, evenBiratPi_inv_evenQ, ih (by omega), evenBiratPi_evenQ]

/-- Action of the lattice translations $T_{i+1}$ (`tGen _ i`) on $b$: $T_{i+1}(b) = q b$
(`main.tex:1169-1170, 1377`). -/
@[simp] theorem evenBiratRep_tGen_evenB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N)) :
    evenBiratRep K N hN (tGen (n := 2 * N) (by omega) i) (evenB K N) =
      evenQ K N * evenB K N := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [tGen_zero, map_mul, evenBiratRep_piGen, evenSChain_full_eq, AlgEquiv.mul_apply]
    have hb : ∀ k (hk : k ≤ 2 * N - 1), evenSChain K N hN k hk (evenB K N) = evenB K N := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk => rw [evenSChain_succ, AlgEquiv.mul_apply, ihk (by omega), evenBiratS_evenB]
    rw [hb (2 * N - 1) le_rfl, evenBiratPi_evenB]
  | succ m ih =>
    rw [tGen_succ, map_mul, map_mul, map_inv, evenBiratRep_piGen, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, evenBiratPi_inv_evenB, map_mul, map_inv₀, evenBiratRep_tGen_evenQ,
      ih (by omega), map_mul, map_mul, map_inv₀, evenBiratPi_evenQ, evenBiratPi_evenB]
    have hq := evenQ_ne_zero K N; field_simp

private noncomputable def evenAMod (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (r : ℕ) :
    RatFun K (EvenVar N) :=
  evenA K N ⟨r % (2 * N), Nat.mod_lt _ (by omega)⟩

private lemma evenAMod_eq_of_lt {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) {r : ℕ}
    (hr : r < 2 * N) : evenAMod K N hN r = evenA K N ⟨r, hr⟩ := by
  unfold evenAMod; congr 1; ext; exact Nat.mod_eq_of_lt hr

private lemma prod_Ico_evenAMod_eq_evenQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (∏ r ∈ Finset.Ico 0 (2 * N), evenAMod K N hN r) = evenQ K N := by
  rw [← Finset.range_eq_Ico, ← Fin.prod_univ_eq_prod_range, evenQ_def]
  exact Finset.prod_congr rfl fun j _ ↦ evenAMod_eq_of_lt hN j.isLt

private lemma evenSChain_congr {K : Type*} [Field K] {N : ℕ} (hN : 1 ≤ N) {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (hm₁ : m₁ ≤ 2 * N - 1) (hm₂ : m₂ ≤ 2 * N - 1) :
    evenSChain K N hN m₁ hm₁ = evenSChain K N hN m₂ hm₂ := by subst h; rfl

private lemma evenBiratS_evenA_of_ge_two (K : Type*) [Field K] (N : ℕ) (hN2 : 2 ≤ N)
    (u : ℕ) (hu : u ≤ 2 * N - 2) (r : Fin (2 * N)) :
    evenBiratS K N (by omega) ⟨u, by omega⟩ (evenA K N r) =
      if r.1 = u + 1 then (evenA K N ⟨u + 1, by omega⟩)⁻¹
      else if r.1 = u ∨ r.1 = (u + 2) % (2 * N) then evenA K N r * evenA K N ⟨u + 1, by omega⟩
      else evenA K N r := by
  have hr := r.isLt; rw [evenBiratS_evenA]
  have heq : r = ⟨u + 1, by omega⟩ ↔ r.1 = u + 1 := by simp [Fin.ext_iff]
  by_cases h1 : r.1 = u + 1
  · rw [ite_eq_left (heq.mpr h1), ite_eq_left h1]
  · rw [ite_eq_right (mt heq.mp h1), ite_eq_right h1]
    have hmod2 : (u + 2) % (2 * N) = if u + 2 < 2 * N then u + 2 else 0 := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show u + 2 = 2 * N by omega, Nat.mod_self]
    have hexp : evenSExp N ⟨u + 1, by omega⟩ r =
        if r.1 = u ∨ r.1 = (u + 2) % (2 * N) then 1 else 0 := by
      simp only [evenSExp_def, show u + 1 + 1 = u + 2 by omega, hmod2, evenModSucc_eq_ite hr]
      by_cases hlt : u + 2 < 2 * N <;> by_cases hr2 : r.1 + 1 < 2 * N <;>
        simp only [hlt, hr2, ↓reduceIte] <;> split_ifs <;> first | contradiction | omega
    rw [hexp]; split_ifs <;> simp

private lemma evenBiratS_prod_Ico (K : Type*) [Field K] (N : ℕ) (hN2 : 2 ≤ N)
    (c m : ℕ) (hc : c ≤ m) (hm : m ≤ 2 * N - 3) :
    evenBiratS K N (by omega) ⟨m, by omega⟩
        (∏ r ∈ Finset.Ico c (m + 1), evenAMod K N (by omega) r) =
      ∏ r ∈ Finset.Ico c (m + 2), evenAMod K N (by omega) r := by
  have hN : 1 ≤ N := by omega
  have hmod : (m + 2) % (2 * N) = m + 2 := Nat.mod_eq_of_lt (by omega)
  rw [Finset.prod_Ico_succ_top hc, map_mul, map_prod]
  have hfix : (∏ r ∈ Finset.Ico c m, evenBiratS K N hN ⟨m, by omega⟩ (evenAMod K N hN r)) =
      ∏ r ∈ Finset.Ico c m, evenAMod K N hN r :=
    Finset.prod_congr rfl fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      rw [evenAMod_eq_of_lt hN (by omega), evenBiratS_evenA_of_ge_two K N hN2 m (by omega), hmod,
        ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
  have hlast : evenBiratS K N hN ⟨m, by omega⟩ (evenAMod K N hN m) =
      evenAMod K N hN m * evenAMod K N hN (m + 1) := by
    rw [evenAMod_eq_of_lt hN (by omega), evenAMod_eq_of_lt hN (by omega),
      evenBiratS_evenA_of_ge_two K N hN2 m (by omega), hmod,
      ite_eq_right (by dsimp; omega), ite_eq_left (Or.inl rfl)]
  rw [hfix, hlast, ← mul_assoc, ← Finset.prod_Ico_succ_top hc,
    ← Finset.prod_Ico_succ_top (show c ≤ m + 1 by omega)]

private lemma evenSChain_prefix_evenA (K : Type*) [Field K] (N : ℕ) (hN2 : 2 ≤ N)
    (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * N - 2) (j : Fin (2 * N)) :
    evenSChain K N (by omega) m (by omega) (evenA K N j) =
      if j.1 = 0 then ∏ r ∈ Finset.Ico 0 (m + 1), evenAMod K N (by omega) r
      else if j.1 = 1 then (∏ r ∈ Finset.Ico 1 (m + 1), evenAMod K N (by omega) r)⁻¹
      else if j.1 ≤ m then evenA K N ⟨j.1 - 1, by omega⟩
      else if j.1 = m + 1 then evenA K N ⟨m, by omega⟩ * evenA K N ⟨m + 1, by omega⟩
      else evenA K N j := by
  have hN : 1 ≤ N := by omega
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · rw [evenSChain_succ, show evenSChain K N hN 0 (by omega) = 1 from rfl, mul_one,
        evenBiratS_evenA_of_ge_two K N hN2 0 (by omega),
        Nat.mod_eq_of_lt (show 0 + 2 < 2 * N by omega)]
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_right (by omega), ite_eq_left (Or.inl hj0), ite_eq_left hj0,
          Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega),
          Finset.Ico_self, Finset.prod_empty, one_mul,
          evenAMod_eq_of_lt hN (by omega), evenAMod_eq_of_lt hN (by omega),
          show j = ⟨0, by omega⟩ from Fin.ext hj0]
      · by_cases hj1 : j.1 = 1
        · rw [ite_eq_left hj1, ite_eq_right hj0, ite_eq_left hj1,
            Finset.prod_Ico_succ_top (by omega), Finset.Ico_self, Finset.prod_empty, one_mul,
            evenAMod_eq_of_lt hN (by omega)]
        · by_cases hj2 : j.1 = 2
          · rw [ite_eq_right (by omega), ite_eq_left (Or.inr hj2), ite_eq_right hj0,
              ite_eq_right hj1, ite_eq_right (by omega), ite_eq_left hj2,
              show j = ⟨2, by omega⟩ from Fin.ext hj2, mul_comm]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hj0,
              ite_eq_right hj1, ite_eq_right (by omega), ite_eq_right hj2]
    · rw [evenSChain_succ, AlgEquiv.mul_apply, ih (by omega) (by omega)]
      have hmod : (m + 2) % (2 * N) = m + 2 := Nat.mod_eq_of_lt (by omega)
      have ha_m1 := evenA_ne_zero K N ⟨m + 1, by omega⟩
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0, ite_eq_left hj0]
        exact evenBiratS_prod_Ico K N hN2 0 m (by omega) (by omega)
      · by_cases hj1 : j.1 = 1
        · rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right hj0, ite_eq_left hj1, map_inv₀,
            evenBiratS_prod_Ico K N hN2 1 m (by omega) (by omega)]
        · by_cases hjm : j.1 ≤ m
          · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_left hjm, ite_eq_right hj0,
              ite_eq_right hj1, ite_eq_left (show j.1 ≤ m + 1 by omega),
              evenBiratS_evenA_of_ge_two K N hN2 m (by omega), hmod,
              ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
          · by_cases hjeq : j.1 = m + 1
            · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hjm, ite_eq_left hjeq,
                ite_eq_right hj0, ite_eq_right hj1, ite_eq_left (show j.1 ≤ m + 1 by omega),
                map_mul, evenBiratS_evenA_of_ge_two K N hN2 m (by omega),
                evenBiratS_evenA_of_ge_two K N hN2 m (by omega), hmod,
                ite_eq_right (by dsimp; omega), ite_eq_left (Or.inl rfl), ite_eq_left rfl,
                mul_assoc, mul_inv_cancel₀ ha_m1, mul_one]
              congr 1; ext; dsimp; omega
            · by_cases hjeq2 : j.1 = m + 2
              · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hjm, ite_eq_right hjeq,
                  ite_eq_right hj0, ite_eq_right hj1, ite_eq_right (by omega), ite_eq_left hjeq2,
                  show j = ⟨m + 2, by omega⟩ from Fin.ext hjeq2,
                  evenBiratS_evenA_of_ge_two K N hN2 m (by omega), hmod,
                  ite_eq_right (by dsimp; omega), ite_eq_left (Or.inr rfl), mul_comm]
              · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hjm, ite_eq_right hjeq,
                  ite_eq_right hj0, ite_eq_right hj1, ite_eq_right (by omega), ite_eq_right hjeq2,
                  evenBiratS_evenA_of_ge_two K N hN2 m (by omega), hmod,
                  ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma evenBiratRep_tGen_zero_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N)) :
    evenBiratRep K N hN (tGen (n := 2 * N) (by omega) ⟨0, by omega⟩) (evenA K N j) =
      if j = ⟨0, by omega⟩ then evenQ K N * evenA K N ⟨0, by omega⟩
      else if j = ⟨1, by omega⟩ then (evenQ K N)⁻¹ * evenA K N ⟨1, by omega⟩
      else evenA K N j := by
  rw [tGen_zero, map_mul, evenBiratRep_piGen, evenSChain_full_eq, AlgEquiv.mul_apply]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · have hchain : evenSChain K 1 le_rfl 1 le_rfl = evenBiratS K 1 le_rfl ⟨0, by decide⟩ := by
      rw [evenSChain_succ, show evenSChain K 1 le_rfl 0 (by omega) = 1 from rfl, mul_one]
    rw [hchain, evenBiratS_evenA]
    fin_cases j
    · dsimp only
      rw [ite_eq_right (by decide), ite_eq_left rfl, map_mul, map_pow, evenBiratPi_evenA,
        evenBiratPi_evenA, evenQ_one_eq]
      change evenA K 1 1 * evenA K 1 0 ^ 2 = evenA K 1 0 * evenA K 1 1 * evenA K 1 0; ring
    · dsimp only
      rw [ite_eq_left rfl, ite_eq_right (fun h ↦ by simp at h), ite_eq_left rfl, map_inv₀,
        evenBiratPi_evenA, evenQ_one_eq]
      change (evenA K 1 0)⁻¹ = (evenA K 1 0 * evenA K 1 1)⁻¹ * evenA K 1 1
      have ha0 := evenA_ne_zero K 1 0; have ha1 := evenA_ne_zero K 1 1; field_simp
  · have hstep : evenSChain K N hN (2 * N - 1) le_rfl =
        evenBiratS K N hN ⟨2 * N - 2, by omega⟩ * evenSChain K N hN (2 * N - 2) (by omega) := by
      rw [evenSChain_congr hN (show 2 * N - 1 = (2 * N - 2) + 1 by omega) le_rfl (by omega),
        evenSChain_succ]
    rw [hstep, AlgEquiv.mul_apply, evenSChain_prefix_evenA K N hN2 (2 * N - 2) (by omega) le_rfl j]
    have hmod0 : (2 * N - 2 + 2) % (2 * N) = 0 := by
      rw [show 2 * N - 2 + 2 = 2 * N by omega, Nat.mod_self]
    have hlast_idx : 2 * N - 2 + 1 = 2 * N - 1 := by omega
    have ha_last := evenA_ne_zero K N ⟨2 * N - 1, by omega⟩
    have hs_last : ∀ r : Fin (2 * N), evenBiratS K N hN ⟨2 * N - 2, by omega⟩ (evenA K N r) =
        if r.1 = 2 * N - 1 then (evenA K N ⟨2 * N - 1, by omega⟩)⁻¹
        else if r.1 = 2 * N - 2 ∨ r.1 = 0 then evenA K N r * evenA K N ⟨2 * N - 1, by omega⟩
        else evenA K N r := fun r ↦ by
      simpa only [hlast_idx, hmod0] using evenBiratS_evenA_of_ge_two K N hN2 (2 * N - 2) le_rfl r
    have htail_act : evenBiratS K N hN ⟨2 * N - 2, by omega⟩
          (∏ r ∈ Finset.Ico 1 (2 * N - 1), evenAMod K N hN r) =
        ∏ r ∈ Finset.Ico 1 (2 * N), evenAMod K N hN r := by
      have h1 : Finset.Ico 1 (2 * N - 1) = Finset.Ico 1 ((2 * N - 2) + 1) := by congr 1; omega
      have h2 : Finset.Ico 1 (2 * N) = Finset.Ico 1 ((2 * N - 1) + 1) := by congr 1; omega
      rw [h1, Finset.prod_Ico_succ_top (by omega), map_mul, map_prod]
      have hfix : (∏ r ∈ Finset.Ico 1 (2 * N - 2),
          evenBiratS K N hN ⟨2 * N - 2, by omega⟩ (evenAMod K N hN r)) =
          ∏ r ∈ Finset.Ico 1 (2 * N - 2), evenAMod K N hN r :=
        Finset.prod_congr rfl fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          rw [evenAMod_eq_of_lt hN (by omega), hs_last, ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega)]
      have hl : evenBiratS K N hN ⟨2 * N - 2, by omega⟩ (evenAMod K N hN (2 * N - 2)) =
          evenAMod K N hN (2 * N - 2) * evenAMod K N hN (2 * N - 1) := by
        rw [evenAMod_eq_of_lt hN (by omega), evenAMod_eq_of_lt hN (by omega), hs_last,
          ite_eq_right (by dsimp; omega), ite_eq_left (Or.inl rfl)]
      rw [hfix, hl, ← mul_assoc, ← Finset.prod_Ico_succ_top (by omega), ← h1, h2,
        Finset.prod_Ico_succ_top (by omega)]
    have hQ_tail : (∏ r ∈ Finset.Ico 1 (2 * N), evenAMod K N hN r) =
        evenQ K N * (evenA K N ⟨0, by omega⟩)⁻¹ := by
      have hsplit := Finset.prod_Ico_consecutive (f := evenAMod K N hN)
        (show 0 ≤ 1 by omega) (show 1 ≤ 2 * N by omega)
      rw [prod_Ico_evenAMod_eq_evenQ K N hN, Finset.prod_Ico_succ_top (by omega),
        Finset.Ico_self, Finset.prod_empty, one_mul, evenAMod_eq_of_lt hN (by omega)] at hsplit
      have ha0 := evenA_ne_zero K N ⟨0, by omega⟩
      rw [← hsplit]; field_simp
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, ite_eq_left (Fin.ext hj0)]
      have hsplit := Finset.prod_Ico_consecutive (f := evenAMod K N hN)
        (show 0 ≤ 1 by omega) (show 1 ≤ 2 * N - 1 by omega)
      rw [hlast_idx, ← hsplit, Finset.prod_Ico_succ_top (by omega), Finset.Ico_self,
        Finset.prod_empty, one_mul, evenAMod_eq_of_lt hN (by omega), map_mul, hs_last,
        ite_eq_right (by dsimp; omega), ite_eq_left (Or.inr rfl), htail_act, hQ_tail]
      have ha0 := evenA_ne_zero K N ⟨0, by omega⟩
      rw [show evenA K N ⟨0, by omega⟩ * evenA K N ⟨2 * N - 1, by omega⟩ *
            (evenQ K N * (evenA K N ⟨0, by omega⟩)⁻¹) =
          evenQ K N * evenA K N ⟨2 * N - 1, by omega⟩ by field_simp,
        map_mul, evenBiratPi_evenQ, evenBiratPi_evenA]
      congr 2; ext; dsimp; rw [show 2 * N - 1 + 1 = 2 * N by omega, Nat.mod_self]
    · by_cases hj1 : j.1 = 1
      · rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right (fun h ↦ hj0 (congrArg Fin.val h)),
          ite_eq_left (Fin.ext hj1), hlast_idx, map_inv₀, htail_act, hQ_tail, mul_inv, inv_inv,
          map_mul, map_inv₀, evenBiratPi_evenQ, evenBiratPi_evenA]
        congr 2; ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
      · have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
        have hne1 : j ≠ ⟨1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
        by_cases hjm : j.1 ≤ 2 * N - 2
        · rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_left hjm, ite_eq_right hne0,
            ite_eq_right hne1, hs_last, ite_eq_right (by dsimp; omega),
            ite_eq_right (by dsimp; omega), evenBiratPi_evenA]
          congr 1; ext; dsimp; rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.isLt]
        · have hjl : j.1 = 2 * N - 1 := by omega
          rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hjm, ite_eq_left (by omega),
            ite_eq_right hne0, ite_eq_right hne1, map_mul, hs_last, hs_last,
            ite_eq_right (by dsimp; omega), ite_eq_left (Or.inl rfl),
            ite_eq_left (by dsimp; omega), mul_assoc, mul_inv_cancel₀ ha_last, mul_one,
            evenBiratPi_evenA]
          congr 1; ext; dsimp; rw [hlast_idx, Nat.mod_eq_of_lt (by omega), hjl]

/-- Action of the lattice translations $T_{i+1}$ (`tGen _ i`, $i = 0, \dots, 2N - 1$) on $a_j$
(`main.tex:1169-1170, 1370-1376`). -/
theorem evenBiratRep_tGen_evenA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i j : Fin (2 * N)) :
    evenBiratRep K N hN (tGen (n := 2 * N) (by omega) i) (evenA K N j) =
      if j = i then evenQ K N * evenA K N j
      else if j.1 = (i.1 + 1) % (2 * N) then (evenQ K N)⁻¹ * evenA K N j
      else evenA K N j := by
  rcases i with ⟨m, hm⟩
  induction m generalizing j with
  | zero =>
    rw [evenBiratRep_tGen_zero_evenA]
    have h1 : (0 + 1) % (2 * N) = 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hj0 : j = ⟨0, by omega⟩
    · simp [hj0]
    · by_cases hj1 : j = ⟨1, by omega⟩
      · simp [hj1, h1]
      · simp [hj0, hj1, show j.1 ≠ 1 from fun h ↦ hj1 (Fin.ext h), h1]
  | succ m ih =>
    rw [tGen_succ, map_mul, map_mul, map_inv, evenBiratRep_piGen, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, evenBiratPi_inv_evenA]
    set j' : Fin (2 * N) := ⟨(j.1 + (2 * N - 1)) % (2 * N), Nat.mod_lt _ (by omega)⟩
    have ihm := ih j' (by omega)
    rw [ihm]
    have hpi_j' : evenBiratPi K N hN (evenA K N j') = evenA K N j := by
      rw [← evenBiratPi_inv_evenA K N hN j]; exact AlgEquiv.apply_symm_apply _ _
    have hj'_val : j'.1 = if j.1 = 0 then 2 * N - 1 else j.1 - 1 := by
      dsimp only [j']; have hj := j.isLt; split_ifs with hj0
      · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show j.1 + (2 * N - 1) = (j.1 - 1) + 2 * N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hiff0 : j' = ⟨m, by omega⟩ ↔ j = ⟨m + 1, hm⟩ := by
      have := j.isLt; simp only [Fin.ext_iff, hj'_val]; split_ifs <;> omega
    have hiff1 : j'.1 = (m + 1) % (2 * N) ↔ j.1 = (m + 1 + 1) % (2 * N) := by
      have := j.isLt
      rw [hj'_val, Nat.mod_eq_of_lt (show m + 1 < 2 * N by omega), evenModSucc_eq_ite hm]
      split_ifs <;> omega
    by_cases h1 : j = ⟨m + 1, hm⟩
    · rw [ite_eq_left (hiff0.mpr h1), ite_eq_left h1, map_mul, evenBiratPi_evenQ, hpi_j']
    · by_cases h2 : j.1 = (m + 1 + 1) % (2 * N)
      · rw [ite_eq_right (mt hiff0.mp h1), ite_eq_left (hiff1.mpr h2), ite_eq_right h1,
          ite_eq_left h2, map_mul, map_inv₀, evenBiratPi_evenQ, hpi_j']
      · rw [ite_eq_right (mt hiff0.mp h1), ite_eq_right (mt hiff1.mp h2), ite_eq_right h1,
          ite_eq_right h2, hpi_j']

end TranslationsAndShift

section QPainleveDerivationAndTheorem1

/-- Lemma `\label{eqn:dP_even}` (`main.tex:1386-1439`): for all `1 ≤ N`, the action of
$\hat{T}_0 = \pi^{-2N}$ on $f_1, \dots, f_{2N}$ satisfies the $2N$-component $q$-difference
system `\eqref{eqn:dP_even}`. -/
theorem evenBiratRep_tHat0_evenF (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N)) :
    let τ := evenBiratRep K N hN (tHat0Gen (2 * N))
    τ (evenF K N i) + (evenF K N i)⁻¹ =
      if hi : i.1 + 1 < 2 * N then
        (evenA K N ⟨i.1 + 1, hi⟩ ^ (2 * N))⁻¹ *
          (evenF K N ⟨i.1 + 1, hi⟩ + (τ (evenF K N ⟨i.1 + 1, hi⟩))⁻¹)
      else
        -((∏ k : Fin (2 * N - 1), evenA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) * evenB K N) /
          (∏ k : Fin (2 * N), evenF K N k) := by
  intro τ; set π := evenBiratPi K N hN
  have hτ_eq : τ = (π ^ (2 * N))⁻¹ := evenBiratRep_tHat0_eq K N hN
  have hτ_inv : τ⁻¹ = π ^ (2 * N) := by rw [hτ_eq, inv_inv]
  have hpow2N : π ^ (2 * N) = π * π ^ (2 * N - 1) := by
    rw [← pow_succ', show 2 * N - 1 + 1 = 2 * N by omega]
  have hpi_comm : ∀ (m : ℕ) (x : RatFun K (EvenVar N)), (π ^ m) (τ x) = τ ((π ^ m) x) := by
    intro m x; rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
    refine DFunLike.congr_fun (F := RatFun K (EvenVar N) ≃ₐ[K] RatFun K (EvenVar N)) ?_ x
    have hc : π ^ m * π ^ (2 * N) = π ^ (2 * N) * π ^ m := by rw [← pow_add, ← pow_add, add_comm]
    rw [hτ_eq, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hc, mul_assoc, mul_inv_cancel, mul_one]
  have hpi_pow_f0 : (π ^ (2 * N - 1)) (evenF K N ⟨0, by omega⟩) =
      evenF K N ⟨2 * N - 1, by omega⟩ := by
    simpa [zero_add] using evenBiratPi_pow_evenF K N hN (2 * N - 1) ⟨0, by omega⟩ (by dsimp; omega)
  have hstep1 : τ⁻¹ (evenF K N ⟨0, by omega⟩) + (evenF K N ⟨0, by omega⟩)⁻¹ =
      -(evenPiCoeff K N hN / ∏ k : Fin (2 * N), evenF K N k) := by
    rw [hτ_inv, hpow2N, AlgEquiv.mul_apply, hpi_pow_f0, evenBiratPi_evenF_last]; ring
  have hstep2 : evenF K N ⟨0, by omega⟩ + (τ (evenF K N ⟨0, by omega⟩))⁻¹ =
      -((evenQ K N ^ (2 * N))⁻¹ * evenPiCoeff K N hN / ∏ k : Fin (2 * N), τ (evenF K N k)) := by
    have h := congrArg τ hstep1
    have hτC : τ (evenPiCoeff K N hN) = (evenQ K N ^ (2 * N))⁻¹ * evenPiCoeff K N hN :=
      evenBiratRep_tHat0_evenPiCoeff K N hN
    have hτ_cancel : τ (τ⁻¹ (evenF K N ⟨0, by omega⟩)) = evenF K N ⟨0, by omega⟩ :=
      AlgEquiv.apply_symm_apply _ _
    simpa only [map_add, map_inv₀, map_neg, map_div₀, map_prod, hτ_cancel, hτC] using h
  by_cases hi : i.1 + 1 < 2 * N
  · rw [dite_eq_left hi]
    have hstep4 : τ (evenF K N ⟨0, by omega⟩) + (evenF K N ⟨0, by omega⟩)⁻¹ =
        (evenA K N ⟨1, by omega⟩ ^ (2 * N))⁻¹ *
          (evenF K N ⟨1, by omega⟩ + (τ (evenF K N ⟨1, by omega⟩))⁻¹) := by
      have h := congrArg π hstep2
      have hcomm1 : ∀ x, π (τ x) = τ (π x) := fun x ↦ by simpa [pow_one] using hpi_comm 1 x
      have hπQ : π (evenQ K N) = evenQ K N := evenBiratPi_evenQ K N hN
      have hπC : π (evenPiCoeff K N hN) = evenA K N ⟨1, by omega⟩ ^ (2 * N) * evenPiCoeff K N hN :=
        evenBiratPi_evenPiCoeff K N hN
      have hπf0 : π (evenF K N ⟨0, by omega⟩) = evenF K N ⟨1, by omega⟩ :=
        evenBiratPi_evenF_lt K N hN ⟨0, by omega⟩ (by dsimp; omega)
      have hf0 := evenF_ne_zero K N ⟨0, by omega⟩
      have hτf0 : τ (evenF K N ⟨0, by omega⟩) ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hf0
      have ha1 : evenA K N ⟨1, by omega⟩ ^ (2 * N) ≠ 0 := pow_ne_zero _ (evenA_ne_zero K N _)
      have hPτ : (∏ k : Fin (2 * N), τ (evenF K N k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦
          EmbeddingLike.map_ne_zero_iff.mpr (evenF_ne_zero K N k)
      have hpi_prod : π (∏ k : Fin (2 * N), τ (evenF K N k)) =
          evenF K N ⟨0, by omega⟩ * (τ (evenF K N ⟨0, by omega⟩))⁻¹ *
            ∏ k : Fin (2 * N), τ (evenF K N k) := by
        rw [map_prod, prod_fin_split_last (show 2 * N = (2 * N - 1) + 1 by omega)]
        have hinit : (∏ k : Fin (2 * N - 1), π (τ (evenF K N ⟨k.1, by omega⟩))) =
            ∏ k : Fin (2 * N - 1), τ (evenF K N ⟨k.1 + 1, by omega⟩) :=
          Finset.prod_congr rfl fun k _ ↦ by
            rw [hcomm1, evenBiratPi_evenF_lt K N hN ⟨k.1, by omega⟩ (by dsimp; omega)]
        have hlast_t : π (τ (evenF K N ⟨2 * N - 1, by omega⟩)) = evenF K N ⟨0, by omega⟩ := by
          rw [hcomm1, ← hpi_pow_f0, show π ((π ^ (2 * N - 1)) _) = (π * π ^ (2 * N - 1)) _ from rfl,
            ← hpow2N, ← hτ_inv]
          exact AlgEquiv.apply_symm_apply _ _
        rw [hinit, hlast_t, prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega)]
        field_simp
      simp only [map_add, map_inv₀, map_neg, map_div₀, map_mul, map_pow, hπQ, hπC, hcomm1, hπf0,
        hpi_prod] at h
      have hmul : evenF K N ⟨1, by omega⟩ + (τ (evenF K N ⟨1, by omega⟩))⁻¹ =
          evenA K N ⟨1, by omega⟩ ^ (2 * N) *
            (τ (evenF K N ⟨0, by omega⟩) + (evenF K N ⟨0, by omega⟩)⁻¹) := by
        rw [h, show -((evenQ K N ^ (2 * N))⁻¹ *
              (evenA K N ⟨1, by omega⟩ ^ (2 * N) * evenPiCoeff K N hN) /
              (evenF K N ⟨0, by omega⟩ * (τ (evenF K N ⟨0, by omega⟩))⁻¹ *
                ∏ k : Fin (2 * N), τ (evenF K N k))) =
            evenA K N ⟨1, by omega⟩ ^ (2 * N) *
              (τ (evenF K N ⟨0, by omega⟩) * (evenF K N ⟨0, by omega⟩)⁻¹) *
              (-((evenQ K N ^ (2 * N))⁻¹ * evenPiCoeff K N hN /
                ∏ k : Fin (2 * N), τ (evenF K N k))) by field_simp [hf0, hτf0, hPτ], ← hstep2]
        field_simp [hf0, hτf0]
      rw [hmul, inv_mul_cancel_left₀ ha1]
    have hπf0 : (π ^ i.1) (evenF K N ⟨0, by omega⟩) = evenF K N i := by
      simpa [zero_add] using evenBiratPi_pow_evenF K N hN i.1 ⟨0, by omega⟩ (by dsimp; omega)
    have hπf1 : (π ^ i.1) (evenF K N ⟨1, by omega⟩) = evenF K N ⟨i.1 + 1, hi⟩ := by
      simpa [show (⟨1 + i.1, by omega⟩ : Fin (2 * N)) = ⟨i.1 + 1, hi⟩ by ext; dsimp; omega] using
        evenBiratPi_pow_evenF K N hN i.1 ⟨1, by omega⟩ (by dsimp; omega)
    have hπa1 : (π ^ i.1) (evenA K N ⟨1, by omega⟩) = evenA K N ⟨i.1 + 1, hi⟩ := by
      simpa [show (⟨(1 + i.1) % (2 * N), Nat.mod_lt _ (by omega)⟩ : Fin (2 * N)) = ⟨i.1 + 1, hi⟩
        by ext; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega] using
        evenBiratPi_pow_evenA K N hN i.1 ⟨1, by omega⟩
    simpa only [map_add, map_inv₀, map_mul, map_pow, hpi_comm, hπf0, hπf1, hπa1] using
      congrArg (π ^ i.1) hstep4
  · rw [dite_eq_right hi, show i = ⟨2 * N - 1, by omega⟩ by ext; dsimp; omega]
    have hpi2N1_C : (π ^ (2 * N - 1)) ((evenQ K N ^ (2 * N))⁻¹ * evenPiCoeff K N hN) =
        evenPiCoeffW1 K N := by
      have hpi2N_a : ∀ j : Fin (2 * N), (π ^ (2 * N)) (evenA K N j) = evenA K N j := fun j ↦ by
        rw [evenBiratPi_pow_evenA]; congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]
      have hpowC : (π ^ (2 * N)) (evenPiCoeff K N hN) =
          evenQ K N ^ (2 * N) * evenPiCoeff K N hN := by
        rw [evenPiCoeff_def, map_mul, map_mul, map_pow, map_prod, evenBiratPi_pow_evenB, hpi2N_a,
          Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, hpi2N_a]]; ring
      rw [map_mul, map_inv₀, map_pow, evenBiratPi_pow_evenQ K N hN _,
        show π ^ (2 * N - 1) = π⁻¹ * π ^ (2 * N) by rw [hpow2N, inv_mul_cancel_left],
        AlgEquiv.mul_apply, hpowC, map_mul, map_pow, evenBiratPi_inv_evenQ,
        evenBiratPi_inv_evenPiCoeff, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (evenQ_ne_zero K N)), one_mul]
    have hrel : π ^ (2 * N - 1) * τ = π⁻¹ := by
      rw [hτ_eq, hpow2N, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    have hpi_prod : (π ^ (2 * N - 1)) (∏ k : Fin (2 * N), τ (evenF K N k)) =
        τ (evenF K N ⟨2 * N - 1, by omega⟩) * ∏ k : Fin (2 * N - 1), evenF K N ⟨k.1, by omega⟩ := by
      rw [map_prod, prod_fin_split_zero (show 2 * N = (2 * N - 1) + 1 by omega), hpi_comm,
        hpi_pow_f0]
      congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
        rw [← AlgEquiv.mul_apply, hrel]; exact evenBiratPi_inv_evenF_succ K N hN k
    have h := congrArg (π ^ (2 * N - 1)) hstep2
    simp only [map_add, map_inv₀, map_neg, map_div₀, hpi_comm, hpi2N1_C, hpi_prod, hpi_pow_f0] at h
    have hfl := evenF_ne_zero K N ⟨2 * N - 1, by omega⟩
    have hτfl : τ (evenF K N ⟨2 * N - 1, by omega⟩) ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hfl
    have hinit_ne : (∏ k : Fin (2 * N - 1), evenF K N ⟨k.1, by omega⟩) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ evenF_ne_zero K N _
    have hfac : τ (evenF K N ⟨2 * N - 1, by omega⟩) + (evenF K N ⟨2 * N - 1, by omega⟩)⁻¹ =
        τ (evenF K N ⟨2 * N - 1, by omega⟩) * (evenF K N ⟨2 * N - 1, by omega⟩)⁻¹ *
          (evenF K N ⟨2 * N - 1, by omega⟩ + (τ (evenF K N ⟨2 * N - 1, by omega⟩))⁻¹) := by
      field_simp [hfl, hτfl]
    rw [hfac, h, prod_fin_split_last (show 2 * N = (2 * N - 1) + 1 by omega) (evenF K N),
      evenPiCoeffW1_def]; field_simp [hfl, hτfl, hinit_ne]

/-- Specialization of Lemma `\label{eqn:dP_even}` to $N = 1$ (`\eqref{eqn:T0_f_n=2}`,
`main.tex:1208-1210`) expressed via `evenBiratRepN1`. -/
theorem evenBiratRepN1_tHat0_evenF (K : Type*) [Field K] :
    let τ := evenBiratRepN1 K
      (((ExtendedAffineA1ProdA1Group.r * ExtendedAffineA1ProdA1Group.w 1) ^ 2)⁻¹)
    τ (evenF K 1 0) + (evenF K 1 0)⁻¹ =
      (evenA K 1 1 ^ 2)⁻¹ * (evenF K 1 1 + (τ (evenF K 1 1))⁻¹) ∧
    τ (evenF K 1 1) + (evenF K 1 1)⁻¹ =
      -(evenA K 1 1 * evenB K 1) / (evenF K 1 0 * evenF K 1 1) := by
  intro τ
  have hτ : τ = evenBiratRep K 1 le_rfl (tHat0Gen 2) := by
    dsimp only [τ]
    rw [tHat0Gen_def, piGen_def, map_inv, map_pow, map_mul, map_inv, map_pow, map_mul,
      evenBiratRepN1_r, evenBiratRepN1_w, evenBiratRep_rGen]
  rw [hτ]
  have h0 := evenBiratRep_tHat0_evenF K 1 le_rfl 0
  have h1 := evenBiratRep_tHat0_evenF K 1 le_rfl 1
  simp only [Nat.reduceMul, Nat.reduceSub, Fin.val_zero, zero_add, Nat.one_lt_ofNat, ↓reduceDIte,
    Fin.mk_one, Fin.val_one, lt_self_iff_false, Fin.prod_univ_one, pow_one,
    Fin.prod_univ_two] at h0 h1
  exact ⟨h0, h1⟩

/-- **Theorem 1** (`\label{theorem:symmetry_n=even}`, `main.tex:328-330`, Sections 3.1–3.2):
For every $N \ge 1$, the birational representation `evenBiratRep K N hN` of
$\widetilde{W}((A_{2N-1} \rtimes A_1)^{(1)})$ realizes the higher-order $q$-Painlev\'e system
$q\mathrm{P}^{(2N)}(A_6^{(1)})$ (`IsQP2NA6Step`) via the shift $\hat{T}_0 = \pi^{-2N}$ under
the correspondence $t = -b$, $p = q^{-2N}$, $F_i = f_i$, $\overline{F}_i = \hat{T}_0(f_i)$,
with $\hat{T}_0(t) = p t$, $\hat{T}_0(a_k) = a_k$, and $\hat{T}_0(p) = p$. -/
theorem theorem_symmetry_n_even (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    let τ := evenBiratRep K N hN (tHat0Gen (2 * N))
    let p := (evenQ K N ^ (2 * N))⁻¹
    let t := -evenB K N
    let a : Fin (2 * N - 1) → RatFun K (EvenVar N) := fun k ↦ evenA K N ⟨k.1 + 1, by omega⟩
    IsQP2NA6Step N p t a (evenF K N) (fun i ↦ τ (evenF K N i)) ∧
      τ t = p * t ∧ (∀ k : Fin (2 * N - 1), τ (a k) = a k) ∧ τ p = p := by
  intro τ p t a
  refine ⟨?_, by dsimp only [p, t]; rw [map_neg, evenBiratRep_tHat0_evenB]; ring,
    fun k ↦ evenBiratRep_tHat0_evenA K N hN ⟨k.1 + 1, by omega⟩,
    by dsimp only [p]; rw [map_inv₀, map_pow, evenBiratRep_tHat0_evenQ]⟩
  rw [isQP2NA6Step_iff]; intro i
  have hi := evenBiratRep_tHat0_evenF K N hN i; dsimp only [t, a]
  by_cases hlt : i.1 + 1 < 2 * N
  · simpa only [dite_eq_left hlt] using hi
  · simpa only [dite_eq_right hlt, mul_neg, neg_div] using hi

/-- **Theorem 1 ($N = 1$)** (`\label{theorem:symmetry_n=even}`, Section 3.1):
the birational representation `evenBiratRepN1 K` of $\widetilde{W}((A_1 \times A_1)^{(1)})$
realizes $q\mathrm{P}^{(2)}(A_6^{(1)})$ via $\hat{T}_0 = (r w_1)^{-2}$. -/
theorem theorem_symmetry_n_even_N1 (K : Type*) [Field K] :
    let τ := evenBiratRepN1 K
      (((ExtendedAffineA1ProdA1Group.r * ExtendedAffineA1ProdA1Group.w 1) ^ 2)⁻¹)
    let p := (evenQ K 1 ^ 2)⁻¹
    let t := -evenB K 1
    let a : Fin 1 → RatFun K (EvenVar 1) := fun _ ↦ evenA K 1 1
    IsQP2NA6Step 1 p t a (evenF K 1) (fun i ↦ τ (evenF K 1 i)) ∧
      τ t = p * t ∧ τ (evenA K 1 1) = evenA K 1 1 ∧ τ p = p := by
  intro τ p t a
  have hτ : τ = evenBiratRep K 1 le_rfl (tHat0Gen 2) := by
    dsimp only [τ]
    rw [tHat0Gen_def, piGen_def, map_inv, map_pow, map_mul, map_inv, map_pow, map_mul,
      evenBiratRepN1_r, evenBiratRepN1_w, evenBiratRep_rGen]
  obtain ⟨hstep, ht, ha, hp⟩ := theorem_symmetry_n_even K 1 le_rfl
  rw [hτ]
  have ha_eq : (fun k : Fin (2 * 1 - 1) ↦ evenA K 1 ⟨k.1 + 1, by omega⟩) = a := by
    funext k; fin_cases k; rfl
  rw [ha_eq] at hstep; exact ⟨hstep, ht, ha 0, hp⟩

end QPainleveDerivationAndTheorem1

end Papers.arxiv_2304_03467
