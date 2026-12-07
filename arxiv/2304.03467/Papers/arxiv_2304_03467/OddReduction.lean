module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v5), https://arxiv.org/abs/2304.03467v5. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03467.OddBirational

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Odd Periodic Reduction ($n = 2N + 1$): Birational Representation and Theorem 2

This module formalizes Section 3.3 and Theorem 2 of Nakazono
(`arXiv:2304.03467v5`, `main.tex` lines 1455–1748).

## Main declarations

- `Papers.arxiv_2304_03467.odd_f_action_from_omega`: derivation of the $f$-variable actions
  `\eqref{eqns:WA2N_f}` from the $\omega$-variable actions in the proof of Lemma
  `\label{lemma:n=odd_f_Weyl}`.
- `Papers.arxiv_2304_03467.oddBiratRep`: the birational representation
  $\widetilde{W}((A_{2N} \rtimes A_1)^{(1)}) \to \mathrm{Aut}_K(K(a_0, \dots, a_{2N}, b, c,
  f_1, \dots, f_{2N}))$ for all $N \ge 1$ (Lemma `\label{lemma:n=odd_f_Weyl}`).
- `Papers.arxiv_2304_03467.jnsOddB0`..`Papers.arxiv_2304_03467.jnsOddF3`,
  `Papers.arxiv_2304_03467.oddBiratRep_wGen_one_jnsOdd`,
  `Papers.arxiv_2304_03467.oddBiratRep_rGen_jnsOdd`: the $N = 1$ JNS2016 remark correspondence.
- `Papers.arxiv_2304_03467.oddBiratRep_tGen_oddA`,
  `Papers.arxiv_2304_03467.oddBiratRep_tGen_params`,
  `Papers.arxiv_2304_03467.oddBiratRep_tHat0_oddA`..`oddBiratRep_tHat0_oddQ`: explicit actions
  of the translations $T_1, \dots, T_{2N+1}$ and $\hat{T}_0 = \pi^{-(2N+1)}$.
- `Papers.arxiv_2304_03467.oddBiratRep_tHat0_eq`: Lemma `\label{eqn:dP_odd}` proving that
  $\hat{T}_0$ satisfies the $q$-difference system `\eqref{eqn:dP_odd}`.
- `Papers.arxiv_2304_03467.theorem_symmetry_n_odd`: Main Theorem 2, deriving `IsQP2NA4Step` from
  `oddBiratRep`.

## Source correspondence

- `main.tex` (`arXiv:2304.03467v5`, Section 3.3):
  - Lemma `\label{lemma:n=odd_f_Weyl}` (`\eqref{eqns:WA2N_para}`, `\eqref{eqns:WA2N_f}`):
    `odd_f_action_from_omega`, `oddBiratRep`, and its generator action theorems.
  - JNS2016 Remark (`main.tex:1595-1618`): `jnsOddB0`..`jnsOddF3` and action lemmas.
  - Translations $T_1, \dots, T_{2N+1}, \hat{T}_0$ (`main.tex:1622-1640`): `oddBiratRep_tGen_*`
    and `oddBiratRep_tHat0_*`.
  - Lemma `\label{eqn:dP_odd}` (`main.tex:1645-1736`): `oddBiratRep_tHat0_eq`.
  - Theorem 2 (`\label{theorem:symmetry_n=odd}`, `\eqref{eqn:correspondence_introEqn_n=odd}`):
    `theorem_symmetry_n_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03467

section OddOmegaDerivation

private lemma telescoping_prod_div {F : Type*} [Field F] (n : ℕ) (u : ℕ → F)
    (hu : ∀ k, k ≤ n → u k ≠ 0) : (∏ k : Fin n, u k.1 / u (k.1 + 1)) = u 0 / u n := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact (div_self (hu 0 le_rfl)).symm
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun k hk ↦ hu k (by omega))]
    have hm := hu m (by omega); have hm1 := hu (m + 1) (by omega); field_simp

private lemma telescoping_prod_step2 {F : Type*} [Field F] (N : ℕ) (ω : Fin (2 * N + 2) → F)
    (hω : ∀ r, ω r ≠ 0) (r₀ : ℕ) (hr₀ : r₀ ≤ 1) :
    (∏ k : Fin N, ω ⟨2 * k.1 + r₀, by omega⟩ / ω ⟨2 * k.1 + r₀ + 2, by omega⟩) =
      ω ⟨r₀, by omega⟩ / ω ⟨2 * N + r₀, by omega⟩ := by
  let u : ℕ → F := fun k ↦ if hk : 2 * k + r₀ < 2 * N + 2 then ω ⟨2 * k + r₀, hk⟩ else 1
  have hu : ∀ k, k ≤ N → u k ≠ 0 := fun k hk ↦ by
    dsimp only [u]; rw [dite_eq_left (by omega)]; exact hω _
  have hlhs : (∏ k : Fin N, ω ⟨2 * k.1 + r₀, by omega⟩ / ω ⟨2 * k.1 + r₀ + 2, by omega⟩) =
      ∏ k : Fin N, u k.1 / u (k.1 + 1) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [u]; rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    have hidx : (⟨2 * k.1 + r₀ + 2, by omega⟩ : Fin (2 * N + 2)) =
        ⟨2 * (k.1 + 1) + r₀, by omega⟩ := by ext; dsimp; omega
    rw [hidx]
  rw [hlhs, telescoping_prod_div N u hu]; dsimp only [u]
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]
  have h0 : (⟨2 * 0 + r₀, by omega⟩ : Fin (2 * N + 2)) = ⟨r₀, by omega⟩ := by ext; dsimp; omega
  rw [h0]

/-- Derivation of the $f$-variable actions `\eqref{eqns:WA2N_f}` from the $\omega$-variable actions
in the proof of Lemma `\label{lemma:n=odd_f_Weyl}` (`main.tex:1565-1587`), for $f_j =
\omega_{j-1} / \omega_{j+1}$ ($j = 1, \dots, 2N$). -/
theorem odd_f_action_from_omega {F : Type*} [Field F] (N : ℕ) (hN : 1 ≤ N)
    (a : Fin (2 * N + 1) → F) (b c q : F) (ω : Fin (2 * N + 2) → F)
    (hω : ∀ r, ω r ≠ 0) (hc : c ≠ 0)
    (hD : (∏ k : Fin (2 * N - 1), a ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 1)) ≠ 0)
    (hdenPi : q ^ (2 * N) * a ⟨0, by omega⟩ * b * ω ⟨2 * N + 1, by omega⟩ +
      (∏ k : Fin (2 * N - 1), a ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 1)) * c *
        ω ⟨1, by omega⟩ ≠ 0) :
    let f : Fin (2 * N) → F := fun j ↦ ω ⟨j.1, by omega⟩ / ω ⟨j.1 + 2, by omega⟩
    let D : F := ∏ k : Fin (2 * N - 1), a ⟨k.1 + 1, by omega⟩ ^ (2 * N - k.1 - 1)
    let sω : Fin (2 * N) → Fin (2 * N + 2) → F := fun i r ↦
      if r.1 = i.1 + 1 then
        ω r * (a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow c i.1 * ω ⟨i.1 + 2, by omega⟩ -
            ω ⟨i.1, by omega⟩) /
          (cSignPow c i.1 * ω ⟨i.1 + 2, by omega⟩ -
            a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * ω ⟨i.1, by omega⟩)
      else ω r
    let πω : Fin (2 * N + 2) → F := fun r ↦
      if hr : r.1 < 2 * N + 1 then ω ⟨r.1 + 1, by omega⟩
      else -(D * ω ⟨0, by omega⟩ * ω ⟨2 * N + 1, by omega⟩ /
        (c ^ 3 * (q ^ (2 * N) * a ⟨0, by omega⟩ * b * ω ⟨2 * N + 1, by omega⟩ +
          D * c * ω ⟨1, by omega⟩)))
    let w1ω : Fin (2 * N + 2) → F := fun r ↦ (ω ⟨2 * N + 1 - r.1, by omega⟩)⁻¹
    (∀ i j : Fin (2 * N),
      a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow c i.1 * ω ⟨i.1 + 2, by omega⟩ -
        ω ⟨i.1, by omega⟩ ≠ 0 →
      cSignPow c i.1 * ω ⟨i.1 + 2, by omega⟩ -
        a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * ω ⟨i.1, by omega⟩ ≠ 0 →
      sω i ⟨j.1, by omega⟩ / sω i ⟨j.1 + 2, by omega⟩ =
        if j.1 + 1 = i.1 then
          f j * (cSignPow c i.1 - a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * f i) /
            (a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow c i.1 - f i)
        else if j.1 = i.1 + 1 then
          f j * (a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow c i.1 - f i) /
            (cSignPow c i.1 - a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * f i)
        else f j) ∧
    (∀ j : Fin (2 * N),
      πω ⟨j.1, by omega⟩ / πω ⟨j.1 + 2, by omega⟩ =
        if hj : j.1 + 1 < 2 * N then f ⟨j.1 + 1, hj⟩
        else -(c ^ 4 / (∏ k : Fin N, f ⟨2 * k.1, by omega⟩)) *
          ((∏ k : Fin N, f ⟨2 * k.1 + 1, by omega⟩) +
            q ^ (2 * N) * a ⟨0, by omega⟩ * b / (D * c))) ∧
    (∀ j : Fin (2 * N),
      w1ω ⟨j.1, by omega⟩ / w1ω ⟨j.1 + 2, by omega⟩ = f (Fin.rev j)) := by
  intro f D sω πω w1ω; refine ⟨?_, ?_, ?_⟩
  · intro i j hnum hden
    have hωp := hω ⟨i.1 + 2, by omega⟩; have hωi := hω ⟨i.1 + 1, by omega⟩
    have hnum' : a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * cSignPow c i.1 - f i ≠ 0 := fun h0 ↦ hnum <|
      by have hm := congrArg (· * ω ⟨i.1 + 2, by omega⟩) h0
         dsimp only [f] at hm; rwa [zero_mul, sub_mul, div_mul_cancel₀ _ hωp] at hm
    have hden' : cSignPow c i.1 - a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) * f i ≠ 0 := fun h0 ↦ hden <|
      by have hm := congrArg (· * ω ⟨i.1 + 2, by omega⟩) h0
         dsimp only [f] at hm; rwa [zero_mul, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hωp] at hm
    dsimp only [sω, f]
    by_cases h1 : j.1 + 1 = i.1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]
      have heq : (⟨j.1 + 2, by omega⟩ : Fin (2 * N + 2)) = ⟨i.1 + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [heq]; field_simp
    · rw [ite_eq_right h1]
      by_cases h2 : j.1 = i.1 + 1
      · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (by omega)]
        have heq : (⟨j.1, by omega⟩ : Fin (2 * N + 2)) = ⟨i.1 + 1, by omega⟩ := by
          ext; dsimp; omega
        have hωj := hω ⟨j.1 + 2, by omega⟩; rw [heq]; field_simp
      · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro j
    by_cases hj : j.1 + 1 < 2 * N
    · rw [dite_eq_left hj]; dsimp only [πω, f]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    · rw [dite_eq_right hj]; dsimp only [πω]
      have hj_eq : j.1 = 2 * N - 1 := by have := j.isLt; omega
      rw [dite_eq_left (by omega), dite_eq_right (by omega)]
      have hpo : (∏ k : Fin N, f ⟨2 * k.1, by omega⟩) = ω ⟨0, by omega⟩ / ω ⟨2 * N, by omega⟩ := by
        simpa only [add_zero] using telescoping_prod_step2 N ω hω 0 (by omega)
      have hpe : (∏ k : Fin N, f ⟨2 * k.1 + 1, by omega⟩) =
          ω ⟨1, by omega⟩ / ω ⟨2 * N + 1, by omega⟩ :=
        telescoping_prod_step2 N ω hω 1 (by omega)
      have hidx : (⟨j.1 + 1, by omega⟩ : Fin (2 * N + 2)) = ⟨2 * N, by omega⟩ := by
        ext; dsimp; omega
      have hD' : D ≠ 0 := hD
      have hdenPi' : q ^ (2 * N) * a ⟨0, by omega⟩ * b * ω ⟨2 * N + 1, by omega⟩ +
          D * c * ω ⟨1, by omega⟩ ≠ 0 := hdenPi
      have h0 := hω ⟨0, by omega⟩; have h2N := hω ⟨2 * N, by omega⟩
      have h2N1 := hω ⟨2 * N + 1, by omega⟩
      rw [hpo, hpe, hidx]; field_simp; ring
  · intro j; dsimp only [w1ω, f]
    have h1 : (⟨2 * N + 1 - j.1, by omega⟩ : Fin (2 * N + 2)) =
        ⟨(Fin.rev j).1 + 2, by omega⟩ := by ext; simp only [Fin.val_rev]; omega
    have h2 : (⟨2 * N + 1 - (j.1 + 2), by omega⟩ : Fin (2 * N + 2)) =
        ⟨(Fin.rev j).1, by omega⟩ := by ext; simp only [Fin.val_rev]; omega
    rw [h1, h2, inv_div_inv]

end OddOmegaDerivation

section OddWeylRelations

private lemma oddBiratW1_mul_pi (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratW1 K N * oddBiratPi K N hN = (oddBiratPi K N hN)⁻¹ * oddBiratW1 K N := by
  rw [oddBiratPi_inv_eq, oddBiratPi_def, mul_assoc]

private lemma oddBiratPi_inv_s0_pi_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N + 1)) :
    ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN) (oddA K N j) =
      if j = ⟨0, by omega⟩ then (oddA K N ⟨0, by omega⟩)⁻¹
      else if cycleAdj j ⟨0, by omega⟩ then oddA K N ⟨0, by omega⟩ * oddA K N j
      else oddA K N j := by
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, oddBiratPi_oddA, oddBiratS_oddA]
  have hj := j.isLt
  let jp : Fin (2 * N + 1) := ⟨(j.1 + 1) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩
  have hmod_j : (j.1 + 1) % (2 * N + 1) = if j.1 + 1 < 2 * N + 1 then j.1 + 1 else 0 := by
    split_ifs with h1
    · exact Nat.mod_eq_of_lt h1
    · rw [show j.1 + 1 = 2 * N + 1 by omega, Nat.mod_self]
  have heq_iff : jp = ⟨1, by omega⟩ ↔ j = ⟨0, by omega⟩ := by
    simp only [Fin.ext_iff]; dsimp [jp]; rw [hmod_j]
    by_cases h1 : j.1 + 1 < 2 * N + 1 <;> simp only [h1, ↓reduceIte] <;>
      constructor <;> intro h <;> omega
  have hadj_iff : cycleAdj jp ⟨1, by omega⟩ ↔ cycleAdj j ⟨0, by omega⟩ := by
    rw [cycleAdj_oddSIdx_iff ⟨0, by omega⟩, cycleAdj_def]
    simp only [Fin.ext_iff]; dsimp [jp]
    rw [hmod_j, Nat.mod_eq_of_lt (by omega : 2 < 2 * N + 1),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * N + 1)]
    by_cases h1 : j.1 + 1 < 2 * N + 1 <;> simp only [h1, ↓reduceIte] <;>
      constructor <;> rintro (h | h) <;> first | (left; omega) | (right; omega)
  have hπinv_one : (oddBiratPi K N hN)⁻¹ (oddA K N ⟨1, by omega⟩) = oddA K N ⟨0, by omega⟩ := by
    rw [oddBiratPi_inv_oddA]; congr 1; ext; dsimp
    rw [show 1 + 2 * N = 2 * N + 1 by omega, Nat.mod_self]
  have hπinv_jp : (oddBiratPi K N hN)⁻¹ (oddA K N jp) = oddA K N j := by
    rw [oddBiratPi_inv_oddA]; congr 1; ext; dsimp [jp]
    rw [Nat.add_mod ((j.1 + 1) % (2 * N + 1)), Nat.mod_mod, ← Nat.add_mod,
      show j.1 + 1 + 2 * N = j.1 + (2 * N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  change (oddBiratPi K N hN)⁻¹ (if jp = ⟨1, by omega⟩ then (oddA K N ⟨1, by omega⟩)⁻¹
    else if cycleAdj jp ⟨1, by omega⟩ then oddA K N ⟨1, by omega⟩ * oddA K N jp
    else oddA K N jp) = _
  by_cases h0 : j = ⟨0, by omega⟩
  · rw [ite_eq_left (heq_iff.mpr h0), ite_eq_left h0, map_inv₀, hπinv_one]
  · rw [ite_eq_right (mt heq_iff.mp h0), ite_eq_right h0]
    by_cases ha : cycleAdj j ⟨0, by omega⟩
    · rw [ite_eq_left (hadj_iff.mpr ha), ite_eq_left ha, map_mul, hπinv_one, hπinv_jp]
    · rw [ite_eq_right (mt hadj_iff.mp ha), ite_eq_right ha, hπinv_jp]

/-- Conjugation of `oddBiratS K N k` by `oddBiratPi K N hN` for `k.1 + 1 < 2 * N` shifts the index
to `k + 1`. -/
lemma oddBiratPi_conj_s_lt (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N)) (hk : k.1 + 1 < 2 * N) :
    oddBiratPi K N hN * oddBiratS K N k * (oddBiratPi K N hN)⁻¹ =
      oddBiratS K N ⟨k.1 + 1, hk⟩ := by
  rw [mul_inv_eq_iff_eq_mul]
  have hpi_cSign : oddBiratPi K N hN (cSignPow (oddC K N) k.1) =
      cSignPow (oddC K N) (k.1 + 1) := by
    rw [cSignPow_succ, cSignPow_def]; split_ifs <;> simp [inv_pow]
  have hpi_ak : oddBiratPi K N hN (oddA K N ⟨k.1 + 1, by omega⟩) =
      oddA K N ⟨k.1 + 2, by omega⟩ := by
    rw [oddBiratPi_oddA]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  apply oddRatFunAlgEquiv_ext
  · intro j
    simp only [AlgEquiv.mul_apply, oddBiratS_oddA_eq, oddBiratPi_oddA]
    have hj := j.isLt
    have hmj : (j.1 + 1) % (2 * N + 1) = if j.1 + 1 < 2 * N + 1 then j.1 + 1 else 0 := by
      split_ifs with h1; · exact Nat.mod_eq_of_lt h1
      · rw [show j.1 + 1 = 2 * N + 1 by omega, Nat.mod_self]
    have hmk : (k.1 + 2) % (2 * N + 1) = k.1 + 2 := Nat.mod_eq_of_lt (by omega)
    have hmk3 : (k.1 + 1 + 2) % (2 * N + 1) =
        if k.1 + 3 < 2 * N + 1 then k.1 + 3 else 0 := by
      split_ifs with h3; · exact Nat.mod_eq_of_lt (by omega)
      · rw [show k.1 + 1 + 2 = 2 * N + 1 by omega, Nat.mod_self]
    rw [hmk, hmk3]
    have heq : j.1 = k.1 + 1 ↔ (j.1 + 1) % (2 * N + 1) = k.1 + 1 + 1 := by
      rw [hmj]
      by_cases h1 : j.1 + 1 < 2 * N + 1 <;> simp only [h1, ↓reduceIte] <;>
        constructor <;> intro h <;> omega
    have hadj : (j.1 = k.1 ∨ j.1 = k.1 + 2) ↔
        ((j.1 + 1) % (2 * N + 1) = k.1 + 1 ∨
          (j.1 + 1) % (2 * N + 1) = if k.1 + 3 < 2 * N + 1 then k.1 + 3 else 0) := by
      rw [hmj]
      by_cases h1 : j.1 + 1 < 2 * N + 1 <;> by_cases h3 : k.1 + 3 < 2 * N + 1 <;>
        simp only [h1, h3, ↓reduceIte] <;> constructor <;> rintro (h | h) <;>
        first | (left; omega) | (right; omega) | (right; trivial)
    by_cases h1 : j.1 = k.1 + 1
    · rw [ite_eq_left h1, ite_eq_left (heq.mp h1), map_inv₀, hpi_ak]
    · rw [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
      by_cases h2 : j.1 = k.1 ∨ j.1 = k.1 + 2
      · rw [ite_eq_left h2, ite_eq_left (hadj.mp h2), map_mul, hpi_ak, oddBiratPi_oddA]
      · rw [ite_eq_right h2, ite_eq_right (mt hadj.mpr h2), oddBiratPi_oddA]
  · simp
  · simp
  · intro j; simp only [AlgEquiv.mul_apply]
    by_cases hj : j.1 + 1 < 2 * N
    · rw [oddBiratPi_oddF_lt K N hN j hj, oddBiratS_oddF, oddBiratS_oddF]; dsimp only
      by_cases h1 : j.1 + 1 = k.1
      · rw [ite_eq_left h1, ite_eq_left (show j.1 + 1 + 1 = k.1 + 1 by omega)]
        simp only [map_div₀, map_mul, map_sub, map_pow, oddBiratPi_oddF_lt K N hN j hj,
          oddBiratPi_oddF_lt K N hN k hk, hpi_cSign, hpi_ak]
      · rw [ite_eq_right h1, ite_eq_right (show ¬ j.1 + 1 + 1 = k.1 + 1 by omega)]
        by_cases h2 : j.1 = k.1 + 1
        · rw [ite_eq_left h2, ite_eq_left (show j.1 + 1 = k.1 + 1 + 1 by omega)]
          simp only [map_div₀, map_mul, map_sub, map_pow, oddBiratPi_oddF_lt K N hN j hj,
            oddBiratPi_oddF_lt K N hN k hk, hpi_cSign, hpi_ak]
        · rw [ite_eq_right h2, ite_eq_right (show ¬ j.1 + 1 = k.1 + 1 + 1 by omega),
            oddBiratPi_oddF_lt K N hN j hj]
    · have hj_eq : j = ⟨2 * N - 1, by omega⟩ := by ext; dsimp; have := j.isLt; omega
      rw [hj_eq, oddBiratS_oddF, ite_eq_right (by dsimp; omega)]
      by_cases hkl : k.1 + 1 = 2 * N - 1
      · rw [ite_eq_left (by dsimp; omega)]
        simp only [map_div₀, map_mul, map_sub, map_pow, oddBiratPi_oddF_lt K N hN k hk,
          hpi_cSign, hpi_ak]
        rw [oddBiratPi_oddF_last K N hN]
        simp only [map_mul, map_neg, map_div₀, map_add, map_pow, oddBiratS_oddC,
          oddBiratS_oddProdOdd, oddBiratS_oddProdEven, oddBiratS_oddPiCoeff]
        rw [ite_eq_left hkl, ite_eq_right (show ¬ k.1 + 1 = 0 by omega),
          ite_eq_right (show ¬ k.1 + 1 = 0 by omega)]
        have hk1 : (⟨k.1 + 1, hk⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := Fin.ext hkl
        have hk2 : (⟨k.1 + 2, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N, by omega⟩ := by
          ext; dsimp; omega
        rw [hk1, hk2, hkl]
        have hpo := oddProdOdd_ne_zero K N
        have hL1 := cSignPow_sub_pow_mul_oddF_ne_zero K N (2 * N - 1) ⟨2 * N, by omega⟩
          ⟨2 * N - 1, by omega⟩
        have hL2 := pow_mul_cSignPow_sub_oddF_ne_zero K N (2 * N - 1) ⟨2 * N, by omega⟩
          ⟨2 * N - 1, by omega⟩
        field_simp
      · rw [ite_eq_right (by dsimp; omega), oddBiratPi_oddF_last K N hN]
        simp only [map_mul, map_neg, map_div₀, map_add, map_pow, oddBiratS_oddC,
          oddBiratS_oddProdOdd, oddBiratS_oddProdEven, oddBiratS_oddPiCoeff]
        rw [ite_eq_right hkl, ite_eq_right (show ¬ k.1 + 1 = 0 by omega),
          ite_eq_right (show ¬ k.1 + 1 = 0 by omega)]

private lemma oddBiratPi_inv_oddProdEven (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN)⁻¹ (oddProdEven K N) = oddProdOdd K N :=
  (AlgEquiv.symm_apply_eq (oddBiratPi K N hN)).mpr (oddBiratPi_oddProdOdd K N hN).symm

private lemma oddBiratPi_inv_oddProdOddTail (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN)⁻¹ (oddProdOddTail K N) * oddF K N ⟨2 * N - 1, by omega⟩ =
      oddProdEven K N := by
  rw [oddProdOddTail_def, oddProdEven_def, map_prod]
  have heq : (∏ k : Fin (N - 1 + 1), oddF K N ⟨2 * k.1 + 1, by omega⟩) =
      ∏ k : Fin N, oddF K N ⟨2 * k.1 + 1, by omega⟩ :=
    Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [← heq, Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [oddBiratPi_inv_oddF_pos K N hN _ (by dsimp; omega)]; congr 1
  · congr 1; ext; dsimp; omega

/-- Wrapping conjugation relation $\pi^2 s_{2N} \pi^{-2} = s_1$ for the odd birational generators.
-/
lemma oddBiratPi_sq_conj_s_last (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratPi K N hN ^ 2 * oddBiratS K N ⟨2 * N - 1, by omega⟩ * (oddBiratPi K N hN ^ 2)⁻¹ =
      oddBiratS K N ⟨0, by omega⟩ := by
  suffices hUV : oddBiratPi K N hN * oddBiratS K N ⟨2 * N - 1, by omega⟩ * (oddBiratPi K N hN)⁻¹ =
      (oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN by
    rw [sq, mul_inv_rev]; simp only [mul_assoc]
    rw [← mul_assoc (oddBiratPi K N hN) (oddBiratS K N _), ← mul_assoc _ (oddBiratPi K N hN)⁻¹,
      hUV]
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have hw₁_π := oddBiratW1_mul_pi K N hN
  have hw₁_πinv : oddBiratW1 K N * (oddBiratPi K N hN)⁻¹ = oddBiratPi K N hN * oddBiratW1 K N := by
    rw [oddBiratPi_inv_eq, oddBiratPi_def, ← mul_assoc, oddBiratW1_mul_self, one_mul, mul_assoc,
      oddBiratW1_mul_self, mul_one]
  have hw₁U : oddBiratW1 K N *
      (oddBiratPi K N hN * oddBiratS K N ⟨2 * N - 1, by omega⟩ * (oddBiratPi K N hN)⁻¹) =
      ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN) *
        oddBiratW1 K N := by
    have hws : oddBiratW1 K N * oddBiratS K N ⟨2 * N - 1, by omega⟩ * oddBiratW1 K N =
        oddBiratS K N ⟨0, by omega⟩ := by
      have h := oddBiratW1_conj_s K N ⟨2 * N - 1, by omega⟩
      rw [oddBiratW1_inv] at h
      have hrev : Fin.rev (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      rwa [hrev] at h
    calc
      oddBiratW1 K N *
          (oddBiratPi K N hN * oddBiratS K N ⟨2 * N - 1, by omega⟩ * (oddBiratPi K N hN)⁻¹)
        = (oddBiratPi K N hN)⁻¹ *
            (oddBiratW1 K N * oddBiratS K N ⟨2 * N - 1, by omega⟩ * oddBiratW1 K N) *
            (oddBiratW1 K N * (oddBiratPi K N hN)⁻¹) := by
          simp only [← mul_assoc, hw₁_π]
          simp only [mul_assoc]
          rw [← mul_assoc (oddBiratW1 K N) (oddBiratW1 K N), oddBiratW1_mul_self, one_mul]
      _ = ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN) *
            oddBiratW1 K N := by rw [hws, hw₁_πinv]; simp only [mul_assoc]
  have hU_eq_conj : oddBiratPi K N hN * oddBiratS K N ⟨2 * N - 1, by omega⟩ *
      (oddBiratPi K N hN)⁻¹ = oddBiratW1 K N *
        ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN) *
        oddBiratW1 K N := by
    rw [mul_assoc (oddBiratW1 K N), ← hw₁U, ← mul_assoc, oddBiratW1_mul_self, one_mul]
  have hUV_last :
      (oddBiratPi K N hN * oddBiratS K N ⟨2 * N - 1, by omega⟩ * (oddBiratPi K N hN)⁻¹)
        (oddF K N ⟨2 * N - 1, by omega⟩) =
      ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN)
        (oddF K N ⟨2 * N - 1, by omega⟩) := by
    have hc := oddC_ne_zero K N; have ha0 := oddA_ne_zero K N ⟨0, by omega⟩
    have hf0 := oddF_ne_zero K N ⟨0, by omega⟩; have hfl := oddF_ne_zero K N ⟨2 * N - 1, by omega⟩
    have hPo := oddProdOdd_ne_zero K N; have hPe := oddProdEven_ne_zero K N
    have hPt := oddProdOddTail_ne_zero K N
    have hπ_alast : oddBiratPi K N hN (oddA K N ⟨2 * N, by omega⟩) = oddA K N ⟨0, by omega⟩ := by
      rw [oddBiratPi_oddA]; congr 1; ext; dsimp; exact Nat.mod_self _
    have hπinv_a1 : (oddBiratPi K N hN)⁻¹ (oddA K N ⟨1, by omega⟩) = oddA K N ⟨0, by omega⟩ := by
      rw [oddBiratPi_inv_oddA]; congr 1; ext; dsimp
      rw [show 1 + 2 * N = 2 * N + 1 by omega, Nat.mod_self]
    have hU_eq :
        (oddBiratPi K N hN * oddBiratS K N ⟨2 * N - 1, by omega⟩ * (oddBiratPi K N hN)⁻¹)
          (oddF K N ⟨2 * N - 1, by omega⟩) =
        oddF K N ⟨2 * N - 1, by omega⟩ *
          (oddC K N ^ 2 - oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) *
            oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩)) /
          (oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) * oddC K N ^ 2 -
            oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩)) := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        oddBiratPi_inv_oddF_pos K N hN ⟨2 * N - 1, by omega⟩ (by dsimp; omega),
        oddBiratS_oddF, ite_eq_left (by dsimp; omega),
        cSignPow_of_odd _ (show Odd (2 * N - 1) from ⟨N - 1, by omega⟩)]
      have hidx_a : (⟨(⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 1, by omega⟩ : Fin (2 * N + 1)) =
          ⟨2 * N, by omega⟩ := by ext; dsimp; omega
      have hidx_f : (⟨2 * N - 1 - 1 + 1, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx_a]
      simp only [map_div₀, map_mul, map_sub, map_inv₀, map_pow, oddBiratPi_oddC, inv_pow, inv_inv,
        hπ_alast, oddBiratPi_oddF_lt K N hN ⟨2 * N - 1 - 1, by omega⟩ (by dsimp; omega), hidx_f]
    have hden1 :
        oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩ ≠ 0 := by
      simpa only [cSignPow_zero] using
        cSignPow_sub_pow_mul_oddF_ne_zero K N 0 ⟨1, by omega⟩ ⟨0, by omega⟩
    have hs0_πfl :
        oddBiratS K N ⟨0, by omega⟩ (oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩)) =
        oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) -
          oddC K N ^ 4 * (oddProdEven K N / oddProdOddTail K N) *
            ((oddA K N ⟨1, by omega⟩ ^ (2 * N + 1)) ^ 2 - 1) /
            (oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩) := by
      have hC_sub : oddPiCoeff K N / oddC K N =
          -(oddProdOdd K N / oddC K N ^ 4) * oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) -
            oddProdEven K N := by
        rw [oddBiratPi_oddF_last K N hN]; field_simp; ring
      conv_lhs => rw [oddBiratPi_oddF_last K N hN]
      simp only [map_mul, map_neg, map_div₀, map_add, map_pow, oddBiratS_oddC,
        oddBiratS_oddProdOdd, oddBiratS_oddProdEven, oddBiratS_oddPiCoeff, ↓reduceIte,
        show (0 : ℕ) ≠ 2 * N - 1 by omega]
      rw [cSignPow_zero, mul_div_assoc (oddA K N ⟨1, by omega⟩ ^ (2 * N + 1)), hC_sub,
        oddProdOdd_eq_mul_tail K N hN]
      set D1 := oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩
      have hD1 : D1 ≠ 0 := hden1
      field_simp; dsimp only [D1]; ring
    have hmaster : (oddC K N ^ 2)⁻¹ -
        oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) * (oddBiratPi K N hN)⁻¹ (oddF K N ⟨0, by omega⟩) =
        ((oddC K N ^ 6)⁻¹ * oddProdOdd K N / oddProdEven K N) *
          (oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) * oddC K N ^ 2 -
            oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩)) := by
      rw [oddBiratPi_inv_oddF_zero K N hN, oddBiratPi_oddF_last K N hN]
      have ha0p : oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ ha0
      field_simp; ring
    have hden2 : oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) * oddC K N ^ 2 -
        oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) ≠ 0 := by
      have hne0 : (oddBiratPi K N hN)⁻¹
          (oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩) ≠ 0 :=
        (map_ne_zero_iff _ (oddBiratPi K N hN)⁻¹.injective).mpr hden1
      rw [map_sub, map_pow, map_mul, map_pow, oddBiratPi_inv_oddC, inv_pow, hπinv_a1,
        hmaster] at hne0
      exact right_ne_zero_of_mul hne0
    have hπinv_Pt : (oddBiratPi K N hN)⁻¹ (oddProdOddTail K N) =
        oddProdEven K N / oddF K N ⟨2 * N - 1, by omega⟩ := by
      rw [eq_div_iff hfl]; exact oddBiratPi_inv_oddProdOddTail K N hN
    rw [hU_eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hs0_πfl]
    simp only [map_sub, map_mul, map_div₀, map_pow, map_one, hπinv_a1, oddBiratPi_inv_oddC,
      oddBiratPi_inv_oddProdEven K N hN, hπinv_Pt, inv_pow]
    have hπinv_π : (oddBiratPi K N hN)⁻¹ (oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩)) =
        oddF K N ⟨2 * N - 1, by omega⟩ := AlgEquiv.symm_apply_apply _ _
    rw [hπinv_π, hmaster]
    set D2 := oddA K N ⟨0, by omega⟩ ^ (2 * N + 1) * oddC K N ^ 2 -
      oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩)
    have hD2 : D2 ≠ 0 := hden2
    field_simp; dsimp only [D2]; ring
  apply oddRatFunAlgEquiv_ext
  · intro j
    rw [hU_eq_conj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, oddBiratW1_oddA, map_inv₀, map_inv₀,
      oddBiratPi_inv_s0_pi_oddA K N hN (finNeg j), oddBiratPi_inv_s0_pi_oddA K N hN j]
    have hfn0 : finNeg (⟨0, by omega⟩ : Fin (2 * N + 1)) = ⟨0, by omega⟩ := by
      ext; simp [finNeg_val]
    have heq_iff : finNeg j = ⟨0, by omega⟩ ↔ j = ⟨0, by omega⟩ :=
      ⟨fun h ↦ by rw [← finNeg_finNeg j, h, hfn0], fun h ↦ by rw [h, hfn0]⟩
    have hadj_iff : cycleAdj (finNeg j) ⟨0, by omega⟩ ↔ cycleAdj j ⟨0, by omega⟩ := by
      conv_lhs => rw [← hfn0, finNeg_eq_finSubFrom, finNeg_eq_finSubFrom, cycleAdj_finSubFrom]
    by_cases h0 : j = ⟨0, by omega⟩
    · rw [ite_eq_left (heq_iff.mpr h0), ite_eq_left h0, map_inv₀, oddBiratW1_oddA, hfn0, inv_inv]
    · rw [ite_eq_right (mt heq_iff.mp h0), ite_eq_right h0]
      by_cases ha : cycleAdj j ⟨0, by omega⟩
      · rw [ite_eq_left (hadj_iff.mpr ha), ite_eq_left ha, map_mul, oddBiratW1_oddA,
          oddBiratW1_oddA, hfn0, finNeg_finNeg, mul_inv, inv_inv, inv_inv]
      · rw [ite_eq_right (mt hadj_iff.mp ha), ite_eq_right ha, oddBiratW1_oddA,
          finNeg_finNeg, inv_inv]
  · have hVb : ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN)
        (oddB K N) = oddB K N := by
      simp only [AlgEquiv.mul_apply, oddBiratPi_oddB, map_mul, oddBiratS_oddQ, oddBiratS_oddB,
        oddBiratPi_inv_oddQ, oddBiratPi_inv_oddB, ← mul_assoc,
        mul_inv_cancel₀ (oddQ_ne_zero K N), one_mul]
    have hVq : ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN)
        (oddQ K N) = oddQ K N := by
      simp only [AlgEquiv.mul_apply, oddBiratPi_oddQ, oddBiratS_oddQ, oddBiratPi_inv_oddQ]
    rw [hU_eq_conj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, oddBiratW1_oddB, map_mul, map_pow,
      hVq, hVb, map_mul, map_pow, oddBiratW1_oddQ, oddBiratW1_oddB, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (oddQ_ne_zero K N)), one_mul]
  · have hVc : ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN)
        (oddC K N) = oddC K N := by
      simp only [AlgEquiv.mul_apply, oddBiratPi_oddC, map_inv₀, oddBiratS_oddC,
        oddBiratPi_inv_oddC, inv_inv]
    rw [hU_eq_conj, AlgEquiv.mul_apply, AlgEquiv.mul_apply, oddBiratW1_oddC, map_inv₀, hVc,
      map_inv₀, oddBiratW1_oddC, inv_inv]
  · intro j
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0]
      have hrev : oddBiratW1 K N (oddF K N ⟨2 * N - 1, by omega⟩) = oddF K N ⟨0, by omega⟩ := by
        rw [oddBiratW1_oddF]; congr 1; ext; simp only [Fin.val_rev]; omega
      rw [← hrev, hU_eq_conj]
      calc
        (oddBiratW1 K N * ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ *
            oddBiratPi K N hN) * oddBiratW1 K N) (oddBiratW1 K N (oddF K N ⟨2 * N - 1, by omega⟩))
          = oddBiratW1 K N (((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ *
              oddBiratPi K N hN) (oddF K N ⟨2 * N - 1, by omega⟩)) := by
            rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
              ← AlgEquiv.mul_apply (oddBiratW1 K N) (oddBiratW1 K N), oddBiratW1_mul_self,
              AlgEquiv.one_apply]
        _ = (oddBiratW1 K N * (oddBiratPi K N hN * oddBiratS K N ⟨2 * N - 1, by omega⟩ *
              (oddBiratPi K N hN)⁻¹)) (oddF K N ⟨2 * N - 1, by omega⟩) := by rw [← hUV_last]; rfl
        _ = ((oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN)
              (oddBiratW1 K N (oddF K N ⟨2 * N - 1, by omega⟩)) := by rw [hw₁U]; rfl
    · by_cases hjl : j.1 = 2 * N - 1
      · rw [show j = ⟨2 * N - 1, by omega⟩ from Fin.ext hjl]; exact hUV_last
      · have hj_lt : j.1 + 1 < 2 * N := by have := j.isLt; omega
        simp only [AlgEquiv.mul_apply]
        rw [oddBiratPi_inv_oddF_pos K N hN j (by omega), oddBiratPi_oddF_lt K N hN j hj_lt,
          oddBiratS_oddF, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
          oddBiratS_oddF, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega),
          oddBiratPi_oddF_lt K N hN _ (by dsimp; omega),
          oddBiratPi_inv_oddF_pos K N hN _ (by dsimp; omega)]
        congr 1; ext; dsimp; omega

/-- Birational representation of $\widetilde{W}((A_{2N} \rtimes A_1)^{(1)})$ on
$K(a_0, \dots, a_{2N}, b, c, f_1, \dots, f_{2N})$ for all $N \ge 1$
(Nakazono `arXiv:2304.03467v5`, Lemma `\label{lemma:n=odd_f_Weyl}`). -/
noncomputable def oddBiratRep (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    ExtendedAffineAnSemidirectA1Group (2 * N + 1) →*
      (RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N)) :=
  liftFromReducedGens (n := 2 * N + 1) (by omega)
    (oddBiratS K N) (oddBiratW1 K N) (oddBiratPi K N hN)
    (oddBiratS_isLiftable K N) (oddBiratW1_sq K N) (oddBiratW1_conj_s K N)
    ⟨fun k hk ↦ oddBiratPi_conj_s_lt K N hN k hk, oddBiratPi_sq_conj_s_last K N hN⟩
    (oddBiratPi_mul_oddBiratW1_sq K N hN)

/-- Value of `oddBiratRep` on `sGen ⟨k.1 + 1, _⟩` (`s_1, ..., s_{2N}`). -/
@[simp] lemma oddBiratRep_sGen_succ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (k : Fin (2 * N)) (hk : k.1 + 1 < 2 * N + 1) :
    oddBiratRep K N hN (sGen ⟨k.1 + 1, hk⟩) = oddBiratS K N k := by
  dsimp only [oddBiratRep]; rw [liftFromReducedGens_sGen_succ]
/-- Value of `oddBiratRep` on `sGen 0` ($s_0 = \pi^{-1} s_1 \pi$). -/
@[simp] lemma oddBiratRep_sGen_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (sGen 0) =
      (oddBiratPi K N hN)⁻¹ * oddBiratS K N ⟨0, by omega⟩ * oddBiratPi K N hN := by
  dsimp only [oddBiratRep]; rw [liftFromReducedGens_sGen_ofNat_zero]
/-- Value of `oddBiratRep` on `wGen 1` ($w_1$). -/
@[simp] lemma oddBiratRep_wGen_one (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (wGen 1) = oddBiratW1 K N := by
  dsimp only [oddBiratRep]; rw [liftFromReducedGens_wGen_one]
/-- Value of `oddBiratRep` on `wGen 0` ($w_0 = \pi^2 w_1$). -/
@[simp] lemma oddBiratRep_wGen_zero (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (wGen 0) = oddBiratPi K N hN ^ 2 * oddBiratW1 K N := by
  dsimp only [oddBiratRep]; rw [liftFromReducedGens_wGen_zero]
/-- Value of `oddBiratRep` on `rGen (2 * N + 1)` ($r = \pi w_1$). -/
@[simp] lemma oddBiratRep_rGen (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (rGen (2 * N + 1)) = oddBiratR K N hN := by
  dsimp only [oddBiratRep]
  rw [liftFromReducedGens_rGen, oddBiratPi_def, mul_assoc, oddBiratW1_mul_self, mul_one]
/-- Value of `oddBiratRep` on `piGen (2 * N + 1)` ($\pi$). -/
@[simp] lemma oddBiratRep_piGen (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (piGen (2 * N + 1)) = oddBiratPi K N hN := by
  dsimp only [oddBiratRep]; rw [liftFromReducedGens_piGen]

/-- Action of `oddBiratRep` for every simple reflection $s_i$ (`i : Fin (2 * N + 1)`) on $a_j$,
verifying `\eqref{eqns:WA2N_para}` including $i = 0$. -/
theorem oddBiratRep_sGen_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i j : Fin (2 * N + 1)) :
    oddBiratRep K N hN (sGen i) (oddA K N j) =
      if j = i then (oddA K N i)⁻¹
      else if cycleAdj j i then oddA K N i * oddA K N j
      else oddA K N j := by
  rcases i with ⟨_ | m, him⟩
  · rw [Fin.zero_eta, oddBiratRep_sGen_zero K N hN]
    exact oddBiratPi_inv_s0_pi_oddA K N hN j
  · rw [oddBiratRep_sGen_succ K N hN ⟨m, by omega⟩ him, oddBiratS_oddA]

/-- Every simple reflection $s_i$ (`i : Fin (2 * N + 1)`) fixes $b$. -/
@[simp] lemma oddBiratRep_sGen_oddB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N + 1)) : oddBiratRep K N hN (sGen i) (oddB K N) = oddB K N := by
  rcases i with ⟨_ | m, him⟩
  · rw [Fin.zero_eta, oddBiratRep_sGen_zero K N hN]
    simp only [AlgEquiv.mul_apply, oddBiratPi_oddB, map_mul, oddBiratS_oddQ, oddBiratS_oddB,
      oddBiratPi_inv_oddQ, oddBiratPi_inv_oddB, ← mul_assoc, mul_inv_cancel₀ (oddQ_ne_zero K N),
      one_mul]
  · rw [oddBiratRep_sGen_succ K N hN ⟨m, by omega⟩ him, oddBiratS_oddB]

/-- Every simple reflection $s_i$ (`i : Fin (2 * N + 1)`) fixes $c$. -/
@[simp] lemma oddBiratRep_sGen_oddC (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N + 1)) : oddBiratRep K N hN (sGen i) (oddC K N) = oddC K N := by
  rcases i with ⟨_ | m, him⟩
  · rw [Fin.zero_eta, oddBiratRep_sGen_zero K N hN]
    simp only [AlgEquiv.mul_apply, oddBiratPi_oddC, map_inv₀, oddBiratS_oddC, oddBiratPi_inv_oddC,
      inv_inv]
  · rw [oddBiratRep_sGen_succ K N hN ⟨m, by omega⟩ him, oddBiratS_oddC]

/-- Every simple reflection $s_i$ (`i : Fin (2 * N + 1)`) fixes $q$. -/
@[simp] lemma oddBiratRep_sGen_oddQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N + 1)) : oddBiratRep K N hN (sGen i) (oddQ K N) = oddQ K N := by
  rcases i with ⟨_ | m, him⟩
  · rw [Fin.zero_eta, oddBiratRep_sGen_zero K N hN]
    simp only [AlgEquiv.mul_apply, oddBiratPi_oddQ, oddBiratS_oddQ, oddBiratPi_inv_oddQ]
  · rw [oddBiratRep_sGen_succ K N hN ⟨m, by omega⟩ him, oddBiratS_oddQ]

end OddWeylRelations

section OddJNS2016

/-- Parameter $\mathbf{b}_0 = a_1^3 a_2^3$ in the $N = 1$ JNS2016 correspondence (`main.tex:1605`).
-/
noncomputable def jnsOddB0 (K : Type*) [Field K] : RatFun K (OddVar 1) :=
  oddA K 1 ⟨1, by omega⟩ ^ 3 * oddA K 1 ⟨2, by omega⟩ ^ 3
/-- Parameter $\mathbf{b}_1 = a_2^3$ in the $N = 1$ JNS2016 correspondence (`main.tex:1606`). -/
noncomputable def jnsOddB1 (K : Type*) [Field K] : RatFun K (OddVar 1) :=
  oddA K 1 ⟨2, by omega⟩ ^ 3
/-- Parameter $\mathbf{b}_2 = a_1 a_2^2 b$ in the $N = 1$ JNS2016 correspondence (`main.tex:1607`).
-/
noncomputable def jnsOddB2 (K : Type*) [Field K] : RatFun K (OddVar 1) :=
  oddA K 1 ⟨1, by omega⟩ * oddA K 1 ⟨2, by omega⟩ ^ 2 * oddB K 1
/-- Parameter $\mathbf{b}_3 = c^2$ in the $N = 1$ JNS2016 correspondence (`main.tex:1608`). -/
noncomputable def jnsOddB3 (K : Type*) [Field K] : RatFun K (OddVar 1) := oddC K 1 ^ 2
/-- Parameter $\mathbf{p} = q^{-3}$ in the $N = 1$ JNS2016 correspondence (`main.tex:1609`). -/
noncomputable def jnsOddP (K : Type*) [Field K] : RatFun K (OddVar 1) := (oddQ K 1 ^ 3)⁻¹
/-- Variable $\mathbf{f}_1^{(1)} = a_1^3 c^3 (q a_0^2 a_2 b + c f_2) / (a_2^3 f_1)$ in the $N = 1$
JNS2016 correspondence (`main.tex:1610`). -/
noncomputable def jnsOddF1 (K : Type*) [Field K] : RatFun K (OddVar 1) :=
  oddA K 1 ⟨1, by omega⟩ ^ 3 * oddC K 1 ^ 3 *
      (oddQ K 1 * oddA K 1 ⟨0, by omega⟩ ^ 2 * oddA K 1 ⟨2, by omega⟩ * oddB K 1 +
        oddC K 1 * oddF K 1 ⟨1, by omega⟩) /
    (oddA K 1 ⟨2, by omega⟩ ^ 3 * oddF K 1 ⟨0, by omega⟩)
/-- Variable $\mathbf{f}_1^{(2)} = a_1^3 (a_1 a_2^2 b c + f_1) / (a_2^3 c^4 f_2)$ in the $N = 1$
JNS2016 correspondence (`main.tex:1611`). -/
noncomputable def jnsOddF2 (K : Type*) [Field K] : RatFun K (OddVar 1) :=
  oddA K 1 ⟨1, by omega⟩ ^ 3 *
      (oddA K 1 ⟨1, by omega⟩ * oddA K 1 ⟨2, by omega⟩ ^ 2 * oddB K 1 * oddC K 1 +
        oddF K 1 ⟨0, by omega⟩) /
    (oddA K 1 ⟨2, by omega⟩ ^ 3 * oddC K 1 ^ 4 * oddF K 1 ⟨1, by omega⟩)
/-- Variable $\mathbf{f}_1^{(3)} = -(a_0^3 / a_1^3) f_2$ in the $N = 1$ JNS2016 correspondence
(`main.tex:1612`). -/
noncomputable def jnsOddF3 (K : Type*) [Field K] : RatFun K (OddVar 1) :=
  -(oddA K 1 ⟨0, by omega⟩ ^ 3 / oddA K 1 ⟨1, by omega⟩ ^ 3) * oddF K 1 ⟨1, by omega⟩

/-- Definitional unfolding of `jnsOddB0`. -/
lemma jnsOddB0_def (K : Type*) [Field K] :
    jnsOddB0 K = oddA K 1 ⟨1, by omega⟩ ^ 3 * oddA K 1 ⟨2, by omega⟩ ^ 3 := rfl
/-- Definitional unfolding of `jnsOddB1`. -/
lemma jnsOddB1_def (K : Type*) [Field K] : jnsOddB1 K = oddA K 1 ⟨2, by omega⟩ ^ 3 := rfl
/-- Definitional unfolding of `jnsOddB2`. -/
lemma jnsOddB2_def (K : Type*) [Field K] :
    jnsOddB2 K = oddA K 1 ⟨1, by omega⟩ * oddA K 1 ⟨2, by omega⟩ ^ 2 * oddB K 1 := rfl
/-- Definitional unfolding of `jnsOddB3`. -/
lemma jnsOddB3_def (K : Type*) [Field K] : jnsOddB3 K = oddC K 1 ^ 2 := rfl
/-- Definitional unfolding of `jnsOddP`. -/
lemma jnsOddP_def (K : Type*) [Field K] : jnsOddP K = (oddQ K 1 ^ 3)⁻¹ := rfl
/-- Definitional unfolding of `jnsOddF1`. -/
lemma jnsOddF1_def (K : Type*) [Field K] :
    jnsOddF1 K = oddA K 1 ⟨1, by omega⟩ ^ 3 * oddC K 1 ^ 3 *
      (oddQ K 1 * oddA K 1 ⟨0, by omega⟩ ^ 2 * oddA K 1 ⟨2, by omega⟩ * oddB K 1 +
        oddC K 1 * oddF K 1 ⟨1, by omega⟩) /
      (oddA K 1 ⟨2, by omega⟩ ^ 3 * oddF K 1 ⟨0, by omega⟩) := rfl
/-- Definitional unfolding of `jnsOddF2`. -/
lemma jnsOddF2_def (K : Type*) [Field K] :
    jnsOddF2 K = oddA K 1 ⟨1, by omega⟩ ^ 3 *
      (oddA K 1 ⟨1, by omega⟩ * oddA K 1 ⟨2, by omega⟩ ^ 2 * oddB K 1 * oddC K 1 +
        oddF K 1 ⟨0, by omega⟩) /
      (oddA K 1 ⟨2, by omega⟩ ^ 3 * oddC K 1 ^ 4 * oddF K 1 ⟨1, by omega⟩) := rfl
/-- Definitional unfolding of `jnsOddF3`. -/
lemma jnsOddF3_def (K : Type*) [Field K] :
    jnsOddF3 K =
      -(oddA K 1 ⟨0, by omega⟩ ^ 3 / oddA K 1 ⟨1, by omega⟩ ^ 3) * oddF K 1 ⟨1, by omega⟩ := rfl

private lemma oddQ_one_eq (K : Type*) [Field K] :
    oddQ K 1 = oddA K 1 ⟨0, by omega⟩ * oddA K 1 ⟨1, by omega⟩ * oddA K 1 ⟨2, by omega⟩ := by
  rw [oddQ_def, Fin.prod_univ_three]; rfl

private lemma oddPiCoeff_one_eq (K : Type*) [Field K] :
    oddPiCoeff K 1 =
      oddA K 1 ⟨0, by omega⟩ ^ 3 * oddA K 1 ⟨1, by omega⟩ * oddA K 1 ⟨2, by omega⟩ ^ 2 *
        oddB K 1 := by
  rw [oddPiCoeff_eq K 1 le_rfl, Fin.prod_univ_two]
  change oddA K 1 ⟨0, by omega⟩ ^ 3 *
      (oddA K 1 ⟨1, by omega⟩ ^ 1 * oddA K 1 ⟨2, by omega⟩ ^ 2) * oddB K 1 = _
  ring

/-- Under $\mathbf{r}_0 = w_1$ at $N = 1$, the JNS2016 variables $\mathbf{f}_1^{(1)}$ and
$\mathbf{f}_1^{(2)}$ are swapped, while the parameters transform as
$(\mathbf{b}_0, \mathbf{b}_1, \mathbf{b}_3, \mathbf{p}) \mapsto
(\mathbf{b}_0^{-1}, \mathbf{b}_1 / \mathbf{b}_0, \mathbf{b}_3^{-1}, \mathbf{p}^{-1})$. -/
theorem oddBiratRep_wGen_one_jnsOdd (K : Type*) [Field K] :
    oddBiratRep K 1 le_rfl (wGen 1) (jnsOddB0 K) = (jnsOddB0 K)⁻¹ ∧
    oddBiratRep K 1 le_rfl (wGen 1) (jnsOddB1 K) = jnsOddB1 K / jnsOddB0 K ∧
    oddBiratRep K 1 le_rfl (wGen 1) (jnsOddB3 K) = (jnsOddB3 K)⁻¹ ∧
    oddBiratRep K 1 le_rfl (wGen 1) (jnsOddP K) = (jnsOddP K)⁻¹ ∧
    oddBiratRep K 1 le_rfl (wGen 1) (jnsOddF1 K) = jnsOddF2 K ∧
    oddBiratRep K 1 le_rfl (wGen 1) (jnsOddF2 K) = jnsOddF1 K := by
  have ha0 := oddA_ne_zero K 1 ⟨0, by omega⟩; have ha1 := oddA_ne_zero K 1 ⟨1, by omega⟩
  have ha2 := oddA_ne_zero K 1 ⟨2, by omega⟩; have hc := oddC_ne_zero K 1
  have hf0 := oddF_ne_zero K 1 ⟨0, by omega⟩; have hf1 := oddF_ne_zero K 1 ⟨1, by omega⟩
  have hfn0 : finNeg (⟨0, by omega⟩ : Fin 3) = ⟨0, by omega⟩ := by decide
  have hfn1 : finNeg (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := by decide
  have hfn2 : finNeg (⟨2, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := by decide
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := by decide
  have hrev1 : Fin.rev (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := by decide
  have hf12 : oddBiratRep K 1 le_rfl (wGen 1) (jnsOddF1 K) = jnsOddF2 K := by
    rw [oddBiratRep_wGen_one, jnsOddF1_def, jnsOddF2_def]
    simp only [map_div₀, map_mul, map_add, map_pow, oddBiratW1_oddA, oddBiratW1_oddB,
      oddBiratW1_oddC, oddBiratW1_oddQ, oddBiratW1_oddF, hfn0, hfn1, hfn2, hrev0, hrev1]
    rw [oddQ_one_eq]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, hf12, ?_⟩
  · rw [oddBiratRep_wGen_one, jnsOddB0_def]
    simp only [map_mul, map_pow, oddBiratW1_oddA, hfn1, hfn2]; field_simp
  · rw [oddBiratRep_wGen_one, jnsOddB1_def, jnsOddB0_def]
    simp only [map_pow, oddBiratW1_oddA, hfn2]; field_simp
  · rw [oddBiratRep_wGen_one, jnsOddB3_def]; simp only [map_pow, oddBiratW1_oddC, inv_pow]
  · rw [oddBiratRep_wGen_one, jnsOddP_def]
    simp only [map_inv₀, map_pow, oddBiratW1_oddQ, inv_pow, inv_inv]
  · rw [← hf12, oddBiratRep_wGen_one]
    exact DFunLike.congr_fun (oddBiratW1_mul_self K 1) (jnsOddF1 K)

/-- Under $\boldsymbol{\pi} = r$ at $N = 1$, $\mathbf{f}_1^{(3)}$ is fixed and
$r(f_1) = -(a_2^3 / a_1^3) \mathbf{f}_1^{(1)}$. -/
theorem oddBiratRep_rGen_jnsOdd (K : Type*) [Field K] :
    oddBiratRep K 1 le_rfl (rGen 3) (jnsOddB1 K) = (jnsOddB1 K)⁻¹ ∧
    oddBiratRep K 1 le_rfl (rGen 3) (jnsOddB3 K) = jnsOddB3 K ∧
    oddBiratRep K 1 le_rfl (rGen 3) (jnsOddP K) = (jnsOddP K)⁻¹ ∧
    oddBiratRep K 1 le_rfl (rGen 3) (jnsOddF3 K) = jnsOddF3 K ∧
    oddBiratRep K 1 le_rfl (rGen 3) (oddF K 1 ⟨0, by omega⟩) =
      -(oddA K 1 ⟨2, by omega⟩ ^ 3 / oddA K 1 ⟨1, by omega⟩ ^ 3) * jnsOddF1 K := by
  have ha0 := oddA_ne_zero K 1 ⟨0, by omega⟩; have ha1 := oddA_ne_zero K 1 ⟨1, by omega⟩
  have ha2 := oddA_ne_zero K 1 ⟨2, by omega⟩; have hc := oddC_ne_zero K 1
  have hf0 := oddF_ne_zero K 1 ⟨0, by omega⟩
  have hs0 : finSubFrom 1 (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := by decide
  have hs1 : finSubFrom 1 (⟨1, by omega⟩ : Fin 3) = ⟨0, by omega⟩ := by decide
  have hs2 : finSubFrom 1 (⟨2, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [oddBiratRep_rGen, jnsOddB1_def, map_pow, oddBiratR_oddA, hs2, inv_pow]
  · rw [oddBiratRep_rGen, jnsOddB3_def, map_pow, oddBiratR_oddC]
  · rw [oddBiratRep_rGen, jnsOddP_def, map_inv₀, map_pow, oddBiratR_oddQ, inv_pow, inv_inv]
  · rw [oddBiratRep_rGen, jnsOddF3_def]
    simp only [map_mul, map_neg, map_div₀, map_pow, oddBiratR_oddA, hs0, hs1]
    rw [oddBiratR_oddF, dite_eq_right (by decide)]; field_simp
  · rw [oddBiratRep_rGen, oddBiratR_oddF, dite_eq_left rfl, jnsOddF1_def,
      oddProdOdd_def, oddProdEven_def, oddPiCoeff_one_eq, oddQ_one_eq]
    simp only [Fin.prod_univ_one]
    change -(oddC K 1 ^ 4 / oddF K 1 ⟨0, by omega⟩) *
        (oddF K 1 ⟨1, by omega⟩ +
          oddA K 1 ⟨0, by omega⟩ ^ 3 * oddA K 1 ⟨1, by omega⟩ * oddA K 1 ⟨2, by omega⟩ ^ 2 *
            oddB K 1 / oddC K 1) = _
    field_simp; ring

end OddJNS2016

section OddTranslations

/-- Action of $\pi^m$ on $a_j$: $\pi^m(a_j) = a_{(j + m) \bmod (2N + 1)}$. -/
lemma oddBiratPi_pow_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ)
    (j : Fin (2 * N + 1)) :
    (oddBiratPi K N hN ^ m) (oddA K N j) =
      oddA K N ⟨(j.1 + m) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ := by
  induction m generalizing j with
  | zero => simp only [pow_zero, AlgEquiv.one_apply, add_zero, Nat.mod_eq_of_lt j.isLt, Fin.eta]
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, oddBiratPi_oddA]; congr 1; ext; dsimp
    rw [Nat.add_mod ((j.1 + m) % (2 * N + 1)), Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Action of $\pi^m$ on $b$: $\pi^m(b) = q^m b$. -/
lemma oddBiratPi_pow_oddB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    (oddBiratPi K N hN ^ m) (oddB K N) = oddQ K N ^ m * oddB K N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, oddBiratPi_oddQ, oddBiratPi_oddB,
      pow_succ, mul_assoc]

/-- Action of $\pi^m$ on $c$: $\pi^m(c) = c$ for even $m$ and $c^{-1}$ for odd $m$. -/
lemma oddBiratPi_pow_oddC (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    (oddBiratPi K N hN ^ m) (oddC K N) = if Even m then oddC K N else (oddC K N)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih]
    by_cases hm : Even m
    · rw [ite_eq_left hm, ite_eq_right (Nat.not_even_iff_odd.mpr hm.add_one), oddBiratPi_oddC]
    · rw [ite_eq_right hm, ite_eq_left ((Nat.not_even_iff_odd.mp hm).add_one), map_inv₀,
        oddBiratPi_oddC, inv_inv]

/-- Action of $\pi^m$ on $q$: $\pi^m(q) = q$. -/
@[simp] lemma oddBiratPi_pow_oddQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    (oddBiratPi K N hN ^ m) (oddQ K N) = oddQ K N := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, oddBiratPi_oddQ]

/-- Action of $\pi^{-m}$ on $a_j$ for $m \le j$. -/
lemma oddBiratPi_inv_pow_oddA_of_le (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (m : ℕ) (j : Fin (2 * N + 1)) (hm : m ≤ j.1) :
    ((oddBiratPi K N hN)⁻¹ ^ m) (oddA K N j) = oddA K N ⟨j.1 - m, by omega⟩ := by
  rw [inv_pow (oddBiratPi K N hN) m]
  apply (AlgEquiv.symm_apply_eq (oddBiratPi K N hN ^ m)).mpr
  rw [oddBiratPi_pow_oddA]; congr 1; ext; dsimp
  rw [show j.1 - m + m = j.1 by omega, Nat.mod_eq_of_lt j.isLt]

/-- Action of $\pi^{-m}$ on $b$: $\pi^{-m}(b) = (q^m)^{-1} b$. -/
lemma oddBiratPi_inv_pow_oddB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    ((oddBiratPi K N hN)⁻¹ ^ m) (oddB K N) = (oddQ K N ^ m)⁻¹ * oddB K N := by
  rw [inv_pow (oddBiratPi K N hN) m]
  apply (AlgEquiv.symm_apply_eq (oddBiratPi K N hN ^ m)).mpr
  rw [map_mul, map_inv₀, map_pow, oddBiratPi_pow_oddQ, oddBiratPi_pow_oddB, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (oddQ_ne_zero K N)), one_mul]

/-- Action of $\pi^{-m}$ on $c$: $\pi^{-m}(c) = c$ for even $m$ and $c^{-1}$ for odd $m$. -/
lemma oddBiratPi_inv_pow_oddC (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    ((oddBiratPi K N hN)⁻¹ ^ m) (oddC K N) = if Even m then oddC K N else (oddC K N)⁻¹ := by
  rw [inv_pow (oddBiratPi K N hN) m]
  apply (AlgEquiv.symm_apply_eq (oddBiratPi K N hN ^ m)).mpr
  by_cases hm : Even m
  · rw [ite_eq_left hm, oddBiratPi_pow_oddC, ite_eq_left hm]
  · rw [ite_eq_right hm, map_inv₀, oddBiratPi_pow_oddC, ite_eq_right hm, inv_inv]

/-- Action of $\pi^{-m}$ on `cSignPow (oddC K N) r`: shifts the index parity by $m$. -/
lemma oddBiratPi_inv_pow_cSignPow (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m r : ℕ) :
    ((oddBiratPi K N hN)⁻¹ ^ m) (cSignPow (oddC K N) r) = cSignPow (oddC K N) (r + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, ← add_assoc, cSignPow_succ, cSignPow_def]
    split_ifs <;> simp only [map_inv₀, map_pow, oddBiratPi_inv_oddC, inv_pow, inv_inv]

/-- Action of $\pi^{-m}$ on $f_j$ for $m \le j$: $\pi^{-m}(f_j) = f_{j - m}$. -/
lemma oddBiratPi_inv_pow_oddF_of_le (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (m : ℕ) (j : Fin (2 * N)) (hm : m ≤ j.1) :
    ((oddBiratPi K N hN)⁻¹ ^ m) (oddF K N j) = oddF K N ⟨j.1 - m, by omega⟩ := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih j (by omega),
      oddBiratPi_inv_oddF_pos K N hN _ (by dsimp; omega)]
    rfl

/-- Action of `oddBiratRep` on $\hat{T}_0 = \pi^{-(2N+1)}$ in terms of `oddBiratPi`. -/
lemma oddBiratRep_tHat0_eq_pi_inv_pow (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (tHat0Gen (2 * N + 1)) = (oddBiratPi K N hN)⁻¹ ^ (2 * N + 1) := by
  rw [tHat0Gen_def, map_inv, map_pow, oddBiratRep_piGen, inv_pow]

/-- Action of $\hat{T}_0 = \pi^{-(2N+1)}$ on $a_j$: $\hat{T}_0(a_j) = a_j$ (`main.tex:1638`). -/
@[simp] theorem oddBiratRep_tHat0_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N + 1)) :
    oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddA K N j) = oddA K N j := by
  rw [oddBiratRep_tHat0_eq_pi_inv_pow, inv_pow (oddBiratPi K N hN) (2 * N + 1)]
  apply (AlgEquiv.symm_apply_eq (oddBiratPi K N hN ^ (2 * N + 1))).mpr
  rw [oddBiratPi_pow_oddA]; congr 1; ext; dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Action of $\hat{T}_0 = \pi^{-(2N+1)}$ on $b$: $\hat{T}_0(b) = q^{-(2N+1)} b$
(`main.tex:1638`). -/
@[simp] theorem oddBiratRep_tHat0_oddB (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddB K N) =
      (oddQ K N ^ (2 * N + 1))⁻¹ * oddB K N := by
  rw [oddBiratRep_tHat0_eq_pi_inv_pow, oddBiratPi_inv_pow_oddB]

/-- Action of $\hat{T}_0 = \pi^{-(2N+1)}$ on $c$: $\hat{T}_0(c) = c^{-1}$ (`main.tex:1638`). -/
@[simp] theorem oddBiratRep_tHat0_oddC (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddC K N) = (oddC K N)⁻¹ := by
  rw [oddBiratRep_tHat0_eq_pi_inv_pow, oddBiratPi_inv_pow_oddC,
    ite_eq_right (Nat.not_even_iff_odd.mpr ⟨N, rfl⟩)]

/-- Action of $\hat{T}_0 = \pi^{-(2N+1)}$ on $q$: $\hat{T}_0(q) = q$ (`main.tex:1638`). -/
@[simp] theorem oddBiratRep_tHat0_oddQ (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddQ K N) = oddQ K N := by
  rw [oddBiratRep_tHat0_eq_pi_inv_pow, inv_pow (oddBiratPi K N hN) (2 * N + 1)]
  apply (AlgEquiv.symm_apply_eq (oddBiratPi K N hN ^ (2 * N + 1))).mpr
  exact (oddBiratPi_pow_oddQ K N hN (2 * N + 1)).symm

private lemma list_range_succ_cons (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    conv_lhs => rw [List.range_succ, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

private noncomputable def oddSDescProd (K : Type*) [Field K] (N : ℕ) :
    ℕ → (RatFun K (OddVar N) ≃ₐ[K] RatFun K (OddVar N))
  | 0 => 1
  | m + 1 =>
    if hm : m < 2 * N then oddBiratS K N ⟨m, hm⟩ * oddSDescProd K N m else oddSDescProd K N m

private lemma oddBiratRep_tGen_zero_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    oddBiratRep K N hN (tGen (n := 2 * N + 1) (by omega) ⟨0, by omega⟩) =
      oddBiratPi K N hN * oddSDescProd K N (2 * N) := by
  rw [tGen_zero, map_mul, oddBiratRep_piGen]; congr 1
  suffices h : ∀ m : ℕ, m ≤ 2 * N →
      oddBiratRep K N hN (((List.range m).map
        (fun k ↦ sGen (n := 2 * N + 1) ⟨2 * N + 1 - 1 - (2 * N - m + k), by omega⟩)).prod) =
      oddSDescProd K N m by
    have hsub : 2 * N + 1 - 1 = 2 * N := by omega
    simpa only [Nat.sub_self, zero_add, hsub] using h (2 * N) le_rfl
  intro m hm; induction m with
  | zero => simp [oddSDescProd]
  | succ m ih =>
    rw [list_range_succ_cons, List.map_cons, List.map_map, List.prod_cons, map_mul]
    have hfirst : (⟨2 * N + 1 - 1 - (2 * N - (m + 1) + 0), by omega⟩ : Fin (2 * N + 1)) =
        ⟨(⟨m, by omega⟩ : Fin (2 * N)).1 + 1, by omega⟩ := by ext; dsimp; omega
    rw [hfirst, oddBiratRep_sGen_succ]
    have htail : ((List.range m).map
        ((fun k ↦ sGen (n := 2 * N + 1) ⟨2 * N + 1 - 1 - (2 * N - (m + 1) + k), by omega⟩) ∘
          (· + 1))) =
        (List.range m).map
          (fun k ↦ sGen (n := 2 * N + 1) ⟨2 * N + 1 - 1 - (2 * N - m + k), by omega⟩) :=
      List.map_congr_left fun k _ ↦ congrArg sGen (Fin.ext (by dsimp; omega))
    rw [htail, ih (by omega), oddSDescProd, dite_eq_left (by omega)]

private lemma prod_oddA_shift_split_last (K : Type*) [Field K] (N s m : ℕ)
    (h1 : 1 ≤ m) (h2 : s + m ≤ 2 * N + 1) :
    (∏ r : Fin m, oddA K N ⟨r.1 + s, by omega⟩) =
      (∏ r : Fin (m - 1), oddA K N ⟨r.1 + s, by omega⟩) * oddA K N ⟨m - 1 + s, by omega⟩ := by
  have heq : (∏ r : Fin (m - 1 + 1), oddA K N ⟨r.1 + s, by omega⟩) =
      ∏ r : Fin m, oddA K N ⟨r.1 + s, by omega⟩ :=
    Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [← heq, Fin.prod_univ_castSucc]; rfl

private lemma oddSDescProd_oddA_lt (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m < 2 * N) (j : Fin (2 * N + 1)) :
    oddSDescProd K N m (oddA K N j) =
      if j.1 = 0 then ∏ r : Fin (m + 1), oddA K N ⟨r.1, by omega⟩
      else if j.1 = 1 then (∏ r : Fin m, oddA K N ⟨r.1 + 1, by omega⟩)⁻¹
      else if j.1 ≤ m then oddA K N ⟨j.1 - 1, by omega⟩
      else if j.1 = m + 1 then oddA K N ⟨m, by omega⟩ * oddA K N ⟨m + 1, by omega⟩
      else oddA K N j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    have hstep : oddSDescProd K N (m + 1) = oddBiratS K N ⟨m, by omega⟩ * oddSDescProd K N m := by
      rw [oddSDescProd, dite_eq_left (by omega)]
    have hmod : (m + 2) % (2 * N + 1) = m + 2 := Nat.mod_eq_of_lt (by omega)
    have hs_fix : ∀ r : ℕ, (hr : r < m) →
        oddBiratS K N ⟨m, by omega⟩ (oddA K N ⟨r, by omega⟩) = oddA K N ⟨r, by omega⟩ :=
      fun r hr ↦ oddBiratS_oddA_other K N ⟨m, by omega⟩ ⟨r, by omega⟩
        (by dsimp; omega) (by dsimp; omega) (by dsimp; rw [hmod]; omega)
    have hs_m : oddBiratS K N ⟨m, by omega⟩ (oddA K N ⟨m, by omega⟩) =
        oddA K N ⟨m + 1, by omega⟩ * oddA K N ⟨m, by omega⟩ := oddBiratS_oddA_left K N ⟨m, by omega⟩
    have hs_m1 : oddBiratS K N ⟨m, by omega⟩ (oddA K N ⟨m + 1, by omega⟩) =
        (oddA K N ⟨m + 1, by omega⟩)⁻¹ := oddBiratS_oddA_self K N ⟨m, by omega⟩
    have hs_m2 : oddBiratS K N ⟨m, by omega⟩ (oddA K N ⟨m + 2, by omega⟩) =
        oddA K N ⟨m + 1, by omega⟩ * oddA K N ⟨m + 2, by omega⟩ := by
      have hidx : (⟨m + 2, by omega⟩ : Fin (2 * N + 1)) =
          ⟨((⟨m, by omega⟩ : Fin (2 * N)).1 + 2) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp; exact hmod.symm
      rw [hidx]; exact oddBiratS_oddA_right K N ⟨m, by omega⟩
    rw [hstep, AlgEquiv.mul_apply]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [oddSDescProd, AlgEquiv.one_apply]
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0, show j = ⟨0, by omega⟩ from Fin.ext hj0, hs_m, Fin.prod_univ_two]
        dsimp; ring
      · rw [ite_eq_right hj0]
        by_cases hj1 : j.1 = 1
        · rw [ite_eq_left hj1, show j = ⟨1, by omega⟩ from Fin.ext hj1, hs_m1, Fin.prod_univ_one]
          rfl
        · rw [ite_eq_right hj1, ite_eq_right (show ¬ j.1 ≤ 1 by omega)]
          by_cases hj2 : j.1 = 2
          · rw [ite_eq_left hj2, show j = ⟨2, by omega⟩ from Fin.ext hj2]; exact hs_m2
          · rw [ite_eq_right hj2]
            exact oddBiratS_oddA_other K N ⟨0, by omega⟩ j
              (by dsimp; omega) (by dsimp; omega) (by dsimp; rw [hmod]; omega)
    · rw [ih hm_pos (by omega) j]
      by_cases hj0 : j.1 = 0
      · rw [ite_eq_left hj0, ite_eq_left hj0, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
          map_mul, map_prod]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [Finset.prod_congr rfl fun r _ ↦ hs_fix r.1 r.isLt, hs_m, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]; ring
      · rw [ite_eq_right hj0, ite_eq_right hj0]
        by_cases hj1 : j.1 = 1
        · rw [ite_eq_left hj1, ite_eq_left hj1, map_inv₀]; congr 1
          rw [prod_oddA_shift_split_last K N 1 m hm_pos (by omega), Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [prod_oddA_shift_split_last K N 1 m hm_pos (by omega), map_mul, map_prod]
          have hlast : (⟨m - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨m, by omega⟩ := by
            ext; dsimp; omega
          rw [hlast, Finset.prod_congr rfl fun r _ ↦ hs_fix (r.1 + 1) (by omega), hs_m]; ring
        · rw [ite_eq_right hj1, ite_eq_right hj1]
          by_cases hjm : j.1 ≤ m
          · rw [ite_eq_left hjm, ite_eq_left (by omega : j.1 ≤ m + 1), hs_fix (j.1 - 1) (by omega)]
          · rw [ite_eq_right hjm]
            by_cases hjm1 : j.1 = m + 1
            · rw [ite_eq_left hjm1, ite_eq_left (by omega : j.1 ≤ m + 1), map_mul, hs_m, hs_m1]
              have ha := oddA_ne_zero K N ⟨m + 1, by omega⟩
              have hidx : (⟨j.1 - 1, by omega⟩ : Fin (2 * N + 1)) = ⟨m, by omega⟩ := by
                ext; dsimp; omega
              rw [hidx]; field_simp
            · rw [ite_eq_right hjm1, ite_eq_right (by omega : ¬ j.1 ≤ m + 1)]
              by_cases hjm2 : j.1 = m + 2
              · rw [ite_eq_left hjm2, show j = ⟨m + 2, by omega⟩ from Fin.ext hjm2, hs_m2]
              · rw [ite_eq_right hjm2]
                exact oddBiratS_oddA_other K N ⟨m, by omega⟩ j
                  (by dsimp; omega) (by dsimp; omega) (by dsimp; rw [hmod]; omega)

private lemma oddBiratRep_tGen_zero_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N + 1)) :
    oddBiratRep K N hN (tGen (n := 2 * N + 1) (by omega) ⟨0, by omega⟩) (oddA K N j) =
      if j.1 = 0 then oddQ K N * oddA K N ⟨0, by omega⟩
      else if j.1 = 1 then (oddQ K N)⁻¹ * oddA K N ⟨1, by omega⟩
      else oddA K N j := by
  have hdesc : oddSDescProd K N (2 * N) =
      oddBiratS K N ⟨2 * N - 1, by omega⟩ * oddSDescProd K N (2 * N - 1) := by
    conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega]
    rw [oddSDescProd, dite_eq_left (by omega)]
  rw [oddBiratRep_tGen_zero_eq K N hN, hdesc, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    oddSDescProd_oddA_lt K N hN (2 * N - 1) (by omega) (by omega) j]
  have hmod_last : (2 * N - 1 + 2) % (2 * N + 1) = 0 := by
    rw [show 2 * N - 1 + 2 = 2 * N + 1 by omega, Nat.mod_self]
  have hidx_2N : (⟨(⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 1, by omega⟩ : Fin (2 * N + 1)) =
      ⟨2 * N, by omega⟩ := by ext; dsimp; omega
  have hs_last_fix : ∀ r : ℕ, 1 ≤ r → (hr2 : r < 2 * N - 1) →
      oddBiratS K N ⟨2 * N - 1, by omega⟩ (oddA K N ⟨r, by omega⟩) = oddA K N ⟨r, by omega⟩ :=
    fun r hr1 hr2 ↦ oddBiratS_oddA_other K N ⟨2 * N - 1, by omega⟩ ⟨r, by omega⟩
      (by dsimp; omega) (by dsimp; omega) (by dsimp; rw [hmod_last]; omega)
  have hs_last_0 : oddBiratS K N ⟨2 * N - 1, by omega⟩ (oddA K N ⟨0, by omega⟩) =
      oddA K N ⟨2 * N, by omega⟩ * oddA K N ⟨0, by omega⟩ := by
    have h0 : (⟨0, by omega⟩ : Fin (2 * N + 1)) =
        ⟨((⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 2) % (2 * N + 1),
          Nat.mod_lt _ (by omega)⟩ := by ext; dsimp; exact hmod_last.symm
    rw [h0, oddBiratS_oddA_right, hidx_2N, ← h0]
  have hs_last_m : oddBiratS K N ⟨2 * N - 1, by omega⟩ (oddA K N ⟨2 * N - 1, by omega⟩) =
      oddA K N ⟨2 * N, by omega⟩ * oddA K N ⟨2 * N - 1, by omega⟩ := by
    simpa only [hidx_2N] using oddBiratS_oddA_left K N ⟨2 * N - 1, by omega⟩
  have hs_last_2N : oddBiratS K N ⟨2 * N - 1, by omega⟩ (oddA K N ⟨2 * N, by omega⟩) =
      (oddA K N ⟨2 * N, by omega⟩)⁻¹ := by
    simpa only [hidx_2N] using oddBiratS_oddA_self K N ⟨2 * N - 1, by omega⟩
  have hQ_split : oddQ K N = (∏ r : Fin (2 * N - 1 + 1), oddA K N ⟨r.1, by omega⟩) *
      oddA K N ⟨2 * N, by omega⟩ := by
    rw [oddQ_def, Fin.prod_univ_castSucc]; congr 1
    exact Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  have hπ_2N : oddBiratPi K N hN (oddA K N ⟨2 * N, by omega⟩) = oddA K N ⟨0, by omega⟩ := by
    rw [oddBiratPi_oddA]; congr 1; ext; dsimp; exact Nat.mod_self _
  have hπ_0 : oddBiratPi K N hN (oddA K N ⟨0, by omega⟩) = oddA K N ⟨1, by omega⟩ := by
    rw [oddBiratPi_oddA]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  by_cases hj0 : j.1 = 0
  · rw [ite_eq_left hj0, ite_eq_left hj0]
    have hsplit : (∏ r : Fin (2 * N - 1 + 1), oddA K N ⟨r.1, by omega⟩) =
        oddA K N ⟨0, by omega⟩ * (∏ r : Fin (2 * N - 2), oddA K N ⟨r.1 + 1, by omega⟩) *
          oddA K N ⟨2 * N - 1, by omega⟩ := by
      rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
      rw [prod_oddA_shift_split_last K N 1 (2 * N - 1) (by omega) (by omega), ← mul_assoc]
      congr 2; ext; dsimp; omega
    have hs_prod : oddBiratS K N ⟨2 * N - 1, by omega⟩
        (∏ r : Fin (2 * N - 1 + 1), oddA K N ⟨r.1, by omega⟩) =
        oddQ K N * oddA K N ⟨2 * N, by omega⟩ := by
      rw [hsplit, map_mul, map_mul, map_prod, hs_last_0, hs_last_m,
        Finset.prod_congr rfl fun r _ ↦ hs_last_fix (r.1 + 1) (by omega) (by omega), hQ_split,
        hsplit]; ring
    rw [hs_prod, map_mul, oddBiratPi_oddQ, hπ_2N]
  · rw [ite_eq_right hj0, ite_eq_right hj0]
    by_cases hj1 : j.1 = 1
    · rw [ite_eq_left hj1, ite_eq_left hj1]
      have hsplit : (∏ r : Fin (2 * N - 1), oddA K N ⟨r.1 + 1, by omega⟩) =
          (∏ r : Fin (2 * N - 2), oddA K N ⟨r.1 + 1, by omega⟩) *
            oddA K N ⟨2 * N - 1, by omega⟩ := by
        rw [prod_oddA_shift_split_last K N 1 (2 * N - 1) (by omega) (by omega)]
        congr 2; ext; dsimp; omega
      have hs_prod : oddBiratS K N ⟨2 * N - 1, by omega⟩
          (∏ r : Fin (2 * N - 1), oddA K N ⟨r.1 + 1, by omega⟩) =
          oddQ K N * (oddA K N ⟨0, by omega⟩)⁻¹ := by
        rw [hsplit, map_mul, map_prod, hs_last_m,
          Finset.prod_congr rfl fun r _ ↦ hs_last_fix (r.1 + 1) (by omega) (by omega), hQ_split,
          Fin.prod_univ_succ]
        change (∏ r : Fin (2 * N - 2), oddA K N ⟨r.1 + 1, by omega⟩) *
            (oddA K N ⟨2 * N, by omega⟩ * oddA K N ⟨2 * N - 1, by omega⟩) =
          oddA K N ⟨0, by omega⟩ * (∏ r : Fin (2 * N - 1), oddA K N ⟨r.1 + 1, by omega⟩) *
            oddA K N ⟨2 * N, by omega⟩ * (oddA K N ⟨0, by omega⟩)⁻¹
        rw [hsplit]; have ha0 := oddA_ne_zero K N ⟨0, by omega⟩; field_simp
      rw [map_inv₀, hs_prod, map_inv₀, map_mul, map_inv₀, oddBiratPi_oddQ, hπ_0, mul_inv, inv_inv]
    · rw [ite_eq_right hj1, ite_eq_right hj1]
      by_cases hjm : j.1 ≤ 2 * N - 1
      · rw [ite_eq_left hjm, hs_last_fix (j.1 - 1) (by omega) (by omega), oddBiratPi_oddA]
        congr 1; ext; dsimp; rw [show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.isLt]
      · have hj_eq : j.1 = 2 * N := by have := j.isLt; omega
        rw [ite_eq_right hjm, ite_eq_left (by omega : j.1 = 2 * N - 1 + 1)]
        have hidx : (⟨2 * N - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx, map_mul, hs_last_m, hs_last_2N]
        have ha2N := oddA_ne_zero K N ⟨2 * N, by omega⟩
        have hsimp : oddA K N ⟨2 * N, by omega⟩ * oddA K N ⟨2 * N - 1, by omega⟩ *
            (oddA K N ⟨2 * N, by omega⟩)⁻¹ = oddA K N ⟨2 * N - 1, by omega⟩ := by field_simp
        rw [hsimp, oddBiratPi_oddA]; congr 1; ext; dsimp
        rw [show 2 * N - 1 + 1 = 2 * N by omega, Nat.mod_eq_of_lt (by omega : 2 * N < 2 * N + 1),
          hj_eq]

/-- Action of the lattice translation $T_{i+1}$ (`tGen i`, `i : Fin (2 * N + 1)`) on $a_j$
(`main.tex:1629-1635`). -/
theorem oddBiratRep_tGen_oddA (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i j : Fin (2 * N + 1)) :
    oddBiratRep K N hN (tGen (n := 2 * N + 1) (by omega) i) (oddA K N j) =
      if j = i then oddQ K N * oddA K N i
      else if j.1 = (i.1 + 1) % (2 * N + 1) then (oddQ K N)⁻¹ * oddA K N j
      else oddA K N j := by
  rcases i with ⟨m, hm⟩; induction m generalizing j with
  | zero =>
    rw [oddBiratRep_tGen_zero_oddA K N hN j,
      show (0 + 1) % (2 * N + 1) = 1 from Nat.mod_eq_of_lt (by omega)]
    by_cases hj0 : j.1 = 0
    · rw [ite_eq_left hj0, ite_eq_left (Fin.ext hj0)]
    · rw [ite_eq_right hj0, ite_eq_right (fun h ↦ hj0 (congrArg Fin.val h))]
      by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [ite_eq_left hj1, ite_eq_left hj1, hj_eq]
      · rw [ite_eq_right hj1, ite_eq_right hj1]
  | succ m ih =>
    rw [tGen_succ, map_mul, map_mul, map_inv, oddBiratRep_piGen, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, oddBiratPi_inv_oddA, ih _ (by omega)]
    let jm : Fin (2 * N + 1) := ⟨(j.1 + 2 * N) % (2 * N + 1), Nat.mod_lt _ (by omega)⟩
    have hj := j.isLt
    have hmj : jm.1 = if j.1 = 0 then 2 * N else j.1 - 1 := by
      dsimp only [jm]; split_ifs with hj0
      · simp [hj0, Nat.mod_eq_of_lt (by omega : 2 * N < 2 * N + 1)]
      · rw [Nat.mod_eq_sub_mod (by omega : 2 * N + 1 ≤ j.1 + 2 * N),
          Nat.mod_eq_of_lt (by omega : j.1 + 2 * N - (2 * N + 1) < 2 * N + 1)]; omega
    have hπ_jm : oddBiratPi K N hN (oddA K N jm) = oddA K N j := by
      rw [oddBiratPi_oddA]; congr 1; ext; dsimp [jm]
      rw [Nat.add_mod ((j.1 + 2 * N) % (2 * N + 1)), Nat.mod_mod, ← Nat.add_mod,
        show j.1 + 2 * N + 1 = j.1 + (2 * N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have heq_iff : jm = ⟨m, by omega⟩ ↔ j = ⟨m + 1, hm⟩ := by
      simp only [Fin.ext_iff, hmj]; split_ifs <;> omega
    have hnext_iff : jm.1 = (m + 1) % (2 * N + 1) ↔ j.1 = (m + 1 + 1) % (2 * N + 1) := by
      rw [hmj, Nat.mod_eq_of_lt (by omega : m + 1 < 2 * N + 1)]
      have hm2 : (m + 1 + 1) % (2 * N + 1) = if m + 2 < 2 * N + 1 then m + 2 else 0 := by
        split_ifs with h; · exact Nat.mod_eq_of_lt (by omega)
        · rw [show m + 1 + 1 = 2 * N + 1 by omega, Nat.mod_self]
      rw [hm2]; split_ifs <;> omega
    by_cases h1 : j = ⟨m + 1, hm⟩
    · rw [ite_eq_left (heq_iff.mpr h1), ite_eq_left h1, map_mul, oddBiratPi_oddQ, oddBiratPi_oddA]
      congr 2; ext; dsimp; exact Nat.mod_eq_of_lt hm
    · rw [ite_eq_right (mt heq_iff.mp h1), ite_eq_right h1]
      by_cases h2 : j.1 = (m + 1 + 1) % (2 * N + 1)
      · rw [ite_eq_left (hnext_iff.mpr h2), ite_eq_left h2, map_mul, map_inv₀, oddBiratPi_oddQ,
          hπ_jm]
      · rw [ite_eq_right (mt hnext_iff.mp h2), ite_eq_right h2, hπ_jm]

/-- Action of the lattice translation $T_{i+1}$ (`tGen i`) on $(b, c, q)$ (`main.tex:1636`). -/
theorem oddBiratRep_tGen_params (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (i : Fin (2 * N + 1)) :
    oddBiratRep K N hN (tGen (n := 2 * N + 1) (by omega) i) (oddB K N) = oddQ K N * oddB K N ∧
    oddBiratRep K N hN (tGen (n := 2 * N + 1) (by omega) i) (oddC K N) = (oddC K N)⁻¹ ∧
    oddBiratRep K N hN (tGen (n := 2 * N + 1) (by omega) i) (oddQ K N) = oddQ K N := by
  have hSfix : ∀ m, oddSDescProd K N m (oddB K N) = oddB K N ∧
      oddSDescProd K N m (oddC K N) = oddC K N ∧ oddSDescProd K N m (oddQ K N) = oddQ K N := by
    intro m; induction m with
    | zero => simp [oddSDescProd]
    | succ m ih =>
      rw [oddSDescProd]; split_ifs
      · simp [AlgEquiv.mul_apply, ih.1, ih.2.1, ih.2.2]
      · exact ih
  rcases i with ⟨m, hm⟩; induction m with
  | zero =>
    rw [oddBiratRep_tGen_zero_eq K N hN]
    simp [AlgEquiv.mul_apply, (hSfix (2 * N)).1, (hSfix (2 * N)).2.1, (hSfix (2 * N)).2.2]
  | succ m ih =>
    have hprev := ih (by omega)
    rw [tGen_succ, map_mul, map_mul, map_inv, oddBiratRep_piGen]
    refine ⟨?_, ?_, ?_⟩
    · simp only [AlgEquiv.mul_apply, oddBiratPi_inv_oddB, map_mul, map_inv₀, hprev.2.2, hprev.1,
        oddBiratPi_oddQ, oddBiratPi_oddB]
      have hq := oddQ_ne_zero K N; field_simp
    · simp only [AlgEquiv.mul_apply, oddBiratPi_inv_oddC, map_inv₀, hprev.2.1, inv_inv,
        oddBiratPi_oddC]
    · simp only [AlgEquiv.mul_apply, oddBiratPi_inv_oddQ, hprev.2.2, oddBiratPi_oddQ]

end OddTranslations

section OddMainTheorem

private lemma pow_sub_cSignPow_mul_oddF_ne_zero (K : Type*) [Field K] (N : ℕ) (m : ℕ)
    (j : Fin (2 * N + 1)) (i : Fin (2 * N)) :
    oddA K N j ^ (2 * N + 1) - cSignPow (oddC K N) m * oddF K N i ≠ 0 := by
  have h1 := cSignPow_ne_zero (oddC_ne_zero K N) m
  have h2 := pow_mul_cSignPow_sub_oddF_ne_zero K N (m + 1) j i
  have hmul : oddA K N j ^ (2 * N + 1) - cSignPow (oddC K N) m * oddF K N i =
      cSignPow (oddC K N) m *
        (oddA K N j ^ (2 * N + 1) * cSignPow (oddC K N) (m + 1) - oddF K N i) := by
    rw [cSignPow_succ]; field_simp
  rw [hmul]; exact mul_ne_zero h1 h2

private lemma div_scale_factor {F : Type*} [Field F] (A B X : F) (hA : A ≠ 0) (hAB : A - B ≠ 0) :
    A * X / (A - B) = X / (1 - A⁻¹ * B) := by
  have h1 : 1 - A⁻¹ * B ≠ 0 := fun h0 ↦ hAB <| by
    have : A - B = A * (1 - A⁻¹ * B) := by field_simp
    rw [this, h0, mul_zero]
  field_simp

private lemma oddBiratW1_mul_pi_pow (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    oddBiratW1 K N * oddBiratPi K N hN ^ m = (oddBiratPi K N hN)⁻¹ ^ m * oddBiratW1 K N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, oddBiratW1_mul_pi, ← mul_assoc, ← pow_succ]

/-- Action of $\hat{T}_0$ on $f_{j+1}$ rewritten as $\pi^{-(2N + 1 - j)}(f_1)$, giving
$\hat{T}_0(f_{2N}) = \pi^{-2}(f_1)$ and $\hat{T}_0(f_{2N-1}) = \pi^{-3}(f_1)$
(`main.tex:1720-1721`). -/
lemma oddBiratRep_tHat0_oddF_eq_pi_inv (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N)) :
    oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N j) =
      ((oddBiratPi K N hN)⁻¹ ^ (2 * N + 1 - j.1)) (oddF K N ⟨0, by omega⟩) := by
  have hj := j.isLt
  rw [oddBiratRep_tHat0_eq_pi_inv_pow]
  conv_lhs => rw [show 2 * N + 1 = (2 * N + 1 - j.1) + j.1 by omega]
  rw [pow_add, AlgEquiv.mul_apply, oddBiratPi_inv_pow_oddF_of_le K N hN j.1 j le_rfl]
  have h0 : (⟨j.1 - j.1, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := by ext; dsimp; omega
  rw [h0]

private lemma oddBiratW1_pi_pow_last (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (2 * N)) :
    oddBiratW1 K N ((oddBiratPi K N hN ^ (2 * N + 1 - j.1)) (oddF K N ⟨2 * N - 1, by omega⟩)) =
      oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N j) := by
  have hrevl : Fin.rev (⟨2 * N - 1, by omega⟩ : Fin (2 * N)) = ⟨0, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  change (oddBiratW1 K N * oddBiratPi K N hN ^ (2 * N + 1 - j.1))
    (oddF K N ⟨2 * N - 1, by omega⟩) = _
  rw [oddBiratW1_mul_pi_pow, AlgEquiv.mul_apply, oddBiratW1_oddF, hrevl,
    oddBiratRep_tHat0_oddF_eq_pi_inv]

private lemma odd_dP_step1_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩) * oddF K N ⟨0, by omega⟩ - 1 =
      (oddPiCoeff K N / (oddC K N * oddProdEven K N)) *
        (1 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * (oddC K N ^ 2)⁻¹ *
          oddF K N ⟨0, by omega⟩) := by
  have hc := oddC_ne_zero K N; have hf0 := oddF_ne_zero K N ⟨0, by omega⟩
  have hPe := oddProdEven_ne_zero K N; have hPt := oddProdOddTail_ne_zero K N
  rw [sq, AlgEquiv.mul_apply]
  conv_lhs => rw [oddBiratPi_oddF_last K N hN]
  simp only [map_mul, map_neg, map_div₀, map_add, map_pow, oddBiratPi_oddC,
    oddBiratPi_oddProdOdd K N hN, oddBiratPi_oddProdEven K N hN,
    oddBiratPi_oddPiCoeff K N hN, inv_pow]
  have hPt_πfl :
      oddProdOddTail K N * oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) *
          oddF K N ⟨0, by omega⟩ =
        -(oddC K N ^ 4 * oddProdEven K N + oddC K N ^ 3 * oddPiCoeff K N) := by
    rw [oddBiratPi_oddF_last K N hN, oddProdOdd_eq_mul_tail K N hN]; field_simp
  have hmid :
      -((oddC K N ^ 4)⁻¹ / oddProdEven K N) *
          (oddProdOddTail K N * oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) +
            oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddPiCoeff K N / (oddC K N)⁻¹) *
          oddF K N ⟨0, by omega⟩ - 1 =
        -((oddC K N ^ 4)⁻¹ / oddProdEven K N) *
          (oddProdOddTail K N * oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) *
            oddF K N ⟨0, by omega⟩ +
            oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddPiCoeff K N * oddC K N *
              oddF K N ⟨0, by omega⟩) - 1 := by
    rw [div_inv_eq_mul]; ring
  rw [hmid, hPt_πfl]; field_simp; ring

private lemma odd_dP_proof_1 (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (1 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * (oddC K N ^ 2)⁻¹ * oddF K N ⟨0, by omega⟩) /
        ((oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩) * oddF K N ⟨0, by omega⟩ - 1) =
      oddC K N * oddProdEven K N / oddPiCoeff K N := by
  have hc := oddC_ne_zero K N; have hPe := oddProdEven_ne_zero K N
  have hC := oddPiCoeff_ne_zero K N
  have hden0 :
      oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩ ≠ 0 := by
    simpa only [cSignPow_zero] using
      cSignPow_sub_pow_mul_oddF_ne_zero K N 0 ⟨1, by omega⟩ ⟨0, by omega⟩
  rw [odd_dP_step1_eq K N hN]; field_simp

private lemma odd_dP_proof_2 (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (1 - oddA K N ⟨2, by omega⟩ ^ (2 * N + 1) * oddC K N ^ 2 * oddF K N ⟨1, by omega⟩) /
        ((oddBiratPi K N hN ^ 3) (oddF K N ⟨2 * N - 1, by omega⟩) * oddF K N ⟨1, by omega⟩ - 1) =
      (1 - (oddA K N ⟨1, by omega⟩ ^ (2 * N + 1))⁻¹ * oddC K N ^ 2 *
          (oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩)) /
        ((oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩) *
          oddF K N ⟨0, by omega⟩ - 1) := by
  have hc := oddC_ne_zero K N; have hf0 := oddF_ne_zero K N ⟨0, by omega⟩
  have hPe := oddProdEven_ne_zero K N; have hC := oddPiCoeff_ne_zero K N
  have ha1p : oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) ≠ 0 :=
    pow_ne_zero _ (oddA_ne_zero K N ⟨1, by omega⟩)
  have hden0 :
      oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩ ≠ 0 := by
    simpa only [cSignPow_zero] using
      cSignPow_sub_pow_mul_oddF_ne_zero K N 0 ⟨1, by omega⟩ ⟨0, by omega⟩
  have hπ1 := congrArg (oddBiratPi K N hN) (odd_dP_proof_1 K N hN)
  have hπ_a1 : oddBiratPi K N hN (oddA K N ⟨1, by omega⟩) = oddA K N ⟨2, by omega⟩ := by
    rw [oddBiratPi_oddA]; congr 1; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  have hπ_f0 : oddBiratPi K N hN (oddF K N ⟨0, by omega⟩) = oddF K N ⟨1, by omega⟩ :=
    oddBiratPi_oddF_lt K N hN ⟨0, by omega⟩ (by dsimp; omega)
  have hπ_π2 :
      oddBiratPi K N hN ((oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩)) =
        (oddBiratPi K N hN ^ 3) (oddF K N ⟨2 * N - 1, by omega⟩) := by
    conv_rhs => rw [pow_succ']
    rfl
  simp only [map_div₀, map_sub, map_one, map_mul, map_pow, map_inv₀, hπ_a1, oddBiratPi_oddC,
    inv_pow, inv_inv, hπ_f0, hπ_π2, oddBiratPi_oddProdEven K N hN,
    oddBiratPi_oddPiCoeff K N hN] at hπ1
  have hπ2_eq :
      (oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩) =
        (1 + (oddPiCoeff K N / (oddC K N * oddProdEven K N)) *
          (1 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * (oddC K N ^ 2)⁻¹ *
            oddF K N ⟨0, by omega⟩)) / oddF K N ⟨0, by omega⟩ := by
    rw [eq_div_iff hf0]; linear_combination odd_dP_step1_eq K N hN
  have hπfl_Pt :
      oddProdOddTail K N * oddBiratPi K N hN (oddF K N ⟨2 * N - 1, by omega⟩) =
        -(oddC K N ^ 4 / oddF K N ⟨0, by omega⟩) *
          (oddProdEven K N + oddPiCoeff K N / oddC K N) := by
    rw [oddBiratPi_oddF_last K N hN, oddProdOdd_eq_mul_tail K N hN]
    have hPt := oddProdOddTail_ne_zero K N; field_simp
  rw [hπ1, hπfl_Pt, odd_dP_step1_eq K N hN, hπ2_eq]
  rw [show 1 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * (oddC K N ^ 2)⁻¹ * oddF K N ⟨0, by omega⟩ =
    (oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩) /
      oddC K N ^ 2 by field_simp]
  set D := oddC K N ^ 2 - oddA K N ⟨1, by omega⟩ ^ (2 * N + 1) * oddF K N ⟨0, by omega⟩
  have hD : D ≠ 0 := hden0
  field_simp; dsimp only [D]; ring

private lemma odd_dP_case_last (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) *
        (oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨2 * N - 1, by omega⟩) *
          oddF K N ⟨2 * N - 1, by omega⟩ - 1)) /
      (oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) -
        cSignPow (oddC K N) (2 * N) * oddF K N ⟨2 * N - 1, by omega⟩) =
      ((∏ k : Fin (2 * N), oddA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) * oddC K N * oddB K N) /
        oddProdOdd K N := by
  have h1 := congrArg (oddBiratW1 K N) (odd_dP_proof_1 K N hN)
  have hfn1 : finNeg (⟨1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N, by omega⟩ := by
    ext; simp only [finNeg_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]
  have hw_π2 : oddBiratW1 K N ((oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩)) =
      oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨2 * N - 1, by omega⟩) := by
    simpa only [show 2 * N + 1 - (⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 = 2 by dsimp; omega]
      using oddBiratW1_pi_pow_last K N hN ⟨2 * N - 1, by omega⟩
  simp only [map_div₀, map_sub, map_one, map_mul, map_pow, map_inv₀, oddBiratW1_oddA, hfn1,
    oddBiratW1_oddC, oddBiratW1_oddF, hrev0, hw_π2, oddBiratW1_oddProdEven,
    oddBiratW1_oddPiCoeff K N hN, inv_pow, inv_inv] at h1
  have hinv := congrArg Inv.inv h1; simp only [inv_div] at hinv
  have ha_p : oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) ≠ 0 :=
    pow_ne_zero _ (oddA_ne_zero K N ⟨2 * N, by omega⟩)
  have hc := oddC_ne_zero K N; have hPo := oddProdOdd_ne_zero K N
  rw [div_scale_factor _ _ _ ha_p
      (pow_sub_cSignPow_mul_oddF_ne_zero K N (2 * N) ⟨2 * N, by omega⟩ ⟨2 * N - 1, by omega⟩),
    cSignPow_of_even _ (show Even (2 * N) from ⟨N, by omega⟩), ← mul_assoc, hinv]
  field_simp

private lemma odd_dP_case_penult (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    (oddA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N + 1) *
        (oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨2 * N - 2, by omega⟩) *
          oddF K N ⟨2 * N - 2, by omega⟩ - 1)) /
      (oddA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N + 1) -
        cSignPow (oddC K N) (2 * N - 1) * oddF K N ⟨2 * N - 2, by omega⟩) =
      (oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨2 * N - 1, by omega⟩) *
          oddF K N ⟨2 * N - 1, by omega⟩ - 1) /
        (1 - oddA K N ⟨2 * N, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (2 * N - 1) *
          oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨2 * N - 1, by omega⟩)) := by
  have h2 := congrArg (oddBiratW1 K N) (odd_dP_proof_2 K N hN)
  have hfn1 : finNeg (⟨1, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N, by omega⟩ := by
    ext; simp only [finNeg_val]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]
  have hfn2 : finNeg (⟨2, by omega⟩ : Fin (2 * N + 1)) = ⟨2 * N - 1, by omega⟩ := by
    ext; simp only [finNeg_val]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]
  have hrev1 : Fin.rev (⟨1, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 2, by omega⟩ := by
    ext; simp only [Fin.val_rev]
  have hw_π2 : oddBiratW1 K N ((oddBiratPi K N hN ^ 2) (oddF K N ⟨2 * N - 1, by omega⟩)) =
      oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨2 * N - 1, by omega⟩) := by
    simpa only [show 2 * N + 1 - (⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 = 2 by dsimp; omega]
      using oddBiratW1_pi_pow_last K N hN ⟨2 * N - 1, by omega⟩
  have hw_π3 : oddBiratW1 K N ((oddBiratPi K N hN ^ 3) (oddF K N ⟨2 * N - 1, by omega⟩)) =
      oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨2 * N - 2, by omega⟩) := by
    simpa only [show 2 * N + 1 - (⟨2 * N - 2, by omega⟩ : Fin (2 * N)).1 = 3 by dsimp; omega]
      using oddBiratW1_pi_pow_last K N hN ⟨2 * N - 2, by omega⟩
  simp only [map_div₀, map_sub, map_one, map_mul, map_pow, map_inv₀, oddBiratW1_oddA, hfn1, hfn2,
    oddBiratW1_oddC, oddBiratW1_oddF, hrev0, hrev1, hw_π2, hw_π3, inv_pow, inv_inv] at h2
  have hinv := congrArg Inv.inv h2; simp only [inv_div] at hinv
  have ha_p : oddA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N + 1) ≠ 0 :=
    pow_ne_zero _ (oddA_ne_zero K N ⟨2 * N - 1, by omega⟩)
  rw [div_scale_factor _ _ _ ha_p
      (pow_sub_cSignPow_mul_oddF_ne_zero K N (2 * N - 1) ⟨2 * N - 1, by omega⟩
        ⟨2 * N - 2, by omega⟩),
    cSignPow_of_odd _ ⟨N - 1, by omega⟩, ← mul_assoc, hinv]

/-- Lemma `\label{eqn:dP_odd}` (`main.tex:1645-1736`): for all $N \ge 1$ and all
$i \in \{1, \dots, 2N\}$ (0-indexed `i : Fin (2 * N)`), the shift $\hat{T}_0 = \pi^{-(2N+1)}$
satisfies the $q$-difference system `\eqref{eqn:dP_odd}`. -/
theorem oddBiratRep_tHat0_eq (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) (i : Fin (2 * N)) :
    (oddA K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) *
        (oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N i) * oddF K N i - 1)) /
      (oddA K N ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1) -
        cSignPow (oddC K N) (i.1 + 1) * oddF K N i) =
      if hi : i.1 + 1 < 2 * N then
        (oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨i.1 + 1, hi⟩) *
            oddF K N ⟨i.1 + 1, hi⟩ - 1) /
          (1 - oddA K N ⟨i.1 + 2, by omega⟩ ^ (2 * N + 1) * cSignPow (oddC K N) (i.1 + 1) *
            oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (oddF K N ⟨i.1 + 1, hi⟩))
      else
        ((∏ k : Fin (2 * N), oddA K N ⟨k.1 + 1, by omega⟩ ^ (k.1 + 1)) * oddC K N * oddB K N) /
          (∏ k : Fin N, oddF K N ⟨2 * k.1, by omega⟩) := by
  by_cases hi : i.1 + 1 < 2 * N
  · rw [dite_eq_left hi]
    let m : ℕ := 2 * N - 2 - i.1
    have hpen := congrArg ((oddBiratPi K N hN)⁻¹ ^ m) (odd_dP_case_penult K N hN)
    have hcomm : ∀ x, ((oddBiratPi K N hN)⁻¹ ^ m)
        (oddBiratRep K N hN (tHat0Gen (2 * N + 1)) x) =
        oddBiratRep K N hN (tHat0Gen (2 * N + 1)) (((oddBiratPi K N hN)⁻¹ ^ m) x) := by
      intro x; rw [oddBiratRep_tHat0_eq_pi_inv_pow]
      change (((oddBiratPi K N hN)⁻¹ ^ m) * ((oddBiratPi K N hN)⁻¹ ^ (2 * N + 1))) x =
        (((oddBiratPi K N hN)⁻¹ ^ (2 * N + 1)) * ((oddBiratPi K N hN)⁻¹ ^ m)) x
      rw [← pow_add, ← pow_add, add_comm]
    simp only [map_div₀, map_sub, map_one, map_mul, map_pow, hcomm,
      oddBiratPi_inv_pow_oddA_of_le K N hN m ⟨2 * N - 1, by omega⟩ (by dsimp [m]; omega),
      oddBiratPi_inv_pow_oddA_of_le K N hN m ⟨2 * N, by omega⟩ (by dsimp [m]; omega),
      oddBiratPi_inv_pow_oddF_of_le K N hN m ⟨2 * N - 2, by omega⟩ (by dsimp [m]; omega),
      oddBiratPi_inv_pow_oddF_of_le K N hN m ⟨2 * N - 1, by omega⟩ (by dsimp [m]; omega),
      oddBiratPi_inv_pow_cSignPow K N hN m (2 * N - 1)] at hpen
    have ha1 : (⟨2 * N - 1 - m, by omega⟩ : Fin (2 * N + 1)) = ⟨i.1 + 1, by omega⟩ := by
      ext; dsimp [m]; omega
    have ha2 : (⟨2 * N - m, by omega⟩ : Fin (2 * N + 1)) = ⟨i.1 + 2, by omega⟩ := by
      ext; dsimp [m]; omega
    have hf1 : (⟨2 * N - 2 - m, by omega⟩ : Fin (2 * N)) = i := by ext; dsimp [m]; omega
    have hf2 : (⟨2 * N - 1 - m, by omega⟩ : Fin (2 * N)) = ⟨i.1 + 1, hi⟩ := by
      ext; dsimp [m]; omega
    have hcSign : cSignPow (oddC K N) (2 * N - 1 + m) = cSignPow (oddC K N) (i.1 + 1) := by
      have hpar : Even (2 * N - 1 + m) ↔ Even (i.1 + 1) := by simp only [Nat.even_iff, m]; omega
      rw [cSignPow_def, cSignPow_def]
      by_cases he : Even (i.1 + 1)
      · rw [ite_eq_left (hpar.mpr he), ite_eq_left he]
      · rw [ite_eq_right (mt hpar.mp he), ite_eq_right he]
    simpa only [ha1, ha2, hf1, hf2, hcSign] using hpen
  · rw [dite_eq_right hi]
    have hi_eq : i = ⟨2 * N - 1, by omega⟩ := by ext; dsimp; have := i.isLt; omega
    rw [hi_eq, ← oddProdOdd_def]
    have hidx : (⟨(⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 1, by omega⟩ : Fin (2 * N + 1)) =
        ⟨2 * N, by omega⟩ := by ext; dsimp; omega
    have hval : (⟨2 * N - 1, by omega⟩ : Fin (2 * N)).1 + 1 = 2 * N := by dsimp; omega
    simpa only [hidx, hval] using odd_dP_case_last K N hN

/-- **Main Theorem 2** (`\label{theorem:symmetry_n=odd}`, `main.tex:343-351, 1740-1748`):
for every $N \ge 1$ and every field `K`, the $2N$-order $q$-Painlev\'e system
$q\mathrm{P}^{(2N)}(A_4^{(1)})$ (`IsQP2NA4Step`) is derived from the birational representation
`oddBiratRep K N hN` of $\widetilde{W}((A_{2N} \rtimes A_1)^{(1)})$ via the time-evolution
element $\hat{T}_0 = \pi^{-(2N+1)}$ (`tHat0Gen (2 * N + 1)`) under the correspondence
`\eqref{eqn:correspondence_introEqn_n=odd}`:
$t = b$, $p = q^{-(2N+1)}$, $G_i = f_i$, $\overline{G}_i = \hat{T}_0(f_i)$, with parameter shifts
$\hat{T}_0(t) = p t$, $\hat{T}_0(c) = c^{-1}$, $\hat{T}_0(a_j) = a_j$, $\hat{T}_0(p) = p$. -/
theorem theorem_symmetry_n_odd (K : Type*) [Field K] (N : ℕ) (hN : 1 ≤ N) :
    let T0 := oddBiratRep K N hN (tHat0Gen (2 * N + 1))
    let p := (oddQ K N ^ (2 * N + 1))⁻¹
    T0 (oddB K N) = p * oddB K N ∧
    T0 (oddC K N) = (oddC K N)⁻¹ ∧
    (∀ j : Fin (2 * N + 1), T0 (oddA K N j) = oddA K N j) ∧
    T0 p = p ∧
    IsQP2NA4Step N p (oddB K N) (oddC K N)
      (fun k : Fin (2 * N) ↦ oddA K N ⟨k.1 + 1, by omega⟩)
      (oddF K N) (fun k : Fin (2 * N) ↦ T0 (oddF K N k)) := by
  refine ⟨oddBiratRep_tHat0_oddB K N hN, oddBiratRep_tHat0_oddC K N hN,
    oddBiratRep_tHat0_oddA K N hN, ?_, ?_⟩
  · simp [map_inv₀, map_pow]
  · rw [isQP2NA4Step_iff]; intro i; exact oddBiratRep_tHat0_eq K N hN i

end OddMainTheorem

end Papers.arxiv_2304_03467
