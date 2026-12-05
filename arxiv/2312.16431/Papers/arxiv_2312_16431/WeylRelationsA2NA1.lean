module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v1), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derived Generators and Coxeter Relations of $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$

Defines the affine reflections $s_0 = \pi^{-1} s_1 \pi$ and $w_0 = \pi^2 w_1$, the cyclic reflection
family $s_k$ ($k \in \mathbb{Z}/(2N+1)\mathbb{Z}$), and the diagram reflection $r = \pi w_1$ on
`RatFuncN K N`, and proves their coordinate action formulas together with the cyclic
$\pi$-conjugation and $A_{2N}^{(1)}$ Coxeter braid/commutation relations for Nobutaka Nakazono,
*"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v1`.

## Main declarations

- `s0Equiv`, `sMod`, `w0Equiv`, `rEquiv`: derived birational generators on `RatFuncN K N`, together
  with `@[simp]` coordinate evaluation lemmas on `varA`, `varA0`, `varAFin`, `varAExt`, `varB`,
  `varC`, `varT`, `varQ`, `varEps`, `varLambda`, and `varF`.
- `piEquiv_mul_sEquiv_of_lt`, `piEquiv_sq_mul_sEquiv_last`, `piEquiv_mul_sEquiv_last`,
  `piEquiv_mul_sMod`, `conj_piEquiv_pow_sMod`: cyclic $\pi$-conjugation of the $A_{2N}^{(1)}$
  reflections.
- `sMod_sq`, `sMod_braid_add_one`, `sMod_mul_add_one_cubed`, `sMod_mul_sub_one_cubed`,
  `sMod_commute_of_nonadj`, `sMod_mul_sq_of_nonadj`: affine $A_{2N}^{(1)}$ Coxeter relations.

## Source correspondence

- Section 3.1 (`\eqref{eqn:def_w0_r}`, `\eqref{eqns:relations_si_w1_pi}`,
  `\eqref{eqns:fundamental_A2NA1}`): `s0Equiv`, `sMod`, `w0Equiv`, `rEquiv`, and the cyclic and
  Coxeter relations among $\{s_0, \dots, s_{2N}, \pi\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section DerivedGenerators

variable {K : Type*} [Field K] {N : ℕ}

private theorem varQ_eq : varQ K N = varT K N ^ (2 * (N : ℤ) - 1) := rfl
private theorem varEps_eq : varEps K N = varT K N ^ (-(2 * (N : ℤ) + 1)) := rfl
private theorem varLambda_eq (l : ℤ) : varLambda K N l = gammaSeq (varC K N) l := rfl
private theorem varQ_eq_pow (hN : 1 ≤ N) : varQ K N = varT K N ^ (2 * N - 1) := by
  rw [varQ_eq, ← zpow_natCast]; congr 1; omega

/-- Affine reflection $s_0 = \pi^{-1} s_1 \pi$ of type $A_{2N}^{(1)}$ on `RatFuncN K N`. -/
noncomputable def s0Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  (piEquiv hN)⁻¹ * sEquiv hN ⟨0, by omega⟩ * piEquiv hN

/-- Definitional formula for `s0Equiv`. -/
theorem s0Equiv_def (hN : 1 ≤ N) :
    s0Equiv (K := K) hN = (piEquiv hN)⁻¹ * sEquiv hN ⟨0, by omega⟩ * piEquiv hN := by rfl

/-- Cyclic family $s_k$ ($k \in \mathbb{Z}/(2N+1)\mathbb{Z}$) of simple reflections of type
$A_{2N}^{(1)}$, equal to `s0Equiv` at $0$ and `sEquiv ⟨k.val - 1, _⟩` for $1 \le k.\mathrm{val}$.
-/
noncomputable def sMod (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  if k.val = 0 then s0Equiv hN else sEquiv hN ⟨k.val - 1, by have := k.val_lt; omega⟩

/-- Definitional formula for `sMod`. -/
theorem sMod_def (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k =
      if k.val = 0 then s0Equiv hN else sEquiv hN ⟨k.val - 1, by have := k.val_lt; omega⟩ := by rfl

/-- Affine reflection $w_0 = \pi^2 w_1$ of type $A_1^{(1)}$ on `RatFuncN K N`. -/
noncomputable def w0Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  piEquiv hN ^ 2 * w1Equiv hN

/-- Definitional formula for `w0Equiv`. -/
theorem w0Equiv_def (hN : 1 ≤ N) : w0Equiv (K := K) hN = piEquiv hN ^ 2 * w1Equiv hN := by rfl

/-- Diagram reflection $r = \pi w_1$ on `RatFuncN K N`. -/
noncomputable def rEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  piEquiv hN * w1Equiv hN

/-- Definitional formula for `rEquiv`. -/
theorem rEquiv_def (hN : 1 ≤ N) : rEquiv (K := K) hN = piEquiv hN * w1Equiv hN := by rfl

/-- Evaluation of `sMod` at $0$ gives `s0Equiv`. -/
@[simp] theorem sMod_zero (hN : 1 ≤ N) : sMod (K := K) hN 0 = s0Equiv hN := by simp [sMod]

/-- Evaluation of `sMod` at $i + 1$ ($0 \le i < 2N$) gives `sEquiv hN i`. -/
theorem sMod_succ_nat (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sMod (K := K) hN ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) = sEquiv hN i := by
  have hval : (((i.1 + 1 : ℕ) : ZMod (2 * N + 1)).val) = i.1 + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  rw [sMod]; simp only [hval, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]

/-- Evaluation of `sMod` at $1$ gives $s_1 = \mathrm{sEquiv}\ \langle 0, \_\rangle$. -/
theorem sMod_one (hN : 1 ≤ N) : sMod (K := K) hN 1 = sEquiv hN ⟨0, by omega⟩ := by
  simpa using sMod_succ_nat (K := K) hN ⟨0, by omega⟩

/-- Each `sEquiv` is an involution under multiplication. -/
@[simp] theorem sEquiv_mul_self (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sEquiv (K := K) hN i * sEquiv hN i = 1 := by
  ext x; change sEquiv hN i (sEquiv hN i x) = x
  nth_rw 1 [← sEquiv_symm hN i]; exact (sEquiv hN i).symm_apply_apply x

/-- Each `sEquiv` squares to $1$. -/
@[simp] theorem sEquiv_sq (hN : 1 ≤ N) (i : Fin (2 * N)) : sEquiv (K := K) hN i ^ 2 = 1 := by
  rw [sq, sEquiv_mul_self]

/-- Inverse of `sEquiv` equals itself. -/
@[simp] theorem sEquiv_inv (hN : 1 ≤ N) (i : Fin (2 * N)) :
    (sEquiv (K := K) hN i)⁻¹ = sEquiv hN i :=
  inv_eq_iff_mul_eq_one.mpr (sEquiv_mul_self hN i)

/-- `s0Equiv` is an involution under multiplication. -/
@[simp] theorem s0Equiv_mul_self (hN : 1 ≤ N) : s0Equiv (K := K) hN * s0Equiv hN = 1 := by
  have hs := sEquiv_mul_self (K := K) hN ⟨0, by omega⟩
  calc s0Equiv (K := K) hN * s0Equiv hN
      = (piEquiv hN)⁻¹ * (sEquiv hN ⟨0, by omega⟩ *
          (piEquiv hN * (piEquiv hN)⁻¹) * sEquiv hN ⟨0, by omega⟩) * piEquiv hN := by
          simp only [s0Equiv, mul_assoc]
    _ = 1 := by rw [mul_inv_cancel, mul_one, hs, mul_one, inv_mul_cancel]

/-- `s0Equiv` squares to $1$. -/
@[simp] theorem s0Equiv_sq (hN : 1 ≤ N) : s0Equiv (K := K) hN ^ 2 = 1 := by
  rw [sq, s0Equiv_mul_self]

/-- Inverse of `s0Equiv` equals itself. -/
@[simp] theorem s0Equiv_inv (hN : 1 ≤ N) : (s0Equiv (K := K) hN)⁻¹ = s0Equiv hN :=
  inv_eq_iff_mul_eq_one.mpr (s0Equiv_mul_self hN)

/-- `s0Equiv` is self-inverse as an `AlgEquiv`. -/
@[simp] theorem s0Equiv_symm (hN : 1 ≤ N) : (s0Equiv (K := K) hN).symm = s0Equiv hN :=
  s0Equiv_inv hN

/-- Every `sMod hN k` is an involution under multiplication. -/
@[simp] theorem sMod_mul_self (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k * sMod hN k = 1 := by rw [sMod]; split_ifs <;> simp

/-- Every `sMod hN k` squares to $1$. -/
@[simp] theorem sMod_sq (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) : sMod (K := K) hN k ^ 2 = 1 := by
  rw [sq, sMod_mul_self]

/-- Inverse of `sMod hN k` equals itself. -/
@[simp] theorem sMod_inv (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) : (sMod (K := K) hN k)⁻¹ = sMod hN k :=
  inv_eq_iff_mul_eq_one.mpr (sMod_mul_self hN k)

/-- `w1Equiv` is an involution under multiplication. -/
@[simp] theorem w1Equiv_mul_self (hN : 1 ≤ N) : w1Equiv (K := K) hN * w1Equiv hN = 1 := by
  ext x; change w1Equiv hN (w1Equiv hN x) = x
  nth_rw 1 [← w1Equiv_symm hN]; exact (w1Equiv hN).symm_apply_apply x

/-- `w1Equiv` squares to $1$. -/
@[simp] theorem w1Equiv_sq (hN : 1 ≤ N) : w1Equiv (K := K) hN ^ 2 = 1 := by
  rw [sq, w1Equiv_mul_self]

/-- Inverse of `w1Equiv` equals itself. -/
@[simp] theorem w1Equiv_inv (hN : 1 ≤ N) : (w1Equiv (K := K) hN)⁻¹ = w1Equiv hN :=
  inv_eq_iff_mul_eq_one.mpr (w1Equiv_mul_self hN)

/-- Coordinate action of `s0Equiv` on `varB`. -/
@[simp] theorem s0Equiv_varB (hN : 1 ≤ N) : s0Equiv (K := K) hN (varB K N) = varB K N := by
  change (piEquiv hN).symm (sEquiv hN ⟨0, by omega⟩ (piEquiv hN (varB K N))) = varB K N; simp

/-- Coordinate action of `s0Equiv` on `varC`. -/
@[simp] theorem s0Equiv_varC (hN : 1 ≤ N) : s0Equiv (K := K) hN (varC K N) = varC K N := by
  change (piEquiv hN).symm (sEquiv hN ⟨0, by omega⟩ (piEquiv hN (varC K N))) = varC K N; simp

/-- Coordinate action of `s0Equiv` on `varT`. -/
@[simp] theorem s0Equiv_varT (hN : 1 ≤ N) : s0Equiv (K := K) hN (varT K N) = varT K N := by
  change (piEquiv hN).symm (sEquiv hN ⟨0, by omega⟩ (piEquiv hN (varT K N))) = varT K N; simp

/-- Coordinate action of `s0Equiv` on `varQ`. -/
@[simp] theorem s0Equiv_varQ (hN : 1 ≤ N) : s0Equiv (K := K) hN (varQ K N) = varQ K N := by
  simp [varQ_eq]

/-- Coordinate action of `s0Equiv` on `varEps`. -/
@[simp] theorem s0Equiv_varEps (hN : 1 ≤ N) : s0Equiv (K := K) hN (varEps K N) = varEps K N := by
  simp [varEps_eq]

/-- Coordinate action of `s0Equiv` on `varLambda`. -/
@[simp] theorem s0Equiv_varLambda (hN : 1 ≤ N) (l : ℤ) :
    s0Equiv (K := K) hN (varLambda K N l) = varLambda K N l := by
  by_cases hl : Even l <;> simp [varLambda_eq, hl]

/-- Coordinate action of `s0Equiv` on `varAExt`. -/
@[simp] theorem s0Equiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    s0Equiv (K := K) hN (varAExt K N l) =
      if (l : ZMod (2 * N + 1)) = 0 then (varA0 K N)⁻¹
      else if (l : ZMod (2 * N + 1)) = 1 ∨ (l : ZMod (2 * N + 1)) = -1 then
        varA0 K N * varAExt K N l else varAExt K N l := by
  change (piEquiv hN).symm (sEquiv hN ⟨0, by omega⟩ (piEquiv hN (varAExt K N l))) = _
  rw [piEquiv_varAExt, sEquiv_varAExt]
  simp only [Nat.zero_add, Nat.cast_one, Int.cast_add, Int.cast_one]
  have h0 : ((l : ZMod (2 * N + 1)) + 1 = 1) ↔ (l : ZMod (2 * N + 1)) = 0 :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h, zero_add]⟩
  have h1 : ((l : ZMod (2 * N + 1)) + 1 = 1 + 1) ↔ (l : ZMod (2 * N + 1)) = 1 :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]⟩
  have h2 : ((l : ZMod (2 * N + 1)) + 1 = 1 - 1) ↔ (l : ZMod (2 * N + 1)) = -1 :=
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  simp only [h0, h1, h2]; split_ifs <;> simp [add_sub_cancel_right]

/-- Coordinate action of `s0Equiv` on `varA0`. -/
@[simp] theorem s0Equiv_varA0 (hN : 1 ≤ N) : s0Equiv (K := K) hN (varA0 K N) = (varA0 K N)⁻¹ := by
  conv_lhs => rw [← varAExt_zero]
  rw [s0Equiv_varAExt]; simp

/-- Coordinate action of `s0Equiv` on `varA`. -/
@[simp] theorem s0Equiv_varA (hN : 1 ≤ N) (j : Fin (2 * N)) :
    s0Equiv (K := K) hN (varA K N j) =
      if j.1 = 0 ∨ j.1 + 1 = 2 * N then varA0 K N * varA K N j else varA K N j := by
  have : Fact (1 < 2 * N + 1) := ⟨by omega⟩
  conv_lhs => rw [← varAExt_succ_nat j]
  rw [s0Equiv_varAExt]
  have hcast : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1))) = ((j.1 + 1 : ℕ) : ZMod (2 * N + 1)) := by
    push_cast; rfl
  have hval : (((j.1 + 1 : ℕ) : ZMod (2 * N + 1)).val) = j.1 + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  have hne0 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1))) ≠ 0 := fun h0 ↦ by
    have hv := congrArg ZMod.val (hcast.symm.trans h0); rw [hval, ZMod.val_zero] at hv; omega
  have h1 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = 1) ↔ j.1 = 0 := by
    rw [hcast, ← (ZMod.val_injective (n := 2 * N + 1)).eq_iff, hval, ZMod.val_one]; omega
  have hm1 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = -1) ↔ j.1 + 1 = 2 * N := by
    rw [hcast]; constructor
    · intro h
      have hsum : (((j.1 + 1) + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]; linear_combination h
      have hv := congrArg ZMod.val hsum
      by_cases hlt : j.1 + 1 + 1 < 2 * N + 1
      · rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv; omega
      · omega
    · intro h; rw [h]
      have hsum : ((2 * N + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := ZMod.natCast_self (2 * N + 1)
      rw [Nat.cast_add, Nat.cast_one] at hsum; linear_combination hsum
  simp only [hne0, ↓reduceIte, h1, hm1, varAExt_succ_nat]

/-- Coordinate action of `s0Equiv` on `varAFin`. -/
theorem s0Equiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    s0Equiv (K := K) hN (varAFin K N j) =
      if (j.1 : ZMod (2 * N + 1)) = 0 then (varA0 K N)⁻¹
      else if (j.1 : ZMod (2 * N + 1)) = 1 ∨ (j.1 : ZMod (2 * N + 1)) = -1 then
        varA0 K N * varAFin K N j else varAFin K N j := by
  rw [varAFin_eq_varAExt, s0Equiv_varAExt]; simp

/-- Coordinate action of `sMod` on `varB`. -/
@[simp] theorem sMod_varB (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k (varB K N) = varB K N := by rw [sMod]; split_ifs <;> simp

/-- Coordinate action of `sMod` on `varC`. -/
@[simp] theorem sMod_varC (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k (varC K N) = varC K N := by rw [sMod]; split_ifs <;> simp

/-- Coordinate action of `sMod` on `varT`. -/
@[simp] theorem sMod_varT (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k (varT K N) = varT K N := by rw [sMod]; split_ifs <;> simp

/-- Coordinate action of `sMod` on `varQ`. -/
@[simp] theorem sMod_varQ (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k (varQ K N) = varQ K N := by simp [varQ_eq]

/-- Coordinate action of `sMod` on `varEps`. -/
@[simp] theorem sMod_varEps (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k (varEps K N) = varEps K N := by simp [varEps_eq]

/-- Coordinate action of `sMod` on `varLambda`. -/
@[simp] theorem sMod_varLambda (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) (l : ℤ) :
    sMod (K := K) hN k (varLambda K N l) = varLambda K N l := by rw [sMod]; split_ifs <;> simp

/-- Coordinate action of `sMod` on `varAExt`. -/
@[simp] theorem sMod_varAExt (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) (l : ℤ) :
    sMod (K := K) hN k (varAExt K N l) =
      if (l : ZMod (2 * N + 1)) = k then (varAExt K N k.val)⁻¹
      else if (l : ZMod (2 * N + 1)) = k + 1 ∨ (l : ZMod (2 * N + 1)) = k - 1 then
        varAExt K N k.val * varAExt K N l else varAExt K N l := by
  rw [sMod]; by_cases hk : k.val = 0
  · have hk0 : k = 0 := by rw [← ZMod.natCast_zmod_val k, hk, Nat.cast_zero]
    subst hk0
    simp only [ZMod.val_zero, ↓reduceIte, Nat.cast_zero, varAExt_zero, s0Equiv_varAExt,
      zero_add, zero_sub]
  · simp only [hk, ↓reduceIte]
    set i : Fin (2 * N) := ⟨k.val - 1, by have := k.val_lt; omega⟩
    have hik : ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) = k := by
      rw [show i.1 + 1 = k.val by dsimp [i]; omega, ZMod.natCast_zmod_val]
    have ha : varAExt K N k.val = varA K N i := by
      rw [show (k.val : ℤ) = (i.1 : ℤ) + 1 by dsimp [i]; omega, varAExt_succ_nat]
    rw [sEquiv_varAExt, hik, ha]

/-- Coordinate action of `sMod` on `varA0`. -/
@[simp] theorem sMod_varA0 (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    sMod (K := K) hN k (varA0 K N) =
      if k = 0 then (varA0 K N)⁻¹
      else if k = 1 ∨ k = -1 then varAExt K N k.val * varA0 K N else varA0 K N := by
  conv_lhs => rw [← varAExt_zero]
  rw [sMod_varAExt]
  have h0 : ((0 : ZMod (2 * N + 1)) = k) ↔ k = 0 := eq_comm
  have h1 : ((0 : ZMod (2 * N + 1)) = k + 1) ↔ k = -1 :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by rw [h]; ring⟩
  have hm1 : ((0 : ZMod (2 * N + 1)) = k - 1) ↔ k = 1 :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by rw [h]; ring⟩
  simp only [Int.cast_zero, h0, h1, hm1, varAExt_zero]
  by_cases hk0 : k = 0
  · subst hk0; simp [varAExt_zero]
  · simp only [hk0, ↓reduceIte, or_comm]

/-- Coordinate action of `sMod` on `varA`. -/
@[simp] theorem sMod_varA (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) (j : Fin (2 * N)) :
    sMod (K := K) hN k (varA K N j) =
      if ((j.1 + 1 : ℕ) : ZMod (2 * N + 1)) = k then (varA K N j)⁻¹
      else if ((j.1 + 1 : ℕ) : ZMod (2 * N + 1)) = k + 1 ∨
          ((j.1 + 1 : ℕ) : ZMod (2 * N + 1)) = k - 1 then
        varAExt K N k.val * varA K N j else varA K N j := by
  conv_lhs => rw [← varAExt_succ_nat j]
  rw [sMod_varAExt]
  have hc : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1))) = ((j.1 + 1 : ℕ) : ZMod (2 * N + 1)) := by
    push_cast; rfl
  simp only [hc, varAExt_succ_nat]
  by_cases h1 : ((j.1 + 1 : ℕ) : ZMod (2 * N + 1)) = k
  · subst h1; simp only [↓reduceIte]
    rw [ZMod.val_natCast_of_lt (by omega : j.1 + 1 < 2 * N + 1), Nat.cast_add, Nat.cast_one,
      varAExt_succ_nat]
  · simp only [h1, ↓reduceIte]

/-- Coordinate action of `rEquiv` on `varB`. -/
@[simp] theorem rEquiv_varB (hN : 1 ≤ N) :
    rEquiv (K := K) hN (varB K N) = varQ K N ^ (2 * N + 2) * varB K N := by
  rw [rEquiv, AlgEquiv.mul_apply, w1Equiv_varB, map_mul, map_pow, piEquiv_varQ, piEquiv_varB,
    pow_succ]; ring

/-- Coordinate action of `rEquiv` on `varC`. -/
@[simp] theorem rEquiv_varC (hN : 1 ≤ N) : rEquiv (K := K) hN (varC K N) = varC K N := by
  simp [rEquiv, AlgEquiv.mul_apply]

/-- Coordinate action of `rEquiv` on `varT`. -/
@[simp] theorem rEquiv_varT (hN : 1 ≤ N) : rEquiv (K := K) hN (varT K N) = (varT K N)⁻¹ := by
  simp [rEquiv, AlgEquiv.mul_apply]

/-- Coordinate action of `rEquiv` on `varQ`. -/
@[simp] theorem rEquiv_varQ (hN : 1 ≤ N) : rEquiv (K := K) hN (varQ K N) = (varQ K N)⁻¹ := by
  rw [varQ_eq, map_zpow₀, rEquiv_varT, inv_zpow]

/-- Coordinate action of `rEquiv` on `varEps`. -/
@[simp] theorem rEquiv_varEps (hN : 1 ≤ N) : rEquiv (K := K) hN (varEps K N) = (varEps K N)⁻¹ := by
  rw [varEps_eq, map_zpow₀, rEquiv_varT, inv_zpow]

/-- Coordinate action of `rEquiv` on `varLambda`. -/
@[simp] theorem rEquiv_varLambda (hN : 1 ≤ N) (l : ℤ) :
    rEquiv (K := K) hN (varLambda K N l) = varLambda K N l := by
  by_cases hl : Even l <;> simp [varLambda_eq, hl]

/-- Coordinate action of `rEquiv` on `varAExt`. -/
@[simp] theorem rEquiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    rEquiv (K := K) hN (varAExt K N l) = (varAExt K N (1 - l))⁻¹ := by
  rw [rEquiv, AlgEquiv.mul_apply, w1Equiv_varAExt, map_inv₀, piEquiv_varAExt,
    show -l + 1 = 1 - l by ring]

/-- Coordinate action of `rEquiv` on `varA0`. -/
@[simp] theorem rEquiv_varA0 (hN : 1 ≤ N) :
    rEquiv (K := K) hN (varA0 K N) = (varA K N ⟨0, by omega⟩)⁻¹ := by
  simp [rEquiv, AlgEquiv.mul_apply]

/-- Coordinate action of `rEquiv` on `varA`. -/
@[simp] theorem rEquiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    rEquiv (K := K) hN (varA K N i) =
      if h0 : i.1 = 0 then (varA0 K N)⁻¹ else (varA K N ⟨2 * N - i.1, by omega⟩)⁻¹ := by
  rw [rEquiv, AlgEquiv.mul_apply, w1Equiv_varA, map_inv₀, piEquiv_varA]
  by_cases h0 : i.1 = 0
  · have hnlt : ¬ (Fin.rev i).1 + 1 < 2 * N := by simp [Fin.rev, h0]; omega
    simp only [h0, ↓reduceDIte, hnlt]
  · have hlt : (Fin.rev i).1 + 1 < 2 * N := by simp [Fin.rev]; omega
    simp only [h0, ↓reduceDIte, hlt]; congr 2; ext; simp [Fin.rev]; omega

/-- Coordinate action of `rEquiv` on `varF`. -/
@[simp] theorem rEquiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    rEquiv (K := K) hN (varF K N i) =
      if h0 : i.1 = 0 then piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩)
      else varF K N ⟨2 * N - i.1, by omega⟩ := by
  rw [rEquiv, AlgEquiv.mul_apply, w1Equiv_varF]
  by_cases h0 : i.1 = 0
  · simp only [h0, ↓reduceDIte]; congr 2; ext; simp [Fin.rev, h0]
  · have hlt : (Fin.rev i).1 + 1 < 2 * N := by simp [Fin.rev]; omega
    simp only [h0, ↓reduceDIte, piEquiv_varF, hlt]; congr 1; ext; simp [Fin.rev]; omega

/-- Coordinate action of `w0Equiv` on `varB`. -/
@[simp] theorem w0Equiv_varB (hN : 1 ≤ N) :
    w0Equiv (K := K) hN (varB K N) = varQ K N ^ (2 * N + 3) * varB K N := by
  have heq : w0Equiv (K := K) hN = piEquiv hN * rEquiv hN := by
    simp [w0Equiv, rEquiv, sq, mul_assoc]
  rw [heq, AlgEquiv.mul_apply, rEquiv_varB, map_mul, map_pow, piEquiv_varQ, piEquiv_varB,
    pow_succ]; ring

/-- Coordinate action of `w0Equiv` on `varC`. -/
@[simp] theorem w0Equiv_varC (hN : 1 ≤ N) : w0Equiv (K := K) hN (varC K N) = (varC K N)⁻¹ := by
  simp [w0Equiv, sq, AlgEquiv.mul_apply]

/-- Coordinate action of `w0Equiv` on `varT`. -/
@[simp] theorem w0Equiv_varT (hN : 1 ≤ N) : w0Equiv (K := K) hN (varT K N) = (varT K N)⁻¹ := by
  simp [w0Equiv, sq, AlgEquiv.mul_apply]

/-- Coordinate action of `w0Equiv` on `varQ`. -/
@[simp] theorem w0Equiv_varQ (hN : 1 ≤ N) : w0Equiv (K := K) hN (varQ K N) = (varQ K N)⁻¹ := by
  rw [varQ_eq, map_zpow₀, w0Equiv_varT, inv_zpow]

/-- Coordinate action of `w0Equiv` on `varEps`. -/
@[simp] theorem w0Equiv_varEps (hN : 1 ≤ N) :
    w0Equiv (K := K) hN (varEps K N) = (varEps K N)⁻¹ := by
  rw [varEps_eq, map_zpow₀, w0Equiv_varT, inv_zpow]

/-- Coordinate action of `w0Equiv` on `varLambda`. -/
@[simp] theorem w0Equiv_varLambda (hN : 1 ≤ N) (l : ℤ) :
    w0Equiv (K := K) hN (varLambda K N l) = (varLambda K N l)⁻¹ := by
  by_cases hl : Even l <;> simp [varLambda_eq, hl]

/-- Coordinate action of `w0Equiv` on `varAExt`. -/
@[simp] theorem w0Equiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    w0Equiv (K := K) hN (varAExt K N l) = (varAExt K N (2 - l))⁻¹ := by
  simp [w0Equiv, sq, AlgEquiv.mul_apply, show -l + 1 + 1 = 2 - l by ring]

/-- Coordinate action of `w0Equiv` on `varA0`. -/
@[simp] theorem w0Equiv_varA0 (hN : 1 ≤ N) :
    w0Equiv (K := K) hN (varA0 K N) = (varA K N ⟨1, by omega⟩)⁻¹ := by
  have h1 : (0 : ℕ) + 1 < 2 * N := by omega
  simp [w0Equiv, sq, AlgEquiv.mul_apply, h1]

/-- Coordinate action of `w0Equiv` on `varA`. -/
@[simp] theorem w0Equiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    w0Equiv (K := K) hN (varA K N i) =
      if h0 : i.1 = 0 then (varA K N ⟨0, by omega⟩)⁻¹
      else if h1 : i.1 = 1 then (varA0 K N)⁻¹
      else (varA K N ⟨2 * N + 1 - i.1, by omega⟩)⁻¹ := by
  have hmul : w0Equiv (K := K) hN = piEquiv hN * rEquiv hN := by
    simp [w0Equiv, rEquiv, sq, mul_assoc]
  rw [hmul, AlgEquiv.mul_apply, rEquiv_varA]
  by_cases h0 : i.1 = 0
  · simp [h0]
  · by_cases h1 : i.1 = 1
    · simp only [h1, one_ne_zero, ↓reduceDIte, map_inv₀, piEquiv_varA,
        show ¬ 2 * N - 1 + 1 < 2 * N by omega]
    · simp only [h0, h1, ↓reduceDIte, map_inv₀, piEquiv_varA,
        show 2 * N - i.1 + 1 < 2 * N by omega]
      congr 2; ext; dsimp; omega

/-- Coordinate action of `w0Equiv` on `varF`. -/
@[simp] theorem w0Equiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    w0Equiv (K := K) hN (varF K N i) =
      if h0 : i.1 = 0 then (piEquiv hN ^ 2) (varF K N ⟨2 * N - 1, by omega⟩)
      else if h1 : i.1 = 1 then piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩)
      else varF K N ⟨2 * N + 1 - i.1, by omega⟩ := by
  have hmul : w0Equiv (K := K) hN = piEquiv hN * rEquiv hN := by
    simp [w0Equiv, rEquiv, sq, mul_assoc]
  rw [hmul, AlgEquiv.mul_apply, rEquiv_varF]
  by_cases h0 : i.1 = 0
  · simp [h0, sq, AlgEquiv.mul_apply]
  · by_cases h1 : i.1 = 1
    · simp only [h1, one_ne_zero, ↓reduceDIte]
    · simp only [h0, h1, ↓reduceDIte, piEquiv_varF, show 2 * N - i.1 + 1 < 2 * N by omega]
      congr 1; ext; dsimp; omega

end DerivedGenerators

section CoxeterAndConjugationRelations

variable {K : Type*} [Field K] {N : ℕ}

private noncomputable def aProdVar : RatFuncN K N :=
  ∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)

private noncomputable def fOddProd : RatFuncN K N :=
  ∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩

private noncomputable def fEvenProd : RatFuncN K N :=
  ∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩

private theorem aProdVar_ne_zero : aProdVar (K := K) (N := N) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (varA_ne_zero _)

private theorem fOddProd_ne_zero : fOddProd (K := K) (N := N) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varF_ne_zero _

private theorem fEvenProd_ne_zero : fEvenProd (K := K) (N := N) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varF_ne_zero _

private noncomputable def sRatio (m : Fin (2 * N)) : RatFuncN K N :=
  (varLambda K N m.1 ^ 2 - varA K N m ^ (2 * N + 1) * varF K N m) /
    (varA K N m ^ (2 * N + 1) * varLambda K N m.1 ^ 2 - varF K N m)

private theorem sRatio_ne_zero (m : Fin (2 * N)) : sRatio (K := K) m ≠ 0 :=
  div_ne_zero (sFactor1_ne_zero m) (sFactor2_ne_zero m)

private theorem prod_fin_split_first {M : ℕ} (hM : 1 ≤ M) (g : Fin M → RatFuncN K N) :
    (∏ k : Fin M, g k) = g ⟨0, hM⟩ * ∏ r : Fin (M - 1), g ⟨r.1 + 1, by omega⟩ := by
  rw [← Equiv.prod_comp (finCongr (by omega : (M - 1) + 1 = M)), Fin.prod_univ_succ]; rfl

private theorem prod_fin_split_last {M : ℕ} (hM : 1 ≤ M) (g : Fin M → RatFuncN K N) :
    (∏ k : Fin M, g k) = (∏ r : Fin (M - 1), g ⟨r.1, by omega⟩) * g ⟨M - 1, by omega⟩ := by
  let e : Fin ((M - 1) + 1) ≃ Fin M := finCongr (by omega)
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  refine congrArg₂ _ rfl (congrArg g ?_); ext; simp [e]

private theorem sEquiv_aProdVar (hN : 1 ≤ N) (m : Fin (2 * N)) :
    sEquiv (K := K) hN m aProdVar =
      (if m.1 = 0 then (varA K N m)⁻¹ ^ (2 * N + 1) else 1) * aProdVar := by
  have hfac : ∀ k : Fin (2 * N), sEquiv (K := K) hN m (varA K N k ^ (2 * N - k.1)) =
      ((if k = m then (varA K N m)⁻¹ ^ (2 * (2 * N - m.1)) else 1) *
        (if k.1 + 1 = m.1 then varA K N m ^ (2 * N + 1 - m.1) else 1) *
        (if m.1 + 1 = k.1 then varA K N m ^ (2 * N - 1 - m.1) else 1)) *
        (varA K N k ^ (2 * N - k.1)) := fun k ↦ by
    have hA : varA K N m ≠ 0 := varA_ne_zero m
    rw [map_pow, sEquiv_varA]
    by_cases hkm : k = m
    · subst hkm; simp only [↓reduceIte, show ¬ k.1 + 1 = k.1 by omega, mul_one]
      rw [pow_mul, ← mul_pow]; congr 1; field_simp [hA]
    · by_cases h1 : k.1 + 1 = m.1
      · simp only [hkm, h1, show ¬ m.1 + 1 = k.1 by omega, or_false, ↓reduceIte, one_mul, mul_one,
          mul_pow, show 2 * N - k.1 = 2 * N + 1 - m.1 by omega]
      · by_cases h2 : m.1 + 1 = k.1
        · simp only [hkm, h1, h2, or_true, ↓reduceIte, one_mul, mul_pow,
            show 2 * N - k.1 = 2 * N - 1 - m.1 by omega]
        · simp [hkm, h1, h2]
  have hp2 : (∏ k : Fin (2 * N), if k.1 + 1 = m.1 then varA K N m ^ (2 * N + 1 - m.1) else 1) =
      if 0 < m.1 then varA K N m ^ (2 * N + 1 - m.1) else 1 := by
    split_ifs with h0
    · rw [Finset.prod_eq_single ⟨m.1 - 1, by omega⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun he ↦ absurd (by ext; dsimp; omega) hk) (by simp)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
    · exact Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hp3 : (∏ k : Fin (2 * N), if m.1 + 1 = k.1 then varA K N m ^ (2 * N - 1 - m.1) else 1) =
      varA K N m ^ (2 * N - 1 - m.1) := by
    by_cases hlt : m.1 + 1 < 2 * N
    · rw [Finset.prod_eq_single ⟨m.1 + 1, hlt⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun he ↦ absurd (by ext; dsimp; omega) hk) (by simp)]
      simp
    · rw [show 2 * N - 1 - m.1 = 0 by omega, pow_zero]
      exact Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [aProdVar, map_prod]; simp_rw [hfac, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, hp2, hp3]
  have hA : varA K N m ≠ 0 := varA_ne_zero m
  by_cases hm0 : m.1 = 0
  · simp only [hm0, lt_self_iff_false, ↓reduceIte, mul_one, Nat.sub_zero, inv_pow]
    congr 1
    rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div,
      div_eq_div_iff (pow_ne_zero _ hA) (pow_ne_zero _ hA), one_mul, ← pow_add]
    congr 1; omega
  · have hpos : 0 < m.1 := by omega
    simp only [hm0, hpos, ↓reduceIte, one_mul]
    suffices (varA K N m)⁻¹ ^ (2 * (2 * N - m.1)) * varA K N m ^ (2 * N + 1 - m.1) *
        varA K N m ^ (2 * N - 1 - m.1) = 1 by rw [this, one_mul]
    rw [mul_assoc, ← pow_add, show (2 * N + 1 - m.1) + (2 * N - 1 - m.1) = 2 * (2 * N - m.1) by
      omega, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hA)]

private theorem sEquiv_fOddProd (hN : 1 ≤ N) (m : Fin (2 * N)) :
    sEquiv (K := K) hN m fOddProd =
      (if m.1 + 1 = 2 * N then sRatio m else 1) * fOddProd := by
  have hfac : ∀ r : Fin N, sEquiv (K := K) hN m (varF K N ⟨2 * r.1, by omega⟩) =
      ((if 2 * r.1 + 1 = m.1 then sRatio m else 1) *
        (if m.1 + 1 = 2 * r.1 then (sRatio m)⁻¹ else 1)) *
        varF K N ⟨2 * r.1, by omega⟩ := fun r ↦ by
    rw [sEquiv_varF]; dsimp only
    by_cases h1 : 2 * r.1 + 1 = m.1
    · simp only [h1, show ¬ m.1 + 1 = 2 * r.1 by omega, ↓reduceIte, mul_one, sRatio]; ring
    · by_cases h2 : m.1 + 1 = 2 * r.1
      · simp only [h1, h2, ↓reduceIte, one_mul, sRatio, inv_div]; ring
      · simp only [h1, h2, ↓reduceIte, one_mul]
  rw [fOddProd, map_prod]; simp_rw [hfac, Finset.prod_mul_distrib]
  by_cases he : Even m.1
  · obtain ⟨t, ht⟩ := he
    have hp1 : (∏ r : Fin N, if 2 * r.1 + 1 = m.1 then sRatio (K := K) m else 1) = 1 :=
      Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    have hp2 : (∏ r : Fin N, if m.1 + 1 = 2 * r.1 then (sRatio (K := K) m)⁻¹ else 1) = 1 :=
      Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hp1, hp2]; simp [show ¬ m.1 + 1 = 2 * N by omega]
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp he
    have htN : t < N := by omega
    have hp1 : (∏ r : Fin N, if 2 * r.1 + 1 = m.1 then sRatio (K := K) m else 1) = sRatio m := by
      rw [Finset.prod_eq_single ⟨t, htN⟩
        (fun r _ hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by ext; dsimp; omega) hr) (by simp)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
    by_cases hlast : m.1 + 1 = 2 * N
    · have hp2 : (∏ r : Fin N, if m.1 + 1 = 2 * r.1 then (sRatio (K := K) m)⁻¹ else 1) = 1 :=
        Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hp1, hp2]; simp [hlast]
    · have ht1 : t + 1 < N := by omega
      have hp2 : (∏ r : Fin N, if m.1 + 1 = 2 * r.1 then (sRatio (K := K) m)⁻¹ else 1) =
          (sRatio m)⁻¹ := by
        rw [Finset.prod_eq_single ⟨t + 1, ht1⟩
          (fun r _ hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by ext; dsimp; omega) hr) (by simp)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
      rw [hp1, hp2, mul_inv_cancel₀ (sRatio_ne_zero (K := K) m)]; simp [hlast]

private theorem sEquiv_fEvenProd (hN : 1 ≤ N) (m : Fin (2 * N)) :
    sEquiv (K := K) hN m fEvenProd =
      (if m.1 = 0 then (sRatio m)⁻¹ else 1) * fEvenProd := by
  have hfac : ∀ r : Fin N, sEquiv (K := K) hN m (varF K N ⟨2 * r.1 + 1, by omega⟩) =
      ((if (2 * r.1 + 1) + 1 = m.1 then sRatio m else 1) *
        (if m.1 + 1 = 2 * r.1 + 1 then (sRatio m)⁻¹ else 1)) *
        varF K N ⟨2 * r.1 + 1, by omega⟩ := fun r ↦ by
    rw [sEquiv_varF]; dsimp only
    by_cases h1 : (2 * r.1 + 1) + 1 = m.1
    · simp only [h1, show ¬ m.1 + 1 = 2 * r.1 + 1 by omega, ↓reduceIte, mul_one, sRatio]; ring
    · by_cases h2 : m.1 + 1 = 2 * r.1 + 1
      · simp only [h1, h2, ↓reduceIte, one_mul, sRatio, inv_div]; ring
      · simp only [h1, h2, ↓reduceIte, one_mul]
  rw [fEvenProd, map_prod]; simp_rw [hfac, Finset.prod_mul_distrib]
  by_cases he : Even m.1
  · obtain ⟨t, ht⟩ := he
    have htN : t < N := by omega
    have hp2 : (∏ r : Fin N, if m.1 + 1 = 2 * r.1 + 1 then (sRatio (K := K) m)⁻¹ else 1) =
        (sRatio m)⁻¹ := by
      rw [Finset.prod_eq_single ⟨t, htN⟩
        (fun r _ hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by ext; dsimp; omega) hr) (by simp)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
    by_cases hm0 : m.1 = 0
    · have hp1 : (∏ r : Fin N, if (2 * r.1 + 1) + 1 = m.1 then sRatio (K := K) m else 1) = 1 :=
        Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hp1, hp2]; simp [hm0]
    · have hp1 : (∏ r : Fin N, if (2 * r.1 + 1) + 1 = m.1 then sRatio (K := K) m else 1) =
          sRatio m := by
        rw [Finset.prod_eq_single ⟨t - 1, by omega⟩
          (fun r _ hr ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (by ext; dsimp; omega) hr) (by simp)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
      rw [hp1, hp2, mul_inv_cancel₀ (sRatio_ne_zero (K := K) m)]; simp [hm0]
  · obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp he
    have hp1 : (∏ r : Fin N, if (2 * r.1 + 1) + 1 = m.1 then sRatio (K := K) m else 1) = 1 :=
      Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    have hp2 : (∏ r : Fin N, if m.1 + 1 = 2 * r.1 + 1 then (sRatio (K := K) m)⁻¹ else 1) = 1 :=
      Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hp1, hp2]; simp [show m.1 ≠ 0 by omega]

private theorem piEquiv_varF_last_eq (hN : 1 ≤ N) :
    piEquiv (K := K) hN (varF K N ⟨2 * N - 1, by omega⟩) =
      -(varC K N ^ 4 * aProdVar * fEvenProd +
          varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3) /
        (aProdVar * fOddProd) := by
  rw [piEquiv_varF]; simp [show ¬ 2 * N - 1 + 1 < 2 * N by omega, aProdVar, fOddProd, fEvenProd]

private theorem sEquiv_piEquiv_varF_last_of_pos (hN : 1 ≤ N) (m : Fin (2 * N)) (hm : 0 < m.1) :
    sEquiv (K := K) hN m (piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩)) =
      (if m.1 + 1 = 2 * N then (sRatio m)⁻¹ else 1) *
        piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩) := by
  have hm0 : m.1 ≠ 0 := by omega
  rw [piEquiv_varF_last_eq hN, map_div₀, map_neg, map_add]
  simp only [map_mul, map_pow, sEquiv_varC, sEquiv_varT, sEquiv_varB, sEquiv_aProdVar,
    sEquiv_fEvenProd, sEquiv_fOddProd, hm0, ↓reduceIte, one_mul]
  have hA := aProdVar_ne_zero (K := K) (N := N)
  have hO := fOddProd_ne_zero (K := K) (N := N)
  have hR := sRatio_ne_zero (K := K) m
  split_ifs with hlast
  · field_simp [hA, hO, hR]
  · simp

/-- Conjugation of `sEquiv hN i` by `piEquiv hN` when $i + 1 < 2N$. -/
theorem piEquiv_mul_sEquiv_of_lt (hN : 1 ≤ N) (i : Fin (2 * N)) (hi : i.1 + 1 < 2 * N) :
    piEquiv (K := K) hN * sEquiv hN i = sEquiv hN ⟨i.1 + 1, hi⟩ * piEquiv hN := by
  refine algEquiv_ext_coords (fun j ↦ ?_) ?_ ?_ ?_ (fun j ↦ ?_)
  · change piEquiv hN (sEquiv hN i (varA K N j)) =
      sEquiv hN ⟨i.1 + 1, hi⟩ (piEquiv hN (varA K N j))
    rw [← varAExt_succ_nat j, sEquiv_varAExt, piEquiv_varAExt, sEquiv_varAExt]
    have h1 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1))) ↔
        (((j.1 + 1 + 1 : ℤ) : ZMod (2 * N + 1)) = ((i.1 + 1 + 1 : ℕ) : ZMod (2 * N + 1))) := by
      push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have h2 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) + 1) ↔
        (((j.1 + 1 + 1 : ℤ) : ZMod (2 * N + 1)) =
          ((i.1 + 1 + 1 : ℕ) : ZMod (2 * N + 1)) + 1) := by
      push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have h3 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) - 1) ↔
        (((j.1 + 1 + 1 : ℤ) : ZMod (2 * N + 1)) =
          ((i.1 + 1 + 1 : ℕ) : ZMod (2 * N + 1)) - 1) := by
      push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    simp only [h1, h2, h3]; split_ifs <;> simp [piEquiv_varA, hi]
  · simp [AlgEquiv.mul_apply]
  · simp [AlgEquiv.mul_apply]
  · simp [AlgEquiv.mul_apply]
  · change piEquiv hN (sEquiv hN i (varF K N j)) =
      sEquiv hN ⟨i.1 + 1, hi⟩ (piEquiv hN (varF K N j))
    have hlam : piEquiv (K := K) hN (varLambda K N i.1) = varLambda K N (i.1 + 1 : ℕ) := by
      rw [piEquiv_varLambda]; simp [varLambda_eq]
    have hia : piEquiv (K := K) hN (varA K N i) = varA K N ⟨i.1 + 1, hi⟩ := by
      rw [piEquiv_varA]; simp [hi]
    have hif : piEquiv (K := K) hN (varF K N i) = varF K N ⟨i.1 + 1, hi⟩ := by
      rw [piEquiv_varF]; simp [hi]
    by_cases hj : j.1 + 1 < 2 * N
    · have hjf : piEquiv (K := K) hN (varF K N j) = varF K N ⟨j.1 + 1, hj⟩ := by
        rw [piEquiv_varF]; simp [hj]
      rw [hjf]
      by_cases h1 : j.1 + 1 = i.1
      · have hji : (⟨j.1 + 1, hj⟩ : Fin (2 * N)) = i := by ext; exact h1
        rw [hji, sEquiv_varF hN i j, sEquiv_varF hN ⟨i.1 + 1, hi⟩ i]
        simp only [h1, ↓reduceIte, map_div₀, map_mul, map_sub, map_pow, hjf, hia, hif, hlam]
      · by_cases h2 : i.1 + 1 = j.1
        · have hij : (⟨i.1 + 1, hi⟩ : Fin (2 * N)) = j := by ext; exact h2
          rw [hij, sEquiv_varF hN i j, sEquiv_varF hN j ⟨j.1 + 1, hj⟩]
          simp only [h1, h2, show ¬ (j.1 + 1) + 1 = j.1 by omega, ↓reduceIte, map_div₀, map_mul,
            map_sub, map_pow, hjf, hia, hif, hlam]
        · rw [sEquiv_varF hN i j, sEquiv_varF hN ⟨i.1 + 1, hi⟩ ⟨j.1 + 1, hj⟩]; dsimp only
          simp only [h1, h2, Nat.add_right_cancel_iff, ↓reduceIte, hjf]
    · have hj_eq : j = ⟨2 * N - 1, by omega⟩ := by ext; dsimp; omega
      rw [hj_eq, sEquiv_piEquiv_varF_last_of_pos hN ⟨i.1 + 1, hi⟩ (by dsimp; omega), sEquiv_varF]
      simp only [show ¬ (2 * N - 1) + 1 = i.1 by omega, ↓reduceIte]
      by_cases hlast : i.1 + 1 = 2 * N - 1
      · simp only [hlast, ↓reduceIte, show 2 * N - 1 + 1 = 2 * N by omega, map_div₀, map_mul,
          map_sub, map_pow, hia, hif, hlam, sRatio, inv_div]
        ring
      · have hlast' : ¬ (i.1 + 1) + 1 = 2 * N := by omega
        simp [hlast, hlast']

private theorem piEquiv_aProdVar_mul (hN : 1 ≤ N) :
    piEquiv (K := K) hN aProdVar * varA K N ⟨0, by omega⟩ ^ (2 * N + 1) =
      varQ K N * aProdVar := by
  have hsplit : aProdVar (K := K) (N := N) =
      (∏ k : Fin (2 * N), varA K N k) * ∏ k : Fin (2 * N), varA K N k ^ (2 * N - 1 - k.1) := by
    rw [aProdVar, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [← pow_succ', show 2 * N - 1 - k.1 + 1 = 2 * N - k.1 by omega]
  have h1 : (∏ k : Fin (2 * N), piEquiv (K := K) hN (varA K N k)) * varA K N ⟨0, by omega⟩ =
      varQ K N := by
    have hP : (∏ k : Fin (2 * N), varA K N k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ varA_ne_zero k
    have hq : varA0 K N * (∏ k : Fin (2 * N), varA K N k) = varQ K N := div_mul_cancel₀ _ hP
    rw [prod_fin_split_last (by omega) (fun k ↦ piEquiv (K := K) hN (varA K N k))]
    rw [prod_fin_split_first (by omega) (varA K N)] at hq
    have hinit : (∏ r : Fin (2 * N - 1), piEquiv (K := K) hN (varA K N ⟨r.1, by omega⟩)) =
        ∏ r : Fin (2 * N - 1), varA K N ⟨r.1 + 1, by omega⟩ :=
      Finset.prod_congr rfl fun r _ ↦ by
        rw [piEquiv_varA]; simp [show r.1 + 1 < 2 * N by omega]
    have hlast : piEquiv (K := K) hN (varA K N ⟨2 * N - 1, by omega⟩) = varA0 K N := by
      rw [piEquiv_varA]; simp [show ¬ (2 * N - 1) + 1 < 2 * N by omega]
    rw [hinit, hlast]; linear_combination hq
  have h2 : (∏ k : Fin (2 * N), piEquiv (K := K) hN (varA K N k) ^ (2 * N - 1 - k.1)) *
      varA K N ⟨0, by omega⟩ ^ (2 * N) = aProdVar := by
    rw [prod_fin_split_last (by omega)
          (fun k ↦ piEquiv (K := K) hN (varA K N k) ^ (2 * N - 1 - k.1)),
      aProdVar, prod_fin_split_first (by omega) (fun k ↦ varA K N k ^ (2 * N - k.1))]
    dsimp only; rw [Nat.sub_self, pow_zero, mul_one, mul_comm, Nat.sub_zero]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun r _ ↦ ?_)
    rw [piEquiv_varA]; simp only [show r.1 + 1 < 2 * N by omega, ↓reduceDIte]
    congr 1; omega
  calc piEquiv (K := K) hN aProdVar * varA K N ⟨0, by omega⟩ ^ (2 * N + 1)
      = ((∏ k : Fin (2 * N), piEquiv hN (varA K N k)) * varA K N ⟨0, by omega⟩) *
          ((∏ k : Fin (2 * N), piEquiv hN (varA K N k) ^ (2 * N - 1 - k.1)) *
            varA K N ⟨0, by omega⟩ ^ (2 * N)) := by
          rw [hsplit, map_mul, map_prod, map_prod, pow_succ]; simp only [map_pow]; ring
    _ = varQ K N * aProdVar := by rw [h1, h2]

private theorem piEquiv_fOddProd (hN : 1 ≤ N) :
    piEquiv (K := K) hN fOddProd = fEvenProd := by
  rw [fOddProd, fEvenProd, map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [piEquiv_varF]; simp [show 2 * m.1 + 1 < 2 * N by omega]

private theorem piEquiv_fEvenProd_mul (hN : 1 ≤ N) :
    piEquiv (K := K) hN fEvenProd * varF K N ⟨0, by omega⟩ =
      piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩) * fOddProd := by
  rw [fEvenProd, map_prod,
    prod_fin_split_last hN (fun m ↦ piEquiv (K := K) hN (varF K N ⟨2 * m.1 + 1, by omega⟩)),
    fOddProd, prod_fin_split_first hN (fun m ↦ varF K N ⟨2 * m.1, by omega⟩)]
  dsimp only
  have hinit : (∏ r : Fin (N - 1), piEquiv (K := K) hN (varF K N ⟨2 * r.1 + 1, by omega⟩)) =
      ∏ r : Fin (N - 1), varF K N ⟨2 * (r.1 + 1), by omega⟩ :=
    Finset.prod_congr rfl fun r _ ↦ by
      rw [piEquiv_varF]; simp only [show 2 * r.1 + 1 + 1 < 2 * N by omega, ↓reduceDIte]; congr 1
  have hlast : piEquiv (K := K) hN (varF K N ⟨2 * (N - 1) + 1, by omega⟩) =
      piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩) := by congr 2; ext; dsimp; omega
  have hzero : varF K N ⟨2 * 0, by omega⟩ = varF K N ⟨0, by omega⟩ := rfl
  rw [hinit, hlast, hzero]; ring

private theorem sEquiv_zero_piEquiv_varF_last (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ (piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩)) =
      varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩) +
        varC K N ^ 4 * fEvenProd * varF K N ⟨0, by omega⟩ *
          (1 - varA K N ⟨0, by omega⟩ ^ (2 * (2 * N + 1))) /
          (fOddProd * (varC K N ^ 2 - varA K N ⟨0, by omega⟩ ^ (2 * N + 1) *
            varF K N ⟨0, by omega⟩)) := by
  set g := piEquiv (K := K) hN (varF K N ⟨2 * N - 1, by omega⟩)
  set A1 := varA K N ⟨0, by omega⟩ ^ (2 * N + 1)
  have hg_def := piEquiv_varF_last_eq (K := K) hN
  have hA := aProdVar_ne_zero (K := K) (N := N)
  have hO := fOddProd_ne_zero (K := K) (N := N)
  have hA1 : A1 ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
  have hD1 : varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩ ≠ 0 := by
    simpa [varLambda_eq, A1] using sFactor1_ne_zero (K := K) (N := N) ⟨0, by omega⟩
  have hR0 : (sRatio (K := K) ⟨0, by omega⟩)⁻¹ =
      (A1 * varC K N ^ 2 - varF K N ⟨0, by omega⟩) /
        (varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩) := by
    simp [sRatio, varLambda_eq, A1, inv_div]
  have hTc3 : varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3 =
      -aProdVar * (g * fOddProd + varC K N ^ 4 * fEvenProd) := by
    have hm := (div_eq_iff (mul_ne_zero hA hO)).mp hg_def.symm
    linear_combination -hm
  calc sEquiv (K := K) hN ⟨0, by omega⟩ g
      = -(varC K N ^ 4 * (A1⁻¹ * aProdVar) * ((sRatio ⟨0, by omega⟩)⁻¹ * fEvenProd) +
            varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3) /
          ((A1⁻¹ * aProdVar) * fOddProd) := by
          rw [show g = _ from hg_def, map_div₀, map_neg, map_add]
          simp only [map_mul, map_pow, sEquiv_varC, sEquiv_varT, sEquiv_varB, sEquiv_aProdVar,
            sEquiv_fEvenProd, sEquiv_fOddProd, ↓reduceIte, show ¬ (0 : ℕ) + 1 = 2 * N by omega,
            one_mul, inv_pow, A1]
    _ = _ := by
          rw [hTc3, hR0, pow_mul' (varA K N ⟨0, by omega⟩) 2 (2 * N + 1)]
          change _ = A1 * g + varC K N ^ 4 * fEvenProd * varF K N ⟨0, by omega⟩ *
            (1 - A1 ^ 2) / (fOddProd * (varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩))
          field_simp [hA, hO, hA1, hD1]; ring

private theorem piEquiv_sq_varF_last (hN : 1 ≤ N) :
    piEquiv (K := K) hN (piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩)) =
      varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * (varC K N)⁻¹ ^ 2 +
        (varC K N)⁻¹ ^ 6 * (varA K N ⟨0, by omega⟩ ^ (2 * N + 1) * varF K N ⟨0, by omega⟩ -
            varC K N ^ 2) * fOddProd * piEquiv hN (varF K N ⟨2 * N - 1, by omega⟩) /
          (varF K N ⟨0, by omega⟩ * fEvenProd) := by
  set g := piEquiv (K := K) hN (varF K N ⟨2 * N - 1, by omega⟩)
  set A1 := varA K N ⟨0, by omega⟩ ^ (2 * N + 1)
  have hg_def := piEquiv_varF_last_eq (K := K) hN
  have hA := aProdVar_ne_zero (K := K) (N := N)
  have hO := fOddProd_ne_zero (K := K) (N := N)
  have hE := fEvenProd_ne_zero (K := K) (N := N)
  have hF0 : varF K N ⟨0, by omega⟩ ≠ 0 := varF_ne_zero _
  have hQ : varQ K N ≠ 0 := varQ_ne_zero
  have hc : varC K N ≠ 0 := varC_ne_zero
  have hA1 : A1 ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
  have hpA : piEquiv (K := K) hN aProdVar = varQ K N * aProdVar / A1 :=
    (eq_div_iff hA1).mpr (piEquiv_aProdVar_mul hN)
  have hpE : piEquiv (K := K) hN fEvenProd = g * fOddProd / varF K N ⟨0, by omega⟩ :=
    (eq_div_iff hF0).mpr (piEquiv_fEvenProd_mul hN)
  have hTc3 : varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3 =
      -aProdVar * (g * fOddProd + varC K N ^ 4 * fEvenProd) := by
    have hm := (div_eq_iff (mul_ne_zero hA hO)).mp hg_def.symm
    linear_combination -hm
  have hpTc3 : varT K N ^ ((2 * N - 1) * (2 * N + 1)) * (varQ K N * varB K N) *
      (varC K N)⁻¹ ^ 3 =
      -varQ K N * (varC K N)⁻¹ ^ 6 * aProdVar * (g * fOddProd + varC K N ^ 4 * fEvenProd) := by
    calc varT K N ^ ((2 * N - 1) * (2 * N + 1)) * (varQ K N * varB K N) * (varC K N)⁻¹ ^ 3
        = varQ K N * ((varC K N)⁻¹ ^ 6 * varC K N ^ 3) *
            (varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N) := by field_simp [hc]
      _ = varQ K N * (varC K N)⁻¹ ^ 6 *
            (varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3) := by ring
      _ = _ := by rw [hTc3]; ring
  calc piEquiv (K := K) hN g
      = -((varC K N)⁻¹ ^ 4 * (varQ K N * aProdVar / A1) *
              (g * fOddProd / varF K N ⟨0, by omega⟩) +
            varT K N ^ ((2 * N - 1) * (2 * N + 1)) * (varQ K N * varB K N) *
              (varC K N)⁻¹ ^ 3) /
          ((varQ K N * aProdVar / A1) * fEvenProd) := by
          conv_lhs => rw [show g = _ from hg_def]
          rw [map_div₀, map_neg, map_add]
          simp only [map_mul, map_pow, piEquiv_varC, piEquiv_varT, piEquiv_varB, hpA, hpE,
            piEquiv_fOddProd hN]
    _ = _ := by rw [hpTc3]; field_simp [hA, hE, hF0, hQ, hc, hA1]; ring

/-- Conjugation relation $\pi^2 s_{2N} = s_1 \pi^2$ wrapping the cyclic shift around $2N$. -/
theorem piEquiv_sq_mul_sEquiv_last (hN : 1 ≤ N) :
    piEquiv (K := K) hN ^ 2 * sEquiv hN ⟨2 * N - 1, by omega⟩ =
      sEquiv hN ⟨0, by omega⟩ * piEquiv hN ^ 2 := by
  refine algEquiv_ext_coords (fun j ↦ ?_) ?_ ?_ ?_ (fun j ↦ ?_)
  · change piEquiv hN (piEquiv hN (sEquiv hN ⟨2 * N - 1, by omega⟩ (varA K N j))) =
      sEquiv hN ⟨0, by omega⟩ (piEquiv hN (piEquiv hN (varA K N j)))
    rw [← varAExt_succ_nat j, sEquiv_varAExt, piEquiv_varAExt, piEquiv_varAExt, sEquiv_varAExt]
    have hm1 : ((2 * N - 1 + 1 : ℕ) : ZMod (2 * N + 1)) = -1 := by
      have hs : ((2 * N + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := ZMod.natCast_self (2 * N + 1)
      rw [show 2 * N - 1 + 1 = 2 * N by omega]
      rw [Nat.cast_add, Nat.cast_one] at hs; linear_combination hs
    rw [hm1, Nat.zero_add, Nat.cast_one]
    have h1 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = -1) ↔
        (((j.1 + 1 + 1 + 1 : ℤ) : ZMod (2 * N + 1)) = 1) := by
      push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have h2 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = -1 + 1) ↔
        (((j.1 + 1 + 1 + 1 : ℤ) : ZMod (2 * N + 1)) = 1 + 1) := by
      push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    have h3 : (((j.1 + 1 : ℤ) : ZMod (2 * N + 1)) = -1 - 1) ↔
        (((j.1 + 1 + 1 + 1 : ℤ) : ZMod (2 * N + 1)) = 1 - 1) := by
      push_cast; exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    simp only [h1, h2, h3]
    split_ifs <;> simp [piEquiv_varA, show ¬ (2 * N - 1) + 1 < 2 * N by omega]
  · simp [sq, AlgEquiv.mul_apply]
  · simp [sq, AlgEquiv.mul_apply]
  · simp [sq, AlgEquiv.mul_apply]
  · change piEquiv hN (piEquiv hN (sEquiv hN ⟨2 * N - 1, by omega⟩ (varF K N j))) =
      sEquiv hN ⟨0, by omega⟩ (piEquiv hN (piEquiv hN (varF K N j)))
    by_cases hj2 : j.1 + 2 < 2 * N
    · have hj1 : j.1 + 1 < 2 * N := by omega
      rw [sEquiv_varF]
      simp only [show ¬ j.1 + 1 = 2 * N - 1 by omega, show ¬ 2 * N - 1 + 1 = j.1 by omega,
        ↓reduceIte, piEquiv_varF, hj1, hj2, ↓reduceDIte, sEquiv_varF,
        show ¬ (j.1 + 1 + 1) + 1 = 0 by omega, show ¬ 0 + 1 = j.1 + 1 + 1 by omega]
    · by_cases hj1 : j.1 + 1 < 2 * N
      · have hj_eq : j = ⟨2 * N - 2, by omega⟩ := by ext; dsimp; omega
        rw [hj_eq]
        set g := piEquiv (K := K) hN (varF K N ⟨2 * N - 1, by omega⟩)
        set A1 := varA K N ⟨0, by omega⟩ ^ (2 * N + 1)
        have hstep1 : piEquiv (K := K) hN (varF K N ⟨2 * N - 2, by omega⟩) =
            varF K N ⟨2 * N - 1, by omega⟩ := by
          rw [piEquiv_varF]; simp only [show 2 * N - 2 + 1 < 2 * N by omega, ↓reduceDIte]
          congr 1; ext; dsimp; omega
        have hlam : varLambda K N (2 * N - 1 : ℕ) = (varC K N)⁻¹ := by
          rw [varLambda_eq]; exact gammaSeq_odd (by
            rw [show ((2 * N - 1 : ℕ) : ℤ) = 2 * ((N : ℤ) - 1) + 1 by omega]
            exact Int.not_even_two_mul_add_one _)
        rw [hstep1, show piEquiv (K := K) hN (varF K N ⟨2 * N - 1, by omega⟩) = g from rfl,
          sEquiv_varF]
        simp only [show 2 * N - 2 + 1 = 2 * N - 1 by omega, ↓reduceIte, hlam, map_div₀, map_mul,
          map_sub, map_pow, map_inv₀, inv_inv, hstep1,
          show piEquiv (K := K) hN (varA K N ⟨2 * N - 1, by omega⟩) = varA0 K N by
            rw [piEquiv_varA]; simp [show ¬ 2 * N - 1 + 1 < 2 * N by omega],
          piEquiv_varA0, piEquiv_varC, show piEquiv (K := K) hN (varF K N ⟨2 * N - 1, by omega⟩) =
            g from rfl, show varA K N ⟨0, by omega⟩ ^ (2 * N + 1) = A1 from rfl]
        rw [piEquiv_sq_varF_last hN, sEquiv_zero_piEquiv_varF_last hN]
        have hg_ne : g ≠ 0 := (map_ne_zero _).mpr (varF_ne_zero _)
        have hO := fOddProd_ne_zero (K := K) (N := N)
        have hE := fEvenProd_ne_zero (K := K) (N := N)
        have hF0 : varF K N ⟨0, by omega⟩ ≠ 0 := varF_ne_zero _
        have hc : varC K N ≠ 0 := varC_ne_zero
        have hD1 : varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩ ≠ 0 := by
          simpa [varLambda_eq, A1] using sFactor1_ne_zero (K := K) (N := N) ⟨0, by omega⟩
        have hsub : A1 * (varC K N)⁻¹ ^ 2 -
            (A1 * (varC K N)⁻¹ ^ 2 + (varC K N)⁻¹ ^ 6 * (A1 * varF K N ⟨0, by omega⟩ -
              varC K N ^ 2) * fOddProd * g / (varF K N ⟨0, by omega⟩ * fEvenProd)) =
            (varC K N)⁻¹ ^ 6 * (varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩) * fOddProd * g /
              (varF K N ⟨0, by omega⟩ * fEvenProd) := by ring
        change g * ((varC K N)⁻¹ ^ 2 - A1 * _) / _ = A1 * g + _
        rw [hsub]
        have hden_ne : (varC K N)⁻¹ ^ 6 * (varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩) *
            fOddProd * g / (varF K N ⟨0, by omega⟩ * fEvenProd) ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (pow_ne_zero _ (inv_ne_zero hc)) hD1) hO) hg_ne) (mul_ne_zero hF0 hE)
        rw [div_eq_iff hden_ne, pow_mul' (varA K N ⟨0, by omega⟩) 2 (2 * N + 1)]
        dsimp only [A1] at hD1 ⊢; field_simp [hO, hE, hF0, hc, hD1]; ring
      · have hj_eq : j = ⟨2 * N - 1, by omega⟩ := by ext; dsimp; omega
        rw [hj_eq, sEquiv_varF]
        simp only [show ¬ (2 * N - 1) + 1 = 2 * N - 1 by omega, ↓reduceIte]
        symm
        rw [piEquiv_sq_varF_last hN, map_add, map_div₀]
        simp only [map_mul, map_sub, map_pow, map_inv₀, sEquiv_varA, ↓reduceIte, sEquiv_varC,
          sEquiv_varF, show ¬ (0 : ℕ) + 1 = 0 by omega, sEquiv_fOddProd,
          show ¬ (0 : ℕ) + 1 = 2 * N by omega, one_mul, sEquiv_fEvenProd, inv_pow]
        rw [sEquiv_zero_piEquiv_varF_last hN]
        set A1 := varA K N ⟨0, by omega⟩ ^ (2 * N + 1)
        have hR0 : (sRatio (K := K) ⟨0, by omega⟩)⁻¹ =
            (A1 * varC K N ^ 2 - varF K N ⟨0, by omega⟩) /
              (varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩) := by
          simp [sRatio, varLambda_eq, A1, inv_div]
        have hO := fOddProd_ne_zero (K := K) (N := N)
        have hE := fEvenProd_ne_zero (K := K) (N := N)
        have hF0 : varF K N ⟨0, by omega⟩ ≠ 0 := varF_ne_zero _
        have hc : varC K N ≠ 0 := varC_ne_zero
        have hA1 : A1 ≠ 0 := pow_ne_zero _ (varA_ne_zero _)
        have hD1 : varC K N ^ 2 - A1 * varF K N ⟨0, by omega⟩ ≠ 0 := by
          simpa [varLambda_eq, A1] using sFactor1_ne_zero (K := K) (N := N) ⟨0, by omega⟩
        have hD2 : A1 * varC K N ^ 2 - varF K N ⟨0, by omega⟩ ≠ 0 := by
          simpa [varLambda_eq, A1] using sFactor2_ne_zero (K := K) (N := N) ⟨0, by omega⟩
        rw [hR0, pow_mul' (varA K N ⟨0, by omega⟩) 2 (2 * N + 1)]
        dsimp only [A1] at hA1 hD1 hD2 ⊢; field_simp [hO, hE, hF0, hc, hA1, hD1, hD2]; ring

/-- Conjugation relation $\pi s_{2N} = s_0 \pi$. -/
theorem piEquiv_mul_sEquiv_last (hN : 1 ≤ N) :
    piEquiv (K := K) hN * sEquiv hN ⟨2 * N - 1, by omega⟩ = s0Equiv hN * piEquiv hN := by
  have h := congrArg ((piEquiv (K := K) hN)⁻¹ * ·) (piEquiv_sq_mul_sEquiv_last (K := K) hN)
  calc piEquiv (K := K) hN * sEquiv hN ⟨2 * N - 1, by omega⟩
      = (piEquiv hN)⁻¹ * (piEquiv hN ^ 2 * sEquiv hN ⟨2 * N - 1, by omega⟩) := by
          rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    _ = (piEquiv hN)⁻¹ * (sEquiv hN ⟨0, by omega⟩ * piEquiv hN ^ 2) := h
    _ = s0Equiv hN * piEquiv hN := by rw [s0Equiv, sq]; simp [mul_assoc]

/-- Cyclic conjugation relation $\pi s_k = s_{k+1} \pi$ for all $k \in \mathbb{Z}/(2N+1)\mathbb{Z}$.
-/
theorem piEquiv_mul_sMod (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    piEquiv (K := K) hN * sMod hN k = sMod hN (k + 1) * piEquiv hN := by
  rw [sMod]
  by_cases hk0 : k.val = 0
  · have hk_eq : k = 0 := by rw [← ZMod.natCast_zmod_val k, hk0, Nat.cast_zero]
    subst hk_eq
    simp only [ZMod.val_zero, ↓reduceIte, zero_add, sMod_one, s0Equiv]
    simp [← mul_assoc]
  · simp only [hk0, ↓reduceIte]
    by_cases hlt : (k.val - 1) + 1 < 2 * N
    · have hk1 : k + 1 = ((((k.val - 1 + 1) : ℕ) + 1 : ℕ) : ZMod (2 * N + 1)) := by
        rw [show k.val - 1 + 1 = k.val by omega, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hk1, sMod_succ_nat hN ⟨k.val - 1 + 1, hlt⟩]
      exact piEquiv_mul_sEquiv_of_lt hN ⟨k.val - 1, by have := k.val_lt; omega⟩ hlt
    · have hk_val : k.val = 2 * N := by have := k.val_lt; omega
      have hk1 : k + 1 = 0 := by
        have hs : ((2 * N + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := ZMod.natCast_self (2 * N + 1)
        rw [Nat.cast_add, Nat.cast_one] at hs
        rw [← ZMod.natCast_zmod_val k, hk_val]; exact hs
      rw [hk1, sMod_zero, show (⟨k.val - 1, _⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ by
        ext; dsimp; omega]
      exact piEquiv_mul_sEquiv_last hN

/-- Coordinate action of `s0Equiv` on `varF`. -/
@[simp] theorem s0Equiv_varF (hN : 1 ≤ N) (j : Fin (2 * N)) :
    s0Equiv (K := K) hN (varF K N j) =
      if j.1 = 0 then
        varF K N j * (varA0 K N ^ (2 * N + 1) * (varC K N)⁻¹ ^ 2 -
            (piEquiv hN).symm (varF K N ⟨0, by omega⟩)) /
          ((varC K N)⁻¹ ^ 2 - varA0 K N ^ (2 * N + 1) *
            (piEquiv hN).symm (varF K N ⟨0, by omega⟩))
      else if j.1 + 1 = 2 * N then
        varF K N j * (varC K N ^ 2 - varA0 K N ^ (2 * N + 1) * piEquiv hN (varF K N j)) /
          (varA0 K N ^ (2 * N + 1) * varC K N ^ 2 - piEquiv hN (varF K N j))
      else varF K N j := by
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
    rw [hj_eq]; simp only [↓reduceIte]
    change (piEquiv hN).symm (sEquiv hN ⟨0, by omega⟩ (piEquiv hN (varF K N ⟨0, by omega⟩))) = _
    have hlam0 : varLambda K N (0 : ℕ) = varC K N := by
      rw [varLambda_eq]; exact gammaSeq_even ⟨0, rfl⟩
    have hf1 : (piEquiv (K := K) hN).symm (varF K N ⟨1, by omega⟩) = varF K N ⟨0, by omega⟩ := by
      rw [piEquiv_symm_varF]; simp
    rw [piEquiv_varF]
    simp only [show (0 : ℕ) + 1 < 2 * N by omega, ↓reduceDIte, sEquiv_varF,
      show ¬ (1 : ℕ) + 1 = 0 by omega, ↓reduceIte, hlam0, map_div₀, map_mul, map_sub, map_pow,
      hf1, piEquiv_symm_varA, piEquiv_symm_varC]
  · by_cases hlast : j.1 + 1 = 2 * N
    · have hj_eq : j = ⟨2 * N - 1, by omega⟩ := by ext; dsimp; omega
      rw [hj_eq]
      simp only [show ¬ 2 * N - 1 = 0 by omega, show 2 * N - 1 + 1 = 2 * N by omega, ↓reduceIte]
      have hstep : piEquiv (K := K) hN (varF K N ⟨2 * N - 2, by omega⟩) =
          varF K N ⟨2 * N - 1, by omega⟩ := by
        rw [piEquiv_varF]; simp only [show 2 * N - 2 + 1 < 2 * N by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hconj := congrArg (fun φ ↦ φ (varF K N ⟨2 * N - 2, by omega⟩))
        (piEquiv_mul_sEquiv_last (K := K) hN).symm
      dsimp only [AlgEquiv.mul_apply] at hconj
      rw [hstep] at hconj; rw [hconj, sEquiv_varF]
      have hlam : varLambda K N (2 * N - 1 : ℕ) = (varC K N)⁻¹ := by
        rw [varLambda_eq]; exact gammaSeq_odd (by
          rw [show ((2 * N - 1 : ℕ) : ℤ) = 2 * ((N : ℤ) - 1) + 1 by omega]
          exact Int.not_even_two_mul_add_one _)
      simp only [show 2 * N - 2 + 1 = 2 * N - 1 by omega, ↓reduceIte, hlam, map_div₀, map_mul,
        map_sub, map_pow, map_inv₀, inv_inv, piEquiv_varC, hstep,
        show piEquiv (K := K) hN (varA K N ⟨2 * N - 1, by omega⟩) = varA0 K N by
          rw [piEquiv_varA]; simp [show ¬ 2 * N - 1 + 1 < 2 * N by omega]]
    · simp only [hj0, hlast, ↓reduceIte]
      change (piEquiv hN).symm (sEquiv hN ⟨0, by omega⟩ (piEquiv hN (varF K N j))) = varF K N j
      have hjlt : j.1 + 1 < 2 * N := by omega
      rw [piEquiv_varF]; simp only [hjlt, ↓reduceDIte, sEquiv_varF,
        show ¬ (j.1 + 1) + 1 = 0 by omega, show ¬ 0 + 1 = j.1 + 1 by omega, ↓reduceIte,
        piEquiv_symm_varF, show j.1 + 1 ≠ 0 by omega]; congr 1

/-- Coordinate action of `sMod` on `varF`. -/
@[simp] theorem sMod_varF (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) (j : Fin (2 * N)) :
    sMod (K := K) hN k (varF K N j) =
      if k.val = 0 then s0Equiv hN (varF K N j)
      else sEquiv hN ⟨k.val - 1, by have := k.val_lt; omega⟩ (varF K N j) := by
  rw [sMod]; split_ifs <;> rfl

/-- Iterated $\pi$-conjugation identity $\pi^m s_k \pi^{-m} = s_{k+m}$. -/
theorem conj_piEquiv_pow_sMod (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) (m : ℕ) :
    piEquiv (K := K) hN ^ m * sMod hN k * (piEquiv hN ^ m)⁻¹ = sMod hN (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := piEquiv_mul_sMod (K := K) hN (k + m)
    calc piEquiv (K := K) hN ^ (m + 1) * sMod hN k * (piEquiv hN ^ (m + 1))⁻¹
        = piEquiv hN * (piEquiv hN ^ m * sMod hN k * (piEquiv hN ^ m)⁻¹) * (piEquiv hN)⁻¹ := by
            group
      _ = piEquiv hN * sMod hN (k + m) * (piEquiv hN)⁻¹ := by rw [ih]
      _ = sMod hN (k + m + 1) := by rw [hstep, mul_inv_cancel_right]
      _ = sMod hN (k + ((m + 1 : ℕ) : ZMod (2 * N + 1))) := by push_cast; ring_nf

private theorem sEquiv_zero_one_braid (hN : 1 ≤ N) :
    sEquiv (K := K) hN ⟨0, by omega⟩ * sEquiv hN ⟨1, by omega⟩ * sEquiv hN ⟨0, by omega⟩ =
      sEquiv hN ⟨1, by omega⟩ * sEquiv hN ⟨0, by omega⟩ * sEquiv hN ⟨1, by omega⟩ := by
  set s1 := sEquiv (K := K) hN ⟨0, by omega⟩
  set s2 := sEquiv (K := K) hN ⟨1, by omega⟩
  have hA0 : varA K N ⟨0, by omega⟩ ≠ 0 := varA_ne_zero _
  have hA1 : varA K N ⟨1, by omega⟩ ≠ 0 := varA_ne_zero _
  have hc : varC K N ≠ 0 := varC_ne_zero
  have h01 : (⟨0, by omega⟩ : Fin (2 * N)) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  refine algEquiv_ext_coords (fun j ↦ ?_) ?_ ?_ ?_ (fun j ↦ ?_)
  · change s1 (s2 (s1 (varA K N j))) = s2 (s1 (s2 (varA K N j)))
    have hs1_0 : s1 (varA K N ⟨0, by omega⟩) = (varA K N ⟨0, by omega⟩)⁻¹ := by simp [s1]
    have hs1_1 : s1 (varA K N ⟨1, by omega⟩) = varA K N ⟨0, by omega⟩ * varA K N ⟨1, by omega⟩ := by
      rw [sEquiv_varA]; simp [h01.symm]
    have hs2_0 : s2 (varA K N ⟨0, by omega⟩) = varA K N ⟨1, by omega⟩ * varA K N ⟨0, by omega⟩ := by
      rw [sEquiv_varA]; simp [h01]
    have hs2_1 : s2 (varA K N ⟨1, by omega⟩) = (varA K N ⟨1, by omega⟩)⁻¹ := by simp [s2]
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
      rw [hj_eq]; simp only [map_mul, map_inv₀, hs1_0, hs1_1, hs2_0, hs2_1]; field_simp [hA0, hA1]
    · by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨1, by omega⟩ := by ext; exact hj1
        rw [hj_eq]; simp only [map_mul, map_inv₀, hs1_0, hs1_1, hs2_0, hs2_1]; field_simp [hA0, hA1]
      · by_cases hj2 : j.1 = 2
        · have hs1_j : s1 (varA K N j) = varA K N j := by
            rw [sEquiv_varA]
            simp [show j ≠ ⟨0, by omega⟩ from fun h ↦ hj0 (congrArg Fin.val h),
              show ¬ 0 + 1 = j.1 by omega]
          have hs2_j : s2 (varA K N j) = varA K N ⟨1, by omega⟩ * varA K N j := by
            rw [sEquiv_varA]
            simp [show j ≠ ⟨1, by omega⟩ from fun h ↦ hj1 (congrArg Fin.val h), hj2]
          simp only [map_mul, hs1_1, hs2_0, hs2_1, hs1_j, hs2_j]
          field_simp [hA0, hA1]
        · have hs1_j : s1 (varA K N j) = varA K N j := by
            rw [sEquiv_varA]
            simp [show j ≠ ⟨0, by omega⟩ from fun h ↦ hj0 (congrArg Fin.val h),
              show ¬ 0 + 1 = j.1 by omega]
          have hs2_j : s2 (varA K N j) = varA K N j := by
            rw [sEquiv_varA]
            simp [show j ≠ ⟨1, by omega⟩ from fun h ↦ hj1 (congrArg Fin.val h),
              show j.1 ≠ 0 by omega, show ¬ 1 + 1 = j.1 by omega]
          simp [hs1_j, hs2_j]
  · simp [s1, s2, AlgEquiv.mul_apply]
  · simp [s1, s2, AlgEquiv.mul_apply]
  · simp [s1, s2, AlgEquiv.mul_apply]
  · change s1 (s2 (s1 (varF K N j))) = s2 (s1 (s2 (varF K N j)))
    set A1 := varA K N ⟨0, by omega⟩ ^ (2 * N + 1)
    set A2 := varA K N ⟨1, by omega⟩ ^ (2 * N + 1)
    set f0 := varF K N ⟨0, by omega⟩
    set f1 := varF K N ⟨1, by omega⟩
    have hlam0 : varLambda K N 0 = varC K N := by rw [varLambda_eq]; exact gammaSeq_even ⟨0, rfl⟩
    have hlam1 : varLambda K N 1 = (varC K N)⁻¹ := by
      rw [varLambda_eq]; exact gammaSeq_odd Int.not_even_one
    set P1 := varC K N ^ 2 - A1 * f0
    set Q1 := A1 * varC K N ^ 2 - f0
    set P2 := (varC K N)⁻¹ ^ 2 - A2 * f1
    set Q2 := A2 * (varC K N)⁻¹ ^ 2 - f1
    have hP1 : P1 ≠ 0 := by
      have h := sFactor1_ne_zero (K := K) (N := N) ⟨0, by omega⟩
      dsimp only at h; rwa [Nat.cast_zero, hlam0] at h
    have hQ1 : Q1 ≠ 0 := by
      have h := sFactor2_ne_zero (K := K) (N := N) ⟨0, by omega⟩
      dsimp only at h; rwa [Nat.cast_zero, hlam0] at h
    have hP2 : P2 ≠ 0 := by
      have h := sFactor1_ne_zero (K := K) (N := N) ⟨1, by omega⟩
      dsimp only at h; rwa [Nat.cast_one, hlam1] at h
    have hQ2 : Q2 ≠ 0 := by
      have h := sFactor2_ne_zero (K := K) (N := N) ⟨1, by omega⟩
      dsimp only at h; rwa [Nat.cast_one, hlam1] at h
    have hs1A1 : s1 A1 = A1⁻¹ := by simp [s1, A1]
    have hs1A2 : s1 A2 = A1 * A2 := by simp [s1, A1, A2, h01.symm, mul_pow]
    have hs2A1 : s2 A1 = A2 * A1 := by simp [s2, A1, A2, h01, mul_pow]
    have hs2A2 : s2 A2 = A2⁻¹ := by simp [s2, A2]
    have hs1f0 : s1 f0 = f0 := by simp [s1, f0]
    have hs1f1 : s1 f1 = f1 * Q1 / P1 := by
      change sEquiv hN ⟨0, by omega⟩ (varF K N ⟨1, by omega⟩) = _
      rw [sEquiv_varF]; simp only [show ¬ (1 : ℕ) + 1 = 0 by omega, ↓reduceIte, Nat.cast_zero,
        hlam0]; rfl
    have hs2f0 : s2 f0 = f0 * P2 / Q2 := by
      change sEquiv hN ⟨1, by omega⟩ (varF K N ⟨0, by omega⟩) = _
      rw [sEquiv_varF]; simp only [↓reduceIte, Nat.cast_one, hlam1]; rfl
    have hs2f1 : s2 f1 = f1 := by simp [s2, f1]
    set N2 := (varC K N)⁻¹ ^ 2 * P1 - A1 * A2 * f1 * Q1
    set D2 := A1 * A2 * (varC K N)⁻¹ ^ 2 * P1 - f1 * Q1
    have hs1P2 : s1 P2 = N2 / P1 := by
      rw [show P2 = (varC K N)⁻¹ ^ 2 - A2 * f1 from rfl, map_sub, map_mul, hs1A2, hs1f1,
        map_pow, map_inv₀, sEquiv_varC]
      dsimp only [N2]; field_simp [hP1, hc]
    have hs1Q2 : s1 Q2 = D2 / P1 := by
      rw [show Q2 = A2 * (varC K N)⁻¹ ^ 2 - f1 from rfl, map_sub, map_mul, hs1A2, hs1f1,
        map_pow, map_inv₀, sEquiv_varC]
      dsimp only [D2]; field_simp [hP1, hc]
    have hN2_ne : N2 ≠ 0 := fun h0 ↦
      ((map_ne_zero s1).mpr hP2) (by rw [hs1P2, h0, zero_div])
    have hD2_ne : D2 ≠ 0 := fun h0 ↦
      ((map_ne_zero s1).mpr hQ2) (by rw [hs1Q2, h0, zero_div])
    have hs2_N2D2 : P2 * s2 N2 * D2 = Q2 * s2 D2 * N2 := by
      have hs2N2 : s2 N2 = (varC K N)⁻¹ ^ 2 * (varC K N ^ 2 - (A2 * A1) * (f0 * P2 / Q2)) -
          (A2 * A1) * A2⁻¹ * f1 * ((A2 * A1) * varC K N ^ 2 - (f0 * P2 / Q2)) := by
        rw [show N2 = (varC K N)⁻¹ ^ 2 * (varC K N ^ 2 - A1 * f0) -
          A1 * A2 * f1 * (A1 * varC K N ^ 2 - f0) from rfl]
        rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_sub, map_sub, map_mul, map_mul,
          hs2A1, hs2A2, hs2f0, hs2f1, map_pow, map_inv₀, map_pow, sEquiv_varC]
      have hs2D2 : s2 D2 = (A2 * A1) * A2⁻¹ * (varC K N)⁻¹ ^ 2 *
            (varC K N ^ 2 - (A2 * A1) * (f0 * P2 / Q2)) -
          f1 * ((A2 * A1) * varC K N ^ 2 - (f0 * P2 / Q2)) := by
        rw [show D2 = A1 * A2 * (varC K N)⁻¹ ^ 2 * (varC K N ^ 2 - A1 * f0) -
          f1 * (A1 * varC K N ^ 2 - f0) from rfl]
        rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_sub, map_sub, map_mul, map_mul,
          hs2A1, hs2A2, hs2f0, hs2f1, map_pow, map_inv₀, map_pow, sEquiv_varC]
      rw [hs2N2, hs2D2]
      have hA2_ne : A2 ≠ 0 := pow_ne_zero _ hA1
      have hQ2' : A2 - varC K N ^ 2 * f1 ≠ 0 := fun h ↦
        hQ2 (by dsimp only [Q2]; field_simp [hc]; linear_combination h)
      dsimp only [N2, D2, P1, Q1, P2, Q2]
      field_simp [hc, hA2_ne, hQ2']; ring
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
      rw [hj_eq]; change s1 (s2 (s1 f0)) = s2 (s1 (s2 f0))
      have hstep : s1 (s2 f0) = f0 * N2 / D2 := by
        rw [hs2f0, map_div₀, map_mul, hs1f0, hs1P2, hs1Q2]; field_simp [hP1, hD2_ne]
      rw [hs1f0, hstep, map_div₀, map_mul, hs2f0]
      rw [div_eq_div_iff hD2_ne ((map_ne_zero s2).mpr hD2_ne), eq_comm, div_mul_eq_mul_div,
        div_mul_eq_mul_div, div_eq_iff hQ2]
      linear_combination f0 * hs2_N2D2
    · by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨1, by omega⟩ := by ext; exact hj1
        rw [hj_eq]; change s1 (s2 (s1 f1)) = s2 (s1 (s2 f1))
        set N1 := varC K N ^ 2 * Q2 - A2 * A1 * f0 * P2
        set D1 := A2 * A1 * varC K N ^ 2 * Q2 - f0 * P2
        have hs2P1 : s2 P1 = N1 / Q2 := by
          rw [show P1 = varC K N ^ 2 - A1 * f0 from rfl, map_sub, map_mul, hs2A1, hs2f0,
            map_pow, sEquiv_varC]
          dsimp only [N1]; field_simp [hQ2]
        have hs2Q1 : s2 Q1 = D1 / Q2 := by
          rw [show Q1 = A1 * varC K N ^ 2 - f0 from rfl, map_sub, map_mul, hs2A1, hs2f0,
            map_pow, sEquiv_varC]
          dsimp only [D1]; field_simp [hQ2]
        have hN1_ne : N1 ≠ 0 := fun h0 ↦
          ((map_ne_zero s2).mpr hP1) (by rw [hs2P1, h0, zero_div])
        have hstep : s2 (s1 f1) = f1 * D1 / N1 := by
          rw [hs1f1, map_div₀, map_mul, hs2f1, hs2Q1, hs2P1]; field_simp [hQ2, hN1_ne]
        rw [hs2f1, hstep, map_div₀, map_mul, hs1f1]
        rw [div_eq_div_iff ((map_ne_zero s1).mpr hN1_ne) hN1_ne]
        have hs1_N1D1 : Q1 * s1 D1 * N1 = P1 * s1 N1 * D1 := by
          have hs1N1 : s1 N1 = varC K N ^ 2 * ((A1 * A2) * (varC K N)⁻¹ ^ 2 - (f1 * Q1 / P1)) -
              (A1 * A2) * A1⁻¹ * f0 * ((varC K N)⁻¹ ^ 2 - (A1 * A2) * (f1 * Q1 / P1)) := by
            rw [show N1 = varC K N ^ 2 * (A2 * (varC K N)⁻¹ ^ 2 - f1) -
              A2 * A1 * f0 * ((varC K N)⁻¹ ^ 2 - A2 * f1) from rfl]
            simp only [map_sub, map_mul, map_pow, map_inv₀, s1, sEquiv_varC, hs1A1, hs1A2, hs1f0,
              hs1f1]
          have hs1D1 : s1 D1 = (A1 * A2) * A1⁻¹ * varC K N ^ 2 *
                ((A1 * A2) * (varC K N)⁻¹ ^ 2 - (f1 * Q1 / P1)) -
              f0 * ((varC K N)⁻¹ ^ 2 - (A1 * A2) * (f1 * Q1 / P1)) := by
            rw [show D1 = A2 * A1 * varC K N ^ 2 * (A2 * (varC K N)⁻¹ ^ 2 - f1) -
              f0 * ((varC K N)⁻¹ ^ 2 - A2 * f1) from rfl]
            simp only [map_sub, map_mul, map_pow, map_inv₀, s1, sEquiv_varC, hs1A1, hs1A2, hs1f0,
              hs1f1]
          rw [hs1N1, hs1D1]
          have hA1_ne : A1 ≠ 0 := pow_ne_zero _ hA0
          dsimp only [N1, D1, P1, Q1, P2, Q2] at hP1 ⊢; field_simp [hc, hA1_ne, hP1]; ring
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hP1]
        linear_combination f1 * hs1_N1D1
      · by_cases hj2 : j.1 = 2
        · have hs1fj : s1 (varF K N j) = varF K N j := by simp [s1, sEquiv_varF, hj2]
          have hs2fj : s2 (varF K N j) = varF K N j * Q2 / P2 := by
            change sEquiv hN ⟨1, by omega⟩ (varF K N j) = _
            rw [sEquiv_varF]; simp only [hj2, show ¬ (2 : ℕ) + 1 = 1 by omega, ↓reduceIte,
              Nat.cast_one, hlam1]; rfl
          have hstep : s1 (s2 (varF K N j)) = varF K N j * D2 / N2 := by
            rw [hs2fj, map_div₀, map_mul, hs1fj, hs1Q2, hs1P2]; field_simp [hP1, hN2_ne]
          rw [hs1fj, hstep, map_div₀, map_mul, hs2fj]
          rw [div_eq_div_iff hN2_ne ((map_ne_zero s2).mpr hN2_ne), eq_comm, div_mul_eq_mul_div,
            div_mul_eq_mul_div, div_eq_iff hP2]
          linear_combination -(varF K N j * hs2_N2D2)
        · have hs1fj : s1 (varF K N j) = varF K N j := by
            rw [sEquiv_varF]; simp [show ¬ 0 + 1 = j.1 by omega]
          have hs2fj : s2 (varF K N j) = varF K N j := by
            rw [sEquiv_varF]; simp [hj0, show ¬ 1 + 1 = j.1 by omega]
          simp [hs1fj, hs2fj]

/-- Braid relation $s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}$ for all
$i \in \mathbb{Z}/(2N+1)\mathbb{Z}$. -/
theorem sMod_braid_add_one (hN : 1 ≤ N) (i : ZMod (2 * N + 1)) :
    sMod (K := K) hN i * sMod hN (i + 1) * sMod hN i =
      sMod hN (i + 1) * sMod hN i * sMod hN (i + 1) := by
  have : Fact (1 < 2 * N + 1) := ⟨by omega⟩
  set m := (i - 1).val
  have hi : (1 : ZMod (2 * N + 1)) + m = i := by rw [ZMod.natCast_zmod_val]; ring
  have hi1 : (2 : ZMod (2 * N + 1)) + m = i + 1 := by rw [ZMod.natCast_zmod_val]; ring
  have hs1 : sMod (K := K) hN 1 = sEquiv hN ⟨0, by omega⟩ := sMod_one hN
  have hs2 : sMod (K := K) hN 2 = sEquiv hN ⟨1, by omega⟩ := by
    simpa using sMod_succ_nat (K := K) hN ⟨1, by omega⟩
  rw [← hi1, ← hi, ← conj_piEquiv_pow_sMod hN 1 m, ← conj_piEquiv_pow_sMod hN 2 m, hs1, hs2]
  set P := piEquiv (K := K) hN ^ m
  calc (P * sEquiv hN ⟨0, by omega⟩ * P⁻¹) * (P * sEquiv hN ⟨1, by omega⟩ * P⁻¹) *
          (P * sEquiv hN ⟨0, by omega⟩ * P⁻¹)
      = P * (sEquiv hN ⟨0, by omega⟩ * sEquiv hN ⟨1, by omega⟩ * sEquiv hN ⟨0, by omega⟩) * P⁻¹ :=
          by group
    _ = P * (sEquiv hN ⟨1, by omega⟩ * sEquiv hN ⟨0, by omega⟩ * sEquiv hN ⟨1, by omega⟩) * P⁻¹ :=
          by rw [sEquiv_zero_one_braid hN]
    _ = (P * sEquiv hN ⟨1, by omega⟩ * P⁻¹) * (P * sEquiv hN ⟨0, by omega⟩ * P⁻¹) *
          (P * sEquiv hN ⟨1, by omega⟩ * P⁻¹) := by group

/-- Coxeter relation $(s_i s_{i+1})^3 = 1$ for all $i \in \mathbb{Z}/(2N+1)\mathbb{Z}$. -/
theorem sMod_mul_add_one_cubed (hN : 1 ≤ N) (i : ZMod (2 * N + 1)) :
    (sMod (K := K) hN i * sMod hN (i + 1)) ^ 3 = 1 := by
  have hb := sMod_braid_add_one (K := K) hN i
  calc (sMod (K := K) hN i * sMod hN (i + 1)) ^ 3
      = (sMod hN i * sMod hN (i + 1) * sMod hN i) *
          (sMod hN (i + 1) * sMod hN i * sMod hN (i + 1)) := by simp [pow_succ, mul_assoc]
    _ = (sMod hN (i + 1) * sMod hN i * sMod hN (i + 1)) *
          (sMod hN (i + 1) * sMod hN i * sMod hN (i + 1)) := by rw [hb]
    _ = sMod hN (i + 1) * (sMod hN i * (sMod hN (i + 1) * sMod hN (i + 1)) * sMod hN i) *
          sMod hN (i + 1) := by group
    _ = 1 := by simp [sMod_mul_self]

/-- Coxeter relation $(s_i s_{i-1})^3 = 1$ for all $i \in \mathbb{Z}/(2N+1)\mathbb{Z}$. -/
theorem sMod_mul_sub_one_cubed (hN : 1 ≤ N) (i : ZMod (2 * N + 1)) :
    (sMod (K := K) hN i * sMod hN (i - 1)) ^ 3 = 1 := by
  have h := sMod_mul_add_one_cubed (K := K) hN (i - 1)
  rw [sub_add_cancel] at h
  have hinv : sMod (K := K) hN i * sMod hN (i - 1) = (sMod hN (i - 1) * sMod hN i)⁻¹ := by
    rw [mul_inv_rev, sMod_inv, sMod_inv]
  rw [hinv, inv_pow, h, inv_one]

private theorem sEquiv_zero_commute_of_ge_two (hN : 1 ≤ N) (m : Fin (2 * N)) (hm : 2 ≤ m.1) :
    sEquiv (K := K) hN ⟨0, by omega⟩ * sEquiv hN m =
      sEquiv hN m * sEquiv hN ⟨0, by omega⟩ := by
  set s1 := sEquiv (K := K) hN ⟨0, by omega⟩
  set sm := sEquiv (K := K) hN m
  have hm0 : m.1 ≠ 0 := by omega
  have hm_ne0 : m ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hm_ne1 : m ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have h10 : (⟨1, by omega⟩ : Fin (2 * N)) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hs1_am : s1 (varA K N m) = varA K N m := by
    rw [sEquiv_varA]; simp [hm_ne0, show ¬ 0 + 1 = m.1 by omega]
  have hsm_a0 : sm (varA K N ⟨0, by omega⟩) = varA K N ⟨0, by omega⟩ := by
    rw [sEquiv_varA]; simp [hm_ne0.symm, show ¬ 0 + 1 = m.1 by omega]
  refine algEquiv_ext_coords (fun j ↦ ?_) ?_ ?_ ?_ (fun j ↦ ?_)
  · change s1 (sm (varA K N j)) = sm (s1 (varA K N j))
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
      rw [hj_eq, hsm_a0]; simp [s1, hsm_a0]
    · by_cases hj1 : j.1 = 1
      · have hj_eq : j = ⟨1, by omega⟩ := by ext; exact hj1
        rw [hj_eq]
        have hs1_a1 : s1 (varA K N ⟨1, by omega⟩) =
            varA K N ⟨0, by omega⟩ * varA K N ⟨1, by omega⟩ := by
          rw [sEquiv_varA]; simp [h10]
        rw [hs1_a1, map_mul, hsm_a0]
        by_cases hm2 : m.1 = 2
        · have hsm_a1 : sm (varA K N ⟨1, by omega⟩) =
              varA K N m * varA K N ⟨1, by omega⟩ := by rw [sEquiv_varA]; simp [hm_ne1.symm, hm2]
          rw [hsm_a1, map_mul, hs1_am, hs1_a1]; ring
        · have hsm_a1 : sm (varA K N ⟨1, by omega⟩) = varA K N ⟨1, by omega⟩ := by
            rw [sEquiv_varA]; simp [hm_ne1.symm, hm0, show ¬ 1 + 1 = m.1 by omega]
          rw [hsm_a1, hs1_a1]
      · have hs1_aj : s1 (varA K N j) = varA K N j := by
          rw [sEquiv_varA]
          simp [show j ≠ ⟨0, by omega⟩ from fun h ↦ hj0 (congrArg Fin.val h),
            show ¬ 0 + 1 = j.1 by omega]
        rw [hs1_aj, sEquiv_varA]
        by_cases hjm : j = m
        · subst hjm; simp [hs1_am]
        · by_cases hadj : j.1 + 1 = m.1 ∨ m.1 + 1 = j.1
          · simp [hjm, hadj, map_mul, hs1_am, hs1_aj]
          · simp [hjm, hadj, hs1_aj]
  · simp [s1, sm, AlgEquiv.mul_apply]
  · simp [s1, sm, AlgEquiv.mul_apply]
  · simp [s1, sm, AlgEquiv.mul_apply]
  · change s1 (sm (varF K N j)) = sm (s1 (varF K N j))
    have hs1_fm : s1 (varF K N m) = varF K N m := by
      rw [sEquiv_varF]; simp [show ¬ 0 + 1 = m.1 by omega]
    have hsm_f0 : sm (varF K N ⟨0, by omega⟩) = varF K N ⟨0, by omega⟩ := by
      rw [sEquiv_varF]; simp [show ¬ 0 + 1 = m.1 by omega]
    have hs1_R : s1 (sRatio m) = sRatio m := by simp [sRatio, hs1_am, hs1_fm, s1]
    have hsm_R0 : sm (sRatio ⟨0, by omega⟩) = sRatio ⟨0, by omega⟩ := by
      simp [sRatio, hsm_a0, hsm_f0, sm]
    by_cases hj1 : j.1 = 1
    · have hj_eq : j = ⟨1, by omega⟩ := by ext; exact hj1
      rw [hj_eq]
      have hs1_f1 : s1 (varF K N ⟨1, by omega⟩) =
          varF K N ⟨1, by omega⟩ * (sRatio ⟨0, by omega⟩)⁻¹ := by
        rw [sEquiv_varF]; simp [sRatio, inv_div]; ring
      rw [hs1_f1, map_mul, map_inv₀, hsm_R0]
      by_cases hm2 : m.1 = 2
      · have hsm_f1 : sm (varF K N ⟨1, by omega⟩) = varF K N ⟨1, by omega⟩ * sRatio m := by
          rw [sEquiv_varF]; simp [hm2, sRatio]; ring
        rw [hsm_f1, map_mul, hs1_R, hs1_f1]; ring
      · have hsm_f1 : sm (varF K N ⟨1, by omega⟩) = varF K N ⟨1, by omega⟩ := by
          rw [sEquiv_varF]; simp [hm0, show ¬ 1 + 1 = m.1 by omega]
        rw [hsm_f1, hs1_f1]
    · have hs1_fj : s1 (varF K N j) = varF K N j := by
        rw [sEquiv_varF]; simp [show ¬ 0 + 1 = j.1 by omega]
      rw [hs1_fj, sEquiv_varF]
      by_cases h1 : j.1 + 1 = m.1
      · have : varF K N j * (varLambda K N m.1 ^ 2 - varA K N m ^ (2 * N + 1) * varF K N m) /
            (varA K N m ^ (2 * N + 1) * varLambda K N m.1 ^ 2 - varF K N m) =
            varF K N j * sRatio m := by simp [sRatio]; ring
        simp only [h1, ↓reduceIte, this, map_mul, hs1_fj, hs1_R]
      · by_cases h2 : m.1 + 1 = j.1
        · have : varF K N j * (varA K N m ^ (2 * N + 1) * varLambda K N m.1 ^ 2 - varF K N m) /
              (varLambda K N m.1 ^ 2 - varA K N m ^ (2 * N + 1) * varF K N m) =
              varF K N j * (sRatio m)⁻¹ := by simp [sRatio, inv_div]; ring
          simp only [h1, h2, ↓reduceIte, this, map_mul, map_inv₀, hs1_fj, hs1_R]
        · simp [h1, h2, hs1_fj]

/-- Non-adjacent reflections `sMod hN i` and `sMod hN j` commute. -/
theorem sMod_commute_of_nonadj (hN : 1 ≤ N) {i j : ZMod (2 * N + 1)}
    (hij : j ≠ i) (hi1 : j ≠ i + 1) (him1 : j ≠ i - 1) :
    Commute (sMod (K := K) hN i) (sMod hN j) := by
  have : Fact (1 < 2 * N + 1) := ⟨by omega⟩
  rw [commute_iff_eq]
  set r := (i - 1).val
  set d : ZMod (2 * N + 1) := j - i + 1
  have hi_eq : (1 : ZMod (2 * N + 1)) + r = i := by rw [ZMod.natCast_zmod_val]; ring
  have hj_eq : d + r = j := by rw [ZMod.natCast_zmod_val]; dsimp [d]; ring
  have hd_ne0 : d ≠ 0 := fun h0 ↦ him1 (by dsimp [d] at h0; linear_combination h0)
  have hd_ne1 : d ≠ 1 := fun h1 ↦ hij (by dsimp [d] at h1; linear_combination h1)
  have hd_ne2 : d ≠ 2 := fun h2 ↦ hi1 (by dsimp [d] at h2; linear_combination h2)
  have hd_val : 3 ≤ d.val := by
    have hv0 : d.val ≠ 0 := fun h ↦ hd_ne0 (by rw [← ZMod.natCast_zmod_val d, h, Nat.cast_zero])
    have hv1 : d.val ≠ 1 := fun h ↦ hd_ne1 (by rw [← ZMod.natCast_zmod_val d, h, Nat.cast_one])
    have hv2 : d.val ≠ 2 := fun h ↦ hd_ne2 (by rw [← ZMod.natCast_zmod_val d, h]; push_cast; rfl)
    omega
  set m : Fin (2 * N) := ⟨d.val - 1, by have := d.val_lt; omega⟩
  have hsd : sMod (K := K) hN d = sEquiv hN m := by
    have hd_cast : d = ((m.1 + 1 : ℕ) : ZMod (2 * N + 1)) := by
      rw [show m.1 + 1 = d.val by dsimp [m]; omega, ZMod.natCast_zmod_val]
    rw [hd_cast, sMod_succ_nat]
  rw [← hi_eq, ← hj_eq, ← conj_piEquiv_pow_sMod hN 1 r, ← conj_piEquiv_pow_sMod hN d r,
    sMod_one, hsd]
  set P := piEquiv (K := K) hN ^ r
  calc (P * sEquiv hN ⟨0, by omega⟩ * P⁻¹) * (P * sEquiv hN m * P⁻¹)
      = P * (sEquiv hN ⟨0, by omega⟩ * sEquiv hN m) * P⁻¹ := by group
    _ = P * (sEquiv hN m * sEquiv hN ⟨0, by omega⟩) * P⁻¹ := by
          rw [sEquiv_zero_commute_of_ge_two hN m (by dsimp [m]; omega)]
    _ = (P * sEquiv hN m * P⁻¹) * (P * sEquiv hN ⟨0, by omega⟩ * P⁻¹) := by group

/-- Coxeter relation $(s_i s_j)^2 = 1$ for distinct non-adjacent
$i, j \in \mathbb{Z}/(2N+1)\mathbb{Z}$. -/
theorem sMod_mul_sq_of_nonadj (hN : 1 ≤ N) {i j : ZMod (2 * N + 1)}
    (hij : j ≠ i) (hi1 : j ≠ i + 1) (him1 : j ≠ i - 1) :
    (sMod (K := K) hN i * sMod hN j) ^ 2 = 1 := by
  rw [(sMod_commute_of_nonadj hN hij hi1 him1).mul_pow, sMod_sq, sMod_sq, mul_one]

end CoxeterAndConjugationRelations

end Papers.arxiv_2312_16431
