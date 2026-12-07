module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1
public import Papers.arxiv_2312_16431.WeylRelationsA2NA1

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Dihedral and Cross-Generator Relations in $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$

Formalizes the dihedral relation $\pi w_1 = w_1 \pi^{-1}$, the reflection-conjugation law
$w_1 s_k = s_{-k} w_1$, infinite order of $\pi$ and $w_0 w_1$, involution identities for $r$ and
$w_0$, and the remaining cross-generator relations among $\{s_k, w_0, w_1, r\}$ for Nobutaka
Nakazono, *"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation
with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `piEquiv_mul_w1Equiv`, `w1Equiv_mul_sMod`: dihedral relation $\pi w_1 = w_1 \pi^{-1}$ and
  conjugation $w_1 s_k = s_{-k} w_1$.
- `piEquiv_pow_varB`, `piEquiv_zpow_varB`, `not_isOfFinOrder_piEquiv`: $\pi$-action on $b$ and
  infinite order $\pi^\infty = 1$.
- `rEquiv_mul_self`, `rEquiv_sq`, `rEquiv_inv`, `rEquiv_symm`, `w0Equiv_mul_self`, `w0Equiv_sq`,
  `w0Equiv_inv`, `w0Equiv_symm`, `w0Equiv_mul_w1Equiv`, `not_isOfFinOrder_w0_mul_w1`: involution
  and infinite-order relations for $r$ and $w_0$.
- `rEquiv_mul_sMod`, `w0Equiv_mul_sMod`, `rEquiv_mul_w0Equiv`, `rEquiv_mul_w1Equiv`: remaining
  conjugation relations in $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$.

## Source correspondence

- Section 3.1 (`\eqref{eqns:relations_si_w1_pi}`, `\eqref{eqns:fundamental_A2NA1}`):
  `piEquiv_mul_w1Equiv`, `w1Equiv_mul_sMod`, `not_isOfFinOrder_piEquiv`, `rEquiv_sq`, `w0Equiv_sq`,
  `w0Equiv_mul_w1Equiv`, `not_isOfFinOrder_w0_mul_w1`, `rEquiv_mul_sMod`, `w0Equiv_mul_sMod`,
  `rEquiv_mul_w0Equiv`, `rEquiv_mul_w1Equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section FundamentalRelations

variable {K : Type*} [Field K] {N : ℕ}

private theorem varT_eq : varT K N = RatFunc.mvX K SymVar.t := rfl
private theorem varQ_eq : varQ K N = varT K N ^ (2 * (N : ℤ) - 1) := rfl
private theorem varLambda_eq (l : ℤ) : varLambda K N l = gammaSeq (varC K N) l := rfl
private theorem varQ_eq_pow (hN : 1 ≤ N) : varQ K N = varT K N ^ (2 * N - 1) := by
  rw [varQ_eq, ← zpow_natCast]; congr 1; omega

private noncomputable def aProdVar : RatFuncN K N :=
  ∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)

private noncomputable def fOddProd : RatFuncN K N :=
  ∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩

private noncomputable def fEvenProd : RatFuncN K N :=
  ∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩

private theorem fOddProd_eq :
    fOddProd (K := K) (N := N) = ∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩ := by rfl

private theorem fEvenProd_eq :
    fEvenProd (K := K) (N := N) = ∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩ := by rfl

private theorem aProdVar_ne_zero : aProdVar (K := K) (N := N) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (varA_ne_zero _)

private theorem fOddProd_ne_zero : fOddProd (K := K) (N := N) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varF_ne_zero _

private theorem piEquiv_varF_last_eq (hN : 1 ≤ N) :
    piEquiv (K := K) hN (varF K N ⟨2 * N - 1, by omega⟩) =
      -(varC K N ^ 4 * aProdVar * fEvenProd +
          varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3) /
        (aProdVar * fOddProd) := by
  rw [piEquiv_varF]
  simp [show ¬ 2 * N - 1 + 1 < 2 * N by omega, aProdVar, fOddProd, fEvenProd]

/-- Dihedral relation $\pi w_1 = w_1 \pi^{-1}$. -/
theorem piEquiv_mul_w1Equiv (hN : 1 ≤ N) :
    piEquiv (K := K) hN * w1Equiv hN = w1Equiv hN * (piEquiv hN)⁻¹ := by
  refine algEquiv_ext_coords (fun j ↦ ?_) ?_ ?_ ?_ (fun j ↦ ?_)
  · change piEquiv hN (w1Equiv hN (varA K N j)) = w1Equiv hN ((piEquiv hN).symm (varA K N j))
    rw [← varAExt_succ_nat j, w1Equiv_varAExt, map_inv₀, piEquiv_varAExt, piEquiv_symm_varAExt,
      w1Equiv_varAExt, show -(j.1 + 1 : ℤ) + 1 = -((j.1 + 1 : ℤ) - 1) by ring]
  · change piEquiv hN (w1Equiv hN (varB K N)) = w1Equiv hN ((piEquiv hN).symm (varB K N))
    have hQ : varQ K N ≠ 0 := varQ_ne_zero
    simp only [w1Equiv_varB, map_mul, map_pow, map_inv₀, piEquiv_varQ, piEquiv_varB,
      piEquiv_symm_varB, w1Equiv_varQ, inv_inv]
    field_simp [hQ]
  · simp [AlgEquiv.mul_apply]
  · simp [AlgEquiv.mul_apply]
  · change piEquiv hN (w1Equiv hN (varF K N j)) = w1Equiv hN ((piEquiv hN).symm (varF K N j))
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := by ext; exact hj0
      rw [hj_eq]
      have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin (2 * N)) = ⟨2 * N - 1, by omega⟩ := by
        ext; simp [Fin.rev]
      have hwO : w1Equiv (K := K) hN fOddProd = fEvenProd := by
        rw [fOddProd, map_prod, fEvenProd, ← Equiv.prod_comp (Fin.revPerm (n := N))]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        rw [w1Equiv_varF]; congr 1; ext; simp [Fin.revPerm, Fin.rev]; omega
      have hwE : w1Equiv (K := K) hN fEvenProd = fOddProd := by
        apply (w1Equiv (K := K) hN).injective
        rw [← AlgEquiv.mul_apply, w1Equiv_mul_self, AlgEquiv.one_apply, hwO]
      have hwPA : w1Equiv (K := K) hN (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) =
          aProdVar⁻¹ := by
        rw [map_prod, aProdVar, ← Finset.prod_inv_distrib,
          ← Equiv.prod_comp (Fin.revPerm (n := 2 * N)) (fun k ↦ (varA K N k ^ (2 * N - k.1))⁻¹)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [map_pow, w1Equiv_varA, inv_pow]; congr 2; dsimp [Fin.revPerm, Fin.rev]; omega
      rw [w1Equiv_varF, hrev0, piEquiv_varF_last_eq hN, piEquiv_symm_varF]
      simp only [↓reduceIte, ← fOddProd_eq, ← fEvenProd_eq]
      simp only [map_div₀, map_neg, map_add, map_mul, map_pow, hwO, hwE, hwPA,
        w1Equiv_varB, w1Equiv_varC, varQ_eq_pow hN, ← pow_mul]
      have hc : varC K N ≠ 0 := varC_ne_zero
      have hA := aProdVar_ne_zero (K := K) (N := N)
      have hO := fOddProd_ne_zero (K := K) (N := N)
      field_simp [hc, hA, hO]
    · have hrev : (Fin.rev j).1 + 1 < 2 * N := by simp [Fin.rev]; omega
      rw [w1Equiv_varF, piEquiv_symm_varF]
      simp only [hj0, ↓reduceIte, w1Equiv_varF, piEquiv_varF, hrev, ↓reduceDIte]
      exact congrArg (varF K N) (Fin.ext (by simp [Fin.rev]; omega))

private theorem w1Equiv_mul_sEquiv_zero (hN : 1 ≤ N) :
    w1Equiv (K := K) hN * sEquiv hN ⟨0, by omega⟩ =
      sEquiv hN ⟨2 * N - 1, by omega⟩ * w1Equiv hN := by
  refine algEquiv_ext_coords (fun j ↦ ?_) ?_ ?_ ?_ (fun j ↦ ?_)
  · change w1Equiv hN (sEquiv hN ⟨0, by omega⟩ (varA K N j)) =
      sEquiv hN ⟨2 * N - 1, by omega⟩ (w1Equiv hN (varA K N j))
    rw [← varAExt_succ_nat j, sEquiv_varAExt, w1Equiv_varAExt, map_inv₀, sEquiv_varAExt]
    simp only [Nat.zero_add, Nat.cast_one]
    have hm1 : ((2 * N - 1 + 1 : ℕ) : ZMod (2 * N + 1)) = -1 := by
      have hs : ((2 * N + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := ZMod.natCast_self (2 * N + 1)
      rw [show 2 * N - 1 + 1 = 2 * N by omega]
      rw [Nat.cast_add, Nat.cast_one] at hs; linear_combination hs
    rw [hm1]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have h1 : (((j.1 : ZMod (2 * N + 1)) + 1) = 1) ↔
        (-((j.1 : ZMod (2 * N + 1)) + 1) = -1) :=
      ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
    have h2 : (((j.1 : ZMod (2 * N + 1)) + 1) = 1 + 1 ∨
          ((j.1 : ZMod (2 * N + 1)) + 1) = 1 - 1) ↔
        (-((j.1 : ZMod (2 * N + 1)) + 1) = -1 + 1 ∨
          -((j.1 : ZMod (2 * N + 1)) + 1) = -1 - 1) :=
      ⟨fun h ↦ h.elim (fun h ↦ Or.inr (by linear_combination -h))
          (fun h ↦ Or.inl (by linear_combination -h)),
        fun h ↦ h.elim (fun h ↦ Or.inr (by linear_combination -h))
          (fun h ↦ Or.inl (by linear_combination -h))⟩
    have hwA0 : w1Equiv (K := K) hN (varA K N ⟨0, by omega⟩) =
        (varA K N ⟨2 * N - 1, by omega⟩)⁻¹ := by
      rw [w1Equiv_varA]; congr 2
    simp only [h1, h2]
    split_ifs
    · simp [hwA0]
    · simp only [map_mul, hwA0, w1Equiv_varAExt, mul_inv]
    · simp only [w1Equiv_varAExt]
  · simp [AlgEquiv.mul_apply]
  · simp [AlgEquiv.mul_apply]
  · simp [AlgEquiv.mul_apply]
  · change w1Equiv hN (sEquiv hN ⟨0, by omega⟩ (varF K N j)) =
      sEquiv hN ⟨2 * N - 1, by omega⟩ (w1Equiv hN (varF K N j))
    rw [sEquiv_varF, w1Equiv_varF, sEquiv_varF]
    have hfalse1 : ¬ (j.1 + 1 = 0) := by omega
    have hfalse2 : ¬ (2 * N - 1 + 1 = (Fin.rev j).1) := by simp [Fin.rev]; omega
    have hcond : (Fin.rev j).1 + 1 = 2 * N - 1 ↔ 0 + 1 = j.1 := by simp [Fin.rev]; omega
    simp only [hfalse1, hfalse2, hcond, ↓reduceIte]
    by_cases hj1 : 0 + 1 = j.1
    · have hlam0 : varLambda K N (0 : ℕ) = varC K N := by
        rw [varLambda_eq]; exact gammaSeq_even Even.zero
      have hlamN : varLambda K N (2 * N - 1 : ℕ) = (varC K N)⁻¹ := by
        rw [varLambda_eq]; exact gammaSeq_odd (by
          rw [show ((2 * N - 1 : ℕ) : ℤ) = 2 * ((N : ℤ) - 1) + 1 by omega]
          exact Int.not_even_two_mul_add_one _)
      have hwA0 : w1Equiv (K := K) hN (varA K N ⟨0, by omega⟩) =
          (varA K N ⟨2 * N - 1, by omega⟩)⁻¹ := by
        rw [w1Equiv_varA]; congr 2
      have hwf0 : w1Equiv (K := K) hN (varF K N ⟨0, by omega⟩) =
          varF K N ⟨2 * N - 1, by omega⟩ := by
        rw [w1Equiv_varF]; congr 1
      simp only [hj1, ↓reduceIte, hlam0, hlamN, map_div₀, map_mul, map_sub, map_pow,
        hwA0, w1Equiv_varC, hwf0, w1Equiv_varF, inv_pow]
      have hAp : varA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N + 1) ≠ 0 :=
        pow_ne_zero _ (varA_ne_zero _)
      have hD : varA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N + 1) * (varC K N)⁻¹ ^ 2 -
          varF K N ⟨2 * N - 1, by omega⟩ ≠ 0 := by
        simpa [hlamN] using sFactor2_ne_zero (K := K) (N := N) ⟨2 * N - 1, by omega⟩
      field_simp [hAp, hD]
    · simp only [hj1, ↓reduceIte, w1Equiv_varF]

/-- Conjugation relation $w_1 s_k = s_{-k} w_1$ ($s_{2N-k+1} w_1$) for all
$k \in \mathbb{Z}/(2N+1)\mathbb{Z}$. -/
theorem w1Equiv_mul_sMod (hN : 1 ≤ N) (k : ZMod (2 * N + 1)) :
    w1Equiv (K := K) hN * sMod hN k = sMod hN (-k) * w1Equiv hN := by
  have hstep : ∀ x : ZMod (2 * N + 1),
      w1Equiv (K := K) hN * sMod hN x = sMod hN (-x) * w1Equiv hN →
      w1Equiv (K := K) hN * sMod hN (x + 1) = sMod hN (-(x + 1)) * w1Equiv hN := fun x hx ↦ by
    have hs1 : sMod (K := K) hN (x + 1) = piEquiv hN * sMod hN x * (piEquiv hN)⁻¹ := by
      simpa using (conj_piEquiv_pow_sMod (K := K) hN x 1).symm
    have hs2 : (piEquiv (K := K) hN)⁻¹ * sMod hN (-x) * piEquiv hN = sMod hN (-(x + 1)) := by
      have hp := piEquiv_mul_sMod (K := K) hN (-(x + 1))
      rw [show -(x + 1) + 1 = -x by ring] at hp
      calc (piEquiv (K := K) hN)⁻¹ * sMod hN (-x) * piEquiv hN
          = (piEquiv hN)⁻¹ * (sMod hN (-x) * piEquiv hN) := by rw [mul_assoc]
        _ = (piEquiv hN)⁻¹ * (piEquiv hN * sMod hN (-(x + 1))) := by rw [← hp]
        _ = sMod hN (-(x + 1)) := inv_mul_cancel_left _ _
    have hwpi : w1Equiv (K := K) hN * piEquiv hN = (piEquiv hN)⁻¹ * w1Equiv hN := by
      have hp := piEquiv_mul_w1Equiv (K := K) hN
      calc w1Equiv (K := K) hN * piEquiv hN
          = (piEquiv hN)⁻¹ * ((piEquiv hN * w1Equiv hN) * piEquiv hN) := by group
        _ = (piEquiv hN)⁻¹ * (w1Equiv hN * (piEquiv hN)⁻¹ * piEquiv hN) := by rw [hp]
        _ = (piEquiv hN)⁻¹ * w1Equiv hN := by group
    calc w1Equiv (K := K) hN * sMod hN (x + 1)
        = (w1Equiv hN * piEquiv hN) * sMod hN x * (piEquiv hN)⁻¹ := by rw [hs1]; group
      _ = (piEquiv hN)⁻¹ * (w1Equiv hN * sMod hN x) * (piEquiv hN)⁻¹ := by rw [hwpi]; group
      _ = (piEquiv hN)⁻¹ * sMod hN (-x) * (w1Equiv hN * (piEquiv hN)⁻¹) := by rw [hx]; group
      _ = ((piEquiv hN)⁻¹ * sMod hN (-x) * piEquiv hN) * w1Equiv hN := by
            rw [← piEquiv_mul_w1Equiv hN]; group
      _ = sMod hN (-(x + 1)) * w1Equiv hN := by rw [hs2]
  have hbase : w1Equiv (K := K) hN * sMod hN 1 = sMod hN (-1) * w1Equiv hN := by
    have hm1 : (-1 : ZMod (2 * N + 1)) = ((2 * N - 1 + 1 : ℕ) : ZMod (2 * N + 1)) := by
      have hs : ((2 * N + 1 : ℕ) : ZMod (2 * N + 1)) = 0 := ZMod.natCast_self (2 * N + 1)
      rw [show 2 * N - 1 + 1 = 2 * N by omega]
      rw [Nat.cast_add, Nat.cast_one] at hs; linear_combination -hs
    rw [sMod_one, hm1, sMod_succ_nat hN ⟨2 * N - 1, by omega⟩]
    exact w1Equiv_mul_sEquiv_zero hN
  have hind : ∀ m : ℕ,
      w1Equiv (K := K) hN * sMod hN (1 + m) = sMod hN (-(1 + m)) * w1Equiv hN := by
    intro m; induction m with
    | zero => simpa using hbase
    | succ m ih =>
      simpa [Nat.cast_add, Nat.cast_one, ← add_assoc] using hstep (1 + m) ih
  have hk_eq : 1 + ((k - 1).val : ZMod (2 * N + 1)) = k := by
    rw [ZMod.natCast_zmod_val]; ring
  simpa [hk_eq] using hind (k - 1).val

private theorem varT_zpow_eq_one_iff {m : ℤ} : varT K N ^ m = 1 ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  have hnot_pos : ∀ d : ℕ, 0 < d → varT K N ^ d ≠ 1 := fun d hd h1 ↦ by
    have hinj := IsFractionRing.injective (MvPolynomial (SymVar N) K) (RatFuncN K N)
    have hpoly : (MvPolynomial.X SymVar.t : MvPolynomial (SymVar N) K) ^ d = 1 :=
      hinj (by simpa [varT_eq, RatFunc.mvX_def] using h1)
    have hev := congrArg (MvPolynomial.eval (fun _ : SymVar N ↦ (0 : K))) hpoly
    simp [zero_pow (by omega : d ≠ 0)] at hev
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exfalso
    have hd : 0 < (-m).toNat := by omega
    have hpow : varT K N ^ (-m).toNat = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, inv_one]
    exact hnot_pos (-m).toNat hd hpow
  · rfl
  · exfalso
    have hd : 0 < m.toNat := by omega
    have hpow : varT K N ^ m.toNat = 1 := by
      rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact hnot_pos m.toNat hd hpow

private theorem varQ_zpow_eq_one_iff (_hN : 1 ≤ N) {m : ℤ} :
    varQ K N ^ m = 1 ↔ m = 0 := by
  rw [varQ_eq, ← zpow_mul, varT_zpow_eq_one_iff, mul_eq_zero]
  refine ⟨fun h ↦ h.resolve_left (by omega), fun h ↦ Or.inr h⟩

/-- Coordinate action of `piEquiv hN ^ m` ($m \in \mathbb{N}$) on `varB`. -/
theorem piEquiv_pow_varB (hN : 1 ≤ N) (m : ℕ) :
    (piEquiv (K := K) hN ^ m) (varB K N) = varQ K N ^ m * varB K N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, piEquiv_varQ, piEquiv_varB, pow_succ]
    ring

/-- Coordinate action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `varB`. -/
@[simp]
theorem piEquiv_zpow_varB (hN : 1 ≤ N) (k : ℤ) :
    (piEquiv (K := K) hN ^ k) (varB K N) = varQ K N ^ k * varB K N := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, AlgEquiv.mul_apply, piEquiv_varB, map_mul,
      show (piEquiv (K := K) hN ^ (m : ℤ)) (varQ K N) = varQ K N by
        rw [zpow_natCast]; clear ih; induction m with
        | zero => simp
        | succ r ihr => rw [pow_succ', AlgEquiv.mul_apply, ihr, piEquiv_varQ],
      ih, zpow_add_one₀ varQ_ne_zero]
    ring
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
    change (piEquiv hN ^ (-(m : ℤ))) ((piEquiv hN).symm (varB K N)) = _
    have hq : (piEquiv (K := K) hN ^ (-(m : ℤ))) (varQ K N) = varQ K N := by
      have hqm : (piEquiv (K := K) hN ^ m) (varQ K N) = varQ K N := by
        clear ih; induction m with
        | zero => simp
        | succ r ihr => rw [pow_succ', AlgEquiv.mul_apply, ihr, piEquiv_varQ]
      rw [zpow_neg]
      apply (piEquiv (K := K) hN ^ (m : ℤ)).injective
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, zpow_natCast, hqm]
    rw [piEquiv_symm_varB, map_mul, map_inv₀, hq, ih, zpow_add₀ varQ_ne_zero, zpow_neg_one]
    ring

/-- The diagram automorphism $\pi$ has infinite order (`\pi^\infty = 1`). -/
theorem not_isOfFinOrder_piEquiv (hN : 1 ≤ N) : ¬ IsOfFinOrder (piEquiv (K := K) hN) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm_pos, hm_eq⟩
  have hb := congrArg (fun φ ↦ φ (varB K N)) hm_eq
  rw [AlgEquiv.one_apply, piEquiv_pow_varB hN m] at hb
  have hq1 : varQ K N ^ (m : ℤ) = 1 := by
    rw [zpow_natCast]
    exact mul_right_cancel₀ varB_ne_zero (hb.trans (one_mul _).symm)
  have hm0 := (varQ_zpow_eq_one_iff (K := K) hN).mp hq1
  omega

/-- `rEquiv` is an involution under multiplication. -/
@[simp]
theorem rEquiv_mul_self (hN : 1 ≤ N) : rEquiv (K := K) hN * rEquiv hN = 1 := by
  calc rEquiv (K := K) hN * rEquiv hN
      = (piEquiv hN * w1Equiv hN) * piEquiv hN * w1Equiv hN := by simp [rEquiv_def, mul_assoc]
    _ = (w1Equiv hN * (piEquiv hN)⁻¹) * piEquiv hN * w1Equiv hN := by rw [piEquiv_mul_w1Equiv]
    _ = w1Equiv hN * w1Equiv hN := by group
    _ = 1 := w1Equiv_mul_self hN

/-- `rEquiv` squares to $1$. -/
@[simp]
theorem rEquiv_sq (hN : 1 ≤ N) : rEquiv (K := K) hN ^ 2 = 1 := by
  rw [sq, rEquiv_mul_self]

/-- Inverse of `rEquiv` equals itself. -/
@[simp]
theorem rEquiv_inv (hN : 1 ≤ N) : (rEquiv (K := K) hN)⁻¹ = rEquiv hN :=
  inv_eq_iff_mul_eq_one.mpr (rEquiv_mul_self hN)

/-- `rEquiv` is self-inverse as an `AlgEquiv`. -/
@[simp]
theorem rEquiv_symm (hN : 1 ≤ N) : (rEquiv (K := K) hN).symm = rEquiv hN :=
  rEquiv_inv hN

/-- `w0Equiv` is an involution under multiplication. -/
@[simp]
theorem w0Equiv_mul_self (hN : 1 ≤ N) : w0Equiv (K := K) hN * w0Equiv hN = 1 := by
  have hr : w0Equiv (K := K) hN = piEquiv hN * rEquiv hN := by
    simp [w0Equiv_def, rEquiv_def, sq, mul_assoc]
  have hpr : piEquiv (K := K) hN * rEquiv hN = rEquiv hN * (piEquiv hN)⁻¹ := by
    calc piEquiv (K := K) hN * rEquiv hN
        = (piEquiv hN * piEquiv hN) * w1Equiv hN := by simp [rEquiv_def, mul_assoc]
      _ = piEquiv hN * (w1Equiv hN * (piEquiv hN)⁻¹) := by
            rw [mul_assoc, piEquiv_mul_w1Equiv]
      _ = rEquiv hN * (piEquiv hN)⁻¹ := by simp [rEquiv_def, mul_assoc]
  calc w0Equiv (K := K) hN * w0Equiv hN
      = (piEquiv hN * rEquiv hN) * (piEquiv hN * rEquiv hN) := by rw [hr]
    _ = (rEquiv hN * (piEquiv hN)⁻¹) * (piEquiv hN * rEquiv hN) := by rw [hpr]
    _ = rEquiv hN * rEquiv hN := by group
    _ = 1 := rEquiv_mul_self hN

/-- `w0Equiv` squares to $1$. -/
@[simp]
theorem w0Equiv_sq (hN : 1 ≤ N) : w0Equiv (K := K) hN ^ 2 = 1 := by
  rw [sq, w0Equiv_mul_self]

/-- Inverse of `w0Equiv` equals itself. -/
@[simp]
theorem w0Equiv_inv (hN : 1 ≤ N) : (w0Equiv (K := K) hN)⁻¹ = w0Equiv hN :=
  inv_eq_iff_mul_eq_one.mpr (w0Equiv_mul_self hN)

/-- `w0Equiv` is self-inverse as an `AlgEquiv`. -/
@[simp]
theorem w0Equiv_symm (hN : 1 ≤ N) : (w0Equiv (K := K) hN).symm = w0Equiv hN :=
  w0Equiv_inv hN

/-- Product identity $w_0 w_1 = \pi^2$. -/
theorem w0Equiv_mul_w1Equiv (hN : 1 ≤ N) :
    w0Equiv (K := K) hN * w1Equiv hN = piEquiv hN ^ 2 := by
  rw [w0Equiv_def, mul_assoc, w1Equiv_mul_self, mul_one]

/-- The product $w_0 w_1$ has infinite order (`(w_0 w_1)^\infty = 1`). -/
theorem not_isOfFinOrder_w0_mul_w1 (hN : 1 ≤ N) :
    ¬ IsOfFinOrder (w0Equiv (K := K) hN * w1Equiv hN) := by
  rw [w0Equiv_mul_w1Equiv, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨m, hm_pos, hm_eq⟩
  rw [← pow_mul] at hm_eq
  exact not_isOfFinOrder_piEquiv (K := K) hN
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * m, by omega, hm_eq⟩)

/-- Conjugation relation $r s_i = s_{1-i} r$ ($s_{2N-i+2} r$) for all
$i \in \mathbb{Z}/(2N+1)\mathbb{Z}$. -/
theorem rEquiv_mul_sMod (hN : 1 ≤ N) (i : ZMod (2 * N + 1)) :
    rEquiv (K := K) hN * sMod hN i = sMod hN (1 - i) * rEquiv hN := by
  calc rEquiv (K := K) hN * sMod hN i
      = piEquiv hN * (w1Equiv hN * sMod hN i) := by simp [rEquiv_def, mul_assoc]
    _ = (piEquiv hN * sMod hN (-i)) * w1Equiv hN := by rw [w1Equiv_mul_sMod, mul_assoc]
    _ = sMod hN (-i + 1) * (piEquiv hN * w1Equiv hN) := by rw [piEquiv_mul_sMod, mul_assoc]
    _ = sMod hN (1 - i) * rEquiv hN := by rw [rEquiv_def, show -i + 1 = 1 - i by ring]

/-- Conjugation relation $w_0 s_i = s_{2-i} w_0$ ($s_{2N-i+3} w_0$) for all
$i \in \mathbb{Z}/(2N+1)\mathbb{Z}$. -/
theorem w0Equiv_mul_sMod (hN : 1 ≤ N) (i : ZMod (2 * N + 1)) :
    w0Equiv (K := K) hN * sMod hN i = sMod hN (2 - i) * w0Equiv hN := by
  have hr : w0Equiv (K := K) hN = piEquiv hN * rEquiv hN := by
    simp [w0Equiv_def, rEquiv_def, sq, mul_assoc]
  calc w0Equiv (K := K) hN * sMod hN i
      = piEquiv hN * (rEquiv hN * sMod hN i) := by rw [hr, mul_assoc]
    _ = (piEquiv hN * sMod hN (1 - i)) * rEquiv hN := by rw [rEquiv_mul_sMod, mul_assoc]
    _ = sMod hN (1 - i + 1) * (piEquiv hN * rEquiv hN) := by rw [piEquiv_mul_sMod, mul_assoc]
    _ = sMod hN (2 - i) * w0Equiv hN := by rw [← hr, show 1 - i + 1 = 2 - i by ring]

/-- Conjugation relation $r w_0 = w_1 r$. -/
theorem rEquiv_mul_w0Equiv (hN : 1 ≤ N) :
    rEquiv (K := K) hN * w0Equiv hN = w1Equiv hN * rEquiv hN := by
  calc rEquiv (K := K) hN * w0Equiv hN
      = piEquiv hN * (w1Equiv hN * piEquiv hN) * piEquiv hN * w1Equiv hN := by
          simp [rEquiv_def, w0Equiv_def, sq, mul_assoc]
    _ = piEquiv hN * ((piEquiv hN)⁻¹ * w1Equiv hN) * piEquiv hN * w1Equiv hN := by
          have hwpi : w1Equiv (K := K) hN * piEquiv hN = (piEquiv hN)⁻¹ * w1Equiv hN := by
            calc w1Equiv (K := K) hN * piEquiv hN
                = (piEquiv hN)⁻¹ * ((piEquiv hN * w1Equiv hN) * piEquiv hN) := by group
              _ = (piEquiv hN)⁻¹ * w1Equiv hN := by rw [piEquiv_mul_w1Equiv]; group
          rw [hwpi]
    _ = w1Equiv hN * rEquiv hN := by simp [rEquiv_def, mul_assoc]

/-- Conjugation relation $r w_1 = w_0 r$. -/
theorem rEquiv_mul_w1Equiv (hN : 1 ≤ N) :
    rEquiv (K := K) hN * w1Equiv hN = w0Equiv hN * rEquiv hN := by
  have h := rEquiv_mul_w0Equiv (K := K) hN
  calc rEquiv (K := K) hN * w1Equiv hN
      = rEquiv hN * w1Equiv hN * (rEquiv hN * rEquiv hN) := by rw [rEquiv_mul_self, mul_one]
    _ = rEquiv hN * (w1Equiv hN * rEquiv hN) * rEquiv hN := by group
    _ = rEquiv hN * (rEquiv hN * w0Equiv hN) * rEquiv hN := by rw [← h]
    _ = w0Equiv hN * rEquiv hN := by
          rw [← mul_assoc (rEquiv hN) (rEquiv hN), rEquiv_mul_self, one_mul]

end FundamentalRelations

end Papers.arxiv_2312_16431
