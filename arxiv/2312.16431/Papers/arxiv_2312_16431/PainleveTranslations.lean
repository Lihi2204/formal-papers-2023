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

public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.StaircaseReduction
public import Papers.arxiv_2312_16431.UniversalReduction
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1
public import Papers.arxiv_2312_16431.WeylRelationsA2NA1
public import Papers.arxiv_2312_16431.WeylReviewA2NA1

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Translation Elements and Derivation of $q\mathrm{P}^{(2N)}(A_4^{(1)})$

Constructs the translation automorphisms $T_0 = \pi^{-2N-1}$, $T_1 = \pi s_{2N}\cdots s_1$,
and $\hat{T} = T_1^{2N+1} T_0$ on `RatFuncN K N`, computes their coordinate actions on the
root/shift parameters and ratio coordinates, derives the $2N$-th order $q$-Painlev\'e system
$q\mathrm{P}^{(2N)}(A_4^{(1)})$ from the discrete-time evolution $T_0$, formalizes the
$\pi$-iteration relation yielding the reduced $q$-O$\Delta$E for $f(l)$, and summarizes Theorem
1.1 on the extended affine Weyl symmetry $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$ for Nobutaka
Nakazono, *"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e
equation with $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$
symmetry"*, `arXiv:2312.16431v3`.

## Main declarations

- `varP`, `T0Equiv`, `T1Equiv`, `THatEquiv`: the $q$-Painlev\'e shift parameter $p = q^{-2N-1}$
  and the translation automorphisms $T_0$, $T_1$, and $\hat{T}$ on `RatFuncN K N`.
- `T0Equiv_varA`, `T0Equiv_varA0`, `T0Equiv_varB`, `T0Equiv_varC`, `T0Equiv_varP`,
  `T0Equiv_varF`, `T1Equiv_varA`, `T1Equiv_varA0`, `T1Equiv_varB`, `T1Equiv_varC`,
  `THatEquiv_varA`, `THatEquiv_varA0`, `THatEquiv_varB`, `THatEquiv_varC`, `THatEquiv_varP`:
  coordinate actions of $T_0$, $T_1$, and $\hat{T}$.
- `qPA4Step_T0Equiv`, `qPA4Evolution_T0Equiv`: derivation of $q\mathrm{P}^{(2N)}(A_4^{(1)})$
  from the action of $T_0$.
- `pi_varF_ode_eq`, `piIter_redFOdeEq`, `theorem_symmetry_A2NA1`: $\pi$-iteration equation for
  $f_1$ and summary of the $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$ symmetry theorem.

## Source correspondence

- Section 1 (`\eqref{eqn:intro_dP_odd}`,
  `\eqref{eqn:intro_T}`, `\eqref{eqn:intro_hT}`): `varP`, `qPA4Step_T0Equiv`,
  `qPA4Evolution_T0Equiv`, `theorem_symmetry_A2NA1`.
- Section 3.1: `T0Equiv`, `T1Equiv`,
  `THatEquiv`, coordinate action lemmas, `pi_varF_ode_eq`, `piIter_redFOdeEq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section TranslationDefs

/-- Shift parameter $p = q^{-2N-1}$ appearing in $q\mathrm{P}^{(2N)}(A_4^{(1)})$. -/
noncomputable def varP (K : Type*) [Field K] (N : ℕ) : RatFuncN K N :=
  varQ K N ^ (-(2 * (N : ℤ) + 1))

/-- Definitional formula for `varP`. -/
theorem varP_def (K : Type*) [Field K] (N : ℕ) :
    varP K N = varQ K N ^ (-(2 * (N : ℤ) + 1)) := by rfl

/-- Nonvanishing of `varP K N` in `RatFuncN K N`. -/
@[simp]
theorem varP_ne_zero {K : Type*} [Field K] {N : ℕ} : varP K N ≠ 0 :=
  zpow_ne_zero _ varQ_ne_zero

variable {K : Type*} [Field K] {N : ℕ}

/-- Translation element $T_0 = \pi^{-2N-1}$ of $\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$ on
`RatFuncN K N`. -/
noncomputable def T0Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  piEquiv hN ^ (-(2 * (N : ℤ) + 1))

/-- Definitional formula for `T0Equiv`. -/
theorem T0Equiv_def (hN : 1 ≤ N) :
    T0Equiv (K := K) hN = piEquiv hN ^ (-(2 * (N : ℤ) + 1)) := by rfl

/-- Translation element $T_1 = \pi s_{2N} \cdots s_1$ of
$\widetilde{W}((A_{2N}\rtimes A_1)^{(1)})$ on `RatFuncN K N`. -/
noncomputable def T1Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  piEquiv hN * ((List.finRange (2 * N)).reverse.map (sEquiv hN)).prod

/-- Definitional formula for `T1Equiv`. -/
theorem T1Equiv_def (hN : 1 ≤ N) :
    T1Equiv (K := K) hN =
      piEquiv hN * ((List.finRange (2 * N)).reverse.map (sEquiv hN)).prod := by rfl

/-- Translation element $\hat{T} = T_1^{2N+1} T_0$ shifting $a_1 \mapsto p a_1$ while fixing
$b$, $c$, $p$, and $a_2, \dots, a_{2N}$. -/
noncomputable def THatEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  T1Equiv hN ^ (2 * N + 1) * T0Equiv hN

/-- Definitional formula for `THatEquiv`. -/
theorem THatEquiv_def (hN : 1 ≤ N) :
    THatEquiv (K := K) hN = T1Equiv hN ^ (2 * N + 1) * T0Equiv hN := by rfl

end TranslationDefs

section TranslationActions

variable {K : Type*} [Field K] {N : ℕ}

private theorem algEquiv_zpow_fix {F : Type*} [Field F] [Algebra K F]
    {φ : F ≃ₐ[K] F} {x : F} (hx : φ x = x) (n : ℤ) : (φ ^ n) x = x := by
  have hsymm : φ.symm x = x := (φ.symm_apply_eq).mpr hx.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hx, ih]
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
    change (φ ^ (-(m : ℤ))) (φ.symm x) = x
    rw [hsymm, ih]

private theorem algEquiv_zpow_inv {F : Type*} [Field F] [Algebra K F]
    {φ : F ≃ₐ[K] F} {x : F} (hx : φ x = x⁻¹) (n : ℤ) :
    (φ ^ n) x = if Even n then x else x⁻¹ := by
  have hsymm : φ.symm x = x⁻¹ := (φ.symm_apply_eq).mpr (by rw [map_inv₀, hx, inv_inv])
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, AlgEquiv.mul_apply, hx, map_inv₀, ih]
    have hpar : Even ((m : ℤ) + 1) ↔ ¬ Even (m : ℤ) := Int.even_add_one
    by_cases hm : Even (m : ℤ) <;> simp [hm, hpar]
  | pred m ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
    change (φ ^ (-(m : ℤ))) (φ.symm x) = _
    rw [hsymm, map_inv₀, ih]
    have hpar : Even (-(m : ℤ) + -1) ↔ ¬ Even (-(m : ℤ)) := by
      rw [Int.even_add]; simp [Int.not_even_one]
    by_cases hm : Even (-(m : ℤ)) <;> simp [hm, hpar]

private theorem algEquiv_pow_mul {F : Type*} [Field F] [Algebra K F]
    {φ : F ≃ₐ[K] F} {c x : F} (hc : φ c = c) (hx : φ x = c * x) (m : ℕ) :
    (φ ^ m) x = c ^ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, hx]
    ring

/-- Action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `varT`. -/
@[simp]
theorem piEquiv_zpow_varT (hN : 1 ≤ N) (k : ℤ) :
    (piEquiv (K := K) hN ^ k) (varT K N) = varT K N :=
  algEquiv_zpow_fix (piEquiv_varT hN) k

/-- Action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `varQ`. -/
@[simp]
theorem piEquiv_zpow_varQ (hN : 1 ≤ N) (k : ℤ) :
    (piEquiv (K := K) hN ^ k) (varQ K N) = varQ K N :=
  algEquiv_zpow_fix (piEquiv_varQ hN) k

/-- Action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `varEps`. -/
@[simp]
theorem piEquiv_zpow_varEps (hN : 1 ≤ N) (k : ℤ) :
    (piEquiv (K := K) hN ^ k) (varEps K N) = varEps K N :=
  algEquiv_zpow_fix (piEquiv_varEps hN) k

/-- Action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `varP`. -/
@[simp]
theorem piEquiv_zpow_varP (hN : 1 ≤ N) (k : ℤ) :
    (piEquiv (K := K) hN ^ k) (varP K N) = varP K N := by
  rw [varP_def, map_zpow₀, piEquiv_zpow_varQ]

/-- Action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `varC`. -/
@[simp]
theorem piEquiv_zpow_varC (hN : 1 ≤ N) (k : ℤ) :
    (piEquiv (K := K) hN ^ k) (varC K N) = if Even k then varC K N else (varC K N)⁻¹ :=
  algEquiv_zpow_inv (piEquiv_varC hN) k

/-- Action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `varAExt`. -/
@[simp]
theorem piEquiv_zpow_varAExt (hN : 1 ≤ N) (k l : ℤ) :
    (piEquiv (K := K) hN ^ k) (varAExt K N l) = varAExt K N (l + k) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_one_add, AlgEquiv.mul_apply, ih, piEquiv_varAExt]
    congr 1; ring
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, AlgEquiv.mul_apply]
    change (piEquiv (K := K) hN).symm ((piEquiv hN ^ (-(m : ℤ))) (varAExt K N l)) = _
    rw [ih, piEquiv_symm_varAExt]
    congr 1; ring

/-- Action of `piEquiv hN ^ k` ($k \in \mathbb{Z}$) on `ratF`. -/
@[simp]
theorem piEquiv_zpow_ratF (hN : 1 ≤ N) (k l : ℤ) :
    (piEquiv (K := K) hN ^ k) (ratF hN l) = ratF hN (l + k) := by
  rw [ratF_def, ratF_def, ← AlgEquiv.mul_apply, ← zpow_add]
  congr 2; ring

/-- Coordinate action of `T0Equiv` on `varAExt`. -/
@[simp]
theorem T0Equiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    T0Equiv (K := K) hN (varAExt K N l) = varAExt K N l := by
  rw [T0Equiv_def, piEquiv_zpow_varAExt, ← sub_eq_add_neg, varAExt_sub_period]

/-- Coordinate action of `T0Equiv` on `varA`. -/
@[simp]
theorem T0Equiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    T0Equiv (K := K) hN (varA K N i) = varA K N i := by
  rw [← varAExt_succ_nat i, T0Equiv_varAExt, varAExt_succ_nat]

/-- Coordinate action of `T0Equiv` on `varA0`. -/
@[simp]
theorem T0Equiv_varA0 (hN : 1 ≤ N) : T0Equiv (K := K) hN (varA0 K N) = varA0 K N := by
  rw [← varAExt_zero, T0Equiv_varAExt, varAExt_zero]

/-- Coordinate action of `T0Equiv` on `varB`. -/
@[simp]
theorem T0Equiv_varB (hN : 1 ≤ N) : T0Equiv (K := K) hN (varB K N) = varP K N * varB K N := by
  rw [T0Equiv_def, piEquiv_zpow_varB, varP_def]

/-- Coordinate action of `T0Equiv` on `varC`. -/
@[simp]
theorem T0Equiv_varC (hN : 1 ≤ N) : T0Equiv (K := K) hN (varC K N) = (varC K N)⁻¹ := by
  have hodd : ¬ Even (-(2 * (N : ℤ) + 1)) := by
    rw [show -(2 * (N : ℤ) + 1) = 2 * (-(N : ℤ) - 1) + 1 by ring]
    exact Int.not_even_two_mul_add_one _
  rw [T0Equiv_def, piEquiv_zpow_varC, ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]

/-- Coordinate action of `T0Equiv` on `varT`. -/
@[simp]
theorem T0Equiv_varT (hN : 1 ≤ N) : T0Equiv (K := K) hN (varT K N) = varT K N :=
  piEquiv_zpow_varT hN _

/-- Coordinate action of `T0Equiv` on `varQ`. -/
@[simp]
theorem T0Equiv_varQ (hN : 1 ≤ N) : T0Equiv (K := K) hN (varQ K N) = varQ K N :=
  piEquiv_zpow_varQ hN _

/-- Coordinate action of `T0Equiv` on `varEps`. -/
@[simp]
theorem T0Equiv_varEps (hN : 1 ≤ N) : T0Equiv (K := K) hN (varEps K N) = varEps K N :=
  piEquiv_zpow_varEps hN _

/-- Coordinate action of `T0Equiv` on `varP`. -/
@[simp]
theorem T0Equiv_varP (hN : 1 ≤ N) : T0Equiv (K := K) hN (varP K N) = varP K N :=
  piEquiv_zpow_varP hN _

/-- Coordinate action of `T0Equiv` on `ratF`. -/
@[simp]
theorem T0Equiv_ratF (hN : 1 ≤ N) (l : ℤ) :
    T0Equiv (K := K) hN (ratF hN l) = ratF hN (l - (2 * (N : ℤ) + 1)) := by
  rw [T0Equiv_def, piEquiv_zpow_ratF, sub_eq_add_neg]

/-- Coordinate action of `T0Equiv` on `varF`. -/
@[simp]
theorem T0Equiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    T0Equiv (K := K) hN (varF K N i) = ratF hN ((i.1 : ℤ) - 2 * (N : ℤ)) := by
  rw [← ratF_natCast hN i, T0Equiv_ratF]
  congr 1; ring

private noncomputable def sRevProd (hN : 1 ≤ N) (m : ℕ) (hm : m ≤ 2 * N) :
    RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  ((List.finRange m).reverse.map (fun k ↦ sEquiv (K := K) hN ⟨k.1, by omega⟩)).prod

private theorem list_finRange_succ_last (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_finRange]
    by_cases hi : i < m
    · rw [List.getElem_append_left (by simpa using hi)]
      simp
    · have him : i = m := by
        simp only [List.length_finRange] at hi1
        omega
      subst him
      rw [List.getElem_append_right (by simp)]
      ext; simp

private theorem sRevProd_zero (hN : 1 ≤ N) : sRevProd (K := K) hN 0 (by omega) = 1 := by
  simp [sRevProd]

private theorem sRevProd_succ (hN : 1 ≤ N) (m : ℕ) (hm : m + 1 ≤ 2 * N) :
    sRevProd (K := K) hN (m + 1) hm = sEquiv hN ⟨m, hm⟩ * sRevProd hN m (by omega) := by
  rw [sRevProd, list_finRange_succ_last, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons, List.map_reverse, List.map_map,
    ← List.map_reverse]
  simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
  rfl

private theorem sRevProd_varA (hN : 1 ≤ N) :
    ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hm2 : m ≤ 2 * N) (j : Fin (2 * N)),
      sRevProd (K := K) hN m hm2 (varA K N j) =
        if j.1 = 0 then (∏ k : Fin m, varA K N ⟨k.1, by omega⟩)⁻¹
        else if j.1 < m then varA K N ⟨j.1 - 1, by omega⟩
        else if j.1 = m then varA K N ⟨m - 1, by omega⟩ * varA K N j
        else varA K N j
  | 0, hm1, _, _ => by omega
  | m + 1, _, hm2, j => by
    by_cases hm0 : m = 0
    · subst hm0
      rw [sRevProd_succ, sRevProd_zero, mul_one, sEquiv_varA, Fin.prod_univ_one]
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        simp [hj_eq]
      · by_cases hj1 : j.1 = 1
        · simp [hj1, show j ≠ ⟨0, by omega⟩ from fun h ↦ hj0 (congrArg Fin.val h)]
        · simp [hj0, hj1, show j ≠ ⟨0, by omega⟩ from fun h ↦ hj0 (congrArg Fin.val h),
            show ¬ 0 + 1 = j.1 by omega]
    · have ih := sRevProd_varA hN m (by omega) (by omega) j
      rw [sRevProd_succ, AlgEquiv.mul_apply, ih]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, map_inv₀, map_prod]
        congr 1
        let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
        rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hinit : (∏ r : Fin (m - 1),
              sEquiv (K := K) hN ⟨m, hm2⟩ (varA K N ⟨(e r.castSucc).1, by omega⟩)) =
            ∏ r : Fin (m - 1), varA K N ⟨(e r.castSucc).1, by omega⟩ := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [sEquiv_varA]
          have hne : (⟨(e r.castSucc).1, by omega⟩ : Fin (2 * N)) ≠ ⟨m, hm2⟩ :=
            Fin.ne_of_val_ne (by simp [e]; omega)
          have hna : ¬ ((⟨(e r.castSucc).1, by omega⟩ : Fin (2 * N)).1 + 1 = m ∨
              m + 1 = (⟨(e r.castSucc).1, by omega⟩ : Fin (2 * N)).1) := by
            simp [e]; omega
          simp only [hne, hna, ↓reduceIte]
        have hlast : sEquiv (K := K) hN ⟨m, hm2⟩
              (varA K N ⟨(e (Fin.last (m - 1))).1, by omega⟩) =
            varA K N ⟨m, hm2⟩ * varA K N ⟨m - 1, by omega⟩ := by
          rw [sEquiv_varA]
          have hne : (⟨(e (Fin.last (m - 1))).1, by omega⟩ : Fin (2 * N)) ≠ ⟨m, hm2⟩ :=
            Fin.ne_of_val_ne (by simp [e]; omega)
          have hadj : (⟨(e (Fin.last (m - 1))).1, by omega⟩ : Fin (2 * N)).1 + 1 = m ∨
              m + 1 = (⟨(e (Fin.last (m - 1))).1, by omega⟩ : Fin (2 * N)).1 :=
            Or.inl (by simp [e]; omega)
          simp only [hne, hadj, ↓reduceIte]
          exact congrArg (varA K N ⟨m, hm2⟩ * varA K N ·) (Fin.ext (by simp [e]))
        have hinit' : (∏ r : Fin m, varA K N ⟨r.castSucc.1, by omega⟩) =
            (∏ r : Fin (m - 1), varA K N ⟨(e r.castSucc).1, by omega⟩) *
              varA K N ⟨m - 1, by omega⟩ := by
          rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ ?_) ?_
          · exact congrArg (varA K N) (Fin.ext (by simp [e]))
          · exact congrArg (varA K N) (Fin.ext (by simp [e]))
        have hlast' : varA K N ⟨(Fin.last m).1, by omega⟩ = varA K N ⟨m, hm2⟩ := rfl
        rw [hinit, hlast, hinit', hlast']
        ring
      · by_cases hjm : j.1 < m
        · have hj_lt : j.1 < m + 1 := by omega
          have hne : (⟨j.1 - 1, by omega⟩ : Fin (2 * N)) ≠ ⟨m, hm2⟩ :=
            Fin.ne_of_val_ne (by dsimp; omega)
          have hna : ¬ ((⟨j.1 - 1, by omega⟩ : Fin (2 * N)).1 + 1 = m ∨
              m + 1 = (⟨j.1 - 1, by omega⟩ : Fin (2 * N)).1) := by dsimp; omega
          simp only [hj0, hjm, hj_lt, ↓reduceIte, sEquiv_varA, hne, hna]
        · by_cases hjeq : j.1 = m
          · have hlt : j.1 < m + 1 := by omega
            have hne : (⟨m - 1, by omega⟩ : Fin (2 * N)) ≠ ⟨m, hm2⟩ :=
              Fin.ne_of_val_ne (by dsimp; omega)
            have hadj : (⟨m - 1, by omega⟩ : Fin (2 * N)).1 + 1 = (⟨m, hm2⟩ : Fin (2 * N)).1 ∨
                (⟨m, hm2⟩ : Fin (2 * N)).1 + 1 = (⟨m - 1, by omega⟩ : Fin (2 * N)).1 :=
              Or.inl (by dsimp; omega)
            have hj_eq : j = ⟨m, hm2⟩ := Fin.ext hjeq
            have hAm : varA K N ⟨m, hm2⟩ ≠ 0 := varA_ne_zero _
            have hjj : sEquiv (K := K) hN ⟨m, hm2⟩ (varA K N j) = (varA K N ⟨m, hm2⟩)⁻¹ := by
              rw [hj_eq, sEquiv_varA, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            simp only [hj0, hjm, eq_true hjeq, hlt, ↓reduceIte, map_mul]
            rw [sEquiv_varA, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
              ite_eq_left_iff.mpr (fun h ↦ absurd hadj h), hjj, mul_right_comm,
              mul_inv_cancel₀ hAm, one_mul]
            exact congrArg (varA K N) (Fin.ext (by dsimp; omega))
          · by_cases hj1 : j.1 = m + 1
            · have hne : j ≠ ⟨m, hm2⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              have hna : ¬ j.1 < m + 1 := by omega
              have hadj : j.1 + 1 = (⟨m, hm2⟩ : Fin (2 * N)).1 ∨
                  (⟨m, hm2⟩ : Fin (2 * N)).1 + 1 = j.1 :=
                Or.inr (by dsimp; exact hj1.symm)
              simp only [hj0, hjm, hjeq, hna, eq_true hj1, ↓reduceIte, sEquiv_varA, hne, hadj]
              rfl
            · have hne : j ≠ ⟨m, hm2⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              have hna1 : ¬ j.1 < m + 1 := by omega
              have hna2 : ¬ (j.1 + 1 = (⟨m, hm2⟩ : Fin (2 * N)).1 ∨
                  (⟨m, hm2⟩ : Fin (2 * N)).1 + 1 = j.1) := by dsimp; omega
              simp only [hj0, hjm, hjeq, hna1, hj1, ↓reduceIte, sEquiv_varA, hne, hna2]

private theorem sRevProd_varB (hN : 1 ≤ N) :
    ∀ (m : ℕ) (hm : m ≤ 2 * N), sRevProd (K := K) hN m hm (varB K N) = varB K N
  | 0, _ => by simp [sRevProd_zero]
  | m + 1, hm => by rw [sRevProd_succ, AlgEquiv.mul_apply, sRevProd_varB hN m (by omega),
      sEquiv_varB]

private theorem sRevProd_varC (hN : 1 ≤ N) :
    ∀ (m : ℕ) (hm : m ≤ 2 * N), sRevProd (K := K) hN m hm (varC K N) = varC K N
  | 0, _ => by simp [sRevProd_zero]
  | m + 1, hm => by rw [sRevProd_succ, AlgEquiv.mul_apply, sRevProd_varC hN m (by omega),
      sEquiv_varC]

private theorem sRevProd_varT (hN : 1 ≤ N) :
    ∀ (m : ℕ) (hm : m ≤ 2 * N), sRevProd (K := K) hN m hm (varT K N) = varT K N
  | 0, _ => by simp [sRevProd_zero]
  | m + 1, hm => by rw [sRevProd_succ, AlgEquiv.mul_apply, sRevProd_varT hN m (by omega),
      sEquiv_varT]

/-- Coordinate action of `T1Equiv` on `varB`. -/
@[simp]
theorem T1Equiv_varB (hN : 1 ≤ N) : T1Equiv (K := K) hN (varB K N) = varQ K N * varB K N := by
  rw [T1Equiv_def, AlgEquiv.mul_apply]
  change piEquiv hN (sRevProd (K := K) hN (2 * N) le_rfl (varB K N)) = _
  rw [sRevProd_varB, piEquiv_varB]

/-- Coordinate action of `T1Equiv` on `varC`. -/
@[simp]
theorem T1Equiv_varC (hN : 1 ≤ N) : T1Equiv (K := K) hN (varC K N) = (varC K N)⁻¹ := by
  rw [T1Equiv_def, AlgEquiv.mul_apply]
  change piEquiv hN (sRevProd (K := K) hN (2 * N) le_rfl (varC K N)) = _
  rw [sRevProd_varC, piEquiv_varC]

/-- Coordinate action of `T1Equiv` on `varT`. -/
@[simp]
theorem T1Equiv_varT (hN : 1 ≤ N) : T1Equiv (K := K) hN (varT K N) = varT K N := by
  rw [T1Equiv_def, AlgEquiv.mul_apply]
  change piEquiv hN (sRevProd (K := K) hN (2 * N) le_rfl (varT K N)) = _
  rw [sRevProd_varT, piEquiv_varT]

/-- Coordinate action of `T1Equiv` on `varQ`. -/
@[simp]
theorem T1Equiv_varQ (hN : 1 ≤ N) : T1Equiv (K := K) hN (varQ K N) = varQ K N := by
  change T1Equiv (K := K) hN (varT K N ^ (2 * (N : ℤ) - 1)) = _
  rw [map_zpow₀, T1Equiv_varT]; rfl

/-- Coordinate action of `T1Equiv` on `varEps`. -/
@[simp]
theorem T1Equiv_varEps (hN : 1 ≤ N) : T1Equiv (K := K) hN (varEps K N) = varEps K N := by
  change T1Equiv (K := K) hN (varT K N ^ (-(2 * (N : ℤ) + 1))) = _
  rw [map_zpow₀, T1Equiv_varT]; rfl

/-- Coordinate action of `T1Equiv` on `varP`. -/
@[simp]
theorem T1Equiv_varP (hN : 1 ≤ N) : T1Equiv (K := K) hN (varP K N) = varP K N := by
  rw [varP_def, map_zpow₀, T1Equiv_varQ]

private theorem varA0_mul_prod_varA :
    varA0 K N * ∏ k : Fin (2 * N), varA K N k = varQ K N := by
  simpa [Fin.prod_univ_succ, varAFin_zero, varAFin_succ] using
    (prod_varAFin (K := K) (N := N))

/-- Coordinate action of `T1Equiv` on `varA`. -/
@[simp]
theorem T1Equiv_varA (hN : 1 ≤ N) (j : Fin (2 * N)) :
    T1Equiv (K := K) hN (varA K N j) =
      if j.1 = 0 then (varQ K N)⁻¹ * varA K N j else varA K N j := by
  rw [T1Equiv_def, AlgEquiv.mul_apply]
  change piEquiv hN (sRevProd (K := K) hN (2 * N) le_rfl (varA K N j)) = _
  rw [sRevProd_varA hN (2 * N) (by omega) le_rfl j]
  by_cases hj0 : j.1 = 0
  · have hprod : (∏ k : Fin (2 * N), varA K N k)⁻¹ = (varQ K N)⁻¹ * varA0 K N := by
      have hP : (∏ k : Fin (2 * N), varA K N k) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ varA_ne_zero k
      have hq := varA0_mul_prod_varA (K := K) (N := N)
      rw [← hq]
      field_simp [hP, varA0_ne_zero (K := K) (N := N)]
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    simp only [hj0, ↓reduceIte]
    rw [hprod, map_mul, map_inv₀, piEquiv_varQ, piEquiv_varA0, hj_eq]
  · simp only [hj0, j.2, ↓reduceIte, piEquiv_varA, show j.1 - 1 + 1 < 2 * N by omega, ↓reduceDIte]
    exact congrArg (varA K N) (Fin.ext (by dsimp; omega))

/-- Coordinate action of `T1Equiv` on `varA0`. -/
@[simp]
theorem T1Equiv_varA0 (hN : 1 ≤ N) : T1Equiv (K := K) hN (varA0 K N) = varQ K N * varA0 K N := by
  have hprod : (∏ j : Fin (2 * N), T1Equiv (K := K) hN (varA K N j)) =
      (varQ K N)⁻¹ * ∏ j : Fin (2 * N), varA K N j := by
    let e : Fin ((2 * N - 1) + 1) ≃ Fin (2 * N) := finCongr (by omega)
    rw [← Equiv.prod_comp e (fun j ↦ T1Equiv hN (varA K N j)), Fin.prod_univ_succ]
    simp only [T1Equiv_varA, e, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte,
      Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_assoc]
    congr 1
    rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
    simp [e]
  have hP : (∏ j : Fin (2 * N), varA K N j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ varA_ne_zero j
  have hA0 : varA0 K N = varQ K N / ∏ j : Fin (2 * N), varA K N j :=
    eq_div_of_mul_eq hP (varA0_mul_prod_varA (K := K) (N := N))
  rw [hA0, map_div₀, T1Equiv_varQ, map_prod, hprod]
  field_simp [varQ_ne_zero (K := K) (N := N), hP]

/-- Coordinate action of `T1Equiv` on `varAExt`. -/
@[simp]
theorem T1Equiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    T1Equiv (K := K) hN (varAExt K N l) =
      if (l : ZMod (2 * N + 1)) = 0 then varQ K N * varAExt K N l
      else if (l : ZMod (2 * N + 1)) = 1 then (varQ K N)⁻¹ * varAExt K N l
      else varAExt K N l := by
  rw [varAExt_eq_varAFin_zmod]
  suffices ∀ m : Fin (2 * N + 1), (m.1 : ZMod (2 * N + 1)) = (l : ZMod (2 * N + 1)) →
      T1Equiv (K := K) hN (varAFin K N m) =
        if (l : ZMod (2 * N + 1)) = 0 then varQ K N * varAFin K N m
        else if (l : ZMod (2 * N + 1)) = 1 then (varQ K N)⁻¹ * varAFin K N m
        else varAFin K N m from
    this ⟨(l : ZMod (2 * N + 1)).val, (l : ZMod (2 * N + 1)).val_lt⟩
      (ZMod.natCast_zmod_val (l : ZMod (2 * N + 1)))
  intro m hm_eq
  have : Fact (1 < 2 * N + 1) := ⟨by omega⟩
  have hiff : ∀ x : ZMod (2 * N + 1), ((l : ZMod (2 * N + 1)) = x) ↔ m.1 = x.val := fun x ↦ by
    rw [← hm_eq, ← (ZMod.val_injective (n := 2 * N + 1)).eq_iff, ZMod.val_natCast_of_lt m.2]
  have h0 : ((l : ZMod (2 * N + 1)) = 0) ↔ m.1 = 0 := by rw [hiff, ZMod.val_zero]
  have h1 : ((l : ZMod (2 * N + 1)) = 1) ↔ m.1 = 1 := by rw [hiff, ZMod.val_one]
  simp only [h0, h1]
  cases m using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_eq_right, varAFin_succ, T1Equiv_varA]

/-- Action of `T1Equiv hN ^ m` ($m \in \mathbb{N}$) on `varQ`. -/
@[simp]
theorem T1Equiv_pow_varQ (hN : 1 ≤ N) (m : ℕ) :
    (T1Equiv (K := K) hN ^ m) (varQ K N) = varQ K N := by
  rw [← zpow_natCast]
  exact algEquiv_zpow_fix (T1Equiv_varQ hN) m

/-- Action of `T1Equiv hN ^ m` ($m \in \mathbb{N}$) on `varT`. -/
@[simp]
theorem T1Equiv_pow_varT (hN : 1 ≤ N) (m : ℕ) :
    (T1Equiv (K := K) hN ^ m) (varT K N) = varT K N := by
  rw [← zpow_natCast]
  exact algEquiv_zpow_fix (T1Equiv_varT hN) m

/-- Action of `T1Equiv hN ^ m` ($m \in \mathbb{N}$) on `varP`. -/
@[simp]
theorem T1Equiv_pow_varP (hN : 1 ≤ N) (m : ℕ) :
    (T1Equiv (K := K) hN ^ m) (varP K N) = varP K N := by
  rw [← zpow_natCast]
  exact algEquiv_zpow_fix (T1Equiv_varP hN) m

/-- Action of `T1Equiv hN ^ m` ($m \in \mathbb{N}$) on `varB`. -/
@[simp]
theorem T1Equiv_pow_varB (hN : 1 ≤ N) (m : ℕ) :
    (T1Equiv (K := K) hN ^ m) (varB K N) = varQ K N ^ m * varB K N :=
  algEquiv_pow_mul (T1Equiv_varQ hN) (T1Equiv_varB hN) m

/-- Action of `T1Equiv hN ^ m` ($m \in \mathbb{N}$) on `varA0`. -/
@[simp]
theorem T1Equiv_pow_varA0 (hN : 1 ≤ N) (m : ℕ) :
    (T1Equiv (K := K) hN ^ m) (varA0 K N) = varQ K N ^ m * varA0 K N :=
  algEquiv_pow_mul (T1Equiv_varQ hN) (T1Equiv_varA0 hN) m

/-- Action of `T1Equiv hN ^ m` ($m \in \mathbb{N}$) on `varC`. -/
@[simp]
theorem T1Equiv_pow_varC (hN : 1 ≤ N) (m : ℕ) :
    (T1Equiv (K := K) hN ^ m) (varC K N) = if Even m then varC K N else (varC K N)⁻¹ := by
  rw [← zpow_natCast, algEquiv_zpow_inv (T1Equiv_varC hN)]
  simp only [Int.even_natCast]

/-- Action of `T1Equiv hN ^ m` ($m \in \mathbb{N}$) on `varA`. -/
@[simp]
theorem T1Equiv_pow_varA (hN : 1 ≤ N) (m : ℕ) (j : Fin (2 * N)) :
    (T1Equiv (K := K) hN ^ m) (varA K N j) =
      if j.1 = 0 then (varQ K N)⁻¹ ^ m * varA K N j else varA K N j := by
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]
    refine algEquiv_pow_mul (by simp) ?_ m
    simp [hj0]
  · simp only [hj0, ↓reduceIte, ← zpow_natCast]
    exact algEquiv_zpow_fix (by simp [hj0]) m

private theorem varQ_pow_eq_varP_inv :
    varQ K N ^ (2 * N + 1) = (varP K N)⁻¹ := by
  rw [varP_def, show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, inv_inv]

private theorem varQ_inv_pow_eq_varP :
    (varQ K N)⁻¹ ^ (2 * N + 1) = varP K N := by
  rw [varP_def, show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, inv_pow]

/-- Coordinate action of `THatEquiv` on `varA0`. -/
@[simp]
theorem THatEquiv_varA0 (hN : 1 ≤ N) :
    THatEquiv (K := K) hN (varA0 K N) = (varP K N)⁻¹ * varA0 K N := by
  rw [THatEquiv_def, AlgEquiv.mul_apply, T0Equiv_varA0, T1Equiv_pow_varA0, varQ_pow_eq_varP_inv]

/-- Coordinate action of `THatEquiv` on `varA`. -/
@[simp]
theorem THatEquiv_varA (hN : 1 ≤ N) (j : Fin (2 * N)) :
    THatEquiv (K := K) hN (varA K N j) =
      if j.1 = 0 then varP K N * varA K N j else varA K N j := by
  rw [THatEquiv_def, AlgEquiv.mul_apply, T0Equiv_varA, T1Equiv_pow_varA]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte, varQ_inv_pow_eq_varP]
  · simp [hj0]

/-- Coordinate action of `THatEquiv` on `varB`. -/
@[simp]
theorem THatEquiv_varB (hN : 1 ≤ N) : THatEquiv (K := K) hN (varB K N) = varB K N := by
  rw [THatEquiv_def, AlgEquiv.mul_apply, T0Equiv_varB, map_mul, T1Equiv_pow_varP,
    T1Equiv_pow_varB, varQ_pow_eq_varP_inv, ← mul_assoc, mul_inv_cancel₀ varP_ne_zero, one_mul]

/-- Coordinate action of `THatEquiv` on `varC`. -/
@[simp]
theorem THatEquiv_varC (hN : 1 ≤ N) : THatEquiv (K := K) hN (varC K N) = varC K N := by
  have hodd : ¬ Even (2 * N + 1) := by
    rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one N
  rw [THatEquiv_def, AlgEquiv.mul_apply, T0Equiv_varC, map_inv₀, T1Equiv_pow_varC,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), inv_inv]

/-- Coordinate action of `THatEquiv` on `varT`. -/
@[simp]
theorem THatEquiv_varT (hN : 1 ≤ N) : THatEquiv (K := K) hN (varT K N) = varT K N := by
  rw [THatEquiv_def, AlgEquiv.mul_apply, T0Equiv_varT, T1Equiv_pow_varT]

/-- Coordinate action of `THatEquiv` on `varQ`. -/
@[simp]
theorem THatEquiv_varQ (hN : 1 ≤ N) : THatEquiv (K := K) hN (varQ K N) = varQ K N := by
  rw [THatEquiv_def, AlgEquiv.mul_apply, T0Equiv_varQ, T1Equiv_pow_varQ]

/-- Coordinate action of `THatEquiv` on `varEps`. -/
@[simp]
theorem THatEquiv_varEps (hN : 1 ≤ N) : THatEquiv (K := K) hN (varEps K N) = varEps K N := by
  change THatEquiv (K := K) hN (varT K N ^ (-(2 * (N : ℤ) + 1))) = _
  rw [map_zpow₀, THatEquiv_varT]; rfl

/-- Coordinate action of `THatEquiv` on `varP`. -/
@[simp]
theorem THatEquiv_varP (hN : 1 ≤ N) : THatEquiv (K := K) hN (varP K N) = varP K N := by
  rw [THatEquiv_def, AlgEquiv.mul_apply, T0Equiv_varP, T1Equiv_pow_varP]

/-- Coordinate action of `THatEquiv` on `varAExt`. -/
@[simp]
theorem THatEquiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    THatEquiv (K := K) hN (varAExt K N l) =
      if (l : ZMod (2 * N + 1)) = 0 then (varP K N)⁻¹ * varAExt K N l
      else if (l : ZMod (2 * N + 1)) = 1 then varP K N * varAExt K N l
      else varAExt K N l := by
  rw [varAExt_eq_varAFin_zmod]
  suffices ∀ m : Fin (2 * N + 1), (m.1 : ZMod (2 * N + 1)) = (l : ZMod (2 * N + 1)) →
      THatEquiv (K := K) hN (varAFin K N m) =
        if (l : ZMod (2 * N + 1)) = 0 then (varP K N)⁻¹ * varAFin K N m
        else if (l : ZMod (2 * N + 1)) = 1 then varP K N * varAFin K N m
        else varAFin K N m from
    this ⟨(l : ZMod (2 * N + 1)).val, (l : ZMod (2 * N + 1)).val_lt⟩
      (ZMod.natCast_zmod_val (l : ZMod (2 * N + 1)))
  intro m hm_eq
  have : Fact (1 < 2 * N + 1) := ⟨by omega⟩
  have hiff : ∀ x : ZMod (2 * N + 1), ((l : ZMod (2 * N + 1)) = x) ↔ m.1 = x.val := fun x ↦ by
    rw [← hm_eq, ← (ZMod.val_injective (n := 2 * N + 1)).eq_iff, ZMod.val_natCast_of_lt m.2]
  have h0 : ((l : ZMod (2 * N + 1)) = 0) ↔ m.1 = 0 := by rw [hiff, ZMod.val_zero]
  have h1 : ((l : ZMod (2 * N + 1)) = 1) ↔ m.1 = 1 := by rw [hiff, ZMod.val_one]
  simp only [h0, h1]
  cases m using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_eq_right, varAFin_succ, THatEquiv_varA]

end TranslationActions

section PainleveDerivation

variable {K : Type*} [Field K] {N : ℕ}

private noncomputable def evalFXPoly : SymVar N → Polynomial K
  | SymVar.f _ => Polynomial.X
  | _ => 1

private theorem algebraMap_mvX_varA (i : Fin (2 * N)) :
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (MvPolynomial.X (SymVar.a i)) =
      varA K N i := rfl

private theorem algebraMap_mvX_varC :
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (MvPolynomial.X SymVar.c) =
      varC K N := rfl

private theorem algebraMap_mvX_varF (i : Fin (2 * N)) :
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (MvPolynomial.X (SymVar.f i)) =
      varF K N i := rfl

private theorem eval₂_poly_ne_zero (P : MvPolynomial (SymVar N) K)
    (hP : MvPolynomial.eval₂ Polynomial.C (evalFXPoly (K := K) (N := N)) P = 1 - Polynomial.X) :
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P ≠ 0 := fun h0 ↦ by
  have hP0 : P = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (SymVar N) K) _)).mp h0
  rw [hP0, MvPolynomial.eval₂_zero] at hP
  have hev := congrArg (Polynomial.eval 0) hP
  simp at hev

private theorem qPA4_denom1_ne_zero (i : Fin (2 * N)) :
    varA K N i ^ (2 * N + 1) - altCSq (varC K N) i.1 * varF K N i ≠ 0 := by
  by_cases he : Even i.1
  · let P : MvPolynomial (SymVar N) K :=
      MvPolynomial.X (SymVar.a i) ^ (2 * N + 1) * MvPolynomial.X SymVar.c ^ 2 -
        MvPolynomial.X (SymVar.f i)
    have hP : algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P ≠ 0 :=
      eval₂_poly_ne_zero P (by simp [P, evalFXPoly])
    have heq : algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P =
        varC K N ^ 2 * (varA K N i ^ (2 * N + 1) - altCSq (varC K N) i.1 * varF K N i) := by
      simp only [P, map_sub, map_mul, map_pow, algebraMap_mvX_varA, algebraMap_mvX_varC,
        algebraMap_mvX_varF, altCSq_even he]
      field_simp [varC_ne_zero (K := K) (N := N)]
    exact right_ne_zero_of_mul (heq ▸ hP)
  · let P : MvPolynomial (SymVar N) K :=
      MvPolynomial.X (SymVar.a i) ^ (2 * N + 1) -
        MvPolynomial.X SymVar.c ^ 2 * MvPolynomial.X (SymVar.f i)
    have hP : algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P ≠ 0 :=
      eval₂_poly_ne_zero P (by simp [P, evalFXPoly])
    simpa only [P, map_sub, map_mul, map_pow, algebraMap_mvX_varA, algebraMap_mvX_varC,
      algebraMap_mvX_varF, altCSq_odd he] using hP

private theorem qPA4_denom2_pre_ne_zero (i : Fin (2 * N)) (m : ℕ) :
    1 - varA K N i ^ (2 * N + 1) * altCSq (varC K N) m * varF K N i ≠ 0 := by
  by_cases hm : Even m
  · let P : MvPolynomial (SymVar N) K :=
      MvPolynomial.X SymVar.c ^ 2 -
        MvPolynomial.X (SymVar.a i) ^ (2 * N + 1) * MvPolynomial.X (SymVar.f i)
    have hP : algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P ≠ 0 :=
      eval₂_poly_ne_zero P (by simp [P, evalFXPoly])
    have heq : algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P =
        varC K N ^ 2 * (1 - varA K N i ^ (2 * N + 1) * altCSq (varC K N) m * varF K N i) := by
      simp only [P, map_sub, map_mul, map_pow, algebraMap_mvX_varA, algebraMap_mvX_varC,
        algebraMap_mvX_varF, altCSq_even hm]
      field_simp [varC_ne_zero (K := K) (N := N)]
    exact right_ne_zero_of_mul (heq ▸ hP)
  · let P : MvPolynomial (SymVar N) K :=
      1 - MvPolynomial.X (SymVar.a i) ^ (2 * N + 1) * MvPolynomial.X SymVar.c ^ 2 *
        MvPolynomial.X (SymVar.f i)
    have hP : algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) P ≠ 0 :=
      eval₂_poly_ne_zero P (by simp [P, evalFXPoly])
    simpa only [P, map_sub, map_one, map_mul, map_pow, algebraMap_mvX_varA, algebraMap_mvX_varC,
      algebraMap_mvX_varF, altCSq_odd hm] using hP

private theorem qPA4_denom2_ne_zero (hN : 1 ≤ N) (i j : Fin (2 * N)) :
    1 - varA K N i ^ (2 * N + 1) * altCSq (varC K N) j.1 *
      T0Equiv (K := K) hN (varF K N i) ≠ 0 := by
  have hpre := qPA4_denom2_pre_ne_zero (K := K) i (j.1 + 1)
  have hmap := (map_ne_zero (T0Equiv (K := K) hN)).mpr hpre
  have hT_alt : T0Equiv (K := K) hN (altCSq (varC K N) (j.1 + 1)) = altCSq (varC K N) j.1 := by
    by_cases hj : Even (j.1 + 1)
    · rw [altCSq_even hj, map_pow, map_inv₀, T0Equiv_varC, inv_inv,
        show altCSq (varC K N) j.1 = varC K N ^ 2 from by
          rw [altCSq_odd]; rwa [Nat.even_add_one] at hj]
    · rw [altCSq_odd hj, map_pow, T0Equiv_varC,
        show altCSq (varC K N) j.1 = (varC K N)⁻¹ ^ 2 from by
          rw [altCSq_even]; rw [Nat.even_add_one] at hj; exact not_not.mp hj]
  rw [map_sub, map_one, map_mul, map_mul, map_pow, T0Equiv_varA, hT_alt] at hmap
  exact hmap

private theorem univU_even_ratio_prod (hN : 1 ≤ N) :
    ∀ (m : ℕ) (_hm : m ≤ N),
      (∏ k : Fin m, ratF (K := K) hN (2 * (k.1 : ℤ) + 1)) =
        univU hN 0 / univU hN (2 * (m : ℤ))
  | 0, _ => by simp [univU_zero]
  | m + 1, hm => by
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [univU_even_ratio_prod hN m (by omega), ← seqRatio_univU (K := K) hN (2 * (m : ℤ) + 1),
      seqRatio_apply, show 2 * (m : ℤ) + 1 - 1 = 2 * (m : ℤ) by ring,
      show 2 * (m : ℤ) + 1 + 1 = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      div_mul_div_cancel₀ (univU_ne_zero (K := K) hN (2 * (m : ℤ)))]

private theorem prod_varA_pow_mul_varAFin_pow (hN : 1 ≤ N) :
    (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) *
        (∏ j : Fin (2 * N), varAFin K N j.castSucc ^ (2 * N - j.1)) =
      varQ K N ^ (2 * N) := by
  let e : Fin ((2 * N - 1) + 1) ≃ Fin (2 * N) := finCongr (by omega)
  have hL : (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) =
      (∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ ^ (r.1 + 1)) *
        varA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N) := by
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
    refine congrArg₂ _ (Finset.prod_congr rfl fun r _ ↦ ?_) ?_
    · exact congrArg (· ^ (r.1 + 1)) (congrArg (varA K N) (Fin.ext (by simp [e])))
    · simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last]
      exact congrArg₂ (· ^ ·) (congrArg (varA K N) (Fin.ext rfl)) (by omega)
  have hR : (∏ j : Fin (2 * N), varAFin K N j.castSucc ^ (2 * N - j.1)) =
      varA0 K N ^ (2 * N) *
        ∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ ^ (2 * N - (r.1 + 1)) := by
    rw [← Equiv.prod_comp e, Fin.prod_univ_succ]
    refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun r _ ↦ ?_)
    · have h0 : (e 0).castSucc = 0 := Fin.ext (by simp [e])
      rw [h0, varAFin_zero]
      simp [e]
    · have hs : (e r.succ).castSucc = (⟨r.1, by omega⟩ : Fin (2 * N)).succ := by
        ext; simp [e]
      rw [hs, varAFin_succ]
      simp [e]
  have hQ : varQ K N ^ (2 * N) =
      varA0 K N ^ (2 * N) *
        ((∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ ^ (2 * N)) *
          varA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N)) := by
    have hq0 : varQ K N = varA0 K N * ∏ k : Fin (2 * N), varA K N k := by
      simpa [Fin.prod_univ_succ, varAFin_zero, varAFin_succ] using
        (prod_varAFin (K := K) (N := N)).symm
    have hPA : (∏ k : Fin (2 * N), varA K N k ^ (2 * N)) =
        (∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ ^ (2 * N)) *
          varA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N) := by
      rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
      refine congrArg₂ _ (Finset.prod_congr rfl fun r _ ↦ ?_) ?_
      · exact congrArg (· ^ (2 * N)) (congrArg (varA K N) (Fin.ext (by simp [e])))
      · exact congrArg (· ^ (2 * N)) (congrArg (varA K N) (Fin.ext (by simp [e])))
    rw [hq0, mul_pow, ← Finset.prod_pow, hPA]
  have hcomb : (∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ ^ (r.1 + 1)) *
      (∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ ^ (2 * N - (r.1 + 1))) =
      ∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ ^ (2 * N) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← pow_add]
    congr 1; omega
  rw [hL, hR, hQ]
  linear_combination varA0 K N ^ (2 * N) * varA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N) * hcomb

private theorem gammaSeq_c_sq_eq_altCSq (c : K) (i : ℕ) (N : ℕ) :
    gammaSeq c ((i : ℤ) - 2 * (N : ℤ) - 1) ^ 2 = altCSq c i := by
  have hpar : Even ((i : ℤ) - 2 * (N : ℤ) - 1) ↔ ¬ Even i := by
    rw [show (i : ℤ) - 2 * (N : ℤ) - 1 = (i : ℤ) - 1 + 2 * (-(N : ℤ)) by ring, Int.even_add]
    simp [sub_eq_add_neg, Int.even_add]
  by_cases hi : Even i
  · have hodd : ¬ Even ((i : ℤ) - 2 * (N : ℤ) - 1) := by rwa [hpar, not_not]
    rw [altCSq_even hi, gammaSeq_odd hodd]
  · have hev : Even ((i : ℤ) - 2 * (N : ℤ) - 1) := hpar.mpr hi
    rw [altCSq_odd hi, gammaSeq_even hev]

/-- One discrete-time step of the $2N$-th order $q$-Painlev\'e system
$q\mathrm{P}^{(2N)}(A_4^{(1)})$ derived from the translation $T_0 = \pi^{-2N-1}$ in
`RatFuncN K N`. -/
theorem qPA4Step_T0Equiv (hN : 1 ≤ N) :
    qPA4Step N (varA K N) (varB K N) (varC K N) (varF K N)
      (fun i ↦ T0Equiv (K := K) hN (varF K N i)) := by
  rw [qPA4Step_def]
  let U := univU (K := K) hN
  let c := varC K N
  let F := varF K N
  let Fb := fun i : Fin (2 * N) ↦ T0Equiv (K := K) hN (varF K N i)
  let l₀ : Fin (2 * N) → ℤ := fun i ↦ (i.1 : ℤ) - 2 * (N : ℤ) - 1
  let D : Fin (2 * N) → RatFuncN K N := fun i ↦ U (l₀ i + 2) / U ((i.1 : ℤ) + 1)
  let B : Fin (2 * N) → RatFuncN K N := fun i ↦ U (l₀ i + 1) / U (i.1 : ℤ)
  let K1 : Fin (2 * N) → RatFuncN K N := fun i ↦
    (univParams K N).α (l₀ i) * (univParams K N).β₀ * gammaSeq c (l₀ i) ^ 3 /
      varEps K N ^ (2 * (N : ℤ) - 1)
  have hU : ∀ l : ℤ, U l ≠ 0 := univU_ne_zero hN
  have hC_ne : c ≠ 0 := varC_ne_zero
  have hD_ne : ∀ i, D i ≠ 0 := fun i ↦ div_ne_zero (hU _) (hU _)
  have hB_ne : ∀ i, B i ≠ 0 := fun i ↦ div_ne_zero (hU _) (hU _)
  have hgam_ne : ∀ i, gammaSeq c (l₀ i) ≠ 0 := fun i ↦ gammaSeq_ne_zero hC_ne _
  have hK1_step : ∀ i : Fin (2 * N),
      (univParams K N).α (l₀ i + 1) * (univParams K N).β₀ * gammaSeq c (l₀ i + 1) ^ 3 /
          varEps K N ^ (2 * (N : ℤ) - 1) =
        varA K N i ^ (2 * N + 1) * (gammaSeq c (l₀ i))⁻¹ ^ 6 * K1 i := fun i ↦ by
    have ha : varAExt K N (l₀ i + 1) = varA K N i := by
      rw [show l₀ i + 1 = ((i.1 : ℤ) + 1) - (2 * (N : ℤ) + 1) by dsimp [l₀]; ring,
        varAExt_sub_period, varAExt_succ_nat]
    rw [univParams_α_add_one, ha, gammaSeq_add_one]
    dsimp only [K1]
    field_simp [hgam_ne i]
  have hSys : ∀ i : Fin (2 * N),
      Fb i * D i + gammaSeq c (l₀ i) ^ 4 * B i = -K1 i ∧
        F i * B i + (gammaSeq c (l₀ i))⁻¹ ^ 4 * D i =
          -(varA K N i ^ (2 * N + 1) * (gammaSeq c (l₀ i))⁻¹ ^ 6 * K1 i) := fun i ↦ by
    have hode1 := univU_ode1DA (K := K) hN (l₀ i)
    have hode2 := univU_ode1DA (K := K) hN (l₀ i + 1)
    rw [ode1DA_def] at hode1 hode2
    have hFb_eq : U (l₀ i) / U (l₀ i + 2 * (N : ℤ) + 2) = Fb i * D i := by
      have hsr := seqRatio_univU (K := K) hN ((i.1 : ℤ) - 2 * (N : ℤ))
      rw [seqRatio_apply, show (i.1 : ℤ) - 2 * (N : ℤ) - 1 = l₀ i by rfl,
        show (i.1 : ℤ) - 2 * (N : ℤ) + 1 = l₀ i + 2 by dsimp [l₀]; ring] at hsr
      change U (l₀ i) / U (l₀ i + 2 * (N : ℤ) + 2) = T0Equiv hN (F i) * (U (l₀ i + 2) / U _)
      dsimp only [U, F]
      rw [T0Equiv_varF, ← hsr, show l₀ i + 2 * (N : ℤ) + 2 = (i.1 : ℤ) + 1 by dsimp [l₀]; ring]
      field_simp [hU _, hU _]
    have hF_eq : U (l₀ i + 1) / U (l₀ i + 1 + 2 * (N : ℤ) + 2) = F i * B i := by
      have hsr := seqRatio_univU (K := K) hN ((i.1 : ℤ) + 1)
      rw [seqRatio_apply, show (i.1 : ℤ) + 1 - 1 = (i.1 : ℤ) by ring,
        show (i.1 : ℤ) + 1 + 1 = (i.1 : ℤ) + 2 by ring, ratF_natCast] at hsr
      change U (l₀ i + 1) / U (l₀ i + 1 + 2 * (N : ℤ) + 2) = F i * (U (l₀ i + 1) / U (i.1 : ℤ))
      dsimp only [U, F]
      rw [← hsr, show l₀ i + 1 + 2 * (N : ℤ) + 2 = (i.1 : ℤ) + 2 by dsimp [l₀]; ring]
      field_simp [hU _, hU _]
    have heps : (univParams K N).γ * (univParams K N).δ = varEps K N := by
      rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero]
    have hl1 : l₀ i + 2 * (N : ℤ) + 1 = (i.1 : ℤ) := by dsimp [l₀]; ring
    have hl2 : l₀ i + 1 + 2 * (N : ℤ) + 1 = (i.1 : ℤ) + 1 := by dsimp [l₀]; ring
    rw [heps, univParams_γ, hFb_eq, hl1] at hode1
    rw [heps, univParams_γ, hF_eq, hl2, hK1_step i, gammaSeq_add_one,
      show l₀ i + 1 + 1 = l₀ i + 2 by ring] at hode2
    change Fb i * D i + gammaSeq c (l₀ i) ^ 4 * B i + K1 i = 0 at hode1
    change F i * B i + (gammaSeq c (l₀ i))⁻¹ ^ 4 * D i +
      varA K N i ^ (2 * N + 1) * (gammaSeq c (l₀ i))⁻¹ ^ 6 * K1 i = 0 at hode2
    refine ⟨by linear_combination hode1, by linear_combination hode2⟩
  have hCramD : ∀ i : Fin (2 * N),
      D i * (Fb i * F i - 1) =
        K1 i * (gammaSeq c (l₀ i))⁻¹ ^ 2 * (varA K N i ^ (2 * N + 1) - altCSq c i.1 * F i) := by
    intro i
    rcases hSys i with ⟨h1, h2⟩
    have hsq : gammaSeq c (l₀ i) ^ 2 = altCSq c i.1 := gammaSeq_c_sq_eq_altCSq c i.1 N
    have hc1 : gammaSeq c (l₀ i) ^ 4 * (gammaSeq c (l₀ i))⁻¹ ^ 4 = 1 := by
      field_simp [hgam_ne i]
    have hc2 : gammaSeq c (l₀ i) ^ 4 * (gammaSeq c (l₀ i))⁻¹ ^ 6 = (gammaSeq c (l₀ i))⁻¹ ^ 2 := by
      field_simp [hgam_ne i]
    have hc3 : (gammaSeq c (l₀ i))⁻¹ ^ 2 * altCSq c i.1 = 1 := by
      rw [← hsq]; field_simp [hgam_ne i]
    linear_combination F i * h1 - gammaSeq c (l₀ i) ^ 4 * h2 + D i * hc1 +
      varA K N i ^ (2 * N + 1) * K1 i * hc2 + K1 i * F i * hc3
  have hCramB : ∀ i : Fin (2 * N),
      B i * (Fb i * F i - 1) =
        K1 i * (gammaSeq c (l₀ i))⁻¹ ^ 4 *
          (1 - varA K N i ^ (2 * N + 1) * (altCSq c i.1)⁻¹ * Fb i) := by
    intro i
    rcases hSys i with ⟨h1, h2⟩
    have hsq : gammaSeq c (l₀ i) ^ 2 = altCSq c i.1 := gammaSeq_c_sq_eq_altCSq c i.1 N
    have hc1 : (gammaSeq c (l₀ i))⁻¹ ^ 4 * gammaSeq c (l₀ i) ^ 4 = 1 := by
      field_simp [hgam_ne i]
    have hc2 : (gammaSeq c (l₀ i))⁻¹ ^ 6 =
        (gammaSeq c (l₀ i))⁻¹ ^ 4 * (gammaSeq c (l₀ i))⁻¹ ^ 2 := by ring
    have hc3 : (gammaSeq c (l₀ i))⁻¹ ^ 2 = (altCSq c i.1)⁻¹ := by
      rw [← hsq, inv_pow]
    linear_combination Fb i * h2 - (gammaSeq c (l₀ i))⁻¹ ^ 4 * h1 + B i * hc1 -
      varA K N i ^ (2 * N + 1) * K1 i * Fb i * hc2 -
      K1 i * (gammaSeq c (l₀ i))⁻¹ ^ 4 * varA K N i ^ (2 * N + 1) * Fb i * hc3
  have hLHS : ∀ i : Fin (2 * N),
      varA K N i ^ (2 * N + 1) * (Fb i * F i - 1) /
          (varA K N i ^ (2 * N + 1) - altCSq c i.1 * F i) =
        varA K N i ^ (2 * N + 1) * K1 i * (gammaSeq c (l₀ i))⁻¹ ^ 2 / D i := fun i ↦ by
    have hd1 := qPA4_denom1_ne_zero (K := K) i
    rw [div_eq_div_iff hd1 (hD_ne i)]
    linear_combination varA K N i ^ (2 * N + 1) * hCramD i
  intro i
  rw [hLHS i]
  split_ifs with hlt
  · let i1 : Fin (2 * N) := ⟨i.1 + 1, hlt⟩
    have hl0 : l₀ i1 = l₀ i + 1 := by dsimp [l₀, i1]; omega
    have hB_eq : B i1 = D i := by
      dsimp only [B, D, i1]
      rw [hl0, add_assoc, one_add_one_eq_two]; rfl
    have hK1_eq : K1 i1 = varA K N i ^ (2 * N + 1) * (gammaSeq c (l₀ i))⁻¹ ^ 6 * K1 i := by
      dsimp only [K1]
      rw [hl0]; exact hK1_step i
    have hgam_eq : (gammaSeq c (l₀ i1))⁻¹ = gammaSeq c (l₀ i) := by
      rw [hl0, gammaSeq_add_one, inv_inv]
    have hC_alt : (altCSq c i1.1)⁻¹ = altCSq c i.1 := by
      change (altCSq c (i.1 + 1))⁻¹ = altCSq c i.1
      rw [altCSq_succ, inv_inv]
    have hCram := hCramB i1
    rw [hB_eq, hK1_eq, hgam_eq, hC_alt] at hCram
    have hd2 := qPA4_denom2_ne_zero (K := K) hN i1 i
    rw [div_eq_div_iff (hD_ne i) hd2]
    have hc4 : gammaSeq c (l₀ i) ^ 4 * (gammaSeq c (l₀ i))⁻¹ ^ 6 =
        (gammaSeq c (l₀ i))⁻¹ ^ 2 := by
      field_simp [hgam_ne i]
    linear_combination -(varA K N i ^ (2 * N + 1) * K1 i *
      (1 - varA K N i1 ^ (2 * N + 1) * altCSq c i.1 * Fb i1) * hc4) - hCram
  · have hi_lt := i.2
    have hi_eq : i = ⟨2 * N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hl0_eq : l₀ i = -2 := by dsimp [l₀]; rw [hi_eq]; dsimp; omega
    have hgam_eq : gammaSeq c (l₀ i) = c := by rw [hl0_eq]; exact gammaSeq_even ⟨-1, rfl⟩
    have hD_prod : D i = ∏ k : Fin N, F ⟨2 * k.1, by omega⟩ := by
      dsimp only [D, F, U]
      rw [hi_eq, show (((2 * N - 1 : ℕ) : ℤ) - 2 * (N : ℤ) - 1 + 2) = 0 by omega,
        show (((2 * N - 1 : ℕ) : ℤ) + 1) = 2 * (N : ℤ) by omega]
      have hrat : (∏ k : Fin N, varF K N ⟨2 * k.1, by omega⟩) =
          ∏ k : Fin N, ratF (K := K) hN (2 * (k.1 : ℤ) + 1) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk := (ratF_natCast (K := K) hN ⟨2 * k.1, by omega⟩).symm
        simpa [Nat.cast_mul] using hk
      rw [hrat, univU_even_ratio_prod (K := K) hN N le_rfl]
    have ha_pow : (univParams K N).α (l₀ i) * varA K N i ^ (2 * N + 1) =
        (univParams K N).α (-1) := by
      have ha_ext : varA K N i = varAExt K N (-1) := by
        rw [hi_eq, ← varAExt_succ_nat ⟨2 * N - 1, by omega⟩,
          show (((2 * N - 1 : ℕ) : ℤ) + 1) = -1 + (2 * (N : ℤ) + 1) by omega,
          varAExt_add_period]
      rw [hl0_eq, ha_ext, show (-1 : ℤ) = -2 + 1 by ring, univParams_α_add_one]
    have hper : (univParams K N).α (-1) / varEps K N ^ (2 * (N : ℤ) - 1) =
        (univParams K N).α (2 * (N : ℤ)) := by
      have hp := (univParams K N).alpha_periodic (-1)
      have heps : (univParams K N).γ * (univParams K N).δ = varEps K N := by
        rw [univParams_γ, univParams_δ, mul_div_cancel₀ _ varC_ne_zero]
      rw [show -1 + (2 * (N : ℤ) + 1) = 2 * (N : ℤ) by ring, heps,
        show -2 * (N : ℤ) + 1 = -(2 * (N : ℤ) - 1) by ring, zpow_neg] at hp
      have hne : varEps K N ^ (2 * (N : ℤ) - 1) ≠ 0 := zpow_ne_zero _ varEps_ne_zero
      rw [hp]
      field_simp [hne]
    have halpha2N : (univParams K N).α (2 * (N : ℤ)) * (univParams K N).β₀ =
        (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) * varB K N := by
      have h2N := (univParams K N).alpha_twoN_mul_beta0 univParams_nonzero
      rw [univParams_b, univParams_q, univParams_a] at h2N
      have hP_ne : (∏ j : Fin (2 * N), varAFin K N j.castSucc ^ (2 * N - j.1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (varAFin_ne_zero _)
      rw [h2N, div_eq_iff hP_ne, mul_right_comm, prod_varA_pow_mul_varAFin_pow hN]
    have hnum : varA K N i ^ (2 * N + 1) * K1 i * (gammaSeq c (l₀ i))⁻¹ ^ 2 =
        (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) * varB K N * c := by
      dsimp only [K1]
      rw [hgam_eq]
      have h1 : varA K N i ^ (2 * N + 1) *
            ((univParams K N).α (l₀ i) * (univParams K N).β₀ * c ^ 3 /
              varEps K N ^ (2 * (N : ℤ) - 1)) * c⁻¹ ^ 2 =
          ((univParams K N).α (l₀ i) * varA K N i ^ (2 * N + 1) /
              varEps K N ^ (2 * (N : ℤ) - 1)) *
            (univParams K N).β₀ * (c ^ 3 * c⁻¹ ^ 2) := by ring
      rw [h1, ha_pow, hper, show c ^ 3 * c⁻¹ ^ 2 = c by field_simp [hC_ne], mul_assoc,
        ← mul_assoc _ (univParams K N).β₀ c, halpha2N]
    rw [hD_prod, hnum]

private theorem qPA4Step_map {F1 F2 : Type*} [Field F1] [Field F2] (φ : F1 →+* F2)
    {N : ℕ} {a : Fin (2 * N) → F1} {b c : F1} {F Fb : Fin (2 * N) → F1}
    (h : qPA4Step N a b c F Fb) :
    qPA4Step N (fun i ↦ φ (a i)) (φ b) (φ c) (fun i ↦ φ (F i)) (fun i ↦ φ (Fb i)) := by
  have halt : ∀ m : ℕ, altCSq (φ c) m = φ (altCSq c m) := fun m ↦ by
    by_cases hm : Even m
    · rw [altCSq_even hm, altCSq_even hm, map_pow, map_inv₀]
    · rw [altCSq_odd hm, altCSq_odd hm, map_pow]
  intro i
  have hi := congrArg φ (h i)
  simp only [halt] at *
  split_ifs at hi ⊢ with hlt
  · simpa only [map_div₀, map_mul, map_sub, map_pow, map_one] using hi
  · simpa only [map_div₀, map_mul, map_sub, map_pow, map_one, map_prod] using hi

/-- Discrete-time $q$-Painlev\'e evolution `qPA4Evolution` generated by iterating $T_0$ on
`RatFuncN K N`. -/
theorem qPA4Evolution_T0Equiv (hN : 1 ≤ N) :
    qPA4Evolution N (varA K N) (varP K N)
      (fun n ↦ (T0Equiv (K := K) hN ^ n) (varB K N))
      (fun n ↦ (T0Equiv (K := K) hN ^ n) (varC K N))
      (fun n i ↦ (T0Equiv (K := K) hN ^ n) (varF K N i)) := by
  intro n
  have hA : ∀ i : Fin (2 * N), (T0Equiv (K := K) hN ^ n) (varA K N i) = varA K N i := fun i ↦
    algEquiv_zpow_fix (T0Equiv_varA hN i) n
  have hP : (T0Equiv (K := K) hN ^ n) (varP K N) = varP K N :=
    algEquiv_zpow_fix (T0Equiv_varP hN) n
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [zpow_add_one, AlgEquiv.mul_apply, T0Equiv_varB, map_mul, hP]
  · dsimp only
    rw [zpow_add_one, AlgEquiv.mul_apply, T0Equiv_varC, map_inv₀]
  · have hstep := qPA4Step_map (T0Equiv (K := K) hN ^ n).toRingHom (qPA4Step_T0Equiv (K := K) hN)
    simpa [hA, zpow_add_one, AlgEquiv.mul_apply] using hstep

end PainleveDerivation

section RemarksAndTheorem11

variable {K : Type*} [Field K] {N : ℕ}

/-- Remark 3.2 relation expressing the $\pi$-iteration equation for $f_1$ (`\eqref{eqn:red_f_ODE}`
at $l = 0$). -/
theorem pi_varF_ode_eq (hN : 1 ≤ N) :
    (piEquiv (K := K) hN ^ (2 * N)) (varF K N ⟨0, by omega⟩) * varF K N ⟨0, by omega⟩ *
        (∏ k ∈ Finset.Icc 1 (N - 1),
          (piEquiv (K := K) hN ^ (2 * k)) (varF K N ⟨0, by omega⟩)) +
      varC K N ^ 4 *
        (∏ k ∈ Finset.Icc 1 N,
          (piEquiv (K := K) hN ^ (2 * k - 1)) (varF K N ⟨0, by omega⟩)) +
      varQ K N ^ (2 * N) * varA0 K N * varB K N * varC K N ^ 3 /
        ∏ k ∈ Finset.Icc 1 (2 * N - 1), varAExt K N (k : ℤ) ^ (2 * N - k) = 0 := by
  have h0 := ratF_redFOdeEq (K := K) hN 0
  rw [redFOdeEq_def] at h0
  have h1 : ratF (K := K) hN (0 + 2 * (N : ℤ) + 1) =
      (piEquiv (K := K) hN ^ (2 * N)) (varF K N ⟨0, by omega⟩) := by
    rw [ratF_def, zero_add, add_sub_cancel_right, show 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) by
      push_cast; rfl, zpow_natCast]
  have h2 : ratF (K := K) hN (0 + 1) = varF K N ⟨0, by omega⟩ := by
    simpa using ratF_natCast (K := K) hN ⟨0, by omega⟩
  have h3 : (∏ k ∈ Finset.Icc 1 (N - 1), ratF (K := K) hN (0 + 2 * (k : ℤ) + 1)) =
      ∏ k ∈ Finset.Icc 1 (N - 1), (piEquiv (K := K) hN ^ (2 * k)) (varF K N ⟨0, by omega⟩) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [ratF_def, zero_add, add_sub_cancel_right, show 2 * (k : ℤ) = ((2 * k : ℕ) : ℤ) by
      push_cast; rfl, zpow_natCast]
  have h4 : (∏ k ∈ Finset.Icc 1 N, ratF (K := K) hN (0 + 2 * (k : ℤ))) =
      ∏ k ∈ Finset.Icc 1 N, (piEquiv (K := K) hN ^ (2 * k - 1)) (varF K N ⟨0, by omega⟩) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [ratF_def, zero_add, show 2 * (k : ℤ) - 1 = ((2 * k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have h5 : (∏ k ∈ Finset.Icc 1 (2 * N - 1), varAExt K N (0 + (k : ℤ)) ^ (2 * N - k)) =
      ∏ k ∈ Finset.Icc 1 (2 * N - 1), varAExt K N (k : ℤ) ^ (2 * N - k) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [zero_add]
  have h6 : varQ K N ^ (0 + 2 * (N : ℤ)) = varQ K N ^ (2 * N) := by
    rw [zero_add, show 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  rw [h1, h2, h3, h4, h5, h6, gammaSeq_even Even.zero, varAExt_zero] at h0
  linear_combination h0

/-- Remark 3.2: setting $f(k) = \pi^{k-1}(f_1)$, the $\pi$-iteration sequence satisfies
`redFOdeEq` for every $l \in \mathbb{Z}$. -/
theorem piIter_redFOdeEq (hN : 1 ≤ N) (l : ℤ) :
    redFOdeEq N (varAExt K N) (varB K N) (varC K N) (varQ K N)
      (fun k ↦ (piEquiv (K := K) hN ^ (k - 1)) (varF K N ⟨0, by omega⟩)) l := by
  have hfun : (fun k ↦ (piEquiv (K := K) hN ^ (k - 1)) (varF K N ⟨0, by omega⟩)) =
      ratF (K := K) hN := funext fun k ↦ (ratF_def hN k).symm
  rw [hfun]
  exact ratF_redFOdeEq hN l

/-- Theorem 1.1: the $2N$-th order $q$-Painlev\'e equation $q\mathrm{P}^{(2N)}(A_4^{(1)})$ has
extended affine Weyl group symmetry of type $(A_{2N}\rtimes A_1)^{(1)}$, combining the fundamental
relations `\eqref{eqns:fundamental_A2NA1}` on `{sMod, w0Equiv, w1Equiv, rEquiv}`, the translation
actions of `T0Equiv` (`\eqref{eqn:intro_T}`) and `THatEquiv` (`\eqref{eqn:intro_hT}`), and the
discrete-time evolution `qPA4Evolution_T0Equiv` (`\eqref{eqn:intro_dP_odd}`). -/
theorem theorem_symmetry_A2NA1 (hN : 1 ≤ N) :
    ((∀ i : ZMod (2 * N + 1), sMod (K := K) hN i ^ 2 = 1) ∧
      (∀ i : ZMod (2 * N + 1),
        (sMod (K := K) hN i * sMod hN (i + 1)) ^ 3 = 1 ∧
        (sMod (K := K) hN i * sMod hN (i - 1)) ^ 3 = 1) ∧
      (∀ i j : ZMod (2 * N + 1), j ≠ i → j ≠ i + 1 → j ≠ i - 1 →
        (sMod (K := K) hN i * sMod hN j) ^ 2 = 1) ∧
      w0Equiv (K := K) hN ^ 2 = 1 ∧
      w1Equiv (K := K) hN ^ 2 = 1 ∧
      ¬ IsOfFinOrder (w0Equiv (K := K) hN * w1Equiv hN) ∧
      (∀ i : ZMod (2 * N + 1),
        w0Equiv (K := K) hN * sMod hN i = sMod hN (2 - i) * w0Equiv hN) ∧
      (∀ i : ZMod (2 * N + 1),
        w1Equiv (K := K) hN * sMod hN i = sMod hN (-i) * w1Equiv hN) ∧
      rEquiv (K := K) hN ^ 2 = 1 ∧
      (∀ i : ZMod (2 * N + 1),
        rEquiv (K := K) hN * sMod hN i = sMod hN (1 - i) * rEquiv hN) ∧
      rEquiv (K := K) hN * w0Equiv hN = w1Equiv hN * rEquiv hN ∧
      rEquiv (K := K) hN * w1Equiv hN = w0Equiv hN * rEquiv hN) ∧
    ((∀ i : Fin (2 * N), T0Equiv (K := K) hN (varA K N i) = varA K N i) ∧
      T0Equiv (K := K) hN (varB K N) = varP K N * varB K N ∧
      T0Equiv (K := K) hN (varC K N) = (varC K N)⁻¹ ∧
      T0Equiv (K := K) hN (varP K N) = varP K N) ∧
    ((∀ i : Fin (2 * N), THatEquiv (K := K) hN (varA K N i) =
        if i.1 = 0 then varP K N * varA K N i else varA K N i) ∧
      THatEquiv (K := K) hN (varB K N) = varB K N ∧
      THatEquiv (K := K) hN (varC K N) = varC K N ∧
      THatEquiv (K := K) hN (varP K N) = varP K N) ∧
    qPA4Evolution N (varA K N) (varP K N)
      (fun n ↦ (T0Equiv (K := K) hN ^ n) (varB K N))
      (fun n ↦ (T0Equiv (K := K) hN ^ n) (varC K N))
      (fun n i ↦ (T0Equiv (K := K) hN ^ n) (varF K N i)) :=
  ⟨⟨sMod_sq hN,
    fun i ↦ ⟨sMod_mul_add_one_cubed hN i, sMod_mul_sub_one_cubed hN i⟩,
    fun _ _ hij hi1 him1 ↦ sMod_mul_sq_of_nonadj hN hij hi1 him1,
    w0Equiv_sq hN, w1Equiv_sq hN, not_isOfFinOrder_w0_mul_w1 hN,
    w0Equiv_mul_sMod hN, w1Equiv_mul_sMod hN, rEquiv_sq hN,
    rEquiv_mul_sMod hN, rEquiv_mul_w0Equiv hN, rEquiv_mul_w1Equiv hN⟩,
   ⟨T0Equiv_varA hN, T0Equiv_varB hN, T0Equiv_varC hN, T0Equiv_varP hN⟩,
   ⟨THatEquiv_varA hN, THatEquiv_varB hN, THatEquiv_varC hN, THatEquiv_varP hN⟩,
   qPA4Evolution_T0Equiv hN⟩

end RemarksAndTheorem11

end Papers.arxiv_2312_16431
