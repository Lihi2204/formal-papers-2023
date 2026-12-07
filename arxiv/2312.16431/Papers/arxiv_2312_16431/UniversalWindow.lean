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

public import PaperLib.FieldTheory.RatFunc.Birational
public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.StaircaseCoupling
public import Papers.arxiv_2312_16431.StaircaseReduction
public import Papers.arxiv_2312_16431.UniversalReduction
public import Papers.arxiv_2312_16431.WeylGeneratorsA2NA1

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal 1D Staircase Window and Specialization Nonvanishing

Constructs the universal 1D companion staircase sequence $V(m)$ on $[0, 2N + 3]$ in `RatFuncN K N`,
certifies regularity and denominator nonvanishing over an arbitrary field $K$ via closed-form
specialization in `RatFunc K`, proves the coupling/difference equations for `(univU, univV)`, and
establishes the involutive rational substitution property of `ratG` for Nobutaka Nakazono, *"A
higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `univV`, `seqRatio_univV`, `univGFRegular_ratG`: universal 1D companion staircase field $V$ on
  $[0, 2N + 3]$ and regularity of $(g_1, \dots, g_{2N})$.
- `univGFRegular_varF`: universal regularity of $(f_1, \dots, f_{2N})$ in `RatFuncN K N`.
- `univUV_ode1DCe`, `univUV_ode1DCo`, `univUV_ode1DBo_zero`: universal 1D coupling identities.
- `univ_solveGTuple_mu`: involutive identity expressing `varF` via `solveGTuple` at
  $(\varepsilon / c, \mathrm{ratG})$.

## Source correspondence

- Section 2.2 (`\eqref{eqns:ODEs_UV}`): `univV`, `univGFRegular_varF`,
  `univGFRegular_ratG`, `univUV_ode1DCe`, `univUV_ode1DCo`, `univUV_ode1DBo_zero`,
  `seqRatio_univV`, `univ_solveGTuple_mu`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section UniversalWindowAndSpecialization

variable {K : Type*} [Field K] {N : ℕ}

private noncomputable def univAuxADiffTerm (hN : 1 ≤ N) (j : ℕ) : RatFuncN K N :=
  if hj : j < N then
    -(univU (K := K) hN (2 * (j : ℤ) + 1) /
        ((univParams K N).α (2 * (j : ℤ)) * varC K N ^ (4 * j) * univU hN (2 * (j : ℤ)))) *
      (1 - seqRatio (univU hN) (2 * (j : ℤ) + 1) /
        (varAFin K N ⟨2 * j + 1, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2))
  else 0

private noncomputable def univAuxABcRhs (hN : 1 ≤ N) : RatFuncN K N :=
  (univU (K := K) hN (2 * (N : ℤ) + 1) /
      ((univParams K N).α (2 * (N : ℤ)) * varC K N ^ (4 * N) * univU hN 0)) *
    ((univParams K N).α (2 * (N : ℤ)) * (univParams K N).β₀ * varC K N +
      univU hN 0 / univU hN (2 * (N : ℤ)))

private noncomputable def univAuxA0 (hN : 1 ≤ N) : RatFuncN K N :=
  (univAuxABcRhs (K := K) hN - ∑ k : Fin N, univAuxADiffTerm hN k.1) /
    (1 - varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2))

private noncomputable def univAuxA (hN : 1 ≤ N) (k : ℕ) : RatFuncN K N :=
  univAuxA0 (K := K) hN + ∑ j ∈ Finset.range k, univAuxADiffTerm hN j

private noncomputable def univVEven (hN : 1 ≤ N) (k : ℕ) : RatFuncN K N :=
  univAuxA (K := K) hN k *
    (varC K N ^ (4 * (k : ℤ) - 3) * (varC K N - varEps K N / varC K N) *
      univU hN (2 * (k : ℤ))) /
    varEps K N ^ (2 * (k : ℤ) - 3)

private noncomputable def univVOddDen (hN : 1 ≤ N) (k : ℕ) : RatFuncN K N :=
  varC K N ^ 3 * univVEven (K := K) hN k /
      ((varEps K N / varC K N) ^ 3 * univU hN (2 * (k : ℤ) + 1)) -
    varC K N ^ 3 * (varC K N - varEps K N / varC K N) /
      (varEps K N ^ (2 * (k : ℤ)) * (univParams K N).α (2 * (k : ℤ)))

private noncomputable def univVOdd (hN : 1 ≤ N) (k : ℕ) : RatFuncN K N :=
  univU (K := K) hN (2 * (k : ℤ)) / univVOddDen hN k

private noncomputable def univV2N2 (hN : 1 ≤ N) : RatFuncN K N :=
  univU (K := K) hN (2 * (N : ℤ) + 2) * univU hN 1 / univVOdd hN 0

private noncomputable def univV2N3Den (hN : 1 ≤ N) : RatFuncN K N :=
  univV2N2 (K := K) hN / univU hN (2 * (N : ℤ) + 3) -
    (varEps K N / varC K N) ^ 3 * (varC K N - varEps K N / varC K N) /
      (varEps K N ^ 3 * (univParams K N).α 1)

private noncomputable def univV2N3 (hN : 1 ≤ N) : RatFuncN K N :=
  univU (K := K) hN (2 * (N : ℤ) + 2) /
    ((varC K N ^ 3 / (varEps K N / varC K N) ^ 3) * univV2N3Den hN)

/-- Universal 1D companion staircase sequence $V(m)$ on $[0, 2N + 3]$ (extended by $1$ outside). -/
noncomputable def univV (hN : 1 ≤ N) (m : ℤ) : RatFuncN K N :=
  if 0 ≤ m ∧ m ≤ 2 * (N : ℤ) + 1 then
    if Even m then univVEven hN (m.toNat / 2) else univVOdd hN ((m.toNat - 1) / 2)
  else if m = 2 * (N : ℤ) + 2 then univV2N2 hN
  else if m = 2 * (N : ℤ) + 3 then univV2N3 hN
  else 1

private theorem univV_even_eq (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    univV (K := K) hN (2 * (k : ℤ)) = univVEven hN k := by
  have h1 : 0 ≤ 2 * (k : ℤ) ∧ 2 * (k : ℤ) ≤ 2 * (N : ℤ) + 1 := by omega
  have he : Even (2 * (k : ℤ)) := even_two_mul _
  simp only [univV, h1, and_self, he, ↓reduceIte]
  congr 1; omega

private theorem univV_odd_eq (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    univV (K := K) hN (2 * (k : ℤ) + 1) = univVOdd hN k := by
  have h1 : 0 ≤ 2 * (k : ℤ) + 1 ∧ 2 * (k : ℤ) + 1 ≤ 2 * (N : ℤ) + 1 := by omega
  have ho : ¬ Even (2 * (k : ℤ) + 1) := Int.not_even_two_mul_add_one _
  simp only [univV, h1, and_self, ho, ↓reduceIte]
  congr 1; omega

private theorem univV_twoN_add_two (hN : 1 ≤ N) :
    univV (K := K) hN (2 * (N : ℤ) + 2) = univV2N2 hN := by
  simp [univV, show ¬ (2 * (N : ℤ) + 2 ≤ 2 * (N : ℤ) + 1) by omega]

private theorem univV_twoN_add_three (hN : 1 ≤ N) :
    univV (K := K) hN (2 * (N : ℤ) + 3) = univV2N3 hN := by
  simp [univV, show ¬ (2 * (N : ℤ) + 3 ≤ 2 * (N : ℤ) + 1) by omega,
    show (2 * (N : ℤ) + 3) ≠ 2 * (N : ℤ) + 2 by omega]

private theorem univAuxA_diff (hN : 1 ≤ N) (k : ℕ) :
    univAuxA (K := K) hN (k + 1) - univAuxA hN k = univAuxADiffTerm hN k := by
  simp [univAuxA, Finset.sum_range_succ]

private theorem univAuxA_bc (hN : 1 ≤ N) :
    univAuxA (K := K) hN N -
      (varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2)) * univAuxA hN 0 =
      univAuxABcRhs hN := by
  have h0 : univAuxA (K := K) hN 0 = univAuxA0 hN := by simp [univAuxA]
  have hsum : (∑ j ∈ Finset.range N, univAuxADiffTerm (K := K) hN j) =
      ∑ k : Fin N, univAuxADiffTerm hN k.1 :=
    (Fin.sum_univ_eq_sum_range (univAuxADiffTerm hN) N).symm
  have hd : 1 - varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2) ≠ 0 :=
    univ_one_sub_eps_div_c_ne_zero hN
  rw [univAuxA, h0, hsum]
  calc univAuxA0 (K := K) hN + (∑ k : Fin N, univAuxADiffTerm hN k.1) -
        (varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2)) * univAuxA0 hN
      = univAuxA0 hN * (1 - varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2)) +
          ∑ k : Fin N, univAuxADiffTerm hN k.1 := by ring
    _ = univAuxABcRhs hN := by rw [univAuxA0, div_mul_cancel₀ _ hd, sub_add_cancel]

private structure RegVal (p : SymVar N → RatFunc K) where
  loc : Localization (RatFunc.nonvanishingSubmonoid K p)
  frac : RatFuncN K N
  ev : RatFunc K
  frac_eq : RatFunc.nonvanishingToFractionRing K p loc = frac
  ev_eq : RatFunc.evalAtPoint K p loc = ev

private noncomputable def locUnitInv {L : Type*} [Field L] [Algebra K L]
    (p : SymVar N → L) {y : Localization (RatFunc.nonvanishingSubmonoid K p)}
    (hy : RatFunc.evalAtPoint K p y ≠ 0) :
    Localization (RatFunc.nonvanishingSubmonoid K p) :=
  ((RatFunc.isUnit_of_evalAtPoint_ne_zero K p hy).unit⁻¹ : Units _)

private theorem map_locUnitInv {L M F : Type*} [Field L] [Algebra K L] [Field M]
    (p : SymVar N → L) [FunLike F (Localization (RatFunc.nonvanishingSubmonoid K p)) M]
    [RingHomClass F (Localization (RatFunc.nonvanishingSubmonoid K p)) M] (φ : F)
    {y : Localization (RatFunc.nonvanishingSubmonoid K p)}
    (hy : RatFunc.evalAtPoint K p y ≠ 0) :
    φ (locUnitInv p hy) = (φ y)⁻¹ := by
  have hmul : y * locUnitInv p hy = 1 := IsUnit.mul_val_inv _
  have hφ : φ y * φ (locUnitInv p hy) = 1 := by rw [← map_mul, hmul, map_one]
  exact eq_inv_of_mul_eq_one_right hφ

private noncomputable def RegVal.const (p : SymVar N → RatFunc K) (c : K) : RegVal (K := K) p :=
  { loc := algebraMap K _ c
    frac := algebraMap K _ c
    ev := algebraMap K _ c
    frac_eq := AlgHom.commutes _ c
    ev_eq := AlgHom.commutes _ c }

private noncomputable def RegVal.one (p : SymVar N → RatFunc K) : RegVal (K := K) p :=
  { loc := 1, frac := 1, ev := 1, frac_eq := map_one _, ev_eq := map_one _ }

private noncomputable def RegVal.var (p : SymVar N → RatFunc K) (v : SymVar N) :
    RegVal (K := K) p :=
  { loc := algebraMap (MvPolynomial (SymVar N) K) _ (MvPolynomial.X v)
    frac := RatFunc.mvX K v
    ev := p v
    frac_eq := RatFunc.nonvanishingToFractionRing_algebraMap K p _
    ev_eq := by simp [RatFunc.evalAtPoint_algebraMap] }

private noncomputable def RegVal.add {p : SymVar N → RatFunc K} (x y : RegVal p) : RegVal p :=
  { loc := x.loc + y.loc, frac := x.frac + y.frac, ev := x.ev + y.ev
    frac_eq := by rw [map_add, x.frac_eq, y.frac_eq]
    ev_eq := by rw [map_add, x.ev_eq, y.ev_eq] }

private noncomputable def RegVal.sub {p : SymVar N → RatFunc K} (x y : RegVal p) : RegVal p :=
  { loc := x.loc - y.loc, frac := x.frac - y.frac, ev := x.ev - y.ev
    frac_eq := by rw [map_sub, x.frac_eq, y.frac_eq]
    ev_eq := by rw [map_sub, x.ev_eq, y.ev_eq] }

private noncomputable def RegVal.neg {p : SymVar N → RatFunc K} (x : RegVal p) : RegVal p :=
  { loc := -x.loc, frac := -x.frac, ev := -x.ev
    frac_eq := by rw [map_neg, x.frac_eq]
    ev_eq := by rw [map_neg, x.ev_eq] }

private noncomputable def RegVal.mul {p : SymVar N → RatFunc K} (x y : RegVal p) : RegVal p :=
  { loc := x.loc * y.loc, frac := x.frac * y.frac, ev := x.ev * y.ev
    frac_eq := by rw [map_mul, x.frac_eq, y.frac_eq]
    ev_eq := by rw [map_mul, x.ev_eq, y.ev_eq] }

private noncomputable def RegVal.pow {p : SymVar N → RatFunc K} (x : RegVal p) (n : ℕ) :
    RegVal p :=
  { loc := x.loc ^ n, frac := x.frac ^ n, ev := x.ev ^ n
    frac_eq := by rw [map_pow, x.frac_eq]
    ev_eq := by rw [map_pow, x.ev_eq] }

private noncomputable def RegVal.div {p : SymVar N → RatFunc K} (x y : RegVal p)
    (hy : y.ev ≠ 0) : RegVal p :=
  have hy' : RatFunc.evalAtPoint K p y.loc ≠ 0 := y.ev_eq.symm ▸ hy
  { loc := x.loc * locUnitInv p hy'
    frac := x.frac / y.frac
    ev := x.ev / y.ev
    frac_eq := by
      rw [map_mul, x.frac_eq, map_locUnitInv p _ hy', y.frac_eq, div_eq_mul_inv]
    ev_eq := by
      rw [map_mul, x.ev_eq, map_locUnitInv p _ hy', y.ev_eq, div_eq_mul_inv] }

private noncomputable def RegVal.zpow {p : SymVar N → RatFunc K} (x : RegVal p)
    (hx : x.ev ≠ 0) : ℤ → RegVal p
  | Int.ofNat n => x.pow n
  | Int.negSucc n => (RegVal.one p).div (x.pow (n + 1)) (pow_ne_zero _ hx)

private theorem RegVal.zpow_frac {p : SymVar N → RatFunc K} (x : RegVal p) (hx : x.ev ≠ 0)
    (m : ℤ) : (x.zpow hx m).frac = x.frac ^ m := by
  cases m with
  | ofNat n => rfl
  | negSucc n => change 1 / x.frac ^ (n + 1) = x.frac ^ Int.negSucc n; rw [one_div, zpow_negSucc]

private theorem RegVal.zpow_ev {p : SymVar N → RatFunc K} (x : RegVal p) (hx : x.ev ≠ 0)
    (m : ℤ) : (x.zpow hx m).ev = x.ev ^ m := by
  cases m with
  | ofNat n => rfl
  | negSucc n => change 1 / x.ev ^ (n + 1) = x.ev ^ Int.negSucc n; rw [one_div, zpow_negSucc]

private noncomputable def RegVal.finProd {p : SymVar N → RatFunc K} {m : ℕ}
    (g : Fin m → RegVal p) : RegVal p :=
  { loc := ∏ i : Fin m, (g i).loc
    frac := ∏ i : Fin m, (g i).frac
    ev := ∏ i : Fin m, (g i).ev
    frac_eq := by rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ (g i).frac_eq
    ev_eq := by rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ (g i).ev_eq }

private noncomputable def RegVal.rangeSum {p : SymVar N → RatFunc K} (k : ℕ)
    (g : ℕ → RegVal p) : RegVal p :=
  { loc := ∑ j ∈ Finset.range k, (g j).loc
    frac := ∑ j ∈ Finset.range k, (g j).frac
    ev := ∑ j ∈ Finset.range k, (g j).ev
    frac_eq := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (g j).frac_eq
    ev_eq := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (g j).ev_eq }

private theorem RegVal.frac_ne_zero {p : SymVar N → RatFunc K} (x : RegVal p) (hx : x.ev ≠ 0) :
    x.frac ≠ 0 := by
  rw [← x.frac_eq]
  exact RatFunc.nonvanishingToFractionRing_ne_zero_of_evalAtPoint_ne_zero K p (x.ev_eq.symm ▸ hx)

private theorem ratFunc_poly_ne_zero_of_eval_zero {P : Polynomial K}
    (h : Polynomial.eval 0 P ≠ 0) : algebraMap (Polynomial K) (RatFunc K) P ≠ 0 := fun h0 ↦
  h (by rw [(map_eq_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp h0,
    Polynomial.eval_zero])

private theorem ratFunc_X_ne_zero : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero

private theorem ratFunc_X_sq_add_one_ne_zero : (RatFunc.X : RatFunc K) ^ 2 + 1 ≠ 0 := by
  have h := ratFunc_poly_ne_zero_of_eval_zero (K := K) (P := Polynomial.X ^ 2 + 1) (by simp)
  simpa [map_add, map_pow, map_one, RatFunc.algebraMap_X] using h

private theorem ratFunc_X_pow_sub_one_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (RatFunc.X : RatFunc K) ^ m - 1 ≠ 0 := by
  have h := ratFunc_poly_ne_zero_of_eval_zero (K := K) (P := Polynomial.X ^ m - 1)
    (by simp [zero_pow hm])
  simpa [map_sub, map_pow, map_one, RatFunc.algebraMap_X] using h

private theorem ratFunc_one_sub_X_pow_ne_zero {m : ℕ} (hm : m ≠ 0) :
    1 - (RatFunc.X : RatFunc K) ^ m ≠ 0 := fun h0 ↦
  ratFunc_X_pow_sub_one_ne_zero hm (by linear_combination -h0)

private theorem ratFunc_X_sub_inv_ne_zero (hN : 1 ≤ N) :
    (RatFunc.X : RatFunc K) - ((RatFunc.X : RatFunc K) ^ (2 * N + 1) * RatFunc.X)⁻¹ ≠ 0 := by
  intro h0
  have hX := ratFunc_X_ne_zero (K := K)
  have hm := congrArg (· * ((RatFunc.X : RatFunc K) ^ (2 * N + 1) * RatFunc.X)) h0
  rw [sub_mul, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hX) hX), zero_mul,
    show (RatFunc.X : RatFunc K) * (RatFunc.X ^ (2 * N + 1) * RatFunc.X) =
      RatFunc.X ^ (2 * N + 3) by rw [← pow_succ, ← pow_succ']] at hm
  exact ratFunc_X_pow_sub_one_ne_zero (by omega) hm

private theorem ratFunc_two_X_pow_quad_ne_zero (hN : 1 ≤ N) :
    2 * (RatFunc.X : RatFunc K) ^ (4 * N ^ 2 - 3) + RatFunc.X ^ 2 - 1 ≠ 0 := by
  have hm : 4 * N ^ 2 - 3 ≠ 0 := by
    have hge : 1 ≤ N ^ 2 := by nlinarith
    omega
  have h := ratFunc_poly_ne_zero_of_eval_zero (K := K)
    (P := 2 * Polynomial.X ^ (4 * N ^ 2 - 3) + Polynomial.X ^ 2 - 1) (by simp [zero_pow hm])
  simpa [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_X] using h

private noncomputable def specB (N : ℕ) : RatFunc K :=
  -((RatFunc.X : RatFunc K) ^ (4 * N ^ 2) + RatFunc.X ^ 5) /
    (RatFunc.X ^ (4 * N ^ 2 + 1) * (RatFunc.X ^ 2 + 1))

private noncomputable def specPoint (N : ℕ) : SymVar N → RatFunc K
  | SymVar.a _ => 1
  | SymVar.b => specB N
  | SymVar.c => RatFunc.X
  | SymVar.t => RatFunc.X
  | SymVar.f _ => 1

/-- Universal regularity `GFRegular N (varAFin K N) (varC K N) (varF K N)` in `RatFuncN K N`. -/
theorem univGFRegular_varF : GFRegular N (varAFin K N) (varC K N) (varF K N) := by
  rw [gfRegular_def]
  refine ⟨varF_ne_zero, fun k ↦ ⟨?_, ?_⟩⟩
  · let p := specPoint (K := K) N
    let ak := RegVal.var p (SymVar.a ⟨2 * k.1, by omega⟩)
    let c := RegVal.var p SymVar.c
    let fk := RegVal.var p (SymVar.f ⟨2 * k.1, by omega⟩)
    let r := ((ak.pow (2 * N + 1)).mul (c.pow 2)).sub fk
    have hf : r.frac = varAFin K N ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 -
        varF K N ⟨2 * k.1, by omega⟩ := by rfl
    rw [← hf]
    apply r.frac_ne_zero
    change (1 : RatFunc K) ^ (2 * N + 1) * RatFunc.X ^ 2 - 1 ≠ 0
    simpa using ratFunc_X_pow_sub_one_ne_zero (K := K) (m := 2) (by omega)
  · let p := specPoint (K := K) N
    let ak := RegVal.var p (SymVar.a ⟨2 * k.1 + 1, by omega⟩)
    let c := RegVal.var p SymVar.c
    let fk := RegVal.var p (SymVar.f ⟨2 * k.1 + 1, by omega⟩)
    let r := (RegVal.one p).sub (((ak.pow (2 * N + 1)).mul (c.pow 2)).mul fk)
    have hf : r.frac = 1 - varAFin K N ⟨2 * k.1 + 2, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2 *
        varF K N ⟨2 * k.1 + 1, by omega⟩ := by rfl
    rw [← hf]
    apply r.frac_ne_zero
    change (1 : RatFunc K) - 1 ^ (2 * N + 1) * RatFunc.X ^ 2 * 1 ≠ 0
    simpa using ratFunc_one_sub_X_pow_ne_zero (K := K) (m := 2) (by omega)

private noncomputable def specE (N : ℕ) : RatFunc K := (RatFunc.X : RatFunc K) ^ (2 * N + 1)

private noncomputable def specDelta (N : ℕ) : RatFunc K := (specE (K := K) N)⁻¹ / RatFunc.X

private theorem specE_ne_zero : specE (K := K) N ≠ 0 := pow_ne_zero _ ratFunc_X_ne_zero

private theorem specDelta_ne_zero : specDelta (K := K) N ≠ 0 :=
  div_ne_zero (inv_ne_zero specE_ne_zero) ratFunc_X_ne_zero

private theorem specX_sub_specDelta_ne_zero (hN : 1 ≤ N) :
    (RatFunc.X : RatFunc K) - specDelta N ≠ 0 := by
  rw [specDelta, specE, div_eq_mul_inv, ← mul_inv]
  exact ratFunc_X_sub_inv_ne_zero (K := K) hN

private noncomputable def rvC : RegVal (specPoint (K := K) N) :=
  RegVal.var (specPoint N) SymVar.c

private theorem rvC_ev_ne_zero : (rvC (K := K) (N := N)).ev ≠ 0 := by
  change (RatFunc.X : RatFunc K) ≠ 0; exact ratFunc_X_ne_zero

private noncomputable def rvT : RegVal (specPoint (K := K) N) :=
  RegVal.var (specPoint N) SymVar.t

private noncomputable def rvB : RegVal (specPoint (K := K) N) :=
  RegVal.var (specPoint N) SymVar.b

private noncomputable def rvEps : RegVal (specPoint (K := K) N) :=
  (RegVal.one (specPoint N)).div (rvT.pow (2 * N + 1)) (pow_ne_zero _ (ratFunc_X_ne_zero (K := K)))

private theorem rvEps_frac : (rvEps (K := K) (N := N)).frac = varEps K N := by
  change 1 / varT K N ^ (2 * N + 1) = varT K N ^ (-(2 * (N : ℤ) + 1))
  rw [one_div, show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
    zpow_natCast]

private theorem rvEps_ev : (rvEps (K := K) (N := N)).ev = (specE N)⁻¹ := by
  change 1 / (RatFunc.X : RatFunc K) ^ (2 * N + 1) = (specE N)⁻¹; rw [one_div, specE]

private theorem rvEps_ev_ne_zero : (rvEps (K := K) (N := N)).ev ≠ 0 := by
  rw [rvEps_ev]; exact inv_ne_zero specE_ne_zero

private noncomputable def rvDelta : RegVal (specPoint (K := K) N) :=
  rvEps.div rvC rvC_ev_ne_zero

private theorem rvDelta_frac : (rvDelta (K := K) (N := N)).frac = varEps K N / varC K N := by
  change rvEps.frac / rvC.frac = _; rw [rvEps_frac]; rfl

private theorem rvDelta_ev : (rvDelta (K := K) (N := N)).ev = specDelta N := by
  change rvEps.ev / rvC.ev = _; rw [rvEps_ev]; rfl

private noncomputable def rvBeta0 : RegVal (specPoint (K := K) N) :=
  rvB.div (RegVal.finProd fun k : Fin (2 * N) ↦
    (RegVal.var (specPoint N) (SymVar.a k)).pow (2 * N - k.1))
    (by
      change (∏ _ : Fin (2 * N), (1 : RatFunc K) ^ _) ≠ 0
      exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ one_ne_zero)

private theorem rvBeta0_frac : (rvBeta0 (K := K) (N := N)).frac = (univParams K N).β₀ :=
  univParams_β₀.symm

private theorem rvBeta0_ev : (rvBeta0 (K := K) (N := N)).ev = specB N := by
  change specB N / ∏ k : Fin (2 * N), (1 : RatFunc K) ^ (2 * N - k.1) = specB N; simp

private noncomputable def rvAlphaNat {m : ℕ} (hm : m ≤ 2 * N) : RegVal (specPoint (K := K) N) :=
  RegVal.finProd fun k : Fin m ↦
    (RegVal.var (specPoint N) (SymVar.a ⟨k.1, by omega⟩)).pow (2 * N + 1)

private theorem univParams_α_nat :
    ∀ m : ℕ, (univParams K N).α m =
      ∏ k : Fin m, varAExt K N ((k.1 : ℤ) + 1) ^ (2 * N + 1)
  | 0 => by simp [univParams_α_zero]
  | m + 1 => by
    rw [Nat.cast_add, Nat.cast_one, univParams_α_add_one, univParams_α_nat m,
      Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

private theorem rvAlphaNat_frac {m : ℕ} (hm : m ≤ 2 * N) :
    (rvAlphaNat (K := K) (N := N) hm).frac = (univParams K N).α m := by
  rw [univParams_α_nat]
  change (∏ k : Fin m, varA K N ⟨k.1, by omega⟩ ^ (2 * N + 1)) =
    ∏ k : Fin m, varAExt K N ((k.1 : ℤ) + 1) ^ (2 * N + 1)
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [varAExt_succ_nat ⟨k.1, by omega⟩]

private theorem rvAlphaNat_ev {m : ℕ} (hm : m ≤ 2 * N) :
    (rvAlphaNat (K := K) (N := N) hm).ev = 1 := by
  change (∏ _ : Fin m, (1 : RatFunc K) ^ (2 * N + 1)) = 1; simp

private noncomputable def rvUWin (hN : 1 ≤ N) :
    ∀ m : ℕ, m ≤ 2 * N + 1 → RegVal (specPoint (K := K) N)
  | 0, _ => RegVal.one (specPoint N)
  | 1, _ => RegVal.one (specPoint N)
  | m + 2, hm =>
    (rvUWin hN m (by omega)).div
      (RegVal.var (specPoint N) (SymVar.f ⟨m, by omega⟩)) one_ne_zero

private theorem rvUWin_ev (hN : 1 ≤ N) :
    ∀ m : ℕ, (hm : m ≤ 2 * N + 1) → (rvUWin (K := K) hN m hm).ev = 1
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, hm => by
    change (rvUWin hN m (by omega)).ev / 1 = 1
    rw [rvUWin_ev hN m (by omega), div_one]

private theorem rvUWin_frac (hN : 1 ≤ N) :
    ∀ m : ℕ, (hm : m ≤ 2 * N + 1) → (rvUWin (K := K) hN m hm).frac = univU hN m
  | 0, _ => (univU_zero (K := K) hN).symm
  | 1, _ => (univU_one (K := K) hN).symm
  | m + 2, hm => by
    change (rvUWin hN m (by omega)).frac / varF K N ⟨m, by omega⟩ =
      univU (K := K) hN ((m + 2 : ℕ) : ℤ)
    have hsr := seqRatio_univU (K := K) hN ((m : ℤ) + 1)
    rw [seqRatio_apply, show (m : ℤ) + 1 - 1 = (m : ℤ) by ring,
      show (m : ℤ) + 1 + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at hsr
    have hstep : univU (K := K) hN ((m + 2 : ℕ) : ℤ) =
        univU hN m / ratF hN ((m : ℤ) + 1) := by
      rw [eq_div_iff (ratF_ne_zero hN _), ← hsr,
        mul_div_cancel₀ _ (univU_ne_zero (K := K) hN _)]
    rw [rvUWin_frac hN m (by omega), hstep, ratF_natCast hN ⟨m, by omega⟩]

private noncomputable def rvAuxADiffTerm (hN : 1 ≤ N) (j : ℕ) : RegVal (specPoint (K := K) N) :=
  if hj : j < N then
    let u2j1 := rvUWin (K := K) hN (2 * j + 1) (by omega)
    let u2j := rvUWin (K := K) hN (2 * j) (by omega)
    let al := rvAlphaNat (K := K) (N := N) (m := 2 * j) (by omega)
    let den1 := (al.mul (rvC.pow (4 * j))).mul u2j
    have hden1 : den1.ev ≠ 0 := by
      change (al.ev * (RatFunc.X : RatFunc K) ^ (4 * j)) * u2j.ev ≠ 0
      rw [rvAlphaNat_ev, rvUWin_ev]
      exact mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero _ (ratFunc_X_ne_zero (K := K))))
        one_ne_zero
    let aodd := RegVal.var (specPoint (K := K) N) (SymVar.a ⟨2 * j, by omega⟩)
    let fodd := RegVal.var (specPoint (K := K) N) (SymVar.f ⟨2 * j, by omega⟩)
    let den2 := (aodd.pow (2 * N + 1)).mul (rvC.pow 2)
    have hden2 : den2.ev ≠ 0 := by
      change (1 : RatFunc K) ^ (2 * N + 1) * RatFunc.X ^ 2 ≠ 0
      exact mul_ne_zero (pow_ne_zero _ one_ne_zero) (pow_ne_zero 2 (ratFunc_X_ne_zero (K := K)))
    ((u2j1.div den1 hden1).neg).mul ((RegVal.one _).sub (fodd.div den2 hden2))
  else RegVal.const (specPoint N) 0

private theorem rvAuxADiffTerm_frac (hN : 1 ≤ N) (j : ℕ) :
    (rvAuxADiffTerm (K := K) hN j).frac = univAuxADiffTerm hN j := by
  dsimp only [rvAuxADiffTerm, univAuxADiffTerm]
  split_ifs with hj
  · change -((rvUWin hN (2 * j + 1) _).frac /
        (((rvAlphaNat _).frac * varC K N ^ (4 * j)) * (rvUWin hN (2 * j) _).frac)) *
      (1 - varF K N ⟨2 * j, by omega⟩ / (varA K N ⟨2 * j, by omega⟩ ^ (2 * N + 1) * varC K N ^ 2)) =
      _
    rw [rvUWin_frac, rvUWin_frac, rvAlphaNat_frac, seqRatio_univU,
      show (2 * (j : ℤ) + 1) = ((2 * j : ℕ) : ℤ) + 1 by push_cast; ring,
      ratF_natCast hN ⟨2 * j, by omega⟩]
    push_cast; rfl
  · exact map_zero _

private theorem rvAuxADiffTerm_ev (hN : 1 ≤ N) {j : ℕ} (hj : j < N) :
    (rvAuxADiffTerm (K := K) hN j).ev =
      -(1 / ((RatFunc.X : RatFunc K) ^ 4) ^ j) * (1 - 1 / RatFunc.X ^ 2) := by
  dsimp only [rvAuxADiffTerm]; simp only [hj, ↓reduceDIte]
  change -((rvUWin hN (2 * j + 1) _).ev /
      (((rvAlphaNat _).ev * (RatFunc.X : RatFunc K) ^ (4 * j)) * (rvUWin hN (2 * j) _).ev)) *
    (1 - 1 / ((1 : RatFunc K) ^ (2 * N + 1) * RatFunc.X ^ 2)) = _
  rw [rvUWin_ev, rvUWin_ev, rvAlphaNat_ev, pow_mul]; simp

private noncomputable def rvAuxABcRhs (hN : 1 ≤ N) : RegVal (specPoint (K := K) N) :=
  let u2N1 := rvUWin (K := K) hN (2 * N + 1) le_rfl
  let u2N := rvUWin (K := K) hN (2 * N) (by omega)
  let u0 := rvUWin (K := K) hN 0 (by omega)
  let al := rvAlphaNat (K := K) (N := N) (m := 2 * N) le_rfl
  let den := (al.mul (rvC.pow (4 * N))).mul u0
  have hden : den.ev ≠ 0 := by
    change (al.ev * (RatFunc.X : RatFunc K) ^ (4 * N)) * u0.ev ≠ 0
    rw [rvAlphaNat_ev, rvUWin_ev]
    exact mul_ne_zero (mul_ne_zero one_ne_zero (pow_ne_zero _ (ratFunc_X_ne_zero (K := K))))
      one_ne_zero
  have hu2N : u2N.ev ≠ 0 := by rw [rvUWin_ev]; exact one_ne_zero
  (u2N1.div den hden).mul (((al.mul rvBeta0).mul rvC).add (u0.div u2N hu2N))

private theorem rvAuxABcRhs_frac (hN : 1 ≤ N) :
    (rvAuxABcRhs (K := K) hN).frac = univAuxABcRhs hN := by
  dsimp only [rvAuxABcRhs, univAuxABcRhs]
  change ((rvUWin hN (2 * N + 1) _).frac /
      (((rvAlphaNat _).frac * varC K N ^ (4 * N)) * (rvUWin hN 0 _).frac)) *
    (((rvAlphaNat _).frac * rvBeta0.frac * varC K N) +
      (rvUWin hN 0 _).frac / (rvUWin hN (2 * N) _).frac) = _
  rw [rvUWin_frac, rvUWin_frac, rvUWin_frac, rvAlphaNat_frac, rvBeta0_frac]
  push_cast; rfl

private theorem rvAuxABcRhs_ev (hN : 1 ≤ N) :
    (rvAuxABcRhs (K := K) hN).ev =
      (specB N * RatFunc.X + 1) / ((RatFunc.X : RatFunc K) ^ 4) ^ N := by
  dsimp only [rvAuxABcRhs]
  change ((rvUWin hN (2 * N + 1) _).ev /
      (((rvAlphaNat _).ev * (RatFunc.X : RatFunc K) ^ (4 * N)) * (rvUWin hN 0 _).ev)) *
    (((rvAlphaNat _).ev * rvBeta0.ev * RatFunc.X) +
      (rvUWin hN 0 _).ev / (rvUWin hN (2 * N) _).ev) = _
  rw [rvUWin_ev, rvUWin_ev, rvUWin_ev, rvAlphaNat_ev, rvBeta0_ev, pow_mul]
  have hX4 : ((RatFunc.X : RatFunc K) ^ 4) ^ N ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ ratFunc_X_ne_zero)
  field_simp

private noncomputable def rvOneSubEpsDivC (_hN : 1 ≤ N) : RegVal (specPoint (K := K) N) :=
  let num := (rvEps (K := K) (N := N)).zpow rvEps_ev_ne_zero (2 * (N : ℤ) - 1)
  let den := (rvC (K := K) (N := N)).zpow rvC_ev_ne_zero (4 * (N : ℤ) - 2)
  have hden : den.ev ≠ 0 := by rw [RegVal.zpow_ev]; exact zpow_ne_zero _ rvC_ev_ne_zero
  (RegVal.one _).sub (num.div den hden)

private theorem rvOneSubEpsDivC_frac (hN : 1 ≤ N) :
    (rvOneSubEpsDivC (K := K) hN).frac =
      1 - varEps K N ^ (2 * (N : ℤ) - 1) / varC K N ^ (4 * (N : ℤ) - 2) := by
  change 1 - (rvEps.zpow rvEps_ev_ne_zero _).frac / (rvC.zpow rvC_ev_ne_zero _).frac = _
  rw [RegVal.zpow_frac, RegVal.zpow_frac, rvEps_frac]; rfl

private theorem rvOneSubEpsDivC_ev_eq (hN : 1 ≤ N) :
    (rvOneSubEpsDivC (K := K) hN).ev =
      1 - (RatFunc.X : RatFunc K) ^ 3 /
        ((RatFunc.X : RatFunc K) ^ (4 * N ^ 2) * ((RatFunc.X : RatFunc K) ^ 4) ^ N) := by
  change 1 - (rvEps.zpow rvEps_ev_ne_zero _).ev / (rvC.zpow rvC_ev_ne_zero _).ev = _
  rw [RegVal.zpow_ev, RegVal.zpow_ev, rvEps_ev]; change 1 - ((specE N)⁻¹) ^ (2 * (N : ℤ) - 1) /
    (RatFunc.X : RatFunc K) ^ (4 * (N : ℤ) - 2) = _
  have h1 : 2 * (N : ℤ) - 1 = ((2 * N - 1 : ℕ) : ℤ) := by omega
  have h2 : 4 * (N : ℤ) - 2 = ((4 * N - 2 : ℕ) : ℤ) := by omega
  rw [h1, h2, zpow_natCast, zpow_natCast, inv_pow, specE, ← pow_mul, ← pow_mul]
  have hp1 : (2 * N + 1) * (2 * N - 1) + 1 = 4 * N ^ 2 := by
    zify [show 1 ≤ 2 * N by omega]; ring
  have hp2 : (4 * N - 2) + 2 = 4 * N := by omega
  have hX := ratFunc_X_ne_zero (K := K)
  congr 1
  rw [div_eq_div_iff (pow_ne_zero _ hX) (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ hX)),
    inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hX)]
  calc (RatFunc.X : RatFunc K) ^ (4 * N ^ 2) * RatFunc.X ^ (4 * N)
      = RatFunc.X ^ ((2 * N + 1) * (2 * N - 1) + 1) * RatFunc.X ^ ((4 * N - 2) + 2) := by
          rw [hp1, hp2]
    _ = RatFunc.X ^ ((2 * N + 1) * (2 * N - 1)) * (RatFunc.X ^ 3 * RatFunc.X ^ (4 * N - 2)) := by
          simp only [pow_add]; ring

private theorem rvOneSubEpsDivC_ev_ne_zero (hN : 1 ≤ N) :
    (rvOneSubEpsDivC (K := K) hN).ev ≠ 0 := by
  rw [rvOneSubEpsDivC_ev_eq hN, ← pow_mul, ← pow_add]
  have hge : 3 < 4 * N ^ 2 + 4 * N := by nlinarith
  have hX := ratFunc_X_ne_zero (K := K)
  rw [show (RatFunc.X : RatFunc K) ^ 3 / RatFunc.X ^ (4 * N ^ 2 + 4 * N) =
    (RatFunc.X ^ (4 * N ^ 2 + 4 * N - 3))⁻¹ by
      rw [div_eq_iff (pow_ne_zero _ hX), eq_comm, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hX),
        ← pow_add, show 4 * N ^ 2 + 4 * N - 3 + 3 = 4 * N ^ 2 + 4 * N by omega]]
  intro h0
  have hm := congrArg (· * (RatFunc.X : RatFunc K) ^ (4 * N ^ 2 + 4 * N - 3)) h0
  rw [sub_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hX), zero_mul] at hm
  exact ratFunc_X_pow_sub_one_ne_zero (by omega) hm

private noncomputable def rvAuxA0 (hN : 1 ≤ N) : RegVal (specPoint (K := K) N) :=
  ((rvAuxABcRhs hN).sub (RegVal.rangeSum N (rvAuxADiffTerm hN))).div
    (rvOneSubEpsDivC hN) (rvOneSubEpsDivC_ev_ne_zero hN)

private noncomputable def rvAuxA (hN : 1 ≤ N) (k : ℕ) : RegVal (specPoint (K := K) N) :=
  (rvAuxA0 hN).add (RegVal.rangeSum k (rvAuxADiffTerm hN))

private theorem rvAuxA_frac (hN : 1 ≤ N) (k : ℕ) :
    (rvAuxA (K := K) hN k).frac = univAuxA hN k := by
  have hsumN : (RegVal.rangeSum N (rvAuxADiffTerm (K := K) hN)).frac =
      ∑ i : Fin N, univAuxADiffTerm hN i.1 := by
    change (∑ j ∈ Finset.range N, (rvAuxADiffTerm hN j).frac) = _
    rw [Finset.sum_congr rfl fun j _ ↦ rvAuxADiffTerm_frac hN j]
    exact (Fin.sum_univ_eq_sum_range (univAuxADiffTerm hN) N).symm
  have h0 : (rvAuxA0 (K := K) hN).frac = univAuxA0 hN := by
    change ((rvAuxABcRhs hN).frac - (RegVal.rangeSum N (rvAuxADiffTerm hN)).frac) /
      (rvOneSubEpsDivC hN).frac = _
    rw [rvAuxABcRhs_frac, hsumN, rvOneSubEpsDivC_frac]; rfl
  change (rvAuxA0 hN).frac + ∑ j ∈ Finset.range k, (rvAuxADiffTerm hN j).frac = _
  rw [h0, Finset.sum_congr rfl fun j _ ↦ rvAuxADiffTerm_frac hN j]; rfl

private theorem rvAuxA_rangeSum_ev (hN : 1 ≤ N) :
    ∀ k : ℕ, k ≤ N →
      (RegVal.rangeSum k (rvAuxADiffTerm (K := K) hN)).ev =
        (RatFunc.X : RatFunc K) ^ 2 / (((RatFunc.X : RatFunc K) ^ 4) ^ k * (RatFunc.X ^ 2 + 1)) -
          RatFunc.X ^ 2 / (RatFunc.X ^ 2 + 1)
  | 0, _ => by dsimp only [RegVal.rangeSum]; simp
  | k + 1, hk => by
    dsimp only [RegVal.rangeSum]
    rw [Finset.sum_range_succ]
    change (RegVal.rangeSum k (rvAuxADiffTerm (K := K) hN)).ev +
      (rvAuxADiffTerm (K := K) hN k).ev = _
    rw [rvAuxA_rangeSum_ev hN k (by omega), rvAuxADiffTerm_ev hN (by omega), pow_succ]
    have hX := ratFunc_X_ne_zero (K := K)
    have hX4k : ((RatFunc.X : RatFunc K) ^ 4) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hX)
    have hX21 := ratFunc_X_sq_add_one_ne_zero (K := K)
    field_simp; ring

private theorem rvAuxA0_ev (hN : 1 ≤ N) :
    (rvAuxA0 (K := K) hN).ev = (RatFunc.X : RatFunc K) ^ 2 / (RatFunc.X ^ 2 + 1) := by
  change ((rvAuxABcRhs hN).ev - (RegVal.rangeSum N (rvAuxADiffTerm hN)).ev) /
    (rvOneSubEpsDivC hN).ev = _
  rw [rvAuxABcRhs_ev hN, rvAuxA_rangeSum_ev hN N le_rfl, rvOneSubEpsDivC_ev_eq hN, specB]
  set A : RatFunc K := (RatFunc.X : RatFunc K) ^ (4 * N ^ 2)
  set B : RatFunc K := ((RatFunc.X : RatFunc K) ^ 4) ^ N
  have hX := ratFunc_X_ne_zero (K := K)
  have hA : A ≠ 0 := pow_ne_zero _ hX
  have hB : B ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hX)
  have hX21 := ratFunc_X_sq_add_one_ne_zero (K := K)
  have hden := rvOneSubEpsDivC_ev_ne_zero (K := K) hN
  rw [rvOneSubEpsDivC_ev_eq hN] at hden
  have hAB : A * B - (RatFunc.X : RatFunc K) ^ 3 ≠ 0 := fun h0 ↦
    hden (by
      change 1 - (RatFunc.X : RatFunc K) ^ 3 / (A * B) = 0
      rw [← sub_eq_zero.mp h0, div_self (mul_ne_zero hA hB), sub_self])
  have h4N2 : (RatFunc.X : RatFunc K) ^ (4 * N ^ 2 + 1) = A * RatFunc.X := pow_succ _ _
  rw [h4N2]
  field_simp; ring

private theorem rvAuxA_ev (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvAuxA (K := K) hN k).ev =
      (RatFunc.X : RatFunc K) ^ 2 / (((RatFunc.X : RatFunc K) ^ 4) ^ k * (RatFunc.X ^ 2 + 1)) := by
  change (rvAuxA0 hN).ev + (RegVal.rangeSum k (rvAuxADiffTerm hN)).ev = _
  rw [rvAuxA0_ev hN, rvAuxA_rangeSum_ev hN k hk]; ring

private noncomputable def rvVEven (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    RegVal (specPoint (K := K) N) :=
  let cpow := (rvC (K := K) (N := N)).zpow rvC_ev_ne_zero (4 * (k : ℤ) - 3)
  let epow := (rvEps (K := K) (N := N)).zpow rvEps_ev_ne_zero (2 * (k : ℤ) - 3)
  have hepow : epow.ev ≠ 0 := by rw [RegVal.zpow_ev]; exact zpow_ne_zero _ rvEps_ev_ne_zero
  (((rvAuxA hN k).mul ((cpow.mul (rvC.sub rvDelta)).mul (rvUWin hN (2 * k) (by omega)))).div
    epow hepow)

private theorem rvVEven_frac (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVEven (K := K) hN hk).frac = univVEven hN k := by
  dsimp only [rvVEven, univVEven]
  have hrc : (rvC (K := K) (N := N)).frac = varC K N := rfl
  change ((rvAuxA hN k).frac * (((rvC.zpow rvC_ev_ne_zero _).frac * (varC K N - rvDelta.frac)) *
    (rvUWin hN (2 * k) _).frac)) / (rvEps.zpow rvEps_ev_ne_zero _).frac = _
  rw [rvAuxA_frac, RegVal.zpow_frac, hrc, rvDelta_frac, rvUWin_frac, RegVal.zpow_frac, rvEps_frac]
  push_cast; ring_nf

private theorem rvVEven_ev (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVEven (K := K) hN hk).ev =
      (specE (K := K) N ^ 2) ^ k * (RatFunc.X - specDelta N) /
        (specE N ^ 3 * RatFunc.X * (RatFunc.X ^ 2 + 1)) := by
  dsimp only [rvVEven]
  change ((rvAuxA hN k).ev * (((rvC.zpow rvC_ev_ne_zero _).ev * (RatFunc.X - rvDelta.ev)) *
    (rvUWin hN (2 * k) _).ev)) / (rvEps.zpow rvEps_ev_ne_zero _).ev = _
  rw [rvAuxA_ev hN hk, RegVal.zpow_ev, rvDelta_ev, rvUWin_ev, RegVal.zpow_ev, rvEps_ev]
  have hX := ratFunc_X_ne_zero (K := K)
  have hE := specE_ne_zero (K := K) (N := N)
  have hcp : (RatFunc.X : RatFunc K) ^ (4 * (k : ℤ) - 3) =
      ((RatFunc.X : RatFunc K) ^ 4) ^ k / RatFunc.X ^ 3 := by
    rw [zpow_sub₀ hX, show (4 : ℤ) * k = ((4 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      zpow_ofNat, pow_mul]
  have hep : ((specE (K := K) N)⁻¹) ^ (2 * (k : ℤ) - 3) =
      specE N ^ 3 / (specE N ^ 2) ^ k := by
    rw [inv_zpow, ← zpow_neg, show -(2 * (k : ℤ) - 3) = (3 : ℤ) - ((2 * k : ℕ) : ℤ) by
      push_cast; ring, zpow_sub₀ hE, zpow_ofNat, zpow_natCast, pow_mul]
  change (RatFunc.X ^ 2 / ((RatFunc.X ^ 4) ^ k * (RatFunc.X ^ 2 + 1)) *
      ((RatFunc.X ^ (4 * (k : ℤ) - 3) * (RatFunc.X - specDelta N)) * 1)) /
    ((specE N)⁻¹ ^ (2 * (k : ℤ) - 3)) = _
  rw [hcp, hep]
  have hX4k : ((RatFunc.X : RatFunc K) ^ 4) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hX)
  have hE2k : (specE (K := K) N ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hE)
  have hX21 := ratFunc_X_sq_add_one_ne_zero (K := K)
  field_simp

private theorem rvVEven_ev_ne_zero (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVEven (K := K) hN hk).ev ≠ 0 := by
  rw [rvVEven_ev hN hk]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ specE_ne_zero)) (specX_sub_specDelta_ne_zero hN))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ specE_ne_zero) ratFunc_X_ne_zero)
      ratFunc_X_sq_add_one_ne_zero)

private theorem univVEven_ne_zero (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    univVEven (K := K) hN k ≠ 0 := by
  rw [← rvVEven_frac hN hk]; exact (rvVEven hN hk).frac_ne_zero (rvVEven_ev_ne_zero hN hk)

private noncomputable def rvVOddDen (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    RegVal (specPoint (K := K) N) :=
  let d1 := (rvDelta (K := K) (N := N)).pow 3 |>.mul (rvUWin hN (2 * k + 1) (by omega))
  have hd1 : d1.ev ≠ 0 := by
    change rvDelta.ev ^ 3 * (rvUWin hN (2 * k + 1) _).ev ≠ 0
    rw [rvDelta_ev, rvUWin_ev]; exact mul_ne_zero (pow_ne_zero _ specDelta_ne_zero) one_ne_zero
  let d2 := ((rvEps (K := K) (N := N)).pow (2 * k)).mul
    (rvAlphaNat (K := K) (N := N) (m := 2 * k) (by omega))
  have hd2 : d2.ev ≠ 0 := by
    change rvEps.ev ^ (2 * k) * (rvAlphaNat _).ev ≠ 0
    rw [rvEps_ev, rvAlphaNat_ev]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero specE_ne_zero)) one_ne_zero
  (((rvC.pow 3).mul (rvVEven hN hk)).div d1 hd1).sub
    (((rvC.pow 3).mul (rvC.sub rvDelta)).div d2 hd2)

private theorem rvVOddDen_frac (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVOddDen (K := K) hN hk).frac = univVOddDen hN k := by
  dsimp only [rvVOddDen, univVOddDen]
  change (varC K N ^ 3 * (rvVEven hN hk).frac) /
      (rvDelta.frac ^ 3 * (rvUWin hN (2 * k + 1) _).frac) -
    (varC K N ^ 3 * (varC K N - rvDelta.frac)) / (rvEps.frac ^ (2 * k) * (rvAlphaNat _).frac) = _
  rw [rvVEven_frac, rvDelta_frac, rvUWin_frac, rvEps_frac, rvAlphaNat_frac]
  have h2k : varEps K N ^ (2 * k) = varEps K N ^ (2 * (k : ℤ)) := by
    rw [← zpow_natCast]; push_cast; rfl
  rw [h2k]; push_cast; rfl

private theorem rvVOddDen_ev (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVOddDen (K := K) hN hk).ev =
      -(specE (K := K) N ^ 2) ^ k * RatFunc.X ^ 3 * (RatFunc.X - specDelta N) /
        (RatFunc.X ^ 2 + 1) := by
  dsimp only [rvVOddDen]
  change ((RatFunc.X : RatFunc K) ^ 3 * (rvVEven hN hk).ev) /
      (rvDelta.ev ^ 3 * (rvUWin hN (2 * k + 1) _).ev) -
    (RatFunc.X ^ 3 * (RatFunc.X - rvDelta.ev)) / (rvEps.ev ^ (2 * k) * (rvAlphaNat _).ev) = _
  rw [rvVEven_ev hN hk, rvDelta_ev, rvUWin_ev, rvEps_ev, rvAlphaNat_ev, specDelta, inv_pow,
    pow_mul]
  have hX := ratFunc_X_ne_zero (K := K)
  have hE := specE_ne_zero (K := K) (N := N)
  have hE2k : (specE (K := K) N ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hE)
  have hX21 := ratFunc_X_sq_add_one_ne_zero (K := K)
  field_simp; ring

private theorem rvVOddDen_ev_ne_zero (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVOddDen (K := K) hN hk).ev ≠ 0 := by
  rw [rvVOddDen_ev hN hk]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ specE_ne_zero)))
      (pow_ne_zero _ ratFunc_X_ne_zero)) (specX_sub_specDelta_ne_zero hN))
    ratFunc_X_sq_add_one_ne_zero

private theorem univVOddDen_ne_zero (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    univVOddDen (K := K) hN k ≠ 0 := by
  rw [← rvVOddDen_frac hN hk]; exact (rvVOddDen hN hk).frac_ne_zero (rvVOddDen_ev_ne_zero hN hk)

private noncomputable def rvVOdd (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    RegVal (specPoint (K := K) N) :=
  (rvUWin hN (2 * k) (by omega)).div (rvVOddDen hN hk) (rvVOddDen_ev_ne_zero hN hk)

private theorem rvVOdd_frac (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVOdd (K := K) hN hk).frac = univVOdd hN k := by
  change (rvUWin hN (2 * k) _).frac / (rvVOddDen hN hk).frac = _
  rw [rvUWin_frac, rvVOddDen_frac]; push_cast; rfl

private theorem rvVOdd_ev (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVOdd (K := K) hN hk).ev =
      -(RatFunc.X ^ 2 + 1) /
        ((specE (K := K) N ^ 2) ^ k * RatFunc.X ^ 3 * (RatFunc.X - specDelta N)) := by
  change (rvUWin hN (2 * k) _).ev / (rvVOddDen hN hk).ev = _
  rw [rvUWin_ev, rvVOddDen_ev hN hk]
  have hX := ratFunc_X_ne_zero (K := K)
  have hE2k : (specE (K := K) N ^ 2) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ specE_ne_zero)
  have hsub := specX_sub_specDelta_ne_zero (K := K) hN
  have hX21 := ratFunc_X_sq_add_one_ne_zero (K := K)
  field_simp

private theorem rvVOdd_ev_ne_zero (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    (rvVOdd (K := K) hN hk).ev ≠ 0 := by
  rw [rvVOdd_ev hN hk]
  exact div_ne_zero (neg_ne_zero.mpr ratFunc_X_sq_add_one_ne_zero)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ specE_ne_zero))
      (pow_ne_zero _ ratFunc_X_ne_zero)) (specX_sub_specDelta_ne_zero hN))

private theorem univVOdd_ne_zero (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    univVOdd (K := K) hN k ≠ 0 := by
  rw [← rvVOdd_frac hN hk]; exact (rvVOdd hN hk).frac_ne_zero (rvVOdd_ev_ne_zero hN hk)

private theorem univV_window_ne_zero (hN : 1 ≤ N) {m : ℤ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ 2 * (N : ℤ) + 1) : univV (K := K) hN m ≠ 0 := by
  by_cases hm : Even m
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * (k : ℤ) := by
      obtain ⟨z, rfl⟩ := hm; exact ⟨z.toNat, by omega⟩
    rw [hk, univV_even_eq hN (by omega)]; exact univVEven_ne_zero hN (by omega)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * (k : ℤ) + 1 := by
      obtain ⟨z, rfl⟩ := Int.not_even_iff_odd.mp hm; exact ⟨z.toNat, by omega⟩
    rw [hk, univV_odd_eq hN (by omega)]; exact univVOdd_ne_zero hN (by omega)

/-- Even-site coupling `ode1DCe` holds for `(univU hN, univV hN)` on `0 ≤ l ≤ N`. -/
theorem univUV_ode1DCe (hN : 1 ≤ N) {l : ℤ} (hl0 : 0 ≤ l) (hlN : l ≤ N) :
    ode1DCe (univParams K N).α (univParams K N).γ (univParams K N).δ (univU hN) (univV hN) l := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = k := ⟨l.toNat, by omega⟩
  have hk : k ≤ N := by omega
  rw [ode1DCe_def, univParams_γ, univParams_δ, univV_even_eq hN hk, univV_odd_eq hN hk,
    mul_div_cancel₀ _ varC_ne_zero, univVOdd, div_div_cancel₀ (univU_ne_zero (K := K) hN _)]
  dsimp only [univVOddDen]; ring

private theorem varC_sub_varEps_div_ne_zero (hN : 1 ≤ N) :
    varC K N - varEps K N / varC K N ≠ 0 :=
  sub_ne_zero.mpr (by
    simpa [univParams_γ, univParams_δ] using univParams_gamma_ne_delta (K := K) hN)

private theorem varC_sq_sub_varEps_ne_zero (hN : 1 ≤ N) :
    varC K N ^ 2 - varEps K N ≠ 0 := fun h0 ↦
  varC_sub_varEps_div_ne_zero (K := K) hN (by
    rw [sub_eq_zero, eq_div_iff (varC_ne_zero (K := K) (N := N)), ← sq]
    exact sub_eq_zero.mp h0)

private theorem varC_pow_four_eq_zpow (m : ℕ) :
    varC K N ^ (4 * m) = varC K N ^ (4 * (m : ℤ)) := by
  rw [← zpow_natCast]; push_cast; rfl

private theorem univAuxA_elim_veven (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    univAuxA (K := K) hN k =
      varEps K N ^ (2 * (k : ℤ)) * univU hN (2 * (k : ℤ) + 1) /
          (varC K N ^ (4 * (k : ℤ) + 3) * (varC K N - varEps K N / varC K N) *
            univVOdd hN k) +
        univU hN (2 * (k : ℤ) + 1) /
          (varC K N ^ (4 * (k : ℤ)) * (univParams K N).α (2 * (k : ℤ)) *
            univU hN (2 * (k : ℤ))) := by
  have hce := univUV_ode1DCe (K := K) hN (l := k) (Int.natCast_nonneg k) (by omega)
  rw [ode1DCe_def] at hce
  rw [univParams_γ, univParams_δ, univV_even_eq hN hk, univV_odd_eq hN hk,
    mul_div_cancel₀ _ varC_ne_zero] at hce
  have hc := varC_ne_zero (K := K) (N := N)
  have he := varEps_ne_zero (K := K) (N := N)
  have hsub := varC_sub_varEps_div_ne_zero (K := K) hN
  have hsub2 := varC_sq_sub_varEps_ne_zero (K := K) hN
  have hu0 := univU_ne_zero (K := K) hN (2 * (k : ℤ))
  have hu1 := univU_ne_zero (K := K) hN (2 * (k : ℤ) + 1)
  have hvo := univVOdd_ne_zero (K := K) hN hk
  have hal := univParams_α_ne_zero (K := K) (N := N) (2 * (k : ℤ))
  have ha_ne : univAuxA (K := K) hN k ≠ 0 := by
    rw [← rvAuxA_frac hN k]
    apply (rvAuxA hN k).frac_ne_zero; rw [rvAuxA_ev hN hk]
    exact div_ne_zero (pow_ne_zero _ ratFunc_X_ne_zero)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ratFunc_X_ne_zero)) ratFunc_X_sq_add_one_ne_zero)
  have hve : univVEven (K := K) hN k / univAuxA hN k =
      varC K N ^ (4 * (k : ℤ) - 3) * (varC K N - varEps K N / varC K N) *
        univU hN (2 * (k : ℤ)) / varEps K N ^ (2 * (k : ℤ) - 3) := by
    dsimp only [univVEven]
    field_simp
  have hve_eq : univVEven (K := K) hN k = univAuxA hN k *
      (varC K N ^ (4 * (k : ℤ) - 3) * (varC K N - varEps K N / varC K N) *
        univU hN (2 * (k : ℤ)) / varEps K N ^ (2 * (k : ℤ) - 3)) := by
    rw [← hve, mul_div_cancel₀ _ ha_ne]
  rw [hve_eq] at hce
  have hcp1 : varC K N ^ (4 * (k : ℤ) + 3) = varC K N ^ (4 * (k : ℤ)) * varC K N ^ 3 := by
    rw [← zpow_ofNat (varC K N) 3, ← zpow_add₀ hc]
  have hcp2 : varC K N ^ (4 * (k : ℤ) - 3) = varC K N ^ (4 * (k : ℤ)) / varC K N ^ 3 := by
    rw [← zpow_ofNat (varC K N) 3, ← zpow_sub₀ hc]
  have hep2 : varEps K N ^ (2 * (k : ℤ) - 3) = varEps K N ^ (2 * (k : ℤ)) / varEps K N ^ 3 := by
    rw [← zpow_ofNat (varEps K N) 3, ← zpow_sub₀ he]
  rw [hcp2, hep2] at hce; rw [hcp1]
  have := zpow_ne_zero (4 * (k : ℤ)) hc; have := zpow_ne_zero (2 * (k : ℤ)) he
  field_simp at hce ⊢
  linear_combination -hce

/-- Odd-site coupling `ode1DCo` holds for `(univU hN, univV hN)` on `0 ≤ l < N`. -/
theorem univUV_ode1DCo (hN : 1 ≤ N) {l : ℤ} (hl0 : 0 ≤ l) (hlN : l < N) :
    ode1DCo (univParams K N).α (univParams K N).γ (univParams K N).δ (univU hN) (univV hN) l := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = k := ⟨l.toNat, by omega⟩
  have hk : k < N := by omega
  have hdiff := univAuxA_diff (K := K) hN k
  rw [univAuxA_elim_veven hN (by omega : k ≤ N), univAuxADiffTerm] at hdiff
  simp only [hk, ↓reduceDIte] at hdiff
  rw [ode1DCo_def]
  rw [univParams_γ, univParams_δ, show 2 * (k : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
    univV_even_eq hN (by omega : k + 1 ≤ N), univV_odd_eq hN (by omega : k ≤ N),
    mul_div_cancel₀ _ varC_ne_zero]
  have hc := varC_ne_zero (K := K) (N := N)
  have he := varEps_ne_zero (K := K) (N := N)
  have hsub := varC_sub_varEps_div_ne_zero (K := K) hN
  have hsub2 := varC_sq_sub_varEps_ne_zero (K := K) hN
  have hu0 := univU_ne_zero (K := K) hN (2 * (k : ℤ))
  have hu1 := univU_ne_zero (K := K) hN (2 * (k : ℤ) + 1)
  have hu2 := univU_ne_zero (K := K) hN (2 * ((k + 1 : ℕ) : ℤ))
  have hvo := univVOdd_ne_zero (K := K) hN (by omega : k ≤ N)
  have hal0 := univParams_α_ne_zero (K := K) (N := N) (2 * (k : ℤ))
  have hal1 := univParams_α_ne_zero (K := K) (N := N) (2 * (k : ℤ) + 1)
  have ha_step : varAFin K N ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) =
      (univParams K N).α (2 * (k : ℤ) + 1) / (univParams K N).α (2 * (k : ℤ)) := by
    have hs := (univParams K N).a_succ_pow ⟨2 * k, by omega⟩
    simpa [Nat.cast_mul] using hs
  have hve1 : univVEven (K := K) hN (k + 1) = univAuxA hN (k + 1) *
      (varC K N ^ (4 * (k : ℤ) + 1) * (varC K N - varEps K N / varC K N) *
        univU hN (2 * ((k + 1 : ℕ) : ℤ))) / varEps K N ^ (2 * (k : ℤ) - 1) := by
    dsimp only [univVEven]
    rw [show 4 * ((k + 1 : ℕ) : ℤ) - 3 = 4 * (k : ℤ) + 1 by push_cast; ring,
      show 2 * ((k + 1 : ℕ) : ℤ) - 3 = 2 * (k : ℤ) - 1 by push_cast; ring]
  have hcp0 : varC K N ^ (4 * k) = varC K N ^ (4 * (k : ℤ)) := varC_pow_four_eq_zpow k
  have hcp1 : varC K N ^ (4 * (k : ℤ) + 1) = varC K N ^ (4 * (k : ℤ)) * varC K N :=
    zpow_add_one₀ hc _
  have hcp3 : varC K N ^ (4 * (k : ℤ) + 3) = varC K N ^ (4 * (k : ℤ)) * varC K N ^ 3 := by
    rw [← zpow_ofNat (varC K N) 3, ← zpow_add₀ hc]
  have hep1 : varEps K N ^ (2 * (k : ℤ) - 1) = varEps K N ^ (2 * (k : ℤ)) / varEps K N :=
    zpow_sub_one₀ he _
  have hsr : seqRatio (univU (K := K) hN) (2 * (k : ℤ) + 1) =
      univU hN (2 * (k : ℤ)) / univU hN (2 * ((k + 1 : ℕ) : ℤ)) := by
    rw [seqRatio_apply, show (2 * (k : ℤ) + 1 - 1) = 2 * (k : ℤ) by ring,
      show (2 * (k : ℤ) + 1 + 1) = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring]
  rw [hcp0, hcp3, ha_step, hsr] at hdiff
  rw [hve1, hcp1, hep1]
  apply (mul_left_inj' (mul_ne_zero hal0 hu0)).mp
  rw [zero_mul]
  have := zpow_ne_zero (4 * (k : ℤ)) hc; have := zpow_ne_zero (2 * (k : ℤ)) he
  field_simp at hdiff ⊢
  linear_combination -hdiff

/-- Boundary coupling `ode1DBo` at `0` holds for `(univU hN, univV hN)`. -/
theorem univUV_ode1DBo_zero (hN : 1 ≤ N) :
    ode1DBo N (univParams K N).β₀ (univParams K N).γ (univParams K N).δ
      (univU hN) (univV hN) 0 := by
  have hbc := univAuxA_bc (K := K) hN
  rw [univAuxA_elim_veven hN le_rfl] at hbc
  rw [ode1DBo_def]
  dsimp only [univAuxABcRhs] at hbc
  simp only [mul_zero, zero_add]
  rw [univParams_γ, univParams_δ, show (0 : ℤ) = 2 * ((0 : ℕ) : ℤ) by simp,
    univV_even_eq hN (Nat.zero_le N), show 2 * (N : ℤ) + 1 = 2 * (N : ℤ) + 1 from rfl,
    univV_odd_eq hN le_rfl, mul_div_cancel₀ _ varC_ne_zero]
  simp only [Nat.cast_zero, mul_zero]
  have hc := varC_ne_zero (K := K) (N := N)
  have he := varEps_ne_zero (K := K) (N := N)
  have hsub := varC_sub_varEps_div_ne_zero (K := K) hN
  have hsub2 := varC_sq_sub_varEps_ne_zero (K := K) hN
  have hu0 := univU_ne_zero (K := K) hN 0
  have ha0 : univAuxA (K := K) hN 0 =
      univVEven hN 0 * varEps K N ^ (-3 : ℤ) /
        (varC K N ^ (-3 : ℤ) * (varC K N - varEps K N / varC K N) * univU hN 0) := by
    dsimp only [univVEven]; simp only [Nat.cast_zero, mul_zero, zero_sub]
    have := zpow_ne_zero (-3 : ℤ) hc; have := zpow_ne_zero (-3 : ℤ) he
    field_simp
  rw [ha0] at hbc
  have hu2N := univU_ne_zero (K := K) hN (2 * (N : ℤ))
  have hu2N1 := univU_ne_zero (K := K) hN (2 * (N : ℤ) + 1)
  have hvoN := univVOdd_ne_zero (K := K) hN le_rfl
  have halN := univParams_α_ne_zero (K := K) (N := N) (2 * (N : ℤ))
  have hcp0 : varC K N ^ (4 * N) = varC K N ^ (4 * (N : ℤ)) := varC_pow_four_eq_zpow N
  have hcp3 : varC K N ^ (4 * (N : ℤ) + 3) = varC K N ^ (4 * (N : ℤ)) * varC K N ^ 3 := by
    rw [← zpow_ofNat (varC K N) 3, ← zpow_add₀ hc]
  have hcp2 : varC K N ^ (4 * (N : ℤ) - 2) = varC K N ^ (4 * (N : ℤ)) / varC K N ^ 2 := by
    rw [← zpow_ofNat (varC K N) 2, ← zpow_sub₀ hc]
  have hep2 : varEps K N ^ (2 * (N : ℤ) - 1) = varEps K N ^ (2 * (N : ℤ)) / varEps K N :=
    zpow_sub_one₀ he _
  rw [hcp0, hcp3, hcp2, hep2] at hbc
  simp only [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast] at hbc
  apply (mul_left_inj' (mul_ne_zero halN hu2N)).mp
  rw [zero_mul]
  have := zpow_ne_zero (4 * (N : ℤ)) hc; have := zpow_ne_zero (2 * (N : ℤ)) he
  field_simp at hbc ⊢
  linear_combination hbc

/-- On `[1, 2N]`, the difference ratio `seqRatio (univV hN) (i + 1)` equals `ratG hN i`. -/
theorem seqRatio_univV (hN : 1 ≤ N) (i : Fin (2 * N)) :
    seqRatio (univV (K := K) hN) (i.1 + 1) = ratG hN i := by
  have hwin := eqnsGF_of_finiteWindow hN (univParams_nonzero (K := K) (N := N))
    (univParams_gamma_ne_delta hN)
    (fun m _ _ ↦ univU_ne_zero hN m) (fun m hm0 hm1 ↦ univV_window_ne_zero hN hm0 hm1)
    (fun l hl0 hlN ↦ univUV_ode1DCe hN hl0 hlN) (fun l hl0 hlN ↦ univUV_ode1DCo hN hl0 hlN)
    (univUV_ode1DBo_zero hN)
    (by
      rw [univParams_a, univParams_c, show (fun j : Fin (2 * N) ↦
        seqRatio (univU (K := K) hN) (j.1 + 1)) = varF K N from
        funext fun j ↦ (seqRatio_univU hN _).trans (ratF_natCast hN j)]
      exact univGFRegular_varF)
  have hf_eq : (fun j : Fin (2 * N) ↦ seqRatio (univU (K := K) hN) (j.1 + 1)) = varF K N :=
    funext fun j ↦ (seqRatio_univU hN _).trans (ratF_natCast hN j)
  rw [univParams_a, univParams_b, univParams_c, univParams_q, univParams_γ, univParams_δ,
    mul_div_cancel₀ _ varC_ne_zero, hf_eq] at hwin
  have hqp : varQ K N ^ (2 * N + 1) = varEps K N ^ (1 - 2 * (N : ℤ)) := by
    simpa [univParams_q, univParams_γ, univParams_δ,
      mul_div_cancel₀ _ (varC_ne_zero (K := K) (N := N))] using (univParams K N).q_pow_eq_eps_zpow
  have hu := eqns_g_f_unique hN varC_ne_zero varEps_ne_zero hqp varAFin_ne_zero
    (univ_hαβ hN).1 univGFRegular_varF hwin.2 hwin.1
  exact (congrFun hu i).trans (congrFun (ratG_def (K := K) hN).symm i)

/-- Universal regularity `GFRegular` for `ratG hN` with parameter `varEps K N / varC K N`. -/
theorem univGFRegular_ratG (hN : 1 ≤ N) :
    GFRegular N (varAFin K N) (varEps K N / varC K N) (ratG hN) := by
  rw [gfRegular_def]
  refine ⟨fun i ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [← seqRatio_univV hN i, seqRatio_apply]
    exact div_ne_zero (univV_window_ne_zero hN (by omega) (by omega))
      (univV_window_ne_zero hN (by omega) (by omega))
  · have hrg : ratG (K := K) hN ⟨2 * k.1, by omega⟩ =
        univVEven hN k.1 / univVEven hN (k.1 + 1) := by
      rw [← seqRatio_univV hN, seqRatio_apply]
      congr 1
      · rw [show ((2 * k.1 : ℕ) : ℤ) + 1 - 1 = 2 * (k.1 : ℤ) by push_cast; ring,
          univV_even_eq hN (by omega)]
      · rw [show ((2 * k.1 : ℕ) : ℤ) + 1 + 1 = 2 * ((k.1 + 1 : ℕ) : ℤ) by push_cast; ring,
          univV_even_eq hN (by omega)]
    rw [hrg]
    let ak := RegVal.var (specPoint (K := K) N) (SymVar.a ⟨2 * k.1, by omega⟩)
    let gr := (rvVEven (K := K) hN (k := k.1) (by omega)).div
      (rvVEven hN (k := k.1 + 1) (by omega)) (rvVEven_ev_ne_zero hN (by omega))
    let r := ((ak.pow (2 * N + 1)).mul (rvDelta.pow 2)).sub gr
    have hf : r.frac = varAFin K N ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) *
        (varEps K N / varC K N) ^ 2 - univVEven hN k.1 / univVEven hN (k.1 + 1) := by
      change (varA K N ⟨2 * k.1, by omega⟩ ^ (2 * N + 1) * rvDelta.frac ^ 2) -
        (rvVEven hN _).frac / (rvVEven hN _).frac = _
      rw [rvDelta_frac, rvVEven_frac, rvVEven_frac]; rfl
    rw [← hf]; apply r.frac_ne_zero
    change (1 : RatFunc K) ^ (2 * N + 1) * rvDelta.ev ^ 2 -
      (rvVEven hN _).ev / (rvVEven hN _).ev ≠ 0
    rw [rvDelta_ev, rvVEven_ev hN (by omega), rvVEven_ev hN (by omega)]
    have hX := ratFunc_X_ne_zero (K := K)
    have hE := specE_ne_zero (K := K) (N := N)
    have hE2k : (specE (K := K) N ^ 2) ^ k.1 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hE)
    have hsub := specX_sub_specDelta_ne_zero (K := K) hN
    have hX21 := ratFunc_X_sq_add_one_ne_zero (K := K)
    exact ne_of_eq_of_ne
      (by
        rw [pow_succ ((specE N) ^ 2) k.1, one_pow, one_mul]
        have hcanc : ((specE (K := K) N ^ 2) ^ k.1 * (RatFunc.X - specDelta N) /
              (specE N ^ 3 * RatFunc.X * (RatFunc.X ^ 2 + 1))) /
            ((specE N ^ 2) ^ k.1 * specE N ^ 2 * (RatFunc.X - specDelta N) /
              (specE N ^ 3 * RatFunc.X * (RatFunc.X ^ 2 + 1))) = (specE N ^ 2)⁻¹ := by
          field_simp
        rw [hcanc, specDelta]; field_simp)
      (div_ne_zero (ratFunc_one_sub_X_pow_ne_zero (m := 2) (by omega))
        (mul_ne_zero (pow_ne_zero 2 hE) (pow_ne_zero 2 hX)))
  · have hrg : ratG (K := K) hN ⟨2 * k.1 + 1, by omega⟩ =
        univVOdd hN k.1 / univVOdd hN (k.1 + 1) := by
      rw [← seqRatio_univV hN, seqRatio_apply]
      congr 1
      · rw [show ((2 * k.1 + 1 : ℕ) : ℤ) + 1 - 1 = 2 * (k.1 : ℤ) + 1 by push_cast; ring,
          univV_odd_eq hN (by omega)]
      · rw [show ((2 * k.1 + 1 : ℕ) : ℤ) + 1 + 1 = 2 * ((k.1 + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
          univV_odd_eq hN (by omega)]
    rw [hrg]
    let ak := RegVal.var (specPoint (K := K) N) (SymVar.a ⟨2 * k.1 + 1, by omega⟩)
    let gr := (rvVOdd (K := K) hN (k := k.1) (by omega)).div
      (rvVOdd hN (k := k.1 + 1) (by omega)) (rvVOdd_ev_ne_zero hN (by omega))
    let r := (RegVal.one _).sub (((ak.pow (2 * N + 1)).mul (rvDelta.pow 2)).mul gr)
    have hf : r.frac = 1 - varAFin K N ⟨2 * k.1 + 2, by omega⟩ ^ (2 * N + 1) *
        (varEps K N / varC K N) ^ 2 * (univVOdd hN k.1 / univVOdd hN (k.1 + 1)) := by
      change 1 - (varA K N ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) * rvDelta.frac ^ 2) *
        ((rvVOdd hN _).frac / (rvVOdd hN _).frac) = _
      rw [rvDelta_frac, rvVOdd_frac, rvVOdd_frac]; rfl
    rw [← hf]; apply r.frac_ne_zero
    change (1 : RatFunc K) - (1 ^ (2 * N + 1) * rvDelta.ev ^ 2) *
      ((rvVOdd hN _).ev / (rvVOdd hN _).ev) ≠ 0
    rw [rvDelta_ev, rvVOdd_ev hN (by omega), rvVOdd_ev hN (by omega)]
    have hX := ratFunc_X_ne_zero (K := K)
    have hE := specE_ne_zero (K := K) (N := N)
    have hE2k : (specE (K := K) N ^ 2) ^ k.1 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hE)
    have hsub := specX_sub_specDelta_ne_zero (K := K) hN
    have hX21 := ratFunc_X_sq_add_one_ne_zero (K := K)
    exact ne_of_eq_of_ne
      (by
        rw [pow_succ ((specE N) ^ 2) k.1, one_pow, one_mul]
        have hcanc : (-(RatFunc.X ^ 2 + 1) /
              ((specE (K := K) N ^ 2) ^ k.1 * RatFunc.X ^ 3 * (RatFunc.X - specDelta N))) /
            (-(RatFunc.X ^ 2 + 1) /
              ((specE N ^ 2) ^ k.1 * specE N ^ 2 * RatFunc.X ^ 3 * (RatFunc.X - specDelta N))) =
            specE N ^ 2 := by
          field_simp
        rw [hcanc, specDelta]; field_simp)
      (div_ne_zero (ratFunc_X_pow_sub_one_ne_zero (m := 2) (by omega)) (pow_ne_zero 2 hX))

private theorem ode1DCe_swap {L : Type*} [Field L] {α : ℤ → L} {γ δ : L} {U V : ℤ → L} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hα : α (2 * l) ≠ 0) (hU : U (2 * l + 1) ≠ 0)
    (hV : V (2 * l + 1) ≠ 0) (h : ode1DCe α γ δ U V l) : ode1DCe α δ γ V U l := by
  rw [ode1DCe_def] at h ⊢
  rw [mul_comm δ γ]
  have := zpow_ne_zero (2 * l) (mul_ne_zero hγ hδ)
  field_simp at h ⊢
  linear_combination -h

private theorem ode1DCo_swap {L : Type*} [Field L] {α : ℤ → L} {γ δ : L} {U V : ℤ → L} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hα : α (2 * l + 1) ≠ 0) (hU : U (2 * l + 1) ≠ 0)
    (hV : V (2 * l + 1) ≠ 0) (h : ode1DCo α γ δ U V l) : ode1DCo α δ γ V U l := by
  rw [ode1DCo_def] at h ⊢
  rw [mul_comm δ γ]
  have := zpow_ne_zero (2 * l) (mul_ne_zero hγ hδ)
  field_simp at h ⊢
  linear_combination -h

private theorem ode1DBo_swap {L : Type*} [Field L] {N : ℕ} {β₀ γ δ : L} {U V : ℤ → L} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hU : U (2 * l + 2 * (N : ℤ) + 1) ≠ 0)
    (hV : V (2 * l + 2 * (N : ℤ) + 1) ≠ 0) (h : ode1DBo N β₀ γ δ U V l) :
    ode1DBo N β₀ δ γ V U l := by
  rw [ode1DBo_def] at h ⊢
  rw [mul_comm δ γ]
  have := zpow_ne_zero (2 * (l + (N : ℤ))) (mul_ne_zero hγ hδ)
  field_simp at h ⊢
  linear_combination -h

/-- Involutive property of `solveGTuple`: evaluating `solveGTuple` at `(ε / c, ratG hN)` recovers
`varF K N`. -/
theorem univ_solveGTuple_mu (hN : 1 ≤ N) :
    solveGTuple N (varAFin K N) (varB K N) (varEps K N / varC K N) (varQ K N) (varEps K N)
      (ratG hN) = varF K N := by
  have hc := varC_ne_zero (K := K) (N := N)
  have hd : varEps K N / varC K N ≠ 0 := div_ne_zero varEps_ne_zero hc
  let P' : StaircaseParams (RatFuncN K N) N := muParams (univParams K N)
  have hP' : P'.Nonzero := muParams_nonzero (univParams_nonzero (K := K) (N := N))
  have hc0 : (univParams K N).γ ≠ 0 := by rw [univParams_γ]; exact hc
  have hd0 : (univParams K N).δ ≠ 0 := by rw [univParams_δ]; exact hd
  have hP'γ : P'.γ = varEps K N / varC K N :=
    (muParams_γ (univParams K N)).trans (univParams_δ (K := K) (N := N))
  have hP'δ : P'.δ = varC K N :=
    (muParams_δ (univParams K N)).trans (univParams_γ (K := K) (N := N))
  have hγδ' : P'.γ ≠ P'.δ := by
    change (muParams (univParams K N)).γ ≠ (muParams (univParams K N)).δ
    rw [muParams_γ, muParams_δ]
    exact (univParams_gamma_ne_delta (K := K) hN).symm
  have hg_eq : (fun j : Fin (2 * N) ↦ seqRatio (univV (K := K) hN) (j.1 + 1)) = ratG hN :=
    funext (seqRatio_univV hN)
  have hf_eq : (fun j : Fin (2 * N) ↦ seqRatio (univU (K := K) hN) (j.1 + 1)) = varF K N :=
    funext fun j ↦ (seqRatio_univU hN _).trans (ratF_natCast hN j)
  have hCe' : ∀ l : ℤ, 0 ≤ l → l ≤ N → ode1DCe P'.α P'.γ P'.δ (univV hN) (univU hN) l :=
    fun l hl0 hlN ↦ by
      change ode1DCe (muParams (univParams K N)).α (muParams (univParams K N)).γ
        (muParams (univParams K N)).δ (univV hN) (univU hN) l
      rw [muParams_α, muParams_γ, muParams_δ]
      exact ode1DCe_swap hc0 hd0 (univParams_α_ne_zero (K := K) (N := N) _)
        (univU_ne_zero (K := K) hN _) (univV_window_ne_zero (K := K) hN (by omega) (by omega))
        (univUV_ode1DCe (K := K) hN hl0 hlN)
  have hCo' : ∀ l : ℤ, 0 ≤ l → l < N → ode1DCo P'.α P'.γ P'.δ (univV hN) (univU hN) l :=
    fun l hl0 hlN ↦ by
      change ode1DCo (muParams (univParams K N)).α (muParams (univParams K N)).γ
        (muParams (univParams K N)).δ (univV hN) (univU hN) l
      rw [muParams_α, muParams_γ, muParams_δ]
      exact ode1DCo_swap hc0 hd0 (univParams_α_ne_zero (K := K) (N := N) _)
        (univU_ne_zero (K := K) hN _) (univV_window_ne_zero (K := K) hN (by omega) (by omega))
        (univUV_ode1DCo (K := K) hN hl0 hlN)
  have hBo' : ode1DBo N P'.β₀ P'.γ P'.δ (univV hN) (univU hN) 0 := by
    change ode1DBo N (muParams (univParams K N)).β₀ (muParams (univParams K N)).γ
      (muParams (univParams K N)).δ (univV hN) (univU hN) 0
    rw [muParams_β₀, muParams_γ, muParams_δ]
    exact ode1DBo_swap hc0 hd0 (univU_ne_zero (K := K) hN _)
      (univV_window_ne_zero (K := K) hN (by omega) (by omega)) (univUV_ode1DBo_zero (K := K) hN)
  have hReg' : GFRegular N P'.a P'.c (fun i ↦ seqRatio (univV (K := K) hN) (i.1 + 1)) := by
    rw [show P'.a = varAFin K N from (muParams_a _).trans univParams_a,
      show P'.c = varEps K N / varC K N from (muParams_c _).trans univParams_δ, hg_eq]
    exact univGFRegular_ratG (K := K) hN
  have hwin := eqnsGF_of_finiteWindow hN hP' hγδ'
    (fun m hm0 hm1 ↦ univV_window_ne_zero hN hm0 hm1) (fun m _ _ ↦ univU_ne_zero hN m)
    hCe' hCo' hBo' hReg'
  rw [show P'.a = varAFin K N from (muParams_a _).trans univParams_a,
    show P'.b = varB K N from (muParams_b _).trans univParams_b,
    show P'.c = varEps K N / varC K N from (muParams_c _).trans univParams_δ,
    show P'.q = varQ K N from (muParams_q _).trans univParams_q,
    show P'.γ * P'.δ = varEps K N from by rw [hP'γ, hP'δ, div_mul_cancel₀ _ hc],
    hg_eq, hf_eq] at hwin
  have hqp : varQ K N ^ (2 * N + 1) = varEps K N ^ (1 - 2 * (N : ℤ)) := by
    have hq0 := (univParams K N).q_pow_eq_eps_zpow
    rw [univParams_q, univParams_γ, univParams_δ, mul_div_cancel₀ _ hc] at hq0
    exact hq0
  exact (eqns_g_f_unique hN hd varEps_ne_zero hqp varAFin_ne_zero
    (univ_hαβ hN).2 (univGFRegular_ratG hN) hwin.2 hwin.1).symm

end UniversalWindowAndSpecialization

end Papers.arxiv_2312_16431
