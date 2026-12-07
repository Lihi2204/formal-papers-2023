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
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2312_16431.Defs

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Birational Weyl Group Generators of Type $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\right)$

Constructs the fundamental birational $K$-algebra automorphisms `sEquiv`, `w1Equiv`, and `piEquiv`
on the multivariate rational function field `RatFuncN K N`, together with `@[simp]` coordinate
evaluation lemmas on all root, shift, and ratio coordinates for Nobutaka Nakazono, *"A higher-order
generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `sEquiv`, `w1Equiv`, `piEquiv`: fundamental birational automorphisms $s_1, \dots, s_{2N}$,
  $w_1$, and $\pi$ on `RatFuncN K N`, with `@[simp]` coordinate evaluation lemmas on `varA`,
  `varA0`, `varAFin`, `varAExt`, `varB`, `varC`, `varT`, `varQ`, `varEps`, `varLambda`, and `varF`.
- `algEquiv_ext_coords`, `varAExt_eq_varAFin_zmod`, `prod_varAExt_period`, `sFactor1_ne_zero`,
  `sFactor2_ne_zero`, `varA0_pow_mul_prods`, `piEquiv_prod_varA_pow_mul_varQ`: coordinate
  extensionality, periodic root indexing, denominator nonvanishing, and product identities.

## Source correspondence

- Section 3.1 (`\eqref{eqn:cond_ai_A2NA1}`, `\eqref{eqns:WA2N_para}`, `\eqref{eqns:WA2N_f}`):
  `sEquiv`, `w1Equiv`, `piEquiv` and their coordinate evaluation lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section Generators

variable {K : Type*} [Field K] {N : ℕ}

private theorem varA_eq (i : Fin (2 * N)) : varA K N i = RatFunc.mvX K (SymVar.a i) := rfl
private theorem varB_eq : varB K N = RatFunc.mvX K SymVar.b := rfl
private theorem varC_eq : varC K N = RatFunc.mvX K SymVar.c := rfl
private theorem varT_eq : varT K N = RatFunc.mvX K SymVar.t := rfl
private theorem varQ_eq : varQ K N = varT K N ^ (2 * (N : ℤ) - 1) := rfl
private theorem varEps_eq : varEps K N = varT K N ^ (-(2 * (N : ℤ) + 1)) := rfl
private theorem varF_eq (i : Fin (2 * N)) : varF K N i = RatFunc.mvX K (SymVar.f i) := rfl
private theorem varA0_eq : varA0 K N = varQ K N / ∏ i : Fin (2 * N), varA K N i := rfl
private theorem varLambda_eq (l : ℤ) : varLambda K N l = gammaSeq (varC K N) l := rfl
private theorem varQ_eq_pow (hN : 1 ≤ N) : varQ K N = varT K N ^ (2 * N - 1) := by
  rw [varQ_eq, ← zpow_natCast]; congr 1; omega

/-- Two $K$-algebra automorphisms of `RatFuncN K N` agree iff they agree on `varA`, `varB`, `varC`,
`varT`, and `varF`. -/
theorem algEquiv_ext_coords {φ ψ : RatFuncN K N ≃ₐ[K] RatFuncN K N}
    (ha : ∀ i, φ (varA K N i) = ψ (varA K N i)) (hb : φ (varB K N) = ψ (varB K N))
    (hc : φ (varC K N) = ψ (varC K N)) (ht : φ (varT K N) = ψ (varT K N))
    (hf : ∀ i, φ (varF K N i) = ψ (varF K N i)) : φ = ψ :=
  RatFunc.mvRatFunc_algEquiv_ext fun
    | SymVar.a i => ha i | SymVar.b => hb | SymVar.c => hc | SymVar.t => ht | SymVar.f i => hf i

/-- Periodic root coordinate `varAExt K N k` depends only on $k \bmod (2N + 1)$. -/
theorem varAExt_eq_varAFin_zmod (k : ℤ) :
    varAExt K N k = varAFin K N ⟨(k : ZMod (2 * N + 1)).val, (k : ZMod (2 * N + 1)).val_lt⟩ := by
  have hmul : ∀ r q : ℤ, varAExt K N (r + (2 * (N : ℤ) + 1) * q) = varAExt K N r := fun r q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show r + (2 * (N : ℤ) + 1) * (m + 1) =
        (r + (2 * (N : ℤ) + 1) * m) + (2 * (N : ℤ) + 1) by ring, varAExt_add_period, ih]
    | pred m ih =>
      rw [show r + (2 * (N : ℤ) + 1) * (-(m : ℤ) - 1) =
        (r + (2 * (N : ℤ) + 1) * (-m)) - (2 * (N : ℤ) + 1) by ring, varAExt_sub_period, ih]
  have hval : ((k : ZMod (2 * N + 1)).val : ℤ) = k % (2 * (N : ℤ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_mul] using ZMod.coe_intCast k (n := 2 * N + 1)
  conv_lhs => rw [← Int.emod_add_mul_ediv k (2 * (N : ℤ) + 1)]
  rw [hmul, ← hval, varAExt_natCast (ZMod.val_lt _)]

/-- Equality of `varAExt` when indices are congruent in `ZMod (2 * N + 1)`. -/
theorem varAExt_eq_of_zmod_eq {k l : ℤ} (h : (k : ZMod (2 * N + 1)) = (l : ZMod (2 * N + 1))) :
    varAExt K N k = varAExt K N l := by rw [varAExt_eq_varAFin_zmod, varAExt_eq_varAFin_zmod, h]
/-- Base value `varAExt K N 0 = varA0 K N`. -/
theorem varAExt_zero : varAExt K N 0 = varA0 K N := by
  simpa using varAExt_natCast (K := K) (N := N) (m := 0) (by omega)
/-- Evaluation `varAExt K N (i.1 + 1) = varA K N i` for $0 \le i < 2N$. -/
theorem varAExt_succ_nat (i : Fin (2 * N)) : varAExt K N (i.1 + 1) = varA K N i := by
  have h := varAExt_natCast (K := K) (N := N) (m := i.1 + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h; exact h.trans (varAFin_succ i)
/-- Embedding `varAFin K N j = varAExt K N j.1` for $0 \le j \le 2N$. -/
theorem varAFin_eq_varAExt (j : Fin (2 * N + 1)) : varAFin K N j = varAExt K N j.1 :=
  (varAExt_natCast j.2).symm

/-- Product over any window of length $2N + 1$ of `varAExt` equals `varQ K N`. -/
theorem prod_varAExt_period (l : ℤ) :
    (∏ m : Fin (2 * N + 1), varAExt K N (l + m.1)) = varQ K N := by
  let e : ZMod (2 * N + 1) ≃ Fin (2 * N + 1) := ⟨fun x ↦ ⟨x.val, x.val_lt⟩, fun i ↦ i.1,
    ZMod.natCast_zmod_val, fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)⟩
  let s : Fin (2 * N + 1) ≃ Fin (2 * N + 1) :=
    (e.symm.trans (Equiv.addLeft (l : ZMod (2 * N + 1)))).trans e
  have hs : ∀ m : Fin (2 * N + 1), varAExt K N (l + m.1) = varAFin K N (s m) := fun m ↦ by
    rw [varAExt_eq_varAFin_zmod]; congr 1; ext; simp [e, s, Int.cast_add, Int.cast_natCast]
  simp_rw [hs]; rw [Equiv.prod_comp s, prod_varAFin]

/-- Weighted root-product identity
$a_0^{2N+1} (\prod_{i=1}^{2N} a_i^{2N+1-i}) (\prod_{i=1}^{2N} a_i^i) = q^{2N+1}$. -/
theorem varA0_pow_mul_prods (hN : 1 ≤ N) :
    varA0 K N ^ (2 * N + 1) * (∏ i : Fin (2 * N), varA K N i ^ (2 * N - i.1)) *
      (∏ i : Fin (2 * N), varA K N i ^ (i.1 + 1)) = varT K N ^ ((2 * N - 1) * (2 * N + 1)) := by
  have hp : (∏ i : Fin (2 * N), varA K N i ^ (2 * N - i.1)) *
      (∏ i : Fin (2 * N), varA K N i ^ (i.1 + 1)) =
      (∏ i : Fin (2 * N), varA K N i) ^ (2 * N + 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add]; congr 1; omega
  rw [mul_assoc, hp, varA0_eq, varQ_eq_pow hN, div_pow, div_mul_cancel₀ _
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ varA_ne_zero i)), ← pow_mul]

private theorem prod_fin_split_first {M : ℕ} (hM : 1 ≤ M) (g : Fin M → RatFuncN K N) :
    (∏ k : Fin M, g k) = g ⟨0, hM⟩ * ∏ r : Fin (M - 1), g ⟨r.1 + 1, by omega⟩ := by
  rw [← Equiv.prod_comp (finCongr (by omega : (M - 1) + 1 = M)), Fin.prod_univ_succ]; rfl
private theorem prod_fin_split_last {M : ℕ} (hM : 1 ≤ M) (g : Fin M → RatFuncN K N) :
    (∏ k : Fin M, g k) = (∏ r : Fin (M - 1), g ⟨r.1, by omega⟩) * g ⟨M - 1, by omega⟩ := by
  let e : Fin ((M - 1) + 1) ≃ Fin M := finCongr (by omega)
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]; refine congrArg₂ _ rfl (congrArg g ?_)
  ext; simp [e]
private noncomputable abbrev symPolyToFrac : MvPolynomial (SymVar N) K →+* RatFuncN K N :=
  algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N)
@[simp] private theorem symPolyToFrac_X (v : SymVar N) :
    symPolyToFrac (K := K) (MvPolynomial.X v) = RatFunc.mvX K v := rfl
private theorem poly_map_ne_zero_of_eval {L : Type*} [Field L] [Algebra K L] (p : SymVar N → L)
    (P : MvPolynomial (SymVar N) K) (hP : MvPolynomial.eval₂ (algebraMap K L) p P ≠ 0) :
    symPolyToFrac P ≠ 0 := by
  let x : Localization (RatFunc.nonvanishingSubmonoid K p) :=
    algebraMap (MvPolynomial (SymVar N) K) (Localization (RatFunc.nonvanishingSubmonoid K p)) P
  simpa [x] using RatFunc.nonvanishingToFractionRing_ne_zero_of_evalAtPoint_ne_zero K p
    (by rwa [RatFunc.evalAtPoint_algebraMap] : RatFunc.evalAtPoint K p x ≠ 0)
private noncomputable def evalFX : SymVar N → RatFunc K | SymVar.f _ => RatFunc.X | _ => 1
private theorem ratFunc_one_sub_X_ne_zero : (1 : RatFunc K) - RatFunc.X ≠ 0 := fun h ↦ by
  have h1 : (1 : RatFunc K) = RatFunc.X := sub_eq_zero.mp h
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap (Polynomial K) (RatFunc K))] at h1
  simpa using congrArg (Polynomial.eval 0) (IsFractionRing.injective (Polynomial K) (RatFunc K) h1)

private noncomputable def sLamNum (i : Fin (2 * N)) : MvPolynomial (SymVar N) K :=
  if Even i.1 then MvPolynomial.X SymVar.c ^ 2 else 1
private noncomputable def sLamDen (i : Fin (2 * N)) : MvPolynomial (SymVar N) K :=
  if Even i.1 then 1 else MvPolynomial.X SymVar.c ^ 2
private noncomputable def sP1Poly (i : Fin (2 * N)) : MvPolynomial (SymVar N) K :=
  sLamNum i - MvPolynomial.X (SymVar.a i) ^ (2 * N + 1) * sLamDen i * MvPolynomial.X (SymVar.f i)
private noncomputable def sP2Poly (i : Fin (2 * N)) : MvPolynomial (SymVar N) K :=
  MvPolynomial.X (SymVar.a i) ^ (2 * N + 1) * sLamNum i - sLamDen i * MvPolynomial.X (SymVar.f i)

private theorem sP_props (i : Fin (2 * N)) :
    symPolyToFrac (sLamDen (K := K) i) ≠ 0 ∧
    symPolyToFrac (sP1Poly (K := K) i) ≠ 0 ∧ symPolyToFrac (sP2Poly (K := K) i) ≠ 0 ∧
    symPolyToFrac (sP1Poly (K := K) i) = symPolyToFrac (sLamDen i) *
      (varLambda K N i.1 ^ 2 - varA K N i ^ (2 * N + 1) * varF K N i) ∧
    symPolyToFrac (sP2Poly (K := K) i) = symPolyToFrac (sLamDen i) *
      (varA K N i ^ (2 * N + 1) * varLambda K N i.1 ^ 2 - varF K N i) := by
  have h1 : symPolyToFrac (sP1Poly (K := K) i) ≠ 0 := poly_map_ne_zero_of_eval (evalFX (K := K)) _
    (by by_cases he : Even i.1 <;> simpa [sP1Poly, sLamNum, sLamDen, he, evalFX] using
      ratFunc_one_sub_X_ne_zero (K := K))
  have h2 : symPolyToFrac (sP2Poly (K := K) i) ≠ 0 := poly_map_ne_zero_of_eval (evalFX (K := K)) _
    (by by_cases he : Even i.1 <;> simpa [sP2Poly, sLamNum, sLamDen, he, evalFX] using
      ratFunc_one_sub_X_ne_zero (K := K))
  by_cases he : Even i.1
  · have heZ : Even (i.1 : ℤ) := by simpa using he
    refine ⟨by simp [sLamDen, he], h1, h2, ?_, ?_⟩ <;>
      simp [sP1Poly, sP2Poly, sLamNum, sLamDen, he, varLambda_eq, heZ, varA_eq, varC_eq, varF_eq]
  · have heZ : ¬ Even (i.1 : ℤ) := by simpa using he
    have hc2 : RatFunc.mvX K (SymVar.c : SymVar N) ^ 2 ≠ 0 := pow_ne_zero _ (RatFunc.mvX_ne_zero _)
    refine ⟨by simp [sLamDen, he], h1, h2, ?_, ?_⟩ <;>
      { simp only [sP1Poly, sP2Poly, sLamNum, sLamDen, he, ↓reduceIte, varLambda_eq,
          gammaSeq_odd heZ, map_sub, map_mul, map_pow, map_one, symPolyToFrac_X, inv_pow, varA_eq,
          varC_eq, varF_eq]; field_simp [hc2] }

/-- Nonvanishing of $\lambda(i)^2 - a_{i+1}^{2N+1} f_{i+1}$ in `RatFuncN K N`. -/
theorem sFactor1_ne_zero (i : Fin (2 * N)) :
    varLambda K N i.1 ^ 2 - varA K N i ^ (2 * N + 1) * varF K N i ≠ 0 := fun h0 ↦
  (sP_props (K := K) i).2.1 (by rw [(sP_props (K := K) i).2.2.2.1, h0, mul_zero])
/-- Nonvanishing of $a_{i+1}^{2N+1} \lambda(i)^2 - f_{i+1}$ in `RatFuncN K N`. -/
theorem sFactor2_ne_zero (i : Fin (2 * N)) :
    varA K N i ^ (2 * N + 1) * varLambda K N i.1 ^ 2 - varF K N i ≠ 0 := fun h0 ↦
  (sP_props (K := K) i).2.2.1 (by rw [(sP_props (K := K) i).2.2.2.2, h0, mul_zero])

private noncomputable def sNumPoly (i : Fin (2 * N)) : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a j => if j = i then 1
    else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then
      MvPolynomial.X (SymVar.a i) * MvPolynomial.X (SymVar.a j) else MvPolynomial.X (SymVar.a j)
  | SymVar.b => MvPolynomial.X SymVar.b | SymVar.c => MvPolynomial.X SymVar.c
  | SymVar.t => MvPolynomial.X SymVar.t
  | SymVar.f j => if j.1 + 1 = i.1 then MvPolynomial.X (SymVar.f j) * sP1Poly i
    else if i.1 + 1 = j.1 then MvPolynomial.X (SymVar.f j) * sP2Poly i
    else MvPolynomial.X (SymVar.f j)
private noncomputable def sDenPoly (i : Fin (2 * N)) : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a j => if j = i then MvPolynomial.X (SymVar.a i) else 1
  | SymVar.b | SymVar.c | SymVar.t => 1
  | SymVar.f j => if j.1 + 1 = i.1 then sP2Poly i else if i.1 + 1 = j.1 then sP1Poly i else 1
private noncomputable def sVals (i : Fin (2 * N)) (v : SymVar N) : RatFuncN K N :=
  symPolyToFrac (sNumPoly i v) / symPolyToFrac (sDenPoly i v)
private theorem sVals_eq (i : Fin (2 * N)) (v : SymVar N) : sVals (K := K) i v =
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (sNumPoly i v) /
      algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (sDenPoly i v) := rfl

private theorem eval_sVals_sP (i : Fin (2 * N)) :
    RatFunc.mvEvalHom (sVals (K := K) i) (sP1Poly i) * varA K N i ^ (2 * N + 1) =
      symPolyToFrac (sP2Poly i) ∧
    RatFunc.mvEvalHom (sVals (K := K) i) (sP2Poly i) * varA K N i ^ (2 * N + 1) =
      symPolyToFrac (sP1Poly i) := by
  have hc : sVals (K := K) i SymVar.c = RatFunc.mvX K SymVar.c := by
    simp [sVals, sNumPoly, sDenPoly]
  have hL : RatFunc.mvEvalHom (sVals (K := K) i) (sLamNum i) = symPolyToFrac (sLamNum i) ∧
      RatFunc.mvEvalHom (sVals (K := K) i) (sLamDen i) = symPolyToFrac (sLamDen i) := by
    by_cases he : Even i.1 <;> simp [sLamNum, sLamDen, he, hc]
  have ha : sVals (K := K) i (SymVar.a i) = (varA K N i)⁻¹ := by
    simp [sVals, sNumPoly, sDenPoly, varA_eq]
  have hf : sVals (K := K) i (SymVar.f i) = varF K N i := by
    simp [sVals, sNumPoly, sDenPoly, varF_eq]
  have hAp : varA K N i ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero i)
  refine ⟨?_, ?_⟩ <;> simp only [sP1Poly, sP2Poly, map_sub, map_mul, map_pow, RatFunc.mvEvalHom_X,
    symPolyToFrac_X, hL.1, hL.2, ha, hf, inv_pow]
  · change (_ - (varA K N i ^ (2 * N + 1))⁻¹ * _ * varF K N i) * varA K N i ^ (2 * N + 1) =
      varA K N i ^ (2 * N + 1) * _ - _ * varF K N i; field_simp [hAp]
  · change ((varA K N i ^ (2 * N + 1))⁻¹ * _ - _ * varF K N i) * varA K N i ^ (2 * N + 1) =
      _ - varA K N i ^ (2 * N + 1) * _ * varF K N i; field_simp [hAp]

private theorem sDen_eval_ne_zero (i : Fin (2 * N)) (v : SymVar N) :
    RatFunc.mvEvalHom (sVals (K := K) i) (sDenPoly i v) ≠ 0 := fun h0 ↦ by
  cases v with
  | a j => by_cases hij : j = i <;> simp [sDenPoly, hij, sVals, sNumPoly] at h0
  | b | c | t => simp [sDenPoly] at h0
  | f j =>
    by_cases h1 : j.1 + 1 = i.1
    · simp only [sDenPoly, h1, ↓reduceIte] at h0
      have hm := (eval_sVals_sP (K := K) i).2; rw [h0, zero_mul] at hm
      exact (sP_props i).2.1 hm.symm
    · by_cases h2 : i.1 + 1 = j.1
      · simp only [sDenPoly, h1, h2, ↓reduceIte] at h0
        have hm := (eval_sVals_sP (K := K) i).1; rw [h0, zero_mul] at hm
        exact (sP_props i).2.2.1 hm.symm
      · simp [sDenPoly, h1, h2] at h0

private theorem sInv_eval (i : Fin (2 * N)) (v : SymVar N) :
    RatFunc.mvEvalHom (sVals (K := K) i) (sNumPoly i v) /
      RatFunc.mvEvalHom (sVals (K := K) i) (sDenPoly i v) = RatFunc.mvX K v := by
  have hA : RatFunc.mvX K (SymVar.a i) ≠ 0 := RatFunc.mvX_ne_zero _
  have hAp : varA K N i ^ (2 * N + 1) ≠ 0 := pow_ne_zero _ (varA_ne_zero i)
  cases v with
  | a j =>
    by_cases hij : j = i
    · subst hij; simp [sNumPoly, sDenPoly, sVals]
    · by_cases hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
      · simp only [sNumPoly, sDenPoly, hij, hadj, ↓reduceIte, map_mul, map_one, div_one,
          RatFunc.mvEvalHom_X, sVals, symPolyToFrac_X]; field_simp [hA]
      · simp [sNumPoly, sDenPoly, hij, hadj, sVals]
  | b | c | t => simp [sNumPoly, sDenPoly, sVals]
  | f j =>
    rw [div_eq_iff (sDen_eval_ne_zero i (SymVar.f j))]
    have hcross : symPolyToFrac (sP1Poly (K := K) i) * RatFunc.mvEvalHom (sVals i) (sP1Poly i) =
        symPolyToFrac (sP2Poly (K := K) i) * RatFunc.mvEvalHom (sVals i) (sP2Poly i) :=
      mul_right_cancel₀ hAp (by
        linear_combination symPolyToFrac (sP1Poly (K := K) i) * (eval_sVals_sP (K := K) i).1 -
          symPolyToFrac (sP2Poly (K := K) i) * (eval_sVals_sP (K := K) i).2)
    by_cases h1 : j.1 + 1 = i.1
    · simp only [sNumPoly, sDenPoly, h1, ↓reduceIte, map_mul, RatFunc.mvEvalHom_X, sVals,
        symPolyToFrac_X]; rw [div_mul_eq_mul_div, div_eq_iff (sP_props (K := K) i).2.2.1]
      linear_combination RatFunc.mvX K (SymVar.f j) * hcross
    · by_cases h2 : i.1 + 1 = j.1
      · simp only [sNumPoly, sDenPoly, h1, h2, ↓reduceIte, map_mul, RatFunc.mvEvalHom_X, sVals,
          symPolyToFrac_X]; rw [div_mul_eq_mul_div, div_eq_iff (sP_props (K := K) i).2.1]
        linear_combination -RatFunc.mvX K (SymVar.f j) * hcross
      · simp [sNumPoly, sDenPoly, h1, h2, sVals]

/-- Birational reflection $s_{i+1}$ ($0 \le i < 2N$, $1$-based $s_1, \dots, s_{2N}$) of type
$A_{2N}^{(1)}$ on `RatFuncN K N`. -/
noncomputable def sEquiv (_hN : 1 ≤ N) (i : Fin (2 * N)) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  RatFunc.mvRatFuncAlgEquiv (sVals i) (sVals i) (sNumPoly i) (sDenPoly i) (sNumPoly i)
    (sDenPoly i) (sVals_eq i) (sVals_eq i) (sDen_eval_ne_zero i) (sDen_eval_ne_zero i)
    (sInv_eval i) (sInv_eval i)

private theorem sEquiv_mvX (hN : 1 ≤ N) (i : Fin (2 * N)) (v : SymVar N) :
    sEquiv (K := K) hN i (RatFunc.mvX K v) = sVals i v :=
  RatFunc.mvRatFuncAlgEquiv_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v
/-- `sEquiv` is self-inverse. -/
@[simp] theorem sEquiv_symm (hN : 1 ≤ N) (i : Fin (2 * N)) :
    (sEquiv (K := K) hN i).symm = sEquiv hN i :=
  RatFunc.mvRatFunc_algEquiv_ext fun v ↦
    (RatFunc.mvRatFuncAlgEquiv_symm_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v).trans
      (sEquiv_mvX hN i v).symm
/-- Coordinate action of `sEquiv` on `varA`. -/
@[simp] theorem sEquiv_varA (hN : 1 ≤ N) (i j : Fin (2 * N)) :
    sEquiv (K := K) hN i (varA K N j) = if j = i then (varA K N i)⁻¹
      else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then varA K N i * varA K N j else varA K N j := by
  rw [varA_eq, sEquiv_mvX]; by_cases hij : j = i
  · subst hij; simp [sVals, sNumPoly, sDenPoly, varA_eq]
  · by_cases hadj : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 <;>
      simp [sVals, sNumPoly, sDenPoly, hij, hadj, varA_eq]
/-- Coordinate action of `sEquiv` on `varB`. -/
@[simp] theorem sEquiv_varB (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sEquiv (K := K) hN i (varB K N) = varB K N := by
  rw [varB_eq, sEquiv_mvX]; simp [sVals, sNumPoly, sDenPoly]
/-- Coordinate action of `sEquiv` on `varC`. -/
@[simp] theorem sEquiv_varC (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sEquiv (K := K) hN i (varC K N) = varC K N := by
  rw [varC_eq, sEquiv_mvX]; simp [sVals, sNumPoly, sDenPoly]
/-- Coordinate action of `sEquiv` on `varT`. -/
@[simp] theorem sEquiv_varT (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sEquiv (K := K) hN i (varT K N) = varT K N := by
  rw [varT_eq, sEquiv_mvX]; simp [sVals, sNumPoly, sDenPoly]
/-- Coordinate action of `sEquiv` on `varQ`. -/
@[simp] theorem sEquiv_varQ (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sEquiv (K := K) hN i (varQ K N) = varQ K N := by simp [varQ_eq]
/-- Coordinate action of `sEquiv` on `varEps`. -/
@[simp] theorem sEquiv_varEps (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sEquiv (K := K) hN i (varEps K N) = varEps K N := by simp [varEps_eq]
/-- Coordinate action of `sEquiv` on `varLambda`. -/
@[simp] theorem sEquiv_varLambda (hN : 1 ≤ N) (i : Fin (2 * N)) (l : ℤ) :
    sEquiv (K := K) hN i (varLambda K N l) = varLambda K N l := by
  by_cases hl : Even l <;> simp [varLambda_eq, hl]

/-- Coordinate action of `sEquiv` on `varA0`. -/
@[simp] theorem sEquiv_varA0 (hN : 1 ≤ N) (i : Fin (2 * N)) :
    sEquiv (K := K) hN i (varA0 K N) =
      if i.1 = 0 ∨ i.1 + 1 = 2 * N then varA K N i * varA0 K N else varA0 K N := by
  have hfac : ∀ k : Fin (2 * N), sEquiv (K := K) hN i (varA K N k) =
      ((if k = i then (varA K N i)⁻¹ ^ 2 else 1) * (if k.1 + 1 = i.1 then varA K N i else 1) *
        (if i.1 + 1 = k.1 then varA K N i else 1)) * varA K N k := fun k ↦ by
    have hA : varA K N i ≠ 0 := varA_ne_zero i; rw [sEquiv_varA]
    by_cases hki : k = i
    · subst hki; simp only [↓reduceIte, show ¬ k.1 + 1 = k.1 by omega, mul_one]; field_simp [hA]
    · by_cases h1 : k.1 + 1 = i.1
      · simp [hki, h1, show ¬ i.1 + 1 = k.1 by omega]
      · by_cases h2 : i.1 + 1 = k.1 <;> simp [hki, h1, h2]
  have hp2 : (∏ k : Fin (2 * N), if k.1 + 1 = i.1 then varA K N i else 1) =
      if 0 < i.1 then varA K N i else 1 := by
    split_ifs with h0
    · rw [Finset.prod_eq_single ⟨i.1 - 1, by omega⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun he ↦ absurd (by ext; dsimp; omega) hk) (by simp)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
    · exact Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hp3 : (∏ k : Fin (2 * N), if i.1 + 1 = k.1 then varA K N i else 1) =
      if i.1 + 1 < 2 * N then varA K N i else 1 := by
    split_ifs with hlt
    · rw [Finset.prod_eq_single ⟨i.1 + 1, hlt⟩
        (fun k _ hk ↦ ite_eq_right_iff.mpr fun he ↦ absurd (by ext; dsimp; omega) hk) (by simp)]
      simp
    · exact Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  have hprod : (∏ k : Fin (2 * N), sEquiv (K := K) hN i (varA K N k)) =
      ((varA K N i)⁻¹ ^ 2 * (if 0 < i.1 then varA K N i else 1) *
        (if i.1 + 1 < 2 * N then varA K N i else 1)) * ∏ k : Fin (2 * N), varA K N k := by
    simp_rw [hfac, Finset.prod_mul_distrib]; simp [hp2, hp3]
  have hA : varA K N i ≠ 0 := varA_ne_zero i
  have hP : (∏ k : Fin (2 * N), varA K N k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ varA_ne_zero k
  rw [varA0_eq, map_div₀, sEquiv_varQ, map_prod, hprod]
  split_ifs with h1 h2 h3 <;> try omega
  all_goals field_simp [hA, hP]

/-- Coordinate action of `sEquiv` on `varAExt` indexed modulo $2N + 1$. -/
@[simp] theorem sEquiv_varAExt (hN : 1 ≤ N) (i : Fin (2 * N)) (l : ℤ) :
    sEquiv (K := K) hN i (varAExt K N l) =
      if (l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) then (varA K N i)⁻¹
      else if (l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) + 1 ∨
          (l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) - 1 then
        varA K N i * varAExt K N l else varAExt K N l := by
  rw [varAExt_eq_varAFin_zmod]
  suffices ∀ m : Fin (2 * N + 1), (m.1 : ZMod (2 * N + 1)) = (l : ZMod (2 * N + 1)) →
      sEquiv (K := K) hN i (varAFin K N m) =
        if (l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) then (varA K N i)⁻¹
        else if (l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) + 1 ∨
            (l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) - 1 then
          varA K N i * varAFin K N m else varAFin K N m from
    this ⟨(l : ZMod (2 * N + 1)).val, (l : ZMod (2 * N + 1)).val_lt⟩
      (ZMod.natCast_zmod_val (l : ZMod (2 * N + 1)))
  intro m hm_eq
  have heq : ∀ x : ZMod (2 * N + 1), ((l : ZMod (2 * N + 1)) = x) ↔ m.1 = x.val := fun x ↦ by
    rw [← hm_eq, ← (ZMod.val_injective (n := 2 * N + 1)).eq_iff, ZMod.val_natCast_of_lt m.2]
  have h1 : ((l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1))) ↔ m.1 = i.1 + 1 := by
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have h2 : ((l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) + 1) ↔
      (i.1 + 1 = 2 * N ∧ m.1 = 0) ∨ (i.1 + 1 ≠ 2 * N ∧ m.1 = i.1 + 2) := by
    rw [heq, show ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) + 1 = ((i.1 + 2 : ℕ) : ZMod (2 * N + 1)) by
      push_cast; ring]
    by_cases hlast : i.1 + 1 = 2 * N
    · rw [show i.1 + 2 = 2 * N + 1 by omega, ZMod.natCast_self, ZMod.val_zero]; simp [hlast]
    · rw [ZMod.val_natCast_of_lt (by omega)]; simp [hlast]
  have h3 : ((l : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) - 1) ↔ m.1 = i.1 := by
    rw [heq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ZMod.val_natCast_of_lt (by omega)]
  simp only [h1, h2, h3]; clear heq h1 h2 h3 hm_eq
  have hi_lt : i.1 < 2 * N := i.2
  rcases m with ⟨_ | k, hk⟩
  · change sEquiv hN i (varAFin K N 0) = if 0 = i.1 + 1 then (varA K N i)⁻¹
      else if ((i.1 + 1 = 2 * N ∧ 0 = 0) ∨ (i.1 + 1 ≠ 2 * N ∧ 0 = i.1 + 2)) ∨ 0 = i.1 then
        varA K N i * varAFin K N 0 else varAFin K N 0
    rw [varAFin_zero, sEquiv_varA0 hN i]; split_ifs <;> grind
  · let j : Fin (2 * N) := ⟨k, by omega⟩
    have hji : (j = i) ↔ k = i.1 := ⟨fun h ↦ congrArg Fin.val h, fun h ↦ Fin.ext h⟩
    have hjv : j.1 = k := rfl
    change sEquiv hN i (varAFin K N j.succ) = if k + 1 = i.1 + 1 then (varA K N i)⁻¹
      else if ((i.1 + 1 = 2 * N ∧ k + 1 = 0) ∨ (i.1 + 1 ≠ 2 * N ∧ k + 1 = i.1 + 2)) ∨ k + 1 = i.1
      then varA K N i * varAFin K N j.succ else varAFin K N j.succ
    rw [varAFin_succ, sEquiv_varA hN i j, hjv]; simp only [hji]; split_ifs <;> grind

/-- Coordinate action of `sEquiv` on `varAFin`. -/
theorem sEquiv_varAFin (hN : 1 ≤ N) (i : Fin (2 * N)) (j : Fin (2 * N + 1)) :
    sEquiv (K := K) hN i (varAFin K N j) =
      if (j.1 : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) then (varA K N i)⁻¹
      else if (j.1 : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) + 1 ∨
          (j.1 : ZMod (2 * N + 1)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) - 1 then
        varA K N i * varAFin K N j else varAFin K N j := by
  rw [varAFin_eq_varAExt, sEquiv_varAExt hN i j.1]; simp

/-- Coordinate action of `sEquiv` on `varF`. -/
@[simp] theorem sEquiv_varF (hN : 1 ≤ N) (i j : Fin (2 * N)) :
    sEquiv (K := K) hN i (varF K N j) =
      if j.1 + 1 = i.1 then
        varF K N j * (varLambda K N i.1 ^ 2 - varA K N i ^ (2 * N + 1) * varF K N i) /
          (varA K N i ^ (2 * N + 1) * varLambda K N i.1 ^ 2 - varF K N i)
      else if i.1 + 1 = j.1 then
        varF K N j * (varA K N i ^ (2 * N + 1) * varLambda K N i.1 ^ 2 - varF K N i) /
          (varLambda K N i.1 ^ 2 - varA K N i ^ (2 * N + 1) * varF K N i)
      else varF K N j := by
  rw [varF_eq, sEquiv_mvX]; obtain ⟨hd, _, _, hp1, hp2⟩ := sP_props (K := K) i
  by_cases h1 : j.1 + 1 = i.1
  · simp only [sVals, sNumPoly, sDenPoly, h1, ↓reduceIte, map_mul, symPolyToFrac_X, hp1, hp2,
      ← varF_eq]; field_simp [hd, sFactor2_ne_zero (K := K) i]
  · by_cases h2 : i.1 + 1 = j.1
    · simp only [sVals, sNumPoly, sDenPoly, h1, h2, ↓reduceIte, map_mul, symPolyToFrac_X, hp1, hp2,
        ← varF_eq]; field_simp [hd, sFactor1_ne_zero (K := K) i]
    · simp [sVals, sNumPoly, sDenPoly, h1, h2]

private noncomputable def w1NumPoly : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a _ | SymVar.c | SymVar.t => 1
  | SymVar.b => MvPolynomial.X SymVar.t ^ ((2 * N - 1) * (2 * N + 1)) * MvPolynomial.X SymVar.b
  | SymVar.f j => MvPolynomial.X (SymVar.f (Fin.rev j))
private noncomputable def w1DenPoly : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a j => MvPolynomial.X (SymVar.a (Fin.rev j)) | SymVar.b | SymVar.f _ => 1
  | SymVar.c => MvPolynomial.X SymVar.c | SymVar.t => MvPolynomial.X SymVar.t
private noncomputable def w1Vals (v : SymVar N) : RatFuncN K N :=
  symPolyToFrac (w1NumPoly v) / symPolyToFrac (w1DenPoly v)
private theorem w1Vals_eq (v : SymVar N) : w1Vals (K := K) (N := N) v =
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (w1NumPoly v) /
      algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (w1DenPoly v) := rfl

/-- Birational reflection $w_1$ of type $A_1^{(1)}$ on `RatFuncN K N`. -/
noncomputable def w1Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  have hden : ∀ v, RatFunc.mvEvalHom (w1Vals (K := K)) (w1DenPoly v) ≠ 0 := fun v ↦ by
    cases v <;> simp [w1DenPoly, w1Vals, w1NumPoly]
  have hinv : ∀ v, RatFunc.mvEvalHom (w1Vals (K := K)) (w1NumPoly v) /
      RatFunc.mvEvalHom (w1Vals (K := K)) (w1DenPoly v) = RatFunc.mvX K v := fun
    | SymVar.b => by
      simp only [w1NumPoly, w1DenPoly, w1Vals, map_mul, map_pow, map_one, div_one, one_div,
        RatFunc.mvEvalHom_X, symPolyToFrac_X, inv_pow]
      field_simp [pow_ne_zero ((2 * N - 1) * (2 * N + 1))
        (RatFunc.mvX_ne_zero (K := K) (SymVar.t : SymVar N))]
    | SymVar.a _ | SymVar.c | SymVar.t | SymVar.f _ => by simp [w1NumPoly, w1DenPoly, w1Vals]
  let _ := hN
  RatFunc.mvRatFuncAlgEquiv w1Vals w1Vals w1NumPoly w1DenPoly w1NumPoly w1DenPoly
    w1Vals_eq w1Vals_eq hden hden hinv hinv

private theorem w1Equiv_mvX (hN : 1 ≤ N) (v : SymVar N) :
    w1Equiv (K := K) hN (RatFunc.mvX K v) = w1Vals v :=
  RatFunc.mvRatFuncAlgEquiv_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v
/-- `w1Equiv` is self-inverse. -/
@[simp] theorem w1Equiv_symm (hN : 1 ≤ N) : (w1Equiv (K := K) hN).symm = w1Equiv hN :=
  RatFunc.mvRatFunc_algEquiv_ext fun v ↦
    (RatFunc.mvRatFuncAlgEquiv_symm_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v).trans (w1Equiv_mvX hN v).symm
/-- Coordinate action of `w1Equiv` on `varA`. -/
@[simp] theorem w1Equiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    w1Equiv (K := K) hN (varA K N i) = (varA K N (Fin.rev i))⁻¹ := by
  rw [varA_eq, w1Equiv_mvX]; simp [w1Vals, w1NumPoly, w1DenPoly, varA_eq]
/-- Coordinate action of `w1Equiv` on `varB`. -/
@[simp] theorem w1Equiv_varB (hN : 1 ≤ N) :
    w1Equiv (K := K) hN (varB K N) = varQ K N ^ (2 * N + 1) * varB K N := by
  rw [varQ_eq_pow hN, ← pow_mul, varB_eq, w1Equiv_mvX]
  simp [w1Vals, w1NumPoly, w1DenPoly, varT_eq]
/-- Coordinate action of `w1Equiv` on `varC`. -/
@[simp] theorem w1Equiv_varC (hN : 1 ≤ N) : w1Equiv (K := K) hN (varC K N) = (varC K N)⁻¹ := by
  rw [varC_eq, w1Equiv_mvX]; simp [w1Vals, w1NumPoly, w1DenPoly]
/-- Coordinate action of `w1Equiv` on `varT`. -/
@[simp] theorem w1Equiv_varT (hN : 1 ≤ N) : w1Equiv (K := K) hN (varT K N) = (varT K N)⁻¹ := by
  rw [varT_eq, w1Equiv_mvX]; simp [w1Vals, w1NumPoly, w1DenPoly]
/-- Coordinate action of `w1Equiv` on `varQ`. -/
@[simp] theorem w1Equiv_varQ (hN : 1 ≤ N) : w1Equiv (K := K) hN (varQ K N) = (varQ K N)⁻¹ := by
  rw [varQ_eq, map_zpow₀, w1Equiv_varT, inv_zpow]
/-- Coordinate action of `w1Equiv` on `varEps`. -/
@[simp] theorem w1Equiv_varEps (hN : 1 ≤ N) :
    w1Equiv (K := K) hN (varEps K N) = (varEps K N)⁻¹ := by
  rw [varEps_eq, map_zpow₀, w1Equiv_varT, inv_zpow]
/-- Coordinate action of `w1Equiv` on `varLambda`. -/
@[simp] theorem w1Equiv_varLambda (hN : 1 ≤ N) (l : ℤ) :
    w1Equiv (K := K) hN (varLambda K N l) = (varLambda K N l)⁻¹ := by
  by_cases hl : Even l <;> simp [varLambda_eq, hl]
/-- Coordinate action of `w1Equiv` on `varA0`. -/
@[simp] theorem w1Equiv_varA0 (hN : 1 ≤ N) : w1Equiv (K := K) hN (varA0 K N) = (varA0 K N)⁻¹ := by
  have hrev : (∏ i : Fin (2 * N), varA K N (Fin.rev i)) = ∏ i : Fin (2 * N), varA K N i :=
    Equiv.prod_comp Fin.revPerm (fun i ↦ varA K N i)
  rw [varA0_eq, map_div₀, w1Equiv_varQ, map_prod]
  simp only [w1Equiv_varA, Finset.prod_inv_distrib, hrev, inv_div_inv, inv_div]
/-- Coordinate action of `w1Equiv` on `varAExt`. -/
@[simp] theorem w1Equiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    w1Equiv (K := K) hN (varAExt K N l) = (varAExt K N (-l))⁻¹ := by
  rw [varAExt_eq_varAFin_zmod]
  suffices ∀ m : Fin (2 * N + 1), (m.1 : ZMod (2 * N + 1)) = (l : ZMod (2 * N + 1)) →
      w1Equiv (K := K) hN (varAFin K N m) = (varAExt K N (-l))⁻¹ from
    this ⟨(l : ZMod (2 * N + 1)).val, (l : ZMod (2 * N + 1)).val_lt⟩
      (ZMod.natCast_zmod_val (l : ZMod (2 * N + 1)))
  intro m hm_eq; cases m using Fin.cases with
  | zero =>
    simp only [Fin.val_zero, Nat.cast_zero] at hm_eq
    rw [varAFin_zero, w1Equiv_varA0, varAExt_eq_of_zmod_eq
      (show ((-l : ℤ) : ZMod (2 * N + 1)) = ((0 : ℤ) : ZMod (2 * N + 1)) by
        push_cast; rw [← hm_eq]; ring), varAExt_zero]
  | succ i =>
    simp only [Fin.val_succ] at hm_eq; rw [varAFin_succ, w1Equiv_varA]
    have hrev : ((-l : ℤ) : ZMod (2 * N + 1)) =
        ((((Fin.rev i).1 + 1 : ℕ) : ℤ) : ZMod (2 * N + 1)) := by
      have hsum : ((i.1 + 1 : ℕ) : ZMod (2 * N + 1)) + ((Fin.rev i).1 + 1 : ℕ) = 0 := by
        rw [← Nat.cast_add, show i.1 + 1 + ((Fin.rev i).1 + 1) = 2 * N + 1 by simp [Fin.rev]; omega,
          ZMod.natCast_self]
      rw [Int.cast_neg, Int.cast_natCast, ← hm_eq]; linear_combination -hsum
    rw [varAExt_eq_of_zmod_eq hrev, Nat.cast_add, Nat.cast_one, varAExt_succ_nat]
/-- Coordinate action of `w1Equiv` on `varAFin`. -/
theorem w1Equiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    w1Equiv (K := K) hN (varAFin K N j) = (varAExt K N (-j.1))⁻¹ := by
  rw [varAFin_eq_varAExt, w1Equiv_varAExt]
/-- Coordinate action of `w1Equiv` on `varF`. -/
@[simp] theorem w1Equiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    w1Equiv (K := K) hN (varF K N i) = varF K N (Fin.rev i) := by
  rw [varF_eq, w1Equiv_mvX]; simp [w1Vals, w1NumPoly, w1DenPoly, varF_eq]

private noncomputable def piAProdPoly : MvPolynomial (SymVar N) K :=
  ∏ i : Fin (2 * N), MvPolynomial.X (SymVar.a i) ^ (2 * N - i.1)
private noncomputable def piFOddPoly : MvPolynomial (SymVar N) K :=
  ∏ m : Fin N, MvPolynomial.X (SymVar.f ⟨2 * m.1, by omega⟩)
private noncomputable def piFEvenPoly : MvPolynomial (SymVar N) K :=
  ∏ m : Fin N, MvPolynomial.X (SymVar.f ⟨2 * m.1 + 1, by omega⟩)
private noncomputable def rotNumPoly (_hN : 1 ≤ N) : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a j => if h : j.1 + 1 < 2 * N then MvPolynomial.X (SymVar.a ⟨j.1 + 1, h⟩)
    else MvPolynomial.X SymVar.t ^ (2 * N - 1)
  | SymVar.b => MvPolynomial.X SymVar.t ^ (2 * N - 1) * MvPolynomial.X SymVar.b
  | SymVar.c => 1 | SymVar.t => MvPolynomial.X SymVar.t
  | SymVar.f j => MvPolynomial.X (SymVar.f (if h : j.1 + 1 < 2 * N then ⟨j.1 + 1, h⟩
    else ⟨0, by omega⟩))
private noncomputable def rotDenPoly : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a j => if j.1 + 1 < 2 * N then 1 else ∏ k : Fin (2 * N), MvPolynomial.X (SymVar.a k)
  | SymVar.b | SymVar.t | SymVar.f _ => 1 | SymVar.c => MvPolynomial.X SymVar.c
private noncomputable def rotInvNumPoly (hN : 1 ≤ N) : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a j => if j.1 = 0 then MvPolynomial.X SymVar.t ^ (2 * N - 1)
    else MvPolynomial.X (SymVar.a ⟨j.1 - 1, by omega⟩)
  | SymVar.b => MvPolynomial.X SymVar.b | SymVar.c => 1 | SymVar.t => MvPolynomial.X SymVar.t
  | SymVar.f j => MvPolynomial.X (SymVar.f (if j.1 = 0 then ⟨2 * N - 1, by omega⟩
    else ⟨j.1 - 1, by omega⟩))
private noncomputable def rotInvDenPoly : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.a j => if j.1 = 0 then ∏ k : Fin (2 * N), MvPolynomial.X (SymVar.a k) else 1
  | SymVar.b => MvPolynomial.X SymVar.t ^ (2 * N - 1)
  | SymVar.c => MvPolynomial.X SymVar.c | SymVar.t | SymVar.f _ => 1
private noncomputable def rotVals (hN : 1 ≤ N) (v : SymVar N) : RatFuncN K N :=
  symPolyToFrac (rotNumPoly hN v) / symPolyToFrac (rotDenPoly v)
private noncomputable def rotInvVals (hN : 1 ≤ N) (v : SymVar N) : RatFuncN K N :=
  symPolyToFrac (rotInvNumPoly hN v) / symPolyToFrac (rotInvDenPoly v)
private theorem rotVals_eq (hN : 1 ≤ N) (v : SymVar N) : rotVals (K := K) hN v =
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (rotNumPoly hN v) /
      algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (rotDenPoly v) := rfl
private theorem rotInvVals_eq (hN : 1 ≤ N) (v : SymVar N) : rotInvVals (K := K) hN v =
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (rotInvNumPoly hN v) /
      algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (rotInvDenPoly v) := rfl

private theorem eval_rot_prods (hN : 1 ≤ N) :
    (∏ k : Fin (2 * N), rotVals (K := K) hN (SymVar.a k)) * varA K N ⟨0, by omega⟩ =
      varT K N ^ (2 * N - 1) ∧
    (∏ k : Fin (2 * N), rotInvVals (K := K) hN (SymVar.a k)) * varA K N ⟨2 * N - 1, by omega⟩ =
      varT K N ^ (2 * N - 1) := by
  refine ⟨?_, ?_⟩
  · rw [prod_fin_split_last (by omega) (fun k ↦ rotVals (K := K) hN (SymVar.a k)),
      show rotVals (K := K) hN (SymVar.a ⟨2 * N - 1, by omega⟩) =
        varT K N ^ (2 * N - 1) / ∏ k, varA K N k by simp [rotVals, rotNumPoly, rotDenPoly,
          show ¬ (2 * N - 1) + 1 < 2 * N by omega, varA_eq, varT_eq],
      show (∏ r : Fin (2 * N - 1), rotVals (K := K) hN (SymVar.a ⟨r.1, by omega⟩)) =
        ∏ r : Fin (2 * N - 1), varA K N ⟨r.1 + 1, by omega⟩ from Finset.prod_congr rfl fun r _ ↦ by
          simp [rotVals, rotNumPoly, rotDenPoly, show r.1 + 1 < 2 * N by omega, varA_eq],
      prod_fin_split_first (by omega) (varA K N)]
    field_simp [varA_ne_zero (K := K) (N := N) ⟨0, by omega⟩,
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varA_ne_zero _ :
        (∏ r : Fin (2 * N - 1), varA K N ⟨r.1 + 1, by omega⟩) ≠ 0)]
  · rw [prod_fin_split_first (by omega) (fun k ↦ rotInvVals (K := K) hN (SymVar.a k)),
      show rotInvVals (K := K) hN (SymVar.a ⟨0, by omega⟩) =
        varT K N ^ (2 * N - 1) / ∏ k, varA K N k by
        simp [rotInvVals, rotInvNumPoly, rotInvDenPoly, varA_eq, varT_eq],
      show (∏ r : Fin (2 * N - 1), rotInvVals (K := K) hN (SymVar.a ⟨r.1 + 1, by omega⟩)) =
        ∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩ from
        Finset.prod_congr rfl fun r _ ↦ by simp [rotInvVals, rotInvNumPoly, rotInvDenPoly, varA_eq],
      prod_fin_split_last (by omega) (varA K N)]
    field_simp [varA_ne_zero (K := K) (N := N) ⟨2 * N - 1, by omega⟩,
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varA_ne_zero _ :
        (∏ r : Fin (2 * N - 1), varA K N ⟨r.1, by omega⟩) ≠ 0)]

private noncomputable def rotEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  have hp1 := (eval_rot_prods (K := K) hN).1; have hp2 := (eval_rot_prods (K := K) hN).2
  have hP1 : (∏ k : Fin (2 * N), rotVals (K := K) hN (SymVar.a k)) ≠ 0 := fun h0 ↦
    pow_ne_zero _ varT_ne_zero (by rw [h0, zero_mul] at hp1; exact hp1.symm)
  have hP2 : (∏ k : Fin (2 * N), rotInvVals (K := K) hN (SymVar.a k)) ≠ 0 := fun h0 ↦
    pow_ne_zero _ varT_ne_zero (by rw [h0, zero_mul] at hp2; exact hp2.symm)
  have hden : ∀ v, RatFunc.mvEvalHom (rotInvVals (K := K) hN) (rotDenPoly v) ≠ 0 := fun
    | SymVar.a j => by by_cases hj : j.1 + 1 < 2 * N <;> simp [rotDenPoly, hj, hP2]
    | SymVar.b | SymVar.t | SymVar.f _ => by simp [rotDenPoly]
    | SymVar.c => by simp [rotDenPoly, rotInvVals, rotInvNumPoly, rotInvDenPoly]
  have hinvDen : ∀ v, RatFunc.mvEvalHom (rotVals (K := K) hN) (rotInvDenPoly v) ≠ 0 := fun
    | SymVar.a j => by by_cases hj : j.1 = 0 <;> simp [rotInvDenPoly, hj, hP1]
    | SymVar.b | SymVar.c => by simp [rotInvDenPoly, rotVals, rotNumPoly, rotDenPoly]
    | SymVar.t | SymVar.f _ => by simp [rotInvDenPoly]
  have hleft : ∀ v, RatFunc.mvEvalHom (rotInvVals (K := K) hN) (rotNumPoly hN v) /
      RatFunc.mvEvalHom (rotInvVals (K := K) hN) (rotDenPoly v) = RatFunc.mvX K v := fun
    | SymVar.a j => by
      by_cases hj : j.1 + 1 < 2 * N
      · simp [rotNumPoly, rotDenPoly, hj, rotInvVals, rotInvNumPoly, rotInvDenPoly]
      · rw [div_eq_iff (hden (SymVar.a j))]; simp only [rotNumPoly, rotDenPoly, hj, ↓reduceDIte,
          ↓reduceIte, map_pow, map_prod, RatFunc.mvEvalHom_X, show rotInvVals (K := K) hN SymVar.t =
            varT K N by simp [rotInvVals, rotInvNumPoly, rotInvDenPoly, varT_eq]]
        rw [show j = ⟨2 * N - 1, by omega⟩ by ext; dsimp; omega]
        exact hp2.symm.trans (mul_comm _ _)
    | SymVar.b => by
      simp only [rotNumPoly, rotDenPoly, map_mul, map_pow, map_one, div_one, RatFunc.mvEvalHom_X,
        rotInvVals, rotInvNumPoly, rotInvDenPoly, symPolyToFrac_X]
      field_simp [pow_ne_zero (2 * N - 1) (RatFunc.mvX_ne_zero (K := K) (SymVar.t : SymVar N))]
    | SymVar.c | SymVar.t => by simp [rotNumPoly, rotDenPoly, rotInvVals, rotInvNumPoly,
        rotInvDenPoly]
    | SymVar.f j => by
      by_cases hj : j.1 + 1 < 2 * N
      · simp only [rotNumPoly, rotDenPoly, hj, ↓reduceDIte, map_one, div_one, RatFunc.mvEvalHom_X,
          rotInvVals, rotInvNumPoly, rotInvDenPoly, show ¬ j.1 + 1 = 0 by omega, ↓reduceIte,
          symPolyToFrac_X]; congr 2
      · simp only [rotNumPoly, rotDenPoly, hj, ↓reduceDIte, map_one, div_one, RatFunc.mvEvalHom_X,
          rotInvVals, rotInvNumPoly, rotInvDenPoly, ↓reduceIte, symPolyToFrac_X]
        rw [show j = ⟨2 * N - 1, by omega⟩ by ext; dsimp; omega]
  have hright : ∀ v, RatFunc.mvEvalHom (rotVals (K := K) hN) (rotInvNumPoly hN v) /
      RatFunc.mvEvalHom (rotVals (K := K) hN) (rotInvDenPoly v) = RatFunc.mvX K v := fun
    | SymVar.a j => by
      by_cases hj : j.1 = 0
      · rw [div_eq_iff (hinvDen (SymVar.a j))]; simp only [rotInvNumPoly, rotInvDenPoly, hj,
          ↓reduceIte, map_pow, map_prod, RatFunc.mvEvalHom_X, show rotVals (K := K) hN SymVar.t =
            varT K N by simp [rotVals, rotNumPoly, rotDenPoly, varT_eq]]
        rw [show j = ⟨0, by omega⟩ by ext; exact hj]; exact hp1.symm.trans (mul_comm _ _)
      · simp only [rotInvNumPoly, rotInvDenPoly, hj, ↓reduceIte, map_one, div_one,
          RatFunc.mvEvalHom_X, rotVals, rotNumPoly, rotDenPoly, show j.1 - 1 + 1 < 2 * N by omega,
          ↓reduceDIte, symPolyToFrac_X]; congr 2; ext; dsimp; omega
    | SymVar.b => by
      simp only [rotInvNumPoly, rotInvDenPoly, map_pow, RatFunc.mvEvalHom_X, rotVals, rotNumPoly,
        rotDenPoly, map_mul, map_one, div_one, symPolyToFrac_X]
      field_simp [pow_ne_zero (2 * N - 1) (RatFunc.mvX_ne_zero (K := K) (SymVar.t : SymVar N))]
    | SymVar.c | SymVar.t => by simp [rotInvNumPoly, rotInvDenPoly, rotVals, rotNumPoly, rotDenPoly]
    | SymVar.f j => by
      by_cases hj : j.1 = 0
      · simp only [rotInvNumPoly, rotInvDenPoly, hj, ↓reduceIte, map_one, div_one,
          RatFunc.mvEvalHom_X, rotVals, rotNumPoly, rotDenPoly,
          show ¬ (2 * N - 1) + 1 < 2 * N by omega, ↓reduceDIte, symPolyToFrac_X]
        congr 2; ext; dsimp; omega
      · simp only [rotInvNumPoly, rotInvDenPoly, hj, ↓reduceIte, map_one, div_one,
          RatFunc.mvEvalHom_X, rotVals, rotNumPoly, rotDenPoly, show j.1 - 1 + 1 < 2 * N by omega,
          ↓reduceDIte, symPolyToFrac_X]; congr 2; ext; dsimp; omega
  RatFunc.mvRatFuncAlgEquiv (rotVals hN) (rotInvVals hN) (rotNumPoly hN) rotDenPoly
    (rotInvNumPoly hN) rotInvDenPoly (rotVals_eq hN) (rotInvVals_eq hN) hden hinvDen hleft hright

private theorem rotEquiv_mvX (hN : 1 ≤ N) (v : SymVar N) :
    rotEquiv (K := K) hN (RatFunc.mvX K v) = rotVals hN v :=
  RatFunc.mvRatFuncAlgEquiv_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v

private noncomputable def iotaNumCorePoly : MvPolynomial (SymVar N) K :=
  -(MvPolynomial.X SymVar.c ^ 4 * piAProdPoly * piFEvenPoly +
    MvPolynomial.X SymVar.t ^ ((2 * N - 1) * (2 * N + 1)) *
      MvPolynomial.X SymVar.b * MvPolynomial.X SymVar.c ^ 3)
private noncomputable def iotaNumPoly : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.f j => if j.1 = 0 then iotaNumCorePoly else MvPolynomial.X (SymVar.f j)
  | v => MvPolynomial.X v
private noncomputable def iotaDenPoly : SymVar N → MvPolynomial (SymVar N) K
  | SymVar.f j => if j.1 = 0 then piAProdPoly * piFOddPoly else 1 | _ => 1
private noncomputable def iotaVals (v : SymVar N) : RatFuncN K N :=
  symPolyToFrac (iotaNumPoly v) / symPolyToFrac (iotaDenPoly v)
private theorem iotaVals_eq (v : SymVar N) : iotaVals (K := K) (N := N) v =
    algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (iotaNumPoly v) /
      algebraMap (MvPolynomial (SymVar N) K) (RatFuncN K N) (iotaDenPoly v) := rfl

private theorem eval_iotaVals_core (hN : 1 ≤ N) :
    RatFunc.mvEvalHom (iotaVals (K := K) (N := N)) iotaNumCorePoly =
      symPolyToFrac iotaNumCorePoly ∧
    RatFunc.mvEvalHom (iotaVals (K := K) (N := N)) (piAProdPoly * piFOddPoly) *
      RatFunc.mvX K (SymVar.f ⟨0, by omega⟩) = symPolyToFrac iotaNumCorePoly := by
  refine ⟨by simp [iotaNumCorePoly, piAProdPoly, piFEvenPoly, iotaVals, iotaNumPoly, iotaDenPoly],
    ?_⟩
  have hA : RatFunc.mvEvalHom (iotaVals (K := K) (N := N)) piAProdPoly =
      symPolyToFrac piAProdPoly := by simp [piAProdPoly, iotaVals, iotaNumPoly, iotaDenPoly]
  have hO : RatFunc.mvEvalHom (iotaVals (K := K) (N := N)) piFOddPoly *
      RatFunc.mvX K (SymVar.f ⟨0, by omega⟩) =
      iotaVals (K := K) (N := N) (SymVar.f ⟨0, by omega⟩) * symPolyToFrac piFOddPoly := by
    simp only [piFOddPoly, map_prod, RatFunc.mvEvalHom_X, symPolyToFrac_X]
    rw [prod_fin_split_first hN (fun m ↦ iotaVals (K := K) (N := N) (SymVar.f ⟨2 * m.1, by omega⟩)),
      prod_fin_split_first hN (fun m ↦ RatFunc.mvX K (SymVar.f ⟨2 * m.1, by omega⟩))]
    have htail : (∏ r : Fin (N - 1),
          iotaVals (K := K) (N := N) (SymVar.f ⟨2 * (r.1 + 1), by omega⟩)) =
        ∏ r : Fin (N - 1), RatFunc.mvX K (SymVar.f ⟨2 * (r.1 + 1), by omega⟩) :=
      Finset.prod_congr rfl fun r _ ↦ by simp [iotaVals, iotaNumPoly, iotaDenPoly]
    dsimp only; rw [htail]; ring
  have hd_ne : symPolyToFrac (piAProdPoly * piFOddPoly : MvPolynomial (SymVar N) K) ≠ 0 := by
    simp only [map_mul, piAProdPoly, piFOddPoly, map_prod, map_pow, symPolyToFrac_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (RatFunc.mvX_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ RatFunc.mvX_ne_zero _)
  rw [map_mul, hA, mul_assoc, hO, ← mul_left_comm, ← map_mul]
  simpa [iotaVals, iotaNumPoly, iotaDenPoly, mul_comm] using
    div_mul_cancel₀ (symPolyToFrac (iotaNumCorePoly (K := K) (N := N))) hd_ne

private noncomputable def iotaF1Equiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  have hc_ne : symPolyToFrac (iotaNumCorePoly (K := K) (N := N)) ≠ 0 :=
    poly_map_ne_zero_of_eval (fun | SymVar.b => (0 : K) | _ => 1) iotaNumCorePoly
      (by simp [iotaNumCorePoly, piAProdPoly, piFEvenPoly])
  have hden : ∀ v, RatFunc.mvEvalHom (iotaVals (K := K) (N := N)) (iotaDenPoly v) ≠ 0 := fun
    | SymVar.f j => by
      by_cases hj : j.1 = 0
      · simp only [iotaDenPoly, hj, ↓reduceIte]; intro h0
        have hm := (eval_iotaVals_core (K := K) hN).2; rw [h0, zero_mul] at hm; exact hc_ne hm.symm
      · simp [iotaDenPoly, hj]
    | SymVar.a _ | SymVar.b | SymVar.c | SymVar.t => by simp [iotaDenPoly]
  have hinv : ∀ v, RatFunc.mvEvalHom (iotaVals (K := K) (N := N)) (iotaNumPoly v) /
      RatFunc.mvEvalHom (iotaVals (K := K) (N := N)) (iotaDenPoly v) = RatFunc.mvX K v := fun
    | SymVar.f j => by
      by_cases hj : j.1 = 0
      · rw [div_eq_iff (hden (SymVar.f j)), show j = ⟨0, by omega⟩ by ext; exact hj]
        simp only [iotaNumPoly, iotaDenPoly, ↓reduceIte, (eval_iotaVals_core (K := K) hN).1]
        exact ((mul_comm _ _).trans (eval_iotaVals_core (K := K) hN).2).symm
      · simp [iotaNumPoly, iotaDenPoly, hj, iotaVals]
    | SymVar.a _ | SymVar.b | SymVar.c | SymVar.t => by simp [iotaNumPoly, iotaDenPoly, iotaVals]
  RatFunc.mvRatFuncAlgEquiv iotaVals iotaVals iotaNumPoly iotaDenPoly iotaNumPoly iotaDenPoly
    iotaVals_eq iotaVals_eq hden hden hinv hinv

private theorem iotaF1Equiv_mvX (hN : 1 ≤ N) (v : SymVar N) :
    iotaF1Equiv (K := K) hN (RatFunc.mvX K v) = iotaVals v :=
  RatFunc.mvRatFuncAlgEquiv_apply_X _ _ _ _ _ _ _ _ _ _ _ _ v

/-- Diagram automorphism $\pi$ of infinite order on `RatFuncN K N`. -/
noncomputable def piEquiv (hN : 1 ≤ N) : RatFuncN K N ≃ₐ[K] RatFuncN K N :=
  iotaF1Equiv hN * rotEquiv hN
/-- Coordinate action of `piEquiv` on `varA`. -/
@[simp] theorem piEquiv_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    piEquiv (K := K) hN (varA K N i) =
      if h : i.1 + 1 < 2 * N then varA K N ⟨i.1 + 1, h⟩ else varA0 K N := by
  rw [piEquiv, AlgEquiv.mul_apply, varA_eq, rotEquiv_mvX]
  by_cases hi : i.1 + 1 < 2 * N <;> simp [rotVals, rotNumPoly, rotDenPoly, hi, iotaF1Equiv_mvX,
    iotaVals, iotaNumPoly, iotaDenPoly, varA0_eq, varQ_eq_pow hN, varA_eq, varT_eq]
/-- Coordinate action of `piEquiv` on `varB`. -/
@[simp] theorem piEquiv_varB (hN : 1 ≤ N) :
    piEquiv (K := K) hN (varB K N) = varQ K N * varB K N := by
  rw [piEquiv, AlgEquiv.mul_apply, varQ_eq_pow hN, varB_eq, rotEquiv_mvX]
  simp [rotVals, rotNumPoly, rotDenPoly, iotaF1Equiv_mvX, iotaVals, iotaNumPoly, iotaDenPoly,
    varT_eq]
/-- Coordinate action of `piEquiv` on `varC`. -/
@[simp] theorem piEquiv_varC (hN : 1 ≤ N) : piEquiv (K := K) hN (varC K N) = (varC K N)⁻¹ := by
  rw [piEquiv, AlgEquiv.mul_apply, varC_eq, rotEquiv_mvX]
  simp [rotVals, rotNumPoly, rotDenPoly, iotaF1Equiv_mvX, iotaVals, iotaNumPoly, iotaDenPoly]
/-- Coordinate action of `piEquiv` on `varT`. -/
@[simp] theorem piEquiv_varT (hN : 1 ≤ N) : piEquiv (K := K) hN (varT K N) = varT K N := by
  rw [piEquiv, AlgEquiv.mul_apply, varT_eq, rotEquiv_mvX]
  simp [rotVals, rotNumPoly, rotDenPoly, iotaF1Equiv_mvX, iotaVals, iotaNumPoly, iotaDenPoly]
/-- Coordinate action of `piEquiv` on `varQ`. -/
@[simp] theorem piEquiv_varQ (hN : 1 ≤ N) : piEquiv (K := K) hN (varQ K N) = varQ K N := by
  simp [varQ_eq]
/-- Coordinate action of `piEquiv` on `varEps`. -/
@[simp] theorem piEquiv_varEps (hN : 1 ≤ N) : piEquiv (K := K) hN (varEps K N) = varEps K N := by
  simp [varEps_eq]
/-- Coordinate action of `piEquiv` on `varLambda`. -/
@[simp] theorem piEquiv_varLambda (hN : 1 ≤ N) (l : ℤ) :
    piEquiv (K := K) hN (varLambda K N l) = (varLambda K N l)⁻¹ := by
  by_cases hl : Even l <;> simp [varLambda_eq, hl]
/-- Coordinate action of `piEquiv` on `varA0`. -/
@[simp] theorem piEquiv_varA0 (hN : 1 ≤ N) :
    piEquiv (K := K) hN (varA0 K N) = varA K N ⟨0, by omega⟩ := by
  have hp : (∏ k : Fin (2 * N), piEquiv (K := K) hN (varA K N k)) =
      ∏ k : Fin (2 * N), rotVals (K := K) hN (SymVar.a k) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [piEquiv_varA]; split_ifs with hk <;>
      simp [rotVals, rotNumPoly, rotDenPoly, hk, varA0_eq, varQ_eq_pow hN, varA_eq, varT_eq]
  have hm := (eval_rot_prods (K := K) hN).1
  have hne : (∏ k : Fin (2 * N), rotVals (K := K) hN (SymVar.a k)) ≠ 0 := fun h0 ↦
    pow_ne_zero _ (varT_ne_zero (K := K) (N := N)) (by rw [h0, zero_mul] at hm; exact hm.symm)
  rw [varA0_eq, map_div₀, piEquiv_varQ, map_prod, hp, varQ_eq_pow hN, div_eq_iff hne]
  linear_combination -hm
/-- Coordinate action of `piEquiv` on `varAExt`. -/
@[simp] theorem piEquiv_varAExt (hN : 1 ≤ N) (l : ℤ) :
    piEquiv (K := K) hN (varAExt K N l) = varAExt K N (l + 1) := by
  rw [varAExt_eq_varAFin_zmod]
  suffices ∀ m : Fin (2 * N + 1), (m.1 : ZMod (2 * N + 1)) = (l : ZMod (2 * N + 1)) →
      piEquiv (K := K) hN (varAFin K N m) = varAExt K N (l + 1) from
    this ⟨(l : ZMod (2 * N + 1)).val, (l : ZMod (2 * N + 1)).val_lt⟩
      (ZMod.natCast_zmod_val (l : ZMod (2 * N + 1)))
  intro m hm_eq
  rw [← varAExt_eq_of_zmod_eq (show ((m.1 + 1 : ℤ) : ZMod (2 * N + 1)) = (l + 1 : ℤ) by
    push_cast; rw [hm_eq])]
  cases m using Fin.cases with
  | zero =>
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, varAFin_zero, piEquiv_varA0 hN]
    exact (varAExt_succ_nat ⟨0, by omega⟩).symm
  | succ i =>
    simp only [Fin.val_succ, varAFin_succ, piEquiv_varA hN i]
    split_ifs with hi
    · simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        (varAExt_succ_nat (K := K) (N := N) ⟨i.1 + 1, hi⟩).symm
    · rw [show ((i.1 + 1 : ℕ) : ℤ) + 1 = 0 + (2 * (N : ℤ) + 1) by omega,
        varAExt_add_period, varAExt_zero]
/-- Coordinate action of `piEquiv` on `varAFin`. -/
theorem piEquiv_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    piEquiv (K := K) hN (varAFin K N j) = varAExt K N (j.1 + 1) := by
  rw [varAFin_eq_varAExt, piEquiv_varAExt]

/-- Action of `piEquiv` on $\prod_{k=1}^{2N} a_k^k$ multiplied by `varQ`. -/
theorem piEquiv_prod_varA_pow_mul_varQ (hN : 1 ≤ N) :
    piEquiv (K := K) hN (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) * varQ K N =
      varA0 K N ^ (2 * N + 1) * ∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1) := by
  have hq : varQ K N = varA0 K N * ∏ k : Fin (2 * N), varA K N k :=
    (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ varA_ne_zero k)).symm
  rw [map_prod, prod_fin_split_last (by omega)
    (fun k ↦ piEquiv (K := K) hN (varA K N k ^ (k.1 + 1))), hq,
    prod_fin_split_first (by omega) (varA K N),
    prod_fin_split_first (by omega) (fun k ↦ varA K N k ^ (k.1 + 1))]
  have hlast : piEquiv (K := K) hN (varA K N ⟨2 * N - 1, by omega⟩ ^ (2 * N - 1 + 1)) =
      varA0 K N ^ (2 * N) := by
    rw [map_pow, piEquiv_varA]
    simp only [show ¬ (2 * N - 1) + 1 < 2 * N by omega, ↓reduceDIte]; congr 1; omega
  have hinit : (∏ r : Fin (2 * N - 1),
        piEquiv (K := K) hN (varA K N ⟨r.1, by omega⟩ ^ (r.1 + 1))) *
      (∏ r : Fin (2 * N - 1), varA K N ⟨r.1 + 1, by omega⟩) =
      ∏ r : Fin (2 * N - 1), varA K N ⟨r.1 + 1, by omega⟩ ^ (r.1 + 1 + 1) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_pow, piEquiv_varA]; simp only [show r.1 + 1 < 2 * N by omega, ↓reduceDIte, pow_succ]
  dsimp only at hlast ⊢
  linear_combination varA0 K N ^ (2 * N + 1) * varA K N ⟨0, by omega⟩ * hinit +
    varA0 K N * varA K N ⟨0, by omega⟩ *
      (∏ r : Fin (2 * N - 1), piEquiv hN (varA K N ⟨r.1, by omega⟩ ^ (r.1 + 1))) *
      (∏ r : Fin (2 * N - 1), varA K N ⟨r.1 + 1, by omega⟩) * hlast

/-- Coordinate action of `piEquiv` on `varF`. -/
@[simp] theorem piEquiv_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    piEquiv (K := K) hN (varF K N i) =
      if h : i.1 + 1 < 2 * N then varF K N ⟨i.1 + 1, h⟩
      else -(varC K N ^ 4 * (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
          (∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩) +
        varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3) /
          ((∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
            ∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩) := by
  rw [piEquiv, AlgEquiv.mul_apply, varF_eq, rotEquiv_mvX]
  by_cases hi : i.1 + 1 < 2 * N <;>
    simp [rotVals, rotNumPoly, rotDenPoly, hi, iotaF1Equiv_mvX, iotaVals, iotaNumPoly, iotaDenPoly,
      iotaNumCorePoly, piAProdPoly, piFOddPoly, piFEvenPoly, varA_eq, varB_eq, varC_eq, varT_eq,
      varF_eq]
/-- Coordinate action of `(piEquiv hN).symm` on `varA`. -/
@[simp] theorem piEquiv_symm_varA (hN : 1 ≤ N) (i : Fin (2 * N)) :
    (piEquiv (K := K) hN).symm (varA K N i) =
      if i.1 = 0 then varA0 K N else varA K N ⟨i.1 - 1, by omega⟩ := by
  apply (piEquiv (K := K) hN).injective; rw [AlgEquiv.apply_symm_apply]
  split_ifs with hi
  · rw [piEquiv_varA0 hN, show i = ⟨0, by omega⟩ by ext; exact hi]
  · rw [piEquiv_varA hN]; simp only [show i.1 - 1 + 1 < 2 * N by omega, ↓reduceDIte]
    congr 1; ext; dsimp; omega
/-- Coordinate action of `(piEquiv hN).symm` on `varB`. -/
@[simp] theorem piEquiv_symm_varB (hN : 1 ≤ N) :
    (piEquiv (K := K) hN).symm (varB K N) = (varQ K N)⁻¹ * varB K N := by
  apply (piEquiv (K := K) hN).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, map_inv₀, piEquiv_varQ, piEquiv_varB,
    inv_mul_cancel_left₀ varQ_ne_zero]
/-- Coordinate action of `(piEquiv hN).symm` on `varC`. -/
@[simp] theorem piEquiv_symm_varC (hN : 1 ≤ N) :
    (piEquiv (K := K) hN).symm (varC K N) = (varC K N)⁻¹ := by
  apply (piEquiv (K := K) hN).injective; simp
/-- Coordinate action of `(piEquiv hN).symm` on `varT`. -/
@[simp] theorem piEquiv_symm_varT (hN : 1 ≤ N) :
    (piEquiv (K := K) hN).symm (varT K N) = varT K N := by
  apply (piEquiv (K := K) hN).injective; simp
/-- Coordinate action of `(piEquiv hN).symm` on `varQ`. -/
@[simp] theorem piEquiv_symm_varQ (hN : 1 ≤ N) :
    (piEquiv (K := K) hN).symm (varQ K N) = varQ K N := by simp [varQ_eq]
/-- Coordinate action of `(piEquiv hN).symm` on `varEps`. -/
@[simp] theorem piEquiv_symm_varEps (hN : 1 ≤ N) :
    (piEquiv (K := K) hN).symm (varEps K N) = varEps K N := by simp [varEps_eq]
/-- Coordinate action of `(piEquiv hN).symm` on `varLambda`. -/
@[simp] theorem piEquiv_symm_varLambda (hN : 1 ≤ N) (l : ℤ) :
    (piEquiv (K := K) hN).symm (varLambda K N l) = (varLambda K N l)⁻¹ := by
  by_cases hl : Even l <;> simp [varLambda_eq, hl]
/-- Coordinate action of `(piEquiv hN).symm` on `varA0`. -/
@[simp] theorem piEquiv_symm_varA0 (hN : 1 ≤ N) :
    (piEquiv (K := K) hN).symm (varA0 K N) = varA K N ⟨2 * N - 1, by omega⟩ := by
  apply (piEquiv (K := K) hN).injective; simp [show ¬ (2 * N - 1) + 1 < 2 * N by omega]
/-- Coordinate action of `(piEquiv hN).symm` on `varAExt`. -/
@[simp] theorem piEquiv_symm_varAExt (hN : 1 ≤ N) (l : ℤ) :
    (piEquiv (K := K) hN).symm (varAExt K N l) = varAExt K N (l - 1) := by
  apply (piEquiv (K := K) hN).injective; simp
/-- Coordinate action of `(piEquiv hN).symm` on `varAFin`. -/
theorem piEquiv_symm_varAFin (hN : 1 ≤ N) (j : Fin (2 * N + 1)) :
    (piEquiv (K := K) hN).symm (varAFin K N j) = varAExt K N ((j.1 : ℤ) - 1) := by
  rw [varAFin_eq_varAExt, piEquiv_symm_varAExt]
/-- Coordinate action of `(piEquiv hN).symm` on `varF`. -/
@[simp] theorem piEquiv_symm_varF (hN : 1 ≤ N) (i : Fin (2 * N)) :
    (piEquiv (K := K) hN).symm (varF K N i) =
      if i.1 = 0 then
        -((∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩) +
            (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) * varB K N * varC K N) /
          (varC K N ^ 4 * ∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩)
      else varF K N ⟨i.1 - 1, by omega⟩ := by
  apply (piEquiv (K := K) hN).injective; rw [AlgEquiv.apply_symm_apply]
  split_ifs with hi
  · have hi0 : i = ⟨0, by omega⟩ := by ext; exact hi
    have hfo : piEquiv (K := K) hN (∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩) =
        ∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩ := by
      rw [map_prod]; refine Finset.prod_congr rfl fun m _ ↦ ?_
      rw [piEquiv_varF]; simp only [show 2 * m.1 + 1 < 2 * N by omega, ↓reduceDIte]
    have hfe : piEquiv (K := K) hN (∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩) *
        varF K N ⟨0, by omega⟩ * (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) =
        -(varC K N ^ 4 * (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
            (∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩) +
          varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3) := by
      rw [map_prod, prod_fin_split_last hN
        (fun m ↦ piEquiv (K := K) hN (varF K N ⟨2 * m.1 + 1, by omega⟩))]
      have hinit : (∏ r : Fin (N - 1),
            piEquiv (K := K) hN (varF K N ⟨2 * r.1 + 1, by omega⟩)) * varF K N ⟨0, by omega⟩ =
          ∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩ := by
        rw [prod_fin_split_first hN (fun m ↦ varF K N ⟨2 * m.1, by omega⟩), mul_comm]
        refine congrArg₂ _ rfl (Finset.prod_congr rfl fun r _ ↦ ?_)
        rw [piEquiv_varF]; simp only [show 2 * r.1 + 1 + 1 < 2 * N by omega, ↓reduceDIte]; congr 1
      have hlast : piEquiv (K := K) hN (varF K N ⟨2 * (N - 1) + 1, by omega⟩) =
          -(varC K N ^ 4 * (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
              (∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩) +
            varT K N ^ ((2 * N - 1) * (2 * N + 1)) * varB K N * varC K N ^ 3) /
            ((∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
              ∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩) := by
        rw [piEquiv_varF]; simp only [show ¬ (2 * (N - 1) + 1) + 1 < 2 * N by omega, ↓reduceDIte]
      have hden : (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
          (∏ m : Fin N, varF K N ⟨2 * m.1, by omega⟩) ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (varA_ne_zero _))
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varF_ne_zero _)
      dsimp only at hlast ⊢
      rw [show (∏ r : Fin (N - 1), piEquiv hN (varF K N ⟨2 * r.1 + 1, by omega⟩)) *
            piEquiv hN (varF K N ⟨2 * (N - 1) + 1, by omega⟩) * varF K N ⟨0, by omega⟩ *
            (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) =
          piEquiv hN (varF K N ⟨2 * (N - 1) + 1, by omega⟩) *
            ((∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
              ((∏ r : Fin (N - 1), piEquiv hN (varF K N ⟨2 * r.1 + 1, by omega⟩)) *
                varF K N ⟨0, by omega⟩)) by ring, hinit, hlast, div_mul_cancel₀ _ hden]
    have hAB := varA0_pow_mul_prods (K := K) hN
    have hpB := piEquiv_prod_varA_pow_mul_varQ (K := K) hN
    have hc_ne : varC K N ≠ 0 := varC_ne_zero
    have hA_ne : (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (varA_ne_zero _)
    have hpFE_ne : (varC K N)⁻¹ ^ 4 *
        piEquiv (K := K) hN (∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc_ne))
        ((map_ne_zero _).mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ varF_ne_zero _))
    have hc1 : (varC K N)⁻¹ * varC K N = 1 := inv_mul_cancel₀ hc_ne
    rw [hi0, map_div₀, map_neg, map_add, map_mul, map_mul, map_mul, map_pow, hfo, piEquiv_varB,
      piEquiv_varC, eq_div_iff hpFE_ne]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 4 hc_ne) hA_ne)
    linear_combination hfe +
      (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) * varB K N * varC K N ^ 3 * hpB +
      varB K N * varC K N ^ 3 * hAB +
      piEquiv hN (∏ k : Fin (2 * N), varA K N k ^ (k.1 + 1)) * varQ K N * varB K N *
        varC K N ^ 3 * (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) * hc1 +
      varF K N ⟨0, by omega⟩ * piEquiv hN (∏ m : Fin N, varF K N ⟨2 * m.1 + 1, by omega⟩) *
        (∏ k : Fin (2 * N), varA K N k ^ (2 * N - k.1)) *
        (((varC K N)⁻¹ ^ 3 * varC K N ^ 3 + (varC K N)⁻¹ ^ 2 * varC K N ^ 2 +
          (varC K N)⁻¹ * varC K N + 1) * hc1)
  · rw [piEquiv_varF hN]; simp only [show i.1 - 1 + 1 < 2 * N by omega, ↓reduceDIte]
    congr 1; ext; dsimp; omega

end Generators

end Papers.arxiv_2312_16431
