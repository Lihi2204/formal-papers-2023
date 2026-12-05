module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.Defs
public import Papers.arxiv_2305_11945.PtolemyPentagon
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Genuine 4-Ptolemy-Flip Braid and Pure Braid Group Actions on the Punctured Bigon

Formalization of the birational actions of the Artin braid group `TauCeti.BraidGroup n` and its
pure braid subgroup `TauCeti.BraidGroup.pureSubgroup n` on the rational function field of edge
labels of the standard triangulated $n$-punctured bigon (`BigonEdge n`), induced by composing
four Ptolemy diagonal flips (`ptolemyTransform`) per elementary half-twist $\sigma_i$, following
Section 2 of Manturov and Wan, *The photography method: solving pentagon equation*
(`arXiv:2305.11945`).

All results are proved over an arbitrary field `K` (of any characteristic) under standard Lean
axioms.

## Main declarations

- `BigonRatFunc`, `bigonVar`, `bigonVar_ne_zero`, `bigonVar_injective`: rational function field
  in the $3n + 1$ edge indeterminates of the triangulated $n$-punctured bigon.
- `bigonGenSubst`, `bigonGenInvSubst`: explicit 4-Ptolemy-flip forward and inverse substitutions
  for $\sigma_i$ and $\sigma_i^{-1}$, closed-form Laurent formulas, and Laurent polynomial
  membership (`bigonGenSubst_mem_laurent`, `bigonGenInvSubst_mem_laurent`).
- `bigonGenPolyHom`, `bigonGenPolyHom_injective`, `bigonGenInvPolyHom`,
  `bigonGenInvPolyHom_injective`, `bigonPtolemyGenAut`: birational field automorphism of
  `BigonRatFunc n K` realizing $\sigma_i$.
- `bigonPtolemyGenAut_comm`, `bigonPtolemyGenAut_braid`: distant commutation and adjacent Artin
  braid relations for the 4-Ptolemy-flip automorphisms.
- `ptolemyBraidAction`, `ptolemyPureBraidAction`: group homomorphisms from `TauCeti.BraidGroup n`
  and `TauCeti.BraidGroup.pureSubgroup n` into `BigonRatFunc n K ≃+* BigonRatFunc n K`.
- `ptolemyBraidAction_sigma_ne_one`, `ptolemyPureBraidAction_sigma_sq_ne_one`: non-triviality
  of the braid and pure braid actions over every field `K`.
- `braidActBigonLabels`, `pureBraidActBigonLabels`, `braidActBigonLabels_ptolemyTransform`,
  `exists_pureBraid_act_bigonLabels_ne`: induced actions on edge-labelled bigon triangulations,
  commutation with Ptolemy flips, and non-triviality of the pure braid action.

## Source correspondence

- Action of the braid and pure braid groups on rational-function-labelled triangulations via
  Ptolemy diagonal flips (Section 2, lines 692–700): `bigonGenSubst`, `bigonPtolemyGenAut`,
  `ptolemyBraidAction`, `ptolemyPureBraidAction`, `braidActBigonLabels`,
  `pureBraidActBigonLabels`, and `exists_pureBraid_act_bigonLabels_ne`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

public section

section BigonRatFuncSetup

/-- The rational function field $K(\{e_k\}, \{u_k\}, \{v_k\})$ of edge labels of the standard
triangulated $n$-punctured bigon over an arbitrary field `K`. -/
abbrev BigonRatFunc (n : ℕ) (K : Type*) [Field K] : Type _ :=
  FractionRing (MvPolynomial (BigonEdge n) K)

/-- The canonical indeterminate in `BigonRatFunc n K` associated with an edge `a : BigonEdge n`. -/
noncomputable def bigonVar {n : ℕ} {K : Type*} [Field K] (a : BigonEdge n) : BigonRatFunc n K :=
  algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K) (MvPolynomial.X a)

private lemma algebraMap_X_eq_bigonVar {n : ℕ} {K : Type*} [Field K] (a : BigonEdge n) :
    algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K) (MvPolynomial.X a) =
      bigonVar a := rfl

private lemma poly_ne_zero_of_eval {n : ℕ} {K : Type*} [Field K]
    (p : MvPolynomial (BigonEdge n) K) (f : BigonEdge n → K)
    (hf : MvPolynomial.eval₂Hom (RingHom.id K) f p ≠ 0) : p ≠ 0 := by
  intro hp; rw [hp, map_zero] at hf; exact hf rfl

private lemma algebraMap_poly_ne_zero {n : ℕ} {K : Type*} [Field K]
    {p : MvPolynomial (BigonEdge n) K} (hp : p ≠ 0) :
    algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K) p ≠ 0 := by
  intro h
  exact hp (IsFractionRing.injective (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)
    (h.trans (map_zero _).symm))

/-- Every edge indeterminate `bigonVar a` is nonzero in `BigonRatFunc n K`. -/
theorem bigonVar_ne_zero {n : ℕ} {K : Type*} [Field K] (a : BigonEdge n) :
    bigonVar (K := K) a ≠ 0 :=
  algebraMap_poly_ne_zero (poly_ne_zero_of_eval (MvPolynomial.X a) (fun _ => 1) (by simp))

/-- Distinct bigon edges yield distinct indeterminates in `BigonRatFunc n K`. -/
theorem bigonVar_injective {n : ℕ} {K : Type*} [Field K] :
    Function.Injective (bigonVar (n := n) (K := K)) := by
  intro a b hab
  have hpoly : (MvPolynomial.X a : MvPolynomial (BigonEdge n) K) = MvPolynomial.X b :=
    IsFractionRing.injective (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K) hab
  have hc := congrArg
    (MvPolynomial.eval₂Hom (RingHom.id K) (fun x : BigonEdge n => if x = a then (1 : K) else 0))
    hpoly
  simp only [MvPolynomial.eval₂Hom_X', ↓reduceIte] at hc
  split_ifs at hc with h
  · exact h.symm
  · exact absurd hc one_ne_zero

private lemma bigonRatFunc_ringHom_ext {n : ℕ} {K : Type*} [Field K]
    {f g : BigonRatFunc n K →+* BigonRatFunc n K}
    (hconst : ∀ c : K,
      f (algebraMap K (BigonRatFunc n K) c) = g (algebraMap K (BigonRatFunc n K) c))
    (hvar : ∀ a : BigonEdge n, f (bigonVar a) = g (bigonVar a)) : f = g := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (BigonEdge n) K)
  intro p
  have hpoly : f.comp (algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)) =
      g.comp (algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)]
      exact hconst c
    · exact hvar
  exact DFunLike.congr_fun hpoly p

private lemma bigonRatFunc_ringEquiv_ext {n : ℕ} {K : Type*} [Field K]
    {f g : BigonRatFunc n K ≃+* BigonRatFunc n K}
    (hconst : ∀ c : K,
      f (algebraMap K (BigonRatFunc n K) c) = g (algebraMap K (BigonRatFunc n K) c))
    (hvar : ∀ a : BigonEdge n, f (bigonVar a) = g (bigonVar a)) : f = g := by
  have hhom : f.toRingHom = g.toRingHom := bigonRatFunc_ringHom_ext hconst hvar
  ext x; exact DFunLike.congr_fun hhom x

end BigonRatFuncSetup

section FourPtolemyFlips

private lemma ptolemy_four_flip_w1 {F : Type*} [Field F] {e0 e1 u0 u1 v0 v1 : F}
    (he1 : e1 ≠ 0) (hu0 : u0 ≠ 0) :
    ptolemyTransform e0 v0 (ptolemyTransform u0 v0 v1 u1 e1) u1 u0 =
      (e0 * u0 * v1 + (e0 + e1) * v0 * u1) / (u0 * e1) := by
  simp only [ptolemyTransform_def]; field_simp; ring

private lemma ptolemy_four_flip_w2 {F : Type*} [Field F] {e1 e2 u0 u1 v0 v1 : F}
    (he1 : e1 ≠ 0) (hv1 : v1 ≠ 0) :
    ptolemyTransform e2 u1 (ptolemyTransform u0 v0 v1 u1 e1) v0 v1 =
      (e2 * u0 * v1 + (e1 + e2) * v0 * u1) / (v1 * e1) := by
  simp only [ptolemyTransform_def]; field_simp; ring

private lemma ptolemy_four_flip_e1 {F : Type*} [Field F] {e0 e1 e2 u0 u1 v0 v1 : F}
    (he1 : e1 ≠ 0) (hu0 : u0 ≠ 0) (hv1 : v1 ≠ 0) (hh : u0 * v1 + v0 * u1 ≠ 0) :
    let h := ptolemyTransform u0 v0 v1 u1 e1
    ptolemyTransform u1 (ptolemyTransform e0 v0 h u1 u0) v0
      (ptolemyTransform e2 u1 h v0 v1) h =
      (e0 * e2 * u0 * v1 + (e0 + e1) * (e1 + e2) * v0 * u1) / (u0 * v1 * e1) := by
  dsimp only
  rw [ptolemy_four_flip_w1 he1 hu0, ptolemy_four_flip_w2 he1 hv1]
  simp only [ptolemyTransform_def]
  rw [div_eq_iff (div_ne_zero hh he1)]
  field_simp; ring

private lemma ptolemy_four_flip_inv_cancel {F : Type*} [Field F] {e0 e1 e2 u0 u1 v0 v1 : F}
    (he1 : e1 ≠ 0) (hv0 : v0 ≠ 0) (hu1 : u1 ≠ 0)
    (he1' : (e0 * e2 * v0 * u1 + (e0 + e1) * (e1 + e2) * u0 * v1) / (v0 * u1 * e1) ≠ 0)
    (hw1' : (e0 * v0 * u1 + (e0 + e1) * u0 * v1) / (v0 * e1) ≠ 0)
    (hw2' : (e2 * v0 * u1 + (e1 + e2) * u0 * v1) / (u1 * e1) ≠ 0) :
    let e1' := (e0 * e2 * v0 * u1 + (e0 + e1) * (e1 + e2) * u0 * v1) / (v0 * u1 * e1)
    let w1' := (e0 * v0 * u1 + (e0 + e1) * u0 * v1) / (v0 * e1)
    let w2' := (e2 * v0 * u1 + (e1 + e2) * u0 * v1) / (u1 * e1)
    (e0 * e2 * w1' * w2' + (e0 + e1') * (e1' + e2) * v1 * u0) / (w1' * w2' * e1') = e1 ∧
    (e2 * w1' * w2' + (e1' + e2) * v1 * u0) / (w2' * e1') = u1 ∧
    (e0 * w1' * w2' + (e0 + e1') * v1 * u0) / (w1' * e1') = v0 := by
  intro e1' w1' w2'
  have h1 : e0 + e1' = (e1 + e2) * w1' / u1 := by simp only [e1', w1']; field_simp; ring
  have h2 : e1' + e2 = (e0 + e1) * w2' / v0 := by simp only [e1', w2']; field_simp; ring
  have h3 : e0 * w1' * w2' + (e0 + e1') * v1 * u0 = v0 * w1' * e1' := by
    rw [h1]; simp only [e1', w1', w2']; field_simp; ring
  have h4 : e2 * w1' * w2' + (e1' + e2) * v1 * u0 = u1 * w2' * e1' := by
    rw [h2]; simp only [e1', w1', w2']; field_simp; ring
  have h5 : e0 * e2 * w1' * w2' + (e0 + e1') * (e1' + e2) * v1 * u0 = e1 * (w1' * w2' * e1') := by
    rw [h1, h2]; simp only [e1', w1', w2']; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [h5, mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hw1' hw2') he1')]
  · rw [h4, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hw2' he1')]
  · rw [h3, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hw1' he1')]

private lemma bigonHoriz_num_ne_zero {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonVar (K := K) (.u (TauCeti.BraidGroup.strand i)) *
        bigonVar (K := K) (.v (TauCeti.BraidGroup.strandSucc i)) +
      bigonVar (K := K) (.v (TauCeti.BraidGroup.strand i)) *
        bigonVar (K := K) (.u (TauCeti.BraidGroup.strandSucc i)) ≠ 0 := by
  let s := TauCeti.BraidGroup.strand i
  let t := TauCeti.BraidGroup.strandSucc i
  have hst : s ≠ t := TauCeti.BraidGroup.strand_ne_strandSucc i
  have hpoly : (MvPolynomial.X (.u s) * MvPolynomial.X (.v t) +
      MvPolynomial.X (.v s) * MvPolynomial.X (.u t) : MvPolynomial (BigonEdge n) K) ≠ 0 :=
    poly_ne_zero_of_eval _ (fun a : BigonEdge n => if a = .u s ∨ a = .v t then (1 : K) else 0)
      (by simp [hst, hst.symm])
  simpa only [map_add, map_mul, algebraMap_X_eq_bigonVar] using algebraMap_poly_ne_zero hpoly

private lemma ptolemy_horiz_rev {F : Type*} [Field F] (u0 v0 v1 u1 e1 : F) :
    ptolemyTransform u0 v0 v1 u1 e1 = ptolemyTransform v0 u0 u1 v1 e1 := by
  simp only [ptolemyTransform_def]; ring

/-- Elementary forward half-twist substitution $\sigma_i$ on the edges of the $n$-punctured bigon,
defined explicitly as the composition of four Ptolemy diagonal flips:
`h := f(u_i, v_i, v_{i+1}, u_{i+1}, e_{i+1})`, `w1 := f(e_i, v_i, h, u_{i+1}, u_i)`,
`w2 := f(e_{i+2}, u_{i+1}, h, v_i, v_{i+1})`, `e1' := f(u_{i+1}, w1, v_i, w2, h)`. -/
noncomputable def bigonGenSubst {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) : BigonRatFunc n K :=
  let s := TauCeti.BraidGroup.strand i
  let t := TauCeti.BraidGroup.strandSucc i
  let h := ptolemyTransform (bigonVar (.u s)) (bigonVar (.v s))
    (bigonVar (.v t)) (bigonVar (.u t)) (bigonVar (.e t.castSucc))
  let w1 := ptolemyTransform (bigonVar (.e s.castSucc)) (bigonVar (.v s))
    h (bigonVar (.u t)) (bigonVar (.u s))
  let w2 := ptolemyTransform (bigonVar (.e t.succ)) (bigonVar (.u t))
    h (bigonVar (.v s)) (bigonVar (.v t))
  let e1' := ptolemyTransform (bigonVar (.u t)) w1 (bigonVar (.v s)) w2 h
  if a = .e t.castSucc then e1'
  else if a = .u s then bigonVar (.u t)
  else if a = .u t then w2
  else if a = .v s then w1
  else if a = .v t then bigonVar (.v s)
  else bigonVar a

/-- Elementary inverse half-twist substitution $\sigma_i^{-1}$ on the edges of the $n$-punctured
bigon, defined explicitly as the reversed composition of four Ptolemy diagonal flips:
`h := f(u_i, v_i, v_{i+1}, u_{i+1}, e_{i+1})`, `w1 := f(e_i, u_i, h, v_{i+1}, v_i)`,
`w2 := f(e_{i+2}, v_{i+1}, h, u_i, u_{i+1})`, `e1' := f(v_{i+1}, w1, u_i, w2, h)`. -/
noncomputable def bigonGenInvSubst {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) : BigonRatFunc n K :=
  let s := TauCeti.BraidGroup.strand i
  let t := TauCeti.BraidGroup.strandSucc i
  let h := ptolemyTransform (bigonVar (.u s)) (bigonVar (.v s))
    (bigonVar (.v t)) (bigonVar (.u t)) (bigonVar (.e t.castSucc))
  let w1 := ptolemyTransform (bigonVar (.e s.castSucc)) (bigonVar (.u s))
    h (bigonVar (.v t)) (bigonVar (.v s))
  let w2 := ptolemyTransform (bigonVar (.e t.succ)) (bigonVar (.v t))
    h (bigonVar (.u s)) (bigonVar (.u t))
  let e1' := ptolemyTransform (bigonVar (.v t)) w1 (bigonVar (.u s)) w2 h
  if a = .e t.castSucc then e1'
  else if a = .u s then w1
  else if a = .u t then bigonVar (.u s)
  else if a = .v s then bigonVar (.v t)
  else if a = .v t then w2
  else bigonVar a

/-- Closed-form Laurent formula for `bigonGenSubst i (.e e_{i+1})`. -/
theorem bigonGenSubst_eM_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonGenSubst (K := K) i (.e t.castSucc) =
      (bigonVar (.e s.castSucc) * bigonVar (.e t.succ) * bigonVar (.u s) * bigonVar (.v t) +
        (bigonVar (.e s.castSucc) + bigonVar (.e t.castSucc)) *
          (bigonVar (.e t.castSucc) + bigonVar (.e t.succ)) *
          bigonVar (.v s) * bigonVar (.u t)) /
        (bigonVar (.u s) * bigonVar (.v t) * bigonVar (.e t.castSucc)) := by
  dsimp only [bigonGenSubst]; simp only [↓reduceIte]
  exact ptolemy_four_flip_e1 (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _)
    (bigonHoriz_num_ne_zero i)

/-- Value of `bigonGenSubst i` on the upper radial chord `u_i`. -/
theorem bigonGenSubst_uS_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenSubst (K := K) i (.u (TauCeti.BraidGroup.strand i)) =
      bigonVar (.u (TauCeti.BraidGroup.strandSucc i)) := by
  simp [bigonGenSubst]

/-- Closed-form Laurent formula for `bigonGenSubst i (.u u_{i+1})`. -/
theorem bigonGenSubst_uT_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonGenSubst (K := K) i (.u t) =
      (bigonVar (.e t.succ) * bigonVar (.u s) * bigonVar (.v t) +
        (bigonVar (.e t.castSucc) + bigonVar (.e t.succ)) * bigonVar (.v s) * bigonVar (.u t)) /
        (bigonVar (.v t) * bigonVar (.e t.castSucc)) := by
  have hst := (TauCeti.BraidGroup.strand_ne_strandSucc i).symm
  dsimp only [bigonGenSubst]; simp only [reduceCtorEq, ↓reduceIte, BigonEdge.u.injEq, hst]
  exact ptolemy_four_flip_w2 (bigonVar_ne_zero _) (bigonVar_ne_zero _)

/-- Closed-form Laurent formula for `bigonGenSubst i (.v v_i)`. -/
theorem bigonGenSubst_vS_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonGenSubst (K := K) i (.v s) =
      (bigonVar (.e s.castSucc) * bigonVar (.u s) * bigonVar (.v t) +
        (bigonVar (.e s.castSucc) + bigonVar (.e t.castSucc)) *
          bigonVar (.v s) * bigonVar (.u t)) /
        (bigonVar (.u s) * bigonVar (.e t.castSucc)) := by
  dsimp only [bigonGenSubst]; simp only [reduceCtorEq, ↓reduceIte]
  exact ptolemy_four_flip_w1 (bigonVar_ne_zero _) (bigonVar_ne_zero _)

/-- Value of `bigonGenSubst i` on the lower radial chord `v_{i+1}`. -/
theorem bigonGenSubst_vT_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenSubst (K := K) i (.v (TauCeti.BraidGroup.strandSucc i)) =
      bigonVar (.v (TauCeti.BraidGroup.strand i)) := by
  simp [bigonGenSubst, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm]

/-- `bigonGenSubst i` fixes every edge outside `{e_{i+1}, u_i, u_{i+1}, v_i, v_{i+1}}`. -/
theorem bigonGenSubst_of_other {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) {a : BigonEdge n}
    (he : a ≠ .e (TauCeti.BraidGroup.strandSucc i).castSucc)
    (hus : a ≠ .u (TauCeti.BraidGroup.strand i)) (hut : a ≠ .u (TauCeti.BraidGroup.strandSucc i))
    (hvs : a ≠ .v (TauCeti.BraidGroup.strand i)) (hvt : a ≠ .v (TauCeti.BraidGroup.strandSucc i)) :
    bigonGenSubst (K := K) i a = bigonVar a := by
  simp [bigonGenSubst, he, hus, hut, hvs, hvt]

/-- Closed-form Laurent formula for `bigonGenInvSubst i (.e e_{i+1})`. -/
theorem bigonGenInvSubst_eM_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonGenInvSubst (K := K) i (.e t.castSucc) =
      (bigonVar (.e s.castSucc) * bigonVar (.e t.succ) * bigonVar (.v s) * bigonVar (.u t) +
        (bigonVar (.e s.castSucc) + bigonVar (.e t.castSucc)) *
          (bigonVar (.e t.castSucc) + bigonVar (.e t.succ)) *
          bigonVar (.u s) * bigonVar (.v t)) /
        (bigonVar (.v s) * bigonVar (.u t) * bigonVar (.e t.castSucc)) := by
  dsimp only [bigonGenInvSubst]; simp only [↓reduceIte]
  rw [ptolemy_horiz_rev (bigonVar (K := K) (.u _))]
  apply ptolemy_four_flip_e1 (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _)
  rw [add_comm]; exact bigonHoriz_num_ne_zero i

/-- Closed-form Laurent formula for `bigonGenInvSubst i (.u u_i)`. -/
theorem bigonGenInvSubst_uS_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonGenInvSubst (K := K) i (.u s) =
      (bigonVar (.e s.castSucc) * bigonVar (.v s) * bigonVar (.u t) +
        (bigonVar (.e s.castSucc) + bigonVar (.e t.castSucc)) *
          bigonVar (.u s) * bigonVar (.v t)) /
        (bigonVar (.v s) * bigonVar (.e t.castSucc)) := by
  dsimp only [bigonGenInvSubst]; simp only [reduceCtorEq, ↓reduceIte]
  rw [ptolemy_horiz_rev (bigonVar (K := K) (.u _)) (bigonVar (.v _))]
  apply ptolemy_four_flip_w1 <;> exact bigonVar_ne_zero _

/-- Value of `bigonGenInvSubst i` on the upper radial chord `u_{i+1}`. -/
theorem bigonGenInvSubst_uT_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenInvSubst (K := K) i (.u (TauCeti.BraidGroup.strandSucc i)) =
      bigonVar (.u (TauCeti.BraidGroup.strand i)) := by
  simp [bigonGenInvSubst, (TauCeti.BraidGroup.strand_ne_strandSucc i).symm]

/-- Value of `bigonGenInvSubst i` on the lower radial chord `v_i`. -/
theorem bigonGenInvSubst_vS_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenInvSubst (K := K) i (.v (TauCeti.BraidGroup.strand i)) =
      bigonVar (.v (TauCeti.BraidGroup.strandSucc i)) := by
  simp [bigonGenInvSubst]

/-- Closed-form Laurent formula for `bigonGenInvSubst i (.v v_{i+1})`. -/
theorem bigonGenInvSubst_vT_eq {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonGenInvSubst (K := K) i (.v t) =
      (bigonVar (.e t.succ) * bigonVar (.v s) * bigonVar (.u t) +
        (bigonVar (.e t.castSucc) + bigonVar (.e t.succ)) * bigonVar (.u s) * bigonVar (.v t)) /
        (bigonVar (.u t) * bigonVar (.e t.castSucc)) := by
  have hst := (TauCeti.BraidGroup.strand_ne_strandSucc i).symm
  dsimp only [bigonGenInvSubst]; simp only [reduceCtorEq, ↓reduceIte, BigonEdge.v.injEq, hst]
  rw [ptolemy_horiz_rev (bigonVar (K := K) (.u _))]
  apply ptolemy_four_flip_w2 <;> exact bigonVar_ne_zero _

/-- `bigonGenInvSubst i` fixes every edge outside `{e_{i+1}, u_i, u_{i+1}, v_i, v_{i+1}}`. -/
theorem bigonGenInvSubst_of_other {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    {a : BigonEdge n}
    (he : a ≠ .e (TauCeti.BraidGroup.strandSucc i).castSucc)
    (hus : a ≠ .u (TauCeti.BraidGroup.strand i)) (hut : a ≠ .u (TauCeti.BraidGroup.strandSucc i))
    (hvs : a ≠ .v (TauCeti.BraidGroup.strand i)) (hvt : a ≠ .v (TauCeti.BraidGroup.strandSucc i)) :
    bigonGenInvSubst (K := K) i a = bigonVar a := by
  simp [bigonGenInvSubst, he, hus, hut, hvs, hvt]

private lemma bigonVar_mem_laurent {n : ℕ} {K : Type*} [Field K] (a : BigonEdge n) :
    bigonVar (K := K) a ∈ Algebra.adjoin K
      (Set.range (bigonVar (n := n) (K := K)) ∪
        Set.range (fun b => (bigonVar (n := n) (K := K) b)⁻¹)) :=
  Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)

private lemma bigonVar_inv_mem_laurent {n : ℕ} {K : Type*} [Field K] (a : BigonEdge n) :
    (bigonVar (K := K) a)⁻¹ ∈ Algebra.adjoin K
      (Set.range (bigonVar (n := n) (K := K)) ∪
        Set.range (fun b => (bigonVar (n := n) (K := K) b)⁻¹)) :=
  Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

private lemma laurent_w_mem {n : ℕ} {K : Type*} [Field K]
    (a b c d e f g h1 h2 : BigonEdge n) :
    (bigonVar (K := K) a * bigonVar b * bigonVar c +
      (bigonVar d + bigonVar e) * bigonVar f * bigonVar g) / (bigonVar h1 * bigonVar h2) ∈
      Algebra.adjoin K (Set.range (bigonVar (n := n) (K := K)) ∪
        Set.range (fun x => (bigonVar (n := n) (K := K) x)⁻¹)) := by
  rw [div_eq_mul_inv, mul_inv]
  refine Subalgebra.mul_mem _ (Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (bigonVar_mem_laurent _) (bigonVar_mem_laurent _))
        (bigonVar_mem_laurent _))
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.add_mem _ (bigonVar_mem_laurent _) (bigonVar_mem_laurent _))
        (bigonVar_mem_laurent _)) (bigonVar_mem_laurent _)))
    (Subalgebra.mul_mem _ (bigonVar_inv_mem_laurent _) (bigonVar_inv_mem_laurent _))

private lemma laurent_e_mem {n : ℕ} {K : Type*} [Field K] (a b c d e f g : BigonEdge n) :
    (bigonVar (K := K) a * bigonVar b * bigonVar c * bigonVar d +
      (bigonVar a + bigonVar e) * (bigonVar e + bigonVar b) * bigonVar f * bigonVar g) /
        (bigonVar c * bigonVar d * bigonVar e) ∈
      Algebra.adjoin K (Set.range (bigonVar (n := n) (K := K)) ∪
        Set.range (fun x => (bigonVar (n := n) (K := K) x)⁻¹)) := by
  rw [div_eq_mul_inv, mul_inv, mul_inv]
  refine Subalgebra.mul_mem _ (Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (bigonVar_mem_laurent _) (bigonVar_mem_laurent _)) (bigonVar_mem_laurent _))
        (bigonVar_mem_laurent _))
      (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.add_mem _ (bigonVar_mem_laurent _) (bigonVar_mem_laurent _))
        (Subalgebra.add_mem _ (bigonVar_mem_laurent _) (bigonVar_mem_laurent _)))
        (bigonVar_mem_laurent _)) (bigonVar_mem_laurent _)))
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (bigonVar_inv_mem_laurent _) (bigonVar_inv_mem_laurent _)) (bigonVar_inv_mem_laurent _))

/-- **Laurent phenomenon for $\sigma_i$**: every edge image under `bigonGenSubst i` lies in the
Laurent polynomial subalgebra generated by `bigonVar` and its inverses. -/
theorem bigonGenSubst_mem_laurent {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) :
    bigonGenSubst (K := K) i a ∈ Algebra.adjoin K
      (Set.range (bigonVar (n := n) (K := K)) ∪
        Set.range (fun b => (bigonVar (n := n) (K := K) b)⁻¹)) := by
  by_cases he : a = .e (TauCeti.BraidGroup.strandSucc i).castSucc
  · subst he; rw [bigonGenSubst_eM_eq]; exact laurent_e_mem _ _ _ _ _ _ _
  by_cases hus : a = .u (TauCeti.BraidGroup.strand i)
  · subst hus; rw [bigonGenSubst_uS_eq]; exact bigonVar_mem_laurent _
  by_cases hut : a = .u (TauCeti.BraidGroup.strandSucc i)
  · subst hut; rw [bigonGenSubst_uT_eq]; exact laurent_w_mem _ _ _ _ _ _ _ _ _
  by_cases hvs : a = .v (TauCeti.BraidGroup.strand i)
  · subst hvs; rw [bigonGenSubst_vS_eq]; exact laurent_w_mem _ _ _ _ _ _ _ _ _
  by_cases hvt : a = .v (TauCeti.BraidGroup.strandSucc i)
  · subst hvt; rw [bigonGenSubst_vT_eq]; exact bigonVar_mem_laurent _
  · rw [bigonGenSubst_of_other i he hus hut hvs hvt]; exact bigonVar_mem_laurent _

/-- **Laurent phenomenon for $\sigma_i^{-1}$**: every edge image under `bigonGenInvSubst i` lies
in the Laurent polynomial subalgebra generated by `bigonVar` and its inverses. -/
theorem bigonGenInvSubst_mem_laurent {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) :
    bigonGenInvSubst (K := K) i a ∈ Algebra.adjoin K
      (Set.range (bigonVar (n := n) (K := K)) ∪
        Set.range (fun b => (bigonVar (n := n) (K := K) b)⁻¹)) := by
  by_cases he : a = .e (TauCeti.BraidGroup.strandSucc i).castSucc
  · subst he; rw [bigonGenInvSubst_eM_eq]; exact laurent_e_mem _ _ _ _ _ _ _
  by_cases hus : a = .u (TauCeti.BraidGroup.strand i)
  · subst hus; rw [bigonGenInvSubst_uS_eq]; exact laurent_w_mem _ _ _ _ _ _ _ _ _
  by_cases hut : a = .u (TauCeti.BraidGroup.strandSucc i)
  · subst hut; rw [bigonGenInvSubst_uT_eq]; exact bigonVar_mem_laurent _
  by_cases hvs : a = .v (TauCeti.BraidGroup.strand i)
  · subst hvs; rw [bigonGenInvSubst_vS_eq]; exact bigonVar_mem_laurent _
  by_cases hvt : a = .v (TauCeti.BraidGroup.strandSucc i)
  · subst hvt; rw [bigonGenInvSubst_vT_eq]; exact laurent_w_mem _ _ _ _ _ _ _ _ _
  · rw [bigonGenInvSubst_of_other i he hus hut hvs hvt]; exact bigonVar_mem_laurent _

end FourPtolemyFlips

section BirationalGenerators

/-- Forward polynomial substitution `MvPolynomial (BigonEdge n) K →+* BigonRatFunc n K`
induced by `bigonGenSubst i`. -/
noncomputable def bigonGenPolyHom {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    MvPolynomial (BigonEdge n) K →+* BigonRatFunc n K :=
  MvPolynomial.eval₂Hom (algebraMap K (BigonRatFunc n K)) (bigonGenSubst i)

/-- Inverse polynomial substitution `MvPolynomial (BigonEdge n) K →+* BigonRatFunc n K`
induced by `bigonGenInvSubst i`. -/
noncomputable def bigonGenInvPolyHom {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    MvPolynomial (BigonEdge n) K →+* BigonRatFunc n K :=
  MvPolynomial.eval₂Hom (algebraMap K (BigonRatFunc n K)) (bigonGenInvSubst i)

private lemma polyHom_injective_of_cleared_inv {n : ℕ} {K : Type*} [Field K]
    (Φ Ψ : MvPolynomial (BigonEdge n) K →+* BigonRatFunc n K)
    (D : MvPolynomial (BigonEdge n) K)
    (hΦc : ∀ c : K, Φ (MvPolynomial.C c) = algebraMap K (BigonRatFunc n K) c)
    (hΨc : ∀ c : K, Ψ (MvPolynomial.C c) = algebraMap K (BigonRatFunc n K) c)
    (hΨD : Ψ D ≠ 0)
    (hgen : ∀ a : BigonEdge n, ∃ N : MvPolynomial (BigonEdge n) K,
      Φ (MvPolynomial.X a) *
          algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K) D =
        algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K) N ∧
      Ψ N = bigonVar a * Ψ D) : Function.Injective Φ := by
  let ι := algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)
  have hclear : ∀ p : MvPolynomial (BigonEdge n) K,
      ∃ (d : ℕ) (q : MvPolynomial (BigonEdge n) K),
        Φ p * (ι D) ^ d = ι q ∧ Ψ q = ι p * (Ψ D) ^ d := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, MvPolynomial.C c, ?_, ?_⟩
      · simp only [pow_zero, mul_one, hΦc]
        exact (IsScalarTower.algebraMap_apply K _ (BigonRatFunc n K) c).symm
      · simp only [pow_zero, mul_one, hΨc]
        exact (IsScalarTower.algebraMap_apply K _ (BigonRatFunc n K) c).symm
    | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨d₁, q₁, hq₁, hΨ₁⟩; rcases ih₂ with ⟨d₂, q₂, hq₂, hΨ₂⟩
      refine ⟨d₁ + d₂, q₁ * D ^ d₂ + q₂ * D ^ d₁, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, pow_add]
        calc (Φ p₁ + Φ p₂) * ((ι D) ^ d₁ * (ι D) ^ d₂)
            = (Φ p₁ * (ι D) ^ d₁) * (ι D) ^ d₂ + (Φ p₂ * (ι D) ^ d₂) * (ι D) ^ d₁ := by ring
          _ = ι q₁ * (ι D) ^ d₂ + ι q₂ * (ι D) ^ d₁ := by rw [hq₁, hq₂]
      · simp only [map_add, map_mul, map_pow, pow_add, hΨ₁, hΨ₂]; ring
    | mul_X p a ih =>
      rcases ih with ⟨d, q, hq, hΨ⟩; rcases hgen a with ⟨N, hN, hΨN⟩
      refine ⟨d + 1, q * N, ?_, ?_⟩
      · simp only [map_mul, pow_succ]
        calc Φ p * Φ (MvPolynomial.X a) * ((ι D) ^ d * ι D)
            = (Φ p * (ι D) ^ d) * (Φ (MvPolynomial.X a) * ι D) := by ring
          _ = ι q * ι N := by rw [hq, hN]
      · simp only [map_mul, pow_succ, hΨ, hΨN, ι, algebraMap_X_eq_bigonVar]; ring
  rw [injective_iff_map_eq_zero]
  intro p hp
  rcases hclear p with ⟨d, q, hq, hΨ⟩
  rw [hp, zero_mul] at hq
  have hinj := IsFractionRing.injective (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)
  have hq0 : q = 0 := hinj (hq.symm.trans (map_zero ι).symm)
  rw [hq0, map_zero] at hΨ
  exact hinj (((mul_eq_zero.mp hΨ.symm).resolve_right (pow_ne_zero d hΨD)).trans (map_zero ι).symm)

private lemma bigonGenInvSubst_denom_ne_zero {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenInvSubst (K := K) i (.e (TauCeti.BraidGroup.strandSucc i).castSucc) ≠ 0 ∧
    bigonGenInvSubst (K := K) i (.u (TauCeti.BraidGroup.strand i)) ≠ 0 ∧
    bigonGenInvSubst (K := K) i (.v (TauCeti.BraidGroup.strandSucc i)) ≠ 0 := by
  let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
  have hst : s ≠ t := TauCeti.BraidGroup.strand_ne_strandSucc i
  let val : BigonEdge n → K := fun a => if a = .u s ∨ a = .v t then 0 else 1
  have hne_e : (MvPolynomial.X (.e s.castSucc) * MvPolynomial.X (.e t.succ) *
        MvPolynomial.X (.v s) * MvPolynomial.X (.u t) +
      (MvPolynomial.X (.e s.castSucc) + MvPolynomial.X (.e t.castSucc)) *
        (MvPolynomial.X (.e t.castSucc) + MvPolynomial.X (.e t.succ)) *
        MvPolynomial.X (.u s) * MvPolynomial.X (.v t) : MvPolynomial (BigonEdge n) K) ≠ 0 :=
    poly_ne_zero_of_eval _ val (by simp [val, hst, hst.symm])
  have hne_u : (MvPolynomial.X (.e s.castSucc) * MvPolynomial.X (.v s) * MvPolynomial.X (.u t) +
      (MvPolynomial.X (.e s.castSucc) + MvPolynomial.X (.e t.castSucc)) *
        MvPolynomial.X (.u s) * MvPolynomial.X (.v t) : MvPolynomial (BigonEdge n) K) ≠ 0 :=
    poly_ne_zero_of_eval _ val (by simp [val, hst, hst.symm])
  have hne_v : (MvPolynomial.X (.e t.succ) * MvPolynomial.X (.v s) * MvPolynomial.X (.u t) +
      (MvPolynomial.X (.e t.castSucc) + MvPolynomial.X (.e t.succ)) *
        MvPolynomial.X (.u s) * MvPolynomial.X (.v t) : MvPolynomial (BigonEdge n) K) ≠ 0 :=
    poly_ne_zero_of_eval _ val (by simp [val, hst, hst.symm])
  refine ⟨?_, ?_, ?_⟩
  · rw [bigonGenInvSubst_eM_eq]
    exact div_ne_zero (by simpa only [map_add, map_mul, algebraMap_X_eq_bigonVar] using
      algebraMap_poly_ne_zero hne_e)
      (mul_ne_zero (mul_ne_zero (bigonVar_ne_zero _) (bigonVar_ne_zero _)) (bigonVar_ne_zero _))
  · rw [bigonGenInvSubst_uS_eq]
    exact div_ne_zero (by simpa only [map_add, map_mul, algebraMap_X_eq_bigonVar] using
      algebraMap_poly_ne_zero hne_u) (mul_ne_zero (bigonVar_ne_zero _) (bigonVar_ne_zero _))
  · rw [bigonGenInvSubst_vT_eq]
    exact div_ne_zero (by simpa only [map_add, map_mul, algebraMap_X_eq_bigonVar] using
      algebraMap_poly_ne_zero hne_v) (mul_ne_zero (bigonVar_ne_zero _) (bigonVar_ne_zero _))

private lemma bigonGenInvSubst_eL {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenInvSubst (K := K) i (.e (TauCeti.BraidGroup.strand i).castSucc) =
      bigonVar (.e (TauCeti.BraidGroup.strand i).castSucc) := by
  apply bigonGenInvSubst_of_other i
  · simp only [ne_eq, BigonEdge.e.injEq, Fin.ext_iff, Fin.val_castSucc,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; omega
  all_goals simp

private lemma bigonGenInvSubst_eR {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenInvSubst (K := K) i (.e (TauCeti.BraidGroup.strandSucc i).succ) =
      bigonVar (.e (TauCeti.BraidGroup.strandSucc i).succ) := by
  apply bigonGenInvSubst_of_other i
  · simp only [ne_eq, BigonEdge.e.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  all_goals simp

private lemma bigonGenSubst_eL {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenSubst (K := K) i (.e (TauCeti.BraidGroup.strand i).castSucc) =
      bigonVar (.e (TauCeti.BraidGroup.strand i).castSucc) := by
  apply bigonGenSubst_of_other i
  · simp only [ne_eq, BigonEdge.e.injEq, Fin.ext_iff, Fin.val_castSucc,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; omega
  all_goals simp

private lemma bigonGenSubst_eR {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonGenSubst (K := K) i (.e (TauCeti.BraidGroup.strandSucc i).succ) =
      bigonVar (.e (TauCeti.BraidGroup.strandSucc i).succ) := by
  apply bigonGenSubst_of_other i
  · simp only [ne_eq, BigonEdge.e.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  all_goals simp

/-- Injectivity of the forward 4-Ptolemy-flip polynomial substitution `bigonGenPolyHom i` over
every field `K`. -/
theorem bigonGenPolyHom_injective {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    Function.Injective (bigonGenPolyHom (K := K) i) := by
  let D : MvPolynomial (BigonEdge n) K :=
    MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).castSucc) *
    MvPolynomial.X (.u (TauCeti.BraidGroup.strand i)) *
    MvPolynomial.X (.v (TauCeti.BraidGroup.strandSucc i))
  have hDne := bigonGenInvSubst_denom_ne_zero (K := K) i
  have hΨD : bigonGenInvPolyHom (K := K) i D ≠ 0 := by
    simp only [D, bigonGenInvPolyHom, map_mul, MvPolynomial.eval₂Hom_X']
    exact mul_ne_zero (mul_ne_zero hDne.1 hDne.2.1) hDne.2.2
  have hinv_e := hDne.1; rw [bigonGenInvSubst_eM_eq] at hinv_e
  have hinv_u := hDne.2.1; rw [bigonGenInvSubst_uS_eq] at hinv_u
  have hinv_v := hDne.2.2; rw [bigonGenInvSubst_vT_eq] at hinv_v
  have hcancel := ptolemy_four_flip_inv_cancel
    (e0 := bigonVar (K := K) (.e (TauCeti.BraidGroup.strand i).castSucc))
    (e1 := bigonVar (.e (TauCeti.BraidGroup.strandSucc i).castSucc))
    (e2 := bigonVar (.e (TauCeti.BraidGroup.strandSucc i).succ))
    (u0 := bigonVar (.u (TauCeti.BraidGroup.strand i)))
    (u1 := bigonVar (.u (TauCeti.BraidGroup.strandSucc i)))
    (v0 := bigonVar (.v (TauCeti.BraidGroup.strand i)))
    (v1 := bigonVar (.v (TauCeti.BraidGroup.strandSucc i)))
    (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _) hinv_e hinv_u hinv_v
  refine polyHom_injective_of_cleared_inv (bigonGenPolyHom i) (bigonGenInvPolyHom i) D
    (fun c => by simp [bigonGenPolyHom]) (fun c => by simp [bigonGenInvPolyHom]) hΨD ?_
  intro a
  have he1 : bigonVar (K := K) (.e (TauCeti.BraidGroup.strandSucc i).castSucc) ≠ 0 :=
    bigonVar_ne_zero _
  have hu0 : bigonVar (K := K) (.u (TauCeti.BraidGroup.strand i)) ≠ 0 := bigonVar_ne_zero _
  have hv1 : bigonVar (K := K) (.v (TauCeti.BraidGroup.strandSucc i)) ≠ 0 := bigonVar_ne_zero _
  by_cases he : a = .e (TauCeti.BraidGroup.strandSucc i).castSucc
  · subst he
    refine ⟨MvPolynomial.X (.e (TauCeti.BraidGroup.strand i).castSucc) *
        MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).succ) *
        MvPolynomial.X (.u (TauCeti.BraidGroup.strand i)) *
        MvPolynomial.X (.v (TauCeti.BraidGroup.strandSucc i)) +
      (MvPolynomial.X (.e (TauCeti.BraidGroup.strand i).castSucc) +
        MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).castSucc)) *
        (MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).castSucc) +
          MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).succ)) *
        MvPolynomial.X (.v (TauCeti.BraidGroup.strand i)) *
        MvPolynomial.X (.u (TauCeti.BraidGroup.strandSucc i)), ?_, ?_⟩
    · simp only [D, bigonGenPolyHom, MvPolynomial.eval₂Hom_X', bigonGenSubst_eM_eq, map_add,
        map_mul, algebraMap_X_eq_bigonVar]; field_simp
    · simp only [D, bigonGenInvPolyHom, map_add, map_mul, MvPolynomial.eval₂Hom_X',
        bigonGenInvSubst_eL, bigonGenInvSubst_eM_eq, bigonGenInvSubst_eR,
        bigonGenInvSubst_uS_eq, bigonGenInvSubst_uT_eq, bigonGenInvSubst_vS_eq,
        bigonGenInvSubst_vT_eq]
      rw [(div_eq_iff (mul_ne_zero (mul_ne_zero hinv_u hinv_v) hinv_e)).mp hcancel.1]; ring
  by_cases hus : a = .u (TauCeti.BraidGroup.strand i)
  · subst hus
    refine ⟨MvPolynomial.X (.u (TauCeti.BraidGroup.strandSucc i)) * D, ?_, ?_⟩
    · simp [D, bigonGenPolyHom, bigonGenSubst_uS_eq, algebraMap_X_eq_bigonVar]
    · simp [D, bigonGenInvPolyHom, bigonGenInvSubst_uT_eq]
  by_cases hut : a = .u (TauCeti.BraidGroup.strandSucc i)
  · subst hut
    refine ⟨(MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).succ) *
        MvPolynomial.X (.u (TauCeti.BraidGroup.strand i)) *
        MvPolynomial.X (.v (TauCeti.BraidGroup.strandSucc i)) +
        (MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).castSucc) +
          MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).succ)) *
          MvPolynomial.X (.v (TauCeti.BraidGroup.strand i)) *
          MvPolynomial.X (.u (TauCeti.BraidGroup.strandSucc i))) *
        MvPolynomial.X (.u (TauCeti.BraidGroup.strand i)), ?_, ?_⟩
    · simp only [D, bigonGenPolyHom, MvPolynomial.eval₂Hom_X', bigonGenSubst_uT_eq, map_add,
        map_mul, algebraMap_X_eq_bigonVar]; field_simp
    · simp only [D, bigonGenInvPolyHom, map_add, map_mul, MvPolynomial.eval₂Hom_X',
        bigonGenInvSubst_eM_eq, bigonGenInvSubst_eR, bigonGenInvSubst_uS_eq,
        bigonGenInvSubst_uT_eq, bigonGenInvSubst_vS_eq, bigonGenInvSubst_vT_eq]
      rw [(div_eq_iff (mul_ne_zero hinv_v hinv_e)).mp hcancel.2.1]; ring
  by_cases hvs : a = .v (TauCeti.BraidGroup.strand i)
  · subst hvs
    refine ⟨(MvPolynomial.X (.e (TauCeti.BraidGroup.strand i).castSucc) *
        MvPolynomial.X (.u (TauCeti.BraidGroup.strand i)) *
        MvPolynomial.X (.v (TauCeti.BraidGroup.strandSucc i)) +
        (MvPolynomial.X (.e (TauCeti.BraidGroup.strand i).castSucc) +
          MvPolynomial.X (.e (TauCeti.BraidGroup.strandSucc i).castSucc)) *
          MvPolynomial.X (.v (TauCeti.BraidGroup.strand i)) *
          MvPolynomial.X (.u (TauCeti.BraidGroup.strandSucc i))) *
        MvPolynomial.X (.v (TauCeti.BraidGroup.strandSucc i)), ?_, ?_⟩
    · simp only [D, bigonGenPolyHom, MvPolynomial.eval₂Hom_X', bigonGenSubst_vS_eq, map_add,
        map_mul, algebraMap_X_eq_bigonVar]; field_simp
    · simp only [D, bigonGenInvPolyHom, map_add, map_mul, MvPolynomial.eval₂Hom_X',
        bigonGenInvSubst_eL, bigonGenInvSubst_eM_eq, bigonGenInvSubst_uS_eq,
        bigonGenInvSubst_uT_eq, bigonGenInvSubst_vS_eq, bigonGenInvSubst_vT_eq]
      rw [(div_eq_iff (mul_ne_zero hinv_u hinv_e)).mp hcancel.2.2]; ring
  by_cases hvt : a = .v (TauCeti.BraidGroup.strandSucc i)
  · subst hvt
    refine ⟨MvPolynomial.X (.v (TauCeti.BraidGroup.strand i)) * D, ?_, ?_⟩
    · simp [D, bigonGenPolyHom, bigonGenSubst_vT_eq, algebraMap_X_eq_bigonVar]
    · simp [D, bigonGenInvPolyHom, bigonGenInvSubst_vS_eq]
  · refine ⟨MvPolynomial.X a * D, ?_, ?_⟩
    · simp [D, bigonGenPolyHom, bigonGenSubst_of_other i he hus hut hvs hvt,
        algebraMap_X_eq_bigonVar]
    · simp [D, bigonGenInvPolyHom, bigonGenInvSubst_of_other i he hus hut hvs hvt]

/-- The forward birational field endomorphism of `BigonRatFunc n K` induced by `bigonGenSubst i`. -/
noncomputable def bigonGenFieldHom {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    BigonRatFunc n K →+* BigonRatFunc n K :=
  IsFractionRing.lift (bigonGenPolyHom_injective (K := K) i)

private lemma bigonGenFieldHom_bigonVar {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) : bigonGenFieldHom (K := K) i (bigonVar a) = bigonGenSubst i a := by
  simp [bigonGenFieldHom, bigonVar, bigonGenPolyHom]

private lemma bigonGenFieldHom_comp_invPolyHom {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    (bigonGenFieldHom (K := K) i).comp (bigonGenInvPolyHom (K := K) i) =
      algebraMap (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K) := by
  have hfwd_e : bigonGenSubst (K := K) i (.e (TauCeti.BraidGroup.strandSucc i).castSucc) ≠ 0 := by
    rw [← bigonGenFieldHom_bigonVar]; exact (map_ne_zero _).mpr (bigonVar_ne_zero _)
  have hfwd_vS : bigonGenSubst (K := K) i (.v (TauCeti.BraidGroup.strand i)) ≠ 0 := by
    rw [← bigonGenFieldHom_bigonVar]; exact (map_ne_zero _).mpr (bigonVar_ne_zero _)
  have hfwd_uT : bigonGenSubst (K := K) i (.u (TauCeti.BraidGroup.strandSucc i)) ≠ 0 := by
    rw [← bigonGenFieldHom_bigonVar]; exact (map_ne_zero _).mpr (bigonVar_ne_zero _)
  rw [bigonGenSubst_eM_eq] at hfwd_e
  rw [bigonGenSubst_vS_eq] at hfwd_vS
  rw [bigonGenSubst_uT_eq] at hfwd_uT
  have hcancel := ptolemy_four_flip_inv_cancel
    (e0 := bigonVar (K := K) (.e (TauCeti.BraidGroup.strand i).castSucc))
    (e1 := bigonVar (.e (TauCeti.BraidGroup.strandSucc i).castSucc))
    (e2 := bigonVar (.e (TauCeti.BraidGroup.strandSucc i).succ))
    (u0 := bigonVar (.v (TauCeti.BraidGroup.strand i)))
    (u1 := bigonVar (.v (TauCeti.BraidGroup.strandSucc i)))
    (v0 := bigonVar (.u (TauCeti.BraidGroup.strand i)))
    (v1 := bigonVar (.u (TauCeti.BraidGroup.strandSucc i)))
    (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _)
    hfwd_e hfwd_vS hfwd_uT
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [bigonGenFieldHom, bigonGenPolyHom, bigonGenInvPolyHom,
      IsScalarTower.algebraMap_apply K (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)]
  · intro a
    simp only [RingHom.comp_apply, bigonGenInvPolyHom, MvPolynomial.eval₂Hom_X']
    change bigonGenFieldHom i (bigonGenInvSubst i a) = bigonVar a
    by_cases he : a = .e (TauCeti.BraidGroup.strandSucc i).castSucc
    · subst he; rw [bigonGenInvSubst_eM_eq]
      simp only [map_div₀, map_add, map_mul, bigonGenFieldHom_bigonVar, bigonGenSubst_eL,
        bigonGenSubst_eM_eq, bigonGenSubst_eR, bigonGenSubst_uS_eq, bigonGenSubst_uT_eq,
        bigonGenSubst_vS_eq, bigonGenSubst_vT_eq]
      exact hcancel.1
    by_cases hus : a = .u (TauCeti.BraidGroup.strand i)
    · subst hus; rw [bigonGenInvSubst_uS_eq]
      simp only [map_div₀, map_add, map_mul, bigonGenFieldHom_bigonVar, bigonGenSubst_eL,
        bigonGenSubst_eM_eq, bigonGenSubst_uS_eq, bigonGenSubst_uT_eq, bigonGenSubst_vS_eq,
        bigonGenSubst_vT_eq]
      exact hcancel.2.2
    by_cases hut : a = .u (TauCeti.BraidGroup.strandSucc i)
    · subst hut; rw [bigonGenInvSubst_uT_eq, bigonGenFieldHom_bigonVar, bigonGenSubst_uS_eq]
    by_cases hvs : a = .v (TauCeti.BraidGroup.strand i)
    · subst hvs; rw [bigonGenInvSubst_vS_eq, bigonGenFieldHom_bigonVar, bigonGenSubst_vT_eq]
    by_cases hvt : a = .v (TauCeti.BraidGroup.strandSucc i)
    · subst hvt; rw [bigonGenInvSubst_vT_eq]
      simp only [map_div₀, map_add, map_mul, bigonGenFieldHom_bigonVar, bigonGenSubst_eM_eq,
        bigonGenSubst_eR, bigonGenSubst_uS_eq, bigonGenSubst_uT_eq, bigonGenSubst_vS_eq,
        bigonGenSubst_vT_eq]
      exact hcancel.2.1
    · rw [bigonGenInvSubst_of_other i he hus hut hvs hvt, bigonGenFieldHom_bigonVar,
        bigonGenSubst_of_other i he hus hut hvs hvt]

/-- Injectivity of the inverse 4-Ptolemy-flip polynomial substitution `bigonGenInvPolyHom i` over
every field `K`. -/
theorem bigonGenInvPolyHom_injective {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    Function.Injective (bigonGenInvPolyHom (K := K) i) := by
  have hinj := IsFractionRing.injective (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)
  rw [← bigonGenFieldHom_comp_invPolyHom (K := K) i, RingHom.coe_comp] at hinj
  exact Function.Injective.of_comp hinj

/-- The inverse birational field endomorphism of `BigonRatFunc n K` induced by
`bigonGenInvSubst i`. -/
noncomputable def bigonGenInvFieldHom {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    BigonRatFunc n K →+* BigonRatFunc n K :=
  IsFractionRing.lift (bigonGenInvPolyHom_injective (K := K) i)

private lemma bigonGenInvFieldHom_bigonVar {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) : bigonGenInvFieldHom (K := K) i (bigonVar a) = bigonGenInvSubst i a := by
  simp [bigonGenInvFieldHom, bigonVar, bigonGenInvPolyHom]

private lemma bigonGenFieldHom_comp_inv {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    (bigonGenFieldHom (K := K) i).comp (bigonGenInvFieldHom (K := K) i) =
      RingHom.id (BigonRatFunc n K) := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (BigonEdge n) K)
  intro p
  have h1 := DFunLike.congr_fun (bigonGenFieldHom_comp_invPolyHom (K := K) i) p
  simpa only [RingHom.comp_apply, RingHom.id_apply, bigonGenInvFieldHom,
    IsFractionRing.lift_algebraMap] using h1

private lemma bigonGenInvFieldHom_comp {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    (bigonGenInvFieldHom (K := K) i).comp (bigonGenFieldHom (K := K) i) =
      RingHom.id (BigonRatFunc n K) := by
  have hDne := bigonGenInvSubst_denom_ne_zero (K := K) i
  have hinv_e := hDne.1; rw [bigonGenInvSubst_eM_eq] at hinv_e
  have hinv_u := hDne.2.1; rw [bigonGenInvSubst_uS_eq] at hinv_u
  have hinv_v := hDne.2.2; rw [bigonGenInvSubst_vT_eq] at hinv_v
  have hcancel := ptolemy_four_flip_inv_cancel
    (e0 := bigonVar (K := K) (.e (TauCeti.BraidGroup.strand i).castSucc))
    (e1 := bigonVar (.e (TauCeti.BraidGroup.strandSucc i).castSucc))
    (e2 := bigonVar (.e (TauCeti.BraidGroup.strandSucc i).succ))
    (u0 := bigonVar (.u (TauCeti.BraidGroup.strand i)))
    (u1 := bigonVar (.u (TauCeti.BraidGroup.strandSucc i)))
    (v0 := bigonVar (.v (TauCeti.BraidGroup.strand i)))
    (v1 := bigonVar (.v (TauCeti.BraidGroup.strandSucc i)))
    (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _) hinv_e hinv_u hinv_v
  apply bigonRatFunc_ringHom_ext
  · intro c
    simp [bigonGenFieldHom, bigonGenInvFieldHom, bigonGenPolyHom, bigonGenInvPolyHom,
      IsScalarTower.algebraMap_apply K (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)]
  · intro a
    simp only [RingHom.comp_apply, RingHom.id_apply, bigonGenFieldHom_bigonVar]
    by_cases he : a = .e (TauCeti.BraidGroup.strandSucc i).castSucc
    · subst he; rw [bigonGenSubst_eM_eq]
      simp only [map_div₀, map_add, map_mul, bigonGenInvFieldHom_bigonVar, bigonGenInvSubst_eL,
        bigonGenInvSubst_eM_eq, bigonGenInvSubst_eR, bigonGenInvSubst_uS_eq,
        bigonGenInvSubst_uT_eq, bigonGenInvSubst_vS_eq, bigonGenInvSubst_vT_eq]
      exact hcancel.1
    by_cases hus : a = .u (TauCeti.BraidGroup.strand i)
    · subst hus; rw [bigonGenSubst_uS_eq, bigonGenInvFieldHom_bigonVar, bigonGenInvSubst_uT_eq]
    by_cases hut : a = .u (TauCeti.BraidGroup.strandSucc i)
    · subst hut; rw [bigonGenSubst_uT_eq]
      simp only [map_div₀, map_add, map_mul, bigonGenInvFieldHom_bigonVar, bigonGenInvSubst_eM_eq,
        bigonGenInvSubst_eR, bigonGenInvSubst_uS_eq, bigonGenInvSubst_uT_eq,
        bigonGenInvSubst_vS_eq, bigonGenInvSubst_vT_eq]
      exact hcancel.2.1
    by_cases hvs : a = .v (TauCeti.BraidGroup.strand i)
    · subst hvs; rw [bigonGenSubst_vS_eq]
      simp only [map_div₀, map_add, map_mul, bigonGenInvFieldHom_bigonVar, bigonGenInvSubst_eL,
        bigonGenInvSubst_eM_eq, bigonGenInvSubst_uS_eq, bigonGenInvSubst_uT_eq,
        bigonGenInvSubst_vS_eq, bigonGenInvSubst_vT_eq]
      exact hcancel.2.2
    by_cases hvt : a = .v (TauCeti.BraidGroup.strandSucc i)
    · subst hvt; rw [bigonGenSubst_vT_eq, bigonGenInvFieldHom_bigonVar, bigonGenInvSubst_vS_eq]
    · rw [bigonGenSubst_of_other i he hus hut hvs hvt, bigonGenInvFieldHom_bigonVar,
        bigonGenInvSubst_of_other i he hus hut hvs hvt]

/-- The genuine 4-Ptolemy-flip birational field automorphism
`bigonPtolemyGenAut i : BigonRatFunc n K ≃+* BigonRatFunc n K` realizing $\sigma_i$. -/
noncomputable def bigonPtolemyGenAut {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    BigonRatFunc n K ≃+* BigonRatFunc n K where
  toFun := bigonGenFieldHom i
  invFun := bigonGenInvFieldHom i
  left_inv x := DFunLike.congr_fun (bigonGenInvFieldHom_comp i) x
  right_inv x := DFunLike.congr_fun (bigonGenFieldHom_comp_inv i) x
  map_mul' := map_mul _
  map_add' := map_add _

/-- Action of `bigonPtolemyGenAut i` on any edge indeterminate `bigonVar a`. -/
theorem bigonPtolemyGenAut_bigonVar {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) :
    bigonPtolemyGenAut (K := K) i (bigonVar a) = bigonGenSubst i a :=
  bigonGenFieldHom_bigonVar i a

/-- Action of `(bigonPtolemyGenAut i).symm` on any edge indeterminate `bigonVar a`. -/
theorem bigonPtolemyGenAut_symm_bigonVar {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    (a : BigonEdge n) :
    (bigonPtolemyGenAut (K := K) i).symm (bigonVar a) = bigonGenInvSubst i a :=
  bigonGenInvFieldHom_bigonVar i a

/-- Action of `bigonPtolemyGenAut i` on `e_{i+1}`. -/
@[simp]
theorem bigonPtolemyGenAut_eM {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonPtolemyGenAut (K := K) i (bigonVar (.e t.castSucc)) =
      (bigonVar (.e s.castSucc) * bigonVar (.e t.succ) * bigonVar (.u s) * bigonVar (.v t) +
        (bigonVar (.e s.castSucc) + bigonVar (.e t.castSucc)) *
          (bigonVar (.e t.castSucc) + bigonVar (.e t.succ)) *
          bigonVar (.v s) * bigonVar (.u t)) /
        (bigonVar (.u s) * bigonVar (.v t) * bigonVar (.e t.castSucc)) :=
  (bigonPtolemyGenAut_bigonVar i _).trans (bigonGenSubst_eM_eq i)

/-- Action of `bigonPtolemyGenAut i` on `u_i`. -/
@[simp]
theorem bigonPtolemyGenAut_uS {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonPtolemyGenAut (K := K) i (bigonVar (.u (TauCeti.BraidGroup.strand i))) =
      bigonVar (.u (TauCeti.BraidGroup.strandSucc i)) :=
  (bigonPtolemyGenAut_bigonVar i _).trans (bigonGenSubst_uS_eq i)

/-- Action of `bigonPtolemyGenAut i` on `u_{i+1}`. -/
@[simp]
theorem bigonPtolemyGenAut_uT {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonPtolemyGenAut (K := K) i (bigonVar (.u t)) =
      (bigonVar (.e t.succ) * bigonVar (.u s) * bigonVar (.v t) +
        (bigonVar (.e t.castSucc) + bigonVar (.e t.succ)) * bigonVar (.v s) * bigonVar (.u t)) /
        (bigonVar (.v t) * bigonVar (.e t.castSucc)) :=
  (bigonPtolemyGenAut_bigonVar i _).trans (bigonGenSubst_uT_eq i)

/-- Action of `bigonPtolemyGenAut i` on `v_i`. -/
@[simp]
theorem bigonPtolemyGenAut_vS {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
    bigonPtolemyGenAut (K := K) i (bigonVar (.v s)) =
      (bigonVar (.e s.castSucc) * bigonVar (.u s) * bigonVar (.v t) +
        (bigonVar (.e s.castSucc) + bigonVar (.e t.castSucc)) *
          bigonVar (.v s) * bigonVar (.u t)) /
        (bigonVar (.u s) * bigonVar (.e t.castSucc)) :=
  (bigonPtolemyGenAut_bigonVar i _).trans (bigonGenSubst_vS_eq i)

/-- Action of `bigonPtolemyGenAut i` on `v_{i+1}`. -/
@[simp]
theorem bigonPtolemyGenAut_vT {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    bigonPtolemyGenAut (K := K) i (bigonVar (.v (TauCeti.BraidGroup.strandSucc i))) =
      bigonVar (.v (TauCeti.BraidGroup.strand i)) :=
  (bigonPtolemyGenAut_bigonVar i _).trans (bigonGenSubst_vT_eq i)

/-- `bigonPtolemyGenAut i` fixes every edge outside `{e_{i+1}, u_i, u_{i+1}, v_i, v_{i+1}}`. -/
theorem bigonPtolemyGenAut_of_other {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1))
    {a : BigonEdge n}
    (he : a ≠ .e (TauCeti.BraidGroup.strandSucc i).castSucc)
    (hus : a ≠ .u (TauCeti.BraidGroup.strand i)) (hut : a ≠ .u (TauCeti.BraidGroup.strandSucc i))
    (hvs : a ≠ .v (TauCeti.BraidGroup.strand i)) (hvt : a ≠ .v (TauCeti.BraidGroup.strandSucc i)) :
    bigonPtolemyGenAut (K := K) i (bigonVar a) = bigonVar a :=
  (bigonPtolemyGenAut_bigonVar i a).trans (bigonGenSubst_of_other i he hus hut hvs hvt)

/-- `bigonPtolemyGenAut i` fixes every base-field scalar `algebraMap K (BigonRatFunc n K) c`. -/
@[simp]
theorem bigonPtolemyGenAut_algebraMap {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) (c : K) :
    bigonPtolemyGenAut (K := K) i (algebraMap K (BigonRatFunc n K) c) =
      algebraMap K (BigonRatFunc n K) c := by
  simp [bigonPtolemyGenAut, bigonGenFieldHom, bigonGenPolyHom,
    IsScalarTower.algebraMap_apply K (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)]

end BirationalGenerators

section BraidRelations

private lemma bigonPtolemyGenAut_fixes_far {n : ℕ} {K : Type*} [Field K] {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    let si := TauCeti.BraidGroup.strand i; let ti := TauCeti.BraidGroup.strandSucc i
    bigonPtolemyGenAut (K := K) j (bigonVar (.e si.castSucc)) = bigonVar (.e si.castSucc) ∧
    bigonPtolemyGenAut (K := K) j (bigonVar (.e ti.castSucc)) = bigonVar (.e ti.castSucc) ∧
    bigonPtolemyGenAut (K := K) j (bigonVar (.e ti.succ)) = bigonVar (.e ti.succ) ∧
    bigonPtolemyGenAut (K := K) j (bigonVar (.u si)) = bigonVar (.u si) ∧
    bigonPtolemyGenAut (K := K) j (bigonVar (.u ti)) = bigonVar (.u ti) ∧
    bigonPtolemyGenAut (K := K) j (bigonVar (.v si)) = bigonVar (.v si) ∧
    bigonPtolemyGenAut (K := K) j (bigonVar (.v ti)) = bigonVar (.v ti) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply bigonPtolemyGenAut_of_other j
    all_goals
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, BigonEdge.e.injEq, BigonEdge.u.injEq,
        BigonEdge.v.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
        TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
      first | done | omega

/-- Distant commutation relation for `bigonPtolemyGenAut` when `|i - j| ≥ 2`. -/
theorem bigonPtolemyGenAut_comm {n : ℕ} {K : Type*} [Field K] {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    bigonPtolemyGenAut (K := K) i * bigonPtolemyGenAut j =
      bigonPtolemyGenAut j * bigonPtolemyGenAut i := by
  have hj := bigonPtolemyGenAut_fixes_far (K := K) h
  have hi := bigonPtolemyGenAut_fixes_far (K := K) h.symm
  let si := TauCeti.BraidGroup.strand i; let ti := TauCeti.BraidGroup.strandSucc i
  let sj := TauCeti.BraidGroup.strand j; let tj := TauCeti.BraidGroup.strandSucc j
  apply bigonRatFunc_ringEquiv_ext
  · intro c
    change bigonPtolemyGenAut (K := K) i (bigonPtolemyGenAut j (algebraMap K _ c)) =
      bigonPtolemyGenAut j (bigonPtolemyGenAut i (algebraMap K _ c))
    simp
  · intro a
    change bigonPtolemyGenAut (K := K) i (bigonPtolemyGenAut j (bigonVar a)) =
      bigonPtolemyGenAut j (bigonPtolemyGenAut i (bigonVar a))
    by_cases h1 : a = .e ti.castSucc
    · subst h1; rw [hj.2.1, bigonPtolemyGenAut_eM]
      simp only [map_div₀, map_add, map_mul, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
        hj.2.2.2.2.2.1, hj.2.2.2.2.2.2]
    by_cases h2 : a = .u si
    · subst h2; rw [hj.2.2.2.1, bigonPtolemyGenAut_uS, hj.2.2.2.2.1]
    by_cases h3 : a = .u ti
    · subst h3; rw [hj.2.2.2.2.1, bigonPtolemyGenAut_uT]
      simp only [map_div₀, map_add, map_mul, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
        hj.2.2.2.2.2.1, hj.2.2.2.2.2.2]
    by_cases h4 : a = .v si
    · subst h4; rw [hj.2.2.2.2.2.1, bigonPtolemyGenAut_vS]
      simp only [map_div₀, map_add, map_mul, hj.1, hj.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
        hj.2.2.2.2.2.1, hj.2.2.2.2.2.2]
    by_cases h5 : a = .v ti
    · subst h5; rw [hj.2.2.2.2.2.2, bigonPtolemyGenAut_vT, hj.2.2.2.2.2.1]
    by_cases h6 : a = .e tj.castSucc
    · subst h6; rw [hi.2.1, bigonPtolemyGenAut_eM]
      simp only [map_div₀, map_add, map_mul, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
        hi.2.2.2.2.2.1, hi.2.2.2.2.2.2]
    by_cases h7 : a = .u sj
    · subst h7; rw [hi.2.2.2.1, bigonPtolemyGenAut_uS, hi.2.2.2.2.1]
    by_cases h8 : a = .u tj
    · subst h8; rw [hi.2.2.2.2.1, bigonPtolemyGenAut_uT]
      simp only [map_div₀, map_add, map_mul, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
        hi.2.2.2.2.2.1, hi.2.2.2.2.2.2]
    by_cases h9 : a = .v sj
    · subst h9; rw [hi.2.2.2.2.2.1, bigonPtolemyGenAut_vS]
      simp only [map_div₀, map_add, map_mul, hi.1, hi.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
        hi.2.2.2.2.2.1, hi.2.2.2.2.2.2]
    by_cases h10 : a = .v tj
    · subst h10; rw [hi.2.2.2.2.2.2, bigonPtolemyGenAut_vT, hi.2.2.2.2.2.1]
    · rw [bigonPtolemyGenAut_of_other j h6 h7 h8 h9 h10,
        bigonPtolemyGenAut_of_other i h1 h2 h3 h4 h5,
        bigonPtolemyGenAut_of_other j h6 h7 h8 h9 h10]

/-- Abstract half-system for the Artin braid relation: given two field automorphisms `φi, φj`
acting on ten elements `(e0, e1, e2, e3, u0, u1, u2, v0, v1, v2)` by the 4-Ptolemy-flip formulas,
proves the braid identity on `(u1, v0, e1)`. Calling this twice (once directly and once under the
left-right reversal symmetry) proves all six nontrivial edges. -/
private lemma ptolemy_braid_half {F : Type*} [Field F] (φi φj : F ≃+* F)
    {e0 e1 e2 e3 u0 u1 u2 v0 v1 v2 : F}
    (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) (hu0 : u0 ≠ 0) (hu1 : u1 ≠ 0)
    (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hh0 : u0 * v1 + v0 * u1 ≠ 0) (hh1 : u1 * v2 + v1 * u2 ≠ 0)
    (hφi_e0 : φi e0 = e0) (hφi_e2 : φi e2 = e2) (hφi_e3 : φi e3 = e3)
    (hφi_u2 : φi u2 = u2) (hφi_v2 : φi v2 = v2)
    (hφj_e0 : φj e0 = e0) (hφj_e1 : φj e1 = e1) (hφj_u0 : φj u0 = u0) (hφj_v0 : φj v0 = v0)
    (hφi_u0 : φi u0 = u1) (hφj_u1 : φj u1 = u2)
    (hφi_v0 : φi v0 = (e0 * u0 * v1 + (e0 + e1) * v0 * u1) / (u0 * e1))
    (hφi_u1 : φi u1 = (e2 * u0 * v1 + (e1 + e2) * v0 * u1) / (v1 * e1))
    (hφi_e1 : φi e1 = (e0 * e2 * u0 * v1 + (e0 + e1) * (e1 + e2) * v0 * u1) / (u0 * v1 * e1))
    (hφj_v1 : φj v1 = (e1 * u1 * v2 + (e1 + e2) * v1 * u2) / (u1 * e2))
    (hφj_u2 : φj u2 = (e3 * u1 * v2 + (e2 + e3) * v1 * u2) / (v2 * e2))
    (hφj_e2 : φj e2 = (e1 * e3 * u1 * v2 + (e1 + e2) * (e2 + e3) * v1 * u2) / (u1 * v2 * e2))
    (hφi_symm_v1 : φi.symm v1 = (e2 * v0 * u1 + (e1 + e2) * u0 * v1) / (u1 * e1)) :
    φi (φj (φi u1)) = φj (φi (φj u1)) ∧
    φi (φj (φi v0)) = φj (φi (φj v0)) ∧
    φi (φj (φi e1)) = φj (φi (φj e1)) := by
  let h0 : F := (u0 * v1 + v0 * u1) / e1
  let h1 : F := (u1 * v2 + v1 * u2) / e2
  have hh1_ne : h1 ≠ 0 := div_ne_zero hh1 he2
  have hh0_ne : h0 ≠ 0 := div_ne_zero hh0 he1
  have hφi_symm_e2 : φi.symm e2 = e2 := (φi.symm_apply_eq).mpr hφi_e2.symm
  have hφi_symm_e3 : φi.symm e3 = e3 := (φi.symm_apply_eq).mpr hφi_e3.symm
  have hφi_symm_u2 : φi.symm u2 = u2 := (φi.symm_apply_eq).mpr hφi_u2.symm
  have hφi_symm_v2 : φi.symm v2 = v2 := (φi.symm_apply_eq).mpr hφi_v2.symm
  have hφi_symm_u1 : φi.symm u1 = u0 := (φi.symm_apply_eq).mpr hφi_u0.symm
  have hstep_i_v0 : φi v0 = (e0 * h0 + v0 * u1) / u0 := by
    dsimp only [h0]; rw [hφi_v0]; field_simp; ring
  have hstep_i_u1 : φi u1 = (e2 * h0 + u1 * v0) / v1 := by
    dsimp only [h0]; rw [hφi_u1]; field_simp; ring
  have hstep_i_e1 : φi e1 = (u1 * v0 + φi v0 * φi u1) / h0 := by
    rw [eq_div_iff hh0_ne, hφi_e1, hφi_v0, hφi_u1]; dsimp only [h0]; field_simp; ring
  have hstep_j_u2 : φj u2 = (e3 * h1 + u2 * v1) / v2 := by
    dsimp only [h1]; rw [hφj_u2]; field_simp; ring
  -- Horizontal chord transport: φj h0 = φi.symm h1
  have h_j_h0 : φj h0 = φi.symm h1 := by
    simp only [h0, h1, map_div₀, map_add, map_mul, hφj_u0, hφj_v0, hφj_u1, hφj_e1,
      hφi_symm_u1, hφi_symm_v2, hφi_symm_u2, hφi_symm_e2, hφj_v1, hφi_symm_v1]
    field_simp; ring
  -- Edge u1
  have h_ji_u1 : φj (φi u1) = φi.symm (φj u2) := by
    have hφjv1_ne : φj v1 ≠ 0 := (map_ne_zero φj).mpr hv1
    rw [hstep_i_u1, hstep_j_u2]
    simp only [map_div₀, map_add, map_mul, hφj_u1, hφj_v0, hφi_symm_e3, hφi_symm_u2,
      hφi_symm_v2, h_j_h0]
    have hφje2_split : φj e2 = (e3 * φj v1 * u1 + (e1 + e2) * v1 * u2) / (u1 * v2) := by
      rw [hφj_e2, hφj_v1]; field_simp; ring
    have hrem : (e1 + e2) * v1 * φi.symm h1 + u1 * v0 * v2 = φj v1 * u1 * φi.symm v1 := by
      rw [← h_j_h0]
      simp only [h0, map_div₀, map_add, map_mul, hφj_u0, hφj_v0, hφj_u1, hφj_e1,
        hφj_v1, hφi_symm_v1]
      field_simp; ring
    rw [hφje2_split]
    have hlhs :
        ((e3 * φj v1 * u1 + (e1 + e2) * v1 * u2) / (u1 * v2) * φi.symm h1 + u2 * v0) / φj v1 =
        (e3 * φi.symm h1 + u2 * ((e1 + e2) * v1 * φi.symm h1 + u1 * v0 * v2) / (φj v1 * u1)) /
          v2 := by field_simp; ring
    rw [hlhs, hrem]; field_simp
  have h_braid_u1 : φi (φj (φi u1)) = φj (φi (φj u1)) := by
    rw [h_ji_u1, RingEquiv.apply_symm_apply, hφj_u1, hφi_u2]
  -- Edge v0
  have h_ji_v0_eq : φj (φi v0) = (e0 * φi.symm h1 + v0 * u2) / u0 := by
    rw [hstep_i_v0]
    simp only [map_div₀, map_add, map_mul, hφj_e0, hφj_v0, hφj_u1, hφj_u0, h_j_h0]
  have h_iji_v0_eq : φi (φj (φi v0)) = (e0 * h1 + φi v0 * u2) / u1 := by
    rw [h_ji_v0_eq]
    simp only [map_div₀, map_add, map_mul, hφi_e0, RingEquiv.apply_symm_apply, hφi_u2, hφi_u0]
  have h_braid_v0 : φi (φj (φi v0)) = φj (φi (φj v0)) := by
    rw [hφj_v0, h_iji_v0_eq, h_ji_v0_eq, ← h_j_h0]
    simp only [h0, h1, map_div₀, map_add, map_mul, hφj_u0, hφj_v0, hφj_u1, hφj_e1,
      hφi_v0, hφj_v1]
    field_simp; ring
  -- Edge e1
  have h_braid_e1 : φi (φj (φi e1)) = φj (φi (φj e1)) := by
    have hh01_ne : φi.symm h1 ≠ 0 := (map_ne_zero φi.symm).mpr hh1_ne
    rw [hφj_e1]
    have hji_e1 : φj (φi e1) = (u2 * v0 + φj (φi v0) * φj (φi u1)) / φi.symm h1 := by
      rw [hstep_i_e1]; simp only [map_div₀, map_add, map_mul, hφj_u1, hφj_v0, h_j_h0]
    have hiji_e1 : φi (φj (φi e1)) = (u2 * φi v0 + φj (φi v0) * φj u2) / h1 := by
      rw [hji_e1]; simp only [map_div₀, map_add, map_mul, hφi_u2, RingEquiv.apply_symm_apply]
      rw [h_braid_v0, hφj_v0, h_braid_u1, hφj_u1, hφi_u2]
    have h_ji_v0_alt : φj (φi v0) = (e0 * h1 + φi v0 * u2) / u1 := by
      rw [← h_iji_v0_eq, h_braid_v0, hφj_v0]
    have h_sym_id : (φi v0 * e2 + e0 * v1) / u1 = (v0 * e2 + e0 * φi.symm v1) / u0 := by
      rw [hφi_v0, hφi_symm_v1]; field_simp; ring
    have h1_mul : u1 * v2 + u2 * v1 = h1 * e2 := by simp only [h1]; field_simp
    have h01_mul : u0 * v2 + u2 * φi.symm v1 = φi.symm h1 * e2 := by
      have : φi.symm h1 = (u0 * v2 + φi.symm v1 * u2) / e2 := by
        simp only [h1, map_div₀, map_add, map_mul, hφi_symm_u1, hφi_symm_v2, hφi_symm_u2,
          hφi_symm_e2]
      rw [this]; field_simp
    have hlhs_red :
        (u2 * φi v0 + φj (φi v0) * φj u2) / h1 =
        e3 * φj (φi v0) / v2 + u2 * ((φi v0 * e2 + e0 * v1) / u1) / v2 := by
      rw [hstep_j_u2]
      have hmid : φi v0 * v2 + φj (φi v0) * v1 = h1 * ((φi v0 * e2 + e0 * v1) / u1) := by
        rw [h_ji_v0_alt]
        have hstep : φi v0 * v2 + (e0 * h1 + φi v0 * u2) / u1 * v1 =
            (φi v0 * (u1 * v2 + u2 * v1) + e0 * h1 * v1) / u1 := by field_simp; ring
        rw [hstep, h1_mul]; field_simp
      have hsplit : (u2 * φi v0 + φj (φi v0) * ((e3 * h1 + u2 * v1) / v2)) / h1 =
          e3 * φj (φi v0) / v2 + u2 * (φi v0 * v2 + φj (φi v0) * v1) / (h1 * v2) := by
        field_simp; ring
      rw [hsplit, hmid]; field_simp
    have hrhs_red :
        (u2 * v0 + φj (φi v0) * φj (φi u1)) / φi.symm h1 =
        e3 * φj (φi v0) / v2 + u2 * ((v0 * e2 + e0 * φi.symm v1) / u0) / v2 := by
      rw [h_ji_u1, hstep_j_u2]
      simp only [map_div₀, map_add, map_mul, hφi_symm_e3, hφi_symm_u2, hφi_symm_v2]
      have hmid : v0 * v2 + φj (φi v0) * φi.symm v1 =
          φi.symm h1 * ((v0 * e2 + e0 * φi.symm v1) / u0) := by
        rw [h_ji_v0_eq]
        have hstep : v0 * v2 + (e0 * φi.symm h1 + v0 * u2) / u0 * φi.symm v1 =
            (v0 * (u0 * v2 + u2 * φi.symm v1) + e0 * φi.symm h1 * φi.symm v1) / u0 := by
          field_simp; ring
        rw [hstep, h01_mul]; field_simp
      have hsplit :
          (u2 * v0 + φj (φi v0) * ((e3 * φi.symm h1 + u2 * φi.symm v1) / v2)) / φi.symm h1 =
          e3 * φj (φi v0) / v2 +
            u2 * (v0 * v2 + φj (φi v0) * φi.symm v1) / (φi.symm h1 * v2) := by field_simp; ring
      rw [hsplit, hmid]; field_simp
    rw [hiji_e1, hji_e1, hlhs_red, hrhs_red, h_sym_id]
  exact ⟨h_braid_u1, h_braid_v0, h_braid_e1⟩

private lemma bigonPtolemyGenAut_braid_succ {n : ℕ} {K : Type*} [Field K] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    bigonPtolemyGenAut (K := K) i * bigonPtolemyGenAut j * bigonPtolemyGenAut i =
      bigonPtolemyGenAut j * bigonPtolemyGenAut i * bigonPtolemyGenAut j := by
  let s0 := TauCeti.BraidGroup.strand i
  let s1 := TauCeti.BraidGroup.strandSucc i
  let s2 := TauCeti.BraidGroup.strandSucc j
  have hsj : TauCeti.BraidGroup.strand j = s1 :=
    TauCeti.BraidGroup.strand_eq_strandSucc_of_succ hij
  have hk2 : s1.succ = s2.castSucc := by
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_castSucc, s1, s2, TauCeti.BraidGroup.val_strandSucc]; omega
  let φi : BigonRatFunc n K ≃+* BigonRatFunc n K := bigonPtolemyGenAut i
  let φj : BigonRatFunc n K ≃+* BigonRatFunc n K := bigonPtolemyGenAut j
  let e0 : BigonRatFunc n K := bigonVar (.e s0.castSucc)
  let e1 : BigonRatFunc n K := bigonVar (.e s1.castSucc)
  let e2 : BigonRatFunc n K := bigonVar (.e s2.castSucc)
  let e3 : BigonRatFunc n K := bigonVar (.e s2.succ)
  let u0 : BigonRatFunc n K := bigonVar (.u s0)
  let u1 : BigonRatFunc n K := bigonVar (.u s1)
  let u2 : BigonRatFunc n K := bigonVar (.u s2)
  let v0 : BigonRatFunc n K := bigonVar (.v s0)
  let v1 : BigonRatFunc n K := bigonVar (.v s1)
  let v2 : BigonRatFunc n K := bigonVar (.v s2)
  have hφi_e0 : φi e0 = e0 := by
    simpa only [φi, e0, bigonPtolemyGenAut_bigonVar] using bigonGenSubst_eL (K := K) i
  have hφi_e2 : φi e2 = e2 := by
    simpa only [φi, e2, ← hk2, bigonPtolemyGenAut_bigonVar] using bigonGenSubst_eR (K := K) i
  have hφi_e3 : φi e3 = e3 := by
    apply bigonPtolemyGenAut_of_other i
    · simp only [ne_eq, BigonEdge.e.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, s2,
        TauCeti.BraidGroup.val_strandSucc]; omega
    all_goals simp
  have hφi_u2 : φi u2 = u2 := by
    apply bigonPtolemyGenAut_of_other i
    all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, BigonEdge.u.injEq, Fin.ext_iff,
      s2, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; first | done | omega
  have hφi_v2 : φi v2 = v2 := by
    apply bigonPtolemyGenAut_of_other i
    all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, BigonEdge.v.injEq, Fin.ext_iff,
      s2, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; first | done | omega
  have hφj_e0 : φj e0 = e0 := by
    apply bigonPtolemyGenAut_of_other j
    · simp only [ne_eq, BigonEdge.e.injEq, Fin.ext_iff, Fin.val_castSucc, s0,
        TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; omega
    all_goals simp
  have hφj_e1 : φj e1 = e1 := by
    simpa only [φj, e1, ← hsj, bigonPtolemyGenAut_bigonVar] using bigonGenSubst_eL (K := K) j
  have hφj_e3 : φj e3 = e3 := by
    simpa only [φj, e3, bigonPtolemyGenAut_bigonVar] using bigonGenSubst_eR (K := K) j
  have hφj_u0 : φj u0 = u0 := by
    apply bigonPtolemyGenAut_of_other j
    all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, BigonEdge.u.injEq, Fin.ext_iff,
      s0, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; first | done | omega
  have hφj_v0 : φj v0 = v0 := by
    apply bigonPtolemyGenAut_of_other j
    all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, BigonEdge.v.injEq, Fin.ext_iff,
      s0, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]; first | done | omega
  have hφi_u0 : φi u0 = u1 := bigonPtolemyGenAut_uS i
  have hφi_v1 : φi v1 = v0 := bigonPtolemyGenAut_vT i
  have hφi_u1 : φi u1 = (e2 * u0 * v1 + (e1 + e2) * v0 * u1) / (v1 * e1) := by
    simpa only [φi, u0, u1, v0, v1, e1, e2, ← hk2] using bigonPtolemyGenAut_uT (K := K) i
  have hφi_v0 : φi v0 = (e0 * u0 * v1 + (e0 + e1) * v0 * u1) / (u0 * e1) :=
    bigonPtolemyGenAut_vS i
  have hφi_e1 : φi e1 =
      (e0 * e2 * u0 * v1 + (e0 + e1) * (e1 + e2) * v0 * u1) / (u0 * v1 * e1) := by
    simpa only [φi, u0, u1, v0, v1, e0, e1, e2, ← hk2] using bigonPtolemyGenAut_eM (K := K) i
  have hφj_u1 : φj u1 = u2 := by
    simpa only [φj, u1, u2, ← hsj] using bigonPtolemyGenAut_uS (K := K) j
  have hφj_v2 : φj v2 = v1 := by
    simpa only [φj, v1, v2, ← hsj] using bigonPtolemyGenAut_vT (K := K) j
  have hφj_u2 : φj u2 = (e3 * u1 * v2 + (e2 + e3) * v1 * u2) / (v2 * e2) := by
    simpa only [φj, u1, u2, v1, v2, e2, e3, ← hsj] using bigonPtolemyGenAut_uT (K := K) j
  have hφj_v1 : φj v1 = (e1 * u1 * v2 + (e1 + e2) * v1 * u2) / (u1 * e2) := by
    simpa only [φj, u1, u2, v1, v2, e1, e2, ← hsj] using bigonPtolemyGenAut_vS (K := K) j
  have hφj_e2 : φj e2 =
      (e1 * e3 * u1 * v2 + (e1 + e2) * (e2 + e3) * v1 * u2) / (u1 * v2 * e2) := by
    simpa only [φj, u1, u2, v1, v2, e1, e2, e3, ← hsj] using bigonPtolemyGenAut_eM (K := K) j
  have hφi_symm_v1 : φi.symm v1 = (e2 * v0 * u1 + (e1 + e2) * u0 * v1) / (u1 * e1) := by
    simpa only [φi, u0, u1, v0, v1, e1, e2, ← hk2, bigonPtolemyGenAut_symm_bigonVar] using
      bigonGenInvSubst_vT_eq (K := K) i
  have hφj_symm_u1 : φj.symm u1 = (e1 * v1 * u2 + (e1 + e2) * u1 * v2) / (v1 * e2) := by
    simpa only [φj, u1, u2, v1, v2, e1, e2, ← hsj, bigonPtolemyGenAut_symm_bigonVar] using
      bigonGenInvSubst_uS_eq (K := K) j
  have hh0 : u0 * v1 + v0 * u1 ≠ 0 := bigonHoriz_num_ne_zero i
  have hh1 : u1 * v2 + v1 * u2 ≠ 0 := by
    have hnum := bigonHoriz_num_ne_zero (K := K) j; rwa [hsj] at hnum
  have hleft := ptolemy_braid_half φi φj (bigonVar_ne_zero _) (bigonVar_ne_zero _)
    (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _) hh0 hh1
    hφi_e0 hφi_e2 hφi_e3 hφi_u2 hφi_v2 hφj_e0 hφj_e1 hφj_u0 hφj_v0 hφi_u0 hφj_u1
    hφi_v0 hφi_u1 hφi_e1 hφj_v1 hφj_u2 hφj_e2 hφi_symm_v1
  have hright := ptolemy_braid_half φj φi (e0 := e3) (e1 := e2) (e2 := e1) (e3 := e0)
    (u0 := v2) (u1 := v1) (u2 := v0) (v0 := u2) (v1 := u1) (v2 := u0)
    (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _) (bigonVar_ne_zero _)
    (bigonVar_ne_zero _) (bigonVar_ne_zero _)
    (by convert hh1 using 1; ring) (by convert hh0 using 1; ring)
    hφj_e3 hφj_e1 hφj_e0 hφj_v0 hφj_u0 hφi_e3 hφi_e2 hφi_v2 hφi_u2 hφj_v2 hφi_v1
    (by convert hφj_u2 using 1; ring) (by convert hφj_v1 using 1; ring)
    (by convert hφj_e2 using 1; ring) (by convert hφi_u1 using 1; ring)
    (by convert hφi_v0 using 1; ring) (by convert hφi_e1 using 1; ring)
    (by convert hφj_symm_u1 using 1; ring)
  apply bigonRatFunc_ringEquiv_ext
  · intro c
    change φi (φj (φi (algebraMap K _ c))) = φj (φi (φj (algebraMap K _ c)))
    simp [φi, φj]
  · intro a
    change φi (φj (φi (bigonVar a))) = φj (φi (φj (bigonVar a)))
    by_cases ha1 : a = .e s1.castSucc
    · subst ha1; exact hleft.2.2
    by_cases ha2 : a = .e s2.castSucc
    · subst ha2; exact hright.2.2.symm
    by_cases ha3 : a = .u s0
    · subst ha3; change φi (φj (φi u0)) = φj (φi (φj u0))
      rw [hφi_u0, hφj_u1, hφi_u2, hφj_u0, hφi_u0, hφj_u1]
    by_cases ha4 : a = .u s1
    · subst ha4; exact hleft.1
    by_cases ha5 : a = .u s2
    · subst ha5; exact hright.2.1.symm
    by_cases ha6 : a = .v s0
    · subst ha6; exact hleft.2.1
    by_cases ha7 : a = .v s1
    · subst ha7; exact hright.1.symm
    by_cases ha8 : a = .v s2
    · subst ha8; change φi (φj (φi v2)) = φj (φi (φj v2))
      rw [hφi_v2, hφj_v2, hφi_v1, hφj_v0]
    · have hfi : φi (bigonVar a) = bigonVar a :=
        bigonPtolemyGenAut_of_other i ha1 ha3 ha4 ha6 ha7
      have hfj : φj (bigonVar a) = bigonVar a :=
        bigonPtolemyGenAut_of_other j ha2 (by rwa [hsj]) ha5 (by rwa [hsj]) ha8
      rw [hfi, hfj, hfi, hfj]

/-- Adjacent Artin braid relation for `bigonPtolemyGenAut` when `|i - j| = 1`. -/
theorem bigonPtolemyGenAut_braid {n : ℕ} {K : Type*} [Field K] {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    bigonPtolemyGenAut (K := K) i * bigonPtolemyGenAut j * bigonPtolemyGenAut i =
      bigonPtolemyGenAut j * bigonPtolemyGenAut i * bigonPtolemyGenAut j := by
  rcases h with h1 | h2
  · exact bigonPtolemyGenAut_braid_succ h1
  · exact (bigonPtolemyGenAut_braid_succ h2).symm

/-- **Genuine 4-Ptolemy-Flip Braid Group Action**: group homomorphism from `TauCeti.BraidGroup n`
to `BigonRatFunc n K ≃+* BigonRatFunc n K`, sending `σ i` to `bigonPtolemyGenAut i`. -/
noncomputable def ptolemyBraidAction (n : ℕ) (K : Type*) [Field K] :
    TauCeti.BraidGroup n →* (BigonRatFunc n K ≃+* BigonRatFunc n K) :=
  TauCeti.BraidGroup.lift (bigonPtolemyGenAut (K := K))
    (fun h => bigonPtolemyGenAut_comm h) (fun h => bigonPtolemyGenAut_braid h)

/-- Evaluating `ptolemyBraidAction n K` on `σ i` yields `bigonPtolemyGenAut i`. -/
@[simp]
theorem ptolemyBraidAction_sigma {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    ptolemyBraidAction n K (TauCeti.BraidGroup.sigma i) = bigonPtolemyGenAut i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- **Genuine 4-Ptolemy-Flip Pure Braid Group Action**: restriction of `ptolemyBraidAction n K`
to `TauCeti.BraidGroup.pureSubgroup n`. -/
noncomputable def ptolemyPureBraidAction (n : ℕ) (K : Type*) [Field K] :
    TauCeti.BraidGroup.pureSubgroup n →* (BigonRatFunc n K ≃+* BigonRatFunc n K) :=
  (ptolemyBraidAction n K).comp (TauCeti.BraidGroup.pureSubgroup n).subtype

/-- Every elementary braid generator `σ i` acts non-trivially under `ptolemyBraidAction n K` over
every field `K`, because `σ i` sends `u_i ↦ u_{i+1} ≠ u_i`. -/
theorem ptolemyBraidAction_sigma_ne_one {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    ptolemyBraidAction n K (TauCeti.BraidGroup.sigma i) ≠ 1 := by
  intro h
  have hv := congrArg (fun φ : BigonRatFunc n K ≃+* BigonRatFunc n K =>
    φ (bigonVar (.u (TauCeti.BraidGroup.strand i)))) h
  change (ptolemyBraidAction n K (TauCeti.BraidGroup.sigma i))
      (bigonVar (.u (TauCeti.BraidGroup.strand i))) =
    bigonVar (.u (TauCeti.BraidGroup.strand i)) at hv
  rw [ptolemyBraidAction_sigma, bigonPtolemyGenAut_uS] at hv
  exact TauCeti.BraidGroup.strand_ne_strandSucc i (BigonEdge.u.inj (bigonVar_injective hv)).symm

/-- The square `σ i ^ 2` lies in `TauCeti.BraidGroup.pureSubgroup n` and acts non-trivially under
`ptolemyPureBraidAction n K` over every field `K` (including characteristic 2). -/
theorem ptolemyPureBraidAction_sigma_sq_ne_one {n : ℕ} {K : Type*} [Field K] (i : Fin (n - 1)) :
    ptolemyPureBraidAction n K
      ⟨TauCeti.BraidGroup.sigma i ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup i⟩ ≠ 1 := by
  intro h
  let s := TauCeti.BraidGroup.strand i; let t := TauCeti.BraidGroup.strandSucc i
  have hst : s ≠ t := TauCeti.BraidGroup.strand_ne_strandSucc i
  have heM_ne_eR : t.castSucc ≠ t.succ := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  have hv := congrArg (fun φ : BigonRatFunc n K ≃+* BigonRatFunc n K => φ (bigonVar (.u s))) h
  simp only [ptolemyPureBraidAction, MonoidHom.comp_apply, Subgroup.coe_subtype, sq, map_mul,
    ptolemyBraidAction_sigma] at hv
  change bigonPtolemyGenAut i (bigonPtolemyGenAut i (bigonVar (.u s))) = bigonVar (.u s) at hv
  rw [bigonPtolemyGenAut_uS, bigonPtolemyGenAut_uT] at hv
  have hmul : bigonVar (K := K) (.e t.succ) * bigonVar (.u s) * bigonVar (.v t) +
      (bigonVar (.e t.castSucc) + bigonVar (.e t.succ)) * bigonVar (.v s) * bigonVar (.u t) =
      bigonVar (.u s) * (bigonVar (.v t) * bigonVar (.e t.castSucc)) :=
    (div_eq_iff (mul_ne_zero (bigonVar_ne_zero _) (bigonVar_ne_zero _))).mp hv
  have hpoly :
      (MvPolynomial.X (.e t.succ) * MvPolynomial.X (.u s) * MvPolynomial.X (.v t) +
        (MvPolynomial.X (.e t.castSucc) + MvPolynomial.X (.e t.succ)) *
          MvPolynomial.X (.v s) * MvPolynomial.X (.u t) : MvPolynomial (BigonEdge n) K) =
      MvPolynomial.X (.u s) * (MvPolynomial.X (.v t) * MvPolynomial.X (.e t.castSucc)) := by
    apply IsFractionRing.injective (MvPolynomial (BigonEdge n) K) (BigonRatFunc n K)
    simpa only [map_add, map_mul, algebraMap_X_eq_bigonVar] using hmul
  let val : BigonEdge n → K := fun a =>
    if a = .e t.castSucc ∨ a = .u s ∨ a = .v t then 1 else 0
  have hc := congrArg (MvPolynomial.eval₂Hom (RingHom.id K) val) hpoly
  simp only [map_add, map_mul, MvPolynomial.eval₂Hom_X', val, BigonEdge.e.injEq, BigonEdge.u.injEq,
    BigonEdge.v.injEq, reduceCtorEq, heM_ne_eR.symm, hst, hst.symm, or_self, or_false,
    or_true, ↓reduceIte, mul_zero, add_zero, mul_one] at hc
  exact zero_ne_one hc

end BraidRelations

section BigonLabelAction

/-- Induced action of a braid `b : TauCeti.BraidGroup n` on edge labellings
`L : BigonEdge n → BigonRatFunc n K` of the triangulated $n$-punctured bigon. -/
noncomputable def braidActBigonLabels {n : ℕ} {K : Type*} [Field K]
    (b : TauCeti.BraidGroup n) (L : BigonEdge n → BigonRatFunc n K) :
    BigonEdge n → BigonRatFunc n K :=
  fun a => ptolemyBraidAction n K b (L a)

/-- Induced action of a pure braid `p : TauCeti.BraidGroup.pureSubgroup n` on edge labellings
`L : BigonEdge n → BigonRatFunc n K` of the triangulated $n$-punctured bigon. -/
noncomputable def pureBraidActBigonLabels {n : ℕ} {K : Type*} [Field K]
    (p : TauCeti.BraidGroup.pureSubgroup n) (L : BigonEdge n → BigonRatFunc n K) :
    BigonEdge n → BigonRatFunc n K :=
  braidActBigonLabels p.1 L

/-- Pointwise evaluation of `braidActBigonLabels`. -/
@[simp]
theorem braidActBigonLabels_apply {n : ℕ} {K : Type*} [Field K]
    (b : TauCeti.BraidGroup n) (L : BigonEdge n → BigonRatFunc n K) (a : BigonEdge n) :
    braidActBigonLabels b L a = ptolemyBraidAction n K b (L a) := by rfl

/-- Pointwise evaluation of `pureBraidActBigonLabels`. -/
@[simp]
theorem pureBraidActBigonLabels_apply {n : ℕ} {K : Type*} [Field K]
    (p : TauCeti.BraidGroup.pureSubgroup n) (L : BigonEdge n → BigonRatFunc n K)
    (a : BigonEdge n) :
    pureBraidActBigonLabels p L a = ptolemyPureBraidAction n K p (L a) := by rfl

/-- The identity braid fixes every edge labelling of the $n$-punctured bigon. -/
@[simp]
theorem braidActBigonLabels_one {n : ℕ} {K : Type*} [Field K]
    (L : BigonEdge n → BigonRatFunc n K) :
    braidActBigonLabels (1 : TauCeti.BraidGroup n) L = L := by ext a; simp

/-- Group action compatibility of `braidActBigonLabels`. -/
theorem braidActBigonLabels_mul {n : ℕ} {K : Type*} [Field K]
    (b₁ b₂ : TauCeti.BraidGroup n) (L : BigonEdge n → BigonRatFunc n K) :
    braidActBigonLabels (b₁ * b₂) L = braidActBigonLabels b₁ (braidActBigonLabels b₂ L) := by
  ext a; simp

/-- The identity pure braid fixes every edge labelling of the $n$-punctured bigon. -/
@[simp]
theorem pureBraidActBigonLabels_one {n : ℕ} {K : Type*} [Field K]
    (L : BigonEdge n → BigonRatFunc n K) :
    pureBraidActBigonLabels (1 : TauCeti.BraidGroup.pureSubgroup n) L = L := by ext a; simp

/-- Group action compatibility of `pureBraidActBigonLabels`. -/
theorem pureBraidActBigonLabels_mul {n : ℕ} {K : Type*} [Field K]
    (p₁ p₂ : TauCeti.BraidGroup.pureSubgroup n) (L : BigonEdge n → BigonRatFunc n K) :
    pureBraidActBigonLabels (p₁ * p₂) L =
      pureBraidActBigonLabels p₁ (pureBraidActBigonLabels p₂ L) := by ext a; simp

/-- Equivariance of `braidActBigonLabels` with `ptolemyTransform`: every braid automorphism
commutes with Ptolemy diagonal flips on edge labels. -/
theorem braidActBigonLabels_ptolemyTransform {n : ℕ} {K : Type*} [Field K]
    (b : TauCeti.BraidGroup n) (L : BigonEdge n → BigonRatFunc n K)
    (a₁ a₂ a₃ a₄ x : BigonEdge n) :
    ptolemyBraidAction n K b (ptolemyTransform (L a₁) (L a₂) (L a₃) (L a₄) (L x)) =
      ptolemyTransform (braidActBigonLabels b L a₁) (braidActBigonLabels b L a₂)
        (braidActBigonLabels b L a₃) (braidActBigonLabels b L a₄)
        (braidActBigonLabels b L x) := by
  simp only [braidActBigonLabels_apply, ptolemyTransform_def, map_div₀, map_add, map_mul]

/-- **Non-triviality of the pure braid action on labelled bigon triangulations**: for every
`n ≥ 2` and every field `K`, there exists a pure braid `p : TauCeti.BraidGroup.pureSubgroup n`
moving the canonical edge labelling `bigonVar`. -/
theorem exists_pureBraid_act_bigonLabels_ne {n : ℕ} {K : Type*} [Field K] (hn : 2 ≤ n) :
    ∃ p : TauCeti.BraidGroup.pureSubgroup n,
      pureBraidActBigonLabels p (bigonVar (n := n) (K := K)) ≠ bigonVar := by
  let i : Fin (n - 1) := ⟨0, by omega⟩
  let p : TauCeti.BraidGroup.pureSubgroup n :=
    ⟨TauCeti.BraidGroup.sigma i ^ 2, TauCeti.BraidGroup.sigma_sq_mem_pureSubgroup i⟩
  refine ⟨p, ?_⟩
  intro hEq
  have h1 : ptolemyPureBraidAction n K p = 1 := by
    apply bigonRatFunc_ringEquiv_ext
    · intro c
      change (ptolemyBraidAction n K (TauCeti.BraidGroup.sigma i ^ 2)) (algebraMap K _ c) =
        algebraMap K _ c
      simp [sq]
    · intro a
      change ptolemyPureBraidAction n K p (bigonVar a) = bigonVar a
      have ha := congrFun hEq a
      simpa only [pureBraidActBigonLabels_apply] using ha
  exact ptolemyPureBraidAction_sigma_sq_ne_one (K := K) i h1

end BigonLabelAction

end

end Papers.arxiv_2305_11945
