module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Norm.Basic
public import Papers.arxiv_2303_00368.NormalizedRemainderRemarks

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.RingTheory.Localization.FiniteFree

/-!
# Algebra Norm and Field Norm Power Form of `R(f)`

This module formalizes Remark `\label{rem:R(f)}` (item 3) from
`main.tex` (Section 3) under standard Lean axioms:

* `Papers.«arxiv-2303.00368».RadicalTower.algebraNorm_quotient_eq_normRem`:
  the normalized remainder `T.normRem f` equals the `ℂ[t]`-algebra norm of `[f]` in the finite
  free `ℂ[t]`-algebra `(ℂ[t])[Δ] ⧸ T.splitIdeal`.
* `Papers.«arxiv-2303.00368».RadicalTower.fractionRingAlgebra` and
  `Papers.«arxiv-2303.00368».RadicalTower.algebraMap_normRem_eq_fieldNorm_pow`:
  when `T.ideal` is prime, in `L = FractionRing (ℂ[t, Δ] ⧸ T.ideal)` over `ℂ(t)`, the image of
  `T.normRem f` equals `N_{ℂ(t)(α)/ℂ(t)}(α)^{[L : ℂ(t)(α)]}` for `α = [f]`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial
open scoped nonZeroDivisors

public section

namespace RadicalTower

/-! ### 1. Algebra norm and field norm power (`\label{rem:R(f)}`, item 3) -/

section AlgebraNorm

private lemma resultant_modByMonic_right {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) (p : Polynomial R) :
    f.resultant (p %ₘ f) f.natDegree (p %ₘ f).natDegree =
      f.resultant p f.natDegree p.natDegree := by
  set r := p %ₘ f; set q := p /ₘ f
  let n := max p.natDegree (max r.natDegree (q.natDegree + f.natDegree))
  have hpad (g : Polynomial R) (hg : g.natDegree ≤ n) :
      f.resultant g f.natDegree n = f.resultant g f.natDegree g.natDegree := by
    have h := Polynomial.resultant_add_right_deg (f := f) (g := g) (m := f.natDegree)
      (n := g.natDegree) (n - g.natDegree) le_rfl
    rwa [Nat.add_sub_cancel' hg, hf.coeff_natDegree, one_pow, one_mul] at h
  rw [← hpad p (le_max_left _ _), ← hpad r (le_trans (le_max_left _ _) (le_max_right _ _)),
    ← Polynomial.modByMonic_add_div p f,
    Polynomial.resultant_add_mul_right (f := f) (g := r) (p := q) (m := f.natDegree) (n := n)
      (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl]

private def circMat {R : Type*} [CommRing R] (e : ℕ) (a : R) (c : Fin e → R) :
    Matrix (Fin e) (Fin e) R :=
  Matrix.of fun i j ↦
    if h : j.1 ≤ i.1 then c ⟨i.1 - j.1, by omega⟩ else a * c ⟨e + i.1 - j.1, by omega⟩

private lemma mapMatrix_circMat {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (e : ℕ) (a : R) (c : Fin e → R) :
    φ.mapMatrix (circMat e a c) = circMat e (φ a) (φ ∘ c) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, circMat, Matrix.of_apply,
    Function.comp_apply]
  split_ifs <;> simp [map_mul]

private lemma circMat_det_complex {e : ℕ} (he : 0 < e) (a : ℂ) (ha : a ≠ 0) (c : Fin e → ℂ) :
    (circMat e a c).det =
      (Polynomial.X ^ e - Polynomial.C a).resultant
        (∑ k : Fin e, Polynomial.C (c k) * Polynomial.X ^ k.1) e (e - 1) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a he
  have hα0 : α ≠ 0 := fun h0 ↦ ha (by rw [← hα, h0, zero_pow he.ne'])
  let w : Fin e → ℂ := fun r ↦ rootOfUnity e ^ r.1 * α
  have hw_pow (r : Fin e) : w r ^ e = a := by
    simp only [w, mul_pow, hα]
    rw [← pow_mul, mul_comm r.1 e, pow_mul, rootOfUnity_pow_self he.ne', one_pow, one_mul]
  let p : Polynomial ℂ := ∑ k : Fin e, Polynomial.C (c k) * Polynomial.X ^ k.1
  have hp_eval (z : ℂ) : p.eval z = ∑ k : Fin e, c k * z ^ k.1 := by
    rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.coe_evalRingHom]
  have hp_deg : p.natDegree ≤ e - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (c k) k.1).trans (by omega)
  have hVM : Matrix.vandermonde w * circMat e a c =
      Matrix.diagonal (fun r ↦ p.eval (w r)) * Matrix.vandermonde w := by
    ext r j
    rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, hp_eval, Finset.sum_mul]
    refine Finset.sum_bij (fun (i : Fin e) _ ↦
      if h : j.1 ≤ i.1 then ⟨i.1 - j.1, by omega⟩ else ⟨e + i.1 - j.1, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ heq ↦ by
        have hval := congrArg Fin.val heq
        split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega))
      (fun k _ ↦ by
        by_cases hkj : k.1 + j.1 < e
        · refine ⟨⟨k.1 + j.1, hkj⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only [Nat.le_add_left j.1 k.1, ↓reduceDIte]; omega
        · refine ⟨⟨k.1 + j.1 - e, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
          simp only [show ¬ j.1 ≤ k.1 + j.1 - e by omega, ↓reduceDIte]; omega)
      (fun i _ ↦ by
        simp only [Matrix.vandermonde_apply, circMat, Matrix.of_apply]
        split_ifs with hij
        · dsimp only; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij, mul_comm]
        · dsimp only
          calc w r ^ i.1 * (a * c ⟨e + i.1 - j.1, by omega⟩)
              = (w r ^ i.1 * w r ^ e) * c ⟨e + i.1 - j.1, by omega⟩ := by rw [hw_pow r]; ring
            _ = w r ^ ((e + i.1 - j.1) + j.1) * c ⟨e + i.1 - j.1, by omega⟩ := by
                  rw [← pow_add, show i.1 + e = (e + i.1 - j.1) + j.1 by omega]
            _ = c ⟨e + i.1 - j.1, by omega⟩ * w r ^ (e + i.1 - j.1) * w r ^ j.1 := by
                  rw [pow_add]; ring)
  have hdet := congrArg Matrix.det hVM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  have hdet_eq : (circMat e a c).det = ∏ r : Fin e, p.eval (w r) :=
    mul_left_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr (rootOfUnity_pow_mul_injective he hα0))
      (by rw [hdet, mul_comm])
  rw [hdet_eq, resultant_X_pow_sub_C_complex he a α hα p hp_deg]

private lemma circMat_det_eq_resultant {R : Type*} [CommRing R] (φC : ℂ →+* R) {e : ℕ}
    (he : 0 < e) (a : R) (c : Fin e → R) :
    (circMat e a c).det =
      (Polynomial.X ^ e - Polynomial.C a).resultant
        (∑ k : Fin e, Polynomial.C (c k) * Polynomial.X ^ k.1) e (e - 1) := by
  let aU : MvPolynomial (Option (Fin e)) ℂ := X none
  let cU : Fin e → MvPolynomial (Option (Fin e)) ℂ := fun k ↦ X (some k)
  let pU : Polynomial (MvPolynomial (Option (Fin e)) ℂ) :=
    ∑ k : Fin e, Polynomial.C (cU k) * Polynomial.X ^ k.1
  have huniv : (circMat e aU cU).det =
      (Polynomial.X ^ e - Polynomial.C aU).resultant pU e (e - 1) := by
    have hmul0 : ((circMat e aU cU).det -
        (Polynomial.X ^ e - Polynomial.C aU).resultant pU e (e - 1)) * aU = 0 := by
      apply MvPolynomial.funext; intro v
      rw [map_zero, map_mul, map_sub, eval_X]
      by_cases hv0 : v none = 0
      · rw [hv0, mul_zero]
      · have hl : eval v (circMat e aU cU).det =
            (circMat e (v none) (fun k ↦ v (some k))).det := by
          rw [RingHom.map_det, mapMatrix_circMat]; simp only [aU, cU, Function.comp_def, eval_X]
        have hr : eval v ((Polynomial.X ^ e - Polynomial.C aU).resultant pU e (e - 1)) =
            (Polynomial.X ^ e - Polynomial.C (v none)).resultant
              (∑ k : Fin e, Polynomial.C (v (some k)) * Polynomial.X ^ k.1) e (e - 1) := by
          rw [← Polynomial.resultant_map_map (f := Polynomial.X ^ e - Polynomial.C aU) (g := pU)
            (m := e) (n := e - 1) (φ := eval v), Polynomial.map_sub, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.map_C, eval_X]
          congr 1; rw [Polynomial.map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_X]
        rw [hl, hr, circMat_det_complex he (v none) hv0 (fun k ↦ v (some k)), sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right (X_ne_zero none))
  let ψ : MvPolynomial (Option (Fin e)) ℂ →+* R := eval₂Hom φC (Option.elim' a c)
  have hψ := congrArg ψ huniv
  rw [RingHom.map_det, mapMatrix_circMat,
    ← Polynomial.resultant_map_map (f := Polynomial.X ^ e - Polynomial.C aU) (g := pU)
      (m := e) (n := e - 1) (φ := ψ),
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at hψ
  have hψ_p : pU.map ψ = ∑ k : Fin e, Polynomial.C (c k) * Polynomial.X ^ k.1 := by
    rw [Polynomial.map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]; simp [ψ, cU]
  rwa [show ψ aU = a by simp [ψ, aU], show ψ ∘ cU = c by funext k; simp [ψ, cU], hψ_p] at hψ

private lemma algebraNorm_adjoinRoot_X_pow_sub_C {R : Type*} [CommRing R] (φC : ℂ →+* R)
    {e : ℕ} (he : 0 < e) (a : R) (p : Polynomial R) :
    Algebra.norm R (AdjoinRoot.mk (Polynomial.X ^ e - Polynomial.C a) p) =
      (Polynomial.X ^ e - Polynomial.C a).resultant p := by
  nontriviality R
  set f : Polynomial R := Polynomial.X ^ e - Polynomial.C a
  have hf_mon : f.Monic := Polynomial.monic_X_pow_sub_C a he.ne'
  have hf_deg : f.natDegree = e := Polynomial.natDegree_X_pow_sub_C a
  set r : Polynomial R := p %ₘ f
  have hmk_eq : AdjoinRoot.mk f p = AdjoinRoot.mk f r :=
    AdjoinRoot.mk_eq_mk.mpr ⟨p /ₘ f, sub_eq_of_eq_add' (Polynomial.modByMonic_add_div p f).symm⟩
  have hr_deg_lt : r.natDegree < e := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]; exact he
    · have hlt := Polynomial.degree_modByMonic_lt p hf_mon
      rwa [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hf_mon.ne_zero,
        hf_deg, Nat.cast_lt] at hlt
  have hr_sum : r = ∑ k : Fin e, Polynomial.C (r.coeff k.1) * Polynomial.X ^ k.1 := by
    conv_lhs => rw [Polynomial.as_sum_range' r e hr_deg_lt, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
  let b : Module.Basis (Fin e) R (AdjoinRoot f) :=
    (AdjoinRoot.powerBasis' hf_mon).basis.reindex (finCongr hf_deg)
  have hb_apply (k : Fin e) : b k = AdjoinRoot.root f ^ k.1 := by
    simp only [b, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]; rfl
  have hroot_pow : AdjoinRoot.root f ^ e = algebraMap R (AdjoinRoot f) a := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    rw [AdjoinRoot.algebraMap_eq]; exact sub_eq_zero.mp h0
  have hmat : Algebra.leftMulMatrix b (AdjoinRoot.mk f r) =
      circMat e a (fun k ↦ r.coeff k.1) := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hmul : AdjoinRoot.mk f r * b j =
        ∑ l : Fin e, circMat e a (fun k ↦ r.coeff k.1) l j • b l := by
      have hmk_r : AdjoinRoot.mk f r = ∑ k : Fin e, r.coeff k.1 • AdjoinRoot.root f ^ k.1 := by
        nth_rw 1 [hr_sum]; rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, Algebra.smul_def,
            AdjoinRoot.algebraMap_eq]
      rw [hmk_r, hb_apply j, Finset.sum_mul]
      refine Finset.sum_bij (fun (k : Fin e) _ ↦
        if h : k.1 + j.1 < e then ⟨k.1 + j.1, h⟩ else ⟨k.1 + j.1 - e, by omega⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun k₁ _ k₂ _ heq ↦ by
          have hval := congrArg Fin.val heq
          split_ifs at hval <;> simp only at hval <;> exact Fin.ext (by omega))
        (fun l _ ↦ by
          by_cases hij : j.1 ≤ l.1
          · refine ⟨⟨l.1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            simp only [show l.1 - j.1 + j.1 < e by omega, ↓reduceDIte]; omega
          · refine ⟨⟨e + l.1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            simp only [show ¬ (e + l.1 - j.1) + j.1 < e by omega, ↓reduceDIte]; omega)
        (fun k _ ↦ by
          rw [smul_mul_assoc, ← pow_add]
          split_ifs with hlt
          · simp only [circMat, Matrix.of_apply, Nat.le_add_left j.1 k.1, ↓reduceDIte, hb_apply]
            congr 2; omega
          · simp only [circMat, Matrix.of_apply, show ¬ j.1 ≤ k.1 + j.1 - e by omega, ↓reduceDIte,
              hb_apply]
            conv_lhs => rw [show k.1 + j.1 = e + (k.1 + j.1 - e) by omega]
            rw [pow_add, hroot_pow, mul_smul, show e + (k.1 + j.1 - e) - j.1 = k.1 by omega]
            simp only [Algebra.smul_def]; ring)
    rw [hmul, map_sum]; simp [Module.Basis.repr_self, Finsupp.single_apply]
  rw [hmk_eq, Algebra.norm_eq_matrix_det b, hmat, circMat_det_eq_resultant φC he a, ← hr_sum]
  change f.resultant r e (e - 1) = f.resultant p f.natDegree p.natDegree
  rw [← hf_deg, ← resultant_modByMonic_right hf_mon p]
  have hstep := Polynomial.resultant_add_right_deg (f := f) (g := r) (m := f.natDegree)
    (n := r.natDegree) (e - 1 - r.natDegree) le_rfl
  rw [Nat.add_sub_cancel' (show r.natDegree ≤ e - 1 by omega), hf_mon.coeff_natDegree, one_pow,
    one_mul] at hstep
  simpa [hf_deg] using hstep

private def towerVarEquivNeLastAux (m : ℕ) : TowerVar (m + 1) → TowerVar m
  | .t => .t
  | .delta i => if hi : i.1 < m then .delta ⟨i.1, hi⟩ else .t

private def towerVarEquivNeLast (m : ℕ) :
    TowerVar m ≃ {v : TowerVar (m + 1) // v ≠ .delta (Fin.last m)} where
  toFun v := ⟨embTowerVarLe (Nat.le_succ m) v, by
    cases v with
    | t => rw [embTowerVarLe_t]; simp
    | delta i =>
      rw [embTowerVarLe_delta]; exact fun h ↦ Fin.castSucc_ne_last i (TowerVar.delta.inj h)⟩
  invFun w := towerVarEquivNeLastAux m w.1
  left_inv v := by
    cases v with
    | t => dsimp only; rw [embTowerVarLe_t]; rfl
    | delta i =>
      dsimp only; rw [embTowerVarLe_delta]
      simp [towerVarEquivNeLastAux, i.2]
  right_inv w := by
    rcases w with ⟨v, hv⟩; apply Subtype.ext; cases v with
    | t => exact embTowerVarLe_t (Nat.le_succ m)
    | delta i =>
      have hi : i.1 < m := by
        have hne : i ≠ Fin.last m := fun h ↦ hv (congrArg TowerVar.delta h)
        have hval := Fin.val_ne_of_ne hne
        rw [Fin.val_last] at hval; omega
      dsimp only [towerVarEquivNeLastAux]
      simp [hi, embTowerVarLe_delta]

private lemma rename_conjVar_restrict {m : ℕ} (T : RadicalTower (m + 1)) (k : Fin m) (j : ℕ)
    (h : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k.castSucc j (rename (embTowerVarLe (Nat.le_succ m)) h) =
      rename (embTowerVarLe (Nat.le_succ m))
        ((T.restrictTower m (Nat.le_succ m)).conjVar k j h) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [T.conjVar_C, (T.restrictTower m (Nat.le_succ m)).conjVar_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
    cases v with
    | t =>
      rw [rename_X, embTowerVarLe_t, T.conjVar_X_t,
        (T.restrictTower m (Nat.le_succ m)).conjVar_X_t, rename_X, embTowerVarLe_t]
    | delta i =>
      rw [rename_X, embTowerVarLe_delta,
        show (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ m)⟩ : Fin (m + 1)) = i.castSucc from
          Fin.ext rfl]
      by_cases hik : i = k
      · subst hik
        rw [T.conjVar_X_delta_self, (T.restrictTower m (Nat.le_succ m)).conjVar_X_delta_self,
          map_mul, rename_C, rename_X, embTowerVarLe_delta, T.restrictTower_e]; rfl
      · rw [T.conjVar_X_delta_of_ne k.castSucc j ((Fin.castSucc_injective m).ne hik),
          (T.restrictTower m (Nat.le_succ m)).conjVar_X_delta_of_ne k j hik, rename_X,
          embTowerVarLe_delta]; rfl

private lemma rename_remStep_restrict {m : ℕ} (T : RadicalTower (m + 1)) (k : Fin m)
    (h : MvPolynomial (TowerVar m) ℂ) :
    T.remStep k.castSucc (rename (embTowerVarLe (Nat.le_succ m)) h) =
      rename (embTowerVarLe (Nat.le_succ m)) ((T.restrictTower m (Nat.le_succ m)).remStep k h) := by
  refine (T.remStep_eq_iff k.castSucc).mpr ⟨?_, ?_⟩
  · have hdeg := (degreeOf_rename_embTowerVarLe_lt (Nat.le_succ m)
      ((T.restrictTower m (Nat.le_succ m)).remStep k h) k).trans_lt
      ((T.restrictTower m (Nat.le_succ m)).degreeOf_remStep_lt k h)
    rwa [T.restrictTower_e] at hdeg
  · obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      ((T.restrictTower m (Nat.le_succ m)).sub_remStep_mem_span_E k h)
    rw [Ideal.mem_span_singleton]
    refine ⟨rename (embTowerVarLe (Nat.le_succ m)) q, ?_⟩
    rw [← map_sub, hq, map_mul, T.rename_restrictTower_E m (Nat.le_succ m) k]; rfl

private lemma normRem_eq_restrict {m : ℕ} (T : RadicalTower (m + 1))
    (f : MvPolynomial (TowerVar (m + 1)) ℂ) (f' : MvPolynomial (TowerVar m) ℂ)
    (hf' : rename (embTowerVarLe (Nat.le_succ m)) f' =
      T.remStep (Fin.last m) (T.conjProd (Fin.last m) f)) :
    T.normRem f = (T.restrictTower m (Nat.le_succ m)).normRem f' := by
  have hstage : ∀ k (hk : k ≤ m), T.normRemStage k (hk.trans (Nat.le_succ m)) f =
      rename (embTowerVarLe (Nat.le_succ m))
        ((T.restrictTower m (Nat.le_succ m)).normRemStage k hk f') := by
    intro k hk; induction k, hk using descending_stage_induction with
    | hbase =>
      rw [(T.restrictTower m (Nat.le_succ m)).normRemStage_self, hf',
        T.normRemStage_step (Nat.lt_succ_self m), T.normRemStage_self,
        show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from Fin.ext rfl]
    | hstep k hk ih =>
      rw [T.normRemStage_step (Nat.lt_succ_of_lt hk),
        (T.restrictTower m (Nat.le_succ m)).normRemStage_step hk, ih]
      have hcp : T.conjProd (⟨k, hk⟩ : Fin m).castSucc (rename (embTowerVarLe (Nat.le_succ m))
            ((T.restrictTower m (Nat.le_succ m)).normRemStage (k + 1) hk f')) =
          rename (embTowerVarLe (Nat.le_succ m)) ((T.restrictTower m (Nat.le_succ m)).conjProd
            ⟨k, hk⟩ ((T.restrictTower m (Nat.le_succ m)).normRemStage (k + 1) hk f')) := by
        rw [conjProd_def, conjProd_def, T.restrictTower_e, map_prod]
        exact Finset.prod_congr rfl fun j _ ↦ T.rename_conjVar_restrict ⟨k, hk⟩ j _
      rw [show (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).castSucc from rfl,
        hcp, T.rename_remStep_restrict]
  have htoT : ∀ h : MvPolynomial (TowerVar m) ℂ,
      toTPoly (m + 1) (rename (embTowerVarLe (Nat.le_succ m)) h) = toTPoly m h := by
    intro h; induction h using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, map_mul, hp]; congr 1
      cases v with
      | t => rw [rename_X, embTowerVarLe_t, toTPoly_X_t, toTPoly_X_t]
      | delta i => rw [rename_X, embTowerVarLe_delta, toTPoly_X_delta, toTPoly_X_delta]
  rw [normRem_def, normRem_def, hstage 0 (Nat.zero_le m), htoT]

private lemma splitPolyEquiv_rename_emb {m : ℕ} (h : MvPolynomial (TowerVar m) ℂ) :
    splitPolyEquiv (m + 1) (rename (embTowerVarLe (Nat.le_succ m)) h) =
      rename Fin.castSucc (splitPolyEquiv m h) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
    cases v with
    | t => rw [rename_X, embTowerVarLe_t, splitPolyEquiv_X_t, splitPolyEquiv_X_t, rename_C]
    | delta i =>
      rw [rename_X, embTowerVarLe_delta, splitPolyEquiv_X_delta, splitPolyEquiv_X_delta, rename_X]
      rfl

private noncomputable def lastPoly {m : ℕ} (T : RadicalTower (m + 1)) :
    Polynomial (MvPolynomial (Fin m) (Polynomial ℂ) ⧸
      (T.restrictTower m (Nat.le_succ m)).splitIdeal) :=
  Polynomial.X ^ T.e (Fin.last m) -
    Polynomial.C (Ideal.Quotient.mk (T.restrictTower m (Nat.le_succ m)).splitIdeal
      (splitPolyEquiv m (projTowerVar m (T.g (Fin.last m)))))

private lemma rename_proj_last_g {m : ℕ} (T : RadicalTower (m + 1)) :
    rename (embTowerVarLe (Nat.le_succ m)) (projTowerVar m (T.g (Fin.last m))) =
      T.g (Fin.last m) :=
  rename_embTowerVarLe_proj (Nat.le_succ m) fun j hj ↦ by
    rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega)]
    exact T.g_vars (Fin.last m) (Fin.last m) le_rfl

private lemma exists_splitQuotientSuccEquiv {m : ℕ} (T : RadicalTower (m + 1)) :
    ∃ e : (MvPolynomial (Fin (m + 1)) (Polynomial ℂ) ⧸ T.splitIdeal) ≃ₐ[Polynomial ℂ]
        AdjoinRoot (lastPoly T),
      (∀ i : Fin m, e (Ideal.Quotient.mk T.splitIdeal (X i.castSucc)) =
        algebraMap _ (AdjoinRoot (lastPoly T))
          (Ideal.Quotient.mk (T.restrictTower m (Nat.le_succ m)).splitIdeal (X i))) ∧
      e (Ideal.Quotient.mk T.splitIdeal (X (Fin.last m))) = AdjoinRoot.root (lastPoly T) := by
  let T' := T.restrictTower m (Nat.le_succ m)
  let Qm := MvPolynomial (Fin m) (Polynomial ℂ) ⧸ T'.splitIdeal
  let Qm1 := MvPolynomial (Fin (m + 1)) (Polynomial ℂ) ⧸ T.splitIdeal
  let ELast : Polynomial Qm := lastPoly T
  let A := AdjoinRoot ELast
  let fwdPoly : MvPolynomial (Fin (m + 1)) (Polynomial ℂ) →ₐ[Polynomial ℂ] A :=
    MvPolynomial.aeval fun j : Fin (m + 1) ↦
      if hj : j.1 < m then AdjoinRoot.of ELast (Ideal.Quotient.mk T'.splitIdeal (X ⟨j.1, hj⟩))
      else AdjoinRoot.root ELast
  have hfwd_castSucc (i : Fin m) :
      fwdPoly (X i.castSucc) = algebraMap Qm A (Ideal.Quotient.mk T'.splitIdeal (X i)) := by
    simp [fwdPoly, i.2, A, AdjoinRoot.algebraMap_eq]
  have hfwd_last : fwdPoly (X (Fin.last m)) = AdjoinRoot.root ELast := by simp [fwdPoly]
  have hfwd_rename (q : MvPolynomial (Fin m) (Polynomial ℂ)) :
      fwdPoly (rename Fin.castSucc q) = algebraMap Qm A (Ideal.Quotient.mk T'.splitIdeal q) := by
    induction q using MvPolynomial.induction_on with
    | C p =>
      rw [rename_C]
      change fwdPoly (algebraMap (Polynomial ℂ) _ p) =
        algebraMap Qm A (algebraMap (Polynomial ℂ) Qm p)
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply (Polynomial ℂ) Qm A]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, rename_X, hp, hfwd_castSucc, map_mul, map_mul]
  have hfwd_ker : ∀ a ∈ T.splitIdeal, fwdPoly a = 0 := by
    have hle : T.splitIdeal ≤ RingHom.ker fwdPoly.toRingHom := by
      rw [T.splitIdeal_eq_span, Ideal.span_le]; rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      by_cases hj : j.1 < m
      · let i : Fin m := ⟨j.1, hj⟩
        rw [show j = ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ m)⟩ from Fin.ext rfl, splitE_def,
          ← T.rename_restrictTower_E m (Nat.le_succ m) i, splitPolyEquiv_rename_emb, hfwd_rename,
          ← T'.splitE_def i]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr
          (by rw [T'.splitIdeal_eq_span]; exact Ideal.subset_span ⟨i, rfl⟩), map_zero]
      · rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega), splitE_def, E_def,
          map_sub, map_pow, splitPolyEquiv_X_delta, ← T.rename_proj_last_g,
          splitPolyEquiv_rename_emb, map_sub, map_pow, hfwd_last, hfwd_rename,
          AdjoinRoot.algebraMap_eq]
        have hroot := AdjoinRoot.eval₂_root ELast
        rw [show ELast = Polynomial.X ^ T.e (Fin.last m) -
            Polynomial.C (Ideal.Quotient.mk T'.splitIdeal
              (splitPolyEquiv m (projTowerVar m (T.g (Fin.last m))))) from rfl] at hroot
        rwa [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hroot
    exact fun _ ha ↦ hle ha
  let fwd : Qm1 →ₐ[Polynomial ℂ] A := Ideal.Quotient.liftₐ T.splitIdeal fwdPoly hfwd_ker
  let incPoly : MvPolynomial (Fin m) (Polynomial ℂ) →ₐ[Polynomial ℂ] Qm1 :=
    (Ideal.Quotient.mkₐ (Polynomial ℂ) T.splitIdeal).comp (rename Fin.castSucc)
  have hinc_ker : ∀ a ∈ T'.splitIdeal, incPoly a = 0 := by
    have hle : T'.splitIdeal ≤ RingHom.ker incPoly.toRingHom := by
      rw [T'.splitIdeal_eq_span, Ideal.span_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change Ideal.Quotient.mk T.splitIdeal (rename Fin.castSucc (T'.splitE i)) = 0
      rw [splitE_def, ← splitPolyEquiv_rename_emb, T.rename_restrictTower_E m (Nat.le_succ m) i,
        show (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_succ m)⟩ : Fin (m + 1)) = i.castSucc from
          Fin.ext rfl,
        ← T.splitE_def i.castSucc]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (by rw [T.splitIdeal_eq_span]; exact Ideal.subset_span ⟨i.castSucc, rfl⟩)
    exact fun _ ha ↦ hle ha
  let inc : Qm →ₐ[Polynomial ℂ] Qm1 := Ideal.Quotient.liftₐ T'.splitIdeal incPoly hinc_ker
  have hELast_eval : ELast.eval₂ inc (Ideal.Quotient.mk T.splitIdeal (X (Fin.last m))) = 0 := by
    dsimp only [ELast, lastPoly]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change Ideal.Quotient.mk T.splitIdeal (X (Fin.last m)) ^ T.e (Fin.last m) -
      Ideal.Quotient.mk T.splitIdeal
        (rename Fin.castSucc (splitPolyEquiv m (projTowerVar m (T.g (Fin.last m))))) = 0
    rw [← splitPolyEquiv_rename_emb, T.rename_proj_last_g, ← map_pow, ← map_sub,
      show (X (Fin.last m) : MvPolynomial (Fin (m + 1)) (Polynomial ℂ)) ^ T.e (Fin.last m) -
          splitPolyEquiv (m + 1) (T.g (Fin.last m)) = T.splitE (Fin.last m) by
        rw [splitE_def, E_def, map_sub, map_pow, splitPolyEquiv_X_delta]]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (by rw [T.splitIdeal_eq_span]; exact Ideal.subset_span ⟨Fin.last m, rfl⟩)
  let bwd : A →ₐ[Polynomial ℂ] Qm1 :=
    AdjoinRoot.liftAlgHom ELast inc (Ideal.Quotient.mk T.splitIdeal (X (Fin.last m))) hELast_eval
  refine ⟨AlgEquiv.ofAlgHom fwd bwd ?_ ?_, hfwd_castSucc, hfwd_last⟩
  · apply AdjoinRoot.algHom_ext'
    · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
      change fwd (bwd (AdjoinRoot.of ELast (Ideal.Quotient.mk T'.splitIdeal (X i)))) =
        AdjoinRoot.of ELast (Ideal.Quotient.mk T'.splitIdeal (X i))
      rw [AdjoinRoot.liftAlgHom_of]
      change fwd (Ideal.Quotient.mk T.splitIdeal (rename Fin.castSucc (X i))) = _
      rw [rename_X]; exact (hfwd_castSucc i).trans (by rw [AdjoinRoot.algebraMap_eq])
    · change fwd (bwd (AdjoinRoot.root ELast)) = AdjoinRoot.root ELast
      rw [AdjoinRoot.liftAlgHom_root]; exact hfwd_last
  · apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro j
    by_cases hj : j.1 < m
    · let i : Fin m := ⟨j.1, hj⟩; rw [show j = i.castSucc from Fin.ext rfl]
      change bwd (fwdPoly (X i.castSucc)) = Ideal.Quotient.mk T.splitIdeal (X i.castSucc)
      rw [hfwd_castSucc, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
      change Ideal.Quotient.mk T.splitIdeal (rename Fin.castSucc (X i)) = _
      rw [rename_X]
    · rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega)]
      change bwd (fwdPoly (X (Fin.last m))) = Ideal.Quotient.mk T.splitIdeal (X (Fin.last m))
      rw [hfwd_last, AdjoinRoot.liftAlgHom_root]

private lemma algebraNorm_quotient_succ {m : ℕ} (T : RadicalTower (m + 1))
    (f : MvPolynomial (TowerVar (m + 1)) ℂ)
    (ih : ∀ (T' : RadicalTower m) (g : MvPolynomial (TowerVar m) ℂ),
      Algebra.norm (Polynomial ℂ) (Ideal.Quotient.mk T'.splitIdeal (splitPolyEquiv m g)) =
        T'.normRem g) :
    Algebra.norm (Polynomial ℂ) (Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv (m + 1) f)) =
      T.normRem f := by
  let T' : RadicalTower m := T.restrictTower m (Nat.le_succ m)
  let Qm := MvPolynomial (Fin m) (Polynomial ℂ) ⧸ T'.splitIdeal
  let Qm1 := MvPolynomial (Fin (m + 1)) (Polynomial ℂ) ⧸ T.splitIdeal
  have _ : Nontrivial (MvPolynomial (TowerVar m) ℂ ⧸ T'.ideal) :=
    T'.quotient_mk_liftTPoly_injective.nontrivial
  have _ : Nontrivial Qm := T'.splitQuotientEquiv.injective.nontrivial
  let aLast : Qm := Ideal.Quotient.mk T'.splitIdeal
    (splitPolyEquiv m (projTowerVar m (T.g (Fin.last m))))
  let ELast : Polynomial Qm := lastPoly T
  have hELast_mon : ELast.Monic := Polynomial.monic_X_pow_sub_C aLast (T.e_pos (Fin.last m)).ne'
  let A := AdjoinRoot ELast
  obtain ⟨eQ, he_cast, he_last⟩ := exists_splitQuotientSuccEquiv T
  have he_C (p : Polynomial ℂ) :
      eQ (Ideal.Quotient.mk T.splitIdeal (C p)) =
        algebraMap Qm A (Ideal.Quotient.mk T'.splitIdeal (C p)) := by
    change eQ (algebraMap (Polynomial ℂ) Qm1 p) = algebraMap Qm A (algebraMap (Polynomial ℂ) Qm p)
    rw [eQ.commutes, ← IsScalarTower.algebraMap_apply (Polynomial ℂ) Qm A]
  have _ : Module.Free (Polynomial ℂ) Qm := Module.Free.of_basis T'.splitQuotientBasis
  have _ : Module.Free Qm A := Module.Free.of_basis (AdjoinRoot.powerBasis' hELast_mon).basis
  let ψ : MvPolynomial {v : TowerVar (m + 1) // v ≠ .delta (Fin.last m)} ℂ →+* Qm :=
    (Ideal.Quotient.mk T'.splitIdeal).comp
      ((splitPolyEquiv m).toRingHom.comp (rename (towerVarEquivNeLast m).symm).toRingHom)
  have hfwd_f : eQ (Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv (m + 1) f)) =
      AdjoinRoot.mk ELast ((isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [splitPolyEquiv_C, isolateDeltaEquiv_C, Polynomial.map_C, AdjoinRoot.mk_C,
        ← AdjoinRoot.algebraMap_eq, he_C]; congr 1; simp [ψ]
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, map_mul, map_mul, Polynomial.map_mul, map_mul, hp]; congr 1
      cases v with
      | t =>
        rw [splitPolyEquiv_X_t,
          isolateDeltaEquiv_X_of_ne (Fin.last m) (show (TowerVar.t : TowerVar (m + 1)) ≠
            .delta (Fin.last m) by simp),
          Polynomial.map_C, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, he_C]
        congr 1; simp [ψ, towerVarEquivNeLast, towerVarEquivNeLastAux]
      | delta j =>
        by_cases hj : j.1 < m
        · let i : Fin m := ⟨j.1, hj⟩
          have hne : (TowerVar.delta i.castSucc : TowerVar (m + 1)) ≠ .delta (Fin.last m) :=
            fun h ↦ Fin.castSucc_ne_last i (TowerVar.delta.inj h)
          rw [show j = i.castSucc from Fin.ext rfl, splitPolyEquiv_X_delta, he_cast,
            isolateDeltaEquiv_X_of_ne (Fin.last m) hne, Polynomial.map_C, AdjoinRoot.mk_C,
            ← AdjoinRoot.algebraMap_eq]
          congr 1
          have hinv : (towerVarEquivNeLast m).symm ⟨TowerVar.delta i.castSucc, hne⟩ = .delta i :=
            (towerVarEquivNeLast m).symm_apply_eq.mpr
              (Subtype.ext (embTowerVarLe_delta (Nat.le_succ m) i).symm)
          change Ideal.Quotient.mk T'.splitIdeal (X i) =
            Ideal.Quotient.mk T'.splitIdeal (splitPolyEquiv m ((rename (towerVarEquivNeLast m).symm)
              (X ⟨TowerVar.delta i.castSucc, hne⟩)))
          rw [rename_X, hinv, splitPolyEquiv_X_delta]
        · rw [show j = Fin.last m from Fin.ext (by rw [Fin.val_last]; omega),
            splitPolyEquiv_X_delta, he_last, isolateDeltaEquiv_X_delta_self, Polynomial.map_X,
            AdjoinRoot.mk_X]
  have hcomp : (embTowerVarLe (Nat.le_succ m) : TowerVar m → TowerVar (m + 1)) ∘
      (towerVarEquivNeLast m).symm = Subtype.val :=
    funext fun w ↦ congrArg Subtype.val ((towerVarEquivNeLast m).apply_symm_apply w)
  have hE_map : (isolateDeltaEquiv (m + 1) (Fin.last m) (T.E (Fin.last m))).map ψ = ELast := by
    rw [T.isolateDeltaEquiv_E (Fin.last m), Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]; congr 2
    change Ideal.Quotient.mk T'.splitIdeal (splitPolyEquiv m (rename (towerVarEquivNeLast m).symm
      ((isolateDeltaEquiv (m + 1) (Fin.last m) (T.g (Fin.last m))).coeff 0))) = aLast
    congr 2; apply rename_injective _ (embTowerVarLe (Nat.le_succ m)).injective
    rw [T.rename_proj_last_g, rename_rename, hcomp, ← isolateDeltaEquiv_symm_C (Fin.last m),
      ← isolateDeltaEquiv_eq_C_of_degreeOf_eq_zero (Fin.last m)
        (T.g_vars (Fin.last m) (Fin.last m) le_rfl), AlgEquiv.symm_apply_apply]
  let fRes := (isolateDeltaEquiv (m + 1) (Fin.last m) (T.E (Fin.last m))).resultant
    (isolateDeltaEquiv (m + 1) (Fin.last m) f)
  let f' : MvPolynomial (TowerVar m) ℂ := rename (towerVarEquivNeLast m).symm fRes
  have hf'_rename : rename (embTowerVarLe (Nat.le_succ m)) f' =
      T.remStep (Fin.last m) (T.conjProd (Fin.last m) f) := by
    rw [T.remStep_conjProd_eq_resultant (Fin.last m) f]; simp only [f', fRes, rename_rename, hcomp]
  have hnorm_Qm :
      Algebra.norm Qm (eQ (Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv (m + 1) f))) =
        Ideal.Quotient.mk T'.splitIdeal (splitPolyEquiv m f') := by
    rw [hfwd_f]
    change Algebra.norm Qm (AdjoinRoot.mk (Polynomial.X ^ T.e (Fin.last m) - Polynomial.C aLast)
        ((isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ)) = _
    rw [algebraNorm_adjoinRoot_X_pow_sub_C
      ((algebraMap (Polynomial ℂ) Qm).comp Polynomial.C) (T.e_pos (Fin.last m)) aLast]
    change ELast.resultant ((isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ)
        ELast.natDegree ((isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ).natDegree = ψ fRes
    rw [show ψ fRes = ELast.resultant ((isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ)
        (isolateDeltaEquiv (m + 1) (Fin.last m) (T.E (Fin.last m))).natDegree
        (isolateDeltaEquiv (m + 1) (Fin.last m) f).natDegree by
      rw [← hE_map, Polynomial.resultant_map_map (φ := ψ)],
      T.natDegree_isolateDeltaEquiv_E (Fin.last m)]
    have hELast_deg : ELast.natDegree = T.e (Fin.last m) := Polynomial.natDegree_X_pow_sub_C aLast
    have hadd := Polynomial.resultant_add_right_deg (f := ELast)
      (g := (isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ) (m := ELast.natDegree)
      (n := ((isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ).natDegree)
      ((isolateDeltaEquiv (m + 1) (Fin.last m) f).natDegree -
        ((isolateDeltaEquiv (m + 1) (Fin.last m) f).map ψ).natDegree) le_rfl
    rw [Nat.add_sub_cancel' Polynomial.natDegree_map_le, hELast_mon.coeff_natDegree, one_pow,
      one_mul, hELast_deg] at hadd
    rw [hELast_deg]; exact hadd.symm
  rw [← Algebra.norm_eq_of_algEquiv eQ, ← Algebra.norm_norm (S := Qm), hnorm_Qm, ih T' f',
    ← T.normRem_eq_restrict f f' hf'_rename]

/-- **Remark `\label{rem:R(f)}` (item 3, algebra norm)**: the normalized remainder `T.normRem f`
equals the `ℂ[t]`-algebra norm of `[f]` in the finite free `ℂ[t]`-algebra
`(ℂ[t])[Δ] ⧸ T.splitIdeal`. -/
theorem algebraNorm_quotient_eq_normRem {m : ℕ} (T : RadicalTower m)
    (f : MvPolynomial (TowerVar m) ℂ) :
    Algebra.norm (Polynomial ℂ) (Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv m f)) =
      T.normRem f := by
  induction m with
  | zero =>
    have hbot : T.splitIdeal = ⊥ := by
      rw [T.splitIdeal_eq_span, Set.range_eq_empty_iff.mpr inferInstance, Ideal.span_empty]
    let fwd0 : (MvPolynomial (Fin 0) (Polynomial ℂ) ⧸ T.splitIdeal) →ₐ[Polynomial ℂ]
        Polynomial ℂ :=
      Ideal.Quotient.liftₐ T.splitIdeal (MvPolynomial.isEmptyAlgEquiv (Polynomial ℂ) (Fin 0))
        fun a ha ↦ by rw [hbot, Ideal.mem_bot] at ha; rw [ha, map_zero]
    let e : (MvPolynomial (Fin 0) (Polynomial ℂ) ⧸ T.splitIdeal) ≃ₐ[Polynomial ℂ] Polynomial ℂ :=
      AlgEquiv.ofAlgHom fwd0 (Algebra.ofId (Polynomial ℂ) _)
        (AlgHom.ext fun p ↦ by simp [fwd0])
        (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ Fin.elim0 i))
    have he_apply (p : MvPolynomial (TowerVar 0) ℂ) :
        e (Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv 0 p)) = toTPoly 0 p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [e, fwd0]
      | add p q hp hq => simp [hp, hq]
      | mul_X p v hp =>
        cases v with
        | t => rw [map_mul, map_mul, map_mul, map_mul, hp]; simp [e, fwd0]
        | delta i => exact Fin.elim0 i
    rw [← Algebra.norm_eq_of_algEquiv e, he_apply, Algebra.norm_self, MonoidHom.id_apply,
      normRem_def, T.normRemStage_self]
  | succ m ih => exact algebraNorm_quotient_succ T f ih

private lemma finite_standardMonomials_splitIdeal {m : ℕ} (T : RadicalTower m) :
    Finite ((deltaLex m).standardMonomials T.splitIdeal) := by
  have hd (d : (deltaLex m).standardMonomials T.splitIdeal) (i : Fin m) : d.1 i < T.e i :=
    ((Set.ext_iff.mp T.standardMonomials_splitIdeal_eq d.1).mp d.2) i
  refine Finite.of_injective (f := fun d i ↦ (⟨d.1 i, hd d i⟩ : Fin (T.e i))) ?_
  intro _ _ h; ext i; exact congrArg Fin.val (congrFun h i)

/-- Canonical `ℂ(t)`-algebra structure on `FractionRing (ℂ[t, Δ] ⧸ T.ideal)` when `T.ideal` is
prime, extending `p ↦ [liftTPoly m p]`. -/
@[instance_reducible]
noncomputable def fractionRingAlgebra {m : ℕ} (T : RadicalTower m) [T.ideal.IsPrime] :
    Algebra (RatFunc ℂ) (FractionRing (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal)) := by
  let R := MvPolynomial (TowerVar m) ℂ ⧸ T.ideal
  let g : Polynomial ℂ →+* FractionRing R :=
    (algebraMap R (FractionRing R)).comp ((Ideal.Quotient.mk T.ideal).comp (liftTPoly m).toRingHom)
  exact (IsFractionRing.lift (K := RatFunc ℂ) (g := g)
    ((IsFractionRing.injective R _).comp T.quotient_mk_liftTPoly_injective)).toAlgebra

theorem fractionRingAlgebra_algebraMap {m : ℕ} (T : RadicalTower m) [T.ideal.IsPrime]
    (p : Polynomial ℂ) :
    let _ : Algebra (RatFunc ℂ) (FractionRing (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal)) :=
      T.fractionRingAlgebra
    algebraMap (RatFunc ℂ) (FractionRing (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal))
        (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal) _
        (Ideal.Quotient.mk T.ideal (liftTPoly m p)) := by
  let R := MvPolynomial (TowerVar m) ℂ ⧸ T.ideal
  let g : Polynomial ℂ →+* FractionRing R :=
    (algebraMap R (FractionRing R)).comp ((Ideal.Quotient.mk T.ideal).comp (liftTPoly m).toRingHom)
  exact IsFractionRing.lift_algebraMap (K := RatFunc ℂ) (g := g)
    ((IsFractionRing.injective R _).comp T.quotient_mk_liftTPoly_injective) p

/-- **Remark `\label{rem:R(f)}` (item 3, field norm power)**: when `T.ideal` is prime, in the
function field `L = FractionRing (ℂ[t, Δ] ⧸ T.ideal)` over `ℂ(t)`, the image of `T.normRem f`
equals `N_{ℂ(t)(α)/ℂ(t)}(α)^{[L : ℂ(t)(α)]}` where `α` is the class of `f` in `L`. -/
theorem algebraMap_normRem_eq_fieldNorm_pow {m : ℕ} (T : RadicalTower m) [T.ideal.IsPrime]
    (f : MvPolynomial (TowerVar m) ℂ) :
    let _ : Algebra (RatFunc ℂ) (FractionRing (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal)) :=
      T.fractionRingAlgebra
    let L := FractionRing (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal)
    let α : L := algebraMap (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal) L (Ideal.Quotient.mk T.ideal f)
    let Kα := IntermediateField.adjoin (RatFunc ℂ) ({α} : Set L)
    algebraMap (Polynomial ℂ) (RatFunc ℂ) (T.normRem f) =
      (Algebra.norm (RatFunc ℂ) (⟨α, IntermediateField.mem_adjoin_simple_self _ _⟩ : Kα)) ^
        Module.finrank Kα L := by
  let _ : Algebra (RatFunc ℂ) (FractionRing (MvPolynomial (TowerVar m) ℂ ⧸ T.ideal)) :=
    T.fractionRingAlgebra
  let R := MvPolynomial (TowerVar m) ℂ ⧸ T.ideal
  let L := FractionRing R
  let Q := MvPolynomial (Fin m) (Polynomial ℂ) ⧸ T.splitIdeal
  have _ : T.splitIdeal.IsPrime := by
    rw [T.splitIdeal_def]
    exact Ideal.map_isPrime_of_equiv (splitPolyEquiv m).toRingEquiv
  let LQ := FractionRing Q
  have _ := T.finite_standardMonomials_splitIdeal
  have _ : Module.Free (Polynomial ℂ) Q := Module.Free.of_basis T.splitQuotientBasis
  have _ : Module.Finite (Polynomial ℂ) Q := Module.Finite.of_basis T.splitQuotientBasis
  have hQ_inj : Function.Injective (algebraMap (Polynomial ℂ) Q) := by
    rw [injective_iff_map_eq_zero]; intro p hp
    have hmem : (C p : MvPolynomial (Fin m) (Polynomial ℂ)) ∈ T.splitIdeal :=
      Ideal.Quotient.eq_zero_iff_mem.mp hp
    rw [← splitPolyEquiv_liftTPoly m p, T.splitIdeal_def] at hmem
    obtain ⟨y, hy, hyf⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (splitPolyEquiv m).surjective).mp hmem
    exact T.quotient_mk_liftTPoly_injective
      (by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr ((splitPolyEquiv m).injective hyf ▸ hy))
  have hLQ_inj : Function.Injective (algebraMap (Polynomial ℂ) LQ) := by
    intro p₁ p₂ hp
    rw [IsScalarTower.algebraMap_apply (Polynomial ℂ) Q LQ,
      IsScalarTower.algebraMap_apply (Polynomial ℂ) Q LQ] at hp
    exact hQ_inj (IsFractionRing.injective Q LQ hp)
  let _ : Algebra (RatFunc ℂ) LQ := (IsFractionRing.lift (K := RatFunc ℂ) hLQ_inj).toAlgebra
  have _ : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) LQ :=
    IsScalarTower.of_algebraMap_eq fun p ↦
      (IsFractionRing.lift_algebraMap (K := RatFunc ℂ) hLQ_inj p).symm
  have _ : IsLocalization (Algebra.algebraMapSubmonoid Q (Polynomial ℂ)⁰) LQ :=
    (IsFractionRing.isLocalization_algebraMapSubmonoid_iff (Polynomial ℂ) LQ).mpr inferInstance
  have hnorm_LQ : Algebra.norm (RatFunc ℂ) (algebraMap Q LQ (Ideal.Quotient.mk T.splitIdeal
      (splitPolyEquiv m f))) = algebraMap (Polynomial ℂ) (RatFunc ℂ) (T.normRem f) := by
    rw [← T.algebraNorm_quotient_eq_normRem f,
      Algebra.norm_localization (Polynomial ℂ) (Polynomial ℂ)⁰]
  let eRing : L ≃+* LQ := IsFractionRing.ringEquivOfRingEquiv T.splitQuotientEquiv
  have heAlg_comm (r : RatFunc ℂ) :
      eRing (algebraMap (RatFunc ℂ) L r) = algebraMap (RatFunc ℂ) LQ r := by
    have hcomp :
        (eRing.toRingHom.comp (algebraMap (RatFunc ℂ) L)).comp
            (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
          (algebraMap (RatFunc ℂ) LQ).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) := by
      refine RingHom.ext fun p ↦ ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      rw [T.fractionRingAlgebra_algebraMap p]
      change IsFractionRing.ringEquivOfRingEquiv T.splitQuotientEquiv
        (algebraMap R L (Ideal.Quotient.mk T.ideal (liftTPoly m p))) =
        IsFractionRing.lift (K := RatFunc ℂ) hLQ_inj (algebraMap (Polynomial ℂ) (RatFunc ℂ) p)
      rw [IsFractionRing.lift_algebraMap (K := RatFunc ℂ) hLQ_inj p,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap,
        IsScalarTower.algebraMap_apply (Polynomial ℂ) Q LQ]
      change algebraMap Q LQ (T.splitQuotientEquiv (Ideal.Quotient.mk T.ideal (liftTPoly m p))) =
        algebraMap Q LQ (Ideal.Quotient.mk T.splitIdeal (C p))
      congr 1; rw [T.splitQuotientEquiv_mk, splitPolyEquiv_liftTPoly]
    exact RingHom.congr_fun (IsLocalization.ringHom_ext (Polynomial ℂ)⁰ hcomp) r
  let eL : L ≃ₐ[RatFunc ℂ] LQ := { eRing with commutes' := heAlg_comm }
  let α : L := algebraMap R L (Ideal.Quotient.mk T.ideal f)
  have heL_α : eL α = algebraMap Q LQ (Ideal.Quotient.mk T.splitIdeal (splitPolyEquiv m f)) := by
    change IsFractionRing.ringEquivOfRingEquiv T.splitQuotientEquiv
      (algebraMap R L (Ideal.Quotient.mk T.ideal f)) = _
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, T.splitQuotientEquiv_mk]
  rw [← hnorm_LQ, ← heL_α, Algebra.norm_eq_of_algEquiv eL]
  exact Algebra.norm_eq_norm_adjoin (RatFunc ℂ) α

end AlgebraNorm


end RadicalTower

end

end Papers.arxiv_2303_00368
