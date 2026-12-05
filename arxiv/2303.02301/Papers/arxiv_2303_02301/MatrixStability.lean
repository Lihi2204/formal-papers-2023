module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Papers.arxiv_2303_02301.WeakStability

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Corollary 8: Closure of Computable Weak Stability under Matrix Algebras

This module formalizes `matrixFiniteCEPresentation`, `equivMatrix`, and Corollary 8
(`\\label{macws}`, `main.tex:441–458`) of Fox, Goldbring, and Hart (`arXiv:2303.02301`).
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology Matrix PaperLib PaperLib.CStarAlgebra

section MatrixCorollary8

/-- Relations list for `M_{r + 1}(A†)` (`main.tex:451`). -/
def matrixSuccRelsList (r : ℕ) {l m : ℕ} (P : FiniteCEPresentation l m) :
    List (RatStarPoly (Fin (l + (r + 1) * (r + 1)))) :=
  let xIdx (k : Fin l) : Fin (l + (r + 1) * (r + 1)) := ⟨k.val, by omega⟩
  let eIdx (s t : Fin (r + 1)) : Fin (l + (r + 1) * (r + 1)) :=
    ⟨l + s.val * (r + 1) + t.val, by
      have hs := s.isLt; have ht := t.isLt; nlinarith⟩
  let ve (s t : Fin (r + 1)) := RatStarPoly.var (eIdx s t)
  -- `e_{st} e_{uw} = δ_{tu} e_{sw}`, `e_{st}* = e_{ts}`, `∑_s e_{ss} = 1`:
  ((List.finRange (r + 1)).flatMap fun s ↦
    (List.finRange (r + 1)).flatMap fun t ↦
      (RatStarPoly.sub (RatStarPoly.starVar (eIdx s t)) (ve t s)) ::
        ((List.finRange (r + 1)).flatMap fun u ↦
          (List.finRange (r + 1)).map fun w ↦
            RatStarPoly.sub (RatStarPoly.mul (ve s t) (ve u w))
              (if t = u then ve s w else RatStarPoly.zero _))) ++
  [RatStarPoly.sub
    ((List.finRange (r + 1)).foldr (fun s acc ↦ RatStarPoly.add (ve s s) acc) [])
    (RatStarPoly.one _)] ++
  ((List.finRange l).flatMap fun k ↦
    let vx := RatStarPoly.var (xIdx k)
    [RatStarPoly.sub (RatStarPoly.mul (ve 0 0) vx) vx,
     RatStarPoly.sub (RatStarPoly.mul vx (ve 0 0)) vx]) ++
  ((List.finRange m).map fun i ↦
    RatStarPoly.relativizeToCorner (ve 0 0) ((P.rels i).mapVars xIdx))

/-- Number of generators of `matrixFiniteCEPresentation d P`. -/
abbrev matrixGenCount (d l : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | r + 1 => l + (r + 1) * (r + 1)

/-- Number of relations of `matrixFiniteCEPresentation d P`. -/
abbrev matrixRelCount (d : ℕ) {l m : ℕ} (P : FiniteCEPresentation l m) : ℕ :=
  match d with
  | 0 => 1
  | r + 1 => (matrixSuccRelsList r P).length

private abbrev MatOf (r : ℕ) (A : Type*) :=
  CStarMatrix (Fin (r + 1)) (Fin (r + 1)) A

/-- Standard finitely c.e. presentation `M_d(A†)` of `d × d` matrices over `P` (`main.tex:441,
451`). -/
def matrixFiniteCEPresentation :
    (d : ℕ) → {l m : ℕ} → (P : FiniteCEPresentation l m) →
      FiniteCEPresentation (matrixGenCount d l) (matrixRelCount d P)
  | 0, _, _, _ =>
    { rels := fun _ ↦ RatStarPoly.one (Fin 1)
      bounds := fun _ ↦ ⟨0, 0⟩ }
  | r + 1, l, _, P =>
    { rels := fun idx ↦ (matrixSuccRelsList r P)[idx]
      bounds := fun idx ↦
        if h : idx.val < l then P.bounds ⟨idx.val, h⟩ else ⟨1, 0⟩ }

private lemma forall_matrixSuccRelsList_iff (r : ℕ) {l m : ℕ} (P : FiniteCEPresentation l m)
    (Q : RatStarPoly (Fin (l + (r + 1) * (r + 1))) → Prop) :
    (∀ idx : Fin (matrixSuccRelsList r P).length, Q ((matrixSuccRelsList r P)[idx])) ↔
      ∀ rel ∈ matrixSuccRelsList r P, Q rel := by
  constructor
  · intro h rel hrel
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrel
    exact h ⟨i, hi⟩
  · intro h idx
    exact h _ (List.getElem_mem idx.isLt)

private lemma le_foldr_lipExponent (M : ℕ) (L : List (RatStarPoly ℕ)) (t b : ℕ) :
    b ≤ L.foldr (fun p acc ↦ max (lipExponent M p t) acc) b := by
  induction L with | nil => rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)

private lemma eval_relativizeToCorner_var_mapVars_eq_corner_val
    {ι κ B : Type} [CStarAlgebra B] (p : B) (hp : IsStarProjection p)
    (f : ι → κ) (e : κ) (z : κ → B) (w : ι → Corner p hp)
    (hw : ∀ i, z (f i) = (w i).val) (he : z e = p) (q : RatStarPoly ι) :
    (RatStarPoly.relativizeToCorner (RatStarPoly.var e) (q.mapVars f)).eval z =
      (q.eval w).val := by
  let c : κ → Corner p hp := fun u ↦ Corner.compress p hp (z u)
  have h1 :
      (RatStarPoly.relativizeToCorner (RatStarPoly.var e) (q.mapVars f)).eval z =
      (RatStarPoly.relativizeToCorner (RatStarPoly.var e) (q.mapVars f)).eval
        (fun u ↦ (c u).val) := by
    rw [RatStarPoly.relativizeToCorner_var_mapVars_sum f e q,
      RatStarPoly.eval_mapVars, RatStarPoly.eval_mapVars]
    congr 1; funext s; cases s with
    | inl k => dsimp [c]; rw [Corner.val_compress, hw k, (w k).prop]
    | inr _ =>
      dsimp [c]
      rw [Corner.val_compress, he, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
  have hc_f : c ∘ f = w := by
    funext k; apply Corner.ext; dsimp [c]; rw [Corner.val_compress, hw k, (w k).prop]
  rw [h1, RatStarPoly.eval_relativizeToCorner_eq_corner_val p hp c (RatStarPoly.var e)
    (by
      rw [RatStarPoly.eval_var]
      dsimp [c]
      rw [Corner.val_compress, he, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]),
    RatStarPoly.eval_mapVars, hc_f]

/-- Canonical unital `⋆`-isomorphism `(matrixFiniteCEPresentation d P).Algebra ≃⋆ₐ[ℂ]
CStarMatrix (Fin d) (Fin d) P.Algebra`. -/
noncomputable def equivMatrix :
    (d : ℕ) → {l m : ℕ} → (P : FiniteCEPresentation l m) →
      (matrixFiniteCEPresentation d P).Algebra ≃⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) P.Algebra
  | 0, _, _, P => by
    let M0 := matrixFiniteCEPresentation 0 P
    have h1_0 : (1 : M0.Algebra) = 0 := by
      have h := M0.eval_rels_gen ⟨0, Nat.zero_lt_one⟩
      have hrel0 : M0.rels ⟨0, Nat.zero_lt_one⟩ = RatStarPoly.one (Fin 1) := rfl
      rwa [hrel0, RatStarPoly.eval_one] at h
    have : Subsingleton M0.Algebra := subsingleton_of_zero_eq_one h1_0.symm
    have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) P.Algebra) :=
      ⟨fun A B ↦ CStarMatrix.ext fun i ↦ Fin.elim0 i⟩
    exact
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ Subsingleton.elim _ x
        right_inv := fun y ↦ Subsingleton.elim _ y
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        map_smul' := fun _ _ ↦ Subsingleton.elim _ _
        map_star' := fun _ ↦ Subsingleton.elim _ _ }
  | r + 1, l, m, P => by
    let _ : PartialOrder P.Algebra := CStarAlgebra.spectralOrder P.Algebra
    have _ : StarOrderedRing P.Algebra := CStarAlgebra.spectralOrderedRing P.Algebra
    let MP := matrixFiniteCEPresentation (r + 1) P
    let xIdx (k : Fin l) : Fin (l + (r + 1) * (r + 1)) := ⟨k.val, by omega⟩
    let eIdx (s t : Fin (r + 1)) : Fin (l + (r + 1) * (r + 1)) :=
      ⟨l + s.val * (r + 1) + t.val, by have hs := s.isLt; have ht := t.isLt; nlinarith⟩
    have heIdx_inj : ∀ {s₁ t₁ s₂ t₂ : Fin (r + 1)},
        s₁.val * (r + 1) + t₁.val = s₂.val * (r + 1) + t₂.val → s₁ = s₂ ∧ t₁ = t₂ := by
      intro s₁ t₁ s₂ t₂ heq
      have hdiv : ∀ s t : Fin (r + 1), (s.val * (r + 1) + t.val) / (r + 1) = s.val := fun s t ↦ by
        rw [Nat.mul_comm s.val (r + 1), Nat.mul_add_div (Nat.succ_pos r),
          Nat.div_eq_zero_iff.mpr (Or.inr t.isLt), add_zero]
      have hs_val : s₁.val = s₂.val := by rw [← hdiv s₁ t₁, heq, hdiv s₂ t₂]
      rw [hs_val] at heq
      exact ⟨Fin.ext hs_val, Fin.ext (Nat.add_left_cancel heq)⟩
    let zMat : Fin (l + (r + 1) * (r + 1)) → MatOf r P.Algebra := fun idx ↦
      if h : idx.val < l then
        CStarMatrix.ofMatrix (Matrix.single (0 : Fin (r + 1)) 0 (P.gen ⟨idx.val, h⟩))
      else
        let rem := idx.val - l
        let s : Fin (r + 1) := ⟨rem / (r + 1), Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
        let t : Fin (r + 1) := ⟨rem % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
        CStarMatrix.ofMatrix (Matrix.single s t 1)
    have hzMat_x : ∀ k : Fin l,
        zMat (xIdx k) = CStarMatrix.ofMatrix (Matrix.single 0 0 (P.gen k)) :=
      fun k ↦ by dsimp [zMat, xIdx]; rw [dite_eq_left k.isLt]
    have hzMat_e : ∀ s t : Fin (r + 1),
        zMat (eIdx s t) = CStarMatrix.ofMatrix (Matrix.single s t 1) := by
      intro s t
      dsimp [zMat, eIdx]
      rw [dite_eq_right (by omega)]
      have hrem : l + s.val * (r + 1) + t.val - l = s.val * (r + 1) + t.val := by omega
      have hdiv : (s.val * (r + 1) + t.val) / (r + 1) = s.val := by
        rw [Nat.mul_comm s.val (r + 1), Nat.mul_add_div (Nat.succ_pos r),
          Nat.div_eq_zero_iff.mpr (Or.inr t.isLt), add_zero]
      have hmod : (s.val * (r + 1) + t.val) % (r + 1) = t.val := by
        rw [Nat.mul_comm s.val (r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      congr 2 <;> [exact Fin.ext (by dsimp only; rw [hrem, hdiv]);
        exact Fin.ext (by dsimp only; rw [hrem, hmod])]
    have hsingle_mul : ∀ (s t u w : Fin (r + 1)) (a b : P.Algebra),
        (CStarMatrix.ofMatrix (Matrix.single s t a) : MatOf r P.Algebra) *
          CStarMatrix.ofMatrix (Matrix.single u w b) =
          if t = u then CStarMatrix.ofMatrix (Matrix.single s w (a * b)) else 0 := by
      intro s t u w a b
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [CStarMatrix.mul_apply]
      by_cases htu : t = u
      · subst htu
        rw [ite_eq_left rfl, Finset.sum_eq_single t]
        · by_cases hi : s = i <;> by_cases hj : w = j <;> simp [Matrix.single, hi, hj]
        · intro x _ hxt; simp [Matrix.single, Ne.symm hxt]
        · intro ht; exact absurd (Finset.mem_univ t) ht
      · rw [ite_eq_right htu, CStarMatrix.zero_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases htx : t = x
        · subst htx; simp [Matrix.single, Ne.symm htu]
        · simp [Matrix.single, htx]
    have hsingle_star : ∀ (s t : Fin (r + 1)) (a : P.Algebra),
        star (CStarMatrix.ofMatrix (Matrix.single s t a) : MatOf r P.Algebra) =
          CStarMatrix.ofMatrix (Matrix.single t s (star a)) := by
      intro s t a
      refine CStarMatrix.ext fun i j ↦ ?_
      rw [CStarMatrix.star_apply]
      by_cases hi : t = i <;> by_cases hj : s = j <;> simp [Matrix.single, hi, hj]
    have hsingle_apply : ∀ (u w s t : Fin (r + 1)) (a : P.Algebra),
        (CStarMatrix.ofMatrix (Matrix.single u w a) : MatOf r P.Algebra) s t =
          if u = s ∧ w = t then a else 0 :=
      fun _ _ _ _ _ ↦ rfl
    have hcorner00_eq : ∀ M : MatOf r P.Algebra,
        (CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : P.Algebra)) : MatOf r P.Algebra) * M *
          CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : P.Algebra)) = M →
        M = CStarMatrix.ofMatrix (Matrix.single 0 0 (M 0 0)) := by
      intro M hM
      refine CStarMatrix.ext fun i j ↦ ?_
      conv_lhs => rw [← hM]
      rw [CStarMatrix.mul_apply]
      have hinner : ∀ x : Fin (r + 1),
          ((CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : P.Algebra)) : MatOf r P.Algebra) * M) i x =
            if 0 = i then M 0 x else 0 := by
        intro x
        rw [CStarMatrix.mul_apply]
        by_cases hi : 0 = i
        · subst hi
          rw [ite_eq_left rfl, Finset.sum_eq_single 0]
          · simp [Matrix.single]
          · intro y _ hy0; simp [Matrix.single, Ne.symm hy0]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        · rw [ite_eq_right hi]
          exact Finset.sum_eq_zero fun y _ ↦ by simp [Matrix.single, hi]
      simp_rw [hinner]
      by_cases hi : 0 = i <;> by_cases hj : 0 = j
      · subst hi hj
        rw [Finset.sum_eq_single 0]
        · simp [Matrix.single]
        · intro x _ hx0; simp [Matrix.single, Ne.symm hx0]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans (by simp [Matrix.single, hj])
        simp [Matrix.single, hj]
      · simp [Matrix.single, hi]
      · simp [Matrix.single, hi]
    have hnorm_single_one : ∀ s t : Fin (r + 1),
        ‖(CStarMatrix.ofMatrix (Matrix.single s t (1 : P.Algebra)) : MatOf r P.Algebra)‖ ≤ 1 := by
      intro s t
      let E := (CStarMatrix.ofMatrix (Matrix.single s t (1 : P.Algebra)) : MatOf r P.Algebra)
      have hpi : E * star E * E = E := by
        dsimp [E]
        rw [hsingle_star, star_one, hsingle_mul, ite_eq_left rfl, mul_one,
          hsingle_mul, ite_eq_left rfl, mul_one]
      have hproj : IsStarProjection (star E * E) :=
        ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc E (star E) E, hpi],
         IsSelfAdjoint.star_mul_self E⟩
      have hsq : ‖E‖ ^ 2 ≤ 1 := by
        rw [sq, ← CStarRing.norm_star_mul_self]
        exact norm_isStarProjection_le_one_local hproj
      nlinarith [norm_nonneg E]
    have hp00_proj : IsStarProjection
        (CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : P.Algebra)) : MatOf r P.Algebra) :=
      ⟨by rw [IsIdempotentElem, hsingle_mul, ite_eq_left rfl, mul_one],
       by rw [IsSelfAdjoint, hsingle_star, star_one]⟩
    let corner00Equiv :
        Corner (CStarMatrix.ofMatrix (Matrix.single 0 0 (1 : P.Algebra)) : MatOf r P.Algebra)
          hp00_proj ≃⋆ₐ[ℂ] P.Algebra :=
      { toFun := fun x ↦ x.val 0 0
        invFun := fun a ↦
          ⟨CStarMatrix.ofMatrix (Matrix.single 0 0 a), by
            rw [hsingle_mul, ite_eq_left rfl, one_mul, hsingle_mul, ite_eq_left rfl, mul_one]⟩
        left_inv := fun x ↦ Corner.ext (hcorner00_eq x.val x.prop).symm
        right_inv := fun a ↦ by simp [Matrix.single]
        map_mul' := fun x y ↦ by
          rw [Corner.val_mul]
          conv_lhs =>
            rw [hcorner00_eq x.val x.prop, hcorner00_eq y.val y.prop,
              hsingle_mul, ite_eq_left rfl]
          simp [Matrix.single]
        map_add' := fun x y ↦ by
          rw [Corner.val_add, CStarMatrix.add_apply]
        map_smul' := fun c x ↦ by
          rw [Corner.val_smul, CStarMatrix.smul_apply]
        map_star' := fun x ↦ by
          rw [Corner.val_star, CStarMatrix.star_apply] }
    have hsum_fold : ∀ {B : Type} [CStarAlgebra B]
        (w : Fin (l + (r + 1) * (r + 1)) → B),
        (((List.finRange (r + 1)).foldr
          (fun s acc ↦ RatStarPoly.add (RatStarPoly.var (eIdx s s)) acc) []).eval w) =
          ∑ s : Fin (r + 1), w (eIdx s s) := by
      intro B _ w
      rw [Fin.sum_univ_def]
      generalize List.finRange (r + 1) = L
      induction L with
      | nil => simp
      | cons s tl ih =>
        rw [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_var, ih, List.map_cons,
          List.sum_cons]
    let toMat : MP.Algebra →⋆ₐ[ℂ] MatOf r P.Algebra :=
      MP.lift zMat
        (fun idx ↦ by
          dsimp [zMat, MP, matrixFiniteCEPresentation]
          by_cases h : idx.val < l
          · rw [dite_eq_left h, dite_eq_left h]
            have hnorm_eq : ‖(CStarMatrix.ofMatrix
                (Matrix.single (0 : Fin (r + 1)) 0 (P.gen ⟨idx.val, h⟩)) : MatOf r P.Algebra)‖ =
                ‖P.gen ⟨idx.val, h⟩‖ := by
              change ‖(corner00Equiv.symm (P.gen ⟨idx.val, h⟩)).val‖ = _
              exact StarAlgEquiv.norm_map corner00Equiv.symm _
            rw [hnorm_eq]
            exact P.norm_gen_le _
          · rw [dite_eq_right h, dite_eq_right h]
            simpa using hnorm_single_one _ _)
        (by
          intro idx
          dsimp only [MP, matrixFiniteCEPresentation]
          have hrel : (matrixSuccRelsList r P)[idx] ∈ matrixSuccRelsList r P :=
            List.getElem_mem idx.isLt
          generalize (matrixSuccRelsList r P)[idx] = rel at hrel ⊢
          dsimp [matrixSuccRelsList] at hrel
          rcases List.mem_append.mp hrel with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp h1
                obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hs
                rcases List.mem_cons.mp ht with rfl | htu
                · change (RatStarPoly.sub (RatStarPoly.starVar (eIdx s t))
                    (RatStarPoly.var (eIdx t s))).eval zMat = 0
                  simp [hzMat_e, hsingle_star]
                · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp htu
                  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
                  change (RatStarPoly.sub
                    (RatStarPoly.mul (RatStarPoly.var (eIdx s t)) (RatStarPoly.var (eIdx u w)))
                    (if t = u then RatStarPoly.var (eIdx s w) else RatStarPoly.zero _)).eval
                      zMat = 0
                  by_cases htu_eq : t = u <;> simp [hzMat_e, hsingle_mul, htu_eq]
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                subst h2
                have hfold_eq :
                    (((List.finRange (r + 1)).foldr
                      (fun s acc ↦ RatStarPoly.add (RatStarPoly.var ⟨l + s.val * (r + 1) +
                        s.val, by have hs := s.isLt; nlinarith⟩) acc) []).eval zMat) =
                    ∑ s : Fin (r + 1), zMat (eIdx s s) := hsum_fold zMat
                rw [RatStarPoly.eval_sub, hfold_eq, RatStarPoly.eval_one]
                refine CStarMatrix.ext fun i j ↦ ?_
                rw [CStarMatrix.sub_apply, CStarMatrix.zero_apply]
                have hsum_ij : (∑ s : Fin (r + 1), zMat (eIdx s s)) i j =
                    ∑ s : Fin (r + 1), zMat (eIdx s s) i j := by
                  clear * -
                  induction (Finset.univ : Finset (Fin (r + 1))) using Finset.induction_on with
                  | empty => rfl
                  | insert s S hs ih =>
                    rw [Finset.sum_insert hs, Finset.sum_insert hs, CStarMatrix.add_apply, ih]
                rw [hsum_ij, CStarMatrix.one_apply]
                have hdiag : (∑ s : Fin (r + 1), zMat (eIdx s s) i j) =
                    if i = j then (1 : P.Algebra) else 0 := by
                  refine (Finset.sum_congr rfl fun s _ ↦
                    (congrArg (fun M ↦ M i j) (hzMat_e s s)).trans
                      (hsingle_apply s s i j 1)).trans ?_
                  rw [Finset.sum_eq_single i]
                  · by_cases hij : i = j
                    · rw [ite_eq_left ⟨rfl, hij⟩, ite_eq_left hij]
                    · rw [ite_eq_right (fun ⟨_, h2⟩ ↦ hij h2), ite_eq_right hij]
                  · intro s _ hsi; exact ite_eq_right (fun ⟨h1, _⟩ ↦ hsi h1)
                  · intro hi; exact absurd (Finset.mem_univ i) hi
                rw [hdiag, sub_self]
            · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h3
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl
              · change (RatStarPoly.sub
                  (RatStarPoly.mul (RatStarPoly.var (eIdx 0 0)) (RatStarPoly.var (xIdx k)))
                  (RatStarPoly.var (xIdx k))).eval zMat = 0
                simp [hzMat_e, hzMat_x, hsingle_mul]
              · change (RatStarPoly.sub
                  (RatStarPoly.mul (RatStarPoly.var (xIdx k)) (RatStarPoly.var (eIdx 0 0)))
                  (RatStarPoly.var (xIdx k))).eval zMat = 0
                simp [hzMat_e, hzMat_x, hsingle_mul]
          · rcases List.mem_map.mp h4 with ⟨i, _, rfl⟩
            change (RatStarPoly.relativizeToCorner (RatStarPoly.var (eIdx 0 0))
              ((P.rels i).mapVars xIdx)).eval zMat = 0
            have hhom : (fun k ↦ corner00Equiv.symm (P.gen k)) =
                fun k ↦ corner00Equiv.symm.toStarAlgHom (P.gen k) := rfl
            rw [eval_relativizeToCorner_var_mapVars_eq_corner_val _ hp00_proj xIdx (eIdx 0 0)
              zMat (fun k ↦ corner00Equiv.symm (P.gen k)) hzMat_x (hzMat_e 0 0) (P.rels i),
              hhom, ← RatStarPoly.map_eval corner00Equiv.symm.toStarAlgHom, P.eval_rels_gen i,
              map_zero, Corner.val_zero])
    -- Inverse `fromMat : MatOf r P.Algebra →⋆ₐ[ℂ] MP.Algebra`:
    have hMP_rel : ∀ rel ∈ matrixSuccRelsList r P, rel.eval MP.gen = 0 :=
      (forall_matrixSuccRelsList_iff r P (fun rel ↦ rel.eval MP.gen = 0)).mp
        fun idx ↦ MP.eval_rels_gen idx
    let E (s t : Fin (r + 1)) : MP.Algebra := MP.gen (eIdx s t)
    have hE_star : ∀ s t : Fin (r + 1), star (E s t) = E t s := by
      intro s t
      have h := hMP_rel
        (RatStarPoly.sub (RatStarPoly.starVar (eIdx s t)) (RatStarPoly.var (eIdx t s)))
        (by
          dsimp [matrixSuccRelsList, eIdx]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
              List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_cons_self⟩⟩))))
      rw [RatStarPoly.eval_sub, RatStarPoly.eval_starVar, RatStarPoly.eval_var] at h
      exact sub_eq_zero.mp h
    have hE_mul : ∀ s t u w : Fin (r + 1), E s t * E u w = if t = u then E s w else 0 := by
      intro s t u w
      have h := hMP_rel
        (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (eIdx s t)) (RatStarPoly.var (eIdx u w)))
          (if t = u then RatStarPoly.var (eIdx s w) else RatStarPoly.zero _))
        (by
          dsimp [matrixSuccRelsList, eIdx]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
              List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
                  List.mem_map_of_mem (List.mem_finRange w)⟩)⟩⟩))))
      by_cases htu : t = u
      · rw [ite_eq_left htu, RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
          RatStarPoly.eval_var, RatStarPoly.eval_var] at h
        rw [ite_eq_left htu]
        exact sub_eq_zero.mp h
      · rw [ite_eq_right htu, RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
          RatStarPoly.eval_var, RatStarPoly.eval_zero, sub_zero] at h
        rw [ite_eq_right htu]
        exact h
    have hE_sum : (∑ s : Fin (r + 1), E s s) = 1 := by
      have h := hMP_rel
        (RatStarPoly.sub
          ((List.finRange (r +
            1)).foldr (fun s acc ↦ RatStarPoly.add (RatStarPoly.var (eIdx s s)) acc) [])
          (RatStarPoly.one _))
        (by dsimp [matrixSuccRelsList, eIdx]; simp)
      rw [RatStarPoly.eval_sub, hsum_fold, RatStarPoly.eval_one] at h
      exact sub_eq_zero.mp h
    have hE00_proj : IsStarProjection (E 0 0) :=
      ⟨by rw [IsIdempotentElem]; simpa using hE_mul 0 0 0 0, hE_star 0 0⟩
    have hx_prop : ∀ k : Fin l, E 0 0 * MP.gen (xIdx k) * E 0 0 = MP.gen (xIdx k) := by
      intro k
      have hl := hMP_rel
        (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (eIdx 0 0)) (RatStarPoly.var (xIdx k)))
          (RatStarPoly.var (xIdx k)))
        (by
          dsimp [matrixSuccRelsList, eIdx, xIdx]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩)))
      have hr := hMP_rel
        (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (xIdx k)) (RatStarPoly.var (eIdx 0 0)))
          (RatStarPoly.var (xIdx k)))
        (by
          dsimp [matrixSuccRelsList, eIdx, xIdx]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
              List.mem_cons_of_mem _ List.mem_cons_self⟩)))
      simp only [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var] at hl hr
      rw [sub_eq_zero.mp hl, sub_eq_zero.mp hr]
    let w0 (k : Fin l) : Corner (E 0 0) hE00_proj := ⟨MP.gen (xIdx k), hx_prop k⟩
    let φ0 : P.Algebra →⋆ₐ[ℂ] Corner (E 0 0) hE00_proj :=
      P.lift w0
        (fun k ↦ by
          change ‖MP.gen (xIdx k)‖ ≤ (P.bounds k).toReal
          have hb := MP.norm_gen_le (xIdx k)
          have hbd : MP.bounds (xIdx k) = P.bounds k := by
            dsimp [MP, matrixFiniteCEPresentation, xIdx]
            exact dite_eq_left k.isLt
          rwa [hbd] at hb)
        (fun i ↦ by
          apply Corner.ext
          rw [Corner.val_zero, ← eval_relativizeToCorner_var_mapVars_eq_corner_val (E 0 0)
            hE00_proj xIdx (eIdx 0 0) MP.gen w0 (fun _ ↦ rfl) rfl (P.rels i)]
          exact hMP_rel _ (by
            dsimp [matrixSuccRelsList, eIdx, xIdx]
            exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))))
    let fromMat : MatOf r P.Algebra →⋆ₐ[ℂ] MP.Algebra :=
      { toFun := fun M ↦ ∑ s : Fin (r + 1), ∑ t : Fin (r + 1), E s 0 * (φ0 (M s t)).val * E 0 t
        map_one' := by
          have h1 : ∀ s t : Fin (r + 1),
              E s 0 * (φ0 ((1 : MatOf r P.Algebra) s t)).val * E 0 t =
                if t = s then E s s else 0 := by
            intro s t
            rw [CStarMatrix.one_apply]
            by_cases hst : s = t
            · subst hst; rw [ite_eq_left rfl, ite_eq_left rfl, map_one, Corner.val_one]
              rw [hE_mul s 0 0 0, ite_eq_left rfl, hE_mul s 0 0 s, ite_eq_left rfl]
            · have hts : t ≠ s := Ne.symm hst
              simp [hst, hts]
          simp_rw [h1]
          simp [hE_sum]
        map_mul' := fun A B ↦ by
          have hpair : ∀ (s t u w : Fin (r + 1)) (a b : Corner (E 0 0) hE00_proj),
              (E s 0 * a.val * E 0 t) * (E u 0 * b.val * E 0 w) =
                if t = u then E s 0 * (a.val * b.val) * E 0 w else 0 := by
            intro s t u w a b
            calc
              (E s 0 * a.val * E 0 t) * (E u 0 * b.val * E 0 w)
                  = E s 0 * a.val * (E 0 t * E u 0) * b.val * E 0 w := by simp [mul_assoc]
              _ = if t = u then E s 0 * (a.val * b.val) * E 0 w else 0 := by
                rw [hE_mul 0 t u 0]
                by_cases htu : t = u
                · rw [ite_eq_left htu, ite_eq_left htu]
                  have ha0 : a.val * E 0 0 = a.val := Corner.mul_right a
                  rw [mul_assoc (E s 0) a.val (E 0 0), ha0, mul_assoc (E s 0) a.val b.val]
                · rw [ite_eq_right htu, ite_eq_right htu]; simp
          conv_rhs =>
            rw [Finset.sum_mul]
            arg 2; ext s
            rw [Finset.sum_mul]
            arg 2; ext t
            rw [Finset.mul_sum]
            arg 2; ext u
            rw [Finset.mul_sum]
          simp_rw [hpair]
          have hlhs :
              (∑ s : Fin (r + 1), ∑ w : Fin (r + 1),
                E s 0 * (φ0 ((A * B) s w)).val * E 0 w) =
              ∑ s : Fin (r + 1), ∑ k : Fin (r + 1), ∑ w : Fin (r + 1),
                E s 0 * ((φ0 (A s k)).val * (φ0 (B k w)).val) * E 0 w := by
            have hval_sum : ∀ f : Fin (r + 1) → Corner (E 0 0) hE00_proj,
                (∑ k : Fin (r + 1), f k).val = ∑ k : Fin (r + 1), (f k).val := by
              intro f
              clear * -
              induction (Finset.univ : Finset (Fin (r + 1))) using Finset.induction_on with
              | empty => exact Corner.val_zero
              | insert x S hx ih =>
                rw [Finset.sum_insert hx, Finset.sum_insert hx, Corner.val_add, ih]
            simp_rw [CStarMatrix.mul_apply, map_sum, map_mul, hval_sum, Corner.val_mul,
              Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          rw [hlhs]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          simp
        map_zero' := by
          simp_rw [CStarMatrix.zero_apply, map_zero, Corner.val_zero, mul_zero, zero_mul,
            Finset.sum_const_zero]
        map_add' := fun A B ↦ by
          simp_rw [CStarMatrix.add_apply, map_add, Corner.val_add, mul_add, add_mul,
            Finset.sum_add_distrib]
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          have h1 : ∀ s t : Fin (r + 1),
              E s 0 * (φ0 ((c • (1 : MatOf r P.Algebra)) s t)).val * E 0 t =
                c • (if t = s then E s s else 0) := by
            intro s t
            rw [CStarMatrix.smul_apply, map_smul, Corner.val_smul, CStarMatrix.one_apply]
            by_cases hst : s = t
            · subst hst; rw [ite_eq_left rfl, ite_eq_left rfl, map_one, Corner.val_one]
              rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hE_mul s 0 0 0, ite_eq_left rfl,
                hE_mul s 0 0 s, ite_eq_left rfl]
            · have hts : t ≠ s := Ne.symm hst
              simp [hst, hts]
          simp_rw [h1, ← Finset.smul_sum]
          simp [hE_sum]
        map_star' := fun A ↦ by
          rw [star_sum]
          simp_rw [star_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [CStarMatrix.star_apply, map_star, Corner.val_star, star_mul, star_mul, hE_star,
            hE_star, mul_assoc] }
    have hleft : fromMat.comp toMat = StarAlgHom.id ℂ MP.Algebra := by
      apply UniversalCStarAlgebra.hom_ext
      intro idx
      change fromMat (toMat (MP.gen idx)) = MP.gen idx
      rw [MP.lift_gen]
      dsimp [zMat]
      by_cases h : idx.val < l
      · rw [dite_eq_left h]
        have hidx : idx = xIdx ⟨idx.val, h⟩ := Fin.ext rfl
        dsimp [fromMat]
        have hterm : ∀ s t : Fin (r + 1),
            E s 0 * (φ0 ((CStarMatrix.ofMatrix
              (Matrix.single (0 : Fin (r + 1)) 0 (P.gen ⟨idx.val, h⟩)) :
                MatOf r P.Algebra) s t)).val * E 0 t =
              if s = 0 ∧ t = 0 then MP.gen idx else 0 := by
          intro s t
          rw [hsingle_apply]
          by_cases hst : 0 = s ∧ 0 = t
          · rcases hst with ⟨hs, ht⟩
            subst hs ht
            rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, P.lift_gen]
            change E 0 0 * MP.gen (xIdx ⟨idx.val, h⟩) * E 0 0 = MP.gen idx
            rw [hx_prop, ← hidx]
          · have hne : ¬ (s = 0 ∧ t = 0) := fun ⟨h1, h2⟩ ↦ hst ⟨h1.symm, h2.symm⟩
            rw [ite_eq_right hst, ite_eq_right hne, map_zero, Corner.val_zero, mul_zero, zero_mul]
        refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ hterm s t).trans ?_
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · exact ite_eq_left ⟨rfl, rfl⟩
          · intro t _ ht0; exact ite_eq_right (fun ⟨_, h2⟩ ↦ ht0 h2)
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        · intro s _ hs0; exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right (fun ⟨h1, _⟩ ↦ hs0 h1)
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · rw [dite_eq_right h]
        have hidx_lt : idx.val < l + (r + 1) * (r + 1) := idx.isLt
        let rem := idx.val - l
        let s₀ : Fin (r + 1) := ⟨rem / (r + 1), Nat.div_lt_of_lt_mul (by omega)⟩
        let t₀ : Fin (r + 1) := ⟨rem % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
        have hidx : idx = eIdx s₀ t₀ := by
          ext; dsimp [eIdx, s₀, t₀]
          have hdm : (rem / (r + 1)) * (r + 1) + rem % (r + 1) = rem := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [Nat.add_assoc, hdm]; dsimp [rem]; omega
        dsimp [fromMat]
        have hterm : ∀ s t : Fin (r + 1),
            E s 0 * (φ0 ((CStarMatrix.ofMatrix (Matrix.single s₀ t₀ 1) :
              MatOf r P.Algebra) s t)).val * E 0 t =
              if s = s₀ ∧ t = t₀ then MP.gen idx else 0 := by
          intro s t
          rw [hsingle_apply]
          by_cases hst : s₀ = s ∧ t₀ = t
          · rcases hst with ⟨hs, ht⟩
            subst hs ht
            rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, map_one, Corner.val_one,
              hE_mul s₀ 0 0 0, ite_eq_left rfl, hE_mul s₀ 0 0 t₀, ite_eq_left rfl, hidx]
          · have hne : ¬ (s = s₀ ∧ t = t₀) := fun ⟨h1, h2⟩ ↦ hst ⟨h1.symm, h2.symm⟩
            rw [ite_eq_right hst, ite_eq_right hne, map_zero, Corner.val_zero, mul_zero, zero_mul]
        refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ hterm s t).trans ?_
        rw [Finset.sum_eq_single s₀]
        · rw [Finset.sum_eq_single t₀]
          · exact ite_eq_left ⟨rfl, rfl⟩
          · intro t _ htt; exact ite_eq_right (fun ⟨_, h2⟩ ↦ htt h2)
          · intro ht; exact absurd (Finset.mem_univ t₀) ht
        · intro s _ hss; exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right (fun ⟨h1, _⟩ ↦ hss h1)
        · intro hs; exact absurd (Finset.mem_univ s₀) hs
    have hright : ∀ M : MatOf r P.Algebra, toMat (fromMat M) = M := by
      let c00Hom : Corner (E 0 0) hE00_proj →⋆ₐ[ℂ] P.Algebra :=
        { toFun := fun u ↦ (toMat u.val) 0 0
          map_one' := by
            change (toMat (1 : Corner (E 0 0) hE00_proj).val) 0 0 = 1
            rw [Corner.val_one]; dsimp [E]; rw [MP.lift_gen, hzMat_e]; simp [Matrix.single]
          map_mul' := fun u v ↦ by
            have he00 : toMat (E 0 0) = CStarMatrix.ofMatrix (Matrix.single 0 0 1) :=
              (MP.lift_gen zMat _ _ (eIdx 0 0)).trans (hzMat_e 0 0)
            have hu_eq : toMat u.val =
                CStarMatrix.ofMatrix (Matrix.single 0 0 ((toMat u.val) 0 0)) := by
              apply hcorner00_eq
              have hprop := congrArg toMat u.prop
              rwa [map_mul, map_mul, he00] at hprop
            have hv_eq : toMat v.val =
                CStarMatrix.ofMatrix (Matrix.single 0 0 ((toMat v.val) 0 0)) := by
              apply hcorner00_eq
              have hprop := congrArg toMat v.prop
              rwa [map_mul, map_mul, he00] at hprop
            change (toMat (u * v).val) 0 0 = (toMat u.val) 0 0 * (toMat v.val) 0 0
            rw [Corner.val_mul, map_mul]
            conv_lhs => rw [hu_eq, hv_eq, hsingle_mul, ite_eq_left rfl]
            simp [Matrix.single]
          map_zero' := by
            change (toMat (0 : Corner (E 0 0) hE00_proj).val) 0 0 = 0
            rw [Corner.val_zero, map_zero, CStarMatrix.zero_apply]
          map_add' := fun u v ↦ by
            change (toMat (u + v).val) 0 0 = _
            rw [Corner.val_add, map_add, CStarMatrix.add_apply]
          commutes' := fun c ↦ by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
            change (toMat (c • (1 : Corner (E 0 0) hE00_proj)).val) 0 0 = c • 1
            rw [Corner.val_smul, Corner.val_one, map_smul, CStarMatrix.smul_apply]
            dsimp [E]
            rw [MP.lift_gen, hzMat_e, hsingle_apply, ite_eq_left ⟨rfl, rfl⟩]
          map_star' := fun u ↦ by
            rw [Corner.val_star, map_star, CStarMatrix.star_apply] }
      have hc00_φ0 : c00Hom.comp φ0 = StarAlgHom.id ℂ P.Algebra := by
        apply UniversalCStarAlgebra.hom_ext
        intro k
        change (toMat (φ0 (P.gen k)).val) 0 0 = P.gen k
        rw [P.lift_gen]
        change (toMat (MP.gen (xIdx k))) 0 0 = P.gen k
        rw [MP.lift_gen, hzMat_x]; simp [Matrix.single]
      have hto_φ0 : ∀ a : P.Algebra,
          toMat (φ0 a).val = CStarMatrix.ofMatrix (Matrix.single 0 0 a) := by
        intro a
        have h00 : (toMat (φ0 a).val) 0 0 = a := DFunLike.congr_fun hc00_φ0 a
        have he00 : toMat (E 0 0) = CStarMatrix.ofMatrix (Matrix.single 0 0 1) :=
          (MP.lift_gen zMat _ _ (eIdx 0 0)).trans (hzMat_e 0 0)
        have h1 : toMat (φ0 a).val =
            CStarMatrix.ofMatrix (Matrix.single 0 0 ((toMat (φ0 a).val) 0 0)) := by
          apply hcorner00_eq
          have hprop := congrArg toMat (φ0 a).prop
          rwa [map_mul, map_mul, he00] at hprop
        rwa [h00] at h1
      intro M
      dsimp [fromMat]
      have hto_E : ∀ s t : Fin (r + 1),
          toMat (E s t) = CStarMatrix.ofMatrix (Matrix.single s t 1) :=
        fun s t ↦ (MP.lift_gen zMat _ _ (eIdx s t)).trans (hzMat_e s t)
      have hinner_eq :
          toMat (∑ s : Fin (r + 1), ∑ t : Fin (r + 1), E s 0 * (φ0 (M s t)).val * E 0 t) =
          ∑ s : Fin (r + 1), ∑ t : Fin (r + 1),
            (CStarMatrix.ofMatrix (Matrix.single s t (M s t)) : MatOf r P.Algebra) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ (map_sum toMat _ _).trans
          (Finset.sum_congr rfl fun t _ ↦ ?_)
        rw [map_mul, map_mul, hto_E, hto_E, hto_φ0,
          hsingle_mul, ite_eq_left rfl, one_mul, hsingle_mul, ite_eq_left rfl, mul_one]
      rw [hinner_eq]
      refine CStarMatrix.ext fun i j ↦ ?_
      have hsum2 : ∀ (f : Fin (r + 1) → MatOf r P.Algebra),
          (∑ s : Fin (r + 1), f s) i j = ∑ s : Fin (r + 1), f s i j := by
        intro f
        clear * -
        induction (Finset.univ : Finset (Fin (r + 1))) using Finset.induction_on with
        | empty => rfl
        | insert s S hs ih =>
          rw [Finset.sum_insert hs, Finset.sum_insert hs, CStarMatrix.add_apply, ih]
      rw [hsum2]
      refine (Finset.sum_congr rfl fun s _ ↦ (hsum2 _).trans
        (Finset.sum_congr rfl fun t _ ↦ hsingle_apply s t i j (M s t))).trans ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · exact ite_eq_left ⟨rfl, rfl⟩
        · intro t _ htj; exact ite_eq_right (fun ⟨_, h2⟩ ↦ htj h2)
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro s _ hsi
        exact Finset.sum_eq_zero fun t _ ↦ ite_eq_right (fun ⟨h1, _⟩ ↦ hsi h1)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact
      { toMat with
        invFun := fromMat
        left_inv := fun x ↦ DFunLike.congr_fun hleft x
        right_inv := hright
        map_smul' := map_smul toMat }

/-- **Corollary 8** (`\label{macws}`, `main.tex:441–458`): If `P` is a computably weakly stable
finitely c.e. presentation, then so is `matrixFiniteCEPresentation d P` for every `d : ℕ`. -/
theorem isComputablyWeaklyStable_matrix :
    ∀ (d : ℕ) {l m : ℕ} {P : FiniteCEPresentation l m},
      IsComputablyWeaklyStable P → IsComputablyWeaklyStable (matrixFiniteCEPresentation d P)
  | 0, _, _, P, _ => by
    refine ⟨fun _ ↦ 1, _root_.Computable.const 1, fun n {B} _ z hrels _ ↦ ?_⟩
    dsimp only [matrixGenCount, matrixRelCount, matrixFiniteCEPresentation] at z hrels
    have h1_half : ‖(1 : B)‖ ≤ (1 / 2 : ℝ) := by
      have h := hrels ⟨0, Nat.zero_lt_one⟩
      dsimp at h
      rw [RatStarPoly.eval_one] at h
      norm_num at h
      exact h
    have h1_0 : (1 : B) = 0 := by
      by_contra hne
      have h0 : ‖(1 : B)‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      have hsq : ‖(1 : B)‖ * ‖(1 : B)‖ = ‖(1 : B)‖ := by
        rw [← CStarRing.norm_star_mul_self]; simp
      have h1 : ‖(1 : B)‖ = 1 := mul_left_cancel₀ h0 (hsq.trans (mul_one _).symm)
      linarith
    have : Subsingleton B := subsingleton_of_zero_eq_one h1_0.symm
    refine ⟨{ toFun := fun _ ↦ 0
              map_one' := Subsingleton.elim _ _
              map_mul' := fun _ _ ↦ Subsingleton.elim _ _
              map_zero' := rfl
              map_add' := fun _ _ ↦ Subsingleton.elim _ _
              commutes' := fun _ ↦ Subsingleton.elim _ _
              map_star' := fun _ ↦ Subsingleton.elim _ _ }, fun k ↦ ?_⟩
    rw [Subsingleton.elim (_ - z k) 0, norm_zero]; positivity
  | r + 1, l, m, P, hP => by
    obtain ⟨modP, hcompP, hspecP⟩ := hP
    let MP := matrixFiniteCEPresentation (r + 1) P
    let xIdx (k : Fin l) : Fin (l + (r + 1) * (r + 1)) := ⟨k.val, by omega⟩
    let eIdx (s t : Fin (r + 1)) : Fin (l + (r + 1) * (r + 1)) :=
      ⟨l + s.val * (r + 1) + t.val, by have hs := s.isLt; have ht := t.isLt; nlinarith⟩
    let MMP : ℕ := maxBoundNat MP
    let relNat : List (RatStarPoly ℕ) :=
      (List.finRange m).map fun i ↦
        (RatStarPoly.relativizeToCorner (RatStarPoly.var (eIdx 0 0))
          ((P.rels i).mapVars xIdx)).mapVars Fin.val
    -- `dLip n` controls Lipschitz perturbation of `P.rels` in the `(0, 0)` corner AND `n + 4`:
    let dLip (n : ℕ) : ℕ :=
      let tP := modP (n + 4) + 1
      relNat.foldr (fun p acc ↦ max (lipExponent MMP p tP) acc) (max (n + 4) tP)
    have hcomp_dLip : _root_.Computable dLip := by
      have htP : _root_.Computable (fun n : ℕ ↦ modP (n + 4) + 1) :=
        Primrec.succ.to_comp.comp
          (hcompP.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 4)).to_comp)
      have hbase : _root_.Computable (fun n : ℕ ↦ max (n + 4) (modP (n + 4) + 1)) :=
        Primrec.nat_max.to_comp.comp
          (Primrec.nat_add.comp Primrec.id (Primrec.const 4)).to_comp htP
      exact computable_list_foldr (_root_.Computable.const relNat) hbase
        (_root_.Computable.to₂ <|
          Primrec.nat_max.to_comp.comp
            (computable_lipExponent.comp
              (_root_.Computable.pair
                (_root_.Computable.pair (_root_.Computable.const MMP)
                  (_root_.Computable.fst.comp _root_.Computable.snd))
                (htP.comp _root_.Computable.fst)))
            (_root_.Computable.snd.comp _root_.Computable.snd))
    -- Partial isometry precision `ePI n := dLip n + MMP + 5` (`ε_PI = 2 ^ (-ePI n)`):
    -- Needs projection precision `qProj n := 8 * ePI n + 20` (`2 ^ (-qProj n)` for `lemma_apinpi`),
    -- and diagonal perturbation modulus `modMat n := orthProjExp r (qProj n) + qProj n + 5`!
    let ePI (n : ℕ) : ℕ := dLip n + MMP + 5
    let qProj (n : ℕ) : ℕ := 8 * ePI n + 20
    let modMat (n : ℕ) : ℕ := orthProjExp r (qProj n) + qProj n + 5
    have hcomp_modMat : _root_.Computable modMat := by
      have hePI : _root_.Computable ePI :=
        (Primrec.nat_add.comp Primrec.id (Primrec.const (MMP + 5))).to_comp.comp hcomp_dLip
      have hqP : _root_.Computable qProj :=
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.id)
          (Primrec.const 20)).to_comp.comp hePI
      exact (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp.comp
        (Primrec.nat_add.to_comp.comp ((primrec_orthProjExp r).to_comp.comp hqP) hqP)
    refine ⟨modMat, hcomp_modMat, fun n {B} _ z hrels hbounds ↦ ?_⟩
    dsimp only [matrixGenCount, matrixRelCount] at z hrels hbounds
    have hrels' : ∀ idx : Fin (matrixSuccRelsList r P).length,
        ‖((matrixSuccRelsList r P)[idx]).eval z‖ ≤ (2 : ℝ) ^ (-(modMat n : ℤ)) := hrels
    have hrel_mem : ∀ rel ∈ matrixSuccRelsList r P,
        ‖rel.eval z‖ ≤ (2 : ℝ) ^ (-(modMat n : ℤ)) :=
      (forall_matrixSuccRelsList_iff r P
        (fun rel ↦ ‖rel.eval z‖ ≤ (2 : ℝ) ^ (-(modMat n : ℤ)))).mp hrels'
    let δ : ℝ := (2 : ℝ) ^ (-(modMat n : ℤ))
    have hδ0 : 0 < δ := by positivity
    let f (s t : Fin (r + 1)) : B := z (eIdx s t)
    have hf_le2 : ∀ s t : Fin (r + 1), ‖f s t‖ ≤ 2 := by
      intro s t
      have hb := hbounds (eIdx s t)
      have hbd1 : (MP.bounds (eIdx s t)).toReal = 1 := by
        dsimp [MP, matrixFiniteCEPresentation, eIdx]
        rw [dite_eq_right (by omega)]
        simp
      rw [hbd1] at hb
      have hδ1 : δ ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      linarith
    have hf_star : ∀ s t : Fin (r + 1), ‖star (f s t) - f t s‖ ≤ δ := by
      intro s t
      have h := hrel_mem
        (RatStarPoly.sub (RatStarPoly.starVar (eIdx s t)) (RatStarPoly.var (eIdx t s)))
        (by
          dsimp [matrixSuccRelsList, eIdx]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
              List.mem_flatMap.mpr ⟨t, List.mem_finRange t, List.mem_cons_self⟩⟩))))
      rwa [RatStarPoly.eval_sub, RatStarPoly.eval_starVar, RatStarPoly.eval_var] at h
    have hf_mul : ∀ s t u w : Fin (r + 1),
        ‖f s t * f u w - (if t = u then f s w else 0)‖ ≤ δ := by
      intro s t u w
      have h := hrel_mem
        (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (eIdx s t)) (RatStarPoly.var (eIdx u w)))
          (if t = u then RatStarPoly.var (eIdx s w) else RatStarPoly.zero _))
        (by
          dsimp [matrixSuccRelsList, eIdx]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
              List.mem_flatMap.mpr ⟨t, List.mem_finRange t,
                List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
                  List.mem_map_of_mem (List.mem_finRange w)⟩)⟩⟩))))
      rw [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var, RatStarPoly.eval_var]
        at h
      by_cases htu : t = u
      · rw [ite_eq_left htu, RatStarPoly.eval_var] at h
        rw [ite_eq_left htu]; exact h
      · rw [ite_eq_right htu, RatStarPoly.eval_zero] at h
        rw [ite_eq_right htu]; exact h
    -- Step 1: Perturb diagonal `(f s s)` to pairwise orthogonal star projections `eProjB s`
    -- summing to `1` within `< 2 ^ (-qProj n)`:
    have hδ_le_orth : δ ≤ (2 : ℝ) ^ (-(orthProjExp r (qProj n) : ℤ)) :=
      twoPow_neg_sub_le _ _ (by dsimp [modMat]; omega)
    obtain ⟨eB, heB_proj, heB_orth, heB_sum, heB_dist⟩ :=
      exists_orthogonal_projections_sum_one_near r (qProj n) (fun s ↦ f s s)
        (fun s ↦ hf_le2 s s)
        (fun s ↦ by rw [norm_sub_rev]; exact (hf_star s s).trans hδ_le_orth)
        (fun s ↦ by
          rw [norm_sub_rev, sq]
          have h := hf_mul s s s s
          rw [ite_eq_left rfl] at h
          exact h.trans hδ_le_orth)
        (fun s t hst ↦ by
          have h := hf_mul s s t t
          rw [ite_eq_right hst, sub_zero] at h
          exact h.trans hδ_le_orth)
        (by
          have h := hrel_mem
            (RatStarPoly.sub
              ((List.finRange (r + 1)).foldr
                (fun s acc ↦ RatStarPoly.add (RatStarPoly.var (eIdx s s)) acc) [])
              (RatStarPoly.one _))
            (by dsimp [matrixSuccRelsList, eIdx]; simp)
          have hfold_eq :
              (((List.finRange (r + 1)).foldr
                (fun s acc ↦ RatStarPoly.add (RatStarPoly.var (eIdx s s)) acc) []).eval z) =
              ∑ s : Fin (r + 1), f s s := by
            rw [Fin.sum_univ_def]
            generalize List.finRange (r + 1) = L
            induction L with
            | nil => simp
            | cons s tl ih =>
              rw [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_var, ih,
                List.map_cons, List.sum_cons]
          rw [RatStarPoly.eval_sub, hfold_eq, RatStarPoly.eval_one] at h
          exact h.trans hδ_le_orth)
    -- Step 2: Apply `lemma_apinpi` to `f s 0` (`s : Fin (r + 1)`) with `p₁ = eB 0`, `p₂ = eB s`
    -- (for `s = 0`, we directly take `vB 0 := eB 0`!):
    let εPI : ℝ := (2 : ℝ) ^ (-(ePI n : ℤ))
    have hεPI_0 : 0 < εPI := by positivity
    have hεPI_1 : εPI < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by dsimp [ePI]; omega)
    let δPI : ℝ := 4 * (2 : ℝ) ^ (-(qProj n : ℤ))
    have hδPI_0 : 0 < δPI := by positivity
    have hδPI_lt : δPI < (2 : ℝ) ^ (-16 : ℤ) * εPI ^ 8 := by
      dsimp only [δPI, εPI, qProj]
      have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      rw [h4_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_natCast ((2 : ℝ) ^ (-(ePI n : ℤ))) 8,
        ← _root_.zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_lt_zpow_right₀ (by norm_num) (by push_cast; omega)
    have hδ_le_qProj : δ ≤ (2 : ℝ) ^ (-(qProj n : ℤ)) :=
      twoPow_neg_sub_le _ _ (by dsimp [modMat]; omega)
    have hex_v : ∀ s : Fin (r + 1),
        ∃ v : B, TauCeti.IsPartialIsometry v ∧ ‖f s 0 - v‖ < εPI ∧
          star v * v = eB 0 ∧ v * star v = eB s := by
      intro s
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨eB 0, ?_, ?_, ?_, ?_⟩
        · rw [TauCeti.isPartialIsometry_iff, (heB_proj 0).isSelfAdjoint.star_eq,
            (heB_proj 0).isIdempotentElem.eq, (heB_proj 0).isIdempotentElem.eq]
        · exact (heB_dist 0).trans_le
            (twoPow_neg_sub_le (ePI n) (qProj n) (by dsimp [qProj]; omega))
        · rw [(heB_proj 0).isSelfAdjoint.star_eq, (heB_proj 0).isIdempotentElem.eq]
        · rw [(heB_proj 0).isSelfAdjoint.star_eq, (heB_proj 0).isIdempotentElem.eq]
      · refine lemma_apinpi hεPI_0 hεPI_1 hδPI_0 hδPI_lt (f s 0) (eB 0) (eB s)
          (heB_proj 0) (heB_proj s) ?_ ?_
        · have hsplit : star (f s 0) * f s 0 - eB 0 =
              (star (f s 0) - f 0 s) * f s 0 + (f 0 s * f s 0 - f 0 0) + (f 0 0 - eB 0) := by
            noncomm_ring
          rw [hsplit]
          have ht1 : ‖(star (f s 0) - f 0 s) * f s 0‖ ≤ 2 * δ :=
            (norm_mul_le _ _).trans
              ((mul_le_mul (hf_star s 0) (hf_le2 s 0) (norm_nonneg (f s 0)) hδ0.le).trans
                (by linarith))
          have ht2 : ‖f 0 s * f s 0 - f 0 0‖ ≤ δ := by
            have h := hf_mul 0 s s 0; rwa [ite_eq_left rfl] at h
          have ht3 : ‖f 0 0 - eB 0‖ ≤ (2 : ℝ) ^ (-(qProj n : ℤ)) := (heB_dist 0).le
          have htri := (norm_add_le _ (f 0 0 - eB 0)).trans
            (add_le_add (norm_add_le ((star (f s 0) - f 0 s) * f s 0)
              (f 0 s * f s 0 - f 0 0)) le_rfl)
          dsimp [δPI]
          linarith
        · have hsplit : f s 0 * star (f s 0) - eB s =
              f s 0 * (star (f s 0) - f 0 s) + (f s 0 * f 0 s - f s s) + (f s s - eB s) := by
            noncomm_ring
          rw [hsplit]
          have ht1 : ‖f s 0 * (star (f s 0) - f 0 s)‖ ≤ 2 * δ :=
            (norm_mul_le _ _).trans (mul_le_mul (hf_le2 s 0) (hf_star s 0)
              (norm_nonneg (star (f s 0) - f 0 s)) zero_le_two)
          have ht2 : ‖f s 0 * f 0 s - f s s‖ ≤ δ := by
            have h := hf_mul s 0 0 s; rwa [ite_eq_left rfl] at h
          have ht3 : ‖f s s - eB s‖ ≤ (2 : ℝ) ^ (-(qProj n : ℤ)) := (heB_dist s).le
          have htri := (norm_add_le _ (f s s - eB s)).trans
            (add_le_add (norm_add_le (f s 0 * (star (f s 0) - f 0 s))
              (f s 0 * f 0 s - f s s)) le_rfl)
          dsimp [δPI]
          linarith
    -- Force `vB 0 = eB 0` definitionally so `E_B 0 0 = eB 0`:
    let vB (s : Fin (r + 1)) : B := if s = 0 then eB 0 else (hex_v s).choose
    have hvB_spec : ∀ s : Fin (r + 1),
        TauCeti.IsPartialIsometry (vB s) ∧ ‖f s 0 - vB s‖ < εPI ∧
          star (vB s) * vB s = eB 0 ∧ vB s * star (vB s) = eB s := by
      intro s
      by_cases hs0 : s = 0
      · subst hs0
        dsimp [vB]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [TauCeti.isPartialIsometry_iff, (heB_proj 0).isSelfAdjoint.star_eq,
            (heB_proj 0).isIdempotentElem.eq, (heB_proj 0).isIdempotentElem.eq]
        · exact (heB_dist 0).trans_le
            (twoPow_neg_sub_le (ePI n) (qProj n) (by dsimp [qProj]; omega))
        · rw [(heB_proj 0).isSelfAdjoint.star_eq, (heB_proj 0).isIdempotentElem.eq]
        · rw [(heB_proj 0).isSelfAdjoint.star_eq, (heB_proj 0).isIdempotentElem.eq]
      · dsimp [vB]; rw [ite_eq_right hs0]; exact (hex_v s).choose_spec
    let EB (s t : Fin (r + 1)) : B := vB s * star (vB t)
    have hEB_00 : EB 0 0 = eB 0 := by
      dsimp [EB, vB]; simp [(heB_proj 0).isSelfAdjoint.star_eq, (heB_proj 0).isIdempotentElem.eq]
    have hvB_e0 : ∀ s : Fin (r + 1), vB s * eB 0 = vB s := by
      intro s
      obtain ⟨hpi, -, hinit, -⟩ := hvB_spec s
      rw [← hinit, ← mul_assoc]
      exact TauCeti.isPartialIsometry_iff.mp hpi
    have hvB_es : ∀ s : Fin (r + 1), eB s * vB s = vB s := by
      intro s
      obtain ⟨hpi, -, -, hfin⟩ := hvB_spec s
      rw [← hfin]
      exact TauCeti.isPartialIsometry_iff.mp hpi
    have hstar_vB_mul : ∀ t u : Fin (r + 1),
        star (vB t) * vB u = if t = u then eB 0 else 0 := by
      intro t u
      by_cases htu : t = u
      · subst htu; rw [ite_eq_left rfl]; exact (hvB_spec t).2.2.1
      · rw [ite_eq_right htu]
        have hst : star (vB t) = star (vB t) * eB t := by
          calc
            star (vB t) = star (eB t * vB t) := by rw [hvB_es t]
            _ = star (vB t) * eB t := by rw [star_mul, (heB_proj t).isSelfAdjoint.star_eq]
        rw [hst, ← hvB_es u, mul_assoc, ← mul_assoc (eB t) (eB u), heB_orth t u htu,
          zero_mul, mul_zero]
    have hEB_mul : ∀ s t u w : Fin (r + 1),
        EB s t * EB u w = if t = u then EB s w else 0 := by
      intro s t u w
      dsimp [EB]
      calc
        (vB s * star (vB t)) * (vB u * star (vB w))
            = vB s * (star (vB t) * vB u) * star (vB w) := by simp [mul_assoc]
        _ = if t = u then vB s * star (vB w) else 0 := by
          rw [hstar_vB_mul t u]
          by_cases htu : t = u
          · rw [ite_eq_left htu, ite_eq_left htu, hvB_e0 s]
          · rw [ite_eq_right htu, ite_eq_right htu]; simp
    have hEB_star : ∀ s t : Fin (r + 1), star (EB s t) = EB t s := by
      intro s t; dsimp [EB]; simp
    have hEB_sum : (∑ s : Fin (r + 1), EB s s) = 1 := by
      have hss : ∀ s : Fin (r + 1), EB s s = eB s := fun s ↦ (hvB_spec s).2.2.2
      simp_rw [hss]; exact heB_sum
    have hvB_norm : ∀ s : Fin (r + 1), ‖vB s‖ ≤ 1 := by
      intro s
      have hsq : ‖vB s‖ ^ 2 ≤ 1 := by
        rw [sq, ← CStarRing.norm_star_mul_self, (hvB_spec s).2.2.1]
        exact norm_isStarProjection_le_one_local (heB_proj 0)
      nlinarith [norm_nonneg (vB s)]
    have hEB_dist : ∀ s t : Fin (r + 1), ‖f s t - EB s t‖ ≤ 5 * εPI := by
      intro s t
      dsimp [EB]
      have hsplit : f s t - vB s * star (vB t) =
          (f s t - f s 0 * f 0 t) +
            f s 0 * (f 0 t - star (f t 0)) +
            (f s 0 - vB s) * star (f t 0) +
            vB s * star (f t 0 - vB t) := by
        rw [star_sub]; noncomm_ring
      rw [hsplit]
      have ht3 : ‖(f s 0 - vB s) * star (f t 0)‖ ≤ 2 * εPI := by
        calc
          ‖(f s 0 - vB s) * star (f t 0)‖ ≤ ‖f s 0 - vB s‖ * ‖star (f t 0)‖ := norm_mul_le _ _
          _ ≤ εPI * 2 :=
            mul_le_mul (hvB_spec s).2.1.le (by rw [norm_star]; exact hf_le2 t 0)
              (norm_nonneg _) hεPI_0.le
          _ = 2 * εPI := by ring
      have ht4 : ‖vB s * star (f t 0 - vB t)‖ ≤ εPI := by
        calc
          ‖vB s * star (f t 0 - vB t)‖ ≤ ‖vB s‖ * ‖star (f t 0 - vB t)‖ := norm_mul_le _ _
          _ = ‖vB s‖ * ‖f t 0 - vB t‖ := by rw [norm_star]
          _ ≤ 1 * εPI := mul_le_mul (hvB_norm s) (hvB_spec t).2.1.le (norm_nonneg _) zero_le_one
          _ = εPI := one_mul _
      have htri := (norm_add_le _ (vB s * star (f t 0 - vB t))).trans
        (add_le_add ((norm_add_le _ ((f s 0 - vB s) * star (f t 0))).trans
          (add_le_add (norm_add_le (f s t - f s 0 * f 0 t)
            (f s 0 * (f 0 t - star (f t 0)))) le_rfl)) le_rfl)
      have hδ_quarter : δ ≤ (1 / 4 : ℝ) * εPI := by
        have hle : ePI n + 2 ≤ qProj n := by dsimp [qProj]; omega
        calc
          δ ≤ (2 : ℝ) ^ (-((ePI n + 2 : ℕ) : ℤ)) :=
            hδ_le_qProj.trans (twoPow_neg_sub_le (ePI n + 2) (qProj n) hle)
          _ = (1 / 4 : ℝ) * εPI := by
            dsimp [εPI]
            have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
            rw [h4, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            apply congrArg ((2 : ℝ) ^ ·); omega
      have ht1' : ‖f s t - f s 0 * f 0 t‖ ≤ (1 / 4 : ℝ) * εPI := by
        rw [norm_sub_rev]
        have h := hf_mul s 0 0 t
        rw [ite_eq_left rfl] at h
        exact h.trans hδ_quarter
      have ht2' : ‖f s 0 * (f 0 t - star (f t 0))‖ ≤ (1 / 2 : ℝ) * εPI := by
        calc
          ‖f s 0 * (f 0 t - star (f t 0))‖
              ≤ ‖f s 0‖ * ‖star (f t 0) - f 0 t‖ := by
                rw [norm_sub_rev (star (f t 0)) (f 0 t)]; exact norm_mul_le _ _
          _ ≤ 2 * δ :=
            mul_le_mul (hf_le2 s 0) (hf_star t 0) (norm_nonneg _) zero_le_two
          _ ≤ 2 * ((1 / 4 : ℝ) * εPI) := by linarith
          _ = (1 / 2 : ℝ) * εPI := by ring
      linarith
    -- Step 3: Compress `z (xIdx k)` to `Corner (eB 0) (heB_proj 0)`, apply `P`'s weak stability,
    -- and assemble `φ : MP.Algebra →⋆ₐ[ℂ] B`:
    let w0 (k : Fin l) : Corner (eB 0) (heB_proj 0) :=
      Corner.compress (eB 0) (heB_proj 0) (z (xIdx k))
    let zTilde : Fin (l + (r + 1) * (r + 1)) → B := fun idx ↦
      if h : idx.val < l then (w0 ⟨idx.val, h⟩).val
      else
        let rem := idx.val - l
        let s : Fin (r + 1) := ⟨rem / (r + 1), Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
        let t : Fin (r + 1) := ⟨rem % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
        EB s t
    have hz_MMP : ∀ idx, ‖z idx‖ ≤ (MMP + 1 : ℝ) := fun idx ↦ by
      have h1 : δ ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      exact (hbounds idx).trans
        ((add_le_add le_rfl h1).trans (bounds_add_one_le_maxBoundNat MP idx))
    have hzTilde_MMP : ∀ idx, ‖zTilde idx‖ ≤ (MMP + 1 : ℝ) := fun idx ↦ by
      dsimp [zTilde]
      have hge1 : (1 : ℝ) ≤ (MMP + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) MMP]
      by_cases h : idx.val < l
      · rw [dite_eq_left h]
        have hidx : xIdx ⟨idx.val, h⟩ = idx := Fin.ext rfl
        calc
          ‖eB 0 * z (xIdx ⟨idx.val, h⟩) * eB 0‖
              ≤ ‖eB 0‖ * ‖z idx‖ * ‖eB 0‖ := by
                rw [hidx]
                exact (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * (MMP + 1 : ℝ) * 1 :=
            mul_le_mul
              (mul_le_mul (norm_isStarProjection_le_one_local (heB_proj 0)) (hz_MMP idx)
                (norm_nonneg _) zero_le_one)
              (norm_isStarProjection_le_one_local (heB_proj 0)) (norm_nonneg _) (by positivity)
          _ = (MMP + 1 : ℝ) := by ring
      · rw [dite_eq_right h]
        refine ((norm_mul_le _ _).trans ?_).trans hge1
        rw [norm_star]
        calc
          ‖vB _‖ * ‖vB _‖ ≤ 1 * 1 :=
            mul_le_mul (hvB_norm _) (hvB_norm _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hz_zTilde_diff : ∀ idx, ‖z idx - zTilde idx‖ ≤ (2 : ℝ) ^ (-(dLip n : ℤ)) := by
      intro idx
      have hcoeff_ε : (4 * (MMP + 1 : ℝ) + 6) * εPI ≤ (2 : ℝ) ^ (-(dLip n : ℤ)) := by
        have hpow_M : 4 * (MMP + 1 : ℝ) + 6 ≤ (2 : ℝ) ^ (MMP + 5) := by
          clear * -
          induction MMP with
          | zero => norm_num
          | succ u ihu =>
            push_cast at ihu ⊢
            rw [show u + 1 + 5 = (u + 5) + 1 by omega, pow_succ]
            linarith
        dsimp [εPI, ePI]
        calc
          (4 * (MMP + 1 : ℝ) + 6) * (2 : ℝ) ^ (-((dLip n + MMP + 5 : ℕ) : ℤ))
              ≤ (2 : ℝ) ^ (MMP + 5) * (2 : ℝ) ^ (-((dLip n + MMP + 5 : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_right hpow_M (by positivity)
          _ = (2 : ℝ) ^ (-(dLip n : ℤ)) := by
            rw [← zpow_natCast (2 : ℝ) (MMP + 5), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
      have hMMP_nn : (0 : ℝ) ≤ (MMP : ℝ) := Nat.cast_nonneg MMP
      dsimp [zTilde]
      by_cases h : idx.val < l
      · rw [dite_eq_left h]
        let k : Fin l := ⟨idx.val, h⟩
        have hidx : idx = xIdx k := Fin.ext rfl
        change ‖z idx - eB 0 * z (xIdx k) * eB 0‖ ≤ _
        rw [hidx]
        have hl : ‖f 0 0 * z (xIdx k) - z (xIdx k)‖ ≤ δ := by
          have hrel := hrel_mem
            (RatStarPoly.sub
              (RatStarPoly.mul (RatStarPoly.var (eIdx 0 0)) (RatStarPoly.var (xIdx k)))
              (RatStarPoly.var (xIdx k)))
            (by
              dsimp [matrixSuccRelsList, eIdx, xIdx]
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self⟩)))
          rwa [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
            RatStarPoly.eval_var] at hrel
        have hr : ‖z (xIdx k) * f 0 0 - z (xIdx k)‖ ≤ δ := by
          have hrel := hrel_mem
            (RatStarPoly.sub
              (RatStarPoly.mul (RatStarPoly.var (xIdx k)) (RatStarPoly.var (eIdx 0 0)))
              (RatStarPoly.var (xIdx k)))
            (by
              dsimp [matrixSuccRelsList, eIdx, xIdx]
              exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
                  List.mem_cons_of_mem _ List.mem_cons_self⟩)))
          rwa [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
            RatStarPoly.eval_var] at hrel
        have hsplit : z (xIdx k) - eB 0 * z (xIdx k) * eB 0 =
            (z (xIdx k) - f 0 0 * z (xIdx k)) +
              f 0 0 * (z (xIdx k) - z (xIdx k) * f 0 0) +
              (f 0 0 - eB 0) * z (xIdx k) * f 0 0 +
              eB 0 * z (xIdx k) * (f 0 0 - eB 0) := by noncomm_ring
        rw [hsplit]
        have hδ_le_εPI : δ ≤ εPI :=
          hδ_le_qProj.trans (twoPow_neg_sub_le (ePI n) (qProj n) (by dsimp [qProj]; omega))
        have he0_dist : ‖f 0 0 - eB 0‖ ≤ εPI :=
          (heB_dist 0).le.trans (twoPow_neg_sub_le (ePI n) (qProj n) (by dsimp [qProj]; omega))
        have he0_le : ‖eB 0‖ ≤ 1 := norm_isStarProjection_le_one_local (heB_proj 0)
        have ht1 : ‖z (xIdx k) - f 0 0 * z (xIdx k)‖ ≤ εPI := by
          rw [norm_sub_rev]; exact hl.trans hδ_le_εPI
        have ht2 : ‖f 0 0 * (z (xIdx k) - z (xIdx k) * f 0 0)‖ ≤ 2 * εPI :=
          (norm_mul_le _ _).trans (by
            rw [norm_sub_rev]
            exact mul_le_mul (hf_le2 0 0) (hr.trans hδ_le_εPI) (norm_nonneg _) zero_le_two)
        have ht3 : ‖(f 0 0 - eB 0) * z (xIdx k) * f 0 0‖ ≤ 2 * (MMP + 1 : ℝ) * εPI := by
          calc
            ‖(f 0 0 - eB 0) * z (xIdx k) * f 0 0‖
                ≤ ‖f 0 0 - eB 0‖ * ‖z (xIdx k)‖ * ‖f 0 0‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ εPI * (MMP + 1 : ℝ) * 2 :=
              mul_le_mul
                (mul_le_mul he0_dist (hz_MMP (xIdx k)) (norm_nonneg _) hεPI_0.le)
                (hf_le2 0 0) (norm_nonneg _) (by positivity)
            _ = 2 * (MMP + 1 : ℝ) * εPI := by ring
        have ht4 : ‖eB 0 * z (xIdx k) * (f 0 0 - eB 0)‖ ≤ (MMP + 1 : ℝ) * εPI := by
          calc
            ‖eB 0 * z (xIdx k) * (f 0 0 - eB 0)‖
                ≤ ‖eB 0‖ * ‖z (xIdx k)‖ * ‖f 0 0 - eB 0‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ 1 * (MMP + 1 : ℝ) * εPI :=
              mul_le_mul
                (mul_le_mul he0_le (hz_MMP (xIdx k)) (norm_nonneg _) zero_le_one)
                he0_dist (norm_nonneg _) (by positivity)
            _ = (MMP + 1 : ℝ) * εPI := by ring
        have htri := (norm_add_le _ (eB 0 * z (xIdx k) * (f 0 0 - eB 0))).trans
          (add_le_add ((norm_add_le _ ((f 0 0 - eB 0) * z (xIdx k) * f 0 0)).trans
            (add_le_add (norm_add_le (z (xIdx k) - f 0 0 * z (xIdx k))
              (f 0 0 * (z (xIdx k) - z (xIdx k) * f 0 0))) le_rfl)) le_rfl)
        exact (htri.trans (by nlinarith)).trans hcoeff_ε
      · rw [dite_eq_right h]
        let rem := idx.val - l
        let s : Fin (r + 1) := ⟨rem / (r + 1), Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
        let t : Fin (r + 1) := ⟨rem % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
        have hidx : idx = eIdx s t := by
          ext; dsimp [eIdx, s, t]
          have hdm : (rem / (r + 1)) * (r + 1) + rem % (r + 1) = rem := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          rw [Nat.add_assoc, hdm]; dsimp [rem]; omega
        change ‖z idx - EB s t‖ ≤ _
        rw [hidx]
        exact (hEB_dist s t).trans ((by nlinarith : 5 * εPI ≤ (4 * (MMP + 1 : ℝ) + 6) * εPI).trans
          hcoeff_ε)
    -- Verify `w0` is a `2 ^ (-modP (n + 4))`-representation of `P` in `Corner (eB 0) (heB_proj 0)`:
    have hw0_bounds : ∀ k : Fin l,
        ‖w0 k‖ ≤ (P.bounds k).toReal + (2 : ℝ) ^ (-(modP (n + 4) : ℤ)) := by
      intro k
      change ‖eB 0 * z (xIdx k) * eB 0‖ ≤ _
      have hb := hbounds (xIdx k)
      have hbd_eq : (MP.bounds (xIdx k)).toReal = (P.bounds k).toReal := by
        dsimp [MP, matrixFiniteCEPresentation, xIdx]; rw [ite_eq_left k.isLt]
      rw [hbd_eq] at hb
      have hδ_le : δ ≤ (2 : ℝ) ^ (-(modP (n + 4) : ℤ)) := by
        refine twoPow_neg_sub_le (modP (n + 4)) (modMat n) ?_
        have h1 : modP (n + 4) + 1 ≤ dLip n :=
          (le_max_right _ _).trans (le_foldr_lipExponent MMP _ _ _)
        dsimp [modMat, qProj, ePI]; omega
      calc
        ‖eB 0 * z (xIdx k) * eB 0‖ ≤ ‖eB 0‖ * ‖z (xIdx k)‖ * ‖eB 0‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ((P.bounds k).toReal + δ) * 1 :=
          mul_le_mul
            (mul_le_mul (norm_isStarProjection_le_one_local (heB_proj 0)) hb
              (norm_nonneg _) zero_le_one)
            (norm_isStarProjection_le_one_local (heB_proj 0)) (norm_nonneg _)
              (by have := (P.bounds k).toReal_nonneg; positivity)
        _ ≤ (P.bounds k).toReal + (2 : ℝ) ^ (-(modP (n + 4) : ℤ)) := by linarith
    have hw0_rels : ∀ i : Fin m, ‖(P.rels i).eval w0‖ ≤ (2 : ℝ) ^ (-(modP (n + 4) : ℤ)) := by
      intro i
      let relP := RatStarPoly.relativizeToCorner (RatStarPoly.var (eIdx 0 0))
        ((P.rels i).mapVars xIdx)
      have hzTilde_e00 : zTilde (eIdx 0 0) = eB 0 := by
        dsimp [zTilde, eIdx]
        rw [dite_eq_right (by omega)]
        refine (congrArg₂ EB (Fin.ext ?_) (Fin.ext ?_)).trans hEB_00 <;>
          (dsimp only; rw [show l + 0 * (r + 1) - l = 0 by omega]; simp)
      have heval_c : relP.eval zTilde = ((P.rels i).eval w0).val :=
        eval_relativizeToCorner_var_mapVars_eq_corner_val (eB 0) (heB_proj 0) xIdx (eIdx 0 0)
          zTilde w0 (fun k ↦ by dsimp [zTilde, xIdx]; rw [dite_eq_left k.isLt]) hzTilde_e00
          (P.rels i)
      change ‖((P.rels i).eval w0).val‖ ≤ _
      rw [← heval_c]
      have hz_rel : ‖relP.eval z‖ ≤ δ :=
        hrel_mem relP (by
          dsimp [matrixSuccRelsList, relP, eIdx, xIdx]
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
      have hlip_le : lipExponent MMP (relP.mapVars Fin.val) (modP (n + 4) + 1) ≤ dLip n := by
        have hmem : relP.mapVars Fin.val ∈ relNat :=
          List.mem_map_of_mem (List.mem_finRange i)
        dsimp [dLip]
        generalize max (n + 4) (modP (n + 4) + 1) = base
        revert hmem
        generalize relNat = L
        intro hmem
        induction L with
        | nil => simp at hmem
        | cons hd tl ih =>
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact le_max_left _ _
          · exact (ih htl).trans (le_max_right _ _)
      have hdiff_lt : ‖relP.eval zTilde - relP.eval z‖ <
          (2 : ℝ) ^ (-((modP (n + 4) + 1 : ℕ) : ℤ)) := by
        have heval_ext : ∀ w : Fin (l + (r + 1) * (r + 1)) → B,
            (relP.mapVars Fin.val).eval (extendFin w) = relP.eval w := fun w ↦ by
          rw [RatStarPoly.eval_mapVars]; congr 1; funext u; simp
        rw [← heval_ext zTilde, ← heval_ext z]
        apply norm_eval_sub_lt_of_lipExponent MMP (relP.mapVars Fin.val) (modP (n + 4) + 1)
        · intro v; by_cases hv : v < l + (r + 1) * (r + 1)
          · simpa [hv] using hzTilde_MMP ⟨v, hv⟩
          · rw [extendFin_not_lt _ hv, norm_zero]; positivity
        · intro v; by_cases hv : v < l + (r + 1) * (r + 1)
          · simpa [hv] using hz_MMP ⟨v, hv⟩
          · rw [extendFin_not_lt _ hv, norm_zero]; positivity
        · intro v; by_cases hv : v < l + (r + 1) * (r + 1)
          · rw [extendFin_lt _ hv, extendFin_lt _ hv, norm_sub_rev]
            exact (hz_zTilde_diff ⟨v, hv⟩).trans (twoPow_neg_sub_le _ _ hlip_le)
          · simp [hv]
      have hδ_le_half : δ ≤ (2 : ℝ) ^ (-((modP (n + 4) + 1 : ℕ) : ℤ)) := by
        refine twoPow_neg_sub_le (modP (n + 4) + 1) (modMat n) ?_
        have h1 : modP (n + 4) + 1 ≤ dLip n :=
          (le_max_right _ _).trans (le_foldr_lipExponent MMP _ _ _)
        dsimp [modMat, qProj, ePI]; omega
      have htwo_sum : 2 * (2 : ℝ) ^ (-((modP (n + 4) + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(modP (n + 4) : ℤ)) := by
        have hlhs : 2 * (2 : ℝ) ^ (-((modP (n + 4) + 1 : ℕ) : ℤ)) =
            (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((modP (n + 4) + 1 : ℕ) : ℤ)) := by norm_num
        rw [hlhs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
      have htri : ‖relP.eval zTilde‖ ≤ ‖relP.eval z‖ + ‖relP.eval zTilde - relP.eval z‖ := by
        have : relP.eval zTilde = relP.eval z + (relP.eval zTilde - relP.eval z) := by abel
        exact (congrArg norm this).le.trans (norm_add_le _ _)
      linarith
    -- Lift `φ0 : P.Algebra →⋆ₐ[ℂ] Corner (eB 0) (heB_proj 0)`:
    obtain ⟨φ0, hφ0⟩ := hspecP (n + 4) w0 hw0_rels hw0_bounds
    -- Notice `(φ0 (P.gen k)).val` (`k : Fin l`) and `EB s t` (`s, t : Fin (r + 1)`) form an
    -- EXACT representation of `MP` in `B`!!
    let zExact : Fin (l + (r + 1) * (r + 1)) → B := fun idx ↦
      if h : idx.val < l then (φ0 (P.gen ⟨idx.val, h⟩)).val
      else
        let rem := idx.val - l
        let s : Fin (r + 1) := ⟨rem / (r + 1), Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
        let t : Fin (r + 1) := ⟨rem % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩
        EB s t
    have hzExact_x : ∀ k : Fin l, zExact (xIdx k) = (φ0 (P.gen k)).val :=
      fun k ↦ by dsimp [zExact, xIdx]; rw [dite_eq_left k.isLt]
    have hzExact_e : ∀ s t : Fin (r + 1), zExact (eIdx s t) = EB s t := by
      intro s t
      dsimp [zExact, eIdx]
      rw [dite_eq_right (by omega)]
      have hrem : l + s.val * (r + 1) + t.val - l = s.val * (r + 1) + t.val := by omega
      have hdiv : (s.val * (r + 1) + t.val) / (r + 1) = s.val := by
        rw [Nat.mul_comm s.val (r + 1), Nat.mul_add_div (Nat.succ_pos r),
          Nat.div_eq_zero_iff.mpr (Or.inr t.isLt), add_zero]
      have hmod : (s.val * (r + 1) + t.val) % (r + 1) = t.val := by
        rw [Nat.mul_comm s.val (r + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      congr 1 <;> [exact Fin.ext (by dsimp only; rw [hrem, hdiv]);
        exact Fin.ext (by dsimp only; rw [hrem, hmod])]
    let φ : MP.Algebra →⋆ₐ[ℂ] B :=
      MP.lift zExact
        (fun idx ↦ by
          dsimp [zExact, MP, matrixFiniteCEPresentation]
          by_cases h : idx.val < l
          · rw [dite_eq_left h, dite_eq_left h]
            change ‖φ0 (P.gen ⟨idx.val, h⟩)‖ ≤ _
            exact (NonUnitalStarAlgHom.norm_apply_le φ0.toNonUnitalStarAlgHom _).trans
              (P.norm_gen_le _)
          · rw [dite_eq_right h, dite_eq_right h]
            simp only [DyadicRat.mk_toReal, Nat.cast_one, pow_zero, div_one]
            refine (norm_mul_le _ _).trans ?_
            rw [norm_star]
            calc
              ‖vB _‖ * ‖vB _‖ ≤ 1 * 1 :=
                mul_le_mul (hvB_norm _) (hvB_norm _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1)
        (by
          intro idx
          dsimp only [MP, matrixFiniteCEPresentation]
          have hrel : (matrixSuccRelsList r P)[idx] ∈ matrixSuccRelsList r P :=
            List.getElem_mem idx.isLt
          generalize (matrixSuccRelsList r P)[idx] = rel at hrel ⊢
          dsimp [matrixSuccRelsList] at hrel
          rcases List.mem_append.mp hrel with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp h1
                obtain ⟨t, _, ht⟩ := List.mem_flatMap.mp hs
                rcases List.mem_cons.mp ht with rfl | htu
                · change (RatStarPoly.sub (RatStarPoly.starVar (eIdx s t))
                    (RatStarPoly.var (eIdx t s))).eval zExact = 0
                  simp [hzExact_e, hEB_star]
                · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp htu
                  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
                  change (RatStarPoly.sub
                    (RatStarPoly.mul (RatStarPoly.var (eIdx s t)) (RatStarPoly.var (eIdx u w)))
                    (if t = u then RatStarPoly.var (eIdx s w) else RatStarPoly.zero _)).eval
                      zExact = 0
                  by_cases htu_eq : t = u <;> simp [hzExact_e, hEB_mul, htu_eq]
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                subst h2
                have hfold_eq :
                    (((List.finRange (r + 1)).foldr
                      (fun s acc ↦ RatStarPoly.add (RatStarPoly.var ⟨l + s.val * (r + 1) +
                        s.val, by have hs := s.isLt; nlinarith⟩) acc) []).eval
                      zExact) = ∑ s : Fin (r + 1), EB s s := by
                  rw [Fin.sum_univ_def]
                  generalize List.finRange (r + 1) = L
                  induction L with
                  | nil => simp
                  | cons s tl ih =>
                    rw [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_var, ih,
                      List.map_cons, List.sum_cons]
                    exact congrArg (· + _) (hzExact_e s s)
                rw [RatStarPoly.eval_sub, hfold_eq, hEB_sum, RatStarPoly.eval_one, sub_self]
            · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h3
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl
              · change (RatStarPoly.sub
                  (RatStarPoly.mul (RatStarPoly.var (eIdx 0 0)) (RatStarPoly.var (xIdx k)))
                  (RatStarPoly.var (xIdx k))).eval zExact = 0
                simp [hzExact_e, hzExact_x, hEB_00, Corner.mul_left]
              · change (RatStarPoly.sub
                  (RatStarPoly.mul (RatStarPoly.var (xIdx k)) (RatStarPoly.var (eIdx 0 0)))
                  (RatStarPoly.var (xIdx k))).eval zExact = 0
                simp [hzExact_e, hzExact_x, hEB_00, Corner.mul_right]
          · rcases List.mem_map.mp h4 with ⟨i, _, rfl⟩
            change (RatStarPoly.relativizeToCorner (RatStarPoly.var (eIdx 0 0))
              ((P.rels i).mapVars xIdx)).eval zExact = 0
            rw [eval_relativizeToCorner_var_mapVars_eq_corner_val (eB 0) (heB_proj 0) xIdx
              (eIdx 0 0) zExact (fun k ↦ φ0 (P.gen k)) hzExact_x ((hzExact_e 0 0).trans hEB_00)
              (P.rels i), ← RatStarPoly.map_eval φ0, P.eval_rels_gen i, map_zero,
              Corner.val_zero])
    refine ⟨φ, fun idx ↦ ?_⟩
    change ‖φ (MP.gen idx) - z idx‖ < _
    dsimp only [φ]
    rw [MP.lift_gen]
    have hdLip_ge_n4 : n + 4 ≤ dLip n :=
      (le_max_left _ _).trans (le_foldr_lipExponent MMP _ _ _)
    have hz_zTilde_n4 : ‖zTilde idx - z idx‖ ≤ (2 : ℝ) ^ (-((n + 4 : ℕ) : ℤ)) := by
      rw [norm_sub_rev]
      exact (hz_zTilde_diff idx).trans (twoPow_neg_sub_le _ _ hdLip_ge_n4)
    have hzExact_zTilde_n4 : ‖zExact idx - zTilde idx‖ ≤ (2 : ℝ) ^ (-((n + 4 : ℕ) : ℤ)) := by
      dsimp [zExact, zTilde]
      by_cases h : idx.val < l
      · rw [dite_eq_left h, dite_eq_left h]
        exact (hφ0 ⟨idx.val, h⟩).le
      · rw [dite_eq_right h, dite_eq_right h]
        rw [sub_self, norm_zero]; positivity
    have hsplit : zExact idx - z idx =
        (zExact idx - zTilde idx) + (zTilde idx - z idx) := by abel
    rw [hsplit]
    have hlt : 2 * (2 : ℝ) ^ (-((n + 4 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) := by
      have h16 : (2 : ℝ) ^ (-(n : ℤ)) = 16 * (2 : ℝ) ^ (-((n + 4 : ℕ) : ℤ)) := by
        have h16_eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
        rw [h16_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
      rw [h16]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (-((n + 4 : ℕ) : ℤ)) by positivity]
    exact ((norm_add_le _ _).trans (add_le_add hzExact_zTilde_n4 hz_zTilde_n4)).trans_lt
      (by linarith)

end MatrixCorollary8

end Papers.arxiv_2303_02301
