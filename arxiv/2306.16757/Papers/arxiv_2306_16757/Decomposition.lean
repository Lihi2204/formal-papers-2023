module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Jasper Nalbach, Erika Ábrahám,
   Christopher W. Brown, "Exploiting Strict Constraints in the Cylindrical Algebraic Covering",
   arXiv:2306.16757, https://arxiv.org/abs/2306.16757. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16757.Defs
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Algebra.Polynomial.RealClosed.RootsBelow
import TauCeti.Data.List.PermanencesMinusVariations
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Stack.RootCount
import TauCeti.RingTheory.Polynomial.Reductum
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex

/-!
# Cylindrical Algebraic Decompositions, Coverings, and Theorem 1 (`thm:calc`)

This module formalizes Section 2 (`sec:preliminaries`, `main.tex:383-496`) of Bär, Nalbach,
Ábrahám, and Brown, *Exploiting Strict Constraints in the Cylindrical Algebraic Covering*
(`arXiv:2306.16757`):

* **Definition 1** (`main.tex:393-403`): decompositions, algebraic decompositions, cylindrical
  decompositions, and cylindrical algebraic decompositions (`IsCylindricalAlgebraicDecomposition`),
  together with `ℚ`-semialgebraic projection closure (`isQSemialgebraic_projectSet`,
  `main.tex:374`), a coordinate-reversal bridge to `TauCeti.IsCAD`, and CAD existence for finite
  rational polynomial sets;
* **Definition 2** (`main.tex:449-456`): coverings, algebraic coverings, cylindrical coverings,
  and cylindrical algebraic coverings (`IsCylindricalAlgebraicCovering`), proving that every CAD
  is a CAlC (`main.tex:343`) and that a covering by UNSAT cells certifies global unsatisfiability;
* **Definition 3** (`main.tex:485-487`): the covering projection operator interface
  `IsCoveringProjOperator`;
* **Theorem 1** (`thm:calc`, `main.tex:491-496`): soundness of UNSAT cell projection under any
  covering projection operator (`calc_unsat_of_isCoveringProjOperator`).
-/

public section

open Set MvPolynomial

namespace Papers.arxiv_2306_16757

/-! ### Polynomial support, truth-invariance, and `ℚ`-semialgebraic projections -/

/-- The finite set of rational polynomials occurring in a QFNRA formula `φ`. -/
def Formula.polys {n : ℕ} : Formula n → Finset (MvPolynomial (Fin n) ℚ)
  | .atom c => {c.poly}
  | .top => ∅
  | .bot => ∅
  | .not φ => φ.polys
  | .and φ ψ => by classical exact φ.polys ∪ ψ.polys
  | .or φ ψ => by classical exact φ.polys ∪ ψ.polys

/-- Sign-invariance for all polynomials occurring in `φ` implies truth-invariance for `φ`
(`main.tex:388`). -/
theorem isTruthInvariant_of_isSignInvariantFor {n : ℕ} {φ : Formula n}
    {S : Set (Fin n → ℝ)} (hinv : IsSignInvariantFor (φ.polys : Set _) S) :
    IsTruthInvariant φ S := by
  rw [isTruthInvariant_iff]
  induction φ with
  | atom c =>
    intro s hs s' hs'
    simp only [Formula.holds_atom, Constraint.holds_iff]
    have hc : c.poly ∈ (Formula.atom c).polys := Finset.mem_singleton_self c.poly
    exact c.rel.holds_iff_of_sign_eq
      (TauCeti.signInvariant_def.1 (hinv.signInvariant hc) s hs s' hs')
  | top => intro _ _ _ _; simp only [Formula.holds_top]
  | bot => intro _ _ _ _; simp only [Formula.holds_bot]
  | not φ ih =>
    intro s hs s' hs'
    simp only [Formula.holds_not]
    exact (ih hinv s hs s' hs').not
  | and φ ψ ihφ ihψ =>
    intro s hs s' hs'
    simp only [Formula.holds_and]
    have h1 : IsSignInvariantFor (φ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_left _ hp)
    have h2 : IsSignInvariantFor (ψ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_right _ hp)
    exact and_congr (ihφ h1 s hs s' hs') (ihψ h2 s hs s' hs')
  | or φ ψ ihφ ihψ =>
    intro s hs s' hs'
    simp only [Formula.holds_or]
    have h1 : IsSignInvariantFor (φ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_left _ hp)
    have h2 : IsSignInvariantFor (ψ.polys : Set _) S :=
      hinv.anti (fun p hp ↦ by classical exact Finset.mem_union_right _ hp)
    exact or_congr (ihφ h1 s hs s' hs') (ihψ h2 s hs s' hs')

section QSemialgebraicProjection

open scoped Polynomial

private theorem isQSemialgebraic_setOf_permanencesMinusVariations_evalRat {n : ℕ}
    (l : List (MvPolynomial (Fin n) ℚ)) (c : ℤ) :
    IsQSemialgebraic
      {x : Fin n → ℝ | (l.map (evalRat x)).permanencesMinusVariations = c} := by
  have h (x : Fin n → ℝ) : (l.map (evalRat x)).permanencesMinusVariations =
      (List.ofFn fun i : Fin l.length ↦
        SignType.sign (evalRat x l[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map l _).symm
  simpa only [h] using isQSemialgebraic_setOf_sign_evalRat (fun i : Fin l.length ↦ l[i])
    fun ε ↦ (List.ofFn ε).permanencesMinusVariations = c

private theorem isQSemialgebraic_setOf_forall_coeff_eq_zero {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (s : Set ℕ) :
    IsQSemialgebraic {x : Fin n → ℝ | ∀ k ∈ s, evalRat x (P.coeff k) = 0} := by
  have heq : {x : Fin n → ℝ | ∀ k ∈ s, evalRat x (P.coeff k) = 0} =
      ⋂ k ∈ s ∩ P.support, {x | evalRat x (P.coeff k) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, Finset.mem_coe]
    refine ⟨fun h k hk ↦ h k hk.1, fun h k hk ↦ ?_⟩
    by_cases hP : k ∈ P.support
    · exact h k ⟨hk, hP⟩
    · rw [Polynomial.notMem_support_iff.mp hP, evalRat_zero]
  rw [heq]
  exact IsQSemialgebraic.biInter (P.support.finite_toSet.inter_of_right s) fun k _ ↦
    isQSemialgebraic_evalRat_eq_zero _

private theorem isQSemialgebraic_setOf_map_eval_eq_zero {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) :
    IsQSemialgebraic {x : Fin n → ℝ | P.map (eval₂Hom (Rat.castHom ℝ) x) = 0} := by
  have heq : {x : Fin n → ℝ | P.map (eval₂Hom (Rat.castHom ℝ) x) = 0} =
      {x : Fin n → ℝ | ∀ k ∈ univ, evalRat x (P.coeff k) = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_univ, true_implies]
    constructor
    · intro h k
      rw [evalRat_eq_eval₂]
      change (eval₂Hom (Rat.castHom ℝ) x) (P.coeff k) = 0
      rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
    · intro h
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, MvPolynomial.coe_eval₂Hom,
        ← evalRat_eq_eval₂]
      exact h k
  rw [heq]
  exact isQSemialgebraic_setOf_forall_coeff_eq_zero P univ

private theorem isQSemialgebraic_setOf_natDegree_map_eval_le {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (d : ℕ) :
    IsQSemialgebraic {x : Fin n → ℝ | (P.map (eval₂Hom (Rat.castHom ℝ) x)).natDegree ≤ d} := by
  simpa [Polynomial.natDegree_le_iff_coeff_eq_zero, evalRat_eq_eval₂] using
    isQSemialgebraic_setOf_forall_coeff_eq_zero P (Ioi d)

private theorem isQSemialgebraic_setOf_natDegree_map_eval_eq {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (d : ℕ) :
    IsQSemialgebraic {x : Fin n → ℝ | (P.map (eval₂Hom (Rat.castHom ℝ) x)).natDegree = d} := by
  cases d with
  | zero => simpa using isQSemialgebraic_setOf_natDegree_map_eval_le P 0
  | succ d =>
    convert (isQSemialgebraic_setOf_natDegree_map_eval_le P (d + 1)).sdiff
      (isQSemialgebraic_setOf_natDegree_map_eval_le P d) using 1
    ext x
    simp only [mem_ofPred_eq, mem_sdiff]
    omega

private theorem isQSemialgebraic_setOf_card_roots_map_eval {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (k : ℕ) :
    IsQSemialgebraic
      {x : Fin n → ℝ | (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset.card = k} := by
  set s : ℕ → ℕ → MvPolynomial (Fin n) ℚ := fun d ↦
    Polynomial.signedPsc (P.reductum (d + 1))
      (Polynomial.derivative (P.reductum (d + 1))) d (d - 1)
  have hcount (x : Fin n → ℝ) {d : ℕ}
      (hd : (P.map (eval₂Hom (Rat.castHom ℝ) x)).natDegree = d) :
      ((P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset.card : ℤ) =
        (((List.range (d + 1)).reverse.map (s d)).map
          (evalRat x)).permanencesMinusVariations := by
    rw [Polynomial.card_roots_toFinset_eq_permanencesMinusVariations_signedPsc,
      Polynomial.natDegree_derivative, hd]
    have hP : P.map (eval₂Hom (Rat.castHom ℝ) x) =
        (P.reductum (d + 1)).map (eval₂Hom (Rat.castHom ℝ) x) := by
      rw [← hd, Polynomial.map_reductum_natDegree_map_add_one]
    have hs : Polynomial.signedPsc ((P.reductum (d + 1)).map (eval₂Hom (Rat.castHom ℝ) x))
        ((Polynomial.derivative (P.reductum (d + 1))).map (eval₂Hom (Rat.castHom ℝ) x))
        d (d - 1) = fun j ↦ evalRat x (s d j) := by
      funext j
      rw [Polynomial.signedPsc_map_map]
      simp only [evalRat_eq_eval₂, MvPolynomial.coe_eval₂Hom, s]
    rw [hP, Polynomial.derivative_map, hs, List.map_map, Function.comp_def]
  have heq : {x : Fin n → ℝ |
      (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset.card = k} =
      ⋃ d ∈ Iic P.natDegree,
        {x | (P.map (eval₂Hom (Rat.castHom ℝ) x)).natDegree = d} ∩
        {x | (((List.range (d + 1)).reverse.map (s d)).map
          (evalRat x)).permanencesMinusVariations = k} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Iic, exists_prop]
    constructor
    · intro h
      refine ⟨_, Polynomial.natDegree_map_le, rfl, ?_⟩
      rw [← hcount x rfl, h]
    · rintro ⟨d, -, hd, h⟩
      exact_mod_cast (hcount x hd).trans h
  rw [heq]
  exact IsQSemialgebraic.biUnion (finite_Iic _) fun d _ ↦
    (isQSemialgebraic_setOf_natDegree_map_eval_eq P d).inter
      (isQSemialgebraic_setOf_permanencesMinusVariations_evalRat _ _)

private theorem isQSemialgebraic_setOf_card_roots_map_eval_lt {n : ℕ}
    (P : (MvPolynomial (Fin n) ℚ)[X]) (T : MvPolynomial (Fin n) ℚ) (k : ℕ) :
    IsQSemialgebraic
      {x : Fin n → ℝ | {r ∈ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset |
        r < evalRat x T}.card = k} := by
  classical
  set Q := P.comp (Polynomial.C T - Polynomial.X ^ 2)
  have hQ (x : Fin n → ℝ) : Q.map (eval₂Hom (Rat.castHom ℝ) x) =
      (P.map (eval₂Hom (Rat.castHom ℝ) x)).comp
        (Polynomial.C (evalRat x T) - Polynomial.X ^ 2) := by
    simp [Q, Polynomial.map_comp, evalRat_eq_eval₂]
  have heval_pt (x : Fin n → ℝ) :
      (P.map (eval₂Hom (Rat.castHom ℝ) x)).eval (evalRat x T) =
        evalRat x (P.eval T) := by
    simpa only [evalRat_eq_eval₂, MvPolynomial.coe_eval₂Hom] using
      Polynomial.eval_map_apply (eval₂Hom (Rat.castHom ℝ) x) T
  have heq : {x : Fin n → ℝ |
      {r ∈ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset |
        r < evalRat x T}.card = k} =
      {x | P.map (eval₂Hom (Rat.castHom ℝ) x) = 0 ∧ k = 0} ∪
        {x | P.map (eval₂Hom (Rat.castHom ℝ) x) = 0}ᶜ ∩
          ({x | evalRat x (P.eval T) = 0} ∩
              {x | (Q.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset.card = 2 * k + 1} ∪
            {x | evalRat x (P.eval T) ≠ 0} ∩
              {x | (Q.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset.card = 2 * k}) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
    by_cases h0 : P.map (eval₂Hom (Rat.castHom ℝ) x) = 0
    · simp [h0, eq_comm]
    have hroot : (P.map (eval₂Hom (Rat.castHom ℝ) x)).IsRoot (evalRat x T) ↔
        evalRat x (P.eval T) = 0 := by
      rw [Polynomial.IsRoot.def, heval_pt]
    rw [hQ, Polynomial.card_roots_toFinset_comp_C_sub_X_sq h0]
    by_cases hr : evalRat x (P.eval T) = 0
    · simp only [h0, hr, hroot.mpr hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq, not_true_eq_false, or_false]
      omega
    · simp only [h0, hr, mt hroot.mp hr, ↓reduceIte, false_and, false_or, not_false_eq_true,
        true_and, ne_eq]
      omega
  have hZ := isQSemialgebraic_setOf_map_eval_eq_zero P
  rw [heq]
  refine IsQSemialgebraic.union ?_ (hZ.compl.inter
    (((isQSemialgebraic_evalRat_eq_zero _).inter
        (isQSemialgebraic_setOf_card_roots_map_eval Q _)).union
      ((isQSemialgebraic_evalRat_ne_zero _).inter
        (isQSemialgebraic_setOf_card_roots_map_eval Q _))))
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hZ
  · simp [hk]

private theorem isQSemialgebraic_setOf_mem_biUnion_roots_map_eval {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℚ)[X]) (T : MvPolynomial (Fin n) ℚ) :
    IsQSemialgebraic {x : Fin n → ℝ | evalRat x T ∈
      F.biUnion fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset} := by
  classical
  have h : {x : Fin n → ℝ | evalRat x T ∈
      F.biUnion fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset} =
      ⋃ P ∈ F, {x | P.map (eval₂Hom (Rat.castHom ℝ) x) ≠ 0} ∩
        {x | evalRat x (P.eval T) = 0} := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_biUnion, Multiset.mem_toFinset, Polynomial.mem_roots',
      Polynomial.IsRoot.def, mem_iUnion, mem_inter_iff, exists_prop, evalRat_eq_eval₂]
    refine exists_congr fun P ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    change (P.map (eval₂Hom (Rat.castHom ℝ) x)).eval ((eval₂Hom (Rat.castHom ℝ) x) T) = 0 ↔ _
    rw [Polynomial.eval_map_apply]
    rfl
  rw [h]
  exact IsQSemialgebraic.biUnion F.finite_toSet fun P _ ↦
    (isQSemialgebraic_setOf_map_eval_eq_zero P).compl.inter (isQSemialgebraic_evalRat_eq_zero _)

private theorem isQSemialgebraic_setOf_biUnion_roots_map_eval {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℚ)[X]) (φ : (Fin n → ℝ) → Finset ℝ → Prop)
    (hφ : ∀ Q : (MvPolynomial (Fin n) ℚ)[X],
      IsQSemialgebraic {x | φ x (Q.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset}) :
    IsQSemialgebraic {x | φ x
      (F.biUnion fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset)} := by
  classical
  let active := fun (A : Finset (MvPolynomial (Fin n) ℚ)[X]) ↦
    {x : Fin n → ℝ | ∀ P ∈ F, P ∈ A ↔ P.map (eval₂Hom (Rat.castHom ℝ) x) ≠ 0}
  have hactive (A : Finset (MvPolynomial (Fin n) ℚ)[X]) : IsQSemialgebraic (active A) := by
    have hP (P : (MvPolynomial (Fin n) ℚ)[X]) :
        IsQSemialgebraic {x : Fin n → ℝ | P ∈ A ↔ P.map (eval₂Hom (Rat.castHom ℝ) x) ≠ 0} := by
      by_cases hPA : P ∈ A
      · simpa only [hPA, true_iff, compl_ofPred] using
          (isQSemialgebraic_setOf_map_eval_eq_zero P).compl
      · simpa only [hPA, false_iff, not_not] using isQSemialgebraic_setOf_map_eval_eq_zero P
    simpa only [active, ofPred_forall, Finset.mem_coe] using
      IsQSemialgebraic.biInter F.finite_toSet fun P _ ↦ hP P
  have hroots (A : Finset (MvPolynomial (Fin n) ℚ)[X]) (hA : A ⊆ F) (x : Fin n → ℝ)
      (hx : x ∈ active A) :
      ((∏ P ∈ A, P).map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset =
        F.biUnion fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset := by
    have hne : ∀ P ∈ A, P.map (eval₂Hom (Rat.castHom ℝ) x) ≠ 0 :=
      fun P hP ↦ (hx P (hA hP)).mp hP
    have hprod_ne : (∏ P ∈ A, P.map (eval₂Hom (Rat.castHom ℝ) x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hne
    ext r
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
      Polynomial.map_prod, hprod_ne, ne_eq, not_false_eq_true, true_and, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨P, hP, hr⟩
      exact ⟨P, hA hP, hne P hP, hr⟩
    · rintro ⟨P, hP, hPne, hr⟩
      exact ⟨P, (hx P hP).mpr hPne, hr⟩
  have h : {x | φ x (F.biUnion fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset)} =
      ⋃ A ∈ F.powerset, active A ∩
        {x | φ x ((∏ P ∈ A, P).map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_powerset]
    constructor
    · intro hx
      let A := F.filter fun P ↦ P.map (eval₂Hom (Rat.castHom ℝ) x) ≠ 0
      have hxA : x ∈ active A := by
        intro P hP
        simp only [A, Finset.mem_filter, hP, true_and]
      exact ⟨A, Finset.filter_subset _ _, hxA,
        by rw [hroots A (Finset.filter_subset _ _) x hxA]; exact hx⟩
    · rintro ⟨A, hA, hxA, hx⟩
      rwa [hroots A hA x hxA] at hx
  rw [h]
  exact IsQSemialgebraic.biUnion F.powerset.finite_toSet fun A _ ↦ (hactive A).inter (hφ _)

private theorem isQSemialgebraic_setOf_card_biUnion_roots_map_eval_lt {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℚ)[X]) (T : MvPolynomial (Fin n) ℚ) (k : ℕ) :
    IsQSemialgebraic {x : Fin n → ℝ |
      {r ∈ F.biUnion (fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset) |
        r < evalRat x T}.card = k} := by
  classical
  exact isQSemialgebraic_setOf_biUnion_roots_map_eval F
    (fun x s ↦ (s.filter fun r ↦ r < evalRat x T).card = k)
    (fun Q ↦ isQSemialgebraic_setOf_card_roots_map_eval_lt Q T k)

private theorem isQSemialgebraic_setOf_mem_biUnion_roots_card_lt {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℚ)[X]) (i : ℕ) :
    IsQSemialgebraic {y : Fin (n + 1) → ℝ |
      y 0 ∈ F.biUnion (fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) (Fin.tail y))).roots.toFinset) ∧
      {r ∈ F.biUnion (fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) (Fin.tail y))).roots.toFinset) |
        r < y 0}.card = i} := by
  classical
  let G := F.image fun P ↦ P.map (MvPolynomial.rename (R := ℚ) Fin.succ).toRingHom
  have hmap (P : (MvPolynomial (Fin n) ℚ)[X]) (y : Fin (n + 1) → ℝ) :
      (P.map (MvPolynomial.rename (R := ℚ) Fin.succ).toRingHom).map
          (eval₂Hom (Rat.castHom ℝ) y) =
        P.map (eval₂Hom (Rat.castHom ℝ) (Fin.tail y)) := by
    ext j
    simp only [Polynomial.coeff_map, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename, Fin.tail_def, Function.comp_def]
  convert (isQSemialgebraic_setOf_mem_biUnion_roots_map_eval G (MvPolynomial.X 0)).inter
    (isQSemialgebraic_setOf_card_biUnion_roots_map_eval_lt G (MvPolynomial.X 0) i) using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, evalRat_X, G, Finset.image_biUnion, hmap]

private theorem isQSemialgebraic_setOf_notMem_biUnion_roots_card_lt {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℚ)[X]) (j : ℕ) :
    IsQSemialgebraic {y : Fin (n + 1) → ℝ |
      y 0 ∉ F.biUnion (fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) (Fin.tail y))).roots.toFinset) ∧
      {r ∈ F.biUnion (fun P ↦ (P.map (eval₂Hom (Rat.castHom ℝ) (Fin.tail y))).roots.toFinset) |
        r < y 0}.card = j} := by
  classical
  let G := F.image fun P ↦ P.map (MvPolynomial.rename (R := ℚ) Fin.succ).toRingHom
  have hmap (P : (MvPolynomial (Fin n) ℚ)[X]) (y : Fin (n + 1) → ℝ) :
      (P.map (MvPolynomial.rename (R := ℚ) Fin.succ).toRingHom).map
          (eval₂Hom (Rat.castHom ℝ) y) =
        P.map (eval₂Hom (Rat.castHom ℝ) (Fin.tail y)) := by
    ext k
    simp only [Polynomial.coeff_map, RingHom.coe_coe, AlgHom.toRingHom_eq_coe,
      MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename, Fin.tail_def, Function.comp_def]
  convert (isQSemialgebraic_setOf_mem_biUnion_roots_map_eval G (MvPolynomial.X 0)).compl.inter
    (isQSemialgebraic_setOf_card_biUnion_roots_map_eval_lt G (MvPolynomial.X 0) j) using 1
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, evalRat_X, G,
    Finset.image_biUnion, hmap]

/-- Every finite set of rational polynomials in `n` variables admits a `TauCeti.IsCAD` whose cells
(and, for `n = m + 1`, their `Fin.tail` projections) are all `ℚ`-semialgebraic and
sign-invariant for `F`. -/
private theorem exists_tauCeti_isCAD_isQSemialgebraic_signInvariant :
    ∀ {n : ℕ} (F : Finset (MvPolynomial (Fin n) ℚ)),
      ∃ 𝒞, TauCeti.IsCAD n 𝒞 ∧ (∀ E ∈ 𝒞, IsQSemialgebraic E) ∧
        (∀ {m : ℕ} (hm : n = m + 1), ∀ E ∈ 𝒞,
          IsQSemialgebraic (Fin.tail '' (hm ▸ E))) ∧
        ∀ f ∈ F, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ evalRat x f) E
  | 0, F => by
    refine ⟨{univ}, .zero, fun E hE ↦ ?_, ?_, fun f _ E hE ↦ ?_⟩
    · rw [mem_singleton_iff.1 hE]
      exact isQSemialgebraic_univ 0
    · intro _ hm
      cases hm
    · rw [mem_singleton_iff.1 hE]
      exact subsingleton_of_subsingleton.signInvariant
  | n + 1, F => by
    classical
    let G := F.image (MvPolynomial.finSuccEquiv ℚ n)
    have hFG {f} (hf : f ∈ F) : MvPolynomial.finSuccEquiv ℚ n f ∈ G :=
      Finset.mem_image_of_mem _ hf
    obtain ⟨𝒟, h𝒟, h𝒟Q, -, hproj⟩ :=
      exists_tauCeti_isCAD_isQSemialgebraic_signInvariant G.collinsProjection
    have hstack : ∀ C ∈ 𝒟, ∃ k, ∃ θ : Fin k → C → ℝ, TauCeti.IsSemialgebraicStack C θ ∧
        ∀ E ∈ TauCeti.stackCells C θ,
          IsQSemialgebraic E ∧ IsQSemialgebraic (Fin.tail '' E) ∧
          ∀ f ∈ F, TauCeti.SignInvariant (fun y ↦ evalRat y f) E := by
      intro C hC
      obtain ⟨D⟩ := TauCeti.nonempty_delineation_of_signInvariant_collinsProjection
        (φ := Rat.castHom ℝ) (h𝒟.isConnected hC).isPreconnected fun q hq ↦ by
          simpa only [evalRat_eq_eval₂] using hproj q hq C hC
      refine ⟨D.count, D.root, D.isSemialgebraicStack (h𝒟.isSemialgebraic hC), fun E hE ↦ ?_⟩
      refine ⟨?_, ?_, fun f hf ↦ ?_⟩
      · have hroots (x : C) : G.biUnion
            (fun p ↦ (p.map (eval₂Hom (Rat.castHom ℝ) x.1)).roots.toFinset) =
            Finset.univ.image (fun i ↦ D.root i x) := by
          ext r
          simpa only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
            Subtype.exists, exists_prop] using Finset.ext_iff.1 (D.biUnion_roots_toFinset_eq x) r
        rcases TauCeti.mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · rw [TauCeti.image_cylinder_sectionSet_eq_setOf_mem_card_lt
            (fun x ↦ G.biUnion fun p ↦ (p.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset)
            hroots D.strictMono_root i]
          exact (h𝒟Q C hC).preimage_tail.inter
            (isQSemialgebraic_setOf_mem_biUnion_roots_card_lt G i.val)
        · rw [TauCeti.image_cylinder_sectorSet_eq_setOf_notMem_card_lt
            (fun x ↦ G.biUnion fun p ↦ (p.map (eval₂Hom (Rat.castHom ℝ) x)).roots.toFinset)
            hroots D.strictMono_root j]
          exact (h𝒟Q C hC).preimage_tail.inter
            (isQSemialgebraic_setOf_notMem_biUnion_roots_card_lt G j.val)
      · rw [TauCeti.image_tail_of_mem_stackCells D.strictMono_root hE]
        exact h𝒟Q C hC
      · simpa only [evalRat_eq_eval₂] using D.signInvariant_eval₂_of_mem_stackCells (hFG hf) hE
    obtain ⟨𝒞, h𝒞, -, h𝒞prop⟩ := h𝒟.exists_succ_of_forall_exists_stack
      (fun E ↦ IsQSemialgebraic E ∧ IsQSemialgebraic (Fin.tail '' E) ∧
        ∀ f ∈ F, TauCeti.SignInvariant (fun y ↦ evalRat y f) E)
      hstack
    refine ⟨𝒞, h𝒞, fun E hE ↦ (h𝒞prop E hE).1, ?_, fun f hf E hE ↦ (h𝒞prop E hE).2.2 f hf⟩
    rintro m hm E hE
    cases hm
    exact (h𝒞prop E hE).2.1

/-- Forgetting coordinate `0` (`Fin.tail`) preserves `ℚ`-semialgebraicity. -/
private theorem isQSemialgebraic_image_tail {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    (hS : IsQSemialgebraic S) : IsQSemialgebraic (Fin.tail '' S) := by
  classical
  obtain ⟨φ, rfl⟩ := isQSemialgebraic_iff.1 hS
  obtain ⟨𝒞, h𝒞, _, htailQ, hsign⟩ :=
    exists_tauCeti_isCAD_isQSemialgebraic_signInvariant φ.polys
  have hdisj : ∀ E ∈ 𝒞, E ⊆ φ.solutionSet ∨ Disjoint E φ.solutionSet := by
    intro E hE
    have htruth : IsTruthInvariant φ E := by
      refine isTruthInvariant_of_isSignInvariantFor ?_
      rw [isSignInvariantFor_iff]
      intro p hp
      exact hsign p (Finset.mem_coe.1 hp) E hE
    by_cases hne : (E ∩ φ.solutionSet).Nonempty
    · obtain ⟨s₀, hs₀E, hs₀φ⟩ := hne
      exact Or.inl fun s hs ↦ Formula.mem_solutionSet.2
        ((isTruthInvariant_iff.1 htruth s hs s₀ hs₀E).2 (Formula.mem_solutionSet.1 hs₀φ))
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 hne))
  have hsUnion : ⋃₀ {E ∈ 𝒞 | E ⊆ φ.solutionSet} = φ.solutionSet :=
    h𝒞.sUnion_sep_subset hdisj
  have himg : Fin.tail '' φ.solutionSet =
      ⋃ E ∈ {E ∈ 𝒞 | E ⊆ φ.solutionSet}, Fin.tail '' E := by
    nth_rw 1 [← hsUnion]
    rw [Set.image_sUnion, sUnion_eq_biUnion, biUnion_image]
  rw [himg]
  exact IsQSemialgebraic.biUnion (h𝒞.finite.subset (sep_subset _ _)) fun E hE ↦ by
    rcases hE with ⟨hE𝒞, -⟩
    exact htailQ rfl E hE𝒞

end QSemialgebraicProjection

/-- One-step projection of a `ℚ`-semialgebraic set is `ℚ`-semialgebraic (`main.tex:374`). -/
theorem isQSemialgebraic_projectStep {m : ℕ} {S : Set (Fin (m + 1) → ℝ)}
    (hS : IsQSemialgebraic S) : IsQSemialgebraic (projectStep S) := by
  have heq : projectStep S =
      (fun x : Fin m → ℝ ↦ x ∘ Fin.rev) ⁻¹'
        (Fin.tail '' ((fun x : Fin (m + 1) → ℝ ↦ x ∘ Fin.rev) ⁻¹' S)) := by
    ext y
    simp only [mem_projectStep, mem_preimage, mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z ∘ Fin.rev, ?_, ?_⟩
      · have hrev : (z ∘ Fin.rev) ∘ Fin.rev = z := by
          funext k
          simp only [Function.comp_apply, Fin.rev_rev]
        rwa [hrev]
      · funext k
        simp only [Fin.tail, Function.comp_apply, Fin.init, Fin.rev_succ]
    · rintro ⟨w, hw, hy⟩
      refine ⟨w ∘ Fin.rev, hw, ?_⟩
      funext k
      simpa only [Fin.init, Function.comp_apply, Fin.tail, Fin.rev_castSucc, Fin.rev_rev] using
        congrFun hy k.rev
  rw [heq]
  exact (isQSemialgebraic_image_tail (hS.preimage_comp Fin.rev)).preimage_comp Fin.rev

/-- Coordinate projection of a `ℚ`-semialgebraic set is `ℚ`-semialgebraic (`main.tex:374`). -/
theorem isQSemialgebraic_projectSet {i j : ℕ} (hji : j ≤ i) {S : Set (Fin i → ℝ)}
    (hS : IsQSemialgebraic S) : IsQSemialgebraic (projectSet hji S) := by
  induction i generalizing j with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hji
    subst hj
    rw [projectSet_eq_image]
    simpa only [projCoords_refl, image_id'] using hS
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hji with rfl | hlt
    · rw [projectSet_eq_image]
      simpa only [projCoords_refl, image_id'] using hS
    · have hjm : j ≤ m := Nat.lt_succ_iff.1 hlt
      have hcomp : projectSet hji S = projectSet hjm (projectStep S) := by
        ext y
        rw [projectSet_eq_image, projectSet_eq_image, projectStep_eq_image]
        simp only [mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Fin.init x, ⟨x, hx, rfl⟩,
            by rw [← projCoords_le_succ, projCoords_comp hjm (Nat.le_succ m) x]⟩
        · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by rw [← projCoords_le_succ, projCoords_comp hjm (Nat.le_succ m) x]⟩
      rw [hcomp]
      exact ih hjm (isQSemialgebraic_projectStep hS)

/-! ### Definition 1: Cylindrical algebraic decomposition (`main.tex:393-403`) -/

/-- A *decomposition* of `ℝⁱ` is a finite collection `D` of pairwise disjoint subsets covering
`ℝⁱ` (Definition 1, `main.tex:396`). -/
def IsDecomposition {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  D.Finite ∧ ⋃₀ D = univ ∧ D.PairwiseDisjoint id

/-- Equivalent formulation matching `main.tex:396` verbatim: distinct cells have empty
intersection. -/
theorem isDecomposition_iff {i : ℕ} {D : Set (Set (Fin i → ℝ))} :
    IsDecomposition D ↔
      D.Finite ∧ ⋃₀ D = univ ∧ ∀ S ∈ D, ∀ S' ∈ D, S = S' ∨ S ∩ S' = ∅ := by
  simp only [IsDecomposition, Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, id_eq,
    Set.disjoint_iff_inter_eq_empty]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h S hS S' hS'
    by_cases hEq : S = S'
    · exact Or.inl hEq
    · exact Or.inr (h hS hS' hEq)
  · intro h S hS S' hS' hNe
    exact (h S hS S' hS').resolve_left hNe

/-- A decomposition `D` of `ℝⁱ` is *algebraic* if every `S ∈ D` is a `ℚ`-semialgebraic cell
(Definition 1, `main.tex:373, 397`). -/
def IsAlgebraicDecomposition {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsDecomposition D ∧ ∀ S ∈ D, IsQSemialgebraic S ∧ IsCell S

/-- A decomposition `D` of `ℝⁱ` is *cylindrical* if either `i ≤ 1`, or `i = m + 2` and the
projected family `{S ↓_{m+1} | S ∈ D}` is a cylindrical decomposition of `ℝᵐ⁺¹`
(Definition 1, `main.tex:398`). -/
def IsCylindricalDecomposition : {i : ℕ} → Set (Set (Fin i → ℝ)) → Prop
  | 0, D => IsDecomposition D
  | 1, D => IsDecomposition D
  | _ + 2, D => IsDecomposition D ∧ IsCylindricalDecomposition (projectStep '' D)

/-- Every cylindrical decomposition is a decomposition. -/
theorem IsCylindricalDecomposition.isDecomposition {i : ℕ} {D : Set (Set (Fin i → ℝ))}
    (hD : IsCylindricalDecomposition D) : IsDecomposition D := by
  cases i with
  | zero => exact hD
  | succ k =>
    cases k with
    | zero => exact hD
    | succ _ => exact hD.1

/-- A *cylindrical algebraic decomposition* (CAD) of `ℝⁱ` is a decomposition that is both
algebraic and cylindrical (Definition 1, `main.tex:393-403`). -/
def IsCylindricalAlgebraicDecomposition {i : ℕ} (D : Set (Set (Fin i → ℝ))) : Prop :=
  IsAlgebraicDecomposition D ∧ IsCylindricalDecomposition D

/-- Projecting a CAD of `ℝᵐ⁺²` by one coordinate yields a CAD of `ℝᵐ⁺¹`. -/
theorem IsCylindricalAlgebraicDecomposition.image_projectStep {m : ℕ}
    {D : Set (Set (Fin (m + 2) → ℝ))} (hD : IsCylindricalAlgebraicDecomposition D) :
    IsCylindricalAlgebraicDecomposition (projectStep '' D) := by
  have hcyl : IsCylindricalDecomposition (projectStep '' D) := hD.2.2
  refine ⟨⟨hcyl.isDecomposition, ?_⟩, hcyl⟩
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨isQSemialgebraic_projectStep (hD.1.2 S hS).1, (hD.1.2 S hS).2.projectStep⟩

/-- Coordinate reversal `x ↦ x ∘ Fin.rev` on `ℝⁱ`, bridging `TauCeti.IsCAD` (which eliminates
coordinate `0`) and the paper's CAD convention (which eliminates the last coordinate). -/
def revCoords {i : ℕ} (x : Fin i → ℝ) : Fin i → ℝ :=
  x ∘ Fin.rev

private theorem revCoords_involutive {i : ℕ} : Function.Involutive (@revCoords i) := by
  intro x
  funext k
  simp only [revCoords, Function.comp_apply, Fin.rev_rev]

private theorem continuous_revCoords {i : ℕ} : Continuous (@revCoords i) :=
  continuous_pi fun k ↦ continuous_apply k.rev

private theorem revCoords_init_comm {m : ℕ} (x : Fin (m + 1) → ℝ) :
    Fin.init (revCoords x) = revCoords (Fin.tail x) := by
  funext k
  simp only [Fin.init, revCoords, Function.comp_apply, Fin.tail, Fin.rev_castSucc]

private theorem image_revCoords_image_tail {m : ℕ} (E : Set (Fin (m + 1) → ℝ)) :
    projectStep (revCoords '' E) = revCoords '' (Fin.tail '' E) := by
  ext y
  simp only [mem_projectStep, mem_image, exists_exists_and_eq_and, revCoords_init_comm]

/-- Reversing coordinates converts any `TauCeti.IsCAD` with `ℚ`-semialgebraic cells into a paper
CAD (`IsCylindricalAlgebraicDecomposition`). -/
theorem isCylindricalAlgebraicDecomposition_of_tauCeti_isCAD {i : ℕ}
    {𝒞 : Set (Set (Fin i → ℝ))} (h𝒞 : TauCeti.IsCAD i 𝒞)
    (hQ : ∀ E ∈ 𝒞, IsQSemialgebraic E) :
    IsCylindricalAlgebraicDecomposition ((image revCoords) '' 𝒞) := by
  have hbase : ∀ {j : ℕ} {𝒟 : Set (Set (Fin j → ℝ))},
      TauCeti.IsCAD j 𝒟 → (∀ E ∈ 𝒟, IsQSemialgebraic E) →
      IsAlgebraicDecomposition ((image revCoords) '' 𝒟) := by
    intro j 𝒟 h𝒟 h𝒟Q
    refine ⟨⟨h𝒟.finite.image _, ?_, ?_⟩, ?_⟩
    · ext y
      simp only [mem_sUnion, mem_image, mem_univ, iff_true]
      obtain ⟨E, ⟨hE, hyE⟩, -⟩ := h𝒟.isPartition.2 (revCoords y)
      exact ⟨revCoords '' E, ⟨E, hE, rfl⟩, revCoords y, hyE, revCoords_involutive y⟩
    · rintro _ ⟨E, hE, rfl⟩ _ ⟨E', hE', rfl⟩ hne
      have hEE' : E ≠ E' := fun h ↦ hne (h ▸ rfl)
      exact (h𝒟.isPartition.pairwiseDisjoint hE hE' hEE').image
        revCoords_involutive.injective.injOn (subset_univ _) (subset_univ _)
    · rintro _ ⟨E, hE, rfl⟩
      have hqa : IsQSemialgebraic (revCoords '' E) := by
        have heq : revCoords '' E = revCoords ⁻¹' E := by
          ext y
          exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy, revCoords_involutive x] using hx,
            fun hy ↦ ⟨revCoords y, hy, revCoords_involutive y⟩⟩
        rw [heq]
        exact (h𝒟Q E hE).preimage_comp Fin.rev
      exact ⟨hqa, isCell_of_isConnected
        ((h𝒟.isConnected hE).image revCoords continuous_revCoords.continuousOn)⟩
  refine ⟨hbase h𝒞 hQ, ?_⟩
  induction i with
  | zero => exact (hbase h𝒞 hQ).1
  | succ k ih =>
    cases k with
    | zero => exact (hbase h𝒞 hQ).1
    | succ m =>
      refine ⟨(hbase h𝒞 hQ).1, ?_⟩
      have hproj : projectStep '' ((image revCoords) '' 𝒞) =
          (image revCoords) '' ((image Fin.tail) '' 𝒞) := by
        ext S
        simp only [mem_image, exists_exists_and_eq_and, image_revCoords_image_tail]
      rw [hproj]
      refine ih h𝒞.image_tail ?_
      rintro _ ⟨E, hE, rfl⟩
      exact isQSemialgebraic_image_tail (hQ E hE)

/-- Every finite set of rational polynomials in `i` variables admits a sign-invariant cylindrical
algebraic decomposition of `ℝⁱ` (`main.tex:388, 405`). -/
theorem exists_isCylindricalAlgebraicDecomposition_signInvariant {i : ℕ}
    (P : Finset (MvPolynomial (Fin i) ℚ)) :
    ∃ D : Set (Set (Fin i → ℝ)),
      IsCylindricalAlgebraicDecomposition D ∧
      ∀ S ∈ D, IsSignInvariantFor (P : Set _) S := by
  classical
  let F : Finset (MvPolynomial (Fin i) ℚ) := P.image (MvPolynomial.rename Fin.rev)
  obtain ⟨𝒞, h𝒞, h𝒞Q, -, hsign⟩ := exists_tauCeti_isCAD_isQSemialgebraic_signInvariant F
  refine ⟨(image revCoords) '' 𝒞, isCylindricalAlgebraicDecomposition_of_tauCeti_isCAD h𝒞 h𝒞Q, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  rw [isSignInvariantFor_iff]
  intro p hp
  have hf : MvPolynomial.rename Fin.rev p ∈ F := Finset.mem_image_of_mem _ hp
  have hinv := TauCeti.signInvariant_def.1 (hsign _ hf E hE)
  refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  have heval (w : Fin i → ℝ) :
      evalRat (revCoords w) p = evalRat w (MvPolynomial.rename Fin.rev p) := by
    rw [evalRat_eq_eval₂, evalRat_eq_eval₂, MvPolynomial.eval₂_rename]
    rfl
  rw [heval u, heval v]
  exact hinv u hu v hv

/-! ### Definition 2: Cylindrical algebraic covering (`main.tex:449-456`) -/

/-- A *covering* of `ℝⁱ` is a finite collection `C` of subsets whose union is `ℝⁱ`
(Definition 2, `main.tex:452`). -/
def IsCovering {i : ℕ} (C : Set (Set (Fin i → ℝ))) : Prop :=
  C.Finite ∧ ⋃₀ C = univ

/-- A covering `C` of `ℝⁱ` is *algebraic* if every `S ∈ C` is a `ℚ`-semialgebraic cell
(Definition 2, `main.tex:373, 453`). -/
def IsAlgebraicCovering {i : ℕ} (C : Set (Set (Fin i → ℝ))) : Prop :=
  IsCovering C ∧ ∀ S ∈ C, IsQSemialgebraic S ∧ IsCell S

/-- A covering `C` of `ℝⁱ` is *cylindrical* if either `i ≤ 1`, or `i = m + 2` and the projected
family `{S ↓_{m+1} | S ∈ C}` is a cylindrical covering of `ℝᵐ⁺¹`
(Definition 2, `main.tex:454`). -/
def IsCylindricalCovering : {i : ℕ} → Set (Set (Fin i → ℝ)) → Prop
  | 0, C => IsCovering C
  | 1, C => IsCovering C
  | _ + 2, C => IsCovering C ∧ IsCylindricalCovering (projectStep '' C)

/-- A *cylindrical algebraic covering* (CAlC) of `ℝⁱ` is a covering that is both algebraic and
cylindrical (Definition 2, `main.tex:449-456`). -/
def IsCylindricalAlgebraicCovering {i : ℕ} (C : Set (Set (Fin i → ℝ))) : Prop :=
  IsAlgebraicCovering C ∧ IsCylindricalCovering C

/-- Every decomposition is a covering. -/
theorem IsDecomposition.isCovering {i : ℕ} {D : Set (Set (Fin i → ℝ))}
    (hD : IsDecomposition D) : IsCovering D :=
  ⟨hD.1, hD.2.1⟩

/-- Every cylindrical decomposition is a cylindrical covering. -/
theorem IsCylindricalDecomposition.isCylindricalCovering {i : ℕ} {D : Set (Set (Fin i → ℝ))}
    (hD : IsCylindricalDecomposition D) : IsCylindricalCovering D := by
  induction i with
  | zero => exact hD.isCovering
  | succ k ih =>
    cases k with
    | zero => exact hD.isCovering
    | succ _ => exact ⟨hD.1.isCovering, ih hD.2⟩

/-- Every cylindrical algebraic decomposition is a cylindrical algebraic covering
(`main.tex:343`). -/
theorem IsCylindricalAlgebraicDecomposition.isCylindricalAlgebraicCovering {i : ℕ}
    {D : Set (Set (Fin i → ℝ))} (hD : IsCylindricalAlgebraicDecomposition D) :
    IsCylindricalAlgebraicCovering D :=
  ⟨⟨hD.1.1.isCovering, hD.1.2⟩, hD.2.isCylindricalCovering⟩

/-- A covering of `ℝⁱ` (`i ≤ n`) by cells that are UNSAT for `φ` certifies that `φ` is
unsatisfiable (`main.tex:446, 458`). -/
theorem not_holds_of_isCovering_isUnsat {n i : ℕ} {hi : i ≤ n} {φ : Formula n}
    {C : Set (Set (Fin i → ℝ))} (hC : IsCovering C) (hunsat : ∀ S ∈ C, IsUnsat φ hi S)
    (x : Fin n → ℝ) : ¬ φ.Holds x := by
  have hmem : projCoords hi x ∈ ⋃₀ C := hC.2 ▸ mem_univ _
  rcases mem_sUnion.1 hmem with ⟨S, hSC, hS⟩
  exact (hunsat S hSC).not_holds hS

/-! ### Definition 3 & Theorem 1 (`thm:calc`, `main.tex:485-496`) -/

/-- **Definition 3 (`main.tex:485-487`).** A *covering projection operator* `proj` maps finite
polynomial sets `P₁, …, Pₖ ⊆ ℚ[x₁, …, x_{m+1}]`, a partial sample `s ∈ ℝᵐ`, and fibre samples
`s'₁, …, s'ₖ ∈ ℝ` covering `{s} × ℝ` to a finite set `P ⊆ ℚ[x₁, …, xₘ]` whose maximal
sign-invariant cell `S(P, s)` satisfies `S(P, s) × ℝ ⊆ ⋃ j, S(Pⱼ, (s, s'ⱼ))`. -/
def IsCoveringProjOperator
    (proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)) : Prop :=
  ∀ {m k : ℕ} (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ),
    cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) →
    cylinderSet (maxSignInvariantCell (proj P s s' : Set _) s) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))

/-- Characterization of `IsCoveringProjOperator`. -/
theorem isCoveringProjOperator_iff
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)} :
    IsCoveringProjOperator proj ↔
      ∀ {m k : ℕ} (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
        (s : Fin m → ℝ) (s' : Fin k → ℝ),
        cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
          ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) →
        cylinderSet (maxSignInvariantCell (proj P s s' : Set _) s) ⊆
          ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
  Iff.rfl

/-- **Theorem 1 (`thm:calc`, `main.tex:491-496`).**
Let `φ` be a QFNRA formula in `n` variables, `i = m + 1 ≤ n`, `P₁, …, Pₖ ⊆ ℚ[x₁, …, xᵢ]`,
`s ∈ ℝᵐ`, and `s'₁, …, s'ₖ ∈ ℝ` such that `{s} × ℝ ⊆ ⋃ j, S(Pⱼ, (s, s'ⱼ))` and each cell
`S(Pⱼ, (s, s'ⱼ))` is UNSAT for `φ`. Then for any covering projection operator `proj`, the
projected cell `S(proj(P₁, …, Pₖ, s, s'₁, …, s'ₖ), s)` is UNSAT for `φ`. -/
theorem calc_unsat_of_isCoveringProjOperator
    {proj : ∀ {m k : ℕ}, (Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ)) →
      (Fin m → ℝ) → (Fin k → ℝ) → Finset (MvPolynomial (Fin m) ℚ)}
    (hproj : IsCoveringProjOperator proj)
    {n m k : ℕ} (hi : m + 1 ≤ n) (φ : Formula n)
    (P : Fin k → Finset (MvPolynomial (Fin (m + 1)) ℚ))
    (s : Fin m → ℝ) (s' : Fin k → ℝ)
    (hcov : cylinderSet ({s} : Set (Fin m → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))
    (hunsat : ∀ j, IsUnsat φ hi
      (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) :
    IsUnsat φ (Nat.le_of_succ_le hi) (maxSignInvariantCell (proj P s s' : Set _) s) :=
  ((isUnsat_iUnion hunsat).mono (hproj P s s' hcov)).of_cylinderSet

end Papers.arxiv_2306_16757
