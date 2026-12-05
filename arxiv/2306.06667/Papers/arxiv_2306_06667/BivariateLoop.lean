module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Doron Gepner,
   "Relationship between two Calabi--Yau orbifolds arising as hyper--surfaces in a quotient of
   the same weighted projective space", arXiv:2306.06667 (v1), https://arxiv.org/abs/2306.06667v1,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116313. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.Orbifold

import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# General Fermat Key Equations and Bivariate Loop-to-Fermat Correspondence

Formalization of Section 2 of Belavin and Gepner (`arXiv:2306.06667v1`, `main.tex:151-270`):
1. Equivalence between the Fermat Key equations (`main.tex:213-220`) and equality of
   $W_1^0(f_a(y))$ with a chiral deformation of $W_2^0(y) = \sum_i y_i^{A_i}$, Jacobian derivative
   bridge, weak Key equation, weighted hypersurface isomorphism, and equation-to-parameter count.
2. General bivariate loop-to-Fermat resonance correspondence
   $x_1^{n-1} x_2 + x_2^{n-1} x_1 \mapsto y_1^n + y_2^n + \text{moduli}$ for all $n \ge 3$ over
   algebraically closed fields of characteristic $0$.

## Main declarations

- `Papers.arxiv_2306_06667.chiralExponents`, `Papers.arxiv_2306_06667.chiralExponents_def`,
  `Papers.arxiv_2306_06667.SatisfiesFermatKeyEqs`,
  `Papers.arxiv_2306_06667.fermat_keyEquation_iff`,
  `Papers.arxiv_2306_06667.weightedHypersurfaceIsoOfFermatKeyEqs`,
  `Papers.arxiv_2306_06667.fermatKeyEqs_count_eq_resonanceParamCount`: Fermat Key equations,
  moduli deformation equivalence, and parameter count (`main.tex:204-234`).
- `Papers.arxiv_2306_06667.bivariateLoopPoly`, `Papers.arxiv_2306_06667.bivariateLoopPoly_def`,
  `Papers.arxiv_2306_06667.bivariateFermatPoly`,
  `Papers.arxiv_2306_06667.bivariateFermatPoly_def`,
  `Papers.arxiv_2306_06667.bivariateLoopKeyPoly₁`,
  `Papers.arxiv_2306_06667.bivariateLoopKeyPoly₁_def`,
  `Papers.arxiv_2306_06667.bivariateLoopKeyPoly₂`,
  `Papers.arxiv_2306_06667.bivariateLoopKeyPoly₂_def`,
  `Papers.arxiv_2306_06667.exists_symBivariate_keyEqs_solution`,
  `Papers.arxiv_2306_06667.exists_algEquiv_bivariateLoop_to_fermat`: bivariate loop
  polynomials, Key equations $q_1 = q_2 = 0$, and general existence for all $n \ge 3$.

## Source correspondence

- `main.tex` (`arXiv:2306.06667v1`, Section 2, lines 151--270).

## Formalization Notes

None in this module (explicit $n = 4$ and suspended dimension errata are formalized in
`Papers.arxiv_2306_06667.SingularityCorrespondence`).
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory AlgebraicGeometry MvPolynomial

section GeneralFermatKeyEquation

/-- Chiral-ring (moduli) exponent set for $\sum_i y_i^{A_i}$ of weighted degree $d$:
$\{e \in \mathbb{N}^m : \sum_j e_j w_j = d,\, \forall i,\, e_i \le A_i - 2\}$ (`main.tex:230-234`).
-/
def chiralExponents {m : ℕ} (A w : Fin m → ℕ) (d : ℕ) : Finset (Fin m → ℕ) :=
  (weightedMonomialFinsetOfWeights w d).filter fun e ↦ ∀ i : Fin m, e i ≤ A i - 2

/-- Definitional unfolding of `chiralExponents`. -/
theorem chiralExponents_def {m : ℕ} (A w : Fin m → ℕ) (d : ℕ) :
    chiralExponents A w d =
      (weightedMonomialFinsetOfWeights w d).filter fun e ↦ ∀ i : Fin m, e i ≤ A i - 2 := by
  rfl

/-- Membership characterization of `chiralExponents` for positive weights $w_i \ge 1$. -/
@[simp, grind =] theorem mem_chiralExponents_iff {m : ℕ} {A w : Fin m → ℕ}
    (hw : ∀ i : Fin m, 1 ≤ w i) {d : ℕ} {e : Fin m → ℕ} :
    e ∈ chiralExponents A w d ↔ weightedDegree w e = d ∧ ∀ i : Fin m, e i ≤ A i - 2 := by
  rw [chiralExponents_def, Finset.mem_filter, mem_weightedMonomialFinsetOfWeights_iff hw]

/-- System of Fermat Key equations (12)--(13) (`main.tex:213-220`) for $f_a$ applied to $W_1^0$
targeting $W_2^0 = \sum_{i=0}^{m-1} y_i^{A_i}$. -/
def SatisfiesFermatKeyEqs {K : Type*} [CommRing K] {m : ℕ} (w A : Fin m → ℕ)
    (a : Fin m → (Fin m → ℕ) → K) (W₁₀ : MvPolynomial (Fin m) K) : Prop :=
  (∀ i : Fin m,
    tupleCoeff (resonanceAlgHom w a W₁₀) (fun j ↦ if j = i then A i else 0) = 1) ∧
  (∀ i : Fin m, ∀ e ∈ nonDiagResonanceExponents w i,
    tupleCoeff (resonanceAlgHom w a W₁₀)
      (fun j ↦ (if j = i then A i - 1 else 0) + e j) = 0)

/-- Characterization of `SatisfiesFermatKeyEqs`. -/
@[simp, grind =] theorem satisfiesFermatKeyEqs_iff {K : Type*} [CommRing K] {m : ℕ}
    (w A : Fin m → ℕ) (a : Fin m → (Fin m → ℕ) → K) (W₁₀ : MvPolynomial (Fin m) K) :
    SatisfiesFermatKeyEqs w A a W₁₀ ↔
      (∀ i : Fin m,
        tupleCoeff (resonanceAlgHom w a W₁₀) (fun j ↦ if j = i then A i else 0) = 1) ∧
      (∀ i : Fin m, ∀ e ∈ nonDiagResonanceExponents w i,
        tupleCoeff (resonanceAlgHom w a W₁₀)
          (fun j ↦ (if j = i then A i - 1 else 0) + e j) = 0) :=
  Iff.rfl

private lemma monomialOfTuple_single {K : Type*} [CommSemiring K] {m : ℕ} (i : Fin m) (k : ℕ) :
    (X i : MvPolynomial (Fin m) K) ^ k = monomialOfTuple K (fun j ↦ if j = i then k else 0) := by
  classical
  rw [monomialOfTuple_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Derivative bridge (`main.tex:219`): $J_{n,i}(y)\,\partial_i W_2^0(y) =
A_i \cdot y^{(A_i - 1)\delta_i + e}$ for $W_2^0 = \sum_i y_i^{A_i}$. -/
theorem jacobianResonanceGen_brieskornPham {K : Type*} [CommRing K] {m : ℕ}
    (A : Fin m → ℕ) (i : Fin m) (e : Fin m → ℕ) :
    jacobianResonanceGen (brieskornPham A : MvPolynomial (Fin m) K) i e =
      C (A i : K) * monomialOfTuple K (fun j ↦ (if j = i then A i - 1 else 0) + e j) := by
  classical
  rw [jacobianResonanceGen_def, pderiv_brieskornPham, monomialOfTuple_single]
  have hsum : (fun j ↦ (if j = i then A i - 1 else 0) + e j) =
      e + (fun j ↦ if j = i then A i - 1 else 0) := funext fun _ ↦ Nat.add_comm _ _
  rw [hsum, monomialOfTuple_add]; ring

/-- When `(A i : K) ≠ 0` in a field $K$, eq. (13) matches vanishing of the coefficient of
$\partial_i W_2^0 \cdot J_{n,i}$ (`main.tex:219`). -/
theorem tupleCoeff_eq_zero_iff_coeff_jacobianResonanceGen {K : Type*} [Field K] {m : ℕ}
    {A : Fin m → ℕ} {i : Fin m} (hAi : (A i : K) ≠ 0) (W : MvPolynomial (Fin m) K)
    (e : Fin m → ℕ) :
    tupleCoeff W (fun j ↦ (if j = i then A i - 1 else 0) + e j) = 0 ↔
      (A i : K) * tupleCoeff W (fun j ↦ (if j = i then A i - 1 else 0) + e j) = 0 := by
  rw [mul_eq_zero, or_iff_right hAi]

/-- `brieskornPham A` is $w$-weighted homogeneous of degree $d$ when `∀ i, A i * w i = d`. -/
theorem isWeightedHomogeneous_brieskornPham {K : Type*} [CommSemiring K] {m d : ℕ}
    {w A : Fin m → ℕ} (hdeg : ∀ i : Fin m, A i * w i = d) :
    (brieskornPham A : MvPolynomial (Fin m) K).IsWeightedHomogeneous w d := by
  classical
  rw [brieskornPham_def]
  refine Submodule.sum_mem (weightedHomogeneousSubmodule K w d) fun i _ ↦ ?_
  have hwt : weightedDegree w (fun j ↦ if j = i then A i else 0) = d := by
    rw [weightedDegree_apply, Finset.sum_eq_single i]
    · simp [hdeg i]
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [monomialOfTuple_single, ← hwt]; exact isWeightedHomogeneous_monomialOfTuple K w _

/-- Any chiral-ring deformation of `brieskornPham A` is $w$-weighted homogeneous of degree $d$. -/
theorem isWeightedHomogeneous_fermatDeformation {K : Type*} [CommSemiring K] {m d : ℕ}
    {w A : Fin m → ℕ} (hw : ∀ i : Fin m, 1 ≤ w i) (hdeg : ∀ i : Fin m, A i * w i = d)
    (φ : (Fin m → ℕ) → K) :
    ((brieskornPham A : MvPolynomial (Fin m) K) +
      ∑ e ∈ chiralExponents A w d, C (φ e) * monomialOfTuple K e).IsWeightedHomogeneous w d := by
  refine (isWeightedHomogeneous_brieskornPham hdeg).add
    (Submodule.sum_mem (weightedHomogeneousSubmodule K w d) fun e he ↦ ?_)
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ (φ e)
    (((mem_chiralExponents_iff hw).mp he).1 ▸ isWeightedHomogeneous_monomialOfTuple K w e)

private lemma brieskornPham_eq_sum_monomialOfTuple {K : Type*} [CommSemiring K] {m : ℕ}
    (A : Fin m → ℕ) :
    (brieskornPham A : MvPolynomial (Fin m) K) =
      ∑ i : Fin m, monomialOfTuple K (fun j ↦ if j = i then A i else 0) := by
  rw [brieskornPham_def]
  exact Finset.sum_congr rfl fun i _ ↦ monomialOfTuple_single i (A i)

private lemma tupleCoeff_brieskornPham_diag {K : Type*} [CommSemiring K] {m : ℕ} {A : Fin m → ℕ}
    (hA : ∀ i : Fin m, 2 ≤ A i) (i : Fin m) :
    tupleCoeff (brieskornPham A : MvPolynomial (Fin m) K) (fun j ↦ if j = i then A i else 0) =
      1 := by
  classical
  rw [brieskornPham_eq_sum_monomialOfTuple, tupleCoeff_sum, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; rw [tupleCoeff_monomialOfTuple, ite_eq_right_iff]; intro hfun
    have hk := congrFun hfun k; simp only [↓reduceIte, hki] at hk; have := hA k; omega
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma tupleCoeff_brieskornPham_of_ne {K : Type*} [CommSemiring K] {m : ℕ}
    (A : Fin m → ℕ) {f : Fin m → ℕ} (hno : ∀ i : Fin m, f ≠ fun j ↦ if j = i then A i else 0) :
    tupleCoeff (brieskornPham A : MvPolynomial (Fin m) K) f = 0 := by
  classical
  rw [brieskornPham_eq_sum_monomialOfTuple, tupleCoeff_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [tupleCoeff_monomialOfTuple, ite_eq_right_iff]
    exact fun heq ↦ False.elim (hno i heq.symm)

private lemma tupleCoeff_chiral_sum_mem {K : Type*} [CommSemiring K] {m d : ℕ}
    {A w : Fin m → ℕ} (φ : (Fin m → ℕ) → K) {f : Fin m → ℕ} (hf : f ∈ chiralExponents A w d) :
    tupleCoeff (∑ e ∈ chiralExponents A w d, C (φ e) * monomialOfTuple K e) f = φ f := by
  classical
  rw [tupleCoeff_sum, Finset.sum_eq_single f]
  · simp
  · intro e _ hef; simp [hef]
  · intro hnf; exact False.elim (hnf hf)

private lemma tupleCoeff_chiral_sum_notMem {K : Type*} [CommSemiring K] {m d : ℕ}
    {A w : Fin m → ℕ} (φ : (Fin m → ℕ) → K) {f : Fin m → ℕ} (hf : f ∉ chiralExponents A w d) :
    tupleCoeff (∑ e ∈ chiralExponents A w d, C (φ e) * monomialOfTuple K e) f = 0 := by
  classical
  rw [tupleCoeff_sum]
  exact Finset.sum_eq_zero fun e he ↦ by simp [show e ≠ f from fun h ↦ hf (h ▸ he)]

private lemma not_exists_fermat_of_shifted {m : ℕ} {A : Fin m → ℕ} (hA : ∀ i : Fin m, 2 ≤ A i)
    {i : Fin m} {e : Fin m → ℕ} (hne : e ≠ diagExponent i) :
    ∀ k : Fin m, (fun j ↦ (if j = i then A i - 1 else 0) + e j) ≠
        fun j ↦ if j = k then A k else 0 := by
  intro k hfk
  by_cases hki : k = i
  · subst hki; apply hne; ext j; have hfj := congrFun hfk j
    rw [diagExponent_apply]; split_ifs at hfj ⊢ <;> have := hA k <;> omega
  · have hfi := congrFun hfk i; simp only [↓reduceIte, Ne.symm hki] at hfi; have := hA i; omega

/-- Explicit deformation identity under `SatisfiesFermatKeyEqs`: when eqs. (12)--(13) hold,
`resonanceAlgHom w a W₁₀` equals `brieskornPham A + ∑ e ∈ chiralExponents A w d, ...`. -/
theorem resonanceAlgHom_eq_fermatDeformation {K : Type*} [CommRing K] {m d : ℕ}
    {w A : Fin m → ℕ} (hw : ∀ i : Fin m, 1 ≤ w i) (hA : ∀ i : Fin m, 2 ≤ A i)
    (hdeg : ∀ i : Fin m, A i * w i = d) {a : Fin m → (Fin m → ℕ) → K}
    {W₁₀ : MvPolynomial (Fin m) K} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hkey : SatisfiesFermatKeyEqs w A a W₁₀) :
    resonanceAlgHom w a W₁₀ = (brieskornPham A : MvPolynomial (Fin m) K) +
      ∑ e ∈ chiralExponents A w d,
        C (tupleCoeff (resonanceAlgHom w a W₁₀) e) * monomialOfTuple K e := by
  classical
  let W := resonanceAlgHom w a W₁₀
  let φ : (Fin m → ℕ) → K := tupleCoeff W
  have hW_hom := isWeightedHomogeneous_resonanceAlgHom hw a hW₁₀
  have hR_hom := isWeightedHomogeneous_fermatDeformation (K := K) hw hdeg φ
  refine mvPolynomial_ext_tupleCoeff fun f ↦ ?_
  by_cases hwt : weightedDegree w f = d
  · rw [tupleCoeff_add]
    by_cases hf_chiral : f ∈ chiralExponents A w d
    · have hno : ∀ i : Fin m, f ≠ fun j ↦ if j = i then A i else 0 := by
        rintro i rfl; have hle := ((mem_chiralExponents_iff hw).mp hf_chiral).2 i
        have := hA i; simp at hle; omega
      rw [tupleCoeff_brieskornPham_of_ne A hno, tupleCoeff_chiral_sum_mem φ hf_chiral, zero_add]
    · have hge : ∃ i : Fin m, A i - 1 ≤ f i := by
        by_contra hlt; push Not at hlt
        exact hf_chiral ((mem_chiralExponents_iff hw).mpr ⟨hwt, fun i ↦ by have := hlt i; omega⟩)
      obtain ⟨i, hi⟩ := hge
      let e : Fin m → ℕ := fun j ↦ if j = i then f i - (A i - 1) else f j
      have hf_eq : f = fun j ↦ (if j = i then A i - 1 else 0) + e j := by
        ext j; by_cases hji : j = i
        · subst hji; simp only [e, ↓reduceIte]; omega
        · simp [e, hji]
      have hwe : weightedDegree w e = w i := by
        have hsf := Finset.add_sum_erase Finset.univ (fun k ↦ f k * w k) (Finset.mem_univ i)
        have hse := Finset.add_sum_erase Finset.univ (fun k ↦ e k * w k) (Finset.mem_univ i)
        have her : ∑ k ∈ Finset.univ.erase i, e k * w k =
            ∑ k ∈ Finset.univ.erase i, f k * w k :=
          Finset.sum_congr rfl fun k hk ↦ by simp [e, Finset.ne_of_mem_erase hk]
        rw [weightedDegree_apply] at hwt ⊢
        have hAi := hA i; have hdi := hdeg i
        have hsub : (A i - 1) * w i + w i = A i * w i := by rw [← Nat.add_one_mul]; congr 1; omega
        have hei : e i * w i = (f i - (A i - 1)) * w i := by simp [e]
        have hmul : (f i - (A i - 1)) * w i + (A i - 1) * w i = f i * w i := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hi]
        omega
      have he_mem : e ∈ resonanceExponents w i := (mem_resonanceExponents_iff hw).mpr hwe
      rw [tupleCoeff_chiral_sum_notMem φ hf_chiral, add_zero]
      by_cases he_diag : e = diagExponent i
      · have hf_diag : f = fun j ↦ if j = i then A i else 0 := by
          ext j; have h1 := congrFun hf_eq j; have h2 := congrFun he_diag j
          rw [h1, h2, diagExponent_apply]; split_ifs <;> have := hA i <;> omega
        rw [hf_diag, tupleCoeff_brieskornPham_diag hA i]; exact hkey.1 i
      · have he_nonDiag := (mem_nonDiagResonanceExponents_iff w i e).mpr ⟨he_diag, he_mem⟩
        have hno : ∀ k : Fin m, f ≠ fun j ↦ if j = k then A k else 0 := by
          rw [hf_eq]; exact not_exists_fermat_of_shifted hA he_diag
        rw [tupleCoeff_brieskornPham_of_ne A hno, hf_eq]; exact hkey.2 i e he_nonDiag
  · rw [tupleCoeff_eq_zero_of_weightedDegree_ne hW_hom hwt,
      tupleCoeff_eq_zero_of_weightedDegree_ne hR_hom hwt]

/-- **Equivalence for the Fermat Key equations (`main.tex:213-234`)**: under positive weights
$w_i \ge 1$, exponents $A_i \ge 2$ with $A_i w_i = d$, and $W_1^0$ $w$-weighted homogeneous of
degree $d$, `SatisfiesFermatKeyEqs` holds iff $W_1^0(f_a(y))$ equals $\sum_i y_i^{A_i}$ plus a
chiral-ring combination $\sum_{e} \varphi_e y^e$ ($e_i \le A_i - 2$). -/
theorem fermat_keyEquation_iff {K : Type*} [CommRing K] {m d : ℕ} {w A : Fin m → ℕ}
    (hw : ∀ i : Fin m, 1 ≤ w i) (hA : ∀ i : Fin m, 2 ≤ A i)
    (hdeg : ∀ i : Fin m, A i * w i = d) (a : Fin m → (Fin m → ℕ) → K)
    {W₁₀ : MvPolynomial (Fin m) K} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d) :
    SatisfiesFermatKeyEqs w A a W₁₀ ↔
      ∃ φ : (Fin m → ℕ) → K, resonanceAlgHom w a W₁₀ =
        (brieskornPham A : MvPolynomial (Fin m) K) +
          ∑ e ∈ chiralExponents A w d, C (φ e) * monomialOfTuple K e := by
  classical
  refine ⟨fun hkey ↦ ⟨tupleCoeff (resonanceAlgHom w a W₁₀),
    resonanceAlgHom_eq_fermatDeformation hw hA hdeg hW₁₀ hkey⟩, ?_⟩
  rintro ⟨φ, heq⟩
  refine ⟨fun i ↦ ?_, fun i e he ↦ ?_⟩
  · have hnot : (fun j ↦ if j = i then A i else 0) ∉ chiralExponents A w d := fun hm ↦ by
      have hle := ((mem_chiralExponents_iff hw).mp hm).2 i; have := hA i; simp at hle; omega
    rw [heq, tupleCoeff_add, tupleCoeff_brieskornPham_diag hA i,
      tupleCoeff_chiral_sum_notMem φ hnot, add_zero]
  · have hnot : (fun j ↦ (if j = i then A i - 1 else 0) + e j) ∉ chiralExponents A w d :=
      fun hm ↦ by
        have hle := ((mem_chiralExponents_iff hw).mp hm).2 i; have := hA i; simp at hle; omega
    have hno := not_exists_fermat_of_shifted hA ((mem_nonDiagResonanceExponents_iff w i e).mp he).1
    rw [heq, tupleCoeff_add, tupleCoeff_brieskornPham_of_ne A hno,
      tupleCoeff_chiral_sum_notMem φ hnot, zero_add]

/-- Fermat Key equations imply the weak Key equation `SatisfiesWeakKeyEquation`. -/
theorem satisfiesWeakKeyEquation_of_fermatKeyEqs {K : Type*} [CommRing K] {m d : ℕ}
    {w A : Fin m → ℕ} (hw : ∀ i : Fin m, 1 ≤ w i) (hA : ∀ i : Fin m, 2 ≤ A i)
    (hdeg : ∀ i : Fin m, A i * w i = d) {a : Fin m → (Fin m → ℕ) → K}
    {W₁₀ : MvPolynomial (Fin m) K} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hkey : SatisfiesFermatKeyEqs w A a W₁₀) :
    SatisfiesWeakKeyEquation w a W₁₀ (brieskornPham A)
      ((brieskornPham A : MvPolynomial (Fin m) K) +
        ∑ e ∈ chiralExponents A w d,
          C (tupleCoeff (resonanceAlgHom w a W₁₀) e) * monomialOfTuple K e) := by
  rw [satisfiesWeakKeyEquation_iff,
    ← resonanceAlgHom_eq_fermatDeformation hw hA hdeg hW₁₀ hkey, sub_self]
  exact Ideal.zero_mem _

/-- Weighted hypersurface scheme isomorphism induced by a solution to the Fermat Key equations
when weights are positive and pairwise distinct and diagonal resonance coefficients are nonzero. -/
noncomputable def weightedHypersurfaceIsoOfFermatKeyEqs {K : Type*} [Field K] {m d : ℕ}
    {w A : Fin m → ℕ} (hw : ∀ i : Fin m, 1 ≤ w i) (hinj : Function.Injective w)
    (hA : ∀ i : Fin m, 2 ≤ A i) (hdeg : ∀ i : Fin m, A i * w i = d)
    {a : Fin m → (Fin m → ℕ) → K} (hu : ∀ i : Fin m, a i (diagExponent i) ≠ 0)
    {W₁₀ : MvPolynomial (Fin m) K} (hW₁₀ : W₁₀.IsWeightedHomogeneous w d)
    (hkey : SatisfiesFermatKeyEqs w A a W₁₀) :
    weightedHypersurface K w
        ((brieskornPham A : MvPolynomial (Fin m) K) +
          ∑ e ∈ chiralExponents A w d,
            C (tupleCoeff (resonanceAlgHom w a W₁₀) e) * monomialOfTuple K e)
        (isWeightedHomogeneous_fermatDeformation hw hdeg _) ≅
      weightedHypersurface K w W₁₀ hW₁₀ :=
  weightedHypersurfaceIsoOfResonance K hw hinj a hu hW₁₀
    (isWeightedHomogeneous_fermatDeformation hw hdeg _)
    (resonanceAlgHom_eq_fermatDeformation hw hA hdeg hW₁₀ hkey)

/-- Equation count equals unknown count (`main.tex:223-224`):
$\sum_i (1 + |\mathcal{R}_i(w) \setminus \{\delta_i\}|) = N = \sum_i |\mathcal{R}_i(w)|$. -/
theorem fermatKeyEqs_count_eq_resonanceParamCount {m : ℕ} {w : Fin m → ℕ}
    (hw : ∀ i : Fin m, 1 ≤ w i) :
    ∑ i : Fin m, (1 + (nonDiagResonanceExponents w i).card) = resonanceParamCount w := by
  rw [resonanceParamCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : nonDiagResonanceExponents w i = (resonanceExponents w i).erase (diagExponent i) := by
    ext e; rw [mem_nonDiagResonanceExponents_iff, Finset.mem_erase]
  rw [heq, add_comm, Finset.card_erase_add_one (diagExponent_mem_resonanceExponents hw i)]

end GeneralFermatKeyEquation

section BivariateLoopToFermat

/-- Bivariate loop polynomial $W_1(x_1, x_2) = x_1^{n-1} x_2 + x_2^{n-1} x_1$ (`main.tex:238`). -/
noncomputable def bivariateLoopPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin 2) K :=
  X 0 ^ (n - 1) * X 1 + X 1 ^ (n - 1) * X 0

/-- Definitional unfolding of `bivariateLoopPoly`. -/
theorem bivariateLoopPoly_def (K : Type*) [CommSemiring K] (n : ℕ) :
    bivariateLoopPoly K n = X 0 ^ (n - 1) * X 1 + X 1 ^ (n - 1) * X 0 := by rfl

/-- Bivariate Fermat polynomial $W_2(y_1, y_2) = y_1^n + y_2^n$ (`main.tex:247`). -/
noncomputable def bivariateFermatPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin 2) K :=
  brieskornPham (fun _ : Fin 2 ↦ n)

/-- Definitional unfolding of `bivariateFermatPoly`. -/
theorem bivariateFermatPoly_def (K : Type*) [CommSemiring K] (n : ℕ) :
    bivariateFermatPoly K n = brieskornPham (fun _ : Fin 2 ↦ n) := by rfl

/-- Explicit sum form $y_1^n + y_2^n$ of `bivariateFermatPoly`. -/
theorem bivariateFermatPoly_eq (K : Type*) [CommSemiring K] (n : ℕ) :
    bivariateFermatPoly K n = X 0 ^ n + X 1 ^ n := by
  rw [bivariateFermatPoly_def, brieskornPham_def, Fin.sum_univ_two]

/-- `bivariateLoopPoly K n` is homogeneous of degree `n` for `1 ≤ n`. -/
theorem isHomogeneous_bivariateLoopPoly (K : Type*) [CommSemiring K] {n : ℕ} (hn : 1 ≤ n) :
    (bivariateLoopPoly K n).IsHomogeneous n := by
  have h1 : (X (0 : Fin 2) ^ (n - 1) * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous n := by
    rw [← Nat.sub_add_cancel hn]; exact (isHomogeneous_X_pow 0 (n - 1)).mul (isHomogeneous_X K 1)
  have h2 : (X (1 : Fin 2) ^ (n - 1) * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous n := by
    rw [← Nat.sub_add_cancel hn]; exact (isHomogeneous_X_pow 1 (n - 1)).mul (isHomogeneous_X K 0)
  exact h1.add h2

/-- `bivariateLoopPoly K n` is weighted homogeneous of degree `n` for weights `(1, 1)`. -/
theorem isWeightedHomogeneous_bivariateLoopPoly (K : Type*) [CommSemiring K] {n : ℕ}
    (hn : 1 ≤ n) :
    (bivariateLoopPoly K n).IsWeightedHomogeneous (fun _ : Fin 2 ↦ 1) n :=
  isHomogeneous_bivariateLoopPoly K hn

/-- `bivariateFermatPoly K n` is homogeneous of degree `n`. -/
theorem isHomogeneous_bivariateFermatPoly (K : Type*) [CommSemiring K] (n : ℕ) :
    (bivariateFermatPoly K n).IsHomogeneous n :=
  isWeightedHomogeneous_brieskornPham (w := fun _ ↦ 1) fun _ ↦ mul_one n

/-- Symmetric bivariate resonance table (`main.tex:243`) mapping
$x_1 \mapsto \alpha y_1 + \beta y_2$, $x_2 \mapsto \alpha y_2 + \beta y_1$. -/
def symBivariateResonance {K : Type*} [Zero K] (α β : K) (i : Fin 2) (e : Fin 2 → ℕ) : K :=
  if e = diagExponent i then α else if e = diagExponent (1 - i) then β else 0

private lemma resonanceExponents_finTwo_one (i : Fin 2) :
    resonanceExponents (fun _ : Fin 2 ↦ 1) i = {diagExponent 0, diagExponent 1} := by
  classical
  ext e
  rw [mem_resonanceExponents_iff (w := fun _ : Fin 2 ↦ 1) (fun _ ↦ le_rfl),
    weightedDegree_apply, Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
  simp only [mul_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have h01 : (e 0 = 1 ∧ e 1 = 0) ∨ (e 0 = 0 ∧ e 1 = 1) := by omega
  rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [left; right] <;> ext j <;> fin_cases j <;> simp [h0, h1]

private lemma diagExponent_zero_ne_one : (diagExponent (0 : Fin 2)) ≠ diagExponent 1 := by
  intro h; have := congrFun h 0; simp at this

@[simp, grind =] theorem resonancePoly_symBivariateResonance_zero {K : Type*} [CommSemiring K]
    (α β : K) :
    resonancePoly (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) 0 = C α * X 0 + C β * X 1 := by
  rw [resonancePoly_def, resonanceExponents_finTwo_one, Finset.sum_pair diagExponent_zero_ne_one]
  simp [symBivariateResonance, diagExponent_zero_ne_one.symm]

@[simp, grind =] theorem resonancePoly_symBivariateResonance_one {K : Type*} [CommSemiring K]
    (α β : K) :
    resonancePoly (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) 1 = C α * X 1 + C β * X 0 := by
  rw [resonancePoly_def, resonanceExponents_finTwo_one, Finset.sum_pair diagExponent_zero_ne_one]
  simp [symBivariateResonance, diagExponent_zero_ne_one, add_comm]

/-- Action of `resonanceAlgHom (fun _ ↦ 1) (symBivariateResonance α β)` agrees with `aeval`. -/
theorem resonanceAlgHom_symBivariateResonance {K : Type*} [CommSemiring K] (α β : K) :
    resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) =
      aeval ![C α * X 0 + C β * X 1, C α * X 1 + C β * X 0] :=
  algHom_ext fun i ↦ by fin_cases i <;> simp

/-- Invertible $K$-algebra equivalence induced by `symBivariateResonance α β` whenever
$\alpha^2 - \beta^2 \neq 0$. -/
noncomputable def symBivariateAlgEquiv {K : Type*} [Field K] {α β : K}
    (hdet : α ^ 2 - β ^ 2 ≠ 0) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let d := α ^ 2 - β ^ 2
  let f₀ : MvPolynomial (Fin 2) K := C α * X 0 + C β * X 1
  let f₁ : MvPolynomial (Fin 2) K := C α * X 1 + C β * X 0
  let g₀ : MvPolynomial (Fin 2) K := C (d⁻¹ * α) * X 0 - C (d⁻¹ * β) * X 1
  let g₁ : MvPolynomial (Fin 2) K := C (d⁻¹ * α) * X 1 - C (d⁻¹ * β) * X 0
  AlgEquiv.ofAlgHom (aeval ![f₀, f₁]) (aeval ![g₀, g₁])
    (algHom_ext fun i ↦ by
      fin_cases i
      · change aeval ![f₀, f₁] (aeval ![g₀, g₁] (X 0)) = X 0
        rw [aeval_X]
        simp only [g₀, f₀, f₁, map_sub, map_mul, aeval_C, algebraMap_eq, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (C d⁻¹ * C α * (C α * X 0 + C β * X 1) -
            C d⁻¹ * C β * (C α * X 1 + C β * X 0) : MvPolynomial (Fin 2) K) =
          C (d * d⁻¹) * X 0 by simp only [d, map_mul, map_sub, map_pow]; ring]
        rw [mul_inv_cancel₀ hdet, map_one, one_mul]
      · change aeval ![f₀, f₁] (aeval ![g₀, g₁] (X 1)) = X 1
        rw [aeval_X]
        simp only [g₁, f₀, f₁, map_sub, map_mul, aeval_C, algebraMap_eq, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (C d⁻¹ * C α * (C α * X 1 + C β * X 0) -
            C d⁻¹ * C β * (C α * X 0 + C β * X 1) : MvPolynomial (Fin 2) K) =
          C (d * d⁻¹) * X 1 by simp only [d, map_mul, map_sub, map_pow]; ring]
        rw [mul_inv_cancel₀ hdet, map_one, one_mul])
    (algHom_ext fun i ↦ by
      fin_cases i
      · change aeval ![g₀, g₁] (aeval ![f₀, f₁] (X 0)) = X 0
        rw [aeval_X]
        simp only [f₀, g₀, g₁, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (C α * (C d⁻¹ * C α * X 0 - C d⁻¹ * C β * X 1) +
            C β * (C d⁻¹ * C α * X 1 - C d⁻¹ * C β * X 0) : MvPolynomial (Fin 2) K) =
          C (d⁻¹ * d) * X 0 by simp only [d, map_mul, map_sub, map_pow]; ring]
        rw [inv_mul_cancel₀ hdet, map_one, one_mul]
      · change aeval ![g₀, g₁] (aeval ![f₀, f₁] (X 1)) = X 1
        rw [aeval_X]
        simp only [f₁, g₀, g₁, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show (C α * (C d⁻¹ * C α * X 1 - C d⁻¹ * C β * X 0) +
            C β * (C d⁻¹ * C α * X 0 - C d⁻¹ * C β * X 1) : MvPolynomial (Fin 2) K) =
          C (d⁻¹ * d) * X 1 by simp only [d, map_mul, map_sub, map_pow]; ring]
        rw [inv_mul_cancel₀ hdet, map_one, one_mul])

@[simp, grind =] theorem symBivariateAlgEquiv_apply {K : Type*} [Field K] {α β : K}
    (hdet : α ^ 2 - β ^ 2 ≠ 0) (P : MvPolynomial (Fin 2) K) :
    symBivariateAlgEquiv hdet P =
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) P := by
  rw [resonanceAlgHom_symBivariateResonance]; rfl

/-- Action of `symBivariateAlgEquiv` on `X 0`. -/
theorem symBivariateAlgEquiv_X_zero {K : Type*} [Field K] {α β : K}
    (hdet : α ^ 2 - β ^ 2 ≠ 0) :
    symBivariateAlgEquiv hdet (X 0) = C α * X 0 + C β * X 1 := by simp

/-- Action of `symBivariateAlgEquiv` on `X 1`. -/
theorem symBivariateAlgEquiv_X_one {K : Type*} [Field K] {α β : K}
    (hdet : α ^ 2 - β ^ 2 ≠ 0) :
    symBivariateAlgEquiv hdet (X 1) = C α * X 1 + C β * X 0 := by simp

/-- `symBivariateAlgEquiv` preserves homogeneity of every degree $m$. -/
theorem symBivariateAlgEquiv_isHomogeneous {K : Type*} [Field K] {α β : K}
    (hdet : α ^ 2 - β ^ 2 ≠ 0) {m : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous m) : (symBivariateAlgEquiv hdet P).IsHomogeneous m := by
  rw [symBivariateAlgEquiv_apply]
  exact isWeightedHomogeneous_resonanceAlgHom (fun _ ↦ le_rfl) _ hP

/-- `(symBivariateAlgEquiv hdet).symm` preserves homogeneity of every degree $m$. -/
theorem symBivariateAlgEquiv_symm_isHomogeneous {K : Type*} [Field K] {α β : K}
    (hdet : α ^ 2 - β ^ 2 ≠ 0) {m : ℕ} {P : MvPolynomial (Fin 2) K}
    (hP : P.IsHomogeneous m) : ((symBivariateAlgEquiv hdet).symm P).IsHomogeneous m := by
  have heq : (symBivariateAlgEquiv hdet).symm P =
      aeval ![C ((α ^ 2 - β ^ 2)⁻¹ * α) * X 0 - C ((α ^ 2 - β ^ 2)⁻¹ * β) * X 1,
        C ((α ^ 2 - β ^ 2)⁻¹ * α) * X 1 - C ((α ^ 2 - β ^ 2)⁻¹ * β) * X 0] P := rfl
  rw [heq]; refine isWeightedHomogeneous_aeval (fun i ↦ ?_) hP
  fin_cases i
  · exact ((isWeightedHomogeneous_X K _ 0).C_mul _).sub ((isWeightedHomogeneous_X K _ 1).C_mul _)
  · exact ((isWeightedHomogeneous_X K _ 1).C_mul _).sub ((isWeightedHomogeneous_X K _ 0).C_mul _)

/-- First bivariate Key polynomial $q_1(\alpha, \beta) = \alpha\beta(\alpha^{n-2}+\beta^{n-2})-1$
(`main.tex:256`). -/
def bivariateLoopKeyPoly₁ {K : Type*} [CommRing K] (n : ℕ) (α β : K) : K :=
  α * β * (α ^ (n - 2) + β ^ (n - 2)) - 1

/-- Definitional unfolding of `bivariateLoopKeyPoly₁`. -/
theorem bivariateLoopKeyPoly₁_def {K : Type*} [CommRing K] (n : ℕ) (α β : K) :
    bivariateLoopKeyPoly₁ n α β = α * β * (α ^ (n - 2) + β ^ (n - 2)) - 1 := by rfl

/-- Second bivariate Key polynomial
$q_2(\alpha, \beta) = \alpha^n + \beta^n + (n - 1)(\alpha^{n-2}\beta^2 + \beta^{n-2}\alpha^2)$
(`main.tex:259`). -/
def bivariateLoopKeyPoly₂ {K : Type*} [CommRing K] (n : ℕ) (α β : K) : K :=
  α ^ n + β ^ n + ((n - 1 : ℕ) : K) * (α ^ (n - 2) * β ^ 2 + β ^ (n - 2) * α ^ 2)

/-- Definitional unfolding of `bivariateLoopKeyPoly₂`. -/
theorem bivariateLoopKeyPoly₂_def {K : Type*} [CommRing K] (n : ℕ) (α β : K) :
    bivariateLoopKeyPoly₂ n α β =
      α ^ n + β ^ n + ((n - 1 : ℕ) : K) * (α ^ (n - 2) * β ^ 2 + β ^ (n - 2) * α ^ 2) := by rfl

private lemma monomialOfTuple_finTwo {K : Type*} [CommSemiring K] (a b : ℕ) :
    monomialOfTuple K ![a, b] = X 0 ^ a * X 1 ^ b := by
  rw [monomialOfTuple_eq_prod, Fin.prod_univ_two]; rfl

private lemma tupleCoeff_rename_swap {K : Type*} [CommSemiring K] (P : MvPolynomial (Fin 2) K)
    (a b : ℕ) :
    tupleCoeff (rename (Equiv.swap (0 : Fin 2) 1) P) ![a, b] = tupleCoeff P ![b, a] := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [rename_monomial]; simp only [tupleCoeff_def, coeff_monomial]
    have hiff : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) s =
        Finsupp.equivFunOnFinite.symm ![a, b] ↔
        s = Finsupp.equivFunOnFinite.symm ![b, a] := by
      simp only [Finsupp.ext_iff, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩ <;>
      · have hi := h (Equiv.swap (0 : Fin 2) 1 i); fin_cases i <;> simpa using hi
    split_ifs with h1 h2 <;> simp_all
  | add p q hp hq => simp [tupleCoeff_add, hp, hq]

private lemma tupleCoeff_symBivariate_term {K : Type*} [CommSemiring K] (α β : K) {n : ℕ}
    (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n) :
    tupleCoeff ((C α * X 0 + C β * X 1) ^ (n - 1) * (C α * X 1 + C β * X 0)) ![k, n - k] =
      (if k < n then ((n - 1).choose k : K) * α ^ (k + 1) * β ^ (n - 1 - k) else 0) +
      (if 1 ≤ k then ((n - 1).choose (k - 1) : K) * α ^ (k - 1) * β ^ (n + 1 - k) else 0) := by
  rw [add_pow, Finset.sum_mul, tupleCoeff_sum]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have hsummand : ∀ j ∈ Finset.range n,
      tupleCoeff ((C α * X 0) ^ j * (C β * X 1) ^ (n - 1 - j) *
        ((n - 1).choose j : MvPolynomial (Fin 2) K) * (C α * X 1 + C β * X 0)) ![k, n - k] =
      (if j = k then ((n - 1).choose k : K) * α ^ (k + 1) * β ^ (n - 1 - k) else 0) +
      (if j + 1 = k then ((n - 1).choose (k - 1) : K) * α ^ (k - 1) * β ^ (n + 1 - k)
        else 0) := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hexp : n - 1 - j + 1 = n - j := by omega
    have hpow1 : (C α * X 0) ^ j * (C β * X 1) ^ (n - 1 - j) *
        ((n - 1).choose j : MvPolynomial (Fin 2) K) * (C α * X 1) =
        C (((n - 1).choose j : K) * α ^ (j + 1) * β ^ (n - 1 - j)) *
          monomialOfTuple K ![j, n - j] := by
      rw [monomialOfTuple_finTwo, ← hexp, ← C_eq_natCast, pow_succ]
      simp only [mul_pow, ← C_pow, map_mul]; ring
    have hpow2 : (C α * X 0) ^ j * (C β * X 1) ^ (n - 1 - j) *
        ((n - 1).choose j : MvPolynomial (Fin 2) K) * (C β * X 0) =
        C (((n - 1).choose j : K) * α ^ j * β ^ (n - j)) *
          monomialOfTuple K ![j + 1, n - 1 - j] := by
      rw [monomialOfTuple_finTwo, ← hexp, ← C_eq_natCast, pow_succ]
      simp only [mul_pow, ← C_pow, map_mul]; ring
    rw [mul_add, tupleCoeff_add, hpow1, hpow2, tupleCoeff_C_mul, tupleCoeff_C_mul,
      tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple]
    have hiff1 : (![j, n - j] : Fin 2 → ℕ) = ![k, n - k] ↔ j = k :=
      ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by subst h; rfl⟩
    have hiff2 : (![j + 1, n - 1 - j] : Fin 2 → ℕ) = ![k, n - k] ↔ j + 1 = k := by
      refine ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ ?_⟩
      ext idx; fin_cases idx
      · simpa using h
      · dsimp; omega
    simp only [hiff1, hiff2]
    congr 1
    · split_ifs with hjk <;> [subst hjk; skip] <;> ring
    · split_ifs with hjk
      · have hj' : j = k - 1 := by omega
        subst hj'; rw [show n - (k - 1) = n + 1 - k by omega, mul_one]
      · ring
  rw [Finset.sum_congr rfl hsummand, Finset.sum_add_distrib]
  congr 1
  · by_cases hkn : k < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hnk; exact False.elim (hnk (Finset.mem_range.mpr hkn))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn)]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj; simp [show j ≠ k by omega]
  · by_cases hk1 : 1 ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), Finset.sum_eq_single (k - 1)]
      · simp [show k - 1 + 1 = k by omega]
      · intro j _ hjk; simp [show j + 1 ≠ k by omega]
      · intro hnk; exact False.elim (hnk (Finset.mem_range.mpr (by omega)))
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show j + 1 ≠ k by omega]

/-- Exact binomial formula for the coefficient of $y_1^k y_2^{n-k}$ ($k \le n$) in
$W_1(\alpha y_1 + \beta y_2, \alpha y_2 + \beta y_1)$ for any $n \ge 2$. -/
theorem tupleCoeff_bivariateLoop_sym {K : Type*} [CommSemiring K] (α β : K) {n : ℕ}
    (hn : 2 ≤ n) {k : ℕ} (hk : k ≤ n) :
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K n)) ![k, n - k] =
      (if k < n then ((n - 1).choose k : K) * α ^ (k + 1) * β ^ (n - 1 - k) else 0) +
      (if 1 ≤ k then ((n - 1).choose (k - 1) : K) * α ^ (k - 1) * β ^ (n + 1 - k) else 0) +
      ((if n - k < n then ((n - 1).choose (n - k) : K) * α ^ (n - k + 1) * β ^ (k - 1) else 0) +
      (if 1 ≤ n - k then ((n - 1).choose (n - k - 1) : K) * α ^ (n - k - 1) * β ^ (k + 1)
        else 0)) := by
  let T : MvPolynomial (Fin 2) K := (C α * X 0 + C β * X 1) ^ (n - 1) * (C α * X 1 + C β * X 0)
  have hswap : (C α * X 1 + C β * X 0) ^ (n - 1) * (C α * X 0 + C β * X 1) =
      rename (Equiv.swap (0 : Fin 2) 1) T := by
    simp only [T, map_mul, map_pow, map_add, rename_C, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
  have hW : resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K n) = T + rename (Equiv.swap (0 : Fin 2) 1) T := by
    simp only [resonanceAlgHom_symBivariateResonance, bivariateLoopPoly_def, map_add, map_mul,
      map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hswap]
    rfl
  rw [hW, tupleCoeff_add, tupleCoeff_rename_swap, tupleCoeff_symBivariate_term α β hn k hk]
  have h1 : (![n - k, k] : Fin 2 → ℕ) = ![n - k, n - (n - k)] := by
    ext idx; fin_cases idx
    · rfl
    · dsimp; omega
  rw [h1, tupleCoeff_symBivariate_term α β hn (n - k) (Nat.sub_le n k),
    show n - 1 - (n - k) = k - 1 by omega, show n + 1 - (n - k) = k + 1 by omega]

/-- Symmetry of coefficients in $W_1(\alpha y_1 + \beta y_2, \alpha y_2 + \beta y_1)$ under
swapping $y_1 \leftrightarrow y_2$. -/
theorem tupleCoeff_bivariateLoop_swap {K : Type*} [CommSemiring K] (α β : K) (n a b : ℕ) :
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K n)) ![b, a] =
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K n)) ![a, b] := by
  have hswap : rename (Equiv.swap (0 : Fin 2) 1)
      (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
        (bivariateLoopPoly K n)) =
      resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
        (bivariateLoopPoly K n) := by
    simp only [resonanceAlgHom_symBivariateResonance, bivariateLoopPoly_def, map_add, map_mul,
      map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      rename_C, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  conv_lhs => rw [← hswap]
  exact tupleCoeff_rename_swap _ b a

/-- Coefficient formula for $y_1^n$ (`main.tex:256`): $C[W, y_1^n] - 1 = q_1(\alpha, \beta)$. -/
theorem tupleCoeff_bivariateLoop_n_zero {K : Type*} [CommRing K] (α β : K) {n : ℕ}
    (hn : 3 ≤ n) :
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K n)) ![n, 0] - 1 = bivariateLoopKeyPoly₁ n α β := by
  have h := tupleCoeff_bivariateLoop_sym α β (by omega : 2 ≤ n) (le_refl n)
  simp only [Nat.sub_self, lt_irrefl, ↓reduceIte, show 1 ≤ n by omega, show 0 < n by omega,
    show ¬ (1 : ℕ) ≤ 0 by omega, Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_zero_right,
    zero_add, add_zero, show n + 1 - n = 1 by omega, pow_one] at h
  rw [h, show n - 1 = 1 + (n - 2) by omega, bivariateLoopKeyPoly₁_def]; ring

/-- Coefficient formula for $y_1^{n-1} y_2$ (`main.tex:259`): $C[W, y_1^{n-1} y_2] = q_2$. -/
theorem tupleCoeff_bivariateLoop_n_sub_one_one {K : Type*} [CommRing K] (α β : K) {n : ℕ}
    (hn : 3 ≤ n) :
    tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
      (bivariateLoopPoly K n)) ![n - 1, 1] = bivariateLoopKeyPoly₂ n α β := by
  have h := tupleCoeff_bivariateLoop_sym α β (by omega : 2 ≤ n) (Nat.sub_le n 1)
  have hch1 : (n - 1).choose 1 = n - 1 := Nat.choose_one_right (n - 1)
  have hch2 : (n - 1).choose (n - 2) = n - 1 := by
    rw [← Nat.choose_symm (by omega : n - 2 ≤ n - 1), show n - 1 - (n - 2) = 1 by omega,
      Nat.choose_one_right]
  simp only [show n - (n - 1) = 1 by omega, show n - 1 < n by omega, ↓reduceIte,
    show 1 ≤ n - 1 by omega, show 1 < n by omega, le_refl 1, Nat.choose_self, Nat.cast_one,
    one_mul, Nat.sub_self, pow_zero, mul_one, show n - 1 - 1 = n - 2 by omega,
    show n + 1 - (n - 1) = 2 by omega, hch2, hch1, Nat.choose_zero_right,
    show (1 + 1 : ℕ) = 2 by rfl] at h
  rw [h, show n - 1 + 1 = n by omega, bivariateLoopKeyPoly₂_def]; ring

/-- Equivalence between `SatisfiesFermatKeyEqs` and $q_1 = q_2 = 0$ for `symBivariateResonance`. -/
theorem satisfiesFermatKeyEqs_symBivariate_iff {K : Type*} [CommRing K] (α β : K) {n : ℕ}
    (hn : 3 ≤ n) :
    SatisfiesFermatKeyEqs (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ n) (symBivariateResonance α β)
        (bivariateLoopPoly K n) ↔
      bivariateLoopKeyPoly₁ n α β = 0 ∧ bivariateLoopKeyPoly₂ n α β = 0 := by
  have hf0 : (fun j : Fin 2 ↦ if j = 0 then n else 0) = ![n, 0] := by ext j; fin_cases j <;> rfl
  have hf1 : (fun j : Fin 2 ↦ if j = 1 then n else 0) = ![0, n] := by ext j; fin_cases j <;> rfl
  have hs0 : (fun j : Fin 2 ↦ (if j = 0 then n - 1 else 0) + diagExponent 1 j) = ![n - 1, 1] := by
    ext j; fin_cases j <;> simp
  have hs1 : (fun j : Fin 2 ↦ (if j = 1 then n - 1 else 0) + diagExponent 0 j) = ![1, n - 1] := by
    ext j; fin_cases j <;> simp
  rw [satisfiesFermatKeyEqs_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨hq1, hq2⟩ ↦ ⟨fun i ↦ ?_, fun i e he ↦ ?_⟩⟩
  · rw [← tupleCoeff_bivariateLoop_n_zero α β hn, sub_eq_zero, ← hf0]; exact h1 0
  · rw [← tupleCoeff_bivariateLoop_n_sub_one_one α β hn, ← hs0]
    refine h2 0 (diagExponent 1) ?_
    rw [mem_nonDiagResonanceExponents_iff,
      mem_resonanceExponents_iff (w := fun _ : Fin 2 ↦ 1) (fun _ ↦ le_rfl)]
    exact ⟨diagExponent_zero_ne_one.symm, by simp⟩
  · have hq1' := congrArg (· + 1) hq1
    rw [← tupleCoeff_bivariateLoop_n_zero α β hn, sub_add_cancel, zero_add] at hq1'
    fin_cases i
    · change tupleCoeff _ (fun j ↦ if j = 0 then n else 0) = 1; rw [hf0]; exact hq1'
    · change tupleCoeff _ (fun j ↦ if j = 1 then n else 0) = 1
      rw [hf1, tupleCoeff_bivariateLoop_swap]; exact hq1'
  · rw [← tupleCoeff_bivariateLoop_n_sub_one_one α β hn] at hq2
    rw [mem_nonDiagResonanceExponents_iff, resonanceExponents_finTwo_one,
      Finset.mem_insert, Finset.mem_singleton] at he
    fin_cases i
    · rcases he with ⟨hne, rfl | rfl⟩
      · exact False.elim (hne rfl)
      · change tupleCoeff _ (fun j ↦ (if j = 0 then n - 1 else 0) + diagExponent 1 j) = 0
        rw [hs0]; exact hq2
    · rcases he with ⟨hne, rfl | rfl⟩
      · change tupleCoeff _ (fun j ↦ (if j = 1 then n - 1 else 0) + diagExponent 0 j) = 0
        rw [hs1, tupleCoeff_bivariateLoop_swap]; exact hq2
      · exact False.elim (hne rfl)

/-- When $q_1 = q_2 = 0$, the transformed bivariate loop polynomial equals
$y_1^n + y_2^n + \sum_{m=2}^{n-2} \varphi_m y_1^m y_2^{n-m}$. -/
theorem bivariateLoop_eq_fermat_add_chiral_of_keyEqs {K : Type*} [CommRing K] {α β : K} {n : ℕ}
    (hn : 3 ≤ n) (hq1 : bivariateLoopKeyPoly₁ n α β = 0)
    (hq2 : bivariateLoopKeyPoly₂ n α β = 0) :
    resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β) (bivariateLoopPoly K n) =
      bivariateFermatPoly K n + ∑ m ∈ Finset.Icc 2 (n - 2),
        C (tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1) (symBivariateResonance α β)
          (bivariateLoopPoly K n)) ![m, n - m]) * (X 0 ^ m * X 1 ^ (n - m)) := by
  have hkey := (satisfiesFermatKeyEqs_symBivariate_iff α β hn).mpr ⟨hq1, hq2⟩
  conv_lhs => rw [resonanceAlgHom_eq_fermatDeformation (fun _ ↦ le_rfl) (fun _ ↦ by omega)
    (fun _ ↦ mul_one n) (isWeightedHomogeneous_bivariateLoopPoly K (by omega)) hkey]
  rw [bivariateFermatPoly_def]; congr 1; symm
  refine Finset.sum_bij (fun m _ ↦ ![m, n - m]) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm
    rw [mem_chiralExponents_iff (fun _ ↦ le_rfl), weightedDegree_apply, Fin.sum_univ_two]
    refine ⟨by simp; omega, fun i ↦ by fin_cases i <;> simp <;> omega⟩
  · intro m₁ _ m₂ _ h; simpa using congrFun h 0
  · intro e he
    rw [mem_chiralExponents_iff (fun _ ↦ le_rfl), weightedDegree_apply, Fin.sum_univ_two] at he
    obtain ⟨hsum, hle⟩ := he; have hle0 := hle 0; have hle1 := hle 1
    simp only [mul_one] at hsum
    refine ⟨e 0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    ext i; fin_cases i
    · simp
    · dsimp; omega
  · intro m _; rw [monomialOfTuple_finTwo]

private noncomputable def loopRatioPoly (K : Type*) [CommRing K] (n : ℕ) : Polynomial K :=
  Polynomial.C 1 + Polynomial.C ((n - 1 : ℕ) : K) * Polynomial.X ^ 2 +
    Polynomial.C ((n - 1 : ℕ) : K) * Polynomial.X ^ (n - 2) + Polynomial.X ^ n

private lemma eval_loopRatioPoly {K : Type*} [CommRing K] (n : ℕ) (t : K) :
    (loopRatioPoly K n).eval t =
      1 + ((n - 1 : ℕ) : K) * t ^ 2 + ((n - 1 : ℕ) : K) * t ^ (n - 2) + t ^ n := by
  simp [loopRatioPoly]

private lemma natDegree_loopRatioPoly {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (hn : 3 ≤ n) : (loopRatioPoly K n).natDegree = n := by
  have h1 : (Polynomial.C (1 : K) + Polynomial.C ((n - 1 : ℕ) : K) * Polynomial.X ^ 2 +
      Polynomial.C ((n - 1 : ℕ) : K) * Polynomial.X ^ (n - 2)).natDegree ≤ n - 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by omega))))
      ((Polynomial.natDegree_C_mul_X_pow_le _ (n - 2)).trans (by omega)))
  have hlt : (Polynomial.C (1 : K) + Polynomial.C ((n - 1 : ℕ) : K) * Polynomial.X ^ 2 +
      Polynomial.C ((n - 1 : ℕ) : K) * Polynomial.X ^ (n - 2)).natDegree <
      (Polynomial.X ^ n : Polynomial K).natDegree := by rw [Polynomial.natDegree_X_pow]; omega
  rw [loopRatioPoly, Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt,
    Polynomial.natDegree_X_pow]

private lemma loopRatioPoly_of_one_add_pow_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    (hn : 3 ≤ n) {t : K} (ht : 1 + t ^ (n - 2) = 0) :
    (loopRatioPoly K n).eval t = ((n - 2 : ℕ) : K) * (t ^ 2 - 1) := by
  have htn2 : t ^ (n - 2) = -1 := eq_neg_of_add_eq_zero_right ht
  have htn : t ^ n = -t ^ 2 := by rw [show n = 2 + (n - 2) by omega, pow_add, htn2]; ring
  have hcast : ((n - 1 : ℕ) : K) = ((n - 2 : ℕ) : K) + 1 := by
    rw [show n - 1 = n - 2 + 1 by omega, Nat.cast_add, Nat.cast_one]
  rw [eval_loopRatioPoly, htn2, htn, hcast]; ring

private lemma derivative_loopRatioPoly_eval_neg_one {K : Type*} [CommRing K] {n : ℕ}
    (hn : 3 ≤ n) (hodd : Odd n) :
    (loopRatioPoly K n).derivative.eval (-1) = ((n - 2 : ℕ) : K) ^ 2 := by
  have hderiv : (loopRatioPoly K n).derivative =
      Polynomial.C ((n - 1 : ℕ) : K) * (2 * Polynomial.X) +
      Polynomial.C ((n - 1 : ℕ) : K) *
        (Polynomial.C ((n - 2 : ℕ) : K) * Polynomial.X ^ (n - 3)) +
      (n : Polynomial K) * Polynomial.X ^ (n - 1) := by
    simp only [loopRatioPoly, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    rw [show n - 2 - 1 = n - 3 by omega]
    simp only [Polynomial.C_eq_natCast]
    push_cast; ring
  have hev1 : Even (n - 1) := Nat.Odd.sub_odd hodd (by decide : Odd 1)
  have hev3 : Even (n - 3) := Nat.Odd.sub_odd hodd (by decide : Odd 3)
  rw [hderiv]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_natCast,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow, hev1.neg_one_pow,
    hev3.neg_one_pow]
  have h1 : ((n - 1 : ℕ) : K) = ((n - 2 : ℕ) : K) + 1 := by
    rw [← Nat.cast_one (R := K), ← Nat.cast_add (R := K)]
    exact congrArg Nat.cast (by omega)
  have h2 : (n : K) = ((n - 2 : ℕ) : K) + 2 := by
    rw [show (2 : K) = ((2 : ℕ) : K) from rfl, ← Nat.cast_add (R := K)]
    exact congrArg Nat.cast (by omega)
  rw [h1, h2]; ring

/-- Existence of an invertible symmetric resonance solution ($\alpha^2 - \beta^2 \neq 0$,
$q_1 = q_2 = 0$) for ALL $n \ge 3$ over any algebraically closed field of characteristic $0$
(`main.tex:256-270, 322`). -/
theorem exists_symBivariate_keyEqs_solution {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ α β : K, α ^ 2 - β ^ 2 ≠ 0 ∧
      bivariateLoopKeyPoly₁ n α β = 0 ∧ bivariateLoopKeyPoly₂ n α β = 0 := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : ((n - 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1_ne : (loopRatioPoly K n).eval 1 ≠ 0 := by
    rw [eval_loopRatioPoly]; simp only [one_pow, mul_one]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
      show 1 + ((n : K) - 1) + ((n : K) - 1) + 1 = 2 * (n : K) by ring]
    exact mul_ne_zero two_ne_zero hn0
  have ht_root : ∃ t : K, (loopRatioPoly K n).eval t = 0 ∧ t ^ 2 ≠ 1 := by
    rcases Nat.even_or_odd n with hev | hodd
    · have hdeg : (loopRatioPoly K n).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by
          have := natDegree_loopRatioPoly (K := K) hn
          rw [h0, Polynomial.natDegree_zero] at this; omega), natDegree_loopRatioPoly hn]
        exact Nat.cast_ne_zero.mpr (by omega)
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (loopRatioPoly K n) hdeg
      have hm1_ne : (loopRatioPoly K n).eval (-1) ≠ 0 := by
        have hev2 : Even (n - 2) := (Nat.even_sub (by omega)).mpr (iff_of_true hev (by decide))
        rw [eval_loopRatioPoly, hev.neg_one_pow, hev2.neg_one_pow]
        simp only [neg_sq, one_pow, mul_one]
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
          show 1 + ((n : K) - 1) + ((n : K) - 1) + 1 = 2 * (n : K) by ring]
        exact mul_ne_zero two_ne_zero hn0
      refine ⟨t, ht, fun hsq ↦ ?_⟩
      rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> [exact h1_ne ht; exact hm1_ne ht]
    · have hm1_root : (loopRatioPoly K n).IsRoot (-1) := by
        have hodd2 : Odd (n - 2) := (Nat.odd_sub (by omega)).mpr (iff_of_true hodd (by decide))
        rw [Polynomial.IsRoot.def, eval_loopRatioPoly, hodd.neg_one_pow, hodd2.neg_one_pow]; simp
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hm1_root
      have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
        have := natDegree_loopRatioPoly (K := K) hn
        rw [hQ, hQ0, mul_zero, Polynomial.natDegree_zero] at this; omega
      have hQ_deg : Q.natDegree = n - 1 := by
        have hnd := natDegree_loopRatioPoly (K := K) hn
        rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQ_ne,
          Polynomial.natDegree_X_sub_C] at hnd; omega
      obtain ⟨t, htQ⟩ := IsAlgClosed.exists_root Q (by
        rw [Polynomial.degree_eq_natDegree hQ_ne, hQ_deg]; exact Nat.cast_ne_zero.mpr (by omega))
      have ht : (loopRatioPoly K n).eval t = 0 := by
        rw [hQ, Polynomial.eval_mul, Polynomial.IsRoot.def.mp htQ, mul_zero]
      have hQm1 : Q.eval (-1) ≠ 0 := by
        have hder := congrArg (Polynomial.eval (-1)) (congrArg Polynomial.derivative hQ)
        rw [derivative_loopRatioPoly_eval_neg_one hn hodd, Polynomial.derivative_mul,
          Polynomial.derivative_X_sub_C, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hder
        rw [← hder]; exact pow_ne_zero 2 hn2
      refine ⟨t, ht, fun hsq ↦ ?_⟩
      rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> [exact h1_ne ht; exact hQm1 htQ]
  obtain ⟨t, ht, ht_sq⟩ := ht_root
  have htn2 : 1 + t ^ (n - 2) ≠ 0 := fun h0 ↦ by
    have hfac := loopRatioPoly_of_one_add_pow_eq_zero hn h0
    rw [ht, eq_comm, mul_eq_zero] at hfac
    exact ht_sq (sub_eq_zero.mp (hfac.resolve_left hn2))
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [eval_loopRatioPoly, zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : n - 2 ≠ 0),
      zero_pow (by omega : n ≠ 0)] at ht
    simp at ht
  have hdenom : t * (1 + t ^ (n - 2)) ≠ 0 := mul_ne_zero ht0 htn2
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (t * (1 + t ^ (n - 2)))⁻¹ (by omega : 0 < n)
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega : n ≠ 0)] at hα; exact inv_ne_zero hdenom hα.symm
  have hn_eq : α ^ n = α ^ 2 * α ^ (n - 2) := by
    conv_lhs => rw [show n = 2 + (n - 2) by omega, pow_add]
  refine ⟨α, t * α, ?_, ?_, ?_⟩
  · rw [show α ^ 2 - (t * α) ^ 2 = α ^ 2 * (1 - t ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hα0) (sub_ne_zero.mpr ht_sq.symm)
  · rw [bivariateLoopKeyPoly₁_def, show α * (t * α) * (α ^ (n - 2) + (t * α) ^ (n - 2)) =
      α ^ n * (t * (1 + t ^ (n - 2))) by rw [hn_eq, mul_pow]; ring,
      hα, inv_mul_cancel₀ hdenom, sub_self]
  · rw [bivariateLoopKeyPoly₂_def, show α ^ n + (t * α) ^ n + ((n - 1 : ℕ) : K) *
      (α ^ (n - 2) * (t * α) ^ 2 + (t * α) ^ (n - 2) * α ^ 2) =
      α ^ n * (loopRatioPoly K n).eval t by rw [eval_loopRatioPoly, mul_pow, mul_pow, hn_eq]; ring,
      ht, mul_zero]

/-- Invertible homogeneous $K$-algebra equivalence mapping `bivariateLoopPoly K n` to
$y_1^n + y_2^n + \sum_{m=2}^{n-2} \varphi_m y_1^m y_2^{n-m}$ for all $n \ge 3$ over any
algebraically closed field of characteristic $0$ (`main.tex:251-270`). -/
theorem exists_algEquiv_bivariateLoop_to_fermat {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} (hn : 3 ≤ n) :
    ∃ (e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (φ : ℕ → K),
      (∀ m : ℕ, ∀ P : MvPolynomial (Fin 2) K,
        P.IsHomogeneous m → (e P).IsHomogeneous m) ∧
      (∀ m : ℕ, ∀ P : MvPolynomial (Fin 2) K,
        P.IsHomogeneous m → (e.symm P).IsHomogeneous m) ∧
      e (bivariateLoopPoly K n) = bivariateFermatPoly K n +
        ∑ m ∈ Finset.Icc 2 (n - 2), C (φ m) * (X 0 ^ m * X 1 ^ (n - m)) := by
  obtain ⟨α, β, hdet, hq1, hq2⟩ := exists_symBivariate_keyEqs_solution (K := K) hn
  refine ⟨symBivariateAlgEquiv hdet, fun m ↦ tupleCoeff (resonanceAlgHom (fun _ : Fin 2 ↦ 1)
    (symBivariateResonance α β) (bivariateLoopPoly K n)) ![m, n - m],
    fun _ _ hP ↦ symBivariateAlgEquiv_isHomogeneous hdet hP,
    fun _ _ hP ↦ symBivariateAlgEquiv_symm_isHomogeneous hdet hP, ?_⟩
  rw [symBivariateAlgEquiv_apply]
  exact bivariateLoop_eq_fermat_add_chiral_of_keyEqs hn hq1 hq2

end BivariateLoopToFermat

end Papers.arxiv_2306_06667
