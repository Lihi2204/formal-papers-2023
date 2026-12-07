module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Doron Gepner,
   "Relationship between two Calabi--Yau orbifolds arising as hyper--surfaces in a quotient of
   the same weighted projective space", arXiv:2306.06667 (v2), https://arxiv.org/abs/2306.06667v2,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116313. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.InvertiblePolynomial
public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.MultipleMirrorBirationality
public import Papers.arxiv_2306_06667.OrbifoldKeyEquation

/-!
# Section 5 Chain--Loop Example in $\mathbb{P}_{23,17,41,27,1}$ ($d = 109$): Basis and Equations

Base module for Section 5 of Belavin and Gepner (`arXiv:2306.06667v2`, `main.tex:456-573,
616-636`), defining the ambient weights $(23, 17, 41, 27, 1)$, chain and loop polynomials
$W_1^0, W_2^0$, the 17-parameter resonance basis, ideal reduction modulo $(\partial_r W_2^0)$ into
strictly chiral-ring monomials, and the exact symbolic identities for the 5 diagonal and 12
non-diagonal equations.

## Source correspondence

- `main.tex` (`arXiv:2306.06667v2`, Section 5, lines 456--573 and
  616--636).

## Formalization notes

- `main.tex:479`: omits TeX braces in `y_5^24` (mathematically $y_5^{24}$ for $a_9$).
- `main.tex:518`: eq. (55) omits `+` between $(a_5^4 - a_8 a_{14}) a_6$ and $a_2^4 a_4$
  (`erratum_ex1_eq55_missing_plus`).
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

section WeightsAndPolynomials

/-- Ambient weights $(23, 17, 41, 27, 1)$ of Section 5 (`main.tex:459`). -/
@[expose] def weights109 : Fin 5 → ℕ := ![23, 17, 41, 27, 1]

/-- Coordinate evaluation of `weights109`. -/
@[simp, grind =] theorem weights109_apply (i : Fin 5) :
    weights109 i = ![23, 17, 41, 27, 1] i := by rfl

/-- The weights `(23, 17, 41, 27, 1)` satisfy the Calabi--Yau balance $\sum k_i = 109$. -/
theorem isCalabiYauWeights_weights109 : IsCalabiYauWeights weights109 109 :=
  (isCalabiYauWeights_iff _ _).mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩

/-- The weights `(23, 17, 41, 27, 1)` are pairwise distinct. -/
theorem injective_weights109 : Function.Injective weights109 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [weights109]

/-- Chain polynomial $W_1^0 = x_1^4 x_2 + x_2^4 x_3 + x_3^2 x_4 + x_4^4 x_5 + x_5^{109}$
(`main.tex:462`). -/
noncomputable def chainPoly1 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 5) K :=
  invertiblePoly K chainMatrix1

/-- Definitional unfolding of `chainPoly1`. -/
theorem chainPoly1_def (K : Type*) [CommSemiring K] :
    chainPoly1 K = invertiblePoly K chainMatrix1 := by rfl

/-- Loop polynomial $W_2^0 = y_1^4 y_2 + y_2^4 y_3 + y_3^2 y_4 + y_4^4 y_5 + y_5^{86} y_1$
(`main.tex:466`). -/
noncomputable def loopPoly1 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 5) K :=
  invertiblePoly K loopMatrix1

/-- Definitional unfolding of `loopPoly1`. -/
theorem loopPoly1_def (K : Type*) [CommSemiring K] :
    loopPoly1 K = invertiblePoly K loopMatrix1 := by rfl

/-- Expanded formula for `chainPoly1 K` (`main.tex:462`). -/
theorem chainPoly1_eq (K : Type*) [CommSemiring K] :
    chainPoly1 K = X 0 ^ 4 * X 1 + X 1 ^ 4 * X 2 + X 2 ^ 2 * X 3 + X 3 ^ 4 * X 4 + X 4 ^ 109 := by
  rw [chainPoly1_def, invertiblePoly_def, chainMatrix1_def, Fin.sum_univ_five]
  simp [Fin.prod_univ_five, add_assoc]

/-- Expanded formula for `loopPoly1 K` (`main.tex:466`). -/
theorem loopPoly1_eq (K : Type*) [CommSemiring K] :
    loopPoly1 K =
      X 0 ^ 4 * X 1 + X 1 ^ 4 * X 2 + X 2 ^ 2 * X 3 + X 3 ^ 4 * X 4 + X 4 ^ 86 * X 0 := by
  rw [loopPoly1_def, invertiblePoly_def, loopMatrix1_def, Fin.sum_univ_five,
    mul_comm (X 4 ^ 86) (X 0)]
  simp [Fin.prod_univ_five, add_assoc]

private lemma isWeightedHomogeneous_invertiblePoly_of_rows109 {K : Type*} [CommSemiring K]
    (A : Matrix (Fin 5) (Fin 5) ℕ) (hA : ∀ i : Fin 5, weightedDegree weights109 (A i) = 109) :
    (invertiblePoly K A).IsWeightedHomogeneous weights109 109 := by
  rw [invertiblePoly_def, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mem_weightedHomogeneousSubmodule, ← hA i, ← monomialOfTuple_eq_prod]
  exact isWeightedHomogeneous_monomialOfTuple K weights109 (A i)

/-- `chainPoly1 K` is weighted homogeneous of degree `109` with respect to `weights109`. -/
theorem isWeightedHomogeneous_chainPoly1 (K : Type*) [CommSemiring K] :
    (chainPoly1 K).IsWeightedHomogeneous weights109 109 :=
  isWeightedHomogeneous_invertiblePoly_of_rows109 chainMatrix1 fun i ↦ by
    rw [chainMatrix1_def]; fin_cases i <;> decide

/-- `loopPoly1 K` is weighted homogeneous of degree `109` with respect to `weights109`. -/
theorem isWeightedHomogeneous_loopPoly1 (K : Type*) [CommSemiring K] :
    (loopPoly1 K).IsWeightedHomogeneous weights109 109 :=
  isWeightedHomogeneous_invertiblePoly_of_rows109 loopMatrix1 fun i ↦ by
    rw [loopMatrix1_def]; fin_cases i <;> decide

/-- Loop exponent vector $A = (4, 4, 2, 4, 86)$ (`main.tex:466`). -/
@[expose] def ex1Exp : Fin 5 → ℕ := ![4, 4, 2, 4, 86]

/-- Coordinate evaluation of `ex1Exp`. -/
@[simp, grind =] theorem ex1Exp_apply (r : Fin 5) : ex1Exp r = ![4, 4, 2, 4, 86] r := by rfl

/-- Sum of loop exponents: $4 + 4 + 2 + 4 + 86 = 100$. -/
theorem sum_ex1Exp : (∑ r : Fin 5, ex1Exp r) = 100 := by decide

end WeightsAndPolynomials

section ResonanceBasis

private abbrev Exp5 := ℕ × ℕ × ℕ × ℕ × ℕ
private def exp5ToFun (e : Exp5) : Fin 5 → ℕ
  | 0 => e.1 | 1 => e.2.1 | 2 => e.2.2.1 | 3 => e.2.2.2.1 | 4 => e.2.2.2.2
private def funToExp5 (e : Fin 5 → ℕ) : Exp5 := (e 0, e 1, e 2, e 3, e 4)
private lemma exp5ToFun_funToExp5 (e : Fin 5 → ℕ) : exp5ToFun (funToExp5 e) = e := by
  ext i; fin_cases i <;> rfl
private lemma eq_of_funToExp5 {a b : Fin 5 → ℕ} (h : funToExp5 a = funToExp5 b) : a = b := by
  rw [← exp5ToFun_funToExp5 a, ← exp5ToFun_funToExp5 b, h]
private lemma injective_exp5ToFun : Function.Injective exp5ToFun := fun _ _ h ↦
  Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1)
    (Prod.ext (congrFun h 2) (Prod.ext (congrFun h 3) (congrFun h 4))))
private def exp5Add (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)
private lemma exp5ToFun_zero : exp5ToFun (0, 0, 0, 0, 0) = 0 := by ext i; fin_cases i <;> rfl
private lemma exp5ToFun_add (a b : Exp5) :
    exp5ToFun (exp5Add a b) = exp5ToFun a + exp5ToFun b := by ext i; fin_cases i <;> rfl
private def ex1LoopTuple : Fin 5 → Exp5
  | 0 => (4, 1, 0, 0, 0) | 1 => (0, 4, 1, 0, 0) | 2 => (0, 0, 2, 1, 0)
  | 3 => (0, 0, 0, 4, 1) | 4 => (1, 0, 0, 0, 86)
private lemma loopMatrix1_eq_exp5 (r : Fin 5) : loopMatrix1 r = exp5ToFun (ex1LoopTuple r) := by
  rw [loopMatrix1_def]; ext j; fin_cases r <;> fin_cases j <;> rfl

/-- Coordinate index $r \in \mathrm{Fin}\,5$ associated to parameter $q \in \mathrm{Fin}\,17$
(1-based `a_{q + 1}` in `main.tex:472-486`). -/
@[expose] def ex1ResCoord (q : Fin 17) : Fin 5 :=
  if q.1 < 3 then 0 else if q.1 < 5 then 1 else if q.1 < 12 then 2
  else if q.1 < 16 then 3 else 4

private def ex1ResList : List Exp5 :=
  [(0, 0, 0, 0, 23), (0, 1, 0, 0, 6), (1, 0, 0, 0, 0), (0, 0, 0, 0, 17), (0, 1, 0, 0, 0),
   (0, 0, 0, 0, 41), (0, 0, 0, 1, 14), (0, 0, 1, 0, 0), (0, 1, 0, 0, 24), (0, 2, 0, 0, 7),
   (1, 0, 0, 0, 18), (1, 1, 0, 0, 1), (0, 0, 0, 0, 27), (0, 0, 0, 1, 0), (0, 1, 0, 0, 10),
   (1, 0, 0, 0, 4), (0, 0, 0, 0, 1)]
private def ex1ResTuple (q : Fin 17) : Exp5 := ex1ResList.getD q.1 (0, 0, 0, 0, 1)

/-- Resonance exponent tuple $V_{r, j}$ attached to parameter index $q \in \mathrm{Fin}\,17$
(matching `a_{q + 1}` in `main.tex:472-486`). -/
def ex1ResExp (q : Fin 17) : Fin 5 → ℕ := exp5ToFun (ex1ResTuple q)

/-- Explicit table form of `ex1ResExp`. -/
theorem ex1ResExp_eq (q : Fin 17) :
    ex1ResExp q =
      ![![0, 0, 0, 0, 23], ![0, 1, 0, 0, 6], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 17],
        ![0, 1, 0, 0, 0], ![0, 0, 0, 0, 41], ![0, 0, 0, 1, 14], ![0, 0, 1, 0, 0],
        ![0, 1, 0, 0, 24], ![0, 2, 0, 0, 7], ![1, 0, 0, 0, 18], ![1, 1, 0, 0, 1],
        ![0, 0, 0, 0, 27], ![0, 0, 0, 1, 0], ![0, 1, 0, 0, 10], ![1, 0, 0, 0, 4],
        ![0, 0, 0, 0, 1]] q := by
  ext j; revert q j; decide

/-- Diagonal resonance exponent tuples `{2, 4, 7, 13, 16}` equal `diagExponent`. -/
theorem ex1ResExp_diag (i : Fin 5) :
    ex1ResExp (![2, 4, 7, 13, 16] i) = diagExponent i := by
  ext j; simp only [ex1ResExp_eq, diagExponent_apply]; revert i j; decide

/-- Exact resonance parameter table mapping `a : Fin 17 → K` (`a 0 .. a 16` for $a_1 \dots
a_{17}$) onto $\mathcal{R}_i(w)$ (`main.tex:472-486`). -/
def resonanceParams1 {K : Type*} [Zero K] (a : Fin 17 → K) (i : Fin 5) (e : Fin 5 → ℕ) : K :=
  match (List.finRange 17).find? fun q ↦
      ex1ResCoord q == i && ex1ResTuple q == funToExp5 e with
  | some q => a q | none => 0

private lemma injective_ex1ResExp : Function.Injective ex1ResExp := fun q₁ q₂ h ↦
  (List.nodup_map_iff_inj_on (List.nodup_finRange 17)).mp (by decide :
      (List.map ex1ResTuple (List.finRange 17)).Nodup)
    q₁ (List.mem_finRange q₁) q₂ (List.mem_finRange q₂) (injective_exp5ToFun h)

/-- Evaluation of `resonanceParams1` at every resonance generator `q : Fin 17`. -/
@[simp] theorem resonanceParams1_apply {K : Type*} [Zero K] (a : Fin 17 → K) (q : Fin 17) :
    resonanceParams1 a (ex1ResCoord q) (ex1ResExp q) = a q := by
  have hfind : (List.finRange 17).find? (fun p ↦ ex1ResCoord p == ex1ResCoord q &&
      ex1ResTuple p == funToExp5 (ex1ResExp q)) = some q := by revert q; decide
  simp [resonanceParams1, hfind]

/-- Cardinalities of the 5 resonance exponent sets are `[3, 2, 7, 4, 1]` (`main.tex:472-486`). -/
theorem card_resonanceExponents_weights109 (i : Fin 5) :
    (resonanceExponents weights109 i).card = ![3, 2, 7, 4, 1] i := by
  rw [resonanceExponents_def, card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount
    weights109 isCalabiYauWeights_weights109.one_le]; fin_cases i <;> decide

/-- Total resonance parameter count is `17` (`main.tex:489`). -/
theorem resonanceParamCount_weights109 : resonanceParamCount weights109 = 17 := by
  rw [resonanceParamCount_def]; simp_rw [card_resonanceExponents_weights109]; decide

private def ex1GroupList : Fin 5 → List (Fin 17)
  | 0 => [2, 1, 0] | 1 => [4, 3] | 2 => [7, 11, 10, 9, 8, 6, 5] | 3 => [13, 15, 14, 12]
  | 4 => [16]
private lemma resonancePoly_weights109_eq_list {K : Type*} [CommSemiring K] (a : Fin 17 → K)
    (i : Fin 5) : resonancePoly weights109 (resonanceParams1 a) i =
      ((ex1GroupList i).map fun q ↦ C (a q) * monomialOfTuple K (ex1ResExp q)).sum := by
  have hnd : (ex1GroupList i).Nodup := by fin_cases i <;> decide
  have hco : ∀ q ∈ ex1GroupList i, ex1ResCoord q = i := by fin_cases i <;> decide
  have hwd : ∀ q : Fin 17, weightedDegree weights109 (ex1ResExp q) = weights109 (ex1ResCoord q) :=
    fun q ↦ by revert q; decide
  have hexp : resonanceExponents weights109 i =
      ((ex1GroupList i).toFinset).map ⟨ex1ResExp, injective_ex1ResExp⟩ := by
    refine (Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_).symm
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp he
      rw [Function.Embedding.coeFn_mk, mem_resonanceExponents_iff
        isCalabiYauWeights_weights109.one_le, hwd, hco q (List.mem_toFinset.mp hq)]
    · rw [Finset.card_map, List.toFinset_card_of_nodup hnd, card_resonanceExponents_weights109]
      fin_cases i <;> decide
  rw [resonancePoly_def, hexp, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl (fun q hq ↦ by
    rw [← hco q (List.mem_toFinset.mp hq), resonanceParams1_apply]), List.sum_toFinset _ hnd]

/-- Explicit resonance polynomial for $x_1$ matching `main.tex:472`. -/
theorem resonancePoly_weights109_zero {K : Type*} [CommSemiring K] (a : Fin 17 → K) :
    resonancePoly weights109 (resonanceParams1 a) 0 =
      C (a 2) * X 0 + C (a 1) * X 1 * X 4 ^ 6 + C (a 0) * X 4 ^ 23 := by
  rw [resonancePoly_weights109_eq_list]; simp [ex1GroupList, monomialOfTuple_eq_prod, ex1ResExp,
    ex1ResTuple, ex1ResList, exp5ToFun, Fin.prod_univ_five, add_assoc, mul_assoc]

/-- Explicit resonance polynomial for $x_2$ matching `main.tex:475`. -/
theorem resonancePoly_weights109_one {K : Type*} [CommSemiring K] (a : Fin 17 → K) :
    resonancePoly weights109 (resonanceParams1 a) 1 = C (a 4) * X 1 + C (a 3) * X 4 ^ 17 := by
  rw [resonancePoly_weights109_eq_list]; simp [ex1GroupList, monomialOfTuple_eq_prod, ex1ResExp,
    ex1ResTuple, ex1ResList, exp5ToFun, Fin.prod_univ_five]

/-- Explicit resonance polynomial for $x_3$ matching `main.tex:478-479`. -/
theorem resonancePoly_weights109_two {K : Type*} [CommSemiring K] (a : Fin 17 → K) :
    resonancePoly weights109 (resonanceParams1 a) 2 =
      C (a 7) * X 2 + C (a 11) * X 0 * X 1 * X 4 + C (a 10) * X 0 * X 4 ^ 18 +
        C (a 9) * X 1 ^ 2 * X 4 ^ 7 + C (a 8) * X 1 * X 4 ^ 24 +
        C (a 6) * X 3 * X 4 ^ 14 + C (a 5) * X 4 ^ 41 := by
  rw [resonancePoly_weights109_eq_list]; simp [ex1GroupList, monomialOfTuple_eq_prod, ex1ResExp,
    ex1ResTuple, ex1ResList, exp5ToFun, Fin.prod_univ_five, add_assoc, mul_assoc]

/-- Explicit resonance polynomial for $x_4$ matching `main.tex:482`. -/
theorem resonancePoly_weights109_three {K : Type*} [CommSemiring K] (a : Fin 17 → K) :
    resonancePoly weights109 (resonanceParams1 a) 3 =
      C (a 13) * X 3 + C (a 15) * X 0 * X 4 ^ 4 + C (a 14) * X 1 * X 4 ^ 10 +
        C (a 12) * X 4 ^ 27 := by
  rw [resonancePoly_weights109_eq_list]; simp [ex1GroupList, monomialOfTuple_eq_prod, ex1ResExp,
    ex1ResTuple, ex1ResList, exp5ToFun, Fin.prod_univ_five, add_assoc, mul_assoc]

/-- Explicit resonance polynomial for $x_5$ matching `main.tex:485`. -/
theorem resonancePoly_weights109_four {K : Type*} [CommSemiring K] (a : Fin 17 → K) :
    resonancePoly weights109 (resonanceParams1 a) 4 = C (a 16) * X 4 := by
  rw [resonancePoly_weights109_eq_list]; simp [ex1GroupList, monomialOfTuple_eq_prod, ex1ResExp,
    ex1ResTuple, ex1ResList, exp5ToFun, Fin.prod_univ_five]

end ResonanceBasis

section IdealReduction

private def ex1FTuple : Fin 5 → Exp5
  | 0 => (0, 0, 0, 0, 86) | 1 => (4, 0, 0, 0, 0) | 2 => (0, 4, 0, 0, 0)
  | 3 => (0, 0, 2, 0, 0) | 4 => (0, 0, 0, 4, 0)
private def ex1STuple : Fin 5 → Exp5
  | 0 => (3, 1, 0, 0, 0) | 1 => (0, 3, 1, 0, 0) | 2 => (0, 0, 1, 1, 0)
  | 3 => (0, 0, 0, 3, 1) | 4 => (1, 0, 0, 0, 85)

/-- Exponent tuple of $f_r \in \{y_5^{86}, y_1^4, y_2^4, y_3^2, y_4^4\}$. -/
def ex1FExp (r : Fin 5) : Fin 5 → ℕ := exp5ToFun (ex1FTuple r)

/-- Explicit table form of `ex1FExp`. -/
theorem ex1FExp_eq (r : Fin 5) :
    ex1FExp r =
      ![![0, 0, 0, 0, 86], ![4, 0, 0, 0, 0], ![0, 4, 0, 0, 0],
        ![0, 0, 2, 0, 0], ![0, 0, 0, 4, 0]] r := by
  ext j; revert r j; decide

/-- Exponent tuple of $s_r = y_r^{A_r - 1} y_{r+1}$. -/
def ex1SExp (r : Fin 5) : Fin 5 → ℕ := exp5ToFun (ex1STuple r)

/-- Explicit table form of `ex1SExp`. -/
theorem ex1SExp_eq (r : Fin 5) :
    ex1SExp r =
      ![![3, 1, 0, 0, 0], ![0, 3, 1, 0, 0], ![0, 0, 1, 1, 0],
        ![0, 0, 0, 3, 1], ![1, 0, 0, 0, 85]] r := by
  ext j; revert r j; decide

/-- Monomial vector $f_r$ in $\partial_r W_2^0 = A_r s_r + f_r$. -/
noncomputable def ex1FVec (K : Type*) [CommSemiring K] (r : Fin 5) : MvPolynomial (Fin 5) K :=
  monomialOfTuple K (ex1FExp r)

/-- Definitional unfolding of `ex1FVec`. -/
theorem ex1FVec_def (K : Type*) [CommSemiring K] (r : Fin 5) :
    ex1FVec K r = monomialOfTuple K (ex1FExp r) := by rfl

/-- Monomial vector $s_r = y_r^{A_r - 1} y_{r+1}$ in $\partial_r W_2^0 = A_r s_r + f_r$. -/
noncomputable def ex1SVec (K : Type*) [CommSemiring K] (r : Fin 5) : MvPolynomial (Fin 5) K :=
  monomialOfTuple K (ex1SExp r)

/-- Definitional unfolding of `ex1SVec`. -/
theorem ex1SVec_def (K : Type*) [CommSemiring K] (r : Fin 5) :
    ex1SVec K r = monomialOfTuple K (ex1SExp r) := by rfl

/-- Partial derivatives of `loopPoly1 K`: $\partial_r W_2^0 = A_r s_r + f_r$. -/
theorem pderiv_loopPoly1 {K : Type*} [CommRing K] (r : Fin 5) :
    pderiv r (loopPoly1 K) = (ex1Exp r : K) • ex1SVec K r + ex1FVec K r := by
  rw [loopPoly1_eq]; fin_cases r <;> (simp [ex1Exp, ex1SVec, ex1FVec, ex1SExp, ex1FExp, ex1STuple,
    ex1FTuple, monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_C_mul, map_ofNat]; ring)

/-- The 5 diagonal parameter indices `{2, 4, 7, 13, 16}` ($a_3, a_5, a_8, a_{14}, a_{17}$). -/
@[expose] def ex1DiagFinset : Finset (Fin 17) := {2, 4, 7, 13, 16}

/-- The 12 non-diagonal parameter indices in `Fin 17`. -/
@[expose] def ex1NonDiagFinset : Finset (Fin 17) := Finset.univ \ ex1DiagFinset

/-- The 5 diagonal equations $C[W_2, y_r^{A_r} y_{r+1}] = 1$ (`main.tex:491-495`). -/
def ex1DiagEqs {K : Type*} [CommSemiring K] (W : MvPolynomial (Fin 5) K) : Prop :=
  ∀ r : Fin 5, tupleCoeff W (loopMatrix1 r) = 1

/-- Characterization of `ex1DiagEqs`. -/
@[simp, grind =] theorem ex1DiagEqs_iff {K : Type*} [CommSemiring K]
    (W : MvPolynomial (Fin 5) K) :
    ex1DiagEqs W ↔ ∀ r : Fin 5, tupleCoeff W (loopMatrix1 r) = 1 := Iff.rfl

/-- The 12 non-diagonal equations $A_r C[W_2, V_{r,j} f_r] - C[W_2, s_r V_{r,j}] = 0$
(`main.tex:504-572`). -/
def ex1NonDiagEqs {K : Type*} [CommRing K] (W : MvPolynomial (Fin 5) K) : Prop :=
  ∀ q ∈ ex1NonDiagFinset,
    (ex1Exp (ex1ResCoord q) : K) * tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) -
      tupleCoeff W (ex1SExp (ex1ResCoord q) + ex1ResExp q) = 0

/-- Characterization of `ex1NonDiagEqs`. -/
@[simp, grind =] theorem ex1NonDiagEqs_iff {K : Type*} [CommRing K] (W : MvPolynomial (Fin 5) K) :
    ex1NonDiagEqs W ↔ ∀ q ∈ ex1NonDiagFinset,
      (ex1Exp (ex1ResCoord q) : K) * tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) -
        tupleCoeff W (ex1SExp (ex1ResCoord q) + ex1ResExp q) = 0 := Iff.rfl

/-- Ideal reduction of $W$ modulo $(\partial_r W_2^0)$ by subtracting
$\sum_{(r,j)\text{ non-diag}} C[W, V_{r,j} f_r]\, V_{r,j}\, \partial_r W_2^0$. -/
noncomputable def ex1Reduction {K : Type*} [CommRing K] (W : MvPolynomial (Fin 5) K) :
    MvPolynomial (Fin 5) K :=
  W - ∑ q ∈ ex1NonDiagFinset,
    tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) •
      (monomialOfTuple K (ex1ResExp q) * pderiv (ex1ResCoord q) (loopPoly1 K))

/-- Definitional unfolding of `ex1Reduction`. -/
theorem ex1Reduction_def {K : Type*} [CommRing K] (W : MvPolynomial (Fin 5) K) :
    ex1Reduction W = W - ∑ q ∈ ex1NonDiagFinset,
      tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) •
        (monomialOfTuple K (ex1ResExp q) * pderiv (ex1ResCoord q) (loopPoly1 K)) := by rfl

/-- Every polynomial is congruent to `ex1Reduction W` modulo `jacobianIdeal (loopPoly1 K)`. -/
theorem sub_ex1Reduction_mem_jacobianIdeal {K : Type*} [CommRing K] (W : MvPolynomial (Fin 5) K) :
    W - ex1Reduction W ∈ jacobianIdeal (loopPoly1 K) := by
  rw [ex1Reduction, sub_sub_cancel]; refine Ideal.sum_mem _ fun q _ ↦ ?_
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _
    (Ideal.mul_mem_left _ _ (RingTheory.derivation_mem_jacobianIdeal _ _ _))

private lemma ex1ResExp_mem_nonDiagResonanceExponents {q : Fin 17}
    (hq : q ∈ ex1NonDiagFinset) :
    ex1ResExp q ∈ nonDiagResonanceExponents weights109 (ex1ResCoord q) := by
  rw [mem_nonDiagResonanceExponents_iff,
    mem_resonanceExponents_iff isCalabiYauWeights_weights109.one_le]
  refine ⟨fun h ↦ ?_, by revert q; decide⟩
  have h' : funToExp5 (ex1ResExp q) = funToExp5 (diagExponent (ex1ResCoord q)) :=
    congrArg funToExp5 h
  simp only [funToExp5, diagExponent_apply] at h'
  have hdec : ∀ p ∈ ex1NonDiagFinset,
      funToExp5 (ex1ResExp p) ≠
        (if (0 : Fin 5) = ex1ResCoord p then 1 else 0,
         if (1 : Fin 5) = ex1ResCoord p then 1 else 0,
         if (2 : Fin 5) = ex1ResCoord p then 1 else 0,
         if (3 : Fin 5) = ex1ResCoord p then 1 else 0,
         if (4 : Fin 5) = ex1ResCoord p then 1 else 0) := by decide
  exact hdec q hq h'

/-- Every polynomial is congruent to `ex1Reduction W` modulo
`nonDiagJacobianIdeal weights109 (loopPoly1 K)`. -/
theorem sub_ex1Reduction_mem_nonDiagJacobianIdeal {K : Type*} [CommRing K]
    (W : MvPolynomial (Fin 5) K) :
    W - ex1Reduction W ∈ nonDiagJacobianIdeal weights109 (loopPoly1 K) := by
  rw [ex1Reduction, sub_sub_cancel]
  exact Ideal.sum_mem _ fun q hq ↦ by
    rw [Algebra.smul_def, ← jacobianResonanceGen_def]
    exact Ideal.mul_mem_left _ _ (jacobianResonanceGen_mem_nonDiagJacobianIdeal (loopPoly1 K)
      (ex1ResExp_mem_nonDiagResonanceExponents hq))

/-- Monomial ideal reduction identity (68) of `main.tex:629`:
$y_5^{109} = y_5^{23} \partial_1 W_2^0 - 4 y_1^3 y_2 y_5^{23}$. -/
theorem eq68_y5_pow_109 (K : Type*) [CommRing K] :
    (X 4 : MvPolynomial (Fin 5) K) ^ 109 =
      X 4 ^ 23 * pderiv 0 (loopPoly1 K) - 4 * X 0 ^ 3 * X 1 * X 4 ^ 23 := by
  rw [pderiv_loopPoly1, ex1SVec, ex1FVec]; simp [ex1Exp, ex1SExp, ex1FExp, ex1STuple, ex1FTuple,
    monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five, smul_eq_C_mul, map_ofNat]; ring

/-- `ex1Reduction W` remains weighted homogeneous of degree `109` when `W` is. -/
theorem isWeightedHomogeneous_ex1Reduction {K : Type*} [CommRing K]
    {W : MvPolynomial (Fin 5) K} (hW : W.IsWeightedHomogeneous weights109 109) :
    (ex1Reduction W).IsWeightedHomogeneous weights109 109 := by
  rw [ex1Reduction, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule K _ 109 W).mpr hW)
    (Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_)
  rw [pderiv_loopPoly1, ex1SVec, ex1FVec, mul_add, mul_smul_comm, ← monomialOfTuple_add,
    ← monomialOfTuple_add, add_comm (ex1ResExp q) (ex1SExp _)]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_ <;>
    rw [mem_weightedHomogeneousSubmodule]
  · rw [← show weightedDegree weights109 (ex1SExp (ex1ResCoord q) + ex1ResExp q) = 109 by
      revert q; decide]; exact isWeightedHomogeneous_monomialOfTuple K _ _
  · rw [← show weightedDegree weights109 (ex1ResExp q + ex1FExp (ex1ResCoord q)) = 109 by
      revert q; decide]; exact isWeightedHomogeneous_monomialOfTuple K _ _

private lemma isWeightedHomogeneous_ex1Reduction_sub {K : Type*} [CommRing K]
    {W : MvPolynomial (Fin 5) K} (hW : W.IsWeightedHomogeneous weights109 109) :
    (ex1Reduction W - loopPoly1 K).IsWeightedHomogeneous weights109 109 :=
  (mem_weightedHomogeneousSubmodule K _ 109 _).mp <| Submodule.sub_mem _
    ((mem_weightedHomogeneousSubmodule K _ 109 _).mpr (isWeightedHomogeneous_ex1Reduction hW))
    ((mem_weightedHomogeneousSubmodule K _ 109 _).mpr (isWeightedHomogeneous_loopPoly1 K))
private lemma sExp_add_res_strict_chiral1 (q : Fin 17) (hq : q ∈ ex1NonDiagFinset) (i : Fin 5) :
    (ex1SExp (ex1ResCoord q) + ex1ResExp q) i < ex1Exp i := by revert q i hq; decide
private lemma resExp_add_fExp_ne_loopMatrix1 (q : Fin 17) (hq : q ∈ ex1NonDiagFinset)
    (r : Fin 5) : ex1ResExp q + ex1FExp (ex1ResCoord q) ≠ loopMatrix1 r := fun h ↦
  (by decide : ∀ q ∈ ex1NonDiagFinset, ∀ r : Fin 5,
      exp5Add (ex1ResTuple q) (ex1FTuple (ex1ResCoord q)) ≠ ex1LoopTuple r) q hq r
    (injective_exp5ToFun (by rw [exp5ToFun_add, ← loopMatrix1_eq_exp5]; exact h))
private def nonChiralMatch1 (a0 a1 a2 a3 a4 : ℕ) : Bool :=
  (List.finRange 5).any (fun r ↦ ex1LoopTuple r == (a0, a1, a2, a3, a4)) ||
    (List.finRange 17).any (fun q ↦ q ∉ ex1DiagFinset &&
      exp5Add (ex1ResTuple q) (ex1FTuple (ex1ResCoord q)) == (a0, a1, a2, a3, a4))
private lemma nonChiral_bound_check1 :
    ∀ a0 ∈ List.range 5, ∀ a1 ∈ List.range 7, ∀ a2 ∈ List.range 3, ∀ a3 ∈ List.range 5,
      let a4 := 109 - (23 * a0 + 17 * a1 + 41 * a2 + 27 * a3)
      23 * a0 + 17 * a1 + 41 * a2 + 27 * a3 ≤ 109 →
      (4 ≤ a0 ∨ 4 ≤ a1 ∨ 2 ≤ a2 ∨ 4 ≤ a3 ∨ 86 ≤ a4) →
      nonChiralMatch1 a0 a1 a2 a3 a4 = true := by decide
private lemma eq_loopMatrix1_or_resAddF_of_nonChiral (e : Fin 5 → ℕ)
    (hdeg : weightedDegree weights109 e = 109) (hnon : ¬ ∀ i : Fin 5, e i < ex1Exp i) :
    (∃ r : Fin 5, e = loopMatrix1 r) ∨ ∃ q ∈ ex1NonDiagFinset,
      e = ex1ResExp q + ex1FExp (ex1ResCoord q) := by
  have hsum : 23 * e 0 + 17 * e 1 + 41 * e 2 + 27 * e 3 + e 4 = 109 := by
    simpa [weightedDegree_apply, weights109, Fin.sum_univ_five, mul_comm] using hdeg
  have he4 : e 4 = 109 - (23 * e 0 + 17 * e 1 + 41 * e 2 + 27 * e 3) := by omega
  have hge : 4 ≤ e 0 ∨ 4 ≤ e 1 ∨ 2 ≤ e 2 ∨ 4 ≤ e 3 ∨ 86 ≤ e 4 := by
    push Not at hnon; rcases hnon with ⟨i, hi⟩; fin_cases i <;> simp_all [ex1Exp]
  have hm := nonChiral_bound_check1 (e 0) (List.mem_range.mpr (by omega)) (e 1)
    (List.mem_range.mpr (by omega)) (e 2) (List.mem_range.mpr (by omega)) (e 3)
    (List.mem_range.mpr (by omega)) (by omega) (he4 ▸ hge)
  rw [nonChiralMatch1, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hm
  rcases hm with ⟨r, _, hr⟩ | ⟨q, _, hq⟩
  · refine Or.inl ⟨r, ?_⟩
    have hEq := congrArg exp5ToFun (beq_iff_eq.mp hr); rw [← loopMatrix1_eq_exp5] at hEq
    rw [hEq, ← he4, ← exp5ToFun_funToExp5 e]; rfl
  · rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
    refine Or.inr ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq.1⟩, ?_⟩
    have hEq := congrArg exp5ToFun hq.2; rw [exp5ToFun_add] at hEq
    change e = exp5ToFun (ex1ResTuple q) + exp5ToFun (ex1FTuple (ex1ResCoord q))
    rw [hEq, ← he4, ← exp5ToFun_funToExp5 e]; rfl
private lemma tupleCoeff_loopPoly1 {K : Type*} [CommRing K] (e : Fin 5 → ℕ) :
    tupleCoeff (loopPoly1 K) e = ∑ r : Fin 5, if loopMatrix1 r = e then 1 else 0 := by
  classical
  have hsum : loopPoly1 K = ∑ r : Fin 5, monomialOfTuple K (loopMatrix1 r) := by
    rw [loopPoly1_eq, loopMatrix1_def]; simp [monomialOfTuple_eq_prod, Fin.sum_univ_five,
      Fin.prod_univ_five]; ring
  rw [hsum, tupleCoeff_sum]; simp [tupleCoeff_monomialOfTuple]
private lemma tupleCoeff_loopPoly1_apply {K : Type*} [CommRing K] (r : Fin 5) :
    tupleCoeff (loopPoly1 K) (loopMatrix1 r) = 1 := by
  classical
  have hinj : Function.Injective loopMatrix1 := fun r₁ r₂ h ↦
    (by decide : ∀ r₁ r₂ : Fin 5, ex1LoopTuple r₁ = ex1LoopTuple r₂ → r₁ = r₂) r₁ r₂
      (injective_exp5ToFun (by rw [← loopMatrix1_eq_exp5, ← loopMatrix1_eq_exp5]; exact h))
  rw [tupleCoeff_loopPoly1, Finset.sum_eq_single r (fun s _ hs ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (hinj h) hs) (fun hr ↦ absurd (Finset.mem_univ r) hr)]
  simp
private lemma tupleCoeff_loopPoly1_eq_zero {K : Type*} [CommRing K] (e : Fin 5 → ℕ)
    (he : ∀ r : Fin 5, loopMatrix1 r ≠ e) : tupleCoeff (loopPoly1 K) e = 0 := by
  classical
  exact (tupleCoeff_loopPoly1 e).trans
    (Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (he r))
private lemma tupleCoeff_ex1Reduction_sub_loop {K : Type*} [CommRing K]
    (W : MvPolynomial (Fin 5) K) (e : Fin 5 → ℕ) :
    tupleCoeff (ex1Reduction W - loopPoly1 K) e =
      tupleCoeff W e - tupleCoeff (loopPoly1 K) e - ∑ q ∈ ex1NonDiagFinset,
        tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) * ((ex1Exp (ex1ResCoord q) : K) *
            (if funToExp5 (ex1SExp (ex1ResCoord q) + ex1ResExp q) = funToExp5 e then 1 else 0) +
          (if funToExp5 (ex1ResExp q + ex1FExp (ex1ResCoord q)) = funToExp5 e
            then 1 else 0)) := by
  classical
  rw [ex1Reduction, sub_right_comm, tupleCoeff_sub, tupleCoeff_sub, tupleCoeff_sum]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [tupleCoeff_smul, pderiv_loopPoly1, ex1SVec, ex1FVec, mul_add, mul_smul_comm,
    ← monomialOfTuple_add, ← monomialOfTuple_add, add_comm (ex1ResExp q) (ex1SExp _),
    tupleCoeff_add, tupleCoeff_smul, tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple]
  simp only [show ∀ a : Fin 5 → ℕ, (a = e) ↔ (funToExp5 a = funToExp5 e) from
    fun a ↦ ⟨fun h ↦ h ▸ rfl, eq_of_funToExp5⟩]

/-- **Ideal reduction theorem** (`main.tex:616-636`): under `ex1DiagEqs W`, reducing a
degree-`109` weighted homogeneous polynomial `W` modulo $(\partial_r W_2^0)$ produces
`loopPoly1 K` plus strictly chiral-ring monomials ($m_0 < 4, m_1 < 4, m_2 < 2, m_3 < 4,
m_4 < 86$). -/
theorem ex1Reduction_chiral_of_diagEqs {K : Type*} [CommRing K] {W : MvPolynomial (Fin 5) K}
    (hW : W.IsWeightedHomogeneous weights109 109) (hdiag : ex1DiagEqs W) :
    ∀ e : Fin 5 → ℕ, tupleCoeff (ex1Reduction W - loopPoly1 K) e ≠ 0 →
      ∀ i : Fin 5, e i < ex1Exp i := by
  intro e he; by_contra hnon
  have hdeg : weightedDegree weights109 e = 109 := by_contra fun hne ↦
    he (tupleCoeff_eq_zero_of_weightedDegree_ne (isWeightedHomogeneous_ex1Reduction_sub hW) hne)
  have hs_zero : ∀ q ∈ ex1NonDiagFinset,
      funToExp5 (ex1SExp (ex1ResCoord q) + ex1ResExp q) ≠ funToExp5 e := fun q hq heq ↦
    hnon fun i ↦ eq_of_funToExp5 heq ▸ sExp_add_res_strict_chiral1 q hq i
  have hinj_f : ∀ q₁ ∈ ex1NonDiagFinset, ∀ q₂ ∈ ex1NonDiagFinset,
      funToExp5 (ex1ResExp q₁ + ex1FExp (ex1ResCoord q₁)) =
        funToExp5 (ex1ResExp q₂ + ex1FExp (ex1ResCoord q₂)) → q₁ = q₂ := by decide
  rw [tupleCoeff_ex1Reduction_sub_loop] at he
  let term : Fin 17 → K := fun q ↦ tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) *
    ((ex1Exp (ex1ResCoord q) : K) *
      (if funToExp5 (ex1SExp (ex1ResCoord q) + ex1ResExp q) = funToExp5 e then 1 else 0) +
      (if funToExp5 (ex1ResExp q + ex1FExp (ex1ResCoord q)) = funToExp5 e then 1 else 0))
  change tupleCoeff W e - tupleCoeff (loopPoly1 K) e - ∑ q ∈ ex1NonDiagFinset, term q ≠ 0 at he
  rcases eq_loopMatrix1_or_resAddF_of_nonChiral e hdeg hnon with ⟨r, rfl⟩ | ⟨q₀, hq₀, rfl⟩
  · have hsum0 : (∑ q ∈ ex1NonDiagFinset, term q) = 0 := Finset.sum_eq_zero fun q hq ↦ by
      dsimp only [term]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hs_zero q hq),
        ite_eq_right_iff.mpr fun h ↦ absurd (eq_of_funToExp5 h)
          (resExp_add_fExp_ne_loopMatrix1 q hq r)]; simp
    rw [hdiag r, tupleCoeff_loopPoly1_apply, hsum0, sub_self, zero_sub, neg_zero] at he
    exact he rfl
  · have hloop := tupleCoeff_loopPoly1_eq_zero (K := K) _ fun r hr ↦
      resExp_add_fExp_ne_loopMatrix1 q₀ hq₀ r hr.symm
    have hsum1 : (∑ q ∈ ex1NonDiagFinset, term q) =
        tupleCoeff W (ex1ResExp q₀ + ex1FExp (ex1ResCoord q₀)) :=
      Finset.sum_eq_single q₀ (fun q hq hne ↦ by
          dsimp only [term]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hs_zero q hq),
            ite_eq_right_iff.mpr fun heq ↦ absurd (hinj_f q hq q₀ hq₀ heq) hne]; simp)
        (fun hm ↦ absurd hq₀ hm) |>.trans (by
          dsimp only [term]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hs_zero q₀ hq₀)]; simp)
    rw [hloop, hsum1, sub_zero, sub_self] at he; exact he rfl

/-- Under `ex1DiagEqs W`, `ex1Reduction W - loopPoly1 K` is a $K$-linear combination of strictly
chiral monomials in `loopChiralExponents ex1Exp weights109 109`. -/
theorem ex1Reduction_eq_loopPoly1_add_sum_chiral {K : Type*} [CommRing K]
    {W : MvPolynomial (Fin 5) K} (hW : W.IsWeightedHomogeneous weights109 109)
    (hdiag : ex1DiagEqs W) :
    ex1Reduction W = loopPoly1 K + ∑ e ∈ loopChiralExponents ex1Exp weights109 109,
      C (tupleCoeff (ex1Reduction W - loopPoly1 K) e) * monomialOfTuple K e := by
  classical
  set R := ex1Reduction W - loopPoly1 K
  have hR : R = ∑ e ∈ loopChiralExponents ex1Exp weights109 109,
      C (tupleCoeff R e) * monomialOfTuple K e := mvPolynomial_ext_tupleCoeff fun f ↦ by
    rw [tupleCoeff_sum]; simp_rw [tupleCoeff_C_mul, tupleCoeff_monomialOfTuple]
    by_cases hf : f ∈ loopChiralExponents ex1Exp weights109 109
    · rw [Finset.sum_eq_single f (fun e _ he ↦ by simp [he]) (fun hm ↦ absurd hf hm)]; simp
    · have hf0 : tupleCoeff R f = 0 := by_contra fun hc ↦ hf
        ((mem_loopChiralExponents_iff isCalabiYauWeights_weights109.one_le).mpr
          ⟨by_contra fun hne ↦ hc (tupleCoeff_eq_zero_of_weightedDegree_ne
            (isWeightedHomogeneous_ex1Reduction_sub hW) hne),
           ex1Reduction_chiral_of_diagEqs hW hdiag f hc⟩)
      rw [hf0, Finset.sum_eq_zero fun e he ↦ by simp [show e ≠ f from fun h ↦ hf (h ▸ he)]]
  rw [← hR]; simp [R]

end IdealReduction

section SymbolicEquations

private abbrev MonA := List ℕ
private abbrev SymKey := Exp5 × MonA
private abbrev SparseSym := List (SymKey × ℤ)
private abbrev PolyA := List (MonA × ℤ)
private def monAInsert (x : ℕ) : MonA → MonA
  | [] => [x] | y :: ys => if x ≤ y then x :: y :: ys else y :: monAInsert x ys
private def monAMul (xs ys : MonA) : MonA := xs.foldr monAInsert ys
private def monALt : MonA → MonA → Bool
  | [], [] => false | [], _ :: _ => true | _ :: _, [] => false
  | x :: xs, y :: ys => if x ≠ y then x < y else monALt xs ys
private def exp5Lt (a b : Exp5) : Bool :=
  if a.1 ≠ b.1 then a.1 < b.1 else if a.2.1 ≠ b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 ≠ b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 ≠ b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1 else a.2.2.2.2 < b.2.2.2.2
private def symKeyLt (a b : SymKey) : Bool :=
  if a.1 ≠ b.1 then exp5Lt a.1 b.1 else monALt a.2 b.2
private def insertSym (t : SymKey × ℤ) : SparseSym → SparseSym
  | [] => if t.2 == 0 then [] else [t]
  | u :: us =>
      if t.1 == u.1 then let c := t.2 + u.2; if c == 0 then us else (u.1, c) :: us
      else if symKeyLt t.1 u.1 then if t.2 == 0 then u :: us else t :: u :: us
      else u :: insertSym t us
private def addSym (P Q : SparseSym) : SparseSym := P.foldr insertSym Q
private def mulTermSym (t : SymKey × ℤ) (P : SparseSym) : SparseSym :=
  P.foldr (fun u acc ↦ insertSym ((exp5Add t.1.1 u.1.1, monAMul t.1.2 u.1.2), t.2 * u.2) acc) []
private def mulSym (P Q : SparseSym) : SparseSym :=
  P.foldr (fun t acc ↦ addSym (mulTermSym t Q) acc) []
private def powSym (P : SparseSym) : ℕ → SparseSym
  | 0 => [(((0, 0, 0, 0, 0), []), 1)] | n + 1 => mulSym P (powSym P n)
private def evalMonA {K : Type*} [CommRing K] (a : Fin 17 → K) (m : MonA) : K :=
  (m.map fun q ↦ if h : q < 17 then a ⟨q, h⟩ else 0).prod
private lemma evalMonA_monAInsert {K : Type*} [CommRing K] (a : Fin 17 → K) (x : ℕ) (ys : MonA) :
    evalMonA a (monAInsert x ys) = (if h : x < 17 then a ⟨x, h⟩ else 0) * evalMonA a ys := by
  induction ys with | nil => simp [monAInsert, evalMonA] | cons y ys ih =>
    by_cases hxy : x ≤ y
    · simp [monAInsert, hxy, evalMonA]
    · simp only [monAInsert, hxy, ↓reduceIte, evalMonA, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]; ring
private lemma evalMonA_monAMul {K : Type*} [CommRing K] (a : Fin 17 → K) (m₁ m₂ : MonA) :
    evalMonA a (monAMul m₁ m₂) = evalMonA a m₁ * evalMonA a m₂ := by
  induction m₁ with | nil => simp [monAMul, evalMonA] | cons x xs ih =>
    rw [monAMul, List.foldr_cons, ← monAMul, evalMonA_monAInsert, ih]; simp [evalMonA, mul_assoc]
private noncomputable def evalSym {K : Type*} [CommRing K] (a : Fin 17 → K) (P : SparseSym) :
    MvPolynomial (Fin 5) K :=
  (P.map fun t ↦ C ((t.2 : K) * evalMonA a t.1.2) * monomialOfTuple K (exp5ToFun t.1.1)).sum
private lemma evalSym_cons {K : Type*} [CommRing K] (a : Fin 17 → K) (t : SymKey × ℤ)
    (P : SparseSym) : evalSym a (t :: P) =
      C ((t.2 : K) * evalMonA a t.1.2) * monomialOfTuple K (exp5ToFun t.1.1) + evalSym a P := by
  simp [evalSym]
private lemma evalSym_insertSym {K : Type*} [CommRing K] (a : Fin 17 → K) (t : SymKey × ℤ)
    (P : SparseSym) : evalSym a (insertSym t P) =
      C ((t.2 : K) * evalMonA a t.1.2) * monomialOfTuple K (exp5ToFun t.1.1) + evalSym a P := by
  induction P with
  | nil =>
    simp only [insertSym]; split_ifs with h
    · rw [beq_iff_eq.mp h]; simp [evalSym]
    · simp [evalSym]
  | cons u us ih =>
    simp only [insertSym]; split_ifs with h1 h2 _ h4
    · rw [beq_iff_eq] at h1 h2; rw [evalSym_cons, ← h1, ← add_assoc, ← add_mul, ← map_add,
        ← add_mul, show ((t.2 : K) + u.2) = ((t.2 + u.2 : ℤ) : K) by push_cast; rfl, h2]; simp
    · rw [beq_iff_eq] at h1; rw [evalSym_cons, evalSym_cons, h1, ← add_assoc, ← add_mul,
        ← map_add, ← add_mul]; push_cast; rfl
    · rw [beq_iff_eq] at h4; simp [h4, evalSym_cons]
    · rw [evalSym_cons, evalSym_cons]
    · rw [evalSym_cons, evalSym_cons, ih, add_left_comm]
private lemma evalSym_addSym {K : Type*} [CommRing K] (a : Fin 17 → K) (P Q : SparseSym) :
    evalSym a (addSym P Q) = evalSym a P + evalSym a Q := by
  induction P with | nil => simp [addSym, evalSym] | cons t P ih =>
    rw [addSym, List.foldr_cons, evalSym_insertSym, evalSym_cons, ← addSym, ih, add_assoc]
private lemma evalSym_mulTermSym {K : Type*} [CommRing K] (a : Fin 17 → K) (t : SymKey × ℤ)
    (P : SparseSym) : evalSym a (mulTermSym t P) =
      (C ((t.2 : K) * evalMonA a t.1.2) * monomialOfTuple K (exp5ToFun t.1.1)) * evalSym a P := by
  induction P with | nil => simp [mulTermSym, evalSym] | cons u P ih =>
    rw [mulTermSym, List.foldr_cons, evalSym_insertSym, ← mulTermSym, ih, evalSym_cons, mul_add,
      exp5ToFun_add, monomialOfTuple_add, evalMonA_monAMul]
    simp only [Int.cast_mul, map_mul]; ring
private lemma evalSym_mulSym {K : Type*} [CommRing K] (a : Fin 17 → K) (P Q : SparseSym) :
    evalSym a (mulSym P Q) = evalSym a P * evalSym a Q := by
  induction P with | nil => simp [mulSym, evalSym] | cons t P ih =>
    rw [mulSym, List.foldr_cons, evalSym_addSym, evalSym_mulTermSym, ← mulSym, ih,
      evalSym_cons, add_mul]
private lemma evalSym_powSym {K : Type*} [CommRing K] (a : Fin 17 → K) (P : SparseSym) (n : ℕ) :
    evalSym a (powSym P n) = (evalSym a P) ^ n := by
  induction n with
  | zero => simp [powSym, evalSym, evalMonA, exp5ToFun_zero]
  | succ n ih => rw [powSym, evalSym_mulSym, ih, pow_succ']
private def evalPolyA {K : Type*} [CommRing K] (a : Fin 17 → K) (P : PolyA) : K :=
  (P.map fun t ↦ (t.2 : K) * evalMonA a t.1).sum
private lemma evalPolyA_cons {K : Type*} [CommRing K] (a : Fin 17 → K) (t : MonA × ℤ)
    (P : PolyA) : evalPolyA a (t :: P) = (t.2 : K) * evalMonA a t.1 + evalPolyA a P := rfl
private lemma evalPolyA_append {K : Type*} [CommRing K] (a : Fin 17 → K) (P Q : PolyA) :
    evalPolyA a (P ++ Q) = evalPolyA a P + evalPolyA a Q := by simp [evalPolyA]
private def insertPolyA (t : MonA × ℤ) : PolyA → PolyA
  | [] => if t.2 == 0 then [] else [t]
  | u :: us =>
      if t.1 == u.1 then let c := t.2 + u.2; if c == 0 then us else (u.1, c) :: us
      else if monALt t.1 u.1 then if t.2 == 0 then u :: us else t :: u :: us
      else u :: insertPolyA t us
private lemma evalPolyA_insertPolyA {K : Type*} [CommRing K] (a : Fin 17 → K) (t : MonA × ℤ)
    (P : PolyA) : evalPolyA a (insertPolyA t P) = (t.2 : K) * evalMonA a t.1 + evalPolyA a P := by
  induction P with
  | nil =>
    simp only [insertPolyA]; split_ifs with h
    · rw [beq_iff_eq.mp h]; simp [evalPolyA]
    · simp [evalPolyA]
  | cons u us ih =>
    simp only [insertPolyA]; split_ifs with h1 h2 _ h4
    · rw [beq_iff_eq] at h1 h2; rw [evalPolyA_cons, ← h1, ← add_assoc, ← add_mul,
        show ((t.2 : K) + u.2) = ((t.2 + u.2 : ℤ) : K) by push_cast; rfl, h2]; simp
    · rw [beq_iff_eq] at h1; rw [evalPolyA_cons, evalPolyA_cons, h1]; push_cast; ring
    · rw [beq_iff_eq] at h4; simp [h4, evalPolyA_cons]
    · rw [evalPolyA_cons, evalPolyA_cons]
    · rw [evalPolyA_cons, evalPolyA_cons, ih, add_left_comm]
private def normalizePolyA (P : PolyA) : PolyA := P.foldr insertPolyA []
private lemma evalPolyA_normalizePolyA {K : Type*} [CommRing K] (a : Fin 17 → K) (P : PolyA) :
    evalPolyA a (normalizePolyA P) = evalPolyA a P := by
  induction P with | nil => rfl | cons t P ih =>
    rw [normalizePolyA, List.foldr_cons, evalPolyA_insertPolyA, ← normalizePolyA, ih]
    rw [evalPolyA_cons]
private def scalePolyA (k : ℤ) (P : PolyA) : PolyA := P.map fun t ↦ (t.1, k * t.2)
private lemma evalPolyA_scalePolyA {K : Type*} [CommRing K] (a : Fin 17 → K) (k : ℤ) (P : PolyA) :
    evalPolyA a (scalePolyA k P) = (k : K) * evalPolyA a P := by
  induction P with | nil => simp [scalePolyA, evalPolyA] | cons t P ih =>
    rw [scalePolyA, List.map_cons, evalPolyA_cons, evalPolyA_cons, mul_add, ← scalePolyA, ih]
    push_cast; ring
private def symCoeff (P : SparseSym) (e : Exp5) : PolyA :=
  P.foldr (fun t acc ↦ if t.1.1 == e then (t.1.2, t.2) :: acc else acc) []
private lemma tupleCoeff_evalSym {K : Type*} [CommRing K] (a : Fin 17 → K) (P : SparseSym)
    (e : Exp5) : tupleCoeff (evalSym a P) (exp5ToFun e) = evalPolyA a (symCoeff P e) := by
  induction P with | nil => simp [evalSym, symCoeff, evalPolyA] | cons t P ih =>
    rw [evalSym_cons, tupleCoeff_add, tupleCoeff_C_mul, tupleCoeff_monomialOfTuple, ih]
    dsimp only [symCoeff]; rw [List.foldr_cons]; by_cases h : t.1.1 = e
    · simp [h, evalPolyA_cons]
    · simp [h, show exp5ToFun t.1.1 ≠ exp5ToFun e from fun h' ↦ h (injective_exp5ToFun h')]

private def symX0 : SparseSym :=
  [(((0, 0, 0, 0, 23), [0]), 1), (((0, 1, 0, 0, 6), [1]), 1), (((1, 0, 0, 0, 0), [2]), 1)]
private def symX1 : SparseSym := [(((0, 0, 0, 0, 17), [3]), 1), (((0, 1, 0, 0, 0), [4]), 1)]
private def symX2 : SparseSym :=
  [(((0, 0, 0, 0, 41), [5]), 1), (((0, 0, 0, 1, 14), [6]), 1), (((0, 0, 1, 0, 0), [7]), 1),
   (((0, 1, 0, 0, 24), [8]), 1), (((0, 2, 0, 0, 7), [9]), 1), (((1, 0, 0, 0, 18), [10]), 1),
   (((1, 1, 0, 0, 1), [11]), 1)]
private def symX3 : SparseSym :=
  [(((0, 0, 0, 0, 27), [12]), 1), (((0, 0, 0, 1, 0), [13]), 1),
   (((0, 1, 0, 0, 10), [14]), 1), (((1, 0, 0, 0, 4), [15]), 1)]
private def symS0 : SparseSym := mulSym (powSym symX0 4) symX1
private def symS1 : SparseSym := mulSym (powSym symX1 4) symX2
private def symS2 : SparseSym := mulSym (powSym symX2 2) symX3
private def symS3 : SparseSym := mulSym (powSym symX3 4) [(((0, 0, 0, 0, 1), [16]), 1)]
private def symCoeffAll (e : Exp5) : PolyA :=
  symCoeff symS0 e ++ symCoeff symS1 e ++ symCoeff symS2 e ++ symCoeff symS3 e

private lemma tupleCoeff_resonanceAlgHom_chainPoly1 {K : Type*} [CommRing K] (a : Fin 17 → K)
    (e : Exp5) :
    tupleCoeff (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)) (exp5ToFun e) =
      evalPolyA a (symCoeffAll e) + (if e = (0, 0, 0, 0, 109) then a 16 ^ 109 else 0) := by
  classical
  set rp := resonancePoly weights109 (resonanceParams1 a)
  have hx : evalSym a symX0 = rp 0 ∧ evalSym a symX1 = rp 1 ∧ evalSym a symX2 = rp 2 ∧
      evalSym a symX3 = rp 3 ∧ evalSym a [(((0, 0, 0, 0, 1), [16]), 1)] = rp 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [rw [show rp 0 = _ from resonancePoly_weights109_zero a,
        symX0]; rw [show rp 1 = _ from resonancePoly_weights109_one a, symX1];
      rw [show rp 2 = _ from resonancePoly_weights109_two a, symX2];
      rw [show rp 3 = _ from resonancePoly_weights109_three a, symX3];
      rw [show rp 4 = _ from resonancePoly_weights109_four a]] <;>
    simp [evalSym, evalMonA, monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five] <;> ring
  have hx4p : rp 4 ^ 109 = C (a 16 ^ 109) * monomialOfTuple K (exp5ToFun (0, 0, 0, 0, 109)) := by
    rw [show rp 4 = _ from resonancePoly_weights109_four a, mul_pow, ← map_pow]
    simp [monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five]
  have hW : resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K) =
      evalSym a symS0 + evalSym a symS1 + evalSym a symS2 + evalSym a symS3 +
        C (a 16 ^ 109) * monomialOfTuple K (exp5ToFun (0, 0, 0, 0, 109)) := by
    rw [chainPoly1_eq]; simp only [map_add, map_mul, map_pow, resonanceAlgHom_X]
    change rp 0 ^ 4 * rp 1 + rp 1 ^ 4 * rp 2 + rp 2 ^ 2 * rp 3 + rp 3 ^ 4 * rp 4 + rp 4 ^ 109 = _
    rw [← hx.1, ← hx.2.1, ← hx.2.2.1, ← hx.2.2.2.1, hx4p]
    conv_lhs => lhs; rhs; rhs; rw [← hx.2.2.2.2]
    rw [symS0, symS1, symS2, symS3]
    simp only [evalSym_mulSym, evalSym_powSym, add_assoc, ← map_pow]
  rw [hW]; simp only [tupleCoeff_add, tupleCoeff_evalSym, symCoeffAll, evalPolyA_append,
    tupleCoeff_C_mul, tupleCoeff_monomialOfTuple]
  congr 1; simp only [show (exp5ToFun (0, 0, 0, 0, 109) = exp5ToFun e) ↔ (e = (0, 0, 0, 0, 109))
    from ⟨fun h ↦ (injective_exp5ToFun h).symm, fun h ↦ h ▸ rfl⟩, mul_ite, mul_one, mul_zero]

/-- Expected diagonal polynomial expressions in `a 0 .. a 16` (`main.tex:491-495`). -/
def ex1DiagExpr {K : Type*} [CommRing K] (a : Fin 17 → K) (r : Fin 5) : K :=
  match r.1 with
  | 0 => a 2 ^ 4 * a 4 | 1 => a 4 ^ 4 * a 7 | 2 => a 7 ^ 2 * a 13 | 3 => a 13 ^ 4 * a 16
  | _ => 4 * a 0 ^ 3 * a 2 * a 3 + a 3 ^ 4 * a 10 + 2 * a 5 * a 10 * a 12 +
      a 5 ^ 2 * a 15 + 4 * a 12 ^ 3 * a 15 * a 16

/-- Expected non-diagonal polynomial expressions in `a 0 .. a 16` (`main.tex:504-572`, with `+`
restored in eq. (55) at `main.tex:518`). -/
@[expose] def ex1NonDiagExpr {K : Type*} [CommRing K] (a : Fin 17 → K) (q : Fin 17) : K :=
  if q.1 = 0 then 4 * a 0 ^ 4 * a 3 - 4 * a 1 * a 2 ^ 3 * a 3 - 4 * a 0 * a 2 ^ 3 * a 4 +
    4 * a 3 ^ 4 * a 5 + 4 * a 5 ^ 2 * a 12 - 2 * a 10 * a 11 * a 15 + 4 * a 12 ^ 4 * a 16 -
    4 * a 14 * a 15 ^ 3 * a 16 + 4 * a 16 ^ 109
  else if q.1 = 1 then 16 * a 0 ^ 3 * a 1 * a 3 + 4 * a 0 ^ 4 * a 4 - 4 * a 1 * a 2 ^ 3 * a 4 +
    16 * a 3 ^ 3 * a 4 * a 5 + 4 * a 3 ^ 4 * a 8 + 8 * a 5 * a 8 * a 12 +
    4 * a 5 ^ 2 * a 14 - a 11 ^ 2 * a 15 + 16 * a 12 ^ 3 * a 14 * a 16
  else if q.1 = 3 then 4 * a 3 * (a 2 ^ 4 - a 4 ^ 3 * a 7) - 2 * a 7 * a 9 * a 14 +
    4 * a 15 ^ 4 * a 16
  else if q.1 = 5 then (a 4 ^ 4 - a 7 * a 13) * a 5 + a 1 ^ 4 * a 3 +
    4 * a 0 * a 1 ^ 3 * a 4 + 4 * a 3 * a 4 ^ 3 * a 8 + 6 * a 3 ^ 2 * a 4 ^ 2 * a 9 -
    a 6 * a 7 * a 12 + a 9 ^ 2 * a 12 + 2 * a 8 * a 9 * a 14 + a 14 ^ 4 * a 16
  else if q.1 = 6 then a 6 * (a 4 ^ 4 - a 7 * a 13) + a 9 ^ 2 * a 13
  else if q.1 = 8 then a 1 ^ 4 * a 4 + (a 4 ^ 4 - a 7 * a 13) * a 8 - a 6 * a 7 * a 14 +
    a 9 ^ 2 * a 14 + 4 * a 3 * a 4 ^ 3 * a 9
  else if q.1 = 9 then 2 * a 9 * (a 4 ^ 4 - a 7 * a 13)
  else if q.1 = 10 then (a 4 ^ 4 - a 7 * a 13) * a 10 + 4 * a 1 ^ 3 * a 2 * a 4 -
    a 6 * a 7 * a 15 + a 9 ^ 2 * a 15 + 2 * a 9 * a 11 * a 14 + 4 * a 3 * a 4 ^ 3 * a 11
  else if q.1 = 11 then 2 * a 11 * (a 4 ^ 4 - a 7 * a 13)
  else if q.1 = 12 then 4 * a 12 * (a 7 ^ 2 - a 13 ^ 3 * a 16) - a 6 ^ 2 * a 13
  else if q.1 = 14 then 4 * a 14 * (a 7 ^ 2 - a 13 ^ 3 * a 16)
  else if q.1 = 15 then 4 * a 15 * (a 7 ^ 2 - a 13 ^ 3 * a 16)
  else 0

/-- Scalar factor (`2` for eqs. 55, 56, 57, 59; `1` otherwise) relating
$A_r C[W_2, V_{r,j} f_r] - C[W_2, s_r V_{r,j}]$ to `ex1NonDiagExpr a q`. -/
@[expose] def ex1NonDiagScale (q : Fin 17) : ℕ :=
  if q ∈ ({5, 6, 8, 10} : Finset (Fin 17)) then 2 else 1

private def ex1DiagPolyA : Fin 5 → PolyA
  | 0 => [([2, 2, 2, 2, 4], 1)] | 1 => [([4, 4, 4, 4, 7], 1)] | 2 => [([7, 7, 13], 1)]
  | 3 => [([13, 13, 13, 13, 16], 1)] | 4 => [([0, 0, 0, 2, 3], 4), ([3, 3, 3, 3, 10], 1),
      ([5, 10, 12], 2), ([5, 5, 15], 1), ([12, 12, 12, 15, 16], 4)]
private def ex1NonDiagPolyA : Fin 17 → PolyA
  | 0 => [([0, 0, 0, 0, 3], 4), ([1, 2, 2, 2, 3], -4), ([0, 2, 2, 2, 4], -4),
      ([3, 3, 3, 3, 5], 4), ([5, 5, 12], 4), ([10, 11, 15], -2),
      ([12, 12, 12, 12, 16], 4), ([14, 15, 15, 15, 16], -4)]
  | 1 => [([0, 0, 0, 1, 3], 16), ([0, 0, 0, 0, 4], 4), ([1, 2, 2, 2, 4], -4),
      ([3, 3, 3, 4, 5], 16), ([3, 3, 3, 3, 8], 4), ([5, 8, 12], 8),
      ([5, 5, 14], 4), ([11, 11, 15], -1), ([12, 12, 12, 14, 16], 16)]
  | 3 => [([2, 2, 2, 2, 3], 4), ([3, 4, 4, 4, 7], -4), ([7, 9, 14], -2),
      ([15, 15, 15, 15, 16], 4)]
  | 5 => [([4, 4, 4, 4, 5], 1), ([5, 7, 13], -1), ([1, 1, 1, 1, 3], 1), ([0, 1, 1, 1, 4], 4),
      ([3, 4, 4, 4, 8], 4), ([3, 3, 4, 4, 9], 6), ([6, 7, 12], -1), ([9, 9, 12], 1),
      ([8, 9, 14], 2), ([14, 14, 14, 14, 16], 1)]
  | 6 => [([4, 4, 4, 4, 6], 1), ([6, 7, 13], -1), ([9, 9, 13], 1)]
  | 8 => [([1, 1, 1, 1, 4], 1), ([4, 4, 4, 4, 8], 1), ([7, 8, 13], -1),
      ([6, 7, 14], -1), ([9, 9, 14], 1), ([3, 4, 4, 4, 9], 4)]
  | 9 => [([4, 4, 4, 4, 9], 2), ([7, 9, 13], -2)]
  | 10 => [([4, 4, 4, 4, 10], 1), ([7, 10, 13], -1), ([1, 1, 1, 2, 4], 4), ([6, 7, 15], -1),
      ([9, 9, 15], 1), ([9, 11, 14], 2), ([3, 4, 4, 4, 11], 4)]
  | 11 => [([4, 4, 4, 4, 11], 2), ([7, 11, 13], -2)]
  | 12 => [([7, 7, 12], 4), ([12, 13, 13, 13, 16], -4), ([6, 6, 13], -1)]
  | 14 => [([7, 7, 14], 4), ([13, 13, 13, 14, 16], -4)]
  | 15 => [([7, 7, 15], 4), ([13, 13, 13, 15, 16], -4)] | _ => []
private lemma symChecks_eq_true :
    ((List.finRange 5).all fun r ↦
      normalizePolyA (symCoeffAll (ex1LoopTuple r)) == normalizePolyA (ex1DiagPolyA r)) &&
    (((List.finRange 17).filter fun q ↦ q ∉ ex1DiagFinset).all fun q ↦
      normalizePolyA (scalePolyA (ex1Exp (ex1ResCoord q) : ℤ)
          (symCoeffAll (exp5Add (ex1ResTuple q) (ex1FTuple (ex1ResCoord q)))) ++
        scalePolyA (-1) (symCoeffAll (exp5Add (ex1STuple (ex1ResCoord q)) (ex1ResTuple q)))) ==
      normalizePolyA (scalePolyA (ex1NonDiagScale q : ℤ) (ex1NonDiagPolyA q))) = true := by decide
private lemma evalPolyA_ex1DiagPolyA {K : Type*} [CommRing K] (a : Fin 17 → K) (r : Fin 5) :
    evalPolyA a (ex1DiagPolyA r) = ex1DiagExpr a r := by
  fin_cases r <;> (simp [ex1DiagPolyA, ex1DiagExpr, evalPolyA, evalMonA]; ring)
private lemma evalPolyA_ex1NonDiagPolyA {K : Type*} [CommRing K] (a : Fin 17 → K)
    {q : Fin 17} (hq : q ≠ 0) : evalPolyA a (ex1NonDiagPolyA q) = ex1NonDiagExpr a q := by
  fin_cases q; · exact absurd rfl hq
  all_goals first | (simp [ex1NonDiagPolyA, ex1NonDiagExpr, evalPolyA, evalMonA]; done) |
    (simp [ex1NonDiagPolyA, ex1NonDiagExpr, evalPolyA, evalMonA]; ring)

/-- Exact polynomial formula for each diagonal coefficient $C[W_1^0(f_a(y)), y_r^{A_r} y_{r+1}]$
matching `main.tex:491-495`. -/
theorem tupleCoeff_chainPoly1_diag {K : Type*} [CommRing K] (a : Fin 17 → K) (r : Fin 5) :
    tupleCoeff (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)) (loopMatrix1 r) =
      ex1DiagExpr a r := by
  have hne : ex1LoopTuple r ≠ (0, 0, 0, 0, 109) := by revert r; decide
  have hcheck : normalizePolyA (symCoeffAll (ex1LoopTuple r)) = normalizePolyA (ex1DiagPolyA r) :=
    beq_iff_eq.mp (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp symChecks_eq_true).1
      r (List.mem_finRange r))
  rw [loopMatrix1_eq_exp5, tupleCoeff_resonanceAlgHom_chainPoly1,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero, ← evalPolyA_normalizePolyA a, hcheck,
    evalPolyA_normalizePolyA, evalPolyA_ex1DiagPolyA]

/-- Exact characterization of the 5 diagonal equations `ex1DiagEqs` (`main.tex:491-495`). -/
theorem ex1DiagEqs_resonanceAlgHom_iff {K : Type*} [CommRing K] (a : Fin 17 → K) :
    ex1DiagEqs (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)) ↔
      a 2 ^ 4 * a 4 = 1 ∧ a 4 ^ 4 * a 7 = 1 ∧ a 7 ^ 2 * a 13 = 1 ∧
      a 13 ^ 4 * a 16 = 1 ∧
      4 * a 0 ^ 3 * a 2 * a 3 + a 3 ^ 4 * a 10 + 2 * a 5 * a 10 * a 12 +
        a 5 ^ 2 * a 15 + 4 * a 12 ^ 3 * a 15 * a 16 = 1 := by
  simp only [ex1DiagEqs_iff, Fin.forall_fin_succ, Fin.isValue, tupleCoeff_chainPoly1_diag,
    ex1DiagExpr]
  exact ⟨fun ⟨h0, h1, h2, h3, h4, _⟩ ↦ ⟨h0, h1, h2, h3, h4⟩,
    fun ⟨h0, h1, h2, h3, h4⟩ ↦ ⟨h0, h1, h2, h3, h4, fun i ↦ Fin.elim0 i⟩⟩

/-- Exact polynomial identity for every non-diagonal ideal expression
$A_r C[W_2, V_{r,j} f_r] - C[W_2, s_r V_{r,j}] = s_q \cdot \mathrm{ex1NonDiagExpr}(a, q)$
(`main.tex:504-572`, with `+` restored at `main.tex:518`). -/
theorem ex1NonDiagEq_resonanceAlgHom {K : Type*} [CommRing K] (a : Fin 17 → K)
    {q : Fin 17} (hq : q ∈ ex1NonDiagFinset) :
    (ex1Exp (ex1ResCoord q) : K) *
        tupleCoeff (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K))
          (ex1ResExp q + ex1FExp (ex1ResCoord q)) -
      tupleCoeff (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K))
          (ex1SExp (ex1ResCoord q) + ex1ResExp q) =
      (ex1NonDiagScale q : K) * ex1NonDiagExpr a q := by
  have hev := congrArg (evalPolyA a) (beq_iff_eq.mp (List.all_eq_true.mp
    ((Bool.and_eq_true _ _).mp symChecks_eq_true).2 q
    (List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true (Finset.mem_sdiff.mp hq).2⟩)))
  rw [evalPolyA_normalizePolyA, evalPolyA_normalizePolyA, evalPolyA_append, evalPolyA_scalePolyA,
    evalPolyA_scalePolyA, evalPolyA_scalePolyA] at hev
  have hs_ne : ∀ p ∈ ex1NonDiagFinset,
      exp5Add (ex1STuple (ex1ResCoord p)) (ex1ResTuple p) ≠ (0, 0, 0, 0, 109) := by decide
  have hf_eq : ∀ p ∈ ex1NonDiagFinset,
      (exp5Add (ex1ResTuple p) (ex1FTuple (ex1ResCoord p)) == (0, 0, 0, 0, 109)) = (p == 0) := by
    decide
  rw [ex1ResExp, ex1FExp, ex1SExp, ← exp5ToFun_add, ← exp5ToFun_add,
    tupleCoeff_resonanceAlgHom_chainPoly1, tupleCoeff_resonanceAlgHom_chainPoly1,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (hs_ne q hq)), add_zero]
  by_cases hq0 : q = 0
  · subst hq0
    have hev0 : evalPolyA a (ex1NonDiagPolyA 0) + 4 * a 16 ^ 109 = ex1NonDiagExpr a 0 := by
      simp [ex1NonDiagPolyA, ex1NonDiagExpr, evalPolyA, evalMonA]; ring
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by decide)))]
    rw [show ex1Exp (ex1ResCoord 0) = 4 by decide, show ex1NonDiagScale 0 = 1 by decide] at hev ⊢
    push_cast at hev ⊢; linear_combination hev + hev0
  · have hfn : exp5Add (ex1ResTuple q) (ex1FTuple (ex1ResCoord q)) ≠ (0, 0, 0, 0, 109) :=
      fun h ↦ hq0 (beq_iff_eq.mp ((hf_eq q hq).symm.trans (beq_iff_eq.mpr h)))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfn), add_zero, evalPolyA_ex1NonDiagPolyA a hq0]
      at *
    push_cast at hev; linear_combination hev

/-- When `(2 : K) ≠ 0`, `ex1NonDiagEqs` on `W₁⁰(f_a(y))` reduces to `ex1NonDiagExpr a q = 0`
(`main.tex:504-572`, repaired at `main.tex:518`). -/
theorem ex1NonDiagEqs_resonanceAlgHom_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a : Fin 17 → K) :
    ex1NonDiagEqs (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)) ↔
      ∀ q ∈ ex1NonDiagFinset, ex1NonDiagExpr a q = 0 := by
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · have hq' := h q hq; rw [ex1NonDiagEq_resonanceAlgHom a hq] at hq'
    exact (mul_eq_zero.mp hq').resolve_left (by fin_cases q <;> simp [ex1NonDiagScale, h2])
  · rw [ex1NonDiagEq_resonanceAlgHom a hq, h q hq, mul_zero]

/-- Literal printed left-hand side of eq. (55) (`main.tex:518-521`), omitting `+` between
`(a_5^4 - a_8 a_{14}) a_6` and `a_2^4 a_4`. -/
def printedEq55LHS {K : Type*} [CommRing K] (a : Fin 17 → K) : K :=
  (a 4 ^ 4 - a 7 * a 13) * a 5 * a 1 ^ 4 * a 3 + 4 * a 0 * a 1 ^ 3 * a 4 +
    4 * a 3 * a 4 ^ 3 * a 8 + 6 * a 3 ^ 2 * a 4 ^ 2 * a 9 - a 6 * a 7 * a 12 +
    a 9 ^ 2 * a 12 + 2 * a 8 * a 9 * a 14 + a 14 ^ 4 * a 16

/-- Concrete rational parameter tuple witnessing the `main.tex:518` missing-`+` erratum. -/
def erratumEq55Witness : Fin 17 → ℚ := fun q ↦ match q.1 with
  | 0 => -1 / 4 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1
  | 7 => 1 | 10 => 17 / 48 | 12 => 1 | 13 => 1 | 16 => 1 | _ => 0

/-- **Section 5 Erratum 1 (`main.tex:518`)**: `erratumEq55Witness` satisfies all 5 diagonal
equations and the exact ideal equation $2 C[W_2, y_5^{41} y_2^4] - C[W_2, y_3 y_4 y_5^{41}] = 0$
($q = 5$), whereas the literal printed LHS of eq. (55) evaluates to `-1 ≠ 0`. -/
theorem erratum_ex1_eq55_missing_plus :
    let W := resonanceAlgHom weights109 (resonanceParams1 erratumEq55Witness) (chainPoly1 ℚ)
    ex1DiagEqs W ∧
      (ex1Exp (ex1ResCoord 5) : ℚ) *
          tupleCoeff W (ex1ResExp 5 + ex1FExp (ex1ResCoord 5)) -
        tupleCoeff W (ex1SExp (ex1ResCoord 5) + ex1ResExp 5) = 0 ∧
      printedEq55LHS erratumEq55Witness ≠ 0 := by
  refine ⟨(ex1DiagEqs_resonanceAlgHom_iff erratumEq55Witness).mpr
    (by norm_num [erratumEq55Witness]), ?_, by norm_num [printedEq55LHS, erratumEq55Witness]⟩
  rw [ex1NonDiagEq_resonanceAlgHom erratumEq55Witness (by decide)]
  norm_num [ex1NonDiagScale, ex1NonDiagExpr, erratumEq55Witness]

end SymbolicEquations

end Papers.arxiv_2306_06667
