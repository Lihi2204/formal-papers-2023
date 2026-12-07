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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.Orbifold
public import Papers.arxiv_2306_06667.OrbifoldKeyEquation

/-!
# Appendix Chain--Loop Example #105 in $\mathbb{P}_{28,13,21,62,1}$ ($d = 125$)

Formalization of the Appendix of Belavin and Gepner (`arXiv:2306.06667v2`, `main.tex:680-788`),
connecting the chain polynomial $W_1^0$ and loop polynomial $W_2^0$ of degree $d = 125$ in
$\mathbb{P}_{28,13,21,62,1}$ via the 29-parameter resonance transformation, ideal reduction modulo
$(\partial_r W_2^0)$, exact solution in $\mathbb{Q}(\sqrt[3]{2}) \subset \mathbb{R} \subset
\mathbb{C}$, chiral-ring Key equations (`SatisfiesNonDiagKeyEquation`, `HasKeyEquationRelation`,
and `SatisfiesWeakKeyEquation`), and scheme isomorphism under standard Lean axioms.

## Formalization notes

- Chiral-ring Key equation verification: `nonDiagKeyEquation_appendixSol` establishes
  `SatisfiesNonDiagKeyEquation`, `weakKeyEquation_appendixSol` derives
  `SatisfiesWeakKeyEquation`, and `hasKeyEquationRelation_appendixSol` (with real and complex
  specializations) verifies `HasKeyEquationRelation`.
- `main.tex:741, 748`: claims $d = \sum_{r=1}^5 A_r$ for $A = \{4, 8, 3, 2, 97\}$, whereas
  $\sum_{r=1}^5 A_r = 114 \neq 125$ (`sum_appendixExp_ne_degree`).
- `main.tex:765`: prints $C[W_2, V_{r,j} f_r A_r] - C[W_2, s_r V_{r,j}] = 0$ with $A_r$ inside
  $C[W_2, \cdot]$ instead of $A_r C[W_2, V_{r,j} f_r] - C[W_2, s_r V_{r,j}] = 0$
  (`appendixNonDiagEqs_appendixSol`, `appendix_eq78_inside_counterexample`).
- `main.tex:771`: omits `- 1` in $C[W_2, y_r^{A_r} y_{r+1}]$ (`appendixDiagEqs_appendixSol`).
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory AlgebraicGeometry MvPolynomial

section WeightsAndPolynomials

/-- Ambient weights $(28, 13, 21, 62, 1)$ of Example #105 (`main.tex:685`). -/
def weights125 : Fin 5 → ℕ := ![28, 13, 21, 62, 1]

@[simp, grind =] theorem weights125_apply (i : Fin 5) :
    weights125 i = ![28, 13, 21, 62, 1] i := by rfl

/-- The weights `(28, 13, 21, 62, 1)` satisfy the Calabi--Yau balance $\sum k_i = 125$. -/
theorem isCalabiYauWeights_weights125 : IsCalabiYauWeights weights125 125 :=
  (isCalabiYauWeights_iff _ _).mpr ⟨fun i ↦ by fin_cases i <;> decide, by decide⟩

/-- The weights `(28, 13, 21, 62, 1)` are pairwise distinct. -/
theorem injective_weights125 : Function.Injective weights125 := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [weights125]

/-- Chain exponent matrix for $W_1^0 = x_1^4 x_2 + x_2^8 x_3 + x_3^3 x_4 + x_4^2 x_5 +
x_5^{125}$ (`main.tex:690`). -/
def chainMatrix2 : Matrix (Fin 5) (Fin 5) ℕ :=
  ![![4, 1, 0, 0, 0], ![0, 8, 1, 0, 0], ![0, 0, 3, 1, 0], ![0, 0, 0, 2, 1], ![0, 0, 0, 0, 125]]

/-- Loop exponent matrix for $W_2^0 = y_1^4 y_2 + y_2^8 y_3 + y_3^3 y_4 + y_4^2 y_5 +
y_5^{97} y_1$ (`main.tex:694`). -/
def loopMatrix2 : Matrix (Fin 5) (Fin 5) ℕ :=
  ![![4, 1, 0, 0, 0], ![0, 8, 1, 0, 0], ![0, 0, 3, 1, 0], ![0, 0, 0, 2, 1], ![1, 0, 0, 0, 97]]

/-- Chain polynomial $W_1^0$ of Example #105 (`main.tex:690`). -/
noncomputable def chainPoly2 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 5) K :=
  invertiblePoly K chainMatrix2

/-- Loop polynomial $W_2^0$ of Example #105 (`main.tex:694`). -/
noncomputable def loopPoly2 (K : Type*) [CommSemiring K] : MvPolynomial (Fin 5) K :=
  invertiblePoly K loopMatrix2

/-- Expanded formula for `chainPoly2 K`. -/
theorem chainPoly2_eq (K : Type*) [CommSemiring K] :
    chainPoly2 K = X 0 ^ 4 * X 1 + X 1 ^ 8 * X 2 + X 2 ^ 3 * X 3 + X 3 ^ 2 * X 4 + X 4 ^ 125 := by
  rw [chainPoly2, invertiblePoly_def, Fin.sum_univ_five]
  simp [chainMatrix2, Fin.prod_univ_five, add_assoc]

/-- Expanded formula for `loopPoly2 K`. -/
theorem loopPoly2_eq (K : Type*) [CommSemiring K] :
    loopPoly2 K =
      X 0 ^ 4 * X 1 + X 1 ^ 8 * X 2 + X 2 ^ 3 * X 3 + X 3 ^ 2 * X 4 + X 4 ^ 97 * X 0 := by
  rw [loopPoly2, invertiblePoly_def, Fin.sum_univ_five, mul_comm (X 4 ^ 97) (X 0)]
  simp [loopMatrix2, Fin.prod_univ_five, add_assoc]

private lemma isWeightedHomogeneous_invertiblePoly_of_rows {K : Type*} [CommSemiring K]
    (A : Matrix (Fin 5) (Fin 5) ℕ) (hA : ∀ i : Fin 5, weightedDegree weights125 (A i) = 125) :
    (invertiblePoly K A).IsWeightedHomogeneous weights125 125 := by
  rw [invertiblePoly_def, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mem_weightedHomogeneousSubmodule, ← hA i, ← monomialOfTuple_eq_prod]
  exact isWeightedHomogeneous_monomialOfTuple K weights125 (A i)

/-- `chainPoly2 K` is weighted homogeneous of degree `125` with respect to `weights125`. -/
theorem isWeightedHomogeneous_chainPoly2 (K : Type*) [CommSemiring K] :
    (chainPoly2 K).IsWeightedHomogeneous weights125 125 :=
  isWeightedHomogeneous_invertiblePoly_of_rows chainMatrix2 fun i ↦ by fin_cases i <;> decide

/-- `loopPoly2 K` is weighted homogeneous of degree `125` with respect to `weights125`. -/
theorem isWeightedHomogeneous_loopPoly2 (K : Type*) [CommSemiring K] :
    (loopPoly2 K).IsWeightedHomogeneous weights125 125 :=
  isWeightedHomogeneous_invertiblePoly_of_rows loopMatrix2 fun i ↦ by fin_cases i <;> decide

/-- Exponent vector $A = \{4, 8, 3, 2, 97\}$ (`main.tex:748`). -/
def appendixExp : Fin 5 → ℕ := ![4, 8, 3, 2, 97]

@[simp, grind =] theorem appendixExp_apply (r : Fin 5) :
    appendixExp r = ![4, 8, 3, 2, 97] r := by rfl

/-- Sum of exponents $A_r$: $4 + 8 + 3 + 2 + 97 = 114$. -/
theorem sum_appendixExp : (∑ r : Fin 5, appendixExp r) = 114 := by decide

/-- Erratum refutation (`main.tex:741, 748`): $\sum_{r=1}^5 A_r = 114 \neq 125 = d$. -/
theorem sum_appendixExp_ne_degree : (∑ r : Fin 5, appendixExp r) ≠ 125 := by decide

end WeightsAndPolynomials

section ResonanceBasis

private abbrev Exp5 := ℕ × ℕ × ℕ × ℕ × ℕ

private def exp5ToFun (e : Exp5) : Fin 5 → ℕ
  | 0 => e.1 | 1 => e.2.1 | 2 => e.2.2.1 | 3 => e.2.2.2.1 | 4 => e.2.2.2.2

private def funToExp5 (e : Fin 5 → ℕ) : Exp5 := (e 0, e 1, e 2, e 3, e 4)

private lemma exp5ToFun_funToExp5 (e : Fin 5 → ℕ) : exp5ToFun (funToExp5 e) = e := by
  ext i; fin_cases i <;> rfl

private lemma injective_exp5ToFun : Function.Injective exp5ToFun := fun a b h ↦ by
  have h' : ∀ i : Fin 5, exp5ToFun a i = exp5ToFun b i := congrFun h
  rcases a with ⟨_, _, _, _, _⟩; rcases b with ⟨_, _, _, _, _⟩
  have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; have h3 := h' 3; have h4 := h' 4
  simp only [exp5ToFun] at h0 h1 h2 h3 h4; simp [h0, h1, h2, h3, h4]

private def exp5Add (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private lemma exp5ToFun_add (a b : Exp5) : exp5ToFun (exp5Add a b) = exp5ToFun a + exp5ToFun b :=
  by ext i; fin_cases i <;> rfl

private def exp5Lt (a b : Exp5) : Bool :=
  if a.1 ≠ b.1 then a.1 < b.1 else if a.2.1 ≠ b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 ≠ b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 ≠ b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1 else a.2.2.2.2 < b.2.2.2.2

/-- Coordinate index $r \in \mathrm{Fin}\,5$ associated to parameter $q \in \mathrm{Fin}\,29$
(1-based `a(q + 1)` in `main.tex:701-722`). -/
def appendixResCoord (q : Fin 29) : Fin 5 :=
  if q.1 < 5 then 0 else if q.1 < 7 then 1 else if q.1 < 10 then 2
  else if q.1 < 28 then 3 else 4

private def appendixResList : List Exp5 :=
  [(0, 0, 0, 0, 28), (0, 0, 1, 0, 7), (0, 1, 0, 0, 15), (0, 2, 0, 0, 2), (1, 0, 0, 0, 0),
   (0, 0, 0, 0, 13), (0, 1, 0, 0, 0), (0, 0, 0, 0, 21), (0, 0, 1, 0, 0), (0, 1, 0, 0, 8),
   (0, 0, 0, 0, 62), (0, 0, 0, 1, 0), (0, 0, 1, 0, 41), (0, 0, 2, 0, 20), (0, 1, 0, 0, 49),
   (0, 1, 1, 0, 28), (0, 1, 2, 0, 7), (0, 2, 0, 0, 36), (0, 2, 1, 0, 15), (0, 3, 0, 0, 23),
   (0, 3, 1, 0, 2), (0, 4, 0, 0, 10), (1, 0, 0, 0, 34), (1, 0, 1, 0, 13), (1, 1, 0, 0, 21),
   (1, 1, 1, 0, 0), (1, 2, 0, 0, 8), (2, 0, 0, 0, 6), (0, 0, 0, 0, 1)]

private def appendixResTuple (q : Fin 29) : Exp5 :=
  appendixResList.getD q.1 (0, 0, 0, 0, 1)

/-- Resonance exponent tuple $V_{r,j}$ attached to parameter index $q \in \mathrm{Fin}\,29$
(matching `a(q + 1)` in `main.tex:701-722`). -/
def appendixResExp (q : Fin 29) : Fin 5 → ℕ := exp5ToFun (appendixResTuple q)

/-- Exact resonance parameter table mapping `a : Fin 29 → K` (1-based `a(1)...a(29)`) onto
$\mathcal{R}_i(w)$ (`main.tex:701-722`). -/
def resonanceParams2 {K : Type*} [Zero K] (a : Fin 29 → K) (i : Fin 5) (e : Fin 5 → ℕ) : K :=
  match (List.finRange 29).find? fun q ↦
      appendixResCoord q == i && appendixResTuple q == funToExp5 e with
  | some q => a q
  | none => 0

private lemma injective_appendixResExp : Function.Injective appendixResExp := fun q₁ q₂ h ↦ by
  have hnodup : (List.map appendixResTuple (List.finRange 29)).Nodup := by decide
  exact (List.nodup_map_iff_inj_on (List.nodup_finRange 29)).mp hnodup
    q₁ (List.mem_finRange q₁) q₂ (List.mem_finRange q₂) (injective_exp5ToFun h)

/-- Evaluation of `resonanceParams2` at every resonance generator `q : Fin 29`. -/
@[simp] theorem resonanceParams2_apply {K : Type*} [Zero K] (a : Fin 29 → K) (q : Fin 29) :
    resonanceParams2 a (appendixResCoord q) (appendixResExp q) = a q := by
  have hfind : (List.finRange 29).find? (fun p ↦
      appendixResCoord p == appendixResCoord q &&
        appendixResTuple p == funToExp5 (appendixResExp q)) = some q := by revert q; decide
  simp [resonanceParams2, hfind]

/-- Cardinalities of the 5 resonance exponent sets are `[5, 2, 3, 18, 1]` (`n_j = {5,7,10,28,29}`,
`main.tex:732`). -/
theorem card_resonanceExponents_weights125 (i : Fin 5) :
    (resonanceExponents weights125 i).card = ![5, 2, 3, 18, 1] i := by
  rw [resonanceExponents_def, card_weightedMonomialFinsetOfWeights_eq_weightedMonomialCount
    weights125 isCalabiYauWeights_weights125.one_le]
  fin_cases i <;> decide

/-- Total resonance parameter count is `29` (`main.tex:725`). -/
theorem resonanceParamCount_weights125 : resonanceParamCount weights125 = 29 := by
  rw [resonanceParamCount_def]; simp_rw [card_resonanceExponents_weights125]; decide

private def appendixGroupList : Fin 5 → List (Fin 29)
  | 0 => [0, 2, 1, 3, 4] | 1 => [5, 6] | 2 => [7, 9, 8]
  | 3 => [10, 14, 12, 17, 22, 15, 19, 24, 13, 18, 23, 21, 26, 16, 27, 20, 25, 11] | 4 => [28]

private lemma appendixGroupList_nodup (i : Fin 5) : (appendixGroupList i).Nodup := by
  fin_cases i <;> decide

private lemma appendixResCoord_of_mem_appendixGroupList (i : Fin 5) {q : Fin 29}
    (hq : q ∈ appendixGroupList i) : appendixResCoord q = i := by
  fin_cases i <;> revert q <;> decide

private lemma resonancePoly_weights125_eq_list {K : Type*} [CommSemiring K] (a : Fin 29 → K)
    (i : Fin 5) :
    resonancePoly weights125 (resonanceParams2 a) i =
      ((appendixGroupList i).map fun q ↦ C (a q) * monomialOfTuple K (appendixResExp q)).sum := by
  have hwd : ∀ q : Fin 29,
      weightedDegree weights125 (appendixResExp q) = weights125 (appendixResCoord q) := fun q ↦ by
    revert q; decide
  have hexp : resonanceExponents weights125 i =
      ((appendixGroupList i).toFinset).map ⟨appendixResExp, injective_appendixResExp⟩ := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro e he; obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp he
      rw [List.mem_toFinset] at hq; dsimp only [Function.Embedding.coeFn_mk]
      rw [mem_resonanceExponents_iff isCalabiYauWeights_weights125.one_le, hwd,
        appendixResCoord_of_mem_appendixGroupList i hq]
    · rw [Finset.card_map, List.toFinset_card_of_nodup (appendixGroupList_nodup i),
        card_resonanceExponents_weights125]; fin_cases i <;> decide
  rw [resonancePoly_def, hexp, Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl (fun q hq ↦ by
    rw [← appendixResCoord_of_mem_appendixGroupList i (List.mem_toFinset.mp hq),
      resonanceParams2_apply]), List.sum_toFinset _ (appendixGroupList_nodup i)]

/-- Explicit resonance polynomial for $x_1$ matching `main.tex:701-702`. -/
theorem resonancePoly_weights125_zero {K : Type*} [CommSemiring K] (a : Fin 29 → K) :
    resonancePoly weights125 (resonanceParams2 a) 0 =
      C (a 0) * X 4 ^ 28 + C (a 2) * X 1 * X 4 ^ 15 + C (a 1) * X 2 * X 4 ^ 7 +
        C (a 3) * X 1 ^ 2 * X 4 ^ 2 + C (a 4) * X 0 := by
  rw [resonancePoly_weights125_eq_list]
  simp [appendixGroupList, monomialOfTuple_eq_prod, appendixResExp, appendixResTuple,
    appendixResList, exp5ToFun, Fin.prod_univ_five, add_assoc, mul_assoc]

/-- Explicit resonance polynomial for $x_2$ matching `main.tex:703`. -/
theorem resonancePoly_weights125_one {K : Type*} [CommSemiring K] (a : Fin 29 → K) :
    resonancePoly weights125 (resonanceParams2 a) 1 = C (a 5) * X 4 ^ 13 + C (a 6) * X 1 := by
  rw [resonancePoly_weights125_eq_list]
  simp [appendixGroupList, monomialOfTuple_eq_prod, appendixResExp, appendixResTuple,
    appendixResList, exp5ToFun, Fin.prod_univ_five]

/-- Explicit resonance polynomial for $x_3$ matching `main.tex:705-706`. -/
theorem resonancePoly_weights125_two {K : Type*} [CommSemiring K] (a : Fin 29 → K) :
    resonancePoly weights125 (resonanceParams2 a) 2 =
      C (a 7) * X 4 ^ 21 + C (a 9) * X 1 * X 4 ^ 8 + C (a 8) * X 2 := by
  rw [resonancePoly_weights125_eq_list]
  simp [appendixGroupList, monomialOfTuple_eq_prod, appendixResExp, appendixResTuple,
    appendixResList, exp5ToFun, Fin.prod_univ_five, add_assoc, mul_assoc]

/-- Explicit resonance polynomial for $x_4$ matching `main.tex:708-720`. -/
theorem resonancePoly_weights125_three {K : Type*} [CommSemiring K] (a : Fin 29 → K) :
    resonancePoly weights125 (resonanceParams2 a) 3 =
      C (a 10) * X 4 ^ 62 + C (a 14) * X 1 * X 4 ^ 49 + C (a 12) * X 2 * X 4 ^ 41 +
        C (a 17) * X 1 ^ 2 * X 4 ^ 36 + C (a 22) * X 0 * X 4 ^ 34 +
        C (a 15) * X 1 * X 2 * X 4 ^ 28 + C (a 19) * X 1 ^ 3 * X 4 ^ 23 +
        C (a 24) * X 0 * X 1 * X 4 ^ 21 + C (a 13) * X 2 ^ 2 * X 4 ^ 20 +
        C (a 18) * X 1 ^ 2 * X 2 * X 4 ^ 15 + C (a 23) * X 0 * X 2 * X 4 ^ 13 +
        C (a 21) * X 1 ^ 4 * X 4 ^ 10 + C (a 26) * X 0 * X 1 ^ 2 * X 4 ^ 8 +
        C (a 16) * X 1 * X 2 ^ 2 * X 4 ^ 7 + C (a 27) * X 0 ^ 2 * X 4 ^ 6 +
        C (a 20) * X 1 ^ 3 * X 2 * X 4 ^ 2 + C (a 25) * X 0 * X 1 * X 2 + C (a 11) * X 3 := by
  rw [resonancePoly_weights125_eq_list]
  simp [appendixGroupList, monomialOfTuple_eq_prod, appendixResExp, appendixResTuple,
    appendixResList, exp5ToFun, Fin.prod_univ_five, add_assoc, mul_assoc]

/-- Explicit resonance polynomial for $x_5$ matching `main.tex:722`. -/
theorem resonancePoly_weights125_four {K : Type*} [CommSemiring K] (a : Fin 29 → K) :
    resonancePoly weights125 (resonanceParams2 a) 4 = C (a 28) * X 4 := by
  rw [resonancePoly_weights125_eq_list]
  simp [appendixGroupList, monomialOfTuple_eq_prod, appendixResExp, appendixResTuple,
    appendixResList, exp5ToFun, Fin.prod_univ_five]

end ResonanceBasis

section IdealReduction

private def appendixFTuple : Fin 5 → Exp5
  | 0 => (0, 0, 0, 0, 97) | 1 => (4, 0, 0, 0, 0) | 2 => (0, 8, 0, 0, 0)
  | 3 => (0, 0, 3, 0, 0) | 4 => (0, 0, 0, 2, 0)

private def appendixSTuple : Fin 5 → Exp5
  | 0 => (3, 1, 0, 0, 0) | 1 => (0, 7, 1, 0, 0) | 2 => (0, 0, 2, 1, 0)
  | 3 => (0, 0, 0, 1, 1) | 4 => (1, 0, 0, 0, 96)

/-- Exponent tuple of $f_r \in \{y_5^{97}, y_1^4, y_2^8, y_3^3, y_4^2\}$ (`main.tex:751`). -/
def appendixFExp (r : Fin 5) : Fin 5 → ℕ := exp5ToFun (appendixFTuple r)

/-- Exponent tuple of $s_r = y_r^{A_r - 1} y_{r+1}$ (`main.tex:755`). -/
def appendixSExp (r : Fin 5) : Fin 5 → ℕ := exp5ToFun (appendixSTuple r)

/-- Monomial vector $f_r$ (`main.tex:751`). -/
noncomputable def appendixFVec (K : Type*) [CommSemiring K] (r : Fin 5) :
    MvPolynomial (Fin 5) K :=
  monomialOfTuple K (appendixFExp r)

/-- Monomial vector $s_r = y_r^{A_r - 1} y_{r+1}$ (`main.tex:755`). -/
noncomputable def appendixSVec (K : Type*) [CommSemiring K] (r : Fin 5) :
    MvPolynomial (Fin 5) K :=
  monomialOfTuple K (appendixSExp r)

/-- Partial derivatives of `loopPoly2 K`: $\partial_r W_2^0 = A_r s_r + f_r$ (`main.tex:751-756`).
-/
theorem pderiv_loopPoly2 {K : Type*} [CommRing K] (r : Fin 5) :
    pderiv r (loopPoly2 K) = (appendixExp r : K) • appendixSVec K r + appendixFVec K r := by
  rw [loopPoly2_eq]
  fin_cases r <;>
    (simp [appendixExp, appendixSVec, appendixFVec, appendixSExp, appendixFExp, appendixSTuple,
      appendixFTuple, monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five, Derivation.leibniz,
      Derivation.leibniz_pow, smul_eq_C_mul, map_ofNat]; ring)

/-- The 5 diagonal parameter indices `{4, 6, 8, 11, 28}` (`a(5), a(7), a(9), a(12), a(29)`). -/
def appendixDiagFinset : Finset (Fin 29) := {4, 6, 8, 11, 28}

/-- The 24 non-diagonal parameter indices in `Fin 29`. -/
def appendixNonDiagFinset : Finset (Fin 29) := Finset.univ \ appendixDiagFinset

/-- Corrected 5 diagonal equations $C[W_2, y_r^{A_r} y_{r+1}] = 1$ (supplying missing `- 1` at
`main.tex:771`). -/
def appendixDiagEqs {K : Type*} [CommSemiring K] (W : MvPolynomial (Fin 5) K) : Prop :=
  ∀ r : Fin 5, tupleCoeff W (loopMatrix2 r) = 1

/-- Corrected 24 non-diagonal equations $A_r C[W_2, V_{r,j} f_r] - C[W_2, s_r V_{r,j}] = 0$
(moving $A_r$ outside $C[W_2, \cdot]$ from `main.tex:765`). -/
def appendixNonDiagEqs {K : Type*} [CommRing K] (W : MvPolynomial (Fin 5) K) : Prop :=
  ∀ q ∈ appendixNonDiagFinset,
    (appendixExp (appendixResCoord q) : K) *
        tupleCoeff W (appendixResExp q + appendixFExp (appendixResCoord q)) -
      tupleCoeff W (appendixSExp (appendixResCoord q) + appendixResExp q) = 0

/-- Ideal reduction of $W$ modulo $(\partial_r W_2^0)$ by subtracting
$\sum_{(r,j)\text{ non-diag}} C[W, V_{r,j} f_r]\, V_{r,j}\, \partial_r W_2^0$. -/
noncomputable def appendixReduction {K : Type*} [CommRing K] (W : MvPolynomial (Fin 5) K) :
    MvPolynomial (Fin 5) K :=
  W - ∑ q ∈ appendixNonDiagFinset,
    tupleCoeff W (appendixResExp q + appendixFExp (appendixResCoord q)) •
      (monomialOfTuple K (appendixResExp q) * pderiv (appendixResCoord q) (loopPoly2 K))

/-- Every polynomial is congruent to `appendixReduction W` modulo `jacobianIdeal (loopPoly2 K)`.
-/
theorem sub_appendixReduction_mem_jacobianIdeal {K : Type*} [CommRing K]
    (W : MvPolynomial (Fin 5) K) :
    W - appendixReduction W ∈ jacobianIdeal (loopPoly2 K) := by
  rw [appendixReduction, sub_sub_cancel]
  exact Ideal.sum_mem _ fun q _ ↦ by
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (RingTheory.derivation_mem_jacobianIdeal _ _ _))

private lemma appendixResExp_mem_nonDiagResonanceExponents {q : Fin 29}
    (hq : q ∈ appendixNonDiagFinset) :
    appendixResExp q ∈ nonDiagResonanceExponents weights125 (appendixResCoord q) := by
  rw [mem_nonDiagResonanceExponents_iff,
    mem_resonanceExponents_iff isCalabiYauWeights_weights125.one_le]
  refine ⟨fun h ↦ ?_, by revert q; decide⟩
  have h' : funToExp5 (appendixResExp q) = funToExp5 (diagExponent (appendixResCoord q)) :=
    congrArg funToExp5 h
  simp only [funToExp5, diagExponent_apply] at h'
  have hdec : ∀ p ∈ appendixNonDiagFinset,
      funToExp5 (appendixResExp p) ≠
        (if (0 : Fin 5) = appendixResCoord p then 1 else 0,
         if (1 : Fin 5) = appendixResCoord p then 1 else 0,
         if (2 : Fin 5) = appendixResCoord p then 1 else 0,
         if (3 : Fin 5) = appendixResCoord p then 1 else 0,
         if (4 : Fin 5) = appendixResCoord p then 1 else 0) := by decide
  exact hdec q hq h'

/-- Every polynomial is congruent to `appendixReduction W` modulo
`nonDiagJacobianIdeal weights125 (loopPoly2 K)`. -/
theorem sub_appendixReduction_mem_nonDiagJacobianIdeal {K : Type*} [CommRing K]
    (W : MvPolynomial (Fin 5) K) :
    W - appendixReduction W ∈ nonDiagJacobianIdeal weights125 (loopPoly2 K) := by
  rw [appendixReduction, sub_sub_cancel]
  exact Ideal.sum_mem _ fun q hq ↦ by
    rw [Algebra.smul_def, ← jacobianResonanceGen_def]
    exact Ideal.mul_mem_left _ _ (jacobianResonanceGen_mem_nonDiagJacobianIdeal (loopPoly2 K)
      (appendixResExp_mem_nonDiagResonanceExponents hq))

/-- `appendixReduction W` remains weighted homogeneous of degree `125` when `W` is. -/
theorem isWeightedHomogeneous_appendixReduction {K : Type*} [CommRing K]
    {W : MvPolynomial (Fin 5) K} (hW : W.IsWeightedHomogeneous weights125 125) :
    (appendixReduction W).IsWeightedHomogeneous weights125 125 := by
  have hs : ∀ q : Fin 29,
      weightedDegree weights125 (appendixSExp (appendixResCoord q) + appendixResExp q) = 125 :=
    fun q ↦ by revert q; decide
  have hf : ∀ q : Fin 29,
      weightedDegree weights125 (appendixResExp q + appendixFExp (appendixResCoord q)) = 125 :=
    fun q ↦ by revert q; decide
  rw [appendixReduction, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule K _ 125 W).mpr hW)
    (Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_)
  rw [pderiv_loopPoly2, appendixSVec, appendixFVec, mul_add, mul_smul_comm,
    ← monomialOfTuple_add, ← monomialOfTuple_add, add_comm (appendixResExp q) (appendixSExp _)]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_
  · rw [mem_weightedHomogeneousSubmodule, ← hs q]
    exact isWeightedHomogeneous_monomialOfTuple K _ _
  · rw [mem_weightedHomogeneousSubmodule, ← hf q]
    exact isWeightedHomogeneous_monomialOfTuple K _ _

private lemma sExp_add_res_strict_chiral (q : Fin 29) (hq : q ∈ appendixNonDiagFinset)
    (i : Fin 5) : (appendixSExp (appendixResCoord q) + appendixResExp q) i < appendixExp i := by
  revert q i hq; decide

private lemma resExp_add_fExp_ne_loopMatrix2 (q : Fin 29) (hq : q ∈ appendixNonDiagFinset)
    (r : Fin 5) : appendixResExp q + appendixFExp (appendixResCoord q) ≠ loopMatrix2 r := by
  have hdec : ∀ q ∈ appendixNonDiagFinset, ∀ r : Fin 5,
      exp5Add (appendixResTuple q) (appendixFTuple (appendixResCoord q)) ≠
        funToExp5 (loopMatrix2 r) := by decide
  exact fun h ↦ hdec q hq r
    (injective_exp5ToFun (by rw [exp5ToFun_add, exp5ToFun_funToExp5]; exact h))

private def nonChiralMatch (a0 a1 a2 a3 a4 : ℕ) : Bool :=
  (List.finRange 5).any (fun r ↦ funToExp5 (loopMatrix2 r) == (a0, a1, a2, a3, a4)) ||
    (List.finRange 29).any (fun q ↦ q ∉ appendixDiagFinset &&
      exp5Add (appendixResTuple q) (appendixFTuple (appendixResCoord q)) == (a0, a1, a2, a3, a4))

private lemma nonChiral_bound_check :
    ∀ a0 ∈ List.range 5, ∀ a1 ∈ List.range 10, ∀ a2 ∈ List.range 6, ∀ a3 ∈ List.range 3,
      let a4 := 125 - (28 * a0 + 13 * a1 + 21 * a2 + 62 * a3)
      28 * a0 + 13 * a1 + 21 * a2 + 62 * a3 ≤ 125 →
      (4 ≤ a0 ∨ 8 ≤ a1 ∨ 3 ≤ a2 ∨ 2 ≤ a3 ∨ 97 ≤ a4) →
      nonChiralMatch a0 a1 a2 a3 a4 = true := by decide

private lemma eq_loopMatrix2_or_resAddF_of_nonChiral (e : Fin 5 → ℕ)
    (hdeg : weightedDegree weights125 e = 125) (hnon : ¬ ∀ i : Fin 5, e i < appendixExp i) :
    (∃ r : Fin 5, e = loopMatrix2 r) ∨ ∃ q ∈ appendixNonDiagFinset,
      e = appendixResExp q + appendixFExp (appendixResCoord q) := by
  have hsum : 28 * e 0 + 13 * e 1 + 21 * e 2 + 62 * e 3 + e 4 = 125 := by
    simpa [weightedDegree_apply, weights125, Fin.sum_univ_five, mul_comm] using hdeg
  have he4 : e 4 = 125 - (28 * e 0 + 13 * e 1 + 21 * e 2 + 62 * e 3) := by omega
  have hge : 4 ≤ e 0 ∨ 8 ≤ e 1 ∨ 3 ≤ e 2 ∨ 2 ≤ e 3 ∨ 97 ≤ e 4 := by
    push Not at hnon; rcases hnon with ⟨i, hi⟩; fin_cases i <;> simp_all [appendixExp]
  have hm := nonChiral_bound_check (e 0) (List.mem_range.mpr (by omega)) (e 1)
    (List.mem_range.mpr (by omega)) (e 2) (List.mem_range.mpr (by omega)) (e 3)
    (List.mem_range.mpr (by omega)) (by omega) (he4 ▸ hge)
  rw [nonChiralMatch, Bool.or_eq_true, List.any_eq_true, List.any_eq_true] at hm
  rcases hm with ⟨r, _, hr⟩ | ⟨q, _, hq⟩
  · refine Or.inl ⟨r, ?_⟩
    have hEq := congrArg exp5ToFun (beq_iff_eq.mp hr)
    rw [exp5ToFun_funToExp5] at hEq; rw [hEq, ← he4, ← exp5ToFun_funToExp5 e]; rfl
  · rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq
    refine Or.inr ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq.1⟩, ?_⟩
    have hEq := congrArg exp5ToFun hq.2; rw [exp5ToFun_add] at hEq
    change e = exp5ToFun (appendixResTuple q) + exp5ToFun (appendixFTuple (appendixResCoord q))
    rw [hEq, ← he4, ← exp5ToFun_funToExp5 e]; rfl

private lemma tupleCoeff_loopPoly2 {K : Type*} [CommRing K] (e : Fin 5 → ℕ) :
    tupleCoeff (loopPoly2 K) e = ∑ r : Fin 5, if loopMatrix2 r = e then 1 else 0 := by
  classical
  have hsum : loopPoly2 K = ∑ r : Fin 5, monomialOfTuple K (loopMatrix2 r) := by
    rw [loopPoly2_eq]
    simp [monomialOfTuple_eq_prod, loopMatrix2, Fin.sum_univ_five, Fin.prod_univ_five]; ring
  rw [hsum, tupleCoeff_sum]; simp [tupleCoeff_monomialOfTuple]

private lemma tupleCoeff_loopPoly2_apply {K : Type*} [CommRing K] (r : Fin 5) :
    tupleCoeff (loopPoly2 K) (loopMatrix2 r) = 1 := by
  classical
  have hinj : Function.Injective loopMatrix2 := fun r₁ r₂ h ↦ by
    fin_cases r₁ <;> fin_cases r₂ <;> simp_all [loopMatrix2]
  rw [tupleCoeff_loopPoly2, Finset.sum_eq_single r
    (fun s _ hs ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hs (hinj h)))
    (fun hr ↦ False.elim (hr (Finset.mem_univ r))), ite_eq_left rfl]

private lemma tupleCoeff_loopPoly2_eq_zero {K : Type*} [CommRing K] (e : Fin 5 → ℕ)
    (he : ∀ r : Fin 5, loopMatrix2 r ≠ e) : tupleCoeff (loopPoly2 K) e = 0 := by
  classical
  rw [tupleCoeff_loopPoly2]
  exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (he r h)

private lemma tupleCoeff_appendixReduction_sub_loop {K : Type*} [CommRing K]
    (W : MvPolynomial (Fin 5) K) (e : Fin 5 → ℕ) :
    tupleCoeff (appendixReduction W - loopPoly2 K) e =
      tupleCoeff W e - tupleCoeff (loopPoly2 K) e -
        ∑ q ∈ appendixNonDiagFinset,
          tupleCoeff W (appendixResExp q + appendixFExp (appendixResCoord q)) *
            ((appendixExp (appendixResCoord q) : K) *
                (if funToExp5 (appendixSExp (appendixResCoord q) + appendixResExp q) = funToExp5 e
                  then 1 else 0) +
              (if funToExp5 (appendixResExp q + appendixFExp (appendixResCoord q)) = funToExp5 e
                  then 1 else 0)) := by
  classical
  rw [appendixReduction, sub_right_comm, tupleCoeff_sub, tupleCoeff_sub, tupleCoeff_sum]
  congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [tupleCoeff_smul, pderiv_loopPoly2, appendixSVec, appendixFVec, mul_add, mul_smul_comm,
    ← monomialOfTuple_add, ← monomialOfTuple_add, add_comm (appendixResExp q) (appendixSExp _),
    tupleCoeff_add, tupleCoeff_smul, tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple]
  have hiff : ∀ a : Fin 5 → ℕ, (a = e) ↔ (funToExp5 a = funToExp5 e) := fun a ↦
    ⟨fun h ↦ h ▸ rfl, fun h ↦ by
      have h' := congrArg exp5ToFun h; rwa [exp5ToFun_funToExp5, exp5ToFun_funToExp5] at h'⟩
  simp only [hiff]

/-- **Ideal reduction theorem** (`main.tex:758-774`): under `appendixDiagEqs W`, reducing a
degree-`125` weighted homogeneous polynomial `W` modulo $(\partial_r W_2^0)$ produces
`loopPoly2 K` plus strictly chiral-ring monomials ($m_0 < 4, m_1 < 8, m_2 < 3, m_3 < 2,
m_4 < 97$). -/
theorem idealReduction_chiral_of_diagEqs {K : Type*} [CommRing K] {W : MvPolynomial (Fin 5) K}
    (hW : W.IsWeightedHomogeneous weights125 125) (hdiag : appendixDiagEqs W) :
    ∀ e : Fin 5 → ℕ, tupleCoeff (appendixReduction W - loopPoly2 K) e ≠ 0 →
      ∀ i : Fin 5, e i < appendixExp i := by
  intro e he; by_contra hnon
  have hhom : (appendixReduction W - loopPoly2 K).IsWeightedHomogeneous weights125 125 := by
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule K _ 125 _).mpr
        (isWeightedHomogeneous_appendixReduction hW))
      ((mem_weightedHomogeneousSubmodule K _ 125 _).mpr (isWeightedHomogeneous_loopPoly2 K))
  have hdeg : weightedDegree weights125 e = 125 := by
    by_contra hne; exact he (tupleCoeff_eq_zero_of_weightedDegree_ne hhom hne)
  have hs_zero : ∀ q ∈ appendixNonDiagFinset,
      funToExp5 (appendixSExp (appendixResCoord q) + appendixResExp q) ≠ funToExp5 e :=
    fun q hq heq ↦ hnon fun i ↦ by
      have h' := congrArg exp5ToFun heq
      rw [exp5ToFun_funToExp5, exp5ToFun_funToExp5] at h'
      exact h' ▸ sExp_add_res_strict_chiral q hq i
  have hinj_f : ∀ q₁ ∈ appendixNonDiagFinset, ∀ q₂ ∈ appendixNonDiagFinset,
      funToExp5 (appendixResExp q₁ + appendixFExp (appendixResCoord q₁)) =
        funToExp5 (appendixResExp q₂ + appendixFExp (appendixResCoord q₂)) → q₁ = q₂ := by
    decide
  rw [tupleCoeff_appendixReduction_sub_loop] at he
  let term : Fin 29 → K := fun q ↦
    tupleCoeff W (appendixResExp q + appendixFExp (appendixResCoord q)) *
      ((appendixExp (appendixResCoord q) : K) *
          (if funToExp5 (appendixSExp (appendixResCoord q) + appendixResExp q) = funToExp5 e
            then 1 else 0) +
        (if funToExp5 (appendixResExp q + appendixFExp (appendixResCoord q)) = funToExp5 e
            then 1 else 0))
  change tupleCoeff W e - tupleCoeff (loopPoly2 K) e -
      ∑ q ∈ appendixNonDiagFinset, term q ≠ 0 at he
  rcases eq_loopMatrix2_or_resAddF_of_nonChiral e hdeg hnon with ⟨r, rfl⟩ | ⟨q₀, hq₀, rfl⟩
  · have hsum0 : (∑ q ∈ appendixNonDiagFinset, term q) = 0 := Finset.sum_eq_zero fun q hq ↦ by
      dsimp only [term]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs_zero q hq h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (resExp_add_fExp_ne_loopMatrix2 q hq r (by
          have h' := congrArg exp5ToFun h
          rwa [exp5ToFun_funToExp5, exp5ToFun_funToExp5] at h')))]
      simp
    rw [hdiag r, tupleCoeff_loopPoly2_apply, hsum0, sub_self, zero_sub, neg_zero] at he
    exact he rfl
  · have hloop := tupleCoeff_loopPoly2_eq_zero (K := K) _ fun r hr ↦
      resExp_add_fExp_ne_loopMatrix2 q₀ hq₀ r hr.symm
    have hsum1 : (∑ q ∈ appendixNonDiagFinset, term q) =
        tupleCoeff W (appendixResExp q₀ + appendixFExp (appendixResCoord q₀)) := by
      rw [Finset.sum_eq_single q₀]
      · dsimp only [term]; simp [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs_zero q₀ hq₀ h))]
      · intro q hq hne; dsimp only [term]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs_zero q hq h)),
          ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne (hinj_f q hq q₀ hq₀ heq)))]; simp
      · intro hm; exact False.elim (hm hq₀)
    rw [hloop, hsum1, sub_zero, sub_self] at he; exact he rfl

private lemma resExp_add_fExp_ne_sExp_add_res :
    ∀ q₀ ∈ appendixNonDiagFinset, ∀ q ∈ appendixNonDiagFinset,
      funToExp5 (appendixResExp q + appendixFExp (appendixResCoord q)) ≠
        funToExp5 (appendixSExp (appendixResCoord q₀) + appendixResExp q₀) := by decide

private lemma sExp_add_res_injOn_unique :
    ∀ q₀ ∈ appendixNonDiagFinset, q₀ ∉ ({7, 9, 13, 16} : Finset (Fin 29)) →
      ∀ q ∈ appendixNonDiagFinset,
        funToExp5 (appendixSExp (appendixResCoord q) + appendixResExp q) =
          funToExp5 (appendixSExp (appendixResCoord q₀) + appendixResExp q₀) → q = q₀ := by
  decide

/-- Under `appendixNonDiagEqs W`, every non-colliding $s_r V_{r,j}$ ($q \notin \{7,9,13,16\}$)
vanishes in `appendixReduction W - loopPoly2 K`. -/
theorem tupleCoeff_appendixReduction_nonDiag_eq_zero {K : Type*} [CommRing K]
    {W : MvPolynomial (Fin 5) K} (hnon : appendixNonDiagEqs W) {q₀ : Fin 29}
    (hq₀ : q₀ ∈ appendixNonDiagFinset) (huniq : q₀ ∉ ({7, 9, 13, 16} : Finset (Fin 29))) :
    tupleCoeff (appendixReduction W - loopPoly2 K)
      (appendixSExp (appendixResCoord q₀) + appendixResExp q₀) = 0 := by
  let e := appendixSExp (appendixResCoord q₀) + appendixResExp q₀
  have hloop : tupleCoeff (loopPoly2 K) e = 0 := tupleCoeff_loopPoly2_eq_zero _ fun r hr ↦ by
    have hi : appendixExp r ≤ loopMatrix2 r r := by fin_cases r <;> decide
    have hlt : e r < appendixExp r := sExp_add_res_strict_chiral q₀ hq₀ r
    rw [← hr] at hlt; omega
  have hf_ne := resExp_add_fExp_ne_sExp_add_res q₀ hq₀
  have hs_uniq := sExp_add_res_injOn_unique q₀ hq₀ huniq
  rw [tupleCoeff_appendixReduction_sub_loop W e, hloop, sub_zero, Finset.sum_eq_single q₀]
  · rw [ite_eq_left rfl, ite_eq_right_iff.mpr (fun h ↦ False.elim (hf_ne q₀ hq₀ h)),
      add_zero, mul_one]
    have heq0 := hnon q₀ hq₀; rw [mul_comm]; linear_combination -heq0
  · intro q hq hne
    rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne (hs_uniq q hq heq))),
      ite_eq_right_iff.mpr (fun heq ↦ False.elim (hf_ne q hq heq))]; simp
  · intro hmiss; exact False.elim (hmiss hq₀)

end IdealReduction

section ExactSolution

private abbrev TripleZ := ℤ × ℤ × ℤ
private abbrev SparsePolyZ := List (Exp5 × TripleZ)

private def tAddZ (a b : TripleZ) : TripleZ := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def tMulZ (a b : TripleZ) : TripleZ :=
  (a.1 * b.1 + 2 * (a.2.1 * b.2.2 + a.2.2 * b.2.1),
   a.1 * b.2.1 + a.2.1 * b.1 + 2 * (a.2.2 * b.2.2),
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

private def evalTripleZ {K : Type*} [Field K] (r : K) (z : TripleZ) : K :=
  (z.1 : K) + (z.2.1 : K) * r + (z.2.2 : K) * r ^ 2

private lemma evalTripleZ_add {K : Type*} [Field K] (r : K) (a b : TripleZ) :
    evalTripleZ r (tAddZ a b) = evalTripleZ r a + evalTripleZ r b := by
  simp only [evalTripleZ, tAddZ]; push_cast; ring

private lemma evalTripleZ_mul {K : Type*} [Field K] {r : K} (hr : r ^ 3 = 2) (a b : TripleZ) :
    evalTripleZ r (tMulZ a b) = evalTripleZ r a * evalTripleZ r b := by
  simp only [evalTripleZ, tMulZ]; push_cast
  linear_combination ((a.2.1 : K) * (b.2.2 : K) + (a.2.2 : K) * (b.2.1 : K) +
    (a.2.2 : K) * (b.2.2 : K) * r) * (-hr)

private noncomputable def evalSparseZ {K : Type*} [Field K] (r : K) (P : SparsePolyZ) :
    MvPolynomial (Fin 5) K :=
  (P.map fun t ↦ C (evalTripleZ r t.2) * monomialOfTuple K (exp5ToFun t.1)).sum

private lemma evalSparseZ_nil {K : Type*} [Field K] (r : K) : evalSparseZ (K := K) r [] = 0 := by
  simp [evalSparseZ]

private lemma evalSparseZ_cons {K : Type*} [Field K] (r : K) (t : Exp5 × TripleZ)
    (P : SparsePolyZ) :
    evalSparseZ (K := K) r (t :: P) =
      C (evalTripleZ r t.2) * monomialOfTuple K (exp5ToFun t.1) + evalSparseZ r P := by
  simp [evalSparseZ]

private def insertTermZ (t : Exp5 × TripleZ) : SparsePolyZ → SparsePolyZ
  | [] => if t.2 == (0, 0, 0) then [] else [t]
  | u :: us =>
      if t.1 == u.1 then
        let c := tAddZ t.2 u.2; if c == (0, 0, 0) then us else (u.1, c) :: us
      else if exp5Lt t.1 u.1 then if t.2 == (0, 0, 0) then u :: us else t :: u :: us
      else u :: insertTermZ t us

private lemma evalSparseZ_insertTermZ {K : Type*} [Field K] (r : K) (t : Exp5 × TripleZ)
    (P : SparsePolyZ) :
    evalSparseZ (K := K) r (insertTermZ t P) =
      C (evalTripleZ r t.2) * monomialOfTuple K (exp5ToFun t.1) + evalSparseZ r P := by
  have hz : evalTripleZ r (0, 0, 0) = 0 := by simp [evalTripleZ]
  induction P with
  | nil =>
    simp only [insertTermZ]; split_ifs with h
    · rw [beq_iff_eq.mp h, hz, evalSparseZ_nil]; simp
    · simp [evalSparseZ_cons, evalSparseZ_nil]
  | cons u us ih =>
    simp only [insertTermZ]; split_ifs with h1 h2 _ h4
    · rw [beq_iff_eq] at h1 h2
      rw [evalSparseZ_cons, ← h1, ← add_assoc, ← add_mul, ← map_add, ← evalTripleZ_add, h2, hz,
        map_zero, zero_mul, zero_add]
    · rw [beq_iff_eq] at h1
      rw [evalSparseZ_cons, evalSparseZ_cons, h1, evalTripleZ_add, map_add, add_mul, add_assoc]
    · rw [beq_iff_eq] at h4
      rw [evalSparseZ_cons, h4, hz, map_zero, zero_mul, zero_add, ← evalSparseZ_cons]
    · rw [evalSparseZ_cons, evalSparseZ_cons]
    · rw [evalSparseZ_cons, evalSparseZ_cons, ih, add_left_comm]

private def sparseAddZ (P Q : SparsePolyZ) : SparsePolyZ := P.foldr insertTermZ Q

private lemma evalSparseZ_sparseAddZ {K : Type*} [Field K] (r : K) (P Q : SparsePolyZ) :
    evalSparseZ (K := K) r (sparseAddZ P Q) = evalSparseZ r P + evalSparseZ r Q := by
  induction P with
  | nil => simp [sparseAddZ, evalSparseZ_nil]
  | cons t P ih =>
    rw [sparseAddZ, List.foldr_cons, evalSparseZ_insertTermZ, evalSparseZ_cons, ← sparseAddZ, ih,
      add_assoc]

private def sparseMulTermZ (t : Exp5 × TripleZ) (P : SparsePolyZ) : SparsePolyZ :=
  P.foldr (fun u acc ↦ insertTermZ (exp5Add t.1 u.1, tMulZ t.2 u.2) acc) []

private lemma evalSparseZ_sparseMulTermZ {K : Type*} [Field K] {r : K} (hr : r ^ 3 = 2)
    (t : Exp5 × TripleZ) (P : SparsePolyZ) :
    evalSparseZ (K := K) r (sparseMulTermZ t P) =
      (C (evalTripleZ r t.2) * monomialOfTuple K (exp5ToFun t.1)) * evalSparseZ r P := by
  induction P with
  | nil => simp [sparseMulTermZ, evalSparseZ_nil]
  | cons u P ih =>
    rw [sparseMulTermZ, List.foldr_cons, evalSparseZ_insertTermZ, ← sparseMulTermZ, ih,
      evalSparseZ_cons, mul_add, exp5ToFun_add, monomialOfTuple_add, evalTripleZ_mul hr, map_mul]
    ring

private def sparseMulZ (P Q : SparsePolyZ) : SparsePolyZ :=
  P.foldr (fun t acc ↦ sparseAddZ (sparseMulTermZ t Q) acc) []

private lemma evalSparseZ_sparseMulZ {K : Type*} [Field K] {r : K} (hr : r ^ 3 = 2)
    (P Q : SparsePolyZ) :
    evalSparseZ (K := K) r (sparseMulZ P Q) = evalSparseZ r P * evalSparseZ r Q := by
  induction P with
  | nil => simp [sparseMulZ, evalSparseZ_nil]
  | cons t P ih =>
    rw [sparseMulZ, List.foldr_cons, evalSparseZ_sparseAddZ, evalSparseZ_sparseMulTermZ hr,
      ← sparseMulZ, ih, evalSparseZ_cons, add_mul]

private def sparsePowZ (P : SparsePolyZ) : ℕ → SparsePolyZ
  | 0 => [((0, 0, 0, 0, 0), (1, 0, 0))]
  | n + 1 => sparseMulZ P (sparsePowZ P n)

private lemma evalSparseZ_sparsePowZ {K : Type*} [Field K] {r : K} (hr : r ^ 3 = 2)
    (P : SparsePolyZ) (n : ℕ) :
    evalSparseZ (K := K) r (sparsePowZ P n) = (evalSparseZ r P) ^ n := by
  induction n with
  | zero =>
    simp only [sparsePowZ, evalSparseZ_cons, evalSparseZ_nil, evalTripleZ, Int.cast_one,
      Int.cast_zero, zero_mul, add_zero, map_one, one_mul, pow_zero]
    have hz : exp5ToFun (0, 0, 0, 0, 0) = 0 := by ext i; fin_cases i <;> rfl
    rw [hz, monomialOfTuple_zero]
  | succ n ih => rw [sparsePowZ, evalSparseZ_sparseMulZ hr, ih, pow_succ']

private def sparseCoeffZ (P : SparsePolyZ) (e : Exp5) : TripleZ :=
  P.foldr (fun t acc ↦ if t.1 == e then tAddZ t.2 acc else acc) (0, 0, 0)

private lemma tupleCoeff_evalSparseZ {K : Type*} [Field K] (r : K) (P : SparsePolyZ)
    (e : Exp5) :
    tupleCoeff (evalSparseZ (K := K) r P) (exp5ToFun e) = evalTripleZ r (sparseCoeffZ P e) := by
  induction P with
  | nil => simp [evalSparseZ_nil, sparseCoeffZ, evalTripleZ]
  | cons t P ih =>
    rw [evalSparseZ_cons, tupleCoeff_add, tupleCoeff_C_mul, tupleCoeff_monomialOfTuple, ih]
    dsimp only [sparseCoeffZ]; rw [List.foldr_cons]
    have hiff : (t.1 == e) = true ↔ exp5ToFun t.1 = exp5ToFun e :=
      ⟨fun h ↦ beq_iff_eq.mp h ▸ rfl, fun h ↦ beq_iff_eq.mpr (injective_exp5ToFun h)⟩
    by_cases h : exp5ToFun t.1 = exp5ToFun e
    · rw [ite_eq_left h, ite_eq_left (hiff.mpr h), mul_one, evalTripleZ_add]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h), mul_zero, zero_add]

/-- Exact solution `appendixSol r : Fin 29 → K` (`main.tex:778-787`) for any field $K$ and
$r \in K$ with $r^3 = 2$. -/
noncomputable def appendixSol {K : Type*} [Field K] (r : K) (q : Fin 29) : K :=
  match q.1 with
  | 0 => 1 / r ^ 2 | 2 => (16 - 3 * r) / 8 | 4 => 1 | 5 => 1 | 6 => 1 | 8 => 1
  | 10 => 1 | 11 => 1 | 12 => -1 / 2 | 14 => -1 / (8 * r ^ 2)
  | 17 => (640 - 12 * r - 1537 * r ^ 2) / 512 | 28 => 1 | _ => 0

/-- Explicit 19 strictly chiral-ring deformation terms `(exponent, ((z0, z1, z2), denom))`
representing `(z0 + z1 r + z2 r^2) / denom` after ideal reduction of $W_1^0(x(y))$. -/
def appendixChiralExtraTerms : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((ℤ × ℤ × ℤ) × ℕ)) :=
  [((0, 0, 2, 0, 83), ((1, 0, 0), 4)), ((0, 1, 1, 0, 91), ((128, 1, 0), 16)),
   ((0, 2, 1, 0, 78), ((13696, 12, 1537), 512)), ((0, 3, 0, 0, 86), ((-767, 32880, -6138), 2048)),
   ((0, 3, 1, 0, 65), ((56, 0, 0), 1)),
   ((0, 4, 0, 0, 73), ((2670616, 2856513, -1720888), 131072)),
   ((0, 4, 1, 0, 52), ((70, 0, 0), 1)), ((0, 5, 0, 0, 60), ((31040, -24495, 6912), 2048)),
   ((0, 5, 1, 0, 39), ((56, 0, 0), 1)), ((0, 6, 1, 0, 26), ((28, 0, 0), 1)),
   ((1, 1, 0, 0, 84), ((-5, 0, 24), 4)), ((1, 2, 0, 0, 71), ((-9, 384, -48), 16)),
   ((1, 3, 0, 0, 58), ((2129, 384, -360), 64)), ((1, 4, 0, 0, 45), ((2021, -1152, 216), 64)),
   ((2, 0, 0, 0, 69), ((0, 0, 3), 2)), ((2, 1, 0, 0, 56), ((0, 48, -3), 4)),
   ((2, 2, 0, 0, 43), ((768, 96, -45), 32)), ((2, 3, 0, 0, 30), ((768, -288, 27), 32)),
   ((3, 0, 0, 0, 41), ((0, 2, 0), 1))]

private def sparseX0_8 : SparsePolyZ :=
  [((0, 0, 0, 0, 28), (0, 4, 0)), ((0, 1, 0, 0, 15), (16, -3, 0)), ((1, 0, 0, 0, 0), (8, 0, 0))]

private def sparseX1_1 : SparsePolyZ :=
  [((0, 0, 0, 0, 13), (1, 0, 0)), ((0, 1, 0, 0, 0), (1, 0, 0))]

private def sparseX2_1 : SparsePolyZ := [((0, 0, 1, 0, 0), (1, 0, 0))]

private def sparseX3_512 : SparsePolyZ :=
  [((0, 0, 0, 0, 62), (512, 0, 0)), ((0, 0, 0, 1, 0), (512, 0, 0)),
   ((0, 0, 1, 0, 41), (-256, 0, 0)), ((0, 1, 0, 0, 49), (0, -32, 0)),
   ((0, 2, 0, 0, 36), (640, -12, -1537))]

private def sparseChainPullbackZ : SparsePolyZ :=
  let s0 := sparseMulZ [((0, 0, 0, 0, 0), (64, 0, 0))]
    (sparseMulZ (sparsePowZ sparseX0_8 4) sparseX1_1)
  let s1 := sparseMulZ [((0, 0, 0, 0, 0), (262144, 0, 0))]
    (sparseMulZ (sparsePowZ sparseX1_1 8) sparseX2_1)
  let s2 := sparseMulZ [((0, 0, 0, 0, 0), (512, 0, 0))]
    (sparseMulZ (sparsePowZ sparseX2_1 3) sparseX3_512)
  let s3 := sparseMulZ (sparsePowZ sparseX3_512 2) [((0, 0, 0, 0, 1), (1, 0, 0))]
  let s4 : SparsePolyZ := [((0, 0, 0, 0, 125), (262144, 0, 0))]
  sparseAddZ s0 (sparseAddZ s1 (sparseAddZ s2 (sparseAddZ s3 s4)))

/-- Explicit 38-term deformed polynomial $W_2 = W_1^0(x(y))$ for `appendixSol r`. -/
noncomputable def appendixDeformedPoly (K : Type*) [Field K] (r : K) : MvPolynomial (Fin 5) K :=
  C (262144 : K)⁻¹ * evalSparseZ r sparseChainPullbackZ

private noncomputable def evalChiralExtra {K : Type*} [Field K] (r : K)
    (L : List (Exp5 × (TripleZ × ℕ))) : MvPolynomial (Fin 5) K :=
  (L.map fun t ↦ C (evalTripleZ r t.2.1 / (t.2.2 : K)) * monomialOfTuple K (exp5ToFun t.1)).sum

/-- Explicit chiral-ring polynomial $W_{2,\mathrm{chiral}} = W_2^0 + \sum_{l=1}^{19} \phi_l e_l$
with all 19 deformation monomials strictly in $m_0 < 4, m_1 < 8, m_2 < 3, m_3 < 2, m_4 < 97$. -/
noncomputable def appendixChiralPoly (K : Type*) [Field K] (r : K) : MvPolynomial (Fin 5) K :=
  loopPoly2 K + evalChiralExtra r appendixChiralExtraTerms

private def scaleChiralPair (t : Exp5 × (TripleZ × ℕ)) : Exp5 × TripleZ :=
  let k : ℤ := ((262144 / t.2.2 : ℕ) : ℤ)
  (t.1, (k * t.2.1.1, k * t.2.1.2.1, k * t.2.1.2.2))

private def scaledChiralZ : SparsePolyZ := appendixChiralExtraTerms.map scaleChiralPair

private def sparseLoopTermsZ : SparsePolyZ :=
  [((0, 0, 0, 2, 1), (262144, 0, 0)), ((0, 0, 3, 1, 0), (262144, 0, 0)),
   ((0, 8, 1, 0, 0), (262144, 0, 0)), ((1, 0, 0, 0, 97), (262144, 0, 0)),
   ((4, 1, 0, 0, 0), (262144, 0, 0))]

private def sparsePderivLoopZ (r : Fin 5) : SparsePolyZ :=
  [(appendixSTuple r, ((appendixExp r : ℤ), 0, 0)), (appendixFTuple r, (1, 0, 0))]

private def sparseReductionSumZ : SparsePolyZ :=
  let D := sparseChainPullbackZ
  ((List.finRange 29).filter fun q ↦ q ∉ appendixDiagFinset).foldr (fun q acc ↦
    let c := sparseCoeffZ D (exp5Add (appendixResTuple q) (appendixFTuple (appendixResCoord q)))
    let t := sparseMulZ [(appendixResTuple q, c)] (sparsePderivLoopZ (appendixResCoord q))
    sparseAddZ t acc) []

private lemma sparseChiralReductionZ_eq :
    sparseAddZ sparseReductionSumZ (sparseAddZ sparseLoopTermsZ scaledChiralZ) =
      sparseChainPullbackZ := by decide

private lemma appendixChiralExtraTerms_valid :
    ∀ t ∈ appendixChiralExtraTerms, t.2.2 ≠ 0 ∧ 262144 % t.2.2 = 0 := by decide

private lemma sparseChainPullbackZ_deg :
    ∀ t ∈ sparseChainPullbackZ, weightedDegree weights125 (exp5ToFun t.1) = 125 := by decide

private lemma appendixChiralExtraTerms_deg :
    ∀ t ∈ appendixChiralExtraTerms, weightedDegree weights125 (exp5ToFun t.1) = 125 := by decide

/-- All 19 chiral-ring deformation monomials satisfy $m_0 < 4, m_1 < 8, m_2 < 3, m_3 < 2,
m_4 < 97$. -/
theorem appendixChiralExtraTerms_strict_chiral :
    ∀ t ∈ appendixChiralExtraTerms,
      t.1.1 < 4 ∧ t.1.2.1 < 8 ∧ t.1.2.2.1 < 3 ∧ t.1.2.2.2.1 < 2 ∧ t.1.2.2.2.2 < 97 := by
  decide

private lemma isWeightedHomogeneous_monomialScale {K : Type*} [Field K] (c : K) (e : Exp5)
    (he : weightedDegree weights125 (exp5ToFun e) = 125) :
    (C c * monomialOfTuple K (exp5ToFun e)).IsWeightedHomogeneous weights125 125 := by
  have ht := isWeightedHomogeneous_monomialOfTuple K weights125 (exp5ToFun e)
  rw [he, ← mem_weightedHomogeneousSubmodule] at ht
  rw [← mem_weightedHomogeneousSubmodule, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ c ht

private lemma isWeightedHomogeneous_evalSparseZ {K : Type*} [Field K] (r : K) (P : SparsePolyZ)
    (hP : ∀ t ∈ P, weightedDegree weights125 (exp5ToFun t.1) = 125) :
    (evalSparseZ r P).IsWeightedHomogeneous weights125 125 := by
  induction P with
  | nil => simp [evalSparseZ_nil, isWeightedHomogeneous_zero]
  | cons t P ih =>
    rw [evalSparseZ_cons]
    exact (isWeightedHomogeneous_monomialScale _ t.1 (hP t (List.mem_cons_self ..))).add
      (ih fun u hu ↦ hP u (List.mem_cons_of_mem t hu))

/-- Weighted homogeneity of `appendixDeformedPoly K r` (degree `125`). -/
theorem isWeightedHomogeneous_appendixDeformedPoly (K : Type*) [Field K] (r : K) :
    (appendixDeformedPoly K r).IsWeightedHomogeneous weights125 125 := by
  rw [appendixDeformedPoly, ← mem_weightedHomogeneousSubmodule, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule K _ 125 _).mpr
    (isWeightedHomogeneous_evalSparseZ r sparseChainPullbackZ sparseChainPullbackZ_deg))

private lemma isWeightedHomogeneous_evalChiralExtra {K : Type*} [Field K] (r : K)
    (L : List (Exp5 × (TripleZ × ℕ)))
    (hL : ∀ t ∈ L, weightedDegree weights125 (exp5ToFun t.1) = 125) :
    (evalChiralExtra r L).IsWeightedHomogeneous weights125 125 := by
  induction L with
  | nil => simp [evalChiralExtra, isWeightedHomogeneous_zero]
  | cons t L ih =>
    rw [evalChiralExtra, List.map_cons, List.sum_cons, ← evalChiralExtra]
    exact (isWeightedHomogeneous_monomialScale _ t.1 (hL t (List.mem_cons_self ..))).add
      (ih fun u hu ↦ hL u (List.mem_cons_of_mem t hu))

/-- Weighted homogeneity of `appendixChiralPoly K r` (degree `125`). -/
theorem isWeightedHomogeneous_appendixChiralPoly (K : Type*) [Field K] (r : K) :
    (appendixChiralPoly K r).IsWeightedHomogeneous weights125 125 :=
  (isWeightedHomogeneous_loopPoly2 K).add
    (isWeightedHomogeneous_evalChiralExtra r appendixChiralExtraTerms
      appendixChiralExtraTerms_deg)

private lemma evalSparseZ_scaleChiral_aux {K : Type*} [Field K] [CharZero K] (r : K)
    (L : List (Exp5 × (TripleZ × ℕ))) (hval : ∀ t ∈ L, t.2.2 ≠ 0 ∧ 262144 % t.2.2 = 0) :
    evalSparseZ r (L.map scaleChiralPair) = C (262144 : K) * evalChiralExtra r L := by
  induction L with
  | nil => simp [evalSparseZ_nil, evalChiralExtra]
  | cons t L ih =>
    rw [List.map_cons, evalSparseZ_cons, ih (fun u hu ↦ hval u (List.mem_cons_of_mem t hu))]
    conv_rhs => rw [evalChiralExtra, List.map_cons, List.sum_cons, mul_add, ← evalChiralExtra]
    have ht := hval t (List.mem_cons_self ..)
    have hd : (t.2.2 : K) ≠ 0 := Nat.cast_ne_zero.mpr ht.1
    have hm : ((262144 / t.2.2 : ℕ) : K) * (t.2.2 : K) = 262144 := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht.2)
    have hcoeff : evalTripleZ r (scaleChiralPair t).2 =
        (262144 : K) * (evalTripleZ r t.2.1 / (t.2.2 : K)) := by
      simp only [scaleChiralPair, evalTripleZ, Int.cast_mul, Int.cast_natCast]
      rw [← mul_div_assoc, eq_div_iff hd]
      linear_combination ((t.2.1.1 : K) + (t.2.1.2.1 : K) * r + (t.2.1.2.2 : K) * r ^ 2) * hm
    rw [show (scaleChiralPair t).1 = t.1 from rfl, hcoeff, map_mul, mul_assoc]

private lemma evalSparseZ_scaleChiral {K : Type*} [Field K] [CharZero K] (r : K) :
    evalSparseZ r scaledChiralZ =
      C (262144 : K) * evalChiralExtra r appendixChiralExtraTerms :=
  evalSparseZ_scaleChiral_aux r appendixChiralExtraTerms appendixChiralExtraTerms_valid

private lemma evalSparseZ_sparseXs {K : Type*} [Field K] [CharZero K] {r : K} (hr : r ^ 3 = 2) :
    evalSparseZ r sparseX0_8 =
      C 8 * resonancePoly weights125 (resonanceParams2 (appendixSol r)) 0 ∧
    evalSparseZ r sparseX1_1 = resonancePoly weights125 (resonanceParams2 (appendixSol r)) 1 ∧
    evalSparseZ r sparseX2_1 = resonancePoly weights125 (resonanceParams2 (appendixSol r)) 2 ∧
    evalSparseZ r sparseX3_512 =
      C 512 * resonancePoly weights125 (resonanceParams2 (appendixSol r)) 3 ∧
    C (1 : K) * (X 4 : MvPolynomial (Fin 5) K) =
      resonancePoly weights125 (resonanceParams2 (appendixSol r)) 4 := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ by rw [h0] at hr; norm_num at hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [resonancePoly_weights125_zero, sparseX0_8]
    simp only [evalSparseZ_cons, evalSparseZ_nil, add_zero, evalTripleZ, appendixSol,
      monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five]
    norm_num [pow_zero, pow_one, mul_one, one_mul, zero_mul, add_zero, zero_add]
    have h1C : (C (4 : K) : MvPolynomial (Fin 5) K) * C r = C 8 * C ((r ^ 2)⁻¹) := by
      rw [← map_mul, ← map_mul, ← one_div]
      congr 1; rw [← mul_div_assoc, eq_div_iff hr2]; linear_combination 4 * hr
    have h2C : (C (8 : K) : MvPolynomial (Fin 5) K) * C ((16 - 3 * r) / 8) =
        C 16 - C 3 * C r := by
      rw [← map_mul, mul_div_cancel₀ _ (by norm_num), map_sub, map_mul]
    linear_combination X 4 ^ 28 * h1C - (X 1 * X 4 ^ 15) * h2C
  · rw [resonancePoly_weights125_one, sparseX1_1]
    simp [evalSparseZ_cons, evalSparseZ_nil, evalTripleZ, appendixSol, monomialOfTuple_eq_prod,
      exp5ToFun, Fin.prod_univ_five, add_comm]
  · rw [resonancePoly_weights125_two, sparseX2_1]
    simp [evalSparseZ_cons, evalSparseZ_nil, evalTripleZ, appendixSol, monomialOfTuple_eq_prod,
      exp5ToFun, Fin.prod_univ_five]
  · rw [resonancePoly_weights125_three, sparseX3_512]
    simp only [evalSparseZ_cons, evalSparseZ_nil, add_zero, evalTripleZ, appendixSol,
      monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five]
    norm_num [pow_zero, pow_one, mul_one, one_mul, zero_mul, add_zero, zero_add]
    have h1C : -((C (32 : K) : MvPolynomial (Fin 5) K) * C r) =
        C (512 : K) * C (-1 / (8 * r ^ 2)) := by
      rw [← map_mul, ← map_neg, ← map_mul]
      congr 1; rw [← mul_div_assoc, eq_div_iff (mul_ne_zero (by norm_num) hr2)]
      linear_combination -256 * hr
    have h2C : (C (512 : K) : MvPolynomial (Fin 5) K) *
          C ((640 - 12 * r - 1537 * r ^ 2) / 512) = C 640 - C 12 * C r - C 1537 * C r ^ 2 := by
      rw [← map_mul, mul_div_cancel₀ _ (by norm_num), map_sub, map_sub, map_mul, map_mul, map_pow]
    have h3C : (C (512 : K) : MvPolynomial (Fin 5) K) * C (1 / 2 : K) = C 256 := by
      rw [← map_mul]; norm_num
    linear_combination (X 1 * X 4 ^ 49) * h1C - (X 1 ^ 2 * X 4 ^ 36) * h2C +
      (X 2 * X 4 ^ 41) * h3C
  · rw [resonancePoly_weights125_four]; simp [appendixSol]

/-- Exact pullback expansion: substituting `appendixSol r` into `chainPoly2 K` produces the
38-term polynomial `appendixDeformedPoly K r`. -/
theorem resonanceAlgHom_appendixSol_chainPoly2 {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ^ 3 = 2) :
    resonanceAlgHom weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K) =
      appendixDeformedPoly K r := by
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := evalSparseZ_sparseXs hr
  have hsp : evalSparseZ r sparseChainPullbackZ = C (262144 : K) *
      resonanceAlgHom weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K) := by
    have hconst : ∀ (z : ℤ),
        evalSparseZ (K := K) r [((0, 0, 0, 0, 0), (z, 0, 0))] = C (z : K) := fun z ↦ by
      have hz : exp5ToFun (0, 0, 0, 0, 0) = 0 := by ext i; fin_cases i <;> rfl
      simp [evalSparseZ_cons, evalSparseZ_nil, evalTripleZ, hz]
    have hx4' : evalSparseZ (K := K) r [((0, 0, 0, 0, 1), (1, 0, 0))] =
        resonancePoly weights125 (resonanceParams2 (appendixSol r)) 4 := by
      rw [← hx4]; simp [evalSparseZ_cons, evalSparseZ_nil, evalTripleZ, monomialOfTuple_eq_prod,
        exp5ToFun, Fin.prod_univ_five]
    have hx4p : evalSparseZ (K := K) r [((0, 0, 0, 0, 125), (262144, 0, 0))] =
        C (262144 : K) * resonancePoly weights125 (resonanceParams2 (appendixSol r)) 4 ^ 125 := by
      rw [← hx4]; simp [evalSparseZ_cons, evalSparseZ_nil, evalTripleZ, monomialOfTuple_eq_prod,
        exp5ToFun, Fin.prod_univ_five]
    rw [sparseChainPullbackZ, evalSparseZ_sparseAddZ, evalSparseZ_sparseAddZ,
      evalSparseZ_sparseAddZ, evalSparseZ_sparseAddZ, evalSparseZ_sparseMulZ hr,
      evalSparseZ_sparseMulZ hr, evalSparseZ_sparseMulZ hr, evalSparseZ_sparseMulZ hr,
      evalSparseZ_sparseMulZ hr, evalSparseZ_sparseMulZ hr, evalSparseZ_sparseMulZ hr,
      evalSparseZ_sparsePowZ hr, evalSparseZ_sparsePowZ hr, evalSparseZ_sparsePowZ hr,
      evalSparseZ_sparsePowZ hr, hx0, hx1, hx2, hx3, hconst 64, hconst 262144, hconst 512, hx4',
      hx4p, chainPoly2_eq]
    simp only [map_add, map_mul, map_pow, resonanceAlgHom_X, mul_pow]
    have h1 : (C ((64 : ℤ) : K) : MvPolynomial (Fin 5) K) * C (8 : K) ^ 4 = C (262144 : K) := by
      rw [← map_pow, ← map_mul]; norm_num
    have h2 : (C ((512 : ℤ) : K) : MvPolynomial (Fin 5) K) * C (512 : K) = C (262144 : K) := by
      rw [← map_mul]; norm_num
    have h3 : (C ((262144 : ℤ) : K) : MvPolynomial (Fin 5) K) = C (262144 : K) := by norm_num
    have h4 : (C (512 : K) : MvPolynomial (Fin 5) K) ^ 2 = C (262144 : K) := by
      rw [← map_pow]; norm_num
    rw [h3]
    set p := fun i ↦ resonancePoly weights125 (resonanceParams2 (appendixSol r)) i
    linear_combination (p 0 ^ 4 * p 1) * h1 + (p 2 ^ 3 * p 3) * h2 + (p 3 ^ 2 * p 4) * h4
  have hne : (262144 : K) ≠ 0 := by norm_num
  rw [appendixDeformedPoly, hsp, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

private lemma tupleCoeff_deformed {K : Type*} [Field K] (r : K) (e : Exp5) :
    tupleCoeff (appendixDeformedPoly K r) (exp5ToFun e) =
      (262144 : K)⁻¹ * evalTripleZ r (sparseCoeffZ sparseChainPullbackZ e) := by
  rw [appendixDeformedPoly, tupleCoeff_C_mul, tupleCoeff_evalSparseZ]

/-- All 5 corrected diagonal equations (`C[W_2, y_r^{A_r} y_{r+1}] = 1`) hold at `appendixSol r`
(refuting literal `main.tex:771`). -/
theorem appendixDiagEqs_appendixSol {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ^ 3 = 2) :
    appendixDiagEqs
      (resonanceAlgHom weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K)) := by
  rw [resonanceAlgHom_appendixSol_chainPoly2 r hr]
  intro i
  rw [← exp5ToFun_funToExp5 (loopMatrix2 i), tupleCoeff_deformed]
  have hdec : ∀ i : Fin 5,
      sparseCoeffZ sparseChainPullbackZ (funToExp5 (loopMatrix2 i)) = (262144, 0, 0) := by decide
  rw [hdec i, evalTripleZ]; norm_num

/-- All 24 corrected non-diagonal equations (`A_r C[W_2, V_{r,j} f_r] - C[W_2, s_r V_{r,j}] = 0`)
hold at `appendixSol r`. -/
theorem appendixNonDiagEqs_appendixSol {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ^ 3 = 2) :
    appendixNonDiagEqs
      (resonanceAlgHom weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K)) := by
  rw [resonanceAlgHom_appendixSol_chainPoly2 r hr]
  intro q hq
  rw [appendixResExp, appendixFExp, appendixSExp, ← exp5ToFun_add, ← exp5ToFun_add,
    tupleCoeff_deformed, tupleCoeff_deformed]
  have hdec : ∀ q ∈ appendixNonDiagFinset,
      tAddZ (tMulZ ((appendixExp (appendixResCoord q) : ℤ), 0, 0)
        (sparseCoeffZ sparseChainPullbackZ
          (exp5Add (appendixResTuple q) (appendixFTuple (appendixResCoord q)))))
        (tMulZ (-1, 0, 0) (sparseCoeffZ sparseChainPullbackZ
          (exp5Add (appendixSTuple (appendixResCoord q)) (appendixResTuple q)))) = (0, 0, 0) := by
    decide
  have hev := congrArg (evalTripleZ r) (hdec q hq)
  rw [evalTripleZ_add, evalTripleZ_mul hr, evalTripleZ_mul hr] at hev
  have hcA : evalTripleZ r ((appendixExp (appendixResCoord q) : ℤ), 0, 0) =
      (appendixExp (appendixResCoord q) : K) := by simp [evalTripleZ]
  have hcM : evalTripleZ r (-1, 0, 0) = (-1 : K) := by simp [evalTripleZ]
  have hz : evalTripleZ r (0, 0, 0) = 0 := by simp [evalTripleZ]
  rw [hcA, hcM, hz] at hev
  linear_combination (262144 : K)⁻¹ * hev

/-- Counterexample witnessing the `main.tex:765` erratum: at $q = 5$ ($a(6) y_5^{13}$), omitting
$A_1 = 8$ outside $C[W_2, \cdot]$ gives $C[W_2, V_{1,6} f_1] - C[W_2, s_1 V_{1,6}] = -7 \neq 0$.
-/
theorem appendix_eq78_inside_counterexample {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ^ 3 = 2) :
    let W₂ := resonanceAlgHom weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K)
    tupleCoeff W₂ (appendixResExp 5 + appendixFExp (appendixResCoord 5)) -
      tupleCoeff W₂ (appendixSExp (appendixResCoord 5) + appendixResExp 5) = -7 := by
  dsimp only
  rw [resonanceAlgHom_appendixSol_chainPoly2 r hr, appendixResExp, appendixFExp, appendixSExp,
    ← exp5ToFun_add, ← exp5ToFun_add, tupleCoeff_deformed, tupleCoeff_deformed]
  have hc1 : sparseCoeffZ sparseChainPullbackZ
      (exp5Add (appendixResTuple 5) (appendixFTuple (appendixResCoord 5))) = (262144, 0, 0) := by
    decide
  have hc2 : sparseCoeffZ sparseChainPullbackZ
      (exp5Add (appendixSTuple (appendixResCoord 5)) (appendixResTuple 5)) = (2097152, 0, 0) := by
    decide
  rw [hc1, hc2, evalTripleZ, evalTripleZ]; norm_num

/-- Ideal reduction of `appendixDeformedPoly K r` yields the explicit 24-term chiral polynomial
`appendixChiralPoly K r`. -/
theorem appendixReduction_appendixSol {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ^ 3 = 2) :
    appendixReduction
        (resonanceAlgHom weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K)) =
      appendixChiralPoly K r := by
  rw [resonanceAlgHom_appendixSol_chainPoly2 r hr, appendixChiralPoly]
  have hloop_eq : evalSparseZ r sparseLoopTermsZ = C (262144 : K) * loopPoly2 K := by
    rw [loopPoly2_eq, sparseLoopTermsZ]
    simp only [evalSparseZ_cons, evalSparseZ_nil, add_zero, evalTripleZ, monomialOfTuple_eq_prod,
      exp5ToFun, Fin.prod_univ_five]
    push_cast; simp only [pow_zero, pow_one, mul_one, one_mul, zero_mul, add_zero]; ring
  have hsum_eq : evalSparseZ r sparseReductionSumZ =
      C (262144 : K) * ∑ q ∈ appendixNonDiagFinset,
        tupleCoeff (appendixDeformedPoly K r)
            (appendixResExp q + appendixFExp (appendixResCoord q)) •
          (monomialOfTuple K (appendixResExp q) * pderiv (appendixResCoord q) (loopPoly2 K)) := by
    rw [sparseReductionSumZ, Finset.mul_sum]
    have hfilt : appendixNonDiagFinset =
        ((List.finRange 29).filter fun q ↦ q ∉ appendixDiagFinset).toFinset := by
      ext q; simp [appendixNonDiagFinset]
    rw [hfilt, List.sum_toFinset _ ((List.nodup_finRange 29).filter _)]
    induction ((List.finRange 29).filter fun q ↦ q ∉ appendixDiagFinset) with
    | nil => simp [evalSparseZ_nil]
    | cons q L ih =>
      rw [List.foldr_cons, evalSparseZ_sparseAddZ, ih, List.map_cons, List.sum_cons]; congr 1
      rw [evalSparseZ_sparseMulZ hr, evalSparseZ_cons, evalSparseZ_nil, add_zero,
        sparsePderivLoopZ, evalSparseZ_cons, evalSparseZ_cons, evalSparseZ_nil, add_zero,
        pderiv_loopPoly2]
      have hcoeff : evalTripleZ r (sparseCoeffZ sparseChainPullbackZ
            (exp5Add (appendixResTuple q) (appendixFTuple (appendixResCoord q)))) =
          (262144 : K) * tupleCoeff (appendixDeformedPoly K r)
            (appendixResExp q + appendixFExp (appendixResCoord q)) := by
        rw [appendixResExp, appendixFExp, ← exp5ToFun_add, tupleCoeff_deformed, ← mul_assoc,
          mul_inv_cancel₀ (by norm_num), one_mul]
      rw [hcoeff]
      simp [appendixSVec, appendixFVec, appendixSExp, appendixFExp, appendixResExp, evalTripleZ,
        Algebra.smul_def, algebraMap_eq]; ring
  have hsub := congrArg (fun P ↦ (C (262144 : K)⁻¹ : MvPolynomial (Fin 5) K) * evalSparseZ r P)
    sparseChiralReductionZ_eq
  rw [evalSparseZ_sparseAddZ, evalSparseZ_sparseAddZ, hsum_eq, hloop_eq, evalSparseZ_scaleChiral,
    ← mul_add, ← mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul]
    at hsub
  change _ = appendixDeformedPoly K r at hsub
  rw [appendixReduction]
  conv_lhs => lhs; rw [← hsub]
  rw [add_sub_cancel_left]

/-- Under `hr : r ^ 3 = 2`, `appendixChiralPoly K r - loopPoly2 K` decomposes over the strictly
chiral-ring monomials `loopChiralExponents appendixExp weights125 125`. -/
theorem appendixChiralPoly_eq_loopPoly2_add_sum_chiral {K : Type*} [Field K] [CharZero K]
    (r : K) (hr : r ^ 3 = 2) :
    appendixChiralPoly K r = loopPoly2 K + ∑ e ∈ loopChiralExponents appendixExp weights125 125,
      C (tupleCoeff (appendixChiralPoly K r - loopPoly2 K) e) * monomialOfTuple K e := by
  classical
  set R := appendixChiralPoly K r - loopPoly2 K
  have hR_hom : R.IsWeightedHomogeneous weights125 125 :=
    (isWeightedHomogeneous_appendixChiralPoly K r).sub (isWeightedHomogeneous_loopPoly2 K)
  have hW : (resonanceAlgHom weights125 (resonanceParams2 (appendixSol r))
      (chainPoly2 K)).IsWeightedHomogeneous weights125 125 :=
    isWeightedHomogeneous_resonanceAlgHom isCalabiYauWeights_weights125.one_le _
      (isWeightedHomogeneous_chainPoly2 K)
  have hR : R = ∑ e ∈ loopChiralExponents appendixExp weights125 125,
      C (tupleCoeff R e) * monomialOfTuple K e := mvPolynomial_ext_tupleCoeff fun f ↦ by
    rw [tupleCoeff_sum]; simp_rw [tupleCoeff_C_mul, tupleCoeff_monomialOfTuple]
    by_cases hf : f ∈ loopChiralExponents appendixExp weights125 125
    · rw [Finset.sum_eq_single f (fun e _ he ↦ by simp [he]) (fun hm ↦ absurd hf hm)]; simp
    · have hf0 : tupleCoeff R f = 0 := by_contra fun hc ↦ by
        have hc' : tupleCoeff (appendixReduction
            (resonanceAlgHom weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K)) -
            loopPoly2 K) f ≠ 0 := by
          rwa [appendixReduction_appendixSol r hr]
        exact hf ((mem_loopChiralExponents_iff isCalabiYauWeights_weights125.one_le).mpr
          ⟨by_contra fun hne ↦ hc (tupleCoeff_eq_zero_of_weightedDegree_ne hR_hom hne),
           idealReduction_chiral_of_diagEqs hW (appendixDiagEqs_appendixSol r hr) f hc'⟩)
      rw [hf0, Finset.sum_eq_zero fun e he ↦ by simp [show e ≠ f from fun h ↦ hf (h ▸ he)]]
  rw [← hR]; simp [R]

/-- **Non-diagonal Key equation for Example #105** (`main.tex:415, 760-787`): at `appendixSol r`,
$W_1^0(f_a(y)) \equiv W_{2,\mathrm{chiral}}(y)$ modulo
`nonDiagJacobianIdeal weights125 (loopPoly2 K)` over any characteristic-zero field containing
$\sqrt[3]{2}$. -/
theorem nonDiagKeyEquation_appendixSol {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ^ 3 = 2) :
    SatisfiesNonDiagKeyEquation weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K)
      (loopPoly2 K) (appendixChiralPoly K r) := by
  rw [satisfiesNonDiagKeyEquation_iff, ← appendixReduction_appendixSol r hr]
  exact sub_appendixReduction_mem_nonDiagJacobianIdeal _

/-- **Weak Key equation for Example #105** (`main.tex:415, 760-787`): at `appendixSol r`,
$W_1^0(f_a(y)) \equiv W_{2,\mathrm{chiral}}(y) \pmod{J(W_2^0)}$ over any characteristic-zero
field containing $\sqrt[3]{2}$. -/
theorem weakKeyEquation_appendixSol {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ^ 3 = 2) :
    SatisfiesWeakKeyEquation weights125 (resonanceParams2 (appendixSol r)) (chainPoly2 K)
      (loopPoly2 K) (appendixChiralPoly K r) :=
  (nonDiagKeyEquation_appendixSol r hr).to_weak

private lemma appendixSol_diag_ne_zero {K : Type*} [Field K] (r : K) (i : Fin 5) :
    resonanceParams2 (appendixSol r) i (diagExponent i) ≠ 0 := by
  let diagIdx : Fin 5 → Fin 29 := ![4, 6, 8, 11, 28]
  have hcoord : ∀ j : Fin 5, appendixResCoord (diagIdx j) = j := fun j ↦ by
    fin_cases j <;> decide
  have hexp : ∀ j : Fin 5, diagExponent (appendixResCoord (diagIdx j)) =
      appendixResExp (diagIdx j) := fun j ↦ by
    rw [hcoord j]; ext k
    fin_cases j <;> fin_cases k <;> simp only [diagExponent_apply] <;> decide
  rw [← hcoord i, hexp i, resonanceParams2_apply]
  fin_cases i <;> simp [diagIdx, appendixSol]

/-- **Section 4 Key equation relation for Example #105** (`main.tex:406-425, 760-787`):
`(chainPoly2 K, loopPoly2 K)` satisfies `HasKeyEquationRelation` with respect to
`loopChiralExponents appendixExp weights125 125` over any characteristic-zero field containing
$\sqrt[3]{2}$. -/
theorem hasKeyEquationRelation_appendixSol {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ^ 3 = 2) :
    HasKeyEquationRelation weights125 125 (chainPoly2 K) (loopPoly2 K)
      (loopChiralExponents appendixExp weights125 125) := by
  refine hasKeyEquationRelation_of_distinctWeights isCalabiYauWeights_weights125.one_le
    injective_weights125
    (fun e he ↦ ((mem_loopChiralExponents_iff isCalabiYauWeights_weights125.one_le).mp he).1)
    (resonanceParams2 (appendixSol r)) (appendixSol_diag_ne_zero r)
    (tupleCoeff (appendixChiralPoly K r - loopPoly2 K)) ?_
  rw [← appendixChiralPoly_eq_loopPoly2_add_sum_chiral r hr]
  exact nonDiagKeyEquation_appendixSol r hr

/-- Scheme isomorphism $X_{W_2} \cong X_{W_1^0}$ in $\mathbb{P}_K(28, 13, 21, 62, 1)$ for
`W₂ = appendixDeformedPoly K r` via `weightedHypersurfaceIsoOfResonance`. -/
noncomputable def weightedHypersurfaceIso_appendixSol (K : Type*) [Field K] [CharZero K] (r : K)
    (hr : r ^ 3 = 2) :
    weightedHypersurface K weights125 (appendixDeformedPoly K r)
        (isWeightedHomogeneous_appendixDeformedPoly K r) ≅
      weightedHypersurface K weights125 (chainPoly2 K)
        (isWeightedHomogeneous_chainPoly2 K) :=
  let diagIdx : Fin 5 → Fin 29 := ![4, 6, 8, 11, 28]
  have hcoord : ∀ i : Fin 5, appendixResCoord (diagIdx i) = i := fun i ↦ by fin_cases i <;> decide
  have hexp : ∀ i : Fin 5, diagExponent (appendixResCoord (diagIdx i)) =
      appendixResExp (diagIdx i) := fun i ↦ by
    rw [hcoord i]; ext j
    fin_cases i <;> fin_cases j <;> simp only [diagExponent_apply] <;> decide
  weightedHypersurfaceIsoOfResonance K isCalabiYauWeights_weights125.one_le injective_weights125
    (resonanceParams2 (appendixSol r)) (fun i ↦ by
      rw [← hcoord i, hexp i, resonanceParams2_apply]
      fin_cases i <;> simp [diagIdx, appendixSol])
    (isWeightedHomogeneous_chainPoly2 K) (isWeightedHomogeneous_appendixDeformedPoly K r)
    (resonanceAlgHom_appendixSol_chainPoly2 r hr)

/-- Real cube root $\sqrt[3]{2} \in \mathbb{R}$. -/
noncomputable def realCubeRoot2 : ℝ := Real.rpow 2 (1 / 3 : ℝ)

/-- The real cube root satisfies $(\sqrt[3]{2})^3 = 2$. -/
theorem realCubeRoot2_pow_three : realCubeRoot2 ^ 3 = 2 := by
  rw [realCubeRoot2]; change ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- Weak Key equation over $\mathbb{R}$ at $r = \sqrt[3]{2}$. -/
theorem weakKeyEquation_appendixSol_real :
    SatisfiesWeakKeyEquation weights125 (resonanceParams2 (appendixSol realCubeRoot2))
      (chainPoly2 ℝ) (loopPoly2 ℝ) (appendixChiralPoly ℝ realCubeRoot2) :=
  weakKeyEquation_appendixSol realCubeRoot2 realCubeRoot2_pow_three

/-- Section 4 Key equation relation over $\mathbb{R}$ for `(chainPoly2 ℝ, loopPoly2 ℝ)`. -/
theorem hasKeyEquationRelation_appendixSol_real :
    HasKeyEquationRelation weights125 125 (chainPoly2 ℝ) (loopPoly2 ℝ)
      (loopChiralExponents appendixExp weights125 125) :=
  hasKeyEquationRelation_appendixSol realCubeRoot2 realCubeRoot2_pow_three

/-- Real hypersurface scheme isomorphism $X_{W_2} \cong X_{W_1^0}$ in
$\mathbb{P}_{\mathbb{R}}(28,13,21,62,1)$. -/
noncomputable def weightedHypersurfaceIso_appendixSol_real :
    weightedHypersurface ℝ weights125 (appendixDeformedPoly ℝ realCubeRoot2)
        (isWeightedHomogeneous_appendixDeformedPoly ℝ realCubeRoot2) ≅
      weightedHypersurface ℝ weights125 (chainPoly2 ℝ) (isWeightedHomogeneous_chainPoly2 ℝ) :=
  weightedHypersurfaceIso_appendixSol ℝ realCubeRoot2 realCubeRoot2_pow_three

/-- Complex cube root $\sqrt[3]{2} \in \mathbb{C}$. -/
noncomputable def complexCubeRoot2 : ℂ := (realCubeRoot2 : ℂ)

/-- The complex cube root satisfies $(\sqrt[3]{2})^3 = 2$. -/
theorem complexCubeRoot2_pow_three : complexCubeRoot2 ^ 3 = 2 := by
  rw [complexCubeRoot2, ← Complex.ofReal_pow, realCubeRoot2_pow_three]; norm_num

/-- Weak Key equation over $\mathbb{C}$ at $r = \sqrt[3]{2}$. -/
theorem weakKeyEquation_appendixSol_complex :
    SatisfiesWeakKeyEquation weights125 (resonanceParams2 (appendixSol complexCubeRoot2))
      (chainPoly2 ℂ) (loopPoly2 ℂ) (appendixChiralPoly ℂ complexCubeRoot2) :=
  weakKeyEquation_appendixSol complexCubeRoot2 complexCubeRoot2_pow_three

/-- Section 4 Key equation relation over $\mathbb{C}$ for `(chainPoly2 ℂ, loopPoly2 ℂ)`. -/
theorem hasKeyEquationRelation_appendixSol_complex :
    HasKeyEquationRelation weights125 125 (chainPoly2 ℂ) (loopPoly2 ℂ)
      (loopChiralExponents appendixExp weights125 125) :=
  hasKeyEquationRelation_appendixSol complexCubeRoot2 complexCubeRoot2_pow_three

/-- Complex hypersurface scheme isomorphism $X_{W_2} \cong X_{W_1^0}$ in
$\mathbb{P}_{\mathbb{C}}(28,13,21,62,1)$. -/
noncomputable def weightedHypersurfaceIso_appendixSol_complex :
    weightedHypersurface ℂ weights125 (appendixDeformedPoly ℂ complexCubeRoot2)
        (isWeightedHomogeneous_appendixDeformedPoly ℂ complexCubeRoot2) ≅
      weightedHypersurface ℂ weights125 (chainPoly2 ℂ) (isWeightedHomogeneous_chainPoly2 ℂ) :=
  weightedHypersurfaceIso_appendixSol ℂ complexCubeRoot2 complexCubeRoot2_pow_three

end ExactSolution

end Papers.arxiv_2306_06667
