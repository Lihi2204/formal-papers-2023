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
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2306_06667.ChainLoopExample1Base
public import Papers.arxiv_2306_06667.Defs
public import Papers.arxiv_2306_06667.MultipleMirrorBirationality
public import Papers.arxiv_2306_06667.Orbifold
public import Papers.arxiv_2306_06667.OrbifoldKeyEquation

/-!
# Section 5 Chain--Loop Example in $\mathbb{P}_{23,17,41,27,1}$ ($d = 109$)

Formalization of Section 5 of Belavin and Gepner (`arXiv:2306.06667v2`, `main.tex:456-660`),
building on `Papers.arxiv_2306_06667.ChainLoopExample1Base`: algebraic elimination of the
5 + 12 equations, the 4-parameter rational family $(a_3, a_6, a_{12}, a_{13})$, the complex witness
$a_3 = a_{12} = a_{13} = 1, a_6 = -i$, chiral-ring Key equation (`HasKeyEquationRelation` via
`SatisfiesNonDiagKeyEquation`), hypersurface/orbifold isomorphisms, and Section 5 errata disproofs
under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2306.06667v2`, Section 5, lines 456--660).

## Formalization notes

- `main.tex:479`: omits TeX braces in `y_5^24` (mathematically $y_5^{24}$ for $a_9$).
- `main.tex:518`: eq. (55) omits `+` between $(a_5^4 - a_8 a_{14}) a_6$ and $a_2^4 a_4$
  (`erratum_ex1_eq55_missing_plus` in `ChainLoopExample1Base`).
- `main.tex:609`: claims $a_{12} = 0$ (omitting $a_{15} = 0$), whereas choosing $a_4 = 0$ forces
  $a_{15} = 0$ and leaves $a_{12}$ arbitrary (`ex1_elimination_of_eqs`,
  `erratum_ex1_a12_nonzero_solution`).
- `main.tex:640-658`: printed `W_2(y)` contains the degree-99 typo term
  $-\frac{1}{4} y_1 y_2^2 y_3 y_5$ and six unreduced chiral terms, failing
  `SatisfiesWeakKeyEquation` for every resonance table `a`
  (`erratum_ex1_printedW2_not_weakKeyEquation`).
-/

public section

namespace Papers.arxiv_2306_06667

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

private abbrev Exp5 := ℕ × ℕ × ℕ × ℕ × ℕ
private def exp5ToFun (e : Exp5) : Fin 5 → ℕ
  | 0 => e.1 | 1 => e.2.1 | 2 => e.2.2.1 | 3 => e.2.2.2.1 | 4 => e.2.2.2.2
private def funToExp5 (e : Fin 5 → ℕ) : Exp5 := (e 0, e 1, e 2, e 3, e 4)
private lemma exp5ToFun_funToExp5 (e : Fin 5 → ℕ) : exp5ToFun (funToExp5 e) = e := by
  ext i; fin_cases i <;> rfl
private lemma injective_exp5ToFun : Function.Injective exp5ToFun := fun _ _ h ↦
  Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1)
    (Prod.ext (congrFun h 2) (Prod.ext (congrFun h 3) (congrFun h 4))))
private def exp5Add (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)
private lemma exp5ToFun_zero : exp5ToFun (0, 0, 0, 0, 0) = 0 := by ext i; fin_cases i <;> rfl
private lemma exp5ToFun_add (a b : Exp5) :
    exp5ToFun (exp5Add a b) = exp5ToFun a + exp5ToFun b := by ext i; fin_cases i <;> rfl
private def exp5Lt (a b : Exp5) : Bool :=
  if a.1 ≠ b.1 then a.1 < b.1 else if a.2.1 ≠ b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 ≠ b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 ≠ b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1 else a.2.2.2.2 < b.2.2.2.2
private def ex1LoopTuple : Fin 5 → Exp5
  | 0 => (4, 1, 0, 0, 0) | 1 => (0, 4, 1, 0, 0) | 2 => (0, 0, 2, 1, 0)
  | 3 => (0, 0, 0, 4, 1) | 4 => (1, 0, 0, 0, 86)
private def ex1ResList : List Exp5 :=
  [(0, 0, 0, 0, 23), (0, 1, 0, 0, 6), (1, 0, 0, 0, 0), (0, 0, 0, 0, 17), (0, 1, 0, 0, 0),
   (0, 0, 0, 0, 41), (0, 0, 0, 1, 14), (0, 0, 1, 0, 0), (0, 1, 0, 0, 24), (0, 2, 0, 0, 7),
   (1, 0, 0, 0, 18), (1, 1, 0, 0, 1), (0, 0, 0, 0, 27), (0, 0, 0, 1, 0), (0, 1, 0, 0, 10),
   (1, 0, 0, 0, 4), (0, 0, 0, 0, 1)]
private def ex1ResTuple (q : Fin 17) : Exp5 := ex1ResList.getD q.1 (0, 0, 0, 0, 1)
private def ex1FTuple : Fin 5 → Exp5
  | 0 => (0, 0, 0, 0, 86) | 1 => (4, 0, 0, 0, 0) | 2 => (0, 4, 0, 0, 0)
  | 3 => (0, 0, 2, 0, 0) | 4 => (0, 0, 0, 4, 0)
private def ex1STuple : Fin 5 → Exp5
  | 0 => (3, 1, 0, 0, 0) | 1 => (0, 3, 1, 0, 0) | 2 => (0, 0, 1, 1, 0)
  | 3 => (0, 0, 0, 3, 1) | 4 => (1, 0, 0, 0, 85)
private lemma ex1ResExp_eq_exp5 (q : Fin 17) : ex1ResExp q = exp5ToFun (ex1ResTuple q) := by
  rw [ex1ResExp_eq]; ext j; revert q j; decide
private lemma ex1FExp_eq_exp5 (r : Fin 5) : ex1FExp r = exp5ToFun (ex1FTuple r) := by
  rw [ex1FExp_eq]; ext j; revert r j; decide
private lemma ex1SExp_eq_exp5 (r : Fin 5) : ex1SExp r = exp5ToFun (ex1STuple r) := by
  rw [ex1SExp_eq]; ext j; revert r j; decide
private lemma ex1NonDiagExpr_eq_local {K : Type*} [CommRing K] (a : Fin 17 → K) (q : Fin 17) :
    ex1NonDiagExpr a q =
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
      else 0 := by rfl

section AlgebraicEliminationAndFamily

/-- **Algebraic elimination (`main.tex:574-611`)**: over any field $K$ with $(2 : K) \neq 0$,
every solution `a : Fin 17 → K` of the 5 diagonal + 12 non-diagonal equations forces
$a_3, a_5, a_8, a_{14}, a_{17} \neq 0$, $a_7 = a_{10} = a_{16} = a_2 = 0$, $a_4 a_{12} = 0$,
and choosing $a_4 = 0$ forces $a_{15} = 0$ together with the 7 reduced equations
(`main.tex:491, 592, 598, 604`), leaving $a_{12}$ arbitrary. -/
theorem ex1_elimination_of_eqs {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a : Fin 17 → K)
    (hdiag : ex1DiagEqs (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)))
    (hnon : ex1NonDiagEqs (resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K))) :
    (a 2 ≠ 0 ∧ a 4 ≠ 0 ∧ a 7 ≠ 0 ∧ a 13 ≠ 0 ∧ a 16 ≠ 0) ∧
      (a 6 = 0 ∧ a 9 = 0 ∧ a 15 = 0 ∧ a 1 = 0) ∧ a 3 * a 11 = 0 ∧
      (a 3 = 0 → a 14 = 0 ∧
        a 2 ^ 4 * a 4 = 1 ∧ a 4 ^ 4 * a 7 = 1 ∧ a 7 ^ 2 * a 13 = 1 ∧ a 13 ^ 4 * a 16 = 1 ∧
        a 5 ^ 2 * a 12 + a 12 ^ 4 * a 16 + a 16 ^ 109 = a 0 * a 2 ^ 3 * a 4 ∧
        a 0 ^ 4 * a 4 + 2 * a 5 * a 8 * a 12 = 0 ∧ 2 * a 5 * a 10 * a 12 = 1) := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := (ex1DiagEqs_resonanceAlgHom_iff a).mp hdiag
  have hnd := (ex1NonDiagEqs_resonanceAlgHom_iff h2 a).mp hnon
  have ⟨hnz2, hnz4, hnz7, hnz13, hnz16⟩ :
      a 2 ≠ 0 ∧ a 4 ≠ 0 ∧ a 7 ≠ 0 ∧ a 13 ≠ 0 ∧ a 16 ≠ 0 :=
    ⟨fun h ↦ by simp [h] at hd0, fun h ↦ by simp [h] at hd0, fun h ↦ by simp [h] at hd1,
     fun h ↦ by simp [h] at hd2, fun h ↦ by simp [h] at hd3⟩
  have hdiff5 : a 4 ^ 4 - a 7 * a 13 = 0 :=
    mul_left_cancel₀ hnz7 (by linear_combination hd1 - hd2)
  have hdiff8 : a 7 ^ 2 - a 13 ^ 3 * a 16 = 0 :=
    mul_left_cancel₀ hnz13 (by linear_combination hd2 - hd3)
  have hdiff3 : a 2 ^ 4 - a 4 ^ 3 * a 7 = 0 :=
    mul_left_cancel₀ hnz4 (by linear_combination hd0 - hd1)
  have h4 : (4 : K) ≠ 0 := fun h ↦ mul_ne_zero h2 h2 (by linear_combination h)
  have hp2 {x y : K} (hy : y ≠ 0) (h : x ^ 2 * y = 0) : x = 0 :=
    by_contra fun hx ↦ pow_ne_zero 2 hx ((mul_eq_zero.mp h).resolve_right hy)
  have hp4 {x y : K} (hy : y ≠ 0) (h : x ^ 4 * y = 0) : x = 0 :=
    by_contra fun hx ↦ pow_ne_zero 4 hx ((mul_eq_zero.mp h).resolve_right hy)
  have e0 := hnd ⟨0, by decide⟩ (by decide); have e1 := hnd ⟨1, by decide⟩ (by decide)
  have e3 := hnd ⟨3, by decide⟩ (by decide); have e5 := hnd ⟨5, by decide⟩ (by decide)
  have e6 := hnd ⟨6, by decide⟩ (by decide); have e8 := hnd ⟨8, by decide⟩ (by decide)
  have e10 := hnd ⟨10, by decide⟩ (by decide); have e12 := hnd ⟨12, by decide⟩ (by decide)
  simp only [ex1NonDiagExpr_eq_local, Nat.reduceEqDiff, eq_self, ↓reduceIte]
    at e0 e1 e3 e5 e6 e8 e10 e12
  have ha6 : a 6 = 0 := hp2 hnz13 (by linear_combination -e12 + 4 * a 12 * hdiff8)
  have ha9 : a 9 = 0 := hp2 hnz13 (by linear_combination e6 - a 6 * hdiff5)
  have ha15 : a 15 = 0 := hp4 hnz16 ((mul_eq_zero.mp (by
    linear_combination e3 - 4 * a 3 * hdiff3 + 2 * a 7 * a 14 * ha9 :
      4 * (a 15 ^ 4 * a 16) = 0)).resolve_left h4)
  have ha1 : a 1 = 0 := hp4 hnz4 (by
    linear_combination e8 - a 8 * hdiff5 + a 7 * a 14 * ha6 -
      (a 9 * a 14 + 4 * a 3 * a 4 ^ 3) * ha9)
  have hprod : a 3 * a 11 = 0 := (mul_eq_zero.mp (by
    linear_combination e10 - a 10 * hdiff5 - 4 * a 1 ^ 2 * a 2 * a 4 * ha1 + a 7 * a 15 * ha6 -
      (a 9 * a 15 + 2 * a 11 * a 14) * ha9 : (4 * a 4 ^ 3) * (a 3 * a 11) = 0)).resolve_left
    (mul_ne_zero h4 (pow_ne_zero 3 hnz4))
  refine ⟨⟨hnz2, hnz4, hnz7, hnz13, hnz16⟩, ⟨ha6, ha9, ha15, ha1⟩, hprod, fun ha3 ↦ ?_⟩
  have ha14 : a 14 = 0 := hp4 hnz16 (by
    rw [ha1, ha3, ha6, ha9, hdiff5] at e5; linear_combination e5)
  have hred0 : a 5 ^ 2 * a 12 + a 12 ^ 4 * a 16 + a 16 ^ 109 = a 0 * a 2 ^ 3 * a 4 := by
    rw [ha1, ha3, ha14, ha15] at e0; exact mul_left_cancel₀ h4 (by linear_combination e0)
  have hred1 : a 0 ^ 4 * a 4 + 2 * a 5 * a 8 * a 12 = 0 := by
    rw [ha1, ha3, ha14, ha15] at e1; exact mul_left_cancel₀ h4 (by linear_combination e1)
  exact ⟨ha14, hd0, hd1, hd2, hd3, hred0, hred1, by simpa [ha3, ha15] using hd4⟩

/-- General 4-parameter rational family `(a3, a6, a12, a13) ↦ Fin 17 → K` solving Section 5's
system (`main.tex:588-611`). -/
noncomputable def ex1ParamFamily {K : Type*} [Field K] (a3 a6 a12 a13 : K) : Fin 17 → K :=
  let a5 := a3⁻¹ ^ 4; let a8 := a3 ^ 16; let a14 := a3⁻¹ ^ 32; let a17 := a3 ^ 128
  let a11 := (2 * a6 * a13)⁻¹
  let a1 := (a6 ^ 2 * a13 + a13 ^ 4 * a17 + a17 ^ 109) * (a3 ^ 3 * a5)⁻¹
  let a9 := -(a1 ^ 4 * a5) * (2 * a6 * a13)⁻¹
  fun q ↦ match q.1 with
    | 0 => a1 | 2 => a3 | 4 => a5 | 5 => a6 | 7 => a8 | 8 => a9
    | 10 => a11 | 11 => a12 | 12 => a13 | 13 => a14 | 16 => a17 | _ => 0

private lemma ex1ParamFamily_rels {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) (ha6 : a6 ≠ 0) (ha13 : a13 ≠ 0) :
    let a := ex1ParamFamily a3 a6 a12 a13
    a 2 ^ 4 * a 4 = 1 ∧ a 4 ^ 4 * a 7 = 1 ∧ a 7 ^ 2 * a 13 = 1 ∧ a 13 ^ 4 * a 16 = 1 ∧
    2 * a 5 * a 10 * a 12 = 1 ∧
    a 0 * a 2 ^ 3 * a 4 = a 5 ^ 2 * a 12 + a 12 ^ 4 * a 16 + a 16 ^ 109 ∧
    a 0 ^ 4 * a 4 + 2 * a 5 * a 8 * a 12 = 0 := by
  intro a
  have hden11 : 2 * a6 * a13 ≠ 0 := mul_ne_zero (mul_ne_zero h2 ha6) ha13
  have hden : a3 ^ 3 * a 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ha3) (pow_ne_zero 4 (inv_ne_zero ha3))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a3 ^ 4 * a3⁻¹ ^ 4 = 1; rw [← mul_pow, mul_inv_cancel₀ ha3, one_pow]
  · change (a3⁻¹ ^ 4) ^ 4 * a3 ^ 16 = 1
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ ha3, one_pow]
  · change (a3 ^ 16) ^ 2 * a3⁻¹ ^ 32 = 1; rw [← pow_mul, ← mul_pow, mul_inv_cancel₀ ha3, one_pow]
  · change (a3⁻¹ ^ 32) ^ 4 * a3 ^ 128 = 1
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ ha3, one_pow]
  · change 2 * a6 * (2 * a6 * a13)⁻¹ * a13 = 1; field_simp [hden11]
  · change (a6 ^ 2 * a13 + a13 ^ 4 * a 16 + a 16 ^ 109) * (a3 ^ 3 * a 4)⁻¹ * a3 ^ 3 * a 4 = _
    rw [mul_assoc _ (a3 ^ 3) _, mul_assoc _ (a3 ^ 3 * a 4)⁻¹ _, inv_mul_cancel₀ hden, mul_one]
    rfl
  · change a 0 ^ 4 * a 4 + 2 * a6 * (-(a 0 ^ 4 * a 4) * (2 * a6 * a13)⁻¹) * a13 = 0
    field_simp [hden11]; ring

/-- All 5 diagonal coefficients of `ex1ParamFamily` are nonzero whenever `a3 ≠ 0`. -/
theorem ex1ParamFamily_diag_ne_zero {K : Type*} [Field K] {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) :
    ∀ i : Fin 5, resonanceParams1 (ex1ParamFamily a3 a6 a12 a13) i (diagExponent i) ≠ 0 := by
  let dIdx : Fin 5 → Fin 17 := ![2, 4, 7, 13, 16]
  have hc : ∀ i : Fin 5, ex1ResCoord (dIdx i) = i := fun i ↦ by fin_cases i <;> decide
  have he : ∀ i : Fin 5, diagExponent (ex1ResCoord (dIdx i)) = ex1ResExp (dIdx i) := fun i ↦ by
    rw [hc i]; exact (ex1ResExp_diag i).symm
  intro i; rw [← hc i, he i, resonanceParams1_apply]
  fin_cases i <;> simp [dIdx, ex1ParamFamily, ha3]

/-- `ex1ParamFamily` satisfies all 5 diagonal equations `ex1DiagEqs`. -/
theorem ex1DiagEqs_ex1ParamFamily {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a3 a6 a12 a13 : K}
    (ha3 : a3 ≠ 0) (ha6 : a6 ≠ 0) (ha13 : a13 ≠ 0) :
    ex1DiagEqs (resonanceAlgHom weights109 (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13))
      (chainPoly1 K)) := by
  rw [ex1DiagEqs_resonanceAlgHom_iff]
  obtain ⟨h0, h1, h2', h3, h4, _, _⟩ := ex1ParamFamily_rels (a12 := a12) h2 ha3 ha6 ha13
  refine ⟨h0, h1, h2', h3, ?_⟩
  rw [show ex1ParamFamily a3 a6 a12 a13 3 = 0 from rfl,
    show ex1ParamFamily a3 a6 a12 a13 15 = 0 from rfl]; linear_combination h4

/-- `ex1ParamFamily` satisfies all 12 non-diagonal equations `ex1NonDiagEqs`. -/
theorem ex1NonDiagEqs_ex1ParamFamily {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) (ha6 : a6 ≠ 0) (ha13 : a13 ≠ 0) :
    ex1NonDiagEqs (resonanceAlgHom weights109
      (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13)) (chainPoly1 K)) := by
  rw [ex1NonDiagEqs_resonanceAlgHom_iff h2]; set a := ex1ParamFamily a3 a6 a12 a13
  obtain ⟨_, h58, h814, h1417, _, h1, h9⟩ := ex1ParamFamily_rels (a12 := a12) h2 ha3 ha6 ha13
  have hnz7 : a 7 ≠ 0 := fun h ↦ by have h' : a 4 ^ 4 * a 7 = 1 := h58; simp [h] at h'
  have hnz13 : a 13 ≠ 0 := fun h ↦ by have h' : a 7 ^ 2 * a 13 = 1 := h814; simp [h] at h'
  have hdiff5 : a 4 ^ 4 - a 7 * a 13 = 0 :=
    mul_left_cancel₀ hnz7 (by linear_combination h58 - h814)
  have hdiff8 : a 7 ^ 2 - a 13 ^ 3 * a 16 = 0 :=
    mul_left_cancel₀ hnz13 (by linear_combination h814 - h1417)
  have hz1 : a 1 = 0 := rfl; have hz3 : a 3 = 0 := rfl; have hz6 : a 6 = 0 := rfl
  have hz9 : a 9 = 0 := rfl; have hz14 : a 14 = 0 := rfl; have hz15 : a 15 = 0 := rfl
  intro q hq; fin_cases q
  · simp only [ex1NonDiagExpr_eq_local, Fin.isValue, ↓reduceIte]
    rw [hz1, hz3, hz14, hz15]; linear_combination -4 * h1
  · simp only [ex1NonDiagExpr_eq_local, Fin.isValue, Nat.reduceEqDiff, eq_self, ↓reduceIte]
    rw [hz1, hz3, hz14, hz15]; linear_combination 4 * h9
  all_goals first | exact absurd hq (by decide) | (
    simp only [ex1NonDiagExpr_eq_local, Fin.isValue, Nat.reduceEqDiff, eq_self, ↓reduceIte]
    repeat first | rw [hz1] | rw [hz3] | rw [hz6] | rw [hz9] | rw [hz14] | rw [hz15] |
      rw [hdiff5] | rw [hdiff8]
    ring)

/-- **Section 5 Erratum 2 (`main.tex:609`)**: `ex1ParamFamily 1 1 1 1` solves all 5 + 12 equations
with $a_{15} = 0$ and $a_{12} = 1 \neq 0$. -/
theorem erratum_ex1_a12_nonzero_solution {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    let a : Fin 17 → K := ex1ParamFamily 1 1 1 1
    let W := resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)
    ex1DiagEqs W ∧ ex1NonDiagEqs W ∧ a 14 = 0 ∧ a 11 ≠ 0 :=
  ⟨ex1DiagEqs_ex1ParamFamily h2 one_ne_zero one_ne_zero one_ne_zero,
   ex1NonDiagEqs_ex1ParamFamily h2 one_ne_zero one_ne_zero one_ne_zero, rfl, one_ne_zero⟩

/-- Every deformation monomial in `ex1Reduction ... - loopPoly1 K` for `ex1ParamFamily` has
weighted degree `109` and satisfies the strict Kreuzer loop chiral-ring bounds
(`m_0 < 4, m_1 < 4, m_2 < 2, m_3 < 4, m_4 < 86`, equivalently belonging to
`loopChiralExponents ex1Exp weights109 109`). -/
theorem ex1Reduction_ex1ParamFamily_strict_chiral {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) (ha6 : a6 ≠ 0) (ha13 : a13 ≠ 0) :
    let W := resonanceAlgHom weights109 (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13))
      (chainPoly1 K)
    ∀ e : Fin 5 → ℕ, tupleCoeff (ex1Reduction W - loopPoly1 K) e ≠ 0 →
      weightedDegree weights109 e = 109 ∧ ∀ i : Fin 5, e i < ex1Exp i := fun e he ↦
  let hW := isWeightedHomogeneous_resonanceAlgHom isCalabiYauWeights_weights109.one_le
    (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13)) (isWeightedHomogeneous_chainPoly1 K)
  ⟨by_contra fun hne ↦ he (tupleCoeff_eq_zero_of_weightedDegree_ne
     ((isWeightedHomogeneous_ex1Reduction hW).sub (isWeightedHomogeneous_loopPoly1 K)) hne),
   ex1Reduction_chiral_of_diagEqs hW
     (ex1DiagEqs_ex1ParamFamily (a12 := a12) h2 ha3 ha6 ha13) e he⟩

/-- **Non-diagonal Key equation for the 4-parameter family** (`main.tex:415, 588-636`). -/
theorem nonDiagKeyEquation_ex1ParamFamily {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) (ha6 : a6 ≠ 0) (ha13 : a13 ≠ 0) :
    let a := ex1ParamFamily a3 a6 a12 a13
    let W := resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)
    SatisfiesNonDiagKeyEquation weights109 (resonanceParams1 a) (chainPoly1 K) (loopPoly1 K)
      (loopPoly1 K + ∑ e ∈ loopChiralExponents ex1Exp weights109 109,
        C (tupleCoeff (ex1Reduction W - loopPoly1 K) e) * monomialOfTuple K e) := by
  dsimp only
  rw [← ex1Reduction_eq_loopPoly1_add_sum_chiral (isWeightedHomogeneous_resonanceAlgHom
    isCalabiYauWeights_weights109.one_le _ (isWeightedHomogeneous_chainPoly1 K))
    (ex1DiagEqs_ex1ParamFamily (a12 := a12) h2 ha3 ha6 ha13), satisfiesNonDiagKeyEquation_iff]
  exact sub_ex1Reduction_mem_nonDiagJacobianIdeal _

/-- **Weak Key equation for the 4-parameter family** (`main.tex:415, 588-636`). -/
theorem weakKeyEquation_ex1ParamFamily {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) (ha6 : a6 ≠ 0) (ha13 : a13 ≠ 0) :
    let a := ex1ParamFamily a3 a6 a12 a13
    let W := resonanceAlgHom weights109 (resonanceParams1 a) (chainPoly1 K)
    SatisfiesWeakKeyEquation weights109 (resonanceParams1 a) (chainPoly1 K) (loopPoly1 K)
      (loopPoly1 K + ∑ e ∈ loopChiralExponents ex1Exp weights109 109,
        C (tupleCoeff (ex1Reduction W - loopPoly1 K) e) * monomialOfTuple K e) :=
  (nonDiagKeyEquation_ex1ParamFamily (a12 := a12) h2 ha3 ha6 ha13).to_weak

/-- Weighted hypersurface isomorphism $X_{W_2} \cong X_{W_1^0}$ in
$\mathbb{P}_K(23,17,41,27,1)$ for `ex1ParamFamily`. -/
noncomputable def weightedHypersurfaceIso_ex1ParamFamily {K : Type u} [Field K]
    {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) :
    let W₂ := resonanceAlgHom weights109
      (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13)) (chainPoly1 K)
    weightedHypersurface K weights109 W₂
        (isWeightedHomogeneous_resonanceAlgHom isCalabiYauWeights_weights109.one_le _
          (isWeightedHomogeneous_chainPoly1 K)) ≅
      weightedHypersurface K weights109 (chainPoly1 K) (isWeightedHomogeneous_chainPoly1 K) :=
  weightedHypersurfaceIsoOfResonance K isCalabiYauWeights_weights109.one_le injective_weights109
    (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13)) (ex1ParamFamily_diag_ne_zero ha3)
    (isWeightedHomogeneous_chainPoly1 K) _ rfl

/-- Cyclic Gorenstein orbifold isomorphism $X_{W_2}/G_0 \cong X_{W_1^0}/G_0$ for
`ex1ParamFamily`. -/
noncomputable def calabiYauOrbifoldIso_ex1ParamFamily_gorenstein {K : Type u} [Field K]
    {ζ : Kˣ} (hζ : ζ ^ 109 = 1) {a3 a6 a12 a13 : K} (ha3 : a3 ≠ 0) :
    let W₂ := resonanceAlgHom weights109
      (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13)) (chainPoly1 K)
    let hW₂ := isWeightedHomogeneous_resonanceAlgHom isCalabiYauWeights_weights109.one_le
      (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13)) (isWeightedHomogeneous_chainPoly1 K)
    calabiYauOrbifold K weights109 W₂ hW₂ (gorensteinZModHom weights109 hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₂) ≅
      calabiYauOrbifold K weights109 (chainPoly1 K) (isWeightedHomogeneous_chainPoly1 K)
        (gorensteinZModHom weights109 hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ (isWeightedHomogeneous_chainPoly1 K)) :=
  calabiYauOrbifoldIsoOfResonance_gorenstein K isCalabiYauWeights_weights109.one_le
    injective_weights109 hζ (resonanceParams1 (ex1ParamFamily a3 a6 a12 a13))
    (ex1ParamFamily_diag_ne_zero ha3) (isWeightedHomogeneous_chainPoly1 K) _ rfl

end AlgebraicEliminationAndFamily

section ComplexWitnessAndErratum

private abbrev PairZ := ℤ × ℤ
private abbrev SparseWit := List (Exp5 × PairZ)
private def pAddZ (a b : PairZ) : PairZ := (a.1 + b.1, a.2 + b.2)
private def pScaleZ (k : ℤ) (a : PairZ) : PairZ := (k * a.1, k * a.2)
private def pMulZ (a b : PairZ) : PairZ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def evalPairZ {K : Type*} [CommRing K] (i : K) (z : PairZ) : K :=
  (z.1 : K) + (z.2 : K) * i
private lemma evalPairZ_add {K : Type*} [CommRing K] (i : K) (a b : PairZ) :
    evalPairZ i (pAddZ a b) = evalPairZ i a + evalPairZ i b := by simp [evalPairZ, pAddZ]; ring
private lemma evalPairZ_scale {K : Type*} [CommRing K] (i : K) (k : ℤ) (a : PairZ) :
    evalPairZ i (pScaleZ k a) = (k : K) * evalPairZ i a := by simp [evalPairZ, pScaleZ]; ring
private lemma evalPairZ_mul {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1) (a b : PairZ) :
    evalPairZ i (pMulZ a b) = evalPairZ i a * evalPairZ i b := by
  simp only [evalPairZ, pMulZ]; push_cast; linear_combination ((a.2 : K) * (b.2 : K)) * (-hi)

/-- Concrete complex parameter witness $a_3 = a_{12} = a_{13} = 1, a_6 = -i$
(`main.tex:640-658`). -/
noncomputable def ex1WitnessSol : Fin 17 → ℂ := ex1ParamFamily 1 (-Complex.I) 1 1

/-- Explicit 17 coordinates `(1, 0, 1, 0, 1, -I, 0, 1, -I/2, 0, I/2, 1, 1, 1, 0, 0, 1)` of
`ex1WitnessSol`. -/
theorem ex1WitnessSol_eval (q : Fin 17) :
    ex1WitnessSol q = ![(1 : ℂ), 0, 1, 0, 1, -Complex.I, 0, 1, -Complex.I / 2, 0,
      Complex.I / 2, 1, 1, 1, 0, 0, 1] q := by
  fin_cases q <;> simp [ex1WitnessSol, ex1ParamFamily, div_eq_mul_inv]

/-- Exact 20 strictly chiral-ring deformation terms `(exponent, ((re, im), denom))`
representing `(re + im * i) / denom` after ideal reduction at `ex1WitnessSol`. -/
def ex1WitnessChiralExtraTerms : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × ((ℤ × ℤ) × ℕ)) :=
  [((0, 0, 0, 1, 82), ((3, 0), 1)), ((0, 0, 0, 2, 55), ((6, 0), 1)),
   ((0, 0, 1, 0, 68), ((0, -2), 1)), ((0, 1, 0, 1, 65), ((-1, 0), 1)),
   ((0, 1, 1, 0, 51), ((0, -1), 1)), ((0, 2, 0, 0, 75), ((-1, 0), 4)),
   ((0, 2, 0, 1, 48), ((-1, 0), 4)), ((1, 0, 0, 1, 59), ((1, 0), 1)),
   ((1, 0, 1, 0, 45), ((0, 1), 1)), ((1, 1, 0, 0, 69), ((9, -4), 2)),
   ((1, 1, 0, 1, 42), ((1, -4), 2)), ((1, 1, 1, 0, 28), ((2, 0), 1)),
   ((1, 2, 0, 0, 52), ((0, -1), 1)), ((1, 2, 0, 1, 25), ((0, -1), 1)),
   ((2, 0, 0, 0, 63), ((-1, 0), 4)), ((2, 0, 0, 1, 36), ((-1, 0), 4)),
   ((2, 1, 0, 0, 46), ((6, 1), 1)), ((2, 1, 0, 1, 19), ((0, 1), 1)),
   ((2, 2, 0, 0, 29), ((1, 0), 1)), ((2, 2, 0, 1, 2), ((1, 0), 1))]

private noncomputable def evalWitnessExtra (L : List (Exp5 × (PairZ × ℕ))) :
    MvPolynomial (Fin 5) ℂ :=
  (L.map fun t ↦ C (evalPairZ Complex.I t.2.1 / (t.2.2 : ℂ)) *
    monomialOfTuple ℂ (exp5ToFun t.1)).sum

/-- Exact 25-term strictly chiral polynomial $W_{2,\mathrm{chiral}} = W_2^0 + \sum \phi_l e_l$
for `ex1WitnessSol`. -/
noncomputable def ex1WitnessChiralPoly : MvPolynomial (Fin 5) ℂ :=
  loopPoly1 ℂ + evalWitnessExtra ex1WitnessChiralExtraTerms

/-- All 20 deformation monomials of `ex1WitnessChiralPoly` satisfy $m_0 < 4, m_1 < 4, m_2 < 2,
m_3 < 4, m_4 < 86$. -/
theorem ex1WitnessChiralExtraTerms_strict_chiral :
    ∀ t ∈ ex1WitnessChiralExtraTerms,
      t.1.1 < 4 ∧ t.1.2.1 < 4 ∧ t.1.2.2.1 < 2 ∧ t.1.2.2.2.1 < 4 ∧ t.1.2.2.2.2 < 86 := by
  decide

private noncomputable def evalWit (L : SparseWit) : MvPolynomial (Fin 5) ℂ :=
  (L.map fun t ↦ C (evalPairZ Complex.I t.2) * monomialOfTuple ℂ (exp5ToFun t.1)).sum
private lemma evalWit_cons (t : Exp5 × PairZ) (L : SparseWit) : evalWit (t :: L) =
    C (evalPairZ Complex.I t.2) * monomialOfTuple ℂ (exp5ToFun t.1) + evalWit L := by
  simp [evalWit]
private def witInsert (t : Exp5 × PairZ) : SparseWit → SparseWit
  | [] => if t.2 == (0, 0) then [] else [t]
  | u :: us => if t.1 == u.1 then
        let c := pAddZ t.2 u.2; if c == (0, 0) then us else (u.1, c) :: us
      else if exp5Lt t.1 u.1 then if t.2 == (0, 0) then u :: us else t :: u :: us
      else u :: witInsert t us
private lemma evalWit_witInsert (t : Exp5 × PairZ) (L : SparseWit) : evalWit (witInsert t L) =
    C (evalPairZ Complex.I t.2) * monomialOfTuple ℂ (exp5ToFun t.1) + evalWit L := by
  have hz : evalPairZ Complex.I (0, 0) = 0 := by simp [evalPairZ]
  induction L with
  | nil =>
    simp only [witInsert]; split_ifs with h
    · rw [beq_iff_eq.mp h, hz]; simp [evalWit]
    · simp [evalWit]
  | cons u us ih =>
    simp only [witInsert]; split_ifs with h1 h2 _ h4
    · rw [beq_iff_eq] at h1 h2
      rw [evalWit_cons, ← h1, ← add_assoc, ← add_mul, ← map_add, ← evalPairZ_add, h2, hz]; simp
    · rw [beq_iff_eq] at h1
      rw [evalWit_cons, evalWit_cons, h1, evalPairZ_add, map_add, add_mul, add_assoc]
    · rw [beq_iff_eq] at h4; simp [h4, hz, evalWit_cons]
    · rw [evalWit_cons, evalWit_cons]
    · rw [evalWit_cons, evalWit_cons, ih, add_left_comm]
private def witAdd (P Q : SparseWit) : SparseWit := P.foldr witInsert Q
private lemma evalWit_witAdd (P Q : SparseWit) :
    evalWit (witAdd P Q) = evalWit P + evalWit Q := by
  induction P with | nil => simp [witAdd, evalWit] | cons t P ih =>
    rw [witAdd, List.foldr_cons, evalWit_witInsert, evalWit_cons, ← witAdd, ih, add_assoc]
private def witMulTerm (t : Exp5 × PairZ) (P : SparseWit) : SparseWit :=
  P.foldr (fun u acc ↦ witInsert (exp5Add t.1 u.1, pMulZ t.2 u.2) acc) []
private lemma evalWit_witMulTerm (t : Exp5 × PairZ) (P : SparseWit) :
    evalWit (witMulTerm t P) =
      (C (evalPairZ Complex.I t.2) * monomialOfTuple ℂ (exp5ToFun t.1)) * evalWit P := by
  induction P with | nil => simp [witMulTerm, evalWit] | cons u P ih =>
    rw [witMulTerm, List.foldr_cons, evalWit_witInsert, ← witMulTerm, ih, evalWit_cons, mul_add,
      exp5ToFun_add, monomialOfTuple_add, evalPairZ_mul Complex.I_sq, map_mul]; ring
private def witMul (P Q : SparseWit) : SparseWit :=
  P.foldr (fun t acc ↦ witAdd (witMulTerm t Q) acc) []
private lemma evalWit_witMul (P Q : SparseWit) :
    evalWit (witMul P Q) = evalWit P * evalWit Q := by
  induction P with | nil => simp [witMul, evalWit] | cons t P ih =>
    rw [witMul, List.foldr_cons, evalWit_witAdd, evalWit_witMulTerm, ← witMul, ih,
      evalWit_cons, add_mul]
private def witPow (P : SparseWit) : ℕ → SparseWit
  | 0 => [((0, 0, 0, 0, 0), (1, 0))] | n + 1 => witMul P (witPow P n)
private lemma evalWit_witPow (P : SparseWit) (n : ℕ) :
    evalWit (witPow P n) = (evalWit P) ^ n := by
  induction n with
  | zero => simp [witPow, evalWit, evalPairZ, exp5ToFun_zero]
  | succ n ih => rw [witPow, evalWit_witMul, ih, pow_succ']
private def witLookup (L : SparseWit) (e : Exp5) : PairZ :=
  L.foldr (fun t acc ↦ if t.1 == e then pAddZ t.2 acc else acc) (0, 0)
private lemma tupleCoeff_evalWit (L : SparseWit) (e : Exp5) :
    tupleCoeff (evalWit L) (exp5ToFun e) = evalPairZ Complex.I (witLookup L e) := by
  induction L with | nil => simp [evalWit, witLookup, evalPairZ] | cons t L ih =>
    rw [evalWit_cons, tupleCoeff_add, tupleCoeff_C_mul, tupleCoeff_monomialOfTuple, ih]
    dsimp only [witLookup]; rw [List.foldr_cons]; by_cases h : t.1 = e
    · simp [h, evalPairZ_add]
    · simp [h, show exp5ToFun t.1 ≠ exp5ToFun e from fun h' ↦ h (injective_exp5ToFun h')]

private def witX0 : SparseWit := [((0, 0, 0, 0, 23), (1, 0)), ((1, 0, 0, 0, 0), (1, 0))]
private def witX1 : SparseWit := [((0, 1, 0, 0, 0), (1, 0))]
private def witX2_2 : SparseWit :=
  [((0, 0, 0, 0, 41), (0, -2)), ((0, 0, 1, 0, 0), (2, 0)), ((0, 1, 0, 0, 24), (0, -1)),
   ((1, 0, 0, 0, 18), (0, 1)), ((1, 1, 0, 0, 1), (2, 0))]
private def witX3 : SparseWit := [((0, 0, 0, 1, 0), (1, 0)), ((0, 0, 0, 0, 27), (1, 0))]
private def witPullbackZ : SparseWit :=
  let c4 : SparseWit := [((0, 0, 0, 0, 0), (4, 0))]
  let c2 : SparseWit := [((0, 0, 0, 0, 0), (2, 0))]
  witAdd (witMul c4 (witMul (witPow witX0 4) witX1)) (witAdd
    (witMul c2 (witMul (witPow witX1 4) witX2_2)) (witAdd (witMul (witPow witX2_2 2) witX3)
      (witAdd (witMul c4 (witMul (witPow witX3 4) [((0, 0, 0, 0, 1), (1, 0))]))
        [((0, 0, 0, 0, 109), (4, 0))])))
private lemma evalWit_witPullbackZ : evalWit witPullbackZ = C (4 : ℂ) *
    resonanceAlgHom weights109 (resonanceParams1 ex1WitnessSol) (chainPoly1 ℂ) := by
  set rp := resonancePoly weights109 (resonanceParams1 ex1WitnessSol)
  have hx2 : evalWit witX2_2 = C (2 : ℂ) * rp 2 := by
    have h1 : (2 : MvPolynomial (Fin 5) ℂ) * C (Complex.I / 2) = C Complex.I := by
      rw [← map_ofNat C 2, ← map_mul]; exact congrArg C (by ring)
    have h2 : (2 : MvPolynomial (Fin 5) ℂ) * C (-Complex.I / 2) = -C Complex.I := by
      rw [← map_ofNat C 2, ← map_mul, ← map_neg]; exact congrArg C (by ring)
    rw [show rp 2 = _ from resonancePoly_weights109_two ex1WitnessSol, witX2_2]
    simp [evalWit, evalPairZ, ex1WitnessSol_eval, monomialOfTuple_eq_prod, exp5ToFun,
      Fin.prod_univ_five, mul_add, map_ofNat]
    linear_combination -((X 0 * X 4 ^ 18) * h1) - ((X 1 * X 4 ^ 24) * h2)
  have hx : evalWit witX0 = rp 0 ∧ evalWit witX1 = rp 1 ∧ evalWit witX3 = rp 3 ∧
      evalWit [((0, 0, 0, 0, 1), (1, 0))] = rp 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [show rp 0 = _ from resonancePoly_weights109_zero _, witX0];
      rw [show rp 1 = _ from resonancePoly_weights109_one _, witX1];
      rw [show rp 3 = _ from resonancePoly_weights109_three _, witX3];
      rw [show rp 4 = _ from resonancePoly_weights109_four _]] <;>
    simp [evalWit, evalPairZ, ex1WitnessSol_eval, monomialOfTuple_eq_prod, exp5ToFun,
        Fin.prod_univ_five]; ring
  have hc (k : ℤ) : evalWit [((0, 0, 0, 0, 0), (k, 0))] = C (k : ℂ) := by
    simp [evalWit, evalPairZ, exp5ToFun_zero]
  have hx4p : evalWit [((0, 0, 0, 0, 109), (4, 0))] = C (4 : ℂ) * rp 4 ^ 109 := by
    rw [← hx.2.2.2]; simp [evalWit, evalPairZ, monomialOfTuple_eq_prod, exp5ToFun,
      Fin.prod_univ_five, map_ofNat]
  have hC2 : (C (2 : ℂ) : MvPolynomial (Fin 5) ℂ) ^ 2 = C (4 : ℂ) := by rw [← map_pow]; norm_num
  simp only [witPullbackZ, evalWit_witAdd, evalWit_witMul, evalWit_witPow, hx.1, hx.2.1, hx2,
    hx.2.2.1, hx.2.2.2, hc 4, hc 2, hx4p, chainPoly1_eq, map_add, map_mul, map_pow,
    resonanceAlgHom_X, Int.cast_ofNat]
  change _ = C (4 : ℂ) * (rp 0 ^ 4 * rp 1 + rp 1 ^ 4 * rp 2 + rp 2 ^ 2 * rp 3 + rp 3 ^ 4 * rp 4 +
    rp 4 ^ 109)
  linear_combination (rp 1 ^ 4 * rp 2 + rp 2 ^ 2 * rp 3) * hC2
private def witPderivLoop (r : Fin 5) : SparseWit :=
  [(ex1STuple r, ((ex1Exp r : ℤ), 0)), (ex1FTuple r, (1, 0))]
private def witRedSum : SparseWit :=
  ((List.finRange 17).filter fun q ↦ q ∉ ex1DiagFinset).foldr (fun q acc ↦
    let c := witLookup witPullbackZ (exp5Add (ex1ResTuple q) (ex1FTuple (ex1ResCoord q)))
    witAdd (witMul [(ex1ResTuple q, c)] (witPderivLoop (ex1ResCoord q))) acc) []
private def witLoop4 : SparseWit :=
  ((List.finRange 5).map fun r ↦ (ex1LoopTuple r, (4, 0))).foldr witInsert []
private def witChiral4 : SparseWit :=
  (ex1WitnessChiralExtraTerms.map fun t ↦
    (t.1, pScaleZ ((4 / t.2.2 : ℕ) : ℤ) t.2.1)).foldr witInsert []
private lemma witReduced_eq :
    witAdd witRedSum (witAdd witLoop4 witChiral4) = witPullbackZ := by decide
private lemma evalWit_foldr_witInsert (L : SparseWit) :
    evalWit (L.foldr witInsert []) = evalWit L := by
  induction L with
  | nil => rfl | cons t L ih => rw [List.foldr_cons, evalWit_witInsert, evalWit_cons, ih]
private lemma evalWit_witLoop4 : evalWit witLoop4 = C (4 : ℂ) * loopPoly1 ℂ := by
  rw [witLoop4, evalWit_foldr_witInsert, loopPoly1_eq]; simp [evalWit, evalPairZ, ex1LoopTuple,
    monomialOfTuple_eq_prod, exp5ToFun, Fin.prod_univ_five, List.finRange_succ, map_ofNat]; ring
private lemma evalWit_witChiral4_aux (L : List (Exp5 × (PairZ × ℕ)))
    (hval : ∀ t ∈ L, t.2.2 ≠ 0 ∧ 4 % t.2.2 = 0) :
    evalWit (L.map fun t ↦ (t.1, pScaleZ ((4 / t.2.2 : ℕ) : ℤ) t.2.1)) =
      C (4 : ℂ) * evalWitnessExtra L := by
  induction L with | nil => simp [evalWit, evalWitnessExtra] | cons t L ih =>
    have ht := hval t (List.mem_cons_self ..); dsimp only [evalWitnessExtra]
    rw [List.map_cons, evalWit_cons, ih (fun u hu ↦ hval u (List.mem_cons_of_mem t hu)),
      List.map_cons, List.sum_cons, mul_add]
    congr 1; rw [evalPairZ_scale, ← mul_assoc, ← map_mul]
    have hdiv : ((4 / t.2.2 : ℕ) : ℂ) = 4 / (t.2.2 : ℂ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr ht.1)]
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht.2)
    rw [Int.cast_natCast, hdiv, div_mul_eq_mul_div, mul_div_assoc']
private lemma evalWit_witChiral4 :
    evalWit witChiral4 = C (4 : ℂ) * evalWitnessExtra ex1WitnessChiralExtraTerms :=
  (evalWit_foldr_witInsert _).trans (evalWit_witChiral4_aux _ (by decide))

/-- Exact ideal reduction at `ex1WitnessSol` producing the 25-term `ex1WitnessChiralPoly`. -/
theorem ex1Reduction_ex1WitnessSol :
    ex1Reduction
        (resonanceAlgHom weights109 (resonanceParams1 ex1WitnessSol) (chainPoly1 ℂ)) =
      ex1WitnessChiralPoly := by
  let W := resonanceAlgHom weights109 (resonanceParams1 ex1WitnessSol) (chainPoly1 ℂ)
  have hsum_eq : evalWit witRedSum = C (4 : ℂ) * ∑ q ∈ ex1NonDiagFinset,
      tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) •
        (monomialOfTuple ℂ (ex1ResExp q) * pderiv (ex1ResCoord q) (loopPoly1 ℂ)) := by
    rw [witRedSum, show ex1NonDiagFinset = ((List.finRange 17).filter fun q ↦
        q ∉ ex1DiagFinset).toFinset from by decide, Finset.mul_sum,
      List.sum_toFinset _ ((List.nodup_finRange 17).filter _)]
    induction ((List.finRange 17).filter fun q ↦ q ∉ ex1DiagFinset) with
    | nil => simp [evalWit]
    | cons q L ih =>
      rw [List.foldr_cons, evalWit_witAdd, ih, List.map_cons, List.sum_cons]; congr 1
      have hcoeff : evalPairZ Complex.I (witLookup witPullbackZ
          (exp5Add (ex1ResTuple q) (ex1FTuple (ex1ResCoord q)))) =
          (4 : ℂ) * tupleCoeff W (ex1ResExp q + ex1FExp (ex1ResCoord q)) := by
        rw [← tupleCoeff_evalWit, evalWit_witPullbackZ, ← smul_eq_C_mul, tupleCoeff_smul,
          exp5ToFun_add, ← ex1ResExp_eq_exp5, ← ex1FExp_eq_exp5]
      rw [evalWit_witMul, evalWit_cons, evalWit, List.map_nil, List.sum_nil, add_zero, hcoeff,
        witPderivLoop, evalWit_cons, evalWit_cons, evalWit, List.map_nil, List.sum_nil, add_zero,
        pderiv_loopPoly1, ex1SVec_def, ex1FVec_def, ← ex1SExp_eq_exp5, ← ex1FExp_eq_exp5,
        ← ex1ResExp_eq_exp5]
      simp [evalPairZ, Algebra.smul_def, algebraMap_eq]; ring
  have hsub := congrArg (fun L ↦ (C (4 : ℂ)⁻¹ : MvPolynomial (Fin 5) ℂ) * evalWit L) witReduced_eq
  rw [evalWit_witAdd, evalWit_witAdd, hsum_eq, evalWit_witLoop4, evalWit_witChiral4,
    evalWit_witPullbackZ, ← mul_add, ← mul_add, ← mul_assoc, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (by norm_num), map_one, one_mul, one_mul] at hsub
  dsimp only [W] at hsub
  rw [ex1Reduction_def, ex1WitnessChiralPoly]; conv_lhs => lhs; rw [← hsub]
  rw [add_sub_cancel_left]

/-- Every deformation monomial of `ex1WitnessChiralPoly` has weighted degree `109` and satisfies
the strict Kreuzer loop chiral-ring bounds (`m_0 < 4, m_1 < 4, m_2 < 2, m_3 < 4, m_4 < 86`). -/
theorem ex1WitnessChiralPoly_strict_chiral (e : Fin 5 → ℕ)
    (he : tupleCoeff (ex1WitnessChiralPoly - loopPoly1 ℂ) e ≠ 0) :
    weightedDegree weights109 e = 109 ∧ ∀ i : Fin 5, e i < ex1Exp i := by
  rw [← ex1Reduction_ex1WitnessSol] at he
  exact ex1Reduction_ex1ParamFamily_strict_chiral (by norm_num) one_ne_zero
    (neg_ne_zero.mpr Complex.I_ne_zero) one_ne_zero e he

/-- Non-diagonal Key equation at `ex1WitnessSol` with `ex1WitnessChiralPoly`. -/
theorem nonDiagKeyEquation_ex1WitnessSol :
    SatisfiesNonDiagKeyEquation weights109 (resonanceParams1 ex1WitnessSol) (chainPoly1 ℂ)
      (loopPoly1 ℂ) ex1WitnessChiralPoly := by
  rw [satisfiesNonDiagKeyEquation_iff, ← ex1Reduction_ex1WitnessSol]
  exact sub_ex1Reduction_mem_nonDiagJacobianIdeal _

/-- Weak Key equation at `ex1WitnessSol` with `ex1WitnessChiralPoly`. -/
theorem weakKeyEquation_ex1WitnessSol :
    SatisfiesWeakKeyEquation weights109 (resonanceParams1 ex1WitnessSol) (chainPoly1 ℂ)
      (loopPoly1 ℂ) ex1WitnessChiralPoly :=
  nonDiagKeyEquation_ex1WitnessSol.to_weak

/-- Weighted hypersurface isomorphism $X_{W_2} \cong X_{W_1^0}$ at `ex1WitnessSol`. -/
noncomputable def weightedHypersurfaceIso_ex1WitnessSol :
    let W₂ := resonanceAlgHom weights109 (resonanceParams1 ex1WitnessSol) (chainPoly1 ℂ)
    weightedHypersurface ℂ weights109 W₂
        (isWeightedHomogeneous_resonanceAlgHom isCalabiYauWeights_weights109.one_le _
          (isWeightedHomogeneous_chainPoly1 ℂ)) ≅
      weightedHypersurface ℂ weights109 (chainPoly1 ℂ) (isWeightedHomogeneous_chainPoly1 ℂ) :=
  weightedHypersurfaceIso_ex1ParamFamily one_ne_zero

/-- Cyclic Gorenstein orbifold isomorphism $X_{W_2}/G_0 \cong X_{W_1^0}/G_0$ at
`ex1WitnessSol`. -/
noncomputable def calabiYauOrbifoldIso_ex1WitnessSol_gorenstein {ζ : ℂˣ} (hζ : ζ ^ 109 = 1) :
    let W₂ := resonanceAlgHom weights109 (resonanceParams1 ex1WitnessSol) (chainPoly1 ℂ)
    let hW₂ := isWeightedHomogeneous_resonanceAlgHom isCalabiYauWeights_weights109.one_le
      (resonanceParams1 ex1WitnessSol) (isWeightedHomogeneous_chainPoly1 ℂ)
    calabiYauOrbifold ℂ weights109 W₂ hW₂ (gorensteinZModHom weights109 hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ hW₂) ≅
      calabiYauOrbifold ℂ weights109 (chainPoly1 ℂ) (isWeightedHomogeneous_chainPoly1 ℂ)
        (gorensteinZModHom weights109 hζ)
        (diagPolyAlgEquiv_gorensteinZModHom_eq hζ (isWeightedHomogeneous_chainPoly1 ℂ)) :=
  calabiYauOrbifoldIso_ex1ParamFamily_gorenstein hζ one_ne_zero

/-- General verification of `HasKeyEquationRelation` for `(chainPoly1 K, loopPoly1 K)` when
`(2 : K) ≠ 0`. -/
theorem hasKeyEquationRelation_ex1_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    HasKeyEquationRelation weights109 109 (chainPoly1 K) (loopPoly1 K)
      (loopChiralExponents ex1Exp weights109 109) :=
  hasKeyEquationRelation_of_distinctWeights isCalabiYauWeights_weights109.one_le
    injective_weights109
    (fun _ he ↦ ((mem_loopChiralExponents_iff isCalabiYauWeights_weights109.one_le).mp he).1)
    (resonanceParams1 (ex1ParamFamily (1 : K) 1 1 1)) (ex1ParamFamily_diag_ne_zero one_ne_zero)
    _ (nonDiagKeyEquation_ex1ParamFamily h2 one_ne_zero one_ne_zero one_ne_zero)

/-- Complex verification of `HasKeyEquationRelation` for `(chainPoly1 ℂ, loopPoly1 ℂ)`. -/
theorem hasKeyEquationRelation_ex1 :
    HasKeyEquationRelation weights109 109 (chainPoly1 ℂ) (loopPoly1 ℂ)
      (loopChiralExponents ex1Exp weights109 109) :=
  hasKeyEquationRelation_ex1_of_two_ne_zero (by norm_num)

/-- Sharpness witness for `HasKeyEquationRelation`: the identity resonance `idResonance K`
fails `SatisfiesNonDiagKeyEquation` for `(chainPoly1 K, loopPoly1 K)` over any nontrivial
commutative ring `K`, because the loop monomial $y_1 y_5^{86}$ cannot arise from non-diagonal
Jacobian resonance generators. -/
theorem not_nonDiagKeyEquation_idResonance_ex1 {K : Type*} [CommRing K] [Nontrivial K]
    (φ : (Fin 5 → ℕ) → K) :
    ¬ SatisfiesNonDiagKeyEquation weights109 (idResonance K) (chainPoly1 K) (loopPoly1 K)
      (loopPoly1 K + ∑ e ∈ loopChiralExponents ex1Exp weights109 109,
        C (φ e) * monomialOfTuple K e) := by
  classical
  intro hnon
  set W₂ := loopPoly1 K + ∑ e ∈ loopChiralExponents ex1Exp weights109 109,
    C (φ e) * monomialOfTuple K e
  have hW₂_hom : W₂.IsWeightedHomogeneous weights109 109 := by
    rw [← mem_weightedHomogeneousSubmodule]
    refine Submodule.add_mem _ ((mem_weightedHomogeneousSubmodule K _ 109 _).mpr
      (isWeightedHomogeneous_loopPoly1 K)) (Submodule.sum_mem _ fun e he ↦ ?_)
    have hdeg : weightedDegree weights109 e = 109 :=
      ((mem_loopChiralExponents_iff isCalabiYauWeights_weights109.one_le).mp he).1
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule K _ 109 _).mpr
      (hdeg ▸ isWeightedHomogeneous_monomialOfTuple K weights109 e))
  have hmem : chainPoly1 K - W₂ ∈ nonDiagJacobianIdeal weights109 (loopPoly1 K) := by
    have hnon' := (satisfiesNonDiagKeyEquation_iff weights109 (idResonance K) (chainPoly1 K)
      (loopPoly1 K) W₂).mp hnon
    rwa [resonanceAlgHom_idResonance isCalabiYauWeights_weights109.one_le] at hnon'
  have hz : tupleCoeff (chainPoly1 K - W₂) ![1, 0, 0, 0, 86] = 0 := by
    refine tupleCoeff_eq_zero_of_mem_nonDiagJacobianIdeal isCalabiYauWeights_weights109.one_le
      (isWeightedHomogeneous_loopPoly1 K) ((isWeightedHomogeneous_chainPoly1 K).sub hW₂_hom)
      hmem fun i e he ↦ ?_
    obtain ⟨hne, hmem_res⟩ := (mem_nonDiagResonanceExponents_iff weights109 i e).mp he
    have hdeg := (mem_resonanceExponents_iff isCalabiYauWeights_weights109.one_le).mp hmem_res
    have hsum : 23 * e 0 + 17 * e 1 + 41 * e 2 + 27 * e 3 + e 4 = weights109 i := by
      rw [weightedDegree_apply, Fin.sum_univ_five, weights109_apply 0, weights109_apply 1,
        weights109_apply 2, weights109_apply 3, weights109_apply 4] at hdeg
      simpa [mul_comm] using hdeg
    have he0_of_zero : i = 0 → e 0 = 0 := fun hi ↦ by
      subst hi
      have hsum0 : 23 * e 0 + 17 * e 1 + 41 * e 2 + 27 * e 3 + e 4 = 23 :=
        hsum.trans (by rw [weights109_apply]; rfl)
      by_contra h0
      apply hne; ext j; fin_cases j <;> simp [diagExponent_apply] <;> omega
    have h4_absurd : i ≠ 4 := fun hi ↦ by
      subst hi
      have hsum4 : 23 * e 0 + 17 * e 1 + 41 * e 2 + 27 * e 3 + e 4 = 1 :=
        hsum.trans (by rw [weights109_apply]; rfl)
      apply hne; ext j; fin_cases j <;> simp [diagExponent_apply] <;> omega
    have hne_add : ∀ s : Fin 5 → ℕ,
        (∃ j : Fin 5, e j + s j ≠ (![1, 0, 0, 0, 86] : Fin 5 → ℕ) j) →
        e + s ≠ ![1, 0, 0, 0, 86] := fun s ⟨j, hj⟩ heq ↦ hj (congrFun heq j)
    rw [jacobianResonanceGen_def, pderiv_loopPoly1, ex1SVec_def, ex1FVec_def, mul_add,
      mul_smul_comm, ← monomialOfTuple_add, ← monomialOfTuple_add, tupleCoeff_add,
      tupleCoeff_smul, tupleCoeff_monomialOfTuple, tupleCoeff_monomialOfTuple]
    have hs : e + ex1SExp i ≠ ![1, 0, 0, 0, 86] := by
      fin_cases i
      · exact hne_add _ ⟨0, by rw [ex1SExp_eq]; simp [he0_of_zero rfl]⟩
      · exact hne_add _ ⟨1, by rw [ex1SExp_eq]; simp⟩
      · exact hne_add _ ⟨2, by rw [ex1SExp_eq]; simp⟩
      · exact hne_add _ ⟨3, by rw [ex1SExp_eq]; simp⟩
      · exact absurd rfl h4_absurd
    have hf : e + ex1FExp i ≠ ![1, 0, 0, 0, 86] := by
      fin_cases i
      · exact hne_add _ ⟨0, by rw [ex1FExp_eq]; simp [he0_of_zero rfl]⟩
      · exact hne_add _ ⟨0, by rw [ex1FExp_eq]; simp⟩
      · exact hne_add _ ⟨1, by rw [ex1FExp_eq]; simp⟩
      · exact hne_add _ ⟨2, by rw [ex1FExp_eq]; simp⟩
      · exact absurd rfl h4_absurd
    simp [hs, hf]
  have hchain_eq : chainPoly1 K = monomialOfTuple K ![4, 1, 0, 0, 0] +
      monomialOfTuple K ![0, 4, 1, 0, 0] + monomialOfTuple K ![0, 0, 2, 1, 0] +
      monomialOfTuple K ![0, 0, 0, 4, 1] + monomialOfTuple K ![0, 0, 0, 0, 109] := by
    rw [chainPoly1_eq]; simp [monomialOfTuple_eq_prod, Fin.prod_univ_five]
  have hloop_eq : loopPoly1 K = monomialOfTuple K ![4, 1, 0, 0, 0] +
      monomialOfTuple K ![0, 4, 1, 0, 0] + monomialOfTuple K ![0, 0, 2, 1, 0] +
      monomialOfTuple K ![0, 0, 0, 4, 1] + monomialOfTuple K ![1, 0, 0, 0, 86] := by
    rw [loopPoly1_eq]; simp [monomialOfTuple_eq_prod, Fin.prod_univ_five]; ring
  have hchain : tupleCoeff (chainPoly1 K) ![1, 0, 0, 0, 86] = 0 := by
    rw [hchain_eq]; simp (disch := decide) [tupleCoeff_monomialOfTuple]
  have hloop : tupleCoeff (loopPoly1 K) ![1, 0, 0, 0, 86] = 1 := by
    rw [hloop_eq]; simp (disch := decide) [tupleCoeff_monomialOfTuple]
  have hchiral : tupleCoeff (∑ e ∈ loopChiralExponents ex1Exp weights109 109,
      C (φ e) * monomialOfTuple K e) ![1, 0, 0, 0, 86] = 0 := by
    rw [tupleCoeff_sum]; refine Finset.sum_eq_zero fun e he ↦ ?_
    have he4 : e 4 < 86 := by
      simpa [ex1Exp_apply] using
        ((mem_loopChiralExponents_iff isCalabiYauWeights_weights109.one_le).mp he).2 4
    have hne : e ≠ ![1, 0, 0, 0, 86] := fun h ↦ by have h4 := congrFun h 4; simp at h4; omega
    simp [tupleCoeff_monomialOfTuple, hne]
  have hW₂_coeff : tupleCoeff W₂ ![1, 0, 0, 0, 86] = 1 := by
    simp [W₂, hloop, hchiral]
  rw [tupleCoeff_sub, hchain, hW₂_coeff, zero_sub, neg_eq_zero] at hz
  exact one_ne_zero hz

/-- Literal 32-term printed polynomial $W_2(y)$ of `main.tex:640-658`, including the six unreduced
chiral terms and the degree-99 typo term $-\frac{1}{4} y_1 y_2^2 y_3 y_5$. -/
noncomputable def printedEx1W2 : MvPolynomial (Fin 5) ℂ :=
  ex1WitnessChiralPoly + C (-(3 : ℂ) / 2 * Complex.I) * monomialOfTuple ℂ ![0, 0, 1, 1, 41] +
    C ((15 : ℂ) / 4) * monomialOfTuple ℂ ![0, 0, 0, 3, 28] +
    C (-(3 : ℂ) / 4 * Complex.I) * monomialOfTuple ℂ ![0, 1, 1, 1, 24] +
    C ((15 : ℂ) / 4) * monomialOfTuple ℂ ![3, 1, 0, 0, 23] +
    C ((3 : ℂ) / 4 * Complex.I) * monomialOfTuple ℂ ![1, 0, 1, 1, 18] +
    C (-(1 : ℂ) / 4) * monomialOfTuple ℂ ![1, 2, 1, 0, 1] +
    C (2 : ℂ) * monomialOfTuple ℂ ![1, 1, 1, 1, 1]

private lemma tupleCoeff_mul_monomialOfTuple_eq_zero_of_lt {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 5) K) {e f : Fin 5 → ℕ} (hlt : ∃ j : Fin 5, e j < f j) :
    tupleCoeff (P * monomialOfTuple K f) e = 0 := by
  classical
  obtain ⟨j, hj⟩ := hlt; rw [tupleCoeff_def, coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hne : x.2 ≠ Finsupp.equivFunOnFinite.symm f := fun heq ↦ by
    have h1 := congrArg (fun g : Fin 5 →₀ ℕ ↦ g j) (Finset.mem_antidiagonal.mp hx)
    have h2 := congrArg (fun g : Fin 5 →₀ ℕ ↦ g j) heq
    simp only [Finsupp.coe_add, Pi.add_apply,
      Finsupp.equivFunOnFinite_symm_apply_apply] at h1 h2; omega
  rw [monomialOfTuple_def, coeff_monomial, ite_eq_right_iff.mpr
    (fun (h : Finsupp.equivFunOnFinite.symm f = x.2) ↦ absurd h.symm hne), mul_zero]

/-- Every element of `jacobianIdeal (loopPoly1 K)` has coefficient `0` at `![1, 2, 1, 0, 1]`. -/
theorem jacobianIdeal_loopPoly1_coeff_one_two_one_zero_one {K : Type*} [CommRing K]
    {F : MvPolynomial (Fin 5) K} (hF : F ∈ jacobianIdeal (loopPoly1 K)) :
    tupleCoeff F ![1, 2, 1, 0, 1] = 0 := by
  have hspan : jacobianIdeal (loopPoly1 K) = _ := RingTheory.jacobianIdeal_def _ _
  rw [hspan, Ideal.mem_span_range_iff_exists_fun] at hF
  obtain ⟨Q, rfl⟩ := hF; simp only [tupleCoeff_sum]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [pderiv_loopPoly1, ex1SVec_def, ex1FVec_def, ex1SExp_eq, ex1FExp_eq, smul_eq_C_mul, mul_add,
    ← mul_assoc, tupleCoeff_add, tupleCoeff_mul_monomialOfTuple_eq_zero_of_lt,
    tupleCoeff_mul_monomialOfTuple_eq_zero_of_lt, add_zero]
  · fin_cases r <;> first | exact ⟨4, by decide⟩ | exact ⟨0, by decide⟩ |
      exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
  · fin_cases r <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩

private lemma tupleCoeff_printedEx1W2_one_two_one_zero_one :
    tupleCoeff printedEx1W2 ![1, 2, 1, 0, 1] = -1 / 4 := by
  have hwit : tupleCoeff ex1WitnessChiralPoly ![1, 2, 1, 0, 1] = 0 :=
    tupleCoeff_eq_zero_of_weightedDegree_ne (w := weights109) (d := 109) (by
      rw [← ex1Reduction_ex1WitnessSol]
      exact isWeightedHomogeneous_ex1Reduction (isWeightedHomogeneous_resonanceAlgHom
        isCalabiYauWeights_weights109.one_le _ (isWeightedHomogeneous_chainPoly1 ℂ))) (by decide)
  have hne (e : Fin 5 → ℕ) (h : funToExp5 e ≠ (1, 2, 1, 0, 1)) :
      tupleCoeff (monomialOfTuple ℂ e) ![1, 2, 1, 0, 1] = 0 :=
    (tupleCoeff_monomialOfTuple ℂ e _).trans
      (ite_eq_right_iff.mpr fun heq ↦ False.elim (h (congrArg funToExp5 heq)))
  have h6 : tupleCoeff (monomialOfTuple ℂ ![1, 2, 1, 0, 1]) ![1, 2, 1, 0, 1] = 1 := by
    simp [tupleCoeff_monomialOfTuple]
  simp (disch := decide) only [printedEx1W2, tupleCoeff_add, tupleCoeff_C_mul, hwit, h6, hne]
  ring

/-- **Section 5 Erratum 3 (non-homogeneity, `main.tex:657`)**: the printed `W_2(y)` at
`main.tex:640-658` contains $-\frac{1}{4} y_1 y_2^2 y_3 y_5$ of weighted degree $99 \neq 109$. -/
theorem erratum_ex1_printedW2_not_weightedHomogeneous :
    ¬ printedEx1W2.IsWeightedHomogeneous weights109 109 := fun hhom ↦ by
  have hz := tupleCoeff_eq_zero_of_weightedDegree_ne hhom
    (show weightedDegree weights109 ![1, 2, 1, 0, 1] ≠ 109 by decide)
  rw [tupleCoeff_printedEx1W2_one_two_one_zero_one] at hz; norm_num at hz

/-- **Section 5 Erratum 3 (Key equation disproof, `main.tex:640-658`)**: for EVERY resonance
parameter table `a : Fin 5 → (Fin 5 → ℕ) → ℂ`, `printedEx1W2` fails `SatisfiesWeakKeyEquation`. -/
theorem erratum_ex1_printedW2_not_weakKeyEquation (a : Fin 5 → (Fin 5 → ℕ) → ℂ) :
    ¬ SatisfiesWeakKeyEquation weights109 a (chainPoly1 ℂ) (loopPoly1 ℂ) printedEx1W2 := by
  intro hweak; rw [satisfiesWeakKeyEquation_iff] at hweak
  have hj := jacobianIdeal_loopPoly1_coeff_one_two_one_zero_one hweak
  have ha : tupleCoeff (resonanceAlgHom weights109 a (chainPoly1 ℂ)) ![1, 2, 1, 0, 1] = 0 :=
    tupleCoeff_eq_zero_of_weightedDegree_ne (isWeightedHomogeneous_resonanceAlgHom
      isCalabiYauWeights_weights109.one_le a (isWeightedHomogeneous_chainPoly1 ℂ)) (by decide)
  rw [tupleCoeff_sub, ha, tupleCoeff_printedEx1W2_one_two_one_zero_one] at hj; norm_num at hj

end ComplexWitnessAndErratum

end Papers.arxiv_2306_06667
