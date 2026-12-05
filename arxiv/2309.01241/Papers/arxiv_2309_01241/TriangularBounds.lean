module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriy Oliynyk, Veronika Prokhorchuk, "On a
   finite state representation of $GL(n,\mathbb{Z})$", arXiv:2309.01241 (v1),
   https://arxiv.org/abs/2309.01241. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2309_01241.ElementaryStateCounts

/-!
# Triangular Matrix State-Count Bounds and Counterexample

This module formalizes Corollary 1 of Section 3 of Andriy Oliynyk and Veronika Prokhorchuk, *On a
finite state representation of $GL(n,\mathbb{Z})$* (`arXiv:2309.01241`, `arXiv:2309.01241v1`),
together with its genuine-carrier counterexample and sharp repaired bounds under standard Lean
axioms:

1. **Counterexample to the unqualified triangular bound in $\mathrm{SL}(n,\mathbb{Z})$
   (`negOneSL2`, `stateCount_phiGL_negOneSL2`, `counterexample_corollary_triangular_neg_one`)**:
   $A = -I_2 \in \mathrm{SL}(2,\mathbb{Z})$ is simultaneously upper and lower triangular with
   $\prod_{i \ne j}(1 + |a_{ij}|) = 1$, yet $|Q(\varphi_2(-I_2))| = 4 > 1$.
2. **Sharp unitriangular and general triangular state-count bounds
   (`stateCount_phiGL_le_of_isUnitriangular`, `stateCount_phiSL_le_of_isUnitriangular`,
   `stateCount_phiGL_le_of_isTriangular`, `stateCount_phiSL_le_of_isTriangular`)**:
   Every upper or lower unitriangular matrix ($a_{ii} = 1$) satisfies
   $|Q(\varphi_n(A))| \le \prod_{i \ne j}(1 + |a_{ij}|)$, and every upper or lower triangular
   matrix in $\mathrm{GL}(n,\mathbb{Z})$ or $\mathrm{SL}(n,\mathbb{Z})$ satisfies the tight bound
   $|Q(\varphi_n(A))| \le 2^{|\{i : a_{ii} = -1\}|} \prod_{i \ne j}(1 + |a_{ij}|)$.

## Main declarations

- `Papers.arxiv_2309_01241.negOneSL2`, `Papers.arxiv_2309_01241.stateCount_phiGL_negOneSL2`,
  `Papers.arxiv_2309_01241.counterexample_corollary_triangular_neg_one`
- `Papers.arxiv_2309_01241.stateCount_phiGL_le_of_isUnitriangular`,
  `Papers.arxiv_2309_01241.stateCount_phiSL_le_of_isUnitriangular`,
  `Papers.arxiv_2309_01241.stateCount_phiGL_le_of_isTriangular`,
  `Papers.arxiv_2309_01241.stateCount_phiSL_le_of_isTriangular`

## Source correspondence & errata

- `references.tex` (`arXiv:2309.01241v1`), Section 3, Corollary 1
  (lines 273–284).
- See `README.md#formalization-notes` for Corollary 1 ($-I_2 \in \mathrm{SL}(2,\mathbb{Z})$ has $4$
  states vs. $1$).
-/

public section

namespace Papers.arxiv_2309_01241

open TreeAut TreeAut.BrunnerSidki

/-! ### 1. Counterexample to Unqualified Triangular Bound in $\mathrm{SL}(2,\mathbb{Z})$ -/

section TriangularCounterexample

/-- The negative identity matrix $-I_2 \in \mathrm{SL}(2,\mathbb{Z})$, which is simultaneously
upper and lower triangular with all off-diagonal entries zero. -/
def negOneSL2 : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨-1, by decide⟩

/-- Underlying $2 \times 2$ integer matrix of `negOneSL2` is `-1`. -/
@[simp, grind =]
theorem coe_negOneSL2 : (negOneSL2 : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by rfl

private def negOneMealy : TreeAut.MealyAutomaton (Bool × Bool) (Fin 2 → Fin 2) where
  output p := (if p.1 then coordFlipBit (0 : Fin 2) else 1) *
    (if p.2 then coordFlipBit (1 : Fin 2) else 1)
  step p x := (p.1 || decide (x 0 = 1), p.2 || decide (x 1 = 1))

private theorem negOneMealy_toTreeAut (p : Bool × Bool) :
    negOneMealy.toTreeAut p =
      affine2AdicAut (Matrix.SpecialLinearGroup.toGL negOneSL2)
        (fun k : Fin 2 ↦ if (if k = 0 then p.1 else p.2) then -1 else 0) := by
  let g : Bool × Bool → TreeAut (Fin 2 → Fin 2) := fun q ↦
    affine2AdicAut (Matrix.SpecialLinearGroup.toGL negOneSL2)
      (fun k : Fin 2 ↦ if (if k = 0 then q.1 else q.2) then -1 else 0)
  refine (negOneMealy.eq_toTreeAut_of_wreathMk (g := g) (fun ⟨q1, q2⟩ ↦ ?_) p).symm
  let cVec : Fin 2 → ℤ := fun a ↦ if (if a = 0 then q1 else q2) then -1 else 0
  have hs (x : Fin 2 → Fin 2) (k : Fin 2) :
      (Matrix.vecMul (fun a ↦ ((x a : Fin 2) : ℤ))
        (Matrix.SpecialLinearGroup.toGL negOneSL2 : Matrix (Fin 2) (Fin 2) ℤ) + cVec) k =
        -((x k : Fin 2) : ℤ) - (if (if k = 0 then q1 else q2) then 1 else 0) := by
    have hcoe : (Matrix.SpecialLinearGroup.toGL negOneSL2 : Matrix (Fin 2) (Fin 2) ℤ) = -1 := rfl
    rw [Pi.add_apply, hcoe, Matrix.vecMul_neg, Matrix.vecMul_one]
    fin_cases k <;> cases q1 <;> cases q2 <;> simp [cVec, sub_eq_add_neg]
  have hbit : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  change g (q1, q2) = _; rw [← wreathMk_firstLevelPerm_restrictLetter (g (q1, q2))]
  refine congrArg₂ wreathMk ?_ (funext fun x ↦ ?_)
  · ext x k; dsimp [g]; rw [firstLevelPerm_affine2AdicAut, hs x k]
    refine Int.natCast_inj.mp ?_; rw [modTwoFin_val]; dsimp [negOneMealy]
    fin_cases k <;> rcases hbit (x 0) with hx0 | hx0 <;> rcases hbit (x 1) with hx1 | hx1 <;>
      cases q1 <;> cases q2 <;> simp [hx0, hx1]
  · dsimp [g]; rw [restrictLetter_affine2AdicAut]
    refine congrArg (affine2AdicAut (Matrix.SpecialLinearGroup.toGL negOneSL2)) (funext fun k ↦ ?_)
    rw [carryStep_def]; dsimp only [negOneMealy]; rw [hs x k]
    fin_cases k <;> rcases hbit (x 0) with hx0 | hx0 <;> rcases hbit (x 1) with hx1 | hx1 <;>
      cases q1 <;> cases q2 <;> simp [hx0, hx1]

/-- Exact state count of $\varphi_2(-I_2)$ for `negOneSL2 : SL(2, ℤ)` is `4`. -/
@[grind =]
theorem stateCount_phiGL_negOneSL2 :
    (phiGL 2 (Matrix.SpecialLinearGroup.toGL negOneSL2)).unop.stateCount = 4 := by
  have hfalse : negOneMealy.toTreeAut (false, false) =
      (phiGL 2 (Matrix.SpecialLinearGroup.toGL negOneSL2)).unop := by
    rw [negOneMealy_toTreeAut, unop_phiGL]; congr 1; funext k; simp
  rw [← hfalse]
  have hinj : Function.Injective negOneMealy.toTreeAut := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrArg (fun u : TreeAut (Fin 2 → Fin 2) ↦ u.firstLevelPerm 0 0) h
    have h1 := congrArg (fun u : TreeAut (Fin 2 → Fin 2) ↦ u.firstLevelPerm 0 1) h
    dsimp [negOneMealy] at h0 h1
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp [Equiv.Perm.mul_apply] at h0 h1 ⊢
  have hreach : ∀ s : Bool × Bool,
      ∃ v : List (Fin 2 → Fin 2), negOneMealy.stepWord (false, false) v = s := by
    rintro ⟨_ | _, _ | _⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[Pi.single 1 1], by decide⟩
    · exact ⟨[Pi.single 0 1], by decide⟩
    · exact ⟨[fun _ ↦ 1], by decide⟩
  rw [negOneMealy.stateCount_toTreeAut_eq_of_injective_of_reachable (false, false) hinj hreach,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

/-- Genuine-carrier counterexample to the unqualified triangular bound on
$\mathrm{SL}(n,\mathbb{Z})$: `negOneSL2` ($-I_2 \in \mathrm{SL}(2,\mathbb{Z})$) is both upper and
lower triangular with $\prod_{i \ne j}(1 + |a_{ij}|) = 1$, yet $|Q(\varphi_2(-I_2))| = 4$. -/
theorem counterexample_corollary_triangular_neg_one :
    ((∀ i j : Fin 2, j < i → negOneSL2.1 i j = 0) ∧
      (∀ i j : Fin 2, i < j → negOneSL2.1 i j = 0)) ∧
    (∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
      (1 + (negOneSL2.1 i j).natAbs)) = 1 ∧
    (phiGL 2 (Matrix.SpecialLinearGroup.toGL negOneSL2)).unop.stateCount = 4 ∧
    ¬ ((phiGL 2 (Matrix.SpecialLinearGroup.toGL negOneSL2)).unop.stateCount ≤
      ∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j),
        (1 + (negOneSL2.1 i j).natAbs)) := by
  refine ⟨?_, by decide, stateCount_phiGL_negOneSL2, ?_⟩
  · constructor <;> intro i j hij <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · rw [stateCount_phiGL_negOneSL2]; decide

end TriangularCounterexample

/-! ### 2. Sharp Unitriangular and General Triangular State-Count Upper Bounds -/

section TriangularBounds

private def rowTransvListAux {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    List (Fin n) → List (Matrix.GeneralLinearGroup (Fin n) ℤ)
  | [] => []
  | j :: js => if hij : i < j then elemTransv hij.ne (U i j) :: rowTransvListAux U i js
      else rowTransvListAux U i js

private theorem rowTransvListAux_prod_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (i : Fin n)
    (js : List (Fin n)) (hnodup : js.Nodup) (a b : Fin n) :
    ((rowTransvListAux U i js).prod : Matrix (Fin n) (Fin n) ℤ) a b =
      if a = b then 1 else if a = i ∧ b ∈ js ∧ i < b then U i b else 0 := by
  induction js generalizing a b with
  | nil => simp [rowTransvListAux, Matrix.one_apply]
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup; by_cases hij : i < j
    · simp only [rowTransvListAux, hij, ↓reduceDIte, List.prod_cons, Units.val_mul,
        elemTransv_def, TauCeti.coe_transvectionUnit]
      by_cases hai : a = i
      · subst hai
        have hj_false : ¬ (j = a ∧ b ∈ js ∧ a < b) := fun h ↦ hij.ne' h.1
        rw [Matrix.transvection_mul_apply_same, ih hnodup.2 a b, ih hnodup.2 j b]
        simp only [hj_false, ↓reduceIte]
        by_cases hbj : b = j
        · subst hbj; simp [hij, hij.ne, hnodup.1]
        · by_cases hab : a = b <;> [(subst hab; simp [Ne.symm hbj]); simp [hab, hbj, Ne.symm hbj]]
      · simp [hai, ih hnodup.2 a b]
    · simp only [rowTransvListAux, hij, ↓reduceDIte, ih hnodup.2 a b]
      by_cases hab : a = b <;> [simp [hab]; simp only [hab, ↓reduceIte, List.mem_cons]]
      by_cases hbj : b = j <;> [(subst hbj; simp [hij]); simp [hbj]]

private def prefixUpper {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun a b ↦ if k ≤ a.1 then U a b else if a = b then 1 else 0

private theorem prefixUpper_step {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hdiag : ∀ i : Fin n, U i i = 1) (htri : U.IsUpperTriangular)
    {k : ℕ} (hk : k < n) (a b : Fin n) :
    (prefixUpper U (k + 1) *
      ((rowTransvListAux U ⟨k, hk⟩ (List.finRange n)).prod : Matrix (Fin n) (Fin n) ℤ)) a b =
      prefixUpper U k a b := by
  set i : Fin n := ⟨k, hk⟩; rw [Matrix.mul_apply]
  have hrow (l : Fin n) :
      ((rowTransvListAux U i (List.finRange n)).prod : Matrix (Fin n) (Fin n) ℤ) l b =
        if l = b then 1 else if l = i ∧ i < b then U i b else 0 := by
    rw [rowTransvListAux_prod_apply U i _ (List.nodup_finRange n) l b]; simp [List.mem_finRange]
  have hterm (l : Fin n) : prefixUpper U (k + 1) a l *
      ((rowTransvListAux U i (List.finRange n)).prod : Matrix (Fin n) (Fin n) ℤ) l b =
      (if l = b then prefixUpper U (k + 1) a l else 0) +
        if l = i ∧ i < b then prefixUpper U (k + 1) a l * U i b else 0 := by
    rw [hrow]
    by_cases hlb : l = b
    · subst hlb; simp [show ¬ (l = i ∧ i < l) from fun h ↦ absurd h.1 h.2.ne']
    · simp [hlb]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib]
  have hs1 : ∑ l : Fin n, (if l = b then prefixUpper U (k + 1) a l else 0) =
      prefixUpper U (k + 1) a b := by
    rw [Finset.sum_eq_single b (fun _ _ hlb ↦ by simp [hlb])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hai : prefixUpper U (k + 1) a i = if a = i then 1 else 0 := by
    simp only [prefixUpper]; by_cases hka : k + 1 ≤ a.1
    · have hne : a ≠ i := fun h ↦ by subst h; simp [i] at hka
      simp only [hka, ↓reduceIte, hne]; exact htri (by simpa [Fin.lt_def, i] using hka)
    · simp [hka]
  have hs2 : ∑ l : Fin n, (if l = i ∧ i < b then prefixUpper U (k + 1) a l * U i b else 0) =
      if a = i ∧ i < b then U i b else 0 := by
    rw [Finset.sum_eq_single i (fun _ _ hli ↦ by simp [hli])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases ha : a = i
    · rw [ha] at hai ⊢; by_cases hib : i < b <;> simp [hib, hai]
    · by_cases hib : i < b <;> simp [ha, hib, hai]
  rw [hs1, hs2]; simp only [prefixUpper]
  rcases lt_trichotomy a.1 k with ha_lt | ha_eq | ha_gt
  · have ha_ne : a ≠ i := fun h ↦ by subst h; simp [i] at ha_lt
    simp [show ¬ (k ≤ a.1) by omega, show ¬ (k + 1 ≤ a.1) by omega, ha_ne]
  · have ha_eq' : a = i := Fin.ext ha_eq; subst ha_eq'
    simp only [show i.1 = k from rfl, le_refl, ↓reduceIte, add_le_iff_nonpos_right,
      nonpos_iff_eq_zero, one_ne_zero, true_and]
    rcases lt_trichotomy i b with hib | rfl | hbi
    · simp [hib, hib.ne]
    · simp [hdiag]
    · simp only [hbi.ne', hbi.not_gt, ↓reduceIte]; exact (htri hbi).symm
  · have ha_ne : a ≠ i := fun h ↦ by subst h; simp [i] at ha_gt
    simp [show k ≤ a.1 by omega, show k + 1 ≤ a.1 by omega, ha_ne]

private def upperRowProd {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    ℕ → List (Matrix.GeneralLinearGroup (Fin n) ℤ)
  | 0 => []
  | r + 1 => if hr : r < n then
      upperRowProd U r ++ rowTransvListAux U ⟨n - (r + 1), by omega⟩ (List.finRange n)
    else upperRowProd U r

private theorem upperRowProd_spec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (hdiag : ∀ i : Fin n, U i i = 1) (htri : U.IsUpperTriangular) (r : ℕ) (hr : r ≤ n) :
    ((upperRowProd U r).prod : Matrix (Fin n) (Fin n) ℤ) = prefixUpper U (n - r) := by
  induction r with
  | zero => ext a b; simp [upperRowProd, prefixUpper, Matrix.one_apply, Nat.not_le.mpr a.2]
  | succ r ih =>
    have hr' : r < n := hr
    simp only [upperRowProd, hr', ↓reduceDIte, List.prod_append, Units.val_mul,
      ih (Nat.le_of_lt hr')]
    ext a b; rw [show n - r = (n - (r + 1)) + 1 by omega]
    exact prefixUpper_step U hdiag htri (k := n - (r + 1)) (by omega) a b

private theorem prod_rowTransvListAux_stateCount {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (js : List (Fin n)) :
    ((rowTransvListAux U i js).map fun G ↦ (phiGL n G).unop.stateCount).prod =
      ((js.filter (fun j ↦ decide (i < j))).map fun j ↦ 1 + (U i j).natAbs).prod := by
  induction js with
  | nil => simp [rowTransvListAux]
  | cons j js ih =>
    by_cases hij : i < j
    · rw [rowTransvListAux, dite_eq_left hij, List.filter_cons_of_pos (by simpa using hij),
        List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        stateCount_phiGL_elemTransv, ih, Nat.add_comm 1]
    · rw [rowTransvListAux, dite_eq_right hij, List.filter_cons_of_neg (by simpa using hij), ih]

private theorem prod_upperRowProd_stateCount {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    ((upperRowProd U n).map fun G ↦ (phiGL n G).unop.stateCount).prod =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), (1 + (U i j).natAbs) := by
  suffices key : ∀ r ≤ n,
      ((upperRowProd U r).map fun G ↦ (phiGL n G).unop.stateCount).prod =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.1),
          ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), (1 + (U i j).natAbs) by
    simpa [Nat.zero_le] using key n le_rfl
  intro r hr; induction r with
  | zero =>
    simp [upperRowProd, show Finset.univ.filter (fun i : Fin n ↦ n ≤ i.1) = ∅ from by
      ext i; simp [Nat.not_le.mpr i.2]]
  | succ r ih =>
    have hr' : r < n := hr
    have hrow (i : Fin n) :
        ((rowTransvListAux U i (List.finRange n)).map fun G ↦ (phiGL n G).unop.stateCount).prod =
          ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), (1 + (U i j).natAbs) := by
      rw [prod_rowTransvListAux_stateCount, ← show
          ((List.finRange n).filter (fun j ↦ decide (i < j))).toFinset =
            Finset.univ.filter (fun j ↦ i < j) from by ext j; simp,
        List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
    simp only [upperRowProd, hr', ↓reduceDIte, List.map_append, List.prod_append,
      ih (Nat.le_of_lt hr'), hrow]
    rw [show Finset.univ.filter (fun i : Fin n ↦ n - (r + 1) ≤ i.1) =
        insert ⟨n - (r + 1), by omega⟩ (Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.1)) from by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega,
      Finset.prod_insert (show (⟨n - (r + 1), by omega⟩ : Fin n) ∉
        Finset.univ.filter (fun i : Fin n ↦ n - r ≤ i.1) from by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega), mul_comm]

private def transposeGL {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    Matrix.GeneralLinearGroup (Fin n) ℤ where
  val := A.1.transpose
  inv := (A⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℤ).1.transpose
  val_inv := by rw [← Matrix.transpose_mul, A.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, A.mul_inv, Matrix.transpose_one]

private theorem transposeGL_elemTransv {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    transposeGL (elemTransv hij c) = elemTransv hij.symm c := by
  apply Units.ext; change (elemTransv hij c : Matrix (Fin n) (Fin n) ℤ).transpose = _
  rw [elemTransv_def, elemTransv_def, TauCeti.coe_transvectionUnit, TauCeti.coe_transvectionUnit,
    Matrix.transpose_transvection]

private theorem upperRowProd_mem_elemTransv {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (r : ℕ)
    {G : Matrix.GeneralLinearGroup (Fin n) ℤ} (hG : G ∈ upperRowProd U r) :
    ∃ (i j : Fin n) (hij : i ≠ j) (c : ℤ), G = elemTransv hij c := by
  have haux (i : Fin n) (js : List (Fin n)) (h : G ∈ rowTransvListAux U i js) :
      ∃ (a b : Fin n) (hab : a ≠ b) (c : ℤ), G = elemTransv hab c := by
    induction js with
    | nil => simp [rowTransvListAux] at h
    | cons j js ih =>
      rw [rowTransvListAux] at h; split_ifs at h with hij
      · rcases List.mem_cons.mp h with rfl | h' <;> [exact ⟨i, j, hij.ne, U i j, rfl⟩; exact ih h']
      · exact ih h
  induction r with
  | zero => simp [upperRowProd] at hG
  | succ r ih =>
    rw [upperRowProd] at hG; split_ifs at hG with hk
    · rcases List.mem_append.mp hG with h1 | h2 <;> [exact ih h1; exact haux _ _ h2]
    · exact ih hG

private theorem prod_filter_ne_split {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), f j =
      (∏ j ∈ Finset.univ.filter (fun j ↦ i < j), f j) *
        (∏ j ∈ Finset.univ.filter (fun j ↦ j < i), f j) := by
  rw [show Finset.univ.filter (fun j : Fin n ↦ i ≠ j) = Finset.univ.filter (fun j : Fin n ↦ i < j)
      ∪ Finset.univ.filter (fun j : Fin n ↦ j < i) from by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ne_iff_lt_or_gt,
    Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]

private theorem stateCount_phiGL_le_of_isUpperUnitriangular {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hdiag : ∀ i : Fin n, A.1 i i = 1) (htri : A.1.IsUpperTriangular) :
    (phiGL n A).unop.stateCount ≤
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), (1 + (A.1 i j).natAbs) := by
  have hprod : (upperRowProd A.1 n).prod = A := by
    apply Units.ext; rw [upperRowProd_spec A.1 hdiag htri n le_rfl]; ext a b; simp [prefixUpper]
  have hle := stateCount_phiGL_listProd_le n (upperRowProd A.1 n)
  rw [hprod, prod_upperRowProd_stateCount] at hle
  refine hle.trans_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
  have hone : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), (1 + (A.1 i j).natAbs) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [htri (Finset.mem_filter.mp hj).2]
  rw [prod_filter_ne_split (fun j ↦ 1 + (A.1 i j).natAbs) i, hone, mul_one]

private theorem stateCount_phiGL_le_of_isLowerUnitriangular {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (hdiag : ∀ i : Fin n, A.1 i i = 1) (htri : A.1.IsLowerTriangular) :
    (phiGL n A).unop.stateCount ≤
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), (1 + (A.1 i j).natAbs) := by
  let U := transposeGL A
  have hUprod : (upperRowProd U.1 n).prod = U := by
    apply Units.ext; rw [upperRowProd_spec U.1 hdiag (fun i j hji ↦ htri hji) n le_rfl]
    ext a b; simp [prefixUpper]
  have hrev (L : List (Matrix.GeneralLinearGroup (Fin n) ℤ)) :
      transposeGL L.prod = (L.reverse.map transposeGL).prod := by
    induction L with
    | nil => exact Units.ext Matrix.transpose_one
    | cons G L ih =>
      rw [List.prod_cons, show transposeGL (G * L.prod) = transposeGL L.prod * transposeGL G from
        Units.ext (Matrix.transpose_mul G.1 L.prod.1), ih, List.reverse_cons, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
  have hA : A = ((upperRowProd U.1 n).reverse.map transposeGL).prod := by
    rw [← (show transposeGL U = A from Units.ext (Matrix.transpose_transpose A.1))]
    exact (congrArg transposeGL hUprod).symm.trans (hrev _)
  have hle := stateCount_phiGL_listProd_le n ((upperRowProd U.1 n).reverse.map transposeGL)
  rw [← hA] at hle
  simp only [List.map_map, List.map_reverse, List.prod_reverse, Function.comp_def] at hle
  have hstate_eq : ∀ G ∈ upperRowProd U.1 n,
      (phiGL n (transposeGL G)).unop.stateCount = (phiGL n G).unop.stateCount := by
    intro G hG; obtain ⟨i, j, hij, c, rfl⟩ := upperRowProd_mem_elemTransv U.1 n hG
    rw [transposeGL_elemTransv, stateCount_phiGL_elemTransv, stateCount_phiGL_elemTransv]
  rw [congrArg List.prod (List.map_congr_left hstate_eq), prod_upperRowProd_stateCount] at hle
  refine hle.trans_eq ?_
  rw [show (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i < j), (1 + (U.1 i j).natAbs)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ j < i), (1 + (A.1 i j).natAbs) from by
        simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]; rfl]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hone : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (1 + (A.1 i j).natAbs) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [htri (Finset.mem_filter.mp hj).2]
  rw [prod_filter_ne_split (fun j ↦ 1 + (A.1 i j).natAbs) i, hone, one_mul]

/-- Sharp unitriangular state-count upper bound in `GL (Fin n) ℤ`: for any upper or lower
unitriangular matrix `A`, $|Q(\varphi_n(A))| \le \prod_{i \ne j}(1 + |a_{ij}|)$. -/
theorem stateCount_phiGL_le_of_isUnitriangular {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (hdiag : ∀ i : Fin n, A.1 i i = 1)
    (htri : A.1.IsUpperTriangular ∨ A.1.IsLowerTriangular) :
    (phiGL n A).unop.stateCount ≤
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), (1 + (A.1 i j).natAbs) :=
  htri.elim (stateCount_phiGL_le_of_isUpperUnitriangular A hdiag)
    (stateCount_phiGL_le_of_isLowerUnitriangular A hdiag)

/-- Sharp unitriangular state-count upper bound in `SL (Fin n) ℤ`: for any upper or lower
unitriangular matrix `A ∈ SL (Fin n) ℤ`, $|Q(\varphi_n(A))| \le \prod_{i \ne j}(1 + |a_{ij}|)$. -/
theorem stateCount_phiSL_le_of_isUnitriangular {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n) ℤ) (hdiag : ∀ i : Fin n, A.1 i i = 1)
    (htri : A.1.IsUpperTriangular ∨ A.1.IsLowerTriangular) :
    (phiGL n (Matrix.SpecialLinearGroup.toGL A)).unop.stateCount ≤
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), (1 + (A.1 i j).natAbs) :=
  stateCount_phiGL_le_of_isUnitriangular (Matrix.SpecialLinearGroup.toGL A) hdiag htri

private theorem diag_eq_one_or_neg_one_of_isTriangular {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (htri : A.1.IsUpperTriangular ∨ A.1.IsLowerTriangular) (i : Fin n) :
    A.1 i i = 1 ∨ A.1 i i = -1 := by
  have hdet : A.1.det = ∏ j : Fin n, A.1 j j :=
    htri.elim Matrix.det_of_isUpperTriangular (Matrix.det_of_isLowerTriangular A.1)
  have hunit_det : IsUnit A.1.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  have hdvd : A.1 i i ∣ A.1.det := hdet ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact Int.isUnit_iff.mp (isUnit_of_dvd_unit hdvd hunit_det)

private theorem prod_map_elemSignFlip {n : ℕ} (is : List (Fin n)) (hnodup : is.Nodup) :
    (is.map elemSignFlip).prod =
      TauCeti.diagGL (fun k : Fin n ↦ if k ∈ is then (-1 : ℤˣ) else 1) := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.map_cons, List.prod_cons, ih hnodup.2, elemSignFlip_def, ← map_mul]
    congr 1; funext k; by_cases hki : k = i <;> [(subst hki; simp [hnodup.1]); simp [hki]]

private theorem stateCount_prod_map_elemSignFlip_le {n : ℕ} (is : List (Fin n)) :
    (phiGL n (is.map elemSignFlip).prod).unop.stateCount ≤ 2 ^ is.length := by
  refine (stateCount_phiGL_listProd_le n (is.map elemSignFlip)).trans_eq ?_
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, stateCount_phiGL_elemSignFlip_eq_two,
      List.length_cons, pow_succ', ih]

/-- Sharp general triangular state-count upper bound in `GL (Fin n) ℤ`: for any upper or lower
triangular matrix `A ∈ GL (Fin n) ℤ`,
$|Q(\varphi_n(A))| \le 2^{|\{i : a_{ii} = -1\}|} \prod_{i \ne j}(1 + |a_{ij}|)$. -/
theorem stateCount_phiGL_le_of_isTriangular {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (htri : A.1.IsUpperTriangular ∨ A.1.IsLowerTriangular) :
    (phiGL n A).unop.stateCount ≤
      2 ^ (Finset.univ.filter (fun i : Fin n ↦ A.1 i i = -1)).card *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), (1 + (A.1 i j).natAbs) := by
  let is : List (Fin n) := (List.finRange n).filter (fun i ↦ decide (A.1 i i = -1))
  have hnodup : is.Nodup := (List.nodup_finRange n).filter _
  let d : Fin n → ℤˣ := fun i ↦ if A.1 i i = -1 then -1 else 1
  let D : Matrix.GeneralLinearGroup (Fin n) ℤ := (is.map elemSignFlip).prod
  have hD_eq : D = TauCeti.diagGL d := by
    dsimp only [D]; rw [prod_map_elemSignFlip is hnodup]; congr 1; funext k; simp [is, d]
  have hD_sq : D * D = 1 := by
    rw [hD_eq, ← map_mul]; convert map_one TauCeti.diagGL
    ext k; by_cases hk : A.1 k k = -1 <;> simp [d, hk]
  let U : Matrix.GeneralLinearGroup (Fin n) ℤ := D * A
  have hA_eq : A = D * U := by dsimp [U]; rw [← mul_assoc, hD_sq, one_mul]
  have hU_apply (i j : Fin n) : U.1 i j = (d i : ℤ) * A.1 i j := by
    change ((D : Matrix (Fin n) (Fin n) ℤ) * A.1) i j = _
    rw [hD_eq, TauCeti.diagGL_coe, Matrix.diagonal_mul]
  have hU_diag (i : Fin n) : U.1 i i = 1 := by
    rw [hU_apply]
    rcases diag_eq_one_or_neg_one_of_isTriangular A htri i with hi | hi <;> simp [d, hi]
  have hU_tri : U.1.IsUpperTriangular ∨ U.1.IsLowerTriangular :=
    htri.imp (fun hup i j hij ↦ by rw [hU_apply, hup hij, mul_zero])
      (fun hlow i j hij ↦ by rw [hU_apply, hlow hij, mul_zero])
  have hU_abs (i j : Fin n) : (U.1 i j).natAbs = (A.1 i j).natAbs := by
    rw [hU_apply]; by_cases hi : A.1 i i = -1 <;> simp [d, hi]
  have hD_le : (phiGL n D).unop.stateCount ≤
      2 ^ (Finset.univ.filter (fun i : Fin n ↦ A.1 i i = -1)).card := by
    have his_len : is.length = (Finset.univ.filter (fun i : Fin n ↦ A.1 i i = -1)).card := by
      rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext i; simp [is]
    rw [← his_len]; exact stateCount_prod_map_elemSignFlip_le is
  have hU_le : (phiGL n U).unop.stateCount ≤
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), (1 + (A.1 i j).natAbs) := by
    refine (stateCount_phiGL_le_of_isUnitriangular U hU_diag hU_tri).trans_eq ?_
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by rw [hU_abs]
  conv_lhs => rw [hA_eq]
  rw [map_mul, MulOpposite.unop_mul]
  calc ((phiGL n U).unop * (phiGL n D).unop).stateCount
      ≤ (phiGL n U).unop.stateCount * (phiGL n D).unop.stateCount :=
        TreeAut.stateCount_mul_le (isFiniteState_phiGL n U) (isFiniteState_phiGL n D)
    _ = (phiGL n D).unop.stateCount * (phiGL n U).unop.stateCount := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul hD_le hU_le

/-- Sharp general triangular state-count upper bound in `SL (Fin n) ℤ`: for any upper or lower
triangular matrix `A ∈ SL (Fin n) ℤ`,
$|Q(\varphi_n(A))| \le 2^{|\{i : a_{ii} = -1\}|} \prod_{i \ne j}(1 + |a_{ij}|)$. -/
theorem stateCount_phiSL_le_of_isTriangular {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n) ℤ)
    (htri : A.1.IsUpperTriangular ∨ A.1.IsLowerTriangular) :
    (phiGL n (Matrix.SpecialLinearGroup.toGL A)).unop.stateCount ≤
      2 ^ (Finset.univ.filter (fun i : Fin n ↦ A.1 i i = -1)).card *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j ↦ i ≠ j), (1 + (A.1 i j).natAbs) :=
  stateCount_phiGL_le_of_isTriangular (Matrix.SpecialLinearGroup.toGL A) htri

end TriangularBounds

end Papers.arxiv_2309_01241
