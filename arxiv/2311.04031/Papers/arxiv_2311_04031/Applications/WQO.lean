module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Complexity.LIASat
public import Papers.arxiv_2311_04031.Ramsey.MixedMainPolyTime
public import Papers.arxiv_2311_04031.Ramsey.PresburgerMainPolyTime
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Deciding Well-Quasi-Orderings Defined by Quantifier-Free Presburger Formulas

This module formalizes the WQO decision problem from Section 7 (`main.tex:1979-2025`): deciding
whether a binary relation on `ℤ^k` specified by a quantifier-free Presburger formula is a
well-quasi-ordering (WQO) is `coNP`-complete.

## Main definitions

* `Papers.arxiv_2311_04031.IsWQO`: reflexive, transitive relation with no infinite bad sequence.
* `Papers.arxiv_2311_04031.QFBinLinFormula`: quantifier-free binary linear formula over `ℤ^k`.
* `Papers.arxiv_2311_04031.QFPresburgerWQO`: language of quantifier-free Presburger formulas
  defining a WQO on `ℤ^k`.

## Main results

* `Papers.arxiv_2311_04031.not_isWQO_iff`: characterization of WQO violations via reflexivity,
  transitivity, and an infinite clique for `¬R`.
* `Papers.arxiv_2311_04031.qfPresburgerWQO_coNPComplete`: `coNP`-completeness of
  `QFPresburgerWQO` (`main.tex:1995-2025`).
-/

public section

namespace Papers.arxiv_2311_04031

open Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Part 1: Well-Quasi-Ordering Definition and Ramsey Characterization -/

/-- A binary relation `R` on `α` is a well-quasi-ordering (WQO) iff it is reflexive, transitive,
and every infinite sequence `f : ℕ → α` has `i < j` with `R (f i) (f j)` (`main.tex:1997`). -/
@[expose] def IsWQO {α : Type*} (R : α → α → Prop) : Prop :=
  (∀ x, R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
    ∀ f : ℕ → α, ∃ i j : ℕ, i < j ∧ R (f i) (f j)

/-- A relation `R` fails to be a WQO iff it fails reflexivity, fails transitivity, or its negation
`¬R` contains an infinite directed clique (`main.tex:1997-1998`). -/
theorem not_isWQO_iff {α : Type*} (R : α → α → Prop) :
    ¬IsWQO R ↔ (∃ x, ¬R x x) ∨ (∃ x y z, R x y ∧ R y z ∧ ¬R x z) ∨
      HasInfiniteClique (fun x y => ¬R x y) := by
  classical
  constructor
  · intro hnot
    by_cases hrefl : ∀ x, R x x
    · by_cases htrans : ∀ x y z, R x y → R y z → R x z
      · right; right
        have hbad : ∃ f : ℕ → α, ∀ i j : ℕ, i < j → ¬R (f i) (f j) := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hrefl, htrans, hall⟩
        obtain ⟨f, hf⟩ := hbad
        refine ⟨f, ?_, fun i j hij => hf i j hij⟩
        intro i j heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · exact hf i j hij (heq ▸ hrefl (f i))
        · exact hf j i hji (heq ▸ hrefl (f i))
      · right; left
        push Not at htrans
        exact htrans
    · left
      push Not at hrefl
      exact hrefl
  · rintro (⟨x, hx⟩ | ⟨x, y, z, hxy, hyz, hxz⟩ | ⟨f, _, hf⟩) ⟨hrefl, htrans, hseq⟩
    · exact hx (hrefl x)
    · exact hxz (htrans x y z hxy hyz)
    · obtain ⟨i, j, hij, hR⟩ := hseq f
      exact hf hij hR

/-! ### Part 2: Quantifier-Free Binary Presburger Formulas and Encoding -/

/-- A quantifier-free Presburger formula `φ(x, y)` specifying a binary relation on `ℤ^dim`, with
variables `0..dim-1` for `x` and `dim..2*dim-1` for `y`. -/
@[ext] structure QFBinLinFormula where
  /-- Dimension `k` of the vectors `x` and `y`. -/
  dim : ℕ
  /-- Quantifier-free formula over `x` (`0..dim-1`) and `y` (`dim..2*dim-1`). -/
  body : BoolFormula LinAtom

/-- Binary relation on `Fin φ.dim → ℤ` defined by `φ : QFBinLinFormula`. -/
@[expose] def QFBinLinFormula.Rel (φ : QFBinLinFormula) (x y : Fin φ.dim → ℤ) : Prop :=
  φ.body.eval (LinAtom.eval (extend2 x y))

/-- Semantic characterization of `QFBinLinFormula.Rel`. -/
theorem QFBinLinFormula.rel_iff (φ : QFBinLinFormula) (x y : Fin φ.dim → ℤ) :
    φ.Rel x y ↔ φ.body.eval (LinAtom.eval (extend2 x y)) := Iff.rfl

/-- Encoding of `QFBinLinFormula` with `dim` in unary and `body` as a `BoolFormula LinAtom`. -/
@[expose] def encQFBinLinFormula : QFBinLinFormula ↪ List Bool :=
  ⟨fun φ => encPair encUnary (encBoolFormula encLinAtom) (φ.dim, φ.body), by
    intro a b h
    have hp := (encPair encUnary (encBoolFormula encLinAtom)).injective h
    exact QFBinLinFormula.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

/-- Decision problem: quantifier-free Presburger formulas defining a WQO on `ℤ^dim`
(`main.tex:1995`). -/
@[expose] def QFPresburgerWQO : Set QFBinLinFormula :=
  { φ | IsWQO φ.Rel }

/-! ### Part 3: Variable Renaming Helper and `coNP` Upper Bound -/

/-- Rename variables in a `LinExpr` by a function `ren : ℕ → ℕ`. -/
@[expose] def renameLinExpr (ren : ℕ → ℕ) (e : LinExpr) : LinExpr :=
  ⟨e.const, e.terms.map fun p => (p.1, ren p.2)⟩

/-- Rename variables in a `LinAtom` by a function `ren : ℕ → ℕ`. -/
@[expose] def renameLinAtom (ren : ℕ → ℕ) : LinAtom → LinAtom
  | .lt e => .lt (renameLinExpr ren e)
  | .eq e => .eq (renameLinExpr ren e)

/-- Evaluating `renameLinExpr ren e` equals evaluating `e` under `val ∘ ren`. -/
theorem eval_renameLinExpr {R : Type*} [CommRing R] (ren : ℕ → ℕ) (e : LinExpr) (val : ℕ → R) :
    (renameLinExpr ren e).eval val = e.eval (val ∘ ren) := by
  rcases e with ⟨c, ts⟩
  simp [renameLinExpr, LinExpr.eval_eq_const_add_sum, List.map_map, Function.comp_def]

/-- Evaluating `renameLinAtom ren a` is equivalent to evaluating `a` under `val ∘ ren`. -/
theorem eval_renameLinAtom {R : Type*} [CommRing R] [LT R] (ren : ℕ → ℕ) (a : LinAtom)
    (val : ℕ → R) :
    (renameLinAtom ren a).eval val ↔ a.eval (val ∘ ren) := by
  cases a <;> simp [renameLinAtom, eval_renameLinExpr]

/-- Evaluating `φ.map (renameLinAtom ren)` agrees with evaluating `φ` under `val ∘ ren`. -/
theorem eval_map_renameLinAtom {R : Type*} [CommRing R] [LT R] (ren : ℕ → ℕ)
    (φ : BoolFormula LinAtom) (val : ℕ → R) :
    (φ.map (renameLinAtom ren)).eval (LinAtom.eval val) ↔ φ.eval (LinAtom.eval (val ∘ ren)) := by
  rw [BoolFormula.eval_map]
  exact BoolFormula.eval_congr_atoms fun a _ => eval_renameLinAtom ren a val

/-- Parametric polynomial-time computability of `renameLinAtom`. -/
theorem computableInPolyTime_renameLinAtom {π : Type} {encP : π ↪ List Bool}
    {ren : π → ℕ → ℕ}
    (hren : ComputableInPolyTime (fun q : π × ℕ => ren q.1 q.2) (encPair encP encNat) encNat) :
    ComputableInPolyTime (fun q : π × LinAtom => renameLinAtom (ren q.1) q.2)
      (encPair encP encLinAtom) encLinAtom := by
  have hterm : ComputableInPolyTime (fun q : π × (ℤ × ℕ) => (q.2.1, ren q.1 q.2.2))
      (encPair encP (encPair encIntBin encNat)) (encPair encIntBin encNat) :=
    ComputableInPolyTime.prod
      ((ComputableInPolyTime.fst encIntBin encNat).comp'
        (ComputableInPolyTime.snd encP (encPair encIntBin encNat)))
      (hren.comp' (ComputableInPolyTime.prod (ComputableInPolyTime.fst encP _)
        ((ComputableInPolyTime.snd encIntBin encNat).comp'
          (ComputableInPolyTime.snd encP (encPair encIntBin encNat)))))
  have hexpr : ComputableInPolyTime (fun q : π × LinExpr => renameLinExpr (ren q.1) q.2)
      (encPair encP encLinExpr) encLinExpr :=
    computableInPolyTime_linExpr_mk
      (computableInPolyTime_linExpr_const.comp' (ComputableInPolyTime.snd encP encLinExpr))
      (ComputableInPolyTime.mapWith hterm (ComputableInPolyTime.fst encP encLinExpr)
        (computableInPolyTime_linExpr_terms.comp' (ComputableInPolyTime.snd encP encLinExpr)))
  have hsum := ComputableInPolyTime.sumElimSnd (ea := encLinExpr) (eb := encLinExpr)
    (eg := encP) (ed := encLinAtom)
    (left := fun p e => LinAtom.lt (renameLinExpr (ren p) e))
    (right := fun p e => LinAtom.eq (renameLinExpr (ren p) e))
    (computableInPolyTime_linAtom_lt.comp' hexpr)
    (computableInPolyTime_linAtom_eq.comp' hexpr)
  have hto : ComputableInPolyTime (fun q : π × LinAtom => (q.1, q.2.toSum))
      (encPair encP encLinAtom) (encPair encP (encSum encLinExpr encLinExpr)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (hsum.comp' hto).of_enc_eq fun q => ?_
  cases q.2 <;> rfl

/-- Existential Presburger formula encoding the disjunction of the three WQO violation conditions
(reflexivity, transitivity, or infinite clique in `¬φ`) (`main.tex:1997-1998`). -/
@[expose] def wqoViolationEx (φ : QFBinLinFormula) : ExLinFormula :=
  let k := φ.dim
  let ramInp : RamseyLinInput := { dim := k, numFree := 0, numBound := 0, body := .not φ.body }
  let ramEx := elimRamseyLIA ramInp
  let B := 3 * k + ramEx.numBound
  let renRefl (v : ℕ) : ℕ := if v < k then v else if v < 2 * k then v - k else B
  let renXY (v : ℕ) : ℕ := if v < 2 * k then v else B
  let renYZ (v : ℕ) : ℕ := if v < 2 * k then v + k else B
  let renXZ (v : ℕ) : ℕ := if v < k then v else if v < 2 * k then v + k else B
  let renRam (v : ℕ) : ℕ := if v < ramEx.numBound then v else B
  let reflBad := BoolFormula.not (φ.body.map (renameLinAtom renRefl))
  let transBad := BoolFormula.and (φ.body.map (renameLinAtom renXY))
    (.and (φ.body.map (renameLinAtom renYZ)) (.not (φ.body.map (renameLinAtom renXZ))))
  let ramBad := ramEx.body.map (renameLinAtom renRam)
  { numFree := 0
    numBound := B
    body := .or reflBad (.or transBad ramBad) }

private theorem extend2_fin0_eq {R : Type*} [Zero R] {n : ℕ} (w : Fin n → R) (i : ℕ) :
    extend2 (Fin.elim0 : Fin 0 → R) w i = if h : i < n then w ⟨i, h⟩ else 0 := by
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    rw [extend2_of_right _ _ (i := i) (Nat.zero_le i) (by simpa using h)]
    rfl
  · simp only [h, ↓reduceDIte]
    rw [extend2_ge _ _ (i := i) (by omega)]

private theorem extend4_fin0_fin0_eq_extend2 {R : Type*} [Zero R] {k : ℕ}
    (x y : Fin k → R) (w : Fin 0 → R) :
    extend4 x y (Fin.elim0 : Fin 0 → R) w = extend2 x y := by
  funext idx
  by_cases h1 : idx < k
  · rw [extend4_x _ _ _ _ h1, extend2_left _ _ h1]
  · by_cases h2 : idx - k < k
    · rw [extend4_of_y _ _ _ _ (by omega) h2, extend2_of_right _ _ (i := idx) (by omega) h2]
    · rw [extend4_ge _ _ _ _ (by omega), extend2_ge _ _ (i := idx) (by omega)]

private theorem comp_extend2_fin0_eq_extend2 {R : Type*} [Zero R] {B k : ℕ}
    (w : Fin B → R) (f : ℕ → ℕ) (x y : Fin k → R)
    (hx : ∀ v (hv : v < k), extend2 (Fin.elim0 : Fin 0 → R) w (f v) = x ⟨v, hv⟩)
    (hy : ∀ v (h1 : ¬v < k) (h2 : v < 2 * k),
      extend2 (Fin.elim0 : Fin 0 → R) w (f v) = y ⟨v - k, by omega⟩)
    (hz : ∀ v, ¬v < 2 * k → extend2 (Fin.elim0 : Fin 0 → R) w (f v) = 0) :
    (extend2 (Fin.elim0 : Fin 0 → R) w ∘ f) = extend2 x y := by
  funext v
  simp only [Function.comp_def]
  by_cases h1 : v < k
  · rw [extend2_left _ _ h1]; exact hx v h1
  · by_cases h2 : v < 2 * k
    · rw [extend2_of_right _ _ (i := v) (by omega) (by omega)]; exact hy v h1 h2
    · rw [extend2_ge _ _ (i := v) (by omega)]; exact hz v h2

private theorem wqoViolationEx_isSat_iff (φ : QFBinLinFormula) :
    (wqoViolationEx φ).IsSat ℤ ↔ ¬IsWQO φ.Rel := by
  set k := φ.dim
  let ramInp : RamseyLinInput := { dim := k, numFree := 0, numBound := 0, body := .not φ.body }
  let ramEx := elimRamseyLIA ramInp
  let B := 3 * k + ramEx.numBound
  have hramHolds : ramInp.Holds ℤ Fin.elim0 ↔ HasInfiniteClique (fun x y => ¬φ.Rel x y) := by
    constructor
    · rintro ⟨seq, hinj, hedge⟩
      refine ⟨seq, hinj, fun i j hij => ?_⟩
      obtain ⟨w, hw⟩ := hedge hij
      change ¬φ.body.eval (LinAtom.eval (extend4 (seq i) (seq j) (Fin.elim0 : Fin 0 → ℤ) w)) at hw
      rwa [extend4_fin0_fin0_eq_extend2] at hw
    · rintro ⟨seq, hinj, hedge⟩
      refine ⟨seq, hinj, fun i j hij => ⟨Fin.elim0, ?_⟩⟩
      change ¬φ.body.eval (LinAtom.eval (extend4 (seq i) (seq j) (Fin.elim0 : Fin 0 → ℤ)
        (Fin.elim0 : Fin 0 → ℤ)))
      rw [extend4_fin0_fin0_eq_extend2]
      exact hedge hij
  rw [not_isWQO_iff, ← hramHolds, ← elimRamseyLIA_sat_iff ramInp Fin.elim0]
  have hB_eq : (wqoViolationEx φ).numBound = B := rfl
  constructor
  · rintro ⟨z0, w, hw⟩
    have hz0 : z0 = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hz0
    simp only [wqoViolationEx, BoolFormula.eval_not, BoolFormula.eval_and,
      BoolFormula.eval_or, eval_map_renameLinAtom] at hw
    rcases hw with hrefl | htrans | hram
    · left
      let x : Fin k → ℤ := fun i => w ⟨i.val, by rw [hB_eq]; omega⟩
      refine ⟨x, ?_⟩
      have hfun : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
          fun v => if v < k then v else if v < 2 * k then v - k else B) = extend2 x x :=
        comp_extend2_fin0_eq_extend2 w _ x x
          (fun v h1 => by rw [extend2_fin0_eq]; simp only [h1, ↓reduceIte, hB_eq,
            show v < B by omega, ↓reduceDIte, x])
          (fun v h1 h2 => by rw [extend2_fin0_eq]; simp only [h1, h2, ↓reduceIte, hB_eq,
            show v - k < B by omega, ↓reduceDIte, x])
          (fun v h2 => by
            rw [extend2_fin0_eq]; simp only [show ¬v < k by omega, h2, ↓reduceIte, hB_eq,
              lt_irrefl, ↓reduceDIte])
      change ¬φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
        fun v => if v < k then v else if v < 2 * k then v - k else B)) at hrefl
      rwa [hfun] at hrefl
    · right; left
      let x : Fin k → ℤ := fun i => w ⟨i.val, by rw [hB_eq]; omega⟩
      let y : Fin k → ℤ := fun i => w ⟨k + i.val, by rw [hB_eq]; omega⟩
      let z : Fin k → ℤ := fun i => w ⟨2 * k + i.val, by rw [hB_eq]; omega⟩
      have hxy : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘ fun v => if v < 2 * k then v else B) =
          extend2 x y :=
        comp_extend2_fin0_eq_extend2 w _ x y
          (fun v h1 => by rw [extend2_fin0_eq]; simp only [show v < 2 * k by omega, ↓reduceIte,
            hB_eq, show v < B by omega, ↓reduceDIte, x])
          (fun v h1 h2 => by
            rw [extend2_fin0_eq]; simp only [h2, ↓reduceIte, hB_eq, show v < B by omega,
              ↓reduceDIte, y]
            exact congrArg w (Fin.ext (by dsimp; omega)))
          (fun v h2 => by rw [extend2_fin0_eq]; simp only [h2, ↓reduceIte, hB_eq, lt_irrefl,
            ↓reduceDIte])
      have hyz : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘ fun v => if v < 2 * k then v + k else B) =
          extend2 y z :=
        comp_extend2_fin0_eq_extend2 w _ y z
          (fun v h1 => by
            rw [extend2_fin0_eq]
            simp only [show v < 2 * k by omega, ↓reduceIte, hB_eq, show v + k < B by omega,
              ↓reduceDIte, y]
            exact congrArg w (Fin.ext (by dsimp; omega)))
          (fun v h1 h2 => by
            rw [extend2_fin0_eq]
            simp only [h2, ↓reduceIte, hB_eq, show v + k < B by omega, ↓reduceDIte, z]
            exact congrArg w (Fin.ext (by dsimp; omega)))
          (fun v h2 => by rw [extend2_fin0_eq]; simp only [h2, ↓reduceIte, hB_eq, lt_irrefl,
            ↓reduceDIte])
      have hxz : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
          fun v => if v < k then v else if v < 2 * k then v + k else B) = extend2 x z :=
        comp_extend2_fin0_eq_extend2 w _ x z
          (fun v h1 => by rw [extend2_fin0_eq]; simp only [h1, ↓reduceIte, hB_eq,
            show v < B by omega, ↓reduceDIte, x])
          (fun v h1 h2 => by
            rw [extend2_fin0_eq]
            simp only [h1, h2, ↓reduceIte, hB_eq, show v + k < B by omega, ↓reduceDIte, z]
            exact congrArg w (Fin.ext (by dsimp; omega)))
          (fun v h2 => by rw [extend2_fin0_eq]; simp only [show ¬v < k by omega, h2, ↓reduceIte,
            hB_eq, lt_irrefl, ↓reduceDIte])
      change φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
            fun v => if v < 2 * k then v else B)) ∧
          φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
            fun v => if v < 2 * k then v + k else B)) ∧
          ¬φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
            fun v => if v < k then v else if v < 2 * k then v + k else B)) at htrans
      rw [hxy, hyz, hxz] at htrans
      exact ⟨x, y, z, htrans⟩
    · right; right
      let wr : Fin ramEx.numBound → ℤ := fun j => w ⟨j.val, by rw [hB_eq]; omega⟩
      refine ⟨wr, ?_⟩
      have hfun : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
          fun v => if v < ramEx.numBound then v else B) = extend2 Fin.elim0 wr := by
        funext v
        simp only [Function.comp_def, extend2_fin0_eq, hB_eq]
        by_cases h1 : v < ramEx.numBound
        · simp only [h1, ↓reduceIte, show v < B by omega, ↓reduceDIte, wr]
        · simp only [h1, ↓reduceIte, lt_irrefl, ↓reduceDIte]
      change ramEx.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
        fun v => if v < ramEx.numBound then v else B)) at hram
      rwa [hfun] at hram
  · rintro (⟨x, hx⟩ | ⟨x, y, z, hxy, hyz, hxz⟩ | ⟨wr, hwr⟩)
    · let w : Fin B → ℤ := fun i => if h : i.val < k then x ⟨i.val, h⟩ else 0
      refine ⟨Fin.elim0, w, ?_⟩
      simp only [wqoViolationEx, BoolFormula.eval_not, BoolFormula.eval_and,
        BoolFormula.eval_or, eval_map_renameLinAtom]
      left
      have hfun : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
          fun v => if v < k then v else if v < 2 * k then v - k else B) = extend2 x x :=
        comp_extend2_fin0_eq_extend2 (k := k) w _ x x
          (fun v h1 => by
            rw [extend2_fin0_eq]; simp only [h1, ↓reduceIte, show v < B by omega, ↓reduceDIte, w])
          (fun v h1 h2 => by
            rw [extend2_fin0_eq]
            simp only [h1, h2, ↓reduceIte, show v - k < B by omega, ↓reduceDIte, w,
              show v - k < k by omega])
          (fun v h2 => by
            rw [extend2_fin0_eq]
            simp only [show ¬v < k by omega, h2, ↓reduceIte, lt_irrefl, ↓reduceDIte])
      change ¬φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
        fun v => if v < k then v else if v < 2 * k then v - k else B))
      rwa [hfun]
    · let w : Fin B → ℤ := fun i =>
        if h1 : i.val < k then x ⟨i.val, h1⟩
        else if h2 : i.val < 2 * k then y ⟨i.val - k, by omega⟩
        else if h3 : i.val < 3 * k then z ⟨i.val - 2 * k, by omega⟩
        else 0
      refine ⟨Fin.elim0, w, ?_⟩
      simp only [wqoViolationEx, BoolFormula.eval_not, BoolFormula.eval_and,
        BoolFormula.eval_or, eval_map_renameLinAtom]
      right; left
      have hxyE : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘ fun v => if v < 2 * k then v else B) =
          extend2 x y :=
        comp_extend2_fin0_eq_extend2 (k := k) w _ x y
          (fun v h1 => by
            rw [extend2_fin0_eq]
            simp only [h1, show v < 2 * k by omega, ↓reduceIte, show v < B by omega,
              ↓reduceDIte, w])
          (fun v h1 h2 => by
            rw [extend2_fin0_eq]
            simp only [h1, h2, ↓reduceIte, show v < B by omega, ↓reduceDIte, w])
          (fun v h2 => by rw [extend2_fin0_eq]; simp only [h2, ↓reduceIte, lt_irrefl, ↓reduceDIte])
      have hyzE : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘ fun v => if v < 2 * k then v + k else B) =
          extend2 y z :=
        comp_extend2_fin0_eq_extend2 (k := k) w _ y z
          (fun v h1 => by
            rw [extend2_fin0_eq]
            simp only [show v < 2 * k by omega, ↓reduceIte, show v + k < B by omega, ↓reduceDIte, w,
              show ¬v + k < k by omega, show v + k < 2 * k by omega]
            exact congrArg y (Fin.ext (by dsimp; omega)))
          (fun v h1 h2 => by
            rw [extend2_fin0_eq]
            simp only [h2, ↓reduceIte, show v + k < B by omega, ↓reduceDIte, w,
              show ¬v + k < k by omega, show ¬v + k < 2 * k by omega, show v + k < 3 * k by omega]
            exact congrArg z (Fin.ext (by dsimp; omega)))
          (fun v h2 => by rw [extend2_fin0_eq]; simp only [h2, ↓reduceIte, lt_irrefl, ↓reduceDIte])
      have hxzE : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
          fun v => if v < k then v else if v < 2 * k then v + k else B) = extend2 x z :=
        comp_extend2_fin0_eq_extend2 (k := k) w _ x z
          (fun v h1 => by
            rw [extend2_fin0_eq]; simp only [h1, ↓reduceIte, show v < B by omega, ↓reduceDIte, w])
          (fun v h1 h2 => by
            rw [extend2_fin0_eq]
            simp only [h1, h2, ↓reduceIte, show v + k < B by omega, ↓reduceDIte, w,
              show ¬v + k < k by omega, show ¬v + k < 2 * k by omega, show v + k < 3 * k by omega]
            exact congrArg z (Fin.ext (by dsimp; omega)))
          (fun v h2 => by
            rw [extend2_fin0_eq]
            simp only [show ¬v < k by omega, h2, ↓reduceIte, lt_irrefl, ↓reduceDIte])
      change φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
            fun v => if v < 2 * k then v else B)) ∧
          φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
            fun v => if v < 2 * k then v + k else B)) ∧
          ¬φ.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
            fun v => if v < k then v else if v < 2 * k then v + k else B))
      rw [hxyE, hyzE, hxzE]
      exact ⟨hxy, hyz, hxz⟩
    · let w : Fin B → ℤ := fun i => if h : i.val < ramEx.numBound then wr ⟨i.val, h⟩ else 0
      refine ⟨Fin.elim0, w, ?_⟩
      simp only [wqoViolationEx, BoolFormula.eval_not, BoolFormula.eval_and,
        BoolFormula.eval_or, eval_map_renameLinAtom]
      right; right
      have hfun : (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
          fun v => if v < ramEx.numBound then v else B) = extend2 Fin.elim0 wr := by
        funext v
        simp only [Function.comp_def]
        rw [extend2_fin0_eq, extend2_fin0_eq]
        change (if h : (if v < ramEx.numBound then v else B) < B then w ⟨_, h⟩ else 0) =
          if h : v < ramEx.numBound then wr ⟨v, h⟩ else 0
        by_cases h1 : v < ramEx.numBound
        · simp only [h1, ↓reduceIte, show v < B by omega, ↓reduceDIte, w]
        · simp only [h1, ↓reduceIte, lt_irrefl, ↓reduceDIte]
      change ramEx.body.eval (LinAtom.eval (extend2 (Fin.elim0 : Fin 0 → ℤ) w ∘
        fun v => if v < ramEx.numBound then v else B))
      rwa [hfun]

private theorem computableInPolyTime_wqoViolationEx :
    ComputableInPolyTime wqoViolationEx encQFBinLinFormula encExLinFormula := by
  have htup : ComputableInPolyTime (fun φ : QFBinLinFormula => (φ.dim, φ.body))
      encQFBinLinFormula (encPair encUnary (encBoolFormula encLinAtom)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hkU := (ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp' htup
  have hbody := (ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp' htup
  have hramInp : ComputableInPolyTime
      (fun φ : QFBinLinFormula =>
        ({ dim := φ.dim, numFree := 0, numBound := 0, body := .not φ.body } : RamseyLinInput))
      encQFBinLinFormula encRamseyLinInput :=
    (ComputableInPolyTime.prod hkU
      (ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 0)
        (ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 0)
          (computableInPolyTime_boolFormula_not hbody)))).of_enc_eq fun _ => rfl
  have hramEx := computableInPolyTime_elimRamseyLIA.comp' hramInp
  have hramTup : ComputableInPolyTime
      (fun ψ : ExLinFormula => (ψ.numFree, ψ.numBound, ψ.body))
      encExLinFormula (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hramBU := ((ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' hramTup)).comp' hramEx
  have hramBody := ((ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' hramTup)).comp' hramEx
  have hBU := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 3) hkU)
    hramBU
  have hk := computableInPolyTime_unaryToNat.comp' hkU
  have hB := computableInPolyTime_unaryToNat.comp' hBU
  have hramB := computableInPolyTime_unaryToNat.comp' hramBU
  have hparKB := ComputableInPolyTime.prod hk hB
  have hparRB := ComputableInPolyTime.prod hramB hB
  -- Four variable renamings in `encPair (encPair encNat encNat) encNat`
  let encRen := encPair (encPair encNat encNat) encNat
  have hrk := (ComputableInPolyTime.fst encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  have hrB := (ComputableInPolyTime.snd encNat encNat).comp'
    (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
  have hrv := ComputableInPolyTime.snd (encPair encNat encNat) encNat
  have hr2k := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hrk
  have hrenRefl : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.2 < q.1.1 then q.2 else if q.2 < 2 * q.1.1 then q.2 - q.1.1
        else q.1.2) encRen encNat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hrv hrk) hrv
      (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hrv hr2k)
        (ComputableInPolyTime.binary_sub' hrv hrk) hrB)).of_enc_eq fun q => by
      by_cases h1 : q.2 < q.1.1
      · simp only [h1, decide_true, ↓reduceIte]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : q.2 < 2 * q.1.1
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrenXY : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.2 < 2 * q.1.1 then q.2 else q.1.2) encRen encNat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hrv hr2k) hrv hrB).of_enc_eq
      fun q => by
        by_cases h2 : q.2 < 2 * q.1.1
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrenYZ : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.2 < 2 * q.1.1 then q.2 + q.1.1 else q.1.2) encRen encNat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hrv hr2k)
      (ComputableInPolyTime.binary_add' hrv hrk) hrB).of_enc_eq fun q => by
        by_cases h2 : q.2 < 2 * q.1.1
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrenXZ : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.2 < q.1.1 then q.2 else if q.2 < 2 * q.1.1 then q.2 + q.1.1
        else q.1.2) encRen encNat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hrv hrk) hrv
      (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hrv hr2k)
        (ComputableInPolyTime.binary_add' hrv hrk) hrB)).of_enc_eq fun q => by
      by_cases h1 : q.2 < q.1.1
      · simp only [h1, decide_true, ↓reduceIte]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : q.2 < 2 * q.1.1
        · simp only [h2, decide_true, ↓reduceIte]
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrenRam : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => if q.2 < q.1.1 then q.2 else q.1.2) encRen encNat :=
    (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt' hrv hrk) hrv hrB).of_enc_eq
      fun q => by
        by_cases h1 : q.2 < q.1.1
        · simp only [h1, decide_true, ↓reduceIte]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hreflBad := computableInPolyTime_boolFormula_not
    (computableInPolyTime_boolFormula_mapWith
      (computableInPolyTime_renameLinAtom
        (ren := fun (p : ℕ × ℕ) v => if v < p.1 then v else if v < 2 * p.1 then v - p.1 else p.2)
        hrenRefl) hparKB hbody)
  have hxy := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_renameLinAtom
      (ren := fun (p : ℕ × ℕ) v => if v < 2 * p.1 then v else p.2) hrenXY) hparKB hbody
  have hyz := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_renameLinAtom
      (ren := fun (p : ℕ × ℕ) v => if v < 2 * p.1 then v + p.1 else p.2) hrenYZ) hparKB hbody
  have hxz := computableInPolyTime_boolFormula_not
    (computableInPolyTime_boolFormula_mapWith
      (computableInPolyTime_renameLinAtom
        (ren := fun (p : ℕ × ℕ) v => if v < p.1 then v else if v < 2 * p.1 then v + p.1 else p.2)
        hrenXZ) hparKB hbody)
  have htransBad := computableInPolyTime_boolFormula_and hxy
    (computableInPolyTime_boolFormula_and hyz hxz)
  have hramBad := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_renameLinAtom
      (ren := fun (p : ℕ × ℕ) v => if v < p.1 then v else p.2) hrenRam) hparRB hramBody
  have hfullBody := computableInPolyTime_boolFormula_or hreflBad
    (computableInPolyTime_boolFormula_or htransBad hramBad)
  have hpack := ComputableInPolyTime.prod (ComputableInPolyTime.const (encOut := encUnary) 0)
    (ComputableInPolyTime.prod hBU hfullBody)
  exact hpack.of_enc_eq fun _ => rfl

/-- `QFPresburgerWQO` is in `coNP` (`main.tex:1995-1998`). -/
theorem qfPresburgerWQO_mem_coNP : QFPresburgerWQO ∈ coNP encQFBinLinFormula := by
  rw [mem_coNP]
  have hred : PolyTimeReducible encQFBinLinFormula encExLinFormula
      QFPresburgerWQOᶜ ExistentialLIASat :=
    ⟨wqoViolationEx, computableInPolyTime_wqoViolationEx,
      fun φ => (wqoViolationEx_isSat_iff φ).symm⟩
  exact hred.mem_NP existentialLIASat_npComplete.1

/-! ### Part 4: `coNP`-Hardness Reduction from `SAT` (`main.tex:2001-2025`) -/

/-- Reduction mapping an existential Presburger formula `ex` to a quantifier-free binary
Presburger formula `φ((x, xs), (y, ys))` that defines a WQO iff `ex` is unsatisfiable
(`main.tex:2003-2006`). -/
@[expose] def exLinToWQO (ex : ExLinFormula) : QFBinLinFormula :=
  let d := ex.numFree + ex.numBound
  let yVar := d + 1
  let xEq0 : BoolFormula LinAtom := .atom (LinAtom.mkEq (.var 0) .zero)
  let xLt0 : BoolFormula LinAtom := .atom (LinAtom.mkLt (.var 0) .zero)
  let xGt0 : BoolFormula LinAtom := .atom (LinAtom.mkLt .zero (.var 0))
  let yEq0 : BoolFormula LinAtom := .atom (LinAtom.mkEq (.var yVar) .zero)
  let yLt0 : BoolFormula LinAtom := .atom (LinAtom.mkLt (.var yVar) .zero)
  let yGt0 : BoolFormula LinAtom := .atom (LinAtom.mkLt .zero (.var yVar))
  let psiY : BoolFormula LinAtom := ex.body.map (renameLinAtom (fun v => v + (d + 2)))
  { dim := d + 1
    body := .or (.and xEq0 yEq0)
      (.or (.and xLt0 yLt0)
        (.or (.and xGt0 yGt0)
          (.or (.and xLt0 yEq0)
            (.and xEq0 (.and yGt0 psiY))))) }

/-- Reduction mapping a propositional CNF formula `ψ` to a quantifier-free binary Presburger
formula `φ((x, xs), (y, ys))` that defines a WQO iff `ψ` is unsatisfiable (`main.tex:2003-2006`). -/
@[expose] def satToWQO (ψ : CNF ℕ) : QFBinLinFormula :=
  exLinToWQO (cnfToExLin ψ)

private theorem exLinToWQO_rel_iff (ex : ExLinFormula)
    (u v : Fin (ex.numFree + ex.numBound + 1) → ℤ) :
    (exLinToWQO ex).Rel u v ↔
      (u 0 = 0 ∧ v 0 = 0) ∨ (u 0 < 0 ∧ v 0 < 0) ∨ (0 < u 0 ∧ 0 < v 0) ∨
      (u 0 < 0 ∧ v 0 = 0) ∨
      (u 0 = 0 ∧ 0 < v 0 ∧
        ex.body.eval (LinAtom.eval
          (extend2
            (fun i : Fin ex.numFree => v ⟨i.val + 1, by omega⟩)
            (fun j : Fin ex.numBound => v ⟨ex.numFree + j.val + 1, by omega⟩)))) := by
  let d := ex.numFree + ex.numBound
  have hu0 : extend2 u v 0 = u 0 := extend2_left u v (Nat.zero_lt_succ _)
  have hv0 : extend2 u v (d + 1) = v 0 := by
    have h := extend2_right u v (j := 0) (Nat.zero_lt_succ _)
    simpa [d, Nat.add_zero] using h
  have hfun : (extend2 u v ∘ fun i => i + (d + 2)) =
      extend2
        (fun i : Fin ex.numFree => v ⟨i.val + 1, by omega⟩)
        (fun j : Fin ex.numBound => v ⟨ex.numFree + j.val + 1, by omega⟩) := by
    funext i
    simp only [Function.comp_def]
    by_cases h1 : i < ex.numFree
    · rw [extend2_left _ _ h1, extend2_of_right u v (i := i + (d + 2)) (by dsimp [d]; omega)
        (by dsimp [d]; omega)]
      exact congrArg v (Fin.ext (by dsimp [d]; omega))
    · by_cases h2 : i - ex.numFree < ex.numBound
      · rw [extend2_of_right _ _ (i := i) (by omega) h2,
          extend2_of_right u v (i := i + (d + 2)) (by dsimp [d]; omega) (by dsimp [d]; omega)]
        exact congrArg v (Fin.ext (by dsimp [d]; omega))
      · rw [extend2_ge _ _ (i := i) (by omega), extend2_ge u v (i := i + (d + 2))
          (by dsimp [d]; omega)]
  simp only [QFBinLinFormula.Rel, exLinToWQO, BoolFormula.eval_atom,     BoolFormula.eval_and,
    BoolFormula.eval_or,
      eval_map_renameLinAtom,
    LinAtom.eval_lt, LinAtom.eval_eq, LinAtom.mkEq_eq_eq, LinAtom.mkLt_eq_lt, LinExpr.eval_sub,
      LinExpr.eval_var,
    LinExpr.eval_zero, sub_eq_zero, sub_lt_zero]
  rw [hu0, hv0, hfun]

private theorem exLinToWQO_not_wqo_iff (ex : ExLinFormula) :
    ¬IsWQO (exLinToWQO ex).Rel ↔ ex.IsSat ℤ := by
  rcases ex with ⟨nf, nb, body⟩
  constructor
  · intro hnot
    by_contra hunsat
    apply hnot
    have hpsi_false : ∀ v : Fin (nf + nb + 1) → ℤ,
        ¬body.eval (LinAtom.eval
          (extend2
            (fun i : Fin nf => v ⟨i.val + 1, by omega⟩)
            (fun j : Fin nb => v ⟨nf + j.val + 1, by omega⟩))) := by
      intro v hv
      exact hunsat ⟨(fun i : Fin nf => v ⟨i.val + 1, by omega⟩),
        (fun j : Fin nb => v ⟨nf + j.val + 1, by omega⟩), hv⟩
    have hrel : ∀ u v : Fin (nf + nb + 1) → ℤ,
        (exLinToWQO ⟨nf, nb, body⟩).Rel u v ↔
          (u 0 = 0 ∧ v 0 = 0) ∨ (u 0 < 0 ∧ v 0 < 0) ∨ (0 < u 0 ∧ 0 < v 0) ∨
          (u 0 < 0 ∧ v 0 = 0) := by
      intro u v
      rw [exLinToWQO_rel_iff]
      simp [hpsi_false v]
    refine ⟨?_, ?_, ?_⟩
    · intro (u : Fin (nf + nb + 1) → ℤ)
      rw [hrel u u]
      rcases lt_trichotomy (u 0) 0 with h | h | h
      · exact Or.inr (Or.inl ⟨h, h⟩)
      · exact Or.inl ⟨h, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h, h⟩))
    · intro (u : Fin (nf + nb + 1) → ℤ) (v : Fin (nf + nb + 1) → ℤ)
        (w : Fin (nf + nb + 1) → ℤ) huv hvw
      rw [hrel u v] at huv
      rw [hrel v w] at hvw
      rw [hrel u w]
      omega
    · intro (f : ℕ → Fin (nf + nb + 1) → ℤ)
      let bucket : ℕ → Fin 3 := fun n =>
        if f n 0 < 0 then 0 else if f n 0 = 0 then 1 else 2
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite bucket
      have hsame : ∀ a b : ℕ, bucket a = bucket b →
          (exLinToWQO ⟨nf, nb, body⟩).Rel (f a) (f b) := by
        intro a b hab
        rw [hrel (f a) (f b)]
        dsimp only [bucket] at hab
        split_ifs at hab <;> first | exact absurd hab (by decide) | omega
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨i, j, hlt, hsame i j heq⟩
      · exact ⟨j, i, hlt, hsame j i heq.symm⟩
  · rintro ⟨(z : Fin nf → ℤ), (a : Fin nb → ℤ), ha⟩ ⟨_, htrans, _⟩
    let u : Fin (nf + nb + 1) → ℤ := fun i => if i.val = 0 then -1 else 0
    let v : Fin (nf + nb + 1) → ℤ := fun _ => 0
    let w : Fin (nf + nb + 1) → ℤ := fun i =>
      if h0 : i.val = 0 then 1
      else if h1 : i.val - 1 < nf then z ⟨i.val - 1, h1⟩
      else a ⟨i.val - 1 - nf, by omega⟩
    have huv : (exLinToWQO ⟨nf, nb, body⟩).Rel u v := by
      rw [exLinToWQO_rel_iff]
      right; right; right; left
      simp [u, v]
    have hvw : (exLinToWQO ⟨nf, nb, body⟩).Rel v w := by
      rw [exLinToWQO_rel_iff]
      right; right; right; right
      refine ⟨rfl, by simp [w], ?_⟩
      have hz_eq : (fun i : Fin nf => w ⟨i.val + 1, by omega⟩) = z := by
        funext i
        have hlt : i.val < nf := i.isLt
        simp [w, hlt]
      have ha_eq : (fun j : Fin nb => w ⟨nf + j.val + 1, by omega⟩) = a := by
        funext j
        have hge : ¬(nf + j.val < nf) := by omega
        simp [w, hge]
      rwa [hz_eq, ha_eq]
    have huw : (exLinToWQO ⟨nf, nb, body⟩).Rel u w := htrans u v w huv hvw
    rw [exLinToWQO_rel_iff] at huw
    have hu0 : u 0 = -1 := rfl
    have hw0 : w 0 = 1 := rfl
    rw [hu0, hw0] at huw
    omega

private theorem satToWQO_not_wqo_iff (ψ : CNF ℕ) :
    ¬IsWQO (satToWQO ψ).Rel ↔ ψ ∈ SAT := by
  rw [satToWQO, exLinToWQO_not_wqo_iff, cnfToExLin_sat_iff (R := ℤ)]

private theorem computableInPolyTime_satToWQO :
    ComputableInPolyTime satToWQO encCNF encQFBinLinFormula := by
  have hex := computableInPolyTime_cnfToExLin
  have hramTup : ComputableInPolyTime
      (fun ψ : ExLinFormula => (ψ.numFree, ψ.numBound, ψ.body))
      encExLinFormula (encPair encUnary (encPair encUnary (encBoolFormula encLinAtom))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hnfU := ((ComputableInPolyTime.fst encUnary
    (encPair encUnary (encBoolFormula encLinAtom))).comp' hramTup).comp' hex
  have hnbU := ((ComputableInPolyTime.fst encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' hramTup)).comp' hex
  have hbody := ((ComputableInPolyTime.snd encUnary (encBoolFormula encLinAtom)).comp'
    ((ComputableInPolyTime.snd encUnary _).comp' hramTup)).comp' hex
  have hdU := ComputableInPolyTime.unary_add' hnfU hnbU
  have hdimU := ComputableInPolyTime.unary_add' hdU
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hd := computableInPolyTime_unaryToNat.comp' hdU
  have hyVar := ComputableInPolyTime.binary_add' hd (ComputableInPolyTime.const 1)
  have hd2 := ComputableInPolyTime.binary_add' hd (ComputableInPolyTime.const 2)
  have hxEq0 : ComputableInPolyTime (fun _ : CNF ℕ =>
      BoolFormula.atom (LinAtom.mkEq (.var 0) .zero)) encCNF (encBoolFormula encLinAtom) :=
    ComputableInPolyTime.const _
  have hxLt0 : ComputableInPolyTime (fun _ : CNF ℕ =>
      BoolFormula.atom (LinAtom.mkLt (.var 0) .zero)) encCNF (encBoolFormula encLinAtom) :=
    ComputableInPolyTime.const _
  have hxGt0 : ComputableInPolyTime (fun _ : CNF ℕ =>
      BoolFormula.atom (LinAtom.mkLt .zero (.var 0))) encCNF (encBoolFormula encLinAtom) :=
    ComputableInPolyTime.const _
  have hyEq0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_linAtom_mkEq (computableInPolyTime_linExpr_var hyVar)
      (ComputableInPolyTime.const LinExpr.zero))
  have hyLt0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_linAtom_mkLt (computableInPolyTime_linExpr_var hyVar)
      (ComputableInPolyTime.const LinExpr.zero))
  have hyGt0 := computableInPolyTime_boolFormula_atom
    (computableInPolyTime_linAtom_mkLt (ComputableInPolyTime.const LinExpr.zero)
      (computableInPolyTime_linExpr_var hyVar))
  have hrenAdd : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + q.1) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encNat encNat)
      (ComputableInPolyTime.fst encNat encNat)
  have hpsiY := computableInPolyTime_boolFormula_mapWith
    (computableInPolyTime_renameLinAtom (ren := fun d2 v => v + d2) hrenAdd) hd2 hbody
  have hfull := computableInPolyTime_boolFormula_or
    (computableInPolyTime_boolFormula_and hxEq0 hyEq0)
    (computableInPolyTime_boolFormula_or
      (computableInPolyTime_boolFormula_and hxLt0 hyLt0)
      (computableInPolyTime_boolFormula_or
        (computableInPolyTime_boolFormula_and hxGt0 hyGt0)
        (computableInPolyTime_boolFormula_or
          (computableInPolyTime_boolFormula_and hxLt0 hyEq0)
          (computableInPolyTime_boolFormula_and hxEq0
            (computableInPolyTime_boolFormula_and hyGt0 hpsiY)))))
  exact (ComputableInPolyTime.prod hdimU hfull).of_enc_eq fun _ => rfl

/-- **Section 7 WQO Theorem** (`main.tex:1995-2025`):
Deciding whether a quantifier-free Presburger formula defines a well-quasi-ordering on `ℤ^k` is
`coNP`-complete. -/
theorem qfPresburgerWQO_coNPComplete : coNPComplete encQFBinLinFormula QFPresburgerWQO := by
  refine ⟨qfPresburgerWQO_mem_coNP, ?_⟩
  have hred : PolyTimeReducible encCNF encQFBinLinFormula SAT QFPresburgerWQOᶜ :=
    ⟨satToWQO, computableInPolyTime_satToWQO, fun ψ => (satToWQO_not_wqo_iff ψ).symm⟩
  have hnp : NPHard encQFBinLinFormula QFPresburgerWQOᶜ :=
    CookLevin.SAT_npHard.trans hred
  simpa only [compl_compl] using hnp.compl

end Papers.arxiv_2311_04031
