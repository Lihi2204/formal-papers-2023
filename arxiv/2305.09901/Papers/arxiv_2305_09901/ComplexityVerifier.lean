module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Ertai Luo, Stanley Bak, Yifan
   Sun, "On the Difficulty of Intersection Checking with Polynomial Zonotopes", arXiv:2305.09901
   (v1), https://arxiv.org/abs/2305.09901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09901/README.md.
-/

public import Papers.arxiv_2305_09901.BitEncoding
public import Papers.arxiv_2305_09901.EdgeBipartization

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Polynomial Zonotope Encodings and NP Verification

Formalizes rational sparse polynomial zonotopes (`RatPolynomialZonotope`), linear optimization
instances (`PZOptInstance`), instance encodings (`pzOptTokens`, `encodePZOptInstance`,
`encodePZOptInstance_injective`), and polynomial-time $\mathrm{NP}$ verification of bilinear
polynomial zonotope linear optimization (`bilinearPZOptLanguage`, `bilinearPZOptLanguage_inNP`) for
Section 3 of `arXiv:2305.09901v1` under standard Lean axioms.

## Main declarations

- `RatPolynomialZonotope`, `RatPolynomialZonotope.toReal`, `PZOptInstance`.
- `pzOptTokens`, `encodePZOptInstance`, `encodePZOptInstance_injective`.
- `bilinearPZOptLanguage`, `bilinearPZOptLanguage_inNP`.

## Source correspondence

- `problem_formulation.tex` (Section 3, `arXiv:2305.09901v1`):
  Theorem 1 (lines 104–167), $\mathrm{NP}$ membership of bilinear polynomial zonotope
  optimization (`bilinearPZOptLanguage_inNP`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_09901

open Computability

/-! ### Section 1: Rational Polynomial Zonotopes, Instance Encoding, and Optimization Language -/

/-- Rational sparse polynomial zonotope in $\mathbb{Q}^n$ with `r` dependent factors, `h`
dependent generators, and `q` independent generators. -/
@[ext]
structure RatPolynomialZonotope (n r h q : ℕ) where
  /-- Rational center vector $c \in \mathbb{Q}^n$. -/
  center : Fin n → ℚ
  /-- Rational dependent generator matrix $G_D \in \mathbb{Q}^{n \times h}$. -/
  depGen : Matrix (Fin n) (Fin h) ℚ
  /-- Rational independent generator matrix $G_I \in \mathbb{Q}^{n \times q}$. -/
  indepGen : Matrix (Fin n) (Fin q) ℚ
  /-- Nonnegative integer exponent matrix $E \in \mathbb{N}^{r \times h}$. -/
  exp : Matrix (Fin r) (Fin h) ℕ

namespace RatPolynomialZonotope

/-- Embeds a rational polynomial zonotope into `PolynomialZonotope n r h q` over $\mathbb{R}$. -/
def toReal {n r h q : ℕ} (pz : RatPolynomialZonotope n r h q) :
    PolynomialZonotope n r h q where
  center := fun i ↦ (pz.center i : ℝ)
  depGen := Matrix.of fun i j ↦ (pz.depGen i j : ℝ)
  indepGen := Matrix.of fun i j ↦ (pz.indepGen i j : ℝ)
  exp := pz.exp

lemma toReal_def {n r h q : ℕ} (pz : RatPolynomialZonotope n r h q) :
    pz.toReal =
      { center := fun i ↦ (pz.center i : ℝ)
        depGen := Matrix.of fun i j ↦ (pz.depGen i j : ℝ)
        indepGen := Matrix.of fun i j ↦ (pz.indepGen i j : ℝ)
        exp := pz.exp } := rfl

@[simp, grind =]
lemma toReal_center {n r h q : ℕ} (pz : RatPolynomialZonotope n r h q) :
    pz.toReal.center = fun i ↦ (pz.center i : ℝ) := rfl

@[simp, grind =]
lemma toReal_depGen {n r h q : ℕ} (pz : RatPolynomialZonotope n r h q) :
    pz.toReal.depGen = Matrix.of fun i j ↦ (pz.depGen i j : ℝ) := rfl

@[simp, grind =]
lemma toReal_indepGen {n r h q : ℕ} (pz : RatPolynomialZonotope n r h q) :
    pz.toReal.indepGen = Matrix.of fun i j ↦ (pz.indepGen i j : ℝ) := rfl

@[simp, grind =]
lemma toReal_exp {n r h q : ℕ} (pz : RatPolynomialZonotope n r h q) :
    pz.toReal.exp = pz.exp := rfl

end RatPolynomialZonotope

/-- Decision instance for linear optimization over a rational polynomial zonotope: asks whether
$\inf_{x \in \mathcal{PZ}} x^T d \le \mathrm{rhs}$. -/
@[ext]
structure PZOptInstance where
  /-- Ambient space dimension `n`. -/
  numVars : ℕ
  /-- Number of dependent factors `r`. -/
  numDepFactors : ℕ
  /-- Number of dependent generators `h`. -/
  numDepGens : ℕ
  /-- Number of independent generators `q`. -/
  numIndepGens : ℕ
  /-- Rational polynomial zonotope $\mathcal{PZ}$. -/
  pz : RatPolynomialZonotope numVars numDepFactors numDepGens numIndepGens
  /-- Rational linear objective direction $d \in \mathbb{Q}^n$. -/
  dir : Fin numVars → ℚ
  /-- Rational upper-bound threshold. -/
  rhs : ℚ

/-- Token sequence encoding all dimensions, rational matrices/vectors, and integer exponents of
`I : PZOptInstance`. -/
def pzOptTokens (I : PZOptInstance) : List (List Bool) :=
  [List.replicate I.numVars true, List.replicate I.numDepFactors true,
   List.replicate I.numDepGens true, List.replicate I.numIndepGens true] ++
  ((List.finRange I.numVars).flatMap fun l ↦
    [sgnBits (I.pz.center l).num, natBits (I.pz.center l).den]) ++
  ((List.finRange I.numVars).flatMap fun l ↦
    (List.finRange I.numDepGens).flatMap fun i ↦
      [sgnBits (I.pz.depGen l i).num, natBits (I.pz.depGen l i).den]) ++
  ((List.finRange I.numVars).flatMap fun l ↦
    (List.finRange I.numIndepGens).flatMap fun j ↦
      [sgnBits (I.pz.indepGen l j).num, natBits (I.pz.indepGen l j).den]) ++
  ((List.finRange I.numDepFactors).flatMap fun k ↦
    (List.finRange I.numDepGens).map fun i ↦ natBits (I.pz.exp k i)) ++
  ((List.finRange I.numVars).flatMap fun l ↦
    [sgnBits (I.dir l).num, natBits (I.dir l).den]) ++
  [sgnBits I.rhs.num, natBits I.rhs.den]

lemma pzOptTokens_def (I : PZOptInstance) :
    pzOptTokens I =
      [List.replicate I.numVars true, List.replicate I.numDepFactors true,
       List.replicate I.numDepGens true, List.replicate I.numIndepGens true] ++
      ((List.finRange I.numVars).flatMap fun l ↦
        [sgnBits (I.pz.center l).num, natBits (I.pz.center l).den]) ++
      ((List.finRange I.numVars).flatMap fun l ↦
        (List.finRange I.numDepGens).flatMap fun i ↦
          [sgnBits (I.pz.depGen l i).num, natBits (I.pz.depGen l i).den]) ++
      ((List.finRange I.numVars).flatMap fun l ↦
        (List.finRange I.numIndepGens).flatMap fun j ↦
          [sgnBits (I.pz.indepGen l j).num, natBits (I.pz.indepGen l j).den]) ++
      ((List.finRange I.numDepFactors).flatMap fun k ↦
        (List.finRange I.numDepGens).map fun i ↦ natBits (I.pz.exp k i)) ++
      ((List.finRange I.numVars).flatMap fun l ↦
        [sgnBits (I.dir l).num, natBits (I.dir l).den]) ++
      [sgnBits I.rhs.num, natBits I.rhs.den] := rfl

/-- Canonical finite-alphabet encoding `PZOptInstance → List (Bool ⊕ Unit)`. -/
def encodePZOptInstance (I : PZOptInstance) : List (Bool ⊕ Unit) :=
  encodeListBits (pzOptTokens I)

lemma encodePZOptInstance_def (I : PZOptInstance) :
    encodePZOptInstance I = encodeListBits (pzOptTokens I) := rfl

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma length_flatMap_finRange {α : Type*} (m c : ℕ) (f : Fin m → List α)
    (hf : ∀ x, (f x).length = c) : ((List.finRange m).flatMap f).length = m * c := by
  rw [List.length_flatMap, List.map_congr_left (fun x _ ↦ hf x), List.map_const',
    List.sum_replicate, List.length_finRange, smul_eq_mul]

private lemma mul_add_lt_mul {a m b c : ℕ} (ha : a < m) (hb : b < c) : a * c + b < m * c := by
  have h1 : (a + 1) * c ≤ m * c := Nat.mul_le_mul_right c ha; rw [Nat.add_one_mul] at h1; omega

private lemma getD_flatMap_finRange {α : Type*} (m c : ℕ) (f : Fin m → List α)
    (hf : ∀ x, (f x).length = c) (d : α) (x : Fin m) {j : ℕ} (hj : j < c) :
    ((List.finRange m).flatMap f).getD (x.1 * c + j) d = (f x).getD j d := by
  rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const hf _ x.1 j hj]
  simp [x.2, List.getD_eq_getElem?_getD]

private lemma getD_flatMap2 {α : Type*} (m r : ℕ) (f : Fin m → Fin r → List α)
    (hf : ∀ x y, (f x y).length = 2) (d : α) (x : Fin m) (y : Fin r) {b : ℕ} (hb : b < 2) :
    ((List.finRange m).flatMap fun u ↦ (List.finRange r).flatMap fun v ↦ f u v).getD
      (2 * (x.1 * r + y.1) + b) d = (f x y).getD b d := by
  have hrow : ∀ u, ((List.finRange r).flatMap fun v ↦ f u v).length = r * 2 :=
    fun u ↦ length_flatMap_finRange r 2 (f u) (hf u)
  rw [show 2 * (x.1 * r + y.1) + b = x.1 * (r * 2) + (y.1 * 2 + b) by ring,
    getD_flatMap_finRange m (r * 2) _ hrow d x (mul_add_lt_mul y.2 hb),
    getD_flatMap_finRange r 2 (f x) (hf x) d y hb]

private lemma getD_append_left {α : Type*} (P Q : List α) (d : α) {k : ℕ}
    (hk : k < P.length) : (P ++ Q).getD k d = P.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getD_append_right {α : Type*} (P Q : List α) (d : α) {pLen k : ℕ}
    (hP : P.length = pLen) : (P ++ Q).getD (pLen + k) d = Q.getD k d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [hP]; omega), hP, Nat.add_sub_cancel_left]

private lemma pzOptTokens_getD_all (I : PZOptInstance) :
    let n := I.numVars; let r := I.numDepFactors; let h := I.numDepGens; let q := I.numIndepGens
    let bDep := 4 + 2 * n; let bInd := bDep + 2 * n * h
    let bExp := bInd + 2 * n * q; let bDir := bExp + r * h; let bRhs := bDir + 2 * n
    ((pzOptTokens I).getD 0 [] = List.replicate n true ∧
     (pzOptTokens I).getD 1 [] = List.replicate r true ∧
     (pzOptTokens I).getD 2 [] = List.replicate h true ∧
     (pzOptTokens I).getD 3 [] = List.replicate q true) ∧
    (∀ l : Fin n,
      (pzOptTokens I).getD (4 + 2 * l.1) [] = sgnBits (I.pz.center l).num ∧
      (pzOptTokens I).getD (4 + 2 * l.1 + 1) [] = natBits (I.pz.center l).den) ∧
    (∀ (l : Fin n) (i : Fin h),
      (pzOptTokens I).getD (bDep + 2 * (l.1 * h + i.1)) [] = sgnBits (I.pz.depGen l i).num ∧
      (pzOptTokens I).getD (bDep + 2 * (l.1 * h + i.1) + 1) [] = natBits (I.pz.depGen l i).den) ∧
    (∀ (l : Fin n) (j : Fin q),
      (pzOptTokens I).getD (bInd + 2 * (l.1 * q + j.1)) [] = sgnBits (I.pz.indepGen l j).num ∧
      (pzOptTokens I).getD (bInd + 2 * (l.1 * q + j.1) + 1) [] =
        natBits (I.pz.indepGen l j).den) ∧
    (∀ (k : Fin r) (i : Fin h),
      (pzOptTokens I).getD (bExp + (k.1 * h + i.1)) [] = natBits (I.pz.exp k i)) ∧
    (∀ l : Fin n,
      (pzOptTokens I).getD (bDir + 2 * l.1) [] = sgnBits (I.dir l).num ∧
      (pzOptTokens I).getD (bDir + 2 * l.1 + 1) [] = natBits (I.dir l).den) ∧
    ((pzOptTokens I).getD bRhs [] = sgnBits I.rhs.num ∧
     (pzOptTokens I).getD (bRhs + 1) [] = natBits I.rhs.den) := by
  intro n r h q bDep bInd bExp bDir bRhs
  let B0 := [List.replicate n true, List.replicate r true, List.replicate h true,
    List.replicate q true]
  let B1 := (List.finRange n).flatMap fun l ↦
    [sgnBits (I.pz.center l).num, natBits (I.pz.center l).den]
  let B2 := (List.finRange n).flatMap fun l ↦ (List.finRange h).flatMap fun i ↦
    [sgnBits (I.pz.depGen l i).num, natBits (I.pz.depGen l i).den]
  let B3 := (List.finRange n).flatMap fun l ↦ (List.finRange q).flatMap fun j ↦
    [sgnBits (I.pz.indepGen l j).num, natBits (I.pz.indepGen l j).den]
  let B4 := (List.finRange r).flatMap fun k ↦ (List.finRange h).map fun i ↦
    natBits (I.pz.exp k i)
  let B5 := (List.finRange n).flatMap fun l ↦ [sgnBits (I.dir l).num, natBits (I.dir l).den]
  let B6 := [sgnBits I.rhs.num, natBits I.rhs.den]
  have h0 : B0.length = 4 := rfl
  have h1 : B1.length = n * 2 := length_flatMap_finRange _ 2 _ fun _ ↦ rfl
  have h2 : B2.length = n * (h * 2) :=
    length_flatMap_finRange _ _ _ fun _ ↦ length_flatMap_finRange _ 2 _ fun _ ↦ rfl
  have h3 : B3.length = n * (q * 2) :=
    length_flatMap_finRange _ _ _ fun _ ↦ length_flatMap_finRange _ 2 _ fun _ ↦ rfl
  have h4 : B4.length = r * h := length_flatMap_finRange _ _ _ fun _ ↦ by simp
  have h5 : B5.length = n * 2 := length_flatMap_finRange _ 2 _ fun _ ↦ rfl
  have hcat : pzOptTokens I = B0 ++ (B1 ++ (B2 ++ (B3 ++ (B4 ++ (B5 ++ B6))))) := by
    simp only [pzOptTokens, List.append_assoc]; rfl
  rw [hcat]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun l ↦ ⟨?_, ?_⟩, fun l i ↦ ⟨?_, ?_⟩, fun l j ↦ ⟨?_, ?_⟩,
    fun k i ↦ ?_, fun l ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [getD_append_left B0 _ [] (by rw [h0]; omega)]; rfl
  · rw [getD_append_left B0 _ [] (by rw [h0]; omega)]; rfl
  · rw [getD_append_left B0 _ [] (by rw [h0]; omega)]; rfl
  · rw [getD_append_left B0 _ [] (by rw [h0]; omega)]; rfl
  · rw [show 4 + 2 * l.1 = 4 + (l.1 * 2 + 0) by ring, getD_append_right B0 _ [] h0,
      getD_append_left B1 _ [] (by rw [h1]; exact mul_add_lt_mul l.2 (by omega)),
      getD_flatMap_finRange _ 2 _ (fun _ ↦ rfl) [] l (by omega)]; rfl
  · rw [show 4 + 2 * l.1 + 1 = 4 + (l.1 * 2 + 1) by ring, getD_append_right B0 _ [] h0,
      getD_append_left B1 _ [] (by rw [h1]; exact mul_add_lt_mul l.2 (by omega)),
      getD_flatMap_finRange _ 2 _ (fun _ ↦ rfl) [] l (by omega)]; rfl
  · rw [show bDep + 2 * (l.1 * h + i.1) = 4 + (n * 2 + (2 * (l.1 * h + i.1) + 0)) by
        dsimp only [bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1,
      getD_append_left B2 _ [] (by rw [h2]; nlinarith [l.2, i.2]),
      getD_flatMap2 _ _ _ (fun _ _ ↦ rfl) [] l i (by omega)]; rfl
  · rw [show bDep + 2 * (l.1 * h + i.1) + 1 = 4 + (n * 2 + (2 * (l.1 * h + i.1) + 1)) by
        dsimp only [bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1,
      getD_append_left B2 _ [] (by rw [h2]; nlinarith [l.2, i.2]),
      getD_flatMap2 _ _ _ (fun _ _ ↦ rfl) [] l i (by omega)]; rfl
  · rw [show bInd + 2 * (l.1 * q + j.1) =
        4 + (n * 2 + (n * (h * 2) + (2 * (l.1 * q + j.1) + 0))) by
        dsimp only [bInd, bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1, getD_append_right B2 _ [] h2,
      getD_append_left B3 _ [] (by rw [h3]; nlinarith [l.2, j.2]),
      getD_flatMap2 _ _ _ (fun _ _ ↦ rfl) [] l j (by omega)]; rfl
  · rw [show bInd + 2 * (l.1 * q + j.1) + 1 =
        4 + (n * 2 + (n * (h * 2) + (2 * (l.1 * q + j.1) + 1))) by
        dsimp only [bInd, bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1, getD_append_right B2 _ [] h2,
      getD_append_left B3 _ [] (by rw [h3]; nlinarith [l.2, j.2]),
      getD_flatMap2 _ _ _ (fun _ _ ↦ rfl) [] l j (by omega)]; rfl
  · rw [show bExp + (k.1 * h + i.1) =
        4 + (n * 2 + (n * (h * 2) + (n * (q * 2) + (k.1 * h + i.1)))) by
        dsimp only [bExp, bInd, bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1, getD_append_right B2 _ [] h2,
      getD_append_right B3 _ [] h3,
      getD_append_left B4 _ [] (by rw [h4]; exact mul_add_lt_mul k.2 i.2),
      getD_flatMap_finRange _ _ _ (fun _ ↦ by simp) [] k i.2]
    simp [List.getD_eq_getElem?_getD, i.2]
  · rw [show bDir + 2 * l.1 =
        4 + (n * 2 + (n * (h * 2) + (n * (q * 2) + (r * h + (l.1 * 2 + 0))))) by
        dsimp only [bDir, bExp, bInd, bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1, getD_append_right B2 _ [] h2,
      getD_append_right B3 _ [] h3, getD_append_right B4 _ [] h4,
      getD_append_left B5 _ [] (by rw [h5]; exact mul_add_lt_mul l.2 (by omega)),
      getD_flatMap_finRange _ 2 _ (fun _ ↦ rfl) [] l (by omega)]; rfl
  · rw [show bDir + 2 * l.1 + 1 =
        4 + (n * 2 + (n * (h * 2) + (n * (q * 2) + (r * h + (l.1 * 2 + 1))))) by
        dsimp only [bDir, bExp, bInd, bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1, getD_append_right B2 _ [] h2,
      getD_append_right B3 _ [] h3, getD_append_right B4 _ [] h4,
      getD_append_left B5 _ [] (by rw [h5]; exact mul_add_lt_mul l.2 (by omega)),
      getD_flatMap_finRange _ 2 _ (fun _ ↦ rfl) [] l (by omega)]; rfl
  · rw [show bRhs = 4 + (n * 2 + (n * (h * 2) + (n * (q * 2) + (r * h + (n * 2 + 0))))) by
        dsimp only [bRhs, bDir, bExp, bInd, bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1, getD_append_right B2 _ [] h2,
      getD_append_right B3 _ [] h3, getD_append_right B4 _ [] h4,
      getD_append_right B5 _ [] h5]; rfl
  · rw [show bRhs + 1 = 4 + (n * 2 + (n * (h * 2) + (n * (q * 2) + (r * h + (n * 2 + 1))))) by
        dsimp only [bRhs, bDir, bExp, bInd, bDep]; ring,
      getD_append_right B0 _ [] h0, getD_append_right B1 _ [] h1, getD_append_right B2 _ [] h2,
      getD_append_right B3 _ [] h3, getD_append_right B4 _ [] h4,
      getD_append_right B5 _ [] h5]; rfl

private lemma dim_eq_of_getD {L₁ L₂ : List (List Bool)} (h : L₁ = L₂) (idx n₁ n₂ : ℕ)
    (h1 : L₁.getD idx [] = List.replicate n₁ true)
    (h2 : L₂.getD idx [] = List.replicate n₂ true) : n₁ = n₂ := by
  have hc := congrArg (fun L : List (List Bool) ↦ (L.getD idx []).length) h
  rw [h1, h2] at hc; simpa using hc

private lemma rat_eq_of_getD {L₁ L₂ : List (List Bool)} (htok : L₁ = L₂) {i₁ i₂ : ℕ} {x y : ℚ}
    (h1n : L₁.getD i₁ [] = sgnBits x.num) (h1d : L₁.getD (i₁ + 1) [] = natBits x.den)
    (h2n : L₂.getD i₂ [] = sgnBits y.num) (h2d : L₂.getD (i₂ + 1) [] = natBits y.den)
    (hi : i₁ = i₂) : x = y := by
  subst hi htok
  exact Rat.ext (sgnBits_injective (h1n.symm.trans h2n)) (natBits_injective (h1d.symm.trans h2d))

/-- `encodePZOptInstance` is injective on `PZOptInstance`. -/
theorem encodePZOptInstance_injective : Function.Injective encodePZOptInstance := by
  rintro ⟨n₁, r₁, h₁, q₁, pz₁, dir₁, rhs₁⟩ ⟨n₂, r₂, h₂, q₂, pz₂, dir₂, rhs₂⟩ h
  have htok := encodeListBits_injective h
  have hd1 := (pzOptTokens_getD_all ⟨n₁, r₁, h₁, q₁, pz₁, dir₁, rhs₁⟩).1
  have hd2 := (pzOptTokens_getD_all ⟨n₂, r₂, h₂, q₂, pz₂, dir₂, rhs₂⟩).1
  obtain rfl : n₁ = n₂ := dim_eq_of_getD htok 0 _ _ hd1.1 hd2.1
  obtain rfl : r₁ = r₂ := dim_eq_of_getD htok 1 _ _ hd1.2.1 hd2.2.1
  obtain rfl : h₁ = h₂ := dim_eq_of_getD htok 2 _ _ hd1.2.2.1 hd2.2.2.1
  obtain rfl : q₁ = q₂ := dim_eq_of_getD htok 3 _ _ hd1.2.2.2 hd2.2.2.2
  let I₁ : PZOptInstance := ⟨n₁, r₁, h₁, q₁, pz₁, dir₁, rhs₁⟩
  let I₂ : PZOptInstance := ⟨n₁, r₁, h₁, q₁, pz₂, dir₂, rhs₂⟩
  change pzOptTokens I₁ = pzOptTokens I₂ at htok
  have g1 := pzOptTokens_getD_all I₁; have g2 := pzOptTokens_getD_all I₂
  have hpz : pz₁ = pz₂ := by
    ext l
    · exact rat_eq_of_getD htok (g1.2.1 l).1 (g1.2.1 l).2 (g2.2.1 l).1 (g2.2.1 l).2 rfl
    · rename_i i
      exact rat_eq_of_getD htok (g1.2.2.1 l i).1 (g1.2.2.1 l i).2
        (g2.2.2.1 l i).1 (g2.2.2.1 l i).2 rfl
    · rename_i j
      exact rat_eq_of_getD htok (g1.2.2.2.1 l j).1 (g1.2.2.2.1 l j).2
        (g2.2.2.2.1 l j).1 (g2.2.2.2.1 l j).2 rfl
    · rename_i i
      exact natBits_injective (Eq.trans (g1.2.2.2.2.1 l i).symm
        ((congrArg (fun L : List (List Bool) ↦ L.getD _ []) htok).trans (g2.2.2.2.2.1 l i)))
  have hdir : dir₁ = dir₂ := funext fun l ↦ rat_eq_of_getD htok
    (g1.2.2.2.2.2.1 l).1 (g1.2.2.2.2.2.1 l).2 (g2.2.2.2.2.2.1 l).1 (g2.2.2.2.2.2.1 l).2 rfl
  have hrhs : rhs₁ = rhs₂ := rat_eq_of_getD htok
    g1.2.2.2.2.2.2.1 g1.2.2.2.2.2.2.2 g2.2.2.2.2.2.2.1 g2.2.2.2.2.2.2.2 rfl
  subst hpz hdir hrhs; rfl

/-- Bilinear polynomial zonotope linear optimization decision language: instances `I` whose
polynomial zonotope is bilinear and satisfies $\inf_{x \in \mathcal{PZ}} x^T d \le \mathrm{rhs}$. -/
def bilinearPZOptLanguage : Set PZOptInstance :=
  {I | I.pz.toReal.IsBilinear ∧
    sInf ((fun x ↦ dotProduct x (Rat.cast ∘ I.dir)) '' I.pz.toReal.toSet) ≤ (I.rhs : ℝ)}

lemma bilinearPZOptLanguage_def :
    bilinearPZOptLanguage =
      {I : PZOptInstance | I.pz.toReal.IsBilinear ∧
        sInf ((fun x ↦ dotProduct x (Rat.cast ∘ I.dir)) '' I.pz.toReal.toSet) ≤ (I.rhs : ℝ)} :=
  rfl

@[simp, grind =]
lemma mem_bilinearPZOptLanguage_iff {I : PZOptInstance} :
    I ∈ bilinearPZOptLanguage ↔
      I.pz.toReal.IsBilinear ∧
        sInf ((fun x ↦ dotProduct x (Rat.cast ∘ I.dir)) '' I.pz.toReal.toSet) ≤ (I.rhs : ℝ) :=
  Iff.rfl

/-! ### Section 2: Polynomial-Time Verifier and $\mathrm{NP}$ Membership -/

private def evalBilinearCornerQ (I : PZOptInstance) (w : List Bool) : ℚ :=
  (∑ l : Fin I.numVars, I.pz.center l * I.dir l) -
    (∑ j : Fin I.numIndepGens, |∑ l : Fin I.numVars, I.pz.indepGen l j * I.dir l|) +
    (∑ i : Fin I.numDepGens, (∑ l : Fin I.numVars, I.pz.depGen l i * I.dir l) *
      (if (((List.range I.numDepFactors).filter fun k ↦
        (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
          !(w.getD k false)).length % 2 = 1) then (-1 : ℚ) else 1))

private lemma corner_monomial_eq_negPow (r : ℕ) (e : Fin r → ℕ) (he : ∀ k, e k ≤ 1)
    (w : List Bool) :
    (∏ k : Fin r, (if w.getD k.1 false then (1 : ℝ) else -1) ^ e k) =
      (((if (((List.range r).filter fun k ↦
        (if hk : k < r then decide (e ⟨k, hk⟩ ≠ 0) else false) &&
          !(w.getD k false)).length % 2 = 1) then (-1 : ℚ) else 1 : ℚ) : ℝ)) := by
  let P : Fin r → Bool := fun k ↦ decide (e k ≠ 0) && !(w.getD k.1 false)
  have hterm : ∀ k : Fin r,
      (if w.getD k.1 false then (1 : ℝ) else -1) ^ e k = if P k then -1 else 1 := fun k ↦ by
    have hk1 := he k
    rcases (by omega : e k = 0 ∨ e k = 1) with hk0 | hk1'
    · simp [P, hk0]
    · cases hwk : w.getD k.1 false <;>
        · simp only [List.getD_eq_getElem?_getD] at hwk; simp [P, hk1', hwk]
  have hprod : (∏ k : Fin r, if P k then (-1 : ℝ) else 1) =
      if ((Finset.univ : Finset (Fin r)).filter fun k ↦ P k = true).card % 2 = 1
      then (-1 : ℝ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, neg_one_pow_eq_ite]
    simp only [Nat.even_iff]
    by_cases hmod : ((Finset.univ : Finset (Fin r)).filter fun k ↦ P k = true).card % 2 = 1
    · simp [hmod]
    · have hev : ((Finset.univ : Finset (Fin r)).filter fun k ↦ P k = true).card % 2 = 0 :=
        by omega
      simp [hev]
  have hcnt : ((List.range r).filter fun k ↦
      (if hk : k < r then decide (e ⟨k, hk⟩ ≠ 0) else false) && !(w.getD k false)).length =
      ((Finset.univ : Finset (Fin r)).filter fun k ↦ P k = true).card := by
    have hmap : List.range r = (List.finRange r).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmap, List.filter_map, List.length_map]
    have hflt : ((List.finRange r).filter ((fun k ↦
        (if hk : k < r then decide (e ⟨k, hk⟩ ≠ 0) else false) && !(w.getD k false)) ∘ Fin.val)) =
        (List.finRange r).filter P :=
      List.filter_congr fun k _ ↦ by simp [P, k.2]
    rw [hflt, ← List.toFinset_card_of_nodup ((List.nodup_finRange r).filter P)]
    congr 1; ext k; simp [P]
  simp_rw [hterm]; rw [hprod, hcnt]; split_ifs <;> simp

private lemma real_corner_obj_eq_cast (I : PZOptInstance) (hbil : I.pz.toReal.IsBilinear)
    (w : List Bool) :
    let d : Fin I.numVars → ℝ := Rat.cast ∘ I.dir
    let α : Fin I.numDepFactors → ℝ := fun k ↦ if w.getD k.1 false then 1 else -1
    dotProduct I.pz.toReal.center d -
      ∑ j : Fin I.numIndepGens, |dotProduct (I.pz.toReal.indepCol j) d| +
      ∑ i : Fin I.numDepGens, dotProduct (I.pz.toReal.depCol i) d * I.pz.toReal.monomial α i =
      (evalBilinearCornerQ I w : ℝ) := by
  intro d α
  have hc : dotProduct I.pz.toReal.center d =
      ((∑ l : Fin I.numVars, I.pz.center l * I.dir l : ℚ) : ℝ) := by simp [dotProduct, d]
  have hi : (∑ j : Fin I.numIndepGens, |dotProduct (I.pz.toReal.indepCol j) d|) =
      ((∑ j : Fin I.numIndepGens, |∑ l : Fin I.numVars, I.pz.indepGen l j * I.dir l| : ℚ) : ℝ) := by
    simp [dotProduct, d]
  have hd : (∑ i : Fin I.numDepGens,
      dotProduct (I.pz.toReal.depCol i) d * I.pz.toReal.monomial α i) =
      ((∑ i : Fin I.numDepGens, (∑ l : Fin I.numVars, I.pz.depGen l i * I.dir l) *
        (if (((List.range I.numDepFactors).filter fun k ↦
          (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
            !(w.getD k false)).length % 2 = 1) then (-1 : ℚ) else 1) : ℚ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (by simp [dotProduct, d]) ?_
    rw [PolynomialZonotope.monomial_def]
    exact corner_monomial_eq_negPow I.numDepFactors (fun k ↦ I.pz.exp k i) (fun k ↦ hbil.1 k i) w
  rw [hc, hi, hd]; dsimp only [evalBilinearCornerQ]; push_cast; ring

private lemma bilinear_sInf_le_iff_exists_bits (I : PZOptInstance) (hbil : I.pz.toReal.IsBilinear) :
    sInf ((fun x ↦ dotProduct x (Rat.cast ∘ I.dir)) '' I.pz.toReal.toSet) ≤ (I.rhs : ℝ) ↔
      ∃ w : List Bool, w.length = I.numDepFactors ∧ evalBilinearCornerQ I w ≤ I.rhs := by
  rw [hbil.sInf_dotProduct_eq (Rat.cast ∘ I.dir)]
  let d : Fin I.numVars → ℝ := Rat.cast ∘ I.dir
  let F : (Fin I.numDepFactors → ℝ) → ℝ := fun α ↦
    ∑ i : Fin I.numDepGens, dotProduct (I.pz.toReal.depCol i) d * I.pz.toReal.monomial α i
  let g : (Fin I.numDepFactors → Bool) → (Fin I.numDepFactors → ℝ) :=
    fun c k ↦ if c k then 1 else -1
  have himg : unitCorners I.numDepFactors = Set.range g := by
    ext α; simp only [mem_unitCorners_iff, Set.mem_range]
    exact ⟨fun hα ↦ ⟨fun k ↦ decide (α k = 1), funext fun k ↦ by
        dsimp only [g]; rcases hα k with h | h
        · simp [h]; norm_num
        · simp [h]⟩,
      fun ⟨c, hc⟩ k ↦ by rw [← hc]; cases hck : c k <;> simp [g, hck]⟩
  have hfin : (F '' unitCorners I.numDepFactors).Finite := by
    rw [himg, ← Set.range_comp]; exact Set.finite_range (F ∘ g)
  have hne : (F '' unitCorners I.numDepFactors).Nonempty :=
    (unitCorners_nonempty I.numDepFactors).image F
  constructor
  · intro hle
    obtain ⟨α, hα, hmin⟩ := IsClosed.csInf_mem hfin.isClosed hne hfin.bddBelow
    let w : List Bool := (List.finRange I.numDepFactors).map fun k ↦ decide (α k = 1)
    have hα_eq : (fun k : Fin I.numDepFactors ↦ if w.getD k.1 false then (1 : ℝ) else -1) = α := by
      ext k
      have hget : w.getD k.1 false = decide (α k = 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w])]; simp [w]
      rw [hget]; rcases hα k with hk | hk
      · rw [hk]; have hne : ((-1 : ℝ) = 1) ↔ False := by norm_num
        simp [hne]
      · rw [hk]; simp
    have hobj := real_corner_obj_eq_cast I hbil w
    dsimp only at hobj; rw [hα_eq] at hobj
    refine ⟨w, by simp [w], Rat.cast_le (K := ℝ).mp ?_⟩
    dsimp only [F, d] at hmin hle; rw [← hobj, hmin]; exact hle
  · rintro ⟨w, _, hle⟩
    let α : Fin I.numDepFactors → ℝ := fun k ↦ if w.getD k.1 false then 1 else -1
    have hcs := csInf_le hfin.bddBelow ⟨α, fun k ↦ by dsimp only [α]; split_ifs <;> simp, rfl⟩
    have hobj := real_corner_obj_eq_cast I hbil w
    have hleR : (evalBilinearCornerQ I w : ℝ) ≤ (I.rhs : ℝ) := Rat.cast_le.mpr hle
    dsimp only [F, α, d] at hcs hobj ⊢; linarith

private def verifyTerm (w : List Bool) (xsU : List (Bool ⊕ Unit))
    (n r h q baseDep baseIndep baseExp baseDir j : ℕ) : List Bool :=
  let colOff := if j = 0 then 4 else if j < 1 + q then baseIndep + 2 * (j - 1)
    else baseDep + 2 * (j - 1 - q)
  let stride := if j = 0 then 2 else if j < 1 + q then 2 * q else 2 * h
  let d := dotCol xsU colOff stride baseDir n
  if j = 0 then d else if j < 1 + q then fracNeg (fracAbs d)
  else
    let i := j - 1 - q
    let negCnt := ((List.range r).filter fun k ↦
      !(Scheduling.binLe (extractTok xsU (baseExp + (k * h + i))) []) &&
        !(w.getD k false)).length
    if negCnt % 2 == 1 then fracNeg d else d

private def verifyTermAt (z : List (Bool ⊕ Unit) × List Bool) (j : ℕ) : List Bool :=
  let n := (extractTok z.1 0).length; let r := (extractTok z.1 1).length
  let h := (extractTok z.1 2).length; let q := (extractTok z.1 3).length
  let baseDep := 4 + 2 * n; let baseIndep := baseDep + 2 * n * h
  let baseExp := baseIndep + 2 * n * q; let baseDir := baseExp + r * h
  verifyTerm z.2 z.1 n r h q baseDep baseIndep baseExp baseDir j

private def verifyBilinearPZOptAux (xs : List (Bool ⊕ Unit)) (w : List Bool) : Bool :=
  let n := (extractTok xs 0).length; let r := (extractTok xs 1).length
  let h := (extractTok xs 2).length; let q := (extractTok xs 3).length
  let baseDep := 4 + 2 * n; let baseIndep := baseDep + 2 * n * h
  let baseExp := baseIndep + 2 * n * q; let baseDir := baseExp + r * h
  let baseRhs := baseDir + 2 * n
  let chkExp1 := (List.range r).all fun k ↦ (List.range h).all fun i ↦
    Scheduling.binLe (extractTok xs (baseExp + (k * h + i))) [true]
  let chkExp2 := (List.range h).all fun i ↦ decide (((List.range r).filter fun k ↦
    !(Scheduling.binLe (extractTok xs (baseExp + (k * h + i))) [])).length = 2)
  let chkW := decide (w.length = r)
  let totalObj := fracIterAdd (fun _ ↦ fracZero)
    (fun (z, j) ↦ verifyTermAt z j)
    (fun z ↦ 1 + (extractTok z.1 3).length + (extractTok z.1 2).length) (xs, w)
  chkExp1 && chkExp2 && chkW && fracLe totalObj (tokFrac xs baseRhs)

private def verifyBilinearPZOpt (p : PZOptInstance × List Bool) : Bool :=
  verifyBilinearPZOptAux (encodePZOptInstance p.1) p.2

private lemma verifyTerm_bound (w : List Bool) (xsU : List (Bool ⊕ Unit))
    (n r h q baseDep baseIndep baseExp baseDir j : ℕ) :
    ∃ u v, verifyTerm w xsU n r h q baseDep baseIndep baseExp baseDir j = packFrac u v ∧
      fracBound (verifyTerm w xsU n r h q baseDep baseIndep baseExp baseDir j) ≤
        2 + n * (2 * (3 * xsU.length + 4) + 2) + 2 := by
  dsimp only [verifyTerm]
  set colOff := if j = 0 then 4 else if j < 1 + q then baseIndep + 2 * (j - 1)
    else baseDep + 2 * (j - 1 - q)
  set stride := if j = 0 then 2 else if j < 1 + q then 2 * q else 2 * h
  obtain ⟨u, v, huv, hb⟩ := dotCol_bound xsU colOff stride baseDir n
  split_ifs
  · exact ⟨u, v, huv, by omega⟩
  · have ha := fracBound_fracAbs (dotCol xsU colOff stride baseDir n)
    have hn := fracBound_fracNeg (fracAbs (dotCol xsU colOff stride baseDir n))
    exact ⟨_, _, rfl, by omega⟩
  · have hn := fracBound_fracNeg (dotCol xsU colOff stride baseDir n)
    exact ⟨_, _, rfl, by omega⟩
  · exact ⟨u, v, huv, by omega⟩

private lemma verifyBilinearPZOptAux_eq_true_iff (I : PZOptInstance)
    (xs : List (Bool ⊕ Unit)) (hxs : xs = encodeListBits (pzOptTokens I)) (w : List Bool) :
    verifyBilinearPZOptAux xs w = true ↔
      I.pz.toReal.IsBilinear ∧ w.length = I.numDepFactors ∧ evalBilinearCornerQ I w ≤ I.rhs := by
  have g := pzOptTokens_getD_all I
  have hn : (extractTok xs 0).length = I.numVars := by
    rw [hxs, extractTok_encodeListBits, g.1.1, List.length_replicate]
  have hr : (extractTok xs 1).length = I.numDepFactors := by
    rw [hxs, extractTok_encodeListBits, g.1.2.1, List.length_replicate]
  have hh : (extractTok xs 2).length = I.numDepGens := by
    rw [hxs, extractTok_encodeListBits, g.1.2.2.1, List.length_replicate]
  have hq : (extractTok xs 3).length = I.numIndepGens := by
    rw [hxs, extractTok_encodeListBits, g.1.2.2.2, List.length_replicate]
  dsimp only [verifyBilinearPZOptAux]; rw [hn, hr, hh, hq]
  set baseDep := 4 + 2 * I.numVars; set baseIndep := baseDep + 2 * I.numVars * I.numDepGens
  set baseExp := baseIndep + 2 * I.numVars * I.numIndepGens
  set baseDir := baseExp + I.numDepFactors * I.numDepGens; set baseRhs := baseDir + 2 * I.numVars
  have hexp_tok : ∀ (k : Fin I.numDepFactors) (i : Fin I.numDepGens),
      extractTok xs (baseExp + (k.1 * I.numDepGens + i.1)) = natBits (I.pz.exp k i) := fun k i ↦ by
    rw [hxs, extractTok_encodeListBits]; exact g.2.2.2.2.1 k i
  have hchk1 : ((List.range I.numDepFactors).all fun k ↦ (List.range I.numDepGens).all fun i ↦
      Scheduling.binLe (extractTok xs (baseExp + (k * I.numDepGens + i))) [true]) = true ↔
      ∀ k i, I.pz.exp k i ≤ 1 := by
    simp only [List.all_eq_true, List.mem_range, Scheduling.binLe_eq_decide, decide_eq_true_eq]
    have h1 : Scheduling.binVal [true] = 1 := by simp
    exact ⟨fun h k i ↦ by
        have hk := h k.1 k.2 i.1 i.2; rwa [hexp_tok k i, binVal_natBits, h1] at hk,
      fun h k hk i hi ↦ by
        rw [hexp_tok ⟨k, hk⟩ ⟨i, hi⟩, binVal_natBits, h1]; exact h ⟨k, hk⟩ ⟨i, hi⟩⟩
  have hchk2 : (∀ k i, I.pz.exp k i ≤ 1) →
      (((List.range I.numDepGens).all fun i ↦ decide (((List.range I.numDepFactors).filter fun k ↦
        !(Scheduling.binLe (extractTok xs (baseExp + (k * I.numDepGens + i))) [])).length = 2)) =
        true ↔ ∀ i, ∑ k : Fin I.numDepFactors, I.pz.exp k i = 2) := by
    intro hle1
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq,
      Scheduling.binLe_eq_decide, Scheduling.binVal_nil, Nat.le_zero]
    have hcnt : ∀ i : Fin I.numDepGens, ((List.range I.numDepFactors).filter fun k ↦
        !decide (Scheduling.binVal
          (extractTok xs (baseExp + (k * I.numDepGens + i.1))) = 0)).length =
        ∑ k : Fin I.numDepFactors, I.pz.exp k i := fun i ↦ by
      have hmap : List.range I.numDepFactors = (List.finRange I.numDepFactors).map Fin.val :=
        List.ext_getElem (by simp) fun k hk _ ↦ by simp
      rw [hmap, List.filter_map, List.length_map]
      have hflt : ((List.finRange I.numDepFactors).filter
          ((fun k ↦ !decide (Scheduling.binVal
            (extractTok xs (baseExp + (k * I.numDepGens + i.1))) = 0)) ∘ Fin.val)) =
          (List.finRange I.numDepFactors).filter fun k : Fin I.numDepFactors ↦
            decide (I.pz.exp k i = 1) :=
        List.filter_congr fun k _ ↦ by
          dsimp only [Function.comp_apply]; rw [hexp_tok k i, binVal_natBits]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 k i) with h0 | h1
          · simp [h0]
          · simp [h1]
      rw [hflt, ← List.toFinset_card_of_nodup ((List.nodup_finRange I.numDepFactors).filter _)]
      have hset : ((List.finRange I.numDepFactors).filter
          fun k : Fin I.numDepFactors ↦ decide (I.pz.exp k i = 1)).toFinset =
          Finset.univ.filter fun k : Fin I.numDepFactors ↦ I.pz.exp k i = 1 := by ext k; simp
      rw [hset, Finset.card_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle1 k i) with h0 | h1
        · simp [h0]
        · simp [h1]
    exact ⟨fun h i ↦ (hcnt i).symm.trans (h i.1 i.2), fun h i hi ↦ (hcnt ⟨i, hi⟩).trans (h ⟨i, hi⟩)⟩
  let qTerm : ℕ → ℚ := fun j ↦
    if j = 0 then ∑ l : Fin I.numVars, I.pz.center l * I.dir l
    else if j < 1 + I.numIndepGens then
      if hj : j - 1 < I.numIndepGens then
        -|∑ l : Fin I.numVars, I.pz.indepGen l ⟨j - 1, hj⟩ * I.dir l|
      else 0
    else
      if hi : j - 1 - I.numIndepGens < I.numDepGens then
        let i : Fin I.numDepGens := ⟨j - 1 - I.numIndepGens, hi⟩
        (∑ l : Fin I.numVars, I.pz.depGen l i * I.dir l) *
          (if (((List.range I.numDepFactors).filter fun k ↦
            (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
              !(w.getD k false)).length % 2 = 1) then (-1 : ℚ) else 1)
      else 0
  have hterm_vf : ∀ j, j < 1 + I.numIndepGens + I.numDepGens →
      ValidFrac (verifyTerm w xs I.numVars I.numDepFactors I.numDepGens
        I.numIndepGens baseDep baseIndep baseExp baseDir j) (qTerm j) := by
    intro j hj; dsimp only [verifyTerm, qTerm]
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte]; rw [hxs]
      exact validFrac_dotCol (pzOptTokens I) 4 2 baseDir I.numVars I.pz.center I.dir
        (fun l ↦ by simpa [Nat.mul_comm] using g.2.1 l) g.2.2.2.2.2.1
    · by_cases hj1 : j < 1 + I.numIndepGens
      · have hj1' : j - 1 < I.numIndepGens := by omega
        simp only [hj0, hj1, ↓reduceIte, hj1', ↓reduceDIte]
        refine validFrac_neg (validFrac_abs ?_); rw [hxs]
        refine validFrac_dotCol (pzOptTokens I) (baseIndep + 2 * (j - 1))
          (2 * I.numIndepGens) baseDir I.numVars
          (fun l ↦ I.pz.indepGen l ⟨j - 1, hj1'⟩) I.dir (fun l ↦ ?_) g.2.2.2.2.2.1
        rw [show baseIndep + 2 * (j - 1) + l.1 * (2 * I.numIndepGens) =
          4 + 2 * I.numVars + 2 * I.numVars * I.numDepGens +
            2 * (l.1 * I.numIndepGens + (j - 1)) by dsimp only [baseIndep, baseDep]; ring]
        exact g.2.2.2.1 l ⟨j - 1, hj1'⟩
      · have hi' : j - 1 - I.numIndepGens < I.numDepGens := by omega
        simp only [hj0, hj1, ↓reduceIte, hi', ↓reduceDIte]
        let i : Fin I.numDepGens := ⟨j - 1 - I.numIndepGens, hi'⟩
        have hd : ValidFrac (dotCol xs (baseDep + 2 * (j - 1 - I.numIndepGens))
            (2 * I.numDepGens) baseDir I.numVars)
            (∑ l : Fin I.numVars, I.pz.depGen l i * I.dir l) := by
          rw [hxs]
          refine validFrac_dotCol (pzOptTokens I) (baseDep + 2 * (j - 1 - I.numIndepGens))
            (2 * I.numDepGens) baseDir I.numVars (fun l ↦ I.pz.depGen l i) I.dir
            (fun l ↦ ?_) g.2.2.2.2.2.1
          rw [show baseDep + 2 * (j - 1 - I.numIndepGens) + l.1 * (2 * I.numDepGens) =
            4 + 2 * I.numVars + 2 * (l.1 * I.numDepGens + i.1) by dsimp only [baseDep, i]; ring]
          exact g.2.2.1 l i
        have hflt : ((List.range I.numDepFactors).filter fun k ↦
            !(Scheduling.binLe (extractTok xs (baseExp + (k * I.numDepGens +
              (j - 1 - I.numIndepGens)))) []) && !(w.getD k false)) =
            ((List.range I.numDepFactors).filter fun k ↦
              (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
                !(w.getD k false)) := by
          refine List.filter_congr fun k hk ↦ ?_
          have hk' := List.mem_range.mp hk
          have htok_k := hexp_tok ⟨k, hk'⟩ i
          have hidx : (⟨k, hk'⟩ : Fin I.numDepFactors).1 * I.numDepGens + i.1 =
              k * I.numDepGens + (j - 1 - I.numIndepGens) := rfl
          have hle_eq : (!(Scheduling.binLe
              (extractTok xs (baseExp + (k * I.numDepGens + (j - 1 - I.numIndepGens)))) [])) =
              decide (I.pz.exp ⟨k, hk'⟩ i ≠ 0) := by
            rw [← hidx, htok_k, Scheduling.binLe_eq_decide, binVal_natBits, Scheduling.binVal_nil]
            simp
          rw [hle_eq]; simp only [hk', ↓reduceDIte]
        rw [hflt]
        by_cases hpar : ((List.range I.numDepFactors).filter fun k ↦
            (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
              !(w.getD k false)).length % 2 = 1
        · have hparB : (((List.range I.numDepFactors).filter fun k ↦
              (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
                !(w.getD k false)).length % 2 == 1) = true := beq_iff_eq.mpr hpar
          have hpar' : ((List.range I.numDepFactors).filter fun k ↦
              (if hk : k < I.numDepFactors then
                decide (I.pz.exp ⟨k, hk⟩ ⟨j - 1 - I.numIndepGens, hi'⟩ ≠ 0) else false) &&
                !(w.getD k false)).length % 2 = 1 := hpar
          simp only [hpar', hparB, ↓reduceIte, mul_neg_one]
          exact validFrac_neg hd
        · have hparB : (((List.range I.numDepFactors).filter fun k ↦
              (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
                !(w.getD k false)).length % 2 == 1) = false := beq_false_of_ne hpar
          have hpar' : ¬ ((List.range I.numDepFactors).filter fun k ↦
              (if hk : k < I.numDepFactors then
                decide (I.pz.exp ⟨k, hk⟩ ⟨j - 1 - I.numIndepGens, hi'⟩ ≠ 0) else false) &&
                !(w.getD k false)).length % 2 = 1 := hpar
          simp only [hpar', hparB, ↓reduceIte, mul_one]
          exact hd
  have htermAt_vf : ∀ j, j < 1 + (extractTok xs 3).length + (extractTok xs 2).length →
      ValidFrac (verifyTermAt (xs, w) j) (qTerm j) := fun j hj ↦ by
    rw [hq, hh] at hj
    have heq : verifyTermAt (xs, w) j = verifyTerm w xs I.numVars I.numDepFactors I.numDepGens
        I.numIndepGens baseDep baseIndep baseExp baseDir j := by
      simp only [verifyTermAt, hn, hr, hh, hq]; rfl
    exact heq ▸ hterm_vf j hj
  have htot : ValidFrac (fracIterAdd (fun _ ↦ fracZero)
      (fun (z, j) ↦ verifyTermAt z j)
      (fun z ↦ 1 + (extractTok z.1 3).length + (extractTok z.1 2).length) (xs, w))
      (evalBilinearCornerQ I w) := by
    have hsplit : (0 : ℚ) + ∑ j ∈ Finset.range
        ((fun z : List (Bool ⊕ Unit) × List Bool ↦
          1 + (extractTok z.1 3).length + (extractTok z.1 2).length) (xs, w)), qTerm j =
        evalBilinearCornerQ I w := by
      dsimp only; rw [hq, hh, zero_add, add_assoc, Finset.sum_range_add, Finset.sum_range_one,
        Finset.sum_range_add]
      have h0 : qTerm 0 = ∑ l : Fin I.numVars, I.pz.center l * I.dir l := by simp [qTerm]
      have h1 : (∑ x ∈ Finset.range I.numIndepGens, qTerm (1 + x)) =
          -(∑ j : Fin I.numIndepGens, |∑ l : Fin I.numVars, I.pz.indepGen l j * I.dir l|) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          have hlt : 1 + j.1 < 1 + I.numIndepGens := by omega
          simp [qTerm, hlt]
      have h2 : (∑ x ∈ Finset.range I.numDepGens, qTerm (1 + (I.numIndepGens + x))) =
          ∑ i : Fin I.numDepGens, (∑ l : Fin I.numVars, I.pz.depGen l i * I.dir l) *
            (if (((List.range I.numDepFactors).filter fun k ↦
              (if hk : k < I.numDepFactors then decide (I.pz.exp ⟨k, hk⟩ i ≠ 0) else false) &&
                !(w.getD k false)).length % 2 = 1) then (-1 : ℚ) else 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hlt : ¬ (1 + (I.numIndepGens + i.1) < 1 + I.numIndepGens) := by omega
          simp [qTerm, hlt, i.2]
      rw [h0, h1, h2]; dsimp only [evalBilinearCornerQ]; ring
    exact hsplit ▸ validFrac_fracIterAdd (fun _ ↦ fracZero) _ _ (xs, w) 0 qTerm
      validFrac_zero htermAt_vf
  have hrhs : ValidFrac (tokFrac xs baseRhs) I.rhs := by
    rw [hxs]; exact validFrac_tokFrac g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [hchk1, PolynomialZonotope.isBilinear_iff]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, hw⟩, hl⟩ ↦ ⟨⟨h1, (hchk2 h1).mp h2⟩, hw, (fracLe_iff htot hrhs).mp hl⟩,
    fun ⟨⟨h1, h2⟩, hw, hl⟩ ↦ ⟨⟨⟨h1, (hchk2 h1).mpr h2⟩, hw⟩, (fracLe_iff htot hrhs).mpr hl⟩⟩

section VerifierPoly
private abbrev idB : List Bool → List Bool := id
private abbrev idSU : List (Bool ⊕ Unit) → List (Bool ⊕ Unit) := id
private abbrev Poly {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :=
  ComputableInPolyTime ea eb f
private abbrev PolyN {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) := Poly ea unaryUnit f
private abbrev PolyB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) := Poly ea encodeBool f
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma vfst [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma vsnd [Finite αΓ] [Finite βΓ] : Poly (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma vconst [Finite αΓ] (b : β) : Poly ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma vadd {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma vmul {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma vsub {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x - g x) := (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma vmod {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyN ea (fun x ↦ f x % g x) := (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma vlt {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma veq {f g : α → ℕ} (hf : PolyN ea f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma vgetD {f : α → List Bool} {g : α → ℕ} (hf : Poly ea idB f) (hg : PolyN ea g) :
    PolyB ea (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma vlenB {f : α → List Bool} (hf : Poly ea idB f) :
    PolyN ea (fun x ↦ (f x).length) := hf.comp (computableInPolyTime_length idB)

private lemma poly_verifyTerm {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fw : α → List Bool} (hw : Poly ea idB fw)
    {fxs : α → List (Bool ⊕ Unit)} (hxs : Poly ea idSU fxs)
    {fn fr fh fq fbDep fbInd fbExp fbDir fj : α → ℕ}
    (hn : PolyN ea fn) (hr : PolyN ea fr) (hh : PolyN ea fh) (hq : PolyN ea fq)
    (hbDep : PolyN ea fbDep) (hbInd : PolyN ea fbInd)
    (hbExp : PolyN ea fbExp) (hbDir : PolyN ea fbDir) (hj : PolyN ea fj) :
    Poly ea idB fun x ↦ verifyTerm (fw x) (fxs x) (fn x) (fr x) (fh x) (fq x)
      (fbDep x) (fbInd x) (fbExp x) (fbDir x) (fj x) := by
  have hj0 := veq hj (vconst 0)
  have hj1 := vlt hj (vadd (vconst 1) hq)
  have hjU := vsub hj (vconst 1)
  have hjV := vsub hjU hq
  have hcolOff := ComputableInPolyTime.ite hj0 (vconst 4)
    (ComputableInPolyTime.ite hj1 (vadd hbInd (vmul (vconst 2) hjU))
      (vadd hbDep (vmul (vconst 2) hjV)))
  have hstride := ComputableInPolyTime.ite hj0 (vconst 2)
    (ComputableInPolyTime.ite hj1 (vmul (vconst 2) hq) (vmul (vconst 2) hh))
  have hdot := (hxs.prodMk (hcolOff.prodMk (hstride.prodMk
    (hbDir.prodMk hn)))).comp computableInPolyTime_dotCol
  have hnegBit :=
    ((computableInPolyTime_tokOf (vfst.comp hxs)
      (vadd (vfst.comp hbExp) (vadd (vmul vsnd (vfst.comp hh)) (vfst.comp hjV)))).prodMk
      (vconst [])).comp Scheduling.computableInPolyTime_binLe |>.not
  have hnegCnt := hr.count_lt (hnegBit.and (vgetD (vfst.comp hw) vsnd).not)
  have hdepSigned := ComputableInPolyTime.ite (veq (vmod hnegCnt (vconst 2)) (vconst 1))
    (computableInPolyTime_fracNeg hdot) hdot
  refine (ComputableInPolyTime.ite hj0 hdot
    (ComputableInPolyTime.ite hj1
      (computableInPolyTime_fracNeg (computableInPolyTime_fracAbs hdot)) hdepSigned)).of_eq
    fun x ↦ ?_
  dsimp only [verifyTerm, Function.comp_apply]
  simp only [decide_eq_true_eq, beq_iff_eq]

private lemma poly_verifyTermAt :
    Poly (encodeProdList (encodeProdList idSU idB) unaryUnit) idB
      fun q ↦ verifyTermAt q.1 q.2 := by
  let enc := encodeProdList idSU idB
  have hxs : Poly enc idSU Prod.fst := vfst
  have hw : Poly enc idB Prod.snd := vsnd
  have hn := vlenB (computableInPolyTime_tokOf hxs (vconst 0))
  have hr := vlenB (computableInPolyTime_tokOf hxs (vconst 1))
  have hh := vlenB (computableInPolyTime_tokOf hxs (vconst 2))
  have hq := vlenB (computableInPolyTime_tokOf hxs (vconst 3))
  have hbaseDep := vadd (vconst 4) (vmul (vconst 2) hn)
  have hbaseIndep := vadd hbaseDep (vmul (vmul (vconst 2) hn) hh)
  have hbaseExp := vadd hbaseIndep (vmul (vmul (vconst 2) hn) hq)
  have hbaseDir := vadd hbaseExp (vmul hr hh)
  exact poly_verifyTerm (vfst.comp hw) (vfst.comp hxs) (vfst.comp hn) (vfst.comp hr)
    (vfst.comp hh) (vfst.comp hq) (vfst.comp hbaseDep) (vfst.comp hbaseIndep)
    (vfst.comp hbaseExp) (vfst.comp hbaseDir) vsnd

private lemma poly_verifyTotalObj :
    Poly (encodeProdList idSU idB) idB fun z ↦ fracIterAdd (fun _ ↦ fracZero)
      (fun (z', j) ↦ verifyTermAt z' j)
      (fun z' ↦ 1 + (extractTok z'.1 3).length + (extractTok z'.1 2).length) z := by
  let enc := encodeProdList idSU idB
  have hxs : Poly enc idSU Prod.fst := vfst
  have hh := vlenB (computableInPolyTime_tokOf hxs (vconst 2))
  have hq := vlenB (computableInPolyTime_tokOf hxs (vconst 3))
  refine computableInPolyTime_fracIterAdd (vadd (vadd (vconst 1) hq) hh)
    (vconst fracZero) poly_verifyTermAt (Polynomial.C 2)
    (Polynomial.C 2 + Polynomial.X * (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X +
      Polynomial.C 4) + Polynomial.C 2) + Polynomial.C 2)
    (Polynomial.C 1 + Polynomial.X + Polynomial.X)
    (fun _ ↦ by simpa only [Polynomial.eval_C] using exists_packFrac_fracZero)
    (fun z j _ ↦ ?_) (fun z ↦ ?_)
  · dsimp only [verifyTermAt]
    obtain ⟨u, v, huv, hb⟩ := verifyTerm_bound z.2 z.1
      (extractTok z.1 0).length (extractTok z.1 1).length
      (extractTok z.1 2).length (extractTok z.1 3).length _ _ _ _ j
    refine ⟨u, v, huv, hb.trans ?_⟩
    have hnl := length_extractTok_le z.1 0
    have hel : z.1.length ≤ (enc z).length := by simp [enc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  · have hql := length_extractTok_le z.1 3
    have hhl := length_extractTok_le z.1 2
    have hel : z.1.length ≤ (enc z).length := by simp [enc]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; omega

private lemma poly_verifyBilinearPZOptAux :
    Poly (encodeProdList idSU idB) encodeBool fun z ↦ verifyBilinearPZOptAux z.1 z.2 := by
  let enc := encodeProdList idSU idB
  have hxs : Poly enc idSU Prod.fst := vfst
  have hw : Poly enc idB Prod.snd := vsnd
  have hn := vlenB (computableInPolyTime_tokOf hxs (vconst 0))
  have hr := vlenB (computableInPolyTime_tokOf hxs (vconst 1))
  have hh := vlenB (computableInPolyTime_tokOf hxs (vconst 2))
  have hq := vlenB (computableInPolyTime_tokOf hxs (vconst 3))
  have hbaseDep := vadd (vconst 4) (vmul (vconst 2) hn)
  have hbaseIndep := vadd hbaseDep (vmul (vmul (vconst 2) hn) hh)
  have hbaseExp := vadd hbaseIndep (vmul (vmul (vconst 2) hn) hq)
  have hbaseDir := vadd hbaseExp (vmul hr hh)
  have hbaseRhs := vadd hbaseDir (vmul (vconst 2) hn)
  have hle1KI :=
    ((computableInPolyTime_tokOf ((vfst.comp vfst).comp hxs)
      (vadd ((vfst.comp vfst).comp hbaseExp)
        (vadd (vmul (vfst.comp vsnd) ((vfst.comp vfst).comp hh)) vsnd))).prodMk
      (vconst [true])).comp Scheduling.computableInPolyTime_binLe
  have hchkExp1 := hr.forall_lt ((vfst.comp hh).forall_lt hle1KI)
  have hposK :=
    ((computableInPolyTime_tokOf ((vfst.comp vfst).comp hxs)
      (vadd ((vfst.comp vfst).comp hbaseExp)
        (vadd (vmul vsnd ((vfst.comp vfst).comp hh)) (vfst.comp vsnd)))).prodMk
      (vconst [])).comp Scheduling.computableInPolyTime_binLe |>.not
  have hchkExp2 := hh.forall_lt (veq ((vfst.comp hr).count_lt hposK) (vconst 2))
  have hchkW := veq (vlenB hw) hr
  have hle := computableInPolyTime_fracLe poly_verifyTotalObj
    (computableInPolyTime_tokFrac hxs hbaseRhs)
  exact (((hchkExp1.and hchkExp2).and hchkW).and hle).of_eq fun z ↦ by
    dsimp only [verifyBilinearPZOptAux, Function.comp_apply]

end VerifierPoly

private lemma computableInPolyTime_verifyBilinearPZOpt :
    Poly (encodeProdList encodePZOptInstance idB) encodeBool verifyBilinearPZOpt := by
  have hencI : Poly encodePZOptInstance idSU encodePZOptInstance :=
    (computableInPolyTime_id idSU).reencode fun _ ↦ rfl
  exact (((vfst.comp hencI).prodMk vsnd).comp poly_verifyBilinearPZOptAux).of_eq fun p ↦ by
    dsimp only [verifyBilinearPZOpt, Function.comp_apply]

/-- `bilinearPZOptLanguage` belongs to `Computability.InNP encodePZOptInstance`. -/
theorem bilinearPZOptLanguage_inNP : InNP encodePZOptInstance bilinearPZOptLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X, verifyBilinearPZOpt,
    computableInPolyTime_verifyBilinearPZOpt, fun I ↦ ?_⟩
  rw [mem_bilinearPZOptLanguage_iff]
  constructor
  · rintro ⟨hbil, hsInf⟩
    obtain ⟨w, hwl, hle⟩ := (bilinear_sInf_le_iff_exists_bits I hbil).mp hsInf
    have hlen : w.length ≤ Polynomial.X.eval (encodePZOptInstance I).length := by
      rw [Polynomial.eval_X, hwl]
      have h1 := length_extractTok_le (encodeListBits (pzOptTokens I)) 1
      rwa [extractTok_encodeListBits, (pzOptTokens_getD_all I).1.2.1, List.length_replicate] at h1
    exact ⟨w, hlen, (verifyBilinearPZOptAux_eq_true_iff I _ rfl w).mpr ⟨hbil, hwl, hle⟩⟩
  · rintro ⟨w, _, hw⟩
    obtain ⟨hbil, hwl, hle⟩ := (verifyBilinearPZOptAux_eq_true_iff I _ rfl w).mp hw
    exact ⟨hbil, (bilinear_sInf_le_iff_exists_bits I hbil).mpr ⟨w, hwl, hle⟩⟩

end Papers.arxiv_2305_09901
