module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crampé, Julien Gaboriaud, Loïc
   Poulain d’Andecy, Luc Vinet, "Matrix elements of SO(3) in sl3 representations as bispectral
   multivariate functions", arXiv:2308.12809, https://arxiv.org/abs/2308.12809, DOI:
   https://doi.org/10.1063/5.0173787. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12809.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# Racah Algebra Realization in `U(sl₃)` (Section 8, Part 1)

This module formalizes the Racah algebra realization in `U(sl₃(K))` from Section 8 of
`rotation-su3_v2.tex` (lines 1236–1300).
-/

namespace Papers.arxiv_2308_12809

open scoped Matrix BigOperators

public section
noncomputable section

/-! ### Chevalley Basis of `sl₃(K)` and Commutation Relations in `U(sl₃(K))` -/

/-- The 8-element Chevalley basis `(e₁₁ - e₂₂, e₂₂ - e₃₃, e₂₁, e₁₂, e₃₂, e₂₃, e₃₁, e₁₃)` of
`sl₃(K)`. -/
def sl3Chevalley (K : Type*) [Field K] [CharZero K] : Fin 8 → Sl3 K
  | 0 => sl3E K 0 0 - sl3E K 1 1
  | 1 => sl3E K 1 1 - sl3E K 2 2
  | 2 => sl3E K 1 0
  | 3 => sl3E K 0 1
  | 4 => sl3E K 2 1
  | 5 => sl3E K 1 2
  | 6 => sl3E K 2 0
  | 7 => sl3E K 0 2

theorem sl3Chevalley_def (K : Type*) [Field K] [CharZero K] :
    sl3Chevalley K = ![sl3E K 0 0 - sl3E K 1 1, sl3E K 1 1 - sl3E K 2 2,
      sl3E K 1 0, sl3E K 0 1, sl3E K 2 1, sl3E K 1 2, sl3E K 2 0, sl3E K 0 2] := by
  funext i; fin_cases i <;> rfl

/-- Coordinate extraction for `sl3Chevalley K` on `Sl3 K`. -/
def chevalleyCoords (K : Type*) [Field K] (X : Sl3 K) : Fin 8 → K
  | 0 => X.1 0 0
  | 1 => -X.1 2 2
  | 2 => X.1 1 0
  | 3 => X.1 0 1
  | 4 => X.1 2 1
  | 5 => X.1 1 2
  | 6 => X.1 2 0
  | 7 => X.1 0 2

private lemma sl3Chevalley_val_0 (K : Type*) [Field K] [CharZero K] :
    (sl3Chevalley K 0).1 = Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
  have hsub : ((sl3E K 0 0 - sl3E K 1 1 : Sl3 K) : Matrix (Fin 3) (Fin 3) K) =
      (sl3E K 0 0).1 - (sl3E K 1 1).1 := rfl
  ext i j
  rw [sl3Chevalley, hsub, sl3E_val, sl3E_val]
  fin_cases i <;> fin_cases j <;> simp ; ring

private lemma sl3Chevalley_val_1 (K : Type*) [Field K] [CharZero K] :
    (sl3Chevalley K 1).1 = Matrix.single 1 1 1 - Matrix.single 2 2 1 := by
  have hsub : ((sl3E K 1 1 - sl3E K 2 2 : Sl3 K) : Matrix (Fin 3) (Fin 3) K) =
      (sl3E K 1 1).1 - (sl3E K 2 2).1 := rfl
  ext i j
  rw [sl3Chevalley, hsub, sl3E_val, sl3E_val]
  fin_cases i <;> fin_cases j <;> simp ; ring

private lemma sl3Chevalley_val_other (K : Type*) [Field K] [CharZero K] :
    ((sl3Chevalley K 2).1 = Matrix.single 1 0 1) ∧
    ((sl3Chevalley K 3).1 = Matrix.single 0 1 1) ∧
    ((sl3Chevalley K 4).1 = Matrix.single 2 1 1) ∧
    ((sl3Chevalley K 5).1 = Matrix.single 1 2 1) ∧
    ((sl3Chevalley K 6).1 = Matrix.single 2 0 1) ∧
    ((sl3Chevalley K 7).1 = Matrix.single 0 2 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp only [sl3Chevalley, sl3E_val] <;> fin_cases i <;> fin_cases j <;> simp

private lemma sum_univ_eight {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  abel

private lemma sl3_eq_sum_chevalley (K : Type*) [Field K] [CharZero K] (X : Sl3 K) :
    X = ∑ k : Fin 8, chevalleyCoords K X k • sl3Chevalley K k := by
  apply Subtype.ext
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 = 0 := by
    have h0 := X.2
    change Matrix.trace X.1 = 0 at h0
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using h0
  have h11 : X.1 1 1 = -X.1 0 0 - X.1 2 2 := by linear_combination htr
  rw [sum_univ_eight]
  have hadd : ∀ A B : Sl3 K, ((A + B : Sl3 K) : Matrix (Fin 3) (Fin 3) K) = A.1 + B.1 :=
    fun _ _ => rfl
  simp only [hadd, SetLike.val_smul]
  rw [sl3Chevalley_val_0, sl3Chevalley_val_1,
    (sl3Chevalley_val_other K).1, (sl3Chevalley_val_other K).2.1,
    (sl3Chevalley_val_other K).2.2.1, (sl3Chevalley_val_other K).2.2.2.1,
    (sl3Chevalley_val_other K).2.2.2.2.1, (sl3Chevalley_val_other K).2.2.2.2.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chevalleyCoords, h11] ; ring

private lemma chevalleyCoords_sl3Chevalley (K : Type*) [Field K] [CharZero K] (j k : Fin 8) :
    chevalleyCoords K (sl3Chevalley K j) k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [chevalleyCoords, sl3Chevalley_val_0, sl3Chevalley_val_1,
      (sl3Chevalley_val_other K).1, (sl3Chevalley_val_other K).2.1,
      (sl3Chevalley_val_other K).2.2.1, (sl3Chevalley_val_other K).2.2.2.1,
      (sl3Chevalley_val_other K).2.2.2.2.1, (sl3Chevalley_val_other K).2.2.2.2.2]

private lemma chevalleyCoords_add (K : Type*) [Field K] (X Y : Sl3 K) (k : Fin 8) :
    chevalleyCoords K (X + Y) k = chevalleyCoords K X k + chevalleyCoords K Y k := by
  fin_cases k <;> simp [chevalleyCoords, add_comm]

private lemma chevalleyCoords_smul (K : Type*) [Field K] (c : K) (X : Sl3 K) (k : Fin 8) :
    chevalleyCoords K (c • X) k = c * chevalleyCoords K X k := by
  fin_cases k <;> simp [chevalleyCoords]

/-- Linear equivalence between `Sl3 K` and `Fin 8 → K` via Chevalley coordinates. -/
private def chevalleyEquiv (K : Type*) [Field K] [CharZero K] : Sl3 K ≃ₗ[K] (Fin 8 → K) where
  toFun := chevalleyCoords K
  map_add' X Y := by ext k; exact chevalleyCoords_add K X Y k
  map_smul' c X := by ext k; exact chevalleyCoords_smul K c X k
  invFun c := ∑ k : Fin 8, c k • sl3Chevalley K k
  left_inv X := (sl3_eq_sum_chevalley K X).symm
  right_inv c := by
    ext k
    have hlin : ∀ (S : Finset (Fin 8)) (f : Fin 8 → Sl3 K),
        chevalleyCoords K (∑ j ∈ S, f j) k = ∑ j ∈ S, chevalleyCoords K (f j) k := by
      intro S f
      induction S using Finset.induction_on with
      | empty => fin_cases k <;> simp [chevalleyCoords]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, chevalleyCoords_add, ih]
    rw [hlin]
    simp_rw [chevalleyCoords_smul, chevalleyCoords_sl3Chevalley]
    simp

/-- The Chevalley basis `(e₁₁ - e₂₂, e₂₂ - e₃₃, e₂₁, e₁₂, e₃₂, e₂₃, e₃₁, e₁₃)` as a
`Module.Basis (Fin 8) K (Sl3 K)`. -/
def chevalleyBasis (K : Type*) [Field K] [CharZero K] : Module.Basis (Fin 8) K (Sl3 K) :=
  Module.Basis.ofEquivFun (chevalleyEquiv K)

theorem chevalleyBasis_apply (K : Type*) [Field K] [CharZero K] (i : Fin 8) :
    chevalleyBasis K i = sl3Chevalley K i := by
  rw [chevalleyBasis, Module.Basis.coe_ofEquivFun]
  change (chevalleyEquiv K).symm (Pi.single i 1) = sl3Chevalley K i
  simp [chevalleyEquiv]

@[simp]
theorem chevalleyBasis_repr (K : Type*) [Field K] [CharZero K] (X : Sl3 K) :
    (chevalleyBasis K).repr X = chevalleyCoords K X := by
  rfl

/-- Generators `gᵢ` in `Usl3 K` corresponding to `sl3Chevalley K i`. -/
def uChev (K : Type*) [Field K] [CharZero K] (i : Fin 8) : Usl3 K :=
  UniversalEnvelopingAlgebra.ι K (sl3Chevalley K i)

theorem uChev_def (K : Type*) [Field K] [CharZero K] (i : Fin 8) :
    uChev K i = UniversalEnvelopingAlgebra.ι K (sl3Chevalley K i) := by rfl

/-! ### Computable `ℤ`-Coefficient PBW Normalizer for `U(sl₃(K))` -/

/-- Structure constants `[gᵢ, gⱼ]` of `sl₃` in the Chevalley basis. -/
@[expose] def sl3BracketList : Fin 8 → Fin 8 → List (Fin 8 × ℤ)
  | 0, 2 => [(2, -2)] | 0, 3 => [(3, 2)] | 0, 4 => [(4, 1)]
  | 0, 5 => [(5, -1)] | 0, 6 => [(6, -1)] | 0, 7 => [(7, 1)]
  | 1, 2 => [(2, 1)] | 1, 3 => [(3, -1)] | 1, 4 => [(4, -2)]
  | 1, 5 => [(5, 2)] | 1, 6 => [(6, -1)] | 1, 7 => [(7, 1)]
  | 2, 0 => [(2, 2)] | 2, 1 => [(2, -1)] | 2, 3 => [(0, -1)]
  | 2, 4 => [(6, -1)] | 2, 7 => [(5, 1)]
  | 3, 0 => [(3, -2)] | 3, 1 => [(3, 1)] | 3, 2 => [(0, 1)]
  | 3, 5 => [(7, 1)] | 3, 6 => [(4, -1)]
  | 4, 0 => [(4, -1)] | 4, 1 => [(4, 2)] | 4, 2 => [(6, 1)]
  | 4, 5 => [(1, -1)] | 4, 7 => [(3, -1)]
  | 5, 0 => [(5, 1)] | 5, 1 => [(5, -2)] | 5, 3 => [(7, -1)]
  | 5, 4 => [(1, 1)] | 5, 6 => [(2, 1)]
  | 6, 0 => [(6, 1)] | 6, 1 => [(6, 1)] | 6, 3 => [(4, 1)]
  | 6, 5 => [(2, -1)] | 6, 7 => [(0, -1), (1, -1)]
  | 7, 0 => [(7, -1)] | 7, 1 => [(7, -1)] | 7, 2 => [(5, -1)]
  | 7, 4 => [(3, 1)] | 7, 6 => [(0, 1), (1, 1)]
  | _, _ => []

private def chevMat (K : Type*) [Field K] : Fin 8 → Matrix (Fin 3) (Fin 3) K
  | 0 => Matrix.single 0 0 1 - Matrix.single 1 1 1
  | 1 => Matrix.single 1 1 1 - Matrix.single 2 2 1
  | 2 => Matrix.single 1 0 1
  | 3 => Matrix.single 0 1 1
  | 4 => Matrix.single 2 1 1
  | 5 => Matrix.single 1 2 1
  | 6 => Matrix.single 2 0 1
  | 7 => Matrix.single 0 2 1

private lemma sl3Chevalley_val (K : Type*) [Field K] [CharZero K] (i : Fin 8) :
    (sl3Chevalley K i).1 = chevMat K i := by
  fin_cases i
  · exact sl3Chevalley_val_0 K
  · exact sl3Chevalley_val_1 K
  · exact (sl3Chevalley_val_other K).1
  · exact (sl3Chevalley_val_other K).2.1
  · exact (sl3Chevalley_val_other K).2.2.1
  · exact (sl3Chevalley_val_other K).2.2.2.1
  · exact (sl3Chevalley_val_other K).2.2.2.2.1
  · exact (sl3Chevalley_val_other K).2.2.2.2.2

private def chevMatInt : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => Matrix.single 0 0 1 - Matrix.single 1 1 1
  | 1 => Matrix.single 1 1 1 - Matrix.single 2 2 1
  | 2 => Matrix.single 1 0 1
  | 3 => Matrix.single 0 1 1
  | 4 => Matrix.single 2 1 1
  | 5 => Matrix.single 1 2 1
  | 6 => Matrix.single 2 0 1
  | 7 => Matrix.single 0 2 1

private lemma chevMat_eq_map (K : Type*) [Field K] (i : Fin 8) :
    chevMat K i = (chevMatInt i).map (Int.cast : ℤ → K) := by
  fin_cases i <;> ext r s <;> fin_cases r <;> fin_cases s <;> simp [chevMat, chevMatInt]

private lemma chevMatInt_bracket :
    ∀ i j : Fin 8, chevMatInt i * chevMatInt j - chevMatInt j * chevMatInt i =
      ((sl3BracketList i j).map fun p => p.2 • chevMatInt p.1).sum := by
  decide

private lemma sl3Chevalley_bracket (K : Type*) [Field K] [CharZero K] (i j : Fin 8) :
    ⁅sl3Chevalley K i, sl3Chevalley K j⁆ =
      ((sl3BracketList i j).map fun p => p.2 • sl3Chevalley K p.1).sum := by
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket, sl3Chevalley_val, sl3Chevalley_val,
    chevMat_eq_map, chevMat_eq_map]
  have hcast : ∀ (l : List (Fin 8 × ℤ)),
      (((l.map fun p => p.2 • sl3Chevalley K p.1).sum : Sl3 K) : Matrix (Fin 3) (Fin 3) K) =
        ((l.map fun p => p.2 • chevMatInt p.1).sum).map (Int.cast : ℤ → K) := by
    intro l
    induction l with
    | nil => ext r s; simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hadd : ∀ A B : Sl3 K, ((A + B : Sl3 K) : Matrix (Fin 3) (Fin 3) K) = A.1 + B.1 :=
        fun _ _ => rfl
      rw [hadd, ih]
      have hsmul : ((p.2 • sl3Chevalley K p.1 : Sl3 K) : Matrix (Fin 3) (Fin 3) K) =
          p.2 • (sl3Chevalley K p.1).1 := rfl
      rw [hsmul, sl3Chevalley_val, chevMat_eq_map]
      ext r s
      simp only [Matrix.add_apply, Matrix.map_apply, Int.cast_add]
      congr 1
      simp only [Matrix.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_id, Matrix.map_apply]
  rw [hcast, ← chevMatInt_bracket i j]
  ext r s
  simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma uChev_mul_eq_comm (K : Type*) [Field K] [CharZero K] (i j : Fin 8) :
    uChev K i * uChev K j = uChev K j * uChev K i +
      ((sl3BracketList i j).map fun p => p.2 • uChev K p.1).sum := by
  have h1 : uChev K i * uChev K j - uChev K j * uChev K i =
      UniversalEnvelopingAlgebra.ι K ⁅sl3Chevalley K i, sl3Chevalley K j⁆ :=
    TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie (R := K) (L := Sl3 K)
      (AlgHom.id K (Usl3 K)) (sl3Chevalley K i) (sl3Chevalley K j)
  rw [sl3Chevalley_bracket] at h1
  have hmap : ∀ l : List (Fin 8 × ℤ),
      UniversalEnvelopingAlgebra.ι K (l.map fun p => p.2 • sl3Chevalley K p.1).sum =
        (l.map fun p => p.2 • uChev K p.1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, map_add, map_zsmul, ih, uChev]
  rw [hmap] at h1
  exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h1)

/-- Ordered monomial in the 8 Chevalley generators. -/
abbrev PBWMon := List (Fin 8)

/-- Sorted association list of `(monomial, integer coefficient)` representing a PBW polynomial. -/
abbrev PBWPoly := List (PBWMon × ℤ)

/-- Lexicographic order on ordered Chevalley monomials `PBWMon`. -/
@[expose] def cmpMon : PBWMon → PBWMon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpMon as bs
    | o => o

private lemma cmpMon_eq_iff (m₁ m₂ : PBWMon) : cmpMon m₁ m₂ = .eq ↔ m₁ = m₂ := by
  induction m₁ generalizing m₂ with
  | nil => cases m₂ with | nil => simp [cmpMon] | cons => simp [cmpMon]
  | cons a as ih =>
    cases m₂ with
    | nil => simp [cmpMon]
    | cons b bs =>
      simp only [cmpMon]
      rcases h : compare a b with _ | _ | _
      · have hab : a ≠ b := fun he => by subst he; simp at h
        simp [hab]
      · have hab : a = b := compare_eq_iff_eq.mp h
        subst hab
        simpa using ih bs
      · have hab : a ≠ b := fun he => by subst he; simp at h
        simp [hab]

/-- Insert `(m₁, c₁)` followed by `addPs` into a sorted `PBWPoly`. -/
@[expose] def pbwAddCons (m₁ : PBWMon) (c₁ : ℤ) (ps : PBWPoly)
    (addPs : PBWPoly → PBWPoly) : PBWPoly → PBWPoly
  | [] => (m₁, c₁) :: ps
  | (m₂, c₂) :: qs =>
    match cmpMon m₁ m₂ with
    | .lt => (m₁, c₁) :: addPs ((m₂, c₂) :: qs)
    | .gt => (m₂, c₂) :: pbwAddCons m₁ c₁ ps addPs qs
    | .eq => if c₁ + c₂ = 0 then addPs qs else (m₁, c₁ + c₂) :: addPs qs

/-- Add two sorted `PBWPoly` elements, merging equal monomials and dropping zeros. -/
@[expose] def pbwAdd : PBWPoly → PBWPoly → PBWPoly
  | [], q => q
  | (m₁, c₁) :: ps, q => pbwAddCons m₁ c₁ ps (pbwAdd ps) q

/-- Scale a `PBWPoly` by an integer `c`. -/
@[expose] def pbwScale (c : ℤ) (p : PBWPoly) : PBWPoly :=
  if c = 0 then [] else p.map fun (m, d) => (m, c * d)

theorem pbwScale_def (c : ℤ) (p : PBWPoly) :
    pbwScale c p = if c = 0 then [] else p.map fun (m, d) => (m, c * d) := by rfl

/-- Maximum monomial degree in a `PBWPoly`. -/
@[expose] def polyDeg : PBWPoly → ℕ
  | [] => 0
  | (m, _) :: ps => max m.length (polyDeg ps)

/-- Left-multiply a `PBWPoly` by generator `g` using step function `mulGen`. -/
@[expose] def pbwMulGenPolyWith (mulGen : Fin 8 → PBWMon → PBWPoly) (g : Fin 8) :
    PBWPoly → PBWPoly
  | [] => []
  | (m, c) :: ps => pbwAdd (pbwScale c (mulGen g m)) (pbwMulGenPolyWith mulGen g ps)

/-- Multiply a bracket expansion list by `ms` using step function `mulGen`. -/
@[expose] def pbwMulBracketWith (mulGen : Fin 8 → PBWMon → PBWPoly) (ms : PBWMon) :
    List (Fin 8 × ℤ) → PBWPoly
  | [] => []
  | (k, c) :: rest => pbwAdd (pbwScale c (mulGen k ms)) (pbwMulBracketWith mulGen ms rest)

/-- Left-multiply an ordered monomial `m` by Chevalley generator `g` using `fuel`. -/
@[expose] def pbwMulGenMon : ℕ → Fin 8 → PBWMon → PBWPoly
  | 0, _, _ => []
  | _ + 1, g, [] => [([g], 1)]
  | fuel' + 1, g, g₀ :: ms =>
    if g ≤ g₀ then [(g :: g₀ :: ms, 1)]
    else
      pbwAdd (pbwMulGenPolyWith (pbwMulGenMon fuel') g₀ (pbwMulGenMon fuel' g ms))
        (pbwMulBracketWith (pbwMulGenMon fuel') ms (sl3BracketList g g₀))

/-- Left-multiply a `PBWPoly` by Chevalley generator `g` using `fuel`. -/
@[expose] def pbwMulGenPoly (fuel : ℕ) (g : Fin 8) (p : PBWPoly) : PBWPoly :=
  pbwMulGenPolyWith (pbwMulGenMon fuel) g p

/-- Multiply a bracket expansion list by `ms` using `fuel`. -/
@[expose] def pbwMulBracket (fuel : ℕ) (ms : PBWMon) (l : List (Fin 8 × ℤ)) : PBWPoly :=
  pbwMulBracketWith (pbwMulGenMon fuel) ms l

/-- Left-multiply `q` by a word `w` using `fuel`. -/
@[expose] def pbwMulWord (fuel : ℕ) (w : PBWMon) (q : PBWPoly) : PBWPoly :=
  match w with
  | [] => q
  | g :: gs => pbwMulGenPoly fuel g (pbwMulWord fuel gs q)

/-- Multiply two `PBWPoly` elements with explicit `fuel`. -/
@[expose] def pbwMulRaw (fuel : ℕ) (p q : PBWPoly) : PBWPoly :=
  match p with
  | [] => []
  | (m, c) :: ps => pbwAdd (pbwScale c (pbwMulWord fuel m q)) (pbwMulRaw fuel ps q)

/-- Computable multiplication of `PBWPoly` with automatic fuel calculation. -/
@[expose] def pbwMul (p q : PBWPoly) : PBWPoly :=
  pbwMulRaw (8 * (polyDeg p + polyDeg q) + 8) p q

/-- Evaluate a `PBWMon` in `Usl3 K`. -/
def evalMon (K : Type*) [Field K] [CharZero K] (m : PBWMon) : Usl3 K :=
  (m.map (uChev K)).prod

/-- Evaluate a `PBWPoly` in `Usl3 K`. -/
def evalPBW (K : Type*) [Field K] [CharZero K] (p : PBWPoly) : Usl3 K :=
  (p.map fun (m, c) => c • evalMon K m).sum

private lemma evalPBW_cons (K : Type*) [Field K] [CharZero K]
    (m : PBWMon) (c : ℤ) (ps : PBWPoly) :
    evalPBW K ((m, c) :: ps) = c • evalMon K m + evalPBW K ps := by
  simp [evalPBW]

private lemma evalPBW_pbwAddCons (K : Type*) [Field K] [CharZero K]
    (m₁ : PBWMon) (c₁ : ℤ) (ps : PBWPoly) {addPs : PBWPoly → PBWPoly}
    (hadd : ∀ q, evalPBW K (addPs q) = evalPBW K ps + evalPBW K q) (q : PBWPoly) :
    evalPBW K (pbwAddCons m₁ c₁ ps addPs q) = c₁ • evalMon K m₁ + evalPBW K ps + evalPBW K q := by
  induction q with
  | nil => simp [pbwAddCons, evalPBW]
  | cons y qs ihq =>
    rcases y with ⟨m₂, c₂⟩; simp only [pbwAddCons]
    rcases hcmp : cmpMon m₁ m₂ with _ | _ | _
    · rw [evalPBW_cons, hadd ((m₂, c₂) :: qs), evalPBW_cons, add_assoc]
    · have hm : m₁ = m₂ := (cmpMon_eq_iff m₁ m₂).mp hcmp; subst hm
      by_cases hc : c₁ + c₂ = 0
      · simp only [hc, ↓reduceIte]; rw [hadd qs, evalPBW_cons]
        have h0 : c₁ • evalMon K m₁ + c₂ • evalMon K m₁ = 0 := by rw [← add_zsmul, hc, zero_zsmul]
        rw [← zero_add (evalPBW K ps + evalPBW K qs), ← h0]; abel
      · simp only [hc, ↓reduceIte]; rw [evalPBW_cons, hadd qs, evalPBW_cons, add_zsmul]; abel
    · rw [evalPBW_cons, ihq, evalPBW_cons]; abel

theorem evalPBW_pbwAdd (K : Type*) [Field K] [CharZero K] (p q : PBWPoly) :
    evalPBW K (pbwAdd p q) = evalPBW K p + evalPBW K q := by
  induction p generalizing q with
  | nil => simp [pbwAdd, evalPBW]
  | cons x ps ihp => rw [pbwAdd, evalPBW_pbwAddCons K x.1 x.2 ps ihp q, evalPBW_cons]

theorem evalPBW_pbwScale (K : Type*) [Field K] [CharZero K] (c : ℤ) (p : PBWPoly) :
    evalPBW K (pbwScale c p) = c • evalPBW K p := by
  by_cases hc : c = 0
  · subst hc; simp [pbwScale, evalPBW]
  · simp only [pbwScale, hc, ↓reduceIte]
    induction p with
    | nil => simp [evalPBW]
    | cons x xs ih => rw [List.map_cons, evalPBW_cons, evalPBW_cons, ih, smul_add, mul_zsmul]

private lemma polyDeg_pbwAddCons (m₁ : PBWMon) (c₁ : ℤ) (ps : PBWPoly)
    {addPs : PBWPoly → PBWPoly} (hadd : ∀ q, polyDeg (addPs q) ≤ max (polyDeg ps) (polyDeg q))
    (q : PBWPoly) :
    polyDeg (pbwAddCons m₁ c₁ ps addPs q) ≤ max (max m₁.length (polyDeg ps)) (polyDeg q) := by
  induction q with
  | nil => simp [pbwAddCons, polyDeg]
  | cons y qs ihq =>
    rcases y with ⟨m₂, c₂⟩; simp only [pbwAddCons]
    rcases cmpMon m₁ m₂ with _ | _ | _
    · have := hadd ((m₂, c₂) :: qs); simp only [polyDeg] at this ⊢; omega
    · by_cases hc : c₁ + c₂ = 0
      · simp only [hc, ↓reduceIte]; have := hadd qs; simp only [polyDeg] at this ⊢; omega
      · simp only [hc, ↓reduceIte, polyDeg]; have := hadd qs; omega
    · simp only [polyDeg] at ihq ⊢; omega

private lemma polyDeg_pbwAdd (p q : PBWPoly) :
    polyDeg (pbwAdd p q) ≤ max (polyDeg p) (polyDeg q) := by
  induction p generalizing q with
  | nil => simp [pbwAdd]
  | cons x ps ihp => exact polyDeg_pbwAddCons x.1 x.2 ps ihp q

private lemma polyDeg_pbwScale (c : ℤ) (p : PBWPoly) : polyDeg (pbwScale c p) ≤ polyDeg p := by
  by_cases hc : c = 0
  · subst hc; simp [pbwScale, polyDeg]
  · simp only [pbwScale, hc, ↓reduceIte]
    induction p with
    | nil => simp [polyDeg]
    | cons x xs ih => simp only [List.map_cons, polyDeg] at ih ⊢; omega

private lemma pbwMulGen_ind (K : Type*) [Field K] [CharZero K] (fuel : ℕ) :
    (∀ (g : Fin 8) (m : PBWMon), 8 * m.length + g.val < fuel →
      evalPBW K (pbwMulGenMon fuel g m) = uChev K g * evalMon K m ∧
      polyDeg (pbwMulGenMon fuel g m) ≤ m.length + 1) ∧
    (∀ (g : Fin 8) (p : PBWPoly), 8 * polyDeg p + g.val < fuel →
      evalPBW K (pbwMulGenPoly fuel g p) = uChev K g * evalPBW K p ∧
      polyDeg (pbwMulGenPoly fuel g p) ≤ polyDeg p + 1) := by
  induction fuel with
  | zero => exact ⟨fun g m h => by omega, fun g p h => by omega⟩
  | succ f ih =>
    have hmon : ∀ (g : Fin 8) (m : PBWMon), 8 * m.length + g.val < f + 1 →
        evalPBW K (pbwMulGenMon (f + 1) g m) = uChev K g * evalMon K m ∧
        polyDeg (pbwMulGenMon (f + 1) g m) ≤ m.length + 1 := by
      intro g m hm
      cases m with
      | nil => simp [pbwMulGenMon, evalPBW, evalMon, polyDeg]
      | cons g₀ ms =>
        simp only [pbwMulGenMon]
        by_cases hle : g ≤ g₀
        · simp [hle, evalPBW, evalMon, polyDeg]
        · simp only [hle, ↓reduceIte]
          have hg₀ : g₀.val + 1 ≤ g.val := by have : ¬ (g.val ≤ g₀.val) := hle; omega
          have hms : 8 * ms.length + g.val < f := by simp at hm; omega
          obtain ⟨heval1, hdeg1⟩ := ih.1 g ms hms
          have hp₁ : 8 * polyDeg (pbwMulGenMon f g ms) + g₀.val < f := by
            simp only [List.length_cons] at hm; omega
          obtain ⟨heval2, hdeg2⟩ := ih.2 g₀ (pbwMulGenMon f g ms) hp₁
          have hbr : ∀ (l : List (Fin 8 × ℤ)),
              evalPBW K (pbwMulBracket f ms l) =
                (l.map fun p => p.2 • uChev K p.1).sum * evalMon K ms ∧
              polyDeg (pbwMulBracket f ms l) ≤ ms.length + 1 := by
            intro l
            induction l with
            | nil => simp [pbwMulBracket, pbwMulBracketWith, evalPBW, polyDeg]
            | cons p ps ihl =>
              rcases p with ⟨k, c⟩
              have hk : 8 * ms.length + k.val < f := by
                have hk8 : k.val < 8 := k.isLt; simp only [List.length_cons] at hm; omega
              obtain ⟨hevalk, hdegk⟩ := ih.1 k ms hk
              simp only [pbwMulBracket, pbwMulBracketWith, List.map_cons, List.sum_cons, add_mul]
              refine ⟨?_, ?_⟩
              · rw [evalPBW_pbwAdd, evalPBW_pbwScale, hevalk, ← pbwMulBracket, ihl.1,
                  smul_mul_assoc]
              · have h1 := polyDeg_pbwAdd (pbwScale c (pbwMulGenMon f k ms))
                  (pbwMulBracketWith (pbwMulGenMon f) ms ps)
                have h2 := polyDeg_pbwScale c (pbwMulGenMon f k ms)
                have h3 := ihl.2; rw [pbwMulBracket] at h3; omega
          obtain ⟨heval3, hdeg3⟩ := hbr (sl3BracketList g g₀)
          refine ⟨?_, ?_⟩
          · rw [evalPBW_pbwAdd, ← pbwMulGenPoly, ← pbwMulBracket, heval2, heval1, heval3]
            have hcons : evalMon K (g₀ :: ms) = uChev K g₀ * evalMon K ms := by simp [evalMon]
            rw [hcons, ← mul_assoc, ← mul_assoc, ← add_mul, ← uChev_mul_eq_comm K g g₀]
          · have h1 := polyDeg_pbwAdd (pbwMulGenPoly f g₀ (pbwMulGenMon f g ms))
              (pbwMulBracket f ms (sl3BracketList g g₀))
            rw [← pbwMulGenPoly, ← pbwMulBracket]
            simp only [List.length_cons]; omega
    refine ⟨hmon, ?_⟩
    intro g p hp
    induction p with
    | nil => simp [pbwMulGenPoly, pbwMulGenPolyWith, evalPBW, polyDeg]
    | cons x ps ihp =>
      rcases x with ⟨m, c⟩; simp only [polyDeg] at hp
      have hm : 8 * m.length + g.val < f + 1 := by omega
      have hps : 8 * polyDeg ps + g.val < f + 1 := by omega
      obtain ⟨hevalm, hdegm⟩ := hmon g m hm
      obtain ⟨hevalps, hdegps⟩ := ihp hps
      simp only [pbwMulGenPoly, pbwMulGenPolyWith]
      refine ⟨?_, ?_⟩
      · rw [evalPBW_pbwAdd, evalPBW_pbwScale, hevalm, ← pbwMulGenPoly, hevalps, evalPBW_cons,
          mul_add, mul_smul_comm]
      · have h1 := polyDeg_pbwAdd (pbwScale c (pbwMulGenMon (f + 1) g m))
          (pbwMulGenPolyWith (pbwMulGenMon (f + 1)) g ps)
        have h2 := polyDeg_pbwScale c (pbwMulGenMon (f + 1) g m)
        rw [pbwMulGenPoly] at hdegps; simp only [polyDeg]; omega

private lemma pbwMulWord_sound (K : Type*) [Field K] [CharZero K] (fuel : ℕ)
    (w : PBWMon) (q : PBWPoly) (hfuel : 8 * (w.length + polyDeg q) + 8 ≤ fuel) :
    evalPBW K (pbwMulWord fuel w q) = evalMon K w * evalPBW K q ∧
    polyDeg (pbwMulWord fuel w q) ≤ w.length + polyDeg q := by
  induction w with
  | nil => simp [pbwMulWord, evalMon]
  | cons g gs ih =>
    have hfuel' : 8 * (gs.length + polyDeg q) + 8 ≤ fuel := by
      simp only [List.length_cons] at hfuel; omega
    obtain ⟨heval, hdeg⟩ := ih hfuel'
    have hg : 8 * polyDeg (pbwMulWord fuel gs q) + g.val < fuel := by
      have hg8 : g.val < 8 := g.isLt
      simp only [List.length_cons] at hfuel
      omega
    obtain ⟨heval2, hdeg2⟩ := (pbwMulGen_ind K fuel).2 g (pbwMulWord fuel gs q) hg
    simp only [pbwMulWord, List.length_cons]
    refine ⟨?_, ?_⟩
    · rw [heval2, heval, ← mul_assoc]
      rfl
    · omega

/-- Soundness of `pbwMul`: `evalPBW K (pbwMul p q) = evalPBW K p * evalPBW K q`. -/
theorem evalPBW_pbwMul (K : Type*) [Field K] [CharZero K] (p q : PBWPoly) :
    evalPBW K (pbwMul p q) = evalPBW K p * evalPBW K q := by
  rw [pbwMul]
  set fuel := 8 * (polyDeg p + polyDeg q) + 8
  have hraw : ∀ p' : PBWPoly, polyDeg p' ≤ polyDeg p →
      evalPBW K (pbwMulRaw fuel p' q) = evalPBW K p' * evalPBW K q := by
    intro p' hp'
    induction p' with
    | nil => simp [pbwMulRaw, evalPBW]
    | cons x ps ih =>
      rcases x with ⟨m, c⟩
      simp only [polyDeg] at hp'
      have hm : 8 * (m.length + polyDeg q) + 8 ≤ fuel := by omega
      have hps : polyDeg ps ≤ polyDeg p := by omega
      obtain ⟨hevalm, _⟩ := pbwMulWord_sound K fuel m q hm
      simp only [pbwMulRaw]
      rw [evalPBW_pbwAdd, evalPBW_pbwScale, hevalm, ih hps, evalPBW_cons, add_mul,
        smul_mul_assoc]
  exact hraw p le_rfl

/-- Scaled PBW element `(num, den)` representing `((den : ℕ) : K)⁻¹ • evalPBW K num`. -/
abbrev ScaledPBW := PBWPoly × ℕ+

/-- Evaluate a `ScaledPBW` in `Usl3 K`. -/
def evalScaled (K : Type*) [Field K] [CharZero K] (s : ScaledPBW) : Usl3 K :=
  ((s.2 : ℕ) : K)⁻¹ • evalPBW K s.1

/-- Add two `ScaledPBW` elements with reduced common denominator. -/
@[expose] def scaledAdd (s₁ s₂ : ScaledPBW) : ScaledPBW :=
  if s₁.2 = s₂.2 then (pbwAdd s₁.1 s₂.1, s₁.2)
  else
    let g := Nat.gcd s₁.2.1 s₂.2.1
    let m₁ : ℤ := (s₂.2.1 / g : ℕ)
    let m₂ : ℤ := (s₁.2.1 / g : ℕ)
    have hpos : 0 < s₁.2.1 * (s₂.2.1 / g) :=
      Nat.mul_pos s₁.2.2 (Nat.div_pos (Nat.le_of_dvd s₂.2.2 (Nat.gcd_dvd_right _ _))
        (Nat.gcd_pos_of_pos_left _ s₁.2.2))
    (pbwAdd (pbwScale m₁ s₁.1) (pbwScale m₂ s₂.1), ⟨s₁.2.1 * (s₂.2.1 / g), hpos⟩)

/-- Scale a `ScaledPBW` element by the rational `n / d`. -/
@[expose] def scaledSmulRat (n : ℤ) (d : ℕ+) (s : ScaledPBW) : ScaledPBW :=
  (pbwScale n s.1, d * s.2)

/-- Subtract two `ScaledPBW` elements. -/
@[expose] def scaledSub (s₁ s₂ : ScaledPBW) : ScaledPBW :=
  scaledAdd s₁ (scaledSmulRat (-1) 1 s₂)

/-- Multiply two `ScaledPBW` elements. -/
@[expose] def scaledMul (s₁ s₂ : ScaledPBW) : ScaledPBW :=
  (pbwMul s₁.1 s₂.1, s₁.2 * s₂.2)

private lemma natCast_ne_zero_of_pnat (K : Type*) [Field K] [CharZero K] (d : ℕ+) :
    ((d : ℕ) : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr d.ne_zero

private lemma intCast_smul_eq_zsmul (K : Type*) [Field K] (n : ℤ) (x : Usl3 K) :
    (n : K) • x = n • x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, add_smul, one_smul, ih, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul, ih, sub_eq_add_neg,
      ← neg_one_zsmul x, ← add_zsmul, ← sub_eq_add_neg]

theorem evalScaled_scaledAdd (K : Type*) [Field K] [CharZero K] (s₁ s₂ : ScaledPBW) :
    evalScaled K (scaledAdd s₁ s₂) = evalScaled K s₁ + evalScaled K s₂ := by
  by_cases h : s₁.2 = s₂.2
  · simp only [scaledAdd, h, ↓reduceIte, evalScaled]
    rw [evalPBW_pbwAdd, smul_add]
  · simp only [scaledAdd, h, ↓reduceIte, evalScaled]
    rw [evalPBW_pbwAdd, evalPBW_pbwScale, evalPBW_pbwScale, smul_add]
    set g := Nat.gcd s₁.2.1 s₂.2.1
    have hg1 : g ∣ s₁.2.1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ s₂.2.1 := Nat.gcd_dvd_right _ _
    have hd1 : ((s₁.2.1 : ℕ) : K) ≠ 0 := natCast_ne_zero_of_pnat K s₁.2
    have hd2 : ((s₂.2.1 : ℕ) : K) ≠ 0 := natCast_ne_zero_of_pnat K s₂.2
    have hm1 : ((s₂.2.1 / g : ℕ) : K) * (g : K) = (s₂.2.1 : K) := by
      exact_mod_cast Nat.div_mul_cancel hg2
    have hm2 : ((s₁.2.1 / g : ℕ) : K) * (g : K) = (s₁.2.1 : K) := by
      exact_mod_cast Nat.div_mul_cancel hg1
    have hcast : ((s₁.2.1 * (s₂.2.1 / g) : ℕ) : K) = (s₁.2.1 : K) * ((s₂.2.1 / g : ℕ) : K) := by
      rw [Nat.cast_mul]
    have h1 : ((s₁.2.1 * (s₂.2.1 / g) : ℕ) : K)⁻¹ •
        (((s₂.2.1 / g : ℕ) : ℤ) • evalPBW K s₁.1) = ((s₁.2.1 : K)⁻¹) • evalPBW K s₁.1 := by
      rw [← intCast_smul_eq_zsmul, Int.cast_natCast, smul_smul]
      congr 1
      rw [hcast, mul_inv, mul_assoc, inv_mul_cancel₀, mul_one]
      intro h0
      rw [h0, zero_mul] at hm1
      exact hd2 hm1.symm
    have h2 : ((s₁.2.1 * (s₂.2.1 / g) : ℕ) : K)⁻¹ •
        (((s₁.2.1 / g : ℕ) : ℤ) • evalPBW K s₂.1) = ((s₂.2.1 : K)⁻¹) • evalPBW K s₂.1 := by
      rw [← intCast_smul_eq_zsmul, Int.cast_natCast, smul_smul]
      congr 1
      have heq : (s₁.2.1 : K) * ((s₂.2.1 / g : ℕ) : K) =
          (s₂.2.1 : K) * ((s₁.2.1 / g : ℕ) : K) := by
        calc (s₁.2.1 : K) * ((s₂.2.1 / g : ℕ) : K)
            = (((s₁.2.1 / g : ℕ) : K) * (g : K)) * ((s₂.2.1 / g : ℕ) : K) := by rw [hm2]
          _ = (((s₂.2.1 / g : ℕ) : K) * (g : K)) * ((s₁.2.1 / g : ℕ) : K) := by ring
          _ = (s₂.2.1 : K) * ((s₁.2.1 / g : ℕ) : K) := by rw [hm1]
      rw [hcast, heq, mul_inv, mul_assoc, inv_mul_cancel₀, mul_one]
      intro h0
      rw [h0, zero_mul] at hm2
      exact hd1 hm2.symm
    exact congrArg₂ (· + ·) h1 h2

theorem evalScaled_scaledSmulRat (K : Type*) [Field K] [CharZero K]
    (n : ℤ) (d : ℕ+) (s : ScaledPBW) :
    evalScaled K (scaledSmulRat n d s) = ((n : K) / ((d : ℕ) : K)) • evalScaled K s := by
  simp only [scaledSmulRat, evalScaled]
  rw [evalPBW_pbwScale, ← intCast_smul_eq_zsmul, smul_smul, smul_smul]
  congr 1
  have hcast : (((d * s.2 : ℕ+) : ℕ) : K) = ((d : ℕ) : K) * ((s.2 : ℕ) : K) := by
    simp [Nat.cast_mul]
  rw [hcast, mul_inv, div_eq_mul_inv]
  ring

theorem evalScaled_scaledSub (K : Type*) [Field K] [CharZero K] (s₁ s₂ : ScaledPBW) :
    evalScaled K (scaledSub s₁ s₂) = evalScaled K s₁ - evalScaled K s₂ := by
  rw [scaledSub, evalScaled_scaledAdd, evalScaled_scaledSmulRat]
  simp [sub_eq_add_neg]

theorem evalScaled_scaledMul (K : Type*) [Field K] [CharZero K] (s₁ s₂ : ScaledPBW) :
    evalScaled K (scaledMul s₁ s₂) = evalScaled K s₁ * evalScaled K s₂ := by
  simp only [scaledMul, evalScaled]
  have hcast : (((s₁.2 * s₂.2 : ℕ+) : ℕ) : K) = ((s₁.2 : ℕ) : K) * ((s₂.2 : ℕ) : K) := by
    simp [Nat.cast_mul]
  rw [hcast, mul_inv, evalPBW_pbwMul, smul_mul_smul_comm]

theorem evalScaled_eq_of_eq (K : Type*) [Field K] [CharZero K] {s₁ s₂ : ScaledPBW}
    (h : pbwScale (s₂.2 : ℤ) s₁.1 = pbwScale (s₁.2 : ℤ) s₂.1) :
    evalScaled K s₁ = evalScaled K s₂ := by
  have hev := congrArg (evalPBW K) h
  rw [evalPBW_pbwScale, evalPBW_pbwScale, ← intCast_smul_eq_zsmul,
    ← intCast_smul_eq_zsmul, Int.cast_natCast, Int.cast_natCast] at hev
  have hd1 : ((s₁.2 : ℕ) : K) ≠ 0 := natCast_ne_zero_of_pnat K s₁.2
  have hd2 : ((s₂.2 : ℕ) : K) ≠ 0 := natCast_ne_zero_of_pnat K s₂.2
  simp only [evalScaled]
  calc (((s₁.2 : ℕ) : K)⁻¹) • evalPBW K s₁.1
      = (((s₁.2 : ℕ) : K)⁻¹ * ((s₂.2 : ℕ) : K)⁻¹ * ((s₂.2 : ℕ) : K)) • evalPBW K s₁.1 := by
          rw [mul_assoc, inv_mul_cancel₀ hd2, mul_one]
    _ = (((s₁.2 : ℕ) : K)⁻¹ * ((s₂.2 : ℕ) : K)⁻¹) •
          (((s₂.2 : ℕ) : K) • evalPBW K s₁.1) := by rw [smul_smul]
    _ = (((s₁.2 : ℕ) : K)⁻¹ * ((s₂.2 : ℕ) : K)⁻¹) •
          (((s₁.2 : ℕ) : K) • evalPBW K s₂.1) := by rw [hev]
    _ = (((s₁.2 : ℕ) : K)⁻¹ * ((s₂.2 : ℕ) : K)⁻¹ * ((s₁.2 : ℕ) : K)) • evalPBW K s₂.1 := by
          rw [smul_smul]
    _ = (((s₂.2 : ℕ) : K)⁻¹) • evalPBW K s₂.1 := by
          rw [mul_right_comm, inv_mul_cancel₀ hd1, one_mul]

theorem uE_sum_diag (K : Type*) [Field K] [CharZero K] : uE K 0 0 + uE K 1 1 + uE K 2 2 = 0 := by
  have h : sl3E K 0 0 + sl3E K 1 1 + sl3E K 2 2 = 0 := by
    apply Subtype.ext; ext i j; change ((sl3E K 0 0).1 + (sl3E K 1 1).1 + (sl3E K 2 2).1) i j = 0
    rw [sl3E_val, sl3E_val, sl3E_val]; fin_cases i <;> fin_cases j <;> simp <;> ring
  simp only [uE_def, ← map_add, h, map_zero]

@[simp] theorem evalScaled_zero (K : Type*) [Field K] [CharZero K] (d : ℕ+) :
    evalScaled K ([], d) = 0 := by simp [evalScaled, evalPBW]
@[simp] theorem evalScaled_one (K : Type*) [Field K] [CharZero K] :
    evalScaled K ([([], 1)], 1) = 1 := by simp [evalScaled, evalPBW, evalMon]
@[simp] theorem evalScaled_uChev (K : Type*) [Field K] [CharZero K] (i : Fin 8) :
    evalScaled K ([([i], 1)], 1) = uChev K i := by simp [evalScaled, evalPBW, evalMon]

/-- Canonical `ScaledPBW` representation of the generator `uE K i j`. -/
@[expose] def scaledUE : Fin 3 → Fin 3 → ScaledPBW
  | 0, 0 => ([([0], 2), ([1], 1)], 3) | 1, 1 => ([([0], -1), ([1], 1)], 3)
  | 2, 2 => ([([0], -1), ([1], -2)], 3) | 1, 0 => ([([2], 1)], 1) | 0, 1 => ([([3], 1)], 1)
  | 2, 1 => ([([4], 1)], 1) | 1, 2 => ([([5], 1)], 1) | 2, 0 => ([([6], 1)], 1)
  | 0, 2 => ([([7], 1)], 1)

theorem evalScaled_scaledUE (K : Type*) [Field K] [CharZero K] (i j : Fin 3) :
    evalScaled K (scaledUE i j) = uE K i j := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  have h2 : uE K 2 2 = -(uE K 0 0 + uE K 1 1) := eq_neg_of_add_eq_zero_right (uE_sum_diag K)
  fin_cases i <;> fin_cases j <;> simp only [scaledUE, evalScaled, evalPBW, evalMon, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, mul_one, add_zero,
    PNat.val_ofNat, Nat.cast_ofNat, Nat.cast_one, inv_one, one_smul]
  all_goals first
    | (simp [uChev, sl3Chevalley, uE_def]; done)
    | (rw [inv_smul_eq_iff₀ h3]; simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, uChev, sl3Chevalley, map_sub, ← uE_def]
       rw [Algebra.smul_def, map_ofNat]
       try rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl]
       rw [h2]; noncomm_ring)
end
end
end Papers.arxiv_2308_12809
