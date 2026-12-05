module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FreeAlgebra.FormalSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Planar Formal Tensor Series, Tensor Extensions, and Rotational Symmetry

This module develops the formal tensor algebra $T((\mathbb{R}^2))$ and its complexification
$T((\mathbb{C}^2))$ on `TauCeti.WordSeries (Fin 2) ℝ` and `TauCeti.WordSeries (Fin 2) ℂ`:
- homogeneous projections and complexification `ofRealSeries`,
- degree-preserving tensor extensions `tensorExtend` of $2 \times 2$ matrices,
- planar rotations `rotMatrix`, `rotSeries`, `rotSeriesC`, and matrix-induced derivations
  `tensorDeriv` specializing to the infinitesimal rotation derivation `rotDeriv` ($f$),
  including the differentiation law for rotated series coefficients.

## Main declarations
- `Papers.arxiv_2311_03279.RealTensorSeries`, `Papers.arxiv_2311_03279.ComplexTensorSeries`,
  `Papers.arxiv_2311_03279.e1R`, `Papers.arxiv_2311_03279.e2R`, `Papers.arxiv_2311_03279.e1C`,
  `Papers.arxiv_2311_03279.e2C`, `Papers.arxiv_2311_03279.isoTensorR`,
  `Papers.arxiv_2311_03279.isoTensorC`, `Papers.arxiv_2311_03279.ofRealSeries`.
- `Papers.arxiv_2311_03279.wordsOfLength`, `Papers.arxiv_2311_03279.tensorExtend`,
  `Papers.arxiv_2311_03279.tensorExtend_unique`.
- `Papers.arxiv_2311_03279.rotMatrix`, `Papers.arxiv_2311_03279.rotSeries`,
  `Papers.arxiv_2311_03279.rotSeriesC`, `Papers.arxiv_2311_03279.jMatrix`,
  `Papers.arxiv_2311_03279.tensorDeriv`, `Papers.arxiv_2311_03279.rotDeriv`,
  `Papers.arxiv_2311_03279.hasDerivAt_coeff_rotSeries`.

## Source correspondence
- `main.tex` (`arXiv:2311.03279v1`, Sections 2–3):
  - Lemma 2.1: `tensorExtend`, `tensorExtend_unique`.
  - Lemma 3.3 (differentiation of planar rotation series): `rotMatrix`, `rotSeries`, `rotDeriv`,
    `rotSeries_isoTensorR`, `hasDerivAt_coeff_rotSeries`, `hasDerivAt_coeff_rotSeries_rotDeriv`.
-/

@[expose] public section
noncomputable section
open TauCeti

namespace Papers.arxiv_2311_03279

/-! ### 1. Formal Tensor Series Carriers and Homogeneous Projections -/

/-- Formal tensor series over $\mathbb{R}^2$, modeled on `TauCeti.WordSeries (Fin 2) ℝ`. -/
abbrev RealTensorSeries := WordSeries (Fin 2) ℝ
/-- Formal tensor series over $\mathbb{C}^2$, modeled on `TauCeti.WordSeries (Fin 2) ℂ`. -/
abbrev ComplexTensorSeries := WordSeries (Fin 2) ℂ

/-- First standard basis generator $e_1 \in T((\mathbb{R}^2))$. -/
def e1R : RealTensorSeries := WordSeries.X (0 : Fin 2)
/-- Second standard basis generator $e_2 \in T((\mathbb{R}^2))$. -/
def e2R : RealTensorSeries := WordSeries.X (1 : Fin 2)
/-- First standard basis generator $e_1 \in T((\mathbb{C}^2))$. -/
def e1C : ComplexTensorSeries := WordSeries.X (0 : Fin 2)
/-- Second standard basis generator $e_2 \in T((\mathbb{C}^2))$. -/
def e2C : ComplexTensorSeries := WordSeries.X (1 : Fin 2)
/-- The isotropic degree-$2$ real tensor $e_1 \otimes e_1 + e_2 \otimes e_2$. -/
def isoTensorR : RealTensorSeries := e1R * e1R + e2R * e2R
/-- The isotropic degree-$2$ complex tensor $e_1 \otimes e_1 + e_2 \otimes e_2$. -/
def isoTensorC : ComplexTensorSeries := e1C * e1C + e2C * e2C

theorem e1R_def : e1R = WordSeries.X (0 : Fin 2) := rfl
theorem e2R_def : e2R = WordSeries.X (1 : Fin 2) := rfl
theorem e1C_def : e1C = WordSeries.X (0 : Fin 2) := rfl
theorem e2C_def : e2C = WordSeries.X (1 : Fin 2) := rfl
theorem isoTensorR_def : isoTensorR = e1R * e1R + e2R * e2R := rfl
theorem isoTensorC_def : isoTensorC = e1C * e1C + e2C * e2C := rfl

/-- Complexification embedding $T((\mathbb{R}^2)) \to T((\mathbb{C}^2))$. -/
def ofRealSeries : RealTensorSeries →+* ComplexTensorSeries := WordSeries.map Complex.ofRealHom

theorem ofRealSeries_def : ofRealSeries = WordSeries.map Complex.ofRealHom := rfl

@[simp] theorem coeff_ofRealSeries (w : FreeMonoid (Fin 2)) (a : RealTensorSeries) :
    WordSeries.coeff w (ofRealSeries a) = ((WordSeries.coeff w a : ℝ) : ℂ) := by
  rw [ofRealSeries_def, WordSeries.coeff_map]; rfl

/-- Complexification of real formal tensor series is injective. -/
theorem ofRealSeries_injective : Function.Injective ofRealSeries := fun _ _ h ↦
  WordSeries.ext fun w ↦ Complex.ofReal_injective <| by
    have hw := congrArg (WordSeries.coeff w) h
    rwa [coeff_ofRealSeries, coeff_ofRealSeries] at hw

@[simp] theorem ofRealSeries_e1R : ofRealSeries e1R = e1C := by
  rw [ofRealSeries_def, e1R_def, e1C_def, WordSeries.map_X]

@[simp] theorem ofRealSeries_e2R : ofRealSeries e2R = e2C := by
  rw [ofRealSeries_def, e2R_def, e2C_def, WordSeries.map_X]

@[simp] theorem ofRealSeries_isoTensorR : ofRealSeries isoTensorR = isoTensorC := by
  simp [isoTensorR_def, isoTensorC_def]

@[simp] theorem ofRealSeries_homogeneousProj (n : ℕ) (a : RealTensorSeries) :
    ofRealSeries (WordSeries.homogeneousProj ℝ (Fin 2) n a) =
      WordSeries.homogeneousProj ℂ (Fin 2) n (ofRealSeries a) := by
  ext w; rw [coeff_ofRealSeries, WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj]
  split_ifs <;> simp

private lemma coeff_sum_finset {R α : Type*} [Semiring R] (s : Finset α)
    (f : α → WordSeries (Fin 2) R) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

section HomogeneousProj
variable {R : Type*} [CommRing R]

/-- The degree-$n$ homogeneous part of a product equals the Cauchy convolution of homogeneous
parts. -/
theorem homogeneousProj_mul_eq_sum (n : ℕ) (a b : WordSeries (Fin 2) R) :
    WordSeries.homogeneousProj R (Fin 2) n (a * b) =
      ∑ k ∈ Finset.range (n + 1),
        WordSeries.homogeneousProj R (Fin 2) k a *
          WordSeries.homogeneousProj R (Fin 2) (n - k) b := by
  ext w; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_mul, coeff_sum_finset]
  simp_rw [WordSeries.coeff_mul, WordSeries.coeff_homogeneousProj]; rw [Finset.sum_comm]
  by_cases hw : w.toList.length = n
  · rw [ite_eq_left hw]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlen := congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length)
      (Finset.mem_mulAntidiagonal.mp hp)
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    rw [Finset.sum_eq_single p.1.toList.length]
    · simp [show p.2.toList.length = n - p.1.toList.length by omega]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hw]
    refine (Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun k hk ↦ ?_).symm
    have hlen := congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length)
      (Finset.mem_mulAntidiagonal.mp hp)
    simp only [FreeMonoid.toList_mul, List.length_append] at hlen
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases h1 : p.1.toList.length = k
    · simp [h1, show p.2.toList.length ≠ n - k by omega]
    · simp [h1]

@[simp] theorem homogeneousProj_one (n : ℕ) :
    WordSeries.homogeneousProj R (Fin 2) n (1 : WordSeries (Fin 2) R) =
      if n = 0 then 1 else 0 := by
  classical
  ext w; rw [WordSeries.coeff_homogeneousProj]
  by_cases hn : n = 0
  · subst hn; rw [ite_eq_left rfl]
    by_cases hw : w = 1
    · subst hw; simp
    · simp [hw, show w.toList.length ≠ 0 from fun h ↦
        hw (FreeMonoid.ext (List.eq_nil_of_length_eq_zero h))]
  · rw [ite_eq_right hn, WordSeries.coeff_zero]
    by_cases hw : w = 1
    · subst hw; simp [Ne.symm hn]
    · simp [hw]

@[simp] theorem homogeneousProj_X (n : ℕ) (i : Fin 2) :
    WordSeries.homogeneousProj R (Fin 2) n (WordSeries.X i : WordSeries (Fin 2) R) =
      if n = 1 then WordSeries.X i else 0 := by
  classical
  ext w; rw [WordSeries.coeff_homogeneousProj]
  by_cases hn : n = 1
  · subst hn; rw [ite_eq_left rfl]
    by_cases hw : w = FreeMonoid.of i <;> simp [hw]
  · rw [ite_eq_right hn, WordSeries.coeff_zero]
    by_cases hw : w = FreeMonoid.of i
    · subst hw; simp [Ne.symm hn]
    · simp [hw]

@[simp] theorem homogeneousProj_idem (n : ℕ) (a : WordSeries (Fin 2) R) :
    WordSeries.homogeneousProj R (Fin 2) n (WordSeries.homogeneousProj R (Fin 2) n a) =
      WordSeries.homogeneousProj R (Fin 2) n a := by
  ext w; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj]; split_ifs <;> rfl

/-- Distinct homogeneous projections annihilate each other (`m ≠ n`). -/
theorem homogeneousProj_of_ne {m n : ℕ} (h : m ≠ n) (a : WordSeries (Fin 2) R) :
    WordSeries.homogeneousProj R (Fin 2) m (WordSeries.homogeneousProj R (Fin 2) n a) = 0 := by
  ext w
  rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
  split_ifs with h1 h2
  · exact (h (h1.symm.trans h2)).elim
  · rfl
  · rfl

/-- Two formal tensor series are equal if all their homogeneous projections coincide. -/
theorem ext_homogeneousProj {a b : WordSeries (Fin 2) R}
    (h : ∀ n, WordSeries.homogeneousProj R (Fin 2) n a =
      WordSeries.homogeneousProj R (Fin 2) n b) : a = b := by
  ext w
  simpa only [WordSeries.coeff_homogeneousProj, ite_true] using
    congrArg (WordSeries.coeff w) (h w.toList.length)

private lemma coeff_eq_zero_of_length_ne_of_homogeneousProj {n : ℕ} {w : FreeMonoid (Fin 2)}
    (hw : w.toList.length ≠ n) (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (WordSeries.homogeneousProj R (Fin 2) n a) = 0 := by
  rw [WordSeries.coeff_homogeneousProj, ite_eq_right hw]

end HomogeneousProj

/-! ### 2. Tensor Extension of Linear Maps -/

/-- The finite set of all binary words of length `n`. -/
def wordsOfLength (n : ℕ) : Finset (FreeMonoid (Fin 2)) := by
  classical
  exact Finset.univ.image fun f : Fin n → Fin 2 ↦ FreeMonoid.ofList (List.ofFn f)

@[simp] theorem mem_wordsOfLength_iff {n : ℕ} {w : FreeMonoid (Fin 2)} :
    w ∈ wordsOfLength n ↔ w.toList.length = n := by
  classical
  change w ∈ Finset.univ.image (fun f : Fin n → Fin 2 ↦ FreeMonoid.ofList (List.ofFn f)) ↔ _
  rw [Finset.mem_image]
  exact ⟨by rintro ⟨f, -, rfl⟩; simp, fun h ↦
    ⟨fun k ↦ w.toList[k.1]'(by omega), Finset.mem_univ _,
      FreeMonoid.ext (List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp)⟩⟩

private def finAddEquiv (j m : ℕ) :
    (Fin (j + m) → Fin 2) ≃ (Fin j → Fin 2) × (Fin m → Fin 2) where
  toFun f := (f ∘ Fin.castAdd m, f ∘ Fin.natAdd j)
  invFun p := Fin.addCases p.1 p.2
  left_inv f := funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  right_inv p := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)

private lemma list_take_ofFn_add {j m : ℕ} (f : Fin (j + m) → Fin 2) :
    (List.ofFn f).take j = List.ofFn (f ∘ Fin.castAdd m) :=
  List.ext_getElem (by simp) (fun _ _ _ ↦ by simp)

private lemma list_drop_ofFn_add {j m : ℕ} (f : Fin (j + m) → Fin 2) :
    (List.ofFn f).drop j = List.ofFn (f ∘ Fin.natAdd j) :=
  List.ext_getElem (by simp) (fun _ _ _ ↦ by simp)

private lemma homogeneousProj_eq_sum_wordsOfLength {R : Type*} [CommRing R] (n : ℕ)
    (a : WordSeries (Fin 2) R) :
    WordSeries.homogeneousProj R (Fin 2) n a =
      ∑ v ∈ wordsOfLength n, WordSeries.coeff v a • WordSeries.monomial v 1 := by
  classical
  ext w; rw [WordSeries.coeff_homogeneousProj, coeff_sum_finset]
  by_cases hw : w.toList.length = n
  · rw [ite_eq_left hw, Finset.sum_eq_single w]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro hnot; exact (hnot (mem_wordsOfLength_iff.mpr hw)).elim
  · rw [ite_eq_right hw]
    refine (Finset.sum_eq_zero fun v hv ↦ ?_).symm
    simp [show w ≠ v from fun h ↦ hw (h ▸ mem_wordsOfLength_iff.mp hv)]

private lemma sum_fin_length_of {M : Type*} [AddCommMonoid M] (a : Fin 2)
    (F : Fin (FreeMonoid.of a).toList.length → M) :
    ∑ k : Fin (FreeMonoid.of a).toList.length, F k = F ⟨0, by simp⟩ :=
  (Fintype.sum_equiv (finCongr (show (FreeMonoid.of a).toList.length = 1 by simp)) F
    (fun k ↦ F ⟨k.1, by simp⟩) (fun _ ↦ rfl)).trans (Fin.sum_univ_one _)

private lemma prod_fin_length_of {M : Type*} [CommMonoid M] (a : Fin 2)
    (F : Fin (FreeMonoid.of a).toList.length → M) :
    ∏ k : Fin (FreeMonoid.of a).toList.length, F k = F ⟨0, by simp⟩ :=
  (Fintype.prod_equiv (finCongr (show (FreeMonoid.of a).toList.length = 1 by simp)) F
    (fun k ↦ F ⟨k.1, by simp⟩) (fun _ ↦ rfl)).trans (Fin.prod_univ_one _)

private lemma freeMonoid_of_zero_ne_one :
    (FreeMonoid.of (0 : Fin 2) : FreeMonoid (Fin 2)) ≠ FreeMonoid.of 1 := fun h ↦ by
  have h' := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_of, List.cons.injEq, and_true] at h'
  exact (by decide : (0 : Fin 2) ≠ 1) h'

section TensorExtend
variable {R : Type*} [CommRing R]

/-- The unique degree-preserving $R$-algebra endomorphism of `WordSeries (Fin 2) R` extending a
$2 \times 2$ matrix $M : \mathrm{Mat}_{2 \times 2}(R)$ on generators. -/
def tensorExtend (M : Matrix (Fin 2) (Fin 2) R) :
    WordSeries (Fin 2) R →ₐ[R] WordSeries (Fin 2) R where
  toFun a := WordSeries.mk fun w ↦
    ∑ f : Fin w.toList.length → Fin 2,
      (∏ k : Fin w.toList.length, M (w.toList[k]) (f k)) *
        WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a
  map_one' := by
    classical
    ext w; rw [WordSeries.coeff_mk, WordSeries.coeff_one]
    by_cases hw : w = 1
    · subst hw; simp
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hne : FreeMonoid.ofList (List.ofFn f) ≠ 1 := fun h ↦ hw <| FreeMonoid.ext <|
        List.eq_nil_of_length_eq_zero <| by
          simpa using congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length) h
      rw [WordSeries.coeff_one, ite_eq_right hne, mul_zero]
  map_mul' a b := by
    ext w; rw [WordSeries.coeff_mk, WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]
    have hsplit : ∀ f : Fin w.toList.length → Fin 2,
        WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (a * b) =
          ∑ j ∈ Finset.range (w.toList.length + 1),
            WordSeries.coeff (FreeMonoid.ofList ((List.ofFn f).take j)) a *
              WordSeries.coeff (FreeMonoid.ofList ((List.ofFn f).drop j)) b := fun _ ↦ by
      rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]; simp
    simp_rw [hsplit, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [WordSeries.coeff_mk, WordSeries.coeff_mk]
    obtain ⟨m, hjm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have htake : (FreeMonoid.ofList (w.toList.take j)).toList.length = j :=
      List.length_take_of_le (by omega)
    have hdrop : (FreeMonoid.ofList (w.toList.drop j)).toList.length = m := by simp; omega
    let eL := Equiv.arrowCongr (finCongr htake) (Equiv.refl (Fin 2))
    let eR := Equiv.arrowCongr (finCongr hdrop) (Equiv.refl (Fin 2))
    let eW := Equiv.arrowCongr (finCongr hjm) (Equiv.refl (Fin 2))
    have hlhs : ∑ f : Fin w.toList.length → Fin 2,
        (∏ k : Fin w.toList.length, M (w.toList[k]) (f k)) *
          (WordSeries.coeff (FreeMonoid.ofList ((List.ofFn f).take j)) a *
            WordSeries.coeff (FreeMonoid.ofList ((List.ofFn f).drop j)) b) =
        ∑ p : (Fin j → Fin 2) × (Fin m → Fin 2),
          ((∏ k : Fin j, M (w.toList[k.1]'(by omega)) (p.1 k)) *
            WordSeries.coeff (FreeMonoid.ofList (List.ofFn p.1)) a) *
          ((∏ k : Fin m, M (w.toList[j + k.1]'(by omega)) (p.2 k)) *
            WordSeries.coeff (FreeMonoid.ofList (List.ofFn p.2)) b) := by
      refine Fintype.sum_equiv (eW.trans (finAddEquiv j m)) _ _ fun f ↦ ?_
      have hof : List.ofFn f = List.ofFn (eW f) :=
        List.ext_getElem (by simp [hjm]) (fun _ _ _ ↦ by simp [eW, Equiv.arrowCongr, finCongr])
      have hprod : ∏ k : Fin w.toList.length, M (w.toList[k]) (f k) =
          (∏ k : Fin j, M (w.toList[k.1]'(by omega)) ((finAddEquiv j m (eW f)).1 k)) *
            (∏ k : Fin m, M (w.toList[j + k.1]'(by omega)) ((finAddEquiv j m (eW f)).2 k)) :=
        (Fintype.prod_equiv (finCongr hjm) _
          (fun k : Fin (j + m) ↦ M (w.toList[k.1]'(by omega)) (eW f k))
          fun _ ↦ by simp [eW, Equiv.arrowCongr, finCongr]).trans (Fin.prod_univ_add _)
      rw [hprod, hof, list_take_ofFn_add, list_drop_ofFn_add]
      simp only [Equiv.trans_apply, finAddEquiv, Equiv.coe_fn_mk]; ring
    have hr1 : ∑ f : Fin (FreeMonoid.ofList (w.toList.take j)).toList.length → Fin 2,
        (∏ k : Fin (FreeMonoid.ofList (w.toList.take j)).toList.length,
          M ((FreeMonoid.ofList (w.toList.take j)).toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a =
        ∑ f₁ : Fin j → Fin 2,
          (∏ k : Fin j, M (w.toList[k.1]'(by omega)) (f₁ k)) *
            WordSeries.coeff (FreeMonoid.ofList (List.ofFn f₁)) a := by
      refine Fintype.sum_equiv eL _ _ fun f ↦ ?_
      rw [show List.ofFn f = List.ofFn (eL f) from
        List.ext_getElem (by simp [htake]) (fun _ _ _ ↦ by simp [eL, Equiv.arrowCongr, finCongr])]
      congr 1
      exact Fintype.prod_equiv (finCongr htake) _ _ fun _ ↦ by simp [eL, Equiv.arrowCongr, finCongr]
    have hr2 : ∑ f : Fin (FreeMonoid.ofList (w.toList.drop j)).toList.length → Fin 2,
        (∏ k : Fin (FreeMonoid.ofList (w.toList.drop j)).toList.length,
          M ((FreeMonoid.ofList (w.toList.drop j)).toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) b =
        ∑ f₂ : Fin m → Fin 2,
          (∏ k : Fin m, M (w.toList[j + k.1]'(by omega)) (f₂ k)) *
            WordSeries.coeff (FreeMonoid.ofList (List.ofFn f₂)) b := by
      refine Fintype.sum_equiv eR _ _ fun f ↦ ?_
      rw [show List.ofFn f = List.ofFn (eR f) from
        List.ext_getElem (by simp [hdrop]) (fun _ _ _ ↦ by simp [eR, Equiv.arrowCongr, finCongr])]
      congr 1
      exact Fintype.prod_equiv (finCongr hdrop) _ _ fun _ ↦ by simp [eR, Equiv.arrowCongr, finCongr]
    rw [hlhs, hr1, hr2, Fintype.sum_prod_type, Finset.sum_mul_sum]
  map_zero' := by ext w; simp
  map_add' a b := by ext w; simp [mul_add, Finset.sum_add_distrib]
  commutes' r := by
    classical
    ext w; rw [WordSeries.coeff_mk, WordSeries.coeff_algebraMap]
    by_cases hw : w = 1
    · subst hw; simp
    · rw [ite_eq_right hw]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hne : FreeMonoid.ofList (List.ofFn f) ≠ 1 := fun h ↦ hw <| FreeMonoid.ext <|
        List.eq_nil_of_length_eq_zero <| by
          simpa using congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length) h
      rw [WordSeries.coeff_algebraMap, ite_eq_right hne, mul_zero]

theorem tensorExtend_def (M : Matrix (Fin 2) (Fin 2) R) (a : WordSeries (Fin 2) R) :
    tensorExtend M a = WordSeries.mk fun w ↦
      ∑ f : Fin w.toList.length → Fin 2,
        (∏ k : Fin w.toList.length, M (w.toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a := rfl

@[simp] theorem coeff_tensorExtend (M : Matrix (Fin 2) (Fin 2) R) (w : FreeMonoid (Fin 2))
    (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (tensorExtend M a) =
      ∑ f : Fin w.toList.length → Fin 2,
        (∏ k : Fin w.toList.length, M (w.toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a := by
  rw [tensorExtend_def, WordSeries.coeff_mk]

/-- Action of `tensorExtend M` on single-letter generators `WordSeries.X j`. -/
@[simp] theorem tensorExtend_X (M : Matrix (Fin 2) (Fin 2) R) (j : Fin 2) :
    tensorExtend M (WordSeries.X j) = ∑ i : Fin 2, M i j • WordSeries.X i := by
  classical
  ext w; rw [coeff_tensorExtend, coeff_sum_finset]
  by_cases hlen : w.toList.length = 1
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hw : w = FreeMonoid.of a := FreeMonoid.ext ha
    subst hw
    let k₀ : Fin (FreeMonoid.of a).toList.length := ⟨0, by simp⟩
    have hlhs : ∑ f : Fin (FreeMonoid.of a).toList.length → Fin 2,
        (∏ k : Fin (FreeMonoid.of a).toList.length, M ((FreeMonoid.of a).toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (WordSeries.X j) = M a j := by
      rw [Finset.sum_eq_single (fun _ ↦ j)]
      · rw [prod_fin_length_of,
          show FreeMonoid.ofList (List.ofFn fun _ : Fin (FreeMonoid.of a).toList.length ↦ j) =
            FreeMonoid.of j from FreeMonoid.ext rfl,
          WordSeries.coeff_X, ite_eq_left rfl, mul_one]
        rfl
      · intro f _ hf
        have hne : FreeMonoid.ofList (List.ofFn f) ≠ FreeMonoid.of j := fun heq ↦ hf <| by
          funext k
          rw [show k = k₀ from Fin.ext (by have := k.2; simp at this; omega)]
          have h0 : (List.ofFn f)[0]? = [j][0]? :=
            congrArg (fun l : List (Fin 2) ↦ l[0]?)
              (congrArg FreeMonoid.toList heq : List.ofFn f = [j])
          exact Option.some.inj (h0 : some (f k₀) = some j)
        rw [WordSeries.coeff_X, ite_eq_right hne, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hlhs, Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      have hne : FreeMonoid.of a ≠ FreeMonoid.of i := fun h ↦ by
        have h' := congrArg FreeMonoid.toList h
        simp only [FreeMonoid.toList_of, List.cons.injEq, and_true] at h'
        exact hi h'.symm
      simp [hne]
    · simp
  · have hlhs : ∑ f : Fin w.toList.length → Fin 2,
        (∏ k : Fin w.toList.length, M (w.toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (WordSeries.X j) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by
        have hne : FreeMonoid.ofList (List.ofFn f) ≠ FreeMonoid.of j := fun h ↦
          hlen (by simpa using congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length) h)
        rw [WordSeries.coeff_X, ite_eq_right hne, mul_zero]
    rw [hlhs]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    simp [show w ≠ FreeMonoid.of i from fun h ↦ hlen (by rw [h]; rfl)]

/-- The tensor extension of the identity matrix is the identity algebra endomorphism. -/
@[simp] theorem tensorExtend_one_matrix :
    tensorExtend (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  ext a w; rw [coeff_tensorExtend, AlgHom.id_apply]
  let f₀ : Fin w.toList.length → Fin 2 := fun k ↦ w.toList[k]
  rw [Finset.sum_eq_single f₀]
  · rw [show FreeMonoid.ofList (List.ofFn f₀) = w from FreeMonoid.ext (by simp [f₀])]; simp [f₀]
  · intro f _ hf
    have ⟨k, hk⟩ : ∃ k, w.toList[k] ≠ f k := by
      by_contra h; push Not at h; exact hf (funext fun k ↦ (h k).symm)
    have hp : ∏ i : Fin w.toList.length,
        (1 : Matrix (Fin 2) (Fin 2) R) (w.toList[i]) (f i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
    rw [hp, zero_mul]
  · simp

/-- Functoriality of tensor extension with respect to matrix multiplication. -/
theorem tensorExtend_mul_matrix (M N : Matrix (Fin 2) (Fin 2) R) :
    tensorExtend (M * N) = (tensorExtend M).comp (tensorExtend N) := by
  ext a w; rw [AlgHom.comp_apply, coeff_tensorExtend, coeff_tensorExtend]
  have hinner : ∀ f : Fin w.toList.length → Fin 2,
      WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (tensorExtend N a) =
        ∑ g : Fin w.toList.length → Fin 2,
          (∏ k : Fin w.toList.length, N (f k) (g k)) *
            WordSeries.coeff (FreeMonoid.ofList (List.ofFn g)) a := fun f ↦ by
    rw [coeff_tensorExtend]
    have hlen : (FreeMonoid.ofList (List.ofFn f)).toList.length = w.toList.length := by simp
    refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin 2))) _ _ fun g ↦ ?_
    rw [show List.ofFn g = List.ofFn (Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin 2)) g) from
      List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp [Equiv.arrowCongr, finCongr])]
    congr 1; refine Fintype.prod_equiv (finCongr hlen) _ _ fun k ↦ ?_
    have hk : (FreeMonoid.ofList (List.ofFn f)).toList[k] = f (finCongr hlen k) := by
      change (List.ofFn f)[k.1]'_ = f ⟨k.1, _⟩; simp
    rw [hk]; rfl
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hfact : ∑ f : Fin w.toList.length → Fin 2,
      (∏ k : Fin w.toList.length, M (w.toList[k]) (f k)) *
        ((∏ k : Fin w.toList.length, N (f k) (g k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn g)) a) =
      (∑ f : Fin w.toList.length → Fin 2,
        ∏ k : Fin w.toList.length, M (w.toList[k]) (f k) * N (f k) (g k)) *
        WordSeries.coeff (FreeMonoid.ofList (List.ofFn g)) a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [hfact]; congr 1
  have hprod_mn : ∏ k : Fin w.toList.length, (M * N) (w.toList[k]) (g k) =
      ∏ k : Fin w.toList.length, ∑ c : Fin 2, M (w.toList[k]) c * N c (g k) :=
    Finset.prod_congr rfl fun _ _ ↦ Matrix.mul_apply ..
  rw [hprod_mn]; exact Fintype.prod_sum fun k c ↦ M (w.toList[k]) c * N c (g k)

/-- `tensorExtend M` commutes with every homogeneous degree projection. -/
theorem tensorExtend_homogeneousProj (M : Matrix (Fin 2) (Fin 2) R) (n : ℕ)
    (a : WordSeries (Fin 2) R) :
    WordSeries.homogeneousProj R (Fin 2) n (tensorExtend M a) =
      tensorExtend M (WordSeries.homogeneousProj R (Fin 2) n a) := by
  ext w; rw [WordSeries.coeff_homogeneousProj, coeff_tensorExtend, coeff_tensorExtend]
  simp only [WordSeries.coeff_homogeneousProj, List.length_ofFn]
  by_cases hw : w.toList.length = n <;> simp [hw]

/-- Tensor extension commutes with complexification. -/
theorem tensorExtend_ofReal (M : Matrix (Fin 2) (Fin 2) ℝ) (a : RealTensorSeries) :
    tensorExtend (M.map Complex.ofReal) (ofRealSeries a) =
      ofRealSeries (tensorExtend M a) := by
  ext w; rw [coeff_tensorExtend, coeff_ofRealSeries, coeff_tensorExtend, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [coeff_ofRealSeries, Complex.ofReal_mul, Complex.ofReal_prod]; rfl

/-- Uniqueness of `tensorExtend M`: any degree-preserving $R$-algebra endomorphism agreeing with
`M` on single-letter generators equals `tensorExtend M`. -/
theorem tensorExtend_unique (M : Matrix (Fin 2) (Fin 2) R)
    (Φ : WordSeries (Fin 2) R →ₐ[R] WordSeries (Fin 2) R)
    (hdeg : ∀ w a, WordSeries.coeff w (Φ a) =
      WordSeries.coeff w (Φ (WordSeries.homogeneousProj R (Fin 2) w.toList.length a)))
    (hX : ∀ j : Fin 2, Φ (WordSeries.X j) = ∑ i : Fin 2, M i j • WordSeries.X i) :
    Φ = tensorExtend M := by
  have hmon : ∀ v : FreeMonoid (Fin 2),
      Φ (WordSeries.monomial v 1) = tensorExtend M (WordSeries.monomial v 1) := fun v ↦ by
    rw [show WordSeries.monomial v (1 : R) = (v.toList.map WordSeries.X).prod by
      rw [WordSeries.list_prod_X, FreeMonoid.ofList_toList],
      map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1; exact List.map_congr_left fun j _ ↦ by simp [hX j]
  have hhom : ∀ n a, Φ (WordSeries.homogeneousProj R (Fin 2) n a) =
      tensorExtend M (WordSeries.homogeneousProj R (Fin 2) n a) := fun n a ↦ by
    rw [homogeneousProj_eq_sum_wordsOfLength, map_sum, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, map_smul, hmon v]
  ext a w
  rw [hdeg w a, hhom w.toList.length a, ← tensorExtend_homogeneousProj,
    WordSeries.coeff_homogeneousProj, ite_eq_left rfl]

/-- Tensor extension of a scalar multiple $c I_2$ multiplies degree-$n$ coefficients by $c^n$. -/
theorem tensorExtend_smul_one_coeff (c : R) (w : FreeMonoid (Fin 2)) (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (tensorExtend (c • (1 : Matrix (Fin 2) (Fin 2) R)) a) =
      c ^ w.toList.length * WordSeries.coeff w a := by
  rw [coeff_tensorExtend]
  let f₀ : Fin w.toList.length → Fin 2 := fun k ↦ w.toList[k]
  rw [Finset.sum_eq_single f₀]
  · rw [show FreeMonoid.ofList (List.ofFn f₀) = w from FreeMonoid.ext (by simp [f₀])]; simp [f₀]
  · intro f _ hf
    have ⟨k, hk⟩ : ∃ k, w.toList[k] ≠ f k := by
      by_contra h; push Not at h; exact hf (funext fun k ↦ (h k).symm)
    have hp : ∏ i : Fin w.toList.length,
        (c • (1 : Matrix (Fin 2) (Fin 2) R)) (w.toList[i]) (f i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k)
        (by rw [Matrix.smul_apply, Matrix.one_apply_ne hk, smul_zero])
    rw [hp, zero_mul]
  · simp

/-- Tensor extension of $-I_2$ multiplies degree-$n$ coefficients by $(-1)^n$. -/
theorem tensorExtend_neg_one_coeff (w : FreeMonoid (Fin 2)) (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (tensorExtend (-1 : Matrix (Fin 2) (Fin 2) R) a) =
      (-1 : R) ^ w.toList.length * WordSeries.coeff w a := by
  simpa only [neg_one_smul] using tensorExtend_smul_one_coeff (-1 : R) w a

end TensorExtend

/-! ### 3. Planar Rotations and Infinitesimal Rotation Derivation -/

/-- Counterclockwise planar rotation matrix $R(\theta) \in \mathrm{SO}(2)$ by angle $\theta$. -/
def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ := rfl

@[simp] theorem rotMatrix_zero : rotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix_def]

/-- Rotation matrices compose by angle addition: $R(\theta + \phi) = R(\theta) R(\phi)$. -/
theorem rotMatrix_add (θ φ : ℝ) : rotMatrix (θ + φ) = rotMatrix θ * rotMatrix φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem rotMatrix_neg_mul (θ : ℝ) : rotMatrix (-θ) * rotMatrix θ = 1 := by
  rw [← rotMatrix_add, neg_add_cancel, rotMatrix_zero]

@[simp] theorem rotMatrix_mul_neg (θ : ℝ) : rotMatrix θ * rotMatrix (-θ) = 1 := by
  rw [← rotMatrix_add, add_neg_cancel, rotMatrix_zero]

/-- Skew-symmetric quarter-turn matrix $J = R(\pi / 2)$ over a commutative ring `R`. -/
def jMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

theorem jMatrix_def (R : Type*) [CommRing R] :
    jMatrix R = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := rfl

/-- Evaluating `rotMatrix` at $\pi / 2$ yields `jMatrix ℝ`. -/
theorem rotMatrix_pi_div_two : rotMatrix (Real.pi / 2) = jMatrix ℝ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix_def, jMatrix_def]

/-- Rotation by $\pi$ equals `-1` on $\mathbb{R}^2$. -/
theorem rotMatrix_pi : rotMatrix Real.pi = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatrix_def]

/-- Tensor-series rotation $\mathbf{R}(\theta)$ on real formal tensor series. -/
def rotSeries (θ : ℝ) : RealTensorSeries →ₐ[ℝ] RealTensorSeries := tensorExtend (rotMatrix θ)

/-- Tensor-series rotation $\mathbf{R}(\theta)$ on complex formal tensor series. -/
def rotSeriesC (θ : ℝ) : ComplexTensorSeries →ₐ[ℂ] ComplexTensorSeries :=
  tensorExtend ((rotMatrix θ).map Complex.ofReal)

theorem rotSeries_def (θ : ℝ) : rotSeries θ = tensorExtend (rotMatrix θ) := rfl
theorem rotSeriesC_def (θ : ℝ) : rotSeriesC θ = tensorExtend ((rotMatrix θ).map Complex.ofReal) :=
  rfl

@[simp] theorem rotSeries_zero : rotSeries 0 = AlgHom.id ℝ _ := by
  rw [rotSeries_def, rotMatrix_zero, tensorExtend_one_matrix]

/-- Tensor-series rotations compose by angle addition. -/
theorem rotSeries_add (θ φ : ℝ) : rotSeries (θ + φ) = (rotSeries θ).comp (rotSeries φ) := by
  rw [rotSeries_def, rotSeries_def, rotSeries_def, rotMatrix_add, tensorExtend_mul_matrix]

@[simp] theorem rotSeries_neg_comp (θ : ℝ) :
    (rotSeries (-θ)).comp (rotSeries θ) = AlgHom.id ℝ _ := by
  rw [← rotSeries_add, neg_add_cancel, rotSeries_zero]

@[simp] theorem rotSeries_comp_neg (θ : ℝ) :
    (rotSeries θ).comp (rotSeries (-θ)) = AlgHom.id ℝ _ := by
  rw [← rotSeries_add, add_neg_cancel, rotSeries_zero]

@[simp] theorem rotSeries_e1R (θ : ℝ) :
    rotSeries θ e1R = Real.cos θ • e1R + Real.sin θ • e2R := by
  rw [rotSeries_def, e1R_def, tensorExtend_X, Fin.sum_univ_two, ← e1R_def, ← e2R_def]
  simp [rotMatrix_def]

@[simp] theorem rotSeries_e2R (θ : ℝ) :
    rotSeries θ e2R = (-Real.sin θ) • e1R + Real.cos θ • e2R := by
  rw [rotSeries_def, e2R_def, tensorExtend_X, Fin.sum_univ_two, ← e1R_def, ← e2R_def]
  simp [rotMatrix_def]

/-- Rotational invariance of the isotropic tensor $e_1 \otimes e_1 + e_2 \otimes e_2$. -/
@[simp] theorem rotSeries_isoTensorR (θ : ℝ) : rotSeries θ isoTensorR = isoTensorR := by
  rw [isoTensorR_def, map_add, map_mul, map_mul, rotSeries_e1R, rotSeries_e2R]
  have hsc : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    simpa only [sq] using Real.cos_sq_add_sin_sq θ
  ext w
  rw [WordSeries.coeff_add, WordSeries.coeff_add, WordSeries.coeff_mul, WordSeries.coeff_mul,
    WordSeries.coeff_mul, WordSeries.coeff_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul]
  linear_combination (WordSeries.coeff p.1 e1R * WordSeries.coeff p.2 e1R +
    WordSeries.coeff p.1 e2R * WordSeries.coeff p.2 e2R) * hsc

@[simp] theorem rotSeriesC_ofRealSeries (θ : ℝ) (a : RealTensorSeries) :
    rotSeriesC θ (ofRealSeries a) = ofRealSeries (rotSeries θ a) := by
  rw [rotSeriesC_def, rotSeries_def, tensorExtend_ofReal]

section TensorDeriv
variable {R : Type*} [CommRing R]

/-- Degree-preserving $R$-linear derivation of `WordSeries (Fin 2) R` extending a $2 \times 2$
matrix `D` on single-letter generators. -/
def tensorDeriv (D : Matrix (Fin 2) (Fin 2) R) :
    WordSeries (Fin 2) R →ₗ[R] WordSeries (Fin 2) R where
  toFun a := WordSeries.mk fun w ↦
    ∑ k : Fin w.toList.length, ∑ c : Fin 2,
      D (w.toList[k]) c * WordSeries.coeff (FreeMonoid.ofList (w.toList.set k.1 c)) a
  map_add' a b := by ext w; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    ext w
    simp only [WordSeries.coeff_mk, WordSeries.coeff_smul, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tensorDeriv_def (D : Matrix (Fin 2) (Fin 2) R) (a : WordSeries (Fin 2) R) :
    tensorDeriv D a = WordSeries.mk fun w ↦
      ∑ k : Fin w.toList.length, ∑ c : Fin 2,
        D (w.toList[k]) c * WordSeries.coeff (FreeMonoid.ofList (w.toList.set k.1 c)) a := rfl

@[simp] theorem coeff_tensorDeriv (D : Matrix (Fin 2) (Fin 2) R) (w : FreeMonoid (Fin 2))
    (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (tensorDeriv D a) =
      ∑ k : Fin w.toList.length, ∑ c : Fin 2,
        D (w.toList[k]) c * WordSeries.coeff (FreeMonoid.ofList (w.toList.set k.1 c)) a := by
  rw [tensorDeriv_def, WordSeries.coeff_mk]

private lemma list_take_set_of_lt {l : List (Fin 2)} {k j : ℕ} (_hk : k < j) (c : Fin 2) :
    (l.set k c).take j = (l.take j).set k c :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp [List.getElem_take, List.getElem_set]

private lemma list_drop_set_of_lt {l : List (Fin 2)} {k j : ℕ} (hk : k < j) (c : Fin 2) :
    (l.set k c).drop j = l.drop j :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by
    simp only [List.getElem_drop, List.getElem_set]; rw [ite_eq_right (by omega)]

private lemma list_take_set_of_le {l : List (Fin 2)} {k j : ℕ} (hk : j ≤ k) (c : Fin 2) :
    (l.set k c).take j = l.take j :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [List.getElem_take, List.getElem_set]
    have hij : i < j := by simp at hi; omega
    rw [ite_eq_right (by omega)]

private lemma list_drop_set_of_le {l : List (Fin 2)} {k j : ℕ} (hk : j ≤ k) (c : Fin 2) :
    (l.set k c).drop j = (l.drop j).set (k - j) c :=
  List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [List.getElem_drop, List.getElem_set]
    by_cases h : k = j + i
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Leibniz rule for `tensorDeriv D`. -/
theorem tensorDeriv_mul (D : Matrix (Fin 2) (Fin 2) R) (a b : WordSeries (Fin 2) R) :
    tensorDeriv D (a * b) = tensorDeriv D a * b + a * tensorDeriv D b := by
  ext w
  rw [coeff_tensorDeriv, WordSeries.coeff_add, WordSeries.coeff_mul, WordSeries.coeff_mul,
    FreeMonoid.sum_mulAntidiagonal, FreeMonoid.sum_mulAntidiagonal, ← Finset.sum_add_distrib]
  have hmul : ∀ (k : Fin w.toList.length) (c : Fin 2),
      WordSeries.coeff (FreeMonoid.ofList (w.toList.set k.1 c)) (a * b) =
        ∑ j ∈ Finset.range (w.toList.length + 1),
          WordSeries.coeff (FreeMonoid.ofList ((w.toList.set k.1 c).take j)) a *
            WordSeries.coeff (FreeMonoid.ofList ((w.toList.set k.1 c).drop j)) b := fun _ _ ↦ by
    rw [WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal]; simp
  simp_rw [hmul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨m, hjm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have htake : (FreeMonoid.ofList (w.toList.take j)).toList.length = j :=
    List.length_take_of_le (by omega)
  have hdrop : (FreeMonoid.ofList (w.toList.drop j)).toList.length = m := by simp; omega
  have hsplit_k : ∑ k : Fin w.toList.length, ∑ c : Fin 2, D (w.toList[k]) c *
      (WordSeries.coeff (FreeMonoid.ofList ((w.toList.set k.1 c).take j)) a *
        WordSeries.coeff (FreeMonoid.ofList ((w.toList.set k.1 c).drop j)) b) =
      (∑ k₁ : Fin j, ∑ c : Fin 2, D (w.toList[k₁.1]'(by omega)) c *
        (WordSeries.coeff (FreeMonoid.ofList ((w.toList.take j).set k₁.1 c)) a *
          WordSeries.coeff (FreeMonoid.ofList (w.toList.drop j)) b)) +
      (∑ k₂ : Fin m, ∑ c : Fin 2, D (w.toList[j + k₂.1]'(by omega)) c *
        (WordSeries.coeff (FreeMonoid.ofList (w.toList.take j)) a *
          WordSeries.coeff (FreeMonoid.ofList ((w.toList.drop j).set k₂.1 c)) b)) := by
    refine (Fintype.sum_equiv (finCongr hjm) _
      (fun k : Fin (j + m) ↦ ∑ c : Fin 2, D (w.toList[k.1]'(by omega)) c *
        (WordSeries.coeff (FreeMonoid.ofList ((w.toList.set k.1 c).take j)) a *
          WordSeries.coeff (FreeMonoid.ofList ((w.toList.set k.1 c).drop j)) b))
      fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_add]; congr 1
    · exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [list_take_set_of_lt k₁.2, list_drop_set_of_lt k₁.2]
    · exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [list_take_set_of_le (Nat.le_add_right j k₂.1),
          list_drop_set_of_le (Nat.le_add_right j k₂.1)]
  rw [hsplit_k, coeff_tensorDeriv, coeff_tensorDeriv]; congr 1
  · rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (finCongr htake) _ _ fun _ ↦ ?_).symm
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [finCongr, mul_assoc]
  · rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (finCongr hdrop) _ _ fun k₂ ↦ ?_).symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    have hk : (FreeMonoid.ofList (w.toList.drop j)).toList[k₂] = w.toList[j + k₂.1]'(by omega) := by
      simp
    simp only [hk, finCongr_apply, Fin.val_cast]; ring

private def updateSwapEquiv {n : ℕ} (j : Fin n) :
    ((Fin n → Fin 2) × Fin 2) ≃ ((Fin n → Fin 2) × Fin 2) where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := Prod.ext (by ext k; by_cases h : k = j <;> simp [h]) (by simp)
  right_inv p := Prod.ext (by ext k; by_cases h : k = j <;> simp [h]) (by simp)

private lemma list_ofFn_update {n : ℕ} (f : Fin n → Fin 2) (j : Fin n) (c : Fin 2) :
    List.ofFn (Function.update f j c) = (List.ofFn f).set j.1 c :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases h : j.1 = i
    · rw [ite_eq_left h, show (⟨i, by simp at hi; omega⟩ : Fin n) = j from Fin.ext h.symm,
        Function.update_self]
    · rw [ite_eq_right h,
        Function.update_of_ne fun heq ↦ h (congrArg Fin.val heq).symm]

private lemma coeff_tensorExtend_tensorDeriv (M D : Matrix (Fin 2) (Fin 2) R)
    (w : FreeMonoid (Fin 2)) (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (tensorExtend M (tensorDeriv D a)) =
      ∑ j : Fin w.toList.length, ∑ f : Fin w.toList.length → Fin 2,
        (∏ k ∈ Finset.univ.erase j, M (w.toList[k]) (f k)) * (M * D) (w.toList[j]) (f j) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a := by
  rw [coeff_tensorExtend]
  have hinner : ∀ g : Fin w.toList.length → Fin 2,
      WordSeries.coeff (FreeMonoid.ofList (List.ofFn g)) (tensorDeriv D a) =
        ∑ j : Fin w.toList.length, ∑ d : Fin 2,
          D (g j) d * WordSeries.coeff (FreeMonoid.ofList (List.ofFn (Function.update g j d))) a :=
    fun g ↦ by
      rw [coeff_tensorDeriv]
      have hlen : (FreeMonoid.ofList (List.ofFn g)).toList.length = w.toList.length := by simp
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      have hj : (FreeMonoid.ofList (List.ofFn g)).toList[j] = g (finCongr hlen j) := by
        change (List.ofFn g)[j.1]'_ = g ⟨j.1, _⟩; simp
      have hset : FreeMonoid.ofList ((FreeMonoid.ofList (List.ofFn g)).toList.set j.1 d) =
          FreeMonoid.ofList (List.ofFn (Function.update g (finCongr hlen j) d)) :=
        congrArg FreeMonoid.ofList (list_ofFn_update g (finCongr hlen j) d).symm
      rw [hj, hset]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstep1 : ∑ g : Fin w.toList.length → Fin 2, ∑ d : Fin 2,
      (∏ k : Fin w.toList.length, M (w.toList[k]) (g k)) *
        (D (g j) d * WordSeries.coeff (FreeMonoid.ofList (List.ofFn (Function.update g j d))) a) =
      ∑ f : Fin w.toList.length → Fin 2, ∑ c : Fin 2,
        (∏ k ∈ Finset.univ.erase j, M (w.toList[k]) (f k)) *
          (M (w.toList[j]) c * D c (f j)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (updateSwapEquiv j) _ _ fun p ↦ ?_
    simp only [updateSwapEquiv, Equiv.coe_fn_mk]
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ M (w.toList[k]) (p.1 k)) (Finset.mem_univ j)]
    have hprod : ∏ k ∈ Finset.univ.erase j, M (w.toList[k]) (p.1 k) =
        ∏ k ∈ Finset.univ.erase j, M (w.toList[k]) (Function.update p.1 j p.2 k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [hprod, Function.update_self]; ring
  rw [hstep1]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]

/-- Intertwining identity between `tensorExtend M` and `tensorDeriv` whenever $M D_1 = D_2 M$. -/
theorem tensorExtend_tensorDeriv_comm (M D₁ D₂ : Matrix (Fin 2) (Fin 2) R)
    (hMD : M * D₁ = D₂ * M) (a : WordSeries (Fin 2) R) :
    tensorExtend M (tensorDeriv D₁ a) = tensorDeriv D₂ (tensorExtend M a) := by
  ext w; rw [coeff_tensorExtend_tensorDeriv, hMD, coeff_tensorDeriv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∀ c : Fin 2,
      WordSeries.coeff (FreeMonoid.ofList (w.toList.set j.1 c)) (tensorExtend M a) =
        ∑ f : Fin w.toList.length → Fin 2,
          (∏ k ∈ Finset.univ.erase j, M (w.toList[k]) (f k)) * M c (f j) *
            WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a := fun c ↦ by
    rw [coeff_tensorExtend]
    have hlen : (FreeMonoid.ofList (w.toList.set j.1 c)).toList.length = w.toList.length := by simp
    refine Fintype.sum_equiv (Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin 2))) _ _ fun f ↦ ?_
    rw [show List.ofFn f = List.ofFn (Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin 2)) f) from
      List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp [Equiv.arrowCongr, finCongr])]
    congr 1
    let g := Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin 2)) f
    have hpe : ∏ k : Fin (FreeMonoid.ofList (w.toList.set j.1 c)).toList.length,
        M ((FreeMonoid.ofList (w.toList.set j.1 c)).toList[k]) (f k) =
        ∏ k : Fin w.toList.length, M ((w.toList.set j.1 c)[k.1]'(by simp)) (g k) :=
      Fintype.prod_equiv (finCongr hlen) _ _ fun _ ↦ by simp [g, Equiv.arrowCongr, finCongr]
    have hrest : ∏ k ∈ Finset.univ.erase j, M ((w.toList.set j.1 c)[k.1]'(by simp)) (g k) =
        ∏ k ∈ Finset.univ.erase j, M (w.toList[k]) (g k) :=
      Finset.prod_congr rfl fun k hk ↦ by
        simp [show j.1 ≠ k.1 from fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h.symm)]
    rw [hpe, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hrest,
      List.getElem_set_self, mul_comm]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end TensorDeriv

/-- The infinitesimal planar rotation derivation $f$ on `WordSeries (Fin 2) R`, extending
$J = R(\pi / 2)$ as a derivation. -/
def rotDeriv (R : Type*) [CommRing R] :
    WordSeries (Fin 2) R →ₗ[R] WordSeries (Fin 2) R := tensorDeriv (jMatrix R)

section RotDerivAPI
variable (R : Type*) [CommRing R]

theorem rotDeriv_def (a : WordSeries (Fin 2) R) : rotDeriv R a = tensorDeriv (jMatrix R) a := rfl

@[simp] theorem coeff_rotDeriv (w : FreeMonoid (Fin 2)) (a : WordSeries (Fin 2) R) :
    WordSeries.coeff w (rotDeriv R a) =
      ∑ k : Fin w.toList.length, ∑ c : Fin 2,
        jMatrix R (w.toList[k]) c *
          WordSeries.coeff (FreeMonoid.ofList (w.toList.set k.1 c)) a := by
  rw [rotDeriv_def, coeff_tensorDeriv]

@[simp] theorem rotDeriv_one : rotDeriv R (1 : WordSeries (Fin 2) R) = 0 := by
  classical
  ext w; rw [coeff_rotDeriv, WordSeries.coeff_zero]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  have hne : FreeMonoid.ofList (w.toList.set k.1 c) ≠ 1 := fun h ↦ by
    have hlen := congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length) h
    simp only [List.length_set, FreeMonoid.toList_one, List.length_nil] at hlen
    exact Nat.not_lt_zero k.1 (hlen ▸ k.2)
  rw [WordSeries.coeff_one, ite_eq_right hne, mul_zero]

@[simp] theorem rotDeriv_X_zero :
    rotDeriv R (WordSeries.X (0 : Fin 2) : WordSeries (Fin 2) R) = WordSeries.X 1 := by
  classical
  ext w; rw [coeff_rotDeriv, WordSeries.coeff_X]
  by_cases hlen : w.toList.length = 1
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hw : w = FreeMonoid.of a := FreeMonoid.ext ha; subst hw
    rw [sum_fin_length_of]
    have hset : ∀ c : Fin 2, FreeMonoid.ofList
        ((FreeMonoid.of a).toList.set (⟨0, by simp⟩ : Fin (FreeMonoid.of a).toList.length).1 c) =
        FreeMonoid.of c := fun _ ↦ rfl
    have hget : (FreeMonoid.of a).toList[(⟨0, by simp⟩ : Fin (FreeMonoid.of a).toList.length)] =
        a := rfl
    simp_rw [hset, hget, Fin.sum_univ_two]
    fin_cases a <;> simp [jMatrix_def, freeMonoid_of_zero_ne_one, freeMonoid_of_zero_ne_one.symm]
  · rw [ite_eq_right (fun h ↦ hlen (by rw [h]; rfl))]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : FreeMonoid.ofList (w.toList.set k.1 c) ≠ FreeMonoid.of 0 := fun h ↦
      hlen (by simpa only [List.length_set, FreeMonoid.toList_of, List.length_singleton] using
        congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length) h)
    rw [WordSeries.coeff_X, ite_eq_right hne, mul_zero]

@[simp] theorem rotDeriv_X_one :
    rotDeriv R (WordSeries.X (1 : Fin 2) : WordSeries (Fin 2) R) = -WordSeries.X 0 := by
  classical
  ext w; rw [coeff_rotDeriv, WordSeries.coeff_neg, WordSeries.coeff_X]
  by_cases hlen : w.toList.length = 1
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have hw : w = FreeMonoid.of a := FreeMonoid.ext ha; subst hw
    rw [sum_fin_length_of]
    have hset : ∀ c : Fin 2, FreeMonoid.ofList
        ((FreeMonoid.of a).toList.set (⟨0, by simp⟩ : Fin (FreeMonoid.of a).toList.length).1 c) =
        FreeMonoid.of c := fun _ ↦ rfl
    have hget : (FreeMonoid.of a).toList[(⟨0, by simp⟩ : Fin (FreeMonoid.of a).toList.length)] =
        a := rfl
    simp_rw [hset, hget, Fin.sum_univ_two]
    fin_cases a <;> simp [jMatrix_def, freeMonoid_of_zero_ne_one, freeMonoid_of_zero_ne_one.symm]
  · rw [ite_eq_right (fun h ↦ hlen (by rw [h]; rfl)), neg_zero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hne : FreeMonoid.ofList (w.toList.set k.1 c) ≠ FreeMonoid.of 1 := fun h ↦
      hlen (by simpa only [List.length_set, FreeMonoid.toList_of, List.length_singleton] using
        congrArg (fun v : FreeMonoid (Fin 2) ↦ v.toList.length) h)
    rw [WordSeries.coeff_X, ite_eq_right hne, mul_zero]

/-- Leibniz rule for the infinitesimal rotation derivation `rotDeriv`. -/
theorem rotDeriv_mul (a b : WordSeries (Fin 2) R) :
    rotDeriv R (a * b) = rotDeriv R a * b + a * rotDeriv R b := tensorDeriv_mul (jMatrix R) a b

/-- `rotDeriv` preserves each homogeneous degree component. -/
theorem rotDeriv_homogeneousProj (n : ℕ) (a : WordSeries (Fin 2) R) :
    WordSeries.homogeneousProj R (Fin 2) n (rotDeriv R a) =
      rotDeriv R (WordSeries.homogeneousProj R (Fin 2) n a) := by
  ext w; rw [WordSeries.coeff_homogeneousProj, coeff_rotDeriv, coeff_rotDeriv]
  simp only [WordSeries.coeff_homogeneousProj, List.length_set]
  by_cases hw : w.toList.length = n <;> simp [hw]

end RotDerivAPI

/-- `rotDeriv` commutes with complexification. -/
theorem rotDeriv_ofReal (a : RealTensorSeries) :
    rotDeriv ℂ (ofRealSeries a) = ofRealSeries (rotDeriv ℝ a) := by
  ext w; rw [coeff_rotDeriv, coeff_ofRealSeries, coeff_rotDeriv, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [coeff_ofRealSeries, Complex.ofReal_mul]; congr 1
  generalize w.toList[k] = i; fin_cases i <;> fin_cases c <;> simp [jMatrix_def]

/-- Rotation $\mathbf{R}(\theta)$ commutes with the infinitesimal rotation derivation $f$. -/
theorem rotSeries_rotDeriv_comm (θ : ℝ) (a : RealTensorSeries) :
    rotSeries θ (rotDeriv ℝ a) = rotDeriv ℝ (rotSeries θ a) := by
  rw [rotSeries_def, rotDeriv_def, rotDeriv_def]
  refine tensorExtend_tensorDeriv_comm (rotMatrix θ) (jMatrix ℝ) (jMatrix ℝ) ?_ a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrix_def, jMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hasDerivAt_rotMatrix_entry (i j : Fin 2) (θ : ℝ) :
    HasDerivAt (fun t ↦ rotMatrix t i j) ((rotMatrix θ * jMatrix ℝ) i j) θ := by
  fin_cases i <;> fin_cases j
  · simpa [rotMatrix_def, jMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] using
      Real.hasDerivAt_cos θ
  · have hd : HasDerivAt (fun t ↦ -Real.sin t) (-Real.cos θ) θ :=
      HasDerivAt.neg (Real.hasDerivAt_sin θ)
    simpa [rotMatrix_def, jMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] using hd
  · simpa [rotMatrix_def, jMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] using
      Real.hasDerivAt_sin θ
  · simpa [rotMatrix_def, jMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] using
      Real.hasDerivAt_cos θ

/-- Differentiating each word coefficient of $\mathbf{R}(\theta)[a]$ with respect to $\theta$
yields the corresponding coefficient of $\mathbf{R}(\theta)[f(a)]$. -/
theorem hasDerivAt_coeff_rotSeries (w : FreeMonoid (Fin 2)) (a : RealTensorSeries) (θ : ℝ) :
    HasDerivAt (fun t ↦ WordSeries.coeff w (rotSeries t a))
      (WordSeries.coeff w (rotSeries θ (rotDeriv ℝ a))) θ := by
  rw [show (fun t ↦ WordSeries.coeff w (rotSeries t a)) =
      fun t ↦ ∑ f : Fin w.toList.length → Fin 2,
        (∏ k : Fin w.toList.length, rotMatrix t (w.toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a from
    funext fun t ↦ by rw [rotSeries_def, coeff_tensorExtend]]
  have hderiv := HasDerivAt.fun_sum (𝕜 := ℝ) (F := ℝ) (u := Finset.univ) (x := θ)
    (A := fun (f : Fin w.toList.length → Fin 2) t ↦
      (∏ k : Fin w.toList.length, rotMatrix t (w.toList[k]) (f k)) *
        WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) a)
    fun f _ ↦ (HasDerivAt.fun_finsetProd (u := Finset.univ) fun k _ ↦
      hasDerivAt_rotMatrix_entry (w.toList[k]) (f k) θ).mul_const _
  convert hderiv using 1
  rw [rotSeries_def, rotDeriv_def, coeff_tensorExtend_tensorDeriv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_mul]; simp only [smul_eq_mul]

/-- Second-order differentiation law for rotated series coefficients. -/
theorem hasDerivAt_coeff_rotSeries_rotDeriv (w : FreeMonoid (Fin 2)) (a : RealTensorSeries)
    (θ : ℝ) :
    HasDerivAt (fun t ↦ WordSeries.coeff w (rotSeries t (rotDeriv ℝ a)))
      (WordSeries.coeff w (rotSeries θ (rotDeriv ℝ (rotDeriv ℝ a)))) θ :=
  hasDerivAt_coeff_rotSeries w (rotDeriv ℝ a) θ

end Papers.arxiv_2311_03279
