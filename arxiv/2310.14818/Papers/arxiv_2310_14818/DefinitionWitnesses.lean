module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike R Jeffrey, "Elementary catastrophes
   underlying bifurcations of vector fields and PDEs", arXiv:2310.14818,
   https://arxiv.org/abs/2310.14818v1, DOI: https://doi.org/10.1088/1361-6544/ad5637. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14818.Definitions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Non-Vacuity and Separation Witnesses for Underlying Catastrophes

This module provides non-vacuity, negative, and subrank-separation witnesses for the definitions
in `Papers.arxiv_2310_14818.Definitions`, including the closing-remarks family
`\mathbf{F} = (x_1 + x_2^2, x_1^2 + \alpha_1 x_1 + \alpha_2 + x_2^2 + k x_1)` from Section
`\label{sec:conc}` of Mike R. Jeffrey, *Elementary catastrophes underlying bifurcations of vector
fields and PDEs* (`arXiv:2310.14818v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_14818.exists_fullFold_witness`: concrete `C^∞` planar fold with full
  subrank `1` and full codimension-1 underlying catastrophe at `(0, 0)`.
* `Papers.arxiv_2310_14818.exists_fullSubrank_not_catastrophe_witness`: non-singular planar
  system vanishing at `(0, 0)` with full subrank `1` that is not an underlying catastrophe.
* `Papers.arxiv_2310_14818.secConcField`, `Papers.arxiv_2310_14818.secConcField_def`,
  `Papers.arxiv_2310_14818.secConcField_zero`, `Papers.arxiv_2310_14818.secConcField_one`,
  `Papers.arxiv_2310_14818.exists_catastrophe_not_fullSubrank_witness`: Section
  `\label{sec:conc}` (`k = 0`) witness exhibiting an underlying catastrophe and nonzero
  `\mathcal{G}_{2, k}` for every `k` while failing full subrank (`subrank = 0 < 1`) and failing
  `\mathcal{B}_{2, 2} = 0`.
* `Papers.arxiv_2310_14818.exists_catastrophe_subrank_fold_witness`: Section `\label{sec:conc}`
  (`k ≠ 0, k ≠ 1`) witness restoring full subrank `1` with a fold at `(0, 0)` where
  `\mathcal{B}_{2, 1}, \mathcal{B}_{2, 2} ≠ 0`.
* `Papers.arxiv_2310_14818.secConcField_one_higher_catastrophe`: exceptional `k = 1` witness
  for `secConcField` satisfying `k ≠ 0` and full subrank while `\mathcal{B}_{2, 1}(0; 0) =
  \mathcal{B}_{2, 2}(0; 0) = 0`, producing a codimension-2 underlying catastrophe at `(0, 0)`.

## Source correspondence

* `BG-TB-unifiedR.tex` (`arXiv:2310.14818v1`):
  - Section `\label{sec:intro}`, `\label{sec:bg}`: non-vacuity and sharpness of
    `HasFullSubrankAt`, `IsUnderlyingCatastropheAt`, `IsFullUnderlyingCatastropheAt`.
  - Section `\label{sec:conc}` (line 919): `k = 0` vs `k ≠ 0` subrank separation family.

## Formalization Notes

* Line 919 writes `k₁` for `k` and claims `B_{2,1}(0;0), B_{2,2}(0;0) ≠ 0` whenever `k ≠ 0`,
  omitting the exceptional value `k = 1` where `B_{2,1}(0;0) = B_{2,2}(0;0) = 0`.
-/

public section

open Filter Matrix Topology
open scoped ContDiff

namespace Papers.arxiv_2310_14818

section Witnesses

private noncomputable def coordProj {ι : Type*} (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i

private lemma hasFDerivAt_coord {ι : Type*} (i : ι) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ y i) (coordProj i) x :=
  (coordProj i).hasFDerivAt

private lemma hasFDerivAt_coord_sq {ι : Type*} [Finite ι] (i : ι) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ y i ^ 2) ((2 * x i) • coordProj i) x := by
  let _ := Fintype.ofFinite ι
  have h := (hasFDerivAt_coord i x).mul (hasFDerivAt_coord i x)
  convert h using 1
  · ext y; exact pow_two (y i)
  · ext v; simp; ring

private lemma coordProj_single {ι : Type*} [DecidableEq ι] (i j : ι) :
    coordProj i (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  simp [coordProj, Pi.single_apply]

/-- Non-vacuity witness: the planar fold `(x₁² + α₁ + x₂, x₂)` at `(0, 0)` has full subrank `1`
and exhibits a full underlying catastrophe of codimension `1`. -/
theorem exists_fullFold_witness :
    ∃ F : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ),
      ContDiff ℝ ∞ F ∧
      HasFullSubrankAt (paramSlice F 0) 0 ∧
      IsFullUnderlyingCatastropheAt F 0 0 := by
  let F : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun p i ↦
    if i.val = 0 then p.1 0 ^ 2 + p.2 0 + p.1 1 else p.1 1
  have hjac_pt : ∀ (x : Fin 2 → ℝ) (α : Fin 1 → ℝ),
      jacobianMap (paramSlice F α) x =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 2 * x 0 else 1) else (if j = 0 then 0 else 1) := by
    intro x α
    ext i j
    fin_cases i
    · have hd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + α 0 + y 1)
          ((2 * x 0) • coordProj 0 + coordProj 1) x :=
        ((hasFDerivAt_coord_sq (0 : Fin 2) x).add_const (α 0)).add (hasFDerivAt_coord 1 x)
      simp only [jacobianMap_apply, paramSlice_apply, F, ite_true]
      rw [hd.fderiv]
      fin_cases j <;> simp [coordProj_single]
    · simp only [jacobianMap_apply, paramSlice_apply, F, Nat.one_ne_zero, ite_false]
      rw [(hasFDerivAt_coord (1 : Fin 2) x).fderiv]
      fin_cases j <;> simp [coordProj_single]
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp only [F, ite_true, Nat.one_ne_zero, ite_false] <;> fun_prop
  · rw [hasFullSubrankAt_iff, subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero]
    intro j h0
    have h1 := congrFun h0 0
    rw [hjac_pt, Matrix.adjugate_fin_two] at h1
    fin_cases j <;> simp at h1
  · rw [isFullUnderlyingCatastropheAt_iff, isUnderlyingCatastropheAt_iff]
    have hF0 : F (0, 0) = 0 := by ext i; fin_cases i <;> simp [F]
    have hB1 : ∀ (x : Fin 2 → ℝ) (α : Fin 1 → ℝ),
        bDetSeq (paramSlice F α) Fin.elim0 x = 2 * x 0 := by
      intro x α
      rw [bDetSeq_zero, hjac_pt, Matrix.det_fin_two]
      simp
    have hB_0 : ∀ i : ℕ, 1 ≤ i → i ≤ 1 → bDet (paramSlice F 0) i 0 = 0 := by
      intro i hi1 hi2
      have : i = 1 := by omega
      subst this
      rw [bDet_one, ← bDetSeq_zero _ Fin.elim0, hB1]
      simp
    refine ⟨⟨hF0, hB_0⟩, fun K ↦ ?_⟩
    have haug : augSystem F K = fun p : Fin 2 ⊕ Fin 1 → ℝ ↦ fun x ↦
        match x with
        | Sum.inl i => if i.val = 0 then p (Sum.inl 0) ^ 2 + p (Sum.inr 0) + p (Sum.inl 1) else
            p (Sum.inl 1)
        | Sum.inr _ => 2 * p (Sum.inl 0) := by
      ext p x
      rcases x with i | j
      · fin_cases i <;> simp [augSystem_apply_inl, F]
      · rw [augSystem_apply_inr]
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        have hinit : (fun t : Fin (0 : Fin 1).val ↦ K ⟨t.val, Nat.lt_of_lt_of_le t.isLt
            (Nat.le_of_lt_succ (0 : Fin 1).isLt)⟩) = Fin.elim0 :=
          funext fun t ↦ Fin.elim0 t
        exact (congrArg (fun fn ↦ bDetSeq (paramSlice F (p ∘ Sum.inr)) fn (p ∘ Sum.inl))
          hinit).trans (hB1 (p ∘ Sum.inl) (p ∘ Sum.inr))
    have hjac_aug : jacobianMap (augSystem F K) (Sum.elim 0 0) =
        Matrix.of fun r c : Fin 2 ⊕ Fin 1 ↦
          match r, c with
          | Sum.inl 0, Sum.inl 1 => 1
          | Sum.inl 0, Sum.inr 0 => 1
          | Sum.inl 1, Sum.inl 1 => 1
          | Sum.inr 0, Sum.inl 0 => 2
          | _, _ => 0 := by
      rw [haug]
      ext (i | j) c
      · fin_cases i
        · have hd : HasFDerivAt (fun p : Fin 2 ⊕ Fin 1 → ℝ ↦
              p (Sum.inl 0) ^ 2 + p (Sum.inr 0) + p (Sum.inl 1))
              ((2 * (0 : ℝ)) • coordProj (Sum.inl 0) +
                coordProj (Sum.inr 0) + coordProj (Sum.inl 1)) (Sum.elim 0 0) :=
            ((hasFDerivAt_coord_sq (Sum.inl (0 : Fin 2)) (Sum.elim 0 0)).add
              (hasFDerivAt_coord (Sum.inr 0) _)).add (hasFDerivAt_coord (Sum.inl 1) _)
          simp only [jacobianMap_apply, ite_true]
          rw [hd.fderiv]
          rcases c with c | d
          · fin_cases c <;> simp [coordProj_single]
          · have : d = 0 := Fin.ext (by omega); subst this; simp [coordProj_single]
        · simp only [jacobianMap_apply, Nat.one_ne_zero, ite_false]
          rw [(hasFDerivAt_coord (Sum.inl (1 : Fin 2)) (Sum.elim 0 0)).fderiv]
          rcases c with c | d
          · fin_cases c <;> simp [coordProj_single]
          · have : d = 0 := Fin.ext (by omega); subst this; simp [coordProj_single]
      · have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        have hd : HasFDerivAt (fun p : Fin 2 ⊕ Fin 1 → ℝ ↦ 2 * p (Sum.inl 0))
            ((2 : ℝ) • coordProj (Sum.inl 0)) (Sum.elim 0 0) :=
          (hasFDerivAt_coord (Sum.inl 0) (Sum.elim 0 0)).const_mul 2
        simp only [jacobianMap_apply]
        rw [hd.fderiv]
        rcases c with c | d
        · fin_cases c <;> simp [coordProj_single]
        · have : d = 0 := Fin.ext (by omega); subst this; simp [coordProj_single]
    have hdet : gDetSeq F K 0 0 = -2 := by
      rw [gDetSeq_apply, hjac_aug]
      let e : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
        { toFun := fun i ↦ if i = 0 then Sum.inl 0 else if i = 1 then Sum.inl 1 else Sum.inr 0
          invFun := fun s ↦ match s with
            | Sum.inl 0 => 0
            | Sum.inl 1 => 1
            | Sum.inr _ => 2
          left_inv := fun i ↦ by fin_cases i <;> rfl
          right_inv := fun s ↦ by
            rcases s with i | j
            · fin_cases i <;> rfl
            · have : j = 0 := Fin.ext (by omega); subst this; rfl }
      rw [← Matrix.det_submatrix_equiv_self e]
      have hsub : ((Matrix.of fun r c : Fin 2 ⊕ Fin 1 ↦
          match r, c with
          | Sum.inl 0, Sum.inl 1 => (1 : ℝ)
          | Sum.inl 0, Sum.inr 0 => 1
          | Sum.inl 1, Sum.inl 1 => 1
          | Sum.inr 0, Sum.inl 0 => 2
          | _, _ => 0).submatrix e e) =
          Matrix.of fun a b : Fin 3 ↦
            if a = 0 then (if b = 0 then (0 : ℝ) else 1)
            else if a = 1 then (if b = 1 then 1 else 0)
            else (if b = 0 then 2 else 0) := by
        ext a b
        fin_cases a <;> fin_cases b <;> rfl
      rw [hsub, Matrix.det_fin_three]
      norm_num
    rw [hdet]
    norm_num

/-- Negative witness: the non-singular system `(x₁ + α₁, x₂)` at `(0, 0)` vanishes and has full
subrank `1`, yet is not an underlying catastrophe since `\mathcal{B}_1(0; 0) = 1 ≠ 0`. -/
theorem exists_fullSubrank_not_catastrophe_witness :
    ∃ F : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ),
      ContDiff ℝ ∞ F ∧
      F (0, 0) = 0 ∧
      HasFullSubrankAt (paramSlice F 0) 0 ∧
      ¬ IsUnderlyingCatastropheAt F 0 0 := by
  let F : (Fin 2 → ℝ) × (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun p i ↦
    if i.val = 0 then p.1 0 + p.2 0 else p.1 1
  have hjac : jacobianMap (paramSlice F 0) 0 = 1 := by
    ext i j
    fin_cases i
    · have hd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + (0 : ℝ)) (coordProj 0) 0 :=
        (hasFDerivAt_coord 0 0).add_const 0
      simp only [jacobianMap_apply, paramSlice_apply, F, ite_true, Pi.zero_apply]
      rw [hd.fderiv]
      fin_cases j <;> simp [coordProj_single]
    · simp only [jacobianMap_apply, paramSlice_apply, F, Nat.one_ne_zero, ite_false]
      rw [(hasFDerivAt_coord (1 : Fin 2) 0).fderiv]
      fin_cases j <;> simp [coordProj_single]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp only [F, ite_true, Nat.one_ne_zero, ite_false] <;> fun_prop
  · ext i; fin_cases i <;> simp [F]
  · rw [hasFullSubrankAt_iff, subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero, hjac]
    intro j hj
    have hjj := congrFun hj j
    simp at hjj
  · intro hcat
    rw [isUnderlyingCatastropheAt_iff] at hcat
    have h1 := hcat.2 1 le_rfl le_rfl
    rw [bDet_one, hjac, Matrix.det_one] at h1
    exact one_ne_zero h1

/-- The Section `\label{sec:conc}` subrank-separation family
`(x₁ + x₂², x₁² + α₁ x₁ + α₂ + x₂² + k x₁)`. -/
def secConcField (k : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    Fin 2 → ℝ := fun i ↦
  if i.val = 0 then p.1 0 + p.1 1 ^ 2
  else p.1 0 ^ 2 + (p.2 0 + k) * p.1 0 + p.2 1 + p.1 1 ^ 2

/-- Definitional equation for `Papers.arxiv_2310_14818.secConcField`. -/
theorem secConcField_def (k : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :
    secConcField k p i = if i.val = 0 then p.1 0 + p.1 1 ^ 2
      else p.1 0 ^ 2 + (p.2 0 + k) * p.1 0 + p.2 1 + p.1 1 ^ 2 := by rfl

/-- First component of `Papers.arxiv_2310_14818.secConcField`. -/
@[simp, grind =]
theorem secConcField_zero (k : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    secConcField k p 0 = p.1 0 + p.1 1 ^ 2 := by rfl

/-- Second component of `Papers.arxiv_2310_14818.secConcField`. -/
@[simp, grind =]
theorem secConcField_one (k : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    secConcField k p 1 = p.1 0 ^ 2 + (p.2 0 + k) * p.1 0 + p.2 1 + p.1 1 ^ 2 := by rfl

private lemma contDiff_secConcField (k : ℝ) : ContDiff ℝ ∞ (secConcField k) := by
  rw [contDiff_pi, Fin.forall_fin_two]
  constructor
  · simp only [secConcField_zero]; fun_prop
  · simp only [secConcField_one]; fun_prop

private lemma jacobianMap_secConcField (k : ℝ) (x α : Fin 2 → ℝ) :
    jacobianMap (paramSlice (secConcField k) α) x =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 2 * x 1)
        else (if j = 0 then 2 * x 0 + (α 0 + k) else 2 * x 1) := by
  ext i j
  fin_cases i
  · have hd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 + y 1 ^ 2)
        (coordProj 0 + (2 * x 1) • coordProj 1) x :=
      (hasFDerivAt_coord 0 x).add (hasFDerivAt_coord_sq (1 : Fin 2) x)
    simp only [Fin.zero_eta, jacobianMap_apply, paramSlice_apply, secConcField_zero]
    rw [hd.fderiv]
    fin_cases j <;> simp [coordProj_single]
  · have hd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + (α 0 + k) * y 0 + α 1 + y 1 ^ 2)
        ((2 * x 0 + (α 0 + k)) • coordProj 0 + (2 * x 1) • coordProj 1) x := by
      have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (α 0 + k) * y 0)
          ((α 0 + k) • coordProj 0) x :=
        (hasFDerivAt_coord (0 : Fin 2) x).const_mul (α 0 + k)
      convert (((hasFDerivAt_coord_sq (0 : Fin 2) x).add h1).add_const (α 1)).add
        (hasFDerivAt_coord_sq (1 : Fin 2) x) using 1
      ext v; simp; ring
    simp only [Fin.mk_one, jacobianMap_apply, paramSlice_apply, secConcField_one]
    rw [hd.fderiv]
    fin_cases j <;> simp [coordProj_single]

private lemma bDetSeq_zero_secConcField (k : ℝ) (x α : Fin 2 → ℝ) :
    bDetSeq (paramSlice (secConcField k) α) Fin.elim0 x =
      2 * x 1 * (1 - 2 * x 0 - (α 0 + k)) := by
  rw [bDetSeq_zero, jacobianMap_secConcField, Matrix.det_fin_two]
  simp; ring

private lemma bDetSeq_one_secConcField (k : ℝ) (m : Fin 2) (x α : Fin 2 → ℝ) :
    bDetSeq (paramSlice (secConcField k) α) (fun _ : Fin 1 ↦ m) x =
      if m = 0 then
        (-4 * x 1) * (2 * x 1) - (2 * (1 - 2 * x 0 - (α 0 + k))) * (2 * x 0 + (α 0 + k))
      else
        1 * (2 * (1 - 2 * x 0 - (α 0 + k))) - (2 * x 1) * (-4 * x 1) := by
  rw [bDetSeq_succ_eq_updateRow, jacobianMap_secConcField]
  have hgradB1 : HasFDerivAt (bDetSeq (paramSlice (secConcField k) α) Fin.elim0)
      ((-4 * x 1) • coordProj 0 + (2 * (1 - 2 * x 0 - (α 0 + k))) • coordProj 1) x := by
    have hfn : bDetSeq (paramSlice (secConcField k) α) Fin.elim0 =
        fun y : Fin 2 → ℝ ↦ 2 * y 1 * (1 - 2 * y 0 - (α 0 + k)) :=
      funext fun y ↦ bDetSeq_zero_secConcField k y α
    rw [hfn]
    have hA : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 2 * y 1) ((2 : ℝ) • coordProj 1) x :=
      (hasFDerivAt_coord 1 x).const_mul 2
    have hB : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 1 - 2 * y 0 - (α 0 + k))
        ((-2 : ℝ) • coordProj 0) x := by
      convert ((hasFDerivAt_const 1 x).sub ((hasFDerivAt_coord 0 x).const_mul 2)).sub_const
        (α 0 + k) using 1
      ext v; simp
    convert hA.mul hB using 1
    ext v; simp; ring
  have hinit : Fin.init (fun _ : Fin 1 ↦ m) = Fin.elim0 := Subsingleton.elim _ _
  have hrow : (fun j ↦ fderiv ℝ
      (bDetSeq (paramSlice (secConcField k) α) (Fin.init (fun _ : Fin 1 ↦ m))) x
      (Pi.single j 1)) = fun j : Fin 2 ↦ if j = 0 then -4 * x 1 else
        2 * (1 - 2 * x 0 - (α 0 + k)) := by
    rw [hinit, hgradB1.fderiv]
    ext j; fin_cases j <;> simp [coordProj_single]
  rw [hrow]
  fin_cases m <;> rw [Matrix.det_fin_two] <;> simp

/-- Separation witness from Section `\label{sec:conc}` (`k = 0`): the planar field
`(x₁ + x₂², x₁² + α₁ x₁ + α₂ + x₂²)` at `(0, 0)` satisfies `IsUnderlyingCatastropheAt` and
`gDetSeq ≠ 0` for all `K`, yet fails `HasFullSubrankAt` (`subrank = 0 < 1`) and has
`\mathcal{B}_{2, 1}(0;0) = 0 ≠ \mathcal{B}_{2, 2}(0;0)`. -/
theorem exists_catastrophe_not_fullSubrank_witness :
    ∃ F : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContDiff ℝ ∞ F ∧
      IsUnderlyingCatastropheAt F 0 0 ∧
      (∀ K : Fin 1 → Fin 2, gDetSeq F K 0 0 ≠ 0) ∧
      subrank (paramSlice F 0) 0 = 0 ∧
      ¬ HasFullSubrankAt (paramSlice F 0) 0 ∧
      bDetSeq (paramSlice F 0) ![1] 0 ≠ 0 := by
  let F := secConcField 0
  have hsub0 : subrank (paramSlice F 0) 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hle := (jacobianMap (paramSlice F 0) 0).minRowDeletionRank_le 0
    have hzero : (jacobianMap (paramSlice F 0) 0).updateRow 0 0 = 0 := by
      rw [jacobianMap_secConcField]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simpa [subrank_def, hzero] using hle
  have hB21 : bDetSeq (paramSlice F 0) ![1] 0 ≠ 0 := by
    have heq : (![1] : Fin 1 → Fin 2) = fun _ ↦ 1 := funext fun t ↦ by
      rw [Subsingleton.elim t 0]; rfl
    rw [heq, bDetSeq_one_secConcField]
    norm_num
  refine ⟨F, contDiff_secConcField 0, ?_, ?_, hsub0, ?_, hB21⟩
  · rw [isUnderlyingCatastropheAt_iff]
    refine ⟨by rw [funext_iff, Fin.forall_fin_two]; simp [F], fun i hi1 hi2 ↦ ?_⟩
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl
    · rw [bDet_one, ← bDetSeq_zero _ Fin.elim0, bDetSeq_zero_secConcField]
      simp
    · rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_one_secConcField]
      simp
  · intro K
    have hK : K = fun _ ↦ K 0 := funext fun t ↦ by rw [Subsingleton.elim t 0]
    rw [hK]
    have haug_fn : ∀ p : Fin 2 ⊕ Fin 2 → ℝ,
        augSystem F (fun _ ↦ K 0) p = fun x ↦ match x with
        | Sum.inl 0 => p (Sum.inl 0) + p (Sum.inl 1) ^ 2
        | Sum.inl 1 => p (Sum.inl 0) ^ 2 + p (Sum.inr 0) * p (Sum.inl 0) + p (Sum.inr 1) +
            p (Sum.inl 1) ^ 2
        | Sum.inr 0 => 2 * p (Sum.inl 1) * (1 - 2 * p (Sum.inl 0) - p (Sum.inr 0))
        | Sum.inr 1 =>
          if K 0 = 0 then
            (-4 * p (Sum.inl 1)) * (2 * p (Sum.inl 1)) -
              (2 * (1 - 2 * p (Sum.inl 0) - p (Sum.inr 0))) *
                (2 * p (Sum.inl 0) + p (Sum.inr 0))
          else
            1 * (2 * (1 - 2 * p (Sum.inl 0) - p (Sum.inr 0))) -
              (2 * p (Sum.inl 1)) * (-4 * p (Sum.inl 1)) := by
      intro p
      ext (i | j)
      · fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, augSystem_apply_inl, F]
      · fin_cases j
        · rw [augSystem_apply_inr]
          have hinit : (fun t : Fin 0 ↦ (K 0)) = Fin.elim0 := Subsingleton.elim _ _
          simpa [add_zero] using
            (congrArg (fun fn ↦ bDetSeq (paramSlice F (p ∘ Sum.inr)) fn (p ∘ Sum.inl))
              hinit).trans (bDetSeq_zero_secConcField 0 (p ∘ Sum.inl) (p ∘ Sum.inr))
        · rw [augSystem_apply_inr]
          simpa [add_zero] using bDetSeq_one_secConcField 0 (K 0) (p ∘ Sum.inl) (p ∘ Sum.inr)
    have hjac_aug : jacobianMap (augSystem F (fun _ ↦ K 0)) (Sum.elim 0 0) =
        Matrix.of fun r c : Fin 2 ⊕ Fin 2 ↦
          match r, c with
          | Sum.inl 0, Sum.inl 0 => 1
          | Sum.inl 1, Sum.inr 1 => 1
          | Sum.inr 0, Sum.inl 1 => 2
          | Sum.inr 1, Sum.inl 0 => -4
          | Sum.inr 1, Sum.inr 0 => -2
          | _, _ => 0 := by
      have hfun : augSystem F (fun _ ↦ K 0) = _ := funext haug_fn
      rw [hfun]
      let z : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim 0 0
      change jacobianMap _ z = _
      have hB_diff : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
          1 - 2 * p (Sum.inl 0) - p (Sum.inr 0))
          (-((2 : ℝ) • coordProj (Sum.inl 0)) - coordProj (Sum.inr 0)) z := by
        convert ((hasFDerivAt_const (1 : ℝ) z).sub
          ((hasFDerivAt_coord (Sum.inl 0) z).const_mul 2)).sub
          (hasFDerivAt_coord (Sum.inr 0) z) using 1
        ext v; simp
      ext (i | j) c
      · fin_cases i
        · have hd : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
              p (Sum.inl 0) + p (Sum.inl 1) ^ 2)
              (coordProj (Sum.inl 0) + (2 * (0 : ℝ)) • coordProj (Sum.inl 1)) z :=
            (hasFDerivAt_coord (Sum.inl 0) z).add (hasFDerivAt_coord_sq (Sum.inl 1) z)
          simp only [jacobianMap_apply]
          rw [hd.fderiv]
          rcases c with c | c <;> fin_cases c <;> simp [coordProj_single]
        · have hd : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
              p (Sum.inl 0) ^ 2 + p (Sum.inr 0) * p (Sum.inl 0) + p (Sum.inr 1) +
                p (Sum.inl 1) ^ 2)
              (coordProj (Sum.inr 1)) z := by
            convert (((hasFDerivAt_coord_sq (Sum.inl 0) z).add
              ((hasFDerivAt_coord (Sum.inr 0) z).mul (hasFDerivAt_coord (Sum.inl 0) z))).add
              (hasFDerivAt_coord (Sum.inr 1) z)).add
              (hasFDerivAt_coord_sq (Sum.inl 1) z) using 1
            ext v; simp [z]
          simp only [jacobianMap_apply]
          rw [hd.fderiv]
          rcases c with c | c <;> fin_cases c <;> simp [coordProj_single]
      · fin_cases j
        · have hd : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
              2 * p (Sum.inl 1) * (1 - 2 * p (Sum.inl 0) - p (Sum.inr 0)))
              ((2 : ℝ) • coordProj (Sum.inl 1)) z := by
            have hA : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦ 2 * p (Sum.inl 1))
                ((2 : ℝ) • coordProj (Sum.inl 1)) z :=
              (hasFDerivAt_coord (Sum.inl 1) z).const_mul 2
            convert hA.mul hB_diff using 1
            ext v; simp [z]
          simp only [jacobianMap_apply]
          rw [hd.fderiv]
          rcases c with c | c <;> fin_cases c <;> simp [coordProj_single]
        · simp only [jacobianMap_apply]
          have hd0 : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
              (-4 * p (Sum.inl 1)) * (2 * p (Sum.inl 1)) -
                (2 * (1 - 2 * p (Sum.inl 0) - p (Sum.inr 0))) *
                  (2 * p (Sum.inl 0) + p (Sum.inr 0)))
              ((-4 : ℝ) • coordProj (Sum.inl 0) + (-2 : ℝ) • coordProj (Sum.inr 0)) z := by
            have hL : HasFDerivAt (𝕜 := ℝ) (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
                (-4 * p (Sum.inl 1)) * (2 * p (Sum.inl 1))) 0 z := by
              convert ((hasFDerivAt_coord (Sum.inl 1) z).const_mul (-4)).mul
                ((hasFDerivAt_coord (Sum.inl 1) z).const_mul 2) using 1
              ext v; simp [z]
            have hR2 : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
                2 * p (Sum.inl 0) + p (Sum.inr 0))
                ((2 : ℝ) • coordProj (Sum.inl 0) + coordProj (Sum.inr 0)) z :=
              ((hasFDerivAt_coord (Sum.inl 0) z).const_mul 2).add
                (hasFDerivAt_coord (Sum.inr 0) z)
            convert hL.sub ((hB_diff.const_mul 2).mul hR2) using 1
            ext v; simp [z]; ring
          have hd1 : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
              1 * (2 * (1 - 2 * p (Sum.inl 0) - p (Sum.inr 0))) -
                (2 * p (Sum.inl 1)) * (-4 * p (Sum.inl 1)))
              ((-4 : ℝ) • coordProj (Sum.inl 0) + (-2 : ℝ) • coordProj (Sum.inr 0)) z := by
            have hL : HasFDerivAt (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
                1 * (2 * (1 - 2 * p (Sum.inl 0) - p (Sum.inr 0))))
                ((-4 : ℝ) • coordProj (Sum.inl 0) + (-2 : ℝ) • coordProj (Sum.inr 0)) z := by
              convert (hB_diff.const_mul 2).const_mul 1 using 1
              ext v; simp; ring
            have hR : HasFDerivAt (𝕜 := ℝ) (fun p : Fin 2 ⊕ Fin 2 → ℝ ↦
                (2 * p (Sum.inl 1)) * (-4 * p (Sum.inl 1))) 0 z := by
              convert ((hasFDerivAt_coord (Sum.inl 1) z).const_mul 2).mul
                ((hasFDerivAt_coord (Sum.inl 1) z).const_mul (-4)) using 1
              ext v; simp [z]
            convert hL.sub hR using 1
            ext v; simp
          split_ifs with hK0
          · rw [hd0.fderiv]
            rcases c with c | c <;> fin_cases c <;> simp [coordProj_single]
          · rw [hd1.fderiv]
            rcases c with c | c <;> fin_cases c <;> simp [coordProj_single]
    rw [gDetSeq_apply, hjac_aug]
    let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
      { toFun := fun i ↦ if i = 0 then Sum.inl 0 else if i = 1 then Sum.inl 1 else
          if i = 2 then Sum.inr 0 else Sum.inr 1
        invFun := fun s ↦ match s with
          | Sum.inl 0 => 0
          | Sum.inl 1 => 1
          | Sum.inr 0 => 2
          | Sum.inr 1 => 3
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun s ↦ by rcases s with j | j <;> fin_cases j <;> rfl }
    rw [← Matrix.det_submatrix_equiv_self e]
    have hsub : ((Matrix.of fun r c : Fin 2 ⊕ Fin 2 ↦
        match r, c with
        | Sum.inl 0, Sum.inl 0 => (1 : ℝ)
        | Sum.inl 1, Sum.inr 1 => 1
        | Sum.inr 0, Sum.inl 1 => 2
        | Sum.inr 1, Sum.inl 0 => -4
        | Sum.inr 1, Sum.inr 0 => -2
        | _, _ => 0).submatrix e e) =
        Matrix.of fun a b : Fin 4 ↦
          if a = 0 then (if b = 0 then (1 : ℝ) else 0)
          else if a = 1 then (if b = 3 then 1 else 0)
          else if a = 2 then (if b = 1 then 2 else 0)
          else (if b = 0 then -4 else if b = 2 then -2 else 0) := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    rw [hsub, Matrix.det_succ_row_zero]
    simp [Matrix.det_fin_three]
  · rw [hasFullSubrankAt_iff, hsub0]
    norm_num

/-- Section `\label{sec:conc}` (`k ≠ 0, k ≠ 1`): restoring the linear term `k x₁` restores
full subrank `1` at `(0, 0)`, giving a codimension-1 fold (`\mathcal{B}_1 = 0`) with no cusp
(`\mathcal{B}_{2, 1}, \mathcal{B}_{2, 2} ≠ 0`). -/
theorem exists_catastrophe_subrank_fold_witness {k : ℝ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    let F := secConcField k
    ContDiff ℝ ∞ F ∧
    HasFullSubrankAt (paramSlice F 0) 0 ∧
    F (0, 0) = 0 ∧
    bDet (paramSlice F 0) 1 0 = 0 ∧
    (∀ m : Fin 2, bDetSeq (paramSlice F 0) ![m] 0 ≠ 0) := by
  intro F
  refine ⟨contDiff_secConcField k, ?_,
    by rw [funext_iff, Fin.forall_fin_two]; simp [F], ?_, ?_⟩
  · rw [hasFullSubrankAt_iff, subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero]
    intro j h0
    rw [jacobianMap_secConcField, Matrix.adjugate_fin_two] at h0
    fin_cases j
    · have h1 := congrFun h0 1
      exact hk0 (by simpa using h1)
    · have h1 := congrFun h0 1
      simp at h1
  · rw [bDet_one, ← bDetSeq_zero _ Fin.elim0, bDetSeq_zero_secConcField]
    simp
  · intro m
    have hm : (![m] : Fin 1 → Fin 2) = fun _ ↦ m := funext fun t ↦ by
      rw [Subsingleton.elim t 0]; rfl
    rw [hm, bDetSeq_one_secConcField]
    fin_cases m
    · simp only [Fin.zero_eta, ↓reduceIte, Pi.zero_apply, mul_zero, sub_zero,
        zero_sub, zero_add]
      intro hneg
      have h0 : 2 * (1 - k) * k = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hk1 (by linarith)
      · exact hk0 h2
    · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply,
        mul_zero, sub_zero, zero_add, one_mul]
      intro h0
      exact hk1 (by linarith)

/-- Exceptional `k = 1` witness for `secConcField`: although `(1 : ℝ) ≠ 0` and full subrank holds
at `(0, 0)`, both `\mathcal{B}_{2, 1}(0; 0)` and `\mathcal{B}_{2, 2}(0; 0)` vanish, yielding a
codimension-2 underlying catastrophe at `(0, 0)`. -/
theorem secConcField_one_higher_catastrophe :
    (1 : ℝ) ≠ 0 ∧
    ContDiff ℝ ∞ (secConcField 1) ∧
    HasFullSubrankAt (paramSlice (secConcField 1) 0) 0 ∧
    IsUnderlyingCatastropheAt (secConcField 1) 0 0 ∧
    bDetSeq (paramSlice (secConcField 1) 0) ![0] 0 = 0 ∧
    bDetSeq (paramSlice (secConcField 1) 0) ![1] 0 = 0 := by
  have hB20 : bDetSeq (paramSlice (secConcField 1) 0) ![0] 0 = 0 := by
    have hm : (![0] : Fin 1 → Fin 2) = fun _ ↦ 0 := funext fun t ↦ by
      rw [Subsingleton.elim t 0]; rfl
    rw [hm, bDetSeq_one_secConcField]
    norm_num
  have hB21 : bDetSeq (paramSlice (secConcField 1) 0) ![1] 0 = 0 := by
    have hm : (![1] : Fin 1 → Fin 2) = fun _ ↦ 1 := funext fun t ↦ by
      rw [Subsingleton.elim t 0]; rfl
    rw [hm, bDetSeq_one_secConcField]
    norm_num
  refine ⟨one_ne_zero, contDiff_secConcField 1, ?_, ?_, hB20, hB21⟩
  · rw [hasFullSubrankAt_iff, subrank_eq_sub_one_iff_forall_adjugate_col_ne_zero]
    intro j h0
    rw [jacobianMap_secConcField, Matrix.adjugate_fin_two] at h0
    fin_cases j
    · have h1 := congrFun h0 1
      norm_num at h1
    · have h1 := congrFun h0 1
      norm_num at h1
  · rw [isUnderlyingCatastropheAt_iff]
    refine ⟨by rw [funext_iff, Fin.forall_fin_two]; simp, fun i hi1 hi2 ↦ ?_⟩
    have hi : i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl
    · rw [bDet_one, ← bDetSeq_zero _ Fin.elim0, bDetSeq_zero_secConcField]
      norm_num
    · rw [bDet_succ_eq_bDetSeq_zero, bDetSeq_one_secConcField]
      norm_num

end Witnesses

end Papers.arxiv_2310_14818
