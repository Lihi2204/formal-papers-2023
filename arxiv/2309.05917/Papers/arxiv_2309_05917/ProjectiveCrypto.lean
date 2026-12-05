module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyriere, Fengxia Liu, Zhiyong
   Zheng, Zixian Gong, "Public key cryptosystems based on Iterated Functions Systems",
   arXiv:2309.05917, https://arxiv.org/abs/2309.05917. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05917.IFS
public import Papers.arxiv_2309_05917.LocalRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Second Protocol: Projective IFS Cryptosystems

Formalization of Section 3 (`main.tex:224-332`, Algorithm `\ref{algo3}`, concrete 1D and 2D
projective IFS examples, modular conjugation cryptosystem, operator-norm prime bound, and affine
common-eigendirection remark) of Peyriere, Liu, Zheng, and Gong, *Public key cryptosystems based
on Iterated Functions Systems* (`arXiv:2309.05917`).

## Main definitions

* `Papers.arxiv_2309_05917.affineEmbed`: the canonical affine embedding
  $K^d \hookrightarrow \mathbb{P}_d(K)$, $(x_1, \dots, x_d) \mapsto [x_1 : \dots : x_d : 1]$
  (`main.tex:232`).
* `Papers.arxiv_2309_05917.homography`: the projective bijection on $\mathbb{P}_d(K)$ induced by
  an invertible $(d + 1) \times (d + 1)$ matrix (`main.tex:235`).
* `Papers.arxiv_2309_05917.matIfsEval`: matrix word product $\Phi_{A, w} = A_{w_1} \cdots
  A_{w_n}$ (`main.tex:243`).
* `Papers.arxiv_2309_05917.algo3Fuel`: bounded-step matrix word-recovery algorithm
  (Algorithm `\ref{algo3}`, `main.tex:256-268`).
* `Papers.arxiv_2309_05917.projEx1DInt` and `Papers.arxiv_2309_05917.projEx2DInt`: the two
  concrete integer projective IFS examples (`main.tex:273-278`).
* `Papers.arxiv_2309_05917.projPublicKey`, `Papers.arxiv_2309_05917.projEncrypt`, and
  `Papers.arxiv_2309_05917.projRecoverMatrix`: Section 3.2 projective cryptosystem
  (`main.tex:286-311`).
* `Papers.arxiv_2309_05917.matNormH` and `Papers.arxiv_2309_05917.matNormV`: the row-sum
  ($\ell^\infty$) and column-sum ($\ell^1$) matrix operator norms (`main.tex:323`).

## Main results

* `Papers.arxiv_2309_05917.homography_matIfsEval`: functoriality $\Phi_{f, w} =
  \mathrm{homography}(\Phi_{A, w})$ (`main.tex:246`).
* `Papers.arxiv_2309_05917.algo3Fuel_matIfsEval`: exact soundness of Algorithm 3 for any
  separating projective IFS with $\nu \ge 2$ (`main.tex:251-268`).
* `Papers.arxiv_2309_05917.hasSeparation_projEx1D` and
  `Papers.arxiv_2309_05917.hasSeparation_projEx2D`: separation proofs for both Section 3.1
  examples (`main.tex:273-278`).
* `Papers.arxiv_2309_05917.projDecrypt_correct`: end-to-end correctness of the Section 3.2
  projective cryptosystem (`main.tex:286-311`).
* `Papers.arxiv_2309_05917.matNormH_mul_le`, `Papers.arxiv_2309_05917.matNormV_mul_le`, and
  `Papers.arxiv_2309_05917.projective_entry_bound_of_norm_bound`: submultiplicativity and the
  prime-selection bound (`main.tex:325-329`).
* `Papers.arxiv_2309_05917.common_left_eigenvector_of_affine` and
  `Papers.arxiv_2309_05917.common_right_eigenvector_of_1d_affine`: common-eigendirection
  structure for affine homographies (`main.tex:318`).
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_2309_05917

section ProjectiveHomographies

/-- Canonical embedding of the affine space $K^d$ into the projective space $\mathbb{P}_d(K)$
sending $(x_1, \dots, x_d)$ to homogeneous coordinates $(x_1, \dots, x_d, 1)$ (`main.tex:232`). -/
def affineEmbed (K : Type*) [Field K] (d : ℕ) (x : Fin d → K) :
    ℙ K (Fin (d + 1) → K) :=
  Projectivization.mk K (Fin.snoc x (1 : K)) (by
    intro h
    have hlast := congrFun h (Fin.last d)
    simp [Fin.snoc_last] at hlast)

/-- The affine embedding $K^d \hookrightarrow \mathbb{P}_d(K)$ is injective (`main.tex:232`). -/
theorem affineEmbed_injective (K : Type*) [Field K] (d : ℕ) :
    Function.Injective (affineEmbed K d) := by
  intro x y hxy
  rw [affineEmbed, affineEmbed, Projectivization.mk_eq_mk_iff] at hxy
  obtain ⟨c, hc⟩ := hxy
  have hlast : (c : K) = 1 := by
    have := congrFun hc (Fin.last d)
    simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.snoc_last] using this
  funext i
  have hi := congrFun hc i.castSucc
  simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.snoc_castSucc, hlast] using hi.symm

variable {K : Type*} [Field K] {d : ℕ}

private theorem snoc_one_ne_zero (x : Fin d → K) :
    (Fin.snoc x (1 : K) : Fin (d + 1) → K) ≠ 0 := by
  intro h
  have hlast := congrFun h (Fin.last d)
  simp [Fin.snoc_last] at hlast

/-- A projective point $P \in \mathbb{P}_d(K)$ lies in `Set.range (affineEmbed K d)`
if and only if its last homogeneous coordinate is nonzero (`main.tex:232`). -/
theorem mem_range_affineEmbed_iff (P : ℙ K (Fin (d + 1) → K)) :
    P ∈ Set.range (affineEmbed K d) ↔ P.rep (Fin.last d) ≠ 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    have hmk : Projectivization.mk K (affineEmbed K d x).rep (affineEmbed K d x).rep_ne_zero =
        Projectivization.mk K (Fin.snoc x (1 : K)) (snoc_one_ne_zero x) :=
      Projectivization.mk_rep (affineEmbed K d x)
    rw [Projectivization.mk_eq_mk_iff] at hmk
    obtain ⟨c, hc⟩ := hmk
    have hlast := congrFun hc (Fin.last d)
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Fin.snoc_last, mul_one] at hlast
    rw [← hlast]
    exact c.ne_zero
  · intro hne
    let x : Fin d → K := fun i ↦ (P.rep (Fin.last d))⁻¹ * P.rep i.castSucc
    refine ⟨x, ?_⟩
    rw [affineEmbed, ← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (P.rep (Fin.last d))⁻¹ (inv_ne_zero hne), ?_⟩
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Pi.smul_apply, smul_eq_mul, Fin.snoc_last, inv_mul_cancel₀ hne]
    · intro i
      simp [Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, x]

/-- Scaling invariance of homogeneous coordinates: $P_{\lambda x} = P_x$ for $\lambda \in K^\times$
(`main.tex:230`). -/
theorem projective_mk_smul {v : Fin (d + 1) → K} (hv : v ≠ 0) {c : K} (hc : c ≠ 0) :
    Projectivization.mk K (c • v) (smul_ne_zero hc hv) = Projectivization.mk K v hv := by
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 c hc, rfl⟩

private theorem mulVecLin_injective_of_det_ne_zero {A : Matrix (Fin (d + 1)) (Fin (d + 1)) K}
    (hA : A.det ≠ 0) : Function.Injective (Matrix.mulVecLin A) := by
  intro v w hvw
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have h1 : A⁻¹ *ᵥ (A *ᵥ v) = A⁻¹ *ᵥ (A *ᵥ w) := congrArg (A⁻¹ *ᵥ ·) hvw
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec] using h1

/-- Homography on $\mathbb{P}_d(K)$ induced by an invertible $(d + 1) \times (d + 1)$ matrix $A$
(`main.tex:235-239`). -/
def homography (A : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hA : A.det ≠ 0) :
    ℙ K (Fin (d + 1) → K) → ℙ K (Fin (d + 1) → K) :=
  Projectivization.map (Matrix.mulVecLin A) (mulVecLin_injective_of_det_ne_zero hA)

/-- Action of a homography on homogeneous coordinates (`main.tex:235`). -/
theorem homography_mk (A : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hA : A.det ≠ 0)
    (v : Fin (d + 1) → K) (hv : v ≠ 0) :
    homography A hA (Projectivization.mk K v hv) =
      Projectivization.mk K (A *ᵥ v) (by
        intro h0
        have := mulVecLin_injective_of_det_ne_zero hA (by simpa using h0 : Matrix.mulVecLin A v =
          Matrix.mulVecLin A 0)
        exact hv this) := by
  rfl

/-- Every invertible homography is injective on $\mathbb{P}_d(K)$. -/
theorem homography_injective (A : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hA : A.det ≠ 0) :
    Function.Injective (homography A hA) :=
  Projectivization.map_injective (Matrix.mulVecLin A) (mulVecLin_injective_of_det_ne_zero hA)

/-- The identity matrix induces the identity homography. -/
theorem homography_one (P : ℙ K (Fin (d + 1) → K)) :
    homography (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (by simp) P = P := by
  refine Projectivization.ind (fun v hv ↦ ?_) P
  rw [homography_mk]
  simp only [Matrix.one_mulVec]

/-- Matrix multiplication corresponds to composition of homographies (`main.tex:246`). -/
theorem homography_mul {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : A.det ≠ 0)
    (hB : B.det ≠ 0) (P : ℙ K (Fin (d + 1) → K)) :
    homography (A * B) (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB) P =
      homography A hA (homography B hB P) := by
  refine Projectivization.ind (fun v hv ↦ ?_) P
  simp only [homography_mk, Matrix.mulVec_mulVec]

/-- Scaling an invertible matrix by a nonzero scalar $\lambda \in K^\times$ leaves the induced
homography unchanged (`main.tex:235`). -/
theorem homography_smul {A : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : A.det ≠ 0)
    {c : K} (hc : c ≠ 0) (P : ℙ K (Fin (d + 1) → K)) :
    homography (c • A) (by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hA) P =
      homography A hA P := by
  refine Projectivization.ind (fun v hv ↦ ?_) P
  rw [homography_mk, homography_mk]
  have hsmul : (c • A) *ᵥ v = c • (A *ᵥ v) := Matrix.smul_mulVec c A v
  have hne : A *ᵥ v ≠ 0 := by
    intro h0
    exact hv (mulVecLin_injective_of_det_ne_zero hA (by simpa using h0))
  simp_rw [hsmul]
  exact projective_mk_smul hne hc

/-- Left inverse law for homographies of inverse matrices. -/
theorem homography_inv_apply {A : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : A.det ≠ 0)
    (P : ℙ K (Fin (d + 1) → K)) :
    homography A⁻¹ (by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hA)
      (homography A hA P) = P := by
  rw [← homography_mul]
  have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  simp_rw [hmul]
  exact homography_one P

/-- Action of a homography on an affine point $x \in K^d$ when the last coordinate of
$A \cdot (x, 1)^\top$ is nonzero. -/
theorem homography_affineEmbed {A : Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : A.det ≠ 0)
    {x : Fin d → K} (hlast : (A *ᵥ Fin.snoc x (1 : K)) (Fin.last d) ≠ 0) :
    homography A hA (affineEmbed K d x) =
      affineEmbed K d
        (fun i ↦
          (A *ᵥ Fin.snoc x (1 : K)) i.castSucc / (A *ᵥ Fin.snoc x (1 : K)) (Fin.last d)) := by
  rw [affineEmbed, homography_mk, affineEmbed, Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 ((A *ᵥ Fin.snoc x (1 : K)) (Fin.last d)) hlast, ?_⟩
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
  · intro i
    simp [Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, mul_div_cancel₀ _ hlast]

end ProjectiveHomographies

section MatrixWordProductAndAlgo3

/-- Matrix word product $\Phi_{A, w} = A_{w_1} A_{w_2} \cdots A_{w_n}$ (`main.tex:243`). -/
def matIfsEval {R : Type*} [Semiring R] {d ν : ℕ}
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    List (Fin ν) → Matrix (Fin (d + 1)) (Fin (d + 1)) R
  | [] => 1
  | a :: w => A a * matIfsEval A w

@[simp]
theorem matIfsEval_nil {R : Type*} [Semiring R] {d ν : ℕ}
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) R) : matIfsEval A [] = 1 := by rfl

@[simp]
theorem matIfsEval_cons {R : Type*} [Semiring R] {d ν : ℕ}
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) R) (a : Fin ν) (w : List (Fin ν)) :
    matIfsEval A (a :: w) = A a * matIfsEval A w := by rfl

/-- Concatenation law $\Phi_{A, u \cdot v} = \Phi_{A, u} \Phi_{A, v}$. -/
theorem matIfsEval_append {R : Type*} [Semiring R] {d ν : ℕ}
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) R) (u v : List (Fin ν)) :
    matIfsEval A (u ++ v) = matIfsEval A u * matIfsEval A v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Matrix.mul_assoc]

/-- Mapping entries along a ring homomorphism commutes with `matIfsEval`. -/
theorem map_matIfsEval {R S : Type*} [Semiring R] [Semiring S] {d ν : ℕ} (φ : R →+* S)
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) R) (w : List (Fin ν)) :
    (matIfsEval A w).map φ = matIfsEval (fun j ↦ (A j).map φ) w := by
  induction w with
  | nil =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | cons a w ih =>
    simp only [matIfsEval_cons, ← ih, Matrix.map_mul]

/-- Conjugation law: if $U V = I$ and $V U = I$, then
$\Phi_{V A U, w} = V \Phi_{A, w} U$ (`main.tex:306`). -/
theorem matIfsEval_conj {R : Type*} [Semiring R] {d ν : ℕ}
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    {U V : Matrix (Fin (d + 1)) (Fin (d + 1)) R}
    (hUV : U * V = 1) (hVU : V * U = 1) (w : List (Fin ν)) :
    matIfsEval (fun j ↦ V * A j * U) w = V * matIfsEval A w * U := by
  induction w with
  | nil => simp [hVU]
  | cons a w ih =>
    calc
      matIfsEval (fun j ↦ V * A j * U) (a :: w)
          = (V * A a * U) * (V * matIfsEval A w * U) := by rw [matIfsEval_cons, ih]
      _ = V * A a * (U * V) * matIfsEval A w * U := by simp only [Matrix.mul_assoc]
      _ = V * (A a * matIfsEval A w) * U := by
            rw [hUV, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

/-- Determinant nonvanishing of $\Phi_{A, w}$ over an integral domain / field. -/
theorem matIfsEval_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {d ν : ℕ}
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) R} (hA : ∀ j, (A j).det ≠ 0)
    (w : List (Fin ν)) : (matIfsEval A w).det ≠ 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [matIfsEval_cons, Matrix.det_mul]
    exact mul_ne_zero (hA a) ih

/-- Functoriality (`main.tex:246`): the homography associated with the matrix product $\Phi_{A, w}$
equals the IFS word action $\Phi_{f, w}$ of the associated homographies. -/
theorem homography_matIfsEval {K : Type*} [Field K] {d ν : ℕ}
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : ∀ j, (A j).det ≠ 0)
    (w : List (Fin ν)) (P : ℙ K (Fin (d + 1) → K)) :
    homography (matIfsEval A w) (matIfsEval_det_ne_zero hA w) P =
      ifsEval (fun j ↦ homography (A j) (hA j)) w P := by
  induction w with
  | nil =>
    simp only [matIfsEval_nil, ifsEval_nil]
    exact homography_one P
  | cons a w ih =>
    simp only [matIfsEval_cons, ifsEval_cons, ← ih]
    exact homography_mul (hA a) (matIfsEval_det_ne_zero hA w) P

/-- Algorithm 3 (`\label{algo3}`, `main.tex:256-268`) executed for at most `fuel` iterations of the
`while M ≠ I` loop. -/
noncomputable def algo3Fuel {K : Type*} [Field K] {d ν : ℕ}
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (S_sub : Fin ν → Set (ℙ K (Fin (d + 1) → K))) :
    ℕ → ℙ K (Fin (d + 1) → K) → Matrix (Fin (d + 1)) (Fin (d + 1)) K → Option (List (Fin ν))
  | 0, _, M => by
      classical
      exact if M = 1 then some [] else none
  | fuel + 1, P, M => by
      classical
      exact if M = 1 then
        some []
      else if hM : M.det ≠ 0 then
        if hj : ∃ j : Fin ν, homography M hM P ∈ S_sub j then
          let j := hj.choose
          (algo3Fuel A S_sub fuel P ((A j)⁻¹ * M)).map (j :: ·)
        else
          none
      else
        none

/-- Under separation with $\nu \ge 2$, no nonempty word yields $\Phi_{A, w} = I$. -/
theorem matIfsEval_ne_one_of_ne_nil {K : Type*} [Field K] {d ν : ℕ}
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : ∀ j, (A j).det ≠ 0)
    {S : Set (ℙ K (Fin (d + 1) → K))} {S_sub : Fin ν → Set (ℙ K (Fin (d + 1) → K))}
    (hsep : HasSeparation (fun j ↦ homography (A j) (hA j)) S S_sub) (hν : 2 ≤ ν)
    {w : List (Fin ν)} (hw : w ≠ []) : matIfsEval A w ≠ 1 := by
  intro heq
  obtain ⟨P, hPS, hne⟩ := hsep.exists_ifsEval_ne_of_ne_nil (hsep.sub_ne_self hν) hw
  have h1 : ifsEval (fun j ↦ homography (A j) (hA j)) w P = P := by
    rw [← homography_matIfsEval hA w P]
    simp_rw [heq]
    exact homography_one P
  exact hne h1

/-- Under separation with $\nu \ge 2$, the matrix word map $w \mapsto \Phi_{A, w}$ is injective on
words of all lengths. -/
theorem matIfsEval_injective {K : Type*} [Field K] {d ν : ℕ}
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : ∀ j, (A j).det ≠ 0)
    {S : Set (ℙ K (Fin (d + 1) → K))} {S_sub : Fin ν → Set (ℙ K (Fin (d + 1) → K))}
    (hsep : HasSeparation (fun j ↦ homography (A j) (hA j)) S S_sub) (hν : 2 ≤ ν) :
    Function.Injective (matIfsEval A) := by
  intro w₁ w₂ heq
  refine hsep.eq_of_eqOn_ifsEval (hsep.sub_ne_self hν) (fun P _ ↦ ?_)
  rw [← homography_matIfsEval hA w₁ P, ← homography_matIfsEval hA w₂ P]
  simp_rw [heq]

/-- Soundness of Algorithm 3 (`\label{algo3}`, `main.tex:251-268`): for any separating projective
IFS with $\nu \ge 2$, any chosen base point $P \in S$, any word `w`, and `fuel ≥ w.length`,
`algo3Fuel` recovers `w` exactly from $\Phi_{A, w}$. -/
theorem algo3Fuel_matIfsEval {K : Type*} [Field K] {d ν : ℕ}
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : ∀ j, (A j).det ≠ 0)
    {S : Set (ℙ K (Fin (d + 1) → K))} {S_sub : Fin ν → Set (ℙ K (Fin (d + 1) → K))}
    (hsep : HasSeparation (fun j ↦ homography (A j) (hA j)) S S_sub) (hν : 2 ≤ ν)
    {P : ℙ K (Fin (d + 1) → K)} (hP : P ∈ S) (w : List (Fin ν)) {fuel : ℕ}
    (hfuel : w.length ≤ fuel) :
    algo3Fuel A S_sub fuel P (matIfsEval A w) = some w := by
  induction w generalizing fuel with
  | nil =>
    cases fuel with
    | zero => classical simp [algo3Fuel]
    | succ fuel => classical simp [algo3Fuel]
  | cons a u ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hne1 : matIfsEval A (a :: u) ≠ 1 :=
        matIfsEval_ne_one_of_ne_nil hA hsep hν (List.cons_ne_nil a u)
      have hdet : (matIfsEval A (a :: u)).det ≠ 0 := matIfsEval_det_ne_zero hA (a :: u)
      have hmem : homography (matIfsEval A (a :: u)) hdet P ∈ S_sub a := by
        rw [homography_matIfsEval hA (a :: u) P]
        exact hsep.ifsEval_cons_mem_sub a u hP
      have hcancel : (A a)⁻¹ * matIfsEval A (a :: u) = matIfsEval A u := by
        rw [matIfsEval_cons, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul (A a) (isUnit_iff_ne_zero.mpr (hA a)), Matrix.one_mul]
      classical
      simp only [algo3Fuel, hne1, ↓reduceIte]
      split_ifs with hj
      · have hchoose : hj.choose = a := hsep.eq_of_mem_sub hj.choose_spec hmem
        rw [hchoose, hcancel, ih (Nat.le_of_succ_le_succ hfuel), Option.map_some]
      · exact absurd ⟨a, hmem⟩ hj

/-- Converse soundness of `algo3Fuel`: whenever `algo3Fuel` returns `some w` on invertible matrices
`A`, the input matrix equals $\Phi_{A, w}$. -/
theorem algo3Fuel_sound {K : Type*} [Field K] {d ν : ℕ}
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) K} (hA : ∀ j, (A j).det ≠ 0)
    {S_sub : Fin ν → Set (ℙ K (Fin (d + 1) → K))} {fuel : ℕ}
    {P : ℙ K (Fin (d + 1) → K)} {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K} {w : List (Fin ν)}
    (h : algo3Fuel A S_sub fuel P M = some w) : M = matIfsEval A w := by
  induction fuel generalizing M w with
  | zero =>
    classical
    simp only [algo3Fuel] at h
    split_ifs at h with h1
    · cases Option.some.inj h; exact h1
  | succ fuel ih =>
    classical
    simp only [algo3Fuel] at h
    split_ifs at h with h1 hM hex
    · cases Option.some.inj h; exact h1
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨u, hu, rfl⟩
      have hrec := ih hu
      have hmul : A hex.choose * ((A hex.choose)⁻¹ * M) = M := by
        rw [← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (A hex.choose) (isUnit_iff_ne_zero.mpr (hA hex.choose)),
          Matrix.one_mul]
      rw [matIfsEval_cons, ← hrec, hmul]

end MatrixWordProductAndAlgo3

section ConcreteProjectiveExamples

/-- Section 3.1 1D projective IFS example (`main.tex:273-274`):
$A_0 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ and
$A_1 = \begin{pmatrix} 1 & 1 \\ 0 & 2 \end{pmatrix}$. -/
def projEx1DInt : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ
  | ⟨0, _⟩ => Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩ => Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => 2

/-- Determinants of the 1D example matrices (`det A₀ = 1`, `det A₁ = 2`). -/
theorem projEx1DInt_det : (projEx1DInt 0).det = 1 ∧ (projEx1DInt 1).det = 2 := by
  constructor <;> simp [projEx1DInt, Matrix.det_fin_two]

private theorem snoc_fin2_last (x : Fin 1 → ℚ) :
    (Fin.snoc (α := fun _ ↦ ℚ) x (1 : ℚ)) 1 = 1 :=
  Fin.snoc_last (α := fun _ ↦ ℚ) (1 : ℚ) x

private theorem snoc_fin3_one (x : Fin 2 → ℚ) :
    (Fin.snoc (α := fun _ ↦ ℚ) x (1 : ℚ)) 1 = x 1 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℚ) (1 : ℚ) x 1

private theorem snoc_fin3_two (x : Fin 2 → ℚ) :
    (Fin.snoc (α := fun _ ↦ ℚ) x (1 : ℚ)) 2 = 1 :=
  Fin.snoc_last (α := fun _ ↦ ℚ) (1 : ℚ) x

/-- Over $\mathbb{Q}$, both 1D example matrices have nonzero determinant. -/
theorem projEx1D_rat_det_ne_zero (j : Fin 2) :
    ((projEx1DInt j).map (Int.castRingHom ℚ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  fin_cases j
  · change (Int.castRingHom ℚ) (projEx1DInt 0).det ≠ 0; rw [projEx1DInt_det.1]; norm_num
  · change (Int.castRingHom ℚ) (projEx1DInt 1).det ≠ 0; rw [projEx1DInt_det.2]; norm_num

/-- Section 3.1 (`main.tex:273-274`): the 1D projective IFS defined by `projEx1DInt` satisfies the
separation property on the embedded interval $[0, 1) \hookrightarrow \mathbb{P}_1(\mathbb{Q})$ with
pieces $[0, 1/2)$ and $[1/2, 1)$. -/
theorem hasSeparation_projEx1D :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := fun j ↦ (projEx1DInt j).map (Int.castRingHom ℚ)
    let S : Set (ℙ ℚ (Fin 2 → ℚ)) :=
      affineEmbed ℚ 1 '' {x : Fin 1 → ℚ | 0 ≤ x 0 ∧ x 0 < 1}
    let S_sub : Fin 2 → Set (ℙ ℚ (Fin 2 → ℚ)) := fun j ↦
      if j = 0 then affineEmbed ℚ 1 '' {x : Fin 1 → ℚ | 0 ≤ x 0 ∧ x 0 < 1 / 2}
      else affineEmbed ℚ 1 '' {x : Fin 1 → ℚ | 1 / 2 ≤ x 0 ∧ x 0 < 1}
    HasSeparation (fun j ↦ homography (A j) (projEx1D_rat_det_ne_zero j)) S S_sub := by
  intro A S S_sub
  refine ⟨⟨affineEmbed ℚ 1 (fun _ ↦ 0), ⟨fun _ ↦ 0, ⟨le_refl 0, by norm_num⟩, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro j P hP
    fin_cases j
    · rcases hP with ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨x, ⟨hx0, by linarith⟩, rfl⟩
    · rcases hP with ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨x, ⟨by linarith, hx1⟩, rfl⟩
  · intro j
    fin_cases j
    · refine ⟨?_, (homography_injective _ _).injOn, ?_⟩
      · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
        dsimp only [A, S_sub]
        have hlast : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) = x 0 + 1 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        have hlast_ne : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) ≠ 0 := by rw [hlast]; linarith
        have htop : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 1).castSucc = x 0 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        change homography (A 0) (projEx1D_rat_det_ne_zero 0) (affineEmbed ℚ 1 x) ∈ S_sub 0
        rw [homography_affineEmbed (projEx1D_rat_det_ne_zero 0) hlast_ne]
        refine ⟨fun _ ↦ x 0 / (x 0 + 1), ⟨?_, ?_⟩, ?_⟩
        · exact div_nonneg hx0 (by linarith)
        · rw [div_lt_div_iff₀ (by linarith : (0 : ℚ) < x 0 + 1) (by norm_num : (0 : ℚ) < 2)]
          linarith
        · congr 1
          funext i
          fin_cases i
          simp only [A] at htop hlast
          change x 0 / (x 0 + 1) =
            ((projEx1DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 1).castSucc /
              ((projEx1DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1)
          rw [htop, hlast]
      · rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
        let x : Fin 1 → ℚ := fun _ ↦ y 0 / (1 - y 0)
        have hden : 0 < 1 - y 0 := by linarith
        have hx0 : 0 ≤ x 0 := div_nonneg hy0 (le_of_lt hden)
        have hx1 : x 0 < 1 := by
          rw [div_lt_one hden]
          linarith
        refine ⟨affineEmbed ℚ 1 x, ⟨x, ⟨hx0, hx1⟩, rfl⟩, ?_⟩
        have hlast : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) = x 0 + 1 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        have hlast_ne : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) ≠ 0 := by rw [hlast]; linarith
        have htop : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 1).castSucc = x 0 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        change homography (A 0) (projEx1D_rat_det_ne_zero 0) (affineEmbed ℚ 1 x) =
          affineEmbed ℚ 1 y
        rw [homography_affineEmbed (projEx1D_rat_det_ne_zero 0) hlast_ne]
        congr 1
        funext i
        fin_cases i
        simp only [A] at htop hlast
        change ((projEx1DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ))
            (0 : Fin 1).castSucc /
            ((projEx1DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) = y 0
        rw [htop, hlast]
        have hne : 1 - y 0 ≠ 0 := ne_of_gt hden
        change (y 0 / (1 - y 0)) / (y 0 / (1 - y 0) + 1) = y 0
        field_simp
        ring
    · refine ⟨?_, (homography_injective _ _).injOn, ?_⟩
      · rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
        have hlast : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) = 2 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        have hlast_ne : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) ≠ 0 := by rw [hlast]; norm_num
        have htop : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 1).castSucc = x 0 + 1 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        change homography (A 1) (projEx1D_rat_det_ne_zero 1) (affineEmbed ℚ 1 x) ∈ S_sub 1
        rw [homography_affineEmbed (projEx1D_rat_det_ne_zero 1) hlast_ne]
        refine ⟨fun _ ↦ (x 0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        congr 1
        funext i
        fin_cases i
        simp only [A] at htop hlast
        change (x 0 + 1) / 2 =
          ((projEx1DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 1).castSucc /
            ((projEx1DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1)
        rw [htop, hlast]
      · rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
        let x : Fin 1 → ℚ := fun _ ↦ 2 * y 0 - 1
        refine ⟨affineEmbed ℚ 1 x, ⟨x, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        have hlast : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) = 2 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        have hlast_ne : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) ≠ 0 := by rw [hlast]; norm_num
        have htop : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 1).castSucc = x 0 + 1 := by
          simp [A, projEx1DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_two, snoc_fin2_last]
        change homography (A 1) (projEx1D_rat_det_ne_zero 1) (affineEmbed ℚ 1 x) =
          affineEmbed ℚ 1 y
        rw [homography_affineEmbed (projEx1D_rat_det_ne_zero 1) hlast_ne]
        congr 1
        funext i
        fin_cases i
        simp only [A] at htop hlast
        change ((projEx1DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ))
            (0 : Fin 1).castSucc /
            ((projEx1DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 1) = y 0
        rw [htop, hlast]
        change (2 * y 0 - 1 + 1) / 2 = y 0
        ring
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨_, hx1⟩, rfl⟩ ⟨y, ⟨hy0, _⟩, heq⟩
      have hxy := affineEmbed_injective ℚ 1 heq
      have h0 : y 0 = x 0 := congrFun hxy 0
      linarith
    · rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨hx0, _⟩, rfl⟩ ⟨y, ⟨_, hy1⟩, heq⟩
      have hxy := affineEmbed_injective ℚ 1 heq
      have h0 : y 0 = x 0 := congrFun hxy 0
      linarith
    · exact absurd rfl hij

/-- Section 3.1 2D projective IFS example (`main.tex:276-278`): the four $3 \times 3$ integer
matrices acting on the unit square $[0, 1) \times [0, 1) \hookrightarrow \mathbb{P}_2(\mathbb{Q})$.
-/
def projEx2DInt : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ => Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 1 | ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨2, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩ => Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 2
  | ⟨2, _⟩ => Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 2
  | ⟨3, _⟩ => Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 1 | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 0 | ⟨2, _⟩, ⟨2, _⟩ => 2

/-- Determinants of the 2D example matrices (`1, 2, 2, 2`). -/
theorem projEx2DInt_det :
    (projEx2DInt 0).det = 1 ∧ (projEx2DInt 1).det = 2 ∧
    (projEx2DInt 2).det = 2 ∧ (projEx2DInt 3).det = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [projEx2DInt, Matrix.det_fin_three]

/-- Over $\mathbb{Q}$, all four 2D example matrices have nonzero determinant. -/
theorem projEx2D_rat_det_ne_zero (j : Fin 4) :
    ((projEx2DInt j).map (Int.castRingHom ℚ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  fin_cases j
  · change (Int.castRingHom ℚ) (projEx2DInt 0).det ≠ 0; rw [projEx2DInt_det.1]; norm_num
  · change (Int.castRingHom ℚ) (projEx2DInt 1).det ≠ 0; rw [projEx2DInt_det.2.1]; norm_num
  · change (Int.castRingHom ℚ) (projEx2DInt 2).det ≠ 0; rw [projEx2DInt_det.2.2.1]; norm_num
  · change (Int.castRingHom ℚ) (projEx2DInt 3).det ≠ 0; rw [projEx2DInt_det.2.2.2]; norm_num

/-- Section 3.1 (`main.tex:276-278`): the 2D projective IFS defined by `projEx2DInt` satisfies
the separation property on $[0, 1) \times [0, 1) \hookrightarrow \mathbb{P}_2(\mathbb{Q})$
with images contained in the four disjoint half-square quadrants. -/
theorem hasSeparation_projEx2D :
    let A : Fin 4 → Matrix (Fin 3) (Fin 3) ℚ := fun j ↦ (projEx2DInt j).map (Int.castRingHom ℚ)
    let f : Fin 4 → ℙ ℚ (Fin 3 → ℚ) → ℙ ℚ (Fin 3 → ℚ) :=
      fun j ↦ homography (A j) (projEx2D_rat_det_ne_zero j)
    let S : Set (ℙ ℚ (Fin 3 → ℚ)) :=
      affineEmbed ℚ 2 '' {x : Fin 2 → ℚ | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 < 1}
    HasSeparation f S (fun j ↦ f j '' S) := by
  intro A f S
  let Q : Fin 4 → Set (ℙ ℚ (Fin 3 → ℚ)) := fun j ↦
    match j with
    | ⟨0, _⟩ => affineEmbed ℚ 2 '' {x : Fin 2 → ℚ | 0 ≤ x 0 ∧ x 0 < 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 < 1 / 2}
    | ⟨1, _⟩ => affineEmbed ℚ 2 '' {x : Fin 2 → ℚ | 1 / 2 ≤ x 0 ∧ x 0 < 1 ∧ 1 / 2 ≤ x 1 ∧ x 1 < 1}
    | ⟨2, _⟩ => affineEmbed ℚ 2 '' {x : Fin 2 → ℚ | 1 / 2 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 < 1 / 2}
    | ⟨3, _⟩ => affineEmbed ℚ 2 '' {x : Fin 2 → ℚ | 0 ≤ x 0 ∧ x 0 < 1 / 2 ∧ 1 / 2 ≤ x 1 ∧ x 1 < 1}
  have hsubQ : ∀ j : Fin 4, f j '' S ⊆ Q j := by
    intro j
    rintro _ ⟨_, ⟨x, ⟨hx0, hx0', hx1, hx1'⟩, rfl⟩, rfl⟩
    fin_cases j
    · have hlast : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) = x 0 + x 1 + 1 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have hlast_ne : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) ≠ 0 := by rw [hlast]; linarith
      have h0 : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc = x 0 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have h1 : (A 0 *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc = x 1 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      change homography (A 0) (projEx2D_rat_det_ne_zero 0) (affineEmbed ℚ 2 x) ∈ Q 0
      rw [homography_affineEmbed (projEx2D_rat_det_ne_zero 0) hlast_ne]
      refine ⟨fun i ↦ if i = 0 then x 0 / (x 0 + x 1 + 1) else x 1 / (x 0 + x 1 + 1), ?_, ?_⟩
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        refine ⟨by simp only [↓reduceIte]; exact div_nonneg hx0 (by linarith), ?_,
            by simp only [h10, ↓reduceIte]; exact div_nonneg hx1 (by linarith), ?_⟩
        · simp only [↓reduceIte]
          rw [div_lt_div_iff₀ (by linarith : (0 : ℚ) < x 0 + x 1 + 1) (by norm_num : (0 : ℚ) < 2)]
          linarith
        · simp only [h10, ↓reduceIte]
          rw [div_lt_div_iff₀ (by linarith : (0 : ℚ) < x 0 + x 1 + 1) (by norm_num : (0 : ℚ) < 2)]
          linarith
      · congr 1
        funext i
        simp only [A] at h0 h1 hlast
        fin_cases i
        · change x 0 / (x 0 + x 1 + 1) =
            ((projEx2DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc /
              ((projEx2DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
          rw [h0, hlast]
        · change x 1 / (x 0 + x 1 + 1) =
            ((projEx2DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc /
              ((projEx2DInt 0).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
          rw [h1, hlast]
    · have hlast : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) = 2 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have hlast_ne : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) ≠ 0 := by rw [hlast]; norm_num
      have h0 : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc = x 0 + 1 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have h1 : (A 1 *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc = x 1 + 1 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      change homography (A 1) (projEx2D_rat_det_ne_zero 1) (affineEmbed ℚ 2 x) ∈ Q 1
      rw [homography_affineEmbed (projEx2D_rat_det_ne_zero 1) hlast_ne]
      refine ⟨fun i ↦ if i = 0 then (x 0 + 1) / 2 else (x 1 + 1) / 2,
        ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      congr 1
      funext i
      simp only [A] at h0 h1 hlast
      fin_cases i
      · change (x 0 + 1) / 2 =
          ((projEx2DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc /
            ((projEx2DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
        rw [h0, hlast]
      · change (x 1 + 1) / 2 =
          ((projEx2DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc /
            ((projEx2DInt 1).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
        rw [h1, hlast]
    · have hlast : (A 2 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) = 2 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have hlast_ne : (A 2 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) ≠ 0 := by rw [hlast]; norm_num
      have h0 : (A 2 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc = x 0 + 1 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have h1 : (A 2 *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc = x 1 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      change homography (A 2) (projEx2D_rat_det_ne_zero 2) (affineEmbed ℚ 2 x) ∈ Q 2
      rw [homography_affineEmbed (projEx2D_rat_det_ne_zero 2) hlast_ne]
      refine ⟨fun i ↦ if i = 0 then (x 0 + 1) / 2 else x 1 / 2,
        ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      congr 1
      funext i
      simp only [A] at h0 h1 hlast
      fin_cases i
      · change (x 0 + 1) / 2 =
          ((projEx2DInt 2).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc /
            ((projEx2DInt 2).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
        rw [h0, hlast]
      · change x 1 / 2 =
          ((projEx2DInt 2).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc /
            ((projEx2DInt 2).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
        rw [h1, hlast]
    · have hlast : (A 3 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) = 2 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have hlast_ne : (A 3 *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2) ≠ 0 := by rw [hlast]; norm_num
      have h0 : (A 3 *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc = x 0 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      have h1 : (A 3 *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc = x 1 + 1 := by
        simp [A, projEx2DInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, snoc_fin3_one,
          snoc_fin3_two]
      change homography (A 3) (projEx2D_rat_det_ne_zero 3) (affineEmbed ℚ 2 x) ∈ Q 3
      rw [homography_affineEmbed (projEx2D_rat_det_ne_zero 3) hlast_ne]
      refine ⟨fun i ↦ if i = 0 then x 0 / 2 else (x 1 + 1) / 2,
        ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
      congr 1
      funext i
      simp only [A] at h0 h1 hlast
      fin_cases i
      · change x 0 / 2 =
          ((projEx2DInt 3).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (0 : Fin 2).castSucc /
            ((projEx2DInt 3).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
        rw [h0, hlast]
      · change (x 1 + 1) / 2 =
          ((projEx2DInt 3).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (1 : Fin 2).castSucc /
            ((projEx2DInt 3).map (Int.castRingHom ℚ) *ᵥ Fin.snoc x (1 : ℚ)) (Fin.last 2)
        rw [h1, hlast]
  have hQS : ∀ j : Fin 4, Q j ⊆ S := by
    intro j
    fin_cases j <;> rintro _ ⟨x, ⟨hx0, hx0', hx1, hx1'⟩, rfl⟩ <;>
      exact ⟨x, ⟨by linarith, by linarith, by linarith, by linarith⟩, rfl⟩
  have hQdisj : Pairwise (fun i j : Fin 4 ↦ Disjoint (Q i) (Q j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals
      rintro _ ⟨x, ⟨hx0, hx0', hx1, hx1'⟩, rfl⟩ ⟨y, ⟨hy0, hy0', hy1, hy1'⟩, heq⟩
      have hxy := affineEmbed_injective ℚ 2 heq
      have h0 : y 0 = x 0 := congrFun hxy 0
      have h1 : y 1 = x 1 := congrFun hxy 1
      linarith
  refine ⟨⟨affineEmbed ℚ 2 (fun _ ↦ 0),
      ⟨fun _ ↦ 0, ⟨le_refl 0, by norm_num, le_refl 0, by norm_num⟩, rfl⟩⟩,
    fun j ↦ (hsubQ j).trans (hQS j),
    fun j ↦ (homography_injective _ _).injOn.bijOn_image,
    fun i j hij ↦ (hQdisj hij).mono (hsubQ i) (hsubQ j)⟩

end ConcreteProjectiveExamples

section ProjectiveCryptosystem

variable {d ν : ℕ}

/-- Section 3.2 key generation (`main.tex:293`): $B_j = U^{-1} A_j U \bmod p$ in
$M_{d + 1}(\mathbb{F}_p)$. -/
noncomputable def projPublicKey (p : ℕ)
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (j : Fin ν) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
  let Ubar := U.map (Int.castRingHom (ZMod p))
  Ubar⁻¹ * (A j).map (Int.castRingHom (ZMod p)) * Ubar

/-- Section 3.2 encryption (`main.tex:301`): $C = \Phi_{B, w} = B_{w_1} \cdots B_{w_k} \bmod p$. -/
noncomputable def projEncrypt (p : ℕ)
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (w : List (Fin ν)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
  matIfsEval (projPublicKey p A U) w

/-- Concatenation law $\Phi_{B, u \cdot v} = \Phi_{B, u} \Phi_{B, v}$ for `projEncrypt`. -/
theorem projEncrypt_append (p : ℕ)
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) (u v : List (Fin ν)) :
    projEncrypt p A U (u ++ v) = projEncrypt p A U u * projEncrypt p A U v :=
  matIfsEval_append (projPublicKey p A U) u v

/-- Section 3.2 matrix recovery (`main.tex:307`): $U C U^{-1} \mathrm{mods}\ p \in
M_{d + 1}(\mathbb{Z})$. -/
noncomputable def projRecoverMatrix (p : ℕ)
    (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (C : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  let Ubar := U.map (Int.castRingHom (ZMod p))
  (Ubar * C * Ubar⁻¹).map (modsP p)

/-- Non-divisibility $p \nmid \det(U)$ implies $\det(U \bmod p)$ is a unit in $\mathbb{F}_p$. -/
theorem isUnit_det_map_zmod {p : ℕ} [Fact p.Prime] {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hU : ¬ ((p : ℤ) ∣ U.det)) : IsUnit (U.map (Int.castRingHom (ZMod p))).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
  intro h0
  exact hU ((ZMod.intCast_zmod_eq_zero_iff_dvd U.det p).mp h0)

/-- Conjugation identity (`main.tex:306`):
$\Phi_{B, w} = \bar{U}^{-1} \overline{\Phi_{A, w}} \bar{U}$ in $M_{d + 1}(\mathbb{F}_p)$. -/
theorem projEncrypt_eq_conj {p : ℕ} [Fact p.Prime]
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU : ¬ ((p : ℤ) ∣ U.det))
    (w : List (Fin ν)) :
    let Ubar := U.map (Int.castRingHom (ZMod p))
    projEncrypt p A U w = Ubar⁻¹ * (matIfsEval A w).map (Int.castRingHom (ZMod p)) * Ubar := by
  intro Ubar
  have hunit : IsUnit Ubar.det := isUnit_det_map_zmod hU
  have hUV : Ubar * Ubar⁻¹ = 1 := Matrix.mul_nonsing_inv Ubar hunit
  have hVU : Ubar⁻¹ * Ubar = 1 := Matrix.nonsing_inv_mul Ubar hunit
  rw [projEncrypt, map_matIfsEval (Int.castRingHom (ZMod p)) A w]
  exact matIfsEval_conj (fun j ↦ (A j).map (Int.castRingHom (ZMod p))) hUV hVU w

/-- Exact integer-matrix recovery (`main.tex:307`): when every entry of $\Phi_{A, w}$ has
$2 \lvert (\Phi_{A, w})_{r, s} \rvert < p$, we have
$U C U^{-1} \mathrm{mods}\ p = \Phi_{A, w}$. -/
theorem projRecoverMatrix_eq {p : ℕ} [Fact p.Prime]
    (A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU : ¬ ((p : ℤ) ∣ U.det))
    {w : List (Fin ν)} (hbound : ∀ r s, 2 * |matIfsEval A w r s| < (p : ℤ)) :
    projRecoverMatrix p U (projEncrypt p A U w) = matIfsEval A w := by
  let Ubar := U.map (Int.castRingHom (ZMod p))
  have hunit : IsUnit Ubar.det := isUnit_det_map_zmod hU
  have hUV : Ubar * Ubar⁻¹ = 1 := Matrix.mul_nonsing_inv Ubar hunit
  have hconj := projEncrypt_eq_conj A hU w
  have hinner : Ubar * projEncrypt p A U w * Ubar⁻¹ =
      (matIfsEval A w).map (Int.castRingHom (ZMod p)) := by
    calc
      Ubar * projEncrypt p A U w * Ubar⁻¹
          = (Ubar * Ubar⁻¹) * (matIfsEval A w).map (Int.castRingHom (ZMod p)) *
              (Ubar * Ubar⁻¹) := by
            rw [hconj]
            simp only [Ubar, Matrix.mul_assoc]
      _ = (matIfsEval A w).map (Int.castRingHom (ZMod p)) := by
            rw [hUV, Matrix.one_mul, Matrix.mul_one]
  ext r s
  simp only [projRecoverMatrix, Matrix.map_apply]
  rw [hinner, Matrix.map_apply]
  exact modsP_intCast (hbound r s)

/-- Full Section 3.2 decryption correctness (`main.tex:286-311`): under separation of the integer
projective IFS with $\nu \ge 2$, prime $p$ exceeding twice every entry of $\Phi_{A, w'}$ for
$|w'| \le n$, and $p \nmid \det(U)$, decrypting $C = \Phi_{B, w}$ recovers `w` identically for
every word of length `≤ n`. -/
theorem projDecrypt_correct {p n : ℕ} [Fact p.Prime]
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hA : ∀ j, ((A j).map (Int.castRingHom ℚ)).det ≠ 0)
    {S : Set (ℙ ℚ (Fin (d + 1) → ℚ))} {S_sub : Fin ν → Set (ℙ ℚ (Fin (d + 1) → ℚ))}
    (hsep : HasSeparation (fun j ↦ homography ((A j).map (Int.castRingHom ℚ)) (hA j)) S S_sub)
    (hν : 2 ≤ ν) {P : ℙ ℚ (Fin (d + 1) → ℚ)} (hP : P ∈ S)
    {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU : ¬ ((p : ℤ) ∣ U.det))
    (hbound : ∀ w' : List (Fin ν), w'.length ≤ n → ∀ r s, 2 * |matIfsEval A w' r s| < (p : ℤ))
    {w : List (Fin ν)} (hw : w.length ≤ n) :
    algo3Fuel (fun j ↦ (A j).map (Int.castRingHom ℚ)) S_sub n P
      ((projRecoverMatrix p U (projEncrypt p A U w)).map (Int.castRingHom ℚ)) = some w := by
  rw [projRecoverMatrix_eq A hU (hbound w hw), map_matIfsEval (Int.castRingHom ℚ) A w]
  exact algo3Fuel_matIfsEval hA hsep hν hP w hw

end ProjectiveCryptosystem

section MatrixNormBoundsAndEigendirections

variable {d ν : ℕ}

/-- Horizontal ($\ell^\infty$-operator / maximum absolute row-sum) norm
$\|M\|_h = \max_i \sum_j |m_{i, j}|$ (`main.tex:323`). -/
def matNormH (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : Fin (d + 1), |M i j|)

/-- Vertical ($\ell^1$-operator / maximum absolute column-sum) norm
$\|M\|_v = \max_j \sum_i |m_{i, j}|$ (`main.tex:323`). -/
def matNormV (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ i : Fin (d + 1), |M i j|)

/-- `matNormV M` equals `matNormH Mᵀ`. -/
theorem matNormV_eq_matNormH_transpose (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    matNormV M = matNormH Mᵀ := by rfl

/-- Nonnegativity of `matNormH`. -/
theorem matNormH_nonneg (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : 0 ≤ matNormH M := by
  have h0 : 0 ≤ ∑ j : Fin (d + 1), |M 0 j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  exact h0.trans (Finset.le_sup' (fun i ↦ ∑ j : Fin (d + 1), |M i j|) (Finset.mem_univ 0))

/-- Nonnegativity of `matNormV`. -/
theorem matNormV_nonneg (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : 0 ≤ matNormV M :=
  matNormH_nonneg Mᵀ

/-- Each row $\ell^1$-sum is bounded by `matNormH`. -/
theorem sum_abs_row_le_matNormH (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (r : Fin (d + 1)) :
    ∑ j : Fin (d + 1), |M r j| ≤ matNormH M :=
  Finset.le_sup' (fun i ↦ ∑ j : Fin (d + 1), |M i j|) (Finset.mem_univ r)

/-- Each column $\ell^1$-sum is bounded by `matNormV`. -/
theorem sum_abs_col_le_matNormV (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (s : Fin (d + 1)) :
    ∑ i : Fin (d + 1), |M i s| ≤ matNormV M :=
  Finset.le_sup' (fun j ↦ ∑ i : Fin (d + 1), |M i j|) (Finset.mem_univ s)

/-- Every entry satisfies $|M_{r, s}| \le \|M\|_h$. -/
theorem abs_entry_le_matNormH (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (r s : Fin (d + 1)) :
    |M r s| ≤ matNormH M := by
  calc
    |M r s| ≤ ∑ j : Fin (d + 1), |M r j| :=
      Finset.single_le_sum (f := fun j ↦ |M r j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
    _ ≤ matNormH M := sum_abs_row_le_matNormH M r

/-- Every entry satisfies $|M_{r, s}| \le \|M\|_v$. -/
theorem abs_entry_le_matNormV (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (r s : Fin (d + 1)) :
    |M r s| ≤ matNormV M :=
  abs_entry_le_matNormH Mᵀ s r

/-- Operator-norm bound for $\|M\|_h$ with respect to the $\ell^\infty$ norm on $\mathbb{R}^{d + 1}$
(`main.tex:325`). -/
theorem matNormH_mulVec_le (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |(M *ᵥ v) i|) ≤
      matNormH M * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |v j|) := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  calc
    |(M *ᵥ v) i| = |∑ j : Fin (d + 1), M i j * v j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j : Fin (d + 1), |M i j| * |v j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin (d + 1), |M i j| * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |v k|) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j)) (abs_nonneg _)
    _ = (∑ j : Fin (d + 1), |M i j|) * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |v k|) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ matNormH M * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |v k|) :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun r ↦ ∑ j : Fin (d + 1), |M r j|) (Finset.mem_univ i))
            ((abs_nonneg (v 0)).trans (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ 0)))

/-- Operator-norm bound for $\|M\|_v$ with respect to the $\ell^1$ norm on $\mathbb{R}^{d + 1}$
(`main.tex:325`). -/
theorem matNormV_mulVec_le (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ) :
    ∑ i : Fin (d + 1), |(M *ᵥ v) i| ≤ matNormV M * ∑ j : Fin (d + 1), |v j| := by
  calc
    ∑ i : Fin (d + 1), |(M *ᵥ v) i|
        = ∑ i : Fin (d + 1), |∑ j : Fin (d + 1), M i j * v j| := by
          simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), |M i j| * |v j| :=
          Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
    _ = ∑ j : Fin (d + 1), (∑ i : Fin (d + 1), |M i j|) * |v j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : Fin (d + 1), matNormV M * |v j| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (Finset.le_sup' (fun c ↦ ∑ r : Fin (d + 1), |M r c|) (Finset.mem_univ j))
              (abs_nonneg _)
    _ = matNormV M * ∑ j : Fin (d + 1), |v j| := (Finset.mul_sum _ _ _).symm

/-- Submultiplicativity $\|M_1 M_2\|_h \le \|M_1\|_h \|M_2\|_h$ (`main.tex:325`). -/
theorem matNormH_mul_le (M₁ M₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    matNormH (M₁ * M₂) ≤ matNormH M₁ * matNormH M₂ := by
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  calc
    ∑ j : Fin (d + 1), |(M₁ * M₂) i j|
        = ∑ j : Fin (d + 1), |∑ k : Fin (d + 1), M₁ i k * M₂ k j| := by
          simp [Matrix.mul_apply]
    _ ≤ ∑ j : Fin (d + 1), ∑ k : Fin (d + 1), |M₁ i k| * |M₂ k j| :=
          Finset.sum_le_sum fun j _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
    _ = ∑ k : Fin (d + 1), |M₁ i k| * ∑ j : Fin (d + 1), |M₂ k j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k : Fin (d + 1), |M₁ i k| * matNormH M₂ :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun r ↦ ∑ c : Fin (d + 1), |M₂ r c|) (Finset.mem_univ k))
              (abs_nonneg _)
    _ = (∑ k : Fin (d + 1), |M₁ i k|) * matNormH M₂ := (Finset.sum_mul _ _ _).symm
    _ ≤ matNormH M₁ * matNormH M₂ :=
          mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun r ↦ ∑ c : Fin (d + 1), |M₁ r c|) (Finset.mem_univ i))
            (matNormH_nonneg M₂)

/-- Submultiplicativity $\|M_1 M_2\|_v \le \|M_1\|_v \|M_2\|_v$ (`main.tex:325`). -/
theorem matNormV_mul_le (M₁ M₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    matNormV (M₁ * M₂) ≤ matNormV M₁ * matNormV M₂ := by
  rw [matNormV_eq_matNormH_transpose, Matrix.transpose_mul, mul_comm]
  exact matNormH_mul_le M₂ᵀ M₁ᵀ

/-- Any invertible integer matrix has horizontal norm $\|A\|_h \ge 1$. -/
theorem one_le_matNormH_of_int_det_ne_zero {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hdet : A.det ≠ 0) : 1 ≤ matNormH (A.map (Int.castRingHom ℝ)) := by
  by_contra hlt
  push Not at hlt
  have hrow0 : ∀ j : Fin (d + 1), A 0 j = 0 := by
    intro j
    have habs : |(A 0 j : ℝ)| < 1 :=
      lt_of_le_of_lt (abs_entry_le_matNormH (A.map (Int.castRingHom ℝ)) 0 j) hlt
    have habs_int : |A 0 j| < 1 := by exact_mod_cast habs
    have hbounds := abs_lt.mp habs_int
    omega
  have h0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
  exact hdet h0

/-- Any invertible integer matrix has vertical norm $\|A\|_v \ge 1$. -/
theorem one_le_matNormV_of_int_det_ne_zero {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hdet : A.det ≠ 0) : 1 ≤ matNormV (A.map (Int.castRingHom ℝ)) := by
  rw [matNormV_eq_matNormH_transpose]
  have hdetT : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  simpa [Matrix.transpose_map] using one_le_matNormH_of_int_det_ne_zero hdetT

private theorem le_univ_sup' {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (i : α) :
    f i ≤ Finset.univ.sup' Finset.univ_nonempty f :=
  Finset.le_sup' f (Finset.mem_univ i)

/-- Section 3.2 prime-selection bound (`main.tex:329`): if $A_0, \dots, A_{\nu - 1}$ are invertible
integer matrices and
$p > 2 \max\bigl\{\max_i \|A_i\|_h^n,\ \max_i \|A_i\|_v^n\bigr\}$,
then every coefficient of $\Phi_{A, w}$ for $|w| \le n$ satisfies
$2 \lvert (\Phi_{A, w})_{r, s} \rvert < p$. -/
theorem projective_entry_bound_of_norm_bound {n p : ℕ} (hν : 0 < ν)
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hA : ∀ i, (A i).det ≠ 0)
    (hp : 2 * max
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν⟩⟩)
          (fun i : Fin ν ↦ matNormH ((A i).map (Int.castRingHom ℝ)) ^ n))
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hν⟩⟩)
          (fun i : Fin ν ↦ matNormV ((A i).map (Int.castRingHom ℝ)) ^ n)) < (p : ℝ))
    {w : List (Fin ν)} (hw : w.length ≤ n) (r s : Fin (d + 1)) :
    2 * |matIfsEval A w r s| < (p : ℤ) := by
  have : Nonempty (Fin ν) := ⟨⟨0, hν⟩⟩
  let fH : Fin ν → ℝ := fun i ↦ matNormH ((A i).map (Int.castRingHom ℝ))
  let Mh : ℝ := Finset.univ.sup' Finset.univ_nonempty fH
  have hMh_ge_one : 1 ≤ Mh := by
    have h1 : 1 ≤ fH ⟨0, hν⟩ := one_le_matNormH_of_int_det_ne_zero (hA ⟨0, hν⟩)
    have h2 : fH ⟨0, hν⟩ ≤ Mh := le_univ_sup' fH ⟨0, hν⟩
    exact h1.trans h2
  have hprod_le : matNormH ((matIfsEval A w).map (Int.castRingHom ℝ)) ≤ Mh ^ w.length := by
    clear hw
    induction w with
    | nil =>
      have hone : matNormH (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1 := by
        rw [matNormH]
        have hrow : ∀ i : Fin (d + 1),
            ∑ j : Fin (d + 1), |(1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j| = 1 := by
          intro i
          simp [Matrix.one_apply, apply_ite abs]
        simp [hrow]
      simp [matIfsEval_nil, hone]
    | cons a u ih =>
      simp only [matIfsEval_cons, Matrix.map_mul]
      have ha_le : matNormH ((A a).map (Int.castRingHom ℝ)) ≤ Mh := le_univ_sup' fH a
      calc
        matNormH ((A a).map (Int.castRingHom ℝ) * (matIfsEval A u).map (Int.castRingHom ℝ))
            ≤ matNormH ((A a).map (Int.castRingHom ℝ)) *
                matNormH ((matIfsEval A u).map (Int.castRingHom ℝ)) := matNormH_mul_le _ _
        _ ≤ Mh * Mh ^ u.length :=
              mul_le_mul ha_le ih (matNormH_nonneg _) (by linarith)
        _ = Mh ^ (a :: u).length := by simp [pow_succ']
  have hMh_pow_le : Mh ^ n ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin ν ↦ fH i ^ n) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fH
    rw [show Mh = fH i₀ from hi₀]
    exact le_univ_sup' (fun i : Fin ν ↦ fH i ^ n) i₀
  have hentry_real : 2 * |((matIfsEval A w r s : ℤ) : ℝ)| < (p : ℝ) := by
    calc
      2 * |((matIfsEval A w r s : ℤ) : ℝ)|
          ≤ 2 * matNormH ((matIfsEval A w).map (Int.castRingHom ℝ)) :=
            mul_le_mul_of_nonneg_left
              (abs_entry_le_matNormH ((matIfsEval A w).map (Int.castRingHom ℝ)) r s) (by norm_num)
      _ ≤ 2 * Mh ^ w.length := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      _ ≤ 2 * Mh ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMh_ge_one hw) (by norm_num)
      _ ≤ 2 * Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin ν ↦ matNormH ((A i).map (Int.castRingHom ℝ)) ^ n) :=
            mul_le_mul_of_nonneg_left hMh_pow_le (by norm_num)
      _ ≤ 2 * max
            (Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin ν ↦ matNormH ((A i).map (Int.castRingHom ℝ)) ^ n))
            (Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin ν ↦ matNormV ((A i).map (Int.castRingHom ℝ)) ^ n)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      _ < (p : ℝ) := hp
  exact_mod_cast hentry_real

/-- Remark (`main.tex:318`): if all $A_j$ represent affine homographies (preserving the hyperplane
at infinity, i.e., $A_j(\mathrm{last}, i) = 0$ for all $i < d$), then all public-key transposes
$B_j^\top$ share the common nonzero eigenvector $\bar{U}^\top e_{d + 1}$ (a common left eigenvector
of all $B_j$). -/
theorem common_left_eigenvector_of_affine {p : ℕ} [Fact p.Prime]
    {A : Fin ν → Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (haff : ∀ j (i : Fin d), A j (Fin.last d) i.castSucc = 0)
    {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hU : ¬ ((p : ℤ) ∣ U.det)) :
    let Ubar := U.map (Int.castRingHom (ZMod p))
    let v : Fin (d + 1) → ZMod p := Ubarᵀ *ᵥ Pi.single (Fin.last d) 1
    v ≠ 0 ∧ ∀ j : Fin ν,
      (projPublicKey p A U j)ᵀ *ᵥ v = ((A j (Fin.last d) (Fin.last d) : ℤ) : ZMod p) • v := by
  intro Ubar v
  have hunit : IsUnit Ubar.det := isUnit_det_map_zmod hU
  have hunitT : IsUnit Ubarᵀ.det := by rwa [Matrix.det_transpose]
  have hne : v ≠ 0 := by
    intro hv0
    have h1 := congrArg (Ubarᵀ⁻¹ *ᵥ ·) hv0
    simp only [v, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Ubarᵀ hunitT, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    have hlast := congrFun h1 (Fin.last d)
    simp at hlast
  refine ⟨hne, fun j ↦ ?_⟩
  have hAj : ((A j).map (Int.castRingHom (ZMod p)))ᵀ *ᵥ Pi.single (Fin.last d) (1 : ZMod p) =
      ((A j (Fin.last d) (Fin.last d) : ℤ) : ZMod p) • Pi.single (Fin.last d) (1 : ZMod p) := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul]
    refine Fin.lastCases ?_ ?_ r
    · simp
    · intro i
      simp [haff j i, Fin.castSucc_ne_last]
  have hinvT : (Ubar⁻¹)ᵀ = Ubarᵀ⁻¹ := Matrix.transpose_nonsing_inv Ubar
  calc
    (projPublicKey p A U j)ᵀ *ᵥ v
        = (Ubarᵀ * ((A j).map (Int.castRingHom (ZMod p)))ᵀ * (Ubar⁻¹)ᵀ) *ᵥ
            (Ubarᵀ *ᵥ Pi.single (Fin.last d) 1) := by
          simp only [projPublicKey, Ubar, Matrix.transpose_mul, Matrix.mul_assoc, v]
    _ = Ubarᵀ *ᵥ (((A j).map (Int.castRingHom (ZMod p)))ᵀ *ᵥ
          (((Ubarᵀ⁻¹ * Ubarᵀ) *ᵥ Pi.single (Fin.last d) 1))) := by
          rw [hinvT]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Ubarᵀ *ᵥ (((A j (Fin.last d) (Fin.last d) : ℤ) : ZMod p) •
          Pi.single (Fin.last d) 1) := by
          rw [Matrix.nonsing_inv_mul Ubarᵀ hunitT, Matrix.one_mulVec, hAj]
    _ = ((A j (Fin.last d) (Fin.last d) : ℤ) : ZMod p) • v := by
          rw [Matrix.mulVec_smul]

/-- Remark (`main.tex:318`): for 1D affine maps ($2 \times 2$ upper-triangular matrices
$A_j(1, 0) = 0$), all public-key matrices $B_j$ share the common nonzero right eigenvector
$\bar{U}^{-1} e_0$. -/
theorem common_right_eigenvector_of_1d_affine {p : ℕ} [Fact p.Prime]
    {A : Fin ν → Matrix (Fin 2) (Fin 2) ℤ} (haff : ∀ j, A j 1 0 = 0)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : ¬ ((p : ℤ) ∣ U.det)) :
    let Ubar := U.map (Int.castRingHom (ZMod p))
    let v : Fin 2 → ZMod p := Ubar⁻¹ *ᵥ Pi.single 0 1
    v ≠ 0 ∧ ∀ j : Fin ν,
      projPublicKey p A U j *ᵥ v = ((A j 0 0 : ℤ) : ZMod p) • v := by
  intro Ubar v
  have hunit : IsUnit Ubar.det := isUnit_det_map_zmod hU
  have hne : v ≠ 0 := by
    intro hv0
    have h1 := congrArg (Ubar *ᵥ ·) hv0
    simp only [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ubar hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    have h0 := congrFun h1 0
    simp at h0
  refine ⟨hne, fun j ↦ ?_⟩
  have hAj : (A j).map (Int.castRingHom (ZMod p)) *ᵥ Pi.single (0 : Fin 2) (1 : ZMod p) =
      ((A j 0 0 : ℤ) : ZMod p) • Pi.single (0 : Fin 2) (1 : ZMod p) := by
    funext r
    fin_cases r
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, haff j]
  calc
    projPublicKey p A U j *ᵥ v
        = Ubar⁻¹ *ᵥ ((A j).map (Int.castRingHom (ZMod p)) *ᵥ
            ((Ubar * Ubar⁻¹) *ᵥ Pi.single 0 1)) := by
          simp only [projPublicKey, Ubar, v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = Ubar⁻¹ *ᵥ (((A j 0 0 : ℤ) : ZMod p) • Pi.single 0 1) := by
          rw [Matrix.mul_nonsing_inv Ubar hunit, Matrix.one_mulVec, hAj]
    _ = ((A j 0 0 : ℤ) : ZMod p) • v := by rw [Matrix.mulVec_smul]

private theorem matNormH_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    matNormH M = max (|M 0 0| + |M 0 1|) (|M 1 0| + |M 1 1|) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
  · refine max_le ?_ ?_
    · simpa [Fin.sum_univ_two] using sum_abs_row_le_matNormH M 0
    · simpa [Fin.sum_univ_two] using sum_abs_row_le_matNormH M 1

/-- Exact horizontal and vertical operator norms of the 1D projective example matrices
`projEx1DInt` (`‖A₀‖_h = 2, ‖A₁‖_h = 2, ‖A₀‖_v = 2, ‖A₁‖_v = 3`). -/
theorem projEx1DInt_norms :
    matNormH ((projEx1DInt 0).map (Int.castRingHom ℝ)) = 2 ∧
    matNormH ((projEx1DInt 1).map (Int.castRingHom ℝ)) = 2 ∧
    matNormV ((projEx1DInt 0).map (Int.castRingHom ℝ)) = 2 ∧
    matNormV ((projEx1DInt 1).map (Int.castRingHom ℝ)) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [matNormH_fin_two]; simp [projEx1DInt]; norm_num
  · rw [matNormH_fin_two]; simp [projEx1DInt]; norm_num
  · rw [matNormV_eq_matNormH_transpose, matNormH_fin_two]; simp [projEx1DInt]; norm_num
  · rw [matNormV_eq_matNormH_transpose, matNormH_fin_two]; simp [projEx1DInt]; norm_num

/-- At $n = 2$, $p = 19$ satisfies the Section 3.2 operator-norm bound (`main.tex:329`) for
`projEx1DInt` ($2 \max(2^2, 3^2) = 18 < 19$). -/
theorem projEx1DInt_norm_bound_19 :
    2 * max
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin 2 ↦ matNormH ((projEx1DInt i).map (Int.castRingHom ℝ)) ^ 2))
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i : Fin 2 ↦ matNormV ((projEx1DInt i).map (Int.castRingHom ℝ)) ^ 2)) < (19 : ℝ) := by
  have ⟨hnh0, hnh1, hnv0, hnv1⟩ := projEx1DInt_norms
  have hs1 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i : Fin 2 ↦ matNormH ((projEx1DInt i).map (Int.castRingHom ℝ)) ^ 2) ≤ 4 := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · change matNormH ((projEx1DInt 0).map (Int.castRingHom ℝ)) ^ 2 ≤ 4; rw [hnh0]; norm_num
    · change matNormH ((projEx1DInt 1).map (Int.castRingHom ℝ)) ^ 2 ≤ 4; rw [hnh1]; norm_num
  have hs2 : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i : Fin 2 ↦ matNormV ((projEx1DInt i).map (Int.castRingHom ℝ)) ^ 2) ≤ 9 := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i
    · change matNormV ((projEx1DInt 0).map (Int.castRingHom ℝ)) ^ 2 ≤ 9; rw [hnv0]; norm_num
    · change matNormV ((projEx1DInt 1).map (Int.castRingHom ℝ)) ^ 2 ≤ 9; rw [hnv1]; norm_num
  have hmax : max _ _ ≤ (9 : ℝ) := max_le (hs1.trans (by norm_num)) hs2
  linarith

/-- Joint non-vacuity witness for Section 3.2: instantiates the projective cryptosystem on the
1D example `projEx1DInt`, $n = 2$, prime $p = 19 > 2 \max(2^2, 3^2) = 18$, and unimodular
scrambling matrix $U = \begin{pmatrix} 1 & 2 \\ 1 & 3 \end{pmatrix}$, recovering `[0, 1]`. -/
theorem section32_nonvacuity_witness :
    let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2
      | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 3
    let S_sub : Fin 2 → Set (ℙ ℚ (Fin 2 → ℚ)) := fun j ↦
      if j = 0 then affineEmbed ℚ 1 '' {x : Fin 1 → ℚ | 0 ≤ x 0 ∧ x 0 < 1 / 2}
      else affineEmbed ℚ 1 '' {x : Fin 1 → ℚ | 1 / 2 ≤ x 0 ∧ x 0 < 1}
    let P : ℙ ℚ (Fin 2 → ℚ) := affineEmbed ℚ 1 (fun _ ↦ 0)
    algo3Fuel (fun j ↦ (projEx1DInt j).map (Int.castRingHom ℚ)) S_sub 2 P
      ((projRecoverMatrix 19 U (projEncrypt 19 projEx1DInt U [0, 1])).map
        (Int.castRingHom ℚ)) = some [0, 1] := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  let U : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => 2
    | ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨1, _⟩, ⟨1, _⟩ => 3
  have hU : ¬ ((19 : ℤ) ∣ U.det) := by
    have hdet : U.det = 1 := by simp [U, Matrix.det_fin_two]
    rw [hdet]
    decide
  have hAint : ∀ i : Fin 2, (projEx1DInt i).det ≠ 0 := by
    intro i
    fin_cases i
    · change (projEx1DInt 0).det ≠ 0; rw [projEx1DInt_det.1]; norm_num
    · change (projEx1DInt 1).det ≠ 0; rw [projEx1DInt_det.2]; norm_num
  have hbound : ∀ w' : List (Fin 2), w'.length ≤ 2 →
      ∀ r s, 2 * |matIfsEval projEx1DInt w' r s| < (19 : ℤ) :=
    fun w' hw' r s ↦
      projective_entry_bound_of_norm_bound (by omega) hAint projEx1DInt_norm_bound_19 hw' r s
  exact projDecrypt_correct projEx1D_rat_det_ne_zero hasSeparation_projEx1D (le_refl 2)
    ⟨fun _ ↦ 0, ⟨le_refl 0, by norm_num⟩, rfl⟩ hU hbound (w := [0, 1]) (by simp)

end MatrixNormBoundsAndEigendirections

end Papers.arxiv_2309_05917
