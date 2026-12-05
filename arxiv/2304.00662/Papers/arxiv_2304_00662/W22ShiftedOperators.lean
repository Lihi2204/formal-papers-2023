module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.HomAlgebra.Averaging
public import Papers.arxiv_2304_00662.DeformedW22

import Mathlib.Tactic

/-!
# Homogeneous Operators and Nonzero-Degree Averaging Classification on $\mathcal{W}^q$

This module defines homogeneous degree-$d$ operators `w22ShiftedOp` and degree-$0$ operators
`w22DegZeroOp` on the $q$-deformed $W(2, 2)$ Hom-Lie algebra $\mathcal{W}^q$, derives the exact
eight-equation scalar averaging system `W22ShiftedScalarEqs`
(`\eqref{first eq}`–`\eqref{fourteenth eq}`),
establishes the equivalence between $(q, d) \in \{-1\} \times 2\mathbb{Z}$ and $(1, d)$ as well as
vanishing for $(q, d) \in \{-1\} \times (2\mathbb{Z} + 1)$, and classifies all homogeneous averaging
operators of nonzero degree $d \neq 0$ for $(q, d) \in \{1\} \times (\mathbb{Z} \setminus \{0\})
\cup \{-1\} \times (2\mathbb{Z} \setminus \{0\})$.

## Main declarations

- `Papers.«arxiv-2304.00662».QDeformedWitt.w22ShiftedOp`, `w22DegZeroOp`,
  `isHomogeneousOp_w22ShiftedOp`, `eq_w22ShiftedOp_of_isHomogeneousOp`,
  `eq_w22DegZeroOp_of_isHomogeneousOp`.
- `Papers.«arxiv-2304.00662».QDeformedWitt.W22ShiftedScalarEqs`,
  `isAveragingOp_w22ShiftedOp_iff_scalarEqs`, `w22Twist_comm_w22DegZeroOp`,
  `exists_w22DegZeroOp_values_at_zero`.
- `Papers.«arxiv-2304.00662».QDeformedWitt.isAveragingOp_w22ShiftedOp_neg_one_even_iff`,
  `isAveragingOp_w22ShiftedOp_neg_one_odd_iff`, `isAveragingOp_w22ShiftedOp_of_ne_zero_iff`.

## Source correspondence

- Ismail Laraiedh and Sergei Silvestrov, `arXiv:2304.00662v1`
  (`main.tex`, Section 4): Definition (lines 1211–1223), equations
  `\eqref{first eq}`–`\eqref{fourteenth eq}` (lines 1240–1306), Remark (lines 1669–1671), and
  Proposition `\label{prop1:q=1,-1}` (lines 1678–1689).

- Note: Section 4 Case 2 (lines 1668–1847) introduces the parameter set
  $(q, d) \in \{1\} \times \mathbb{Z} \cup \{-1\} \times 2\mathbb{Z}$ in its heading and opening
  remark, and then restricts the subcase analysis exclusively to $d = 0$; the nonzero-degree
  classification for $d \neq 0$ is proved here in `isAveragingOp_w22ShiftedOp_of_ne_zero_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2304_00662

namespace QDeformedWitt

section Operators

variable {K : Type*} [Field K]

/-! ### Shifted and degree-$0$ homogeneous operators on $\mathcal{W}^q$ -/

variable (K) in
/-- Homogeneous degree-$d$ linear operator on `W22Space K` mapping
$L_m \mapsto f_1(m + d) L_{m + d} + g_1(m + d) W_{m + d}$ and
$W_m \mapsto f_2(m + d) L_{m + d} + g_2(m + d) W_{m + d}$. -/
noncomputable def w22ShiftedOp (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) : Module.End K (W22Space K) :=
  (w22Basis K).constr K fun idx ↦ match idx with
    | Sum.inl m => f₁ (m + d) • w22L (m + d) + g₁ (m + d) • w22W (m + d)
    | Sum.inr m => f₂ (m + d) • w22L (m + d) + g₂ (m + d) • w22W (m + d)

variable (K) in
/-- Definitional unfolding of `w22ShiftedOp`. -/
theorem w22ShiftedOp_def (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) :
    w22ShiftedOp K d f₁ g₁ f₂ g₂ = (w22Basis K).constr K fun idx ↦ match idx with
      | Sum.inl m => f₁ (m + d) • w22L (m + d) + g₁ (m + d) • w22W (m + d)
      | Sum.inr m => f₂ (m + d) • w22L (m + d) + g₂ (m + d) • w22W (m + d) := rfl

@[simp, grind =] theorem w22ShiftedOp_L (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) (m : ℤ) :
    w22ShiftedOp K d f₁ g₁ f₂ g₂ (w22L m) =
      f₁ (m + d) • w22L (m + d) + g₁ (m + d) • w22W (m + d) := by
  rw [w22ShiftedOp, ← w22Basis_inl K m, (w22Basis K).constr_basis]

@[simp, grind =] theorem w22ShiftedOp_W (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) (m : ℤ) :
    w22ShiftedOp K d f₁ g₁ f₂ g₂ (w22W m) =
      f₂ (m + d) • w22L (m + d) + g₂ (m + d) • w22W (m + d) := by
  rw [w22ShiftedOp, ← w22Basis_inr K m, (w22Basis K).constr_basis]

/-- Vanishing criterion for `w22ShiftedOp K d f₁ g₁ f₂ g₂`. -/
theorem w22ShiftedOp_eq_zero_iff (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) :
    w22ShiftedOp K d f₁ g₁ f₂ g₂ = 0 ↔ ∀ m : ℤ, f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0 := by
  refine ⟨fun h m ↦ ?_, fun h ↦ w22_ext_L_W (fun m ↦ ?_) (fun m ↦ ?_)⟩
  · have hL : w22ShiftedOp K d f₁ g₁ f₂ g₂ (w22L (m - d)) = 0 := by simp [h]
    have hW : w22ShiftedOp K d f₁ g₁ f₂ g₂ (w22W (m - d)) = 0 := by simp [h]
    rw [w22ShiftedOp_L, sub_add_cancel, w22_smul_L_add_smul_W_eq_zero_iff] at hL
    rw [w22ShiftedOp_W, sub_add_cancel, w22_smul_L_add_smul_W_eq_zero_iff] at hW
    exact ⟨hL.1, hL.2, hW.1, hW.2⟩
  · obtain ⟨hf₁, hg₁, -, -⟩ := h (m + d); simp [hf₁, hg₁]
  · obtain ⟨-, -, hf₂, hg₂⟩ := h (m + d); simp [hf₂, hg₂]

variable (K) in
/-- `w22ShiftedOp K d f₁ g₁ f₂ g₂` is homogeneous of degree $d$ with respect to `w22Piece K`. -/
theorem isHomogeneousOp_w22ShiftedOp (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsHomogeneousOp (w22Piece K) (w22ShiftedOp K d f₁ g₁ f₂ g₂) d where
  map_mem {m _} hx := by
    rcases mem_w22Piece_iff.mp hx with ⟨a, b, rfl⟩
    refine mem_w22Piece_iff.mpr ⟨a * f₁ (m + d) + b * f₂ (m + d),
      a * g₁ (m + d) + b * g₂ (m + d), ?_⟩
    simp only [map_add, map_smul, w22ShiftedOp_L, w22ShiftedOp_W, smul_add, smul_smul, add_smul]
    abel

attribute [instance] isHomogeneousOp_w22ShiftedOp

/-- Canonical representation of any homogeneous endomorphism `P` of degree $d$ on `W22Space K`. -/
theorem eq_w22ShiftedOp_of_isHomogeneousOp {P : Module.End K (W22Space K)} {d : ℤ}
    [hP : HomBracket.IsHomogeneousOp (w22Piece K) P d] :
    P = w22ShiftedOp K d (fun k ↦ P (w22L (k - d)) (Sum.inl k))
      (fun k ↦ P (w22L (k - d)) (Sum.inr k)) (fun k ↦ P (w22W (k - d)) (Sum.inl k))
      (fun k ↦ P (w22W (k - d)) (Sum.inr k)) :=
  w22_ext_L_W
    (fun m ↦ by simpa only [w22ShiftedOp_L, add_sub_cancel_right] using
      eq_apply_smul_of_mem_w22Piece (hP.map_mem (w22L_mem_w22Piece K m)))
    (fun m ↦ by simpa only [w22ShiftedOp_W, add_sub_cancel_right] using
      eq_apply_smul_of_mem_w22Piece (hP.map_mem (w22W_mem_w22Piece K m)))

variable (K) in
/-- Degree-$0$ homogeneous linear operator on `W22Space K` mapping
$L_m \mapsto f_1(m) L_m + g_1(m) W_m$ and $W_m \mapsto f_2(m) L_m + g_2(m) W_m$. -/
noncomputable def w22DegZeroOp (f₁ g₁ f₂ g₂ : ℤ → K) : Module.End K (W22Space K) :=
  w22ShiftedOp K 0 f₁ g₁ f₂ g₂

variable (K) in
/-- Definitional unfolding of `w22DegZeroOp` as `w22ShiftedOp K 0`. -/
theorem w22DegZeroOp_def (f₁ g₁ f₂ g₂ : ℤ → K) :
    w22DegZeroOp K f₁ g₁ f₂ g₂ = w22ShiftedOp K 0 f₁ g₁ f₂ g₂ := rfl

@[simp, grind =] theorem w22DegZeroOp_L (f₁ g₁ f₂ g₂ : ℤ → K) (m : ℤ) :
    w22DegZeroOp K f₁ g₁ f₂ g₂ (w22L m) = f₁ m • w22L m + g₁ m • w22W m := by simp [w22DegZeroOp]
@[simp, grind =] theorem w22DegZeroOp_W (f₁ g₁ f₂ g₂ : ℤ → K) (m : ℤ) :
    w22DegZeroOp K f₁ g₁ f₂ g₂ (w22W m) = f₂ m • w22L m + g₂ m • w22W m := by simp [w22DegZeroOp]

/-- Vanishing criterion for `w22DegZeroOp K f₁ g₁ f₂ g₂`. -/
theorem w22DegZeroOp_eq_zero_iff (f₁ g₁ f₂ g₂ : ℤ → K) :
    w22DegZeroOp K f₁ g₁ f₂ g₂ = 0 ↔ ∀ m : ℤ, f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0 :=
  w22ShiftedOp_eq_zero_iff 0 f₁ g₁ f₂ g₂

variable (K) in
/-- `w22DegZeroOp K f₁ g₁ f₂ g₂` is homogeneous of degree $0$ with respect to `w22Piece K`. -/
theorem isHomogeneousOp_w22DegZeroOp (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsHomogeneousOp (w22Piece K) (w22DegZeroOp K f₁ g₁ f₂ g₂) 0 :=
  isHomogeneousOp_w22ShiftedOp K 0 f₁ g₁ f₂ g₂

attribute [instance] isHomogeneousOp_w22DegZeroOp

variable (K) in
/-- `w22DegZeroOp K f₁ g₁ f₂ g₂` is an even operator with respect to `w22Piece K`. -/
theorem isEvenOp_w22DegZeroOp (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsEvenOp (w22Piece K) (w22DegZeroOp K f₁ g₁ f₂ g₂) :=
  isHomogeneousOp_w22DegZeroOp K f₁ g₁ f₂ g₂

/-- Canonical coordinate representation of any degree-$0$ homogeneous endomorphism
on `W22Space K`. -/
theorem eq_w22DegZeroOp_of_isHomogeneousOp {P : Module.End K (W22Space K)}
    [HomBracket.IsHomogeneousOp (w22Piece K) P 0] :
    P = w22DegZeroOp K (fun k ↦ P (w22L k) (Sum.inl k)) (fun k ↦ P (w22L k) (Sum.inr k))
      (fun k ↦ P (w22W k) (Sum.inl k)) (fun k ↦ P (w22W k) (Sum.inr k)) := by
  simpa only [sub_zero, w22DegZeroOp_def] using
    eq_w22ShiftedOp_of_isHomogeneousOp (P := P) (d := 0)

/-! ### Scalar averaging equations for `w22ShiftedOp` -/

/-- The eight scalar averaging equations on $(f_1, g_1, f_2, g_2)$ characterizing the bracket
averaging identity for `w22ShiftedOp K d f₁ g₁ f₂ g₂` on $\mathcal{W}^q$. -/
def W22ShiftedScalarEqs (q : K) (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) : Prop :=
  (∀ m n, f₁ m * f₁ n * qBracket q (m - n) =
    (f₁ m * f₁ (m + n) + g₁ m * f₂ (m + n)) * qBracket q (m + d - n)) ∧
  (∀ m n, (f₁ m * g₁ n + g₁ m * f₁ n) * qBracket q (m - n) =
    (f₁ m * g₁ (m + n) + g₁ m * g₂ (m + n)) * qBracket q (m + d - n)) ∧
  (∀ m n, f₁ m * f₂ n * qBracket q (m - n) = f₁ m * f₂ (m + n) * qBracket q (m + d - n)) ∧
  (∀ m n, (f₁ m * g₂ n + g₁ m * f₂ n) * qBracket q (m - n) =
    f₁ m * g₂ (m + n) * qBracket q (m + d - n)) ∧
  (∀ m n, f₂ m * f₁ n * qBracket q (m - n) =
    (f₂ m * f₁ (m + n) + g₂ m * f₂ (m + n)) * qBracket q (m + d - n)) ∧
  (∀ m n, (f₂ m * g₁ n + g₂ m * f₁ n) * qBracket q (m - n) =
    (f₂ m * g₁ (m + n) + g₂ m * g₂ (m + n)) * qBracket q (m + d - n)) ∧
  (∀ m n, f₂ m * f₂ n * qBracket q (m - n) = f₂ m * f₂ (m + n) * qBracket q (m + d - n)) ∧
  (∀ m n, (f₂ m * g₂ n + g₂ m * f₂ n) * qBracket q (m - n) =
    f₂ m * g₂ (m + n) * qBracket q (m + d - n))

private theorem w22ShiftedOp_pair_L (q : K) (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) (a b : K) (m' n' : ℤ) :
    w22Bracket K q (a • w22L (m' + d) + b • w22W (m' + d))
        (w22ShiftedOp K d f₁ g₁ f₂ g₂ (w22L n')) =
      w22ShiftedOp K d f₁ g₁ f₂ g₂
        (w22Bracket K q (a • w22L (m' + d) + b • w22W (m' + d)) (w22L n')) ↔
      a * f₁ (n' + d) * qBracket q ((m' + d) - (n' + d)) =
        (a * f₁ ((m' + d) + (n' + d)) + b * f₂ ((m' + d) + (n' + d))) *
          qBracket q ((m' + d) + d - (n' + d)) ∧
      (a * g₁ (n' + d) + b * f₁ (n' + d)) * qBracket q ((m' + d) - (n' + d)) =
        (a * g₁ ((m' + d) + (n' + d)) + b * g₂ ((m' + d) + (n' + d))) *
          qBracket q ((m' + d) + d - (n' + d)) := by
  rw [w22ShiftedOp_L, w22Bracket_linearComb]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, w22Bracket_L_L,
    w22Bracket_W_L, w22ShiftedOp_L, w22ShiftedOp_W, smul_add, smul_smul]
  rw [show (m' + d + n') + d = (m' + d) + (n' + d) by omega,
    show m' + d - n' = (m' + d) + d - (n' + d) by omega,
    add_add_add_comm (_ • w22L _) (_ • w22W _) (_ • w22L _) (_ • w22W _), ← add_smul, ← add_smul,
    w22_smul_L_add_smul_W_eq_iff]
  exact and_congr (by ring_nf) (by ring_nf)

private theorem w22ShiftedOp_pair_W (q : K) (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) (a b : K) (m' n' : ℤ) :
    w22Bracket K q (a • w22L (m' + d) + b • w22W (m' + d))
        (w22ShiftedOp K d f₁ g₁ f₂ g₂ (w22W n')) =
      w22ShiftedOp K d f₁ g₁ f₂ g₂
        (w22Bracket K q (a • w22L (m' + d) + b • w22W (m' + d)) (w22W n')) ↔
      a * f₂ (n' + d) * qBracket q ((m' + d) - (n' + d)) =
        a * f₂ ((m' + d) + (n' + d)) * qBracket q ((m' + d) + d - (n' + d)) ∧
      (a * g₂ (n' + d) + b * f₂ (n' + d)) * qBracket q ((m' + d) - (n' + d)) =
        a * g₂ ((m' + d) + (n' + d)) * qBracket q ((m' + d) + d - (n' + d)) := by
  rw [w22ShiftedOp_W, w22Bracket_linearComb]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, w22Bracket_L_W,
    w22Bracket_W_W, smul_zero, add_zero, w22ShiftedOp_W, smul_add, smul_smul]
  rw [show (m' + d + n') + d = (m' + d) + (n' + d) by omega,
    show m' + d - n' = (m' + d) + d - (n' + d) by omega, w22_smul_L_add_smul_W_eq_iff]
  exact and_congr (by ring_nf) (by ring_nf)

/-- A homogeneous degree-$d$ operator `w22ShiftedOp K d f₁ g₁ f₂ g₂` is an averaging operator on
$\mathcal{W}^q$ if and only if it commutes with `w22Twist K q` and satisfies
`W22ShiftedScalarEqs q d f₁ g₁ f₂ g₂`. -/
theorem isAveragingOp_w22ShiftedOp_iff_scalarEqs (q : K) (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      (w22Twist K q).comp (w22ShiftedOp K d f₁ g₁ f₂ g₂) =
          (w22ShiftedOp K d f₁ g₁ f₂ g₂).comp (w22Twist K q) ∧
        W22ShiftedScalarEqs q d f₁ g₁ f₂ g₂ := by
  rw [HomBracket.isAveragingOp_iff_of_isSkewSymmetric]
  refine and_congr_right' ?_
  let P := w22ShiftedOp K d f₁ g₁ f₂ g₂
  let B := w22Bracket K q
  rw [show (∀ x y : W22Space K, B (P x) (P y) = P (B (P x) y)) ↔
      B.compl₁₂ P P = (B.comp P).compr₂ P from
    ⟨fun h ↦ LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h x y,
      fun h x y ↦ LinearMap.congr_fun (LinearMap.congr_fun h x) y⟩]
  constructor
  · intro heq
    have ev (u v : W22Space K) : B (P u) (P v) = P (B (P u) v) :=
      LinearMap.congr_fun (LinearMap.congr_fun heq u) v
    have hLL (m n : ℤ) := (w22ShiftedOp_pair_L q d f₁ g₁ f₂ g₂ (f₁ (m - d + d))
      (g₁ (m - d + d)) (m - d) (n - d)).mp (by
        simpa only [P, B, w22ShiftedOp_L] using ev (w22L (m - d)) (w22L (n - d)))
    have hLW (m n : ℤ) := (w22ShiftedOp_pair_W q d f₁ g₁ f₂ g₂ (f₁ (m - d + d))
      (g₁ (m - d + d)) (m - d) (n - d)).mp (by
        simpa only [P, B, w22ShiftedOp_L] using ev (w22L (m - d)) (w22W (n - d)))
    have hWL (m n : ℤ) := (w22ShiftedOp_pair_L q d f₁ g₁ f₂ g₂ (f₂ (m - d + d))
      (g₂ (m - d + d)) (m - d) (n - d)).mp (by
        simpa only [P, B, w22ShiftedOp_W] using ev (w22W (m - d)) (w22L (n - d)))
    have hWW (m n : ℤ) := (w22ShiftedOp_pair_W q d f₁ g₁ f₂ g₂ (f₂ (m - d + d))
      (g₂ (m - d + d)) (m - d) (n - d)).mp (by
        simpa only [P, B, w22ShiftedOp_W] using ev (w22W (m - d)) (w22W (n - d)))
    exact ⟨fun m n ↦ by simpa only [sub_add_cancel] using (hLL m n).1,
      fun m n ↦ by simpa only [sub_add_cancel] using (hLL m n).2,
      fun m n ↦ by simpa only [sub_add_cancel] using (hLW m n).1,
      fun m n ↦ by simpa only [sub_add_cancel] using (hLW m n).2,
      fun m n ↦ by simpa only [sub_add_cancel] using (hWL m n).1,
      fun m n ↦ by simpa only [sub_add_cancel] using (hWL m n).2,
      fun m n ↦ by simpa only [sub_add_cancel] using (hWW m n).1,
      fun m n ↦ by simpa only [sub_add_cancel] using (hWW m n).2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine w22_ext_L_W₂ (fun m' n' ↦ ?_) (fun m' n' ↦ ?_) (fun m' n' ↦ ?_) (fun m' n' ↦ ?_)
    · simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, P, B,
        w22ShiftedOp_L] using (w22ShiftedOp_pair_L q d f₁ g₁ f₂ g₂
          (f₁ (m' + d)) (g₁ (m' + d)) m' n').mpr ⟨h1 _ _, h2 _ _⟩
    · simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, P, B,
        w22ShiftedOp_L] using (w22ShiftedOp_pair_W q d f₁ g₁ f₂ g₂
          (f₁ (m' + d)) (g₁ (m' + d)) m' n').mpr ⟨h3 _ _, h4 _ _⟩
    · simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, P, B,
        w22ShiftedOp_W] using (w22ShiftedOp_pair_L q d f₁ g₁ f₂ g₂
          (f₂ (m' + d)) (g₂ (m' + d)) m' n').mpr ⟨h5 _ _, h6 _ _⟩
    · simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearMap.comp_apply, P, B,
        w22ShiftedOp_W] using (w22ShiftedOp_pair_W q d f₁ g₁ f₂ g₂
          (f₂ (m' + d)) (g₂ (m' + d)) m' n').mpr ⟨h7 _ _, h8 _ _⟩

private theorem w22Twist_one_comm_w22ShiftedOp (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) :
    (w22Twist K 1).comp (w22ShiftedOp K d f₁ g₁ f₂ g₂) =
      (w22ShiftedOp K d f₁ g₁ f₂ g₂).comp (w22Twist K 1) := by
  refine w22_ext_L_W (fun m ↦ ?_) (fun m ↦ ?_) <;> simp [map_add, map_smul, smul_smul, mul_comm]

/-- Every degree-$0$ operator `w22DegZeroOp K f₁ g₁ f₂ g₂` commutes with `w22Twist K q`. -/
theorem w22Twist_comm_w22DegZeroOp (q : K) (f₁ g₁ f₂ g₂ : ℤ → K) :
    (w22Twist K q).comp (w22DegZeroOp K f₁ g₁ f₂ g₂) =
      (w22DegZeroOp K f₁ g₁ f₂ g₂).comp (w22Twist K q) := by
  refine w22_ext_L_W (fun m ↦ ?_) (fun m ↦ ?_) <;> simp [map_add, map_smul, smul_smul, mul_comm]

/-- Every quadruple $(\nu_1, \nu_2, \nu_3, \nu_4) \in K^4$ arises as
$(f_1(0), f_2(0), g_1(0), g_2(0))$ for a degree-$0$ averaging operator on $\mathcal{W}^q$. -/
theorem exists_w22DegZeroOp_values_at_zero (q ν₁ ν₂ ν₃ ν₄ : K) :
    ∃ f₁ g₁ f₂ g₂ : ℤ → K,
      HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22DegZeroOp K f₁ g₁ f₂ g₂) ∧
        f₁ 0 = ν₁ ∧ f₂ 0 = ν₂ ∧ g₁ 0 = ν₃ ∧ g₂ 0 = ν₄ := by
  let f₁ : ℤ → K := fun m ↦ if m = 0 then ν₁ else 0
  let g₁ : ℤ → K := fun m ↦ if m = 0 then ν₃ else 0
  let f₂ : ℤ → K := fun m ↦ if m = 0 then ν₂ else 0
  let g₂ : ℤ → K := fun m ↦ if m = 0 then ν₄ else 0
  refine ⟨f₁, g₁, f₂, g₂, ?_, by simp [f₁], by simp [f₂], by simp [g₁], by simp [g₂]⟩
  have hcomm := w22Twist_comm_w22DegZeroOp q f₁ g₁ f₂ g₂
  rw [w22DegZeroOp_def] at hcomm ⊢
  rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs, and_iff_right hcomm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n <;>
    (by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [f₁, g₁, f₂, g₂, hm, hn])

/-! ### Equivalence at $(q, d) \in \{-1\} \times 2\mathbb{Z}$ and vanishing for odd $d$ -/

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
  rw [← zpow_add₀ (neg_ne_zero.mpr one_ne_zero), ← two_mul, zpow_mul, zpow_two]; simp

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : K) ^ (-k) = (-1 : K) ^ k :=
  (zpow_neg (-1 : K) k).trans (inv_eq_of_mul_eq_one_right (neg_one_zpow_mul_self k))

private lemma neg_one_zpow_even_shift (n : ℤ) {d : ℤ} (hd : Even d) :
    (-1 : K) ^ (n + d) = (-1 : K) ^ n := by
  rcases hd with ⟨t, rfl⟩
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
    neg_one_zpow_mul_self t, mul_one]

/-- When $d$ is even, `w22ShiftedOp K d f₁ g₁ f₂ g₂` is an averaging operator on $\mathcal{W}^{-1}$
if and only if it is an averaging operator on $\mathcal{W}^1$. -/
theorem isAveragingOp_w22ShiftedOp_neg_one_even_iff {d : ℤ} (hd : Even d) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K (-1)) (w22Twist K (-1))
        (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      HomBracket.IsAveragingOp (w22Bracket K 1) (w22Twist K 1) (w22ShiftedOp K d f₁ g₁ f₂ g₂) := by
  rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs, isAveragingOp_w22ShiftedOp_iff_scalarEqs]
  have hcomm : (w22Twist K (-1)).comp (w22ShiftedOp K d f₁ g₁ f₂ g₂) =
      (w22ShiftedOp K d f₁ g₁ f₂ g₂).comp (w22Twist K (-1)) := by
    have hcoeff (m : ℤ) :
        (-1 : K) ^ (m + d) + (-1 : K) ^ (-(m + d)) = (-1 : K) ^ m + (-1 : K) ^ (-m) := by
      rw [neg_one_zpow_even_shift m hd, show -(m + d) = -m + -d by omega,
        neg_one_zpow_even_shift (-m) hd.neg]
    refine w22_ext_L_W (fun m ↦ ?_) (fun m ↦ ?_) <;>
      simp only [LinearMap.comp_apply, w22ShiftedOp_L, w22ShiftedOp_W, w22Twist_L, w22Twist_W,
        map_add, map_smul, smul_add, smul_smul, hcoeff m, mul_comm]
  rw [and_iff_right hcomm, and_iff_right (w22Twist_one_comm_w22ShiftedOp d f₁ g₁ f₂ g₂)]
  rcases hd with ⟨t, rfl⟩
  have hs (A B : K) (m n : ℤ) :
      A * qBracket (-1 : K) (m - n) = B * qBracket (-1 : K) (m + (t + t) - n) ↔
        A * qBracket (1 : K) (m - n) = B * qBracket (1 : K) (m + (t + t) - n) := by
    have hs0 : qBracket (-1 : K) (m - n) = (-1 : K) ^ (m - n - 1) * qBracket (1 : K) (m - n) := by
      simp
    have hst : qBracket (-1 : K) (m + (t + t) - n) =
        (-1 : K) ^ (m - n - 1) * qBracket (1 : K) (m + (t + t) - n) := by
      rw [show m + (t + t) - n = (m - n) + 2 * t by omega, qBracket_neg_one_shift]
    have hne : (-1 : K) ^ (m - n - 1) ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [hs0, hst]
    exact ⟨fun h ↦ mul_left_cancel₀ hne (by linear_combination h),
      fun h ↦ by linear_combination (-1 : K) ^ (m - n - 1) * h⟩
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨fun m n ↦ (hs _ _ m n).mp (h1 m n),
      fun m n ↦ (hs _ _ m n).mp (h2 m n), fun m n ↦ (hs _ _ m n).mp (h3 m n),
      fun m n ↦ (hs _ _ m n).mp (h4 m n), fun m n ↦ (hs _ _ m n).mp (h5 m n),
      fun m n ↦ (hs _ _ m n).mp (h6 m n), fun m n ↦ (hs _ _ m n).mp (h7 m n),
      fun m n ↦ (hs _ _ m n).mp (h8 m n)⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨fun m n ↦ (hs _ _ m n).mpr (h1 m n),
      fun m n ↦ (hs _ _ m n).mpr (h2 m n), fun m n ↦ (hs _ _ m n).mpr (h3 m n),
      fun m n ↦ (hs _ _ m n).mpr (h4 m n), fun m n ↦ (hs _ _ m n).mpr (h5 m n),
      fun m n ↦ (hs _ _ m n).mpr (h6 m n), fun m n ↦ (hs _ _ m n).mpr (h7 m n),
      fun m n ↦ (hs _ _ m n).mpr (h8 m n)⟩⟩

/-- Over a field of characteristic zero, when $d$ is odd, `w22ShiftedOp K d f₁ g₁ f₂ g₂` is an
averaging operator on $\mathcal{W}^{-1}$ if and only if it is the zero operator. -/
theorem isAveragingOp_w22ShiftedOp_neg_one_odd_iff [CharZero K] {d : ℤ} (hd : Odd d)
    (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K (-1)) (w22Twist K (-1))
        (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔ w22ShiftedOp K d f₁ g₁ f₂ g₂ = 0 := by
  refine ⟨fun hP ↦ (w22ShiftedOp_eq_zero_iff d f₁ g₁ f₂ g₂).mpr fun m ↦ ?_,
    fun h0 ↦ h0 ▸ HomBracket.isAveragingOp_zero _ _⟩
  rcases hd with ⟨t, rfl⟩
  have hanti : ((-1 : K) ^ m + (-1 : K) ^ (-m)) -
      ((-1 : K) ^ (m - (2 * t + 1)) + (-1 : K) ^ (-(m - (2 * t + 1)))) ≠ 0 := by
    rw [neg_one_zpow_neg m, neg_one_zpow_neg (m - (2 * t + 1))]
    have hstep : (-1 : K) ^ (m - (2 * t + 1)) = -((-1 : K) ^ m) := by
      rw [show m - (2 * t + 1) = (m + 1) + (-t + -t + -2) by omega,
        neg_one_zpow_even_shift (m + 1) ⟨-t - 1, by omega⟩,
        zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one]; ring
    rw [hstep, show ((-1 : K) ^ m + (-1 : K) ^ m) - (-(-1 : K) ^ m + -(-1 : K) ^ m) =
        (4 : K) * (-1 : K) ^ m by ring]
    exact mul_ne_zero (by norm_num) (zpow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
  have hL := hP.comm_twist_apply (w22L (m - (2 * t + 1)))
  have hW := hP.comm_twist_apply (w22W (m - (2 * t + 1)))
  simp only [w22ShiftedOp_L, w22ShiftedOp_W, w22Twist_L, w22Twist_W, sub_add_cancel, map_add,
    map_smul, smul_add, smul_smul, w22_smul_L_add_smul_W_eq_iff] at hL hW
  exact ⟨(mul_eq_zero.mp (by linear_combination hL.1 : f₁ m * _ = 0)).resolve_right hanti,
    (mul_eq_zero.mp (by linear_combination hL.2 : g₁ m * _ = 0)).resolve_right hanti,
    (mul_eq_zero.mp (by linear_combination hW.1 : f₂ m * _ = 0)).resolve_right hanti,
    (mul_eq_zero.mp (by linear_combination hW.2 : g₂ m * _ = 0)).resolve_right hanti⟩

/-! ### Complete classification for nonzero degree $d \neq 0$ -/

private theorem isAveragingOp_w22ShiftedOp_one_of_ne_zero_iff [CharZero K] {d : ℤ} (hd : d ≠ 0)
    (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K 1) (w22Twist K 1) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      (∀ m : ℤ, f₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) ∨
        (∀ m : ℤ, m ≠ -d → f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) := by
  rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs,
    and_iff_right (w22Twist_one_comm_w22ShiftedOp d f₁ g₁ f₂ g₂)]
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  have sq_zero {a c : K} (h : 0 = a * a * c) (hc : c ≠ 0) : a = 0 :=
    mul_self_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hc)
  have mul3_mid {a b c : K} (h : a * b * c = 0) (hb : b ≠ 0) (hc : c ≠ 0) : a = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc)).resolve_right hb
  constructor
  · rintro ⟨hllL, hllW, -, hlwW, -, hwlW, hwwL, -⟩
    have hf₂0 : f₂ 0 = 0 := by
      have h := hwwL 0 0; simp only [sub_zero, add_zero, zero_add, qBracket_one_param,
        Int.cast_zero, mul_zero] at h; exact sq_zero h hdK
    have hf₂_ne : ∀ m : ℤ, m ≠ -d → f₂ m = 0 := fun m hm ↦ by
      have h := hwwL m 0; simp only [sub_zero, add_zero, hf₂0, mul_zero, zero_mul,
        qBracket_one_param] at h; exact sq_zero h (Int.cast_ne_zero.mpr (by omega))
    have hf₁0 : f₁ 0 = 0 := by
      have h := hllL 0 0; simp only [sub_zero, add_zero, zero_add, hf₂0, mul_zero,
        qBracket_one_param, Int.cast_zero] at h; exact sq_zero h hdK
    have hf₁_ne : ∀ m : ℤ, m ≠ -d → f₁ m = 0 := fun m hm ↦ by
      have h := hllL m 0; simp only [sub_zero, add_zero, hf₁0, hf₂_ne m hm, mul_zero, zero_mul,
        qBracket_one_param] at h; exact sq_zero h (Int.cast_ne_zero.mpr (by omega))
    have hg₂_ne : ∀ m : ℤ, m ≠ -d → g₂ m = 0 := fun m hm ↦ by
      have h := hwlW m 0; simp only [sub_zero, add_zero, hf₂_ne m hm, hf₁0, zero_mul, mul_zero,
        zero_add, qBracket_one_param] at h; exact sq_zero h (Int.cast_ne_zero.mpr (by omega))
    by_cases hall : f₁ (-d) = 0 ∧ f₂ (-d) = 0 ∧ g₂ (-d) = 0
    · exact Or.inl fun m ↦ if hm : m = -d then hm ▸ hall
        else ⟨hf₁_ne m hm, hf₂_ne m hm, hg₂_ne m hm⟩
    · right; intro k hk
      have hkd : ((k - (-d) : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      have hg₁k : g₁ k = 0 := by
        by_cases hf₂d : f₂ (-d) ≠ 0
        · have h := hlwW k (-d); simp only [hf₁_ne k hk, zero_mul, zero_add,
            qBracket_one_param] at h; exact mul3_mid h hf₂d hkd
        · push Not at hf₂d
          by_cases hf₁d : f₁ (-d) ≠ 0
          · by_cases hk0 : k = 0
            · subst hk0; have h := hllW (-d) 0
              simp only [hf₁_ne 0 (by omega), mul_zero, add_zero, sub_zero, neg_add_cancel,
                qBracket_one_param, Int.cast_zero] at h
              exact mul3_mid (by linear_combination h : g₁ 0 * f₁ (-d) * ((-d : ℤ) : K) = 0)
                hf₁d (Int.cast_ne_zero.mpr (by omega))
            · have h := hllW k (-d)
              simp only [hf₁_ne k hk, hg₂_ne (k + -d) (by omega), zero_mul, mul_zero, zero_add,
                add_zero, qBracket_one_param] at h
              exact mul3_mid h hf₁d hkd
          · push Not at hf₁d
            have hg₂d : g₂ (-d) ≠ 0 := fun hg₂d ↦ hall ⟨hf₁d, hf₂d, hg₂d⟩
            have hf₁_all : ∀ x : ℤ, f₁ x = 0 := fun x ↦
              if hx : x = -d then hx ▸ hf₁d else hf₁_ne x hx
            have h := hllW k (-d - k)
            simp only [hf₁_all, zero_mul, mul_zero, add_zero, zero_add,
              show k + (-d - k) = -d by omega, qBracket_one_param] at h
            exact mul3_mid h.symm hg₂d (Int.cast_ne_zero.mpr (by omega))
      exact ⟨hf₁_ne k hk, hg₁k, hf₂_ne k hk, hg₂_ne k hk⟩
  · rintro (h1 | h2)
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n <;>
        simp [(h1 m).1, (h1 m).2.1, (h1 m).2.2, (h1 n).1, (h1 n).2.1, (h1 n).2.2,
          (h1 (m + n)).1, (h1 (m + n)).2.1, (h1 (m + n)).2.2]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n
      all_goals
        by_cases hmd : m = -d
        · subst hmd
          by_cases hn0 : n = 0
          · subst hn0; obtain ⟨hf₁0, hg₁0, hf₂0, hg₂0⟩ := h2 0 (by omega)
            simp [hf₁0, hg₁0, hf₂0, hg₂0]
          · obtain ⟨hf₁s, hg₁s, hf₂s, hg₂s⟩ := h2 (-d + n) (by omega)
            by_cases hnd : n = -d
            · subst hnd; simp [hf₁s, hg₁s, hf₂s, hg₂s]
            · obtain ⟨hf₁n, hg₁n, hf₂n, hg₂n⟩ := h2 n hnd
              simp [hf₁n, hg₁n, hf₂n, hg₂n, hf₁s, hg₁s, hf₂s, hg₂s]
        · obtain ⟨hf₁m, hg₁m, hf₂m, hg₂m⟩ := h2 m hmd; simp [hf₁m, hg₁m, hf₂m, hg₂m]

/-- Complete classification of homogeneous averaging operators `w22ShiftedOp K d f₁ g₁ f₂ g₂` of
nonzero degree $d \neq 0$ for $(q, d) \in \{1\} \times (\mathbb{Z} \setminus \{0\}) \cup
\{-1\} \times (2\mathbb{Z} \setminus \{0\})$ over a field $K$ of characteristic zero. -/
theorem isAveragingOp_w22ShiftedOp_of_ne_zero_iff [CharZero K] {q : K} {d : ℤ}
    (hq : (q = 1 ∧ d ≠ 0) ∨ (q = -1 ∧ Even d ∧ d ≠ 0)) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      (∀ m : ℤ, f₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) ∨
        (∀ m : ℤ, m ≠ -d → f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) := by
  rcases hq with ⟨rfl, hd⟩ | ⟨rfl, hdev, hd⟩
  · exact isAveragingOp_w22ShiftedOp_one_of_ne_zero_iff hd f₁ g₁ f₂ g₂
  · exact (isAveragingOp_w22ShiftedOp_neg_one_even_iff hdev f₁ g₁ f₂ g₂).trans
      (isAveragingOp_w22ShiftedOp_one_of_ne_zero_iff hd f₁ g₁ f₂ g₂)


end Operators

end QDeformedWitt

end Papers.arxiv_2304_00662
