module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_06265.ObserverAnalysis

import PaperLib.Analysis.ODE.OperatorRiccati
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Differential Riccati Equation Global Existence, Uniqueness, and Positivity

Lean 4 formalization of the two-sided spectral matrix predicate, the Differential Riccati
Equation (DRE) `\eqref{eq:DRE_CF}` solution predicate, quadratic-form differentiation along DRE
solutions, and global existence, uniqueness, symmetry, and positive semidefiniteness on
$[0, \infty)$ via the Lawson–Lim operator Riccati theorem in Nicola Mimmo and Matteo Zanzi,
*High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`).

## Main declarations

- **Spectral predicates and DRE solution predicate**:
  `Papers.«arxiv-2302.06265».IsMatBound`, `Papers.«arxiv-2302.06265».IsRiccatiSolOn`,
  `Papers.«arxiv-2302.06265».dot_self_apply_le_of_isMatBound`,
  `Papers.«arxiv-2302.06265».hasDerivWithinAt_dotProduct_mulVec`,
  `Papers.«arxiv-2302.06265».dot_riccatiRhs_mulVec`,
  `Papers.«arxiv-2302.06265».hasDerivWithinAt_riccati_quadForm`.
- **Global existence, uniqueness, symmetry, and positive semidefiniteness**:
  `Papers.«arxiv-2302.06265».isSymm_nonneg_of_isRiccatiSolOn`,
  `Papers.«arxiv-2302.06265».eqOn_Ici_of_isRiccatiSolOn`,
  `Papers.«arxiv-2302.06265».exists_isRiccatiSolOn_Ici`.

## Source correspondence

- Section 2 (`\label{eq:DRE_CF}`, lines 282–297): `IsRiccatiSolOn`,
  `isSymm_nonneg_of_isRiccatiSolOn`, `eqOn_Ici_of_isRiccatiSolOn`,
  `exists_isRiccatiSolOn_Ici`.
- Appendix A.1 (`\label{sec:ProofOfTheorem1}`, lines 1243–1246): `IsMatBound`,
  `dot_self_apply_le_of_isMatBound`, `hasDerivWithinAt_dotProduct_mulVec`,
  `hasDerivWithinAt_riccati_quadForm`.

## Formalization Notes

- None in the mathematical statements formalized in this module; see
  `Papers/arxiv-2302.06265/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix InnerProductSpace

/-! ### Spectral quadratic-form predicates and calculus identities -/

/-- Two-sided quadratic-form spectral bound $c_{\min} \|v\|_2^2 \le v^\top M v \le
c_{\max} \|v\|_2^2$ for a real symmetric matrix $M$. -/
def IsMatBound {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (cMin cMax : ℝ) : Prop :=
  M.IsSymm ∧
    ∀ v : ι → ℝ, cMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ cMax * (v ⬝ᵥ v)

theorem isMatBound_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (cMin cMax : ℝ) :
    IsMatBound M cMin cMax =
      (M.IsSymm ∧
        ∀ v : ι → ℝ, cMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ cMax * (v ⬝ᵥ v)) := by
  unfold IsMatBound; rfl

@[simp, grind =]
theorem isMatBound_iff {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (cMin cMax : ℝ) :
    IsMatBound M cMin cMax ↔
      (M.IsSymm ∧
        ∀ v : ι → ℝ, cMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) ∧ v ⬝ᵥ (M *ᵥ v) ≤ cMax * (v ⬝ᵥ v)) :=
  Iff.rfl

/-- Solution predicate for the continuous-time Differential Riccati Equation `\eqref{eq:DRE_CF}`
on a set $s \subseteq \mathbb{R}$. -/
def IsRiccatiSolOn (yg : ℝ → Fin 3 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ)
    (S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt (fun τ i j => S τ i j)
    (fun i j => riccatiRhs (yg t) lam Q (Rinv t) (xHat t) (S t) i j) s t

theorem isRiccatiSolOn_def (yg : ℝ → Fin 3 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ)
    (S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ) (s : Set ℝ) :
    IsRiccatiSolOn yg lam Q Rinv xHat S s =
      (∀ t ∈ s, HasDerivWithinAt (fun τ i j => S τ i j)
        (fun i j => riccatiRhs (yg t) lam Q (Rinv t) (xHat t) (S t) i j) s t) := by
  unfold IsRiccatiSolOn; rfl

@[simp, grind =]
theorem isRiccatiSolOn_iff (yg : ℝ → Fin 3 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ)
    (S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ) (s : Set ℝ) :
    IsRiccatiSolOn yg lam Q Rinv xHat S s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun τ i j => S τ i j)
        (fun i j => riccatiRhs (yg t) lam Q (Rinv t) (xHat t) (S t) i j) s t :=
  Iff.rfl

theorem IsRiccatiSolOn.mono {yg : ℝ → Fin 3 → ℝ} {lam : ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ} {s₁ s₂ : Set ℝ}
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S s₂) (hsub : s₁ ⊆ s₂) :
    IsRiccatiSolOn yg lam Q Rinv xHat S s₁ :=
  fun t ht => (hS t (hsub ht)).mono hsub

private lemma dot_self_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma symm_dotProduct_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]

private lemma two_mul_dot_le_add_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hnn : 0 ≤ (u - v) ⬝ᵥ (u - v) := dot_self_nonneg (u - v)
  have hid : (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u + v ⬝ᵥ v - 2 * (u ⬝ᵥ v) := by
    simp only [dotProduct, Pi.sub_apply]
    have hsum : ∑ i : ι, (u i - v i) * (u i - v i) =
        ∑ i : ι, (u i * u i + v i * v i - 2 * (u i * v i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

private lemma two_mul_dot_le_weighted {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (u v : ι → ℝ) :
    2 * (u ⬝ᵥ v) ≤ c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) := by
  have hnn : 0 ≤ (c • u - v) ⬝ᵥ (c • u - v) := dot_self_nonneg (c • u - v)
  have hid : (c • u - v) ⬝ᵥ (c • u - v) =
      c * (c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) - 2 * (u ⬝ᵥ v)) := by
    calc (c • u - v) ⬝ᵥ (c • u - v)
        = ∑ i : ι, (c * u i - v i) * (c * u i - v i) := rfl
      _ = ∑ i : ι, c * (c * (u i * u i) + (1 / c) * (v i * v i) - 2 * (u i * v i)) :=
          Finset.sum_congr rfl fun i _ => by field_simp [hc.ne']; ring
      _ = c * ∑ i : ι, (c * (u i * u i) + (1 / c) * (v i * v i) - 2 * (u i * v i)) :=
          (Finset.mul_sum _ _ _).symm
      _ = c * (c * (u ⬝ᵥ u) + (1 / c) * (v ⬝ᵥ v) - 2 * (u ⬝ᵥ v)) := by
          simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hid] at hnn
  have hpos := nonneg_of_mul_nonneg_right hnn hc
  linarith

private lemma dot_sq_le_dot_mul_dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  by_cases hu : u ⬝ᵥ u = 0
  · have hu0 : u = 0 := funext fun i => by
      have hle : u i ^ 2 ≤ u ⬝ᵥ u := by
        simpa [dotProduct, sq] using
          Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq hu) (sq_nonneg _))
    simp [hu0]
  · have hupos : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dot_self_nonneg u) (Ne.symm hu)
    let t : ℝ := (u ⬝ᵥ v) / (u ⬝ᵥ u)
    have hnn : 0 ≤ (v - t • u) ⬝ᵥ (v - t • u) := dot_self_nonneg (v - t • u)
    have hid : (v - t • u) ⬝ᵥ (v - t • u) =
        v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : ι, (v i - t * u i) * (v i - t * u i)
          = ∑ i : ι, (v i * v i - 2 * t * (u i * v i) + t ^ 2 * (u i * u i)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i : ι, v i * v i) - 2 * t * (∑ i : ι, u i * v i) +
              t ^ 2 * (∑ i : ι, u i * u i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hid] at hnn
    have hmul : 0 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u)) :=
      mul_nonneg hupos.le hnn
    have hsimp : (u ⬝ᵥ u) * (v ⬝ᵥ v - 2 * t * (u ⬝ᵥ v) + t ^ 2 * (u ⬝ᵥ u)) =
        (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
      dsimp [t]
      field_simp [hupos.ne']
      ring
    linarith

/-- If $M$ is symmetric and $0 \preceq M \preceq m_{\max} I$, then
$\|M u\|_2^2 \le m_{\max} (u^\top M u)$ for every vector $u$. -/
theorem dot_self_apply_le_of_isMatBound {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} {mMax : ℝ}
    (hMsym : M.IsSymm) (hMnonneg : ∀ u : ι → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u))
    (hMle : ∀ u : ι → ℝ, u ⬝ᵥ (M *ᵥ u) ≤ mMax * (u ⬝ᵥ u)) (u : ι → ℝ) :
    (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ mMax * (u ⬝ᵥ (M *ᵥ u)) := by
  let w : ι → ℝ := M *ᵥ u
  have hsym_uw : u ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ w := symm_dotProduct_mulVec hMsym u w
  by_cases hm : mMax = 0
  · subst hm
    have hwMw : w ⬝ᵥ (M *ᵥ w) = 0 :=
      le_antisymm (by simpa using hMle w) (hMnonneg w)
    have hnn : 0 ≤ (u - w) ⬝ᵥ (M *ᵥ (u - w)) := hMnonneg (u - w)
    have hexp : (u - w) ⬝ᵥ (M *ᵥ (u - w)) =
        u ⬝ᵥ w - 2 * (w ⬝ᵥ w) + w ⬝ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_uw]
      ring
    rw [hexp, hwMw] at hnn
    by_contra! hpos
    have hw_pos : 0 < w ⬝ᵥ w := by linarith [hpos]
    set t : ℝ := (u ⬝ᵥ w + 1) / (2 * (w ⬝ᵥ w))
    have hnn2 : 0 ≤ (u - t • w) ⬝ᵥ (M *ᵥ (u - t • w)) := hMnonneg (u - t • w)
    have hexp2 : (u - t • w) ⬝ᵥ (M *ᵥ (u - t • w)) =
        u ⬝ᵥ w - 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
        dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hsym_uw, smul_eq_mul]
      ring
    rw [hexp2, hwMw] at hnn2
    have hval : 2 * t * (w ⬝ᵥ w) = u ⬝ᵥ w + 1 := by
      dsimp [t]
      have hne : w ⬝ᵥ w ≠ 0 := hw_pos.ne'
      calc 2 * ((u ⬝ᵥ w + 1) / (2 * (w ⬝ᵥ w))) * (w ⬝ᵥ w)
          = ((u ⬝ᵥ w + 1) * (2 * (w ⬝ᵥ w))) / (2 * (w ⬝ᵥ w)) := by ring
        _ = u ⬝ᵥ w + 1 := mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hne)
    linarith
  · have hm_nonneg : 0 ≤ mMax := by
      have hpos_v : 0 < (fun _ : ι => (1 : ℝ)) ⬝ᵥ (fun _ : ι => (1 : ℝ)) := by
        simp [dotProduct, Fintype.card_pos]
      have h1 := hMnonneg (fun _ => 1)
      have h2 := hMle (fun _ => 1)
      nlinarith
    have hm_pos : 0 < mMax := lt_of_le_of_ne hm_nonneg (Ne.symm hm)
    have hnn : 0 ≤ (w - mMax • u) ⬝ᵥ (M *ᵥ (w - mMax • u)) := hMnonneg (w - mMax • u)
    have hexp : (w - mMax • u) ⬝ᵥ (M *ᵥ (w - mMax • u)) =
        w ⬝ᵥ (M *ᵥ w) - 2 * mMax * (w ⬝ᵥ w) + mMax ^ 2 * (u ⬝ᵥ w) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
        dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, hsym_uw, smul_eq_mul]
      ring
    have hwMw_le : w ⬝ᵥ (M *ᵥ w) ≤ mMax * (w ⬝ᵥ w) := hMle w
    have hmul : 0 ≤ mMax * (mMax * (u ⬝ᵥ w) - w ⬝ᵥ w) := by linarith [hnn, hexp, hwMw_le]
    have hres := nonneg_of_mul_nonneg_right hmul hm_pos
    linarith

/-- Product rule for the quadratic form $\tau \mapsto z(\tau)^\top S(\tau) z(\tau)$ when $S(t)$
is symmetric. -/
theorem hasDerivWithinAt_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {z : ℝ → ι → ℝ} {z' : ι → ℝ}
    {s : Set ℝ} {t : ℝ}
    (hS : HasDerivWithinAt (fun τ i j => S τ i j) (fun i j => S' i j) s t)
    (hSsym : (S t).IsSymm)
    (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun τ => z τ ⬝ᵥ (S τ *ᵥ z τ))
      (2 * (z t ⬝ᵥ (S t *ᵥ z')) + z t ⬝ᵥ (S' *ᵥ z t)) s t := by
  let projMat (i j : ι) : (ι → ι → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i)
  let projVec (i : ι) : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hSij (i j : ι) : HasDerivWithinAt (fun τ => S τ i j) (S' i j) s t :=
    (projMat i j).hasFDerivAt.comp_hasDerivWithinAt t hS
  have hzi (i : ι) : HasDerivWithinAt (fun τ => z τ i) (z' i) s t :=
    (projVec i).hasFDerivAt.comp_hasDerivWithinAt t hz
  have hsum : HasDerivWithinAt
      (fun τ => ∑ i : ι, ∑ j : ι, z τ i * (S τ i j * z τ j))
      (∑ i : ι, ∑ j : ι,
        (z' i * (S t i j * z t j) + z t i * (S' i j * z t j + S t i j * z' j))) s t :=
    HasDerivWithinAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        (hzi i).mul ((hSij i j).mul (hzi j))
  have hfun_eq : (fun τ => z τ ⬝ᵥ (S τ *ᵥ z τ)) =
      fun τ => ∑ i : ι, ∑ j : ι, z τ i * (S τ i j * z τ j) := by
    ext τ
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hderiv_eq : (∑ i : ι, ∑ j : ι,
        (z' i * (S t i j * z t j) + z t i * (S' i j * z t j + S t i j * z' j))) =
      2 * (z t ⬝ᵥ (S t *ᵥ z')) + z t ⬝ᵥ (S' *ᵥ z t) := by
    have hswap : (∑ i : ι, ∑ j : ι, z' i * (S t i j * z t j)) = z t ⬝ᵥ (S t *ᵥ z') := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hji : S t j i = S t i j := congrFun (congrFun hSsym i) j
      rw [hji]; ring
    have hmid : (∑ i : ι, ∑ j : ι, z t i * (S' i j * z t j)) = z t ⬝ᵥ (S' *ᵥ z t) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hlast : (∑ i : ι, ∑ j : ι, z t i * (S t i j * z' j)) = z t ⬝ᵥ (S t *ᵥ z') := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hmul_in : (∑ i : ι, ∑ j : ι,
          (z' i * (S t i j * z t j) + z t i * (S' i j * z t j + S t i j * z' j))) =
        ∑ i : ι, ∑ j : ι,
          (z' i * (S t i j * z t j) + (z t i * (S' i j * z t j) + z t i * (S t i j * z' j))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hrest : (∑ i : ι, ∑ j : ι,
          (z' i * (S t i j * z t j) + (z t i * (S' i j * z t j) + z t i * (S t i j * z' j)))) =
        (∑ i : ι, ∑ j : ι, z' i * (S t i j * z t j)) +
          (∑ i : ι, ∑ j : ι, z t i * (S' i j * z t j)) +
          (∑ i : ι, ∑ j : ι, z t i * (S t i j * z' j)) := by
      simp only [Finset.sum_add_distrib]
      ring
    rw [hmul_in, hrest, hswap, hmid, hlast]
    ring
  rw [hfun_eq, ← hderiv_eq]
  exact hsum

/-- Quadratic-form evaluation $v^\top \mathcal{R}(S) v$ of the DRE right-hand side. -/
theorem dot_riccatiRhs_mulVec {yg : Fin 3 → ℝ} {lam : ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : Matrix (Fin 4) (Fin 4) ℝ} {xHat : Fin 3 ⊕ Fin 4 → ℝ}
    {S : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ} (hSsym : S.IsSymm)
    (v : Fin 3 ⊕ Fin 4 → ℝ) :
    v ⬝ᵥ (riccatiRhs yg lam Q Rinv xHat S *ᵥ v) =
      -2 * (v ⬝ᵥ (S *ᵥ (observerJacobian yg xHat *ᵥ v))) -
        lam * ((S *ᵥ v) ⬝ᵥ
          ((observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) *ᵥ (S *ᵥ v))) +
        (observerOutputMatrix *ᵥ v) ⬝ᵥ (Rinv *ᵥ (observerOutputMatrix *ᵥ v)) := by
  let A := observerJacobian yg xHat
  let Qtilde := observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ
  let H := observerOutputMatrix
  have ht1 : v ⬝ᵥ (-(S * A) *ᵥ v) = -(v ⬝ᵥ (S *ᵥ (A *ᵥ v))) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
  have ht2 : v ⬝ᵥ ((Aᵀ * S) *ᵥ v) = v ⬝ᵥ (S *ᵥ (A *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
    exact (symm_dotProduct_mulVec hSsym v (A *ᵥ v)).symm
  have ht3 : v ⬝ᵥ ((lam • (S * Qtilde * S)) *ᵥ v) =
      lam * ((S *ᵥ v) ⬝ᵥ (Qtilde *ᵥ (S *ᵥ v))) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, symm_dotProduct_mulVec hSsym]
  have ht4 : v ⬝ᵥ ((Hᵀ * Rinv * H) *ᵥ v) = (H *ᵥ v) ⬝ᵥ (Rinv *ᵥ (H *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hq_assoc :
      S * observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ * S = S * Qtilde * S := by
    dsimp [Qtilde]; simp only [Matrix.mul_assoc]
  rw [riccatiRhs_def, hq_assoc, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_sub]
  dsimp [A, Qtilde, H] at ht1 ht2 ht3 ht4 ⊢
  rw [ht1, ht2, ht3, ht4]
  ring

/-- Time derivative of $z(t)^\top S(t) z(t)$ along a symmetric solution $S$ of
`\eqref{eq:DRE_CF}`. -/
theorem hasDerivWithinAt_riccati_quadForm {yg : ℝ → Fin 3 → ℝ} {lam : ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    {z : ℝ → Fin 3 ⊕ Fin 4 → ℝ} {z' : Fin 3 ⊕ Fin 4 → ℝ} {s : Set ℝ} {t : ℝ}
    (hS : HasDerivWithinAt (fun τ i j => S τ i j)
      (fun i j => riccatiRhs (yg t) lam Q (Rinv t) (xHat t) (S t) i j) s t)
    (hSsym : (S t).IsSymm) (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun τ => z τ ⬝ᵥ (S τ *ᵥ z τ))
      (2 * ((S t *ᵥ z t) ⬝ᵥ (z' - observerJacobian (yg t) (xHat t) *ᵥ z t)) -
        lam * ((S t *ᵥ z t) ⬝ᵥ
          ((observerNoiseMatrix (xHat t) * Q * (observerNoiseMatrix (xHat t))ᵀ) *ᵥ
            (S t *ᵥ z t))) +
        (observerOutputMatrix *ᵥ z t) ⬝ᵥ (Rinv t *ᵥ (observerOutputMatrix *ᵥ z t))) s t := by
  refine (hasDerivWithinAt_dotProduct_mulVec hS hSsym hz).congr_deriv ?_
  rw [dot_riccatiRhs_mulVec hSsym, symm_dotProduct_mulVec hSsym (z t) z',
    symm_dotProduct_mulVec hSsym (z t) (observerJacobian (yg t) (xHat t) *ᵥ z t), dotProduct_sub]
  ring

/-! ### Global existence, uniqueness, symmetry, and positive semidefiniteness -/

private abbrev StateIdx := Fin 3 ⊕ Fin 4
private abbrev StateSpace := EuclideanSpace ℝ StateIdx

private def matToOpCLM : (StateIdx → StateIdx → ℝ) →L[ℝ] (StateSpace →L[ℝ] StateSpace) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ) (Matrix.of M)
      map_add' := fun M₁ M₂ => map_add (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ))
        (Matrix.of M₁) (Matrix.of M₂)
      map_smul' := fun r M => map_smul (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ))
        r (Matrix.of M) }

private def opToMatCLM : (StateSpace →L[ℝ] StateSpace) →L[ℝ] (StateIdx → StateIdx → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ)).symm T
      map_add' := fun T₁ T₂ => map_add (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ)).symm T₁ T₂
      map_smul' := fun r T => map_smul (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ)).symm r T }

private lemma matToOpCLM_apply (M : Matrix StateIdx StateIdx ℝ) :
    matToOpCLM M = Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ) M := rfl

private lemma opToMatCLM_matToOpCLM (M : Matrix StateIdx StateIdx ℝ) :
    opToMatCLM (matToOpCLM M) = M :=
  (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ)).symm_apply_apply M

private lemma matToOpCLM_opToMatCLM (T : StateSpace →L[ℝ] StateSpace) :
    matToOpCLM (opToMatCLM T) = T :=
  (Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ)).apply_symm_apply T

private lemma isSelfAdjoint_matToOpCLM_iff (M : Matrix StateIdx StateIdx ℝ) :
    IsSelfAdjoint (matToOpCLM M) ↔ M.IsSymm := by
  rw [matToOpCLM_apply, isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint,
    Matrix.adjoint_toEuclideanCLM]
  exact ((Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ)).injective.eq_iff).trans
    (by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; rfl)

private lemma nonneg_matToOpCLM_iff (M : Matrix StateIdx StateIdx ℝ) :
    (0 : StateSpace →L[ℝ] StateSpace) ≤ matToOpCLM M ↔
      M.IsSymm ∧ ∀ v : StateIdx → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def',
    isSelfAdjoint_matToOpCLM_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h v
    have hv := h (WithLp.toLp 2 v)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, matToOpCLM_apply,
      real_inner_comm, Matrix.inner_toEuclideanCLM] at hv
    exact hv
  · intro h x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, matToOpCLM_apply,
      real_inner_comm, Matrix.inner_toEuclideanCLM]
    exact h (WithLp.ofLp x)

private lemma matToOpCLM_riccatiRhs (yg : Fin 3 → ℝ) (lam : ℝ)
    (Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ)
    (Rinv : Matrix (Fin 4) (Fin 4) ℝ) (xHat : StateIdx → ℝ)
    (S : Matrix StateIdx StateIdx ℝ) :
    matToOpCLM (riccatiRhs yg lam Q Rinv xHat S) =
      matToOpCLM (observerOutputMatrixᵀ * Rinv * observerOutputMatrix) +
        matToOpCLM (-(observerJacobian yg xHat)ᵀ) ∘L matToOpCLM S +
        matToOpCLM S ∘L (matToOpCLM (-(observerJacobian yg xHat)ᵀ)).adjoint -
        matToOpCLM S ∘L
          matToOpCLM (lam • (observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ)) ∘L
          matToOpCLM S := by
  let e := Matrix.toEuclideanCLM (n := StateIdx) (𝕜 := ℝ)
  have hAdj : (e (-(observerJacobian yg xHat)ᵀ)).adjoint = e (-(observerJacobian yg xHat)) := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_neg, Matrix.transpose_transpose]
  have hq_assoc :
      S * observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ * S =
        S * (observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ) * S := by
    simp only [Matrix.mul_assoc]
  change e (riccatiRhs yg lam Q Rinv xHat S) =
    e (observerOutputMatrixᵀ * Rinv * observerOutputMatrix) +
      e (-(observerJacobian yg xHat)ᵀ) * e S +
      e S * (e (-(observerJacobian yg xHat)ᵀ)).adjoint -
      e S * e (lam • (observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ)) * e S
  rw [hAdj, riccatiRhs_def, hq_assoc]
  simp only [map_add, map_sub, map_neg, map_mul, map_smul, smul_mul_assoc, mul_smul_comm,
    mul_neg, neg_mul]
  abel

private lemma isRiccatiSolOn_iff_operator {yg : ℝ → Fin 3 → ℝ} {lam : ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → StateIdx → ℝ}
    {S : ℝ → Matrix StateIdx StateIdx ℝ} {s : Set ℝ} :
    IsRiccatiSolOn yg lam Q Rinv xHat S s ↔
      ODE.IsOperatorRiccatiSolOn
        (fun t => matToOpCLM (-(observerJacobian (yg t) (xHat t))ᵀ))
        (fun t => matToOpCLM (observerOutputMatrixᵀ * Rinv t * observerOutputMatrix))
        (fun t => matToOpCLM
          (lam • (observerNoiseMatrix (xHat t) * Q * (observerNoiseMatrix (xHat t))ᵀ)))
        (fun t => matToOpCLM (S t)) s := by
  constructor
  · intro hS t ht
    refine (matToOpCLM.hasFDerivAt.comp_hasDerivWithinAt t (hS t ht)).congr_deriv ?_
    exact matToOpCLM_riccatiRhs (yg t) lam Q (Rinv t) (xHat t) (S t)
  · intro hY t ht
    have hd := (opToMatCLM.hasFDerivAt.comp_hasDerivWithinAt t (hY t ht)).congr_deriv
      ((congrArg opToMatCLM
          (matToOpCLM_riccatiRhs (yg t) lam Q (Rinv t) (xHat t) (S t))).symm.trans
        (opToMatCLM_matToOpCLM (riccatiRhs (yg t) lam Q (Rinv t) (xHat t) (S t))))
    have hfun : (opToMatCLM ∘ fun τ => matToOpCLM (S τ)) = fun τ i j => S τ i j :=
      funext fun τ => opToMatCLM_matToOpCLM (S τ)
    rwa [hfun] at hd

private lemma continuousOn_observerJacobian {yg : ℝ → Fin 3 → ℝ} {xHat : ℝ → StateIdx → ℝ}
    {s : Set ℝ} (hyg : ContinuousOn yg s) (hxHat : ContinuousOn xHat s) :
    ContinuousOn (fun t i j => observerJacobian (yg t) (xHat t) i j) s := by
  rw [continuousOn_pi]; intro i
  rw [continuousOn_pi]; intro j
  rcases i with i | i <;> rcases j with j | j
  · simp [continuousOn_const]
  · simp [continuousOn_const]
  · fin_cases i <;> fin_cases j <;>
      simp only [observerJacobian_apply₂₁, quatKinMat_apply, Function.comp_apply] <;>
      fun_prop
  · fin_cases i <;> fin_cases j <;>
      simp only [observerJacobian_apply₂₂, omegaQuatMat_apply, Pi.sub_apply,
        Function.comp_apply] <;>
      fun_prop

private lemma continuousOn_observerNoiseMatrix {xHat : ℝ → StateIdx → ℝ} {s : Set ℝ}
    (hxHat : ContinuousOn xHat s) :
    ContinuousOn (fun t i j => observerNoiseMatrix (xHat t) i j) s := by
  rw [continuousOn_pi]; intro i
  rw [continuousOn_pi]; intro j
  rcases i with i | i <;> rcases j with (j | j) | (j | j)
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
      observerNoiseMatrix3_def, continuousOn_const]
  · simp [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
      observerNoiseMatrix3_def, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · simp [observerNoiseMatrix_apply_inl, continuousOn_const]
  · fin_cases i <;> fin_cases j <;>
      simp only [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inl, Pi.neg_apply, quatKinMat_apply,
        Function.comp_apply] <;>
      fun_prop
  · fin_cases i <;> fin_cases j <;>
      simp only [observerNoiseMatrix_def, observerNoiseMatrix1_def, observerNoiseMatrix2_def,
        observerNoiseMatrix3_def, Matrix.add_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Sum.elim_inr, Function.comp_apply] <;>
      fun_prop

private lemma continuousOn_riccatiCoeffs {yg : ℝ → Fin 3 → ℝ} {lam : ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → StateIdx → ℝ} {s : Set ℝ}
    (hyg : ContinuousOn yg s) (hRinv : ContinuousOn Rinv s) (hxHat : ContinuousOn xHat s) :
    ContinuousOn (fun t => matToOpCLM (-(observerJacobian (yg t) (xHat t))ᵀ)) s ∧
      ContinuousOn (fun t => matToOpCLM (observerOutputMatrixᵀ * Rinv t * observerOutputMatrix)) s ∧
      ContinuousOn (fun t => matToOpCLM
        (lam • (observerNoiseMatrix (xHat t) * Q * (observerNoiseMatrix (xHat t))ᵀ))) s := by
  have hJ := continuousOn_observerJacobian hyg hxHat
  have hRinv_pi : ContinuousOn (fun t (i j : Fin 4) => Rinv t i j) s := hRinv
  have hA : ContinuousOn (fun t i j => (-(observerJacobian (yg t) (xHat t))ᵀ) i j) s := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    have hji :=
      ((continuous_apply i).comp (continuous_apply j)).comp_continuousOn hJ
    exact hji.neg
  have hR : ContinuousOn
      (fun t i j => (observerOutputMatrixᵀ * Rinv t * observerOutputMatrix) i j) s := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [Matrix.mul_apply]
    refine continuousOn_finsetSum _ fun k _ => ?_
    refine (continuousOn_finsetSum _ fun l _ => ?_).mul continuousOn_const
    have hlk := ((continuous_apply k).comp (continuous_apply l)).comp_continuousOn hRinv_pi
    exact continuousOn_const.mul hlk
  have hG := continuousOn_observerNoiseMatrix hxHat
  have hS : ContinuousOn
      (fun t i j =>
        (lam • (observerNoiseMatrix (xHat t) * Q * (observerNoiseMatrix (xHat t))ᵀ)) i j) s := by
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ => ?_)
    have hjk := ((continuous_apply k).comp (continuous_apply j)).comp_continuousOn hG
    refine (continuousOn_finsetSum _ fun l _ => ?_).mul hjk
    have hil := ((continuous_apply l).comp (continuous_apply i)).comp_continuousOn hG
    exact hil.mul continuousOn_const
  exact ⟨matToOpCLM.continuous.comp_continuousOn hA,
    matToOpCLM.continuous.comp_continuousOn hR,
    matToOpCLM.continuous.comp_continuousOn hS⟩

private lemma nonneg_obsGram_coeff {Rinv : Matrix (Fin 4) (Fin 4) ℝ}
    (hRsym : Rinv.IsSymm) (hRnonneg : ∀ w : Fin 4 → ℝ, 0 ≤ w ⬝ᵥ (Rinv *ᵥ w)) :
    (0 : StateSpace →L[ℝ] StateSpace) ≤
      matToOpCLM (observerOutputMatrixᵀ * Rinv * observerOutputMatrix) := by
  rw [nonneg_matToOpCLM_iff]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hRsym.eq, Matrix.mul_assoc]
  · have hquad : v ⬝ᵥ ((observerOutputMatrixᵀ * Rinv * observerOutputMatrix) *ᵥ v) =
        (observerOutputMatrix *ᵥ v) ⬝ᵥ (Rinv *ᵥ (observerOutputMatrix *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hquad]
    exact hRnonneg (observerOutputMatrix *ᵥ v)

private lemma nonneg_noiseGram_coeff {lam : ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    (hlam : 0 ≤ lam) (hQsym : Q.IsSymm) (hQnonneg : ∀ u, 0 ≤ u ⬝ᵥ (Q *ᵥ u))
    (xHat : StateIdx → ℝ) :
    (0 : StateSpace →L[ℝ] StateSpace) ≤
      matToOpCLM (lam • (observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ)) := by
  rw [nonneg_matToOpCLM_iff]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQsym.eq, Matrix.mul_assoc]
  · have hquad : v ⬝ᵥ
        ((lam • (observerNoiseMatrix xHat * Q * (observerNoiseMatrix xHat)ᵀ)) *ᵥ v) =
        lam * (((observerNoiseMatrix xHat)ᵀ *ᵥ v) ⬝ᵥ
          (Q *ᵥ ((observerNoiseMatrix xHat)ᵀ *ᵥ v))) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hquad]
    exact mul_nonneg hlam (hQnonneg _)

/-- Every DRE solution on $[0, T]$ with continuous coefficients, $Q \succeq 0$,
$R^{-1}(t) \succeq 0$, and symmetric positive semidefinite $S(0)$ remains symmetric and positive
semidefinite on $[0, T]$. -/
theorem isSymm_nonneg_of_isRiccatiSolOn {T lam : ℝ}
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Icc 0 T)) (hRinv : ContinuousOn Rinv (Set.Icc 0 T))
    (hxHat : ContinuousOn xHat (Set.Icc 0 T))
    (hlam : 0 ≤ lam) (hQsym : Q.IsSymm) (hQnonneg : ∀ u, 0 ≤ u ⬝ᵥ (Q *ᵥ u))
    (hRsym : ∀ t ∈ Set.Icc 0 T, (Rinv t).IsSymm)
    (hRnonneg : ∀ t ∈ Set.Icc 0 T, ∀ w : Fin 4 → ℝ, 0 ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    (hS : IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Icc 0 T))
    (hS0sym : (S 0).IsSymm) (hS0nonneg : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (S 0 *ᵥ v)) :
    ∀ t ∈ Set.Icc 0 T, (S t).IsSymm ∧ ∀ v : Fin 3 ⊕ Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (S t *ᵥ v) := by
  obtain ⟨hA_cont, _, hS_cont⟩ := continuousOn_riccatiCoeffs (lam := lam) (Q := Q) hyg hRinv hxHat
  have hY := isRiccatiSolOn_iff_operator.mp hS
  have h0 : (0 : StateSpace →L[ℝ] StateSpace) ≤ matToOpCLM (S 0) :=
    (nonneg_matToOpCLM_iff (S 0)).mpr ⟨hS0sym, hS0nonneg⟩
  have hnonneg := ODE.nonneg_of_isOperatorRiccatiSolOn hA_cont hS_cont
    (fun t ht => nonneg_obsGram_coeff (hRsym t ht) (hRnonneg t ht))
    (fun t _ => nonneg_noiseGram_coeff hlam hQsym hQnonneg (xHat t))
    hY h0
  exact fun t ht => (nonneg_matToOpCLM_iff (S t)).mp (hnonneg t ht)

/-- Uniqueness of DRE solutions on $[0, \infty)$ for continuous coefficients. -/
theorem eqOn_Ici_of_isRiccatiSolOn {lam : ℝ}
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    {S₁ S₂ : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hyg : ContinuousOn yg (Set.Ici 0)) (hRinv : ContinuousOn Rinv (Set.Ici 0))
    (hxHat : ContinuousOn xHat (Set.Ici 0))
    (hS₁ : IsRiccatiSolOn yg lam Q Rinv xHat S₁ (Set.Ici 0))
    (hS₂ : IsRiccatiSolOn yg lam Q Rinv xHat S₂ (Set.Ici 0))
    (h0 : S₁ 0 = S₂ 0) :
    Set.EqOn S₁ S₂ (Set.Ici 0) := by
  obtain ⟨hA_cont, _, hS_cont⟩ := continuousOn_riccatiCoeffs (lam := lam) (Q := Q) hyg hRinv hxHat
  have heq := ODE.eqOn_Ici_of_isOperatorRiccatiSolOn hA_cont hS_cont
    (isRiccatiSolOn_iff_operator.mp hS₁) (isRiccatiSolOn_iff_operator.mp hS₂)
    (congrArg matToOpCLM h0)
  intro t ht
  have h := congrArg opToMatCLM (heq ht)
  simp only [opToMatCLM_matToOpCLM] at h
  ext i j
  exact congrFun (congrFun h i) j

/-- Global existence and uniqueness of a symmetric positive semidefinite DRE solution on
$[0, \infty)$ via the Lawson–Lim operator Riccati theorem
(`ODE.exists_nonneg_operatorRiccati_Ici`). -/
theorem exists_isRiccatiSolOn_Ici {lam : ℝ}
    {yg : ℝ → Fin 3 → ℝ}
    {Q : Matrix ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ((Fin 3 ⊕ Fin 4) ⊕ (Fin 3 ⊕ Fin 2)) ℝ}
    {Rinv : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {xHat : ℝ → Fin 3 ⊕ Fin 4 → ℝ}
    (hyg : ContinuousOn yg (Set.Ici 0)) (hRinv : ContinuousOn Rinv (Set.Ici 0))
    (hxHat : ContinuousOn xHat (Set.Ici 0))
    (hlam : 0 ≤ lam) (hQsym : Q.IsSymm) (hQnonneg : ∀ u, 0 ≤ u ⬝ᵥ (Q *ᵥ u))
    (hRsym : ∀ t ∈ Set.Ici (0 : ℝ), (Rinv t).IsSymm)
    (hRnonneg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ w : Fin 4 → ℝ, 0 ≤ w ⬝ᵥ (Rinv t *ᵥ w))
    {S0 : Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ}
    (hS0sym : S0.IsSymm) (hS0nonneg : ∀ v : Fin 3 ⊕ Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (S0 *ᵥ v)) :
    ∃ S : ℝ → Matrix (Fin 3 ⊕ Fin 4) (Fin 3 ⊕ Fin 4) ℝ,
      S 0 = S0 ∧
      IsRiccatiSolOn yg lam Q Rinv xHat S (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ), (S t).IsSymm ∧ ∀ v : Fin 3 ⊕ Fin 4 → ℝ, 0 ≤ v ⬝ᵥ (S t *ᵥ v) := by
  obtain ⟨hA_cont, hR_cont, hS_cont⟩ :=
    continuousOn_riccatiCoeffs (lam := lam) (Q := Q) hyg hRinv hxHat
  have h0 : (0 : StateSpace →L[ℝ] StateSpace) ≤ matToOpCLM S0 :=
    (nonneg_matToOpCLM_iff S0).mpr ⟨hS0sym, hS0nonneg⟩
  obtain ⟨Y, hY0, hYsol, hYnonneg⟩ := ODE.exists_nonneg_operatorRiccati_Ici
    hA_cont hR_cont hS_cont
    (fun t ht => nonneg_obsGram_coeff (hRsym t ht) (hRnonneg t ht))
    (fun _ _ => nonneg_noiseGram_coeff hlam hQsym hQnonneg _)
    h0
  let S : ℝ → Matrix StateIdx StateIdx ℝ := fun t => Matrix.of (opToMatCLM (Y t))
  have hY_eq : (fun t => matToOpCLM (S t)) = Y :=
    funext fun t => matToOpCLM_opToMatCLM (Y t)
  refine ⟨S, ?_, ?_, fun t ht => ?_⟩
  · have h0' : opToMatCLM (Y 0) = opToMatCLM (matToOpCLM S0) := congrArg opToMatCLM hY0
    rw [opToMatCLM_matToOpCLM] at h0'
    ext i j
    exact congrFun (congrFun h0' i) j
  · rw [isRiccatiSolOn_iff_operator, hY_eq]
    exact hYsol
  · rw [← nonneg_matToOpCLM_iff, congrFun hY_eq t]
    exact hYnonneg t ht


end

end Papers.arxiv_2302_06265

end
