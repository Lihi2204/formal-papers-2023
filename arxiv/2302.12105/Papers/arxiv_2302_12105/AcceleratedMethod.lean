module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Piero Colli
   Franzone, "A subgradient method with constant step-size for $\ell_1$-composite optimization",
   arXiv:2302.12105, https://arxiv.org/abs/2302.12105v2, DOI:
   https://doi.org/10.1007/s40574-023-00389-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12105.SubgradientMethod

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Accelerated Conservative Subgradient Method for $\ell_1$-Composite Optimization

This module formalizes the momentum-accelerated conservative subgradient method and its descent
and linear convergence guarantees for $\ell_1$-penalized convex composite objectives
`l1Composite g γ x = g x + γ * ∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)` (with core operator
definitions in `Papers.arxiv_2302_12105.Defs` and source discrepancy counterexamples in
`Papers.arxiv_2302_12105.AcceleratedErrata`):

1. **Accelerated conservative subgradient step and invariants**: properties of the subgradient
   subphase `accSubphase` (agreeing with `subgradStep` on its point output and zeroing momentum on
   null coordinates), the coordinate sign-clipping momentum phase `accMomPhase` (enforcing
   `0 ≤ Real.sign (q i * q' i)` and `q' = q + √h • p₂` for `0 < h`), the orthant-consistent
   composite directional derivative `accDirDeriv` and its three-branch mutual exclusivity, and
   iteration representation `accIter_eq_iterate`.
2. **Per-step comparison with constant-step subgradient descent and linear convergence**: every
   step of `accStep` achieves an objective value no larger than `subgradStep` from the same
   position (`l1Composite_accStep_le_subgradStep`), yielding global linear convergence
   (`l1Composite_accPosIter_sub_le`, `existsUnique_isMinOn_and_accPosIter_lin_conv`) at step size
   `h = 1 / L` whenever `g` is $\mu$-strongly convex and $C^1$ with $L$-Lipschitz gradient
   (`0 < μ < L`, `0 < γ`).

## Main declarations

- **Algorithm invariants**: `Papers.arxiv_2302_12105.accSubphase_of_forall_sign_nonneg`,
  `accSubphase_of_exists_sign_neg`, `accSubphase_q_eq_subgradStep`,
  `accSubphase_p_eq_zero_of_q_eq_zero`, `accMomPhase_of_forall_sign_nonneg`,
  `accMomPhase_of_exists_sign_neg`, `accMomPhase_sign_nonneg`,
  `accMomPhase_fst_eq_add_sqrt_smul`, `accMomPhase_eq_zero_of_q_eq_zero`,
  `accMomPhase_accSubphase_eq_zero_of_q_eq_zero`, `accDirDeriv_branches_trichotomy`,
  `accDirDeriv_of_pos`, `accDirDeriv_of_neg`, `accDirDeriv_of_zero`,
  `accDirDeriv_piecewise_of_sign_nonneg`, `accIter_eq_iterate`.
- **Per-step decrease & linear convergence**:
  `Papers.arxiv_2302_12105.l1Composite_accStep_le_subgradStep_of_differentiable`,
  `l1Composite_accStep_le_subgradStep`, `l1Composite_accPosIter_succ_le_subgradStep`,
  `l1Composite_accPosIter_succ_sub_le`, `l1Composite_accPosIter_sub_le`,
  `existsUnique_isMinOn_and_accPosIter_lin_conv`.

## Source correspondence

Anchored to `sub_arxiv_2.tex` (`arXiv:2302.12105v2`, Section 3
, lines 740–900):

-  (lines 780–829) and null-momentum discussion (lines 772–778):
  `Papers.arxiv_2302_12105.accSubphase_q_eq_subgradStep`,
  `accSubphase_p_eq_zero_of_q_eq_zero`, `accMomPhase_sign_nonneg`,
  `accMomPhase_fst_eq_add_sqrt_smul`, `accMomPhase_accSubphase_eq_zero_of_q_eq_zero`,
  `accIter_eq_iterate`.
- The directional-derivative remark  (lines 831–842):
  `Papers.arxiv_2302_12105.accDirDeriv_branches_trichotomy`,
  `accDirDeriv_piecewise_of_sign_nonneg`.
- The per-step decrease proposition  (lines 851–855, 868–899):
  `Papers.arxiv_2302_12105.l1Composite_accStep_le_subgradStep_of_differentiable`,
  `l1Composite_accStep_le_subgradStep`, `l1Composite_accPosIter_succ_le_subgradStep`.
- The linear convergence remark (lines 857–865):
  `Papers.arxiv_2302_12105.l1Composite_accPosIter_succ_sub_le`,
  `l1Composite_accPosIter_sub_le`, `existsUnique_isMinOn_and_accPosIter_lin_conv`.
-/

public section

namespace Papers.arxiv_2302_12105

open Filter Set
open scoped InnerProductSpace

/-! ### 1. Accelerated conservative subgradient method invariants -/

section Algorithm2

variable {n : ℕ}

/-- Evaluation of `accSubphase` when no coordinate strictly changes sign along `subgradTemp`. -/
theorem accSubphase_of_forall_sign_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i)) :
    accSubphase f h x p =
      (x, subgradTemp f h x,
        WithLp.toLp 2 fun i ↦ if subgradTemp f h x i = 0 then 0 else p i) := by
  rw [accSubphase_def]; exact ite_eq_left hx

/-- Evaluation of `accSubphase` when some coordinate strictly changes sign along `subgradTemp`. -/
theorem accSubphase_of_exists_sign_neg {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x p : EuclideanSpace ℝ (Fin n)}
    (hx : ∃ i : Fin n, Real.sign (subgradTemp f h x i * x i) < 0) :
    accSubphase f h x p =
      if f (subgradPhase1Pt f h x) < f (subgradPhase2Pt f h x) then
        (subgradPhase1Pt f h x, subgradPhase1Pt f h x, 0)
      else
        (subgradPhase1Pt f h x, subgradPhase2Pt f h x,
          WithLp.toLp 2 fun i ↦ if i ∈ signCrossCoords f h x then 0 else p i) := by
  rw [accSubphase_def]
  exact ite_eq_right fun hfa ↦ let ⟨i, hi⟩ := hx; not_lt_of_ge (hfa i) hi

/-- The position output `q = (accSubphase f h x p).2.1` coincides with `subgradStep f h x`. -/
@[simp, grind =]
theorem accSubphase_q_eq_subgradStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) :
    (accSubphase f h x p).2.1 = subgradStep f h x := by
  by_cases hx : ∀ i : Fin n, 0 ≤ Real.sign (subgradTemp f h x i * x i)
  · rw [accSubphase_of_forall_sign_nonneg hx, subgradStep_of_forall_sign_nonneg hx]
  · push Not at hx
    rw [accSubphase_of_exists_sign_neg hx, subgradStep_of_exists_sign_neg hx]
    by_cases hlt : f (subgradPhase1Pt f h x) < f (subgradPhase2Pt f h x) <;> simp [hlt]

/-- Every null coordinate of `q = (accSubphase f h x p).2.1` carries zero momentum
`(accSubphase f h x p).2.2 i = 0`. -/
theorem accSubphase_p_eq_zero_of_q_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hq : (accSubphase f h x p).2.1 i = 0) :
    (accSubphase f h x p).2.2 i = 0 := by
  by_cases hx : ∀ j : Fin n, 0 ≤ Real.sign (subgradTemp f h x j * x j)
  · rw [accSubphase_of_forall_sign_nonneg hx] at hq ⊢
    dsimp only at hq ⊢
    exact ite_eq_left hq
  · push Not at hx
    rw [accSubphase_of_exists_sign_neg hx] at hq ⊢
    by_cases hlt : f (subgradPhase1Pt f h x) < f (subgradPhase2Pt f h x)
    · simp [hlt]
    · rw [ite_eq_right hlt] at hq ⊢
      dsimp only at hq ⊢
      by_cases hi : i ∈ signCrossCoords f h x
      · simp [hi]
      · exfalso
        have hpos : 0 < Real.sign (subgradTemp f h x i * x i) :=
          lt_of_not_ge (mt mem_signCrossCoords_iff.mpr hi)
        have htemp_eq : subgradPhase2Pt f h x i = subgradTemp f h x i := by
          rw [subgradPhase2Pt_apply, subgradPhase1Pt_apply, subgradPhase2Dir_apply,
            ite_eq_right hi, ite_eq_right hi, subgradTemp_apply]; ring
        rw [htemp_eq] at hq; rw [hq, zero_mul, Real.sign_zero] at hpos; exact lt_irrefl 0 hpos

/-- When no coordinate of `q + √h • pMid` has strictly opposite sign to `q`, `accMomPhase` returns
`(q + √h • pMid, pMid)`. -/
theorem accMomPhase_of_forall_sign_nonneg {h : ℝ} {q pMid : EuclideanSpace ℝ (Fin n)}
    (hq : ∀ i : Fin n, 0 ≤ Real.sign ((q + Real.sqrt h • pMid) i * q i)) :
    accMomPhase h q pMid = (q + Real.sqrt h • pMid, pMid) := by
  rw [accMomPhase_def]; exact ite_eq_right fun ⟨i, hi⟩ ↦ not_lt_of_ge (hq i) hi

/-- When some coordinate of `q + √h • pMid` has strictly opposite sign to `q`, `accMomPhase`
projects sign-reversing coordinates to `0` and sets momentum to `(√h)⁻¹ • (q' - q)`. -/
theorem accMomPhase_of_exists_sign_neg {h : ℝ} {q pMid : EuclideanSpace ℝ (Fin n)}
    (hq : ∃ i : Fin n, Real.sign ((q + Real.sqrt h • pMid) i * q i) < 0) :
    accMomPhase h q pMid =
      (let q' : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i ↦
          if Real.sign ((q + Real.sqrt h • pMid) i * q i) < 0 then 0
          else (q + Real.sqrt h • pMid) i
      (q', (Real.sqrt h)⁻¹ • (q' - q))) := by
  rw [accMomPhase_def]; exact ite_eq_left hq

/-- Coordinatewise sign compatibility between `q` and `q' = (accMomPhase h q pMid).1`. -/
theorem accMomPhase_sign_nonneg (h : ℝ) (q pMid : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ Real.sign (q i * (accMomPhase h q pMid).1 i) := by
  by_cases hex : ∃ j : Fin n, Real.sign ((q + Real.sqrt h • pMid) j * q j) < 0
  · rw [accMomPhase_of_exists_sign_neg hex]
    change 0 ≤ Real.sign (q i *
      if Real.sign ((q + Real.sqrt h • pMid) i * q i) < 0 then 0 else (q + Real.sqrt h • pMid) i)
    by_cases hi : Real.sign ((q + Real.sqrt h • pMid) i * q i) < 0
    · rw [ite_eq_left hi, mul_zero, Real.sign_zero]
    · rw [ite_eq_right hi, mul_comm]; exact not_lt.mp hi
  · push Not at hex; rw [accMomPhase_of_forall_sign_nonneg hex]; simpa [mul_comm] using hex i

/-- Momentum-displacement identity: for `0 < h`, `(accMomPhase h q pMid).1 =
q + √h • (accMomPhase h q pMid).2`. -/
theorem accMomPhase_fst_eq_add_sqrt_smul {h : ℝ} (hh : 0 < h)
    (q pMid : EuclideanSpace ℝ (Fin n)) :
    (accMomPhase h q pMid).1 = q + Real.sqrt h • (accMomPhase h q pMid).2 := by
  by_cases hex : ∃ j : Fin n, Real.sign ((q + Real.sqrt h • pMid) j * q j) < 0
  · rw [accMomPhase_of_exists_sign_neg hex]; dsimp only
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne', one_smul, add_sub_cancel]
  · push Not at hex; rw [accMomPhase_of_forall_sign_nonneg hex]

/-- Any coordinate with `q i = 0` and `pMid i = 0` remains `0` with `0` momentum in `accMomPhase`.
-/
theorem accMomPhase_eq_zero_of_q_eq_zero (h : ℝ) {q pMid : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hq : q i = 0) (hp : pMid i = 0) :
    (accMomPhase h q pMid).1 i = 0 ∧ (accMomPhase h q pMid).2 i = 0 := by
  by_cases hex : ∃ j : Fin n, Real.sign ((q + Real.sqrt h • pMid) j * q j) < 0
  · rw [accMomPhase_of_exists_sign_neg hex]; simp [hq, hp]
  · push Not at hex; rw [accMomPhase_of_forall_sign_nonneg hex]; exact ⟨by simp [hq, hp], hp⟩

/-- Null components of `q = (accSubphase f h x p).2.1` remain `0` with `0` momentum after
`accMomPhase`. -/
theorem accMomPhase_accSubphase_eq_zero_of_q_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ} {h : ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hq : (accSubphase f h x p).2.1 i = 0) :
    (accMomPhase h (accSubphase f h x p).2.1 (accSubphase f h x p).2.2).1 i = 0 ∧
      (accMomPhase h (accSubphase f h x p).2.1 (accSubphase f h x p).2.2).2 i = 0 :=
  accMomPhase_eq_zero_of_q_eq_zero h hq (accSubphase_p_eq_zero_of_q_eq_zero hq)

/-- Under `0 ≤ Real.sign (q i * q' i)`, the conditions `0 < q i ∨ 0 < q' i`, `q i < 0 ∨ q' i < 0`,
and `q i = 0 ∧ q' i = 0` are exhaustive and pairwise mutually exclusive. -/
theorem accDirDeriv_branches_trichotomy {q q' : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hsign : 0 ≤ Real.sign (q i * q' i)) :
    ((0 < q i ∨ 0 < q' i) ∨ (q i < 0 ∨ q' i < 0) ∨ (q i = 0 ∧ q' i = 0)) ∧
      ¬ ((0 < q i ∨ 0 < q' i) ∧ (q i < 0 ∨ q' i < 0)) ∧
      ¬ ((0 < q i ∨ 0 < q' i) ∧ (q i = 0 ∧ q' i = 0)) ∧
      ¬ ((q i < 0 ∨ q' i < 0) ∧ (q i = 0 ∧ q' i = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (q i) 0 with hq_lt | hq_eq | hq_gt
    · exact Or.inr (Or.inl (Or.inl hq_lt))
    · rcases lt_trichotomy (q' i) 0 with hq'_lt | hq'_eq | hq'_gt
      · exact Or.inr (Or.inl (Or.inr hq'_lt))
      · exact Or.inr (Or.inr ⟨hq_eq, hq'_eq⟩)
      · exact Or.inl (Or.inr hq'_gt)
    · exact Or.inl (Or.inl hq_gt)
  · rintro ⟨hpos, hneg⟩
    rcases hpos with hq_pos | hq'_pos <;> rcases hneg with hq_neg | hq'_neg
    · exact lt_asymm hq_pos hq_neg
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hq_pos hq'_neg)] at hsign; linarith
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hq_neg hq'_pos)] at hsign; linarith
    · exact lt_asymm hq'_pos hq'_neg
  · rintro ⟨hpos, hq0, hq'0⟩; rcases hpos with h | h <;> linarith
  · rintro ⟨hneg, hq0, hq'0⟩; rcases hneg with h | h <;> linarith

/-- Positive-branch evaluation of `accDirDeriv`. -/
theorem accDirDeriv_of_pos {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    {q q' : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hpos : 0 < q i ∨ 0 < q' i) :
    accDirDeriv g γ q q' i = gradient g q' i + γ := by
  rw [accDirDeriv_apply, ite_eq_left hpos]

/-- Negative-branch evaluation of `accDirDeriv` when `0 ≤ Real.sign (q i * q' i)`. -/
theorem accDirDeriv_of_neg {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    {q q' : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hsign : 0 ≤ Real.sign (q i * q' i)) (hneg : q i < 0 ∨ q' i < 0) :
    accDirDeriv g γ q q' i = gradient g q' i - γ := by
  have hnpos : ¬ (0 < q i ∨ 0 < q' i) := fun hpos ↦
    (accDirDeriv_branches_trichotomy hsign).2.1 ⟨hpos, hneg⟩
  rw [accDirDeriv_apply, ite_eq_right hnpos, ite_eq_left hneg]

/-- Zero-branch evaluation of `accDirDeriv`. -/
theorem accDirDeriv_of_zero {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    {q q' : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hzero : q i = 0 ∧ q' i = 0) :
    accDirDeriv g γ q q' i = gradient g q' i := by
  rcases hzero with ⟨hq, hq'⟩; simp [accDirDeriv_apply, hq, hq']

/-- Simultaneous three-clause characterization of `accDirDeriv` when `0 ≤ Real.sign (q i * q' i)`.
-/
theorem accDirDeriv_piecewise_of_sign_nonneg (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    {q q' : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hsign : 0 ≤ Real.sign (q i * q' i)) :
    ((0 < q i ∨ 0 < q' i) → accDirDeriv g γ q q' i = gradient g q' i + γ) ∧
      ((q i < 0 ∨ q' i < 0) → accDirDeriv g γ q q' i = gradient g q' i - γ) ∧
      ((q i = 0 ∧ q' i = 0) → accDirDeriv g γ q q' i = gradient g q' i) :=
  ⟨accDirDeriv_of_pos, accDirDeriv_of_neg hsign, accDirDeriv_of_zero⟩

/-- Representation of `Papers.arxiv_2302_12105.accIter` via `Function.iterate`. -/
theorem accIter_eq_iterate (g : EuclideanSpace ℝ (Fin n) → ℝ) (γ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    accIter g γ h x₀ k = (accStep g γ h)^[k] (x₀, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [accIter_succ, Function.iterate_succ_apply', ih]

end Algorithm2

/-! ### 2. Per-step comparison with constant-step subgradient descent and linear convergence -/

section Proposition31AndRemark5

variable {n : ℕ}

/-- Single-step decrease comparison under differentiability of `g`: if `g` is convex and
differentiable and `0 < h`, then from every state `(q₀, p)`,
`l1Composite g γ (accStep g γ h (q₀, p)).1 ≤ l1Composite g γ (subgradStep (l1Composite g γ) h q₀)`.
-/
theorem l1Composite_accStep_le_subgradStep_of_differentiable
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ h : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_diff : Differentiable ℝ g) (hh : 0 < h)
    (q₀ p : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ (accStep g γ h (q₀, p)).1 ≤
      l1Composite g γ (subgradStep (l1Composite g γ) h q₀) := by
  rw [accStep_def]
  set sub := accSubphase (l1Composite g γ) h q₀ p
  set q := sub.2.1
  set mom := accMomPhase h q sub.2.2
  set q' := mom.1
  set p₂ := mom.2
  have hq_step : q = subgradStep (l1Composite g γ) h q₀ :=
    accSubphase_q_eq_subgradStep (l1Composite g γ) h q₀ p
  have hsign : ∀ i : Fin n, 0 ≤ Real.sign (q i * q' i) := accMomPhase_sign_nonneg h q sub.2.2
  have hmom_eq : q' = q + Real.sqrt h • p₂ := accMomPhase_fst_eq_add_sqrt_smul hh q sub.2.2
  dsimp only
  by_cases hr : ⟪accDirDeriv g γ q q', p₂⟫_ℝ ≤ 0
  · rw [ite_eq_left hr, ← hq_step]; dsimp only
    have hmem : gradient g q' ∈ Optimization.hilbertSubdiff g q' := by
      rw [hilbertSubdiff_eq_singleton_gradient hg_conv hg_diff q']
      exact Set.mem_singleton _
    have hg_sub := Optimization.mem_hilbertSubdiff_iff.mp hmem q
    have hcoord : ∀ i : Fin n,
        (accDirDeriv g γ q q' i - gradient g q' i) * (q i - q' i) =
          γ * |q i| - γ * |q' i| := by
      intro i
      rcases (accDirDeriv_branches_trichotomy (hsign i)).1 with hpos | hneg | ⟨hq0, hq'0⟩
      · have hq_nn : 0 ≤ q i := by
          by_contra hlt; push Not at hlt
          exact (accDirDeriv_branches_trichotomy (hsign i)).2.1 ⟨hpos, Or.inl hlt⟩
        have hq'_nn : 0 ≤ q' i := by
          by_contra hlt; push Not at hlt
          exact (accDirDeriv_branches_trichotomy (hsign i)).2.1 ⟨hpos, Or.inr hlt⟩
        rw [accDirDeriv_of_pos hpos, abs_of_nonneg hq_nn, abs_of_nonneg hq'_nn]; ring
      · have hq_np : q i ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact (accDirDeriv_branches_trichotomy (hsign i)).2.1 ⟨Or.inl hgt, hneg⟩
        have hq'_np : q' i ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact (accDirDeriv_branches_trichotomy (hsign i)).2.1 ⟨Or.inr hgt, hneg⟩
        rw [accDirDeriv_of_neg (hsign i) hneg, abs_of_nonpos hq_np, abs_of_nonpos hq'_np]; ring
      · rw [accDirDeriv_of_zero ⟨hq0, hq'0⟩, hq0, hq'0, abs_zero]; ring
    have hinner_diff : ⟪accDirDeriv g γ q q', q - q'⟫_ℝ - ⟪gradient g q', q - q'⟫_ℝ =
        γ * (∑ i : Fin n, |q i|) - γ * (∑ i : Fin n, |q' i|) := by
      rw [← inner_sub_left, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
      calc ∑ i : Fin n, (q i - q' i) * (accDirDeriv g γ q q' i - gradient g q' i)
          = ∑ i : Fin n, (γ * |q i| - γ * |q' i|) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, hcoord i]
        _ = γ * (∑ i : Fin n, |q i|) - γ * (∑ i : Fin n, |q' i|) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hdir_nonneg : 0 ≤ ⟪accDirDeriv g γ q q', q - q'⟫_ℝ := by
      rw [show q - q' = -(Real.sqrt h • p₂) by rw [hmom_eq]; abel,
        inner_neg_right, inner_smul_right]
      linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg h) hr]
    rw [l1Composite_apply, l1Composite_apply]
    linarith
  · rw [ite_eq_right hr, ← hq_step]

/-- Single-step objective comparison between the accelerated conservative subgradient method and
the constant-step subgradient method: for convex $C^1$ `g` and `0 < h`, from every `(q₀, p)`,
`l1Composite g γ (accStep g γ h (q₀, p)).1 ≤ l1Composite g γ (subgradStep (l1Composite g γ) h q₀)`.
-/
theorem l1Composite_accStep_le_subgradStep {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ h : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_c1 : ContDiff ℝ 1 g) (hh : 0 < h)
    (q₀ p : EuclideanSpace ℝ (Fin n)) :
    l1Composite g γ (accStep g γ h (q₀, p)).1 ≤
      l1Composite g γ (subgradStep (l1Composite g γ) h q₀) :=
  l1Composite_accStep_le_subgradStep_of_differentiable hg_conv hg_c1.differentiable_one hh q₀ p

/-- Trajectory specialization of `l1Composite_accStep_le_subgradStep`: at every iteration `k`,
`accPosIter g γ h x₀ (k + 1)` achieves composite objective value at most `subgradStep` from
`accPosIter g γ h x₀ k`. -/
theorem l1Composite_accPosIter_succ_le_subgradStep {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ h : ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_c1 : ContDiff ℝ 1 g) (hh : 0 < h)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    l1Composite g γ (accPosIter g γ h x₀ (k + 1)) ≤
      l1Composite g γ (subgradStep (l1Composite g γ) h (accPosIter g γ h x₀ k)) := by
  rw [accPosIter_succ, accPosIter_def]
  exact l1Composite_accStep_le_subgradStep hg_conv hg_c1 hh
    (accIter g γ h x₀ k).1 (accIter g γ h x₀ k).2

/-- Single-step suboptimality chain at step size `1 / L` when `g` is $\mu$-strongly convex and
$C^1$ with $L$-Lipschitz gradient (`0 < γ`, `0 < μ < L`). -/
theorem l1Composite_accPosIter_succ_sub_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hμL : μ < L)
    (hg_c1 : ContDiff ℝ 1 g) (hg_strong : StrongConvexOn Set.univ μ g)
    (hg_lip : LipschitzWith L.toNNReal (gradient g))
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn (l1Composite g γ) Set.univ xstar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (l1Composite g γ (accPosIter g γ (1 / L) x₀ (k + 1)) - l1Composite g γ xstar ≤
        l1Composite g γ
          (subgradStep (l1Composite g γ) (1 / L) (accPosIter g γ (1 / L) x₀ k)) -
          l1Composite g γ xstar) ∧
      (l1Composite g γ (accPosIter g γ (1 / L) x₀ (k + 1)) - l1Composite g γ xstar ≤
        subgradRate L μ *
          (l1Composite g γ (accPosIter g γ (1 / L) x₀ k) - l1Composite g γ xstar)) := by
  have hL : 0 < L := hμ.trans hμL
  have hg_conv : ConvexOn ℝ Set.univ g := strongConvexOn_zero.mp (hg_strong.mono hμ.le)
  have hstep1 := sub_le_sub_right
    (l1Composite_accPosIter_succ_le_subgradStep (γ := γ) hg_conv hg_c1 (one_div_pos.mpr hL) x₀ k)
    (l1Composite g γ xstar)
  exact ⟨hstep1, hstep1.trans (l1Composite_subgradStep_sub_le hγ hμ hμL hg_c1 hg_strong hg_lip
    hxstar (accPosIter g γ (1 / L) x₀ k))⟩

/-- Multi-step linear convergence bound for `accPosIter` at step size `1 / L` when `g` is
$\mu$-strongly convex and $C^1$ with $L$-Lipschitz gradient (`0 < γ`, `0 < μ < L`). -/
theorem l1Composite_accPosIter_sub_le {g : EuclideanSpace ℝ (Fin n) → ℝ} {γ L μ : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hμL : μ < L)
    (hg_c1 : ContDiff ℝ 1 g) (hg_strong : StrongConvexOn Set.univ μ g)
    (hg_lip : LipschitzWith L.toNNReal (gradient g))
    {xstar : EuclideanSpace ℝ (Fin n)} (hxstar : IsMinOn (l1Composite g γ) Set.univ xstar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    l1Composite g γ (accPosIter g γ (1 / L) x₀ k) - l1Composite g γ xstar ≤
      (subgradRate L μ) ^ k * (l1Composite g γ x₀ - l1Composite g γ xstar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (l1Composite_accPosIter_succ_sub_le hγ hμ hμL hg_c1 hg_strong hg_lip hxstar
      x₀ k).2
    have hmul := mul_le_mul_of_nonneg_left ih (subgradRate_pos L μ).le
    rw [← mul_assoc, ← pow_succ'] at hmul; exact hstep.trans hmul

/-- Global linear convergence of the accelerated conservative subgradient method on
$\ell_1$-composite strongly convex objectives (`0 < γ`, `0 < μ < L`): `subgradRate L μ ∈ (0, 1)`,
`l1Composite g γ` admits a unique global minimizer `xstar`, and for every `x₀` and `k`,
`l1Composite g γ (accPosIter g γ (1 / L) x₀ k) - l1Composite g γ xstar ≤
(subgradRate L μ) ^ k * (l1Composite g γ x₀ - l1Composite g γ xstar)`. -/
theorem existsUnique_isMinOn_and_accPosIter_lin_conv {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {γ L μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) (hμL : μ < L)
    (hg_c1 : ContDiff ℝ 1 g) (hg_strong : StrongConvexOn Set.univ μ g)
    (hg_lip : LipschitzWith L.toNNReal (gradient g)) :
    subgradRate L μ ∈ Set.Ioo 0 1 ∧
      ∃! xstar : EuclideanSpace ℝ (Fin n), IsMinOn (l1Composite g γ) Set.univ xstar ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
          l1Composite g γ (accPosIter g γ (1 / L) x₀ k) - l1Composite g γ xstar ≤
            (subgradRate L μ) ^ k * (l1Composite g γ x₀ - l1Composite g γ xstar) := by
  have hL : 0 < L := hμ.trans hμL
  have hf_strong : StrongConvexOn Set.univ μ (l1Composite g γ) :=
    strongConvexOn_l1Composite hg_strong hγ.le
  obtain ⟨xstar, ⟨hxstar_min, _⟩, hxstar_uniq⟩ := existsUnique_isMinOn_and_nonSmoothPL hμ hf_strong
  refine ⟨subgradRate_mem_Ioo hμ hL, xstar,
    ⟨hxstar_min, fun x₀ k ↦ l1Composite_accPosIter_sub_le hγ hμ hμL hg_c1 hg_strong hg_lip
      hxstar_min x₀ k⟩,
    fun z hz ↦ hxstar_uniq z ⟨hz.1, fun _ _ hy ↦
      sub_le_div_two_mul_norm_sq_of_mem_hilbertSubdiff hμ hf_strong hy z,
      fun x ↦ sub_le_div_two_mul_norm_minNormSubgrad_sq hμ hf_strong x z⟩⟩

end Proposition31AndRemark5

end Papers.arxiv_2302_12105
