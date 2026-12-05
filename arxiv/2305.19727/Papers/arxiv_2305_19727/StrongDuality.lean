module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.PrimalAttainment

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Unbalanced Low-Rank Optimal Transport: KKT Stationarity and Strong Duality

This module derives first-order KKT stationarity at the strictly positive primal minimizer,
constructs global maximizing dual potentials (`IsGreatest`), proves unconditional strong duality
`sInf primal = sSup dual` (Proposition 1 `\label{prop-dual}`), and formalizes the exact
Algorithm 1 proximal step operator `ulotProxStep` with non-vacuity
witness for Section 3.1 and Appendix C.1 of *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`).

## Source correspondence

- `sections/contrib.tex`:
  - Proposition 1 `\label{prop-dual}` (lines 42–60): `barycenterPrimal_attained_and_strongDuality`.
  - Algorithm 1 `\label{alg-prox-ulot}` (lines 100–114): `ulotProxStep`, `ulotProxStep_spec`.
- `sections/appendix.tex`:
  - Appendix C.1 proof of Proposition 1 (lines 191–262):
    `barycenterPrimal_attained_and_strongDuality`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. KKT Derivative Stationarity and Unconditional Proposition 1 -/

section UnconditionalStrongDuality

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

private lemma hasDerivAt_klDivMat_zero {α β : Type*} [Fintype α] [Fintype β]
    {P Ξ : Matrix α β ℝ} (hP : IsPosMat P) (hΞ : IsPosMat Ξ) (dP : Matrix α β ℝ) :
    HasDerivAt (fun t : ℝ ↦ klDivMat (P + t • dP) Ξ)
      (∑ i, ∑ l, dP i l * Real.log (P i l / Ξ i l)) 0 := by
  simp only [klDivMat_def]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ P i l + t * dP i l) (dP i l) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dP i l)).const_add (P i l)
  have hkl : HasDerivAt (fun x ↦ klAtom x (Ξ i l))
      (Real.log (P i l / Ξ i l)) (P i l + 0 * dP i l) := by
    simpa only [zero_mul, add_zero] using
      hasDerivAt_klAtom (isPosMat_iff.mp hP i l) (isPosMat_iff.mp hΞ i l)
  have heq : (fun t : ℝ ↦ klAtom ((P + t • dP) i l) (Ξ i l)) =
      (fun x ↦ klAtom x (Ξ i l)) ∘ (fun t : ℝ ↦ P i l + t * dP i l) := by
    funext t
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq, mul_comm (dP i l)]
  exact hkl.comp (0 : ℝ) hlin

private lemma hasDerivAt_klDivVec_zero {α : Type*} [Fintype α]
    {v z : α → ℝ} (hv : IsPosVec v) (hz : IsPosVec z) (dv : α → ℝ) :
    HasDerivAt (fun t : ℝ ↦ klDivVec (fun i ↦ v i + t * dv i) z)
      (∑ i, dv i * Real.log (v i / z i)) 0 := by
  simp only [klDivVec_def]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ v i + t * dv i) (dv i) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dv i)).const_add (v i)
  have hkl : HasDerivAt (fun x ↦ klAtom x (z i)) (Real.log (v i / z i)) (v i + 0 * dv i) := by
    simpa only [zero_mul, add_zero] using
      hasDerivAt_klAtom (isPosVec_iff.mp hv i) (isPosVec_iff.mp hz i)
  have heq : (fun t : ℝ ↦ klAtom (v i + t * dv i) (z i)) =
      (fun x ↦ klAtom x (z i)) ∘ (fun t : ℝ ↦ v i + t * dv i) := rfl
  rw [heq, mul_comm (dv i)]
  exact hkl.comp (0 : ℝ) hlin

private lemma hasDerivAt_barycenterPrimalObj_zero [Nonempty ρ]
    (γ τ₁ τ₂ : ℝ) {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (dQ : Matrix ι ρ ℝ) (dR : Matrix κ ρ ℝ) (dg : ρ → ℝ) :
    HasDerivAt (fun t : ℝ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (Q + t • dQ) (R + t • dR) (fun l ↦ g l + t * dg l))
      ((1 / γ) * ((∑ i, ∑ l, dQ i l * Real.log (Q i l / Ξ₁ i l)) +
          (∑ j, ∑ l, dR j l * Real.log (R j l / Ξ₂ j l)) +
          (∑ l, dg l * Real.log (g l / ξ₃ l))) +
        τ₁ * (∑ i, dQ.rowSum i * Real.log (Q.rowSum i / a i)) +
        τ₂ * (∑ j, dR.rowSum j * Real.log (R.rowSum j / b j))) 0 := by
  have h1 := hasDerivAt_klDivMat_zero hQ hΞ₁ dQ
  have h2 := hasDerivAt_klDivMat_zero hR hΞ₂ dR
  have h3 := hasDerivAt_klDivVec_zero hg hξ₃ dg
  have hrowQ_pt : ∀ t : ℝ, (Q + t • dQ).rowSum = fun i ↦ Q.rowSum i + t * dQ.rowSum i := by
    intro t
    funext i
    simp only [Matrix.rowSum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrowR_pt : ∀ t : ℝ, (R + t • dR).rowSum = fun j ↦ R.rowSum j + t * dR.rowSum j := by
    intro t
    funext j
    simp only [Matrix.rowSum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have h4 := hasDerivAt_klDivVec_zero (isPosVec_rowSum hQ) ha dQ.rowSum
  have h5 := hasDerivAt_klDivVec_zero (isPosVec_rowSum hR) hb dR.rowSum
  simp only [barycenterPrimalObj_def, klDivTuple_def, marginalPenalty_def, klPenalty_def]
  simp_rw [hrowQ_pt, hrowR_pt]
  convert (((h1.fun_add h2).fun_add h3).const_mul (1 / γ)).fun_add
    ((h4.const_mul τ₁).fun_add (h5.const_mul τ₂)) using 1
  rw [← add_assoc]

private lemma kkt_row_potential_const [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    {QStar : Matrix ι ρ ℝ} {RStar : Matrix κ ρ ℝ} {gStar : ρ → ℝ}
    (hζStar : (QStar, RStar, gStar) ∈ posLowRankFactorSet ι κ ρ)
    (hmin : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g)
    (i₀ i : ι) (l : ρ) :
    (1 / γ) * Real.log (QStar i l / Ξ₁ i l) + τ₁ * Real.log (QStar.rowSum i / a i) =
      (1 / γ) * Real.log (QStar i₀ l / Ξ₁ i₀ l) + τ₁ * Real.log (QStar.rowSum i₀ / a i₀) := by
  classical
  by_cases hi : i = i₀
  · subst hi; rfl
  · rcases mem_posLowRankFactorSet_iff.mp hζStar with
      ⟨hζStar_mem, hQStar_pos, hRStar_pos, hgStar_pos⟩
    rcases mem_lowRankFactorSet_iff.mp hζStar_mem with ⟨_, hR_nn, hg_nn, hcolQStar, hcolRStar⟩
    let dQ : Matrix ι ρ ℝ := Matrix.of fun i' l' ↦
      (if i' = i ∧ l' = l then 1 else 0) - (if i' = i₀ ∧ l' = l then 1 else 0)
    let δ := min (QStar i l) (QStar i₀ l)
    have hδ : 0 < δ := lt_min (isPosMat_iff.mp hQStar_pos i l) (isPosMat_iff.mp hQStar_pos i₀ l)
    have hfeas : ∀ t ∈ Metric.ball (0 : ℝ) δ,
        (QStar + t • dQ, RStar, gStar) ∈ lowRankFactorSet ι κ ρ := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      have h1 : 0 ≤ QStar i l + t := by linarith [min_le_left (QStar i l) (QStar i₀ l)]
      have h2 : 0 ≤ QStar i₀ l - t := by linarith [min_le_right (QStar i l) (QStar i₀ l)]
      refine mem_lowRankFactorSet_iff.mpr ⟨isNonnegMat_iff.mpr fun i' l' ↦ ?_,
        hR_nn, hg_nn, ?_, hcolRStar⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dQ, Matrix.of_apply]
        by_cases hA : i' = i ∧ l' = l
        · rw [hA.1, hA.2]
          simp only [and_self, ↓reduceIte, hi, false_and, sub_zero, mul_one]
          exact h1
        · by_cases hB : i' = i₀ ∧ l' = l
          · simp [hB.1, hB.2, Ne.symm hi]
            linarith
          · simp only [hA, hB, ↓reduceIte, sub_self, mul_zero, add_zero]
            exact (isPosMat_iff.mp hQStar_pos i' l').le
      · funext l'
        simp only [Matrix.colSum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsum_dQ : ∑ i', dQ i' l' = 0 := by
          simp only [dQ, Matrix.of_apply, Finset.sum_sub_distrib]
          by_cases hl : l' = l <;> simp [hl]
        rw [hsum_dQ, mul_zero, add_zero, ← Matrix.colSum_apply, hcolQStar]
    have hloc : IsLocalMin (fun t : ℝ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (QStar + t • dQ) (RStar + t • (0 : Matrix κ ρ ℝ))
        (fun l' ↦ gStar l' + t * (0 : ρ → ℝ) l')) 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht ↦ ?_
      have hm := hmin (QStar + t • dQ) RStar gStar (hfeas t ht)
      simpa using hm
    have hder := hasDerivAt_barycenterPrimalObj_zero γ τ₁ τ₂ ha hb hΞ₁ hΞ₂ hξ₃
      hQStar_pos hRStar_pos hgStar_pos dQ 0 0
    have hsum1 : (∑ i', ∑ l', dQ i' l' * Real.log (QStar i' l' / Ξ₁ i' l')) =
        Real.log (QStar i l / Ξ₁ i l) - Real.log (QStar i₀ l / Ξ₁ i₀ l) := by
      simp only [dQ, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
      have hs (i' : ι) : (∑ l' : ρ, (if i' = i ∧ l' = l then 1 else 0) *
          Real.log (QStar i' l' / Ξ₁ i' l')) =
          if i' = i then Real.log (QStar i l / Ξ₁ i l) else 0 := by
        by_cases hii' : i' = i <;> simp [hii']
      have hs₀ (i' : ι) : (∑ l' : ρ, (if i' = i₀ ∧ l' = l then 1 else 0) *
          Real.log (QStar i' l' / Ξ₁ i' l')) =
          if i' = i₀ then Real.log (QStar i₀ l / Ξ₁ i₀ l) else 0 := by
        by_cases hii' : i' = i₀ <;> simp [hii']
      simp_rw [hs, hs₀]
      simp
    have hrowdQ :
        ∀ i', dQ.rowSum i' = (if i' = i then 1 else 0) - if i' = i₀ then 1 else 0 :=
      fun i' ↦ by
        simp only [Matrix.rowSum_apply, dQ, Matrix.of_apply, Finset.sum_sub_distrib]
        by_cases h1 : i' = i <;> by_cases h2 : i' = i₀
        · exact absurd (h1.symm.trans h2) hi
        · subst h1; simp [hi]
        · subst h2; simp [Ne.symm hi]
        · simp [h1, h2]
    have hsum2 : (∑ i', dQ.rowSum i' * Real.log (QStar.rowSum i' / a i')) =
        Real.log (QStar.rowSum i / a i) - Real.log (QStar.rowSum i₀ / a i₀) := by
      simp_rw [hrowdQ, sub_mul]
      rw [Finset.sum_sub_distrib]
      simp
    have hder' : HasDerivAt (fun t : ℝ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (QStar + t • dQ) (RStar + t • (0 : Matrix κ ρ ℝ))
        (fun l' ↦ gStar l' + t * (0 : ρ → ℝ) l'))
        ((1 / γ) * (Real.log (QStar i l / Ξ₁ i l) - Real.log (QStar i₀ l / Ξ₁ i₀ l)) +
          τ₁ * (Real.log (QStar.rowSum i / a i) - Real.log (QStar.rowSum i₀ / a i₀))) 0 := by
      convert hder using 1
      rw [hsum1, hsum2]
      simp only [Matrix.zero_apply, Pi.zero_apply, Matrix.rowSum_apply, Finset.sum_const_zero,
        zero_mul, add_zero, mul_zero]
    have hz := hloc.hasDerivAt_eq_zero hder'
    linarith

private lemma barycenterPrimalObj_swap (γ τ₁ τ₂ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
      barycenterPrimalObj γ τ₂ τ₁ b a Ξ₂ Ξ₁ ξ₃ R Q g := by
  simp only [barycenterPrimalObj_def, klDivTuple_def, marginalPenalty_def, klPenalty_def]
  ring

omit [Fintype ρ] in
private lemma mem_lowRankFactorSet_swap {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    (R, Q, g) ∈ lowRankFactorSet κ ι ρ := by
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, hcolQ, hcolR⟩
  exact mem_lowRankFactorSet_iff.mpr ⟨hR, hQ, hg, hcolR, hcolQ⟩

/-- **Strong Duality and Primal Attainment**:
For any `γ, τ₁, τ₂ > 0`, `a, b, ξ₃ > 0`, `Ξ₁, Ξ₂ > 0` on nonempty finite index types,
`barycenterPrimalObj` attains its unique global minimum on `Π_r` at a strictly positive
`(Q*, R*, g*) ∈ Π_r⁺`, there exist KKT dual potentials `(f₁*, h₁*, f₂*, h₂*)` globally maximizing
`barycenterDualObj` with zero duality gap, and `sInf primal = sSup dual`. -/
theorem barycenterPrimal_attained_and_strongDuality [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) :
    ∃ (QStar : Matrix ι ρ ℝ) (RStar : Matrix κ ρ ℝ) (gStar : ρ → ℝ)
      (f₁Star : ι → ℝ) (h₁Star : ρ → ℝ) (f₂Star : κ → ℝ) (h₂Star : ρ → ℝ),
      (QStar, RStar, gStar) ∈ posLowRankFactorSet ι κ ρ ∧
      QStar = dualPrimalQ γ Ξ₁ f₁Star h₁Star ∧
      RStar = dualPrimalR γ Ξ₂ f₂Star h₂Star ∧
      gStar = dualPrimalG γ ξ₃ h₁Star h₂Star ∧
      IsLeast
        ((fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
          lowRankFactorSet ι κ ρ)
        (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar) ∧
      IsGreatest
        (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
          barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2)
        (barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁Star h₁Star f₂Star h₂Star) ∧
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar =
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁Star h₁Star f₂Star h₂Star ∧
      (∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
          barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar →
        Q = QStar ∧ R = RStar ∧ g = gStar) ∧
      sInf ((fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
          lowRankFactorSet ι κ ρ) =
        sSup (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
          barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  classical
  obtain ⟨QStar, RStar, gStar, hζStar_mem, hmin⟩ :=
    barycenterPrimal_exists_min hγ hτ₁.le hτ₂.le ha hb hΞ₁ hΞ₂ hξ₃
  have hζStar_pos := barycenterPrimal_min_isPos hγ hτ₁.le hτ₂.le ha hb hΞ₁ hΞ₂ hξ₃
    hζStar_mem hmin
  rcases mem_posLowRankFactorSet_iff.mp hζStar_pos with ⟨_, hQStar_pos, hRStar_pos, hgStar_pos⟩
  rcases mem_lowRankFactorSet_iff.mp hζStar_mem with ⟨_, _, _, hcolQStar, hcolRStar⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨j₀⟩ := (inferInstance : Nonempty κ)
  let f₁Star : ι → ℝ := fun i ↦ -τ₁ * Real.log (QStar.rowSum i / a i)
  let f₂Star : κ → ℝ := fun j ↦ -τ₂ * Real.log (RStar.rowSum j / b j)
  let h₁Star : ρ → ℝ := fun l ↦ (1 / γ) * Real.log (QStar i₀ l / Ξ₁ i₀ l) - f₁Star i₀
  let h₂Star : ρ → ℝ := fun l ↦ (1 / γ) * Real.log (RStar j₀ l / Ξ₂ j₀ l) - f₂Star j₀
  have hQ_const : ∀ i l, (1 / γ) * Real.log (QStar i l / Ξ₁ i l) - f₁Star i = h₁Star l := by
    intro i l
    have hk := kkt_row_potential_const ha hb hΞ₁ hΞ₂ hξ₃ hζStar_pos hmin i₀ i l
    dsimp only [h₁Star, f₁Star]
    linarith
  have hR_const : ∀ j l, (1 / γ) * Real.log (RStar j l / Ξ₂ j l) - f₂Star j = h₂Star l := by
    intro j l
    have hζSwap : (RStar, QStar, gStar) ∈ posLowRankFactorSet κ ι ρ :=
      mem_posLowRankFactorSet_iff.mpr
        ⟨mem_lowRankFactorSet_swap hζStar_mem, hRStar_pos, hQStar_pos, hgStar_pos⟩
    have hminSwap : ∀ R' Q' g', (R', Q', g') ∈ lowRankFactorSet κ ι ρ →
        barycenterPrimalObj γ τ₂ τ₁ b a Ξ₂ Ξ₁ ξ₃ RStar QStar gStar ≤
          barycenterPrimalObj γ τ₂ τ₁ b a Ξ₂ Ξ₁ ξ₃ R' Q' g' := fun R' Q' g' hζ ↦ by
      have h := hmin Q' R' g' (mem_lowRankFactorSet_swap hζ)
      rwa [barycenterPrimalObj_swap (Q := QStar), barycenterPrimalObj_swap (Q := Q')] at h
    have hk := kkt_row_potential_const hb ha hΞ₂ hΞ₁ hξ₃ hζSwap hminSwap j₀ j l
    dsimp only [h₂Star, f₂Star]
    linarith
  have hg_stat : ∀ l, (1 / γ) * Real.log (gStar l / ξ₃ l) + h₁Star l + h₂Star l = 0 := by
    intro l
    let dQ : Matrix ι ρ ℝ := Matrix.of fun i' l' ↦ if i' = i₀ ∧ l' = l then 1 else 0
    let dR : Matrix κ ρ ℝ := Matrix.of fun j' l' ↦ if j' = j₀ ∧ l' = l then 1 else 0
    let dg : ρ → ℝ := fun l' ↦ if l' = l then 1 else 0
    let δ := min (QStar i₀ l) (min (RStar j₀ l) (gStar l))
    have hδ : 0 < δ := lt_min (isPosMat_iff.mp hQStar_pos i₀ l)
      (lt_min (isPosMat_iff.mp hRStar_pos j₀ l) (isPosVec_iff.mp hgStar_pos l))
    have hfeas : ∀ t ∈ Metric.ball (0 : ℝ) δ,
        (QStar + t • dQ, RStar + t • dR, fun l' ↦ gStar l' + t * dg l') ∈
          lowRankFactorSet ι κ ρ := by
      intro t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      have h1 : 0 ≤ QStar i₀ l + t := by
        linarith [min_le_left (QStar i₀ l) (min (RStar j₀ l) (gStar l))]
      have h2 : 0 ≤ RStar j₀ l + t := by
        linarith [min_le_left (RStar j₀ l) (gStar l),
          min_le_right (QStar i₀ l) (min (RStar j₀ l) (gStar l))]
      have h3 : 0 ≤ gStar l + t := by
        linarith [min_le_right (RStar j₀ l) (gStar l),
          min_le_right (QStar i₀ l) (min (RStar j₀ l) (gStar l))]
      refine mem_lowRankFactorSet_iff.mpr ⟨isNonnegMat_iff.mpr fun i' l' ↦ ?_,
        isNonnegMat_iff.mpr fun j' l' ↦ ?_, isNonnegVec_iff.mpr fun l' ↦ ?_, ?_, ?_⟩
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dQ, Matrix.of_apply]
        by_cases hA : i' = i₀ ∧ l' = l
        · rcases hA with ⟨rfl, rfl⟩
          simpa using h1
        · simpa [hA] using (isPosMat_iff.mp hQStar_pos i' l').le
      · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dR, Matrix.of_apply]
        by_cases hA : j' = j₀ ∧ l' = l
        · rcases hA with ⟨rfl, rfl⟩
          simpa using h2
        · simpa [hA] using (isPosMat_iff.mp hRStar_pos j' l').le
      · by_cases hl : l' = l
        · subst hl
          simpa [dg] using h3
        · simpa [dg, hl] using (isPosVec_iff.mp hgStar_pos l').le
      · funext l'
        simp only [Matrix.colSum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, dQ, Matrix.of_apply, dg]
        by_cases hl : l' = l
        · subst hl
          simp [← Matrix.colSum_apply, hcolQStar]
        · simp [hl, ← Matrix.colSum_apply, hcolQStar]
      · funext l'
        simp only [Matrix.colSum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, dR, Matrix.of_apply, dg]
        by_cases hl : l' = l
        · subst hl
          simp [← Matrix.colSum_apply, hcolRStar]
        · simp [hl, ← Matrix.colSum_apply, hcolRStar]
    have hloc : IsLocalMin (fun t : ℝ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (QStar + t • dQ) (RStar + t • dR) (fun l' ↦ gStar l' + t * dg l')) 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht ↦ by
        simpa using hmin _ _ _ (hfeas t ht)
    have hder := hasDerivAt_barycenterPrimalObj_zero γ τ₁ τ₂ ha hb hΞ₁ hΞ₂ hξ₃
      hQStar_pos hRStar_pos hgStar_pos dQ dR dg
    have hsumQ : (∑ i', ∑ l', dQ i' l' * Real.log (QStar i' l' / Ξ₁ i' l')) =
        Real.log (QStar i₀ l / Ξ₁ i₀ l) := by
      have hs (i' : ι) : (∑ l' : ρ, dQ i' l' * Real.log (QStar i' l' / Ξ₁ i' l')) =
          if i' = i₀ then Real.log (QStar i₀ l / Ξ₁ i₀ l) else 0 := by
        by_cases hii' : i' = i₀ <;> simp [dQ, hii']
      simp [hs]
    have hsumR : (∑ j', ∑ l', dR j' l' * Real.log (RStar j' l' / Ξ₂ j' l')) =
        Real.log (RStar j₀ l / Ξ₂ j₀ l) := by
      have hs (j' : κ) : (∑ l' : ρ, dR j' l' * Real.log (RStar j' l' / Ξ₂ j' l')) =
          if j' = j₀ then Real.log (RStar j₀ l / Ξ₂ j₀ l) else 0 := by
        by_cases hjj' : j' = j₀ <;> simp [dR, hjj']
      simp [hs]
    have hsumG : (∑ l', dg l' * Real.log (gStar l' / ξ₃ l')) = Real.log (gStar l / ξ₃ l) := by
      simp [dg]
    have hsum_rowQ : (∑ i', dQ.rowSum i' * Real.log (QStar.rowSum i' / a i')) =
        Real.log (QStar.rowSum i₀ / a i₀) := by
      have hrowdQ : ∀ i', dQ.rowSum i' = if i' = i₀ then 1 else 0 := fun i' ↦ by
        simp only [Matrix.rowSum_apply, dQ, Matrix.of_apply]
        by_cases hii' : i' = i₀ <;> simp [hii']
      simp_rw [hrowdQ]
      simp
    have hsum_rowR : (∑ j', dR.rowSum j' * Real.log (RStar.rowSum j' / b j')) =
        Real.log (RStar.rowSum j₀ / b j₀) := by
      have hrowdR : ∀ j', dR.rowSum j' = if j' = j₀ then 1 else 0 := fun j' ↦ by
        simp only [Matrix.rowSum_apply, dR, Matrix.of_apply]
        by_cases hjj' : j' = j₀ <;> simp [hjj']
      simp_rw [hrowdR]
      simp
    rw [hsumQ, hsumR, hsumG, hsum_rowQ, hsum_rowR] at hder
    have hz := hloc.hasDerivAt_eq_zero hder
    dsimp only [h₁Star, h₂Star, f₁Star, f₂Star]
    linarith
  have hQ_eq : QStar = dualPrimalQ γ Ξ₁ f₁Star h₁Star := by
    ext i l
    rw [dualPrimalQ_apply]
    have hlog := hQ_const i l
    have hγlog : Real.log (QStar i l / Ξ₁ i l) = γ * (f₁Star i + h₁Star l) := by
      have : (1 / γ) * Real.log (QStar i l / Ξ₁ i l) = f₁Star i + h₁Star l := by linarith
      calc Real.log (QStar i l / Ξ₁ i l) = γ * ((1 / γ) * Real.log (QStar i l / Ξ₁ i l)) := by
            field_simp [hγ.ne']
        _ = γ * (f₁Star i + h₁Star l) := by rw [this]
    have hexp := congrArg Real.exp hγlog
    rw [Real.exp_log (div_pos (isPosMat_iff.mp hQStar_pos i l) (isPosMat_iff.mp hΞ₁ i l)),
      mul_add, Real.exp_add] at hexp
    have hq : QStar i l = Ξ₁ i l * (Real.exp (γ * f₁Star i) * Real.exp (γ * h₁Star l)) := by
      rw [← hexp, mul_div_cancel₀ _ (isPosMat_iff.mp hΞ₁ i l).ne']
    linarith
  have hR_eq : RStar = dualPrimalR γ Ξ₂ f₂Star h₂Star := by
    ext j l
    rw [dualPrimalR_apply]
    have hlog := hR_const j l
    have hγlog : Real.log (RStar j l / Ξ₂ j l) = γ * (f₂Star j + h₂Star l) := by
      have : (1 / γ) * Real.log (RStar j l / Ξ₂ j l) = f₂Star j + h₂Star l := by linarith
      calc Real.log (RStar j l / Ξ₂ j l) = γ * ((1 / γ) * Real.log (RStar j l / Ξ₂ j l)) := by
            field_simp [hγ.ne']
        _ = γ * (f₂Star j + h₂Star l) := by rw [this]
    have hexp := congrArg Real.exp hγlog
    rw [Real.exp_log (div_pos (isPosMat_iff.mp hRStar_pos j l) (isPosMat_iff.mp hΞ₂ j l)),
      mul_add, Real.exp_add] at hexp
    have hr : RStar j l = Ξ₂ j l * (Real.exp (γ * f₂Star j) * Real.exp (γ * h₂Star l)) := by
      rw [← hexp, mul_div_cancel₀ _ (isPosMat_iff.mp hΞ₂ j l).ne']
    linarith
  have hg_eq : gStar = dualPrimalG γ ξ₃ h₁Star h₂Star := by
    funext l
    rw [dualPrimalG_apply]
    have hlog := hg_stat l
    have hγlog : Real.log (gStar l / ξ₃ l) = -γ * (h₁Star l + h₂Star l) := by
      have : (1 / γ) * Real.log (gStar l / ξ₃ l) = -(h₁Star l + h₂Star l) := by linarith
      calc Real.log (gStar l / ξ₃ l) = γ * ((1 / γ) * Real.log (gStar l / ξ₃ l)) := by
            field_simp [hγ.ne']
        _ = -γ * (h₁Star l + h₂Star l) := by rw [this]; ring
    have hexp := congrArg Real.exp hγlog
    rw [Real.exp_log (div_pos (isPosVec_iff.mp hgStar_pos l) (isPosVec_iff.mp hξ₃ l))] at hexp
    rw [← hexp, mul_div_cancel₀ _ (isPosVec_iff.mp hξ₃ l).ne']
  have hrowQ : (dualPrimalQ γ Ξ₁ f₁Star h₁Star).rowSum =
      fun i ↦ a i * Real.exp (-f₁Star i / τ₁) := by
    rw [← hQ_eq]
    funext i
    have hpow : -f₁Star i / τ₁ = Real.log (QStar.rowSum i / a i) := by
      dsimp only [f₁Star]
      field_simp [hτ₁.ne']
    rw [hpow, Real.exp_log (div_pos (isPosVec_iff.mp (isPosVec_rowSum hQStar_pos) i)
        (isPosVec_iff.mp ha i)), mul_div_cancel₀ _ (isPosVec_iff.mp ha i).ne']
  have hrowR : (dualPrimalR γ Ξ₂ f₂Star h₂Star).rowSum =
      fun j ↦ b j * Real.exp (-f₂Star j / τ₂) := by
    rw [← hR_eq]
    funext j
    have hpow : -f₂Star j / τ₂ = Real.log (RStar.rowSum j / b j) := by
      dsimp only [f₂Star]
      field_simp [hτ₂.ne']
    rw [hpow, Real.exp_log (div_pos (isPosVec_iff.mp (isPosVec_rowSum hRStar_pos) j)
        (isPosVec_iff.mp hb j)), mul_div_cancel₀ _ (isPosVec_iff.mp hb j).ne']
  have hfe : (dualPrimalQ γ Ξ₁ f₁Star h₁Star, dualPrimalR γ Ξ₂ f₂Star h₂Star,
      dualPrimalG γ ξ₃ h₁Star h₂Star) ∈ lowRankFactorSet ι κ ρ := by
    rwa [← hQ_eq, ← hR_eq, ← hg_eq]
  obtain ⟨heq, _, hdual, _⟩ := barycenterStrongDuality_of_kkt hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂
    hξ₃ f₁Star h₁Star f₂Star h₂Star hfe hrowQ hrowR
  have hleast : IsLeast ((fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
      lowRankFactorSet ι κ ρ)
      (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar) := by
    refine ⟨⟨(QStar, RStar, gStar), hζStar_mem, rfl⟩, ?_⟩
    rintro _ ⟨⟨Q, R, g⟩, hζ, rfl⟩
    exact hmin Q R g hζ
  have hgreatest : IsGreatest (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁Star h₁Star f₂Star h₂Star) := by
    refine ⟨⟨(f₁Star, h₁Star, f₂Star, h₂Star), rfl⟩, ?_⟩
    rintro _ ⟨⟨f₁', h₁', f₂', h₂'⟩, rfl⟩
    exact hdual f₁' h₁' f₂' h₂'
  have hsInf' : sInf ((fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
        lowRankFactorSet ι κ ρ) =
      sSup (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    rw [hleast.csInf_eq, hgreatest.csSup_eq]
    rw [← hQ_eq, ← hR_eq, ← hg_eq] at heq
    exact heq
  refine ⟨QStar, RStar, gStar, f₁Star, h₁Star, f₂Star, h₂Star, hζStar_pos, hQ_eq, hR_eq, hg_eq,
    hleast, hgreatest, ?_, ?_, hsInf'⟩
  · simpa only [← hQ_eq, ← hR_eq, ← hg_eq] using heq
  · intro Q R g hζ hEq
    exact barycenterPrimalObj_minimizer_unique hγ hτ₁.le hτ₂.le ha hb hΞ₁ hΞ₂ hξ₃ hζ
      hζStar_mem (fun Q' R' g' hζ' ↦ hEq ▸ hmin Q' R' g' hζ') hmin

/-- Canonical exact outer proximal step operator for the unbalanced low-rank optimal transport
solver: given strictly positive parameters `γ₀, τ₁, τ₂ > 0`, marginals `a, b > 0`, and strictly
positive current iterates `(Q, R, g)` (ensuring `adaptiveStepSize > 0` whenever the gradient is
nonzero), produces the unique global minimizer `(Q', R', g') ∈ Π_r⁺` of the proximal KL
barycenter subproblem. -/
def ulotProxStep [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ τ₁ τ₂ : ℝ} (hγ₀ : 0 < γ₀) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (C : Matrix ι κ ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulotGradQ C R g) ^ 2)
      (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2))) :
    Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ) :=
  let γ := adaptiveStepSize γ₀ C Q R g
  let hγ : 0 < γ := adaptiveStepSize_pos hγ₀ C Q R g hgrad
  let ex := barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb
    (isPosMat_ulotKernelQ γ C hQ R g) (isPosMat_ulotKernelR γ C Q hR g)
    (isPosVec_ulotKernelG γ C Q R hg)
  (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose)

/-- The canonical outer proximal step `ulotProxStep` lies in `Π_r⁺` and satisfies
`IsUlotProxStep`. -/
theorem ulotProxStep_spec [Nonempty ι] [Nonempty κ] [Nonempty ρ]
    {γ₀ τ₁ τ₂ : ℝ} (hγ₀ : 0 < γ₀) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (C : Matrix ι κ ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Q : Matrix ι ρ ℝ} (hQ : IsPosMat Q) {R : Matrix κ ρ ℝ} (hR : IsPosMat R)
    {g : ρ → ℝ} (hg : IsPosVec g)
    (hgrad : 0 < max (matInfNorm (ulotGradQ C R g) ^ 2)
      (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2))) :
    let next := ulotProxStep hγ₀ hτ₁ hτ₂ C ha hb hQ hR hg hgrad
    next ∈ posLowRankFactorSet ι κ ρ ∧
      IsUlotProxStep γ₀ τ₁ τ₂ C a b Q R g next.1 next.2.1 next.2.2 := by
  dsimp only [ulotProxStep]
  set γ := adaptiveStepSize γ₀ C Q R g
  have hγ : 0 < γ := adaptiveStepSize_pos hγ₀ C Q R g hgrad
  have hex := barycenterPrimal_attained_and_strongDuality hγ hτ₁ hτ₂ ha hb
    (isPosMat_ulotKernelQ γ C hQ R g) (isPosMat_ulotKernelR γ C Q hR g)
    (isPosVec_ulotKernelG γ C Q R hg)
  obtain ⟨f₁Star, h₁Star, f₂Star, h₂Star, hpos, _, _, _, hleast, _⟩ :=
    hex.choose_spec.choose_spec.choose_spec
  refine ⟨hpos, ?_⟩
  rw [isUlotProxStep_def]
  refine ⟨(mem_posLowRankFactorSet_iff.mp hpos).1, ?_⟩
  intro ζ hζ
  exact hleast.2 ⟨ζ, hζ, rfl⟩

/-- Non-vacuity witness for `ulotProxStep` and `ulotProxStep_spec`: there exist non-degenerate
`Fin 2` data `C ≥ 0`, `a, b ∈ Δ₂⁺`, and `(Q, R, g) ∈ Π_2⁺` where the gradient norm is strictly
positive and `ulotProxStep` outputs `(Q', R', g') ∈ Π_2⁺` satisfying `IsUlotProxStep`. -/
theorem exists_ulotProxStep_nonvacuous :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ)
      (Q R : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ)
      (Q' R' : Matrix (Fin 2) (Fin 2) ℝ) (g' : Fin 2 → ℝ),
      IsNonnegMat C ∧ IsPosSimplexVec a ∧ IsPosSimplexVec b ∧
      (Q, R, g) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      0 < max (matInfNorm (ulotGradQ C R g) ^ 2)
        (max (matInfNorm (ulotGradR C Q g) ^ 2) (vecInfNorm (ulotGradG C Q R g) ^ 2)) ∧
      (Q', R', g') ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) ∧
      IsUlotProxStep 1 1 1 C a b Q R g Q' R' g' := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (1 : ℝ) + i.val + 2 * j.val
  let a : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 4
  have hC : IsNonnegMat C :=
    isNonnegMat_iff.mpr fun i j ↦ by simp only [C, Matrix.of_apply]; positivity
  have ha_pos : IsPosVec a := isPosVec_iff.mpr fun _ ↦ by norm_num [a]
  have ha_simp : IsPosSimplexVec a :=
    isPosSimplexVec_iff.mpr ⟨ha_pos, by simp [a]⟩
  have hQ_pos : IsPosMat Q := isPosMat_iff.mpr fun _ _ ↦ by norm_num [Q]
  have hcol : Q.colSum = a := funext fun _ ↦ by simp [Matrix.colSum_apply, Q, a]; norm_num
  have hmem : (Q, Q, a) ∈ posLowRankFactorSet (Fin 2) (Fin 2) (Fin 2) :=
    mem_posLowRankFactorSet_iff.mpr ⟨mem_lowRankFactorSet_iff.mpr
      ⟨hQ_pos.isNonnegMat, hQ_pos.isNonnegMat, ha_pos.isNonnegVec, hcol, hcol⟩,
      hQ_pos, hQ_pos, ha_pos⟩
  have h00 : 0 < ulotGradQ C Q a 0 0 := by
    simp [ulotGradQ_apply, C, Q, a]; norm_num
  have hgrad : 0 < max (matInfNorm (ulotGradQ C Q a) ^ 2)
      (max (matInfNorm (ulotGradR C Q a) ^ 2) (vecInfNorm (ulotGradG C Q Q a) ^ 2)) :=
    lt_max_of_lt_left (sq_pos_of_pos (lt_of_lt_of_le (abs_pos.mpr h00.ne')
      (abs_le_matInfNorm (ulotGradQ C Q a) 0 0)))
  obtain ⟨hnext_pos, hnext_step⟩ :=
    ulotProxStep_spec one_pos one_pos one_pos C ha_pos ha_pos hQ_pos hQ_pos ha_pos hgrad
  exact ⟨C, a, a, Q, Q, a, _, _, _, hC, ha_simp, ha_simp, hmem, hgrad, hnext_pos, hnext_step⟩

end UnconditionalStrongDuality

end Papers.arxiv_2305_19727
