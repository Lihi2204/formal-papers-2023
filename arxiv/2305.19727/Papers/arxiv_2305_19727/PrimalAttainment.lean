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

public import Papers.arxiv_2305_19727.Duality

import Mathlib.Topology.Algebra.Monoid

/-!
# Unbalanced Low-Rank Optimal Transport: Primal Attainment and Interior Positivity

This module establishes interior feasibility of `Π_r⁺` (`exists_posLowRankFactorSet`),
coercivity and compactness attainment of the proximal KL barycenter primal problem
(`barycenterPrimal_exists_min`), and strict interior positivity of any primal minimizer via
logarithmic boundary perturbation (`barycenterPrimal_min_isPos`) for Proposition 1 in Appendix C.1
of *Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`).

## Source correspondence

- `sections/appendix.tex`:
  - Appendix C.1 proof of Proposition 1 (lines 191–221): `exists_posLowRankFactorSet`,
    `barycenterPrimal_exists_min`, `barycenterPrimal_min_isPos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators

namespace Papers.arxiv_2305_19727

/-! ### 1. Interior Feasibility and Compactness / Coercivity Attainment -/

section PrimalAttainment

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

omit [Fintype ρ] in
/-- Whenever `ι` and `κ` are nonempty, the strictly positive factor set `Π_r⁺` is nonempty. -/
theorem exists_posLowRankFactorSet [Nonempty ι] [Nonempty κ] :
    ∃ (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ),
      (Q, R, g) ∈ posLowRankFactorSet ι κ ρ := by
  let n : ℝ := Fintype.card ι
  let m : ℝ := Fintype.card κ
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let Q : Matrix ι ρ ℝ := Matrix.of fun _ _ ↦ 1 / n
  let R : Matrix κ ρ ℝ := Matrix.of fun _ _ ↦ 1 / m
  let g : ρ → ℝ := fun _ ↦ 1
  have hQ : IsPosMat Q := isPosMat_iff.mpr fun _ _ ↦ div_pos zero_lt_one hn
  have hR : IsPosMat R := isPosMat_iff.mpr fun _ _ ↦ div_pos zero_lt_one hm
  have hg : IsPosVec g := isPosVec_iff.mpr fun _ ↦ zero_lt_one
  have hcolQ : Q.colSum = g := by
    funext l
    simp only [Matrix.colSum_apply, Q, Matrix.of_apply, g, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    change n * (1 / n) = 1
    exact mul_one_div_cancel hn.ne'
  have hcolR : R.colSum = g := by
    funext l
    simp only [Matrix.colSum_apply, R, Matrix.of_apply, g, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    change m * (1 / m) = 1
    exact mul_one_div_cancel hm.ne'
  exact ⟨Q, R, g, mem_posLowRankFactorSet_iff.mpr
    ⟨mem_lowRankFactorSet_iff.mpr ⟨hQ.isNonnegMat, hR.isNonnegMat, hg.isNonnegVec, hcolQ, hcolR⟩,
      hQ, hR, hg⟩⟩

private lemma klAtom_le_klDivMat {α β : Type*} [Fintype α] [Fintype β] {P Ξ : Matrix α β ℝ}
    (hP : IsNonnegMat P) (hΞ : IsPosMat Ξ) (i : α) (l : β) :
    klAtom (P i l) (Ξ i l) ≤ klDivMat P Ξ := by
  rw [klDivMat_def]
  have hrow : klAtom (P i l) (Ξ i l) ≤ ∑ l', klAtom (P i l') (Ξ i l') :=
    Finset.single_le_sum (fun l' _ ↦ klAtom_nonneg (isNonnegMat_iff.mp hP i l')
      (isPosMat_iff.mp hΞ i l')) (Finset.mem_univ l)
  exact hrow.trans (Finset.single_le_sum
    (fun i' _ ↦ Finset.sum_nonneg fun l' _ ↦
      klAtom_nonneg (isNonnegMat_iff.mp hP i' l') (isPosMat_iff.mp hΞ i' l')) (Finset.mem_univ i))

private lemma klAtom_le_klDivVec {α : Type*} [Fintype α] {v z : α → ℝ}
    (hv : IsNonnegVec v) (hz : IsPosVec z) (l : α) :
    klAtom (v l) (z l) ≤ klDivVec v z := by
  rw [klDivVec_def]
  exact Finset.single_le_sum (fun l' _ ↦ klAtom_nonneg (isNonnegVec_iff.mp hv l')
    (isPosVec_iff.mp hz l')) (Finset.mem_univ l)

/-- Unconditional existence of a global minimizer of `barycenterPrimalObj` on `Π_r` via
superlinear KL coercivity and compactness on bounded sublevel sets. -/
theorem barycenterPrimal_exists_min [Nonempty ι] [Nonempty κ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) :
    ∃ (QStar : Matrix ι ρ ℝ) (RStar : Matrix κ ρ ℝ) (gStar : ρ → ℝ),
      (QStar, RStar, gStar) ∈ lowRankFactorSet ι κ ρ ∧
      ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
          barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g := by
  obtain ⟨Q₀, R₀, g₀, hζ₀_pos⟩ := exists_posLowRankFactorSet (ι := ι) (κ := κ) (ρ := ρ)
  have hζ₀ : (Q₀, R₀, g₀) ∈ lowRankFactorSet ι κ ρ := (mem_posLowRankFactorSet_iff.mp hζ₀_pos).1
  let M : ℝ := barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q₀ R₀ g₀
  let Bmax : ℝ := ((Finset.univ.sup fun p : ι × ρ ↦ Real.toNNReal (Ξ₁ p.1 p.2) : NNReal) : ℝ) +
    ((Finset.univ.sup fun p : κ × ρ ↦ Real.toNNReal (Ξ₂ p.1 p.2) : NNReal) : ℝ) +
    ((Finset.univ.sup fun l : ρ ↦ Real.toNNReal (ξ₃ l) : NNReal) : ℝ) +
    vecInfNorm g₀ + matInfNorm Q₀ + matInfNorm R₀
  let Rmax : ℝ := max 1 (γ * M + Bmax * (Real.exp 1 - 1) + 1)
  have hRmax_pos : 0 < Rmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let KDom := (ι → ρ → Set.Icc (0 : ℝ) Rmax) × (κ → ρ → Set.Icc (0 : ℝ) Rmax) ×
    (ρ → Set.Icc (0 : ℝ) Rmax)
  let toMatQ : KDom → Matrix ι ρ ℝ := fun x ↦ Matrix.of fun i l ↦ (x.1 i l : ℝ)
  let toMatR : KDom → Matrix κ ρ ℝ := fun x ↦ Matrix.of fun j l ↦ (x.2.1 j l : ℝ)
  let toVecG : KDom → (ρ → ℝ) := fun x l ↦ (x.2.2 l : ℝ)
  let F : KDom → ℝ := fun x ↦
    barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ (toMatQ x) (toMatR x) (toVecG x)
  let S : Set KDom := {x | (∀ l, (toMatQ x).colSum l = toVecG x l) ∧
    (∀ l, (toMatR x).colSum l = toVecG x l)}
  have hS_closed : IsClosed S := by
    have hq : ∀ l : ρ, IsClosed {x : KDom | (toMatQ x).colSum l = toVecG x l} := fun l ↦ by
      refine isClosed_eq ?_ ?_
      · simp only [Matrix.colSum_apply, toMatQ, Matrix.of_apply]
        exact continuous_finsetSum _ fun i _ ↦
          continuous_subtype_val.comp ((continuous_apply l).comp
            ((continuous_apply i).comp continuous_fst))
      · exact continuous_subtype_val.comp ((continuous_apply l).comp
          (continuous_snd.comp continuous_snd))
    have hr : ∀ l : ρ, IsClosed {x : KDom | (toMatR x).colSum l = toVecG x l} := fun l ↦ by
      refine isClosed_eq ?_ ?_
      · simp only [Matrix.colSum_apply, toMatR, Matrix.of_apply]
        exact continuous_finsetSum _ fun j _ ↦
          continuous_subtype_val.comp ((continuous_apply l).comp
            ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
      · exact continuous_subtype_val.comp ((continuous_apply l).comp
          (continuous_snd.comp continuous_snd))
    have hSeq : S = (⋂ l : ρ, {x : KDom | (toMatQ x).colSum l = toVecG x l}) ∩
        (⋂ l : ρ, {x : KDom | (toMatR x).colSum l = toVecG x l}) := by
      ext x
      simp [S]
    rw [hSeq]
    exact (isClosed_iInter hq).inter (isClosed_iInter hr)
  have hS_compact : IsCompact S := hS_closed.isCompact
  have hbound : ∀ {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ},
      (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g ≤ M →
      (∀ i l, Q i l ∈ Set.Icc (0 : ℝ) Rmax) ∧ (∀ j l, R j l ∈ Set.Icc (0 : ℝ) Rmax) ∧
        (∀ l, g l ∈ Set.Icc (0 : ℝ) Rmax) := by
    intro Q R g hζ hleM
    rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
    have hM_nn : 0 ≤ M := (bddBelow_barycenterPrimalObj hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃).1
      Q₀ R₀ g₀ hζ₀
    have hkl_le : (1 / γ) * klDivTuple Q Ξ₁ R Ξ₂ g ξ₃ ≤ M := by
      rw [barycenterPrimalObj_def, marginalPenalty_def, klPenalty_def, klPenalty_def] at hleM
      have hpen : 0 ≤ τ₁ * klDivVec Q.rowSum a + τ₂ * klDivVec R.rowSum b :=
        add_nonneg (mul_nonneg hτ₁ (klDivVec_nonneg (isNonnegVec_rowSum hQ) ha))
          (mul_nonneg hτ₂ (klDivVec_nonneg (isNonnegVec_rowSum hR) hb))
      linarith
    have hklQ_le : klDivMat Q Ξ₁ ≤ γ * M := by
      have h1 : (1 / γ) * klDivMat Q Ξ₁ ≤ M := by
        rw [klDivTuple_def] at hkl_le
        have h2 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hR hΞ₂)
        have h3 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivVec_nonneg hg hξ₃)
        linarith [mul_add (1 / γ) (klDivMat Q Ξ₁) (klDivMat R Ξ₂),
          mul_add (1 / γ) (klDivMat Q Ξ₁ + klDivMat R Ξ₂) (klDivVec g ξ₃)]
      calc klDivMat Q Ξ₁ = γ * ((1 / γ) * klDivMat Q Ξ₁) := by field_simp [hγ.ne']
        _ ≤ γ * M := mul_le_mul_of_nonneg_left h1 hγ.le
    have hklR_le : klDivMat R Ξ₂ ≤ γ * M := by
      have h1 : (1 / γ) * klDivMat R Ξ₂ ≤ M := by
        rw [klDivTuple_def] at hkl_le
        have h2 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hQ hΞ₁)
        have h3 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivVec_nonneg hg hξ₃)
        linarith [mul_add (1 / γ) (klDivMat Q Ξ₁) (klDivMat R Ξ₂),
          mul_add (1 / γ) (klDivMat Q Ξ₁ + klDivMat R Ξ₂) (klDivVec g ξ₃)]
      calc klDivMat R Ξ₂ = γ * ((1 / γ) * klDivMat R Ξ₂) := by field_simp [hγ.ne']
        _ ≤ γ * M := mul_le_mul_of_nonneg_left h1 hγ.le
    have hklg_le : klDivVec g ξ₃ ≤ γ * M := by
      have h1 : (1 / γ) * klDivVec g ξ₃ ≤ M := by
        rw [klDivTuple_def] at hkl_le
        have h2 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hQ hΞ₁)
        have h3 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hR hΞ₂)
        linarith [mul_add (1 / γ) (klDivMat Q Ξ₁ + klDivMat R Ξ₂) (klDivVec g ξ₃)]
      calc klDivVec g ξ₃ = γ * ((1 / γ) * klDivVec g ξ₃) := by field_simp [hγ.ne']
        _ ≤ γ * M := mul_le_mul_of_nonneg_left h1 hγ.le
    have hΞ₁_le : ∀ i l, Ξ₁ i l ≤ Bmax := fun i l ↦ by
      have hpos := (isPosMat_iff.mp hΞ₁ i l).le
      have h1 : Ξ₁ i l ≤
          ((Finset.univ.sup fun p : ι × ρ ↦ Real.toNNReal (Ξ₁ p.1 p.2) : NNReal) : ℝ) := by
        rw [← Real.coe_toNNReal (Ξ₁ i l) hpos, NNReal.coe_le_coe]
        exact Finset.le_sup (f := fun p : ι × ρ ↦ Real.toNNReal (Ξ₁ p.1 p.2))
          (Finset.mem_univ (i, l))
      have h2 : 0 ≤ ((Finset.univ.sup fun p : κ × ρ ↦ Real.toNNReal (Ξ₂ p.1 p.2) : NNReal) :
          ℝ) := NNReal.coe_nonneg _
      have h3 : 0 ≤ ((Finset.univ.sup fun l' : ρ ↦ Real.toNNReal (ξ₃ l') : NNReal) : ℝ) :=
        NNReal.coe_nonneg _
      linarith [vecInfNorm_nonneg g₀, matInfNorm_nonneg Q₀, matInfNorm_nonneg R₀]
    have hΞ₂_le : ∀ j l, Ξ₂ j l ≤ Bmax := fun j l ↦ by
      have hpos := (isPosMat_iff.mp hΞ₂ j l).le
      have h2 : Ξ₂ j l ≤
          ((Finset.univ.sup fun p : κ × ρ ↦ Real.toNNReal (Ξ₂ p.1 p.2) : NNReal) : ℝ) := by
        rw [← Real.coe_toNNReal (Ξ₂ j l) hpos, NNReal.coe_le_coe]
        exact Finset.le_sup (f := fun p : κ × ρ ↦ Real.toNNReal (Ξ₂ p.1 p.2))
          (Finset.mem_univ (j, l))
      have h1 : 0 ≤ ((Finset.univ.sup fun p : ι × ρ ↦ Real.toNNReal (Ξ₁ p.1 p.2) : NNReal) :
          ℝ) := NNReal.coe_nonneg _
      have h3 : 0 ≤ ((Finset.univ.sup fun l' : ρ ↦ Real.toNNReal (ξ₃ l') : NNReal) : ℝ) :=
        NNReal.coe_nonneg _
      linarith [vecInfNorm_nonneg g₀, matInfNorm_nonneg Q₀, matInfNorm_nonneg R₀]
    have hξ₃_le : ∀ l, ξ₃ l ≤ Bmax := fun l ↦ by
      have hpos := (isPosVec_iff.mp hξ₃ l).le
      have h3 : ξ₃ l ≤ ((Finset.univ.sup fun l' : ρ ↦ Real.toNNReal (ξ₃ l') : NNReal) : ℝ) := by
        rw [← Real.coe_toNNReal (ξ₃ l) hpos, NNReal.coe_le_coe]
        exact Finset.le_sup (f := fun l' : ρ ↦ Real.toNNReal (ξ₃ l')) (Finset.mem_univ l)
      have h1 : 0 ≤ ((Finset.univ.sup fun p : ι × ρ ↦ Real.toNNReal (Ξ₁ p.1 p.2) : NNReal) :
          ℝ) := NNReal.coe_nonneg _
      have h2 : 0 ≤ ((Finset.univ.sup fun p : κ × ρ ↦ Real.toNNReal (Ξ₂ p.1 p.2) : NNReal) :
          ℝ) := NNReal.coe_nonneg _
      linarith [vecInfNorm_nonneg g₀, matInfNorm_nonneg Q₀, matInfNorm_nonneg R₀]
    have hexp1 : 0 ≤ Real.exp 1 - 1 := by
      have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith
    refine ⟨fun i l ↦ ⟨isNonnegMat_iff.mp hQ i l, ?_⟩,
      fun j l ↦ ⟨isNonnegMat_iff.mp hR j l, ?_⟩, fun l ↦ ⟨isNonnegVec_iff.mp hg l, ?_⟩⟩
    · have hco := le_klAtom_add_mul_exp_one (isNonnegMat_iff.mp hQ i l) (isPosMat_iff.mp hΞ₁ i l)
      have hkl := (klAtom_le_klDivMat hQ hΞ₁ i l).trans hklQ_le
      have hmul : Ξ₁ i l * (Real.exp 1 - 1) ≤ Bmax * (Real.exp 1 - 1) :=
        mul_le_mul_of_nonneg_right (hΞ₁_le i l) hexp1
      exact (by linarith : Q i l ≤ γ * M + Bmax * (Real.exp 1 - 1) + 1).trans (le_max_right _ _)
    · have hco := le_klAtom_add_mul_exp_one (isNonnegMat_iff.mp hR j l) (isPosMat_iff.mp hΞ₂ j l)
      have hkl := (klAtom_le_klDivMat hR hΞ₂ j l).trans hklR_le
      have hmul : Ξ₂ j l * (Real.exp 1 - 1) ≤ Bmax * (Real.exp 1 - 1) :=
        mul_le_mul_of_nonneg_right (hΞ₂_le j l) hexp1
      exact (by linarith : R j l ≤ γ * M + Bmax * (Real.exp 1 - 1) + 1).trans (le_max_right _ _)
    · have hco := le_klAtom_add_mul_exp_one (isNonnegVec_iff.mp hg l) (isPosVec_iff.mp hξ₃ l)
      have hkl := (klAtom_le_klDivVec hg hξ₃ l).trans hklg_le
      have hmul : ξ₃ l * (Real.exp 1 - 1) ≤ Bmax * (Real.exp 1 - 1) :=
        mul_le_mul_of_nonneg_right (hξ₃_le l) hexp1
      exact (by linarith : g l ≤ γ * M + Bmax * (Real.exp 1 - 1) + 1).trans (le_max_right _ _)
  have hb₀ := hbound hζ₀ le_rfl
  let x₀ : KDom :=
    (fun i l ↦ ⟨Q₀ i l, hb₀.1 i l⟩, fun j l ↦ ⟨R₀ j l, hb₀.2.1 j l⟩, fun l ↦ ⟨g₀ l, hb₀.2.2 l⟩)
  have hcol₀ := (mem_lowRankFactorSet_iff.mp hζ₀).2.2.2
  have hx₀ : x₀ ∈ S := ⟨fun l ↦ congr_fun hcol₀.1 l, fun l ↦ congr_fun hcol₀.2 l⟩
  have hF_cont : Continuous F := by
    have hcQ : ∀ i l, Continuous (fun x : KDom ↦ toMatQ x i l) := fun i l ↦
      continuous_subtype_val.comp ((continuous_apply l).comp
        ((continuous_apply i).comp continuous_fst))
    have hcR : ∀ j l, Continuous (fun x : KDom ↦ toMatR x j l) := fun j l ↦
      continuous_subtype_val.comp ((continuous_apply l).comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd)))
    have hcg : ∀ l, Continuous (fun x : KDom ↦ toVecG x l) := fun l ↦
      continuous_subtype_val.comp ((continuous_apply l).comp
        (continuous_snd.comp continuous_snd))
    have hc_klQ : Continuous (fun x : KDom ↦ klDivMat (toMatQ x) Ξ₁) := by
      simp only [klDivMat_def]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun l _ ↦ ?_
      exact (continuousOn_klAtom_left (isPosMat_iff.mp hΞ₁ i l)).comp_continuous (hcQ i l)
        fun x ↦ (x.1 i l).2.1
    have hc_klR : Continuous (fun x : KDom ↦ klDivMat (toMatR x) Ξ₂) := by
      simp only [klDivMat_def]
      refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦ ?_
      exact (continuousOn_klAtom_left (isPosMat_iff.mp hΞ₂ j l)).comp_continuous (hcR j l)
        fun x ↦ (x.2.1 j l).2.1
    have hc_klg : Continuous (fun x : KDom ↦ klDivVec (toVecG x) ξ₃) := by
      simp only [klDivVec_def]
      exact continuous_finsetSum _ fun l _ ↦
        (continuousOn_klAtom_left (isPosVec_iff.mp hξ₃ l)).comp_continuous (hcg l)
          fun x ↦ (x.2.2 l).2.1
    have hc_rowQ : ∀ i, Continuous (fun x : KDom ↦ (toMatQ x).rowSum i) := fun i ↦ by
      simp only [Matrix.rowSum_apply]
      exact continuous_finsetSum _ fun l _ ↦ hcQ i l
    have hc_rowR : ∀ j, Continuous (fun x : KDom ↦ (toMatR x).rowSum j) := fun j ↦ by
      simp only [Matrix.rowSum_apply]
      exact continuous_finsetSum _ fun l _ ↦ hcR j l
    have hc_penQ : Continuous (fun x : KDom ↦ klDivVec (toMatQ x).rowSum a) := by
      simp only [klDivVec_def]
      exact continuous_finsetSum _ fun i _ ↦
        (continuousOn_klAtom_left (isPosVec_iff.mp ha i)).comp_continuous (hc_rowQ i)
          fun x ↦ by
            rw [Set.mem_Ici, Matrix.rowSum_apply]
            exact Finset.sum_nonneg fun l _ ↦ (x.1 i l).2.1
    have hc_penR : Continuous (fun x : KDom ↦ klDivVec (toMatR x).rowSum b) := by
      simp only [klDivVec_def]
      exact continuous_finsetSum _ fun j _ ↦
        (continuousOn_klAtom_left (isPosVec_iff.mp hb j)).comp_continuous (hc_rowR j)
          fun x ↦ by
            rw [Set.mem_Ici, Matrix.rowSum_apply]
            exact Finset.sum_nonneg fun l _ ↦ (x.2.1 j l).2.1
    simp only [F, barycenterPrimalObj_def, klDivTuple_def, marginalPenalty_def, klPenalty_def]
    exact (continuous_const.mul ((hc_klQ.add hc_klR).add hc_klg)).add
      ((continuous_const.mul hc_penQ).add (continuous_const.mul hc_penR))
  obtain ⟨xStar, hxStar, hxStar_min⟩ := hS_compact.exists_isMinOn ⟨x₀, hx₀⟩ hF_cont.continuousOn
  have hζStar_mem : (toMatQ xStar, toMatR xStar, toVecG xStar) ∈ lowRankFactorSet ι κ ρ :=
    mem_lowRankFactorSet_iff.mpr ⟨
      isNonnegMat_iff.mpr fun i l ↦ (xStar.1 i l).2.1,
      isNonnegMat_iff.mpr fun j l ↦ (xStar.2.1 j l).2.1,
      isNonnegVec_iff.mpr fun l ↦ (xStar.2.2 l).2.1,
      funext hxStar.1, funext hxStar.2⟩
  refine ⟨toMatQ xStar, toMatR xStar, toVecG xStar, hζStar_mem, fun Q R g hζ ↦ ?_⟩
  by_cases hleM : barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g ≤ M
  · have hbd := hbound hζ hleM
    let x : KDom :=
      (fun i l ↦ ⟨Q i l, hbd.1 i l⟩, fun j l ↦ ⟨R j l, hbd.2.1 j l⟩, fun l ↦ ⟨g l, hbd.2.2 l⟩)
    have hcol := (mem_lowRankFactorSet_iff.mp hζ).2.2.2
    have hx : x ∈ S := ⟨fun l ↦ congr_fun hcol.1 l, fun l ↦ congr_fun hcol.2 l⟩
    have hQeq : toMatQ x = Q := by ext i l; rfl
    have hReq : toMatR x = R := by ext j l; rfl
    have hgeq : toVecG x = g := rfl
    have hmin := hxStar_min hx
    change F xStar ≤ F x at hmin
    dsimp only [F] at hmin
    rwa [hQeq, hReq, hgeq] at hmin
  · have hM_lt : M < barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g := lt_of_not_ge hleM
    have hFx₀ : F xStar ≤ F x₀ := hxStar_min hx₀
    have hQeq₀ : toMatQ x₀ = Q₀ := by ext i l; rfl
    have hReq₀ : toMatR x₀ = R₀ := by ext j l; rfl
    have hgeq₀ : toVecG x₀ = g₀ := rfl
    have hle₀ : F xStar ≤ M := by
      calc F xStar ≤ F x₀ := hFx₀
        _ = M := by simp only [F, hQeq₀, hReq₀, hgeq₀, M]
    exact hle₀.trans hM_lt.le

/-! ### 2. Strict Interior Positivity of the Primal Minimizer -/

private lemma klDivMat_combo_zero_entry_le {α β : Type*} [Fintype α] [Fintype β]
    {P R Ξ : Matrix α β ℝ} (hP : IsNonnegMat P) (hR : IsPosMat R) (hΞ : IsPosMat Ξ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i₀ : α) (l₀ : β) (hzero : P i₀ l₀ = 0) :
    klDivMat (Matrix.of fun i l ↦ (1 - t) * P i l + t * R i l) Ξ - klDivMat P Ξ ≤
      t * (klDivMat R Ξ - klDivMat P Ξ + R i₀ l₀ * Real.log t) := by
  classical
  let Pt := Matrix.of fun i l ↦ (1 - t) * P i l + t * R i l
  have hterm : ∀ i l, klAtom (Pt i l) (Ξ i l) - klAtom (P i l) (Ξ i l) ≤
      t * (klAtom (R i l) (Ξ i l) - klAtom (P i l) (Ξ i l)) +
        (if i = i₀ ∧ l = l₀ then t * R i₀ l₀ * Real.log t else 0) := by
    intro i l
    by_cases h : i = i₀ ∧ l = l₀
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      have hPt : Pt i l = t * R i l := by simp [Pt, hzero]
      by_cases ht_eq : t = 0
      · subst ht_eq
        simp [Pt, hzero]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        rw [hPt, hzero, klAtom_mul_sub_zero (isPosMat_iff.mp hR i l) (isPosMat_iff.mp hΞ i l)
          ht_pos, klAtom_zero_left, klAtom_eq_mul_log_sub (isPosMat_iff.mp hR i l)
          (isPosMat_iff.mp hΞ i l), Real.log_div (isPosMat_iff.mp hR i l).ne'
          (isPosMat_iff.mp hΞ i l).ne']
        exact le_of_eq (by ring)
    · simp only [h, ↓reduceIte, add_zero]
      exact klAtom_convex_combo_sub_le (isNonnegMat_iff.mp hP i l)
        (isPosMat_iff.mp hR i l).le (isPosMat_iff.mp hΞ i l) ht0 ht1
  have hsum : ∑ i, ∑ l, (klAtom (Pt i l) (Ξ i l) - klAtom (P i l) (Ξ i l)) ≤
      ∑ i, ∑ l, (t * (klAtom (R i l) (Ξ i l) - klAtom (P i l) (Ξ i l)) +
        (if i = i₀ ∧ l = l₀ then t * R i₀ l₀ * Real.log t else 0)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hterm i l
  have hdelta : (∑ i : α, ∑ l : β,
      (if i = i₀ ∧ l = l₀ then t * R i₀ l₀ * Real.log t else 0)) = t * R i₀ l₀ * Real.log t := by
    have hinner : ∀ i : α, (∑ l : β, if i = i₀ ∧ l = l₀ then t * R i₀ l₀ * Real.log t else 0) =
        if i = i₀ then t * R i₀ l₀ * Real.log t else 0 := fun i ↦ by
      by_cases hi : i = i₀ <;> simp [hi]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [klDivMat_def, ← Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hdelta] at hsum ⊢
  linarith

private lemma klDivVec_combo_zero_entry_le {α : Type*} [Fintype α]
    {v r z : α → ℝ} (hv : IsNonnegVec v) (hr : IsPosVec r) (hz : IsPosVec z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (l₀ : α) (hzero : v l₀ = 0) :
    klDivVec (fun l ↦ (1 - t) * v l + t * r l) z - klDivVec v z ≤
      t * (klDivVec r z - klDivVec v z + r l₀ * Real.log t) := by
  classical
  let vt : α → ℝ := fun l ↦ (1 - t) * v l + t * r l
  have hterm : ∀ l, klAtom (vt l) (z l) - klAtom (v l) (z l) ≤
      t * (klAtom (r l) (z l) - klAtom (v l) (z l)) +
        (if l = l₀ then t * r l₀ * Real.log t else 0) := by
    intro l
    by_cases h : l = l₀
    · subst h
      simp only [↓reduceIte]
      have hvt : vt l = t * r l := by simp [vt, hzero]
      by_cases ht_eq : t = 0
      · subst ht_eq
        simp [vt, hzero]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        rw [hvt, hzero, klAtom_mul_sub_zero (isPosVec_iff.mp hr l) (isPosVec_iff.mp hz l)
          ht_pos, klAtom_zero_left, klAtom_eq_mul_log_sub (isPosVec_iff.mp hr l)
          (isPosVec_iff.mp hz l), Real.log_div (isPosVec_iff.mp hr l).ne'
          (isPosVec_iff.mp hz l).ne']
        exact le_of_eq (by ring)
    · simp only [h, ↓reduceIte, add_zero]
      exact klAtom_convex_combo_sub_le (isNonnegVec_iff.mp hv l)
        (isPosVec_iff.mp hr l).le (isPosVec_iff.mp hz l) ht0 ht1
  have hsum : ∑ l, (klAtom (vt l) (z l) - klAtom (v l) (z l)) ≤
      ∑ l, (t * (klAtom (r l) (z l) - klAtom (v l) (z l)) +
        (if l = l₀ then t * r l₀ * Real.log t else 0)) :=
    Finset.sum_le_sum fun l _ ↦ hterm l
  simp only [klDivVec_def, ← Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum ⊢
  linarith

private lemma klDivMat_combo_le {α β : Type*} [Fintype α] [Fintype β]
    {P R Ξ : Matrix α β ℝ} (hP : IsNonnegMat P) (hR : IsNonnegMat R) (hΞ : IsPosMat Ξ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    klDivMat (Matrix.of fun i l ↦ (1 - t) * P i l + t * R i l) Ξ - klDivMat P Ξ ≤
      t * (klDivMat R Ξ - klDivMat P Ξ) := by
  simp only [klDivMat_def, Matrix.of_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦
    klAtom_convex_combo_sub_le (isNonnegMat_iff.mp hP i l) (isNonnegMat_iff.mp hR i l)
      (isPosMat_iff.mp hΞ i l) ht0 ht1

private lemma klDivVec_combo_le {α : Type*} [Fintype α]
    {v r z : α → ℝ} (hv : IsNonnegVec v) (hr : IsNonnegVec r) (hz : IsPosVec z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    klDivVec (fun l ↦ (1 - t) * v l + t * r l) z - klDivVec v z ≤
      t * (klDivVec r z - klDivVec v z) := by
  simp only [klDivVec_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦
    klAtom_convex_combo_sub_le (isNonnegVec_iff.mp hv l) (isNonnegVec_iff.mp hr l)
      (isPosVec_iff.mp hz l) ht0 ht1

private lemma barycenterPrimal_min_combo_absurd
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (_hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (_hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (_hξ₃ : IsPosVec ξ₃)
    {QStar QPos : Matrix ι ρ ℝ} {RStar RPos : Matrix κ ρ ℝ} {gStar gPos : ρ → ℝ}
    (hζStar : (QStar, RStar, gStar) ∈ lowRankFactorSet ι κ ρ)
    (hζPos : (QPos, RPos, gPos) ∈ lowRankFactorSet ι κ ρ)
    (hmin : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g)
    {t eQ eR eg : ℝ} (ht_pos : 0 < t) (ht1 : t ≤ 1)
    (h1 : klDivMat (Matrix.of fun i l ↦ (1 - t) * QStar i l + t * QPos i l) Ξ₁ -
        klDivMat QStar Ξ₁ ≤ t * (klDivMat QPos Ξ₁ - klDivMat QStar Ξ₁ + eQ))
    (h2 : klDivMat (Matrix.of fun j l ↦ (1 - t) * RStar j l + t * RPos j l) Ξ₂ -
        klDivMat RStar Ξ₂ ≤ t * (klDivMat RPos Ξ₂ - klDivMat RStar Ξ₂ + eR))
    (h3 : klDivVec (fun l ↦ (1 - t) * gStar l + t * gPos l) ξ₃ - klDivVec gStar ξ₃ ≤
        t * (klDivVec gPos ξ₃ - klDivVec gStar ξ₃ + eg))
    (hneg : (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QPos RPos gPos -
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar) +
        (1 / γ) * (eQ + eR + eg) < 0) : False := by
  rcases mem_lowRankFactorSet_iff.mp hζStar with ⟨hQ, hR, hg, hcolQ, hcolR⟩
  rcases mem_lowRankFactorSet_iff.mp hζPos with ⟨hQPos, hRPos, hgPos, hcolQPos, hcolRPos⟩
  let Qt : Matrix ι ρ ℝ := Matrix.of fun i l ↦ (1 - t) * QStar i l + t * QPos i l
  let Rt : Matrix κ ρ ℝ := Matrix.of fun j l ↦ (1 - t) * RStar j l + t * RPos j l
  let gt : ρ → ℝ := fun l ↦ (1 - t) * gStar l + t * gPos l
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hζt : (Qt, Rt, gt) ∈ lowRankFactorSet ι κ ρ := by
    refine mem_lowRankFactorSet_iff.mpr ⟨
      isNonnegMat_iff.mpr fun i l ↦
        add_nonneg (mul_nonneg h1t (isNonnegMat_iff.mp hQ i l))
          (mul_nonneg ht_pos.le (isNonnegMat_iff.mp hQPos i l)),
      isNonnegMat_iff.mpr fun j l ↦
        add_nonneg (mul_nonneg h1t (isNonnegMat_iff.mp hR j l))
          (mul_nonneg ht_pos.le (isNonnegMat_iff.mp hRPos j l)),
      isNonnegVec_iff.mpr fun l ↦
        add_nonneg (mul_nonneg h1t (isNonnegVec_iff.mp hg l))
          (mul_nonneg ht_pos.le (isNonnegVec_iff.mp hgPos l)), ?_, ?_⟩
    · funext l
      calc Qt.colSum l = ∑ i, Qt i l := Matrix.colSum_apply Qt l
        _ = ∑ i, ((1 - t) * QStar i l + t * QPos i l) :=
          Finset.sum_congr rfl fun i _ ↦ Matrix.of_apply _ i l
        _ = (1 - t) * QStar.colSum l + t * QPos.colSum l := by
          simp only [Matrix.colSum_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = gt l := by rw [hcolQ, hcolQPos]
    · funext l
      calc Rt.colSum l = ∑ j, Rt j l := Matrix.colSum_apply Rt l
        _ = ∑ j, ((1 - t) * RStar j l + t * RPos j l) :=
          Finset.sum_congr rfl fun j _ ↦ Matrix.of_apply _ j l
        _ = (1 - t) * RStar.colSum l + t * RPos.colSum l := by
          simp only [Matrix.colSum_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = gt l := by rw [hcolR, hcolRPos]
  have hrowQ : Qt.rowSum = fun i ↦ (1 - t) * QStar.rowSum i + t * QPos.rowSum i := by
    funext i
    simp only [Matrix.rowSum_apply, Qt, Matrix.of_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hrowR : Rt.rowSum = fun j ↦ (1 - t) * RStar.rowSum j + t * RPos.rowSum j := by
    funext j
    simp only [Matrix.rowSum_apply, Rt, Matrix.of_apply, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have h4 := klDivVec_combo_le (isNonnegVec_rowSum hQ) (isNonnegVec_rowSum hQPos) ha ht_pos.le ht1
  rw [← hrowQ] at h4
  have h5 := klDivVec_combo_le (isNonnegVec_rowSum hR) (isNonnegVec_rowSum hRPos) hb ht_pos.le ht1
  rw [← hrowR] at h5
  have hmin_t := hmin Qt Rt gt hζt
  have hg_inv : 0 ≤ 1 / γ := one_div_nonneg.mpr hγ.le
  have s1 := mul_le_mul_of_nonneg_left h1 hg_inv
  have s2 := mul_le_mul_of_nonneg_left h2 hg_inv
  have s3 := mul_le_mul_of_nonneg_left h3 hg_inv
  have s4 := mul_le_mul_of_nonneg_left h4 hτ₁
  have s5 := mul_le_mul_of_nonneg_left h5 hτ₂
  simp only [barycenterPrimalObj_def, klDivTuple_def, marginalPenalty_def, klPenalty_def]
    at hmin_t hneg
  have hlt := mul_neg_of_pos_of_neg ht_pos hneg
  linarith

/-- Any global minimizer of `barycenterPrimalObj` on `Π_r` lies in the strictly positive
interior `Π_r⁺`. -/
theorem barycenterPrimal_min_isPos [Nonempty ι] [Nonempty κ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    {QStar : Matrix ι ρ ℝ} {RStar : Matrix κ ρ ℝ} {gStar : ρ → ℝ}
    (hζStar : (QStar, RStar, gStar) ∈ lowRankFactorSet ι κ ρ)
    (hmin : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g) :
    (QStar, RStar, gStar) ∈ posLowRankFactorSet ι κ ρ := by
  classical
  obtain ⟨QPos, RPos, gPos, hζPos_mem⟩ := exists_posLowRankFactorSet (ι := ι) (κ := κ) (ρ := ρ)
  rcases mem_posLowRankFactorSet_iff.mp hζPos_mem with ⟨hζPos, hQPos, hRPos, hgPos⟩
  rcases mem_lowRankFactorSet_iff.mp hζStar with ⟨hQ, hR, hg, _, _⟩
  let Δ : ℝ := barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QPos RPos gPos -
    barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar
  have choose_t_lt : ∀ r₀ > 0, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Δ + (1 / γ) * (r₀ * Real.log t) < 0 := by
    intro r₀ hr₀
    let t := min ((1 : ℝ) / 2) (Real.exp (-((Δ + 1) * γ / r₀)))
    have ht_pos : 0 < t := lt_min (by norm_num) (Real.exp_pos _)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hlog : Real.log t ≤ -((Δ + 1) * γ / r₀) := by
      have := Real.log_le_log ht_pos (min_le_right ((1 : ℝ) / 2) _)
      rwa [Real.log_exp] at this
    have hc_pos : 0 < (1 / γ) * r₀ := mul_pos (one_div_pos.mpr hγ) hr₀
    have hmul : (1 / γ) * (r₀ * Real.log t) ≤ -(Δ + 1) := by
      calc (1 / γ) * (r₀ * Real.log t) = ((1 / γ) * r₀) * Real.log t := by ring
        _ ≤ ((1 / γ) * r₀) * (-((Δ + 1) * γ / r₀)) := mul_le_mul_of_nonneg_left hlog hc_pos.le
        _ = -(Δ + 1) := by field_simp [hγ.ne', hr₀.ne']
    exact ⟨t, ht_pos, ht1, by linarith⟩
  have hQ_pos : IsPosMat QStar := isPosMat_iff.mpr fun i₀ l₀ ↦ by
    by_contra hle
    have hz : QStar i₀ l₀ = 0 := le_antisymm (not_lt.mp hle) (isNonnegMat_iff.mp hQ i₀ l₀)
    obtain ⟨t, ht_pos, ht1, hneg⟩ := choose_t_lt (QPos i₀ l₀) (isPosMat_iff.mp hQPos i₀ l₀)
    exact barycenterPrimal_min_combo_absurd hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hζStar hζPos hmin
      ht_pos ht1 (eR := 0) (eg := 0)
      (klDivMat_combo_zero_entry_le hQ hQPos hΞ₁ ht_pos.le ht1 i₀ l₀ hz)
      (by rw [add_zero]; exact klDivMat_combo_le hR hRPos.isNonnegMat hΞ₂ ht_pos.le ht1)
      (by rw [add_zero]; exact klDivVec_combo_le hg hgPos.isNonnegVec hξ₃ ht_pos.le ht1)
      (by simpa [Δ] using hneg)
  have hR_pos : IsPosMat RStar := isPosMat_iff.mpr fun j₀ l₀ ↦ by
    by_contra hle
    have hz : RStar j₀ l₀ = 0 := le_antisymm (not_lt.mp hle) (isNonnegMat_iff.mp hR j₀ l₀)
    obtain ⟨t, ht_pos, ht1, hneg⟩ := choose_t_lt (RPos j₀ l₀) (isPosMat_iff.mp hRPos j₀ l₀)
    exact barycenterPrimal_min_combo_absurd hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hζStar hζPos hmin
      ht_pos ht1 (eQ := 0) (eg := 0)
      (by rw [add_zero]; exact klDivMat_combo_le hQ hQPos.isNonnegMat hΞ₁ ht_pos.le ht1)
      (klDivMat_combo_zero_entry_le hR hRPos hΞ₂ ht_pos.le ht1 j₀ l₀ hz)
      (by rw [add_zero]; exact klDivVec_combo_le hg hgPos.isNonnegVec hξ₃ ht_pos.le ht1)
      (by simpa [Δ] using hneg)
  have hg_pos : IsPosVec gStar := isPosVec_iff.mpr fun l₀ ↦ by
    by_contra hle
    have hz : gStar l₀ = 0 := le_antisymm (not_lt.mp hle) (isNonnegVec_iff.mp hg l₀)
    obtain ⟨t, ht_pos, ht1, hneg⟩ := choose_t_lt (gPos l₀) (isPosVec_iff.mp hgPos l₀)
    exact barycenterPrimal_min_combo_absurd hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hζStar hζPos hmin
      ht_pos ht1 (eQ := 0) (eR := 0)
      (by rw [add_zero]; exact klDivMat_combo_le hQ hQPos.isNonnegMat hΞ₁ ht_pos.le ht1)
      (by rw [add_zero]; exact klDivMat_combo_le hR hRPos.isNonnegMat hΞ₂ ht_pos.le ht1)
      (klDivVec_combo_zero_entry_le hg hgPos hξ₃ ht_pos.le ht1 l₀ hz)
      (by simpa [Δ] using hneg)
  exact mem_posLowRankFactorSet_iff.mpr ⟨hζStar, hQ_pos, hR_pos, hg_pos⟩

end PrimalAttainment

end Papers.arxiv_2305_19727
