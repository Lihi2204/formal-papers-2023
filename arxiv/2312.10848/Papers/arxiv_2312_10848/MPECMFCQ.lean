module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaru Qian, Qingna Li, Alain Zemkoho,
   "Global relaxation-based LP-Newton method for multiple hyperparameter selection in support
   vector classification with feature selection", arXiv:2312.10848,
   https://arxiv.org/abs/2312.10848. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.MPEC
public import Papers.arxiv_2312_10848.IndexPartition
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# MPEC-MFCQ Qualification for Bilevel SVC with Feature Selection

Formalization of the main MPEC-MFCQ sufficiency and active row-rank theorems in Section 2 and
Appendix A of Qian, Li, and Zemkoho (`arXiv:2312.10848`) under standard Lean axioms:

1. **Active training margin Gram submatrix `B̄`**: `SVCProblem.bBarMatrix`, `bBarMatrix_apply`,
   positive semidefiniteness `bBarMatrix_posSemidef`, and strict regularization bound
   `c_pos_of_isFeasible_of_nonboundary_of_strict_wbar`.
2. **MPEC-MFCQ qualification (`Theorem 1`)**: under `C_lb < C_ub`, `w̄_lb < w̄_ub`, validation
   non-boundary `x_iᵀ w^t ≠ 0`, strict feature bounds `-w̄ < w^t < w̄`, and `bBarMatrix.PosDef`,
   any feasible point satisfies `Optimization.MPEC.HasRelaxedMPECMFCQ`
   (`SVCProblem.hasRelaxedMPECMFCQ_toCompactMPEC_of_strict_bounds_of_posDef`), and when `I_{GH} = ∅`
   satisfies `Optimization.MPEC.HasMPECMFCQ`
   (`SVCProblem.hasMPECMFCQ_of_strict_bounds_of_posDef_of_iGHSet_eq_empty`).
3. **Full row-rank criterion (`Proposition 1`)**: linear independence of active training margin rows
   `B_{(Λ_1 ∪ Λ_3, ·)}` implies positive definiteness of `bBarMatrix`
   (`SVCProblem.bBarMatrix_posDef_of_linearIndependent_rows`).

## Main declarations

- `Papers.arxiv_2312_10848.SVCProblem.bBarMatrix`
- `Papers.arxiv_2312_10848.SVCProblem.bBarMatrix_posSemidef`
- `Papers.arxiv_2312_10848.SVCProblem.c_pos_of_isFeasible_of_nonboundary_of_strict_wbar`
- `Papers.arxiv_2312_10848.SVCProblem.hasRelaxedMPECMFCQ_toCompactMPEC_of_strict_bounds_of_posDef`
- `Papers.arxiv_2312_10848.SVCProblem.hasMPECMFCQ_of_strict_bounds_of_posDef_of_iGHSet_eq_empty`
- `Papers.arxiv_2312_10848.SVCProblem.bBarMatrix_posDef_of_linearIndependent_rows`

## Source correspondence

Anchored to `main.tex` (`arXiv:2312.10848`, Section 2 and
Appendix A):

- `\label{thr1}` (lines 525–535, 1898–2160): `SVCProblem.bBarMatrix`,
  `SVCProblem.c_pos_of_isFeasible_of_nonboundary_of_strict_wbar`,
  `SVCProblem.hasRelaxedMPECMFCQ_toCompactMPEC_of_strict_bounds_of_posDef`,
  `SVCProblem.hasMPECMFCQ_of_strict_bounds_of_posDef_of_iGHSet_eq_empty`.
- `\label{propsition_rank}` (lines 585–598): `SVCProblem.bBarMatrix_posSemidef`,
  `SVCProblem.bBarMatrix_posDef_of_linearIndependent_rows`.

## Formalization Notes

In `\label{thr1}` (`main.tex:525–535`), eliminating active box multipliers on `C` and `w̄`
requires non-degenerate bounds `C_lb < C_ub` and `w̄_lb < w̄_ub` alongside the standing validation
non-boundary condition `x_iᵀ w^t ≠ 0` (`0 < K`, `0 < m1`), and the biactive complementarity
gradients `I_{GH}` enter `V_a` (`HasRelaxedMPECMFCQ` of `\label{def1}`) rather than `V_b`.
Counterexamples are formalized in `Papers/arxiv_2312_10848/MPECMFCQExamples.lean`.
-/

public section

namespace Papers.arxiv_2312_10848

open Optimization Matrix
open scoped BigOperators

section MainTheorems
namespace SVCProblem
variable {K n m1 m2 : ℕ}

/-- Principal submatrix `B̄ = (B Bᵀ)_{Λ_1 ∪ Λ_3, Λ_1 ∪ Λ_3}` on active training margin indices. -/
@[expose]
noncomputable def bBarMatrix (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    Matrix (P.activeTrainMarginSet v) (P.activeTrainMarginSet v) ℝ :=
  (P.matB * (P.matB)ᵀ).submatrix Subtype.val Subtype.val

@[simp, grind =]
lemma bBarMatrix_apply (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (r₁ r₂ : P.activeTrainMarginSet v) :
    P.bBarMatrix v r₁ r₂ = (P.matB * (P.matB)ᵀ) r₁.1 r₂.1 := rfl

/-- `B̄ = (B Bᵀ)_{Λ_1 ∪ Λ_3, Λ_1 ∪ Λ_3}` is always positive semidefinite. -/
theorem bBarMatrix_posSemidef (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2) :
    (P.bBarMatrix v).PosSemidef :=
  (Matrix.posSemidef_self_mul_conjTranspose P.matB).submatrix Subtype.val

private lemma comp_or (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v) (c : MPECCompIdx K n m1 m2) :
    P.toCompactMPEC.compG c v = 0 ∨ P.toCompactMPEC.compH c v = 0 := mul_eq_zero.mp (hv.2.2.2 c)

/-- Under `0 < K`, `0 < m1`, strict feature bounds `-w̄ < w^t < w̄`, and the validation non-boundary
condition, any feasible point of `P.toCompactMPEC` satisfies `0 < C`. -/
theorem c_pos_of_isFeasible_of_nonboundary_of_strict_wbar (P : SVCProblem K n m1 m2)
    (hK : 0 < K) (hm1 : 0 < m1) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0)
    (hwStrict : ∀ (t : Fin K) (j : Fin n),
      -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j) :
    0 < v .C := by
  have hC_ge_lb : P.cLb ≤ v .C := by
    have := hv.1 .cLower; simp only [toCompactMPEC_ineqCon_cLower] at this; linarith
  refine lt_of_le_of_ne (P.cLb_nonneg.trans hC_ge_lb) fun hC0 ↦ ?_
  let t₀ : Fin K := ⟨0, hK⟩; let i₀ : Fin m1 := ⟨0, hm1⟩
  have hα0 : ∀ k : Fin m2, v (.alpha t₀ k) = 0 := fun k ↦ by
    have h1 : 0 ≤ v (.alpha t₀ k) := by simpa using hv.2.2.1 (.part3 t₀ k)
    have h2 : 0 ≤ v .C - v (.alpha t₀ k) := by simpa using hv.2.1 (.part4 t₀ k)
    linarith
  have hβ0 : ∀ j : Fin n, v (.beta t₀ j) = 0 := fun j ↦ by
    have hpos : 0 < P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j + v (.wbar j) := by
      have := (hwStrict t₀ j).1; simp only [MPECVar.wbar_apply] at this; linarith
    simpa using (P.comp_or hv (.part5 t₀ j)).resolve_left (by simpa using hpos.ne')
  have hγ0 : ∀ j : Fin n, v (.gamma t₀ j) = 0 := fun j ↦ by
    have hpos : 0 < -P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) j + v (.wbar j) := by
      have := (hwStrict t₀ j).2; simp only [MPECVar.wbar_apply] at this; linarith
    simpa using (P.comp_or hv (.part6 t₀ j)).resolve_left (by simpa using hpos.ne')
  have hw0 : P.wHat t₀ (v.alpha t₀) (v.beta t₀) (v.gamma t₀) = 0 := by
    ext j; simp [wHat_apply, hα0, hβ0, hγ0]
  exact hnb t₀ i₀ (by simp [hw0])

private lemma dotProduct_piSingle_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (idx : ι) : r ⬝ᵥ Pi.single idx (1 : ℝ) = r idx := by
  simp [dotProduct, Pi.single_apply]

private lemma not_mem_iH_of_iG {E ι₁ ι₂ : Type*} {M : MPEC E ι₁ ι₂} {v : E} {c : ι₂}
    (h : c ∈ M.iGSet v) : c ∉ M.iHSet v := fun h' ↦ h'.1.ne' h.1

private lemma sum_set_mul_ite {α : Type*} [DecidableEq α] {S : Set α} [Fintype S] (f : S → ℝ)
    (g : α → ℝ) (c₀ : α) (val : ℝ) (h1 : g c₀ = val) (h0 : ∀ c ∈ S, c ≠ c₀ → g c = 0) :
    (∑ r : S, f r * g r.1) = val * (∑ r : S, if r.1 = c₀ then f r else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hc : r.1 = c₀
  · simp [hc, h1, mul_comm]
  · simp [hc, h0 r.1 r.2 hc]

private lemma sum_ite_eq_single {α : Type*} [DecidableEq α] (S : Set α) [Fintype S] (f : S → ℝ)
    (a₀ : α) (ha₀ : a₀ ∈ S) : (∑ r : S, if r.1 = a₀ then f r else 0) = f ⟨a₀, ha₀⟩ := by
  rw [Finset.sum_eq_single ⟨a₀, ha₀⟩]
  · simp
  · intro r _ hr; exact ite_eq_right fun heq ↦ absurd (Subtype.ext heq) hr
  · intro hn; exact absurd (Finset.mem_univ _) hn

private lemma sum_ite_eq_zero {α : Type*} [DecidableEq α] (S : Set α) [Fintype S] (f : S → ℝ)
    (a₀ : α) (ha₀ : a₀ ∉ S) : (∑ r : S, if r.1 = a₀ then f r else 0) = 0 :=
  Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun heq ↦ absurd (heq ▸ r.2) ha₀

private lemma sum_igSet_mul_matR (P : SVCProblem K n m1 m2) {v : MPECVar K n m1 m2}
    [Fintype (P.toCompactMPEC.igSet v)]
    (ag : P.toCompactMPEC.igSet v → ℝ) (idx : MPECVarIdx K n m1 m2) :
    (∑ j : P.toCompactMPEC.igSet v, ag j * compactMatR K n m1 m2 j.1 idx) =
      match idx with
      | .C => (∑ j : P.toCompactMPEC.igSet v, if j.1 = .cLower then ag j else 0) -
          (∑ j : P.toCompactMPEC.igSet v, if j.1 = .cUpper then ag j else 0)
      | .wbar k =>
          (∑ j : P.toCompactMPEC.igSet v, if j.1 = .wbarLower k then ag j else 0) -
          (∑ j : P.toCompactMPEC.igSet v, if j.1 = .wbarUpper k then ag j else 0)
      | _ => 0 := by
  cases idx with
  | C =>
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [compactMatR_apply]; cases j.1 <;> simp
  | wbar k =>
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [compactMatR_apply]
    cases j.1 with
    | wbarUpper j' => by_cases h : j' = k <;> simp [h]
    | wbarLower j' => by_cases h : j' = k <;> simp [h]
    | _ => simp
  | zeta _ _ | z _ _ | alpha _ _ | xi _ _ | beta _ _ | gamma _ _ =>
    exact Finset.sum_eq_zero fun j _ ↦ by rw [compactMatR_apply]; cases j.1 <;> simp

private lemma psi2_disjoint_psi3 {P : SVCProblem K n m1 m2} {v : MPECVar K n m1 m2}
    (t : Fin K) (i : Fin m1) : ¬ ((t, i) ∈ P.Psi2Set v ∧ (t, i) ∈ P.Psi3Set v) := by
  rintro ⟨h2, h3⟩
  rw [mem_psi2Set_iff] at h2; rw [mem_psi3Set_iff] at h3; linarith

private lemma beta_gamma_zero_of_strict {P : SVCProblem K n m1 m2} {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hwStrict : ∀ (t : Fin K) (j : Fin n),
      -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j) :
    (∀ t j, v (.beta t j) = 0) ∧ (∀ t j, v (.gamma t j) = 0) := by
  refine ⟨fun t j ↦ ?_, fun t j ↦ ?_⟩
  · have hpos : 0 < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j) := by
      have := (hwStrict t j).1; simp only [MPECVar.wbar_apply] at this; linarith
    simpa using (P.comp_or hv (.part5 t j)).resolve_left (by simpa using hpos.ne')
  · have hpos : 0 < -P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j + v (.wbar j) := by
      have := (hwStrict t j).2; simp only [MPECVar.wbar_apply] at this; linarith
    simpa using (P.comp_or hv (.part6 t j)).resolve_left (by simpa using hpos.ne')

private lemma part56_sets_eq_of_strict {P : SVCProblem K n m1 m2} {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hwStrict : ∀ (t : Fin K) (j : Fin n),
      -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j) :
    (∀ t j, MPECCompIdx.part5 t j ∉ P.toCompactMPEC.iGSet v ∧
      MPECCompIdx.part5 t j ∉ P.toCompactMPEC.iGHSet v ∧
      MPECCompIdx.part5 t j ∈ P.toCompactMPEC.iHSet v) ∧
    (∀ t j, MPECCompIdx.part6 t j ∉ P.toCompactMPEC.iGSet v ∧
      MPECCompIdx.part6 t j ∉ P.toCompactMPEC.iGHSet v ∧
      MPECCompIdx.part6 t j ∈ P.toCompactMPEC.iHSet v) := by
  obtain ⟨hβ, hγ⟩ := beta_gamma_zero_of_strict hv hwStrict
  refine ⟨fun t j ↦ ?_, fun t j ↦ ?_⟩
  · have hG : 0 < P.toCompactMPEC.compG (.part5 t j) v := by
      simp only [toCompactMPEC_compG_part5]; have := (hwStrict t j).1
      simp only [MPECVar.wbar_apply] at this; linarith
    exact ⟨fun h ↦ hG.ne' h.1, fun h ↦ hG.ne' h.1, ⟨hG, by simp [hβ t j]⟩⟩
  · have hG : 0 < P.toCompactMPEC.compG (.part6 t j) v := by
      simp only [toCompactMPEC_compG_part6]; have := (hwStrict t j).2
      simp only [MPECVar.wbar_apply] at this; linarith
    exact ⟨fun h ↦ hG.ne' h.1, fun h ↦ hG.ne' h.1, ⟨hG, by simp [hγ t j]⟩⟩

private lemma part12_sets_char {P : SVCProblem K n m1 m2} {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0) :
    (∀ t i, MPECCompIdx.part1 t i ∉ P.toCompactMPEC.iGHSet v) ∧
    (∀ t i, MPECCompIdx.part2 t i ∉ P.toCompactMPEC.iGHSet v) ∧
    (∀ t i, MPECCompIdx.part1 t i ∈ P.toCompactMPEC.iHSet v ↔ (t, i) ∈ P.Psi2Set v) ∧
    (∀ t i, MPECCompIdx.part2 t i ∈ P.toCompactMPEC.iHSet v ↔ (t, i) ∈ P.Psi2Set v) ∧
    (∀ t i, MPECCompIdx.part1 t i ∈ P.toCompactMPEC.iGSet v ↔ (t, i) ∈ P.Psi3Set v) ∧
    (∀ t i, MPECCompIdx.part2 t i ∈ P.toCompactMPEC.iGSet v ↔ (t, i) ∈ P.Psi3Set v) := by
  refine ⟨fun t i h ↦ ?_, fun t i h ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_, fun t i ↦ ?_,
    fun t i ↦ ?_⟩
  · have : (t, i) ∈ P.iGH1Set v := h; rw [P.iGH1Set_eq_empty hv hnb] at this; exact this
  · have : (t, i) ∈ P.iGH2Set v := h; rw [P.iGH2Set_eq_empty hv hnb] at this; exact this
  · change (t, i) ∈ P.iH1Set v ↔ _; rw [P.iH1Set_eq_psi2Set hv]
  · change (t, i) ∈ P.iH2Set v ↔ _; rw [P.iH2Set_eq_psi2Set hv hnb]
  · change (t, i) ∈ P.iG1Set v ↔ _; rw [P.iG1Set_eq_psi3Set hv hnb]
  · change (t, i) ∈ P.iG2Set v ↔ _; rw [P.iG2Set_eq_psi3Set hv]

private lemma sum_set_split_part34 (S : Set (MPECCompIdx K n m1 m2))
    [DecidablePred (· ∈ S)] [Fintype S] (f : S → ℝ) (g : MPECCompIdx K n m1 m2 → ℝ)
    (h1256 : ∀ r : S, (∀ t i, f r * g r.1 = 0 ∨ r.1 ≠ .part1 t i) ∧
      (∀ t i, f r * g r.1 = 0 ∨ r.1 ≠ .part2 t i) ∧
      (∀ t j, f r * g r.1 = 0 ∨ r.1 ≠ .part5 t j) ∧
      (∀ t j, f r * g r.1 = 0 ∨ r.1 ≠ .part6 t j)) :
    (∑ r : S, f r * g r.1) =
      (∑ p : Fin K × Fin m2,
        if h : MPECCompIdx.part3 p.1 p.2 ∈ S then f ⟨.part3 p.1 p.2, h⟩ * g (.part3 p.1 p.2)
        else 0) +
      (∑ p : Fin K × Fin m2,
        if h : MPECCompIdx.part4 p.1 p.2 ∈ S then f ⟨.part4 p.1 p.2, h⟩ * g (.part4 p.1 p.2)
        else 0) := by
  let F : MPECCompIdx K n m1 m2 → ℝ := fun c ↦ if hc : c ∈ S then f ⟨c, hc⟩ * g c else 0
  have hsub : (∑ r : S, f r * g r.1) = ∑ c : MPECCompIdx K n m1 m2, F c := by
    rw [← Fintype.sum_equiv (Equiv.Set.sumCompl S)
      (Sum.elim (fun r : S ↦ F r.1) (fun r : ↥(Sᶜ) ↦ F r.1)) F
      (fun c ↦ by rcases c with r | r <;> rfl), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hS : (∑ r : S, F r.1) = ∑ r : S, f r * g r.1 :=
      Finset.sum_congr rfl fun r _ ↦ by simp [F, r.2]
    have hSc : (∑ r : ↥(Sᶜ), F r.1) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [F, show r.1 ∉ S from r.2]
    rw [hS, hSc, add_zero]
  rw [hsub]
  let e : (Fin K × Fin m1) ⊕ (Fin K × Fin m1) ⊕
      (Fin K × Fin m2) ⊕ (Fin K × Fin m2) ⊕ (Fin K × Fin n) ⊕ (Fin K × Fin n) ≃
      MPECCompIdx K n m1 m2 :=
    { toFun
        | .inl p => .part1 p.1 p.2 | .inr (.inl p) => .part2 p.1 p.2
        | .inr (.inr (.inl p)) => .part3 p.1 p.2
        | .inr (.inr (.inr (.inl p))) => .part4 p.1 p.2
        | .inr (.inr (.inr (.inr (.inl p)))) => .part5 p.1 p.2
        | .inr (.inr (.inr (.inr (.inr p)))) => .part6 p.1 p.2
      invFun
        | .part1 t i => .inl (t, i) | .part2 t i => .inr (.inl (t, i))
        | .part3 t i => .inr (.inr (.inl (t, i)))
        | .part4 t i => .inr (.inr (.inr (.inl (t, i))))
        | .part5 t j => .inr (.inr (.inr (.inr (.inl (t, j)))))
        | .part6 t j => .inr (.inr (.inr (.inr (.inr (t, j)))))
      left_inv x := by rcases x with p | p | p | p | p | p <;> rfl
      right_inv x := by cases x <;> rfl }
  rw [← Fintype.sum_equiv e (fun s ↦ F (e s)) F (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, e, Equiv.coe_fn_mk, F]
  have hz1 : (∑ p : Fin K × Fin m1, if h : MPECCompIdx.part1 p.1 p.2 ∈ S then
      f ⟨.part1 p.1 p.2, h⟩ * g (.part1 p.1 p.2) else 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      split_ifs with h
      · exact ((h1256 ⟨.part1 p.1 p.2, h⟩).1 p.1 p.2).resolve_right (by simp)
      · rfl
  have hz2 : (∑ p : Fin K × Fin m1, if h : MPECCompIdx.part2 p.1 p.2 ∈ S then
      f ⟨.part2 p.1 p.2, h⟩ * g (.part2 p.1 p.2) else 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      split_ifs with h
      · exact ((h1256 ⟨.part2 p.1 p.2, h⟩).2.1 p.1 p.2).resolve_right (by simp)
      · rfl
  have hz5 : (∑ p : Fin K × Fin n, if h : MPECCompIdx.part5 p.1 p.2 ∈ S then
      f ⟨.part5 p.1 p.2, h⟩ * g (.part5 p.1 p.2) else 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      split_ifs with h
      · exact ((h1256 ⟨.part5 p.1 p.2, h⟩).2.2.1 p.1 p.2).resolve_right (by simp)
      · rfl
  have hz6 : (∑ p : Fin K × Fin n, if h : MPECCompIdx.part6 p.1 p.2 ∈ S then
      f ⟨.part6 p.1 p.2, h⟩ * g (.part6 p.1 p.2) else 0) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by
      split_ifs with h
      · exact ((h1256 ⟨.part6 p.1 p.2, h⟩).2.2.2 p.1 p.2).resolve_right (by simp)
      · rfl
  rw [hz1, hz2, hz5, hz6, zero_add, zero_add, add_zero, add_zero]

private lemma sum_set_split_part34_of_ne (S : Set (MPECCompIdx K n m1 m2))
    [DecidablePred (· ∈ S)] [Fintype S]
    (f : S → ℝ) (g : MPECCompIdx K n m1 m2 → ℝ)
    (h1 : ∀ r : S, ∀ t i, r.1 = .part1 t i → f r = 0)
    (h2 : ∀ r : S, ∀ t i, r.1 = .part2 t i → f r = 0)
    (h5 : ∀ r : S, ∀ t j, r.1 = .part5 t j → f r = 0)
    (h6 : ∀ r : S, ∀ t j, r.1 = .part6 t j → f r = 0) :
    (∑ r : S, f r * g r.1) =
      (∑ p : Fin K × Fin m2,
        if h : MPECCompIdx.part3 p.1 p.2 ∈ S then f ⟨.part3 p.1 p.2, h⟩ * g (.part3 p.1 p.2)
        else 0) +
      (∑ p : Fin K × Fin m2,
        if h : MPECCompIdx.part4 p.1 p.2 ∈ S then f ⟨.part4 p.1 p.2, h⟩ * g (.part4 p.1 p.2)
        else 0) :=
  sum_set_split_part34 S f g fun r ↦
    ⟨fun t i ↦ (em (r.1 = .part1 t i)).imp (fun e ↦ by rw [h1 r t i e, zero_mul]) id,
     fun t i ↦ (em (r.1 = .part2 t i)).imp (fun e ↦ by rw [h2 r t i e, zero_mul]) id,
     fun t j ↦ (em (r.1 = .part5 t j)).imp (fun e ↦ by rw [h5 r t j e, zero_mul]) id,
     fun t j ↦ (em (r.1 = .part6 t j)).imp (fun e ↦ by rw [h6 r t j e, zero_mul]) id⟩

private lemma part12_mults_zero {P : SVCProblem K n m1 m2} {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hnb : ∀ t i, P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0)
    [Fintype (P.toCompactMPEC.igSet v)] [Fintype (P.toCompactMPEC.iGHSet v)]
    [Fintype (P.toCompactMPEC.iGSet v)] [Fintype (P.toCompactMPEC.iHSet v)]
    (ag : P.toCompactMPEC.igSet v → ℝ) (aGH_G aGH_H : P.toCompactMPEC.iGHSet v → ℝ)
    (bG : P.toCompactMPEC.iGSet v → ℝ) (bH : P.toCompactMPEC.iHSet v → ℝ)
    (eval_eq : ∀ idx : MPECVarIdx K n m1 m2,
      (∑ j : P.toCompactMPEC.igSet v, ag j * compactMatR K n m1 m2 j.1 idx) +
      (∑ i : P.toCompactMPEC.iGHSet v, aGH_G i * P.compactMatP i.1 idx) +
      (∑ i : P.toCompactMPEC.iGHSet v, aGH_H i * compactMatQ K n m1 m2 i.1 idx) +
      (∑ i : P.toCompactMPEC.iGSet v, bG i * P.compactMatP i.1 idx) +
      (∑ i : P.toCompactMPEC.iHSet v, bH i * compactMatQ K n m1 m2 i.1 idx) = 0) :
    (∀ t i, ∀ h : MPECCompIdx.part1 t i ∈ P.toCompactMPEC.iGSet v, bG ⟨.part1 t i, h⟩ = 0) ∧
    (∀ t i, ∀ h : MPECCompIdx.part2 t i ∈ P.toCompactMPEC.iGSet v, bG ⟨.part2 t i, h⟩ = 0) ∧
    (∀ t i, ∀ h : MPECCompIdx.part1 t i ∈ P.toCompactMPEC.iHSet v, bH ⟨.part1 t i, h⟩ = 0) ∧
    (∀ t i, ∀ h : MPECCompIdx.part2 t i ∈ P.toCompactMPEC.iHSet v, bH ⟨.part2 t i, h⟩ = 0) := by
  classical
  obtain ⟨h1_nGH, h2_nGH, h1_H, h2_H, h1_G, h2_G⟩ := part12_sets_char hv hnb
  have hQ_z_GH : ∀ t i,
      (∑ r : P.toCompactMPEC.iGHSet v, aGH_H r * compactMatQ K n m1 m2 r.1 (.z t i)) = 0 :=
    fun t i ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [compactMatQ_apply]; cases hr : r.1 with
      | part2 t' i' =>
        dsimp only; split_ifs with hp
        · exact False.elim (h2_nGH t' i' (hr ▸ r.2))
        · exact mul_zero _
      | _ => exact mul_zero _
  have hG_z_GH : ∀ t i,
      (∑ r : P.toCompactMPEC.iGHSet v, aGH_G r * P.compactMatP r.1 (.z t i)) = 0 :=
    fun t i ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [P.compactMatP_z]; split_ifs with hr
      · exact False.elim (h1_nGH t i (hr ▸ r.2))
      · exact mul_zero _
  have hQ_zeta_GH : ∀ t i,
      (∑ r : P.toCompactMPEC.iGHSet v, aGH_H r * compactMatQ K n m1 m2 r.1 (.zeta t i)) = 0 :=
    fun t i ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [compactMatQ_apply]; cases hr : r.1 with
      | part1 t' i' =>
        dsimp only; split_ifs with hp
        · exact False.elim (h1_nGH t' i' (hr ▸ r.2))
        · exact mul_zero _
      | _ => exact mul_zero _
  have hG_zeta_GH : ∀ t i,
      (∑ r : P.toCompactMPEC.iGHSet v, aGH_G r * P.compactMatP r.1 (.zeta t i)) = 0 :=
    fun t i ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [P.compactMatP_zeta]; split_ifs with hr
      · exact False.elim (h2_nGH t i (hr ▸ r.2))
      · exact mul_zero _
  refine ⟨fun t i h ↦ ?_, fun t i h ↦ ?_, fun t i h ↦ ?_, fun t i h ↦ ?_⟩
  · have ev := eval_eq (.z t i)
    rw [P.sum_igSet_mul_matR ag (.z t i), hG_z_GH t i, hQ_z_GH t i, zero_add, zero_add,
      zero_add] at ev
    have hbH_z : (∑ r : P.toCompactMPEC.iHSet v, bH r * compactMatQ K n m1 m2 r.1 (.z t i)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [compactMatQ_apply]; cases hr : r.1 with
        | part2 t' i' =>
          dsimp only; split_ifs with hp
          · obtain ⟨rfl, rfl⟩ := hp
            exact False.elim (not_mem_iH_of_iG h ((h1_H t' i').mpr ((h2_H t' i').mp (hr ▸ r.2))))
          · exact mul_zero _
        | _ => exact mul_zero _
    rw [hbH_z, add_zero, sum_set_mul_ite bG (fun c ↦ P.compactMatP c (.z t i)) (.part1 t i) 1
      (by rw [P.compactMatP_z]; simp) (fun c _ hne ↦ by rw [P.compactMatP_z]; simp [hne]), one_mul,
      sum_ite_eq_single _ bG (.part1 t i) h] at ev
    exact ev
  · have ev := eval_eq (.zeta t i)
    rw [P.sum_igSet_mul_matR ag (.zeta t i), hG_zeta_GH t i, hQ_zeta_GH t i, zero_add, zero_add,
      zero_add] at ev
    have hbH_z : (∑ r : P.toCompactMPEC.iHSet v, bH r * compactMatQ K n m1 m2 r.1 (.zeta t i)) =
        0 := Finset.sum_eq_zero fun r _ ↦ by
      rw [compactMatQ_apply]; cases hr : r.1 with
      | part1 t' i' =>
        dsimp only; split_ifs with hp
        · obtain ⟨rfl, rfl⟩ := hp
          exact False.elim (psi2_disjoint_psi3 t' i'
            ⟨(h1_H t' i').mp (hr ▸ r.2), (h2_G t' i').mp h⟩)
        · exact mul_zero _
      | _ => exact mul_zero _
    rw [hbH_z, add_zero, sum_set_mul_ite bG (fun c ↦ P.compactMatP c (.zeta t i)) (.part2 t i)
      (-1) (by rw [P.compactMatP_zeta]; simp)
      (fun c _ hne ↦ by rw [P.compactMatP_zeta]; simp [hne]),
      sum_ite_eq_single _ bG (.part2 t i) h] at ev
    linarith
  · have ev := eval_eq (.zeta t i)
    rw [P.sum_igSet_mul_matR ag (.zeta t i), hG_zeta_GH t i, hQ_zeta_GH t i, zero_add, zero_add,
      zero_add] at ev
    have hbG_z : (∑ r : P.toCompactMPEC.iGSet v, bG r * P.compactMatP r.1 (.zeta t i)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [P.compactMatP_zeta]; split_ifs with hr
        · exact False.elim (not_mem_iH_of_iG (hr ▸ r.2) ((h2_H t i).mpr ((h1_H t i).mp h)))
        · exact mul_zero _
    rw [hbG_z, zero_add, sum_set_mul_ite bH (fun c ↦ compactMatQ K n m1 m2 c (.zeta t i))
      (.part1 t i) 1 (by rw [compactMatQ_apply]; simp)
      (fun c _ hne ↦ by
        rw [compactMatQ_apply]; cases c with
        | part1 t' i' =>
          exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hne (by subst h1 h2; rfl)).elim
        | _ => rfl),
      one_mul, sum_ite_eq_single _ bH (.part1 t i) h] at ev
    exact ev
  · have ev := eval_eq (.z t i)
    rw [P.sum_igSet_mul_matR ag (.z t i), hG_z_GH t i, hQ_z_GH t i, zero_add, zero_add,
      zero_add] at ev
    have hbG_z : (∑ r : P.toCompactMPEC.iGSet v, bG r * P.compactMatP r.1 (.z t i)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [P.compactMatP_z]; split_ifs with hr
        · exact False.elim (psi2_disjoint_psi3 t i ⟨(h2_H t i).mp h, (h1_G t i).mp (hr ▸ r.2)⟩)
        · exact mul_zero _
    rw [hbG_z, zero_add, sum_set_mul_ite bH (fun c ↦ compactMatQ K n m1 m2 c (.z t i))
      (.part2 t i) 1 (by rw [compactMatQ_apply]; simp)
      (fun c _ hne ↦ by
        rw [compactMatQ_apply]; cases c with
        | part2 t' i' =>
          exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hne (by subst h1 h2; rfl)).elim
        | _ => rfl),
      one_mul, sum_ite_eq_single _ bH (.part2 t i) h] at ev
    exact ev

/-- Under non-degenerate hyperparameter box bounds `C_lb < C_ub` and `w̄_lb < w̄_ub`, validation
non-boundary `x_iᵀ w^t ≠ 0`, strict feature bounds `-w̄ < w^t < w̄`, and positive definiteness of
`B̄ = (B Bᵀ)_{Λ_1 ∪ Λ_3, Λ_1 ∪ Λ_3}`, any feasible point `v` of `P.toCompactMPEC` satisfies
relaxed MPEC-MFCQ (`HasRelaxedMPECMFCQ`). -/
theorem hasRelaxedMPECMFCQ_toCompactMPEC_of_strict_bounds_of_posDef
    (P : SVCProblem K n m1 m2) (hK : 0 < K) (hm1 : 0 < m1) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hcBox : P.cLb < P.cUb)
    (hwbarBox : ∀ j, P.wbarLb j < P.wbarUb j)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0)
    (hwStrict : ∀ (t : Fin K) (j : Fin n),
      -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j)
    (hBBar : (P.bBarMatrix v).PosDef) :
    P.toCompactMPEC.HasRelaxedMPECMFCQ v := by
  classical
  have hC : 0 < v .C := P.c_pos_of_isFeasible_of_nonboundary_of_strict_wbar hK hm1 hv hnb hwStrict
  obtain ⟨h5, h6⟩ := part56_sets_eq_of_strict hv hwStrict
  have h5_nG : ∀ t j, MPECCompIdx.part5 t j ∉ P.toCompactMPEC.iGSet v := fun t j ↦ (h5 t j).1
  have h5_nGH : ∀ t j, MPECCompIdx.part5 t j ∉ P.toCompactMPEC.iGHSet v := fun t j ↦ (h5 t j).2.1
  have h6_nG : ∀ t j, MPECCompIdx.part6 t j ∉ P.toCompactMPEC.iGSet v := fun t j ↦ (h6 t j).1
  have h6_nGH : ∀ t j, MPECCompIdx.part6 t j ∉ P.toCompactMPEC.iGHSet v := fun t j ↦ (h6 t j).2.1
  obtain ⟨h1_nGH, h2_nGH, _, _, _, _⟩ := part12_sets_char hv hnb
  rw [MPEC.hasRelaxedMPECMFCQ_iff, positiveLinearIndependent_iff_fintype]
  intro a b ha hsum
  let ag : P.toCompactMPEC.igSet v → ℝ := fun j ↦ a (.inl j)
  let aGH_G : P.toCompactMPEC.iGHSet v → ℝ := fun i ↦ a (.inr (.inl i))
  let aGH_H : P.toCompactMPEC.iGHSet v → ℝ := fun i ↦ a (.inr (.inr i))
  let bG : P.toCompactMPEC.iGSet v → ℝ := fun i ↦ b (.inl i)
  let bH : P.toCompactMPEC.iHSet v → ℝ := fun i ↦ b (.inr i)
  have haGHG_nn : ∀ i, 0 ≤ aGH_G i := fun i ↦ ha (.inr (.inl i))
  have haGHH_nn : ∀ i, 0 ≤ aGH_H i := fun i ↦ ha (.inr (.inr i))
  have eval_eq : ∀ idx : MPECVarIdx K n m1 m2,
      (∑ j : P.toCompactMPEC.igSet v, ag j * compactMatR K n m1 m2 j.1 idx) +
      (∑ i : P.toCompactMPEC.iGHSet v, aGH_G i * P.compactMatP i.1 idx) +
      (∑ i : P.toCompactMPEC.iGHSet v, aGH_H i * compactMatQ K n m1 m2 i.1 idx) +
      (∑ i : P.toCompactMPEC.iGSet v, bG i * P.compactMatP i.1 idx) +
      (∑ i : P.toCompactMPEC.iHSet v, bH i * compactMatQ K n m1 m2 i.1 idx) = 0 := fun idx ↦ by
    have h0 := congr_arg (fun L : StrongDual ℝ (MPECVar K n m1 m2) ↦ L (Pi.single idx 1)) hsum
    simp only [add_apply, sum_apply, smul_apply, Sum.elim_inl, Sum.elim_inr,
      fderiv_toCompactMPEC_ineqCon, fderiv_toCompactMPEC_compG, fderiv_toCompactMPEC_compH,
      dotDual_apply, dotProduct_piSingle_one, smul_eq_mul, zero_apply, Fintype.sum_sum_type] at h0
    linarith
  obtain ⟨hbG1, hbG2, hbH1, hbH2⟩ := part12_mults_zero hv hnb ag aGH_G aGH_H bG bH eval_eq
  let wG3 : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part3 p.1 p.2 ∈ P.toCompactMPEC.iGSet v then bG ⟨.part3 p.1 p.2, h⟩ else 0
  let wGH3_G : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part3 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v then aGH_G ⟨.part3 p.1 p.2, h⟩
      else 0
  let wGH3_H : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part3 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v then aGH_H ⟨.part3 p.1 p.2, h⟩
      else 0
  let wH3 : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part3 p.1 p.2 ∈ P.toCompactMPEC.iHSet v then bH ⟨.part3 p.1 p.2, h⟩ else 0
  let wG4 : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part4 p.1 p.2 ∈ P.toCompactMPEC.iGSet v then bG ⟨.part4 p.1 p.2, h⟩ else 0
  let wGH4_G : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part4 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v then aGH_G ⟨.part4 p.1 p.2, h⟩
      else 0
  let wGH4_H : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part4 p.1 p.2 ∈ P.toCompactMPEC.iGHSet v then aGH_H ⟨.part4 p.1 p.2, h⟩
      else 0
  let wH4 : Fin K × Fin m2 → ℝ := fun p ↦
    if h : MPECCompIdx.part4 p.1 p.2 ∈ P.toCompactMPEC.iHSet v then bH ⟨.part4 p.1 p.2, h⟩ else 0
  have split_aGHG : ∀ g : MPECCompIdx K n m1 m2 → ℝ,
      (∑ r : P.toCompactMPEC.iGHSet v, aGH_G r * g r.1) =
      (∑ p : Fin K × Fin m2, wGH3_G p * g (.part3 p.1 p.2)) +
      (∑ p : Fin K × Fin m2, wGH4_G p * g (.part4 p.1 p.2)) := fun g ↦ by
    have h := sum_set_split_part34_of_ne (P.toCompactMPEC.iGHSet v) aGH_G g
      (fun r t i e ↦ False.elim (h1_nGH t i (e ▸ r.2)))
      (fun r t i e ↦ False.elim (h2_nGH t i (e ▸ r.2)))
      (fun r t j e ↦ False.elim (h5_nGH t j (e ▸ r.2)))
      (fun r t j e ↦ False.elim (h6_nGH t j (e ▸ r.2)))
    simpa [wGH3_G, wGH4_G, dite_mul] using h
  have split_aGHH : ∀ g : MPECCompIdx K n m1 m2 → ℝ,
      (∑ r : P.toCompactMPEC.iGHSet v, aGH_H r * g r.1) =
      (∑ p : Fin K × Fin m2, wGH3_H p * g (.part3 p.1 p.2)) +
      (∑ p : Fin K × Fin m2, wGH4_H p * g (.part4 p.1 p.2)) := fun g ↦ by
    have h := sum_set_split_part34_of_ne (P.toCompactMPEC.iGHSet v) aGH_H g
      (fun r t i e ↦ False.elim (h1_nGH t i (e ▸ r.2)))
      (fun r t i e ↦ False.elim (h2_nGH t i (e ▸ r.2)))
      (fun r t j e ↦ False.elim (h5_nGH t j (e ▸ r.2)))
      (fun r t j e ↦ False.elim (h6_nGH t j (e ▸ r.2)))
    simpa [wGH3_H, wGH4_H, dite_mul] using h
  have split_bG : ∀ g : MPECCompIdx K n m1 m2 → ℝ,
      (∑ r : P.toCompactMPEC.iGSet v, bG r * g r.1) =
      (∑ p : Fin K × Fin m2, wG3 p * g (.part3 p.1 p.2)) +
      (∑ p : Fin K × Fin m2, wG4 p * g (.part4 p.1 p.2)) := fun g ↦ by
    have h := sum_set_split_part34_of_ne (P.toCompactMPEC.iGSet v) bG g
      (fun ⟨r, hr⟩ t i e ↦ by subst e; exact hbG1 t i hr)
      (fun ⟨r, hr⟩ t i e ↦ by subst e; exact hbG2 t i hr)
      (fun ⟨r, hr⟩ t j e ↦ False.elim (h5_nG t j (e ▸ hr)))
      (fun ⟨r, hr⟩ t j e ↦ False.elim (h6_nG t j (e ▸ hr)))
    simpa [wG3, wG4, dite_mul] using h
  have split_bH : ∀ g : MPECCompIdx K n m1 m2 → ℝ,
      (∀ t j, g (.part5 t j) = 0) → (∀ t j, g (.part6 t j) = 0) →
      (∑ r : P.toCompactMPEC.iHSet v, bH r * g r.1) =
        (∑ p : Fin K × Fin m2, wH3 p * g (.part3 p.1 p.2)) +
        (∑ p : Fin K × Fin m2, wH4 p * g (.part4 p.1 p.2)) := fun g hg5 hg6 ↦ by
    have h := sum_set_split_part34 (P.toCompactMPEC.iHSet v) bH g fun ⟨r, hr⟩ ↦ by
      cases r with
      | part1 t i =>
        exact ⟨fun _ _ ↦ Or.inl (by rw [hbH1 t i hr, zero_mul]),
          fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inr (by simp)⟩
      | part2 t i =>
        exact ⟨fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inl (by rw [hbH2 t i hr, zero_mul]),
          fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inr (by simp)⟩
      | part3 _ _ | part4 _ _ =>
        exact ⟨fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inr (by simp),
          fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inr (by simp)⟩
      | part5 t j =>
        exact ⟨fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inr (by simp),
          fun _ _ ↦ Or.inl (by rw [hg5 t j, mul_zero]), fun _ _ ↦ Or.inr (by simp)⟩
      | part6 t j =>
        exact ⟨fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inr (by simp),
          fun _ _ ↦ Or.inr (by simp), fun _ _ ↦ Or.inl (by rw [hg6 t j, mul_zero])⟩
    simpa [wH3, wH4, dite_mul] using h
  have h_xi : ∀ t i, wGH3_G (t, i) + wG3 (t, i) + wGH4_H (t, i) + wH4 (t, i) = 0 := fun t i ↦ by
    have ev := eval_eq (.xi t i)
    rw [P.sum_igSet_mul_matR ag (.xi t i), zero_add,
      split_aGHG (fun c ↦ P.compactMatP c (.xi t i)),
      split_aGHH (fun c ↦ compactMatQ K n m1 m2 c (.xi t i)),
      split_bG (fun c ↦ P.compactMatP c (.xi t i)),
      split_bH (fun c ↦ compactMatQ K n m1 m2 c (.xi t i))
        (fun _ _ ↦ by rw [compactMatQ_apply]) (fun _ _ ↦ by rw [compactMatQ_apply])]
      at ev
    have hP_xi : ∀ c, P.compactMatP c (.xi t i) = if c = .part3 t i then 1 else 0 :=
      (P.compactMatP_xi · t i)
    have hQ_xi : ∀ c, compactMatQ K n m1 m2 c (.xi t i) = if c = .part4 t i then 1 else 0 :=
      fun c ↦ by
        rw [compactMatQ_apply]; cases c with
        | part4 t' i' => simp [MPECCompIdx.part4.injEq]
        | _ => simp
    simp only [hP_xi, hQ_xi, MPECCompIdx.part3.injEq, MPECCompIdx.part4.injEq, reduceCtorEq,
      ite_false, mul_zero, Finset.sum_const_zero, add_zero, zero_add] at ev
    have s3 : ∀ (f : Fin K × Fin m2 → ℝ),
        (∑ p : Fin K × Fin m2, f p * if p.1 = t ∧ p.2 = i then (1 : ℝ) else 0) = f (t, i) :=
      fun f ↦ by
        rw [Finset.sum_eq_single (t, i)]
        · simp
        · intro p _ hp; have hne : ¬ (p.1 = t ∧ p.2 = i) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
          simp [hne]
        · intro hn; exact absurd (Finset.mem_univ _) hn
    simp only [s3] at ev; linarith
  have hwGH3G_supp : ∀ p, wGH3_G p ≠ 0 → p ∈ P.Lambda1Set v := fun p hp ↦ by
    dsimp only [wGH3_G] at hp; split_ifs at hp with h
    · change p ∈ P.iGH3Set v at h; rwa [P.iGH3Set_eq_lambda1Set hv hC] at h
    · exact absurd rfl hp
  have hwG3_supp : ∀ p, wG3 p ≠ 0 → p ∈ P.Lambda3Set v ∪ P.LambdaUSet v := fun p hp ↦ by
    dsimp only [wG3] at hp; split_ifs at hp with h
    · change p ∈ P.iG3Set v at h; rwa [P.iG3Set_eq_lambda3Set_union_lambdaUSet hv hC] at h
    · exact absurd rfl hp
  have hwGH4H_supp : ∀ p, wGH4_H p ≠ 0 → p ∈ P.Lambda3EqSet v := fun p hp ↦ by
    dsimp only [wGH4_H] at hp; split_ifs at hp with h
    · change p ∈ P.iGH4Set v at h; rwa [P.iGH4Set_eq_lambda3EqSet hv hC] at h
    · exact absurd rfl hp
  have hwH4_supp : ∀ p, wH4 p ≠ 0 → p ∈ P.Lambda1Set v ∪ P.Lambda2Set v ∪ P.Lambda3PosSet v :=
    fun p hp ↦ by
      dsimp only [wH4] at hp; split_ifs at hp with h
      · change p ∈ P.iH4Set v at h; rwa [P.iH4Set_eq hv hC] at h
      · exact absurd rfl hp
  have hwGH3H_supp : ∀ p, wGH3_H p ≠ 0 → p ∈ P.Lambda1Set v := fun p hp ↦ by
    dsimp only [wGH3_H] at hp; split_ifs at hp with h
    · change p ∈ P.iGH3Set v at h; rwa [P.iGH3Set_eq_lambda1Set hv hC] at h
    · exact absurd rfl hp
  have hwGH4G_supp : ∀ p, wGH4_G p ≠ 0 → p ∈ P.Lambda3EqSet v := fun p hp ↦ by
    dsimp only [wGH4_G] at hp; split_ifs at hp with h
    · change p ∈ P.iGH4Set v at h; rwa [P.iGH4Set_eq_lambda3EqSet hv hC] at h
    · exact absurd rfl hp
  have hwG4_supp : ∀ p, wG4 p ≠ 0 → p ∈ P.LambdaUSet v := fun p hp ↦ by
    dsimp only [wG4] at hp; split_ifs at hp with h
    · change p ∈ P.iG4Set v at h; rwa [P.iG4Set_eq_lambdaUSet hv hC] at h
    · exact absurd rfl hp
  have hwH3_supp : ∀ p, wH3 p ≠ 0 → p ∈ P.Lambda2Set v := fun p hp ↦ by
    dsimp only [wH3] at hp; split_ifs at hp with h
    · change p ∈ P.iH3Set v at h; rwa [P.iH3Set_eq_lambda2Set hv hC] at h
    · exact absurd rfl hp
  have h_wG3_le_zero_of_eq : ∀ p, p ∈ P.Lambda3EqSet v → wG3 p ≤ 0 := fun p hp ↦ by
    rw [mem_lambda3EqSet_iff] at hp
    have hne1 : wGH3_G p = 0 := by
      by_contra h0; have h1 := hwGH3G_supp p h0; rw [mem_lambda1Set_iff] at h1
      linarith [h1.1, hp.1]
    have hneH4 : wH4 p = 0 := by
      by_contra h0
      rcases hwH4_supp p h0 with (h1 | h2) | h3
      · rw [mem_lambda1Set_iff] at h1; linarith [h1.1, hp.1]
      · rw [mem_lambda2Set_iff] at h2; linarith [h2.1, hp.1]
      · rw [mem_lambda3PosSet_iff] at h3; linarith [h3.2.1, hp.1]
    have hnn : 0 ≤ wGH4_H p := by
      dsimp only [wGH4_H]; split_ifs with h
      · exact haGHH_nn _
      · exact le_rfl
    linarith [h_xi p.1 p.2]
  have h_wG3_zero_u : ∀ p, p ∈ P.LambdaUSet v → wG3 p = 0 := fun p hp ↦ by
    rw [mem_lambdaUSet_iff] at hp
    have hne1 : wGH3_G p = 0 := by
      by_contra h0; have h1 := hwGH3G_supp p h0; rw [mem_lambda1Set_iff] at h1
      linarith [h1.1, hp.1]
    have hne4H : wGH4_H p = 0 := by
      by_contra h0; have h4 := hwGH4H_supp p h0; rw [mem_lambda3EqSet_iff] at h4
      linarith [h4.2.2, hp.2.2]
    have hneH4 : wH4 p = 0 := by
      by_contra h0
      rcases hwH4_supp p h0 with (h1 | h2) | h3
      · rw [mem_lambda1Set_iff] at h1; exact hp.2.2.ne' h1.2.2
      · rw [mem_lambda2Set_iff] at h2; exact hp.2.2.ne' h2.2.2
      · rw [mem_lambda3PosSet_iff] at h3; exact hp.2.2.ne' h3.2.2.2
    linarith [h_xi p.1 p.2]
  have hwG3_active_supp : ∀ p, wG3 p ≠ 0 → p ∈ P.Lambda3Set v := fun p hp ↦
    (hwG3_supp p hp).elim id fun hu ↦ absurd (h_wG3_zero_u p hu) hp
  have eval_alpha : ∀ t' i',
      (∑ p : Fin K × Fin m2, (wGH3_G p + wG3 p) * (P.matB * (P.matB)ᵀ) p (t', i')) +
      wGH3_H (t', i') + wH3 (t', i') - wGH4_G (t', i') - wG4 (t', i') = 0 := fun t' i' ↦ by
    have ev := eval_eq (.alpha t' i')
    rw [P.sum_igSet_mul_matR ag (.alpha t' i'), zero_add,
      split_aGHG (fun c ↦ P.compactMatP c (.alpha t' i')),
      split_aGHH (fun c ↦ compactMatQ K n m1 m2 c (.alpha t' i')),
      split_bG (fun c ↦ P.compactMatP c (.alpha t' i')),
      split_bH (fun c ↦ compactMatQ K n m1 m2 c (.alpha t' i'))
        (fun _ _ ↦ by rw [compactMatQ_apply]) (fun _ _ ↦ by rw [compactMatQ_apply])]
      at ev
    have hP3 : ∀ p : Fin K × Fin m2, P.compactMatP (.part3 p.1 p.2) (.alpha t' i') =
        (P.matB * (P.matB)ᵀ) p (t', i') := fun p ↦ P.compactMatP_alpha (.part3 p.1 p.2) t' i'
    have hP4 : ∀ p : Fin K × Fin m2, P.compactMatP (.part4 p.1 p.2) (.alpha t' i') =
        if p = (t', i') then -1 else 0 := fun p ↦ by
      rw [P.compactMatP_alpha (.part4 p.1 p.2) t' i']; simp [Prod.ext_iff]
    have hQ3 : ∀ p : Fin K × Fin m2, compactMatQ K n m1 m2 (.part3 p.1 p.2) (.alpha t' i') =
        if p = (t', i') then 1 else 0 := fun p ↦ by
      rw [compactMatQ_apply]; simp [Prod.ext_iff]
    have hQ4 : ∀ p : Fin K × Fin m2,
        compactMatQ K n m1 m2 (.part4 p.1 p.2) (.alpha t' i') = 0 :=
      fun p ↦ by rw [compactMatQ_apply]
    simp only [hP3, hP4, hQ3, hQ4, mul_zero, Finset.sum_const_zero, add_zero] at ev
    have s_pt : ∀ (f : Fin K × Fin m2 → ℝ),
        (∑ p : Fin K × Fin m2, f p * if p = (t', i') then (1 : ℝ) else 0) = f (t', i') :=
      fun f ↦ by simp
    have s_npt : ∀ (f : Fin K × Fin m2 → ℝ),
        (∑ p : Fin K × Fin m2, f p * if p = (t', i') then (-1 : ℝ) else 0) = -f (t', i') :=
      fun f ↦ by simp
    simp only [s_pt, s_npt] at ev
    have hadd : (∑ p : Fin K × Fin m2, wGH3_G p * (P.matB * (P.matB)ᵀ) p (t', i')) +
        (∑ p : Fin K × Fin m2, wG3 p * (P.matB * (P.matB)ᵀ) p (t', i')) =
        ∑ p : Fin K × Fin m2, (wGH3_G p + wG3 p) * (P.matB * (P.matB)ᵀ) p (t', i') := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    linarith
  let d : P.activeTrainMarginSet v → ℝ := fun r ↦ wGH3_G r.1 + wG3 r.1
  have hd_supp : ∀ p : Fin K × Fin m2, wGH3_G p + wG3 p ≠ 0 → p ∈ P.activeTrainMarginSet v :=
    fun p hp ↦ by
      by_cases h1 : wGH3_G p ≠ 0
      · exact Or.inl (hwGH3G_supp p h1)
      · have h2 : wG3 p ≠ 0 := fun hz ↦ hp (by simp [not_ne_iff.mp h1, hz])
        exact Or.inr (hwG3_active_supp p h2)
  have hBBar_quad : d ⬝ᵥ (P.bBarMatrix v *ᵥ d) =
      ∑ q : P.activeTrainMarginSet v, d q *
        (∑ p : Fin K × Fin m2, (wGH3_G p + wG3 p) * (P.matB * (P.matB)ᵀ) p q.1) := by
    simp only [dotProduct, Matrix.mulVec, bBarMatrix_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hmul : (∑ r : P.activeTrainMarginSet v, (P.matB * (P.matB)ᵀ) q.1 r.1 * d r) =
        ∑ p : Fin K × Fin m2, (wGH3_G p + wG3 p) * (P.matB * (P.matB)ᵀ) p q.1 := by
      have hsym : ∀ p : Fin K × Fin m2,
          (P.matB * (P.matB)ᵀ) q.1 p = (P.matB * (P.matB)ᵀ) p q.1 := fun p ↦ by
        have hh := (Matrix.posSemidef_self_mul_conjTranspose P.matB).isHermitian
        have := congr_fun (congr_fun hh.eq p) q.1
        simpa [Matrix.conjTranspose_apply, star_trivial] using this
      let F : Fin K × Fin m2 → ℝ := fun p ↦ if hp : p ∈ P.activeTrainMarginSet v then
        (wGH3_G p + wG3 p) * (P.matB * (P.matB)ᵀ) p q.1 else 0
      have hsub : (∑ r : P.activeTrainMarginSet v, (P.matB * (P.matB)ᵀ) q.1 r.1 * d r) =
          ∑ p : Fin K × Fin m2, F p := by
        rw [← Fintype.sum_equiv (Equiv.Set.sumCompl (P.activeTrainMarginSet v))
          (Sum.elim (fun r : P.activeTrainMarginSet v ↦ F r.1)
            (fun r : ↥((P.activeTrainMarginSet v)ᶜ) ↦ F r.1)) F
          (fun p ↦ by rcases p with p | p <;> rfl), Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hS : (∑ r : P.activeTrainMarginSet v, F r.1) =
            ∑ r : P.activeTrainMarginSet v, (P.matB * (P.matB)ᵀ) q.1 r.1 * d r :=
          Finset.sum_congr rfl fun r _ ↦ by
            dsimp only [F, d]; split_ifs with h
            · rw [hsym r.1, mul_comm]
            · exact absurd r.2 h
        have hSc : (∑ r : ↥((P.activeTrainMarginSet v)ᶜ), F r.1) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            dsimp only [F]; split_ifs with h
            · exact absurd h r.2
            · rfl
        rw [hS, hSc, add_zero]
      rw [hsub]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [F]; split_ifs with hp
      · rfl
      · have hz : wGH3_G p + wG3 p = 0 := not_not.mp fun h0 ↦ hp (hd_supp p h0)
        rw [hz, zero_mul]
    rw [hmul]
  have hsum_zero : d ⬝ᵥ (P.bBarMatrix v *ᵥ d) +
      (∑ q : P.activeTrainMarginSet v, d q * (wGH3_H q.1 + wH3 q.1)) +
      (∑ q : P.activeTrainMarginSet v, d q * (-wGH4_G q.1 - wG4 q.1)) = 0 := by
    rw [hBBar_quad, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun q _ ↦ by
      have hq := eval_alpha q.1.1 q.1.2
      calc d q * (∑ p, (wGH3_G p + wG3 p) * (P.matB * (P.matB)ᵀ) p q.1) +
            d q * (wGH3_H q.1 + wH3 q.1) + d q * (-wGH4_G q.1 - wG4 q.1)
          = d q * ((∑ p, (wGH3_G p + wG3 p) * (P.matB * (P.matB)ᵀ) p q.1) +
              wGH3_H q.1 + wH3 q.1 - wGH4_G q.1 - wG4 q.1) := by ring
        _ = 0 := by rw [hq, mul_zero]
  have ht2_nn : 0 ≤ ∑ q : P.activeTrainMarginSet v, d q * (wGH3_H q.1 + wH3 q.1) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    by_cases hH3 : wH3 q.1 = 0
    · by_cases h1 : q.1 ∈ P.Lambda1Set v
      · have hwG3_0 : wG3 q.1 = 0 := by
          by_contra h0
          have h3 := hwG3_active_supp q.1 h0
          rw [mem_lambda3Set_iff] at h3; rw [mem_lambda1Set_iff] at h1
          linarith [h3.1, h1.1]
        have hG_nn : 0 ≤ wGH3_G q.1 := by
          dsimp only [wGH3_G]; split_ifs; exacts [haGHG_nn _, le_rfl]
        have hH_nn : 0 ≤ wGH3_H q.1 := by
          dsimp only [wGH3_H]; split_ifs; exacts [haGHH_nn _, le_rfl]
        rw [hH3, add_zero]; dsimp only [d]; rw [hwG3_0, add_zero]
        exact mul_nonneg hG_nn hH_nn
      · have hGH3H_0 : wGH3_H q.1 = 0 := by_contra fun h0 ↦ h1 (hwGH3H_supp q.1 h0)
        simp [hH3, hGH3H_0]
    · have h2 := hwH3_supp q.1 hH3; rw [mem_lambda2Set_iff] at h2
      have hq := q.2; rw [mem_activeTrainMarginSet_iff] at hq
      rcases hq with h1 | h3
      · rw [mem_lambda1Set_iff] at h1; exfalso; linarith [h1.2.1, h2.2.1]
      · rw [mem_lambda3Set_iff] at h3; exfalso; linarith [h3.2.2.1, h2.2.1]
  have ht3_nn : 0 ≤ ∑ q : P.activeTrainMarginSet v, d q * (-wGH4_G q.1 - wG4 q.1) := by
    refine Finset.sum_nonneg fun q _ ↦ ?_
    have hG4_0 : wG4 q.1 = 0 := by
      by_contra h0
      have hu := hwG4_supp q.1 h0; rw [mem_lambdaUSet_iff] at hu
      have hq := q.2; rw [mem_activeTrainMarginSet_iff] at hq
      rcases hq with h1 | h3
      · rw [mem_lambda1Set_iff] at h1; exact hu.2.2.ne' h1.2.2
      · rw [mem_lambda3Set_iff] at h3; exact hu.2.2.ne' h3.2.2.2
    by_cases heq : q.1 ∈ P.Lambda3EqSet v
    · have hGH3G_0 : wGH3_G q.1 = 0 := by
        by_contra h0; have h1 := hwGH3G_supp q.1 h0
        rw [mem_lambda1Set_iff] at h1; rw [mem_lambda3EqSet_iff] at heq; linarith [h1.1, heq.1]
      have hG3_le : wG3 q.1 ≤ 0 := h_wG3_le_zero_of_eq q.1 heq
      have hGH4G_nn : 0 ≤ wGH4_G q.1 := by
        dsimp only [wGH4_G]; split_ifs; exacts [haGHG_nn _, le_rfl]
      rw [hG4_0, sub_zero]; dsimp only [d]; rw [hGH3G_0, zero_add]
      nlinarith
    · have hGH4G_0 : wGH4_G q.1 = 0 := by_contra fun h0 ↦ heq (hwGH4G_supp q.1 h0)
      simp [hG4_0, hGH4G_0]
  have hd_zero : d = 0 := by
    by_contra hd0
    have hpos : 0 < d ⬝ᵥ (P.bBarMatrix v *ᵥ d) := by
      simpa [star_trivial] using hBBar.dotProduct_mulVec_pos hd0
    linarith
  have hw3_sum_zero : ∀ p : Fin K × Fin m2, wGH3_G p + wG3 p = 0 := fun p ↦ by
    by_cases hp : p ∈ P.activeTrainMarginSet v
    · exact congr_fun hd_zero ⟨p, hp⟩
    · by_contra h0; exact hp (hd_supp p h0)
  have hpart3_zero : ∀ p : Fin K × Fin m2, wGH3_G p = 0 ∧ wG3 p = 0 := fun p ↦ by
    have hs := hw3_sum_zero p
    by_cases h1 : p ∈ P.Lambda1Set v
    · have hG3_0 : wG3 p = 0 := by
        by_contra h0
        have h3 := hwG3_active_supp p h0
        rw [mem_lambda3Set_iff] at h3; rw [mem_lambda1Set_iff] at h1; linarith [h3.1, h1.1]
      exact ⟨by linarith, hG3_0⟩
    · have hGH3G_0 : wGH3_G p = 0 := by_contra fun h0 ↦ h1 (hwGH3G_supp p h0)
      exact ⟨hGH3G_0, by linarith⟩
  have hwGH3G_zero : ∀ p, wGH3_G p = 0 := fun p ↦ (hpart3_zero p).1
  have hwG3_zero : ∀ p, wG3 p = 0 := fun p ↦ (hpart3_zero p).2
  have h_xi' : ∀ p : Fin K × Fin m2, wGH4_H p + wH4 p = 0 := fun p ↦ by
    have := h_xi p.1 p.2; rw [hwGH3G_zero p, hwG3_zero p, zero_add, zero_add] at this; exact this
  have h_alpha' : ∀ p : Fin K × Fin m2, wGH3_H p + wH3 p - wGH4_G p - wG4 p = 0 := fun p ↦ by
    have ev := eval_alpha p.1 p.2
    have hz : (∑ q : Fin K × Fin m2, (wGH3_G q + wG3 q) * (P.matB * (P.matB)ᵀ) q p) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by rw [hw3_sum_zero q, zero_mul]
    rw [hz, zero_add] at ev; exact ev
  have hwGH4H_zero : ∀ p, wGH4_H p = 0 := fun p ↦ by
    by_cases hp : p ∈ P.Lambda3EqSet v
    · rw [mem_lambda3EqSet_iff] at hp
      have hH4_0 : wH4 p = 0 := by
        by_contra h0
        rcases hwH4_supp p h0 with (h1 | h2) | h3
        · rw [mem_lambda1Set_iff] at h1; linarith [h1.1, hp.1]
        · rw [mem_lambda2Set_iff] at h2; linarith [h2.1, hp.1]
        · rw [mem_lambda3PosSet_iff] at h3; linarith [h3.2.1, hp.1]
      linarith [h_xi' p]
    · by_contra h0; exact hp (hwGH4H_supp p h0)
  have hwH4_zero : ∀ p, wH4 p = 0 := fun p ↦ by linarith [h_xi' p, hwGH4H_zero p]
  have hwGH3H_zero : ∀ p, wGH3_H p = 0 := fun p ↦ by
    by_cases hp : p ∈ P.Lambda1Set v
    · rw [mem_lambda1Set_iff] at hp
      have hH3_0 : wH3 p = 0 := by
        by_contra h0; have h2 := hwH3_supp p h0
        rw [mem_lambda2Set_iff] at h2; linarith [h2.2.1, hp.2.1]
      have hGH4G_0 : wGH4_G p = 0 := by
        by_contra h0; have h3 := hwGH4G_supp p h0
        rw [mem_lambda3EqSet_iff] at h3; linarith [h3.1, hp.1]
      have hG4_0 : wG4 p = 0 := by
        by_contra h0; have hu := hwG4_supp p h0
        rw [mem_lambdaUSet_iff] at hu; linarith [hu.2.2, hp.2.2]
      linarith [h_alpha' p]
    · by_contra h0; exact hp (hwGH3H_supp p h0)
  have hwH3_zero : ∀ p, wH3 p = 0 := fun p ↦ by
    by_cases hp : p ∈ P.Lambda2Set v
    · rw [mem_lambda2Set_iff] at hp
      have hGH4G_0 : wGH4_G p = 0 := by
        by_contra h0; have h3 := hwGH4G_supp p h0
        rw [mem_lambda3EqSet_iff] at h3; linarith [h3.1, hp.1]
      have hG4_0 : wG4 p = 0 := by
        by_contra h0; have hu := hwG4_supp p h0
        rw [mem_lambdaUSet_iff] at hu; linarith [hu.2.2, hp.2.2]
      linarith [h_alpha' p, hwGH3H_zero p]
    · by_contra h0; exact hp (hwH3_supp p h0)
  have hwGH4G_zero : ∀ p, wGH4_G p = 0 := fun p ↦ by
    by_cases hp : p ∈ P.Lambda3EqSet v
    · rw [mem_lambda3EqSet_iff] at hp
      have hG4_0 : wG4 p = 0 := by
        by_contra h0; have hu := hwG4_supp p h0
        rw [mem_lambdaUSet_iff] at hu; linarith [hu.2.2, hp.2.2]
      linarith [h_alpha' p, hwGH3H_zero p, hwH3_zero p]
    · by_contra h0; exact hp (hwGH4G_supp p h0)
  have hwG4_zero : ∀ p, wG4 p = 0 := fun p ↦ by
    linarith [h_alpha' p, hwGH3H_zero p, hwH3_zero p, hwGH4G_zero p]
  have haGHG_zero : aGH_G = 0 := funext fun ⟨r, hr⟩ ↦ by
    cases r with
    | part1 t i => exact False.elim (h1_nGH t i hr)
    | part2 t i => exact False.elim (h2_nGH t i hr)
    | part3 t i =>
      have h := hwGH3G_zero (t, i); dsimp only [wGH3_G] at h
      split_ifs at h; exact h
    | part4 t i =>
      have h := hwGH4G_zero (t, i); dsimp only [wGH4_G] at h
      split_ifs at h; exact h
    | part5 t j => exact False.elim (h5_nGH t j hr)
    | part6 t j => exact False.elim (h6_nGH t j hr)
  have haGHH_zero : aGH_H = 0 := funext fun ⟨r, hr⟩ ↦ by
    cases r with
    | part1 t i => exact False.elim (h1_nGH t i hr)
    | part2 t i => exact False.elim (h2_nGH t i hr)
    | part3 t i =>
      have h := hwGH3H_zero (t, i); dsimp only [wGH3_H] at h
      split_ifs at h; exact h
    | part4 t i =>
      have h := hwGH4H_zero (t, i); dsimp only [wGH4_H] at h
      split_ifs at h; exact h
    | part5 t j => exact False.elim (h5_nGH t j hr)
    | part6 t j => exact False.elim (h6_nGH t j hr)
  have hbG_zero : bG = 0 := funext fun ⟨r, hr⟩ ↦ by
    cases r with
    | part1 t i => exact hbG1 t i hr
    | part2 t i => exact hbG2 t i hr
    | part3 t i =>
      have h := hwG3_zero (t, i); dsimp only [wG3] at h
      split_ifs at h; exact h
    | part4 t i =>
      have h := hwG4_zero (t, i); dsimp only [wG4] at h
      split_ifs at h; exact h
    | part5 t j => exact False.elim (h5_nG t j hr)
    | part6 t j => exact False.elim (h6_nG t j hr)
  have hbH_part5 : ∀ t j, ∀ h : MPECCompIdx.part5 t j ∈ P.toCompactMPEC.iHSet v,
      bH ⟨.part5 t j, h⟩ = 0 := fun t j h ↦ by
    have ev := eval_eq (.beta t j)
    rw [P.sum_igSet_mul_matR ag (.beta t j), haGHG_zero, haGHH_zero, hbG_zero] at ev
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at ev
    rw [sum_set_mul_ite bH (fun c ↦ compactMatQ K n m1 m2 c (.beta t j)) (.part5 t j) 1
      (by rw [compactMatQ_apply]; simp)
      (fun c _ hne ↦ by
        rw [compactMatQ_apply]; cases c with
        | part5 t' j' =>
          exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hne (by subst h1 h2; rfl)).elim
        | _ => rfl),
      one_mul, sum_ite_eq_single _ bH (.part5 t j) h] at ev
    exact ev
  have hbH_part6 : ∀ t j, ∀ h : MPECCompIdx.part6 t j ∈ P.toCompactMPEC.iHSet v,
      bH ⟨.part6 t j, h⟩ = 0 := fun t j h ↦ by
    have ev := eval_eq (.gamma t j)
    rw [P.sum_igSet_mul_matR ag (.gamma t j), haGHG_zero, haGHH_zero, hbG_zero] at ev
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at ev
    rw [sum_set_mul_ite bH (fun c ↦ compactMatQ K n m1 m2 c (.gamma t j)) (.part6 t j) 1
      (by rw [compactMatQ_apply]; simp)
      (fun c _ hne ↦ by
        rw [compactMatQ_apply]; cases c with
        | part6 t' j' =>
          exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hne (by subst h1 h2; rfl)).elim
        | _ => rfl),
      one_mul, sum_ite_eq_single _ bH (.part6 t j) h] at ev
    exact ev
  have hbH_zero : bH = 0 := funext fun ⟨r, hr⟩ ↦ by
    cases r with
    | part1 t i => exact hbH1 t i hr
    | part2 t i => exact hbH2 t i hr
    | part3 t i =>
      have h := hwH3_zero (t, i); dsimp only [wH3] at h
      split_ifs at h; exact h
    | part4 t i =>
      have h := hwH4_zero (t, i); dsimp only [wH4] at h
      split_ifs at h; exact h
    | part5 t j => exact hbH_part5 t j hr
    | part6 t j => exact hbH_part6 t j hr
  have hag_zero : ag = 0 := funext fun ⟨j, hj⟩ ↦ by
    cases j with
    | cLower =>
      have ev := eval_eq .C
      rw [haGHG_zero, haGHH_zero, hbG_zero, hbH_zero] at ev
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        P.sum_igSet_mul_matR ag .C] at ev
      have hno : MPECIneqIdx.cUpper ∉ P.toCompactMPEC.igSet v := fun hu ↦ by
        have hL' := hj; rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cLower] at hL'
        rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cUpper] at hu
        linarith
      rw [sum_ite_eq_zero _ ag .cUpper hno, sub_zero, sum_ite_eq_single _ ag .cLower hj] at ev
      exact ev
    | cUpper =>
      have ev := eval_eq .C
      rw [haGHG_zero, haGHH_zero, hbG_zero, hbH_zero] at ev
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        P.sum_igSet_mul_matR ag .C] at ev
      have hno : MPECIneqIdx.cLower ∉ P.toCompactMPEC.igSet v := fun hl ↦ by
        have hU' := hj; rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cUpper] at hU'
        rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_cLower] at hl
        linarith
      rw [sum_ite_eq_zero _ ag .cLower hno, zero_sub, sum_ite_eq_single _ ag .cUpper hj] at ev
      exact neg_eq_zero.mp ev
    | wbarLower k =>
      have ev := eval_eq (.wbar k)
      rw [haGHG_zero, haGHH_zero, hbG_zero, hbH_zero] at ev
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        P.sum_igSet_mul_matR ag (.wbar k)] at ev
      have hno : MPECIneqIdx.wbarUpper k ∉ P.toCompactMPEC.igSet v := fun hu ↦ by
        have hL' := hj; rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_wbarLower] at hL'
        rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_wbarUpper] at hu
        linarith [hwbarBox k]
      rw [sum_ite_eq_zero _ ag (.wbarUpper k) hno, sub_zero,
        sum_ite_eq_single _ ag (.wbarLower k) hj] at ev
      exact ev
    | wbarUpper k =>
      have ev := eval_eq (.wbar k)
      rw [haGHG_zero, haGHH_zero, hbG_zero, hbH_zero] at ev
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        P.sum_igSet_mul_matR ag (.wbar k)] at ev
      have hno : MPECIneqIdx.wbarLower k ∉ P.toCompactMPEC.igSet v := fun hl ↦ by
        have hU' := hj; rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_wbarUpper] at hU'
        rw [MPEC.mem_igSet_iff, toCompactMPEC_ineqCon_wbarLower] at hl
        linarith [hwbarBox k]
      rw [sum_ite_eq_zero _ ag (.wbarLower k) hno, zero_sub,
        sum_ite_eq_single _ ag (.wbarUpper k) hj] at ev
      exact neg_eq_zero.mp ev
  refine ⟨funext fun r ↦ ?_, funext fun r ↦ ?_⟩
  · rcases r with j | (i | i)
    · exact congr_fun hag_zero j
    · exact congr_fun haGHG_zero i
    · exact congr_fun haGHH_zero i
  · rcases r with i | i
    · exact congr_fun hbG_zero i
    · exact congr_fun hbH_zero i

/-- Under non-degenerate hyperparameter box bounds `C_lb < C_ub` and `w̄_lb < w̄_ub`, validation
non-boundary `x_iᵀ w^t ≠ 0`, strict feature bounds `-w̄ < w^t < w̄`, positive definiteness of
`B̄ = (B Bᵀ)_{Λ_1 ∪ Λ_3, Λ_1 ∪ Λ_3}`, and absence of biactive complementarity constraints
`P.toCompactMPEC.iGHSet v = ∅`, unrelaxed `Optimization.MPEC.HasMPECMFCQ` holds at `v`. -/
theorem hasMPECMFCQ_of_strict_bounds_of_posDef_of_iGHSet_eq_empty
    (P : SVCProblem K n m1 m2) (hK : 0 < K) (hm1 : 0 < m1) {v : MPECVar K n m1 m2}
    (hv : P.toCompactMPEC.IsFeasible v)
    (hcBox : P.cLb < P.cUb)
    (hwbarBox : ∀ j, P.wbarLb j < P.wbarUb j)
    (hnb : ∀ (t : Fin K) (i : Fin m1),
      P.xVal t i ⬝ᵥ P.wHat t (v.alpha t) (v.beta t) (v.gamma t) ≠ 0)
    (hwStrict : ∀ (t : Fin K) (j : Fin n),
      -v.wbar j < P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j ∧
        P.wHat t (v.alpha t) (v.beta t) (v.gamma t) j < v.wbar j)
    (hBBar : (P.bBarMatrix v).PosDef)
    (hempty : P.toCompactMPEC.iGHSet v = ∅) :
    P.toCompactMPEC.HasMPECMFCQ v :=
  (P.hasRelaxedMPECMFCQ_iff_hasMPECMFCQ_of_iGHSet_eq_empty hempty).mp
    (P.hasRelaxedMPECMFCQ_toCompactMPEC_of_strict_bounds_of_posDef hK hm1 hv hcBox hwbarBox hnb
      hwStrict hBBar)

/-- If the active training margin rows `r ↦ P.matB r.1` indexed by `r : P.activeTrainMarginSet v`
are linearly independent over `ℝ`, then `P.bBarMatrix v = (B Bᵀ)_{Λ_1 ∪ Λ_3, Λ_1 ∪ Λ_3}` is
positive definite. -/
theorem bBarMatrix_posDef_of_linearIndependent_rows
    (P : SVCProblem K n m1 m2) (v : MPECVar K n m1 m2)
    (hlin : LinearIndependent ℝ (fun r : P.activeTrainMarginSet v ↦ P.matB r.1)) :
    (P.bBarMatrix v).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (P.bBarMatrix_posSemidef v).isHermitian fun x hx ↦
    ?_
  have hsum_sq : star x ⬝ᵥ (P.bBarMatrix v *ᵥ x) =
      ∑ c : Fin K × Fin n, (∑ r : P.activeTrainMarginSet v, x r * P.matB r.1 c) ^ 2 := by
    calc star x ⬝ᵥ (P.bBarMatrix v *ᵥ x)
        = ∑ r₁ : P.activeTrainMarginSet v, ∑ r₂ : P.activeTrainMarginSet v,
            ∑ c : Fin K × Fin n, (x r₁ * P.matB r₁.1 c) * (x r₂ * P.matB r₂.1 c) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, bBarMatrix_apply,
            Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦
            Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ r₁ : P.activeTrainMarginSet v, ∑ c : Fin K × Fin n,
            ∑ r₂ : P.activeTrainMarginSet v, (x r₁ * P.matB r₁.1 c) * (x r₂ * P.matB r₂.1 c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : Fin K × Fin n, ∑ r₁ : P.activeTrainMarginSet v,
            ∑ r₂ : P.activeTrainMarginSet v, (x r₁ * P.matB r₁.1 c) * (x r₂ * P.matB r₂.1 c) :=
          Finset.sum_comm
      _ = ∑ c : Fin K × Fin n, (∑ r : P.activeTrainMarginSet v, x r * P.matB r.1 c) ^ 2 := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring
  rw [hsum_sq]
  have hne0 : (∑ r : P.activeTrainMarginSet v, x r • P.matB r.1) ≠ 0 := by
    intro hsum
    exact hx (funext ((Fintype.linearIndependent_iff.mp hlin) x hsum))
  obtain ⟨c, hc⟩ : ∃ c : Fin K × Fin n,
      (∑ r : P.activeTrainMarginSet v, x r * P.matB r.1 c) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (funext fun c ↦ by simpa [Finset.sum_apply, smul_eq_mul] using h c)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨c, Finset.mem_univ c, sq_pos_of_ne_zero hc⟩

end SVCProblem
end MainTheorems

end Papers.arxiv_2312_10848
