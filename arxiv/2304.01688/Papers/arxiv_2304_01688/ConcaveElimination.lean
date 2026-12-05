module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.ConcaveDuality

import Mathlib.Tactic.FinCases

/-!
# Concave Dual-Variable Elimination for $\Gamma$-Counterparts

Dual-variable elimination for concave
objective uncertainty in `Papers.arxiv_2304_01688.gammaCounterpart`, plus a genuinely nonlinear
concave `Fin 2` non-vacuity witness:

- `Papers.arxiv_2304_01688.concaveTheta`,
  `Papers.arxiv_2304_01688.gammaDeviation_le_concaveTheta`,
  `Papers.arxiv_2304_01688.concaveTheta_nonneg`.
- `Papers.arxiv_2304_01688.concaveElimSubObj`,
  `Papers.arxiv_2304_01688.concaveElimCounterpart`,
  `Papers.arxiv_2304_01688.gammaCounterpart_eq_concaveElimCounterpart`,
  `Papers.arxiv_2304_01688.gammaCounterpart_eq_concaveElimCounterpart_of_mem_ri`.
- `Papers.arxiv_2304_01688.fin2_concave_gamma_counterpart_witness`.

## Source correspondence

Corresponds to `arXiv:2304.01688v1`, `Non_Linear_Objective_Functions_OR.tex`,
`\label{Rem:Concave}` and `\label{Reform:Concave}` (lines 1604--1622).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

open TauCeti (piDotPairing)
open VariationalAnalysis (concaveConjugate supportFun)

/-! ### Private `EReal`, pairing, and budget helpers -/

section Helpers

private lemma coe_finset_sum_ereal {γ : Type*} (s : Finset γ) (g : γ → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, EReal.coe_add, ih]

private lemma coe_max_ereal (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma piDotPairing_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ]
    (A : Matrix κ μ ℝ) (ζ : μ → ℝ) (v : κ → ℝ) :
    TauCeti.piDotPairing κ (A *ᵥ ζ) v = TauCeti.piDotPairing μ ζ (Aᵀ *ᵥ v) := by
  simp only [TauCeti.piDotPairing_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma discreteBudgetMax_le_real_threshold {ι : Type*} [Fintype ι] (Γ : ℕ) (a : ι → ℝ)
    {r : ℝ} (hr : 0 ≤ r) :
    Optimization.discreteBudgetMax Γ a ≤ (Γ : ℝ) * r + ∑ i : ι, max 0 (a i - r) := by
  refine Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_
  calc ∑ i ∈ S, a i
      ≤ ∑ i ∈ S, (r + max 0 (a i - r)) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [le_max_right 0 (a i - r)]
    _ = (S.card : ℝ) * r + ∑ i ∈ S, max 0 (a i - r) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Γ : ℝ) * r + ∑ i : ι, max 0 (a i - r) :=
          add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hr)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun _ _ _ ↦ le_max_left 0 _)

private lemma discreteBudgetMax_fin2_unit {a b : ℝ} (ha : 0 ≤ a) :
    Optimization.discreteBudgetMax 1 (![a, b] : Fin 2 → ℝ) = max a b := by
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_) ?_
  · rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simpa using le_max_of_le_left ha
    · have hcard : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi₀, fun j hj ↦ Finset.card_le_one.mp hS j hj i₀ hi₀⟩
      subst hcard
      fin_cases i₀ <;> simp
  · refine max_le ?_ ?_
    · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {0}) (by simp)
    · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {1}) (by simp)

end Helpers

/-! ### Section 4: Concave dual-variable elimination -/

section ConcaveElim

/-- Dualized termwise deviation threshold
$\theta(h, \mathrm{domA}, A, Z, \overline{u}, v) :=
\overline{u}^\top v + \delta^*(A^\top v \mid Z) - h_*(v) - h(\overline{u})$ in `EReal`. -/
noncomputable def concaveTheta {κ μ : Type*} [Fintype κ] [Fintype μ]
    (h : (κ → ℝ) → ℝ) (domA : Set (κ → ℝ)) (A : Matrix κ μ ℝ) (Z : Set (μ → ℝ))
    (uBar v : κ → ℝ) : EReal :=
  (piDotPairing κ uBar v : EReal) + supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) -
    concaveConjugate (piDotPairing κ) h domA v - (h uBar : EReal)

lemma concaveTheta_def {κ μ : Type*} [Fintype κ] [Fintype μ]
    (h : (κ → ℝ) → ℝ) (domA : Set (κ → ℝ)) (A : Matrix κ μ ℝ) (Z : Set (μ → ℝ))
    (uBar : κ → ℝ) :
    concaveTheta h domA A Z uBar = fun v ↦ (piDotPairing κ uBar v : EReal) +
      supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) - concaveConjugate (piDotPairing κ) h domA v -
      (h uBar : EReal) := rfl

@[grind =]
lemma concaveTheta_apply {κ μ : Type*} [Fintype κ] [Fintype μ]
    (h : (κ → ℝ) → ℝ) (domA : Set (κ → ℝ)) (A : Matrix κ μ ℝ) (Z : Set (μ → ℝ))
    (uBar v : κ → ℝ) :
    concaveTheta h domA A Z uBar v = (piDotPairing κ uBar v : EReal) +
      supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) - concaveConjugate (piDotPairing κ) h domA v -
      (h uBar : EReal) := rfl

/-- **Weak duality between worst-case deviation and `concaveTheta`**: whenever
`U = (fun ζ ↦ uBar + A *ᵥ ζ) '' Z ⊆ domA`, `gammaDeviation (fun _ y ↦ h y) U uBar ()` never
exceeds `concaveTheta h domA A Z uBar v` for any `v : κ → ℝ`. -/
theorem gammaDeviation_le_concaveTheta {κ μ : Type*} [Fintype κ] [Fintype μ]
    (h : (κ → ℝ) → ℝ) {domA : Set (κ → ℝ)} (A : Matrix κ μ ℝ) {Z : Set (μ → ℝ)}
    (uBar : κ → ℝ) (hU_sub : (fun ζ ↦ uBar + A *ᵥ ζ) '' Z ⊆ domA) (v : κ → ℝ) :
    gammaDeviation (fun (_ : Unit) u ↦ h u) ((fun ζ ↦ uBar + A *ᵥ ζ) '' Z) uBar () ≤
      concaveTheta h domA A Z uBar v := by
  rw [gammaDeviation_eq_iSup_sub, concaveTheta_apply]
  refine iSup₂_le fun u hu ↦ ?_; rcases hu with ⟨ζ, hζ, rfl⟩
  have hmem_dom : uBar + A *ᵥ ζ ∈ domA := hU_sub ⟨ζ, hζ, rfl⟩
  have hS_ge : (piDotPairing μ ζ (Aᵀ *ᵥ v) : EReal) ≤ supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) :=
    VariationalAnalysis.le_supportFun (piDotPairing μ) hζ (Aᵀ *ᵥ v)
  have hS_ne_bot : supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) ≠ ⊥ :=
    (lt_of_lt_of_le (EReal.bot_lt_coe _) hS_ge).ne'
  have hC_le : concaveConjugate (piDotPairing κ) h domA v ≤
      ((piDotPairing κ (uBar + A *ᵥ ζ) v - h (uBar + A *ᵥ ζ) : ℝ) : EReal) :=
    VariationalAnalysis.concaveConjugate_le (piDotPairing κ) h hmem_dom v
  have hC_ne_top : concaveConjugate (piDotPairing κ) h domA v ≠ ⊤ :=
    (lt_of_le_of_lt hC_le (EReal.coe_lt_top _)).ne
  rcases eq_or_ne (supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v)) ⊤ with hS_top | hS_ne_top
  · have hfirst_top : (piDotPairing κ uBar v : EReal) +
        supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) = ⊤ := by rw [hS_top, EReal.coe_add_top]
    have hnegC_ne_bot : -concaveConjugate (piDotPairing κ) h domA v ≠ ⊥ := by
      rw [ne_eq, EReal.neg_eq_bot_iff]; exact hC_ne_top
    rw [hfirst_top, sub_eq_add_neg (⊤ : EReal) _, EReal.top_add_of_ne_bot hnegC_ne_bot,
      EReal.top_sub_coe]; exact le_top
  rcases eq_or_ne (concaveConjugate (piDotPairing κ) h domA v) ⊥ with hC_bot | hC_ne_bot
  · have hfirst_ne_bot : ((piDotPairing κ uBar v : EReal) +
        supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v)) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hS_ne_bot⟩
    rw [hC_bot, sub_eq_add_neg _ (⊥ : EReal), EReal.neg_bot,
      EReal.add_top_of_ne_bot hfirst_ne_bot, EReal.top_sub_coe]; exact le_top
  lift supportFun (piDotPairing μ) Z (Aᵀ *ᵥ v) to ℝ using ⟨hS_ne_top, hS_ne_bot⟩ with s
  lift concaveConjugate (piDotPairing κ) h domA v to ℝ using ⟨hC_ne_top, hC_ne_bot⟩ with c
  rw [EReal.coe_le_coe_iff] at hS_ge hC_le
  rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hlin : piDotPairing κ (uBar + A *ᵥ ζ) v =
      piDotPairing κ uBar v + piDotPairing μ ζ (Aᵀ *ᵥ v) := by
    rw [map_add, LinearMap.add_apply, piDotPairing_mulVec]
  linarith

/-- Whenever `uBar ∈ U ⊆ domA`, `concaveTheta h domA A Z uBar v` is nonnegative for every
`v : κ → ℝ`. -/
theorem concaveTheta_nonneg {κ μ : Type*} [Fintype κ] [Fintype μ]
    (h : (κ → ℝ) → ℝ) {domA : Set (κ → ℝ)} (A : Matrix κ μ ℝ) {Z : Set (μ → ℝ)}
    {uBar : κ → ℝ} (huBar : uBar ∈ (fun ζ ↦ uBar + A *ᵥ ζ) '' Z)
    (hU_sub : (fun ζ ↦ uBar + A *ᵥ ζ) '' Z ⊆ domA) (v : κ → ℝ) :
    0 ≤ concaveTheta h domA A Z uBar v :=
  (gammaDeviation_nonneg (fun (_ : Unit) u ↦ h u) huBar ()).trans
    (gammaDeviation_le_concaveTheta h A uBar hU_sub v)

variable {ι α : Type*} {β γ : ι → Type*} [Fintype ι] [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

/-- Threshold subproblem value at `k : Option ι` for the concave dual-variable-eliminated
$\Gamma$-counterpart `\eqref{Reform:Concave}`. -/
noncomputable def concaveElimSubObj (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) (k : Option ι) : EReal :=
  ⨅ x ∈ X, ⨅ v : (∀ i, β i → ℝ),
    ((Γ : EReal) * Option.elim k (0 : EReal)
        (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)) +
      ∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) -
          Option.elim k (0 : EReal)
            (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)))))

lemma concaveElimSubObj_def (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : concaveElimSubObj X f domA A Z uBar Γ = fun k ↦
      ⨅ x ∈ X, ⨅ v : (∀ i, β i → ℝ), ((Γ : EReal) * Option.elim k (0 : EReal)
          (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)) +
        ∑ i : ι, ((f i x (uBar i) : EReal) + max 0 (concaveTheta (f i x) (domA i) (A i) (Z i)
          (uBar i) (v i) - Option.elim k (0 : EReal)
            (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j))))) := rfl

@[grind =]
lemma concaveElimSubObj_apply (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) (k : Option ι) : concaveElimSubObj X f domA A Z uBar Γ k =
      ⨅ x ∈ X, ⨅ v : (∀ i, β i → ℝ), ((Γ : EReal) * Option.elim k (0 : EReal)
          (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)) +
        ∑ i : ι, ((f i x (uBar i) : EReal) + max 0 (concaveTheta (f i x) (domA i) (A i) (Z i)
          (uBar i) (v i) - Option.elim k (0 : EReal)
            (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j))))) := rfl

@[simp, grind =]
lemma concaveElimSubObj_none (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) :
    concaveElimSubObj X f domA A Z uBar Γ none = ⨅ x ∈ X, ⨅ v : (∀ i, β i → ℝ),
      ∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i))) := by
  simp [concaveElimSubObj_apply]

@[simp, grind =]
lemma concaveElimSubObj_some (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) (j : ι) :
    concaveElimSubObj X f domA A Z uBar Γ (some j) = ⨅ x ∈ X, ⨅ v : (∀ i, β i → ℝ),
      ((Γ : EReal) * concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j) +
        ∑ i : ι, ((f i x (uBar i) : EReal) +
          max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) -
            concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)))) := by
  simp [concaveElimSubObj_apply]

@[simp, grind =]
lemma concaveElimSubObj_empty (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) (k : Option ι) : concaveElimSubObj (∅ : Set α) f domA A Z uBar Γ k = ⊤ := by
  simp [concaveElimSubObj_apply]

/-- Concave dual-variable-eliminated $\Gamma$-counterpart `\eqref{Reform:Concave}` in `EReal`. -/
noncomputable def concaveElimCounterpart (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : EReal :=
  ⨅ k : Option ι, concaveElimSubObj X f domA A Z uBar Γ k

lemma concaveElimCounterpart_def (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) : concaveElimCounterpart X f domA A Z uBar = fun (Γ : ℕ) ↦
      ⨅ k : Option ι, concaveElimSubObj X f domA A Z uBar Γ k := rfl

@[grind =]
lemma concaveElimCounterpart_apply (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : concaveElimCounterpart X f domA A Z uBar Γ =
      ⨅ k : Option ι, concaveElimSubObj X f domA A Z uBar Γ k := rfl

@[simp, grind =]
lemma concaveElimCounterpart_empty (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) : concaveElimCounterpart (∅ : Set α) f domA A Z uBar Γ = ⊤ := by
  simp [concaveElimCounterpart_apply]

omit [Fintype ι] in
private lemma concaveElim_sum_ne_bot (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (x : α) (v : ∀ i, β i → ℝ) (t : EReal) (s : Finset ι) :
    (∑ i ∈ s, ((f i x (uBar i) : EReal) +
      max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) - t))) ≠ ⊥ := by
  have hle : ((∑ i ∈ s, f i x (uBar i) : ℝ) : EReal) ≤
      ∑ i ∈ s, ((f i x (uBar i) : EReal) +
        max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) - t)) := by
    rw [coe_finset_sum_ereal]
    exact Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (le_max_left 0 _)
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'

private lemma concaveElim_obj_eq_top_of_exists_top (f : ∀ i, α → (β i → ℝ) → ℝ)
    (domA : ∀ i, Set (β i → ℝ)) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (x : α) {Γ : ℕ} (hΓ : 1 ≤ Γ)
    (ht_nonneg : ∀ i (w : β i → ℝ), 0 ≤ concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) w)
    (k : Option ι) (v : ∀ i, β i → ℝ)
    {i₀ : ι} (hi₀ : concaveTheta (f i₀ x) (domA i₀) (A i₀) (Z i₀) (uBar i₀) (v i₀) = ⊤) :
    (Γ : EReal) * Option.elim k (0 : EReal)
        (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)) +
      ∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) -
          Option.elim k (0 : EReal)
            (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)))) = ⊤ := by
  classical
  set θ_v : EReal := Option.elim k (0 : EReal)
    (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j))
  have hθ_nonneg : 0 ≤ θ_v := by
    cases k with | none => exact le_rfl | some j => exact ht_nonneg j (v j)
  rcases eq_or_ne θ_v ⊤ with hθ_top | hθ_ne_top
  · rw [hθ_top, ← EReal.coe_natCast, EReal.coe_mul_top_of_pos (Nat.cast_pos.mpr hΓ),
      EReal.top_add_of_ne_bot (concaveElim_sum_ne_bot f domA A Z uBar x v ⊤ Finset.univ)]
  · have hθ_ne_bot : θ_v ≠ ⊥ := (lt_of_lt_of_le EReal.bot_lt_zero hθ_nonneg).ne'
    lift θ_v to ℝ using ⟨hθ_ne_top, hθ_ne_bot⟩ with r
    have hfirst_ne_bot : ((Γ : EReal) * (r : EReal)) ≠ ⊥ := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
    have hsum_top : (∑ i : ι, ((f i x (uBar i) : EReal) +
        max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) - (r : EReal)))) = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀,
        show (⊤ : EReal) - (r : EReal) = ⊤ from rfl, max_eq_right le_top, EReal.coe_add_top,
        EReal.top_add_of_ne_bot
          (concaveElim_sum_ne_bot f domA A Z uBar x v (r : EReal) (Finset.univ.erase i₀))]
    rw [hsum_top, EReal.add_top_of_ne_bot hfirst_ne_bot]

/-- **Concave dual-variable elimination (`\label{Rem:Concave}`, `domA`-parametric form)**:
for `1 ≤ Γ`, convex `Z i`, `U i ⊆ domA i`, `f i x` concave on `domA i`, overlapping intrinsic
interiors, and `uBar i ∈ U i`, `gammaCounterpart` equals `concaveElimCounterpart` in `EReal`. -/
theorem gammaCounterpart_eq_concaveElimCounterpart
    (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ) (domA : ∀ i, Set (β i → ℝ))
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i)) (hU_sub : ∀ i, (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i ⊆ domA i)
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ (domA i) (f i x))
    (hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ (domA i)).Nonempty)
    (huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      concaveElimCounterpart X f domA A Z uBar Γ := by
  let U : ∀ i, Set (β i → ℝ) := fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i
  have hcomm : concaveElimCounterpart X f domA A Z uBar Γ =
      ⨅ x ∈ X, ⨅ k : Option ι, ⨅ v : (∀ i, β i → ℝ),
        ((Γ : EReal) * Option.elim k (0 : EReal)
            (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)) +
          ∑ i : ι, ((f i x (uBar i) : EReal) +
            max 0 (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) -
              Option.elim k (0 : EReal)
                (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j))))) := by
    rw [concaveElimCounterpart_apply]; simp_rw [concaveElimSubObj_apply]
    exact le_antisymm
      (le_iInf₂ fun x hx ↦ le_iInf fun k ↦ (iInf_le _ k).trans (iInf₂_le x hx))
      (le_iInf fun k ↦ le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans (iInf_le _ k))
  rw [gammaCounterpart_apply, hcomm]
  refine iInf_congr fun x ↦ iInf_congr fun hx ↦ ?_
  have hweak : ∀ i (w : β i → ℝ), gammaDeviation (f i) (U i) (uBar i) x ≤
      concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) w := fun i w ↦ by
    have hle := gammaDeviation_le_concaveTheta (f i x) (A i) (uBar i) (hU_sub i) w
    rw [gammaDeviation_eq_iSup_sub] at hle ⊢; exact hle
  have ht_nonneg : ∀ i (w : β i → ℝ),
      0 ≤ concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) w := fun i w ↦
    concaveTheta_nonneg (f i x) (A i) (huBar i) (hU_sub i) w
  by_cases htop : ∃ i₀ : ι, gammaDeviation (f i₀) (U i₀) (uBar i₀) x = ⊤
  · obtain ⟨i₀, hi₀⟩ := htop
    rw [gammaSubsetObj_sup_eq_top_of_exists_top hΓ hi₀]
    refine (top_unique (le_iInf fun k ↦ le_iInf fun v ↦ ?_)).symm
    rw [concaveElim_obj_eq_top_of_exists_top f domA A Z uBar x hΓ ht_nonneg k v
      (top_unique (hi₀ ▸ hweak i₀ (v i₀)))]
  · push Not at htop
    rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar Γ htop]
    let a : ι → ℝ := fun i ↦ (gammaDeviation (f i) (U i) (uBar i) x).toReal
    have ha_coe : ∀ i, ((a i : ℝ) : EReal) = gammaDeviation (f i) (U i) (uBar i) x :=
      fun i ↦ EReal.coe_toReal (htop i) (gammaDeviation_ne_bot (f i) (huBar i) x)
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i ↦ by
      rw [← EReal.coe_le_coe_iff, ha_coe i, EReal.coe_zero]
      exact gammaDeviation_nonneg (f i) (huBar i) x
    refine le_antisymm ?_ ?_
    · refine le_iInf fun k ↦ le_iInf fun v ↦ ?_
      by_cases hv_top : ∃ i₀ : ι,
          concaveTheta (f i₀ x) (domA i₀) (A i₀) (Z i₀) (uBar i₀) (v i₀) = ⊤
      · obtain ⟨i₀, hi₀⟩ := hv_top
        rw [concaveElim_obj_eq_top_of_exists_top f domA A Z uBar x hΓ ht_nonneg k v hi₀]
        exact le_top
      · push Not at hv_top
        let b : ι → ℝ :=
          fun i ↦ (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i)).toReal
        have hb_coe : ∀ i, ((b i : ℝ) : EReal) =
            concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) := fun i ↦
          EReal.coe_toReal (hv_top i)
            (lt_of_lt_of_le EReal.bot_lt_zero (ht_nonneg i (v i))).ne'
        let r : ℝ := Option.elim k 0 b
        have hr_nonneg : 0 ≤ r := by
          cases k with
          | none => exact le_rfl
          | some j =>
            rw [← EReal.coe_le_coe_iff, EReal.coe_zero]; dsimp [r]; rw [hb_coe j]
            exact ht_nonneg j (v j)
        have hθ_coe : Option.elim k (0 : EReal)
            (fun j ↦ concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)) = (r : EReal) :=
          by cases k with | none => rfl | some j => exact (hb_coe j).symm
        have hle_real : (∑ i : ι, f i x (uBar i)) + Optimization.discreteBudgetMax Γ a ≤
            (Γ : ℝ) * r + ∑ i : ι, (f i x (uBar i) + max 0 (b i - r)) := by
          have h1 := discreteBudgetMax_le_real_threshold Γ a hr_nonneg
          have h2 : ∑ i : ι, max 0 (a i - r) ≤ ∑ i : ι, max 0 (b i - r) :=
            Finset.sum_le_sum fun i _ ↦ max_le_max_left 0 (sub_le_sub_right (by
              rw [← EReal.coe_le_coe_iff, ha_coe i, hb_coe i]; exact hweak i (v i)) r)
          rw [Finset.sum_add_distrib]; linarith
        have hrhs : (((Γ : ℝ) * r + ∑ i : ι, (f i x (uBar i) + max 0 (b i - r)) : ℝ) : EReal) =
            (Γ : EReal) * (r : EReal) + ∑ i : ι, ((f i x (uBar i) : EReal) + max 0
              (concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) (v i) - (r : EReal))) := by
          rw [EReal.coe_add, EReal.coe_mul, EReal.coe_natCast, coe_finset_sum_ereal]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
            rw [EReal.coe_add, ← EReal.coe_zero, coe_max_ereal, EReal.coe_sub, hb_coe i])
        rw [hθ_coe, ← hrhs, EReal.coe_le_coe_iff]; exact hle_real
    · obtain ⟨k₀, hk₀⟩ := Optimization.exists_threshold_eq_discreteBudgetMax Γ ha_nonneg
      have hv_ex : ∀ i : ι, ∃ v_i : β i → ℝ,
          concaveTheta (f i x) (domA i) (A i) (Z i) (uBar i) v_i = (a i : EReal) := fun i ↦ by
        obtain ⟨v_i, hv_le⟩ := (gammaDeviation_le_iff_exists_concaveConjugate_le (f i) (A i)
          (uBar i) (hZ i) (hU_sub i) (hf x hx i) (hri i) (a i)).mp (ha_coe i).symm.le
        rw [← concaveTheta_apply] at hv_le
        exact ⟨v_i, le_antisymm hv_le ((ha_coe i).symm ▸ hweak i v_i)⟩
      choose v hv using hv_ex
      refine iInf_le_of_le k₀ (iInf_le_of_le v ?_)
      have hθ_coe : Option.elim k₀ (0 : EReal) (fun j ↦
          concaveTheta (f j x) (domA j) (A j) (Z j) (uBar j) (v j)) =
          ((Option.elim k₀ 0 a : ℝ) : EReal) := by
        cases k₀ with | none => simp | some j => simp [hv j]
      have hsum_eq : (∑ i : ι, ((f i x (uBar i) : EReal) + max 0 (concaveTheta (f i x)
          (domA i) (A i) (Z i) (uBar i) (v i) - ((Option.elim k₀ 0 a : ℝ) : EReal)))) =
          ((∑ i : ι, (f i x (uBar i) + max 0 (a i - Option.elim k₀ 0 a)) : ℝ) : EReal) := by
        rw [coe_finset_sum_ereal]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hv i, ← EReal.coe_sub, ← EReal.coe_zero, ← coe_max_ereal, ← EReal.coe_add]
      rw [hθ_coe, hsum_eq, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff, Finset.sum_add_distrib]; linarith

/-- **Exact `\label{Ass:General}` specialization of `gammaCounterpart_eq_concaveElimCounterpart`**
with `domA i = U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i` and
`huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ (U i)`. -/
theorem gammaCounterpart_eq_concaveElimCounterpart_of_mem_ri
    (X : Set α) (f : ∀ i, α → (β i → ℝ) → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (hf : ∀ x ∈ X, ∀ i, ConcaveOn ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) (f i x))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      concaveElimCounterpart X f (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) A Z uBar Γ :=
  gammaCounterpart_eq_concaveElimCounterpart X f _ A Z uBar hZ (fun _ ↦ Set.Subset.rfl) hf
    (fun i ↦ ⟨uBar i, huBar_int i, huBar_int i⟩) (fun i ↦ intrinsicInterior_subset (huBar_int i))
    hΓ

end ConcaveElim

/-! ### Non-vacuity witness on `Fin 2` -/

section NonVacuityWitnesses

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` for genuinely nonlinear concave objective
uncertainty satisfying all hypotheses of `\label{Ass:General}`: for `X = {![1, 0], ![0, 1]}`,
`f i x u = -(u 0 - x i) ^ 2`, `uBar i = ![0]`, `A i = 1`, `Z i = Set.Icc (-1) 1`, and
`U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i`, every nominal objective equals `-1` whereas
`gammaCounterpart`, `concaveDualCounterpart`, and `concaveElimCounterpart` all evaluate to `0`. -/
theorem fin2_concave_gamma_counterpart_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let f : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun i x u ↦ -(u 0 - x i) ^ 2
    let uBar : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ ↦ ![0]
    let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Z : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun _ ↦ Set.Icc (-1) 1
    let U : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i
    (∀ i : Fin 2, Convex ℝ (Z i)) ∧
      (∀ x ∈ X, ∀ i : Fin 2, ConcaveOn ℝ (U i) (f i x)) ∧
      (∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U i)) ∧
      (∀ x ∈ X, (∑ i : Fin 2, f i x (uBar i)) = -1) ∧
      gammaCounterpart X f U uBar 1 = 0 ∧
      concaveDualCounterpart X f U A Z uBar 1 = 0 ∧
      concaveElimCounterpart X f U A Z uBar 1 = 0 := by
  intro X f uBar A Z U
  have huBar_zero : ∀ i : Fin 2, uBar i = 0 := fun _ ↦ by ext j; fin_cases j; simp [uBar]
  have hU_eq : ∀ i : Fin 2, U i = Z i := fun i ↦ by ext u; simp [U, huBar_zero i, A]
  have hZ : ∀ i : Fin 2, Convex ℝ (Z i) := fun _ ↦ convex_Icc (-1) 1
  have hf : ∀ x ∈ X, ∀ i : Fin 2, ConcaveOn ℝ (U i) (f i x) := fun x _ i ↦ by
    rw [hU_eq i]; refine ⟨hZ i, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    have hdiff : 0 ≤ a * b * (u 0 - v 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a * u 0 + b * v 0 - x i) ^ 2 =
        a * (u 0 - x i) ^ 2 + b * (v 0 - x i) ^ 2 - a * b * (u 0 - v 0) ^ 2 := by
      have h1 : (a * u 0 + b * v 0 - (a + b) * x i) ^ 2 = (a + b) *
          (a * (u 0 - x i) ^ 2 + b * (v 0 - x i) ^ 2) - a * b * (u 0 - v 0) ^ 2 := by ring
      simpa [hab] using h1
    linarith [hid, hdiff]
  have huBar_int : ∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U i) := fun i ↦ by
    rw [huBar_zero i, hU_eq i]; refine interior_subset_intrinsicInterior ?_; rw [mem_interior]
    refine ⟨Metric.ball 0 1, fun z hz ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hb := abs_lt.mp ((Real.norm_eq_abs (z 0) ▸ norm_le_pi_norm z 0).trans_lt hz)
    exact ⟨fun j ↦ by fin_cases j; exact hb.1.le, fun j ↦ by fin_cases j; exact hb.2.le⟩
  have huBar : ∀ i : Fin 2, uBar i ∈ U i := fun i ↦ intrinsicInterior_subset (huBar_int i)
  have hnom : ∀ x ∈ X, (∑ i : Fin 2, f i x (uBar i)) = -1 := by
    rintro x (rfl | rfl) <;> (rw [Fin.sum_univ_two]; simp [f, uBar])
  have hsup_01 : ∀ c : ℝ, c = 0 ∨ c = 1 →
      gammaTermSup (fun (_ : Unit) u ↦ -(u 0 - c) ^ 2) (Set.Icc (-1 : Fin 1 → ℝ) 1) () = 0 :=
    fun c hc ↦ by
      refine le_antisymm (by rw [gammaTermSup_apply]; exact iSup₂_le fun u _ ↦
        EReal.coe_le_coe_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) ?_
      have hmem : (fun _ : Fin 1 ↦ c) ∈ Set.Icc (-1 : Fin 1 → ℝ) 1 := by
        rcases hc with rfl | rfl <;>
          exact ⟨fun j ↦ by fin_cases j; norm_num, fun j ↦ by fin_cases j; norm_num⟩
      have hle := le_gammaTermSup (fun (_ : Unit) u ↦ -(u 0 - c) ^ 2) hmem ()
      norm_num at hle; exact hle
  have hdev_val : ∀ (i : Fin 2) (c : ℝ), c = 0 ∨ c = 1 → gammaDeviation
      (fun (_ : Unit) u ↦ -(u 0 - c) ^ 2) (U i) (uBar i) () = ((c ^ 2 : ℝ) : EReal) :=
    fun i c hc ↦ by
      rw [gammaDeviation_apply, hU_eq i, hsup_01 c hc, zero_sub, ← EReal.coe_neg]
      simp [huBar_zero i]
  have hdev_x : ∀ x ∈ X, ∀ i : Fin 2,
      gammaDeviation (f i) (U i) (uBar i) x = ((x i ^ 2 : ℝ) : EReal) := by
    rintro x (rfl | rfl) i <;> fin_cases i
    · exact hdev_val 0 1 (Or.inr rfl)
    · exact hdev_val 1 0 (Or.inl rfl)
    · exact hdev_val 0 0 (Or.inl rfl)
    · exact hdev_val 1 1 (Or.inr rfl)
  have hgamma : gammaCounterpart X f U uBar 1 = 0 := by
    rw [gammaCounterpart_apply]
    have hpt : ∀ x ∈ X, (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦
        S.card ≤ 1), gammaSubsetObj f U uBar S x) = 0 := fun x hx ↦ by
      have hfin : ∀ i : Fin 2, gammaDeviation (f i) (U i) (uBar i) x ≠ ⊤ := fun i ↦ by
        rw [hdev_x x hx i]; exact EReal.coe_ne_top _
      rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar 1 hfin, hnom x hx]
      have hdmax : Optimization.discreteBudgetMax 1
          (fun i : Fin 2 ↦ (gammaDeviation (f i) (U i) (uBar i) x).toReal) = 1 := by
        rcases hx with rfl | rfl
        · rw [show (fun i : Fin 2 ↦ (gammaDeviation (f i) (U i) (uBar i) ![1, 0]).toReal) =
            ![1, 0] from by ext i; fin_cases i <;> simp [hdev_x _ (Or.inl rfl) _],
            discreteBudgetMax_fin2_unit zero_le_one]; norm_num
        · rw [show (fun i : Fin 2 ↦ (gammaDeviation (f i) (U i) (uBar i) ![0, 1]).toReal) =
            ![0, 1] from by ext i; fin_cases i <;> simp [hdev_x _ (Or.inr rfl) _],
            discreteBudgetMax_fin2_unit le_rfl]; norm_num
      rw [hdmax]; norm_num
    rw [iInf_pair, hpt _ (Or.inl rfl), hpt _ (Or.inr rfl), min_self]
  exact ⟨hZ, hf, huBar_int, hnom, hgamma,
    (gammaCounterpart_eq_concaveDualCounterpart_of_mem_ri X f A Z uBar hZ hf huBar_int
      (le_refl 1)).symm.trans hgamma,
    (gammaCounterpart_eq_concaveElimCounterpart_of_mem_ri X f A Z uBar hZ hf huBar_int
      (le_refl 1)).symm.trans hgamma⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_01688
