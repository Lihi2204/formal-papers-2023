module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.Constants
public import Papers.arxiv_2312_15774.LastSpinCavity

import Mathlib.Tactic

/-!
# Second Moments and Covariance of the Base Talagrand Basis

This module formalizes Section 3.2 of `main.tex`
(`arXiv:2312.15774v1`), computing the asymptotic variance and covariance of the base Talagrand
basis components `T_{1,2}`, `T_1`, and `S_1` in the high-temperature regime `0 ≤ β < betaPrime S`.

## Main declarations

- **Off-diagonal variance**: `lem_var_T12`, `lem_var_Tkl`.
- **Coupled `(T_1, S_1)` cavity relations**: `lem_relation1`, `lem_relation2`.
- **Variances, covariance, and combined theorem**: `lem_T1_var`, `lem_S1_var`, `lem_var_s1t1`,
  `scaledVarA1_eq_alt`, `scaledVarB1_eq_alt`, `thm_variance`, `lem_var_Tk`, `lem_var_Sk`,
  `lem_cov_SkTk`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - Section 3.2 (`\label{lem:var T12}`, `\label{thm: variance}`, `\label{lem: T1 var}`,
    `\label{lem:relation1}`, `\label{lem: S1 var}`, `\label{lem:relation2}`,
    `\label{lem: var s1t1}`, lines 901–1262).

## Formalization notes

- In `\label{lem:relation1}` (line 988), the second equation divides by `E` (which vanishes at
  `h = 0`) and displays `\nu_0(T_1^2)` instead of `\nu(T_1^2)`; `lem_relation1` formalizes the
  cleared form from line 1130 valid for all `0 ≤ β < betaPrime S` and `D, h : ℝ`.
- In `\label{thm: variance}`, `\label{lem: T1 var}`, and `\label{lem: S1 var}`, the alternative
  `1 / (2 * β^2 * N)` and `2 / (N * β^2)` expressions require `0 < β` and are stated under that
  additional hypothesis.
-/

public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 1. Cavity Reindexing, Parity Vanishing, and Basis Orthogonality Helpers -/

private lemma nuDisorderReplica_reindex {N S m n : ℕ} (β D h : ℝ) (e : Fin m ↪ Fin n)
    (F : Disorder N → (Fin m → Config N S) → ℝ) :
    nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦ F g (σ ∘ e)) =
      nuDisorderReplica (N := N) (S := S) β D h F := by
  simp only [nuDisorderReplica_def]; congr 1; ext g; exact quenchedExpect_reindex β D h g e (F g)

private lemma nuDisorderReplica_one_reindex {N S n : ℕ} (β D h : ℝ) (k : Fin n)
    (F : Disorder N → (Fin 1 → Config N S) → ℝ) :
    nuDisorderReplica (N := N) (S := S) β D h F = nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin n → Config N S) ↦ F g (fun _ ↦ σ k)) :=
  (nuDisorderReplica_reindex β D h ⟨fun _ ↦ k, fun _ _ _ ↦ Subsingleton.elim _ _⟩ F).symm

private lemma nu0Fixed_comp_equiv {S n : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin n))
    (F : (Fin n → Spin S) → ℝ) :
    nu0Fixed (S := S) β D h (fun s ↦ F (s ∘ π)) = nu0Fixed (S := S) β D h F := by
  rw [nu0Fixed_def, nu0Fixed_def, nu0Single_comp_equiv]

private lemma nu0Fixed_eq_zero_of_swap {S n : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin n))
    (F : (Fin n → Spin S) → ℝ) (hneg : ∀ s, F (s ∘ π) = -F s) :
    nu0Fixed (S := S) β D h F = 0 := by
  have h1 := nu0Fixed_comp_equiv (S := S) β D h π F
  have h2 : nu0Fixed (S := S) β D h (fun s ↦ F (s ∘ π)) = -nu0Fixed (S := S) β D h F := by
    simp_rw [hneg]; rw [nu0Fixed_def, nu0Fixed_def, nu0Single_neg]
  linarith

private lemma nu0Fixed_reindex {S m n : ℕ} (β D h : ℝ) (e : Fin m ↪ Fin n)
    (F : (Fin m → Spin S) → ℝ) :
    nu0Fixed (S := S) β D h (fun s ↦ F (s ∘ e)) = nu0Fixed (S := S) β D h F := by
  rw [nu0Fixed_def, nu0Fixed_def, nu0Single_reindex]

private lemma nu0Fixed_mul_sub_swap {S n : ℕ} (β D h : ℝ) (π : Equiv.Perm (Fin n))
    (F₀ : (Fin n → Spin S) → ℝ) (hsw : ∀ s, F₀ (s ∘ π) = -F₀ s)
    (A B : (Fin n → Spin S) → ℝ) (hB : ∀ s, B (s ∘ π) = B s) :
    nu0Fixed (S := S) β D h (fun s ↦ F₀ s * (A s - B s)) =
      nu0Fixed (S := S) β D h (fun s ↦ F₀ s * A s) := by
  have hz : nu0Fixed (S := S) β D h (fun s ↦ F₀ s * B s) = 0 :=
    nu0Fixed_eq_zero_of_swap β D h π _ fun s ↦ by simp only [hsw, hB]; ring
  rw [show (fun s ↦ F₀ s * (A s - B s)) = fun s ↦ F₀ s * A s - F₀ s * B s from by ext s; ring,
    nu0Fixed_def, nu0Single_sub, ← nu0Fixed_def, ← nu0Fixed_def, hz, sub_zero]

private lemma overlapMinus_comp {N S m n : ℕ} (hN : 1 ≤ N) (a b : Fin m) (e : Fin m ↪ Fin n)
    (σ : Fin n → Config N S) : overlapMinus hN a b (σ ∘ e) = overlapMinus hN (e a) (e b) σ := by
  simp only [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def, Function.comp_apply]

private lemma basisTkl_comp {N S m n : ℕ} (β D h : ℝ) (k l : Fin m) (e : Fin m ↪ Fin n)
    (g : Disorder N) (σ : Fin n → Config N S) :
    basisTkl (N := N) (S := S) β D h k l g (σ ∘ e) = basisTkl β D h (e k) (e l) g σ := by
  simp only [basisTkl_def, Function.comp_apply]

private lemma basisTk_comp {N S m n : ℕ} (β D h : ℝ) (k : Fin m) (e : Fin m ↪ Fin n)
    (g : Disorder N) (σ : Fin n → Config N S) :
    basisTk (N := N) (S := S) β D h k g (σ ∘ e) = basisTk β D h (e k) g σ := by simp [basisTk_def]

private lemma basisSl_comp {N S m n : ℕ} (β D h : ℝ) (k : Fin m) (e : Fin m ↪ Fin n)
    (g : Disorder N) (σ : Fin n → Config N S) :
    basisSl (N := N) (S := S) β D h k g (σ ∘ e) = basisSl β D h (e k) g σ := by simp [basisSl_def]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero α ℝ μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def isBasisDiagonalOrCorr {n : ℕ} : BasisIdx n → BasisIdx n → Bool
  | .tkl p, .tkl q => decide (p = q)
  | .tk k, .tk l | .tk k, .sk l | .sk k, .tk l | .sk k, .sk l => decide (k = l)
  | .t, .t | .t, .s | .s, .t | .s, .s => true
  | _, _ => false

private lemma isBasisDiagonalOrCorr_eq_false_imp {n : ℕ} {X Y : BasisIdx n}
    (h : isBasisDiagonalOrCorr X Y = false) : X ≠ Y ∧ ¬ BasisIdx.isCorrelatedPair X Y := by
  cases X <;> cases Y <;> simp_all [isBasisDiagonalOrCorr, BasisIdx.isCorrelatedPair_def, eq_comm]

private noncomputable def basisCov {N S n : ℕ} (β D h p q : ℝ) (X Y : BasisIdx n) : ℝ :=
  if isBasisDiagonalOrCorr X Y then nuDisorderReplica (N := N) (S := S) β D h
    (fun g (σ : Fin n → Config N S) ↦ basisEvalGen β D h p q X g σ * basisEvalGen β D h p q Y g σ)
  else 0

private lemma basisCov_eq_zero {N S n : ℕ} {β D h p q : ℝ} {X Y : BasisIdx n}
    (hxy : isBasisDiagonalOrCorr X Y = false) :
    basisCov (N := N) (S := S) β D h p q X Y = 0 := by
  simp only [basisCov, hxy, Bool.false_eq_true, ↓reduceIte]

private lemma basisCov_eq_nu {N S n : ℕ} (β D h p q : ℝ) {X Y : BasisIdx n}
    (hxy : isBasisDiagonalOrCorr X Y = true) :
    basisCov (N := N) (S := S) β D h p q X Y = nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin n → Config N S) ↦
        basisEvalGen β D h p q X g σ * basisEvalGen β D h p q Y g σ) := by
  simp only [basisCov, hxy, ↓reduceIte]

private lemma nuDisorderReplica_list_mul_list_basisEvalGen {N S n : ℕ} (β D h p q : ℝ)
    (l₁ l₂ : List (ℝ × BasisIdx n)) :
    nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
        (∑ i : Fin l₁.length, (l₁.get i).1 * basisEvalGen β D h p q (l₁.get i).2 g σ) *
          (∑ j : Fin l₂.length, (l₂.get j).1 * basisEvalGen β D h p q (l₂.get j).2 g σ)) =
      ∑ i : Fin l₁.length, ∑ j : Fin l₂.length, (l₁.get i).1 * (l₂.get j).1 *
        basisCov (N := N) (S := S) β D h p q (l₁.get i).2 (l₂.get j).2 := by
  let C : ℝ := 4 * (S : ℝ) ^ 2 + |p| + |q|
  let qterm : Fin l₁.length → Fin l₂.length → Disorder N → ℝ := fun i j g ↦
    ((l₁.get i).1 * (l₂.get j).1) * quenchedExpect β D h g (fun σ : Fin n → Config N S ↦
      basisEvalGen β D h p q (l₁.get i).2 g σ * basisEvalGen β D h p q (l₂.get j).2 g σ)
  have hint : ∀ i j, Integrable (qterm i j) (disorderMeasure N) := fun i j ↦ by
    refine Integrable.const_mul (integrable_quenchedExpect_of_bdd β D h
      (fun σ ↦ (continuous_basisEvalGen β D h p q (l₁.get i).2 σ).mul
        (continuous_basisEvalGen β D h p q (l₂.get j).2 σ)) ⟨C * C, fun g σ ↦ ?_⟩) _
    change |basisEvalGen β D h p q (l₁.get i).2 g σ * basisEvalGen β D h p q (l₂.get j).2 g σ| ≤ _
    rw [abs_mul]; exact mul_le_mul (abs_basisEvalGen_le β D h p q (l₁.get i).2 g σ)
      (abs_basisEvalGen_le β D h p q (l₂.get j).2 g σ) (abs_nonneg _)
      ((abs_nonneg _).trans (abs_basisEvalGen_le β D h p q (l₁.get i).2 g σ))
  have hinner : ∀ g : Disorder N, quenchedExpect (N := N) (S := S) β D h g
      (fun σ : Fin n → Config N S ↦
        (∑ i : Fin l₁.length, (l₁.get i).1 * basisEvalGen β D h p q (l₁.get i).2 g σ) *
          (∑ j : Fin l₂.length, (l₂.get j).1 * basisEvalGen β D h p q (l₂.get j).2 g σ)) =
      ∑ i : Fin l₁.length, ∑ j : Fin l₂.length, qterm i j g := fun g ↦ by
    rw [show (fun σ : Fin n → Config N S ↦
        (∑ i : Fin l₁.length, (l₁.get i).1 * basisEvalGen β D h p q (l₁.get i).2 g σ) *
          (∑ j : Fin l₂.length, (l₂.get j).1 * basisEvalGen β D h p q (l₂.get j).2 g σ)) =
        fun σ ↦ ∑ i : Fin l₁.length, ∑ j : Fin l₂.length, ((l₁.get i).1 * (l₂.get j).1) *
          (basisEvalGen β D h p q (l₁.get i).2 g σ * basisEvalGen β D h p q (l₂.get j).2 g σ)
      from by ext σ; rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring, quenchedExpect_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [quenchedExpect_finset_sum]
    exact Finset.sum_congr rfl fun j _ ↦ quenchedExpect_const_mul β D h g _ _
  rw [nuDisorderReplica_def]; simp_rw [hinner]
  rw [integral_finset_sum' _ _ fun i _ ↦ integrable_finset_sum' _ _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum' _ _ fun j _ ↦ hint i j]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [qterm]; rw [integral_const_mul, ← nuDisorderReplica_def]
  cases hdiag : isBasisDiagonalOrCorr (l₁.get i).2 (l₂.get j).2
  · obtain ⟨hne, hnc⟩ := isBasisDiagonalOrCorr_eq_false_imp hdiag
    rw [lem_independence β D h p q hne hnc, basisCov_eq_zero hdiag, mul_zero]
  · rw [basisCov_eq_nu β D h p q hdiag]

private lemma isOrderNO_nu0_overlapMinus_mul_basisMinus_sub_nu {S n m : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (e : Fin n ↪ Fin m) (idx : BasisIdx n) {r₁ r₂ : Fin m}
    (hr_ne : r₁ ≠ r₂) (hr₁ : r₁ ∉ Set.range e) (hr₂ : r₂ ∉ Set.range e) (a b : Fin m) :
    isOrderNO 3 (fun N ↦ if hN : 1 ≤ N then
      let p := fixedPointP S β D h; let q := fixedPointQ S β D h
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin m → Config N S ↦
          (overlapMinus hN a b σ - targetOverlap S β D h a b) *
            basisOverlapFactorMinus hN p q e idx r₁ r₂ σ) -
        nu (N := N) (S := S) β D h (fun σ : Fin m → Config N S ↦
          (overlap a b σ - targetOverlap S β D h a b) *
            basisOverlapFactor p q e idx r₁ r₂ σ) else 0) := by
  have hcor := cor_last_spin_overlap_basis_mixed (S := S) (n := n) (m := m) D h hβ0 hβ
    (Finset.univ : Finset Unit) (∅ : Finset Unit) (fun _ ↦ e) (fun _ ↦ idx)
    (fun _ ↦ r₁) (fun _ ↦ r₂) (fun _ _ ↦ hr_ne) (fun _ _ ↦ hr₁) (fun _ _ ↦ hr₂)
    (fun _ ↦ e) (fun _ ↦ idx) (fun _ ↦ r₁) (fun _ ↦ r₂)
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    (fun _ hx ↦ False.elim (Finset.notMem_empty _ hx))
    [(a, b)] [] (fun _ _ ↦ 1) 1 (fun _ _ _ ↦ by norm_num)
  rw [show (([(a, b)].length + ([]: List (Fin m × Fin m)).length +
    (Finset.univ : Finset Unit).card + (∅ : Finset Unit).card : ℕ) + 1 : ℝ) = 3 by norm_num] at hcor
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hcor; simp only [hN, ↓reduceDIte]
  have h1 : ∀ f : Fin [(a, b)].length → ℝ, (∏ v, f v) = f ⟨0, by simp⟩ := Fin.prod_univ_one
  have h0 : ∀ f : Fin ([] : List (Fin m × Fin m)).length → ℝ, (∏ v, f v) = 1 := Fin.prod_univ_zero
  congr 1 <;> (congr 1; ext σ; rw [h1, h0, Fintype.prod_unique]; simp)

private lemma decomp_two_factors {S n : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (idx₀ idx₁ : BasisIdx n) (c₀₁ : ℝ)
    (hc₀₁ : ∀ N (hN : 1 ≤ N), nu0 (N := N) (S := S) hN β D h (fun σ : Fin (n + 4) → Config N S ↦
      basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (Fin.castAddEmb 4) idx₀ ⟨n, by omega⟩ ⟨n + 1, by omega⟩ σ *
      basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (Fin.castAddEmb 4) idx₁ ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ σ) = c₀₁) :
    isOrderNO 3 (fun N ↦ if hN : 1 ≤ N then
      let p := fixedPointP S β D h; let q := fixedPointQ S β D h
      let e : Fin n ↪ Fin (n + 4) := Fin.castAddEmb 4
      nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦
          basisEvalGen β D h p q idx₀ g σ * basisEvalGen β D h p q idx₁ g σ) -
        (nu0Deriv hN β D h (fun σ : Fin (n + 4) → Config N S ↦
            basisLastSpinFactor hN p q e idx₀ ⟨n, by omega⟩ ⟨n + 1, by omega⟩ σ *
            basisOverlapFactorMinus hN p q e idx₁ ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ σ) +
          c₀₁ / (N : ℝ)) else 0) := by
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let e : Fin n ↪ Fin (n + 4) := Fin.castAddEmb 4
  let factors : List (BasisIdx n) := [idx₀, idx₁]
  have hdec := general_cavity_decomp_decoupled_fresh (S := S) (n := n) D h hβ0 hβ
    factors Finset.univ (Finset.mem_univ 0)
  rw [show ((Finset.univ : Finset (Fin 2)).card : ℝ) + 1 = 3 by norm_num] at hdec
  refine (isOrderNO_congr fun N hN ↦ ?_).mp hdec; simp only [hN, ↓reduceDIte]
  have h1_er : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h01_er : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
  rw [show nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
      ∏ v : Fin factors.length, basisEvalGen β D h p q (factors.get v) g σ) =
      nuDisorderReplica (N := N) (S := S) β D h (fun g σ ↦
        basisEvalGen β D h p q idx₀ g σ * basisEvalGen β D h p q idx₁ g σ) from by
    congr 1; ext g σ; change (∏ v : Fin 2, _) = _; rw [Fin.prod_univ_two]; rfl,
    show nu0Deriv hN β D h (fun σ : Fin (n + 2 * factors.length) → Config N S ↦
        basisLastSpinFactor hN p q (Fin.castAddEmb (2 * factors.length)) (factors.get 0)
          ⟨n + 2 * (0 : Fin factors.length).1, by omega⟩
          ⟨n + 2 * (0 : Fin factors.length).1 + 1, by omega⟩ σ *
        ∏ v ∈ (Finset.univ : Finset (Fin factors.length)).erase 0,
          basisOverlapFactorMinus hN p q (Fin.castAddEmb (2 * factors.length)) (factors.get v)
            ⟨n + 2 * v.1, by omega⟩ ⟨n + 2 * v.1 + 1, by omega⟩ σ) =
      nu0Deriv hN β D h (fun σ : Fin (n + 4) → Config N S ↦
        basisLastSpinFactor hN p q e idx₀ ⟨n, by omega⟩ ⟨n + 1, by omega⟩ σ *
        basisOverlapFactorMinus hN p q e idx₁ ⟨n + 2, by omega⟩ ⟨n + 3, by omega⟩ σ) from by
      congr 1; ext σ; congr 1; change (∏ v ∈ (Finset.univ : Finset (Fin 2)).erase 0, _) = _
      simp only [h1_er, Finset.prod_singleton]; rfl,
    show (∑ u ∈ (Finset.univ : Finset (Fin factors.length)).erase 0,
        nu0 (N := N) (S := S) hN β D h (fun σ ↦
            basisLastSpinFactor hN p q (Fin.castAddEmb (2 * factors.length)) (factors.get 0)
              ⟨n + 2 * (0 : Fin factors.length).1, by omega⟩
              ⟨n + 2 * (0 : Fin factors.length).1 + 1, by omega⟩ σ *
            basisLastSpinFactor hN p q (Fin.castAddEmb (2 * factors.length)) (factors.get u)
              ⟨n + 2 * u.1, by omega⟩ ⟨n + 2 * u.1 + 1, by omega⟩ σ) *
          nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
            ∏ v ∈ ((Finset.univ : Finset (Fin factors.length)).erase 0).erase u,
              basisEvalGen β D h p q (factors.get v) g σ)) = c₀₁ from by
      change (∑ u ∈ (Finset.univ : Finset (Fin 2)).erase 0,
        _ * nuDisorderReplica (N := N) (S := S) β D h (fun g (σ : Fin n → Config N S) ↦
          ∏ v ∈ ((Finset.univ : Finset (Fin 2)).erase 0).erase u, _)) = c₀₁
      simp only [h1_er, Finset.sum_singleton, h01_er, Finset.prod_empty,
        nuDisorderReplica_const, mul_one]; exact hc₀₁ N hN]
  ring

private lemma nu0Deriv_eq_sum_ca_of_swap {N S M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (β D h : ℝ)
    (F0 : (Fin M → Spin S) → ℝ) (U1Minus : (Fin M → Config N S) → ℝ)
    (hU1_init : ∀ σ τ : Fin M → Config N S,
      (∀ r : Fin M, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → U1Minus σ = U1Minus τ)
    (i₀ j₀ : Fin M) (hswap : ∀ s : Fin M → Spin S, F0 (s ∘ Equiv.swap i₀ j₀) = -F0 s) :
    let eM2 : Fin M ↪ Fin (2 * M) := Fin.castLEEmb (by omega : M ≤ 2 * M)
    nu0Deriv (N := N) (S := S) hN β D h
        (fun σ : Fin M → Config N S ↦ F0 (fun r ↦ σ r (lastSiteIdx hN)) * U1Minus σ) =
      (β ^ 2 / 2) * ∑ a : Fin (2 * M), ∑ b : Fin (2 * M), replicaSign M a b *
        nu0Fixed (S := S) β D h (fun s : Fin (2 * M) → Spin S ↦
          Spin.toReal (s a) * Spin.toReal (s b) * F0 (s ∘ eM2)) *
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
          (overlapMinus hN a b σ - targetOverlap S β D h a b) * U1Minus (σ ∘ eM2)) := by
  dsimp only
  let e4 : Fin M ↪ Fin (4 * M) := Fin.castLEEmb (by omega : M ≤ 4 * M)
  let e2M : Fin (2 * M) ↪ Fin (4 * M) := Fin.castLEEmb (by omega : 2 * M ≤ 4 * M)
  let eM2 : Fin M ↪ Fin (2 * M) := Fin.castLEEmb (by omega : M ≤ 2 * M)
  let ca : Fin (2 * M) → Fin (4 * M) := fun a ↦ Fin.cast (by omega) (Fin.castAdd (2 * M) a)
  let na : Fin (2 * M) → Fin (4 * M) := fun a ↦ Fin.cast (by omega) (Fin.natAdd (2 * M) a)
  have hdec : ∀ x y : Fin (4 * M),
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
            (F0 (fun r ↦ (σ ∘ e4) r (lastSiteIdx hN)) * U1Minus (σ ∘ e4))) =
        nu0Fixed (S := S) β D h
          (fun s : Fin (4 * M) → Spin S ↦ Spin.toReal (s x) * Spin.toReal (s y) * F0 (s ∘ e4)) *
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
          (overlapMinus hN x y σ - targetOverlap S β D h x y) * U1Minus (σ ∘ e4)) := fun x y ↦ by
    let F : (Fin (4 * M) → Spin S) → ℝ :=
      fun s ↦ Spin.toReal (s x) * Spin.toReal (s y) * F0 (s ∘ e4)
    let G : (Fin (4 * M) → Config N S) → ℝ := fun σ ↦
      (overlapMinus hN x y σ - targetOverlap S β D h x y) * U1Minus (σ ∘ e4)
    have hG : ∀ σ τ : Fin (4 * M) → Config N S,
        (∀ r : Fin (4 * M), ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ := fun σ τ hi ↦ by
      dsimp only [G]; rw [overlapMinus_eq_of_eq_init hN x y hi,
        hU1_init (σ ∘ e4) (τ ∘ e4) fun r i h ↦ hi (e4 r) i h]
    rw [show (fun σ : Fin (4 * M) → Config N S ↦
        lastSpinProd hN x y σ * (overlapMinus hN x y σ - targetOverlap S β D h x y) *
          (F0 (fun r ↦ (σ ∘ e4) r (lastSiteIdx hN)) * U1Minus (σ ∘ e4))) =
        fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ from by
      ext σ; dsimp only [F, G]; rw [show (fun r ↦ (σ ∘ e4) r (lastSiteIdx hN)) =
        (fun r ↦ σ r (lastSiteIdx hN)) ∘ e4 from rfl,
        lastSpinProd_def, lastSpin_def, lastSpin_def, lastSiteIdx_def]; ring]
    exact nu0_lastSpin_mul_eq hN β D h F G hG
  have hna_zero : ∀ a b : Fin (2 * M),
      nu0Fixed (S := S) β D h (fun s : Fin (4 * M) → Spin S ↦
        Spin.toReal (s (na a)) * Spin.toReal (s (na b)) * F0 (s ∘ e4)) = 0 := fun a b ↦ by
    let π4 : Equiv.Perm (Fin (4 * M)) := Equiv.swap (e4 i₀) (e4 j₀)
    refine nu0Fixed_eq_zero_of_swap β D h π4 _ fun s ↦ ?_
    have hne : ∀ x : Fin (2 * M), ∀ r : Fin M, na x ≠ e4 r := fun x r h0 ↦ by
      have := congrArg Fin.val h0; simp [na, e4] at this; omega
    have hcomp : (s ∘ π4) ∘ e4 = (s ∘ e4) ∘ Equiv.swap i₀ j₀ := by
      ext r; simp only [Function.comp_apply, π4]
      by_cases hri : r = i₀
      · subst hri; simp
      · by_cases hrj : r = j₀
        · subst hrj; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hri hrj,
            Equiv.swap_apply_of_ne_of_ne (e4.injective.ne hri) (e4.injective.ne hrj)]
    dsimp only [Function.comp_apply, π4]; rw [Equiv.swap_apply_of_ne_of_ne (hne a i₀) (hne a j₀),
      Equiv.swap_apply_of_ne_of_ne (hne b i₀) (hne b j₀)]
    change _ * F0 ((s ∘ π4) ∘ e4) = _; rw [hcomp, hswap (s ∘ e4)]; ring
  rw [nu0Deriv_eq_sum_replicaSign (n := M)]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; dsimp only
  rw [hdec (ca a) (ca b), hdec (na a) (na b), hna_zero a b, zero_mul, sub_zero, mul_assoc]; congr 1
  have hca : ∀ x : Fin (2 * M), ca x = e2M x := fun x ↦ Fin.ext (by simp [ca, e2M])
  rw [show nu0Fixed (S := S) β D h (fun s : Fin (2 * M) → Spin S ↦
        Spin.toReal (s a) * Spin.toReal (s b) * F0 (s ∘ eM2)) =
      nu0Fixed (S := S) β D h (fun s : Fin (4 * M) → Spin S ↦
        Spin.toReal (s (ca a)) * Spin.toReal (s (ca b)) * F0 (s ∘ e4)) from by
    rw [← nu0Fixed_reindex β D h e2M]; congr 1,
    show nu0 (N := N) (S := S) hN β D h (fun σ : Fin (2 * M) → Config N S ↦
        (overlapMinus hN a b σ - targetOverlap S β D h a b) * U1Minus (σ ∘ eM2)) =
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin (4 * M) → Config N S ↦
        (overlapMinus hN (ca a) (ca b) σ - targetOverlap S β D h (ca a) (ca b)) *
          U1Minus (σ ∘ e4)) from by
    rw [← nu0_reindex hN β D h e2M]; congr 1; ext σ
    rw [show (σ ∘ e2M) ∘ eM2 = σ ∘ e4 from rfl, hca a, hca b, overlapMinus_comp]
    by_cases hab : a = b
    · subst hab; simp
    · rw [targetOverlap_of_ne S β D h hab, targetOverlap_of_ne S β D h (e2M.injective.ne hab)]]

/-! ### 2. Variance of $T_{1,2}$ (`\label{lem:var T12}`) -/

private noncomputable def F0_T12 {S : ℕ} (s : Fin 6 → Spin S) : ℝ :=
  (Spin.toReal (s 0) - Spin.toReal (s 2)) * (Spin.toReal (s 1) - Spin.toReal (s 3))

private lemma F0_T12_swap02 {S : ℕ} (s : Fin 6 → Spin S) :
    F0_T12 (s ∘ Equiv.swap 0 2) = -F0_T12 s := by
  have h : Equiv.swap (0 : Fin 6) 2 1 = 1 ∧ Equiv.swap (0 : Fin 6) 2 3 = 3 := by decide
  simp only [F0_T12, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    h.1, h.2]; ring

private lemma F0_T12_swap13 {S : ℕ} (s : Fin 6 → Spin S) :
    F0_T12 (s ∘ Equiv.swap 1 3) = -F0_T12 s := by
  have h : Equiv.swap (1 : Fin 6) 3 0 = 0 ∧ Equiv.swap (1 : Fin 6) 3 2 = 2 := by decide
  simp only [F0_T12, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    h.1, h.2]; ring

private lemma nu0_eps0_eps1_T12 {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 6 → Spin S ↦
      (Spin.toReal (s 0) * Spin.toReal (s 1) - Spin.toReal (s 0) * Spin.toReal (s 3) -
        Spin.toReal (s 2) * Spin.toReal (s 1) + Spin.toReal (s 2) * Spin.toReal (s 3)) *
      (Spin.toReal (s 0) * Spin.toReal (s 1) - Spin.toReal (s 0) * Spin.toReal (s 5) -
        Spin.toReal (s 4) * Spin.toReal (s 1) + Spin.toReal (s 4) * Spin.toReal (s 5))) =
      constA S β D h := by
  rw [show (fun s : Fin 6 → Spin S ↦
        (Spin.toReal (s 0) * Spin.toReal (s 1) - Spin.toReal (s 0) * Spin.toReal (s 3) -
          Spin.toReal (s 2) * Spin.toReal (s 1) + Spin.toReal (s 2) * Spin.toReal (s 3)) *
        (Spin.toReal (s 0) * Spin.toReal (s 1) - Spin.toReal (s 0) * Spin.toReal (s 5) -
          Spin.toReal (s 4) * Spin.toReal (s 1) + Spin.toReal (s 4) * Spin.toReal (s 5))) =
      fun s ↦ F0_T12 s * ((Spin.toReal (s 0) * Spin.toReal (s 1) -
        Spin.toReal (s 0) * Spin.toReal (s 5)) -
        (Spin.toReal (s 4) * Spin.toReal (s 1) - Spin.toReal (s 4) * Spin.toReal (s 5))) from by
      ext s; dsimp only [F0_T12]; ring,
    nu0Fixed_mul_sub_swap β D h (Equiv.swap 0 2) F0_T12 F0_T12_swap02 _ _ (fun s ↦ by
      have h : Equiv.swap (0 : Fin 6) 2 1 = 1 ∧ Equiv.swap (0 : Fin 6) 2 4 = 4 ∧
        Equiv.swap (0 : Fin 6) 2 5 = 5 := by decide
      simp only [Function.comp_apply, h.1, h.2.1, h.2.2]),
    nu0Fixed_mul_sub_swap β D h (Equiv.swap 1 3) F0_T12 F0_T12_swap13 _ _ (fun s ↦ by
      have h : Equiv.swap (1 : Fin 6) 3 0 = 0 ∧ Equiv.swap (1 : Fin 6) 3 5 = 5 := by decide
      simp only [Function.comp_apply, h.1, h.2]),
    constA_def, ← nu0Fixed_reindex β D h (Fin.castLEEmb (by decide : 4 ≤ 6))]; rfl

private lemma nu0Deriv_T12_sq {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    let e : Fin 2 ↪ Fin 6 := Fin.castAddEmb 4
    let pair01 : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
    isOrderNO 3 (fun N ↦ if hN : 1 ≤ N then
      let p := fixedPointP S β D h; let q := fixedPointQ S β D h
      nu0Deriv (N := N) (S := S) hN β D h (fun σ : Fin 6 → Config N S ↦
          basisLastSpinFactor hN p q e (.tkl pair01) 2 3 σ *
            basisOverlapFactorMinus hN p q e (.tkl pair01) 4 5 σ) -
        β ^ 2 * constA S β D h * nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 2 → Config N S) ↦ (basisTkl β D h 0 1 g σ) ^ 2) else 0) := by
  dsimp only
  let pair01 : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let eM2 : Fin 6 ↪ Fin 12 := Fin.castLEEmb (by decide : 6 ≤ 12)
  let c : Fin 12 → Fin 12 → ℝ := fun a b ↦ nu0Fixed (S := S) β D h
    (fun s : Fin 12 → Spin S ↦ Spin.toReal (s a) * Spin.toReal (s b) * F0_T12 (s ∘ eM2))
  have hc_symm : ∀ a b : Fin 12, c a b = c b a := fun a b ↦ by dsimp only [c]; congr 1; ext s; ring
  have hc_sw : ∀ (π6 : Equiv.Perm (Fin 6)) (π12 : Equiv.Perm (Fin 12)),
      (∀ s, F0_T12 (s ∘ π6) = -F0_T12 s) →
      (∀ s : Fin 12 → Spin S, (s ∘ π12) ∘ eM2 = (s ∘ eM2) ∘ π6) →
      ∀ a b : Fin 12, c (π12 a) (π12 b) = -c a b := fun π6 π12 hF hcomp a b ↦ by
    dsimp only [c]
    conv_rhs => rw [← nu0Fixed_comp_equiv β D h π12, nu0Fixed_def, ← nu0Single_neg, ← nu0Fixed_def]
    congr 1; ext s; rw [hcomp s, hF (s ∘ eM2)]; simp only [Function.comp_apply]; ring
  have hc_swap13 := hc_sw (Equiv.swap 1 3) (Equiv.swap 1 3) F0_T12_swap13
    fun _ ↦ by ext r; fin_cases r <;> rfl
  have hc_swap02 := hc_sw (Equiv.swap 0 2) (Equiv.swap 0 2) F0_T12_swap02
    fun _ ↦ by ext r; fin_cases r <;> rfl
  have hc_zero : ∀ a b : Fin 12,
      ¬ (((a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3)) ∨ ((b = 0 ∨ b = 2) ∧ (a = 1 ∨ a = 3))) →
        c a b = 0 := fun a b hnot ↦ by
    by_cases ha02 : a = 0 ∨ a = 2
    · have hs := hc_swap13 a b
      rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp at ha02) (by rintro rfl; simp at ha02),
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnot (Or.inl ⟨ha02, Or.inl h⟩))
          (fun h ↦ hnot (Or.inl ⟨ha02, Or.inr h⟩))] at hs; linarith
    · by_cases hb02 : b = 0 ∨ b = 2
      · have hs := hc_swap13 a b
        rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnot (Or.inr ⟨hb02, Or.inl h⟩))
          (fun h ↦ hnot (Or.inr ⟨hb02, Or.inr h⟩)),
          Equiv.swap_apply_of_ne_of_ne (by rintro rfl; simp at hb02)
            (by rintro rfl; simp at hb02)] at hs; linarith
      · have h02 : a ≠ 0 ∧ a ≠ 2 ∧ b ≠ 0 ∧ b ≠ 2 := by tauto
        have hs := hc_swap02 a b
        rw [Equiv.swap_apply_of_ne_of_ne h02.1 h02.2.1,
          Equiv.swap_apply_of_ne_of_ne h02.2.2.1 h02.2.2.2] at hs; linarith
  have hc01 : c 0 1 = constA S β D h := by
    dsimp only [c, F0_T12]
    rw [constA_def, ← nu0Fixed_reindex β D h (Fin.castLEEmb (by decide : 4 ≤ 12))]
    congr 1; ext s; dsimp [eM2]; ring
  have hc03 : c 0 3 = -constA S β D h := by
    have hs := hc_swap13 0 1
    rwa [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), Equiv.swap_apply_left, hc01] at hs
  have hc21 : c 2 1 = -constA S β D h := by
    have hs := hc_swap02 0 1
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hc01] at hs
  have hc23 : c 2 3 = constA S β D h := by
    have hs := hc_swap02 0 3
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hc03] at hs
    linarith
  let factors : List (BasisIdx 2) := [.tkl pair01, .tkl pair01]
  have hcor := cor_last_spin (S := S) (n := 2) (m := 2 + 2 * factors.length) D h hβ0 hβ
    (Finset.univ : Finset (Fin factors.length))
    (fun _ ↦ Fin.castAddEmb (2 * factors.length)) (fun v ↦ factors.get v)
    (fun v ↦ ⟨2 + 2 * v.1, by omega⟩) (fun v ↦ ⟨2 + 2 * v.1 + 1, by omega⟩)
    (fun v _ hv ↦ by have := congrArg Fin.val hv; dsimp at this; omega)
    (fun v _ ⟨k, hk⟩ ↦ by have := congrArg Fin.val hk; dsimp at this; omega)
    (fun v _ ⟨k, hk⟩ ↦ by have := congrArg Fin.val hk; dsimp at this; omega)
  rw [show ((Finset.univ : Finset (Fin factors.length)).card : ℝ) + 1 = 3 by
    dsimp [factors]; norm_num] at hcor
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul (β ^ 2 * constA S β D h) hcor)
  simp only [hN, ↓reduceDIte]
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hpr := nuDisorderReplica_prod_basisEvalGen (N := N) (S := S) β D h p q factors
  dsimp only at hpr
  rw [show (fun g (σ : Fin 2 → Config N S) ↦ ∏ v : Fin factors.length,
      basisEvalGen β D h p q (factors.get v) g σ) =
      fun g (σ : Fin 2 → Config N S) ↦ (basisTkl β D h 0 1 g σ) ^ 2 from by
    ext g σ; change (∏ v : Fin 2, _) = _; rw [Fin.prod_univ_two]; simp [factors, pair01, sq]]
    at hpr
  rw [show nu0 (N := N) (S := S) hN β D h (fun σ ↦ ∏ v : Fin factors.length,
        basisOverlapFactorMinus hN p q (Fin.castAddEmb (2 * factors.length)) (factors.get v)
          ⟨2 + 2 * v.1, by omega⟩ ⟨2 + 2 * v.1 + 1, by omega⟩ σ) =
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin 6 → Config N S ↦
        basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 2 3 σ *
        basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 4 5 σ) from by
    congr 1; ext σ; change (∏ v : Fin 2, _) = _; rw [Fin.prod_univ_two]; rfl, ← hpr]
  rw [show (fun σ : Fin 6 → Config N S ↦
        basisLastSpinFactor hN p q (Fin.castAddEmb 4) (.tkl pair01) 2 3 σ *
          basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 4 5 σ) =
      fun σ ↦ F0_T12 (fun r ↦ σ r (lastSiteIdx hN)) *
        basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 4 5 σ from by
    ext σ; dsimp only [F0_T12, pair01]; simp only [basisLastSpinFactor_tkl, Fin.castAddEmb_apply,
      Fin.isValue, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]
    have h0 : Fin.castAdd 4 (0 : Fin 2) = 0 := rfl
    have h1 : Fin.castAdd 4 (1 : Fin 2) = 1 := rfl; rw [h0, h1]; ring,
    nu0Deriv_eq_sum_ca_of_swap hN (by decide : 1 ≤ 6) β D h F0_T12
      (basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 4 5)
      (fun σ τ hinit ↦ basisOverlapFactorMinus_eq_of_eq_init hN p q _ (.tkl pair01) 4 5 hinit)
      0 2 F0_T12_swap02]
  let G : Fin 12 → Fin 12 → ℝ := fun a b ↦ nu0 (N := N) (S := S) hN β D h
    (fun σ : Fin 12 → Config N S ↦ (overlapMinus hN a b σ - targetOverlap S β D h a b) *
      basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 4 5 (σ ∘ eM2))
  have hG_symm : ∀ a b, G a b = G b a := fun a b ↦ by
    dsimp only [G]; congr 1; ext σ
    rw [overlapMinus_comm, targetOverlap_def, targetOverlap_def, targetOverlapGen_comm]
  let T : Fin 12 → Fin 12 → ℝ := fun a b ↦ replicaSign 6 a b * c a b * G a b
  have hT_zero : ∀ a b : Fin 12,
      ¬ (((a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3)) ∨ ((b = 0 ∨ b = 2) ∧ (a = 1 ∨ a = 3))) →
        T a b = 0 := fun a b hnot ↦ by dsimp only [T]; rw [hc_zero a b hnot, mul_zero, zero_mul]
  have hsum12 : ∀ f : Fin 12 → ℝ, (∑ a : Fin 12, f a) =
      f 0 + f 1 + f 2 + f 3 + ∑ x : Fin 8, f ⟨x.1 + 4, by omega⟩ := fun f ↦ by
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin 4 ⊕ Fin 8 ≃ Fin 12), Fintype.sum_sum_type,
      Fin.sum_univ_four]; congr 1
  have hsum_val : (∑ a : Fin 12, ∑ b : Fin 12, T a b) =
      2 * constA S β D h * (G 0 1 - G 0 3 - G 2 1 + G 2 3) := by
    have hT_tail : ∀ a : Fin 12, ∀ x : Fin 8, T a ⟨x.1 + 4, by omega⟩ = 0 := fun a x ↦ hT_zero a _
      (by rintro (⟨_, h | h⟩ | ⟨h | h, _⟩) <;>
        have := congrArg Fin.val h <;> dsimp at this <;> omega)
    have hT_head : ∀ x : Fin 8, ∀ b : Fin 12, T ⟨x.1 + 4, by omega⟩ b = 0 := fun x b ↦ hT_zero _ b
      (by rintro (⟨h | h, _⟩ | ⟨_, h | h⟩) <;>
        have := congrArg Fin.val h <;> dsimp at this <;> omega)
    rw [hsum12]; simp_rw [hsum12, hT_tail, hT_head, Finset.sum_const_zero, add_zero]
    rw [hT_zero 0 0 (by decide), hT_zero 0 2 (by decide), hT_zero 1 1 (by decide),
      hT_zero 1 3 (by decide), hT_zero 2 0 (by decide), hT_zero 2 2 (by decide),
      hT_zero 3 1 (by decide), hT_zero 3 3 (by decide)]
    dsimp only [T]; simp only [replicaSign_def, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 12).1 = 3 by rfl]; norm_num
    rw [hc_symm 1 0, hc_symm 3 0, hc_symm 1 2, hc_symm 3 2,
      hc01, hc03, hc21, hc23, hG_symm 1 0, hG_symm 3 0, hG_symm 1 2, hG_symm 3 2]; ring
  have hG_comb : G 0 1 - G 0 3 - G 2 1 + G 2 3 =
      nu0 (N := N) (S := S) hN β D h (fun σ : Fin 6 → Config N S ↦
        basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 2 3 σ *
          basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) (.tkl pair01) 4 5 σ) := by
    dsimp only [G]; rw [← nu0_sub, ← nu0_sub, ← nu0_add, ← nu0_reindex hN β D h eM2]
    congr 1; ext σ
    rw [targetOverlap_of_ne S β D h (by decide : (0 : Fin 12) ≠ 1),
      targetOverlap_of_ne S β D h (by decide : (0 : Fin 12) ≠ 3),
      targetOverlap_of_ne S β D h (by decide : (2 : Fin 12) ≠ 1),
      targetOverlap_of_ne S β D h (by decide : (2 : Fin 12) ≠ 3)]
    simp only [basisOverlapFactorMinus_tkl, Fin.castAddEmb_apply, Fin.isValue, pair01,
      overlapMinus_comp]
    have h0 : eM2 (Fin.castAdd 4 (0 : Fin 2)) = 0 := rfl
    have h1 : eM2 (Fin.castAdd 4 (1 : Fin 2)) = 1 := rfl
    have h2 : eM2 2 = 2 := rfl; have h3 : eM2 3 = 3 := rfl
    have h4 : eM2 4 = 4 := rfl; have h5 : eM2 5 = 5 := rfl
    rw [h0, h1, h2, h3, h4, h5]; ring
  change β ^ 2 * constA S β D h * _ = (β ^ 2 / 2 * ∑ a : Fin 12, ∑ b : Fin 12, T a b) - _
  rw [hsum_val, hG_comb]; ring

/-- Second moment of the off-diagonal basis term $T_{1,2}$ (`\label{lem:var T12}`, lines 901–941):
$\nu(T_{1,2}^2) = A_2^2 + O_N(3)$ where $A_2^2 = \frac{A}{N(1 - \beta^2 A)}$. -/
theorem lem_var_T12 (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 2 → Config N S) ↦ (basisTkl β D h 0 1 g σ) ^ 2) -
        scaledVarA2 N S β D h) := by
  have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
  let pair01 : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hc01 : ∀ N (hN : 1 ≤ N), nu0 (N := N) (S := S) hN β D h (fun σ : Fin 6 → Config N S ↦
      basisLastSpinFactor hN p q (Fin.castAddEmb 4) (.tkl pair01) ⟨2, by omega⟩
        ⟨2 + 1, by omega⟩ σ *
      basisLastSpinFactor hN p q (Fin.castAddEmb 4) (.tkl pair01) ⟨2 + 2, by omega⟩
        ⟨2 + 3, by omega⟩ σ) = constA S β D h := fun N hN ↦ by
    rw [← nu0_eps0_eps1_T12 (S := S) β D h, ← nu0_lastSpin_eq hN β D h]
    congr 1; ext σ; simp only [basisLastSpinFactor_tkl, pair01, Fin.castAddEmb_apply, Fin.isValue,
      lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; rfl
  have hM3_ne : constM3 S β D h ≠ 0 := (constM3_pos S D h hβ0 hβ').ne'
  have hM3_eq : 1 - β ^ 2 * constA S β D h = constM3 S β D h := by
    rw [constM3_def, ← constA_eq_constF_sub_constG]
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul (constM3 S β D h)⁻¹
    (isOrderNO_add (decomp_two_factors (S := S) (n := 2) D h hβ0 hβ' (.tkl pair01)
      (.tkl pair01) (constA S β D h) hc01) (nu0Deriv_T12_sq (S := S) D h hβ0 hβ')))
  simp only [hN, ↓reduceDIte]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hscaled : constM3 S β D h * scaledVarA2 N S β D h = constA S β D h / (N : ℝ) := by
    rw [scaledVarA2_def, varA2_def, hM3_eq]; field_simp [hM3_ne, hN0]
  simp only [basisEvalGen_tkl, ← sq]; dsimp only [pair01]
  apply mul_left_cancel₀ hM3_ne; rw [← mul_assoc, mul_inv_cancel₀ hM3_ne, one_mul]
  have hD : (⟨2, by omega⟩ : Fin 6) = 2 ∧ (⟨2 + 1, by omega⟩ : Fin 6) = 3 ∧
      (⟨2 + 2, by omega⟩ : Fin 6) = 4 ∧ (⟨2 + 3, by omega⟩ : Fin 6) = 5 := ⟨rfl, rfl, rfl, rfl⟩
  rw [hD.1, hD.2.1, hD.2.2.1, hD.2.2.2]
  (conv_rhs => rw [mul_sub, hscaled, ← hM3_eq]); ring

/-- Arbitrary-replica corollary of `lem_var_T12`: for any distinct $k \neq l \in [n]$,
$\nu(T_{k, l}^2) = A_2^2 + O_N(3)$. -/
theorem lem_var_Tkl (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S)
    {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦ (basisTkl β D h k l g σ) ^ 2) -
        scaledVarA2 N S β D h) := by
  let e : Fin 2 ↪ Fin n := ⟨![k, l], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  refine (isOrderNO_congr fun N _ ↦ ?_).mp (lem_var_T12 S D h hβ0 hβ)
  rw [← nuDisorderReplica_reindex β D h e
    (fun g (σ : Fin 2 → Config N S) ↦ (basisTkl β D h 0 1 g σ) ^ 2)]
  congr 2; ext g σ; simp only [basisTkl_comp]; rfl

/-! ### 3. `Fin 10` Reduction and Overlap-Basis Helpers for $M = 5$ -/

private lemma sum_fin10_eq (f : Fin 10 → ℝ) :
    (∑ a : Fin 10, f a) = f 0 + f 1 + ∑ x : Fin 8, f ⟨x.1 + 2, by omega⟩ := by
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin 2 ⊕ Fin 8 ≃ Fin 10),
    Fintype.sum_sum_type, Fin.sum_univ_two]; congr 1

private lemma nu0Deriv_fin10_symm {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (F0 : (Fin 5 → Spin S) → ℝ) (U1Minus : (Fin 5 → Config N S) → ℝ)
    (hU1_init : ∀ σ τ : Fin 5 → Config N S,
      (∀ r : Fin 5, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → U1Minus σ = U1Minus τ)
    (hswap : ∀ s : Fin 5 → Spin S, F0 (s ∘ Equiv.swap 0 1) = -F0 s) :
    let e5 : Fin 5 ↪ Fin 10 := Fin.castLEEmb (by decide : 5 ≤ 10)
    let c : Fin 10 → ℝ := fun z ↦ nu0Fixed (S := S) β D h
      (fun s : Fin 10 → Spin S ↦ Spin.toReal (s 0) * Spin.toReal (s z) * F0 (s ∘ e5))
    let G : Fin 10 → Fin 10 → ℝ := fun a b ↦ nu0 (N := N) (S := S) hN β D h
      (fun σ : Fin 10 → Config N S ↦
        (overlapMinus hN a b σ - targetOverlap S β D h a b) * U1Minus (σ ∘ e5))
    nu0Deriv (N := N) (S := S) hN β D h
        (fun σ : Fin 5 → Config N S ↦ F0 (fun r ↦ σ r (lastSiteIdx hN)) * U1Minus σ) =
      (β ^ 2 / 2) * c 0 * (G 0 0 - G 1 1) +
        β ^ 2 * ∑ x : Fin 8,
          replicaSign 5 (0 : Fin 10) ⟨x.1 + 2, by omega⟩ * c ⟨x.1 + 2, by omega⟩ *
            (G 0 ⟨x.1 + 2, by omega⟩ - G 1 ⟨x.1 + 2, by omega⟩) := by
  dsimp only
  let e5 : Fin 5 ↪ Fin 10 := Fin.castLEEmb (by decide : 5 ≤ 10)
  let C : Fin 10 → Fin 10 → ℝ := fun a b ↦ nu0Fixed (S := S) β D h
    (fun s : Fin 10 → Spin S ↦ Spin.toReal (s a) * Spin.toReal (s b) * F0 (s ∘ e5))
  let G : Fin 10 → Fin 10 → ℝ := fun a b ↦ nu0 (N := N) (S := S) hN β D h
    (fun σ : Fin 10 → Config N S ↦
      (overlapMinus hN a b σ - targetOverlap S β D h a b) * U1Minus (σ ∘ e5))
  let T : Fin 10 → Fin 10 → ℝ := fun a b ↦ replicaSign 5 a b * C a b * G a b
  have hC_symm : ∀ a b : Fin 10, C a b = C b a := fun a b ↦ by dsimp only [C]; congr 1; ext s; ring
  have hC_swap : ∀ a b : Fin 10, C (Equiv.swap 0 1 a) (Equiv.swap 0 1 b) = -C a b := fun a b ↦ by
    dsimp only [C]
    conv_rhs => rw [← nu0Fixed_comp_equiv β D h (Equiv.swap (0 : Fin 10) 1),
      nu0Fixed_def, ← nu0Single_neg, ← nu0Fixed_def]
    congr 1; ext s
    rw [show (s ∘ Equiv.swap 0 1) ∘ e5 = (s ∘ e5) ∘ Equiv.swap 0 1 from by
      ext r; fin_cases r <;> rfl, hswap (s ∘ e5)]
    simp only [Function.comp_apply]; ring
  have hC01 : C 0 1 = 0 := by
    have hs := hC_swap 0 1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hC_symm 1 0] at hs; linarith
  have hC11 : C 1 1 = -C 0 0 := by
    have hs := hC_swap 0 0; rw [Equiv.swap_apply_left] at hs; exact hs
  have hC1z : ∀ z : Fin 10, 2 ≤ z.1 → C 1 z = -C 0 z := fun z hz ↦ by
    have hs := hC_swap 0 z
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega))
      (Fin.ne_of_val_ne (by omega))] at hs
  have hC_ge2 : ∀ a b : Fin 10, 2 ≤ a.1 → 2 ≤ b.1 → C a b = 0 := fun a b ha hb ↦ by
    have hs := hC_swap a b
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega)),
      Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
      at hs; linarith
  have hG_symm : ∀ a b : Fin 10, G a b = G b a := fun a b ↦ by
    dsimp only [G]; congr 1; ext σ
    rw [overlapMinus_comm, targetOverlap_def, targetOverlap_def, targetOverlapGen_comm]
  rw [nu0Deriv_eq_sum_ca_of_swap hN (by decide : 1 ≤ 5) β D h F0 U1Minus hU1_init 0 1 hswap]
  let f : Fin 8 → ℝ := fun x ↦
    replicaSign 5 (0 : Fin 10) ⟨x.1 + 2, by omega⟩ * C 0 ⟨x.1 + 2, by omega⟩
  change (β ^ 2 / 2) * ∑ a : Fin 10, ∑ b : Fin 10, T a b = _
  rw [sum_fin10_eq]; simp_rw [sum_fin10_eq]
  have hsgn_row : ∀ x : Fin 8, replicaSign 5 (1 : Fin 10) ⟨x.1 + 2, by omega⟩ =
      replicaSign 5 (0 : Fin 10) ⟨x.1 + 2, by omega⟩ := fun x ↦ by
    by_cases hx : x.1 + 2 < 5 <;> simp [replicaSign_def, hx]
  have hsgn_col : ∀ x : Fin 8, ∀ a : Fin 10,
      replicaSign 5 ⟨x.1 + 2, by omega⟩ a = replicaSign 5 a ⟨x.1 + 2, by omega⟩ := fun _ _ ↦ by
    simp only [replicaSign_def, iff_comm]
  simp_rw [show T 0 1 = 0 from by simp [T, hC01],
    show T 1 0 = 0 from by simp [T, hC_symm 1 0, hC01],
    show T 0 0 = C 0 0 * G 0 0 from by simp [T, replicaSign_def],
    show T 1 1 = -C 0 0 * G 1 1 from by simp [T, replicaSign_def, hC11],
    show ∀ x y : Fin 8, T ⟨x.1 + 2, by omega⟩ ⟨y.1 + 2, by omega⟩ = 0 from fun x y ↦ by
      simp [T, hC_ge2 ⟨x.1 + 2, by omega⟩ ⟨y.1 + 2, by omega⟩ (by simp) (by simp)],
    Finset.sum_const_zero, add_zero, Finset.sum_add_distrib,
    show ∀ x : Fin 8, T 0 ⟨x.1 + 2, by omega⟩ = f x * G 0 ⟨x.1 + 2, by omega⟩ from fun _ ↦ rfl,
    show ∀ x : Fin 8, T 1 ⟨x.1 + 2, by omega⟩ = -(f x * G 1 ⟨x.1 + 2, by omega⟩) from fun x ↦ by
      dsimp only [T, f]; rw [hsgn_row, hC1z _ (Nat.le_add_left 2 x.1)]; ring,
    show ∀ x : Fin 8, T ⟨x.1 + 2, by omega⟩ 0 = f x * G 0 ⟨x.1 + 2, by omega⟩ from fun _ ↦ by
      dsimp only [T, f]; rw [hsgn_col, hC_symm _ 0, hG_symm _ 0],
    show ∀ x : Fin 8, T ⟨x.1 + 2, by omega⟩ 1 = -(f x * G 1 ⟨x.1 + 2, by omega⟩) from fun x ↦ by
      dsimp only [T, f]
      rw [hsgn_col, hsgn_row, hC_symm _ 1, hC1z _ (Nat.le_add_left 2 x.1), hG_symm _ 1]; ring,
    Finset.sum_neg_distrib]
  rw [show (∑ x : Fin 8, f x * (G 0 ⟨x.1 + 2, by omega⟩ - G 1 ⟨x.1 + 2, by omega⟩)) =
      (∑ x : Fin 8, f x * G 0 ⟨x.1 + 2, by omega⟩) - ∑ x : Fin 8, f x * G 1 ⟨x.1 + 2, by omega⟩
      from by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  change (β ^ 2 / 2) * _ = (β ^ 2 / 2) * C 0 0 * (G 0 0 - G 1 1) + β ^ 2 * _; ring

private lemma basisOverlapFactorMinus_e5 {N S : ℕ} (hN : 1 ≤ N) (p q : ℝ)
    (idx : BasisIdx 1) (σ : Fin 10 → Config N S) :
    basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) idx 3 4
        (σ ∘ (Fin.castLEEmb (by decide : 5 ≤ 10))) =
      basisOverlapFactorMinus hN p q (Fin.castAddEmb 9) idx 3 4 σ := by
  cases idx with
  | tkl pair =>
    exact absurd pair.2
      (by rw [Subsingleton.elim pair.1.1 0, Subsingleton.elim pair.1.2 0]; exact lt_irrefl _)
  | tk k =>
    rw [Subsingleton.elim k 0]; simp only [basisOverlapFactorMinus_tk, overlapMinus_comp]; rfl
  | t => simp only [basisOverlapFactorMinus_t, overlapMinus_comp]; rfl
  | sk k =>
    rw [Subsingleton.elim k 0]; simp only [basisOverlapFactorMinus_sk, overlapMinus_comp]; rfl
  | s => simp only [basisOverlapFactorMinus_s, overlapMinus_comp]; rfl

private lemma isOrderNO_G_sub_nu {S : ℕ} {β : ℝ} (D h : ℝ)
    (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) (idx₁ : BasisIdx 1)
    {a₀ b₀ a₁ b₁ : Fin 10} (ht : targetOverlap S β D h a₀ b₀ = targetOverlap S β D h a₁ b₁) :
    isOrderNO 3 (fun N ↦ if hN : 1 ≤ N then
      (nu0 (N := N) (S := S) hN β D h (fun σ : Fin 10 → Config N S ↦
          (overlapMinus hN a₀ b₀ σ - targetOverlap S β D h a₀ b₀) *
            basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (Fin.castAddEmb 4) idx₁ 3 4 (σ ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) -
        nu0 (N := N) (S := S) hN β D h (fun σ : Fin 10 → Config N S ↦
          (overlapMinus hN a₁ b₁ σ - targetOverlap S β D h a₁ b₁) *
            basisOverlapFactorMinus hN (fixedPointP S β D h) (fixedPointQ S β D h)
              (Fin.castAddEmb 4) idx₁ 3 4 (σ ∘ Fin.castLEEmb (by decide : 5 ≤ 10)))) -
        nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
          (overlap a₀ b₀ σ - overlap a₁ b₁ σ) *
            basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
              (Fin.castAddEmb 9) idx₁ 3 4 σ) else 0) := by
  let e10 : Fin 1 ↪ Fin 10 := Fin.castAddEmb 9
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  have hr1 : (3 : Fin 10) ∉ Set.range e10 := by
    rintro ⟨k, hk⟩; rw [Subsingleton.elim k 0] at hk; exact (by decide : e10 0 ≠ 3) hk
  have hr2 : (4 : Fin 10) ∉ Set.range e10 := by
    rintro ⟨k, hk⟩; rw [Subsingleton.elim k 0] at hk; exact (by decide : e10 0 ≠ 4) hk
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_sub
    (isOrderNO_nu0_overlapMinus_mul_basisMinus_sub_nu (S := S) D h hβ0 hβ e10 idx₁
      (by decide) hr1 hr2 a₀ b₀)
    (isOrderNO_nu0_overlapMinus_mul_basisMinus_sub_nu (S := S) D h hβ0 hβ e10 idx₁
      (by decide) hr1 hr2 a₁ b₁))
  simp only [hN, ↓reduceDIte]; simp_rw [basisOverlapFactorMinus_e5]
  linarith [show nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap a₀ b₀ σ - targetOverlap S β D h a₀ b₀) * basisOverlapFactor p q e10 idx₁ 3 4 σ) -
      nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap a₁ b₁ σ - targetOverlap S β D h a₁ b₁) * basisOverlapFactor p q e10 idx₁ 3 4 σ) =
    nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
      (overlap a₀ b₀ σ - overlap a₁ b₁ σ) * basisOverlapFactor p q e10 idx₁ 3 4 σ) from by
    rw [← nu_sub]; congr 1; ext σ; rw [ht]; ring]

private noncomputable def F0_T {S : ℕ} (s : Fin 5 → Spin S) : ℝ :=
  Spin.toReal (s 0) * Spin.toReal (s 2) - Spin.toReal (s 1) * Spin.toReal (s 2)

private noncomputable def F0_S {S : ℕ} (s : Fin 5 → Spin S) : ℝ :=
  (Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 1)) ^ 2

private lemma F0_T_swap {S : ℕ} (s : Fin 5 → Spin S) : F0_T (s ∘ Equiv.swap 0 1) = -F0_T s := by
  have h2 : Equiv.swap (0 : Fin 5) 1 2 = 2 := by decide
  simp only [F0_T, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h2]; ring

private lemma F0_S_swap {S : ℕ} (s : Fin 5 → Spin S) : F0_S (s ∘ Equiv.swap 0 1) = -F0_S s := by
  simp only [F0_S, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring

private lemma inj_vec3 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma inj_vec4_012 {z : Fin 10} (hz : 3 ≤ z.1) : Function.Injective ![0, 1, 2, z] := by
  have h0z : (0 : Fin 10) ≠ z := Fin.ne_of_val_ne (by omega)
  have h1z : (1 : Fin 10) ≠ z := Fin.ne_of_val_ne (by omega)
  have h2z : (2 : Fin 10) ≠ z := Fin.ne_of_val_ne (by omega)
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma nu0_eps0_eps1_tk_tk {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 5 → Spin S ↦
      F0_T s * (Spin.toReal (s 0) * Spin.toReal (s 4) -
        Spin.toReal (s 3) * Spin.toReal (s 4))) = constG S β D h := by
  have hsw : Equiv.swap (0 : Fin 5) 1 3 = 3 ∧ Equiv.swap (0 : Fin 5) 1 4 = 4 := by decide
  let e4 : Fin 4 ↪ Fin 5 := ⟨![0, 1, 2, 4], by intro i j h; revert i j h; decide⟩
  rw [nu0Fixed_mul_sub_swap β D h (Equiv.swap 0 1) F0_T F0_T_swap _ _
    (fun s ↦ by simp only [Function.comp_apply, hsw.1, hsw.2]),
    constG_def, ← nu0Fixed_reindex β D h e4]; rfl

private lemma nu0_eps0_eps1_sk_tk {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 5 → Spin S ↦
      F0_S s * (Spin.toReal (s 0) * Spin.toReal (s 4) -
        Spin.toReal (s 3) * Spin.toReal (s 4))) = constE S β D h := by
  have hsw : Equiv.swap (0 : Fin 5) 1 3 = 3 ∧ Equiv.swap (0 : Fin 5) 1 4 = 4 := by decide
  let e3 : Fin 3 ↪ Fin 5 := ⟨![0, 1, 4], by intro i j h; revert i j h; decide⟩
  rw [nu0Fixed_mul_sub_swap β D h (Equiv.swap 0 1) F0_S F0_S_swap _ _
    (fun s ↦ by simp only [Function.comp_apply, hsw.1, hsw.2]),
    constE_def, ← nu0Fixed_reindex β D h e3]; rfl

private lemma nu0_eps0_eps1_sk_sk {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 5 → Spin S ↦
      F0_S s * ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 3)) ^ 2)) = constD S β D h := by
  have h3 : Equiv.swap (0 : Fin 5) 1 3 = 3 := by decide
  let e2 : Fin 2 ↪ Fin 5 := ⟨![0, 1], by intro i j h; revert i j h; decide⟩
  rw [nu0Fixed_mul_sub_swap β D h (Equiv.swap 0 1) F0_S F0_S_swap _ _
    (fun s ↦ by simp only [Function.comp_apply, h3]), constD_def, ← nu0Fixed_reindex β D h e2]; rfl

private lemma nu0_eps0_eps1_tk_sk {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 5 → Spin S ↦
      F0_T s * ((Spin.toReal (s 0)) ^ 2 - (Spin.toReal (s 3)) ^ 2)) = constH S β D h := by
  have h3 : Equiv.swap (0 : Fin 5) 1 3 = 3 := by decide
  let e3 : Fin 3 ↪ Fin 5 := ⟨![0, 1, 2], by intro i j h; revert i j h; decide⟩
  rw [nu0Fixed_mul_sub_swap β D h (Equiv.swap 0 1) F0_T F0_T_swap _ _
    (fun s ↦ by simp only [Function.comp_apply, h3]), constH_def, ← nu0Fixed_reindex β D h e3]; rfl

private lemma cT_0 {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s 0) *
        F0_T (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = constH S β D h := by
  let e3 : Fin 3 ↪ Fin 10 := ⟨![0, 1, 2], by intro i j h; revert i j h; decide⟩
  rw [constH_def, ← nu0Fixed_reindex β D h e3]; congr 1; ext s; dsimp [F0_T]
  have h0 : e3 0 = 0 := rfl; have h1 : e3 1 = 1 := rfl; have h2 : e3 2 = 2 := rfl
  rw [h0, h1, h2]; ring

private lemma cT_2 {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s 2) *
        F0_T (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = constF S β D h := by
  let e3 : Fin 3 ↪ Fin 10 := ⟨![0, 1, 2], by intro i j h; revert i j h; decide⟩
  rw [constF_def, ← nu0Fixed_reindex β D h e3]; congr 1; ext s; dsimp [F0_T]
  have h0 : e3 0 = 0 := rfl; have h1 : e3 1 = 1 := rfl; have h2 : e3 2 = 2 := rfl
  rw [h0, h1, h2]; ring

private lemma cT_ge3 {S : ℕ} (β D h : ℝ) (z : Fin 10) (hz : 3 ≤ z.1) :
    nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s z) *
        F0_T (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = constG S β D h := by
  let e4 : Fin 4 ↪ Fin 10 := ⟨![0, 1, 2, z], inj_vec4_012 hz⟩
  rw [constG_def, ← nu0Fixed_reindex β D h e4]; congr 1; ext s; dsimp [F0_T]
  have h0 : e4 0 = 0 := rfl; have h1 : e4 1 = 1 := rfl
  have h2 : e4 2 = 2 := rfl; have h3 : e4 3 = z := rfl
  rw [h0, h1, h2, h3]; ring

private lemma cS_0 {S : ℕ} (β D h : ℝ) :
    nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s 0) *
        F0_S (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = constD S β D h := by
  let e2 : Fin 2 ↪ Fin 10 := ⟨![0, 1], by intro i j h; revert i j h; decide⟩
  rw [constD_def, ← nu0Fixed_reindex β D h e2]; congr 1; ext s; dsimp [F0_S]
  have h0 : e2 0 = 0 := rfl; have h1 : e2 1 = 1 := rfl; rw [h0, h1]; ring

private lemma cS_ge2 {S : ℕ} (β D h : ℝ) (z : Fin 10) (hz : 2 ≤ z.1) :
    nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s z) *
        F0_S (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = constE S β D h := by
  let e3 : Fin 3 ↪ Fin 10 := ⟨![0, 1, z], inj_vec3 (by decide)
    (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))⟩
  rw [constE_def, ← nu0Fixed_reindex β D h e3]; congr 1; ext s; dsimp [F0_S]
  have h0 : e3 0 = 0 := rfl; have h1 : e3 1 = 1 := rfl; have h2 : e3 2 = z := rfl
  rw [h0, h1, h2]; ring

private lemma selfOverlap_diff_eq_basis {N S : ℕ} (β D h p : ℝ) (a b : Fin 10)
    (g : Disorder N) (σ : Fin 10 → Config N S) :
    overlap a a σ - overlap b b σ = basisSl β D h a g σ - basisSl β D h b g σ := by
  linarith [selfOverlap_sub_eq_basis (N := N) (S := S) β D h p a g σ,
    selfOverlap_sub_eq_basis (N := N) (S := S) β D h p b g σ]

private lemma overlap_diff_eq_basis {N S : ℕ} (β D h q : ℝ) (a b c : Fin 10)
    (g : Disorder N) (σ : Fin 10 → Config N S) :
    overlap a c σ - overlap b c σ = basisTkl β D h a c g σ - basisTkl β D h b c g σ +
      basisTk β D h a g σ - basisTk β D h b g σ := by
  linarith [overlap_sub_eq_basis (N := N) (S := S) β D h q a c g σ,
    overlap_sub_eq_basis (N := N) (S := S) β D h q b c g σ]

private lemma nu_list_mul_list {N S : ℕ} (β D h p q : ℝ) (F : (Fin 10 → Config N S) → ℝ)
    (l₁ l₂ : List (ℝ × BasisIdx 10))
    (hF : ∀ g σ, F σ =
      (∑ i : Fin l₁.length, (l₁.get i).1 * basisEvalGen β D h p q (l₁.get i).2 g σ) *
      (∑ j : Fin l₂.length, (l₂.get j).1 * basisEvalGen β D h p q (l₂.get j).2 g σ)) :
    nu (N := N) (S := S) β D h F =
      ∑ i : Fin l₁.length, ∑ j : Fin l₂.length, (l₁.get i).1 * (l₂.get j).1 *
        basisCov (N := N) (S := S) β D h p q (l₁.get i).2 (l₂.get j).2 := by
  rw [← nuDisorderReplica_const_disorder, show (fun (_ : Disorder N) σ ↦ F σ) = _ from
    funext fun g ↦ funext fun σ ↦ hF g σ, nuDisorderReplica_list_mul_list_basisEvalGen]

private lemma nu_diag_mul_tk {N S : ℕ} (β D h : ℝ) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap 0 0 σ - overlap 1 1 σ) *
          basisOverlapFactor p q (Fin.castAddEmb 9) (.tk 0) 3 4 σ) =
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ) := by
  dsimp only; let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let p04 : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(0, 4), by decide⟩
  let p34 : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(3, 4), by decide⟩
  let l₁ : List (ℝ × BasisIdx 10) := [(1, .sk 0), (-1, .sk 1)]
  let l₂ : List (ℝ × BasisIdx 10) := [(1, .tkl p04), (-1, .tkl p34), (1, .tk 0), (-1, .tk 3)]
  have hz : ∀ (a : Fin 10) r, basisCov (N := N) (S := S) β D h p q (.sk a) (.tkl r) = 0 :=
    fun _ _ ↦ basisCov_eq_zero rfl
  have hne : ∀ {a b : Fin 10}, a ≠ b →
      basisCov (N := N) (S := S) β D h p q (.sk a) (.tk b) = 0 := fun h0 ↦
    basisCov_eq_zero (by simp [isBasisDiagonalOrCorr, h0])
  rw [nu_list_mul_list β D h p q _ l₁ l₂ fun g σ ↦ by
    simp only [basisOverlapFactor_tk, Fin.castAddEmb_apply, Fin.isValue]
    change (overlap 0 0 σ - overlap 1 1 σ) * (overlap 0 4 σ - overlap 3 4 σ) =
      (∑ i : Fin 2, _) * (∑ j : Fin 4, _)
    rw [selfOverlap_diff_eq_basis β D h p 0 1 g σ, overlap_diff_eq_basis β D h q 0 3 4 g σ,
      Fin.sum_univ_two, Fin.sum_univ_four]; simp [l₁, l₂, p04, p34]; ring]
  trans basisCov (N := N) (S := S) (n := 10) β D h p q (.sk 0) (.tk 0)
  · change (∑ i : Fin 2, ∑ j : Fin 4, _) = _
    rw [Fin.sum_univ_two]; simp_rw [Fin.sum_univ_four]
    simp [l₁, l₂, hz, hne (by decide : (0 : Fin 10) ≠ 3), hne (by decide : (1 : Fin 10) ≠ 0),
      hne (by decide : (1 : Fin 10) ≠ 3)]
  · rw [basisCov_eq_nu _ _ _ _ _ (by decide),
      ← nuDisorderReplica_reindex β D h (Fin.castAddEmb 9 : Fin 1 ↪ Fin 10)]
    congr 1; ext g σ; simp only [basisEvalGen_sk, basisEvalGen_tk, basisSl_comp, basisTk_comp]; rfl

private lemma nu_offdiag_mul_tk {N S : ℕ} (β D h : ℝ) (z : Fin 10) (hz : 2 ≤ z.1) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap 0 z σ - overlap 1 z σ) *
          basisOverlapFactor p q (Fin.castAddEmb 9) (.tk 0) 3 4 σ) =
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ (basisTk β D h 0 g σ) ^ 2) +
        if z = 4 then
          nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 10 → Config N S) ↦ (basisTkl β D h 0 4 g σ) ^ 2)
        else 0 := by
  dsimp only; let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let p0z : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(0, z), by change 0 < z.1; omega⟩
  let p1z : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(1, z), by change 1 < z.1; omega⟩
  let p04 : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(0, 4), by decide⟩
  let p34 : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(3, 4), by decide⟩
  let l₁ : List (ℝ × BasisIdx 10) := [(1, .tkl p0z), (-1, .tkl p1z), (1, .tk 0), (-1, .tk 1)]
  let l₂ : List (ℝ × BasisIdx 10) := [(1, .tkl p04), (-1, .tkl p34), (1, .tk 0), (-1, .tk 3)]
  rw [nu_list_mul_list β D h p q _ l₁ l₂ fun g σ ↦ by
    simp only [basisOverlapFactor_tk, Fin.castAddEmb_apply, Fin.isValue]
    change (overlap 0 z σ - overlap 1 z σ) * (overlap 0 4 σ - overlap 3 4 σ) =
      (∑ i : Fin 4, _) * (∑ j : Fin 4, _)
    rw [overlap_diff_eq_basis β D h q 0 1 z g σ, overlap_diff_eq_basis β D h q 0 3 4 g σ,
      Fin.sum_univ_four, Fin.sum_univ_four]; simp [l₁, l₂, p0z, p1z, p04, p34]; ring]
  have h1 : ∀ (r : {u : Fin 10 × Fin 10 // u.1 < u.2}) (k : Fin 10),
      basisCov (N := N) (S := S) β D h p q (.tkl r) (.tk k) = 0 := fun _ _ ↦ basisCov_eq_zero rfl
  have h2 : ∀ (k : Fin 10) (r : {u : Fin 10 × Fin 10 // u.1 < u.2}),
      basisCov (N := N) (S := S) β D h p q (.tk k) (.tkl r) = 0 := fun _ _ ↦ basisCov_eq_zero rfl
  have h3 : ∀ {a b : Fin 10}, a ≠ b →
      basisCov (N := N) (S := S) β D h p q (.tk a) (.tk b) = 0 := fun h0 ↦
    basisCov_eq_zero (by simp [isBasisDiagonalOrCorr, h0])
  have h4 : ∀ {r₁ r₂ : {u : Fin 10 × Fin 10 // u.1 < u.2}}, r₁ ≠ r₂ →
      basisCov (N := N) (S := S) β D h p q (.tkl r₁) (.tkl r₂) = 0 := fun h0 ↦
    basisCov_eq_zero (by simp [isBasisDiagonalOrCorr, h0])
  have hn0z_34 : p0z ≠ p34 := fun h0 ↦ by
    have := congrArg (fun r ↦ r.1.1) h0; simp [p0z, p34] at this
  have hn1z_04 : p1z ≠ p04 := fun h0 ↦ by
    have := congrArg (fun r ↦ r.1.1) h0; simp [p1z, p04] at this
  have hn1z_34 : p1z ≠ p34 := fun h0 ↦ by
    have := congrArg (fun r ↦ r.1.1) h0; simp [p1z, p34] at this
  trans basisCov (N := N) (S := S) (n := 10) β D h p q (.tk 0) (.tk 0) +
      basisCov (N := N) (S := S) (n := 10) β D h p q (.tkl p0z) (.tkl p04)
  · change (∑ i : Fin 4, ∑ j : Fin 4, _) = _
    rw [Fin.sum_univ_four]; simp_rw [Fin.sum_univ_four]
    simp [l₁, l₂, h1, h2, h4 hn0z_34, h4 hn1z_04, h4 hn1z_34, h3 (by decide : (0 : Fin 10) ≠ 3),
      h3 (by decide : (1 : Fin 10) ≠ 0), h3 (by decide : (1 : Fin 10) ≠ 3)]; ring
  · congr 1
    · rw [basisCov_eq_nu _ _ _ _ _ (by decide)]
      conv_rhs => rw [← nuDisorderReplica_reindex β D h (Fin.castAddEmb 9 : Fin 1 ↪ Fin 10)]
      congr 1; ext g σ; simp only [basisEvalGen_tk, basisTk_comp, sq]; rfl
    · by_cases hz4 : z = 4
      · subst hz4; have hp : p0z = p04 := rfl
        rw [hp, basisCov_eq_nu _ _ _ _ _ (by simp [isBasisDiagonalOrCorr])]
        simp only [↓reduceIte]; congr 1; ext g σ; simp [basisEvalGen_tkl, p04, sq]
      · have hp : p0z ≠ p04 := fun h0 ↦
          hz4 (by have := congrArg (fun r ↦ r.1.2) h0; simpa [p0z, p04] using this)
        rw [h4 hp]; simp only [hz4, ↓reduceIte]

private lemma nu_diag_mul_sk {N S : ℕ} (β D h : ℝ) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap 0 0 σ - overlap 1 1 σ) *
          basisOverlapFactor p q (Fin.castAddEmb 9) (.sk 0) 3 4 σ) =
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 1 → Config N S) ↦ (basisSl β D h 0 g σ) ^ 2) := by
  dsimp only; let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let l₁ : List (ℝ × BasisIdx 10) := [(1, .sk 0), (-1, .sk 1)]
  let l₂ : List (ℝ × BasisIdx 10) := [(1, .sk 0), (-1, .sk 3)]
  have hne : ∀ {a b : Fin 10}, a ≠ b →
      basisCov (N := N) (S := S) β D h p q (.sk a) (.sk b) = 0 := fun h0 ↦
    basisCov_eq_zero (by simp [isBasisDiagonalOrCorr, h0])
  rw [nu_list_mul_list β D h p q _ l₁ l₂ fun g σ ↦ by
    simp only [basisOverlapFactor_sk, Fin.castAddEmb_apply, Fin.isValue]
    change (overlap 0 0 σ - overlap 1 1 σ) * (overlap 0 0 σ - overlap 3 3 σ) =
      (∑ i : Fin 2, _) * (∑ j : Fin 2, _)
    rw [selfOverlap_diff_eq_basis β D h p 0 1 g σ, selfOverlap_diff_eq_basis β D h p 0 3 g σ,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp [l₁, l₂]; ring]
  trans basisCov (N := N) (S := S) (n := 10) β D h p q (.sk 0) (.sk 0)
  · change (∑ i : Fin 2, ∑ j : Fin 2, _) = _
    rw [Fin.sum_univ_two]; simp_rw [Fin.sum_univ_two]
    simp [l₁, l₂, hne (by decide : (0 : Fin 10) ≠ 3), hne (by decide : (1 : Fin 10) ≠ 0),
      hne (by decide : (1 : Fin 10) ≠ 3)]
  · rw [basisCov_eq_nu _ _ _ _ _ (by decide),
      ← nuDisorderReplica_reindex β D h (Fin.castAddEmb 9 : Fin 1 ↪ Fin 10)]
    congr 1; ext g σ; simp only [basisEvalGen_sk, basisSl_comp, sq]; rfl

private lemma nu_offdiag_mul_sk {N S : ℕ} (β D h : ℝ) (z : Fin 10) (hz : 2 ≤ z.1) :
    let p := fixedPointP S β D h; let q := fixedPointQ S β D h
    nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap 0 z σ - overlap 1 z σ) *
          basisOverlapFactor p q (Fin.castAddEmb 9) (.sk 0) 3 4 σ) =
      nuDisorderReplica (N := N) (S := S) β D h
        (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ) := by
  dsimp only; let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let p0z : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(0, z), by change 0 < z.1; omega⟩
  let p1z : {r : Fin 10 × Fin 10 // r.1 < r.2} := ⟨(1, z), by change 1 < z.1; omega⟩
  let l₁ : List (ℝ × BasisIdx 10) := [(1, .tkl p0z), (-1, .tkl p1z), (1, .tk 0), (-1, .tk 1)]
  let l₂ : List (ℝ × BasisIdx 10) := [(1, .sk 0), (-1, .sk 3)]
  have h1 : ∀ (r : {u : Fin 10 × Fin 10 // u.1 < u.2}) (a : Fin 10),
      basisCov (N := N) (S := S) β D h p q (.tkl r) (.sk a) = 0 := fun _ _ ↦ basisCov_eq_zero rfl
  have hne : ∀ {a b : Fin 10}, a ≠ b →
      basisCov (N := N) (S := S) β D h p q (.tk a) (.sk b) = 0 := fun h0 ↦
    basisCov_eq_zero (by simp [isBasisDiagonalOrCorr, h0])
  rw [nu_list_mul_list β D h p q _ l₁ l₂ fun g σ ↦ by
    simp only [basisOverlapFactor_sk, Fin.castAddEmb_apply, Fin.isValue]
    change (overlap 0 z σ - overlap 1 z σ) * (overlap 0 0 σ - overlap 3 3 σ) =
      (∑ i : Fin 4, _) * (∑ j : Fin 2, _)
    rw [overlap_diff_eq_basis β D h q 0 1 z g σ, selfOverlap_diff_eq_basis β D h p 0 3 g σ,
      Fin.sum_univ_four, Fin.sum_univ_two]; simp [l₁, l₂, p0z, p1z]; ring]
  trans basisCov (N := N) (S := S) (n := 10) β D h p q (.tk 0) (.sk 0)
  · change (∑ i : Fin 4, ∑ j : Fin 2, _) = _
    rw [Fin.sum_univ_four]; simp_rw [Fin.sum_univ_two]
    simp [l₁, l₂, h1, hne (by decide : (0 : Fin 10) ≠ 3), hne (by decide : (1 : Fin 10) ≠ 0),
      hne (by decide : (1 : Fin 10) ≠ 3)]
  · rw [basisCov_eq_nu _ _ _ _ _ (by decide),
      ← nuDisorderReplica_reindex β D h (Fin.castAddEmb 9 : Fin 1 ↪ Fin 10)]
    congr 1; ext g σ
    simp only [basisEvalGen_tk, basisEvalGen_sk, basisSl_comp, basisTk_comp, mul_comm]; rfl

/-! ### 4. Second Moments and Covariance of $T_1, S_1$
(`\label{lem:relation1}`–`\label{thm: variance}`) -/

private lemma sum_fin8_replicaSign_const (c2 c3 A B : ℝ) :
    (∑ x : Fin 8, replicaSign 5 (0 : Fin 10) ⟨x.1 + 2, by omega⟩ *
        (if x = 0 then c2 else c3) * (A + if x = 2 then B else 0)) =
      (c2 - 3 * c3) * A + c3 * B := by
  rw [Fin.sum_univ_eight]
  conv_lhs =>
    simp only [replicaSign_def, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl,
      show (5 : Fin 8).1 = 5 by rfl, show (6 : Fin 8).1 = 6 by rfl,
      show (7 : Fin 8).1 = 7 by rfl]; norm_num
  ring

private lemma fin10_terms_tk {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S) :
    let t_diag : ℕ → ℝ := fun N ↦ nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ)
    let A : ℕ → ℝ := fun N ↦ nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin 1 → Config N S) ↦ (basisTk β D h 0 g σ) ^ 2)
    let B : ℕ → ℝ := fun N ↦ scaledVarA2 N S β D h
    isOrderNO 3 (fun N ↦ if _hN : 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦ (overlap 0 0 σ - overlap 1 1 σ) *
        basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
          (Fin.castAddEmb 9) (.tk 0) 3 4 σ) - t_diag N else 0) ∧
    ∀ x : Fin 8, isOrderNO 3 (fun N ↦ if _hN : 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap 0 ⟨x.1 + 2, by omega⟩ σ - overlap 1 ⟨x.1 + 2, by omega⟩ σ) *
          basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (Fin.castAddEmb 9) (.tk 0) 3 4 σ) -
        (A N + if x = 2 then B N else 0) else 0) := by
  refine ⟨(isOrderNO_congr fun N hN ↦ by
      simp only [hN, ↓reduceDIte]; rw [nu_diag_mul_tk, sub_self]).mp (isOrderNO_zero 3), fun x ↦ ?_⟩
  by_cases hx : x = 2
  · subst hx
    refine (isOrderNO_congr fun N hN ↦ ?_).mp
      (lem_var_Tkl S D h hβ0 (betaPrime_def S ▸ hβ) (k := (0 : Fin 10)) (l := 4) (by decide))
    have hz : (⟨(2 : Fin 8).1 + 2, by omega⟩ : Fin 10) = 4 := Fin.ext (by simp)
    simp only [hN, ↓reduceDIte]
    rw [hz, nu_offdiag_mul_tk β D h 4 (by decide)]; simp only [↓reduceIte]; ring
  · refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_zero 3)
    have hne4 : (⟨x.1 + 2, by omega⟩ : Fin 10) ≠ 4 := fun h0 ↦
      hx (Fin.ext (by have := congrArg Fin.val h0; dsimp at this; omega))
    simp only [hN, ↓reduceDIte]; rw [nu_offdiag_mul_tk β D h ⟨x.1 + 2, by omega⟩ (by dsimp; omega)]
    simp only [hne4, hx, ↓reduceIte, add_zero, sub_self]

private lemma fin10_terms_sk {S : ℕ} (β D h : ℝ) :
    let t_diag : ℕ → ℝ := fun N ↦ nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin 1 → Config N S) ↦ (basisSl β D h 0 g σ) ^ 2)
    let A : ℕ → ℝ := fun N ↦ nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ)
    isOrderNO 3 (fun N ↦ if _hN : 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦ (overlap 0 0 σ - overlap 1 1 σ) *
        basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
          (Fin.castAddEmb 9) (.sk 0) 3 4 σ) - t_diag N else 0) ∧
    ∀ x : Fin 8, isOrderNO 3 (fun N ↦ if _hN : 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap 0 ⟨x.1 + 2, by omega⟩ σ - overlap 1 ⟨x.1 + 2, by omega⟩ σ) *
          basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (Fin.castAddEmb 9) (.sk 0) 3 4 σ) -
        (A N + if x = 2 then (0 : ℝ) else 0) else 0) :=
  ⟨(isOrderNO_congr fun N hN ↦ by
      simp only [hN, ↓reduceDIte]; rw [nu_diag_mul_sk, sub_self]).mp (isOrderNO_zero 3),
    fun x ↦ (isOrderNO_congr fun N hN ↦ by
      simp only [hN, ↓reduceDIte]
      rw [nu_offdiag_mul_sk β D h ⟨x.1 + 2, by omega⟩ (by dsimp; omega)]
      simp only [ite_self, add_zero, sub_self]).mp (isOrderNO_zero 3)⟩

private lemma decomp_fin10 {S : ℕ} {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaTilde S)
    (idx₀ idx₁ : BasisIdx 1) (F0 : (Fin 5 → Spin S) → ℝ)
    (hswap : ∀ s : Fin 5 → Spin S, F0 (s ∘ Equiv.swap 0 1) = -F0 s)
    (hF0 : ∀ (N : ℕ) (hN : 1 ≤ N) (σ : Fin 5 → Config N S),
      basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (Fin.castAddEmb 4) idx₀ ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ σ =
      F0 (fun r ↦ σ r (lastSiteIdx hN)))
    (c01 c0 c2 c3 : ℝ)
    (hc01 : ∀ N (hN : 1 ≤ N), nu0 (N := N) (S := S) hN β D h (fun σ : Fin 5 → Config N S ↦
      basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (Fin.castAddEmb 4) idx₀ ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ σ *
      basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (Fin.castAddEmb 4) idx₁ ⟨1 + 2, by omega⟩ ⟨1 + 3, by omega⟩ σ) = c01)
    (hc0 : nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s 0) * F0 (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = c0)
    (hc2 : nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s 2) * F0 (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = c2)
    (hc3 : ∀ z : Fin 10, 3 ≤ z.1 → nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s z) * F0 (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = c3)
    (t_diag A B : ℕ → ℝ)
    (ht_diag : isOrderNO 3 (fun N ↦ if _hN : 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦ (overlap 0 0 σ - overlap 1 1 σ) *
        basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
          (Fin.castAddEmb 9) idx₁ 3 4 σ) - t_diag N else 0))
    (ht_off : ∀ x : Fin 8, isOrderNO 3 (fun N ↦ if _hN : 1 ≤ N then
      nu (N := N) (S := S) β D h (fun σ : Fin 10 → Config N S ↦
        (overlap 0 ⟨x.1 + 2, by omega⟩ σ - overlap 1 ⟨x.1 + 2, by omega⟩ σ) *
          basisOverlapFactor (fixedPointP S β D h) (fixedPointQ S β D h)
            (Fin.castAddEmb 9) idx₁ 3 4 σ) - (A N + if x = 2 then B N else 0) else 0)) :
    isOrderNO 3 (fun N ↦ nuDisorderReplica (N := N) (S := S) β D h
      (fun g (σ : Fin 1 → Config N S) ↦
        basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx₀ g σ *
          basisEvalGen β D h (fixedPointP S β D h) (fixedPointQ S β D h) idx₁ g σ) -
      (c01 / (N : ℝ) + (β ^ 2 / 2) * c0 * t_diag N +
        β ^ 2 * ((c2 - 3 * c3) * A N + c3 * B N))) := by
  let p := fixedPointP S β D h; let q := fixedPointQ S β D h
  let cx : Fin 8 → ℝ := fun x ↦ if x = 0 then c2 else c3
  let t_off : Fin 8 → ℕ → ℝ := fun x N ↦ A N + if x = 2 then B N else 0
  let f : Fin 8 → ℝ := fun x ↦ replicaSign 5 (0 : Fin 10) ⟨x.1 + 2, by omega⟩ * cx x
  have hcx : ∀ x : Fin 8, nu0Fixed (S := S) β D h (fun s : Fin 10 → Spin S ↦
      Spin.toReal (s 0) * Spin.toReal (s ⟨x.1 + 2, by omega⟩) *
        F0 (s ∘ Fin.castLEEmb (by decide : 5 ≤ 10))) = cx x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp only [cx, ↓reduceIte]; exact hc2
    · simp only [cx, hx, ↓reduceIte]; exact hc3 _ (by have := Fin.val_ne_of_ne hx; dsimp; omega)
  have hdiag := isOrderNO_const_mul ((β ^ 2 / 2) * c0) (isOrderNO_add
    (isOrderNO_G_sub_nu D h hβ0 hβ idx₁ ((targetOverlap_self S β D h (0 : Fin 10)).trans
      (targetOverlap_self S β D h (1 : Fin 10)).symm)) ht_diag)
  have htx : ∀ x : Fin 8, targetOverlap S β D h (0 : Fin 10) ⟨x.1 + 2, by omega⟩ =
      targetOverlap S β D h (1 : Fin 10) ⟨x.1 + 2, by omega⟩ := fun x ↦ by
    rw [targetOverlap_of_ne S β D h (Fin.ne_of_val_ne (by simp)),
      targetOverlap_of_ne S β D h (Fin.ne_of_val_ne (by simp))]
  have hoff : ∀ x : Fin 8, isOrderNO 3 (fun N ↦ (β ^ 2 * f x) *
      ((if hN : 1 ≤ N then _ else 0) + (if hN : 1 ≤ N then _ else 0))) := fun x ↦
    isOrderNO_const_mul _ (isOrderNO_add (isOrderNO_G_sub_nu D h hβ0 hβ idx₁ (htx x)) (ht_off x))
  have hderiv : isOrderNO 3 (fun N ↦ if hN : 1 ≤ N then
      nu0Deriv (N := N) (S := S) hN β D h (fun σ : Fin 5 → Config N S ↦
          F0 (fun r ↦ σ r (lastSiteIdx hN)) *
            basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) idx₁ 3 4 σ) -
        ((β ^ 2 / 2) * c0 * t_diag N + β ^ 2 * ∑ x : Fin 8, f x * t_off x N) else 0) := by
    refine (isOrderNO_congr fun N hN ↦ ?_).mp
      (isOrderNO_add hdiag (isOrderNO_sum (Finset.univ : Finset (Fin 8)) fun x _ ↦ hoff x))
    simp only [hN, ↓reduceDIte]
    let e5 : Fin 5 ↪ Fin 10 := Fin.castLEEmb (by decide : 5 ≤ 10)
    let G : Fin 10 → Fin 10 → ℝ := fun a b ↦ nu0 (N := N) (S := S) hN β D h
      (fun σ : Fin 10 → Config N S ↦ (overlapMinus hN a b σ - targetOverlap S β D h a b) *
        basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) idx₁ 3 4 (σ ∘ e5))
    have hsym := nu0Deriv_fin10_symm hN β D h F0
      (fun σ ↦ basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) idx₁ 3 4 σ)
      (fun σ τ hi ↦ basisOverlapFactorMinus_eq_of_eq_init hN p q (Fin.castAddEmb 4) idx₁ 3 4 hi)
      hswap
    dsimp only at hsym; rw [hc0] at hsym; simp_rw [hcx] at hsym; simp_rw [sub_add_sub_cancel]
    change (β ^ 2 / 2 * c0) * (G 0 0 - G 1 1 - t_diag N) +
        ∑ x : Fin 8, (β ^ 2 * f x) *
          (G 0 ⟨x.1 + 2, by omega⟩ - G 1 ⟨x.1 + 2, by omega⟩ - t_off x N) =
      nu0Deriv hN β D h _ - _
    rw [show (∑ x : Fin 8, (β ^ 2 * f x) *
          (G 0 ⟨x.1 + 2, by omega⟩ - G 1 ⟨x.1 + 2, by omega⟩ - t_off x N)) =
        β ^ 2 * (∑ x : Fin 8, f x * (G 0 ⟨x.1 + 2, by omega⟩ - G 1 ⟨x.1 + 2, by omega⟩)) -
          β ^ 2 * (∑ x : Fin 8, f x * t_off x N) from by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    rw [hsym]; ring
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_add
    (decomp_two_factors (S := S) (n := 1) D h hβ0 hβ idx₀ idx₁ c01 hc01) hderiv)
  simp only [hN, ↓reduceDIte]
  rw [show (fun σ : Fin 5 → Config N S ↦
      basisLastSpinFactor hN p q (Fin.castAddEmb 4) idx₀ ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ σ *
      basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) idx₁ ⟨1 + 2, by omega⟩
        ⟨1 + 3, by omega⟩ σ) =
      fun σ ↦ F0 (fun r ↦ σ r (lastSiteIdx hN)) *
        basisOverlapFactorMinus hN p q (Fin.castAddEmb 4) idx₁ 3 4 σ from by
      ext σ; rw [hF0 N hN σ]; rfl,
    show (∑ x : Fin 8, f x * t_off x N) = (c2 - 3 * c3) * A N + c3 * B N from
      sum_fin8_replicaSign_const c2 c3 (A N) (B N)]
  ring

private lemma basisLastSpinFactor_tk_eq_F0_T {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (σ : Fin 5 → Config N S) :
    basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (Fin.castAddEmb 4) (.tk 0) ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ σ =
      F0_T (fun r ↦ σ r (lastSiteIdx hN)) := by
  simp only [basisLastSpinFactor_tk, Fin.castAddEmb_apply, Fin.isValue, F0_T,
    lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; rfl

private lemma basisLastSpinFactor_sk_eq_F0_S {N S : ℕ} (hN : 1 ≤ N) (β D h : ℝ)
    (σ : Fin 5 → Config N S) :
    basisLastSpinFactor hN (fixedPointP S β D h) (fixedPointQ S β D h)
        (Fin.castAddEmb 4) (.sk 0) ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ σ =
      F0_S (fun r ↦ σ r (lastSiteIdx hN)) := by
  simp only [basisLastSpinFactor_sk, Fin.castAddEmb_apply, Fin.isValue, F0_S,
    lastSpinProd_def, lastSpin_def, lastSiteIdx_def, sq]; rfl

/-- Coupled cavity relations (`\label{lem:relation1}`, lines 981–1133):
$M_1 \nu(T_1^2) = G(\frac{1}{N} + \beta^2 A_2^2) + \frac{\beta^2}{2} H \nu(S_1 T_1) + O_N(3)$
and $M_2 \nu(S_1 T_1) = E(\frac{1}{N} + \beta^2 A_2^2) - 2\beta^2 E \nu(T_1^2) + O_N(3)$. -/
theorem lem_relation1 (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    isOrderNO 3 (fun N ↦
      constM1 S β D h * nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ (basisTk β D h 0 g σ) ^ 2) -
        (constG S β D h * (1 / (N : ℝ) + β ^ 2 * scaledVarA2 N S β D h) +
          (β ^ 2 / 2) * constH S β D h * nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ))) ∧
    isOrderNO 3 (fun N ↦
      constM2 S β D h * nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ) -
        (constE S β D h * (1 / (N : ℝ) + β ^ 2 * scaledVarA2 N S β D h) -
          2 * β ^ 2 * constE S β D h * nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 1 → Config N S) ↦ (basisTk β D h 0 g σ) ^ 2))) := by
  have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
  obtain ⟨htd, hto⟩ := fin10_terms_tk (S := S) D h hβ0 hβ'
  refine ⟨?_, ?_⟩
  · have hdec := decomp_fin10 (S := S) D h hβ0 hβ' (.tk 0) (.tk 0) F0_T F0_T_swap
      (fun N hN σ ↦ basisLastSpinFactor_tk_eq_F0_T hN β D h σ)
      (constG S β D h) (constH S β D h) (constF S β D h) (constG S β D h)
      (fun N hN ↦ by
        rw [← nu0_eps0_eps1_tk_tk (S := S) β D h, ← nu0_lastSpin_eq hN β D h]
        congr 1; ext σ; simp only [basisLastSpinFactor_tk, Fin.castAddEmb_apply, Fin.isValue,
          F0_T, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; rfl)
      (cT_0 β D h) (cT_2 β D h) (fun z hz ↦ cT_ge3 β D h z hz) _ _ _ htd hto
    refine (isOrderNO_congr fun N _ ↦ ?_).mp hdec
    simp only [basisEvalGen_tk, ← sq, constM1_def]; ring
  · have hdec := decomp_fin10 (S := S) D h hβ0 hβ' (.sk 0) (.tk 0) F0_S F0_S_swap
      (fun N hN σ ↦ basisLastSpinFactor_sk_eq_F0_S hN β D h σ)
      (constE S β D h) (constD S β D h) (constE S β D h) (constE S β D h)
      (fun N hN ↦ by
        rw [← nu0_eps0_eps1_sk_tk (S := S) β D h, ← nu0_lastSpin_eq hN β D h]
        congr 1; ext σ; simp only [basisLastSpinFactor_sk, basisLastSpinFactor_tk,
          Fin.castAddEmb_apply, Fin.isValue, F0_S, lastSpinProd_def, lastSpin_def,
          lastSiteIdx_def, sq]; rfl)
      (cS_0 β D h) (cS_ge2 β D h 2 (by decide)) (fun z hz ↦ cS_ge2 β D h z (by omega))
      _ _ _ htd hto
    refine (isOrderNO_congr fun N _ ↦ ?_).mp hdec
    simp only [basisEvalGen_sk, basisEvalGen_tk, constM2_def]; ring

/-- Second moment of $T_1$ (`\label{lem: T1 var}`, lines 972–1001):
$\nu(T_1^2) = A_1^2 + O_N(3)$. -/
theorem lem_T1_var (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ (basisTk β D h 0 g σ) ^ 2) -
        scaledVarA1 N S β D h) := by
  have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
  obtain ⟨hr1, hr2⟩ := lem_relation1 S D h hβ0 hβ
  have hM_ne : constM S β D h ≠ 0 := (constM_pos S D h hβ0 hβ').ne'
  have hM3_ne : constM3 S β D h ≠ 0 := (constM3_pos S D h hβ0 hβ').ne'
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul (constM S β D h)⁻¹
    (isOrderNO_add (isOrderNO_const_mul (constM2 S β D h) hr1)
      (isOrderNO_const_mul ((β ^ 2 / 2) * constH S β D h) hr2)))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEH := constE_eq_constH S β D h
  have hscaled : constM S β D h * scaledVarA1 N S β D h =
      (constG S β D h * constM2 S β D h + (β ^ 2 / 2) * constE S β D h * constH S β D h) *
        (1 / (N : ℝ) + β ^ 2 * scaledVarA2 N S β D h) := by
    rw [scaledVarA1_def, varA1_def, ← hEH, show 1 / (N : ℝ) + β ^ 2 * scaledVarA2 N S β D h =
      1 / ((N : ℝ) * constM3 S β D h) by linarith [claim_T12 N S D h hN hβ0 hβ']]
    field_simp [hM_ne, hM3_ne, hN0]
  apply mul_left_cancel₀ hM_ne
  rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
  (conv_rhs => rw [mul_sub, hscaled, constM_def]); rw [hEH]; ring

/-- Coupled cavity relations (`\label{lem:relation2}`, lines 1145–1230):
$M_2 \nu(S_1^2) = \frac{D}{N} - 2\beta^2 E \nu(S_1 T_1) + O_N(3)$
and $M_1 \nu(S_1 T_1) = \frac{E}{N} + \frac{\beta^2}{2} H \nu(S_1^2) + O_N(3)$. -/
theorem lem_relation2 (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    isOrderNO 3 (fun N ↦
      constM2 S β D h * nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ (basisSl β D h 0 g σ) ^ 2) -
        (constD S β D h / (N : ℝ) -
          2 * β ^ 2 * constE S β D h * nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ))) ∧
    isOrderNO 3 (fun N ↦
      constM1 S β D h * nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ) -
        (constE S β D h / (N : ℝ) +
          (β ^ 2 / 2) * constH S β D h * nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 1 → Config N S) ↦ (basisSl β D h 0 g σ) ^ 2))) := by
  have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
  obtain ⟨htd, hto⟩ := fin10_terms_sk (S := S) β D h
  refine ⟨?_, ?_⟩
  · have hdec := decomp_fin10 (S := S) D h hβ0 hβ' (.sk 0) (.sk 0) F0_S F0_S_swap
      (fun N hN σ ↦ basisLastSpinFactor_sk_eq_F0_S hN β D h σ)
      (constD S β D h) (constD S β D h) (constE S β D h) (constE S β D h)
      (fun N hN ↦ by
        rw [← nu0_eps0_eps1_sk_sk (S := S) β D h, ← nu0_lastSpin_eq hN β D h]
        congr 1; ext σ; simp only [basisLastSpinFactor_sk, Fin.castAddEmb_apply, Fin.isValue,
          F0_S, lastSpinProd_def, lastSpin_def, lastSiteIdx_def, sq]; rfl)
      (cS_0 β D h) (cS_ge2 β D h 2 (by decide)) (fun z hz ↦ cS_ge2 β D h z (by omega))
      _ _ _ htd hto
    refine (isOrderNO_congr fun N _ ↦ ?_).mp hdec
    simp only [basisEvalGen_sk, ← sq, constM2_def]; ring
  · have hdec := decomp_fin10 (S := S) D h hβ0 hβ' (.tk 0) (.sk 0) F0_T F0_T_swap
      (fun N hN σ ↦ basisLastSpinFactor_tk_eq_F0_T hN β D h σ)
      (constH S β D h) (constH S β D h) (constF S β D h) (constG S β D h)
      (fun N hN ↦ by
        rw [← nu0_eps0_eps1_tk_sk (S := S) β D h, ← nu0_lastSpin_eq hN β D h]
        congr 1; ext σ; simp only [basisLastSpinFactor_tk, basisLastSpinFactor_sk,
          Fin.castAddEmb_apply, Fin.isValue, F0_T, lastSpinProd_def, lastSpin_def,
          lastSiteIdx_def, sq]; rfl)
      (cT_0 β D h) (cT_2 β D h) (fun z hz ↦ cT_ge3 β D h z hz) _ _ _ htd hto
    refine (isOrderNO_congr fun N _ ↦ ?_).mp hdec
    simp only [basisEvalGen_tk, basisEvalGen_sk, constM1_def, constE_eq_constH]
    rw [show (fun g (σ : Fin 1 → Config N S) ↦ basisTk β D h 0 g σ * basisSl β D h 0 g σ) =
      fun g σ ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ from by ext g σ; ring]; ring

/-- Second moment of $S_1$ (`\label{lem: S1 var}`, lines 1135–1164):
$\nu(S_1^2) = B_1^2 + O_N(3)$. -/
theorem lem_S1_var (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ (basisSl β D h 0 g σ) ^ 2) -
        scaledVarB1 N S β D h) := by
  have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
  obtain ⟨hr1, hr2⟩ := lem_relation2 S D h hβ0 hβ
  have hM_ne : constM S β D h ≠ 0 := (constM_pos S D h hβ0 hβ').ne'
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul (constM S β D h)⁻¹
    (isOrderNO_sub (isOrderNO_const_mul (constM1 S β D h) hr1)
      (isOrderNO_const_mul (2 * β ^ 2 * constE S β D h) hr2)))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEH := constE_eq_constH S β D h
  have hscaled : constM S β D h * scaledVarB1 N S β D h =
      (constD S β D h * constM1 S β D h - 2 * β ^ 2 * (constE S β D h) ^ 2) / (N : ℝ) := by
    rw [scaledVarB1_def, varB1_def]; field_simp [hM_ne, hN0]
  apply mul_left_cancel₀ hM_ne
  rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
  (conv_rhs => rw [mul_sub, hscaled, constM_def]); rw [hEH]; ring

/-- Covariance of $S_1$ and $T_1$ (`\label{lem: var s1t1}`, lines 1232–1262):
$\nu(S_1 T_1) = C_1^2 + O_N(3)$ where $C_1^2 = \frac{E}{N M}$. -/
theorem lem_var_s1t1 (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ) -
        scaledCovC1 N S β D h) := by
  have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
  have hr2 := (lem_relation2 S D h hβ0 hβ).2
  have hS1 := lem_S1_var S D h hβ0 hβ
  have hM1_ne : constM1 S β D h ≠ 0 := (constM1_pos S D h hβ0 hβ').ne'
  have hM_ne : constM S β D h ≠ 0 := (constM_pos S D h hβ0 hβ').ne'
  refine (isOrderNO_congr fun N hN ↦ ?_).mp (isOrderNO_const_mul (constM1 S β D h)⁻¹
    (isOrderNO_add hr2 (isOrderNO_const_mul ((β ^ 2 / 2) * constH S β D h) hS1)))
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEH := constE_eq_constH S β D h
  have hRHS : constE S β D h / (N : ℝ) + (β ^ 2 / 2) * constH S β D h * scaledVarB1 N S β D h =
      constM1 S β D h * scaledCovC1 N S β D h := by
    rw [scaledVarB1_def, varB1_def, scaledCovC1_def, covC1_def, ← hEH]
    have hM : constM S β D h =
        constM1 S β D h * (1 - β ^ 2 / 2 * constD S β D h) + β ^ 4 * (constE S β D h) ^ 2 := rfl
    field_simp [hM_ne, hN0]; rw [hM]; ring
  apply mul_left_cancel₀ hM1_ne
  rw [← mul_assoc, mul_inv_cancel₀ hM1_ne, one_mul]; (conv_rhs => rw [mul_sub, ← hRHS]); ring

/-- Alternative formula $A_1^2 = \frac{1}{2 \beta^2 N}\left(\frac{1}{M_3} - \frac{M_2}{M}\right)$
for $\beta > 0$ (`\label{thm: variance}`, `\label{lem: T1 var}`). -/
theorem scaledVarA1_eq_alt (N S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 < β) (hβ : β < betaPrime S) :
    scaledVarA1 N S β D h =
      1 / (2 * β ^ 2 * (N : ℝ)) * (1 / constM3 S β D h - constM2 S β D h / constM S β D h) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [scaledVarA1_def]
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
    have hT12 := claim_T12 N S D h hN hβ0.le hβ'
    have hrel := (claim_rel1 N S D h hN hβ0 hβ').1
    have hM3_ne : constM3 S β D h ≠ 0 := (constM3_pos S D h hβ0.le hβ').ne'
    have hM_ne : constM S β D h ≠ 0 := (constM_pos S D h hβ0.le hβ').ne'
    have hβne : β ≠ 0 := hβ0.ne'
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hT12' : scaledVarA2 N S β D h + 1 / (β ^ 2 * (N : ℝ)) =
        1 / (β ^ 2 * (N : ℝ) * constM3 S β D h) := by
      field_simp [hβne, hN', hM3_ne] at hT12 ⊢; linarith [hT12]
    have h2 : 2 * scaledVarA1 N S β D h =
        1 / (β ^ 2 * (N : ℝ) * constM3 S β D h) -
          constM2 S β D h / (β ^ 2 * (N : ℝ) * constM S β D h) := by linarith [hrel, hT12']
    field_simp [hβne, hN', hM3_ne, hM_ne] at h2 ⊢; linarith [h2]

/-- Alternative formula $B_1^2 = \frac{2}{N \beta^2}\left(\frac{M_1}{M} - 1\right)$
for $\beta > 0$ (`\label{thm: variance}`, `\label{lem: S1 var}`). -/
theorem scaledVarB1_eq_alt (N S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 < β) (hβ : β < betaPrime S) :
    scaledVarB1 N S β D h =
      2 / ((N : ℝ) * β ^ 2) * (constM1 S β D h / constM S β D h - 1) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [scaledVarB1_def]
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hβ' : β < betaTilde S := betaPrime_def S ▸ hβ
    have hrel := (claim_rel1 N S D h hN hβ0 hβ').2.1
    have hM_ne : constM S β D h ≠ 0 := (constM_pos S D h hβ0.le hβ').ne'
    have hβne : β ≠ 0 := hβ0.ne'
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    field_simp [hβne, hN', hM_ne] at hrel ⊢; linarith [hrel]

/-- Combined variance and covariance theorem (`\label{thm: variance}`, lines 955–970):
$\nu(T_1^2) = A_1^2 + O_N(3)$, $\nu(S_1^2) = B_1^2 + O_N(3)$, and $\nu(S_1 T_1) = C_1^2 + O_N(3)$,
together with the $\beta > 0$ alternative expressions for $A_1^2$ and $B_1^2$. -/
theorem thm_variance (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S) :
    isOrderNO 3 (fun N ↦
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 1 → Config N S) ↦ (basisTk β D h 0 g σ) ^ 2) -
          scaledVarA1 N S β D h) ∧
      isOrderNO 3 (fun N ↦
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 1 → Config N S) ↦ (basisSl β D h 0 g σ) ^ 2) -
          scaledVarB1 N S β D h) ∧
      isOrderNO 3 (fun N ↦
        nuDisorderReplica (N := N) (S := S) β D h
            (fun g (σ : Fin 1 → Config N S) ↦ basisSl β D h 0 g σ * basisTk β D h 0 g σ) -
          scaledCovC1 N S β D h) ∧
      (0 < β → ∀ N : ℕ, scaledVarA1 N S β D h =
        1 / (2 * β ^ 2 * (N : ℝ)) * (1 / constM3 S β D h - constM2 S β D h / constM S β D h)) ∧
      (0 < β → ∀ N : ℕ, scaledVarB1 N S β D h =
        2 / ((N : ℝ) * β ^ 2) * (constM1 S β D h / constM S β D h - 1)) :=
  ⟨lem_T1_var S D h hβ0 hβ, lem_S1_var S D h hβ0 hβ, lem_var_s1t1 S D h hβ0 hβ,
    fun hβpos N ↦ scaledVarA1_eq_alt N S D h hβpos hβ,
    fun hβpos N ↦ scaledVarB1_eq_alt N S D h hβpos hβ⟩

/-- Arbitrary-replica corollary of `lem_T1_var`: for any $k \in [n]$,
$\nu(T_k^2) = A_1^2 + O_N(3)$. -/
theorem lem_var_Tk (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S)
    {n : ℕ} (k : Fin n) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦ (basisTk β D h k g σ) ^ 2) -
        scaledVarA1 N S β D h) := by
  refine (isOrderNO_congr fun N _ ↦ ?_).mp (lem_T1_var S D h hβ0 hβ)
  rw [nuDisorderReplica_one_reindex (S := S) β D h k]; congr 2; ext g σ; simp only [basisTk_def]

/-- Arbitrary-replica corollary of `lem_S1_var`: for any $k \in [n]$,
$\nu(S_k^2) = B_1^2 + O_N(3)$. -/
theorem lem_var_Sk (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S)
    {n : ℕ} (k : Fin n) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦ (basisSl β D h k g σ) ^ 2) -
        scaledVarB1 N S β D h) := by
  refine (isOrderNO_congr fun N _ ↦ ?_).mp (lem_S1_var S D h hβ0 hβ)
  rw [nuDisorderReplica_one_reindex (S := S) β D h k]; congr 2; ext g σ; simp only [basisSl_def]

/-- Arbitrary-replica corollary of `lem_var_s1t1`: for any $k \in [n]$,
$\nu(S_k T_k) = C_1^2 + O_N(3)$. -/
theorem lem_cov_SkTk (S : ℕ) {β : ℝ} (D h : ℝ) (hβ0 : 0 ≤ β) (hβ : β < betaPrime S)
    {n : ℕ} (k : Fin n) :
    isOrderNO 3 (fun N ↦
      nuDisorderReplica (N := N) (S := S) β D h
          (fun g (σ : Fin n → Config N S) ↦ basisSl β D h k g σ * basisTk β D h k g σ) -
        scaledCovC1 N S β D h) := by
  refine (isOrderNO_congr fun N _ ↦ ?_).mp (lem_var_s1t1 S D h hβ0 hβ)
  rw [nuDisorderReplica_one_reindex (S := S) β D h k]
  congr 2; ext g σ; simp only [basisSl_def, basisTk_def]

end Papers.arxiv_2312_15774

