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

public import Papers.arxiv_2304_01688.QAPExamples
public import Papers.arxiv_2304_01688.ZeroOneOracle

import Mathlib.Tactic.FinCases
import TauCeti.Data.EReal.Operations

/-!
# Repaired Symmetry Reduction and Lee--Kwon Oracle Equivalence for QAP $\Gamma$-Counterparts

Repaired symmetry reduction under vanishing-diagonal hypotheses, sharpness counterexample for
Lee--Kwon pruning on the symmetry-reduced QAP index set, full $n^4$-tuple Lee--Kwon reduction
for `\label{ex:QAP_genau}` (`arXiv:2304.01688v1`, `Non_Linear_Objective_Functions_OR.tex`,
lines 1765--1780), McCormick binary product linearization (`Applications_OR.tex`, lines 419--422),
multi-$\Gamma$ Lee--Kwon QAP subproblem reuse (`Applications_OR.tex`, lines 667--671), and a
concrete `Fin 2` non-vacuity witness:

- `Papers.arxiv_2304_01688.qap_symmReduced_eq_gammaCounterpart`,
- `Papers.arxiv_2304_01688.erratum_qap_leeKwon_reduced_M_counterexample`,
- `Papers.arxiv_2304_01688.gammaCounterpart_qap_eq_leeKwon`,
- `Papers.arxiv_2304_01688.eq_mul_iff_mccormick_of_isBinary`,
- `Papers.arxiv_2304_01688.qapLeeKwonSubObj`,
- `Papers.arxiv_2304_01688.leeKwonSubproblem_qap_eq_add`,
- `Papers.arxiv_2304_01688.isMinOn_qapLeeKwonSubproblem_iff`,
- `Papers.arxiv_2304_01688.leeKwonIndices_subset_one_union_two`,
- `Papers.arxiv_2304_01688.qapLeeKwon_multiGamma_reuse`,
- `Papers.arxiv_2304_01688.fin2_qap_symm_and_multiGamma_witness`.

## Formalization Notes

- `\label{ex:QAP_genau}` (`Non_Linear_Objective_Functions_OR.tex`, lines 1771--1780 in
  `arXiv:2304.01688v1`): applying the Lee--Kwon reduction to the reduced index set $\mathcal{M}$
  alters the optimal value when symmetric pairs interact
  (`erratum_qap_leeKwon_reduced_M_counterexample`), whereas enumerating all $n^4$ ordered tuples
  preserves equivalence (`gammaCounterpart_qap_eq_leeKwon`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private helpers -/

section Helpers

private lemma coe_add_biInf_ereal {α : Type*} (c : ℝ) (X : Set α) (f : α → EReal) :
    (c : EReal) + ⨅ x ∈ X, f x = ⨅ x ∈ X, ((c : EReal) + f x) := by
  have h1 : ∀ g : α → EReal, (c : EReal) + ⨅ x, g x = ⨅ x, ((c : EReal) + g x) := fun g ↦ by
    simpa [sub_eq_add_neg, EReal.coe_neg, add_comm] using (EReal.iInf_sub_coe g (-c)).symm
  have h2 : ∀ (P : Prop) (g : P → EReal), (c : EReal) + ⨅ h, g h = ⨅ h, ((c : EReal) + g h) :=
    fun P g ↦ by
      simpa [sub_eq_add_neg, EReal.coe_neg, add_comm] using (EReal.iInf_sub_coe g (-c)).symm
  rw [h1]; exact iInf_congr fun x ↦ h2 (x ∈ X) _

private lemma isBinary_mul {a b : ℝ} (ha : Optimization.IsBinary a)
    (hb : Optimization.IsBinary b) : Optimization.IsBinary (a * b) := by
  rcases (Optimization.isBinary_iff a).mp ha with rfl | rfl
  · simp
  · simpa using hb

private lemma discreteBudgetMax_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Γ : ℕ) (w : β → ℝ) :
    Optimization.discreteBudgetMax Γ (fun a ↦ w (e a)) = Optimization.discreteBudgetMax Γ w := by
  classical
  refine le_antisymm
    (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ by
      simpa using Optimization.sum_le_discreteBudgetMax (Γ := Γ) (w := w)
        ((Finset.card_map _).symm ▸ hS : (S.map e.toEmbedding).card ≤ Γ))
    (Optimization.discreteBudgetMax_le_iff.mpr fun T hT ↦ ?_)
  have hsum : ∑ a ∈ T.map e.symm.toEmbedding, w (e a) = ∑ b ∈ T, w b := by
    rw [Finset.sum_map]; simp
  rw [← hsum]; exact Optimization.sum_le_discreteBudgetMax ((Finset.card_map _).symm ▸ hT)

private lemma discreteBudgetMax_one_eq_max {ι : Type*} [Fintype ι] {w : ι → ℝ} {i₀ : ι}
    (hmax : ∀ i : ι, w i ≤ w i₀) (hnonneg : 0 ≤ w i₀) :
    Optimization.discreteBudgetMax 1 w = w i₀ := by
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (by simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {i₀}) (by simp))
  rw [Finset.card_le_one] at hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using hnonneg
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ hS b hb a ha⟩,
      Finset.sum_singleton]; exact hmax a

private lemma permAssignMatrix_ne_zero_iff {n : Type*} [DecidableEq n]
    (σ : Equiv.Perm n) (i j : n) : permAssignMatrix σ i j ≠ 0 ↔ σ i = j := by
  rw [permAssignMatrix_apply]; split_ifs with h <;> simp [h]

end Helpers

section QAPSymmetryAndOracle

/-- **Repaired symmetry reduction for `\label{ex:QAP_genau}`**. -/
theorem qap_symmReduced_eq_gammaCounterpart {n : ℕ} (cBar : Matrix (Fin n) (Fin n) ℝ)
    {Δc d : Matrix (Fin n) (Fin n) ℝ} (hΔc_symm : Δcᵀ = Δc) (hd_symm : dᵀ = d)
    (hΔc : ∀ i j, 0 ≤ Δc i j) (hd : ∀ r s, 0 ≤ d r s)
    (hdiag : (∀ i, Δc i i = 0) ∨ (∀ r, d r r = 0)) (Γ : ℕ) :
    qapSymmReduced cBar Δc d Γ =
      gammaCounterpart {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x}
        (fun (p : Fin n × Fin n) (x : Matrix (Fin n) (Fin n) ℝ) u ↦
          u * ∑ r : Fin n, ∑ s : Fin n, d r s * x p.1 r * x p.2 s)
        (fun (p : Fin n × Fin n) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
        (fun (p : Fin n × Fin n) ↦ cBar p.1 p.2) Γ := by
  classical
  rw [gammaCounterpart_qap_eq_qapReformTwo cBar hΔc hd Γ]
  let M := {k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2}
  let X : Set (Matrix (Fin n) (Fin n) ℝ) := {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x}
  let w : Fin n × Fin n × Fin n × Fin n → ℝ := fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2
  have hge : qapReformTwo cBar Δc d Γ ≤ qapSymmReduced cBar Δc d Γ := by
    rw [qapReformTwo_apply, qapSymmReduced_apply]
    refine le_iInf fun k ↦ (iInf_le _ (Option.map Subtype.val k)).trans_eq ?_
    cases k <;> rfl
  refine le_antisymm ?_ hge
  rw [← gammaCounterpart_qap_eq_qapReformTwo cBar hΔc hd Γ,
    gammaCounterpart_qap_interval_eq cBar hΔc hd Γ, qapSymmReduced_apply]
  have hcomm : (⨅ k : Option M,
      ((Γ : EReal) *
        ((Option.elim k 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) : ℝ) : EReal) +
        ⨅ x ∈ X, ((qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k) x : ℝ) : EReal))) =
      ⨅ x ∈ X, ⨅ k : Option M,
        (((Γ : ℝ) * Option.elim k 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) +
          qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k) x : ℝ) : EReal) := by
    refine le_antisymm (le_iInf₂ fun x hx ↦ le_iInf fun k ↦ ?_) (le_iInf fun k ↦ ?_)
    · refine (iInf_le _ k).trans ?_
      rw [← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
      exact (iInf₂_le x hx).trans_eq (EReal.coe_add _ _).symm
    · rw [← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
      refine le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans ((iInf_le _ k).trans_eq ?_)
      rw [EReal.coe_add, EReal.coe_mul, EReal.coe_natCast]
  rw [hcomm]
  refine le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans ?_
  rw [discreteBudgetMax_qap_eq_four hΔc hd hx Γ]
  let l : Fin n × Fin n × Fin n × Fin n → ℝ := fun t ↦ x t.1 t.2.2.1 * x t.2.1 t.2.2.2
  have hl_bin : ∀ t, Optimization.IsBinary (l t) := fun t ↦ by
    rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff] at hx
    exact isBinary_mul (hx.1 t.1 t.2.2.1) (hx.1 t.2.1 t.2.2.2)
  have hw'_nonneg : ∀ t, 0 ≤ w t * l t := fun t ↦
    mul_nonneg (mul_nonneg (hΔc t.1 t.2.1) (hd t.2.2.1 t.2.2.2)) (hl_bin t).nonneg
  obtain ⟨k₀, hk₀⟩ := Optimization.exists_threshold_eq_discreteBudgetMax Γ hw'_nonneg
  have h_le_of_eq_thresh : ∀ k' : Option M,
      Option.elim k' 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) =
        Option.elim k₀ 0 (fun t ↦ w t * l t) →
      (⨅ k : Option M,
        (((Γ : ℝ) * Option.elim k 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) +
          qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k) x : ℝ) : EReal)) ≤
        (((∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          cBar i j * d r s * x i r * x j s) +
          Optimization.discreteBudgetMax Γ (fun t ↦ w t * l t) : ℝ) : EReal) := by
    intro k' hk'
    refine (iInf_le _ k').trans (EReal.coe_le_coe_iff.mpr ?_)
    let π : ℝ := Option.elim k₀ 0 (fun t ↦ w t * l t)
    have hπ : 0 ≤ π := by cases k₀ with | none => exact le_rfl | some t => exact hw'_nonneg t
    have helim' : Option.elim (Option.map Subtype.val k') 0
        (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) = π := by
      cases k' with | none => exact hk' | some t => exact hk'
    have hobj_eq : qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k') x =
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, cBar i j * d r s * x i r * x j s) +
          ∑ t : Fin n × Fin n × Fin n × Fin n, max 0 (w t * l t - π) := by
      rw [qapReformTwoSubObj_apply]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (cBar i j * d r s + max 0 (Δc i j * d r s - Option.elim (Option.map Subtype.val k') 0
            (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2))) * x i r * x j s) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            cBar i j * d r s * x i r * x j s) +
          ∑ t : Fin n × Fin n × Fin n × Fin n, max 0 (w t - π) * l t := by
        simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib, helim']
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by dsimp [w, l]; ring
      rw [h1]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
      rcases (Optimization.isBinary_iff (l t)).mp (hl_bin t) with h0 | h1
      · simp [h0, hπ]
      · simp [h1]
    rw [hobj_eq, show Option.elim k' 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) = π
      from hk', ← hk₀]; linarith
  cases k₀ with
  | none => exact h_le_of_eq_thresh none rfl
  | some t =>
    by_cases hlt0 : l t = 0
    · exact h_le_of_eq_thresh none (by simp [hlt0])
    · have hlt1 : l t = 1 := (hl_bin t).eq_one_of_ne_zero hlt0
      obtain ⟨σ, rfl⟩ := isPermAssignMatrix_iff_exists_permAssignMatrix.mp hx
      have hσ_eq : t.2.2.1 = σ t.1 ∧ t.2.2.2 = σ t.2.1 := by
        have h1 : permAssignMatrix σ t.1 t.2.2.1 ≠ 0 := fun h0 ↦ hlt0 (mul_eq_zero_of_left h0 _)
        have h2 : permAssignMatrix σ t.2.1 t.2.2.2 ≠ 0 := fun h0 ↦ hlt0 (mul_eq_zero_of_right _ h0)
        rw [permAssignMatrix_ne_zero_iff] at h1 h2
        exact ⟨h1.symm, h2.symm⟩
      by_cases hij : t.1 = t.2.1
      · have hrs : t.2.2.1 = t.2.2.2 := by rw [hσ_eq.1, hσ_eq.2, hij]
        have hw0 : w t = 0 := by
          rcases hdiag with hΔ0 | hd0
          · simp [w, hij, hΔ0]
          · simp [w, hrs, hd0]
        exact h_le_of_eq_thresh none (by simp [hw0])
      · have hrs : t.2.2.1 ≠ t.2.2.2 := by rw [hσ_eq.1, hσ_eq.2]; exact σ.injective.ne hij
        let i' := min t.1 t.2.1; let j' := max t.1 t.2.1
        let r' := min t.2.2.1 t.2.2.2; let s' := max t.2.2.1 t.2.2.2
        have hi'j' : i' < j' := lt_of_le_of_ne min_le_max (by
          rcases le_total t.1 t.2.1 with h | h <;> simp [i', j', h, hij, Ne.symm hij])
        have hr's' : r' < s' := lt_of_le_of_ne min_le_max (by
          rcases le_total t.2.2.1 t.2.2.2 with h | h <;> simp [r', s', h, hrs, Ne.symm hrs])
        have hΔc_eq : Δc i' j' = Δc t.1 t.2.1 := by
          rcases le_total t.1 t.2.1 with h | h
          · simp [i', j', h]
          · have hsymm : Δc t.2.1 t.1 = Δc t.1 t.2.1 := by
              simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M t.1 t.2.1) hΔc_symm
            simp [i', j', h, hsymm]
        have hd_eq : d r' s' = d t.2.2.1 t.2.2.2 := by
          rcases le_total t.2.2.1 t.2.2.2 with h | h
          · simp [r', s', h]
          · have hsymm : d t.2.2.2 t.2.2.1 = d t.2.2.1 t.2.2.2 := by
              simpa using
                congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M t.2.2.1 t.2.2.2) hd_symm
            simp [r', s', h, hsymm]
        exact h_le_of_eq_thresh (some ⟨(i', j', r', s'), hi'j', hr's'⟩) (by
          simp [hlt1, w, hΔc_eq, hd_eq])

private lemma sum4_permAssignMatrix_add_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (σ : Equiv.Perm n) :
    (∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
      (A i j * B r s) * permAssignMatrix σ i r * permAssignMatrix σ j s) =
      ∑ i : n, ∑ j : n, A i j * B (σ i) (σ j) := by
  have h1 := sum_koopmansBeckmann_permAssignMatrix_eq A B σ
  rw [QuadraticAssignment.koopmansBeckmannCost_eq_sum] at h1; exact h1

private lemma sum4_permAssignMatrix_max_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (t : ℝ) (σ : Equiv.Perm n) :
    (∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
      max 0 (A i j * B r s - t) * permAssignMatrix σ i r * permAssignMatrix σ j s) =
      ∑ i : n, ∑ j : n, max 0 (A i j * B (σ i) (σ j) - t) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : ∀ r : n, (∑ s : n, max 0 (A i j * B r s - t) *
      permAssignMatrix σ i r * permAssignMatrix σ j s) =
      max 0 (A i j * B r (σ j) - t) * permAssignMatrix σ i r := fun r ↦ by
    have hsum : (∑ s : n, max 0 (A i j * B r s - t) *
        permAssignMatrix σ i r * permAssignMatrix σ j s) =
        ∑ s : n, if s = σ j then max 0 (A i j * B r s - t) * permAssignMatrix σ i r else 0 :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [permAssignMatrix_apply σ j s]
        by_cases h : σ j = s <;> [subst h; simp [h, Ne.symm h]]
        simp
    rw [hsum, Finset.sum_ite_eq']; simp
  simp_rw [hs]
  have hr : (∑ r : n, max 0 (A i j * B r (σ j) - t) * permAssignMatrix σ i r) =
      ∑ r : n, if r = σ i then max 0 (A i j * B r (σ j) - t) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [permAssignMatrix_apply σ i r]
      by_cases h : σ i = r <;> [subst h; simp [h, Ne.symm h]]
      simp
  rw [hr, Finset.sum_ite_eq']; simp

private lemma fin3_perm_cases (σ : Equiv.Perm (Fin 3)) :
    (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
      (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) ∨ (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
      (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) := by
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  rcases hfin3 (σ 0) with h0 | h0 | h0 <;> rcases hfin3 (σ 1) with h1 | h1 | h1 <;>
    rcases hfin3 (σ 2) with h2 | h2 | h2 <;> simp_all

/-- **Counterexample (Lee--Kwon reduction applied to $\mathcal{M}$, line 1780)**:
at `n = 3`, `Γ = 1`, true `gammaCounterpart = 500`, whereas applying `leeKwonIndices 9 1` to the
9 sorted weights `![100, 10, 10, 10, 10, 1, 1, 1, 1, 0]` evaluates to `590 ≠ 500`. -/
theorem erratum_qap_leeKwon_reduced_M_counterexample :
    let d : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r s ↦ if r = s then 0 else if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then 10 else 1
    let Δc : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10 else 1
    let cBar : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 100 else 0
    let wM : Fin 10 → ℝ := ![100, 10, 10, 10, 10, 1, 1, 1, 1, 0]
    let M := {k : Fin 3 × Fin 3 × Fin 3 × Fin 3 // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2}
    dᵀ = d ∧ Δcᵀ = Δc ∧ cBarᵀ = cBar ∧
      (∀ r, d r r = 0) ∧ (∀ i, Δc i i = 0) ∧
      (∀ i j, 0 ≤ Δc i j) ∧ (∀ r s, 0 ≤ d r s) ∧ (∀ i j, 0 ≤ cBar i j) ∧
      Antitone wM ∧ wM ⟨9, Nat.lt_succ_self 9⟩ = 0 ∧
      (∃ eM : Fin 9 ≃ M, ∀ i : Fin 9,
        Δc (eM i).1.1 (eM i).1.2.1 * d (eM i).1.2.2.1 (eM i).1.2.2.2 = wM i.castSucc) ∧
      gammaCounterpart {x : Matrix (Fin 3) (Fin 3) ℝ | IsPermAssignMatrix x}
        (fun (p : Fin 3 × Fin 3) (x : Matrix (Fin 3) (Fin 3) ℝ) u ↦
          u * ∑ r : Fin 3, ∑ s : Fin 3, d r s * x p.1 r * x p.2 s)
        (fun (p : Fin 3 × Fin 3) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
        (fun (p : Fin 3 × Fin 3) ↦ cBar p.1 p.2) 1 = 500 ∧
      (⨅ k ∈ Optimization.leeKwonIndices 9 1,
        (((1 : ℕ) : EReal) * (wM k : EReal) +
          ⨅ x ∈ {x : Matrix (Fin 3) (Fin 3) ℝ | IsPermAssignMatrix x},
            ((∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
              (cBar i j * d r s + max 0 (Δc i j * d r s - wM k)) * x i r * x j s : ℝ) :
              EReal))) = 590 ∧
      (590 : EReal) ≠ 500 := by
  intro d Δc cBar wM M
  have hΔc_nn : ∀ i j : Fin 3, 0 ≤ Δc i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Δc]
  have hd_nn : ∀ r s : Fin 3, 0 ≤ d r s := fun r s ↦ by
    fin_cases r <;> fin_cases s <;> norm_num [d]
  let idxList : Fin 9 → M :=
    ![ ⟨(0, 1, 0, 1), by decide⟩, ⟨(0, 1, 0, 2), by decide⟩, ⟨(0, 1, 1, 2), by decide⟩,
       ⟨(0, 2, 0, 1), by decide⟩, ⟨(1, 2, 0, 1), by decide⟩, ⟨(0, 2, 0, 2), by decide⟩,
       ⟨(0, 2, 1, 2), by decide⟩, ⟨(1, 2, 0, 2), by decide⟩, ⟨(1, 2, 1, 2), by decide⟩ ]
  have hidx_inj : Function.Injective idxList := fun a b hab ↦ by
    have hv := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hv (by decide)
  let eM : Fin 9 ≃ M := Equiv.ofBijective idxList
    ((Fintype.bijective_iff_injective_and_card idxList).mpr
      ⟨hidx_inj, by rw [card_qapSymmIdx 3]; decide⟩)
  have hsigma_eval : ∀ (σ : Equiv.Perm (Fin 3)) (t : ℝ),
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (cBar i j * d r s + max 0 (Δc i j * d r s - t)) *
          permAssignMatrix σ i r * permAssignMatrix σ j s) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (cBar i j * d (σ i) (σ j) + max 0 (Δc i j * d (σ i) (σ j) - t)) := fun σ t ↦ by
    have hsplit : (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
        (cBar i j * d r s + max 0 (Δc i j * d r s - t)) *
          permAssignMatrix σ i r * permAssignMatrix σ j s) =
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          (cBar i j * d r s) * permAssignMatrix σ i r * permAssignMatrix σ j s) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          max 0 (Δc i j * d r s - t) * permAssignMatrix σ i r * permAssignMatrix σ j s := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, sum4_permAssignMatrix_add_eq cBar d σ, sum4_permAssignMatrix_max_eq Δc d t σ]
    simp only [← Finset.sum_add_distrib]
  have h500 : (500 : EReal) = ((500 : ℝ) : EReal) := rfl
  have h590 : (590 : EReal) = ((590 : ℝ) : EReal) := rfl
  have hgamma : gammaCounterpart {x : Matrix (Fin 3) (Fin 3) ℝ | IsPermAssignMatrix x}
      (fun (p : Fin 3 × Fin 3) (x : Matrix (Fin 3) (Fin 3) ℝ) u ↦
        u * ∑ r : Fin 3, ∑ s : Fin 3, d r s * x p.1 r * x p.2 s)
      (fun (p : Fin 3 × Fin 3) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
      (fun (p : Fin 3 × Fin 3) ↦ cBar p.1 p.2) 1 = 500 := by
    rw [gammaCounterpart_qap_interval_eq cBar hΔc_nn hd_nn 1]
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ ?_)
    · have hx1 := isPermAssignMatrix_permAssignMatrix (1 : Equiv.Perm (Fin 3))
      refine (iInf₂_le (permAssignMatrix (1 : Equiv.Perm (Fin 3))) hx1).trans ?_
      have hnom1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          cBar i j * d r s * permAssignMatrix (1 : Equiv.Perm (Fin 3)) i r *
            permAssignMatrix (1 : Equiv.Perm (Fin 3)) j s) = 400 := by
        rw [sum4_permAssignMatrix_add_eq]; simp [Fin.sum_univ_three, cBar, d]; norm_num
      have hpt : ∀ p : Fin 3 × Fin 3,
          (∑ r : Fin 3, ∑ s : Fin 3, Δc p.1 p.2 * d r s *
            permAssignMatrix (1 : Equiv.Perm (Fin 3)) p.1 r *
            permAssignMatrix (1 : Equiv.Perm (Fin 3)) p.2 s) = Δc p.1 p.2 * d p.1 p.2 :=
        fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;>
          (simp only [Fin.sum_univ_three, permAssignMatrix_apply]; norm_num [Δc, d])
      have hdev1 : Optimization.discreteBudgetMax 1 (fun p : Fin 3 × Fin 3 ↦
          ∑ r : Fin 3, ∑ s : Fin 3, Δc p.1 p.2 * d r s *
            permAssignMatrix (1 : Equiv.Perm (Fin 3)) p.1 r *
            permAssignMatrix (1 : Equiv.Perm (Fin 3)) p.2 s) = 100 := by
        simp_rw [hpt]
        exact (discreteBudgetMax_one_eq_max (w := fun p : Fin 3 × Fin 3 ↦ Δc p.1 p.2 * d p.1 p.2)
          (i₀ := ((0 : Fin 3), (1 : Fin 3)))
          (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> norm_num [Δc, d])
          (by norm_num [Δc, d])).trans (by norm_num [Δc, d])
      rw [hnom1, hdev1, h500, EReal.coe_le_coe_iff]; norm_num
    · rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff_exists_permAssignMatrix] at hx
      obtain ⟨σ, rfl⟩ := hx
      rw [h500, EReal.coe_le_coe_iff, sum4_permAssignMatrix_add_eq]
      have hfix2 : σ 2 = 2 → (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) →
          500 ≤ (∑ i : Fin 3, ∑ j : Fin 3, cBar i j * d (σ i) (σ j)) +
            Optimization.discreteBudgetMax 1 (fun p : Fin 3 × Fin 3 ↦
              ∑ r : Fin 3, ∑ s : Fin 3, Δc p.1 p.2 * d r s *
                permAssignMatrix σ p.1 r * permAssignMatrix σ p.2 s) := fun h2 h01_pair ↦ by
        have h01 : (∑ r : Fin 3, ∑ s : Fin 3,
            Δc 0 1 * d r s * permAssignMatrix σ 0 r * permAssignMatrix σ 1 s) = 100 := by
          rcases h01_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            (simp [permAssignMatrix_apply, h0, h1, Δc, d]; norm_num)
        have hle := Optimization.sum_le_discreteBudgetMax (Γ := 1)
          (w := fun p : Fin 3 × Fin 3 ↦ ∑ r : Fin 3, ∑ s : Fin 3,
            Δc p.1 p.2 * d r s * permAssignMatrix σ p.1 r * permAssignMatrix σ p.2 s)
          (S := {((0 : Fin 3), (1 : Fin 3))}) (by simp)
        rw [Finset.sum_singleton] at hle; dsimp only at hle
        have hnom : (∑ i : Fin 3, ∑ j : Fin 3, cBar i j * d (σ i) (σ j)) = 400 := by
          rcases h01_pair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            (simp only [Fin.sum_univ_three, h0, h1, h2]; norm_num [cBar, d])
        linarith [h01.symm.le.trans hle]
      rcases fin3_perm_cases σ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact hfix2 h2 (Or.inl ⟨h0, h1⟩)
      · exact hfix2 h2 (Or.inr ⟨h0, h1⟩)
      all_goals
        have hnom : (∑ i : Fin 3, ∑ j : Fin 3, cBar i j * d (σ i) (σ j)) = 2200 := by
          simp only [Fin.sum_univ_three, h0, h1, h2]; norm_num [cBar, d]
        linarith [hnom, Optimization.discreteBudgetMax_nonneg 1 (fun p : Fin 3 × Fin 3 ↦
          ∑ r : Fin 3, ∑ s : Fin 3, Δc p.1 p.2 * d r s *
            permAssignMatrix σ p.1 r * permAssignMatrix σ p.2 s)]
  have hlk : (⨅ k ∈ Optimization.leeKwonIndices 9 1,
      (((1 : ℕ) : EReal) * (wM k : EReal) +
        ⨅ x ∈ {x : Matrix (Fin 3) (Fin 3) ℝ | IsPermAssignMatrix x},
          ((∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
            (cBar i j * d r s + max 0 (Δc i j * d r s - wM k)) * x i r * x j s : ℝ) :
            EReal))) = 590 := by
    have hk1_mem : (1 : Fin 10) ∈ Optimization.leeKwonIndices 9 1 := by
      simp [Optimization.mem_leeKwonIndices_iff]
    refine le_antisymm ?_ (le_iInf₂ fun k hk ↦ ?_)
    · have hx1 := isPermAssignMatrix_permAssignMatrix (1 : Equiv.Perm (Fin 3))
      refine (iInf₂_le (1 : Fin 10) hk1_mem).trans
        ((add_le_add_right (iInf₂_le (permAssignMatrix (1 : Equiv.Perm (Fin 3))) hx1) _).trans ?_)
      rw [hsigma_eval (1 : Equiv.Perm (Fin 3)) (wM 1), ← EReal.coe_natCast, ← EReal.coe_mul,
        ← EReal.coe_add, h590, EReal.coe_le_coe_iff]
      simp only [Fin.sum_univ_three, Equiv.Perm.coe_one, id_eq]; norm_num [wM, cBar, d, Δc]
    · have hk_ne0 : k ≠ 0 := fun hk0 ↦ by
        subst hk0; simp [Optimization.mem_leeKwonIndices_iff] at hk
      have hwM_le10 : wM k ≤ 10 := by
        fin_cases k; · exact absurd rfl hk_ne0
        all_goals norm_num [wM]
      have hwM_nn : 0 ≤ wM k := by fin_cases k <;> norm_num [wM]
      rw [← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
      refine le_iInf₂ fun x hx ↦ ?_
      rw [← EReal.coe_add, h590, EReal.coe_le_coe_iff]
      rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff_exists_permAssignMatrix] at hx
      obtain ⟨σ, rfl⟩ := hx; rw [hsigma_eval σ (wM k)]
      have h100 : max 0 (100 - wM k) = 100 - wM k := max_eq_right (by linarith)
      have h0 : max 0 (-wM k) = 0 := max_eq_left (neg_nonpos.mpr hwM_nn)
      have hfix2 : σ 2 = 2 → (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) →
          590 ≤ ((1 : ℕ) : ℝ) * wM k + ∑ i : Fin 3, ∑ j : Fin 3,
            (cBar i j * d (σ i) (σ j) + max 0 (Δc i j * d (σ i) (σ j) - wM k)) := fun h2 hp ↦ by
        rcases hp with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;>
          (simp only [Fin.sum_univ_three, h0', h1', h2];
            norm_num [cBar, d, Δc, h100, h0]; linarith [le_max_left 0 (1 - wM k)])
      rcases fin3_perm_cases σ with ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩ |
          ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩
      · exact hfix2 h2' (Or.inl ⟨h0', h1'⟩)
      · exact hfix2 h2' (Or.inr ⟨h0', h1'⟩)
      all_goals
        have hge : (∑ i : Fin 3, ∑ j : Fin 3, cBar i j * d (σ i) (σ j)) ≤
            ∑ i : Fin 3, ∑ j : Fin 3,
              (cBar i j * d (σ i) (σ j) + max 0 (Δc i j * d (σ i) (σ j) - wM k)) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            le_add_of_nonneg_right (le_max_left 0 _)
        have h2200 : (∑ i : Fin 3, ∑ j : Fin 3, cBar i j * d (σ i) (σ j)) = 2200 := by
          simp only [Fin.sum_univ_three, h0', h1', h2']; norm_num [cBar, d]
        linarith [mul_nonneg (Nat.cast_nonneg 1) hwM_nn]
  refine ⟨by ext r s; fin_cases r <;> fin_cases s <;> simp [d],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Δc],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [cBar],
    fun r ↦ by simp [d], fun i ↦ by simp [Δc], hΔc_nn, hd_nn,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [cBar],
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [wM],
    by norm_num [wM], ⟨eM, fun i ↦ by fin_cases i <;> norm_num [eM, idxList, Δc, d, wM]⟩,
    hgamma, hlk, ?_⟩
  rw [h590, h500, EReal.coe_ne_coe_iff]; norm_num

/-- **Repaired Lee--Kwon QAP reduction over all $n^4$ ordered tuples**. -/
theorem gammaCounterpart_qap_eq_leeKwon {n : ℕ} (cBar : Matrix (Fin n) (Fin n) ℝ)
    {Δc d : Matrix (Fin n) (Fin n) ℝ} (hΔc : ∀ i j, 0 ≤ Δc i j) (hd : ∀ r s, 0 ≤ d r s)
    (e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n)
    {w : Fin (n ^ 4 + 1) → ℝ} (hw_anti : Antitone w)
    (hw_last : w ⟨n ^ 4, Nat.lt_succ_self (n ^ 4)⟩ = 0)
    (hw_eq : ∀ i : Fin (n ^ 4), w i.castSucc = Δc (e i).1 (e i).2.1 * d (e i).2.2.1 (e i).2.2.2)
    (Γ : ℕ) :
    gammaCounterpart {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x}
      (fun (p : Fin n × Fin n) (x : Matrix (Fin n) (Fin n) ℝ) u ↦
        u * ∑ r : Fin n, ∑ s : Fin n, d r s * x p.1 r * x p.2 s)
      (fun (p : Fin n × Fin n) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
      (fun (p : Fin n × Fin n) ↦ cBar p.1 p.2) Γ =
      ⨅ k ∈ Optimization.leeKwonIndices (n ^ 4) Γ,
        Optimization.leeKwonSubproblem (n ^ 4)
          {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x}
          (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
            cBar i j * d r s * x i r * x j s)
          w (fun x i ↦ x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2) Γ k := by
  let X : Set (Matrix (Fin n) (Fin n) ℝ) := {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x}
  let f₀ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun x ↦
    ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, cBar i j * d r s * x i r * x j s
  let l : Matrix (Fin n) (Fin n) ℝ → Fin (n ^ 4) → ℝ :=
    fun x i ↦ x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2
  have hl_bin : ∀ x ∈ X, ∀ i : Fin (n ^ 4), Optimization.IsBinary (l x i) := fun x hx i ↦ by
    rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff] at hx
    exact isBinary_mul (hx.1 (e i).1 (e i).2.2.1) (hx.1 (e i).2.1 (e i).2.2.2)
  rw [gammaCounterpart_qap_interval_eq cBar hΔc hd Γ,
    Optimization.iInf_leeKwonSubproblem_eq (n ^ 4) X f₀ hw_anti hw_last hl_bin Γ]
  refine iInf_congr fun x ↦ iInf_congr fun hx ↦ congrArg Real.toEReal ?_
  rw [discreteBudgetMax_qap_eq_four hΔc hd hx Γ]
  refine congrArg (f₀ x + ·) ?_
  have hw_fun : (fun i : Fin (n ^ 4) ↦ w i.castSucc * l x i) =
      fun i ↦ (fun t : Fin n × Fin n × Fin n × Fin n ↦
        (Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) * (x t.1 t.2.2.1 * x t.2.1 t.2.2.2)) (e i) := by
    ext i; rw [hw_eq i]
  rw [hw_fun]
  exact (discreteBudgetMax_comp_equiv e Γ (fun t : Fin n × Fin n × Fin n × Fin n ↦
    (Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) * (x t.1 t.2.2.1 * x t.2.1 t.2.2.2))).symm

/-- **McCormick binary product linearization (`Applications_OR.tex`, lines 419--422)**: for binary
variables `x, y, z ∈ {0, 1}`, `z = x * y` holds if and only if `z ≤ x`, `z ≤ y`, and
`x + y - 1 ≤ z`. -/
theorem eq_mul_iff_mccormick_of_isBinary {x y z : ℝ} (hx : Optimization.IsBinary x)
    (hy : Optimization.IsBinary y) (hz : Optimization.IsBinary z) :
    z = x * y ↔ z ≤ x ∧ z ≤ y ∧ x + y - 1 ≤ z := by
  rcases (Optimization.isBinary_iff x).mp hx with rfl | rfl <;>
    rcases (Optimization.isBinary_iff y).mp hy with rfl | rfl <;>
    rcases (Optimization.isBinary_iff z).mp hz with rfl | rfl <;>
    norm_num

/-- Shifted QAP subproblem objective at threshold index `k : Fin (n ^ 4 + 1)` under the
sorted-tuple enumeration `e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n`. -/
noncomputable def qapLeeKwonSubObj {n : ℕ} (cBar d : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n) (w : Fin (n ^ 4 + 1) → ℝ)
    (k : Fin (n ^ 4 + 1)) (x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, cBar i j * d r s * x i r * x j s) +
    ∑ i : Fin (n ^ 4),
      max 0 (w i.castSucc - w k) * (x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2)

lemma qapLeeKwonSubObj_def {n : ℕ} (cBar d : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n) (w : Fin (n ^ 4 + 1) → ℝ)
    (k : Fin (n ^ 4 + 1)) :
    qapLeeKwonSubObj cBar d e w k = fun x : Matrix (Fin n) (Fin n) ℝ ↦
      (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, cBar i j * d r s * x i r * x j s) +
        ∑ i : Fin (n ^ 4),
          max 0 (w i.castSucc - w k) * (x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2) := rfl

@[grind =]
lemma qapLeeKwonSubObj_apply {n : ℕ} (cBar d : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n) (w : Fin (n ^ 4 + 1) → ℝ)
    (k : Fin (n ^ 4 + 1)) (x : Matrix (Fin n) (Fin n) ℝ) :
    qapLeeKwonSubObj cBar d e w k x =
      (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n, cBar i j * d r s * x i r * x j s) +
        ∑ i : Fin (n ^ 4),
          max 0 (w i.castSucc - w k) * (x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2) := rfl

/-- Under `Antitone w`, the QAP Lee--Kwon `EReal` subproblem splits into
`(Γ : EReal) * (w k : EReal)` plus the infimum of the `Γ`-independent objective
`qapLeeKwonSubObj cBar d e w k` over permutation assignment matrices. -/
theorem leeKwonSubproblem_qap_eq_add {n : ℕ} (cBar d : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n)
    {w : Fin (n ^ 4 + 1) → ℝ} (hw_anti : Antitone w)
    (Γ : ℕ) (k : Fin (n ^ 4 + 1)) :
    Optimization.leeKwonSubproblem (n ^ 4)
      {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x}
      (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        cBar i j * d r s * x i r * x j s)
      w (fun x i ↦ x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2) Γ k =
      ((Γ : EReal) * (w k : EReal)) +
        ⨅ x ∈ {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x},
          ((qapLeeKwonSubObj cBar d e w k x : ℝ) : EReal) :=
  Optimization.leeKwonSubproblem_eq_max (n ^ 4) _ _ hw_anti _ Γ k

/-- Because `(Γ : ℝ) * w k` does not depend on `x`, the set of minimizers of the `k`-th QAP
Lee--Kwon subproblem on `{x | IsPermAssignMatrix x}` is invariant under changing `Γ₁` to `Γ₂`. -/
theorem isMinOn_qapLeeKwonSubproblem_iff {n : ℕ} (cBar d : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n) (w : Fin (n ^ 4 + 1) → ℝ)
    (Γ₁ Γ₂ : ℕ) (k : Fin (n ^ 4 + 1)) (xStar : Matrix (Fin n) (Fin n) ℝ) :
    IsMinOn (fun x ↦ (Γ₁ : ℝ) * w k + qapLeeKwonSubObj cBar d e w k x)
        {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x} xStar ↔
      IsMinOn (fun x ↦ (Γ₂ : ℝ) * w k + qapLeeKwonSubObj cBar d e w k x)
        {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x} xStar := by
  simp only [isMinOn_iff]
  constructor <;> intro h x hx <;> linarith [h x hx]

/-- Every Lee--Kwon threshold index for any budget `Γ ≥ 1` already belongs to
`Optimization.leeKwonIndices m 1 ∪ Optimization.leeKwonIndices m 2` according to the parity of
`Γ`. -/
theorem leeKwonIndices_subset_one_union_two (m : ℕ) {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    Optimization.leeKwonIndices m Γ ⊆
      Optimization.leeKwonIndices m 1 ∪ Optimization.leeKwonIndices m 2 := by
  intro k hk
  rw [Finset.mem_union, Optimization.mem_leeKwonIndices_iff, Optimization.mem_leeKwonIndices_iff]
  rw [Optimization.mem_leeKwonIndices_iff] at hk
  omega

/-- **Multi-`Γ` QAP Lee--Kwon subproblem reuse (`Applications_OR.tex`, lines 667--671)**: once
optimal permutation-assignment solutions `xStar k` are computed for the threshold indices occurring
at `Γ = 1` and `Γ = 2`, the QAP $\Gamma$-counterpart for every budget `Γ ≥ 1` evaluates directly
from `xStar` without re-solving any QAP subproblems. -/
theorem qapLeeKwon_multiGamma_reuse {n : ℕ} (cBar : Matrix (Fin n) (Fin n) ℝ)
    {Δc d : Matrix (Fin n) (Fin n) ℝ} (hΔc : ∀ i j, 0 ≤ Δc i j) (hd : ∀ r s, 0 ≤ d r s)
    (e : Fin (n ^ 4) ≃ Fin n × Fin n × Fin n × Fin n)
    {w : Fin (n ^ 4 + 1) → ℝ} (hw_anti : Antitone w)
    (hw_last : w ⟨n ^ 4, Nat.lt_succ_self (n ^ 4)⟩ = 0)
    (hw_eq : ∀ i : Fin (n ^ 4), w i.castSucc = Δc (e i).1 (e i).2.1 * d (e i).2.2.1 (e i).2.2.2)
    (xStar : Fin (n ^ 4 + 1) → Matrix (Fin n) (Fin n) ℝ)
    (hxStar : ∀ k ∈ Optimization.leeKwonIndices (n ^ 4) 1 ∪ Optimization.leeKwonIndices (n ^ 4) 2,
      IsPermAssignMatrix (xStar k) ∧
        IsMinOn (qapLeeKwonSubObj cBar d e w k)
          {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x} (xStar k))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaCounterpart {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x}
      (fun (p : Fin n × Fin n) (x : Matrix (Fin n) (Fin n) ℝ) u ↦
        u * ∑ r : Fin n, ∑ s : Fin n, d r s * x p.1 r * x p.2 s)
      (fun (p : Fin n × Fin n) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
      (fun (p : Fin n × Fin n) ↦ cBar p.1 p.2) Γ =
      ⨅ k ∈ Optimization.leeKwonIndices (n ^ 4) Γ,
        (((Γ : ℝ) * w k + qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal) := by
  rw [gammaCounterpart_qap_eq_leeKwon cBar hΔc hd e hw_anti hw_last hw_eq Γ]
  refine iInf_congr fun k ↦ iInf_congr fun hk ↦ ?_
  rw [leeKwonSubproblem_qap_eq_add cBar d e hw_anti Γ k]
  obtain ⟨hxStar_mem, hxStar_min⟩ := hxStar k (leeKwonIndices_subset_one_union_two (n ^ 4) hΓ hk)
  have hsub_inf :
      (⨅ x ∈ {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x},
        ((qapLeeKwonSubObj cBar d e w k x : ℝ) : EReal)) =
        ((qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal) :=
    le_antisymm (iInf₂_le (xStar k) hxStar_mem)
      (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hxStar_min hx))
  rw [hsub_inf, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add]

/-- Concrete positive non-vacuity witness on `Fin 2` for QAP symmetry reduction
(`qap_symmReduced_eq_gammaCounterpart`), the $n^4$-tuple Lee--Kwon reduction
(`gammaCounterpart_qap_eq_leeKwon`), McCormick binary product linearization
(`eq_mul_iff_mccormick_of_isBinary`), and multi-$\Gamma$ subproblem reuse across `Γ = 1, 2, 3`
(`qapLeeKwon_multiGamma_reuse`). Here `cBar = ![![1, 0], ![0, 5]]` distinguishes the two
permutations (`8 < 16`), `Δc = ![![0, 3], ![3, 0]]` is symmetric with vanishing diagonal, and
`d = ![![1, 2], ![2, 3]]` is symmetric with positive diagonal; `xStar` computed on
`leeKwonIndices 16 1 ∪ leeKwonIndices 16 2` evaluates the robust objective to `14`, `20`, and `20`
at `Γ = 1, 2, 3`. -/
theorem fin2_qap_symm_and_multiGamma_witness :
    let cBar : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 5]]
    let Δc : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 3], ![3, 0]]
    let d : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![2, 3]]
    let w : Fin (2 ^ 4 + 1) → ℝ := ![9, 9, 6, 6, 6, 6, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let x₁ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (1 : Equiv.Perm (Fin 2))
    let x₂ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (Equiv.swap (0 : Fin 2) 1)
    let xStar : Fin (2 ^ 4 + 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ x₂
    let gammaObj : ℕ → EReal :=
      gammaCounterpart {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x}
        (fun (p : Fin 2 × Fin 2) (x : Matrix (Fin 2) (Fin 2) ℝ) u ↦
          u * ∑ r : Fin 2, ∑ s : Fin 2, d r s * x p.1 r * x p.2 s)
        (fun (p : Fin 2 × Fin 2) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
        (fun (p : Fin 2 × Fin 2) ↦ cBar p.1 p.2)
    Δcᵀ = Δc ∧ dᵀ = d ∧ (∀ i j, 0 ≤ Δc i j) ∧ (∀ r s, 0 ≤ d r s) ∧
      (∀ i, Δc i i = 0) ∧ (∀ r, 0 < d r r) ∧
      ((∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
          cBar i j * d r s * x₂ i r * x₂ j s) = 8 ∧
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
          cBar i j * d r s * x₁ i r * x₁ j s) = 16) ∧
      qapSymmReduced cBar Δc d 1 = gammaObj 1 ∧ qapSymmReduced cBar Δc d 1 = 14 ∧
      Antitone w ∧ w ⟨2 ^ 4, Nat.lt_succ_self (2 ^ 4)⟩ = 0 ∧
      ((1 : ℝ) = x₂ 0 1 * x₂ 1 0 ↔
        (1 : ℝ) ≤ x₂ 0 1 ∧ (1 : ℝ) ≤ x₂ 1 0 ∧ x₂ 0 1 + x₂ 1 0 - 1 ≤ 1) ∧
      ((0 : ℝ) = x₂ 0 0 * x₂ 1 0 ↔
        (0 : ℝ) ≤ x₂ 0 0 ∧ (0 : ℝ) ≤ x₂ 1 0 ∧ x₂ 0 0 + x₂ 1 0 - 1 ≤ 0) ∧
      ∃ e : Fin (2 ^ 4) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (∀ i : Fin (2 ^ 4),
          w i.castSucc = Δc (e i).1 (e i).2.1 * d (e i).2.2.1 (e i).2.2.2) ∧
        gammaObj 1 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 1,
          Optimization.leeKwonSubproblem (2 ^ 4)
            {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x}
            (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
              cBar i j * d r s * x i r * x j s)
            w (fun x i ↦ x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2) 1 k ∧
        (∀ k ∈ Optimization.leeKwonIndices (2 ^ 4) 1 ∪ Optimization.leeKwonIndices (2 ^ 4) 2,
          IsPermAssignMatrix (xStar k) ∧
            IsMinOn (qapLeeKwonSubObj cBar d e w k)
              {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x} (xStar k)) ∧
        (gammaObj 1 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 1,
            (((1 : ℝ) * w k + qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal)) ∧
        (gammaObj 2 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 2,
            (((2 : ℝ) * w k + qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal)) ∧
        (gammaObj 3 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 3,
            (((3 : ℝ) * w k + qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal)) ∧
        gammaObj 1 = 14 ∧ gammaObj 2 = 20 ∧ gammaObj 3 = 20 := by
  intro cBar Δc d w x₁ x₂ xStar gammaObj
  have hΔc_symm : Δcᵀ = Δc := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> norm_num [Δc]
  have hd_symm : dᵀ = d := by
    ext r s; rw [Matrix.transpose_apply]; fin_cases r <;> fin_cases s <;> norm_num [d]
  have hΔc_nn : ∀ i j : Fin 2, 0 ≤ Δc i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [Δc]
  have hd_nn : ∀ r s : Fin 2, 0 ≤ d r s := fun r s ↦ by
    fin_cases r <;> fin_cases s <;> norm_num [d]
  have hΔc_diag : ∀ i : Fin 2, Δc i i = 0 := fun i ↦ by fin_cases i <;> simp [Δc]
  have hd_diag : ∀ r : Fin 2, 0 < d r r := fun r ↦ by fin_cases r <;> norm_num [d]
  have hnom_x₂ : (∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
      cBar i j * d r s * x₂ i r * x₂ j s) = 8 := by
    rw [sum4_permAssignMatrix_add_eq cBar d (Equiv.swap (0 : Fin 2) 1)]
    simp [Fin.sum_univ_two, cBar, d]; norm_num
  have hnom_x₁ : (∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
      cBar i j * d r s * x₁ i r * x₁ j s) = 16 := by
    rw [sum4_permAssignMatrix_add_eq cBar d (1 : Equiv.Perm (Fin 2))]
    simp [Fin.sum_univ_two, cBar, d]; norm_num
  have hsymm_eq : qapSymmReduced cBar Δc d 1 = gammaObj 1 :=
    qap_symmReduced_eq_gammaCounterpart cBar hΔc_symm hd_symm hΔc_nn hd_nn (Or.inl hΔc_diag) 1
  have hw_step : ∀ i : Fin 16, w i.succ ≤ w i.castSucc := fun i ↦ by
    fin_cases i <;> norm_num [w]
  have hw_anti : Antitone w := fun a b hab ↦ by
    have hnat : ∀ m : ℕ, ∀ j : Fin 17, (hj : j.val + m < 17) → w ⟨j.val + m, hj⟩ ≤ w j := by
      intro m
      induction m with
      | zero => intro j _; simp
      | succ m ih =>
        intro j hj
        have hlt : j.val + m < 16 := by omega
        exact (hw_step ⟨j.val + m, hlt⟩).trans (ih j (by omega))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
    have hj : a.val + m < 17 := by omega
    have hb : b = ⟨a.val + m, hj⟩ := Fin.ext hm
    rw [hb]; exact hnat m a hj
  have hw_last : w ⟨2 ^ 4, Nat.lt_succ_self (2 ^ 4)⟩ = 0 := by norm_num [w]
  have hw_nn : ∀ k : Fin 17, 0 ≤ w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hx₂_perm : IsPermAssignMatrix x₂ :=
    isPermAssignMatrix_permAssignMatrix (Equiv.swap (0 : Fin 2) 1)
  have hx₂_bin : ∀ i j : Fin 2, Optimization.IsBinary (x₂ i j) :=
    (isPermAssignMatrix_iff.mp hx₂_perm).1
  have hmcc1 : (1 : ℝ) = x₂ 0 1 * x₂ 1 0 ↔
      (1 : ℝ) ≤ x₂ 0 1 ∧ (1 : ℝ) ≤ x₂ 1 0 ∧ x₂ 0 1 + x₂ 1 0 - 1 ≤ 1 :=
    eq_mul_iff_mccormick_of_isBinary (hx₂_bin 0 1) (hx₂_bin 1 0) Optimization.isBinary_one
  have hmcc0 : (0 : ℝ) = x₂ 0 0 * x₂ 1 0 ↔
      (0 : ℝ) ≤ x₂ 0 0 ∧ (0 : ℝ) ≤ x₂ 1 0 ∧ x₂ 0 0 + x₂ 1 0 - 1 ≤ 0 :=
    eq_mul_iff_mccormick_of_isBinary (hx₂_bin 0 0) (hx₂_bin 1 0) Optimization.isBinary_zero
  let idxList : Fin (2 ^ 4) → Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
    ![ (0, 1, 1, 1), (1, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0),
       (1, 0, 0, 1), (1, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0),
       (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1),
       (1, 1, 0, 0), (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 1, 1) ]
  let invIdx : Fin 2 × Fin 2 × Fin 2 × Fin 2 → Fin (2 ^ 4)
    | (0, 1, 1, 1) => 0
    | (1, 0, 1, 1) => 1
    | (0, 1, 0, 1) => 2
    | (0, 1, 1, 0) => 3
    | (1, 0, 0, 1) => 4
    | (1, 0, 1, 0) => 5
    | (0, 1, 0, 0) => 6
    | (1, 0, 0, 0) => 7
    | (0, 0, 0, 0) => 8
    | (0, 0, 0, 1) => 9
    | (0, 0, 1, 0) => 10
    | (0, 0, 1, 1) => 11
    | (1, 1, 0, 0) => 12
    | (1, 1, 0, 1) => 13
    | (1, 1, 1, 0) => 14
    | (1, 1, 1, 1) => 15
  let e : Fin (2 ^ 4) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
    { toFun := idxList
      invFun := invIdx
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨i, j, r, s⟩ ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;> rfl }
  have hw_eq : ∀ i : Fin (2 ^ 4),
      w i.castSucc = Δc (e i).1 (e i).2.1 * d (e i).2.2.1 (e i).2.2.2 := fun i ↦ by
    fin_cases i <;> norm_num [e, idxList, w, Δc, d]
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hσ2_cases : ∀ σ : Equiv.Perm (Fin 2),
      (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := fun σ ↦ by
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1 <;> simp_all
  have hsub_eval : ∀ (σ : Equiv.Perm (Fin 2)) (k : Fin (2 ^ 4 + 1)),
      qapLeeKwonSubObj cBar d e w k (permAssignMatrix σ) =
        (∑ i : Fin 2, ∑ j : Fin 2, cBar i j * d (σ i) (σ j)) + 2 * max 0 (6 - w k) := by
    intro σ k
    rw [qapLeeKwonSubObj_apply, sum4_permAssignMatrix_add_eq cBar d σ]
    refine congrArg (_ + ·) ?_
    have hsum_e : (∑ i : Fin (2 ^ 4),
        max 0 (w i.castSucc - w k) *
          (permAssignMatrix σ (e i).1 (e i).2.2.1 *
            permAssignMatrix σ (e i).2.1 (e i).2.2.2)) =
        ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
          max 0 (Δc i j * d r s - w k) *
            permAssignMatrix σ i r * permAssignMatrix σ j s := by
      have h1 : (∑ i : Fin (2 ^ 4),
          max 0 (w i.castSucc - w k) *
            (permAssignMatrix σ (e i).1 (e i).2.2.1 *
              permAssignMatrix σ (e i).2.1 (e i).2.2.2)) =
          ∑ t : Fin 2 × Fin 2 × Fin 2 × Fin 2,
            max 0 (Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2 - w k) *
              (permAssignMatrix σ t.1 t.2.2.1 * permAssignMatrix σ t.2.1 t.2.2.2) :=
        Fintype.sum_equiv e _ _ fun i ↦ by rw [hw_eq i]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum_e, sum4_permAssignMatrix_max_eq Δc d (w k) σ]
    have h0 : max 0 (-w k) = 0 := max_eq_left (neg_nonpos.mpr (hw_nn k))
    rcases hσ2_cases σ with ⟨hσ0, hσ1⟩ | ⟨hσ0, hσ1⟩ <;>
      (simp only [Fin.sum_univ_two, hσ0, hσ1]; norm_num [Δc, d, h0]; ring)
  have hsub_x₂ : ∀ k : Fin (2 ^ 4 + 1),
      qapLeeKwonSubObj cBar d e w k x₂ = 8 + 2 * max 0 (6 - w k) := fun k ↦ by
    rw [show x₂ = permAssignMatrix (Equiv.swap (0 : Fin 2) 1) from rfl, hsub_eval]
    simp [Fin.sum_univ_two, cBar, d]; norm_num
  have hxStar : ∀ k ∈ Optimization.leeKwonIndices (2 ^ 4) 1 ∪
      Optimization.leeKwonIndices (2 ^ 4) 2,
      IsPermAssignMatrix (xStar k) ∧
        IsMinOn (qapLeeKwonSubObj cBar d e w k)
          {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x} (xStar k) := by
    intro k _
    refine ⟨hx₂_perm, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff_exists_permAssignMatrix] at hx
    obtain ⟨σ, rfl⟩ := hx
    rw [show xStar k = x₂ from rfl, hsub_x₂ k, hsub_eval σ k]
    rcases hσ2_cases σ with ⟨hσ0, hσ1⟩ | ⟨hσ0, hσ1⟩ <;>
      (simp only [Fin.sum_univ_two, hσ0, hσ1]; norm_num [cBar, d])
  have hlk1 : gammaObj 1 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 1,
      Optimization.leeKwonSubproblem (2 ^ 4)
        {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x}
        (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
          cBar i j * d r s * x i r * x j s)
        w (fun x i ↦ x (e i).1 (e i).2.2.1 * x (e i).2.1 (e i).2.2.2) 1 k :=
    gammaCounterpart_qap_eq_leeKwon cBar hΔc_nn hd_nn e hw_anti hw_last hw_eq 1
  have hreuse1 : gammaObj 1 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 1,
      (((1 : ℝ) * w k + qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal) := by
    simpa [gammaObj] using qapLeeKwon_multiGamma_reuse cBar hΔc_nn hd_nn e hw_anti hw_last hw_eq
      xStar hxStar (by norm_num : 1 ≤ 1)
  have hreuse2 : gammaObj 2 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 2,
      (((2 : ℝ) * w k + qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal) := by
    simpa [gammaObj] using qapLeeKwon_multiGamma_reuse cBar hΔc_nn hd_nn e hw_anti hw_last hw_eq
      xStar hxStar (by norm_num : 1 ≤ 2)
  have hreuse3 : gammaObj 3 = ⨅ k ∈ Optimization.leeKwonIndices (2 ^ 4) 3,
      (((3 : ℝ) * w k + qapLeeKwonSubObj cBar d e w k (xStar k) : ℝ) : EReal) := by
    simpa [gammaObj] using qapLeeKwon_multiGamma_reuse cBar hΔc_nn hd_nn e hw_anti hw_last hw_eq
      xStar hxStar (by norm_num : 1 ≤ 3)
  have hval1 : gammaObj 1 = 14 := by
    rw [hreuse1]
    have h14 : (14 : EReal) = ((14 : ℝ) : EReal) := rfl
    refine le_antisymm ?_ (le_iInf₂ fun k _ ↦ ?_)
    · have hk3 : (3 : Fin (2 ^ 4 + 1)) ∈ Optimization.leeKwonIndices (2 ^ 4) 1 := by
        simp [Optimization.mem_leeKwonIndices_iff]
      refine (iInf₂_le (3 : Fin (2 ^ 4 + 1)) hk3).trans ?_
      rw [hsub_x₂, h14, EReal.coe_le_coe_iff]
      norm_num [w]
    · rw [hsub_x₂, h14, EReal.coe_le_coe_iff]
      linarith [le_max_right 0 (6 - w k), le_max_left 0 (6 - w k)]
  have hval2 : gammaObj 2 = 20 := by
    rw [hreuse2]
    have h20 : (20 : EReal) = ((20 : ℝ) : EReal) := rfl
    refine le_antisymm ?_ (le_iInf₂ fun k _ ↦ ?_)
    · have hk2 : (2 : Fin (2 ^ 4 + 1)) ∈ Optimization.leeKwonIndices (2 ^ 4) 2 := by
        simp [Optimization.mem_leeKwonIndices_iff]
      refine (iInf₂_le (2 : Fin (2 ^ 4 + 1)) hk2).trans ?_
      rw [hsub_x₂, h20, EReal.coe_le_coe_iff]
      norm_num [w]
    · rw [hsub_x₂, h20, EReal.coe_le_coe_iff]
      linarith [le_max_right 0 (6 - w k)]
  have hval3 : gammaObj 3 = 20 := by
    rw [hreuse3]
    have h20 : (20 : EReal) = ((20 : ℝ) : EReal) := rfl
    refine le_antisymm ?_ (le_iInf₂ fun k _ ↦ ?_)
    · have hk9 : (9 : Fin (2 ^ 4 + 1)) ∈ Optimization.leeKwonIndices (2 ^ 4) 3 := by
        simp [Optimization.mem_leeKwonIndices_iff]
      refine (iInf₂_le (9 : Fin (2 ^ 4 + 1)) hk9).trans ?_
      rw [hsub_x₂, h20, EReal.coe_le_coe_iff]
      norm_num [w]
    · rw [hsub_x₂, h20, EReal.coe_le_coe_iff]
      linarith [hw_nn k, le_max_right 0 (6 - w k)]
  refine ⟨hΔc_symm, hd_symm, hΔc_nn, hd_nn, hΔc_diag, hd_diag, ⟨hnom_x₂, hnom_x₁⟩,
    hsymm_eq, hsymm_eq.trans hval1, hw_anti, hw_last, hmcc1, hmcc0,
    ⟨e, hw_eq, hlk1, hxStar, hreuse1, hreuse2, hreuse3, hval1, hval2, hval3⟩⟩

end QAPSymmetryAndOracle

end Papers.arxiv_2304_01688

