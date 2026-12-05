module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Damaris Zurell, Karoline
   Wiesner, "Evaluating The Impact Of Species Specialisation On Ecological Network Robustness
   Using Analytic Methods", arXiv:2306.15428 (v1), https://arxiv.org/abs/2306.15428. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15428.Defs
public import Papers.arxiv_2306_15428.RandomExtinction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Variance Optimality, Degree-Equivalence Invariance, and Figure 3 Networks

Formalization of the global minimum-variance / maximum-robustness optimality theorem,
secondary-degree-equivalence invariance (nestedness irrelevance), and the four Figure 3 example
networks from Section 3 (`main.tex:125, 153-171`, `rob_var.png`) of C. Jones, D. Zurell, and
K. Wiesner, *Evaluating The Impact Of Species Specialisation On Ecological Network Robustness
Using Analytic Methods*, `arXiv:2306.15428v1`.

## Main declarations

- `avgExtinctProb_eq_of_secDeg_equiv`, `avgSurviveProb_eq_of_secDeg_equiv`,
  `secDegMean_eq_of_secDeg_equiv`, `secDegVariance_eq_of_secDeg_equiv`,
  `robustness_eq_of_secDeg_equiv`: invariance of extinction/survival curves, robustness metrics,
  and secondary degree variance under secondary-degree-preserving bijections.
- `exists_almostUniform_max_robustness`: constructive well-founded rewiring termination
  producing an almost-uniform network (`secDeg G' b₁ ≤ secDeg G' b₂ + 1`) with non-increased
  variance and non-decreased robustness.
- `almostUniform_minimizes_secDegVariance_and_maximizes_robustness` and
  `regular_minimizes_secDegVariance_and_maximizes_robustness`: global optimality of any
  almost-uniform (and, when divisible, regular) network among all networks of equal total
  interaction count `E`.
- `fig3NetI`, `fig3NetII`, `fig3NetIII`, `fig3NetIV`: the four networks of Figure 3 (`rob_var.png`),
  proving distinct primary degree distributions for `(ii)` and `(iii)` alongside identical
  `secDegVariance = 6 / 5` and `robustnessMean = 47 / 75`, and the strict variance/robustness
  chains across `(i)`, `(ii)`, and `(iv)`.

## Source correspondence

From `main.tex` (`arXiv:2306.15428v1`):

- Section 3 (`main.tex:125, 153-155`): `exists_almostUniform_max_robustness`,
  `almostUniform_minimizes_secDegVariance_and_maximizes_robustness`,
  `regular_minimizes_secDegVariance_and_maximizes_robustness`,
  `robustness_eq_of_secDeg_equiv`.
- Figure 3 (`main.tex:157-170`, `rob_var.png`): `fig3NetI`--`fig3NetIV` and their variance,
  robustness, and primary-degree comparisons.
-/

public section

namespace Papers.arxiv_2306_15428

open Finset

section SecDegEquiv

variable {α β₁ β₂ : Type*} [Fintype α] [Fintype β₁] [Fintype β₂]
  (G₁ : BipartiteGraph α β₁) (G₂ : BipartiteGraph α β₂)
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- A secondary-degree-preserving bijection `e : β₁ ≃ β₂` preserves mean secondary degree. -/
theorem secDegMean_eq_of_secDeg_equiv (e : β₁ ≃ β₂)
    (he : ∀ b : β₁, secDeg G₂ (e b) = secDeg G₁ b) :
    secDegMean G₁ = secDegMean G₂ := by
  rw [secDegMean_def, secDegMean_def, ProbabilityTheory.sampleMean_apply,
    ProbabilityTheory.sampleMean_apply, Fintype.card_congr e]
  rw [← Equiv.sum_comp e (fun b ↦ (secDeg G₂ b : ℝ))]
  simp [he]

/-- A secondary-degree-preserving bijection `e : β₁ ≃ β₂` preserves secondary degree variance. -/
theorem secDegVariance_eq_of_secDeg_equiv (e : β₁ ≃ β₂)
    (he : ∀ b : β₁, secDeg G₂ (e b) = secDeg G₁ b) :
    secDegVariance G₁ = secDegVariance G₂ := by
  have hm :
      ProbabilityTheory.sampleMean (fun b ↦ (secDeg G₁ b : ℝ)) =
        ProbabilityTheory.sampleMean (fun b ↦ (secDeg G₂ b : ℝ)) := by
    simpa [secDegMean_def] using secDegMean_eq_of_secDeg_equiv G₁ G₂ e he
  rw [secDegVariance_def, secDegVariance_def, ProbabilityTheory.sampleVariance_def,
    ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
    ProbabilityTheory.sampleCentralMoment_def, hm, Fintype.card_congr e]
  rw [← Equiv.sum_comp e (fun b ↦
    ((secDeg G₂ b : ℝ) - ProbabilityTheory.sampleMean (fun b' ↦ (secDeg G₂ b' : ℝ))) ^ 2)]
  simp [he]

/-- A secondary-degree-preserving bijection `e : β₁ ≃ β₂` preserves `degDist`. -/
theorem degDist_eq_of_secDeg_equiv (e : β₁ ≃ β₂)
    (he : ∀ b : β₁, secDeg G₂ (e b) = secDeg G₁ b) (k : ℕ) :
    degDist G₁ k = degDist G₂ k := by
  rw [degDist_def, degDist_def, Fintype.card_congr e]
  congr 1
  norm_cast
  refine Finset.card_bij (fun b _ ↦ e b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [he b, hb]
  · intro b₁ _ b₂ _ hEq
    exact e.injective hEq
  · intro b₂ hb₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₂
    refine ⟨e.symm b₂, ?_, e.apply_symm_apply b₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := he (e.symm b₂)
    rw [e.apply_symm_apply] at this
    exact this.symm.trans hb₂

section ExtinctionEquiv

variable [DecidableEq α]

omit [Fintype β₁] [Fintype β₂] in
private lemma extinctProb_fullLoss_eq_of_secDeg_eq (e : β₁ ≃ β₂)
    (he : ∀ b : β₁, secDeg G₂ (e b) = secDeg G₁ b) (φ : ℕ) (b : β₁) :
    extinctProb G₂ (secDeg G₂) φ (e b) = extinctProb G₁ (secDeg G₁) φ b := by
  rw [extinctProb_fullLoss_eq, extinctProb_fullLoss_eq, he b]

/-- A secondary-degree-preserving bijection `e : β₁ ≃ β₂` preserves average secondary extinction
probability for all `φ`. -/
theorem avgExtinctProb_eq_of_secDeg_equiv (e : β₁ ≃ β₂)
    (he : ∀ b : β₁, secDeg G₂ (e b) = secDeg G₁ b) (φ : ℕ) :
    avgExtinctProb G₁ (secDeg G₁) φ = avgExtinctProb G₂ (secDeg G₂) φ := by
  rw [avgExtinctProb_def, avgExtinctProb_def, Fintype.card_congr e]
  rw [← Equiv.sum_comp e (fun b ↦ extinctProb G₂ (secDeg G₂) φ b)]
  simp [extinctProb_fullLoss_eq_of_secDeg_eq G₁ G₂ e he]

/-- A secondary-degree-preserving bijection `e : β₁ ≃ β₂` preserves average secondary survival
probability for all `φ`. -/
theorem avgSurviveProb_eq_of_secDeg_equiv (e : β₁ ≃ β₂)
    (he : ∀ b : β₁, secDeg G₂ (e b) = secDeg G₁ b) (φ : ℕ) :
    avgSurviveProb G₁ (secDeg G₁) φ = avgSurviveProb G₂ (secDeg G₂) φ := by
  rw [avgSurviveProb_def, avgSurviveProb_def, Fintype.card_congr e]
  rw [← Equiv.sum_comp e (fun b ↦ 1 - extinctProb G₂ (secDeg G₂) φ b)]
  simp [extinctProb_fullLoss_eq_of_secDeg_eq G₁ G₂ e he]

/-- Under full neighbor-loss extinction, any secondary-degree-preserving bijection between two
networks with the same primary species type preserves extinction probabilities, all three
robustness metrics (`robustnessMean`, `robustnessPaper`, `robustnessTrap`), and secondary degree
variance (`main.tex:155, 170`). -/
theorem robustness_eq_of_secDeg_equiv (e : β₁ ≃ β₂)
    (he : ∀ b : β₁, secDeg G₂ (e b) = secDeg G₁ b) :
    (∀ φ : ℕ, avgExtinctProb G₁ (secDeg G₁) φ = avgExtinctProb G₂ (secDeg G₂) φ) ∧
      robustnessMean G₁ (secDeg G₁) = robustnessMean G₂ (secDeg G₂) ∧
      robustnessPaper G₁ (secDeg G₁) = robustnessPaper G₂ (secDeg G₂) ∧
      robustnessTrap G₁ (secDeg G₁) = robustnessTrap G₂ (secDeg G₂) ∧
      secDegVariance G₁ = secDegVariance G₂ := by
  have hsurv : ∀ φ, avgSurviveProb G₁ (secDeg G₁) φ = avgSurviveProb G₂ (secDeg G₂) φ :=
    avgSurviveProb_eq_of_secDeg_equiv G₁ G₂ e he
  refine ⟨avgExtinctProb_eq_of_secDeg_equiv G₁ G₂ e he, ?_, ?_, ?_,
    secDegVariance_eq_of_secDeg_equiv G₁ G₂ e he⟩
  · rw [robustnessMean_def, robustnessMean_def, robustnessMeanOfCurve_def,
      robustnessMeanOfCurve_def]
    congr 1
    exact Finset.sum_congr rfl fun φ _ ↦ hsurv φ
  · rw [robustnessPaper_def, robustnessPaper_def, robustnessPaperOfCurve_def,
      robustnessPaperOfCurve_def]
    congr 1
    exact Finset.sum_congr rfl fun φ _ ↦ hsurv φ
  · rw [robustnessTrap_def, robustnessTrap_def, robustnessTrapOfCurve_def,
      robustnessTrapOfCurve_def]
    rw [hsurv 0, hsurv (Fintype.card α)]
    congr 2
    exact Finset.sum_congr rfl fun φ _ ↦ hsurv φ

end ExtinctionEquiv

end SecDegEquiv

section GlobalOptimality

private lemma sum_univ_two_split_nat {β : Type*} [Fintype β] [DecidableEq β]
    {a₁ a₂ : β} (hne : a₁ ≠ a₂) (f : β → ℕ) :
    ∑ b : β, f b = f a₁ + f a₂ + ∑ b ∈ (Finset.univ.erase a₁).erase a₂, f b := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₁)]
  have ha₂ : a₂ ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase a₁) f ha₂, add_assoc]

private lemma sum_secDeg_sq_rewireEdge_lt {α β : Type*} [Fintype α] [Fintype β]
    (G : BipartiteGraph α β) [DecidableRel G.Adj] {p : α} {a₁ a₂ : β}
    [DecidableRel (rewireEdge G p a₁ a₂).Adj]
    (hadd : ¬G.Adj p a₁) (hsub : G.Adj p a₂) (hk : secDeg G a₁ + 1 < secDeg G a₂) :
    ∑ b : β, (secDeg (rewireEdge G p a₁ a₂) b) ^ 2 < ∑ b : β, (secDeg G b) ^ 2 := by
  classical
  have hne : a₁ ≠ a₂ := fun h ↦ hadd (h ▸ hsub)
  rw [sum_univ_two_split_nat hne, sum_univ_two_split_nat hne]
  rw [secDeg_rewireEdge_add G hadd, secDeg_rewireEdge_sub G hadd hsub]
  have hrest :
      ∑ b ∈ (Finset.univ.erase a₁).erase a₂, (secDeg (rewireEdge G p a₁ a₂) b) ^ 2 =
        ∑ b ∈ (Finset.univ.erase a₁).erase a₂, (secDeg G b) ^ 2 := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb₂ : b ≠ a₂ := (Finset.mem_erase.mp hb).1
    have hb₁ : b ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    rw [secDeg_rewireEdge_ne G hb₁ hb₂]
  rw [hrest]
  have hk₂pos : 1 ≤ secDeg G a₂ := by omega
  set m := secDeg G a₂ - 1
  have hm : secDeg G a₂ = m + 1 := (Nat.sub_add_cancel hk₂pos).symm
  rw [hm]
  have hkm : secDeg G a₁ < m := by omega
  simp only [sq]
  nlinarith

private lemma exists_almostUniform_of_sum_sq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] :
    ∀ M : ℕ, ∀ (G : BipartiteGraph α β) [DecidableRel G.Adj],
      ∑ b : β, (secDeg G b) ^ 2 = M →
      ∃ (G' : BipartiteGraph α β) (inst : DecidableRel G'.Adj),
        let _ := inst
        totalEdges G' = totalEdges G ∧
        (∀ b₁ b₂ : β, secDeg G' b₁ ≤ secDeg G' b₂ + 1) ∧
        secDegVariance G' ≤ secDegVariance G ∧
        robustnessMean G (secDeg G) ≤ robustnessMean G' (secDeg G') ∧
        robustnessPaper G (secDeg G) ≤ robustnessPaper G' (secDeg G') ∧
        robustnessTrap G (secDeg G) ≤ robustnessTrap G' (secDeg G') := by
  classical
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro G instG hM
    by_cases hunif : ∀ b₁ b₂ : β, secDeg G b₁ ≤ secDeg G b₂ + 1
    · exact ⟨G, instG, rfl, hunif, le_rfl, le_rfl, le_rfl, le_rfl⟩
    · push Not at hunif
      rcases hunif with ⟨a₂, a₁, hk⟩
      obtain ⟨p, hsub, hadd⟩ := exists_rewire_witness G hk
      let G₁ := rewireEdge G p a₁ a₂
      have hlt : ∑ b : β, (secDeg G₁ b) ^ 2 < M :=
        hM ▸ sum_secDeg_sq_rewireEdge_lt G hadd hsub hk
      obtain ⟨G', inst', hE', hunif', hvar', hmean', hpaper', htrap'⟩ :=
        ih (∑ b : β, (secDeg G₁ b) ^ 2) hlt G₁ rfl
      refine ⟨G', inst', ?_, hunif', ?_, ?_, ?_, ?_⟩
      · exact hE'.trans (totalEdges_rewireEdge G hadd hsub)
      · exact hvar'.trans (secDegVariance_rewireEdge_lt G hadd hsub hk).le
      · exact (robustnessMean_le_rewireEdge G hadd hsub hk).trans hmean'
      · exact (robustnessPaper_le_rewireEdge G hadd hsub hk).trans hpaper'
      · exact (robustnessTrap_le_rewireEdge G hadd hsub hk).trans htrap'

/-- Repeatedly rewiring edges from higher-degree to lower-degree secondary species terminates
at an almost-uniform network (`∀ b₁ b₂, secDeg G' b₁ ≤ secDeg G' b₂ + 1`) with the same total
number of edges, lower or equal secondary degree variance, and greater or equal robustness
(`main.tex:125, 153-155`). -/
theorem exists_almostUniform_max_robustness {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (G : BipartiteGraph α β) [DecidableRel G.Adj] :
    ∃ (G' : BipartiteGraph α β) (inst : DecidableRel G'.Adj),
      let _ := inst
      totalEdges G' = totalEdges G ∧
      (∀ b₁ b₂ : β, secDeg G' b₁ ≤ secDeg G' b₂ + 1) ∧
      secDegVariance G' ≤ secDegVariance G ∧
      robustnessMean G (secDeg G) ≤ robustnessMean G' (secDeg G') ∧
      robustnessPaper G (secDeg G) ≤ robustnessPaper G' (secDeg G') ∧
      robustnessTrap G (secDeg G) ≤ robustnessTrap G' (secDeg G') :=
  exists_almostUniform_of_sum_sq (∑ b : β, (secDeg G b) ^ 2) G rfl

private lemma almostUniform_mem_quot_or_succ {β : Type*} [Fintype β] [Nonempty β]
    (f : β → ℕ) (hf : ∀ b₁ b₂ : β, f b₁ ≤ f b₂ + 1) (b : β) :
    f b = (∑ x : β, f x) / Fintype.card β ∨
      f b = (∑ x : β, f x) / Fintype.card β + 1 := by
  set E := ∑ x : β, f x
  set N := Fintype.card β
  set q := E / N
  have hNpos : 0 < N := Fintype.card_pos
  have hq_le : ∀ x : β, q ≤ f x := by
    intro x₀
    by_contra hlt
    have hx₀ : f x₀ + 1 ≤ q := by omega
    have hle : ∀ x : β, f x ≤ q := fun x ↦ (hf x x₀).trans hx₀
    have hsum_lt : ∑ x : β, f x < ∑ _x : β, q :=
      Finset.sum_lt_sum (fun x _ ↦ hle x) ⟨x₀, Finset.mem_univ x₀, by omega⟩
    have hconst : ∑ _x : β, q = N * q := by simp [N]
    have hmul : N * q ≤ E := Nat.mul_div_le E N
    omega
  have hle_succ : ∀ x : β, f x ≤ q + 1 := by
    intro x₀
    by_contra hgt
    have hx₀ : q + 2 ≤ f x₀ := by omega
    have hge : ∀ x : β, q + 1 ≤ f x := fun x ↦ by have := hf x₀ x; omega
    have hsum_lt : ∑ _x : β, (q + 1) < ∑ x : β, f x :=
      Finset.sum_lt_sum (fun x _ ↦ hge x) ⟨x₀, Finset.mem_univ x₀, by omega⟩
    have hconst : ∑ _x : β, (q + 1) = N * q + N := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, N]
      ring
    have hmod : E % N < N := Nat.mod_lt E hNpos
    have hdiv : N * q + E % N = E := Nat.div_add_mod E N
    omega
  have h1 := hq_le b
  have h2 := hle_succ b
  omega

private lemma almostUniform_card_succ_eq_mod {β : Type*} [Fintype β]
    [Nonempty β] (f : β → ℕ) (hf : ∀ b₁ b₂ : β, f b₁ ≤ f b₂ + 1) :
    (Finset.univ.filter fun b : β ↦ f b = (∑ x : β, f x) / Fintype.card β + 1).card =
      (∑ x : β, f x) % Fintype.card β := by
  classical
  set E := ∑ x : β, f x
  set N := Fintype.card β
  set q := E / N
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset β) (fun b ↦ f b = q + 1) f
  have hS :
      ∑ b ∈ Finset.univ.filter (fun b : β ↦ f b = q + 1), f b =
        (Finset.univ.filter (fun b : β ↦ f b = q + 1)).card * (q + 1) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    exact (Finset.mem_filter.mp hb).2
  have hSc :
      ∑ b ∈ Finset.univ.filter (fun b : β ↦ ¬(f b = q + 1)), f b =
        (Finset.univ.filter (fun b : β ↦ ¬(f b = q + 1))).card * q := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hne : f b ≠ q + 1 := (Finset.mem_filter.mp hb).2
    rcases almostUniform_mem_quot_or_succ f hf b with h | h
    · exact h
    · exact absurd h hne
  have hcard :
      (Finset.univ.filter (fun b : β ↦ f b = q + 1)).card +
        (Finset.univ.filter (fun b : β ↦ ¬(f b = q + 1))).card = N := by
    simpa [N] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun b : β ↦ f b = q + 1)
  have hE : N * q + (Finset.univ.filter (fun b : β ↦ f b = q + 1)).card = E := by
    have hE' : E = ∑ b ∈ Finset.univ.filter (fun b : β ↦ f b = q + 1), f b +
        ∑ b ∈ Finset.univ.filter (fun b : β ↦ ¬(f b = q + 1)), f b := hsplit.symm
    rw [hS, hSc] at hE'
    have hcard_mul :
        (Finset.univ.filter (fun b : β ↦ f b = q + 1)).card * q +
          (Finset.univ.filter (fun b : β ↦ ¬(f b = q + 1))).card * q = N * q := by
      rw [← add_mul, hcard]
    nlinarith
  have hdiv : N * q + E % N = E := Nat.div_add_mod E N
  have hres : (Finset.univ.filter (fun b : β ↦ f b = q + 1)).card = E % N := by omega
  simpa [E, N, q] using hres

private lemma exists_equiv_of_almostUniform_sum_eq {β : Type*} [Fintype β]
    (f g : β → ℕ) (hsum : ∑ b : β, f b = ∑ b : β, g b)
    (hf : ∀ b₁ b₂ : β, f b₁ ≤ f b₂ + 1) (hg : ∀ b₁ b₂ : β, g b₁ ≤ g b₂ + 1) :
    ∃ e : β ≃ β, ∀ b : β, g (e b) = f b := by
  classical
  by_cases hne : Nonempty β
  · set E := ∑ b : β, f b
    set q := E / Fintype.card β
    let Sf : Set β := {b : β | f b = q + 1}
    let Sg : Set β := {b : β | g b = q + 1}
    have hcard_pos : Fintype.card Sf = Fintype.card Sg := by
      have hfcard := almostUniform_card_succ_eq_mod f hf
      have hgcard := almostUniform_card_succ_eq_mod g hg
      have h1 : Fintype.card Sf = (Finset.univ.filter fun b : β ↦ f b = q + 1).card := by
        rw [Fintype.card_ofFinset (Finset.univ.filter fun b : β ↦ f b = q + 1) (by simp [Sf])]
      have h2 : Fintype.card Sg = (Finset.univ.filter fun b : β ↦ g b = q + 1).card := by
        rw [Fintype.card_ofFinset (Finset.univ.filter fun b : β ↦ g b = q + 1) (by simp [Sg])]
      rw [h1, h2]
      dsimp only [q, E] at hfcard hgcard ⊢
      rw [← hsum] at hgcard
      exact hfcard.trans hgcard.symm
    have hcard_compl : Fintype.card (Sfᶜ : Set β) = Fintype.card (Sgᶜ : Set β) := by
      have h1 := Fintype.card_compl_set Sf
      have h2 := Fintype.card_compl_set Sg
      omega
    let e₁ : Sf ≃ Sg := Fintype.equivOfCardEq hcard_pos
    let e₂ : (Sfᶜ : Set β) ≃ (Sgᶜ : Set β) := Fintype.equivOfCardEq hcard_compl
    let e : β ≃ β :=
      (Equiv.Set.sumCompl Sf).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl Sg))
    refine ⟨e, fun b ↦ ?_⟩
    by_cases hb : b ∈ Sf
    · have heval : e b = (e₁ ⟨b, hb⟩).1 := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hb]
      have hmem : e b ∈ Sg := by
        rw [heval]
        exact (e₁ ⟨b, hb⟩).2
      have hfb : f b = q + 1 := hb
      have hgb : g (e b) = q + 1 := hmem
      exact hgb.trans hfb.symm
    · have heval : e b = (e₂ ⟨b, hb⟩).1 := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hb]
      have hmem : e b ∈ (Sgᶜ : Set β) := by
        rw [heval]
        exact (e₂ ⟨b, hb⟩).2
      have hfb : f b = q := by
        rcases almostUniform_mem_quot_or_succ f hf b with h | h
        · exact h
        · exact absurd h hb
      have hgb : g (e b) = q := by
        have hsum' : E = ∑ x : β, g x := hsum
        rcases almostUniform_mem_quot_or_succ g hg (e b) with h | h
        · simpa [q, E, ← hsum'] using h
        · exact absurd (by simpa [Sg, q, E, ← hsum'] using h) hmem
      exact hgb.trans hfb.symm
  · rw [not_nonempty_iff] at hne
    exact ⟨Equiv.refl β, fun b ↦ isEmptyElim b⟩

/-- Global minimum-variance and maximum-robustness optimality: any almost-uniform network `G'`
(`∀ b₁ b₂, secDeg G' b₁ ≤ secDeg G' b₂ + 1`) with the same number of edges as `G` achieves
minimum secondary degree variance and maximum `robustnessMean`, `robustnessPaper`, and
`robustnessTrap` among all networks of that size (`main.tex:125, 155`). -/
theorem almostUniform_minimizes_secDegVariance_and_maximizes_robustness
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (G G' : BipartiteGraph α β) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hE : totalEdges G' = totalEdges G)
    (hunif : ∀ b₁ b₂ : β, secDeg G' b₁ ≤ secDeg G' b₂ + 1) :
    secDegVariance G' ≤ secDegVariance G ∧
      robustnessMean G (secDeg G) ≤ robustnessMean G' (secDeg G') ∧
      robustnessPaper G (secDeg G) ≤ robustnessPaper G' (secDeg G') ∧
      robustnessTrap G (secDeg G) ≤ robustnessTrap G' (secDeg G') := by
  obtain ⟨G₀, inst₀, hE₀, hunif₀, hvar₀, hmean₀, hpaper₀, htrap₀⟩ :=
    exists_almostUniform_max_robustness G
  have hsum : ∑ b : β, secDeg G₀ b = ∑ b : β, secDeg G' b := by
    rw [sum_secDeg_eq_totalEdges, sum_secDeg_eq_totalEdges, hE₀, hE]
  obtain ⟨e, he⟩ := exists_equiv_of_almostUniform_sum_eq (secDeg G₀) (secDeg G') hsum hunif₀ hunif
  obtain ⟨_, hmeanEq, hpaperEq, htrapEq, hvarEq⟩ :=
    robustness_eq_of_secDeg_equiv G₀ G' e he
  exact ⟨hvarEq ▸ hvar₀, hmeanEq ▸ hmean₀, hpaperEq ▸ hpaper₀, htrapEq ▸ htrap₀⟩

/-- When `Fintype.card β ∣ totalEdges G'`, any almost-uniform network `G'` is regular with
`secDeg G' b = totalEdges G' / Fintype.card β` and `secDegVariance G' = 0`. -/
theorem regular_of_almostUniform_dvd {α β : Type*} [Fintype α] [Fintype β]
    (G' : BipartiteGraph α β) [DecidableRel G'.Adj]
    (hdiv : Fintype.card β ∣ totalEdges G')
    (hunif : ∀ b₁ b₂ : β, secDeg G' b₁ ≤ secDeg G' b₂ + 1) :
    (∀ b : β, secDeg G' b = totalEdges G' / Fintype.card β) ∧ secDegVariance G' = 0 := by
  classical
  by_cases hne : Nonempty β
  · have hsum : ∑ b : β, secDeg G' b = totalEdges G' := sum_secDeg_eq_totalEdges G'
    have hmod : (∑ b : β, secDeg G' b) % Fintype.card β = 0 := by
      rw [hsum]
      exact Nat.dvd_iff_mod_eq_zero.mp hdiv
    have hcard0 := almostUniform_card_succ_eq_mod (secDeg G') hunif
    rw [hmod, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    have hreg : ∀ b : β, secDeg G' b = totalEdges G' / Fintype.card β := by
      intro b
      rcases almostUniform_mem_quot_or_succ (secDeg G') hunif b with h | h
      · simpa [hsum] using h
      · exact absurd h (hcard0 (Finset.mem_univ b))
    refine ⟨hreg, ?_⟩
    rw [secDegVariance_eq_secondMoment_sub_sq, secDegMean_eq_totalEdges_div]
    have hN : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcast : ∀ b : β, (secDeg G' b : ℝ) = (totalEdges G' : ℝ) / (Fintype.card β : ℝ) := by
      intro b
      rw [hreg b]
      have hmul : (totalEdges G' / Fintype.card β) * Fintype.card β = totalEdges G' :=
        Nat.div_mul_cancel hdiv
      have hmulR : ((totalEdges G' / Fintype.card β : ℕ) : ℝ) * (Fintype.card β : ℝ) =
          (totalEdges G' : ℝ) := by
        exact_mod_cast hmul
      exact eq_div_of_mul_eq hN hmulR
    simp_rw [hcast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · rw [not_nonempty_iff] at hne
    refine ⟨fun b ↦ isEmptyElim b, ?_⟩
    rw [secDegVariance_def, ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_def]
    simp [Fintype.card_eq_zero]

/-- Regular specialization of `almostUniform_minimizes_secDegVariance_and_maximizes_robustness`:
when `Fintype.card β ∣ totalEdges G`, any regular network `G'` with `totalEdges G' = totalEdges G`
has `secDegVariance G' = 0` and maximizes all three robustness metrics (`main.tex:125, 155`). -/
theorem regular_minimizes_secDegVariance_and_maximizes_robustness
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (G G' : BipartiteGraph α β) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hE : totalEdges G' = totalEdges G)
    (hreg : ∀ b : β, secDeg G' b = totalEdges G / Fintype.card β) :
    secDegVariance G' ≤ secDegVariance G ∧
      secDegVariance G' = 0 ∧
      robustnessMean G (secDeg G) ≤ robustnessMean G' (secDeg G') ∧
      robustnessPaper G (secDeg G) ≤ robustnessPaper G' (secDeg G') ∧
      robustnessTrap G (secDeg G) ≤ robustnessTrap G' (secDeg G') := by
  have hunif : ∀ b₁ b₂ : β, secDeg G' b₁ ≤ secDeg G' b₂ + 1 := fun b₁ b₂ ↦ by
    rw [hreg b₁, hreg b₂]
    omega
  obtain ⟨hvar, hmean, hpaper, htrap⟩ :=
    almostUniform_minimizes_secDegVariance_and_maximizes_robustness G G' hE hunif
  have hvar0 : secDegVariance G' = 0 := by
    by_cases hne : Nonempty β
    · rw [secDegVariance_eq_secondMoment_sub_sq, secDegMean_eq_totalEdges_div, hE]
      have hdiv : Fintype.card β ∣ totalEdges G := by
        have hsum : ∑ _b : β, (totalEdges G / Fintype.card β) = totalEdges G := by
          simpa [hreg] using sum_secDeg_eq_totalEdges G' |>.trans hE
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
        exact ⟨totalEdges G / Fintype.card β, hsum.symm⟩
      have hN : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcast : ∀ b : β, (secDeg G' b : ℝ) = (totalEdges G : ℝ) / (Fintype.card β : ℝ) := by
        intro b
        rw [hreg b]
        have hmul : (totalEdges G / Fintype.card β) * Fintype.card β = totalEdges G :=
          Nat.div_mul_cancel hdiv
        have hmulR : ((totalEdges G / Fintype.card β : ℕ) : ℝ) * (Fintype.card β : ℝ) =
            (totalEdges G : ℝ) := by
          exact_mod_cast hmul
        exact eq_div_of_mul_eq hN hmulR
      simp_rw [hcast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    · rw [not_nonempty_iff] at hne
      rw [secDegVariance_def, ProbabilityTheory.sampleVariance_def,
        ProbabilityTheory.sampleCentralMoment_def]
      simp [Fintype.card_eq_zero]
  exact ⟨hvar, hvar0, hmean, hpaper, htrap⟩

end GlobalOptimality

section Figure3Examples

/-- Figure 3 network `(i)` (`rob_var.png`): 6 primary species, 5 secondary species, secondary
degrees `(6, 1, 1, 1, 1)`. -/
def fig3NetI : BipartiteGraph (Fin 6) (Fin 5) :=
  BipartiteGraph.ofAdj fun a b ↦
    b = 0 ∨ (a = 4 ∧ (b = 1 ∨ b = 2)) ∨ (a = 5 ∧ (b = 3 ∨ b = 4))

/-- Figure 3 network `(ii)` (`rob_var.png`): 6 primary species, 5 secondary species, secondary
degrees `(4, 1, 2, 1, 2)` and primary degrees `(1, 1, 1, 1, 3, 3)`. -/
def fig3NetII : BipartiteGraph (Fin 6) (Fin 5) :=
  BipartiteGraph.ofAdj fun a b ↦
    ((a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧ b = 0) ∨
      (a = 4 ∧ (b = 1 ∨ b = 2 ∨ b = 4)) ∨
      (a = 5 ∧ (b = 2 ∨ b = 3 ∨ b = 4))

/-- Figure 3 network `(iii)` (`rob_var.png`): 6 primary species, 5 secondary species, secondary
degrees `(4, 1, 2, 1, 2)` and primary degrees `(1, 1, 1, 2, 2, 3)`. -/
def fig3NetIII : BipartiteGraph (Fin 6) (Fin 5) :=
  BipartiteGraph.ofAdj fun a b ↦
    ((a = 0 ∨ a = 1) ∧ b = 0) ∨
      (a = 2 ∧ b = 2) ∨
      (a = 3 ∧ (b = 0 ∨ b = 1)) ∨
      (a = 4 ∧ (b = 2 ∨ b = 4)) ∨
      (a = 5 ∧ (b = 0 ∨ b = 3 ∨ b = 4))

/-- Figure 3 network `(iv)` (`rob_var.png`): 6 primary species, 5 secondary species, regular
secondary degrees `(2, 2, 2, 2, 2)`. -/
def fig3NetIV : BipartiteGraph (Fin 6) (Fin 5) :=
  BipartiteGraph.ofAdj fun a b ↦
    ((a = 0 ∨ a = 1) ∧ b = 0) ∨
      (a = 2 ∧ b = 1) ∨
      (a = 3 ∧ b = 4) ∨
      (a = 4 ∧ (b = 2 ∨ b = 3)) ∨
      (a = 5 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4))

@[simp, grind =] lemma fig3NetI_adj (a : Fin 6) (b : Fin 5) :
    fig3NetI.Adj a b ↔
      b = 0 ∨ (a = 4 ∧ (b = 1 ∨ b = 2)) ∨ (a = 5 ∧ (b = 3 ∨ b = 4)) := Iff.rfl

@[simp, grind =] lemma fig3NetII_adj (a : Fin 6) (b : Fin 5) :
    fig3NetII.Adj a b ↔
      ((a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧ b = 0) ∨
        (a = 4 ∧ (b = 1 ∨ b = 2 ∨ b = 4)) ∨
        (a = 5 ∧ (b = 2 ∨ b = 3 ∨ b = 4)) := Iff.rfl

@[simp, grind =] lemma fig3NetIII_adj (a : Fin 6) (b : Fin 5) :
    fig3NetIII.Adj a b ↔
      ((a = 0 ∨ a = 1) ∧ b = 0) ∨
        (a = 2 ∧ b = 2) ∨
        (a = 3 ∧ (b = 0 ∨ b = 1)) ∨
        (a = 4 ∧ (b = 2 ∨ b = 4)) ∨
        (a = 5 ∧ (b = 0 ∨ b = 3 ∨ b = 4)) := Iff.rfl

@[simp, grind =] lemma fig3NetIV_adj (a : Fin 6) (b : Fin 5) :
    fig3NetIV.Adj a b ↔
      ((a = 0 ∨ a = 1) ∧ b = 0) ∨
        (a = 2 ∧ b = 1) ∨
        (a = 3 ∧ b = 4) ∨
        (a = 4 ∧ (b = 2 ∨ b = 3)) ∨
        (a = 5 ∧ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)) := Iff.rfl

/-- Decidable adjacency for `fig3NetI`. -/
instance instDecidableRelFig3NetI : DecidableRel fig3NetI.Adj :=
  fun a b ↦ decidable_of_iff _ (fig3NetI_adj a b).symm

/-- Decidable adjacency for `fig3NetII`. -/
instance instDecidableRelFig3NetII : DecidableRel fig3NetII.Adj :=
  fun a b ↦ decidable_of_iff _ (fig3NetII_adj a b).symm

/-- Decidable adjacency for `fig3NetIII`. -/
instance instDecidableRelFig3NetIII : DecidableRel fig3NetIII.Adj :=
  fun a b ↦ decidable_of_iff _ (fig3NetIII_adj a b).symm

/-- Decidable adjacency for `fig3NetIV`. -/
instance instDecidableRelFig3NetIV : DecidableRel fig3NetIV.Adj :=
  fun a b ↦ decidable_of_iff _ (fig3NetIV_adj a b).symm

private lemma botNeighborFinset_fig3NetI (b : Fin 5) :
    botNeighborFinset fig3NetI b =
      match b with
      | 0 => {0, 1, 2, 3, 4, 5}
      | 1 => {4}
      | 2 => {4}
      | 3 => {5}
      | 4 => {5} := by
  ext a
  rw [mem_botNeighborFinset, fig3NetI_adj]
  fin_cases b <;> fin_cases a <;> decide

private lemma botNeighborFinset_fig3NetII (b : Fin 5) :
    botNeighborFinset fig3NetII b =
      match b with
      | 0 => {0, 1, 2, 3}
      | 1 => {4}
      | 2 => {4, 5}
      | 3 => {5}
      | 4 => {4, 5} := by
  ext a
  rw [mem_botNeighborFinset, fig3NetII_adj]
  fin_cases b <;> fin_cases a <;> decide

private lemma botNeighborFinset_fig3NetIII (b : Fin 5) :
    botNeighborFinset fig3NetIII b =
      match b with
      | 0 => {0, 1, 3, 5}
      | 1 => {3}
      | 2 => {2, 4}
      | 3 => {5}
      | 4 => {4, 5} := by
  ext a
  rw [mem_botNeighborFinset, fig3NetIII_adj]
  fin_cases b <;> fin_cases a <;> decide

private lemma botNeighborFinset_fig3NetIV (b : Fin 5) :
    botNeighborFinset fig3NetIV b =
      match b with
      | 0 => {0, 1}
      | 1 => {2, 5}
      | 2 => {4, 5}
      | 3 => {4, 5}
      | 4 => {3, 5} := by
  ext a
  rw [mem_botNeighborFinset, fig3NetIV_adj]
  fin_cases b <;> fin_cases a <;> decide

private lemma topNeighborFinset_fig3NetII (a : Fin 6) :
    topNeighborFinset fig3NetII a =
      match a with
      | 0 => {0}
      | 1 => {0}
      | 2 => {0}
      | 3 => {0}
      | 4 => {1, 2, 4}
      | 5 => {2, 3, 4} := by
  ext b
  rw [mem_topNeighborFinset, fig3NetII_adj]
  fin_cases a <;> fin_cases b <;> decide

private lemma topNeighborFinset_fig3NetIII (a : Fin 6) :
    topNeighborFinset fig3NetIII a =
      match a with
      | 0 => {0}
      | 1 => {0}
      | 2 => {2}
      | 3 => {0, 1}
      | 4 => {2, 4}
      | 5 => {0, 3, 4} := by
  ext b
  rw [mem_topNeighborFinset, fig3NetIII_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- Secondary degrees of `fig3NetI` are `(6, 1, 1, 1, 1)`. -/
theorem secDeg_fig3NetI (b : Fin 5) :
    secDeg fig3NetI b = if b = 0 then 6 else 1 := by
  rw [secDeg_def, botNeighborFinset_fig3NetI]
  fin_cases b <;> decide

/-- Secondary degrees of `fig3NetII` are `(4, 1, 2, 1, 2)`. -/
theorem secDeg_fig3NetII (b : Fin 5) :
    secDeg fig3NetII b =
      match b with
      | 0 => 4
      | 1 => 1
      | 2 => 2
      | 3 => 1
      | 4 => 2 := by
  rw [secDeg_def, botNeighborFinset_fig3NetII]
  fin_cases b <;> decide

/-- Secondary degrees of `fig3NetIII` are `(4, 1, 2, 1, 2)`, matching `fig3NetII`. -/
theorem secDeg_fig3NetIII (b : Fin 5) :
    secDeg fig3NetIII b = secDeg fig3NetII b := by
  rw [secDeg_fig3NetII, secDeg_def, botNeighborFinset_fig3NetIII]
  fin_cases b <;> decide

/-- Secondary degrees of `fig3NetIV` are `(2, 2, 2, 2, 2)`. -/
theorem secDeg_fig3NetIV (b : Fin 5) : secDeg fig3NetIV b = 2 := by
  rw [secDeg_def, botNeighborFinset_fig3NetIV]
  fin_cases b <;> decide

/-- Primary degrees of `fig3NetII` are `(1, 1, 1, 1, 3, 3)`. -/
theorem primDeg_fig3NetII (a : Fin 6) :
    primDeg fig3NetII a = if a = 4 ∨ a = 5 then 3 else 1 := by
  rw [primDeg_def, topNeighborFinset_fig3NetII]
  fin_cases a <;> decide

/-- Primary degrees of `fig3NetIII` are `(1, 1, 1, 2, 2, 3)`. -/
theorem primDeg_fig3NetIII (a : Fin 6) :
    primDeg fig3NetIII a =
      match a with
      | 0 => 1
      | 1 => 1
      | 2 => 1
      | 3 => 2
      | 4 => 2
      | 5 => 3 := by
  rw [primDeg_def, topNeighborFinset_fig3NetIII]
  fin_cases a <;> decide

/-- Networks `(ii)` and `(iii)` have distinct primary degree distributions (2 vs. 1 primary
species of degree 3). -/
theorem fig3NetII_fig3NetIII_distinct_primDeg :
    (Finset.univ.filter fun a : Fin 6 ↦ primDeg fig3NetII a = 3).card ≠
      (Finset.univ.filter fun a : Fin 6 ↦ primDeg fig3NetIII a = 3).card := by
  have h1 : (Finset.univ.filter fun a : Fin 6 ↦ primDeg fig3NetII a = 3).card = 2 := by
    simp_rw [primDeg_fig3NetII]
    decide
  have h2 : (Finset.univ.filter fun a : Fin 6 ↦ primDeg fig3NetIII a = 3).card = 1 := by
    simp_rw [primDeg_fig3NetIII]
    decide
  omega

/-- All four Figure 3 networks have `totalEdges = 10`. -/
theorem totalEdges_fig3Nets :
    totalEdges fig3NetI = 10 ∧ totalEdges fig3NetII = 10 ∧
      totalEdges fig3NetIII = 10 ∧ totalEdges fig3NetIV = 10 := by
  simp_rw [← sum_secDeg_eq_totalEdges, Fin.sum_univ_five, secDeg_fig3NetIII, secDeg_fig3NetI,
    secDeg_fig3NetII, secDeg_fig3NetIV]
  decide

/-- Secondary degree variance of `fig3NetI` is `4`. -/
theorem secDegVariance_fig3NetI : secDegVariance fig3NetI = 4 := by
  rw [secDegVariance_eq_secondMoment_sub_sq, secDegMean_eq_totalEdges_div,
    totalEdges_fig3Nets.1, Fin.sum_univ_five, Fintype.card_fin]
  simp only [secDeg_fig3NetI]
  norm_num

/-- Secondary degree variance of `fig3NetII` is `6 / 5`. -/
theorem secDegVariance_fig3NetII : secDegVariance fig3NetII = 6 / 5 := by
  rw [secDegVariance_eq_secondMoment_sub_sq, secDegMean_eq_totalEdges_div,
    totalEdges_fig3Nets.2.1, Fin.sum_univ_five, Fintype.card_fin]
  simp only [secDeg_fig3NetII]
  norm_num

/-- Secondary degree variance of `fig3NetIII` is `6 / 5`, equal to `fig3NetII`. -/
theorem secDegVariance_fig3NetIII : secDegVariance fig3NetIII = 6 / 5 := by
  rw [secDegVariance_eq_of_secDeg_equiv fig3NetIII fig3NetII (Equiv.refl _)
    fun b ↦ (secDeg_fig3NetIII b).symm]
  exact secDegVariance_fig3NetII

/-- Secondary degree variance of `fig3NetIV` is `0`. -/
theorem secDegVariance_fig3NetIV : secDegVariance fig3NetIV = 0 := by
  rw [secDegVariance_eq_secondMoment_sub_sq, secDegMean_eq_totalEdges_div,
    totalEdges_fig3Nets.2.2.2, Fin.sum_univ_five, Fintype.card_fin]
  simp only [secDeg_fig3NetIV]
  norm_num

private lemma robustnessMean_fin6_fin5 (G : BipartiteGraph (Fin 6) (Fin 5))
    [DecidableRel G.Adj] :
    robustnessMean G (secDeg G) =
      1 - (∑ b : Fin 5, ∑ φ ∈ Finset.range 7, extinctProb G (secDeg G) φ b) / 35 := by
  rw [robustnessMean_complement]
  simp only [avgExtinctProb_def, Fintype.card_fin, Nat.cast_ofNat]
  rw [← Finset.sum_div, Finset.sum_comm]
  norm_num [div_div]

private lemma sum_extinctProb_fin6_of_eq {G : BipartiteGraph (Fin 6) (Fin 5)}
    [DecidableRel G.Adj] {b : Fin 5} {k : ℕ} (hk : secDeg G b = k) :
    ∑ φ ∈ Finset.range 7, extinctProb G (secDeg G) φ b =
      ∑ φ ∈ Finset.range 7,
        if k ≤ φ then ((6 - k).choose (φ - k) : ℝ) / ((6 : ℕ).choose φ : ℝ) else 0 := by
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [extinctProb_fullLoss_eq, hk, Fintype.card_fin]

private lemma sum_extinctProb_fin6_k1 {G : BipartiteGraph (Fin 6) (Fin 5)}
    [DecidableRel G.Adj] {b : Fin 5} (hk : secDeg G b = 1) :
    ∑ φ ∈ Finset.range 7, extinctProb G (secDeg G) φ b = 7 / 2 := by
  rw [sum_extinctProb_fin6_of_eq hk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]

private lemma sum_extinctProb_fin6_k2 {G : BipartiteGraph (Fin 6) (Fin 5)}
    [DecidableRel G.Adj] {b : Fin 5} (hk : secDeg G b = 2) :
    ∑ φ ∈ Finset.range 7, extinctProb G (secDeg G) φ b = 7 / 3 := by
  rw [sum_extinctProb_fin6_of_eq hk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]

private lemma sum_extinctProb_fin6_k4 {G : BipartiteGraph (Fin 6) (Fin 5)}
    [DecidableRel G.Adj] {b : Fin 5} (hk : secDeg G b = 4) :
    ∑ φ ∈ Finset.range 7, extinctProb G (secDeg G) φ b = 7 / 5 := by
  rw [sum_extinctProb_fin6_of_eq hk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]

private lemma sum_extinctProb_fin6_k6 {G : BipartiteGraph (Fin 6) (Fin 5)}
    [DecidableRel G.Adj] {b : Fin 5} (hk : secDeg G b = 6) :
    ∑ φ ∈ Finset.range 7, extinctProb G (secDeg G) φ b = 1 := by
  rw [sum_extinctProb_fin6_of_eq hk]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.choose]

/-- Normalized mean robustness of `fig3NetI` is `4 / 7`. -/
theorem robustnessMean_fig3NetI : robustnessMean fig3NetI (secDeg fig3NetI) = 4 / 7 := by
  rw [robustnessMean_fin6_fin5, Fin.sum_univ_five]
  rw [sum_extinctProb_fin6_k6 (by simp [secDeg_fig3NetI])]
  rw [sum_extinctProb_fin6_k1 (by simp [secDeg_fig3NetI])]
  rw [sum_extinctProb_fin6_k1 (by simp [secDeg_fig3NetI])]
  rw [sum_extinctProb_fin6_k1 (by simp [secDeg_fig3NetI])]
  rw [sum_extinctProb_fin6_k1 (by simp [secDeg_fig3NetI])]
  norm_num

/-- Normalized mean robustness of `fig3NetII` is `47 / 75`. -/
theorem robustnessMean_fig3NetII : robustnessMean fig3NetII (secDeg fig3NetII) = 47 / 75 := by
  rw [robustnessMean_fin6_fin5, Fin.sum_univ_five]
  rw [sum_extinctProb_fin6_k4 (by simp [secDeg_fig3NetII])]
  rw [sum_extinctProb_fin6_k1 (by simp [secDeg_fig3NetII])]
  rw [sum_extinctProb_fin6_k2 (by simp [secDeg_fig3NetII])]
  rw [sum_extinctProb_fin6_k1 (by simp [secDeg_fig3NetII])]
  rw [sum_extinctProb_fin6_k2 (by simp [secDeg_fig3NetII])]
  norm_num

/-- Normalized mean robustness of `fig3NetIII` is `47 / 75`, equal to `fig3NetII`. -/
theorem robustnessMean_fig3NetIII : robustnessMean fig3NetIII (secDeg fig3NetIII) = 47 / 75 := by
  have h := (robustness_eq_of_secDeg_equiv fig3NetIII fig3NetII (Equiv.refl _)
    fun b ↦ (secDeg_fig3NetIII b).symm).2.1
  exact h.trans robustnessMean_fig3NetII

/-- Normalized mean robustness of `fig3NetIV` is `2 / 3`. -/
theorem robustnessMean_fig3NetIV : robustnessMean fig3NetIV (secDeg fig3NetIV) = 2 / 3 := by
  rw [robustnessMean_fin6_fin5, Fin.sum_univ_five]
  simp_rw [sum_extinctProb_fin6_k2 (secDeg_fig3NetIV _)]
  norm_num

/-- Strict secondary degree variance chain across Figure 3 networks:
`Var(iv) = 0 < Var(ii) = 6/5 < Var(i) = 4`. -/
theorem fig3_secDegVariance_strict_chain :
    secDegVariance fig3NetIV < secDegVariance fig3NetII ∧
      secDegVariance fig3NetII < secDegVariance fig3NetI := by
  rw [secDegVariance_fig3NetIV, secDegVariance_fig3NetII, secDegVariance_fig3NetI]
  norm_num

/-- Strict robustness chain across Figure 3 networks:
`R(i) = 4/7 < R(ii) = 47/75 < R(iv) = 2/3`. -/
theorem fig3_robustnessMean_strict_chain :
    robustnessMean fig3NetI (secDeg fig3NetI) < robustnessMean fig3NetII (secDeg fig3NetII) ∧
      robustnessMean fig3NetII (secDeg fig3NetII) <
        robustnessMean fig3NetIV (secDeg fig3NetIV) := by
  rw [robustnessMean_fig3NetI, robustnessMean_fig3NetII, robustnessMean_fig3NetIV]
  norm_num

end Figure3Examples

end Papers.arxiv_2306_15428
