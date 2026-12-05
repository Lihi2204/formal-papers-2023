module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.SimplexDefs
public import Papers.arxiv_2309_01800.ListDecProps
public import Papers.arxiv_2309_01800.ListDecConcavity
public import Papers.arxiv_2309_01800.ListRecConcavity

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Properties of `f_ℓ(P, ω)`, Unique Uniform Maximization, and List-Recovery Markov Gap

This module formalizes Section 4.2 (`list-rec-function-property.tex`) of `arXiv:2309.01800v1`
(building on the Schur-convexity and strict-drop lemmas in `ListRecConcavity.lean`) together
with the code-level Markov gap bound replacing the false concavity theorem `\label{thm:lrconcave}`:

1. **Coordinate averaging and unique uniform maximization in `ω`**: `maxOmegaLR_avgPair_le`,
   `fLR_le_avgPair`, `fLR_lt_avgPair`, `fLR_le_avgSubset`, `fLR_le_fLR_uniformDist`, and
   `fLR_eq_fLR_uniformDist_iff`.
2. **Extremal `P_{q,ℓ,p}` reduction and antitonicity**: `fLR_Pqlp_antitoneOn` and
   `fLR_le_fLR_Pqlp`.
3. **Code-level Markov gap bound**: `expect_avgRadLR_le_gap_of_radCodeLR`.

## Formalization Notes

- `\label{prop:lrschur_convex}`'s concavity claim and `\label{thm:lrconcave}` are false for
  `ℓ ≥ 2` and are omitted here (recorded in `Errata.lean`); `expect_avgRadLR_le_gap_of_radCodeLR`
  provides the positive gap bound used in the main list-recovery theorem.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

/-! ### 1. Coordinate Averaging and Maximization in `ω` -/

section OmegaAveragingLR

private lemma card_fin_filter_Ico {q a b : ℕ} (hb : b ≤ q) :
    (Finset.univ.filter fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  rw [show (Finset.univ.filter fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < b).card = (Finset.Ico a b).card
      from Finset.card_bij (fun i _ ↦ i.1)
        (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun s hs ↦ ⟨⟨s, (Finset.mem_Ico.mp hs).2.trans_le hb⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hs⟩, rfl⟩, Nat.card_Ico]

private lemma card_fin_filter_lt {q m : ℕ} (hm : m ≤ q) :
    (Finset.univ.filter fun i : Fin q ↦ i.1 < m).card = m := by
  simpa using card_fin_filter_Ico (a := 0) hm

/-- Pairwise coordinate averaging never increases `maxOmegaLR ℓ` in the symmetric average sense. -/
theorem maxOmegaLR_avgPair_le {q ℓ L : ℕ} (ω : Fin L → ℝ) (a b : Fin L) (x : Fin L → Fin q) :
    maxOmegaLR ℓ (avgPair ω a b) x ≤
      (maxOmegaLR ℓ ω x + maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) / 2 := by
  by_cases hℓq : ℓ ≤ q
  · simp only [maxOmegaLR_def, hℓq, dite_true]
    refine Finset.sup'_le _ _ fun A _ ↦ ?_
    let σ := Equiv.swap a b
    have hsplit : (∑ i : Fin L, if x i ∈ A.1 then avgPair ω a b i else 0) =
        ((∑ i : Fin L, if x i ∈ A.1 then ω i else 0) +
          ∑ i : Fin L, if x i ∈ A.1 then ω (σ i) else 0) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [avgPair_eq_half_add_swap]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, σ]
      split_ifs <;> ring
    have hswap : (∑ i : Fin L, if x i ∈ A.1 then ω (σ i) else 0) =
        ∑ j : Fin L, if (x ∘ σ) j ∈ A.1 then ω j else 0 :=
      Fintype.sum_equiv σ _ _ fun i ↦ by simp [σ, Equiv.swap_apply_self]
    rw [hsplit, hswap]
    have h1 := Finset.le_sup' (f := fun B : LSet q ℓ ↦ ∑ i : Fin L, if x i ∈ B.1 then ω i else 0)
      (Finset.mem_univ A)
    have h2 := Finset.le_sup'
      (f := fun B : LSet q ℓ ↦ ∑ i : Fin L, if (x ∘ σ) i ∈ B.1 then ω i else 0)
      (Finset.mem_univ A)
    linarith
  · simp [maxOmegaLR_def, hℓq]

private lemma sum_prod_mul_avg_maxOmegaLR {q ℓ L : ℕ} (P : Fin q → ℝ) (ω : Fin L → ℝ)
    (a b : Fin L) :
    (∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmegaLR ℓ ω x) =
      ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) *
        ((maxOmegaLR ℓ ω x + maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) / 2) := by
  let e : (Fin L → Fin q) ≃ (Fin L → Fin q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin q) (Equiv.swap a b)
  have hsw : (∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) *
      maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) =
      ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmegaLR ℓ ω x := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    have he : e x = x ∘ Equiv.swap a b := by
      ext i; simp [e, Equiv.piCongrLeft', Equiv.symm_swap]
    have hprod : ∏ i : Fin L, P ((e x) i) = ∏ i : Fin L, P (x i) := by
      rw [he]; exact Equiv.prod_comp (Equiv.swap a b) (fun i ↦ P (x i))
    rw [← hprod, he]
  have hadd : (∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) *
      ((maxOmegaLR ℓ ω x + maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) / 2)) =
      ((∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmegaLR ℓ ω x) +
        ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) *
          maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  linarith

/-- Criterion for increase under coordinate-pair averaging of `ω`
(`list-rec-function-property.tex`). -/
theorem fLR_le_avgPair {q ℓ L : ℕ} {P : Fin q → ℝ} (hP : ∀ x, 0 ≤ P x) (ω : Fin L → ℝ)
    (a b : Fin L)
    (hle : ∀ x : Fin L → Fin q, maxOmegaLR ℓ (avgPair ω a b) x ≤
      (maxOmegaLR ℓ ω x + maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) / 2) :
    fLR ℓ P ω ≤ fLR ℓ P (avgPair ω a b) := by
  rw [fLR_def, fLR_def, sub_le_sub_iff_left, sum_prod_mul_avg_maxOmegaLR P ω a b]
  exact Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (hle x) (Finset.prod_nonneg fun i _ ↦ hP (x i))

/-- Strict increase criterion for coordinate-pair averaging of `ω`
(`list-rec-function-property.tex`). -/
theorem fLR_lt_avgPair {q ℓ L : ℕ} {P : Fin q → ℝ} (hP : ∀ x, 0 ≤ P x) (ω : Fin L → ℝ)
    (a b : Fin L)
    (hle : ∀ x : Fin L → Fin q, maxOmegaLR ℓ (avgPair ω a b) x ≤
      (maxOmegaLR ℓ ω x + maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) / 2)
    (hstrict : ∃ x : Fin L → Fin q, 0 < (∏ i : Fin L, P (x i)) ∧
      maxOmegaLR ℓ (avgPair ω a b) x <
        (maxOmegaLR ℓ ω x + maxOmegaLR ℓ ω (x ∘ Equiv.swap a b)) / 2) :
    fLR ℓ P ω < fLR ℓ P (avgPair ω a b) := by
  rw [fLR_def, fLR_def, sub_lt_sub_iff_left, sum_prod_mul_avg_maxOmegaLR P ω a b]
  obtain ⟨x₀, hx₀_pos, hx₀_lt⟩ := hstrict
  exact Finset.sum_lt_sum (fun x _ ↦
      mul_le_mul_of_nonneg_left (hle x) (Finset.prod_nonneg fun i _ ↦ hP (x i)))
    ⟨x₀, Finset.mem_univ x₀, mul_lt_mul_of_pos_left hx₀_lt hx₀_pos⟩

private lemma continuous_maxOmegaLR {q ℓ L : ℕ} (x : Fin L → Fin q) :
    Continuous (fun ω : Fin L → ℝ ↦ maxOmegaLR ℓ ω x) := by
  classical
  by_cases hℓq : ℓ ≤ q
  · obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
      (by simpa using hℓq)
    let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
    simp_rw [maxOmegaLR_def, hℓq, dite_true]
    have hterm : ∀ A : LSet q ℓ,
        Continuous (fun ω : Fin L → ℝ ↦ ∑ i : Fin L, if x i ∈ A.1 then ω i else 0) :=
      fun A ↦ continuous_finsetSum Finset.univ fun i _ ↦ by
        by_cases hi : x i ∈ A.1
        · simp only [hi, ↓reduceIte]; exact continuous_apply i
        · simp only [hi, ↓reduceIte]; exact continuous_const
    have h : ∀ s : Finset (LSet q ℓ), (hs : s.Nonempty) → Continuous fun ω : Fin L → ℝ ↦
        s.sup' hs fun A ↦ ∑ i : Fin L, if x i ∈ A.1 then ω i else 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro hs; simp at hs
      | @insert A s _ ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hs'
        · simpa using hterm A
        · simp_rw [Finset.sup'_insert hs']; exact (hterm A).max (ih hs')
    exact h Finset.univ Finset.univ_nonempty
  · simp only [maxOmegaLR_def, hℓq, dite_false]; exact continuous_const

private lemma continuous_fLR {q ℓ L : ℕ} (P : Fin q → ℝ) :
    Continuous (fun ω : Fin L → ℝ ↦ fLR ℓ P ω) := by
  simp only [fLR_def]
  exact continuous_const.sub <| continuous_finsetSum Finset.univ fun x _ ↦
    continuous_const.mul (continuous_maxOmegaLR x)

/-- Averaging out any subset `S` of coordinates never decreases `fLR ℓ P ω`. -/
theorem fLR_le_avgSubset {q ℓ L : ℕ} {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q))
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L)) (S : Finset (Fin L)) :
    fLR ℓ P ω ≤ fLR ℓ P (avgSubset S ω) := by
  have hP_nn : ∀ a, 0 ≤ P a := (Optimization.mem_piStdSimplex_iff.mp hP).nonneg
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [show avgSubset ∅ ω = ω from by ext i; simp [avgSubset_apply]]
  let c : ℝ := (∑ j ∈ S, ω j) / (S.card : ℝ)
  let K : Set (Fin L → ℝ) :=
    {ν ∈ Optimization.piStdSimplex (Fin L) | (∀ i ∉ S, ν i = ω i) ∧ fLR ℓ P ω ≤ fLR ℓ P ν}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {ν : Fin L → ℝ | ∀ i ∉ S, ν i = ω i} := by
      rw [show {ν : Fin L → ℝ | ∀ i ∉ S, ν i = ω i} = ⋂ i ∈ Sᶜ, {ν | ν i = ω i} from by
        ext ν; simp]
      exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const
    exact (Optimization.isClosed_piStdSimplex (ι := Fin L)).inter
      (h1.inter (isClosed_le continuous_const (continuous_fLR P)))
  let J : (Fin L → ℝ) → ℝ := fun ν ↦ ∑ i ∈ S, (ν i - c) ^ 2
  obtain ⟨ν₀, hν₀K, hν₀_min⟩ :=
    (Optimization.isCompact_piStdSimplex.of_isClosed_subset hK_closed fun _ h ↦ h.1).exists_isMinOn
      ⟨ω, hω, fun _ _ ↦ rfl, le_rfl⟩
      (continuous_finsetSum S
        fun i _ ↦ ((continuous_apply i).sub continuous_const).pow 2).continuousOn
  have hsum_eq : ∑ i ∈ S, ν₀ i = ∑ i ∈ S, ω i := by
    have h1 := (Optimization.mem_piStdSimplex_iff.mp hν₀K.1).sum_eq_one
    have h2 := (Optimization.mem_piStdSimplex_iff.mp hω).sum_eq_one
    rw [← Finset.sum_sdiff (Finset.subset_univ S) (f := ν₀)] at h1
    rw [← Finset.sum_sdiff (Finset.subset_univ S) (f := ω)] at h2
    have hdiff : ∑ i ∈ Finset.univ \ S, ν₀ i = ∑ i ∈ Finset.univ \ S, ω i :=
      Finset.sum_congr rfl fun i hi ↦ hν₀K.2.1 i (Finset.mem_sdiff.mp hi).2
    linarith
  have hν₀_const : ∀ i ∈ S, ν₀ i = c := by
    by_contra! hnot
    obtain ⟨a, haS, hne⟩ := hnot
    have hex_b : ∃ b ∈ S, ν₀ b ≠ ν₀ a := by
      by_contra! hsame
      have hsum_c : ∑ j ∈ S, ν₀ j = (S.card : ℝ) * ν₀ a := by
        rw [Finset.sum_congr rfl (fun j hj ↦ hsame j hj), Finset.sum_const, nsmul_eq_mul]
      have hc_eq : c = ν₀ a := by
        simp only [c, ← hsum_eq, hsum_c]
        exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hSne.card_pos.ne')
      exact hne hc_eq.symm
    obtain ⟨b, hbS, hba⟩ := hex_b
    have hab : a ≠ b := fun h ↦ hba (congrArg ν₀ h.symm)
    let ν₁ := avgPair ν₀ a b
    have hν₁_mem : ν₁ ∈ K := by
      refine ⟨avgPair_mem_stdSimplex hν₀K.1 a b, fun i hi ↦ ?_,
        hν₀K.2.2.trans (fLR_le_avgPair hP_nn ν₀ a b (maxOmegaLR_avgPair_le ν₀ a b))⟩
      simp only [ν₁, avgPair_apply, show i ≠ a from fun h ↦ hi (h ▸ haS),
        show i ≠ b from fun h ↦ hi (h ▸ hbS), or_self, ↓reduceIte]
      exact hν₀K.2.1 i hi
    have hJ_lt : J ν₁ < J ν₀ := by
      let S' := (S.erase a).erase b
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      have hsum_J (ν : Fin L → ℝ) : J ν =
          (ν a - c) ^ 2 + (ν b - c) ^ 2 + ∑ i ∈ S', (ν i - c) ^ 2 := by
        simp only [J, S']
        rw [← Finset.add_sum_erase S _ haS, ← Finset.add_sum_erase (S.erase a) _ hb_er]; ring
      have hrest : ∑ i ∈ S', (ν₁ i - c) ^ 2 = ∑ i ∈ S', (ν₀ i - c) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp [ν₁, avgPair_apply, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
            (Finset.mem_erase.mp hi).1]
      have hpair : (ν₁ a - c) ^ 2 + (ν₁ b - c) ^ 2 + (ν₀ b - ν₀ a) ^ 2 / 2 =
          (ν₀ a - c) ^ 2 + (ν₀ b - c) ^ 2 := by
        simp only [ν₁, avgPair_apply, true_or, or_true, ↓reduceIte]; ring
      have hsq_pos : 0 < (ν₀ b - ν₀ a) ^ 2 / 2 :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hba)) two_pos
      linarith [hsum_J ν₁, hsum_J ν₀]
    exact not_lt_of_ge (hν₀_min hν₁_mem) hJ_lt
  have hν₀_eq : ν₀ = avgSubset S ω := by
    ext i; rw [avgSubset_apply]; split_ifs with hi <;> [exact hν₀_const i hi; exact hν₀K.2.1 i hi]
  rw [← hν₀_eq]; exact hν₀K.2.2

/-- For any `P ∈ Δ([q])` and `ω ∈ Δ([L])`, `fLR ℓ P ω ≤ fLR ℓ P (uniformDist L)`
(`list-rec-function-property.tex`). -/
theorem fLR_le_fLR_uniformDist {q ℓ L : ℕ} {P : Fin q → ℝ}
    (hP : P ∈ Optimization.piStdSimplex (Fin q)) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    fLR ℓ P ω ≤ fLR ℓ P (uniformDist L) := by
  simpa only [avgSubset_univ hω] using fLR_le_avgSubset hP hω Finset.univ

private lemma exists_unique_min_of_ne_uniform {q ℓ L : ℕ} (hL : 0 < L)
    {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q)) :
    ∀ (m : ℕ) (ω : Fin L → ℝ),
      ω ∈ Optimization.piStdSimplex (Fin L) → ω ≠ uniformDist L →
      (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, ω i ≤ ω j).card = m →
      ∃ ν ∈ Optimization.piStdSimplex (Fin L),
        ν ≠ uniformDist L ∧ fLR ℓ P ω ≤ fLR ℓ P ν ∧
        (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, ν i ≤ ν j).card = 1 := by
  have hP_nn : ∀ a, 0 ≤ P a := (Optimization.mem_piStdSimplex_iff.mp hP).nonneg
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ω hω hne hm
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
    let Smin := Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, ω i ≤ ω j
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ ω Finset.univ_nonempty
    have hk₀_mem : k₀ ∈ Smin :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hk₀ j (Finset.mem_univ j)⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (hm ▸ Finset.card_pos.mpr ⟨k₀, hk₀_mem⟩)) with
      hm1 | hm2
    · exact ⟨ω, hω, hne, le_rfl, by omega⟩
    · obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ ω Finset.univ_nonempty
      have hlt_ab : ω k₀ < ω b := by
        by_contra! hle; apply hne
        have hconst : ∀ i : Fin L, ω i = ω k₀ := fun i ↦
          le_antisymm ((hb i (Finset.mem_univ i)).trans hle) (hk₀ i (Finset.mem_univ i))
        have hsum : (L : ℝ) * ω k₀ = 1 := by
          calc (L : ℝ) * ω k₀ = ∑ _i : Fin L, ω k₀ := by simp
            _ = ∑ i : Fin L, ω i := Finset.sum_congr rfl fun i _ ↦ (hconst i).symm
            _ = 1 := hω_prob.sum_eq_one
        ext i; rw [hconst i, uniformDist_apply]; exact eq_inv_of_mul_eq_one_right (by linarith)
      obtain ⟨a', ha'S, ha'ne⟩ := Finset.exists_mem_ne (hm ▸ hm2 : 1 < Smin.card) k₀
      have ha'_eq : ω a' = ω k₀ := le_antisymm ((Finset.mem_filter.mp ha'S).2 k₀)
        (hk₀ a' (Finset.mem_univ a'))
      have ha'b : a' ≠ b := fun h ↦ hlt_ab.ne (ha'_eq.symm.trans (congrArg ω h))
      let ω' := avgPair ω k₀ b
      have hω' : ω' ∈ Optimization.piStdSimplex (Fin L) := avgPair_mem_stdSimplex hω k₀ b
      have hω'_a' : ω' a' = ω k₀ := by simp [ω', avgPair_apply, ha'ne, ha'b, ha'_eq]
      have hω'_ne : ω' ≠ uniformDist L := fun heq ↦ by
        have h1 : ω' a' = (L : ℝ)⁻¹ := by rw [heq, uniformDist_apply]
        have h2 : ω' k₀ = (L : ℝ)⁻¹ := by rw [heq, uniformDist_apply]
        simp only [ω', avgPair_apply, true_or, ↓reduceIte] at h2; linarith
      let Smin' := Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, ω' i ≤ ω' j
      have hsub : Smin' ⊆ Smin.erase k₀ := fun i hi ↦ by
        have himin := (Finset.mem_filter.mp hi).2 a'; rw [hω'_a'] at himin
        have hik : i ≠ k₀ := fun h ↦ by
          rw [h] at himin; simp only [ω', avgPair_apply, true_or, ↓reduceIte] at himin; linarith
        have hib : i ≠ b := fun h ↦ by
          rw [h] at himin; simp only [ω', avgPair_apply, or_true, ↓reduceIte] at himin; linarith
        have hwi : ω i ≤ ω k₀ := by simpa [ω', avgPair_apply, hik, hib] using himin
        exact Finset.mem_erase.mpr ⟨hik, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun j ↦ hwi.trans (hk₀ j (Finset.mem_univ j))⟩⟩
      have hcard_lt : Smin'.card < m := by
        have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hk₀_mem)
        change Smin.card = m at hm; omega
      obtain ⟨ν, hν, hν_ne, hν_le, hν_card⟩ := ih Smin'.card hcard_lt ω' hω' hω'_ne rfl
      exact ⟨ν, hν, hν_ne, (fLR_le_avgPair hP_nn ω k₀ b (maxOmegaLR_avgPair_le ω k₀ b)).trans hν_le,
        hν_card⟩

/-- For `3 ≤ q`, `1 ≤ ℓ < q`, `ℓ < L`, and `P ∈ Δ([q])` with `∀ x, 0 < P x`, `uniformDist L` is
the unique maximizer of `ω ↦ fLR ℓ P ω` on `Δ([L])`
(`list-rec-function-property.tex`). -/
theorem fLR_eq_fLR_uniformDist_iff {q ℓ L : ℕ} (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : ℓ < L) {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q))
    (hP_pos : ∀ x, 0 < P x) {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    fLR ℓ P ω = fLR ℓ P (uniformDist L) ↔ ω = uniformDist L := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  by_cases hℓ1 : ℓ = 1
  · subst hℓ1; rw [fLR_one_eq_fLD (by omega), fLR_one_eq_fLD (by omega)] at hEq
    exact (fLD_eq_fLD_uniformDist_iff hq (by omega) hP hP_pos hω).mp hEq
  · have hℓ2 : 2 ≤ ℓ := by omega
    by_contra hne
    obtain ⟨ν, hν, hν_ne, hν_le, hν_card⟩ :=
      exists_unique_min_of_ne_uniform (ℓ := ℓ) (by omega) hP _ ω hω hne rfl
    have hν_prob := Optimization.mem_piStdSimplex_iff.mp hν
    obtain ⟨k₀, hk₀_mem⟩ := Finset.card_pos.mp (by omega : 0 <
      (Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, ν i ≤ ν j).card)
    have hk₀ : ∀ j : Fin L, ν k₀ ≤ ν j := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_strict : ∀ i : Fin L, i ≠ k₀ → ν k₀ < ν i := fun i hik ↦ by
      by_contra! hle
      have hi_mem : i ∈ Finset.univ.filter fun i : Fin L ↦ ∀ j : Fin L, ν i ≤ ν j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hle.trans (hk₀ j)⟩
      have : ({i, k₀} : Finset (Fin L)).card ≤ 1 := hν_card ▸ Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hi_mem, Finset.singleton_subset_iff.mpr hk₀_mem⟩)
      rw [Finset.card_pair hik] at this; omega
    have her_ne : (Finset.univ.erase k₀ : Finset (Fin L)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k₀),
        Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j₀, hj₀_er, hj₀_min⟩ := Finset.exists_min_image (Finset.univ.erase k₀) ν her_ne
    have hjk : j₀ ≠ k₀ := (Finset.mem_erase.mp hj₀_er).1
    have hlt_kj : ν k₀ < ν j₀ := hk₀_strict j₀ hjk
    let U : Finset (Fin L) := Finset.univ \ ({k₀, j₀} : Finset (Fin L))
    have hU_card : U.card = L - 2 := by
      have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) {k₀, j₀}
      rw [Finset.univ_inter, Finset.card_pair hjk.symm, Finset.card_univ, Fintype.card_fin] at hs
      change U.card + 2 = L at hs; omega
    let e := U.equivFin
    have hU_mem : ∀ r : Fin U.card, (e.symm r).1 ∈ U ∧ (e.symm r).1 ≠ k₀ ∧ (e.symm r).1 ≠ j₀ :=
      fun r ↦ ⟨(e.symm r).2, fun h ↦ by have := (Finset.mem_sdiff.mp (e.symm r).2).2; simp [h]
        at this, fun h ↦ by have := (Finset.mem_sdiff.mp (e.symm r).2).2; simp [h] at this⟩
    let x : Fin L → Fin q := fun i ↦
      if i = k₀ then ⟨ℓ, hℓq⟩
      else if i = j₀ then ⟨ℓ - 1, by omega⟩
      else if hi : i ∈ U then
        let r := (e ⟨i, hi⟩).1
        if r < L - ℓ then ⟨0, by omega⟩ else ⟨r - (L - ℓ) + 1, by omega⟩
      else ⟨0, by omega⟩
    let idx (s : ℕ) (hs : s ≤ ℓ) : Fin L :=
      if h1 : s = ℓ then k₀
      else if h2 : s = ℓ - 1 then j₀
      else if h3 : s = 0 then (e.symm ⟨0, by omega⟩).1
      else (e.symm ⟨(L - ℓ) + (s - 1), by omega⟩).1
    have hidx_val : ∀ (s : ℕ) (hs : s ≤ ℓ), x (idx s hs) = ⟨s, by omega⟩ := fun s hs ↦ by
      dsimp only [idx]; split_ifs with h1 h2 h3
      · subst h1; simp [x]
      · subst h2; simp [x, hjk]
      · subst h3; obtain ⟨hmU, hnk, hnj⟩ := hU_mem ⟨0, by omega⟩
        simp only [x, hnk, hnj, hmU, ↓reduceIte, dite_true, Subtype.coe_eta,
          Equiv.apply_symm_apply, show (0 : ℕ) < L - ℓ by omega]
      · obtain ⟨hmU, hnk, hnj⟩ := hU_mem ⟨(L - ℓ) + (s - 1), by omega⟩
        simp only [x, hnk, hnj, hmU, ↓reduceIte, dite_true, Subtype.coe_eta,
          Equiv.apply_symm_apply, show ¬ ((L - ℓ) + (s - 1) < L - ℓ) by omega]
        exact Fin.ext (by dsimp; omega)
    have hidx_ge : ∀ (s : ℕ) (hs : s ≤ ℓ), (ν j₀ + ν k₀) / 2 ≤ avgPair ν j₀ k₀ (idx s hs) :=
      fun s hs ↦ by
        dsimp only [idx]; split_ifs
        · simp [avgPair_apply]
        · simp [avgPair_apply]
        · obtain ⟨_, hnk, hnj⟩ := hU_mem ⟨0, by omega⟩
          have hj_le := hj₀_min _ (Finset.mem_erase.mpr ⟨hnk, Finset.mem_univ _⟩)
          simp only [avgPair_apply, hnj, hnk, or_self, ↓reduceIte]; linarith
        · obtain ⟨_, hnk, hnj⟩ := hU_mem ⟨(L - ℓ) + (s - 1), by omega⟩
          have hj_le := hj₀_min _ (Finset.mem_erase.mpr ⟨hnk, Finset.mem_univ _⟩)
          simp only [avgPair_apply, hnj, hnk, or_self, ↓reduceIte]; linarith
    have hx_U : ∀ {i : Fin L}, i ≠ k₀ → i ≠ j₀ → (x i).1 < ℓ - 1 := fun {i} hik hij ↦ by
      have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hik, hij]⟩
      have he_lt : (e ⟨i, hiU⟩).1 < L - 2 := hU_card ▸ (e ⟨i, hiU⟩).2
      dsimp only [x]; simp only [hik, hij, hiU, ↓reduceIte, dite_true]
      split_ifs <;> dsimp <;> omega
    have hsum_er : 1 - ν k₀ = ∑ i ∈ Finset.univ.erase k₀, ν i := by
      linarith [Finset.add_sum_erase Finset.univ ν (Finset.mem_univ k₀), hν_prob.sum_eq_one]
    let A₀ : LSet q ℓ := ⟨Finset.univ.filter fun a : Fin q ↦ a.1 < ℓ, card_fin_filter_lt hℓq.le⟩
    let _ : Nonempty (LSet q ℓ) := ⟨A₀⟩
    have hmax1 : 1 - ν k₀ ≤ maxOmegaLR ℓ ν x := by
      rw [maxOmegaLR_def]; simp only [hℓq.le, dite_true]
      have hsub : Finset.univ.erase k₀ ⊆ Finset.univ.filter fun i : Fin L ↦ x i ∈ A₀.1 :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            by_cases hij : i = j₀
            · subst hij; simp [x, hjk]; omega
            · exact (hx_U (Finset.mem_erase.mp hi).1 hij).trans (by omega)⟩⟩
      calc 1 - ν k₀ = ∑ i ∈ Finset.univ.erase k₀, ν i := hsum_er
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ x i ∈ A₀.1), ν i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hν_prob.nonneg i
        _ = ∑ i : Fin L, if x i ∈ A₀.1 then ν i else 0 := Finset.sum_filter _ _
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun A : LSet q ℓ ↦ ∑ i : Fin L, if x i ∈ A.1 then ν i else 0) :=
            Finset.le_sup' (fun A : LSet q ℓ ↦ ∑ i : Fin L, if x i ∈ A.1 then ν i else 0)
              (Finset.mem_univ A₀)
    let A₁_set : Finset (Fin q) := insert ⟨ℓ, hℓq⟩ (A₀.1.erase ⟨ℓ - 1, by omega⟩)
    have hA₁_card : A₁_set.card = ℓ := by
      have h1 : (⟨ℓ - 1, by omega⟩ : Fin q) ∈ A₀.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      have h2 : (⟨ℓ, hℓq⟩ : Fin q) ∉ A₀.1.erase ⟨ℓ - 1, by omega⟩ := by simp [A₀]
      rw [Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1, A₀.2]; omega
    let A₁ : LSet q ℓ := ⟨A₁_set, hA₁_card⟩
    have hmax2 : 1 - ν k₀ ≤ maxOmegaLR ℓ ν (x ∘ Equiv.swap j₀ k₀) := by
      rw [maxOmegaLR_def]; simp only [hℓq.le, dite_true]
      have hsub : Finset.univ.erase k₀ ⊆
          Finset.univ.filter fun i : Fin L ↦ (x ∘ Equiv.swap j₀ k₀) i ∈ A₁.1 := fun i hi ↦ by
        have hik : i ≠ k₀ := (Finset.mem_erase.mp hi).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hij : i = j₀
        · subst hij; simp [Function.comp_apply, Equiv.swap_apply_left, x, A₁, A₁_set]
        · rw [show (x ∘ Equiv.swap j₀ k₀) i = x i by
            simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hij hik]]
          have hxlt := hx_U hik hij
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨by simp [Fin.ext_iff]; omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
      calc 1 - ν k₀ = ∑ i ∈ Finset.univ.erase k₀, ν i := hsum_er
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ (x ∘ Equiv.swap j₀ k₀) i ∈ A₁.1), ν i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hν_prob.nonneg i
        _ = ∑ i : Fin L, if (x ∘ Equiv.swap j₀ k₀) i ∈ A₁.1 then ν i else 0 :=
            Finset.sum_filter _ _
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun A : LSet q ℓ ↦ ∑ i : Fin L, if (x ∘ Equiv.swap j₀ k₀) i ∈ A.1 then ν i else 0) :=
            Finset.le_sup' (fun A : LSet q ℓ ↦
              ∑ i : Fin L, if (x ∘ Equiv.swap j₀ k₀) i ∈ A.1 then ν i else 0) (Finset.mem_univ A₁)
    have hmax3 : maxOmegaLR ℓ (avgPair ν j₀ k₀) x ≤ 1 - (ν j₀ + ν k₀) / 2 := by
      rw [maxOmegaLR_def]; simp only [hℓq.le, dite_true]
      have havg_prob := Optimization.mem_piStdSimplex_iff.mp (avgPair_mem_stdSimplex hν j₀ k₀)
      refine Finset.sup'_le _ _ fun A _ ↦ ?_
      let B : Finset (Fin q) := Finset.univ.filter fun a : Fin q ↦ a.1 < ℓ + 1
      have hnot : ¬ B ⊆ A.1 := fun hsub ↦ by
        have := ((card_fin_filter_lt hℓq : B.card = ℓ + 1) ▸ Finset.card_le_card hsub).trans_eq A.2
        omega
      obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.mp hnot
      have hb_le : b.1 ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hbB).2
      let i₀ := idx b.1 hb_le
      have hxi₀ : x i₀ = b := (hidx_val b.1 hb_le).trans (Fin.ext rfl)
      have hsub : (Finset.univ.filter fun i : Fin L ↦ x i ∈ A.1) ⊆ Finset.univ.erase i₀ :=
        fun i hi ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hbA (hxi₀ ▸ h ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ _⟩
      rw [← Finset.sum_filter]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ x i ∈ A.1), avgPair ν j₀ k₀ i
          ≤ ∑ i ∈ Finset.univ.erase i₀, avgPair ν j₀ k₀ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ havg_prob.nonneg i
        _ = 1 - avgPair ν j₀ k₀ i₀ := by
            linarith [Finset.add_sum_erase Finset.univ (avgPair ν j₀ k₀) (Finset.mem_univ i₀),
              havg_prob.sum_eq_one]
        _ ≤ 1 - (ν j₀ + ν k₀) / 2 := sub_le_sub_left (hidx_ge b.1 hb_le) 1
    have hP_nn : ∀ a, 0 ≤ P a := (Optimization.mem_piStdSimplex_iff.mp hP).nonneg
    have hlt_fLR : fLR ℓ P ν < fLR ℓ P (avgPair ν j₀ k₀) :=
      fLR_lt_avgPair hP_nn ν j₀ k₀ (maxOmegaLR_avgPair_le ν j₀ k₀)
        ⟨x, Finset.prod_pos fun i _ ↦ hP_pos (x i), by linarith⟩
    exact (hν_le.trans_lt (hlt_fLR.trans_le
      (fLR_le_fLR_uniformDist hP (avgPair_mem_stdSimplex hν j₀ k₀)))).ne hEq

end OmegaAveragingLR

/-! ### 2. Extremal `P_{q,ℓ,p}` Reduction and Antitonicity -/

section PqlpExtremal

private lemma Pqlp_rev_apply {q ℓ : ℕ} (hℓq : ℓ < q) (p : ℝ) (i : Fin q) :
    (Pqlp q ℓ p ∘ Fin.revPerm) i =
      if i.1 < ℓ then p / (ℓ : ℝ) else (1 - p) / ((q : ℝ) - (ℓ : ℝ)) := by
  have hiq := i.isLt
  simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev, Pqlp_apply]
  by_cases hi : i.1 < ℓ <;> split_ifs with h <;> first | rfl | omega

private lemma decSort_Pqlp {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) {p : ℝ}
    (hp : (ℓ : ℝ) / (q : ℝ) ≤ p) :
    TauCeti.decSort (Pqlp q ℓ p) = Pqlp q ℓ p ∘ Fin.revPerm := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqℓpos : (0 : ℝ) < (q : ℝ) - ℓ := by
    have : (ℓ : ℝ) < q := Nat.cast_lt.mpr hℓq; linarith
  have hle : (1 - p) / ((q : ℝ) - ℓ) ≤ p / ℓ := by
    rw [div_le_div_iff₀ hqℓpos hℓpos]; linarith [(div_le_iff₀ hqpos).mp hp]
  have hanti : Antitone (Pqlp q ℓ p ∘ Fin.revPerm) := fun i j hij ↦ by
    rw [Pqlp_rev_apply hℓq, Pqlp_rev_apply hℓq]
    by_cases hi : i.1 < ℓ <;> by_cases hj : j.1 < ℓ
    · simp [hi, hj]
    · simp [hi, hj, hle]
    · exact absurd (Fin.le_def.mp hij) (by omega)
    · simp [hi, hj]
  rw [← TauCeti.decSort_comp_perm (Pqlp q ℓ p) Fin.revPerm]
  exact TauCeti.decSort_eq_self_of_antitone hanti

private lemma prefixSum_Pqlp {q ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hkq : k ≤ q) {p : ℝ}
    (hp : (ℓ : ℝ) / (q : ℝ) ≤ p) :
    TauCeti.prefixSum k (TauCeti.decSort (Pqlp q ℓ p)) =
      if k ≤ ℓ then (k : ℝ) * (p / (ℓ : ℝ))
      else p + ((k : ℝ) - (ℓ : ℝ)) * ((1 - p) / ((q : ℝ) - (ℓ : ℝ))) := by
  rw [decSort_Pqlp hℓ hℓq hp, TauCeti.prefixSum_def]
  simp_rw [Pqlp_rev_apply hℓq]
  by_cases hkℓ : k ≤ ℓ
  · have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin q ↦ i.1 < k),
        (if i.1 < ℓ then p / (ℓ : ℝ) else (1 - p) / ((q : ℝ) - ℓ)) = p / (ℓ : ℝ) := fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2.trans_le hkℓ]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_fin_filter_lt hkq, nsmul_eq_mul]
    simp [hkℓ]
  · have hℓk : ℓ < k := Nat.lt_of_not_ge hkℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let F1 := Finset.univ.filter fun i : Fin q ↦ i.1 < ℓ
    let F2 := Finset.univ.filter fun i : Fin q ↦ ℓ ≤ i.1 ∧ i.1 < k
    have hpart : (Finset.univ.filter fun i : Fin q ↦ i.1 < k) = F1 ∪ F2 := by
      ext i; simp only [F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint F1 F2 := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [F1, F2, Finset.mem_filter] at hi1 hi2; omega
    have h1 : ∑ i ∈ F1, (if i.1 < ℓ then p / (ℓ : ℝ) else (1 - p) / ((q : ℝ) - ℓ)) = p := by
      have hc : ∀ i ∈ F1, (if i.1 < ℓ then p / (ℓ : ℝ) else (1 - p) / ((q : ℝ) - ℓ)) =
          p / (ℓ : ℝ) := fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_fin_filter_lt hℓq.le, nsmul_eq_mul,
        mul_div_cancel₀ _ hℓ0]
    have h2 : ∑ i ∈ F2, (if i.1 < ℓ then p / (ℓ : ℝ) else (1 - p) / ((q : ℝ) - ℓ)) =
        ((k : ℝ) - ℓ) * ((1 - p) / ((q : ℝ) - ℓ)) := by
      have hc : ∀ i ∈ F2, (if i.1 < ℓ then p / (ℓ : ℝ) else (1 - p) / ((q : ℝ) - ℓ)) =
          (1 - p) / ((q : ℝ) - ℓ) := fun i hi ↦ by
        simp [show ¬ i.1 < ℓ by have := (Finset.mem_filter.mp hi).2; omega]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_fin_filter_Ico hkq, nsmul_eq_mul,
        Nat.cast_sub hℓk.le]
    rw [hpart, Finset.sum_union hdisj, h1, h2]; simp [hkℓ]

private lemma majorizedBy_Pqlp_of_le {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) {p₁ p₂ : ℝ}
    (hp₁ : (ℓ : ℝ) / (q : ℝ) ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    TauCeti.MajorizedBy (Pqlp q ℓ p₁) (Pqlp q ℓ p₂) := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hqℓpos : (0 : ℝ) < (q : ℝ) - ℓ := by
    have : (ℓ : ℝ) < q := Nat.cast_lt.mpr hℓq; linarith
  have h1 := isProbDist_Pqlp hℓ hℓq (le_trans (by positivity) hp₁) (hp₁₂.trans hp₂)
  have h2 := isProbDist_Pqlp hℓ hℓq (le_trans (by positivity) (hp₁.trans hp₁₂)) hp₂
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, by rw [h1.sum_eq_one, h2.sum_eq_one]⟩
  by_cases hkq : q ≤ k
  · rw [TauCeti.prefixSum_of_le hkq, TauCeti.prefixSum_of_le hkq, TauCeti.sum_decSort,
      TauCeti.sum_decSort, h1.sum_eq_one, h2.sum_eq_one]
  · have hk : k < q := lt_of_not_ge hkq
    rw [prefixSum_Pqlp hℓ hℓq hk.le hp₁, prefixSum_Pqlp hℓ hℓq hk.le (hp₁.trans hp₁₂)]
    split_ifs with hkℓ
    · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp₁₂ hℓpos.le)
        (Nat.cast_nonneg k)
    · have hid : ∀ p : ℝ, p + ((k : ℝ) - ℓ) * ((1 - p) / ((q : ℝ) - ℓ)) =
          1 - ((q : ℝ) - k) * ((1 - p) / ((q : ℝ) - ℓ)) := fun p ↦ by
        field_simp [hqℓpos.ne']; ring
      rw [hid p₁, hid p₂]
      refine sub_le_sub_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_sub_left hp₁₂ 1) hqℓpos.le) ?_) 1
      exact sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr hk.le)

/-- Antitonicity of `p ↦ fLR ℓ (Pqlp q ℓ p) (uniformDist L)` on `[ℓ / q, 1]`
(`list-rec-function-property.tex`). -/
theorem fLR_Pqlp_antitoneOn {q ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : 1 ≤ L) :
    AntitoneOn (fun p ↦ fLR ℓ (Pqlp q ℓ p) (uniformDist L)) (Set.Icc ((ℓ : ℝ) / (q : ℝ)) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  have hschur := TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_sum_plurL q ℓ L)
    (isProbDist_Pqlp hℓ hℓq (le_trans (by positivity) hp₁.1) hp₁.2).nonneg
    (isProbDist_Pqlp hℓ hℓq (le_trans (by positivity) hp₂.1) hp₂.2).nonneg
    (majorizedBy_Pqlp_of_le hℓ hℓq hp₁.1 hp₁₂ hp₂.2)
  dsimp only
  rw [fLR_uniformDist_eq hℓq.le hL, fLR_uniformDist_eq hℓq.le hL]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hschur (by positivity)) 1

private lemma antitone_block_sum_le {q : ℕ} {f : Fin q → ℝ} (hf : Antitone f)
    {a k b : ℕ} (hak : a ≤ k) (hkb : k ≤ b) (hb : b ≤ q) :
    ((k - a : ℕ) : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < b), f i ≤
      ((b - a : ℕ) : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < k), f i := by
  rcases eq_or_lt_of_le hkb with rfl | hlt
  · exact le_rfl
  · let F1 := Finset.univ.filter fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < k
    let F2 := Finset.univ.filter fun i : Fin q ↦ k ≤ i.1 ∧ i.1 < b
    let F12 := Finset.univ.filter fun i : Fin q ↦ a ≤ i.1 ∧ i.1 < b
    let km : Fin q := ⟨k, hlt.trans_le hb⟩
    have hsplit : ∑ i ∈ F12, f i = ∑ i ∈ F1, f i + ∑ i ∈ F2, f i := by
      have hU : F12 = F1 ∪ F2 := by
        ext i; simp only [F12, F1, F2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]; omega
      have hD : Disjoint F1 F2 := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        simp only [F1, F2, Finset.mem_filter] at hi1 hi2; omega
      rw [hU, Finset.sum_union hD]
    have h1 : ((k - a : ℕ) : ℝ) * f km ≤ ∑ i ∈ F1, f i := by
      have hc := Finset.card_nsmul_le_sum F1 f (f km) fun i hi ↦
        hf (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hi).2; dsimp [km]; omega))
      rwa [card_fin_filter_Ico (hkb.trans hb), nsmul_eq_mul] at hc
    have h2 : ∑ i ∈ F2, f i ≤ ((b - k : ℕ) : ℝ) * f km := by
      have hc := Finset.sum_le_card_nsmul F2 f (f km) fun i hi ↦
        hf (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hi).2; dsimp [km]; omega))
      rwa [card_fin_filter_Ico hb, nsmul_eq_mul] at hc
    have hcard : ((b - a : ℕ) : ℝ) = ((k - a : ℕ) : ℝ) + ((b - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : b - a = (k - a) + (b - k))
    have hm1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (k - a))
    have hm2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (b - k))
    change ((k - a : ℕ) : ℝ) * ∑ i ∈ F12, f i ≤ ((b - a : ℕ) : ℝ) * ∑ i ∈ F1, f i
    rw [hsplit, hcard]; linarith

private lemma majorizedBy_Pqlp {q ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q)
    {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q)) :
    let _ : Nonempty (LSet q ℓ) := by
      obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
        (by simpa using hℓq.le)
      exact ⟨⟨A, hA.2⟩⟩
    TauCeti.MajorizedBy
      (Pqlp q ℓ (Finset.univ.sup' Finset.univ_nonempty fun A : LSet q ℓ ↦ ∑ x ∈ A.1, P x)) P := by
  intro inst
  let p := Finset.univ.sup' Finset.univ_nonempty fun A : LSet q ℓ ↦ ∑ x ∈ A.1, P x
  have hP_prob := Optimization.mem_piStdSimplex_iff.mp hP
  have hp_mem := sup_lSet_sum_mem_Icc hℓ hℓq.le hP
  have hp_prob := isProbDist_Pqlp hℓ hℓq (le_trans (by positivity) hp_mem.1) hp_mem.2
  have hp_pref : TauCeti.prefixSum ℓ (TauCeti.decSort P) = p := by
    refine le_antisymm ?_ (Finset.sup'_le _ _ fun A _ ↦
      (TauCeti.sum_le_prefixSum_decSort P A.1).trans_eq (by rw [A.2]))
    let S : Finset (Fin q) :=
      (Finset.univ.filter fun i : Fin q ↦ i.1 < ℓ).map (Tuple.sortDesc P).toEmbedding
    have hS_card : S.card = ℓ := by
      rw [Finset.card_map, card_fin_filter_lt hℓq.le]
    have hsum_S : TauCeti.prefixSum ℓ (TauCeti.decSort P) = ∑ a ∈ S, P a := by
      rw [TauCeti.prefixSum_def, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
    exact hsum_S ▸ Finset.le_sup' (f := fun A : LSet q ℓ ↦ ∑ a ∈ A.1, P a)
      (Finset.mem_univ ⟨S, hS_card⟩)
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_,
    by rw [hp_prob.sum_eq_one, hP_prob.sum_eq_one]⟩
  by_cases hkq : q ≤ k
  · rw [TauCeti.prefixSum_of_le hkq, TauCeti.prefixSum_of_le hkq, TauCeti.sum_decSort,
      TauCeti.sum_decSort, hp_prob.sum_eq_one, hP_prob.sum_eq_one]
  · have hk : k < q := lt_of_not_ge hkq
    rw [prefixSum_Pqlp hℓ hℓq hk.le hp_mem.1]
    split_ifs with hkℓ
    · have hblk := antitone_block_sum_le (TauCeti.decSort_antitone P) (Nat.zero_le k) hkℓ hℓq.le
      simp only [Nat.sub_zero, zero_le, true_and] at hblk
      rw [← TauCeti.prefixSum_def, ← TauCeti.prefixSum_def, hp_pref] at hblk
      have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
      rw [mul_div_assoc', div_le_iff₀ hℓpos]
      linarith
    · have hℓk : ℓ < k := Nat.lt_of_not_ge hkℓ
      have hblk := antitone_block_sum_le (TauCeti.decSort_antitone P) hℓk.le hk.le le_rfl
      have hsum_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ ℓ ≤ i.1 ∧ i.1 < q),
          TauCeti.decSort P i = 1 - p := by
        have hF : Finset.univ.filter (fun i : Fin q ↦ ℓ ≤ i.1 ∧ i.1 < q) =
            Finset.univ.filter (fun i : Fin q ↦ ¬ i.1 < ℓ) := by
          ext i; have := i.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hF]
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q))
          (fun i : Fin q ↦ i.1 < ℓ) (TauCeti.decSort P)
        rw [← TauCeti.prefixSum_def, hp_pref, TauCeti.sum_decSort, hP_prob.sum_eq_one] at hsplit
        linarith
      have hsum_mid : ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ ℓ ≤ i.1 ∧ i.1 < k),
          TauCeti.decSort P i = TauCeti.prefixSum k (TauCeti.decSort P) - p := by
        have hU : Finset.univ.filter (fun i : Fin q ↦ i.1 < k) =
            (Finset.univ.filter (fun i : Fin q ↦ i.1 < ℓ)) ∪
              Finset.univ.filter (fun i : Fin q ↦ ℓ ≤ i.1 ∧ i.1 < k) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hD : Disjoint (Finset.univ.filter fun i : Fin q ↦ i.1 < ℓ)
            (Finset.univ.filter fun i : Fin q ↦ ℓ ≤ i.1 ∧ i.1 < k) :=
          Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
            simp only [Finset.mem_filter] at hi1 hi2; omega
        have hsp : TauCeti.prefixSum k (TauCeti.decSort P) =
            TauCeti.prefixSum ℓ (TauCeti.decSort P) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ ℓ ≤ i.1 ∧ i.1 < k),
                TauCeti.decSort P i := by
          rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, hU, Finset.sum_union hD]
        linarith
      rw [hsum_tail, hsum_mid, Nat.cast_sub hℓk.le, Nat.cast_sub hℓq.le] at hblk
      have hqℓpos : (0 : ℝ) < (q : ℝ) - ℓ := by
        have : (ℓ : ℝ) < q := Nat.cast_lt.mpr hℓq; linarith
      have hdiv : ((k : ℝ) - ℓ) * ((1 - p) / ((q : ℝ) - ℓ)) ≤
          TauCeti.prefixSum k (TauCeti.decSort P) - p := by
        rw [mul_div_assoc', div_le_iff₀ hqℓpos]; linarith
      linarith

/-- Extremal reduction `fLR ℓ P (uniformDist L) ≤ fLR ℓ (Pqlp q ℓ p) (uniformDist L)` where
`p = sup_{|A|=ℓ} ∑_{x ∈ A} P x`
(`list-rec-function-property.tex`). -/
theorem fLR_le_fLR_Pqlp {q ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : 1 ≤ L)
    {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q)) :
    let _ : Nonempty (LSet q ℓ) := by
      obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
        (by simpa using hℓq.le)
      exact ⟨⟨A, hA.2⟩⟩
    fLR ℓ P (uniformDist L) ≤
      fLR ℓ (Pqlp q ℓ (Finset.univ.sup' Finset.univ_nonempty fun A : LSet q ℓ ↦ ∑ x ∈ A.1, P x))
        (uniformDist L) := by
  intro inst
  let p := Finset.univ.sup' Finset.univ_nonempty fun A : LSet q ℓ ↦ ∑ x ∈ A.1, P x
  have hp_mem := sup_lSet_sum_mem_Icc hℓ hℓq.le hP
  have hschur := TauCeti.isSchurConvexOn_iff.mp (isSchurConvexOn_sum_plurL q ℓ L)
    (isProbDist_Pqlp hℓ hℓq (le_trans (by positivity) hp_mem.1) hp_mem.2).nonneg
    (Optimization.mem_piStdSimplex_iff.mp hP).nonneg (majorizedBy_Pqlp hℓ hℓq hP)
  rw [fLR_uniformDist_eq hℓq.le hL, fLR_uniformDist_eq hℓq.le hL]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hschur (by positivity)) 1

end PqlpExtremal

/-! ### 3. Code-Level Markov Gap Bound -/

section MarkovGap

private lemma avgRadLR_le_one_sub_inv_mul_sum_maxOmegaLR {q n ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hℓq : ℓ ≤ q)
    (hn : 0 < n) {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (c : Fin L → Fin n → Fin q) :
    avgRadLR ω (phiLRVec ℓ ∘ c) ≤
      1 - (n : ℝ)⁻¹ * ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j) := by
  classical
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  have hmax_ex : ∀ j : Fin n, ∃ A : LSet q ℓ,
      (∑ i : Fin L, if c i j ∈ A.1 then ω i else 0) = maxOmegaLR ℓ ω (fun i ↦ c i j) := fun j ↦ by
    obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun A : LSet q ℓ ↦ ∑ i : Fin L, if c i j ∈ A.1 then ω i else 0)
    rw [maxOmegaLR_def]; simp only [hℓq, dite_true]; exact ⟨A, hA.symm⟩
  choose AStar hAStar using hmax_ex
  let yStar : Fin n → LSet q ℓ → ℝ := fun j ↦ Pi.single (AStar j) (1 : ℝ)
  have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
  have hobj : ∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) yStar =
      (n : ℝ) - ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j) := by
    have hterm : ∀ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) yStar =
        ∑ j : Fin n, (ω i - if c i j ∈ (AStar j).1 then ω i else 0) := fun i ↦ by
      dsimp only [Function.comp_apply]; rw [dLRSimplexVec_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [phiLRVec_apply]; dsimp only [yStar]; rw [dLRSimplex_phiLR_single hℓ]; split_ifs <;> ring
    simp_rw [hterm]; rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_sub_distrib, hω_prob.sum_eq_one, hAStar]]
    simp [Finset.sum_sub_distrib]
  have hbdd : BddBelow ((fun y : Fin n → LSet q ℓ → ℝ ↦
      ∑ i : Fin L, ω i * dLRSimplexVec ((phiLRVec ℓ ∘ c) i) y) ''
        simplexBlockSet n (LSet q ℓ)) := ⟨0, by
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω_prob.nonneg i) (Finset.sum_nonneg fun j _ ↦ by
      rw [Function.comp_apply, phiLRVec_apply]
      exact dLRSimplex_phiLR_nonneg hℓ _ (mem_simplexBlockSet_iff.mp hy j))⟩
  have hle : avgRadLR ω (phiLRVec ℓ ∘ c) ≤
      (n : ℝ)⁻¹ * ((n : ℝ) - ∑ j : Fin n, maxOmegaLR ℓ ω (fun i ↦ c i j)) := by
    rw [avgRadLR_def, ← hobj]
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨yStar,
      mem_simplexBlockSet_iff.mpr fun j ↦ Optimization.single_mem_piStdSimplex _, rfl⟩)
      (by positivity)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simpa [mul_sub, inv_mul_cancel₀ hn0] using hle

/-- Code-level Markov gap bound for list-recovery (`list-rec-end.tex`, Case 1):
if `radCodeLR C ℓ ≤ 1 - ℓ / q - δ` with `0 < δ ≤ 1 - ℓ / q`, then for any `ω ∈ Δ([L])` the
expected weighted average `ℓ`-radius of a uniform `L`-tuple in `C` is at most
`pStarLR q ℓ L - gap` where `gap = (δ / 2) * (pStarLR q ℓ L - fLR ℓ (Pqlp q ℓ (ℓ / q + δ / 2))
(uniformDist L)) > 0`. -/
theorem expect_avgRadLR_le_gap_of_radCodeLR {q n L ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : ℓ < L) (hn : 0 < n)
    (C : Finset (Fin n → Fin q)) (hC : C.Nonempty)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 - (ℓ : ℝ) / (q : ℝ))
    (hrad : radCodeLR C ℓ ≤ 1 - (ℓ : ℝ) / (q : ℝ) - δ) :
    let gap := (δ / 2) *
      (pStarLR q ℓ L - fLR ℓ (Pqlp q ℓ ((ℓ : ℝ) / (q : ℝ) + δ / 2)) (uniformDist L))
    0 < gap ∧
      (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRadLR ω (phiLRVec ℓ ∘ (fun i ↦ (c i).1)) ≤
        pStarLR q ℓ L - gap := by
  classical
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨A₀, hA₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin q)))
    (by simpa using hℓq.le)
  let _ : Nonempty (LSet q ℓ) := ⟨⟨A₀, hA₀.2⟩⟩
  let p₀ : ℝ := (ℓ : ℝ) / (q : ℝ) + δ / 2
  have hgap_pos : 0 < (δ / 2) * (pStarLR q ℓ L - fLR ℓ (Pqlp q ℓ p₀) (uniformDist L)) :=
    mul_pos (by positivity) (sub_pos.mpr (fLR_Pqlp_lt_pStarLR hℓ hℓq hL (p := p₀)
      (by dsimp [p₀]; linarith) (by dsimp [p₀]; linarith)))
  refine ⟨hgap_pos, ?_⟩
  let P : Fin n → Fin q → ℝ := fun j a ↦
    (C.card : ℝ)⁻¹ * ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ)
  have hP_mem : ∀ j : Fin n, P j ∈ Optimization.piStdSimplex (Fin q) := fun j ↦ by
    rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun a ↦ by positivity, ?_⟩
    have hsum : ∑ a : Fin q, ((C.filter fun w : Fin n → Fin q ↦ w j = a).card : ℝ) =
        (C.card : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Fin q ↦ w j)
        (s := C) (t := (Finset.univ : Finset (Fin q))) (fun _ _ ↦ Finset.mem_univ _)).symm
    dsimp only [P]; rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hCpos.ne']
  have hcol_expect : ∀ j : Fin n,
      (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmegaLR ℓ ω (fun i ↦ (c i).1 j) =
        ∑ x : Fin L → Fin q, (∏ i : Fin L, P j (x i)) * maxOmegaLR ℓ ω x := fun j ↦ by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin L → C))
      (fun c ↦ (fun i ↦ (c i).1 j)) (fun c ↦ maxOmegaLR ℓ ω (fun i ↦ (c i).1 j))]
    have hfib : ∀ x : Fin L → Fin q,
        (∑ c ∈ Finset.univ.filter (fun c : Fin L → C ↦ (fun i ↦ (c i).1 j) = x),
          maxOmegaLR ℓ ω (fun i ↦ (c i).1 j)) =
        (∏ i : Fin L, ((C.filter fun w : Fin n → Fin q ↦ w j = x i).card : ℝ)) *
          maxOmegaLR ℓ ω x := fun x ↦ by
      rw [Finset.sum_congr rfl (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      let e : {c : Fin L → C // (fun i ↦ (c i).1 j) = x} ≃
          ∀ i : Fin L, {w : Fin n → Fin q // w ∈ C.filter fun w' ↦ w' j = x i} :=
        { toFun := fun c i ↦ ⟨(c.1 i).1, Finset.mem_filter.mpr ⟨(c.1 i).2, congrFun c.2 i⟩⟩
          invFun := fun f ↦ ⟨fun i ↦ ⟨(f i).1, (Finset.mem_filter.mp (f i).2).1⟩,
            funext fun i ↦ (Finset.mem_filter.mp (f i).2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact_mod_cast (by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
        exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe (C.filter fun w' ↦ w' j = x i))
    simp_rw [hfib, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, show (C.card : ℝ)⁻¹ ^ L = ∏ _i : Fin L, (C.card : ℝ)⁻¹ by simp,
      ← Finset.prod_mul_distrib]
  have h1 : (C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, avgRadLR ω (phiLRVec ℓ ∘ (fun i ↦ (c i).1)) ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, fLR ℓ (P j) ω := by
    have hpt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L → C))) fun c _ ↦
      avgRadLR_le_one_sub_inv_mul_sum_maxOmegaLR hℓ hℓq.le hn hω (fun i ↦ (c i).1)
    have hmul := mul_le_mul_of_nonneg_left hpt (by positivity : (0 : ℝ) ≤ (C.card : ℝ)⁻¹ ^ L)
    refine hmul.trans_eq ?_
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe C, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_comm, mul_sub, Nat.cast_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero L hCpos.ne'),
      show ((C.card : ℝ) ^ L)⁻¹ *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, ∑ c : Fin L → C, maxOmegaLR ℓ ω (fun i ↦ (c i).1 j)) =
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            ((C.card : ℝ)⁻¹ ^ L * ∑ c : Fin L → C, maxOmegaLR ℓ ω (fun i ↦ (c i).1 j)) from by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [inv_pow]; ring]
    simp_rw [hcol_expect, fLR_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hnpos.ne']
  let pj : Fin n → ℝ := fun j ↦
    Finset.univ.sup' Finset.univ_nonempty fun A : LSet q ℓ ↦ ∑ a ∈ A.1, P j a
  have hpj_mem : ∀ j : Fin n, pj j ∈ Set.Icc ((ℓ : ℝ) / (q : ℝ)) 1 := fun j ↦
    sup_lSet_sum_mem_Icc hℓ hℓq.le (hP_mem j)
  have h2 : (n : ℝ)⁻¹ * ∑ j : Fin n, fLR ℓ (P j) ω ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, fLR ℓ (Pqlp q ℓ (pj j)) (uniformDist L) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      (fLR_le_fLR_uniformDist (hP_mem j) hω).trans (fLR_le_fLR_Pqlp hℓ hℓq (by omega) (hP_mem j)))
      (by positivity)
  have hsum_pj : (n : ℝ) * ((ℓ : ℝ) / (q : ℝ) + δ) ≤ ∑ j : Fin n, pj j := by
    obtain ⟨Y, hY⟩ := exists_radCodeLR_center hℓq.le C
    have hsum_dist : ∑ w ∈ C, (distLR w Y : ℝ) ≤
        (C.card : ℝ) * ((n : ℝ) * (1 - (ℓ : ℝ) / (q : ℝ) - δ)) :=
      (Finset.sum_le_sum fun w hw ↦ (div_le_iff₀' hnpos).mp ((hY w hw).trans hrad)).trans_eq
        (by simp)
    have hdist_sum : ∑ w ∈ C, (distLR w Y : ℝ) =
        (C.card : ℝ) * ((n : ℝ) - ∑ j : Fin n, ∑ a ∈ (Y j).1, P j a) := by
      have hrw : ∀ w, (distLR w Y : ℝ) =
          ∑ j : Fin n, (1 - if w j ∈ (Y j).1 then (1 : ℝ) else 0) := fun w ↦ by
        rw [distLR_def, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      simp_rw [hrw]; rw [Finset.sum_comm]
      have hcol : ∀ j : Fin n, (∑ w ∈ C, (1 - if w j ∈ (Y j).1 then (1 : ℝ) else 0)) =
          (C.card : ℝ) * (1 - ∑ a ∈ (Y j).1, P j a) := fun j ↦ by
        have hfib : ∑ w ∈ C, (if w j ∈ (Y j).1 then (1 : ℝ) else 0) =
            (C.card : ℝ) * ∑ a ∈ (Y j).1, P j a := by
          have h1 : ∀ w : Fin n → Fin q, (if w j ∈ (Y j).1 then (1 : ℝ) else 0) =
              ∑ a ∈ (Y j).1, if w j = a then (1 : ℝ) else 0 := fun w ↦ by simp
          simp_rw [h1]; rw [Finset.sum_comm]
          dsimp only [P]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one,
            Nat.cast_zero]
          rw [← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hfib, mul_sub, mul_one]
      simp_rw [hcol, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hdist_sum] at hsum_dist
    have hle_sum := le_of_mul_le_mul_left hsum_dist hCpos
    exact (show (n : ℝ) * ((ℓ : ℝ) / (q : ℝ) + δ) ≤ ∑ j : Fin n, ∑ a ∈ (Y j).1, P j a by
      linarith).trans (Finset.sum_le_sum fun j _ ↦
        Finset.le_sup' (f := fun A : LSet q ℓ ↦ ∑ a ∈ A.1, P j a) (Finset.mem_univ (Y j)))
  let G := Finset.univ.filter fun j : Fin n ↦ p₀ ≤ pj j
  have hG_card : (n : ℝ) * (δ / 2) ≤ (G.card : ℝ) := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ G) (f := pj)
    have hG1 : ∑ j ∈ G, pj j ≤ (G.card : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ (hpj_mem j).2).trans_eq (by simp)
    have hG2 : ∑ j ∈ Finset.univ \ G, pj j ≤ ((n : ℝ) - G.card) * p₀ :=
      (Finset.sum_le_sum fun j hj ↦ le_of_not_ge fun hp ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)).trans_eq (by
          rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ G),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by simpa using Finset.card_le_univ G)])
    have hcomb : (n : ℝ) * (δ / 2) ≤ (G.card : ℝ) * (1 - p₀) := by
      have hsplit_p : (n : ℝ) * ((ℓ : ℝ) / (q : ℝ) + δ) =
          (n : ℝ) * p₀ + (n : ℝ) * (δ / 2) := by dsimp only [p₀]; ring
      have hlin : (G.card : ℝ) + ((n : ℝ) - G.card) * p₀ =
          (n : ℝ) * p₀ + (G.card : ℝ) * (1 - p₀) := by ring
      linarith
    have hp₀_nn : 0 ≤ p₀ := by dsimp [p₀]; positivity
    exact hcomb.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))
  let M := pStarLR q ℓ L
  let m := fLR ℓ (Pqlp q ℓ p₀) (uniformDist L)
  have hM_eq : M = fLR ℓ (Pqlp q ℓ ((ℓ : ℝ) / (q : ℝ))) (uniformDist L) := by
    dsimp only [M]; rw [Pqlp_div_eq_uniformDist hℓ hℓq, fLR_uniformDist_uniformDist]
  have hp₀_mem : p₀ ∈ Set.Icc ((ℓ : ℝ) / (q : ℝ)) 1 := ⟨by dsimp [p₀]; linarith,
    by dsimp [p₀]; linarith⟩
  have hℓq_mem : (ℓ : ℝ) / (q : ℝ) ∈ Set.Icc ((ℓ : ℝ) / (q : ℝ)) 1 :=
    ⟨le_rfl, (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hℓq.le)⟩
  have hanti := fLR_Pqlp_antitoneOn hℓ hℓq (L := L) (by omega)
  have hsum_f : ∑ j : Fin n, fLR ℓ (Pqlp q ℓ (pj j)) (uniformDist L) ≤
      (n : ℝ) * M - (G.card : ℝ) * (M - m) := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ G)
      (f := fun j ↦ fLR ℓ (Pqlp q ℓ (pj j)) (uniformDist L))
    have hG_le : ∑ j ∈ G, fLR ℓ (Pqlp q ℓ (pj j)) (uniformDist L) ≤ (G.card : ℝ) * m :=
      (Finset.sum_le_sum fun j hj ↦
        hanti hp₀_mem (hpj_mem j) (Finset.mem_filter.mp hj).2).trans_eq
        (by dsimp only [m]; simp only [Finset.sum_const, nsmul_eq_mul]; rfl)
    have hc_le : ∑ j ∈ Finset.univ \ G, fLR ℓ (Pqlp q ℓ (pj j)) (uniformDist L) ≤
        ((n : ℝ) - (G.card : ℝ)) * M :=
      (Finset.sum_le_sum fun j _ ↦
        (hanti hℓq_mem (hpj_mem j) (hpj_mem j).1).trans_eq hM_eq.symm).trans_eq (by
          rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ G),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by simpa using Finset.card_le_univ G)])
    linarith
  have hMm_pos : 0 < M - m := by
    rcases mul_pos_iff.mp hgap_pos with ⟨_, hm⟩ | ⟨hneg, _⟩ <;> [exact hm; linarith]
  have hbound : (n : ℝ)⁻¹ * ∑ j : Fin n, fLR ℓ (Pqlp q ℓ (pj j)) (uniformDist L) ≤
      pStarLR q ℓ L - (δ / 2) * (pStarLR q ℓ L - fLR ℓ (Pqlp q ℓ p₀) (uniformDist L)) := by
    have hmul := mul_le_mul_of_nonneg_left (by nlinarith :
        ∑ j : Fin n, fLR ℓ (Pqlp q ℓ (pj j)) (uniformDist L) ≤
          (n : ℝ) * M - ((n : ℝ) * (δ / 2)) * (M - m))
      (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
    refine hmul.trans_eq ?_
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]
  exact h1.trans (h2.trans hbound)

end MarkovGap

end Papers.arxiv_2309_01800
