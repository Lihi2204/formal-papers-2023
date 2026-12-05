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

public import PaperLib.Analysis.Convex.SchurConcave
public import Papers.arxiv_2309_01800.Defs
public import Papers.arxiv_2309_01800.SimplexDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coordinate Averaging and Unique Uniform Maximization of `f(P, ω)`

This module formalizes the first part of Section 3.2 (`list-dec-function-props.tex`) of
`arXiv:2309.01800v1`, showing that `ω ↦ fLD P ω` is maximized at `uniformDist L` (uniquely
when `3 ≤ q`, `2 ≤ L`, and `∀ x, 0 < P x`), and evaluating `fLD (uniformDist q) (uniformDist L)`:

1. **Coordinate averaging and maximization in `ω`**: `avgPair`, `avgSubset`,
   `fLD_le_avgPair`, `fLD_lt_avgPair`, `fLD_le_avgSubset`, `fLD_le_fLD_uniformDist`, and
   `fLD_eq_fLD_uniformDist_iff`.
2. **Uniform-uniform evaluation**: `fLD_uniformDist_uniformDist`.

Schur-convexity, concavity of `p ↦ fLD (Pqp q p) (uniformDist L)`, and the code-level
expectation bound continue in
`Papers.arxiv_2309_01800.ListDecConcavity`.

## Main declarations

- `avgPair`, `avgSubset`, `avgPair_mem_stdSimplex`, `avgSubset_mem_stdSimplex`, `avgSubset_univ`.
- `fLD_le_avgPair`, `fLD_lt_avgPair`, `fLD_le_avgSubset`, `fLD_le_fLD_uniformDist`,
  `fLD_eq_fLD_uniformDist_iff`, `fLD_uniformDist_uniformDist`.

## Source correspondence

- `list-dec-function-props.tex`:
  `\label{lem:criterion-for-increase}`, and the uniform identity of `\label{prop:schur_convex}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2309_01800

/-! ### 1. Coordinate Averaging and Maximization in `ω` -/

section OmegaAveraging

/-- Weight vector obtained from `ω` by averaging coordinates `a` and `b`. -/
noncomputable def avgPair {L : ℕ} (ω : Fin L → ℝ) (a b : Fin L) : Fin L → ℝ :=
  fun i ↦ if i = a ∨ i = b then (ω a + ω b) / 2 else ω i

theorem avgPair_def {L : ℕ} (ω : Fin L → ℝ) (a b : Fin L) :
    avgPair ω a b = fun i ↦ if i = a ∨ i = b then (ω a + ω b) / 2 else ω i := rfl

@[simp, grind =]
theorem avgPair_apply {L : ℕ} (ω : Fin L → ℝ) (a b i : Fin L) :
    avgPair ω a b i = if i = a ∨ i = b then (ω a + ω b) / 2 else ω i := rfl

theorem avgPair_self {L : ℕ} (ω : Fin L → ℝ) (a : Fin L) : avgPair ω a a = ω := by
  ext i
  rw [avgPair_apply]
  split_ifs with h
  · rcases h with rfl | rfl <;> ring
  · rfl

theorem avgPair_comm {L : ℕ} (ω : Fin L → ℝ) (a b : Fin L) : avgPair ω a b = avgPair ω b a := by
  ext i
  simp only [avgPair_apply, or_comm, add_comm]

theorem avgPair_eq_half_add_swap {L : ℕ} (ω : Fin L → ℝ) (a b : Fin L) :
    avgPair ω a b = (1 / 2 : ℝ) • ω + (1 / 2 : ℝ) • (ω ∘ Equiv.swap a b) := by
  ext i
  simp only [avgPair_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  by_cases ha : i = a
  · subst ha; simp [Equiv.swap_apply_left]; ring
  · by_cases hb : i = b
    · subst hb; simp [Equiv.swap_apply_right]; ring
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]; ring

theorem avgPair_mem_stdSimplex {L : ℕ} {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    (a b : Fin L) : avgPair ω a b ∈ Optimization.piStdSimplex (Fin L) := by
  rw [avgPair_eq_half_add_swap]
  have hswap : ω ∘ Equiv.swap a b ∈ Optimization.piStdSimplex (Fin L) := by
    rw [Optimization.mem_piStdSimplex_iff] at hω ⊢
    exact hω.comp_equiv (Equiv.swap a b)
  exact Optimization.convex_piStdSimplex hω hswap (by norm_num) (by norm_num) (by norm_num)

/-- Weight vector obtained from `ω` by averaging all coordinates in `S`. -/
noncomputable def avgSubset {L : ℕ} (S : Finset (Fin L)) (ω : Fin L → ℝ) : Fin L → ℝ :=
  fun i ↦ if i ∈ S then (∑ j ∈ S, ω j) / (S.card : ℝ) else ω i

theorem avgSubset_def {L : ℕ} (S : Finset (Fin L)) (ω : Fin L → ℝ) :
    avgSubset S ω = fun i ↦ if i ∈ S then (∑ j ∈ S, ω j) / (S.card : ℝ) else ω i := rfl

@[simp, grind =]
theorem avgSubset_apply {L : ℕ} (S : Finset (Fin L)) (ω : Fin L → ℝ) (i : Fin L) :
    avgSubset S ω i = if i ∈ S then (∑ j ∈ S, ω j) / (S.card : ℝ) else ω i := rfl

theorem avgSubset_mem_stdSimplex {L : ℕ} (S : Finset (Fin L)) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    avgSubset S ω ∈ Optimization.piStdSimplex (Fin L) := by
  rw [Optimization.mem_piStdSimplex_iff] at hω
  rw [Optimization.mem_piStdSimplex_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [avgSubset_apply]
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hω.nonneg j) (Nat.cast_nonneg _)
    · exact hω.nonneg i
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L)) (fun i ↦ i ∈ S)]
    have hS : Finset.univ.filter (fun i : Fin L ↦ i ∈ S) = S := by ext; simp
    have hc : Finset.univ.filter (fun i : Fin L ↦ i ∉ S) = Finset.univ \ S := by ext; simp
    rw [hS, hc]
    have h1 : ∑ i ∈ S, avgSubset S ω i = ∑ i ∈ S, ω i := by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      · have hcongr : ∑ i ∈ S, avgSubset S ω i =
            ∑ _i ∈ S, (∑ j ∈ S, ω j) / (S.card : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [avgSubset_apply, hi]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
    have h2 : ∑ i ∈ Finset.univ \ S, avgSubset S ω i = ∑ i ∈ Finset.univ \ S, ω i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [avgSubset_apply, (Finset.mem_sdiff.mp hi).2]
    rw [h1, h2, Finset.sum_sdiff_eq_sub (Finset.subset_univ S), hω.sum_eq_one]
    ring

theorem avgSubset_univ {L : ℕ} {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    avgSubset Finset.univ ω = uniformDist L := by
  ext i
  rw [avgSubset_apply, uniformDist_apply]
  simp only [Finset.mem_univ, ↓reduceIte, (Optimization.mem_piStdSimplex_iff.mp hω).sum_eq_one,
    Finset.card_univ, Fintype.card_fin, one_div]

private lemma maxOmega_avgPair_le {q L : ℕ} (ω : Fin L → ℝ) (a b : Fin L) (x : Fin L → Fin q) :
    maxOmega (avgPair ω a b) x ≤ (maxOmega ω x + maxOmega ω (x ∘ Equiv.swap a b)) / 2 := by
  by_cases hq : 0 < q
  · simp only [maxOmega_def, hq, dite_true]
    refine Finset.sup'_le _ _ fun c _ ↦ ?_
    let σ := Equiv.swap a b
    have hsplit : (∑ i : Fin L, if x i = c then avgPair ω a b i else 0) =
        ((∑ i : Fin L, if x i = c then ω i else 0) +
          ∑ i : Fin L, if x i = c then ω (σ i) else 0) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [avgPair_eq_half_add_swap]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, σ]
      split_ifs <;> ring
    have hswap : (∑ i : Fin L, if x i = c then ω (σ i) else 0) =
        ∑ j : Fin L, if (x ∘ σ) j = c then ω j else 0 := by
      refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
      simp [σ, Equiv.swap_apply_self]
    rw [hsplit, hswap]
    have h1 : (∑ i : Fin L, if x i = c then ω i else 0) ≤
        Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
          (fun d : Fin q ↦ ∑ i : Fin L, if x i = d then ω i else 0) :=
      Finset.le_sup' (fun d : Fin q ↦ ∑ i : Fin L, if x i = d then ω i else 0) (Finset.mem_univ c)
    have h2 : (∑ i : Fin L, if (x ∘ σ) i = c then ω i else 0) ≤
        Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
          (fun d : Fin q ↦ ∑ i : Fin L, if (x ∘ σ) i = d then ω i else 0) :=
      Finset.le_sup' (fun d : Fin q ↦ ∑ i : Fin L, if (x ∘ σ) i = d then ω i else 0)
        (Finset.mem_univ c)
    linarith
  · simp [maxOmega_def, hq]

private lemma sum_prod_mul_avg_maxOmega {q L : ℕ} (P : Fin q → ℝ) (ω : Fin L → ℝ)
    (a b : Fin L) :
    (∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmega ω x) =
      ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) *
        ((maxOmega ω x + maxOmega ω (x ∘ Equiv.swap a b)) / 2) := by
  let e : (Fin L → Fin q) ≃ (Fin L → Fin q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin q) (Equiv.swap a b)
  have hsw : (∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) *
      maxOmega ω (x ∘ Equiv.swap a b)) =
      ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmega ω x := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    have he : e x = x ∘ Equiv.swap a b := by
      ext i
      simp [e, Equiv.piCongrLeft', Equiv.symm_swap]
    have hprod : ∏ i : Fin L, P ((e x) i) = ∏ i : Fin L, P (x i) := by
      rw [he]
      exact Equiv.prod_comp (Equiv.swap a b) (fun i ↦ P (x i))
    rw [← hprod, he]
  have hadd : (∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) *
      ((maxOmega ω x + maxOmega ω (x ∘ Equiv.swap a b)) / 2)) =
      ((∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmega ω x) +
        ∑ x : Fin L → Fin q, (∏ i : Fin L, P (x i)) * maxOmega ω (x ∘ Equiv.swap a b)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  linarith

/-- Averaging any two coordinates of `ω` never decreases `fLD P ω`
(`list-dec-function-props.tex`). -/
theorem fLD_le_avgPair {q L : ℕ} {P : Fin q → ℝ} (hP : ∀ x, 0 ≤ P x) (ω : Fin L → ℝ)
    (a b : Fin L) : fLD P ω ≤ fLD P (avgPair ω a b) := by
  rw [fLD_def, fLD_def, sub_le_sub_iff_left, sum_prod_mul_avg_maxOmega P ω a b]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (maxOmega_avgPair_le ω a b x)
    (Finset.prod_nonneg fun i _ ↦ hP (x i))

/-- Strict increase criterion for coordinate-pair averaging
(`list-dec-function-props.tex`). -/
theorem fLD_lt_avgPair {q L : ℕ} {P : Fin q → ℝ} (hP : ∀ x, 0 ≤ P x) (ω : Fin L → ℝ)
    (a b : Fin L)
    (hstrict : ∃ x : Fin L → Fin q, 0 < (∏ i : Fin L, P (x i)) ∧
      maxOmega (avgPair ω a b) x < (maxOmega ω x + maxOmega ω (x ∘ Equiv.swap a b)) / 2) :
    fLD P ω < fLD P (avgPair ω a b) := by
  rw [fLD_def, fLD_def, sub_lt_sub_iff_left, sum_prod_mul_avg_maxOmega P ω a b]
  obtain ⟨x₀, hx₀_pos, hx₀_lt⟩ := hstrict
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · exact mul_le_mul_of_nonneg_left (maxOmega_avgPair_le ω a b x)
      (Finset.prod_nonneg fun i _ ↦ hP (x i))
  · exact mul_lt_mul_of_pos_left hx₀_lt hx₀_pos

private lemma continuous_maxOmega {q L : ℕ} (x : Fin L → Fin q) :
    Continuous (fun ω : Fin L → ℝ ↦ maxOmega ω x) := by
  classical
  by_cases hq : 0 < q
  · have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hfun : (fun ω : Fin L → ℝ ↦ maxOmega ω x) = fun ω ↦
        Finset.univ.sup' Finset.univ_nonempty fun a : Fin q ↦
          ∑ i : Fin L, if x i = a then ω i else 0 := by
      ext ω
      simp [maxOmega_def, hq]
    rw [hfun]
    have hterm : ∀ a : Fin q,
        Continuous (fun ω : Fin L → ℝ ↦ ∑ i : Fin L, if x i = a then ω i else 0) :=
      fun a ↦ continuous_finsetSum Finset.univ fun i _ ↦ by
        by_cases hi : x i = a
        · simp only [hi, ↓reduceIte]
          exact continuous_apply i
        · simp only [hi, ↓reduceIte]
          exact continuous_const
    have h : ∀ s : Finset (Fin q), (hs : s.Nonempty) →
        Continuous fun ω : Fin L → ℝ ↦ s.sup' hs fun a ↦
          ∑ i : Fin L, if x i = a then ω i else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; simp at hs
      | @insert a s _ ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hs'
        · simpa using hterm a
        · have heq : (fun ω : Fin L → ℝ ↦ (insert a s).sup' (Finset.insert_nonempty a s)
              fun c ↦ ∑ i : Fin L, if x i = c then ω i else 0) = fun ω ↦ max
                (∑ i : Fin L, if x i = a then ω i else 0)
                (s.sup' hs' fun c ↦ ∑ i : Fin L, if x i = c then ω i else 0) := by
            ext ω; exact Finset.sup'_insert hs' _
          rw [heq]
          exact (hterm a).max (ih hs')
    exact h Finset.univ Finset.univ_nonempty
  · simp only [maxOmega_def, hq, dite_false]
    exact continuous_const

private lemma continuous_fLD {q L : ℕ} (P : Fin q → ℝ) :
    Continuous (fun ω : Fin L → ℝ ↦ fLD P ω) := by
  simp only [fLD_def]
  exact continuous_const.sub <| continuous_finsetSum Finset.univ fun x _ ↦
    continuous_const.mul (continuous_maxOmega x)

/-- Averaging out any subset `S` of coordinates never decreases `fLD P ω`
(`list-dec-function-props.tex`). -/
theorem fLD_le_avgSubset {q L : ℕ} {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q))
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L)) (S : Finset (Fin L)) :
    fLD P ω ≤ fLD P (avgSubset S ω) := by
  have hP_nn : ∀ a, 0 ≤ P a := (Optimization.mem_piStdSimplex_iff.mp hP).nonneg
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have heq : avgSubset ∅ ω = ω := by ext i; simp [avgSubset_apply]
    rw [heq]
  let c : ℝ := (∑ j ∈ S, ω j) / (S.card : ℝ)
  let K : Set (Fin L → ℝ) :=
    {ν ∈ Optimization.piStdSimplex (Fin L) | (∀ i ∉ S, ν i = ω i) ∧ fLD P ω ≤ fLD P ν}
  have hK_ne : K.Nonempty := ⟨ω, hω, fun _ _ ↦ rfl, le_rfl⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {ν : Fin L → ℝ | ∀ i ∉ S, ν i = ω i} := by
      have : {ν : Fin L → ℝ | ∀ i ∉ S, ν i = ω i} = ⋂ i ∈ Sᶜ, {ν | ν i = ω i} := by
        ext ν; simp
      rw [this]
      exact isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const
    have h2 : IsClosed {ν : Fin L → ℝ | fLD P ω ≤ fLD P ν} :=
      isClosed_le continuous_const (continuous_fLD P)
    exact (Optimization.isClosed_piStdSimplex (ι := Fin L)).inter (h1.inter h2)
  have hK_compact : IsCompact K :=
    Optimization.isCompact_piStdSimplex.of_isClosed_subset hK_closed fun _ h ↦ h.1
  let J : (Fin L → ℝ) → ℝ := fun ν ↦ ∑ i ∈ S, (ν i - c) ^ 2
  have hJ_cont : Continuous J :=
    continuous_finsetSum S fun i _ ↦ ((continuous_apply i).sub continuous_const).pow 2
  obtain ⟨ν₀, hν₀K, hν₀_min⟩ := hK_compact.exists_isMinOn hK_ne hJ_cont.continuousOn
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
      refine ⟨avgPair_mem_stdSimplex hν₀K.1 a b, fun i hi ↦ ?_, ?_⟩
      · have hia : i ≠ a := fun h ↦ hi (h ▸ haS)
        have hib : i ≠ b := fun h ↦ hi (h ▸ hbS)
        simp only [ν₁, avgPair_apply, hia, hib, or_self, ↓reduceIte]
        exact hν₀K.2.1 i hi
      · exact hν₀K.2.2.trans (fLD_le_avgPair hP_nn ν₀ a b)
    have hJ_lt : J ν₁ < J ν₀ := by
      let S' := (S.erase a).erase b
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      have hJν₁ : J ν₁ = (ν₁ a - c) ^ 2 + (ν₁ b - c) ^ 2 + ∑ i ∈ S', (ν₁ i - c) ^ 2 := by
        simp only [J, S']
        rw [← Finset.add_sum_erase S (fun i ↦ (ν₁ i - c) ^ 2) haS,
          ← Finset.add_sum_erase (S.erase a) (fun i ↦ (ν₁ i - c) ^ 2) hb_er]
        ring
      have hJν₀ : J ν₀ = (ν₀ a - c) ^ 2 + (ν₀ b - c) ^ 2 + ∑ i ∈ S', (ν₀ i - c) ^ 2 := by
        simp only [J, S']
        rw [← Finset.add_sum_erase S (fun i ↦ (ν₀ i - c) ^ 2) haS,
          ← Finset.add_sum_erase (S.erase a) (fun i ↦ (ν₀ i - c) ^ 2) hb_er]
        ring
      have hrest : ∑ i ∈ S', (ν₁ i - c) ^ 2 = ∑ i ∈ S', (ν₀ i - c) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [ν₁, avgPair_apply, hia, hib]
      have hpair : (ν₁ a - c) ^ 2 + (ν₁ b - c) ^ 2 + (ν₀ b - ν₀ a) ^ 2 / 2 =
          (ν₀ a - c) ^ 2 + (ν₀ b - c) ^ 2 := by
        simp only [ν₁, avgPair_apply, true_or, or_true, ↓reduceIte]
        ring
      have hsq_pos : 0 < (ν₀ b - ν₀ a) ^ 2 / 2 := by
        have : ν₀ b - ν₀ a ≠ 0 := sub_ne_zero.mpr hba
        positivity
      linarith
    exact not_lt_of_ge (hν₀_min hν₁_mem) hJ_lt
  have hν₀_eq : ν₀ = avgSubset S ω := by
    ext i
    rw [avgSubset_apply]
    split_ifs with hi
    · exact hν₀_const i hi
    · exact hν₀K.2.1 i hi
  rw [← hν₀_eq]
  exact hν₀K.2.2

/-- For any `P ∈ Δ([q])` and `ω ∈ Δ([L])`, `fLD P ω ≤ fLD P (uniformDist L)`
(`list-dec-function-props.tex`). -/
theorem fLD_le_fLD_uniformDist {q L : ℕ} {P : Fin q → ℝ}
    (hP : P ∈ Optimization.piStdSimplex (Fin q)) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    fLD P ω ≤ fLD P (uniformDist L) := by
  simpa only [avgSubset_univ hω] using fLD_le_avgSubset hP hω Finset.univ

private lemma sum_ite_const_on {L q : ℕ} (T : Finset (Fin L)) (y : Fin L → Fin q)
    (ν : Fin L → ℝ) {c₀ c : Fin q} (hy : ∀ i ∈ T, y i = c₀) :
    (∑ i ∈ T, if y i = c then ν i else 0) = if c₀ = c then ∑ i ∈ T, ν i else 0 := by
  by_cases hc : c₀ = c
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hy i hi, hc]
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [hy i hi, hc]

private lemma maxOmega_eq_sup'_image {q L : ℕ} (hq : 0 < q) (ν : Fin L → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (x : Fin L → Fin q) {T : Finset (Fin q)} (hT : T.Nonempty)
    (hxT : ∀ i, x i ∈ T) :
    maxOmega ν x = T.sup' hT fun c ↦ ∑ i : Fin L, if x i = c then ν i else 0 := by
  simp only [maxOmega_def, hq, dite_true]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun c _ ↦ ?_
    by_cases hc : c ∈ T
    · exact Finset.le_sup' (fun d ↦ ∑ i, if x i = d then ν i else 0) hc
    · have h0 : (∑ i : Fin L, if x i = c then ν i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [ite_eq_right_iff]
          exact fun h ↦ absurd (h ▸ hxT i) hc
      rw [h0]
      obtain ⟨d, hd⟩ := hT
      refine le_trans ?_ (Finset.le_sup' (fun d ↦ ∑ i, if x i = d then ν i else 0) hd)
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hν i; exact le_rfl]
  · refine Finset.sup'_le _ _ fun c _ ↦
      Finset.le_sup' (fun d ↦ ∑ i, if x i = d then ν i else 0) (Finset.mem_univ c)

private lemma exists_fLD_lt_even {q L : ℕ} (hq : 2 ≤ q) (hLeven : Even L)
    {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q)) (hP_pos : ∀ x, 0 < P x)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    {k₀ j₀ : Fin L} (hkj : k₀ ≠ j₀) (hlt : ω k₀ < ω j₀) :
    ∃ ν ∈ Optimization.piStdSimplex (Fin L), fLD P ω < fLD P ν := by
  have hP_nn : ∀ a, 0 ≤ P a := (Optimization.mem_piStdSimplex_iff.mp hP).nonneg
  let S : Finset (Fin L) := Finset.univ \ {k₀, j₀}
  have hS_card_eq : S.card + 2 = L := by
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) {k₀, j₀}
    rw [Finset.univ_inter, Finset.card_pair hkj] at hs
    simpa [S] using hs
  obtain ⟨m, hm⟩ : Even S.card := by obtain ⟨r, hr⟩ := hLeven; exact ⟨r - 1, by omega⟩
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (n := m) (s := S) (by omega)
  let B : Finset (Fin L) := S \ A
  have hBcard : B.card = m := by
    have hs := Finset.card_sdiff_add_card_inter S A
    rw [Finset.inter_eq_right.mpr hAS, hAcard] at hs
    change B.card + m = S.card at hs
    omega
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hAB_eq : A ∪ B = S := Finset.union_sdiff_of_subset hAS
  let ω' := avgSubset S ω
  have hω' : ω' ∈ Optimization.piStdSimplex (Fin L) := avgSubset_mem_stdSimplex S hω
  have hω'_nn : ∀ i, 0 ≤ ω' i := (Optimization.mem_piStdSimplex_iff.mp hω').nonneg
  have hω'_k : ω' k₀ = ω k₀ := by simp [ω', avgSubset_apply, S]
  have hω'_j : ω' j₀ = ω j₀ := by simp [ω', avgSubset_apply, S]
  have hs₀ : ∑ i ∈ A, ω' i = ∑ i ∈ B, ω' i := by
    have hconst : ∀ T ⊆ S, T.card = m →
        ∑ i ∈ T, ω' i = (m : ℝ) * ((∑ j ∈ S, ω j) / (S.card : ℝ)) := fun T hTS hT ↦ by
      have hc : ∑ i ∈ T, ω' i = ∑ _i ∈ T, (∑ j ∈ S, ω j) / (S.card : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [ω', avgSubset_apply, hTS hi]
      rw [hc, Finset.sum_const, hT, nsmul_eq_mul]
    rw [hconst A hAS hAcard, hconst B Finset.sdiff_subset hBcard]
  let s₀ : ℝ := ∑ i ∈ A, ω' i
  have hω'_A : ∑ i ∈ A, ω' i = s₀ := rfl
  have hω'_B : ∑ i ∈ B, ω' i = s₀ := hs₀.symm
  have hkS : k₀ ∉ S := by simp [S]
  have hjS : j₀ ∉ S := by simp [S]
  have huniv_split : ∀ F : Fin L → ℝ,
      ∑ i : Fin L, F i = F k₀ + F j₀ + ∑ i ∈ A, F i + ∑ i ∈ B, F i := fun F ↦ by
    have hu : (Finset.univ : Finset (Fin L)) = insert k₀ (insert j₀ S) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_sdiff,
        Finset.mem_singleton, true_and, true_iff]; tauto
    rw [hu, Finset.sum_insert (by simp [hkj, hkS]), Finset.sum_insert hjS, ← hAB_eq,
      Finset.sum_union hAB]
    ring
  let q₀ : Fin q := ⟨0, by omega⟩
  let q₁ : Fin q := ⟨1, by omega⟩
  have hq₀₁ : q₀ ≠ q₁ := by simp [q₀, q₁, Fin.ext_iff]
  let x : Fin L → Fin q := fun i ↦ if i ∈ A ∨ i = k₀ then q₀ else q₁
  have hxT : ∀ i, x i ∈ ({q₀, q₁} : Finset (Fin q)) := fun i ↦ by
    dsimp only [x]; split_ifs <;> simp
  have hxA : ∀ i ∈ A, x i = q₀ := fun i hi ↦ by simp [x, hi]
  have hxB : ∀ i ∈ B, x i = q₁ := fun i hi ↦ by
    have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
    have hik : i ≠ k₀ := fun h ↦ hkS (h ▸ Finset.mem_sdiff.mp hi |>.1)
    simp [x, hiA, hik]
  have hsw_eq : ∀ i ∈ S, (x ∘ Equiv.swap k₀ j₀) i = x i := fun i hi ↦ by
    have hik : i ≠ k₀ := fun h ↦ hkS (h ▸ hi)
    have hij : i ≠ j₀ := fun h ↦ hjS (h ▸ hi)
    simp [Equiv.swap_apply_of_ne_of_ne hik hij]
  let ω'' := avgPair ω' k₀ j₀
  have hω'' : ω'' ∈ Optimization.piStdSimplex (Fin L) := avgPair_mem_stdSimplex hω' k₀ j₀
  have hω''_nn : ∀ i, 0 ≤ ω'' i := (Optimization.mem_piStdSimplex_iff.mp hω'').nonneg
  have hω''_S : ∀ i ∈ S, ω'' i = ω' i := fun i hi ↦ by
    have hik : i ≠ k₀ := fun h ↦ hkS (h ▸ hi)
    have hij : i ≠ j₀ := fun h ↦ hjS (h ▸ hi)
    simp [ω'', avgPair_apply, hik, hij]
  have hω''_A : ∑ i ∈ A, ω'' i = s₀ := Finset.sum_congr rfl fun i hi ↦ hω''_S i (hAS hi)
  have hω''_B : ∑ i ∈ B, ω'' i = s₀ :=
    (Finset.sum_congr rfl fun i hi ↦ hω''_S i (Finset.mem_sdiff.mp hi).1).trans hs₀.symm
  have eval_pair (ν : Fin L → ℝ) (y : Fin L → Fin q) (hyA : ∀ i ∈ A, y i = q₀)
      (hyB : ∀ i ∈ B, y i = q₁) (c : Fin q) :
      (∑ i : Fin L, if y i = c then ν i else 0) =
        (if y k₀ = c then ν k₀ else 0) + (if y j₀ = c then ν j₀ else 0) +
        (if q₀ = c then ∑ i ∈ A, ν i else 0) + (if q₁ = c then ∑ i ∈ B, ν i else 0) := by
    rw [huniv_split, sum_ite_const_on A y ν hyA, sum_ite_const_on B y ν hyB]
  have hkA : k₀ ∉ A := fun h ↦ hkS (hAS h)
  have hjA : j₀ ∉ A := fun h ↦ hjS (hAS h)
  have hmax1 : maxOmega ω' x = s₀ + ω j₀ := by
    rw [maxOmega_eq_sup'_image (by omega) ω' hω'_nn x (Finset.insert_nonempty q₀ {q₁}) hxT,
      Finset.sup'_insert (Finset.singleton_nonempty q₁), Finset.sup'_singleton,
      eval_pair ω' x hxA hxB q₀, eval_pair ω' x hxA hxB q₁, hω'_A, hω'_B]
    simp only [x, hkj.symm, hkA, hjA, hq₀₁, hq₀₁.symm, ↓reduceIte, or_false, or_true,
      hω'_k, hω'_j, add_zero, zero_add]
    rw [max_eq_right (by linarith)]; ring
  have hmax2 : maxOmega ω' (x ∘ Equiv.swap k₀ j₀) = s₀ + ω j₀ := by
    rw [show x ∘ Equiv.swap k₀ j₀ = fun i ↦ x (Equiv.swap k₀ j₀ i) from rfl,
      maxOmega_eq_sup'_image (by omega) ω' hω'_nn (fun i ↦ x (Equiv.swap k₀ j₀ i))
        (Finset.insert_nonempty q₀ {q₁}) (fun i ↦ hxT _),
      Finset.sup'_insert (Finset.singleton_nonempty q₁), Finset.sup'_singleton,
      eval_pair ω' (fun i ↦ x (Equiv.swap k₀ j₀ i))
        (fun i hi ↦ (hsw_eq i (hAS hi)).trans (hxA i hi))
        (fun i hi ↦ (hsw_eq i (Finset.mem_sdiff.mp hi).1).trans (hxB i hi)) q₀,
      eval_pair ω' (fun i ↦ x (Equiv.swap k₀ j₀ i))
        (fun i hi ↦ (hsw_eq i (hAS hi)).trans (hxA i hi))
        (fun i hi ↦ (hsw_eq i (Finset.mem_sdiff.mp hi).1).trans (hxB i hi)) q₁,
      hω'_A, hω'_B]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, x,
      hkj.symm, hkA, hjA, ↓reduceIte, or_false, or_true, hq₀₁, hq₀₁.symm,
      hω'_k, hω'_j, add_zero, zero_add]
    rw [max_eq_left (by linarith)]; ring
  have hmax3 : maxOmega ω'' x = s₀ + (ω k₀ + ω j₀) / 2 := by
    rw [maxOmega_eq_sup'_image (by omega) ω'' hω''_nn x (Finset.insert_nonempty q₀ {q₁}) hxT,
      Finset.sup'_insert (Finset.singleton_nonempty q₁), Finset.sup'_singleton,
      eval_pair ω'' x hxA hxB q₀, eval_pair ω'' x hxA hxB q₁, hω''_A, hω''_B]
    simp only [x, hkj.symm, hkA, hjA, ↓reduceIte, or_false, or_true, hq₀₁, hq₀₁.symm,
      ω'', avgPair_apply, hω'_k, hω'_j, true_or, add_zero, zero_add]
    rw [max_self]; ring
  refine ⟨ω'', hω'', (fLD_le_avgSubset hP hω S).trans_lt ?_⟩
  refine fLD_lt_avgPair hP_nn ω' k₀ j₀ ⟨x, Finset.prod_pos fun i _ ↦ hP_pos (x i), ?_⟩
  rw [hmax1, hmax2, hmax3]
  linarith

private lemma exists_fLD_lt_triple {q L : ℕ} (hq : 3 ≤ q) (hL_odd : ¬ Even L)
    {P : Fin q → ℝ} (hP : P ∈ Optimization.piStdSimplex (Fin q)) (hP_pos : ∀ x, 0 < P x)
    {ω : Fin L → ℝ} (hω : ω ∈ Optimization.piStdSimplex (Fin L))
    {k₀ i₀ j₀ : Fin L} (hki : k₀ ≠ i₀) (hkj : k₀ ≠ j₀) (hij : i₀ ≠ j₀)
    (h1 : ω k₀ ≤ ω i₀) (h2 : ω i₀ < ω j₀) :
    ∃ ν ∈ Optimization.piStdSimplex (Fin L), fLD P ω < fLD P ν := by
  have hP_nn : ∀ a, 0 ≤ P a := (Optimization.mem_piStdSimplex_iff.mp hP).nonneg
  let S : Finset (Fin L) := Finset.univ \ {k₀, i₀, j₀}
  have hS_card_eq : S.card + 3 = L := by
    have hc3 : ({k₀, i₀, j₀} : Finset (Fin L)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hki, hkj]), Finset.card_pair hij]
    have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) {k₀, i₀, j₀}
    rw [Finset.univ_inter, hc3] at hs
    simpa [S] using hs
  obtain ⟨m, hm⟩ : Even S.card := by
    rw [Nat.not_even_iff_odd] at hL_odd
    obtain ⟨r, hr⟩ := hL_odd
    exact ⟨r - 1, by omega⟩
  obtain ⟨A, hAS, hAcard⟩ := Finset.exists_subset_card_eq (n := m) (s := S) (by omega)
  let B : Finset (Fin L) := S \ A
  have hBcard : B.card = m := by
    have hs := Finset.card_sdiff_add_card_inter S A
    rw [Finset.inter_eq_right.mpr hAS, hAcard] at hs
    change B.card + m = S.card at hs
    omega
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hAB_eq : A ∪ B = S := Finset.union_sdiff_of_subset hAS
  let ω' := avgSubset S ω
  have hω' : ω' ∈ Optimization.piStdSimplex (Fin L) := avgSubset_mem_stdSimplex S hω
  have hω'_nn : ∀ i, 0 ≤ ω' i := (Optimization.mem_piStdSimplex_iff.mp hω').nonneg
  have hω'_k : ω' k₀ = ω k₀ := by simp [ω', avgSubset_apply, S]
  have hω'_i : ω' i₀ = ω i₀ := by simp [ω', avgSubset_apply, S]
  have hω'_j : ω' j₀ = ω j₀ := by simp [ω', avgSubset_apply, S]
  have hs₀ : ∑ i ∈ A, ω' i = ∑ i ∈ B, ω' i := by
    have hconst : ∀ T ⊆ S, T.card = m →
        ∑ i ∈ T, ω' i = (m : ℝ) * ((∑ j ∈ S, ω j) / (S.card : ℝ)) := fun T hTS hT ↦ by
      have hc : ∑ i ∈ T, ω' i = ∑ _i ∈ T, (∑ j ∈ S, ω j) / (S.card : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [ω', avgSubset_apply, hTS hi]
      rw [hc, Finset.sum_const, hT, nsmul_eq_mul]
    rw [hconst A hAS hAcard, hconst B Finset.sdiff_subset hBcard]
  let s₀ : ℝ := ∑ i ∈ A, ω' i
  have hω'_A : ∑ i ∈ A, ω' i = s₀ := rfl
  have hω'_B : ∑ i ∈ B, ω' i = s₀ := hs₀.symm
  have hs₀_nn : 0 ≤ s₀ := Finset.sum_nonneg fun i _ ↦ hω'_nn i
  have hkS : k₀ ∉ S := by simp [S]
  have hiS : i₀ ∉ S := by simp [S]
  have hjS : j₀ ∉ S := by simp [S]
  have huniv_split : ∀ F : Fin L → ℝ,
      ∑ i : Fin L, F i = F k₀ + F i₀ + F j₀ + ∑ i ∈ A, F i + ∑ i ∈ B, F i := fun F ↦ by
    have hu : (Finset.univ : Finset (Fin L)) = insert k₀ (insert i₀ (insert j₀ S)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_sdiff,
        Finset.mem_singleton, true_and, true_iff]; tauto
    rw [hu, Finset.sum_insert (by simp [hki, hkj, hkS]),
      Finset.sum_insert (by simp [hij, hiS]), Finset.sum_insert hjS,
      ← hAB_eq, Finset.sum_union hAB]
    ring
  let q₀ : Fin q := ⟨0, by omega⟩
  let q₁ : Fin q := ⟨1, by omega⟩
  let q₂ : Fin q := ⟨2, by omega⟩
  have hq₀₁ : q₀ ≠ q₁ := by simp [q₀, q₁, Fin.ext_iff]
  have hq₀₂ : q₀ ≠ q₂ := by simp [q₀, q₂, Fin.ext_iff]
  have hq₁₂ : q₁ ≠ q₂ := by simp [q₁, q₂, Fin.ext_iff]
  let x : Fin L → Fin q := fun i ↦ if i = k₀ then q₂ else if i ∈ A ∨ i = i₀ then q₀ else q₁
  have hxT : ∀ i, x i ∈ ({q₂, q₀, q₁} : Finset (Fin q)) := fun i ↦ by
    dsimp only [x]; split_ifs <;> simp
  have hxA : ∀ i ∈ A, x i = q₀ := fun i hi ↦ by
    have hik : i ≠ k₀ := fun h ↦ hkS (h ▸ hAS hi)
    simp [x, hik, hi]
  have hxB : ∀ i ∈ B, x i = q₁ := fun i hi ↦ by
    have hiS' : i ∈ S := Finset.mem_sdiff.mp hi |>.1
    have hik : i ≠ k₀ := fun h ↦ hkS (h ▸ hiS')
    have hii : i ≠ i₀ := fun h ↦ hiS (h ▸ hiS')
    have hiA : i ∉ A := Finset.disjoint_right.mp hAB hi
    simp [x, hik, hiA, hii]
  have hsw_eq : ∀ i ∈ S, (x ∘ Equiv.swap i₀ j₀) i = x i := fun i hi ↦ by
    have hii : i ≠ i₀ := fun h ↦ hiS (h ▸ hi)
    have hij' : i ≠ j₀ := fun h ↦ hjS (h ▸ hi)
    simp [Equiv.swap_apply_of_ne_of_ne hii hij']
  let ω'' := avgPair ω' i₀ j₀
  have hω'' : ω'' ∈ Optimization.piStdSimplex (Fin L) := avgPair_mem_stdSimplex hω' i₀ j₀
  have hω''_nn : ∀ i, 0 ≤ ω'' i := (Optimization.mem_piStdSimplex_iff.mp hω'').nonneg
  have hω''_S : ∀ i ∈ S, ω'' i = ω' i := fun i hi ↦ by
    have hii : i ≠ i₀ := fun h ↦ hiS (h ▸ hi)
    have hij' : i ≠ j₀ := fun h ↦ hjS (h ▸ hi)
    simp [ω'', avgPair_apply, hii, hij']
  have hω''_A : ∑ i ∈ A, ω'' i = s₀ := Finset.sum_congr rfl fun i hi ↦ hω''_S i (hAS hi)
  have hω''_B : ∑ i ∈ B, ω'' i = s₀ :=
    (Finset.sum_congr rfl fun i hi ↦ hω''_S i (Finset.mem_sdiff.mp hi).1).trans hs₀.symm
  have eval_triple (ν : Fin L → ℝ) (y : Fin L → Fin q) (hyA : ∀ i ∈ A, y i = q₀)
      (hyB : ∀ i ∈ B, y i = q₁) (c : Fin q) :
      (∑ i : Fin L, if y i = c then ν i else 0) =
        (if y k₀ = c then ν k₀ else 0) + (if y i₀ = c then ν i₀ else 0) +
        (if y j₀ = c then ν j₀ else 0) +
        (if q₀ = c then ∑ i ∈ A, ν i else 0) + (if q₁ = c then ∑ i ∈ B, ν i else 0) := by
    rw [huniv_split, sum_ite_const_on A y ν hyA, sum_ite_const_on B y ν hyB]
  have hiA : i₀ ∉ A := fun h ↦ hiS (hAS h)
  have hjA : j₀ ∉ A := fun h ↦ hjS (hAS h)
  have hmax1 : maxOmega ω' x = s₀ + ω j₀ := by
    rw [maxOmega_eq_sup'_image (by omega) ω' hω'_nn x
        (Finset.insert_nonempty q₂ {q₀, q₁}) hxT,
      Finset.sup'_insert (Finset.insert_nonempty q₀ {q₁}),
      Finset.sup'_insert (Finset.singleton_nonempty q₁), Finset.sup'_singleton,
      eval_triple ω' x hxA hxB q₂, eval_triple ω' x hxA hxB q₀, eval_triple ω' x hxA hxB q₁,
      hω'_A, hω'_B]
    simp only [x, hki.symm, hkj.symm, hij.symm, hiA, hjA, ↓reduceIte, or_false, or_true,
      hq₀₁, hq₀₁.symm, hq₀₂, hq₀₂.symm, hq₁₂, hq₁₂.symm, hω'_k, hω'_i, hω'_j, add_zero, zero_add]
    rw [show max (ω i₀ + s₀) (ω j₀ + s₀) = ω j₀ + s₀ from max_eq_right (by linarith),
      max_eq_right (by linarith)]
    ring
  have hmax2 : maxOmega ω' (x ∘ Equiv.swap i₀ j₀) = s₀ + ω j₀ := by
    rw [show x ∘ Equiv.swap i₀ j₀ = fun i ↦ x (Equiv.swap i₀ j₀ i) from rfl,
      maxOmega_eq_sup'_image (by omega) ω' hω'_nn (fun i ↦ x (Equiv.swap i₀ j₀ i))
        (Finset.insert_nonempty q₂ {q₀, q₁}) (fun i ↦ hxT _),
      Finset.sup'_insert (Finset.insert_nonempty q₀ {q₁}),
      Finset.sup'_insert (Finset.singleton_nonempty q₁), Finset.sup'_singleton,
      eval_triple ω' (fun i ↦ x (Equiv.swap i₀ j₀ i))
        (fun i hi ↦ (hsw_eq i (hAS hi)).trans (hxA i hi))
        (fun i hi ↦ (hsw_eq i (Finset.mem_sdiff.mp hi).1).trans (hxB i hi)) q₂,
      eval_triple ω' (fun i ↦ x (Equiv.swap i₀ j₀ i))
        (fun i hi ↦ (hsw_eq i (hAS hi)).trans (hxA i hi))
        (fun i hi ↦ (hsw_eq i (Finset.mem_sdiff.mp hi).1).trans (hxB i hi)) q₀,
      eval_triple ω' (fun i ↦ x (Equiv.swap i₀ j₀ i))
        (fun i hi ↦ (hsw_eq i (hAS hi)).trans (hxA i hi))
        (fun i hi ↦ (hsw_eq i (Finset.mem_sdiff.mp hi).1).trans (hxB i hi)) q₁,
      hω'_A, hω'_B]
    simp only [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_left,
      Equiv.swap_apply_right, x, hkj.symm, hki.symm, hij.symm, hiA, hjA, ↓reduceIte, or_false,
      or_true, hq₀₁, hq₀₁.symm, hq₀₂, hq₀₂.symm, hq₁₂, hq₁₂.symm, hω'_k, hω'_i, hω'_j,
      add_zero, zero_add]
    rw [show max (ω j₀ + s₀) (ω i₀ + s₀) = ω j₀ + s₀ from max_eq_left (by linarith),
      max_eq_right (by linarith)]
    ring
  have hmax3 : maxOmega ω'' x = s₀ + (ω i₀ + ω j₀) / 2 := by
    rw [maxOmega_eq_sup'_image (by omega) ω'' hω''_nn x
        (Finset.insert_nonempty q₂ {q₀, q₁}) hxT,
      Finset.sup'_insert (Finset.insert_nonempty q₀ {q₁}),
      Finset.sup'_insert (Finset.singleton_nonempty q₁), Finset.sup'_singleton,
      eval_triple ω'' x hxA hxB q₂, eval_triple ω'' x hxA hxB q₀, eval_triple ω'' x hxA hxB q₁,
      hω''_A, hω''_B]
    simp only [x, hki.symm, hkj.symm, hij.symm, hiA, hjA, ↓reduceIte, or_false, or_true,
      hq₀₁, hq₀₁.symm, hq₀₂, hq₀₂.symm, hq₁₂, hq₁₂.symm, ω'', avgPair_apply, hki, hkj, true_or,
      hω'_k, hω'_i, hω'_j, add_zero, zero_add]
    rw [max_self, max_eq_right (by linarith)]
    ring
  refine ⟨ω'', hω'', (fLD_le_avgSubset hP hω S).trans_lt ?_⟩
  refine fLD_lt_avgPair hP_nn ω' i₀ j₀ ⟨x, Finset.prod_pos fun i _ ↦ hP_pos (x i), ?_⟩
  rw [hmax1, hmax2, hmax3]
  linarith

/-- For `3 ≤ q`, `2 ≤ L`, and `P ∈ Δ([q])` with `∀ x, 0 < P x`, `uniformDist L` is the unique
maximizer of `ω ↦ fLD P ω` on `Δ([L])`
(`list-dec-function-props.tex`). -/
theorem fLD_eq_fLD_uniformDist_iff {q L : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) {P : Fin q → ℝ}
    (hP : P ∈ Optimization.piStdSimplex (Fin q)) (hP_pos : ∀ x, 0 < P x) {ω : Fin L → ℝ}
    (hω : ω ∈ Optimization.piStdSimplex (Fin L)) :
    fLD P ω = fLD P (uniformDist L) ↔ ω = uniformDist L := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
  by_contra hne
  have hP_nn : ∀ a, 0 ≤ P a := (Optimization.mem_piStdSimplex_iff.mp hP).nonneg
  have hω_prob := Optimization.mem_piStdSimplex_iff.mp hω
  have : Nonempty (Fin L) := hω_prob.nonempty
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ ω Finset.univ_nonempty
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ ω Finset.univ_nonempty
  have hlt : ω k₀ < ω j₀ := by
    by_contra! hle
    apply hne
    have hconst : ∀ i : Fin L, ω i = ω k₀ := fun i ↦
      le_antisymm ((hj₀ i (Finset.mem_univ i)).trans hle) (hk₀ i (Finset.mem_univ i))
    have hsum : (L : ℝ) * ω k₀ = 1 := by
      calc (L : ℝ) * ω k₀ = ∑ _i : Fin L, ω k₀ := by simp
        _ = ∑ i : Fin L, ω i := Finset.sum_congr rfl fun i _ ↦ (hconst i).symm
        _ = 1 := hω_prob.sum_eq_one
    ext i
    rw [hconst i, uniformDist_apply]
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have hkj : k₀ ≠ j₀ := fun h ↦ hlt.ne (congrArg ω h)
  have hex : ∃ ν ∈ Optimization.piStdSimplex (Fin L), fLD P ω < fLD P ν := by
    by_cases hLeven : Even L
    · exact exists_fLD_lt_even (by omega) hLeven hP hP_pos hω hkj hlt
    · have hL3 : 3 ≤ L := by
        rw [Nat.not_even_iff_odd] at hLeven
        obtain ⟨r, hr⟩ := hLeven
        omega
      by_cases hex_mid : ∃ i₀ : Fin L, i₀ ≠ k₀ ∧ i₀ ≠ j₀ ∧ ω i₀ < ω j₀
      · obtain ⟨i₀, hik, hij, hlt_i⟩ := hex_mid
        exact exists_fLD_lt_triple hq hLeven hP hP_pos hω hik.symm hkj hij
          (hk₀ i₀ (Finset.mem_univ i₀)) hlt_i
      · push Not at hex_mid
        have hS_ne : (Finset.univ \ ({k₀, j₀} : Finset (Fin L))).Nonempty := by
          rw [← Finset.card_pos]
          have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) {k₀, j₀}
          rw [Finset.univ_inter, Finset.card_pair hkj, Finset.card_univ, Fintype.card_fin] at hs
          omega
        obtain ⟨j₁, hj₁⟩ := hS_ne
        have hj₁_not : j₁ ∉ ({k₀, j₀} : Finset (Fin L)) := (Finset.mem_sdiff.mp hj₁).2
        have hj₁_k : j₁ ≠ k₀ := fun h ↦ hj₁_not (by simp [h])
        have hj₁_j : j₁ ≠ j₀ := fun h ↦ hj₁_not (by simp [h])
        have hwj₁ : ω j₁ = ω j₀ := le_antisymm (hj₀ j₁ (Finset.mem_univ j₁))
          (hex_mid j₁ hj₁_k hj₁_j)
        let ω₁ := avgPair ω k₀ j₀
        have hω₁ : ω₁ ∈ Optimization.piStdSimplex (Fin L) := avgPair_mem_stdSimplex hω k₀ j₀
        have hω₁_k : ω₁ k₀ = (ω k₀ + ω j₀) / 2 := by simp [ω₁, avgPair_apply]
        have hω₁_j : ω₁ j₀ = (ω k₀ + ω j₀) / 2 := by simp [ω₁, avgPair_apply]
        have hω₁_j₁ : ω₁ j₁ = ω j₀ := by simp [ω₁, avgPair_apply, hj₁_k, hj₁_j, hwj₁]
        obtain ⟨ν, hν, hlt_ν⟩ := exists_fLD_lt_triple hq hLeven hP hP_pos hω₁ hkj hj₁_k.symm
          hj₁_j.symm (by linarith) (by linarith)
        exact ⟨ν, hν, (fLD_le_avgPair hP_nn ω k₀ j₀).trans_lt hlt_ν⟩
  obtain ⟨ν, hν, hlt_ν⟩ := hex
  exact not_lt_of_ge (hEq ▸ fLD_le_fLD_uniformDist hP hν) hlt_ν

/-- Evaluation of `fLD` at `(uniformDist q, uniformDist L)` equals the zero-rate threshold
`pStarLD q L` (`list-dec-function-props.tex`). -/
theorem fLD_uniformDist_uniformDist {q L : ℕ} (hq : 0 < q) (hL : 0 < L) :
    fLD (uniformDist q) (uniformDist L) = pStarLD q L := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL_nn : (0 : ℝ) ≤ (L : ℝ)⁻¹ := (inv_pos.mpr hLpos).le
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hmax : ∀ x : Fin L → Fin q,
      maxOmega (uniformDist L) x = (L : ℝ)⁻¹ * (plur x : ℝ) := fun x ↦ by
    rw [maxOmega_def]
    simp only [hq, dite_true, plur_def]
    have hterm : ∀ a : Fin q, (∑ i : Fin L, if x i = a then uniformDist L i else 0) =
        (L : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin L ↦ x i = a).card : ℝ) := fun a ↦ by
      rw [← Finset.sum_filter]
      have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ x i = a), uniformDist L i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin L ↦ x i = a), (L : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun i _ ↦ uniformDist_apply L i
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [hterm]
    refine le_antisymm (Finset.sup'_le _ _ fun a _ ↦ ?_) ?_
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.le_sup
        (f := fun a : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ x i = a).card)
        (Finset.mem_univ a))) hL_nn
    · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a : Fin q ↦ (Finset.univ.filter fun i : Fin L ↦ x i = a).card)
      rw [← Finset.sup'_eq_sup Finset.univ_nonempty, ha₀]
      exact Finset.le_sup' (fun a : Fin q ↦
        (L : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin L ↦ x i = a).card : ℝ)) (Finset.mem_univ a₀)
  rw [fLD_def, pStarLD_def]
  congr 1
  calc ∑ x : Fin L → Fin q, (∏ i : Fin L, uniformDist q (x i)) * maxOmega (uniformDist L) x
      = ∑ x : Fin L → Fin q, (q : ℝ)⁻¹ ^ L * ((L : ℝ)⁻¹ * (plur x : ℝ)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hmax x, Finset.prod_congr rfl fun i _ ↦ uniformDist_apply q (x i),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (L : ℝ)⁻¹ * (q : ℝ)⁻¹ ^ L * ∑ x : Fin L → Fin q, (plur x : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring

end OmegaAveraging

end Papers.arxiv_2309_01800
