module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v4), https://arxiv.org/abs/2307.02245v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02245.MemorizedRisks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# OKO Single-Entry Strict Convexity and Support Lemma (Lemma 3 and Proposition 2)

Formalizes Appendix C Lemma 3 and Proposition 2 of Muttenthaler et al., *Set Learning for Accurate
and Calibrated Models* (`arXiv:2307.02245v4`):

1. Support lemma: strict convexity and unique global minimizer for
   positive combinations of `L` and `R` softmax log-loss terms.
2. Single-entry strict convexity and unique global minimum of both
   `R_hard(F)` and `R_soft(F)` with respect to any entry `F_{i₀,j₀}` for `1 ≤ k`, `k + 1 ≤ C`.

## Main declarations

- `Papers.arxiv_2307_02245.supportLossSum`,
  `Papers.arxiv_2307_02245.strictConvexOn_and_existsUnique_isMinOn_supportLossSum`: Lemma 3.
- `Papers.arxiv_2307_02245.matrixUpdateEntry`,
  `Papers.arxiv_2307_02245.strictConvexOn_and_existsUnique_isMinOn_okoMatrixHardRisk_entry`,
  `Papers.arxiv_2307_02245.strictConvexOn_and_existsUnique_isMinOn_okoMatrixSoftRisk_entry`:
  Proposition 2.

## Source correspondence

- Appendix C Lemma 3 and Proposition 2
  of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat
open Finset Filter

namespace Papers.arxiv_2307_02245

section SupportLemma

/-- Objective `f(x)` from Lemma 3: sum of `N` softmax cross-entropy
terms targeting coordinate `j₀` (where coordinate `j₀` varies as `a_i x + b_i`) and `N'` terms
targeting off-`j₀` coordinates `n_i ≠ j₀` (where coordinate `j₀` varies as `a'_i x + b'_i`). -/
def supportLossSum {C N N' : ℕ} (j₀ : Fin C)
    (q : Fin N → Fin C → ℝ) (q' : Fin N' → Fin C → ℝ)
    (a b : Fin N → ℝ) (a' b' : Fin N' → ℝ)
    (n : Fin N' → {c : Fin C // c ≠ j₀}) (x : ℝ) : ℝ :=
  (-∑ i : Fin N,
      Real.log (Finset.univ.softmax (Function.update (q i) j₀ (a i * x + b i)) j₀)) -
    ∑ i : Fin N',
      Real.log (Finset.univ.softmax (Function.update (q' i) j₀ (a' i * x + b' i)) (n i).1)

/-- Definitional unfolding of `supportLossSum`. -/
lemma supportLossSum_def {C N N' : ℕ} (j₀ : Fin C)
    (q : Fin N → Fin C → ℝ) (q' : Fin N' → Fin C → ℝ)
    (a b : Fin N → ℝ) (a' b' : Fin N' → ℝ)
    (n : Fin N' → {c : Fin C // c ≠ j₀}) (x : ℝ) :
    supportLossSum j₀ q q' a b a' b' n x =
      (-∑ i : Fin N,
          Real.log (Finset.univ.softmax (Function.update (q i) j₀ (a i * x + b i)) j₀)) -
        ∑ i : Fin N',
          Real.log (Finset.univ.softmax (Function.update (q' i) j₀ (a' i * x + b' i)) (n i).1) :=
  rfl

private lemma sum_exp_update {C : ℕ} (j₀ : Fin C) (u : Fin C → ℝ) (t : ℝ) :
    ∑ c : Fin C, Real.exp (Function.update u j₀ t c) =
      Real.exp t + ∑ c ∈ Finset.univ.erase j₀, Real.exp (u c) := by
  rw [← Finset.add_sum_erase Finset.univ (fun c ↦ Real.exp (Function.update u j₀ t c))
    (Finset.mem_univ j₀), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]

private lemma neg_log_softmax_update_self {C : ℕ} (j₀ : Fin C) (u : Fin C → ℝ) (t : ℝ) :
    -Real.log (Finset.univ.softmax (Function.update u j₀ t) j₀) =
      Real.log (Real.exp t + ∑ c ∈ Finset.univ.erase j₀, Real.exp (u c)) - t := by
  have hden : 0 < Real.exp t + ∑ c ∈ Finset.univ.erase j₀, Real.exp (u c) :=
    add_pos_of_pos_of_nonneg (Real.exp_pos t) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  rw [Finset.softmax_apply, sum_exp_update, Function.update_self,
    Real.log_div (Real.exp_ne_zero t) hden.ne', Real.log_exp]
  ring

private lemma neg_log_softmax_update_ne {C : ℕ} {j₀ c₀ : Fin C} (hne : c₀ ≠ j₀)
    (u : Fin C → ℝ) (t : ℝ) :
    -Real.log (Finset.univ.softmax (Function.update u j₀ t) c₀) =
      Real.log (Real.exp t + ∑ c ∈ Finset.univ.erase j₀, Real.exp (u c)) - u c₀ := by
  have hden : 0 < Real.exp t + ∑ c ∈ Finset.univ.erase j₀, Real.exp (u c) :=
    add_pos_of_pos_of_nonneg (Real.exp_pos t) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  rw [Finset.softmax_apply, sum_exp_update, Function.update_of_ne hne,
    Real.log_div (Real.exp_ne_zero (u c₀)) hden.ne', Real.log_exp]
  ring

private lemma hasDerivAt_log_exp_add (a b E x : ℝ) (hE : 0 < E) :
    HasDerivAt (fun t ↦ Real.log (Real.exp (a * t + b) + E))
      (a * Real.exp (a * x + b) / (Real.exp (a * x + b) + E)) x := by
  have hlin : HasDerivAt (fun t ↦ a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hexp : HasDerivAt (fun t ↦ Real.exp (a * t + b) + E) (Real.exp (a * x + b) * a) x := by
    simpa using hlin.exp.add_const E
  have hpos : Real.exp (a * x + b) + E ≠ 0 := (add_pos (Real.exp_pos _) hE).ne'
  simpa [mul_comm] using hexp.log hpos

private lemma hasDerivAt_deriv_log_exp_add (a b E x : ℝ) (hE : 0 < E) :
    HasDerivAt (fun t ↦ a * Real.exp (a * t + b) / (Real.exp (a * t + b) + E))
      (a ^ 2 * E * Real.exp (a * x + b) / (Real.exp (a * x + b) + E) ^ 2) x := by
  have hlin : HasDerivAt (fun t ↦ a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hnum : HasDerivAt (fun t ↦ a * Real.exp (a * t + b))
      (a * (Real.exp (a * x + b) * a)) x := (hlin.exp.const_mul a)
  have hden : HasDerivAt (fun t ↦ Real.exp (a * t + b) + E)
      (Real.exp (a * x + b) * a) x := by
    simpa using hlin.exp.add_const E
  have hne : Real.exp (a * x + b) + E ≠ 0 := (add_pos (Real.exp_pos _) hE).ne'
  have hdiv := hnum.div hden hne
  convert hdiv using 1
  ring

/-- Lemma 3: for positive `N, N'`, positive `a_i, a'_i`, and targets
`n_i ≠ j₀`, `supportLossSum` is strictly convex on `ℝ` and admits a unique global minimizer. -/
theorem strictConvexOn_and_existsUnique_isMinOn_supportLossSum {C N N' : ℕ} (j₀ : Fin C)
    (hN : 0 < N) (hN' : 0 < N')
    (q : Fin N → Fin C → ℝ) (q' : Fin N' → Fin C → ℝ)
    (a b : Fin N → ℝ) (a' b' : Fin N' → ℝ)
    (ha : ∀ i : Fin N, 0 < a i) (ha' : ∀ i : Fin N', 0 < a' i)
    (n : Fin N' → {c : Fin C // c ≠ j₀}) :
    StrictConvexOn ℝ Set.univ (supportLossSum j₀ q q' a b a' b' n) ∧
      ∃! x : ℝ, IsMinOn (supportLossSum j₀ q q' a b a' b' n) Set.univ x := by
  let E : Fin N → ℝ := fun i ↦ ∑ c ∈ Finset.univ.erase j₀, Real.exp (q i c)
  let E' : Fin N' → ℝ := fun i ↦ ∑ c ∈ Finset.univ.erase j₀, Real.exp (q' i c)
  let n₀ : Fin C := (n ⟨0, hN'⟩).1
  have hn₀_mem : n₀ ∈ Finset.univ.erase j₀ :=
    Finset.mem_erase.mpr ⟨(n ⟨0, hN'⟩).2, Finset.mem_univ _⟩
  have hE_pos : ∀ i : Fin N, 0 < E i := fun i ↦
    Finset.sum_pos (fun c _ ↦ Real.exp_pos (q i c)) ⟨n₀, hn₀_mem⟩
  have hE'_pos : ∀ i : Fin N', 0 < E' i := fun i ↦
    Finset.sum_pos (fun c _ ↦ Real.exp_pos (q' i c)) ⟨n₀, hn₀_mem⟩
  have hf_eq : supportLossSum j₀ q q' a b a' b' n = fun x : ℝ ↦
      (∑ i : Fin N, (Real.log (Real.exp (a i * x + b i) + E i) - (a i * x + b i))) +
        ∑ i : Fin N', (Real.log (Real.exp (a' i * x + b' i) + E' i) - q' i (n i).1) := by
    ext x
    rw [supportLossSum_def, ← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ neg_log_softmax_update_self j₀ (q i) _
    · exact Finset.sum_congr rfl fun i _ ↦ neg_log_softmax_update_ne (n i).2 (q' i) _
  let df : ℝ → ℝ := fun x ↦
    (∑ i : Fin N, (a i * Real.exp (a i * x + b i) / (Real.exp (a i * x + b i) + E i) - a i)) +
      ∑ i : Fin N', a' i * Real.exp (a' i * x + b' i) / (Real.exp (a' i * x + b' i) + E' i)
  let d2f : ℝ → ℝ := fun x ↦
    (∑ i : Fin N,
        a i ^ 2 * E i * Real.exp (a i * x + b i) / (Real.exp (a i * x + b i) + E i) ^ 2) +
      ∑ i : Fin N',
        a' i ^ 2 * E' i * Real.exp (a' i * x + b' i) / (Real.exp (a' i * x + b' i) + E' i) ^ 2
  have hdf : ∀ x : ℝ, HasDerivAt (supportLossSum j₀ q q' a b a' b' n) (df x) x := by
    intro x
    rw [hf_eq]
    have hL : HasDerivAt
        (fun t ↦ ∑ i : Fin N, (Real.log (Real.exp (a i * t + b i) + E i) - (a i * t + b i)))
        (∑ i : Fin N,
          (a i * Real.exp (a i * x + b i) / (Real.exp (a i * x + b i) + E i) - a i)) x := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have h1 := hasDerivAt_log_exp_add (a i) (b i) (E i) x (hE_pos i)
      have h2 : HasDerivAt (fun t ↦ a i * t + b i) (a i) x := by
        simpa using ((hasDerivAt_id x).const_mul (a i)).add_const (b i)
      exact h1.sub h2
    have hR : HasDerivAt
        (fun t ↦ ∑ i : Fin N', (Real.log (Real.exp (a' i * t + b' i) + E' i) - q' i (n i).1))
        (∑ i : Fin N', a' i * Real.exp (a' i * x + b' i) /
          (Real.exp (a' i * x + b' i) + E' i)) x :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_log_exp_add (a' i) (b' i) (E' i) x (hE'_pos i)).sub_const _
    exact hL.add hR
  have hd2f : ∀ x : ℝ, HasDerivAt df (d2f x) x := by
    intro x
    have hL : HasDerivAt
        (fun t ↦ ∑ i : Fin N,
          (a i * Real.exp (a i * t + b i) / (Real.exp (a i * t + b i) + E i) - a i))
        (∑ i : Fin N,
          a i ^ 2 * E i * Real.exp (a i * x + b i) / (Real.exp (a i * x + b i) + E i) ^ 2) x :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_deriv_log_exp_add (a i) (b i) (E i) x (hE_pos i)).sub_const _
    have hR : HasDerivAt
        (fun t ↦ ∑ i : Fin N',
          a' i * Real.exp (a' i * t + b' i) / (Real.exp (a' i * t + b' i) + E' i))
        (∑ i : Fin N', a' i ^ 2 * E' i * Real.exp (a' i * x + b' i) /
          (Real.exp (a' i * x + b' i) + E' i) ^ 2) x :=
      HasDerivAt.fun_sum fun i _ ↦
        hasDerivAt_deriv_log_exp_add (a' i) (b' i) (E' i) x (hE'_pos i)
    exact hL.add hR
  have hcont : Continuous (supportLossSum j₀ q q' a b a' b' n) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hdf x).continuousAt
  have hderiv_eq : deriv (supportLossSum j₀ q q' a b a' b' n) = df :=
    funext fun x ↦ (hdf x).deriv
  have hd2_pos : ∀ x : ℝ, 0 < (deriv^[2] (supportLossSum j₀ q q' a b a' b' n)) x := by
    intro x
    change 0 < deriv (deriv (supportLossSum j₀ q q' a b a' b' n)) x
    rw [hderiv_eq, (hd2f x).deriv]
    have h1 : 0 < ∑ i : Fin N,
        a i ^ 2 * E i * Real.exp (a i * x + b i) / (Real.exp (a i * x + b i) + E i) ^ 2 :=
      Finset.sum_pos (fun i _ ↦ by
        have hai := ha i
        have hEi := hE_pos i
        positivity) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have h2 : 0 ≤ ∑ i : Fin N',
        a' i ^ 2 * E' i * Real.exp (a' i * x + b' i) / (Real.exp (a' i * x + b' i) + E' i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    linarith
  have hstrict : StrictConvexOn ℝ Set.univ (supportLossSum j₀ q q' a b a' b' n) :=
    strictConvexOn_univ_of_deriv2_pos hcont hd2_pos
  refine ⟨hstrict, ?_⟩
  let M₀ : ℝ := supportLossSum j₀ q q' a b a' b' n 0
  let AL : ℝ := ∑ i : Fin N, a i
  let AR : ℝ := ∑ i : Fin N', a' i
  have hAL : 0 < AL := Finset.sum_pos (fun i _ ↦ ha i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hAR : 0 < AR := Finset.sum_pos (fun i _ ↦ ha' i) ⟨⟨0, hN'⟩, Finset.mem_univ _⟩
  let CL : ℝ := (∑ i : Fin N, (Real.log (E i) - b i)) +
    ∑ i : Fin N', (Real.log (E' i) - q' i (n i).1)
  let CR : ℝ := ∑ i : Fin N', (b' i - q' i (n i).1)
  have hlowL : ∀ x : ℝ, (-AL) * x + CL ≤ supportLossSum j₀ q q' a b a' b' n x := fun x ↦ by
    rw [hf_eq]
    have hL : (∑ i : Fin N, (Real.log (E i) - b i - a i * x)) ≤
        ∑ i : Fin N, (Real.log (Real.exp (a i * x + b i) + E i) - (a i * x + b i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlog : Real.log (E i) ≤ Real.log (Real.exp (a i * x + b i) + E i) :=
        Real.log_le_log (hE_pos i) (by linarith [Real.exp_pos (a i * x + b i)])
      linarith
    have hR : (∑ i : Fin N', (Real.log (E' i) - q' i (n i).1)) ≤
        ∑ i : Fin N', (Real.log (Real.exp (a' i * x + b' i) + E' i) - q' i (n i).1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlog : Real.log (E' i) ≤ Real.log (Real.exp (a' i * x + b' i) + E' i) :=
        Real.log_le_log (hE'_pos i) (by linarith [Real.exp_pos (a' i * x + b' i)])
      linarith
    have hsumL : (∑ i : Fin N, (Real.log (E i) - b i - a i * x)) =
        (-AL) * x + ∑ i : Fin N, (Real.log (E i) - b i) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_mul]
      dsimp only [AL]
      ring
    dsimp only [CL]
    linarith
  have hlowR : ∀ x : ℝ, AR * x + CR ≤ supportLossSum j₀ q q' a b a' b' n x := fun x ↦ by
    rw [hf_eq]
    have hL : 0 ≤ ∑ i : Fin N,
        (Real.log (Real.exp (a i * x + b i) + E i) - (a i * x + b i)) := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hlog : a i * x + b i ≤ Real.log (Real.exp (a i * x + b i) + E i) :=
        le_trans (le_of_eq (Real.log_exp _).symm)
          (Real.log_le_log (Real.exp_pos _) (by linarith [hE_pos i]))
      linarith
    have hR : (∑ i : Fin N', (a' i * x + b' i - q' i (n i).1)) ≤
        ∑ i : Fin N', (Real.log (Real.exp (a' i * x + b' i) + E' i) - q' i (n i).1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlog : a' i * x + b' i ≤ Real.log (Real.exp (a' i * x + b' i) + E' i) :=
        le_trans (le_of_eq (Real.log_exp _).symm)
          (Real.log_le_log (Real.exp_pos _) (by linarith [hE'_pos i]))
      linarith
    have hsumR : (∑ i : Fin N', (a' i * x + b' i - q' i (n i).1)) = AR * x + CR := by
      dsimp only [AR, CR]
      simp only [add_sub_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    linarith
  let R : ℝ := max 1 (max ((M₀ + 1 - CL) / AL) ((M₀ + 1 - CR) / AR))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : Set ℝ := Set.Icc (-R) R
  have hKc : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨0, ⟨by linarith, hR_pos.le⟩⟩
  obtain ⟨xStar, _, hxStarMin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
  have hxMinUniv : IsMinOn (supportLossSum j₀ q q' a b a' b' n) Set.univ xStar := by
    intro x _
    by_cases hxK : x ∈ K
    · exact hxStarMin hxK
    · have hle0 : supportLossSum j₀ q q' a b a' b' n xStar ≤ M₀ :=
        hxStarMin ⟨by linarith, hR_pos.le⟩
      have hlt : x < -R ∨ R < x := by
        by_contra hcon
        push Not at hcon
        exact hxK ⟨hcon.1, hcon.2⟩
      change supportLossSum j₀ q q' a b a' b' n xStar ≤ supportLossSum j₀ q q' a b a' b' n x
      rcases hlt with hxlo | hxhi
      · have h1 : (M₀ + 1 - CL) / AL < -x := by
          have : (M₀ + 1 - CL) / AL ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have h2 := (div_lt_iff₀ hAL).mp h1
        have h3 := hlowL x
        linarith
      · have h1 : (M₀ + 1 - CR) / AR < x := by
          have : (M₀ + 1 - CR) / AR ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have h2 := (div_lt_iff₀ hAR).mp h1
        have h3 := hlowR x
        linarith
  refine ⟨xStar, hxMinUniv, fun x₂ hx₂Min ↦ ?_⟩
  by_contra hne
  have hlt := hstrict.2 (Set.mem_univ xStar) (Set.mem_univ x₂) (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmin1 : supportLossSum j₀ q q' a b a' b' n xStar ≤
      supportLossSum j₀ q q' a b a' b' n ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • x₂) :=
    hxMinUniv (Set.mem_univ _)
  have hmin2 : supportLossSum j₀ q q' a b a' b' n x₂ ≤
      supportLossSum j₀ q q' a b a' b' n xStar :=
    hx₂Min (Set.mem_univ xStar)
  have hmin1' : supportLossSum j₀ q q' a b a' b' n xStar ≤
      supportLossSum j₀ q q' a b a' b' n x₂ :=
    hxMinUniv (Set.mem_univ x₂)
  simp only [smul_eq_mul] at hlt hmin1
  linarith

end SupportLemma

section PropositionTwo

/-- Matrix obtained from `F` by replacing entry `(i₀, j₀)` with `x`. -/
def matrixUpdateEntry {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ) (i₀ j₀ : Fin C) (x : ℝ) :
    Matrix (Fin C) (Fin C) ℝ :=
  fun i j ↦ if i = i₀ ∧ j = j₀ then x else F i j

/-- Definitional unfolding of `matrixUpdateEntry`. -/
lemma matrixUpdateEntry_def {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ) (i₀ j₀ : Fin C) (x : ℝ) :
    matrixUpdateEntry F i₀ j₀ x = fun i j ↦ if i = i₀ ∧ j = j₀ then x else F i j := rfl

private lemma strictConvexOn_and_existsUnique_isMinOn_add_const {f : ℝ → ℝ} (c : ℝ)
    (hf : StrictConvexOn ℝ Set.univ f ∧ ∃! x : ℝ, IsMinOn f Set.univ x) :
    StrictConvexOn ℝ Set.univ (fun x ↦ f x + c) ∧
      ∃! x : ℝ, IsMinOn (fun x ↦ f x + c) Set.univ x := by
  refine ⟨⟨hf.1.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩, ?_⟩
  · have hlt := hf.1.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    have hc : a * c + b * c = c := by linear_combination c * hab
    linarith
  · obtain ⟨x₀, hx₀, huniq⟩ := hf.2
    refine ⟨x₀, fun y _ ↦ add_le_add (hx₀ (Set.mem_univ y)) le_rfl, fun x₁ hx₁ ↦
      huniq x₁ fun y _ ↦ le_of_add_le_add_right (a := c) (hx₁ (Set.mem_univ y))⟩

private lemma exists_oddLabelSet_mem {C k : ℕ} (hk : 1 ≤ k) (hkC : k + 1 ≤ C)
    {i j : Fin C} (hij : i ≠ j) :
    ∃ S ∈ oddLabelSets C k i, j ∈ S := by
  classical
  let U : Finset (Fin C) := (Finset.univ.erase i).erase j
  have hUcard : k - 1 ≤ U.card := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hUcard
  refine ⟨insert j T, mem_oddLabelSets_iff.mpr ⟨?_, ?_⟩, Finset.mem_insert_self j T⟩
  · have hjT : j ∉ T := fun hmem ↦ (Finset.mem_erase.mp (hTU hmem)).1 rfl
    rw [Finset.card_insert_of_notMem hjT, hTcard]
    omega
  · simp only [Finset.mem_insert, not_or]
    exact ⟨hij, fun hmem ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hTU hmem)).2).1 rfl⟩

private def entryWeight {C : ℕ} (i₀ i : Fin C) (S : Finset (Fin C)) : ℝ :=
  if i = i₀ then 2 else if i₀ ∈ S then 1 else 0

private lemma okoMatrixSetLogits_matrixUpdateEntry {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ)
    (i₀ j₀ i : Fin C) (S : Finset (Fin C)) (hiS : i ∉ S) (x : ℝ) :
    okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S =
      Function.update (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ 0) i S) j₀
        (entryWeight i₀ i S * x + okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ 0) i S j₀) := by
  ext c
  by_cases hcj : c = j₀
  · subst hcj
    rw [Function.update_self, okoMatrixSetLogits_apply, okoMatrixSetLogits_apply, entryWeight]
    by_cases hii : i = i₀
    · subst hii
      have hrest : ∀ y ∈ S, matrixUpdateEntry F i c x y c = matrixUpdateEntry F i c 0 y c :=
        fun y hy ↦ by
          have hne : y ≠ i := fun h ↦ hiS (h ▸ hy)
          simp [matrixUpdateEntry, hne]
      rw [Finset.sum_congr rfl hrest]
      simp [matrixUpdateEntry]
    · have hi0 : matrixUpdateEntry F i₀ c x i c = matrixUpdateEntry F i₀ c 0 i c := by
        simp [matrixUpdateEntry, hii]
      rw [hi0]
      by_cases hi₀S : i₀ ∈ S
      · have hsplit := Finset.add_sum_erase S (fun y ↦ matrixUpdateEntry F i₀ c x y c) hi₀S
        have hsplit0 := Finset.add_sum_erase S (fun y ↦ matrixUpdateEntry F i₀ c 0 y c) hi₀S
        have hother : ∀ y ∈ S.erase i₀,
            matrixUpdateEntry F i₀ c x y c = matrixUpdateEntry F i₀ c 0 y c := fun y hy ↦ by
          simp [matrixUpdateEntry, (Finset.mem_erase.mp hy).1]
        rw [← hsplit, ← hsplit0, Finset.sum_congr rfl hother]
        simp [matrixUpdateEntry, hii, hi₀S]
        ring
      · have hother : ∀ y ∈ S,
            matrixUpdateEntry F i₀ c x y c = matrixUpdateEntry F i₀ c 0 y c := fun y hy ↦ by
          have hne : y ≠ i₀ := fun h ↦ hi₀S (h ▸ hy)
          simp [matrixUpdateEntry, hne]
        rw [Finset.sum_congr rfl hother]
        simp [matrixUpdateEntry, hii, hi₀S]
  · rw [Function.update_of_ne hcj, okoMatrixSetLogits_apply, okoMatrixSetLogits_apply]
    simp [matrixUpdateEntry, hcj]

private lemma okoMatrixSetLogits_matrixUpdateEntry_const {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ)
    (i₀ j₀ i : Fin C) (S : Finset (Fin C)) (hi : i ≠ i₀) (hi₀S : i₀ ∉ S) (x : ℝ) :
    okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S =
      okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ 0) i S := by
  ext c
  rw [okoMatrixSetLogits_apply, okoMatrixSetLogits_apply]
  have h1 : matrixUpdateEntry F i₀ j₀ x i c = matrixUpdateEntry F i₀ j₀ 0 i c := by
    simp [matrixUpdateEntry, hi]
  have h2 : ∀ y ∈ S, matrixUpdateEntry F i₀ j₀ x y c = matrixUpdateEntry F i₀ j₀ 0 y c :=
    fun y hy ↦ by
      have hne : y ≠ i₀ := fun h ↦ hi₀S (h ▸ hy)
      simp [matrixUpdateEntry, hne]
  rw [h1, Finset.sum_congr rfl h2]

/-- Proposition 2, hard risk: for `1 ≤ k`, `k + 1 ≤ C`, and any fixed
`F` and indices `i₀, j₀`, `x ↦ okoMatrixHardRisk C k (matrixUpdateEntry F i₀ j₀ x)` is strictly
convex on `ℝ` and admits a unique global minimizer. -/
theorem strictConvexOn_and_existsUnique_isMinOn_okoMatrixHardRisk_entry {C k : ℕ}
    (hk : 1 ≤ k) (hkC : k + 1 ≤ C) (F : Matrix (Fin C) (Fin C) ℝ) (i₀ j₀ : Fin C) :
    StrictConvexOn ℝ Set.univ (fun x ↦ okoMatrixHardRisk C k (matrixUpdateEntry F i₀ j₀ x)) ∧
      ∃! x : ℝ,
        IsMinOn (fun x ↦ okoMatrixHardRisk C k (matrixUpdateEntry F i₀ j₀ x)) Set.univ x := by
  classical
  let F₀ := matrixUpdateEntry F i₀ j₀ 0
  let Term : Type := Σ i : Fin C, {S : Finset (Fin C) // S ∈ oddLabelSets C k i}
  let pL : Finset Term := Finset.univ.filter fun t ↦ (t.1 = i₀ ∨ i₀ ∈ t.2.1) ∧ t.1 = j₀
  let pR : Finset Term := Finset.univ.filter fun t ↦ (t.1 = i₀ ∨ i₀ ∈ t.2.1) ∧ t.1 ≠ j₀
  let pC : Finset Term := Finset.univ.filter fun t ↦ ¬ (t.1 = i₀ ∨ i₀ ∈ t.2.1)
  have hL_ne : pL.Nonempty := by
    by_cases hij : i₀ = j₀
    · obtain ⟨S, hS⟩ := oddLabelSets_nonempty hkC i₀
      exact ⟨⟨i₀, ⟨S, hS⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hij⟩⟩
    · obtain ⟨S, hS, hi₀S⟩ := exists_oddLabelSet_mem hk hkC (Ne.symm hij)
      exact ⟨⟨j₀, ⟨S, hS⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi₀S, rfl⟩⟩
  have hR_ne : pR.Nonempty := by
    by_cases hij : i₀ = j₀
    · have hC2 : 2 ≤ C := by omega
      have hex : ∃ i : Fin C, i ≠ j₀ := by
        by_contra hnone
        push Not at hnone
        have hsub : Subsingleton (Fin C) := ⟨fun a b ↦ (hnone a).trans (hnone b).symm⟩
        have hc1 : C ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      obtain ⟨i, hij'⟩ := hex
      obtain ⟨S, hS, hi₀S⟩ := exists_oddLabelSet_mem hk hkC (hij ▸ hij')
      exact ⟨⟨i, ⟨S, hS⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi₀S, hij'⟩⟩
    · obtain ⟨S, hS⟩ := oddLabelSets_nonempty hkC i₀
      exact ⟨⟨i₀, ⟨S, hS⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hij⟩⟩
  let eL := pL.equivFinOfCardEq rfl
  let eR := pR.equivFinOfCardEq rfl
  let qL : Fin pL.card → Fin C → ℝ := fun r ↦
    okoMatrixSetLogits F₀ (eL.symm r).1.1 (eL.symm r).1.2.1
  let qR : Fin pR.card → Fin C → ℝ := fun r ↦
    okoMatrixSetLogits F₀ (eR.symm r).1.1 (eR.symm r).1.2.1
  let aL : Fin pL.card → ℝ := fun r ↦ entryWeight i₀ (eL.symm r).1.1 (eL.symm r).1.2.1
  let bL : Fin pL.card → ℝ := fun r ↦ qL r j₀
  let aR : Fin pR.card → ℝ := fun r ↦ entryWeight i₀ (eR.symm r).1.1 (eR.symm r).1.2.1
  let bR : Fin pR.card → ℝ := fun r ↦ qR r j₀
  let nR : Fin pR.card → {c : Fin C // c ≠ j₀} := fun r ↦
    ⟨(eR.symm r).1.1, (Finset.mem_filter.mp (eR.symm r).2).2.2⟩
  have haL : ∀ r : Fin pL.card, 0 < aL r := fun r ↦ by
    have hr := (Finset.mem_filter.mp (eL.symm r).2).2.1
    dsimp only [aL, entryWeight]
    rcases hr with h1 | h2
    · simp [h1]
    · split_ifs <;> norm_num [h2]
  have haR : ∀ r : Fin pR.card, 0 < aR r := fun r ↦ by
    have hr := (Finset.mem_filter.mp (eR.symm r).2).2.1
    dsimp only [aR, entryWeight]
    rcases hr with h1 | h2
    · simp [h1]
    · split_ifs <;> norm_num [h2]
  let constSum : ℝ :=
    ∑ t ∈ pC, -Real.log (Finset.univ.softmax (okoMatrixSetLogits F₀ t.1 t.2.1) t.1)
  have heq : (fun x : ℝ ↦ okoMatrixHardRisk C k (matrixUpdateEntry F i₀ j₀ x)) =
      fun x ↦ supportLossSum j₀ qL qR aL bL aR bR nR x + constSum := by
    ext x
    let g : Term → ℝ := fun t ↦
      -Real.log (Finset.univ.softmax
        (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) t.1 t.2.1) t.1)
    have hsigma : okoMatrixHardRisk C k (matrixUpdateEntry F i₀ j₀ x) = ∑ t : Term, g t := by
      rw [okoMatrixHardRisk_def, ← Finset.sum_neg_distrib]
      conv_rhs => rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_coe_sort (oddLabelSets C k i) fun S ↦
        -Real.log (Finset.univ.softmax
          (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S) i)).symm
    have hpart1 : (∑ t : Term, g t) =
        (∑ t ∈ Finset.univ.filter (fun t : Term ↦ t.1 = i₀ ∨ i₀ ∈ t.2.1), g t) +
          ∑ t ∈ pC, g t :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun t : Term ↦ t.1 = i₀ ∨ i₀ ∈ t.2.1) g).symm
    have hpart2 :
        (∑ t ∈ Finset.univ.filter (fun t : Term ↦ t.1 = i₀ ∨ i₀ ∈ t.2.1), g t) =
          (∑ t ∈ pL, g t) + ∑ t ∈ pR, g t := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun t : Term ↦ t.1 = i₀ ∨ i₀ ∈ t.2.1))
        (fun t : Term ↦ t.1 = j₀) g,
        Finset.filter_filter, Finset.filter_filter]
    have hLsum : (∑ t ∈ pL, g t) =
        -∑ r : Fin pL.card,
          Real.log (Finset.univ.softmax (Function.update (qL r) j₀ (aL r * x + bL r)) j₀) := by
      rw [← Finset.sum_coe_sort pL g, ← Equiv.sum_comp eL.symm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmem := Finset.mem_filter.mp (eL.symm r).2
      have hnot : (eL.symm r).1.1 ∉ (eL.symm r).1.2.1 :=
        (mem_oddLabelSets_iff.mp (eL.symm r).1.2.2).2
      dsimp only [g, qL, aL, bL]
      rw [okoMatrixSetLogits_matrixUpdateEntry F i₀ j₀ _ _ hnot x]
      exact congrArg (fun c₀ ↦ -Real.log (Finset.univ.softmax _ c₀)) hmem.2.2
    have hRsum : (∑ t ∈ pR, g t) =
        -∑ r : Fin pR.card,
          Real.log
            (Finset.univ.softmax (Function.update (qR r) j₀ (aR r * x + bR r)) (nR r).1) := by
      rw [← Finset.sum_coe_sort pR g, ← Equiv.sum_comp eR.symm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnot : (eR.symm r).1.1 ∉ (eR.symm r).1.2.1 :=
        (mem_oddLabelSets_iff.mp (eR.symm r).1.2.2).2
      dsimp only [g, qR, aR, bR, nR]
      rw [okoMatrixSetLogits_matrixUpdateEntry F i₀ j₀ _ _ hnot x]
    have hCsum : (∑ t ∈ pC, g t) = constSum := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hnot := (Finset.mem_filter.mp ht).2
      push Not at hnot
      dsimp only [g, F₀]
      rw [okoMatrixSetLogits_matrixUpdateEntry_const F i₀ j₀ _ _ hnot.1 hnot.2 x]
    rw [hsigma, hpart1, hpart2, hLsum, hRsum, hCsum, supportLossSum_def]
    ring
  rw [heq]
  exact strictConvexOn_and_existsUnique_isMinOn_add_const constSum
    (strictConvexOn_and_existsUnique_isMinOn_supportLossSum j₀ hL_ne.card_pos hR_ne.card_pos
      qL qR aL bL aR bR haL haR nR)

/-- Proposition 2, soft risk: for `1 ≤ k`, `k + 1 ≤ C`, and any fixed
`F` and indices `i₀, j₀`, `x ↦ okoMatrixSoftRisk C k (matrixUpdateEntry F i₀ j₀ x)` is strictly
convex on `ℝ` and admits a unique global minimizer. -/
theorem strictConvexOn_and_existsUnique_isMinOn_okoMatrixSoftRisk_entry {C k : ℕ}
    (hk : 1 ≤ k) (hkC : k + 1 ≤ C) (F : Matrix (Fin C) (Fin C) ℝ) (i₀ j₀ : Fin C) :
    StrictConvexOn ℝ Set.univ (fun x ↦ okoMatrixSoftRisk C k (matrixUpdateEntry F i₀ j₀ x)) ∧
      ∃! x : ℝ,
        IsMinOn (fun x ↦ okoMatrixSoftRisk C k (matrixUpdateEntry F i₀ j₀ x)) Set.univ x := by
  classical
  let F₀ := matrixUpdateEntry F i₀ j₀ 0
  let SoftTerm : Type :=
    Σ (i : Fin C) (S : {S : Finset (Fin C) // S ∈ oddLabelSets C k i}),
      Bool ⊕ {y : Fin C // y ∈ S.1}
  let target : SoftTerm → Fin C := fun st ↦
    match st.2.2 with
    | Sum.inl _ => st.1
    | Sum.inr y => y.1
  let pL : Finset SoftTerm :=
    Finset.univ.filter fun st ↦ (st.1 = i₀ ∨ i₀ ∈ st.2.1.1) ∧ target st = j₀
  let pR : Finset SoftTerm :=
    Finset.univ.filter fun st ↦ (st.1 = i₀ ∨ i₀ ∈ st.2.1.1) ∧ target st ≠ j₀
  let pC : Finset SoftTerm :=
    Finset.univ.filter fun st ↦ ¬ (st.1 = i₀ ∨ i₀ ∈ st.2.1.1)
  have hL_ne : pL.Nonempty := by
    by_cases hij : i₀ = j₀
    · obtain ⟨S, hS⟩ := oddLabelSets_nonempty hkC i₀
      exact ⟨⟨i₀, ⟨S, hS⟩, Sum.inl true⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hij⟩⟩
    · obtain ⟨S, hS, hi₀S⟩ := exists_oddLabelSet_mem hk hkC (Ne.symm hij)
      exact ⟨⟨j₀, ⟨S, hS⟩, Sum.inl true⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi₀S, rfl⟩⟩
  have hR_ne : pR.Nonempty := by
    obtain ⟨S, hS⟩ := oddLabelSets_nonempty hkC i₀
    by_cases hij : i₀ = j₀
    · have hSmem := mem_oddLabelSets_iff.mp hS
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := hSne
      have hyne : y ≠ j₀ := fun h ↦ hSmem.2 (hij ▸ (h ▸ hy))
      exact ⟨⟨i₀, ⟨S, hS⟩, Sum.inr ⟨y, hy⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hyne⟩⟩
    · exact ⟨⟨i₀, ⟨S, hS⟩, Sum.inl true⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl, hij⟩⟩
  let eL := pL.equivFinOfCardEq rfl
  let eR := pR.equivFinOfCardEq rfl
  let qL : Fin pL.card → Fin C → ℝ := fun r ↦
    okoMatrixSetLogits F₀ (eL.symm r).1.1 (eL.symm r).1.2.1.1
  let qR : Fin pR.card → Fin C → ℝ := fun r ↦
    okoMatrixSetLogits F₀ (eR.symm r).1.1 (eR.symm r).1.2.1.1
  let aL : Fin pL.card → ℝ := fun r ↦ entryWeight i₀ (eL.symm r).1.1 (eL.symm r).1.2.1.1
  let bL : Fin pL.card → ℝ := fun r ↦ qL r j₀
  let aR : Fin pR.card → ℝ := fun r ↦ entryWeight i₀ (eR.symm r).1.1 (eR.symm r).1.2.1.1
  let bR : Fin pR.card → ℝ := fun r ↦ qR r j₀
  let nR : Fin pR.card → {c : Fin C // c ≠ j₀} := fun r ↦
    ⟨target (eR.symm r).1, (Finset.mem_filter.mp (eR.symm r).2).2.2⟩
  have haL : ∀ r : Fin pL.card, 0 < aL r := fun r ↦ by
    have hr := (Finset.mem_filter.mp (eL.symm r).2).2.1
    dsimp only [aL, entryWeight]
    rcases hr with h1 | h2
    · simp [h1]
    · split_ifs <;> norm_num [h2]
  have haR : ∀ r : Fin pR.card, 0 < aR r := fun r ↦ by
    have hr := (Finset.mem_filter.mp (eR.symm r).2).2.1
    dsimp only [aR, entryWeight]
    rcases hr with h1 | h2
    · simp [h1]
    · split_ifs <;> norm_num [h2]
  let constSum : ℝ :=
    ∑ st ∈ pC, -Real.log (Finset.univ.softmax (okoMatrixSetLogits F₀ st.1 st.2.1.1) (target st))
  have heq : (fun x : ℝ ↦ okoMatrixSoftRisk C k (matrixUpdateEntry F i₀ j₀ x)) =
      fun x ↦ supportLossSum j₀ qL qR aL bL aR bR nR x + constSum := by
    ext x
    let g : SoftTerm → ℝ := fun st ↦
      -Real.log (Finset.univ.softmax
        (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) st.1 st.2.1.1) (target st))
    have hsigma : okoMatrixSoftRisk C k (matrixUpdateEntry F i₀ j₀ x) = ∑ st : SoftTerm, g st := by
      rw [okoMatrixSoftRisk_def, ← Finset.sum_neg_distrib]
      conv_rhs => rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ∀ S : {S : Finset (Fin C) // S ∈ oddLabelSets C k i},
          (∑ idx : Bool ⊕ {y : Fin C // y ∈ S.1},
            -Real.log (Finset.univ.softmax
              (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S.1)
              (match idx with | Sum.inl _ => i | Sum.inr y => y.1))) =
          -(2 * Real.log (Finset.univ.softmax
              (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S.1) i) +
            ∑ y ∈ S.1, Real.log (Finset.univ.softmax
              (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S.1) y)) := fun S ↦ by
        rw [Fintype.sum_sum_type, Fintype.sum_bool,
          Finset.sum_coe_sort S.1 (fun y ↦ -Real.log (Finset.univ.softmax
            (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S.1) y)),
          Finset.sum_neg_distrib]
        ring
      conv_rhs => rw [Fintype.sum_sigma]
      rw [← Finset.sum_neg_distrib,
        ← Finset.sum_coe_sort (oddLabelSets C k i) (fun S ↦
          -(2 * Real.log (Finset.univ.softmax
              (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S) i) +
            ∑ y ∈ S, Real.log (Finset.univ.softmax
              (okoMatrixSetLogits (matrixUpdateEntry F i₀ j₀ x) i S) y)))]
      refine Finset.sum_congr rfl fun S _ ↦ (hinner S).symm.trans ?_
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      cases idx <;> rfl
    have hpart1 : (∑ st : SoftTerm, g st) =
        (∑ st ∈ Finset.univ.filter (fun st : SoftTerm ↦ st.1 = i₀ ∨ i₀ ∈ st.2.1.1), g st) +
          ∑ st ∈ pC, g st :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun st : SoftTerm ↦ st.1 = i₀ ∨ i₀ ∈ st.2.1.1) g).symm
    have hpart2 :
        (∑ st ∈ Finset.univ.filter (fun st : SoftTerm ↦ st.1 = i₀ ∨ i₀ ∈ st.2.1.1), g st) =
          (∑ st ∈ pL, g st) + ∑ st ∈ pR, g st := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun st : SoftTerm ↦ st.1 = i₀ ∨ i₀ ∈ st.2.1.1))
        (fun st : SoftTerm ↦ target st = j₀) g,
        Finset.filter_filter, Finset.filter_filter]
    have hLsum : (∑ st ∈ pL, g st) =
        -∑ r : Fin pL.card,
          Real.log (Finset.univ.softmax (Function.update (qL r) j₀ (aL r * x + bL r)) j₀) := by
      rw [← Finset.sum_coe_sort pL g, ← Equiv.sum_comp eL.symm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmem := Finset.mem_filter.mp (eL.symm r).2
      have hnot : (eL.symm r).1.1 ∉ (eL.symm r).1.2.1.1 :=
        (mem_oddLabelSets_iff.mp (eL.symm r).1.2.1.2).2
      dsimp only [g, qL, aL, bL]
      rw [okoMatrixSetLogits_matrixUpdateEntry F i₀ j₀ _ _ hnot x, hmem.2.2]
    have hRsum : (∑ st ∈ pR, g st) =
        -∑ r : Fin pR.card,
          Real.log
            (Finset.univ.softmax (Function.update (qR r) j₀ (aR r * x + bR r)) (nR r).1) := by
      rw [← Finset.sum_coe_sort pR g, ← Equiv.sum_comp eR.symm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnot : (eR.symm r).1.1 ∉ (eR.symm r).1.2.1.1 :=
        (mem_oddLabelSets_iff.mp (eR.symm r).1.2.1.2).2
      dsimp only [g, qR, aR, bR, nR]
      rw [okoMatrixSetLogits_matrixUpdateEntry F i₀ j₀ _ _ hnot x]
    have hCsum : (∑ st ∈ pC, g st) = constSum := by
      refine Finset.sum_congr rfl fun st ht ↦ ?_
      have hnot := (Finset.mem_filter.mp ht).2
      push Not at hnot
      dsimp only [g, F₀]
      rw [okoMatrixSetLogits_matrixUpdateEntry_const F i₀ j₀ _ _ hnot.1 hnot.2 x]
    rw [hsigma, hpart1, hpart2, hLsum, hRsum, hCsum, supportLossSum_def]
    ring
  rw [heq]
  exact strictConvexOn_and_existsUnique_isMinOn_add_const constSum
    (strictConvexOn_and_existsUnique_isMinOn_supportLossSum j₀ hL_ne.card_pos hR_ne.card_pos
      qL qR aL bL aR bR haL haR nR)

end PropositionTwo

end Papers.arxiv_2307_02245
