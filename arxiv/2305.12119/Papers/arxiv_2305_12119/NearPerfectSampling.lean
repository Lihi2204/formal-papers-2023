module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2305_12119.CutPruning
public import Papers.arxiv_2305_12119.Defs
public import Papers.arxiv_2305_12119.TruncatedRSD

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration and Sampling Stages for Near-Perfect Matchings

Formalizes Stages 1 and 3 of Theorem `thm:high-prob` (`main.tex:579-627`) of `arXiv:2305.12119`:

1. **Stage 1 (`stage1_hoeffding_bound`)**: empirical averaging of `h = O_{ε,C}(n³)` independent
   runs of `TruncatedRSD(P, m₀)` concentrates simultaneously on all `16^n` subset pairs `(S, T)`
   with empirical cut weight `≥ ε/10` via Hoeffding's inequality
   (`Cslib.Probability.PMF.pi_sum_ge_mean_add`).
2. **Stage 3 (`stage3_single_size_bound`, `stage3_single_thin_bound`)**: independent edge sampling
   from the pruned fractional matching `x''` with probabilities `1 - (1 - x''_e)^K` yields a
   bipartite graph whose maximum matching (`Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching`) has
   size `≥ (1 - ε) n` with probability `≥ 1/2` (via König's theorem `bipartiteMatching_correct`)
   and is `O_{ε,C}(log n)`-thin across every fundamental cut with probability
   `≥ 1 - 1 / (4 R n^C)` (via Chernoff `Cslib.Probability.PMF.pi_sum_ge_le_exp` and Karger's
   fundamental-cut bound `card_fundamentalCutsLe`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 7 (`sec:near-perfect`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.MaxFlow (bipartiteMatching bipartiteMatching_correct)
open Cslib.Probability.PMF (pi pi_apply toOuterMeasure_apply_toReal
  toOuterMeasure_toReal_add_compl pi_sum_ge_mean_add pi_sum_ge_le_exp)

/-! ### Finite PMF utilities (`uniformPMF`, `coinPMF`, union/map/bind bounds) -/

/-- Uniform probability mass function on a nonempty finite type `α`. -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  ⟨fun _ ↦ ((Fintype.card α : ENNReal))⁻¹, by
    have hsum : (∑ _ : α, ((Fintype.card α : ENNReal))⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne0 : (Fintype.card α : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have htop : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      exact ENNReal.mul_inv_cancel hne0 htop
    exact hsum ▸ hasSum_fintype _⟩

theorem uniformPMF_apply_toReal {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (uniformPMF α a).toReal = (Fintype.card α : ℝ)⁻¹ := by
  change ((Fintype.card α : ENNReal)⁻¹).toReal = _
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Bernoulli coin-flip PMF on `Bool` with `ℙ[true] = p` for `p ∈ [0, 1]`. -/
noncomputable def coinPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ ENNReal.ofReal (if b then p else 1 - p), by
    have hsum : (∑ b : Bool, ENNReal.ofReal (if b then p else 1 - p)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      have h1 : p + (1 - p) = 1 := by ring
      rw [h1, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

theorem coinPMF_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal (if true then p else 1 - p)).toReal = p
  simp [ENNReal.toReal_ofReal hp0]

theorem coinPMF_apply_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (coinPMF p hp0 hp1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (if false then p else 1 - p)).toReal = 1 - p
  simp [ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]

theorem mem_support_coinPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    true ∈ (coinPMF p hp0 hp1).support ↔ 0 < p := by
  rw [PMF.mem_support_iff]
  change ENNReal.ofReal (if true then p else 1 - p) ≠ 0 ↔ 0 < p
  simp

private theorem toOuterMeasure_empty_toReal {α : Type*} [Finite α] (p : PMF α) :
    (p.toOuterMeasure ∅).toReal = 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal]
  simp

theorem toOuterMeasure_toReal_mono {α : Type*} [Finite α] (p : PMF α)
    {E₁ E₂ : Set α} (hsub : E₁ ⊆ E₂) :
    (p.toOuterMeasure E₁).toReal ≤ (p.toOuterMeasure E₂).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases h1 : a ∈ E₁
  · simp [h1, hsub h1]
  · split_ifs <;> positivity

theorem toOuterMeasure_toReal_union_le {α : Type*} [Finite α] (p : PMF α)
    (E₁ E₂ : Set α) :
    (p.toOuterMeasure (E₁ ∪ E₂)).toReal ≤
      (p.toOuterMeasure E₁).toReal + (p.toOuterMeasure E₂).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases h1 : a ∈ E₁ <;> by_cases h2 : a ∈ E₂ <;> simp [h1, h2]

theorem toOuterMeasure_toReal_biUnion_le {α ι : Type*} [Finite α] (p : PMF α)
    (I : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ I, E i)).toReal ≤ ∑ i ∈ I, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hunion : (⋃ j ∈ insert i I, E j) = E i ∪ (⋃ j ∈ I, E j) := by
      ext a; simp
    rw [hunion, Finset.sum_insert hi]
    have h2 := toOuterMeasure_toReal_union_le p (E i) (⋃ j ∈ I, E j)
    linarith

theorem toOuterMeasure_toReal_map {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) (E : Set β) :
    ((p.map f).toOuterMeasure E).toReal = (p.toOuterMeasure (f ⁻¹' E)).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  have h1 : ∀ b : β, ((p.map f) b).toReal =
      ∑ a : α, if b = f a then (p a).toReal else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs
      · exact p.apply_ne_top a
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  simp_rw [h1]
  have h2 : ∑ b : β, (if b ∈ E then ∑ a : α, (if b = f a then (p a).toReal else 0) else 0) =
      ∑ b : β, ∑ a : α, (if b ∈ E ∧ b = f a then (p a).toReal else 0) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hb
    · refine Finset.sum_congr rfl fun a _ ↦ by simp [hb]
    · simp [hb]
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · simp [Set.mem_preimage]
  · intro b _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem toOuterMeasure_toReal_bind_le {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : α → PMF β) {G : Set α} {B : Set β} {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (h1 : (p.toOuterMeasure Gᶜ).toReal ≤ δ₁)
    (h2 : ∀ a ∈ G, ((q a).toOuterMeasure B).toReal ≤ δ₂) :
    ((p.bind q).toOuterMeasure B).toReal ≤ δ₁ + δ₂ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hbind : ∀ b : β, ((p.bind q) b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := by
    intro b
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b))]
    exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul
  rw [toOuterMeasure_apply_toReal]
  simp_rw [hbind]
  have hswap : ∑ b : β, (if b ∈ B then ∑ a : α, (p a).toReal * (q a b).toReal else 0) =
      ∑ a : α, (p a).toReal * ((q a).toOuterMeasure B).toReal := by
    have hstep : ∀ b : β, (if b ∈ B then ∑ a : α, (p a).toReal * (q a b).toReal else 0) =
        ∑ a : α, (p a).toReal * (if b ∈ B then (q a b).toReal else 0) := by
      intro b; split_ifs with hb <;> simp
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum, toOuterMeasure_apply_toReal]
  rw [hswap]
  have hsplit : ∑ a : α, (p a).toReal * ((q a).toOuterMeasure B).toReal =
      (∑ a : α, if a ∈ Gᶜ then (p a).toReal * ((q a).toOuterMeasure B).toReal else 0) +
      (∑ a : α, if a ∈ G then (p a).toReal * ((q a).toOuterMeasure B).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ G <;> simp [ha]
  rw [hsplit]
  have hpart1 : (∑ a : α, if a ∈ Gᶜ then (p a).toReal * ((q a).toOuterMeasure B).toReal else 0) ≤
      (p.toOuterMeasure Gᶜ).toReal := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs
    · have hle1 : ((q a).toOuterMeasure B).toReal ≤ 1 := by
        have hsum := toOuterMeasure_toReal_add_compl (q a) B
        have hnn : 0 ≤ ((q a).toOuterMeasure Bᶜ).toReal := ENNReal.toReal_nonneg
        linarith
      calc (p a).toReal * ((q a).toOuterMeasure B).toReal ≤ (p a).toReal * 1 :=
            mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
        _ = (p a).toReal := mul_one _
    · exact le_rfl
  have hpart2 : (∑ a : α, if a ∈ G then (p a).toReal * ((q a).toOuterMeasure B).toReal else 0) ≤
      δ₂ := by
    calc
      (∑ a : α, if a ∈ G then (p a).toReal * ((q a).toOuterMeasure B).toReal else 0)
          ≤ ∑ a : α, (p a).toReal * δ₂ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            split_ifs with ha
            · exact mul_le_mul_of_nonneg_left (h2 a ha) ENNReal.toReal_nonneg
            · exact mul_nonneg ENNReal.toReal_nonneg hδ₂
      _ = (∑ a : α, (p a).toReal) * δ₂ := (Finset.sum_mul _ _ _).symm
      _ = 1 * δ₂ := by
            congr 1
            have h1 := toOuterMeasure_apply_toReal p Set.univ
            simp only [Set.mem_univ, ↓reduceIte] at h1
            rw [← h1]
            have htot := toOuterMeasure_toReal_add_compl p Set.univ
            rw [Set.compl_univ, toOuterMeasure_empty_toReal, add_zero] at htot
            exact htot
      _ = δ₂ := one_mul _
  linarith

theorem toOuterMeasure_pi_all_le {α : Type*} [Finite α] {R : ℕ}
    (p : PMF α) (E : Set α) {r : ℝ} (hE : (p.toOuterMeasure E).toReal ≤ r) :
    ((pi fun _ : Fin R ↦ p).toOuterMeasure {ω | ∀ j : Fin R, ω j ∈ E}).toReal ≤ r ^ R := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hterm : ∀ ω : Fin R → α,
      (if ω ∈ {ω | ∀ j : Fin R, ω j ∈ E} then ((pi fun _ : Fin R ↦ p) ω).toReal else 0) =
        ∏ j : Fin R, if ω j ∈ E then (p (ω j)).toReal else 0 := by
    intro ω
    rw [pi_apply, ENNReal.toReal_prod]
    by_cases hall : ∀ j : Fin R, ω j ∈ E
    · have hmem : ω ∈ {ω | ∀ j : Fin R, ω j ∈ E} := hall
      simp only [hmem, ↓reduceIte]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [hall j]
    · have hnot : ω ∉ {ω | ∀ j : Fin R, ω j ∈ E} := hall
      simp only [hnot, ↓reduceIte]
      push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])).symm
  have hsum_eq :
      ((pi fun _ : Fin R ↦ p).toOuterMeasure {ω | ∀ j : Fin R, ω j ∈ E}).toReal =
        ∑ ω : Fin R → α, ∏ j : Fin R, if ω j ∈ E then (p (ω j)).toReal else 0 := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    convert hterm ω
  rw [hsum_eq, ← Fintype.prod_sum (fun (_ : Fin R) (a : α) ↦ if a ∈ E then (p a).toReal else 0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbase : ∑ a : α, (if a ∈ E then (p a).toReal else 0) = (p.toOuterMeasure E).toReal :=
    (toOuterMeasure_apply_toReal p E).symm
  rw [hbase]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hE R

theorem toOuterMeasure_pi_coinPMF_all_false {ι : Type*} [Fintype ι]
    (prob : ι → ℝ) (h0 : ∀ i, 0 ≤ prob i) (h1 : ∀ i, prob i ≤ 1) (I : Finset ι) :
    ((pi fun i : ι ↦ coinPMF (prob i) (h0 i) (h1 i)).toOuterMeasure
      {H | ∀ i ∈ I, H i = false}).toReal = ∏ i ∈ I, (1 - prob i) := by
  classical
  have hterm : ∀ H : ι → Bool,
      (if H ∈ {H | ∀ i ∈ I, H i = false} then
        ((pi fun i : ι ↦ coinPMF (prob i) (h0 i) (h1 i)) H).toReal else 0) =
      ∏ i : ι, if i ∈ I → H i = false then
        (coinPMF (prob i) (h0 i) (h1 i) (H i)).toReal else 0 := by
    intro H
    rw [pi_apply, ENNReal.toReal_prod]
    by_cases hall : ∀ i ∈ I, H i = false
    · have hmem : H ∈ {H | ∀ i ∈ I, H i = false} := hall
      simp only [hmem, ↓reduceIte]
      exact Finset.prod_congr rfl fun i _ ↦ by
        by_cases hI : i ∈ I
        · simp [hI, hall i hI]
        · simp [hI]
    · have hnot : H ∉ {H | ∀ i ∈ I, H i = false} := hall
      simp only [hnot, ↓reduceIte]
      push Not at hall
      rcases hall with ⟨i₀, hi₀I, hi₀⟩
      have hbad : ¬ (i₀ ∈ I → H i₀ = false) := fun h ↦ hi₀ (h hi₀I)
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hbad])).symm
  have hsum_eq :
      ((pi fun i : ι ↦ coinPMF (prob i) (h0 i) (h1 i)).toOuterMeasure
        {H | ∀ i ∈ I, H i = false}).toReal =
        ∑ H : ι → Bool, ∏ i : ι, if i ∈ I → H i = false then
          (coinPMF (prob i) (h0 i) (h1 i) (H i)).toReal else 0 := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    convert hterm H
  rw [hsum_eq, ← Fintype.prod_sum (fun (i : ι) (b : Bool) ↦
    if i ∈ I → b = false then (coinPMF (prob i) (h0 i) (h1 i) b).toReal else 0)]
  have hfac : ∀ i : ι,
      ∑ b : Bool, (if i ∈ I → b = false then (coinPMF (prob i) (h0 i) (h1 i) b).toReal else 0) =
        if i ∈ I then 1 - prob i else 1 := by
    intro i
    rw [Fintype.sum_bool]
    have hpt := coinPMF_apply_true (h0 i) (h1 i)
    have hpf := coinPMF_apply_false (h0 i) (h1 i)
    by_cases hi : i ∈ I
    · simp [hi, hpf]
    · simp [hi, hpt, hpf]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1; ext i; simp

/-! ### Stage 1: Empirical `TruncatedRSD` estimation via Hoeffding (`main.tex:613-619`) -/

/-- Empirical fractional matching `x'` obtained by averaging `h` independent runs of
`TruncatedRSD(P, m₀)`. -/
noncomputable def empMatrix {n h : ℕ} (P : Profile n) (m₀ : ℕ)
    (ω : Fin h → Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b ↦ ((h : ℝ)⁻¹) *
    ∑ j : Fin h, if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0

theorem empMatrix_apply {n h : ℕ} (P : Profile n) (m₀ : ℕ)
    (ω : Fin h → Equiv.Perm (Fin n)) (a b : Fin n) :
    empMatrix P m₀ ω a b =
      ((h : ℝ)⁻¹) *
        ∑ j : Fin h, if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0 := by
  rfl

theorem empMatrix_isFractionalMatching {n h : ℕ} (hh : 1 ≤ h) (P : Profile n) (m₀ : ℕ)
    (ω : Fin h → Equiv.Perm (Fin n)) :
    IsFractionalMatching (empMatrix P m₀ ω) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  rw [isFractionalMatching_iff]
  refine ⟨fun a b ↦ mul_nonneg (inv_nonneg.2 (le_of_lt hh_pos))
      (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num),
    fun a ↦ ?_, fun b ↦ ?_⟩
  · unfold empMatrix
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ j : Fin h,
        ∑ b : Fin n, (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) ≤ 1 := by
      intro j
      by_cases hex : ∃ b : Fin n, (a, b) ∈ truncatedRSDMatch P m₀ (ω j)
      · rcases hex with ⟨b₀, hb₀⟩
        rw [Finset.sum_eq_single b₀]
        · simp [hb₀]
        · intro b _ hne
          have hnot : (a, b) ∉ truncatedRSDMatch P m₀ (ω j) := fun hb ↦
            hne (congrArg Prod.snd
              (((isPartialMatching_iff _).1 (truncatedRSDMatch_isPartialMatching P m₀ (ω j))).1
                (a, b) hb (a, b₀) hb₀ rfl))
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have h0 : ∑ b : Fin n,
            (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by simp [hex b]
        linarith
    calc
      ((h : ℝ)⁻¹) * ∑ j : Fin h, ∑ b : Fin n,
            (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0)
          ≤ ((h : ℝ)⁻¹) * ∑ _j : Fin h, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hinner j)
              (inv_nonneg.2 (le_of_lt hh_pos))
      _ = ((h : ℝ)⁻¹) * (h : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hh_pos)
  · unfold empMatrix
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ j : Fin h,
        ∑ a : Fin n, (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) ≤ 1 := by
      intro j
      by_cases hex : ∃ a : Fin n, (a, b) ∈ truncatedRSDMatch P m₀ (ω j)
      · rcases hex with ⟨a₀, ha₀⟩
        rw [Finset.sum_eq_single a₀]
        · simp [ha₀]
        · intro a _ hne
          have hnot : (a, b) ∉ truncatedRSDMatch P m₀ (ω j) := fun ha ↦
            hne (congrArg Prod.fst
              (((isPartialMatching_iff _).1 (truncatedRSDMatch_isPartialMatching P m₀ (ω j))).2
                (a, b) ha (a₀, b) ha₀ rfl))
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hex
        have h0 : ∑ a : Fin n,
            (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ ↦ by simp [hex a]
        linarith
    calc
      ((h : ℝ)⁻¹) * ∑ j : Fin h, ∑ a : Fin n,
            (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0)
          ≤ ((h : ℝ)⁻¹) * ∑ _j : Fin h, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hinner j)
              (inv_nonneg.2 (le_of_lt hh_pos))
      _ = ((h : ℝ)⁻¹) * (h : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hh_pos)

theorem sum_empMatrix {n h : ℕ} (hh : 1 ≤ h) (P : Profile n) {m₀ : ℕ} (hm₀ : m₀ ≤ n)
    (ω : Fin h → Equiv.Perm (Fin n)) :
    ∑ a : Fin n, ∑ b : Fin n, empMatrix P m₀ ω a b = (m₀ : ℝ) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  unfold empMatrix
  have hswap : ∑ a : Fin n, ∑ b : Fin n, ((h : ℝ)⁻¹) *
      ∑ j : Fin h, (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) =
      ((h : ℝ)⁻¹) * ∑ j : Fin h, ∑ a : Fin n, ∑ b : Fin n,
        if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0 := by
    have h1 : ∀ a : Fin n, ∑ b : Fin n, ((h : ℝ)⁻¹) *
        ∑ j : Fin h, (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) =
        ((h : ℝ)⁻¹) * ∑ j : Fin h, ∑ b : Fin n,
          (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) := fun a ↦ by
      rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ j : Fin h,
      ∑ a : Fin n, ∑ b : Fin n,
        (if (a, b) ∈ truncatedRSDMatch P m₀ (ω j) then (1 : ℝ) else 0) = (m₀ : ℝ) := by
    intro j
    rw [← Finset.sum_product']
    have huniv :
        (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) = Finset.univ := by
      ext p; simp
    rw [huniv, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦ p ∈ truncatedRSDMatch P m₀ (ω j)) =
        truncatedRSDMatch P m₀ (ω j) := by
      ext p; simp
    rw [hfilt, card_truncatedRSDMatch P hm₀ (ω j)]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (ne_of_gt hh_pos)]

private theorem pairCutCount_eq_sum_pairs {n : ℕ} (M : Finset (Fin n × Fin n))
    (S T : Finset (Fin n ⊕ Fin n)) :
    pairCutCount M S T =
      ∑ a : Fin n, ∑ b : Fin n,
        if (.inl a ∈ S ∧ .inr b ∈ T) ∨ (.inl a ∈ T ∧ .inr b ∈ S) then
          (if (a, b) ∈ M then (1 : ℝ) else 0) else 0 := by
  symm
  rw [pairCutCount_eq, ← Finset.sum_product']
  have huniv : (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) = Finset.univ := by
    ext p; simp
  rw [huniv]
  have hstep : ∀ p : Fin n × Fin n,
      (if (.inl p.1 ∈ S ∧ .inr p.2 ∈ T) ∨ (.inl p.1 ∈ T ∧ .inr p.2 ∈ S) then
        (if p ∈ M then (1 : ℝ) else 0) else 0) =
      if p ∈ M then
        (if (.inl p.1 ∈ S ∧ .inr p.2 ∈ T) ∨ (.inl p.1 ∈ T ∧ .inr p.2 ∈ S) then (1 : ℝ) else 0)
      else 0 := fun p ↦ by by_cases h1 : p ∈ M <;> split_ifs <;> rfl
  simp_rw [hstep]
  rw [← Finset.sum_filter]
  congr 1; ext p; simp

theorem stage1_hoeffding_bound {n C : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (P : Profile n) {m₀ : ℕ} (hm₀ : m₀ ≤ n) :
    let h : ℕ := max 1 (Nat.ceil ((200 * (n : ℝ) ^ 2 / ε ^ 2) *
      (3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2)))
    let p1 : PMF (Fin h → Equiv.Perm (Fin n)) :=
      pi fun _ : Fin h ↦ uniformPMF (Equiv.Perm (Fin n))
    (p1.toOuterMeasure
      { ω | ∃ S T : Finset (Fin n ⊕ Fin n),
        ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) S T ∧
        2 * pairCutWeight (truncatedRSDMatrix P m₀) S T <
          pairCutWeight (empMatrix P m₀ ω) S T }).toReal ≤
      1 / (4 * (n : ℝ) ^ C) := by
  intro h p1
  have hh1 : 1 ≤ h := le_max_left _ _
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hh_ge : (200 * (n : ℝ) ^ 2 / ε ^ 2) * (3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2) ≤
      (h : ℝ) := by
    have hle_nat :
        Nat.ceil ((200 * (n : ℝ) ^ 2 / ε ^ 2) *
          (3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2)) ≤ h := le_max_right _ _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle_nat)
  -- Single-pair Hoeffding bound.
  have hpair : ∀ S T : Finset (Fin n ⊕ Fin n),
      (p1.toOuterMeasure
        { ω | ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) S T ∧
          2 * pairCutWeight (truncatedRSDMatrix P m₀) S T <
            pairCutWeight (empMatrix P m₀ ω) S T }).toReal ≤
        Real.exp (-(3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2)) := by
    intro S T
    let score : Equiv.Perm (Fin n) → ℝ := fun σ ↦
      pairCutCount (truncatedRSDMatch P m₀ σ) S T
    have hscore_bd : ∀ σ : Equiv.Perm (Fin n), score σ ∈ Set.Icc (0 : ℝ) (n : ℝ) := by
      intro σ
      refine ⟨pairCutCount_nonneg _ S T, ?_⟩
      calc
        pairCutCount (truncatedRSDMatch P m₀ σ) S T
            ≤ ((truncatedRSDMatch P m₀ σ).card : ℝ) := pairCutCount_le_card _ S T
        _ = (m₀ : ℝ) := by rw [card_truncatedRSDMatch P hm₀ σ]
        _ ≤ (n : ℝ) := by exact_mod_cast hm₀
    have hmean_eq : ∀ _j : Fin h,
        ∑ σ : Equiv.Perm (Fin n),
          ((uniformPMF (Equiv.Perm (Fin n)) σ).toReal) * score σ =
          pairCutWeight (truncatedRSDMatrix P m₀) S T := by
      intro _
      have hunif : ∀ σ : Equiv.Perm (Fin n),
          (uniformPMF (Equiv.Perm (Fin n)) σ).toReal = (Nat.factorial n : ℝ)⁻¹ := fun σ ↦ by
        rw [uniformPMF_apply_toReal, Fintype.card_perm, Fintype.card_fin]
      simp_rw [hunif]
      rw [← Finset.mul_sum, pairCutWeight_eq]
      simp_rw [score, pairCutCount_eq_sum_pairs]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [truncatedRSDMatrix_apply]
      split_ifs <;> simp
    have hemp_sum : ∀ ω : Fin h → Equiv.Perm (Fin n),
        ∑ j : Fin h, score (ω j) = (h : ℝ) * pairCutWeight (empMatrix P m₀ ω) S T := by
      intro ω
      rw [pairCutWeight_eq]
      simp_rw [score, pairCutCount_eq_sum_pairs]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [empMatrix_apply]
      split_ifs
      · rw [mul_inv_cancel_left₀ (ne_of_gt hh_pos)]
      · simp
    have hsub :
        { ω | ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) S T ∧
            2 * pairCutWeight (truncatedRSDMatrix P m₀) S T <
              pairCutWeight (empMatrix P m₀ ω) S T } ⊆
        { ω | (∑ j : Fin h, ∑ σ : Equiv.Perm (Fin n),
            (uniformPMF (Equiv.Perm (Fin n)) σ).toReal * score σ) +
              (h : ℝ) * (ε / 20) ≤ ∑ j : Fin h, score (ω j) } := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [Finset.sum_congr rfl fun j _ ↦ hmean_eq j]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hemp_sum]
      have hgap : pairCutWeight (truncatedRSDMatrix P m₀) S T + ε / 20 ≤
          pairCutWeight (empMatrix P m₀ ω) S T := by linarith
      nlinarith
    have hhoeff := pi_sum_ge_mean_add
      (p := fun _ : Fin h ↦ uniformPMF (Equiv.Perm (Fin n)))
      (score := fun _ ↦ score) (bound := (n : ℝ)) (ε := (h : ℝ) * (ε / 20))
      (le_of_lt hn_pos) (fun _ σ _ ↦ hscore_bd σ) (by positivity)
    refine le_trans (toOuterMeasure_toReal_mono p1 hsub) (le_trans hhoeff ?_)
    rw [Fintype.card_fin]
    apply Real.exp_le_exp.2
    have hexp_eq : -2 * ((h : ℝ) * (ε / 20)) ^ 2 / ((h : ℝ) * (n : ℝ) ^ 2) =
        -((h : ℝ) * ε ^ 2 / (200 * (n : ℝ) ^ 2)) := by
      field_simp [ne_of_gt hh_pos, ne_of_gt hn_pos]
      ring
    rw [hexp_eq]
    have hden_pos : (0 : ℝ) < 200 * (n : ℝ) ^ 2 := by positivity
    have h1 : 3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2 ≤
        (h : ℝ) * ε ^ 2 / (200 * (n : ℝ) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right hh_ge (show 0 ≤ ε ^ 2 by positivity)
      have hsimp : (200 * (n : ℝ) ^ 2 / ε ^ 2) *
          (3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2) * ε ^ 2 =
          (3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2) * (200 * (n : ℝ) ^ 2) := by
        field_simp [ne_of_gt hε0]
      linarith
    linarith
  -- Union bound over all `16^n` pairs `(S, T)`.
  have hunion :
      { ω : Fin h → Equiv.Perm (Fin n) | ∃ S T : Finset (Fin n ⊕ Fin n),
        ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) S T ∧
        2 * pairCutWeight (truncatedRSDMatrix P m₀) S T <
          pairCutWeight (empMatrix P m₀ ω) S T } =
      ⋃ p ∈ (Finset.univ : Finset (Finset (Fin n ⊕ Fin n) × Finset (Fin n ⊕ Fin n))),
        { ω : Fin h → Equiv.Perm (Fin n) | ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) p.1 p.2 ∧
          2 * pairCutWeight (truncatedRSDMatrix P m₀) p.1 p.2 <
            pairCutWeight (empMatrix P m₀ ω) p.1 p.2 } := by
    ext ω; simp
  rw [hunion]
  refine le_trans (toOuterMeasure_toReal_biUnion_le p1 _ _) ?_
  calc
    ∑ p ∈ (Finset.univ : Finset (Finset (Fin n ⊕ Fin n) × Finset (Fin n ⊕ Fin n))),
        (p1.toOuterMeasure { ω | ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) p.1 p.2 ∧
          2 * pairCutWeight (truncatedRSDMatrix P m₀) p.1 p.2 <
            pairCutWeight (empMatrix P m₀ ω) p.1 p.2 }).toReal
        ≤ ∑ _p ∈ (Finset.univ : Finset (Finset (Fin n ⊕ Fin n) × Finset (Fin n ⊕ Fin n))),
            Real.exp (-(3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2)) :=
          Finset.sum_le_sum fun p _ ↦ hpair p.1 p.2
    _ = ((16 : ℝ) ^ n) * Real.exp (-(3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
            Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          have hpow : 2 ^ (n + n) * 2 ^ (n + n) = 16 ^ n := by
            rw [← pow_add, show n + n + (n + n) = 4 * n by omega, pow_mul]
            norm_num
          exact_mod_cast hpow
    _ ≤ Real.exp (3 * (n : ℝ)) * Real.exp (-(3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have h16_le : (16 : ℝ) ≤ Real.exp 3 := by
            have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add, ← Real.exp_add]; norm_num
            rw [h3]
            nlinarith
          calc
            (16 : ℝ) ^ n ≤ (Real.exp 3) ^ n := pow_le_pow_left₀ (by norm_num) h16_le n
            _ = Real.exp ((n : ℝ) * 3) := (Real.exp_nat_mul 3 n).symm
            _ = Real.exp (3 * (n : ℝ)) := by ring_nf
    _ = Real.exp (-2) * ((n : ℝ) ^ C)⁻¹ := by
          rw [← Real.exp_add]
          have harg : 3 * (n : ℝ) + -(3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2) =
              -2 + -((C : ℝ) * Real.log (n : ℝ)) := by ring
          rw [harg, Real.exp_add, Real.exp_neg ((C : ℝ) * Real.log (n : ℝ)),
            Real.exp_nat_mul, Real.exp_log hn_pos]
    _ ≤ 1 / (4 * (n : ℝ) ^ C) := by
          have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [h2]; nlinarith
          have hinv : Real.exp (-2) ≤ 1 / 4 := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (by norm_num) hexp2
          have hrew : (1 : ℝ) / (4 * (n : ℝ) ^ C) = (1 / 4) * ((n : ℝ) ^ C)⁻¹ := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hinv (inv_nonneg.2 (by positivity))

/-! ### Stage 3: Independent edge sampling `H_K`, König size & Karger–Chernoff thinness -/

/-- Number of edges of a Boolean bipartite graph `H : Fin n × Fin n → Bool` crossing `(S, T)`. -/
def graphCutCount {n : ℕ} (H : Fin n × Fin n → Bool)
    (S T : Finset (Fin n ⊕ Fin n)) : ℝ :=
  ∑ e : Fin n × Fin n,
    if H e = true ∧ ((.inl e.1 ∈ S ∧ .inr e.2 ∈ T) ∨ (.inl e.1 ∈ T ∧ .inr e.2 ∈ S))
    then (1 : ℝ) else 0

theorem pairCutCount_le_graphCutCount {n : ℕ} {H : Fin n × Fin n → Bool}
    {M : Finset (Fin n × Fin n)} (hsub : ∀ e ∈ M, H e = true)
    (S T : Finset (Fin n ⊕ Fin n)) :
    pairCutCount M S T ≤ graphCutCount H S T := by
  rw [pairCutCount_eq]
  unfold graphCutCount
  have hle1 :
      ∑ e ∈ M, (if (.inl e.1 ∈ S ∧ .inr e.2 ∈ T) ∨ (.inl e.1 ∈ T ∧ .inr e.2 ∈ S)
        then (1 : ℝ) else 0) ≤
      ∑ e ∈ M, (if H e = true ∧ ((.inl e.1 ∈ S ∧ .inr e.2 ∈ T) ∨ (.inl e.1 ∈ T ∧ .inr e.2 ∈ S))
        then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    simp [hsub e he]
  exact le_trans hle1 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
    fun _ _ _ ↦ by split_ifs <;> norm_num)

/-- Independent edge inclusion probability `1 - (1 - x''_e)^K` for `K` parallel samples. -/
noncomputable def edgeProb {n : ℕ} (K : ℕ) (x'' : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n × Fin n) : ℝ :=
  1 - (1 - x'' e.1 e.2) ^ K

theorem edgeProb_mem_Icc {n : ℕ} (K : ℕ) {x'' : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ 1) (e : Fin n × Fin n) :
    0 ≤ edgeProb K x'' e ∧ edgeProb K x'' e ≤ 1 := by
  have h0 := (hx e.1 e.2).1
  have h1 := (hx e.1 e.2).2
  unfold edgeProb
  have hpow0 : 0 ≤ (1 - x'' e.1 e.2) ^ K := pow_nonneg (by linarith) K
  have hpow1 : (1 - x'' e.1 e.2) ^ K ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

private theorem edgeProb_le_mul {n : ℕ} (K : ℕ) {x'' : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ 1) (e : Fin n × Fin n) :
    edgeProb K x'' e ≤ (K : ℝ) * x'' e.1 e.2 := by
  have h0 := (hx e.1 e.2).1
  have h1 := (hx e.1 e.2).2
  unfold edgeProb
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * x'' e.1 e.2 ≤ (1 - x'' e.1 e.2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      push_cast
      have hstep : (1 - (m : ℝ) * x'' e.1 e.2) * (1 - x'' e.1 e.2) ≤
          (1 - x'' e.1 e.2) ^ m * (1 - x'' e.1 e.2) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have hsq : 0 ≤ (m : ℝ) * x'' e.1 e.2 * x'' e.1 e.2 := by positivity
      nlinarith
  linarith [hbern K]

private theorem one_sub_edgeProb_le_exp {n : ℕ} (K : ℕ) {x'' : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ 1) (e : Fin n × Fin n) :
    1 - edgeProb K x'' e ≤ Real.exp (-((K : ℝ) * x'' e.1 e.2)) := by
  have h0 := (hx e.1 e.2).1
  have h1 := (hx e.1 e.2).2
  unfold edgeProb
  have hsub : 1 - (1 - (1 - x'' e.1 e.2) ^ K) = (1 - x'' e.1 e.2) ^ K := by ring
  rw [hsub]
  have hle : 1 - x'' e.1 e.2 ≤ Real.exp (-x'' e.1 e.2) := by
    linarith [Real.add_one_le_exp (-x'' e.1 e.2)]
  calc
    (1 - x'' e.1 e.2) ^ K ≤ (Real.exp (-x'' e.1 e.2)) ^ K :=
      pow_le_pow_left₀ (by linarith) hle K
    _ = Real.exp ((K : ℝ) * (-x'' e.1 e.2)) := (Real.exp_nat_mul _ K).symm
    _ = Real.exp (-((K : ℝ) * x'' e.1 e.2)) := by ring_nf

/-- Product PMF sampling each edge `e` independently with probability `edgeProb K x'' e`. -/
noncomputable def edgeGraphPMF {n : ℕ} (K : ℕ) {x'' : Matrix (Fin n) (Fin n) ℝ}
    (hx : ∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ 1) : PMF (Fin n × Fin n → Bool) :=
  pi fun e : Fin n × Fin n ↦
    coinPMF (edgeProb K x'' e) (edgeProb_mem_Icc K hx e).1 (edgeProb_mem_Icc K hx e).2

theorem mem_support_edgeGraphPMF_imp_pos {n : ℕ} (K : ℕ)
    {x'' : Matrix (Fin n) (Fin n) ℝ} (hx : ∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ 1)
    {H : Fin n × Fin n → Bool} (hH : H ∈ (edgeGraphPMF K hx).support)
    {e : Fin n × Fin n} (he : H e = true) :
    0 < x'' e.1 e.2 := by
  have hmem := (Cslib.Probability.PMF.mem_support_pi_iff _ H).1 hH e
  rw [he, mem_support_coinPMF_true] at hmem
  by_contra hle
  push Not at hle
  have h0 : x'' e.1 e.2 = 0 := le_antisymm hle (hx e.1 e.2).1
  have hp0 : edgeProb K x'' e = 0 := by simp [edgeProb, h0]
  linarith

theorem stage3_single_size_bound {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    {x'' : Matrix (Fin n) (Fin n) ℝ} (hx_frac : IsFractionalMatching x'')
    (hx_mass : (1 - 2 * ε / 5) * (n : ℝ) ≤ ∑ a : Fin n, ∑ b : Fin n, x'' a b) :
    let K : ℕ := max 1 (Nat.ceil (5 / ε))
    let hx_bd : ∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ 1 := fun a b ↦
      ⟨((isFractionalMatching_iff _).1 hx_frac).1 a b, by
        calc x'' a b ≤ ∑ b' : Fin n, x'' a b' :=
              Finset.single_le_sum (f := fun b' ↦ x'' a b')
                (fun b' _ ↦ ((isFractionalMatching_iff _).1 hx_frac).1 a b') (Finset.mem_univ b)
          _ ≤ 1 := ((isFractionalMatching_iff _).1 hx_frac).2.1 a⟩
    ((edgeGraphPMF K hx_bd).toOuterMeasure
      { H | ((bipartiteMatching H).matching.card : ℝ) < (1 - ε) * (n : ℝ) }).toReal ≤ 1 / 2 := by
  intro K hx_bd
  have hK_ge : 5 / ε ≤ (K : ℝ) := by
    have hle : Nat.ceil (5 / ε) ≤ K := le_max_right _ _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle)
  have h3n : 3 * (n : ℝ) ≤ (K : ℝ) * ((3 * ε / 5) * (n : ℝ)) := by
    have hKε : 5 ≤ (K : ℝ) * ε := (div_le_iff₀ hε0).1 hK_ge
    nlinarith
  let GoodPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    Finset.univ.filter fun p ↦ (3 * ε / 5) * (n : ℝ) ≤ ∑ a ∈ p.1, ∑ b ∈ p.2, x'' a b
  have hsub : { H | ((bipartiteMatching H).matching.card : ℝ) < (1 - ε) * (n : ℝ) } ⊆
      ⋃ p ∈ GoodPairs, { H : Fin n × Fin n → Bool | ∀ e ∈ p.1 ×ˢ p.2, H e = false } := by
    intro H hH
    simp only [Set.mem_ofPred_eq] at hH
    obtain ⟨_, hcov, hcard_eq⟩ := bipartiteMatching_correct H
    let V := (bipartiteMatching H).cover
    have hVsize : (V.left.card : ℝ) + (V.right.card : ℝ) < (1 - ε) * (n : ℝ) := by
      have : ((V.size : ℕ) : ℝ) < (1 - ε) * (n : ℝ) := by rwa [← hcard_eq]
      simpa [Cslib.Algorithms.Lean.MaxFlow.VertexCover.size, Nat.cast_add] using this
    have hx_nn : ∀ a b, 0 ≤ x'' a b := ((isFractionalMatching_iff _).1 hx_frac).1
    have hrow : ∀ a : Fin n, ∑ b : Fin n, x'' a b ≤ 1 :=
      ((isFractionalMatching_iff _).1 hx_frac).2.1
    have hcol : ∀ b : Fin n, ∑ a : Fin n, x'' a b ≤ 1 :=
      ((isFractionalMatching_iff _).1 hx_frac).2.2
    have hmass_split : ∑ a : Fin n, ∑ b : Fin n, x'' a b ≤
        (∑ a ∈ V.leftᶜ, ∑ b ∈ V.rightᶜ, x'' a b) +
        (∑ a ∈ V.left, ∑ b : Fin n, x'' a b) +
        (∑ b ∈ V.right, ∑ a : Fin n, x'' a b) := by
      have hcomm : (∑ b ∈ V.right, ∑ a : Fin n, x'' a b) =
          ∑ a : Fin n, ∑ b ∈ V.right, x'' a b := Finset.sum_comm
      rw [hcomm]
      have hsplitA : (∑ a : Fin n, ∑ b : Fin n, x'' a b) =
          (∑ a ∈ V.left, ∑ b : Fin n, x'' a b) + (∑ a ∈ V.leftᶜ, ∑ b : Fin n, x'' a b) :=
        (Finset.sum_add_sum_compl V.left _).symm
      have hsplitB : (∑ a ∈ V.leftᶜ, ∑ b : Fin n, x'' a b) =
          (∑ a ∈ V.leftᶜ, ∑ b ∈ V.right, x'' a b) + (∑ a ∈ V.leftᶜ, ∑ b ∈ V.rightᶜ, x'' a b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦
          (Finset.sum_add_sum_compl V.right (fun b ↦ x'' a b)).symm
      have hle_right : (∑ a ∈ V.leftᶜ, ∑ b ∈ V.right, x'' a b) ≤
          ∑ a : Fin n, ∑ b ∈ V.right, x'' a b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦
          Finset.sum_nonneg fun b _ ↦ hx_nn a b
      linarith
    have hleft_le : ∑ a ∈ V.left, ∑ b : Fin n, x'' a b ≤ (V.left.card : ℝ) := by
      calc ∑ a ∈ V.left, ∑ b : Fin n, x'' a b ≤ ∑ _a ∈ V.left, (1 : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ hrow a
        _ = (V.left.card : ℝ) := by simp
    have hright_le : ∑ b ∈ V.right, ∑ a : Fin n, x'' a b ≤ (V.right.card : ℝ) := by
      calc ∑ b ∈ V.right, ∑ a : Fin n, x'' a b ≤ ∑ _b ∈ V.right, (1 : ℝ) :=
            Finset.sum_le_sum fun b _ ↦ hcol b
        _ = (V.right.card : ℝ) := by simp
    have hgood : (V.leftᶜ, V.rightᶜ) ∈ GoodPairs := by
      simp only [GoodPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    refine Set.mem_iUnion₂.2 ⟨(V.leftᶜ, V.rightᶜ), hgood, ?_⟩
    intro e he
    rcases Finset.mem_product.1 he with ⟨ha, hb⟩
    by_contra htrue
    have hT : H e = true := by cases h : H e <;> simp_all
    rcases hcov.1 e.1 e.2 hT with hL | hR
    · exact (Finset.mem_compl.1 ha) hL
    · exact (Finset.mem_compl.1 hb) hR
  refine le_trans (toOuterMeasure_toReal_mono _ hsub) ?_
  refine le_trans (toOuterMeasure_toReal_biUnion_le _ GoodPairs _) ?_
  have hsingle : ∀ p ∈ GoodPairs,
      ((edgeGraphPMF K hx_bd).toOuterMeasure
        { H : Fin n × Fin n → Bool | ∀ e ∈ p.1 ×ˢ p.2, H e = false }).toReal ≤
        Real.exp (-3 * (n : ℝ)) := by
    intro p hp
    have hmass_p : (3 * ε / 5) * (n : ℝ) ≤ ∑ a ∈ p.1, ∑ b ∈ p.2, x'' a b :=
      (Finset.mem_filter.1 hp).2
    rw [edgeGraphPMF, toOuterMeasure_pi_coinPMF_all_false]
    have hprod_ind : ∀ s : Finset (Fin n × Fin n),
        0 ≤ (∏ e ∈ s, (1 - edgeProb K x'' e)) ∧
        (∏ e ∈ s, (1 - edgeProb K x'' e)) ≤
          ∏ e ∈ s, Real.exp (-((K : ℝ) * x'' e.1 e.2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s he ih =>
        rw [Finset.prod_insert he, Finset.prod_insert he]
        have hnn : 0 ≤ 1 - edgeProb K x'' e := by linarith [(edgeProb_mem_Icc K hx_bd e).2]
        exact ⟨mul_nonneg hnn ih.1,
          mul_le_mul (one_sub_edgeProb_le_exp K hx_bd e) ih.2 ih.1 (le_of_lt (Real.exp_pos _))⟩
    refine le_trans (hprod_ind (p.1 ×ˢ p.2)).2 ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.2
    rw [Finset.sum_product]
    have hrew2 : (∑ a ∈ p.1, ∑ b ∈ p.2, -((K : ℝ) * x'' a b)) =
        -((K : ℝ) * ∑ a ∈ p.1, ∑ b ∈ p.2, x'' a b) := by
      simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [hrew2]
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
    nlinarith
  calc
    ∑ p ∈ GoodPairs,
        ((edgeGraphPMF K hx_bd).toOuterMeasure
          { H : Fin n × Fin n → Bool | ∀ e ∈ p.1 ×ˢ p.2, H e = false }).toReal
        ≤ ∑ _p ∈ GoodPairs, Real.exp (-3 * (n : ℝ)) := Finset.sum_le_sum hsingle
    _ = (GoodPairs.card : ℝ) * Real.exp (-3 * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 : ℝ) ^ n) * Real.exp (-3 * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have hcard : GoodPairs.card ≤ 4 ^ n := by
            calc GoodPairs.card ≤ (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).card :=
                  Finset.card_le_univ _
              _ = 2 ^ n * 2 ^ n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
                  Fintype.card_fin]
              _ = 4 ^ n := by rw [← mul_pow]; norm_num
          exact_mod_cast hcard
    _ = (4 * Real.exp (-3)) ^ n := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
    _ ≤ (1 / 2 : ℝ) ^ n := by
          have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
            have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add, ← Real.exp_add]; norm_num
            rw [h3]; nlinarith
          have h4e : 4 * Real.exp (-3) ≤ 1 / 2 := by
            rw [Real.exp_neg]
            have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8) hexp3
            linarith
          exact pow_le_pow_left₀ (by positivity) h4e n
    _ ≤ 1 / 2 := by
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
          simpa using this

theorem stage3_single_thin_bound {n C R : ℕ} (hn : 2 ≤ n) (hR : 1 ≤ R)
    {ε : ℝ} (hε0 : 0 < ε) {x'' : Matrix (Fin n) (Fin n) ℝ}
    (hx_frac : IsFractionalMatching x'')
    (hmin : ∀ Comp ∈ supportComps x'', ∀ S ⊆ Comp, S.Nonempty → S ≠ Comp →
      ε / 10 ≤ pairCutWeight x'' S (Comp \ S)) :
    let K : ℕ := max 1 (Nat.ceil (5 / ε))
    let β : ℝ := 12 * (K : ℝ) +
      (60 / ε) * (4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4)
    let hx_bd : ∀ a b, 0 ≤ x'' a b ∧ x'' a b ≤ 1 := fun a b ↦
      ⟨((isFractionalMatching_iff _).1 hx_frac).1 a b, by
        calc x'' a b ≤ ∑ b' : Fin n, x'' a b' :=
              Finset.single_le_sum (f := fun b' ↦ x'' a b')
                (fun b' _ ↦ ((isFractionalMatching_iff _).1 hx_frac).1 a b') (Finset.mem_univ b)
          _ ≤ 1 := ((isFractionalMatching_iff _).1 hx_frac).2.1 a⟩
    ((edgeGraphPMF K hx_bd).toOuterMeasure
      { H | ∃ Comp ∈ supportComps x'', ∃ S ⊆ Comp, S.Nonempty ∧ S ≠ Comp ∧
        (β / 2) * pairCutWeight x'' S (Comp \ S) < graphCutCount H S (Comp \ S) }).toReal ≤
      1 / (4 * (R : ℝ) * (n : ℝ) ^ C) := by
  intro K β hx_bd
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  have hβ_ge_12K : 12 * (K : ℝ) ≤ β := by
    have htail : 0 ≤ (60 / ε) *
        (4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4) := by
      positivity
    linarith
  -- Single fundamental cut Chernoff bound at `t = 1`.
  have hsingle_cut : ∀ (Comp S : Finset (Fin n ⊕ Fin n)),
      ((edgeGraphPMF K hx_bd).toOuterMeasure
        { H | (β / 2) * pairCutWeight x'' S (Comp \ S) ≤ graphCutCount H S (Comp \ S) }).toReal ≤
        Real.exp (-(β / 3) * pairCutWeight x'' S (Comp \ S)) := by
    intro Comp S
    let ind : Fin n × Fin n → Prop := fun e ↦
      (.inl e.1 ∈ S ∧ .inr e.2 ∈ Comp \ S) ∨ (.inl e.1 ∈ Comp \ S ∧ .inr e.2 ∈ S)
    let score : Fin n × Fin n → Bool → ℝ := fun e b ↦
      if b = true ∧ ind e then (1 : ℝ) else 0
    have hscore_bd : ∀ e b, score e b ∈ Set.Icc (0 : ℝ) 1 := fun e b ↦ by
      dsimp only [score]; split_ifs <;> norm_num
    have hch := pi_sum_ge_le_exp
      (p := fun e : Fin n × Fin n ↦
        coinPMF (edgeProb K x'' e) (edgeProb_mem_Icc K hx_bd e).1 (edgeProb_mem_Icc K hx_bd e).2)
      (score := score) (fun e b _ ↦ hscore_bd e b) (t := 1) zero_le_one
      ((β / 2) * pairCutWeight x'' S (Comp \ S))
    refine le_trans hch ?_
    apply Real.exp_le_exp.2
    have hmean_le :
        (∑ e : Fin n × Fin n, ∑ b : Bool,
          (coinPMF (edgeProb K x'' e) (edgeProb_mem_Icc K hx_bd e).1
            (edgeProb_mem_Icc K hx_bd e).2 b).toReal * score e b) ≤
        (K : ℝ) * pairCutWeight x'' S (Comp \ S) := by
      have hterm : ∀ e : Fin n × Fin n,
          (∑ b : Bool, (coinPMF (edgeProb K x'' e) (edgeProb_mem_Icc K hx_bd e).1
            (edgeProb_mem_Icc K hx_bd e).2 b).toReal * score e b) =
          if ind e then edgeProb K x'' e else 0 := by
        intro e
        rw [Fintype.sum_bool]
        have hpt := coinPMF_apply_true (edgeProb_mem_Icc K hx_bd e).1 (edgeProb_mem_Icc K hx_bd e).2
        dsimp only [score]
        by_cases hi : ind e <;> simp [hi, hpt]
      simp_rw [hterm]
      rw [pairCutWeight_eq]
      have huniv :
          (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) = Finset.univ := by
        ext p; simp
      have hmul_in' : (K : ℝ) * (∑ a : Fin n, ∑ b : Fin n,
          if (.inl a ∈ S ∧ .inr b ∈ Comp \ S) ∨ (.inl a ∈ Comp \ S ∧ .inr b ∈ S)
          then x'' a b else 0) =
          ∑ e : Fin n × Fin n, if ind e then (K : ℝ) * x'' e.1 e.2 else 0 := by
        rw [Finset.mul_sum]
        have hrow : ∀ a : Fin n, (K : ℝ) * (∑ b : Fin n,
            if (.inl a ∈ S ∧ .inr b ∈ Comp \ S) ∨ (.inl a ∈ Comp \ S ∧ .inr b ∈ S)
            then x'' a b else 0) =
            ∑ b : Fin n, if ind (a, b) then (K : ℝ) * x'' a b else 0 := fun a ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [ind]; split_ifs <;> ring
        simp_rw [hrow]
        rw [← Finset.sum_product', huniv]
      have hle_sum : ∑ e : Fin n × Fin n, (if ind e then edgeProb K x'' e else 0) ≤
          ∑ e : Fin n × Fin n, if ind e then (K : ℝ) * x'' e.1 e.2 else 0 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        split_ifs
        · exact edgeProb_le_mul K hx_bd e
        · exact le_rfl
      linarith [hmul_in', hle_sum]
    have hexp1_le : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hexp1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hw_nn : 0 ≤ pairCutWeight x'' S (Comp \ S) :=
      pairCutWeight_nonneg (fun a b ↦ (hx_bd a b).1) S (Comp \ S)
    have hprod_le : (∑ e : Fin n × Fin n, ∑ b : Bool,
        (coinPMF (edgeProb K x'' e) (edgeProb_mem_Icc K hx_bd e).1
          (edgeProb_mem_Icc K hx_bd e).2 b).toReal * score e b) *
        (Real.exp 1 - 1) ≤ (2 * (K : ℝ)) * pairCutWeight x'' S (Comp \ S) := by
      calc
        _ ≤ ((K : ℝ) * pairCutWeight x'' S (Comp \ S)) * (Real.exp 1 - 1) :=
          mul_le_mul_of_nonneg_right hmean_le hexp1_nn
        _ ≤ ((K : ℝ) * pairCutWeight x'' S (Comp \ S)) * 2 :=
          mul_le_mul_of_nonneg_left hexp1_le (mul_nonneg (by positivity) hw_nn)
        _ = (2 * (K : ℝ)) * pairCutWeight x'' S (Comp \ S) := by ring
    nlinarith
  -- Bucket all nontrivial fundamental cuts by `ℓ ∈ Icc 1 Lmax`, where `w ∈ [ℓ ε/10, (ℓ+1) ε/10]`.
  let Lmax : ℕ := Nat.floor (10 * (n : ℝ) / ε) + 1
  have hweight_le_n : ∀ Comp S : Finset (Fin n ⊕ Fin n),
      pairCutWeight x'' S (Comp \ S) ≤ (n : ℝ) := by
    intro Comp S
    calc
      pairCutWeight x'' S (Comp \ S)
          ≤ ∑ a : Fin n, ∑ b : Fin n, x'' a b :=
            pairCutWeight_le_sum (fun a b ↦ (hx_bd a b).1) S (Comp \ S)
      _ ≤ ∑ _a : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun a _ ↦ ((isFractionalMatching_iff _).1 hx_frac).2.1 a
      _ = (n : ℝ) := by simp
  have hsub_buckets :
      { H | ∃ Comp ∈ supportComps x'', ∃ S ⊆ Comp, S.Nonempty ∧ S ≠ Comp ∧
        (β / 2) * pairCutWeight x'' S (Comp \ S) < graphCutCount H S (Comp \ S) } ⊆
      ⋃ ℓ ∈ Finset.Icc 1 Lmax,
        ⋃ p ∈ fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10)),
          { H : Fin n × Fin n → Bool |
            (β / 2) * pairCutWeight x'' p.2 (p.1 \ p.2) ≤ graphCutCount H p.2 (p.1 \ p.2) ∧
            (ℓ : ℝ) * (ε / 10) ≤ pairCutWeight x'' p.2 (p.1 \ p.2) } := by
    intro H hH
    rcases hH with ⟨Comp, hComp, S, hSsub, hSne, hSneC, hgt⟩
    set w := pairCutWeight x'' S (Comp \ S)
    have hw_ge : ε / 10 ≤ w := hmin Comp hComp S hSsub hSne hSneC
    have hw_le : w ≤ (n : ℝ) := hweight_le_n Comp S
    let ℓ : ℕ := Nat.floor (w / (ε / 10))
    have hℓ_ge1 : 1 ≤ ℓ := by
      have h1 : ((1 : ℕ) : ℝ) ≤ w / (ε / 10) := by
        simpa using (one_le_div (by positivity)).2 hw_ge
      exact Nat.le_floor h1
    have hℓ_le : ℓ ≤ Lmax := by
      have hle_div : w / (ε / 10) ≤ 10 * (n : ℝ) / ε := by
        have : w / (ε / 10) = 10 * w / ε := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hε0)
      exact le_trans (Nat.floor_mono hle_div) (Nat.le_succ _)
    have hℓ_lo : (ℓ : ℝ) * (ε / 10) ≤ w := by
      have hfl : (ℓ : ℝ) ≤ w / (ε / 10) :=
        Nat.floor_le (div_nonneg (le_trans (by positivity) hw_ge) (by positivity))
      exact (le_div_iff₀ (show (0 : ℝ) < ε / 10 by positivity)).1 hfl
    have hℓ_hi : w ≤ ((ℓ + 1 : ℕ) : ℝ) * (ε / 10) := by
      have hfl := le_of_lt (Nat.lt_floor_add_one (w / (ε / 10)))
      push_cast
      exact (div_le_iff₀ (show (0 : ℝ) < ε / 10 by positivity)).1 hfl
    have hmem_fund : (Comp, S) ∈ fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10)) :=
      (mem_fundamentalCutsLe_iff x'' _ Comp S).2 ⟨hComp, hSsub, hSne, hSneC, hℓ_hi⟩
    exact Set.mem_iUnion₂.2 ⟨ℓ, Finset.mem_Icc.2 ⟨hℓ_ge1, hℓ_le⟩,
      Set.mem_iUnion₂.2 ⟨(Comp, S), hmem_fund, ⟨le_of_lt hgt, hℓ_lo⟩⟩⟩
  refine le_trans (toOuterMeasure_toReal_mono _ hsub_buckets) ?_
  refine le_trans (toOuterMeasure_toReal_biUnion_le _ (Finset.Icc 1 Lmax) _) ?_
  have hbucket : ∀ ℓ ∈ Finset.Icc 1 Lmax,
      ((edgeGraphPMF K hx_bd).toOuterMeasure
        (⋃ p ∈ fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10)),
          { H : Fin n × Fin n → Bool |
            (β / 2) * pairCutWeight x'' p.2 (p.1 \ p.2) ≤ graphCutCount H p.2 (p.1 \ p.2) ∧
            (ℓ : ℝ) * (ε / 10) ≤ pairCutWeight x'' p.2 (p.1 \ p.2) })).toReal ≤
        ((R : ℝ) * (n : ℝ) ^ C)⁻¹ * (Real.exp (-4)) ^ ℓ := by
    intro ℓ hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
    refine le_trans (toOuterMeasure_toReal_biUnion_le _ _ _) ?_
    have hβ_eps : 4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4 ≤
        (β / 3) * (ε / 10) := by
      have h1 : (β / 3) * (ε / 10) = (4 * (K : ℝ)) * (ε / 10) +
          2 * (4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4) := by
        dsimp only [β]
        field_simp [ne_of_gt hε0]
        ring
      have htail_nn : 0 ≤ 4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) +
          Real.log (R : ℝ) + 4 := by positivity
      linarith [mul_nonneg (show 0 ≤ 4 * (K : ℝ) by positivity) (show 0 ≤ ε / 10 by positivity)]
    have hcut_bd : ∀ p ∈ fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10)),
        ((edgeGraphPMF K hx_bd).toOuterMeasure
          { H : Fin n × Fin n → Bool |
            (β / 2) * pairCutWeight x'' p.2 (p.1 \ p.2) ≤ graphCutCount H p.2 (p.1 \ p.2) ∧
            (ℓ : ℝ) * (ε / 10) ≤ pairCutWeight x'' p.2 (p.1 \ p.2) }).toReal ≤
          Real.exp (-((4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) +
            Real.log (R : ℝ) + 4) * (ℓ : ℝ))) := by
      intro p _
      by_cases hw : (ℓ : ℝ) * (ε / 10) ≤ pairCutWeight x'' p.2 (p.1 \ p.2)
      · have hsub' :
            { H : Fin n × Fin n → Bool |
              (β / 2) * pairCutWeight x'' p.2 (p.1 \ p.2) ≤ graphCutCount H p.2 (p.1 \ p.2) ∧
              (ℓ : ℝ) * (ε / 10) ≤ pairCutWeight x'' p.2 (p.1 \ p.2) } ⊆
            { H : Fin n × Fin n → Bool |
              (β / 2) * pairCutWeight x'' p.2 (p.1 \ p.2) ≤ graphCutCount H p.2 (p.1 \ p.2) } :=
          fun _ hH ↦ hH.1
        refine le_trans (toOuterMeasure_toReal_mono _ hsub')
          (le_trans (hsingle_cut p.1 p.2) ?_)
        apply Real.exp_le_exp.2
        have hβ_nn : 0 ≤ β / 3 := by linarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
        nlinarith
      · have hemp :
            { H : Fin n × Fin n → Bool |
              (β / 2) * pairCutWeight x'' p.2 (p.1 \ p.2) ≤ graphCutCount H p.2 (p.1 \ p.2) ∧
              (ℓ : ℝ) * (ε / 10) ≤ pairCutWeight x'' p.2 (p.1 \ p.2) } = ∅ := by
          ext H; simp [hw]
        rw [hemp, toOuterMeasure_empty_toReal]
        exact le_of_lt (Real.exp_pos _)
    have hcard_karger : (fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10))).card ≤
        (2 * n) ^ (4 * ℓ) := by
      have h1 := card_fundamentalCutsLe (n := n) (ℓ := ℓ + 1) (by omega) (by positivity)
        (fun a b ↦ (hx_bd a b).1) hmin
      have h2 : (2 * n) ^ (2 * (ℓ + 1)) ≤ (2 * n) ^ (4 * ℓ) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact le_trans h1 h2
    calc
      ∑ p ∈ fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10)), _
          ≤ ∑ _p ∈ fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10)),
              Real.exp (-((4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) +
                Real.log (R : ℝ) + 4) * (ℓ : ℝ))) :=
            Finset.sum_le_sum hcut_bd
      _ = ((fundamentalCutsLe x'' (((ℓ + 1 : ℕ) : ℝ) * (ε / 10))).card : ℝ) *
            Real.exp (-((4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) +
              Real.log (R : ℝ) + 4) * (ℓ : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (n : ℝ)) ^ (4 * ℓ)) *
            Real.exp (-((4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) +
              Real.log (R : ℝ) + 4) * (ℓ : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            exact_mod_cast hcard_karger
      _ = Real.exp (-(((C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4) * (ℓ : ℝ))) := by
            have h2n_exp : (2 * (n : ℝ)) ^ (4 * ℓ) =
                Real.exp ((4 * Real.log (2 * (n : ℝ))) * (ℓ : ℝ)) := by
              rw [show (4 * Real.log (2 * (n : ℝ))) * (ℓ : ℝ) =
                    ((4 * ℓ : ℕ) : ℝ) * Real.log (2 * (n : ℝ)) by push_cast; ring,
                Real.exp_nat_mul, Real.exp_log h2n_pos]
            rw [h2n_exp, ← Real.exp_add]
            congr 1; ring
      _ ≤ Real.exp (-((C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ)) + (-4) * (ℓ : ℝ)) := by
            apply Real.exp_le_exp.2
            have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
            have hnn : 0 ≤ (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) := by positivity
            nlinarith
      _ = ((R : ℝ) * (n : ℝ) ^ C)⁻¹ * (Real.exp (-4)) ^ ℓ := by
            rw [Real.exp_add, show (-4 : ℝ) * (ℓ : ℝ) = (ℓ : ℝ) * (-4) by ring, Real.exp_nat_mul]
            congr 1
            rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hn_pos,
              Real.exp_log hR_pos, mul_comm]
  refine le_trans (Finset.sum_le_sum hbucket) ?_
  rw [← Finset.mul_sum]
  have hgeom : ∑ ℓ ∈ Finset.Icc 1 Lmax, (Real.exp (-4)) ^ ℓ ≤ 1 / 4 := by
    have he4 : (16 : ℝ) ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]; nlinarith
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [h4]; nlinarith
    have hr_le : Real.exp (-4) ≤ 1 / 16 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he4
    have hsum_le : ∑ ℓ ∈ Finset.Icc 1 Lmax, (Real.exp (-4)) ^ ℓ ≤
        ∑ ℓ ∈ Finset.Icc 1 Lmax, ((1 / 16 : ℝ) ^ ℓ) :=
      Finset.sum_le_sum fun ℓ _ ↦ pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hr_le ℓ
    have hpartial : ∀ m : ℕ, ∑ ℓ ∈ Finset.Icc 1 m, ((1 / 16 : ℝ) ^ ℓ) ≤ 1 / 15 := by
      intro m
      have h15 : (15 : ℝ) * ∑ ℓ ∈ Finset.Icc 1 m, ((1 / 16 : ℝ) ^ ℓ) = 1 - (1 / 16 : ℝ) ^ m := by
        induction m with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
          rw [hIcc, Finset.sum_insert hnot, mul_add, ih, pow_succ]
          ring
      have hnn : 0 ≤ (1 / 16 : ℝ) ^ m := by positivity
      linarith
    linarith [hpartial Lmax]
  have hrew : 1 / (4 * (R : ℝ) * (n : ℝ) ^ C) = ((R : ℝ) * (n : ℝ) ^ C)⁻¹ * (1 / 4) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hgeom (inv_nonneg.2 (by positivity))

end Papers.arxiv_2305_12119

end
