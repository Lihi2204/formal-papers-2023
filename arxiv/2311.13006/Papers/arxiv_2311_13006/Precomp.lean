module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Agarwal, Eric Balkanski,
   "Learning-Augmented Dynamic Submodular Maximization", arXiv:2311.13006,
   https://arxiv.org/abs/2311.13006. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2311_13006.Defs
public import Papers.arxiv_2311_13006.UpdateSol
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix C: `Robust1FromDynamic`, Robustness Analysis, and Deletion-Robust Approximation

Formalizes Algorithm 1 (`\textsc{Robust1FromDynamic}`) and the compiled proof of
`\robustfromdynamic*` from Appendix C (`main.tex`, lines 725–903)
of Arpit Agarwal and Eric Balkanski, *Learning-Augmented Dynamic Submodular Maximization*
(`arXiv:2311.13006`), together with the end-to-end deletion-robust `(1/2 - O(ε))`-approximation
obtained by combining `Robust1FromDynamic` with `thresholdComplete`:

* `BucketHierarchy`, `robust1Q`, `robust1R`: faithful model of the Lattanzi et al. (2020)
  bucket-and-buffer hierarchy and Algorithm 1 (`\textsc{Robust1FromDynamic}`, `main.tex:760-788`).
* `robust1FromDynamic_size_Q` and `robust1FromDynamic_size_R` (Size, `main.tex:796-816`):
  `|Q| ≤ k` and `|R| ≤ 2(numThresh + 1)(d/ε + k)`.
* `robust1FromDynamic_value_lower` and `robust1FromDynamic_value_marginal` (Value,
  `main.tex:831-865`): `f(Q) ≥ |Q| γ / (2k)` and residual marginal bound on `V \ R`.
* `PeelingOracle`, `peelingPMF`, `peelingPMF_robustness`, `peelingPMF_robustness_linear`
  (Robustness, `main.tex:879-901`): genuine randomized adaptive uniform-peeling `PMF` proving
  `𝔼[f(Q \ D)] ≥ ((1 - ε)/(1 + ε)) 𝔼[f(Q)] ≥ (1 - 2ε) 𝔼[f(Q)]` for any oblivious deletion set
  `D` with `|D| ≤ d`.
* `robust_threshold_completion_pointwise` and `robust_threshold_completion_approx`: combining
  the Size, Value, and Robustness guarantees with `thresholdComplete` achieves a
  `(1/2 - O(ε))`-approximation in expectation against up to `d` oblivious deletions.
* Formalization-note counterexamples `counterexample_size_R_flipped_index`
  (`main.tex:802,807,812`) and `counterexample_robustness_sign_swap` (`main.tex:899-900`),
  plus the joint non-vacuity witness `precomp_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2311_13006

open Cslib.Algorithms.Lean.Submodular

/-! ## Bucket-level data structure and Algorithm 1 (`main.tex:731-788`) -/

/-- Bucket-and-buffer data structure of Lattanzi et al. (2020) as used in Appendix C
(`main.tex:731-788`), with `numThresh` threshold indices, `T` levels, buckets `A_{i,l}`,
buffers `B_l`, partial solutions `S_{i,l}`, and level size caps `n / 2^l`. -/
structure BucketHierarchy (α : Type*) [DecidableEq α] (numThresh T : ℕ) where
  /-- Ground set `V(A)`. -/
  ground : Finset α
  /-- Upper-bound size parameter `n ≥ 0` controlling level capacities `n / 2^l`. -/
  n : ℝ
  /-- Nonnegativity of `n`. -/
  hn : 0 ≤ n
  /-- Cardinality constraint `k`. -/
  k : ℕ
  /-- Threshold values `τ_i` for `i ∈ [numThresh]`. -/
  τ : Fin numThresh → ℝ
  /-- Buckets `A_{i, l} ⊆ V`. -/
  bucket : Fin numThresh → Fin T → Finset α
  /-- Level buffers `B_l ⊆ V`. -/
  buffer : Fin T → Finset α
  /-- Partial solution sets `S_{i, l} ⊆ A_{i, l}`. -/
  solBucket : Fin numThresh → Fin T → Finset α
  /-- Each bucket lies in `ground`. -/
  bucket_subset : ∀ i l, bucket i l ⊆ ground
  /-- Each buffer lies in `ground`. -/
  buffer_subset : ∀ l, buffer l ⊆ ground
  /-- Each partial solution `S_{i, l}` is drawn from `A_{i, l}`. -/
  solBucket_subset : ∀ i l, solBucket i l ⊆ bucket i l
  /-- Buffer size cap `|B_l| ≤ n / 2^l` (`main.tex:807`). -/
  buffer_card_le : ∀ l : Fin T, (buffer l).card ≤ n / (2 : ℝ) ^ (l : ℕ)
  /-- Bucket size cap `|A_{i, l}| ≤ n / 2^l` (`main.tex:812`). -/
  bucket_card_le : ∀ i l, (bucket i l).card ≤ n / (2 : ℝ) ^ (l : ℕ)
  /-- Total dynamic solution `S = ⋃_{i, l} S_{i, l}` has size at most `k` (`main.tex:796`). -/
  totalSol_card_le :
    (Finset.univ.biUnion fun p : Fin numThresh × Fin T ↦ solBucket p.1 p.2).card ≤ k

section Robust1FromDynamic

variable {α : Type*} [DecidableEq α] {numThresh T : ℕ}

/-- Output set `Q` of Algorithm 1 (`\textsc{Robust1FromDynamic}`, `main.tex:760-788`):
the union of partial solutions `S_{i, l}` across all levels `l` with `n / 2^l > d / ε + k`. -/
noncomputable def robust1Q (H : BucketHierarchy α numThresh T) (d : ℕ) (ε : ℝ) : Finset α := by
  classical
  exact (Finset.univ.filter fun l : Fin T ↦
    (d : ℝ) / ε + (H.k : ℝ) < H.n / (2 : ℝ) ^ (l : ℕ)).biUnion
      fun l ↦ Finset.univ.biUnion fun i : Fin numThresh ↦ H.solBucket i l

/-- Output reserve set `R` of Algorithm 1 (`\textsc{Robust1FromDynamic}`, `main.tex:760-788`):
the union of buffers `B_l` and buckets `A_{i, l}` across all levels `l` with
`n / 2^l ≤ d / ε + k`. -/
noncomputable def robust1R (H : BucketHierarchy α numThresh T) (d : ℕ) (ε : ℝ) : Finset α := by
  classical
  let smallLevels :=
    Finset.univ.filter fun l : Fin T ↦ H.n / (2 : ℝ) ^ (l : ℕ) ≤ (d : ℝ) / ε + (H.k : ℝ)
  exact smallLevels.biUnion fun l ↦
    H.buffer l ∪ Finset.univ.biUnion fun i : Fin numThresh ↦ H.bucket i l

/-- `robust1Q` is contained in `H.ground`. -/
theorem robust1Q_subset_ground (H : BucketHierarchy α numThresh T) (d : ℕ) (ε : ℝ) :
    robust1Q H d ε ⊆ H.ground := by
  classical
  intro x hx
  simp only [robust1Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨l, _, i, hxS⟩ := hx
  exact H.bucket_subset i l (H.solBucket_subset i l hxS)

/-- `robust1R` is contained in `H.ground`. -/
theorem robust1R_subset_ground (H : BucketHierarchy α numThresh T) (d : ℕ) (ε : ℝ) :
    robust1R H d ε ⊆ H.ground := by
  classical
  intro x hx
  simp only [robust1R, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union] at hx
  obtain ⟨l, _, hxB | ⟨i, hxA⟩⟩ := hx
  · exact H.buffer_subset l hxB
  · exact H.bucket_subset i l hxA

/-- **Size Property of `Q`** (`main.tex:796`): `|Q| ≤ k`. -/
theorem robust1FromDynamic_size_Q (H : BucketHierarchy α numThresh T) (d : ℕ) (ε : ℝ) :
    (robust1Q H d ε).card ≤ H.k := by
  classical
  have hsub :
      robust1Q H d ε ⊆
        Finset.univ.biUnion fun p : Fin numThresh × Fin T ↦ H.solBucket p.1 p.2 := by
    intro x hx
    simp only [robust1Q, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨l, _, i, hxS⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨(i, l), Finset.mem_univ _, hxS⟩
  exact (Finset.card_le_card hsub).trans H.totalSol_card_le

private theorem geom_sum_half_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hEq : ∀ r : ℕ, ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hEq m]
  have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
  linarith

private theorem sum_small_levels_le_two_mul {n M : ℝ} (hM : 0 ≤ M) {T : ℕ}
    (s : Finset (Fin T)) (hs_bound : ∀ l ∈ s, n / (2 : ℝ) ^ (l : ℕ) ≤ M) :
    ∑ l ∈ s, n / (2 : ℝ) ^ (l : ℕ) ≤ 2 * M := by
  by_cases hs : s.Nonempty
  · let l₀ : Fin T := s.min' hs
    have hl₀_mem : l₀ ∈ s := Finset.min'_mem s hs
    have hl₀_le : n / (2 : ℝ) ^ (l₀ : ℕ) ≤ M := hs_bound l₀ hl₀_mem
    have hterm : ∀ l ∈ s, n / (2 : ℝ) ^ (l : ℕ) ≤ M * (1 / 2 : ℝ) ^ ((l : ℕ) - (l₀ : ℕ)) := by
      intro l hl
      have hle : (l₀ : ℕ) ≤ (l : ℕ) := Finset.min'_le s l hl
      have hpow : (2 : ℝ) ^ (l : ℕ) = (2 : ℝ) ^ (l₀ : ℕ) * (2 : ℝ) ^ ((l : ℕ) - (l₀ : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hrew :
          n / (2 : ℝ) ^ (l : ℕ) =
            (n / (2 : ℝ) ^ (l₀ : ℕ)) * (1 / 2 : ℝ) ^ ((l : ℕ) - (l₀ : ℕ)) := by
        rw [hpow, one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hl₀_le (by positivity)
    have hsum1 :
        ∑ l ∈ s, n / (2 : ℝ) ^ (l : ℕ) ≤
          M * ∑ l ∈ s, (1 / 2 : ℝ) ^ ((l : ℕ) - (l₀ : ℕ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have himg :
        ∑ l ∈ s, (1 / 2 : ℝ) ^ ((l : ℕ) - (l₀ : ℕ)) ≤
          ∑ j ∈ Finset.range T, (1 / 2 : ℝ) ^ j := by
      have hinj :
          ∀ a ∈ s, ∀ b ∈ s, (a : ℕ) - (l₀ : ℕ) = (b : ℕ) - (l₀ : ℕ) → a = b := by
        intro a ha b hb heq
        have ha' : (l₀ : ℕ) ≤ (a : ℕ) := Finset.min'_le s a ha
        have hb' : (l₀ : ℕ) ≤ (b : ℕ) := Finset.min'_le s b hb
        exact Fin.ext (by omega)
      have hsub : s.image (fun l : Fin T ↦ (l : ℕ) - (l₀ : ℕ)) ⊆ Finset.range T := by
        intro j hj
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) l.2)
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hgeom := geom_sum_half_le_two T
    have hmul :
        M * ∑ l ∈ s, (1 / 2 : ℝ) ^ ((l : ℕ) - (l₀ : ℕ)) ≤ M * 2 :=
      mul_le_mul_of_nonneg_left (himg.trans hgeom) hM
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    linarith

/-- **Size Property of `R`** (`main.tex:798-815`):
for any `ε > 0`, the reserve set `R` produced by `Robust1FromDynamic` satisfies
`|R| ≤ 2(numThresh + 1)(d/ε + k)`, i.e., `O((log k / ε)(d / ε + k))` when
`numThresh = O(log k / ε)`. -/
theorem robust1FromDynamic_size_R (H : BucketHierarchy α numThresh T) (d : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ((robust1R H d ε).card : ℝ) ≤
      2 * ((numThresh : ℝ) + 1) * ((d : ℝ) / ε + (H.k : ℝ)) := by
  classical
  let M : ℝ := (d : ℝ) / ε + (H.k : ℝ)
  have hM : 0 ≤ M := by positivity
  let smallLevels := Finset.univ.filter fun l : Fin T ↦ H.n / (2 : ℝ) ^ (l : ℕ) ≤ M
  have hcard_nat :
      (robust1R H d ε).card ≤
        ∑ l ∈ smallLevels, ((H.buffer l).card + ∑ i : Fin numThresh, (H.bucket i l).card) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hcard_real :
      ((robust1R H d ε).card : ℝ) ≤
        ∑ l ∈ smallLevels,
          (((H.buffer l).card : ℝ) + ∑ i : Fin numThresh, ((H.bucket i l).card : ℝ)) := by
    exact_mod_cast hcard_nat
  have hlevel_le :
      ∀ l ∈ smallLevels,
        (((H.buffer l).card : ℝ) + ∑ i : Fin numThresh, ((H.bucket i l).card : ℝ)) ≤
          ((numThresh : ℝ) + 1) * (H.n / (2 : ℝ) ^ (l : ℕ)) := by
    intro l _
    have hbuf := H.buffer_card_le l
    have hbuck :
        ∑ i : Fin numThresh, ((H.bucket i l).card : ℝ) ≤
          (numThresh : ℝ) * (H.n / (2 : ℝ) ^ (l : ℕ)) := by
      calc
        ∑ i : Fin numThresh, ((H.bucket i l).card : ℝ)
            ≤ ∑ _i : Fin numThresh, (H.n / (2 : ℝ) ^ (l : ℕ)) :=
          Finset.sum_le_sum fun i _ ↦ H.bucket_card_le i l
        _ = (numThresh : ℝ) * (H.n / (2 : ℝ) ^ (l : ℕ)) := by simp
    linarith
  have hsum :
      ((robust1R H d ε).card : ℝ) ≤
        ((numThresh : ℝ) + 1) * ∑ l ∈ smallLevels, H.n / (2 : ℝ) ^ (l : ℕ) := by
    calc
      ((robust1R H d ε).card : ℝ)
          ≤ ∑ l ∈ smallLevels,
              (((H.buffer l).card : ℝ) + ∑ i : Fin numThresh, ((H.bucket i l).card : ℝ)) :=
        hcard_real
      _ ≤ ∑ l ∈ smallLevels, ((numThresh : ℝ) + 1) * (H.n / (2 : ℝ) ^ (l : ℕ)) :=
        Finset.sum_le_sum hlevel_le
      _ = ((numThresh : ℝ) + 1) * ∑ l ∈ smallLevels, H.n / (2 : ℝ) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
  have hgeom := sum_small_levels_le_two_mul (n := H.n) hM smallLevels
    fun l hl ↦ (Finset.mem_filter.mp hl).2
  have hmul :
      ((numThresh : ℝ) + 1) * ∑ l ∈ smallLevels, H.n / (2 : ℝ) ^ (l : ℕ) ≤
        ((numThresh : ℝ) + 1) * (2 * M) :=
    mul_le_mul_of_nonneg_left hgeom (by positivity)
  linarith

/-- Formalization note counterexample (`main.tex:802,807,812`): summing `n / 2^l` over
`l < lbar` (as misprinted in `main.tex:802,807,812`, instead of `l > lbar` matching Line 5 of
Algorithm 1) violates the claimed bound `∑_{l < lbar} n / 2^l ≤ 2 n / 2^(lbar - 1)`. -/
theorem counterexample_size_R_flipped_index :
    2 * ((1024 : ℝ) / (2 : ℝ) ^ (5 - 1)) < ∑ l ∈ Finset.range 5, (1024 : ℝ) / (2 : ℝ) ^ l := by
  norm_num [Finset.sum_range_succ]

/-- **Value Property of `Q` (Part 1)** (`main.tex:831-836`):
since every element added to `Q = robust1Q H d ε` had marginal gain at least `γ / (2k)` when
inserted and subsequent deletions only increase marginal gains by submodularity,
`f(Q) ≥ (γ / (2k)) · |Q|`. -/
theorem robust1FromDynamic_value_lower (H : BucketHierarchy α numThresh T) (d : ℕ) (ε : ℝ)
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    (L : List α) (hnd : L.Nodup) (P : Fin L.length → Finset α)
    (hQ_sub : robust1Q H d ε ⊆ L.toFinset)
    (hdel : ∀ i : Fin L.length, L.get i ∈ robust1Q H d ε →
      (L.take i.1).toFinset ∩ robust1Q H d ε ⊆ P i)
    (γ : ℝ)
    (hgain : ∀ i : Fin L.length, L.get i ∈ robust1Q H d ε →
      γ / (2 * (H.k : ℝ)) ≤ marginalGain f (P i) (L.get i)) :
    (γ / (2 * (H.k : ℝ))) * ((robust1Q H d ε).card : ℝ) ≤ f (robust1Q H d ε) :=
  dynamic_sol_value_ge_card_mul_threshold hf hmono hf0 L hnd P (robust1Q H d ε) hQ_sub hdel γ H.k
    hgain

/-- **Value Property of `Q` (Part 2)** (`main.tex:844-865`):
if `|Q| < k` and `Q' ⊇ Q` is the snapshot of `Q` at the last `Level-Construct(lbar)` call
satisfying `f(Q) ≥ (1 - ε) f(Q')`, `f(Q) ≤ (1 + ε) γ`, and `f_{Q'}(e) ≤ γ / (2k)` for all
`e ∈ V \ R`, then for every `S ⊆ V \ R`,
`f_Q(S) ≤ |S| · (γ / (2k)) + ε · ((1 + ε)/(1 - ε)) · γ`. -/
theorem robust1FromDynamic_value_marginal (H : BucketHierarchy α numThresh T) (d : ℕ)
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {Q' : Finset α} {γ ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hQQ' : robust1Q H d ε ⊆ Q')
    (hfQ' : (1 - ε) * f Q' ≤ f (robust1Q H d ε))
    (hfQ : f (robust1Q H d ε) ≤ (1 + ε) * γ)
    (hlow : (robust1Q H d ε).card < H.k →
      ∀ e ∈ H.ground \ robust1R H d ε, marginalGain f Q' e ≤ γ / (2 * (H.k : ℝ)))
    (hsmall : (robust1Q H d ε).card < H.k) :
    ∀ S ⊆ H.ground \ robust1R H d ε,
      setMarginalGain f (robust1Q H d ε) S ≤
        (S.card : ℝ) * (γ / (2 * (H.k : ℝ))) + ε * ((1 + ε) / (1 - ε)) * γ := by
  intro S hS
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have hfQ'_le : f Q' ≤ ((1 + ε) / (1 - ε)) * γ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mε]
    linarith
  have hstep1 :
      f (robust1Q H d ε ∪ S) - f (robust1Q H d ε) ≤ f (Q' ∪ S) - f (robust1Q H d ε) :=
    sub_le_sub_right (hmono (Finset.union_subset_union_left hQQ')) (f (robust1Q H d ε))
  have hstep2 : f (Q' ∪ S) - f Q' ≤ ∑ e ∈ S, marginalGain f Q' e := by
    rw [← setMarginalGain_eq]
    exact setMarginalGain_le_sum_marginalGain hf hmono Q' S
  have hsum_le : ∑ e ∈ S, marginalGain f Q' e ≤ (S.card : ℝ) * (γ / (2 * (H.k : ℝ))) := by
    calc
      ∑ e ∈ S, marginalGain f Q' e ≤ ∑ _e ∈ S, (γ / (2 * (H.k : ℝ))) :=
        Finset.sum_le_sum fun e heS ↦ hlow hsmall e (hS heS)
      _ = (S.card : ℝ) * (γ / (2 * (H.k : ℝ))) := by simp
  have hdiff : f Q' - f (robust1Q H d ε) ≤ ε * ((1 + ε) / (1 - ε)) * γ := by
    have h1 : f Q' - f (robust1Q H d ε) ≤ ε * f Q' := by linarith
    have h2 : ε * f Q' ≤ ε * (((1 + ε) / (1 - ε)) * γ) :=
      mul_le_mul_of_nonneg_left hfQ'_le hε0
    linarith
  rw [setMarginalGain_eq]
  linarith

end Robust1FromDynamic

/-! ## Probabilistic Robustness of Randomized Peeling (`main.tex:879-901`) -/

section PeelingRobustness

/-- Adaptive uniform-peeling oracle matching Algorithm 6 of Lattanzi et al. (2020) and the
robustness proof of Appendix C (`main.tex:737-738, 879-901`): at each partial solution `S`,
the process either halts (`none`) or selects the next element uniformly at random from a
disjoint candidate pool `N` of size at least `d / ε` whose elements all have marginal gains
in `[τ, (1 + ε) τ]`. -/
structure PeelingOracle (α : Type*) [DecidableEq α] (f : Finset α → ℝ) (d : ℕ) (ε : ℝ) where
  /-- Next candidate pool and threshold `(N, τ)`, or `none` if peeling stops. -/
  step : Finset α → Option (Finset α × ℝ)
  /-- Every returned candidate pool is nonempty. -/
  pool_nonempty : ∀ S N τ, step S = some (N, τ) → N.Nonempty
  /-- Candidate pool is disjoint from the current partial solution (sampling without
  replacement). -/
  pool_disjoint : ∀ S N τ, step S = some (N, τ) → Disjoint S N
  /-- Pool size guarantees deletion probability at most `ε`: `d ≤ ε · |N|` (`main.tex:891-893`). -/
  pool_size : ∀ S N τ, step S = some (N, τ) → (d : ℝ) ≤ ε * (N.card : ℝ)
  /-- Threshold `τ` is nonnegative. -/
  tau_nonneg : ∀ S N τ, step S = some (N, τ) → 0 ≤ τ
  /-- Bucket marginal-gain band: `τ ≤ f_S(x) ≤ (1 + ε) τ` for all `x ∈ N` (`main.tex:889`). -/
  gain_bounds : ∀ S N τ, step S = some (N, τ) →
    ∀ x ∈ N, τ ≤ marginalGain f S x ∧ marginalGain f S x ≤ (1 + ε) * τ

/-- Exact distribution `PMF (Finset α)` produced by running `m` adaptive uniform-peeling steps
from an initial partial solution `S`. -/
noncomputable def peelingPMF {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {d : ℕ} {ε : ℝ}
    (oracle : PeelingOracle α f d ε) : ℕ → Finset α → PMF (Finset α)
  | 0, S => PMF.pure S
  | m + 1, S =>
    match h : oracle.step S with
    | none => PMF.pure S
    | some (N, τ) =>
      (Cslib.Probability.PMF.uniformOfFinset N (oracle.pool_nonempty S N τ h)).bind fun e ↦
        peelingPMF oracle m (insert e S)

/-- Equation lemma for `peelingPMF` when `oracle.step S = some (N, τ)`. -/
theorem peelingPMF_succ_some {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {d : ℕ} {ε : ℝ}
    (oracle : PeelingOracle α f d ε) {m : ℕ} {S N : Finset α} {τ : ℝ}
    (h : oracle.step S = some (N, τ)) :
    peelingPMF oracle (m + 1) S =
      (Cslib.Probability.PMF.uniformOfFinset N (oracle.pool_nonempty S N τ h)).bind fun e ↦
        peelingPMF oracle m (insert e S) := by
  simp only [peelingPMF]
  split
  · rename_i hnone
    rw [h] at hnone
    contradiction
  · rename_i N' τ' hsome
    rw [h] at hsome
    injection hsome with hEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    rfl

/-- Every realization in the support of `peelingPMF oracle m S` has size at most `|S| + m`. -/
theorem card_le_of_mem_support_peelingPMF {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {d : ℕ} {ε : ℝ}
    (oracle : PeelingOracle α f d ε) :
    ∀ (m : ℕ) (S Q : Finset α), Q ∈ (peelingPMF oracle m S).support → Q.card ≤ S.card + m
  | 0, S, Q, hQ => by
    have hEq : Q = S := by simpa [peelingPMF, PMF.support_pure] using hQ
    subst hEq
    omega
  | m + 1, S, Q, hQ => by
    simp only [peelingPMF] at hQ
    split at hQ
    · have hEq : Q = S := by simpa [PMF.support_pure] using hQ
      subst hEq
      omega
    · rename_i N τ hstep
      rw [PMF.mem_support_bind_iff] at hQ
      obtain ⟨e, _, hQ'⟩ := hQ
      have hrec := card_le_of_mem_support_peelingPMF oracle m (insert e S) Q hQ'
      have hcard_ins : (insert e S).card ≤ S.card + 1 := Finset.card_insert_le e S
      omega

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Inductive step-by-step robustness bound for `peelingPMF` starting from any partial solution `S`:
the expected post-deletion gain from `S \ D` is at least `((1 - ε)/(1 + ε))` times the expected
pre-deletion gain from `S`. -/
theorem peelingPMF_gain_robustness {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f)
    {d : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (oracle : PeelingOracle α f d ε) {D : Finset α} (hD : D.card ≤ d) :
    ∀ (m : ℕ) (S : Finset α),
      ((1 - ε) / (1 + ε)) * (pmfExpect (peelingPMF oracle m S) f - f S) ≤
        pmfExpect (peelingPMF oracle m S) (fun Q ↦ f (Q \ D)) - f (S \ D) := by
  intro m
  induction m with
  | zero =>
    intro S
    simp [peelingPMF]
  | succ m ih =>
    intro S
    simp only [peelingPMF]
    split
    · simp
    · rename_i N τ hstep
      have hNne : N.Nonempty := oracle.pool_nonempty S N τ hstep
      have hNpos : (0 : ℝ) < (N.card : ℝ) := by exact_mod_cast hNne.card_pos
      have hdisj : Disjoint S N := oracle.pool_disjoint S N τ hstep
      have hNsize : (d : ℝ) ≤ ε * (N.card : ℝ) := oracle.pool_size S N τ hstep
      have hτ0 : 0 ≤ τ := oracle.tau_nonneg S N τ hstep
      have hbounds := oracle.gain_bounds S N τ hstep
      have h1pε : 0 < 1 + ε := by linarith
      let u := Cslib.Probability.PMF.uniformOfFinset N hNne
      rw [pmfExpect_bind, pmfExpect_bind]
      have hpre :
          pmfExpect u (fun e ↦ pmfExpect (peelingPMF oracle m (insert e S)) f) - f S =
            pmfExpect u (fun e ↦
              marginalGain f S e +
                (pmfExpect (peelingPMF oracle m (insert e S)) f - f (insert e S))) := by
        have hconst : f S = pmfExpect u (fun _ ↦ f S) := (pmfExpect_const u (f S)).symm
        conv_lhs => rw [hconst]
        rw [← pmfExpect_sub]
        congr 1
        funext e
        simp only [marginalGain]
        ring
      have hpost :
          pmfExpect u (fun e ↦ pmfExpect (peelingPMF oracle m (insert e S)) (fun Q ↦ f (Q \ D))) -
              f (S \ D) =
            pmfExpect u (fun e ↦
              (f (insert e S \ D) - f (S \ D)) +
                (pmfExpect (peelingPMF oracle m (insert e S)) (fun Q ↦ f (Q \ D)) -
                  f (insert e S \ D))) := by
        have hconst : f (S \ D) = pmfExpect u (fun _ ↦ f (S \ D)) :=
          (pmfExpect_const u (f (S \ D))).symm
        conv_lhs => rw [hconst]
        rw [← pmfExpect_sub]
        congr 1
        funext e
        ring
      rw [hpre, hpost, pmfExpect_add, pmfExpect_add, mul_add]
      have htail :
          ((1 - ε) / (1 + ε)) *
              pmfExpect u (fun e ↦
                pmfExpect (peelingPMF oracle m (insert e S)) f - f (insert e S)) ≤
            pmfExpect u (fun e ↦
              pmfExpect (peelingPMF oracle m (insert e S)) (fun Q ↦ f (Q \ D)) -
                f (insert e S \ D)) := by
        rw [← pmfExpect_const_mul]
        exact pmfExpect_mono u fun e ↦ ih (insert e S)
      have hhead_upper : pmfExpect u (fun e ↦ marginalGain f S e) ≤ (1 + ε) * τ := by
        rw [pmfExpect_uniformOfFinset, div_le_iff₀ hNpos]
        calc
          ∑ e ∈ N, marginalGain f S e ≤ ∑ _e ∈ N, ((1 + ε) * τ) :=
            Finset.sum_le_sum fun e heN ↦ (hbounds e heN).2
          _ = (1 + ε) * τ * (N.card : ℝ) := by simp [mul_comm]
      have hhead_lower : (1 - ε) * τ ≤ pmfExpect u (fun e ↦ f (insert e S \ D) - f (S \ D)) := by
        rw [pmfExpect_uniformOfFinset, le_div_iff₀ hNpos]
        have hterm_ge :
            ∀ e ∈ N, (if e ∉ D then τ else 0) ≤ f (insert e S \ D) - f (S \ D) := by
          intro e heN
          by_cases heD : e ∈ D
          · have hsdiff : insert e S \ D = S \ D := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert]
              exact ⟨fun ⟨hx, hxD⟩ ↦ ⟨hx.resolve_left (fun h ↦ hxD (h ▸ heD)), hxD⟩,
                fun ⟨hx, hxD⟩ ↦ ⟨Or.inr hx, hxD⟩⟩
            simp [heD, hsdiff]
          · have hsdiff : insert e S \ D = insert e (S \ D) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert]
              exact ⟨fun ⟨hx, hxD⟩ ↦ hx.elim Or.inl fun h ↦ Or.inr ⟨h, hxD⟩,
                fun h ↦ h.elim (fun hx ↦ ⟨Or.inl hx, hx ▸ heD⟩) fun ⟨hx, hxD⟩ ↦ ⟨Or.inr hx, hxD⟩⟩
            have heNotS : e ∉ S := Finset.disjoint_right.mp hdisj heN
            simp only [heD, not_false_eq_true, ↓reduceIte, hsdiff]
            change τ ≤ marginalGain f (S \ D) e
            exact (hbounds e heN).1.trans (hf.marginalGain_le e Finset.sdiff_subset heNotS)
        have hcard_surv : (1 - ε) * (N.card : ℝ) ≤ ((N \ D).card : ℝ) := by
          have hnat : N.card ≤ (N \ D).card + D.card := by
            have hsub : N ⊆ (N \ D) ∪ D := fun x hx ↦ by
              by_cases hxD : x ∈ D
              · exact Finset.mem_union_right _ hxD
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hreal : (N.card : ℝ) ≤ ((N \ D).card : ℝ) + (D.card : ℝ) := by
            exact_mod_cast hnat
          have hDreal : (D.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hD
          linarith
        have hsum_ind :
            (∑ e ∈ N, if e ∉ D then τ else 0) = ((N \ D).card : ℝ) * τ := by
          have hfilt : N.filter (fun e ↦ e ∉ D) = N \ D := by
            ext x
            simp [Finset.mem_sdiff]
          rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
        calc
          (1 - ε) * τ * (N.card : ℝ) = ((1 - ε) * (N.card : ℝ)) * τ := by ring
          _ ≤ ((N \ D).card : ℝ) * τ := mul_le_mul_of_nonneg_right hcard_surv hτ0
          _ = ∑ e ∈ N, if e ∉ D then τ else 0 := hsum_ind.symm
          _ ≤ ∑ e ∈ N, (f (insert e S \ D) - f (S \ D)) := Finset.sum_le_sum hterm_ge
      have hhead :
          ((1 - ε) / (1 + ε)) * pmfExpect u (fun e ↦ marginalGain f S e) ≤
            pmfExpect u (fun e ↦ f (insert e S \ D) - f (S \ D)) := by
        by_cases hε1 : ε ≤ 1
        · have hfac : 0 ≤ (1 - ε) / (1 + ε) := div_nonneg (sub_nonneg.mpr hε1) h1pε.le
          have hstep :
              ((1 - ε) / (1 + ε)) * pmfExpect u (fun e ↦ marginalGain f S e) ≤
                ((1 - ε) / (1 + ε)) * ((1 + ε) * τ) :=
            mul_le_mul_of_nonneg_left hhead_upper hfac
          have hsimp : ((1 - ε) / (1 + ε)) * ((1 + ε) * τ) = (1 - ε) * τ := by
            field_simp [h1pε.ne']
          linarith
        · have hneg : (1 - ε) / (1 + ε) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) h1pε.le
          have hmg_nonneg : 0 ≤ pmfExpect u (fun e ↦ marginalGain f S e) := by
            calc
              (0 : ℝ) = pmfExpect u (fun _ ↦ 0) := (pmfExpect_const u 0).symm
              _ ≤ pmfExpect u (fun e ↦ marginalGain f S e) :=
                pmfExpect_mono u fun e ↦ marginalGain_nonneg_of_monotone hmono S e
          have hrhs_nonneg : 0 ≤ pmfExpect u (fun e ↦ f (insert e S \ D) - f (S \ D)) := by
            calc
              (0 : ℝ) = pmfExpect u (fun _ ↦ 0) := (pmfExpect_const u 0).symm
              _ ≤ pmfExpect u (fun e ↦ f (insert e S \ D) - f (S \ D)) :=
                pmfExpect_mono u fun e ↦
                  sub_nonneg.mpr (hmono (Finset.sdiff_subset_sdiff (Finset.subset_insert e S)
                    Finset.Subset.rfl))
          have hlhs_nonpos :
              ((1 - ε) / (1 + ε)) * pmfExpect u (fun e ↦ marginalGain f S e) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg hmg_nonneg
          linarith
      linarith

/-- **Probabilistic Robustness Property** (`main.tex:879-901`):
starting from `∅`, for any oblivious deletion set `D` with `|D| ≤ d`,
`𝔼[f(Q \ D)] ≥ ((1 - ε)/(1 + ε)) · 𝔼[f(Q)]`. -/
theorem peelingPMF_robustness {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {d : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (oracle : PeelingOracle α f d ε) {D : Finset α} (hD : D.card ≤ d) (m : ℕ) :
    ((1 - ε) / (1 + ε)) * pmfExpect (peelingPMF oracle m ∅) f ≤
      pmfExpect (peelingPMF oracle m ∅) (fun Q ↦ f (Q \ D)) := by
  have h := peelingPMF_gain_robustness hf hmono hε0 oracle hD m ∅
  rw [Finset.empty_sdiff] at h
  have h1pε : 0 < 1 + ε := by linarith
  have hfrac_le : (1 - ε) / (1 + ε) ≤ 1 := by
    rw [div_le_one h1pε]
    linarith
  have hf0_le : ((1 - ε) / (1 + ε)) * f ∅ ≤ f ∅ := by
    nlinarith
  linarith

/-- Linearized robustness bound (`(1 - ε)/(1 + ε) ≥ 1 - 2ε`):
`𝔼[f(Q \ D)] ≥ (1 - 2ε) · 𝔼[f(Q)]`. -/
theorem peelingPMF_robustness_linear {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {d : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (oracle : PeelingOracle α f d ε) {D : Finset α} (hD : D.card ≤ d) (m : ℕ) :
    (1 - 2 * ε) * pmfExpect (peelingPMF oracle m ∅) f ≤
      pmfExpect (peelingPMF oracle m ∅) (fun Q ↦ f (Q \ D)) := by
  have hrob := peelingPMF_robustness hf hmono hf0 hε0 oracle hD m
  have h1pε : 0 < 1 + ε := by linarith
  have hfrac : 1 - 2 * ε ≤ (1 - ε) / (1 + ε) := by
    rw [le_div_iff₀ h1pε]
    nlinarith
  have hE_nonneg : 0 ≤ pmfExpect (peelingPMF oracle m ∅) f := by
    calc
      (0 : ℝ) = pmfExpect (peelingPMF oracle m ∅) (fun _ ↦ 0) :=
        (pmfExpect_const _ 0).symm
      _ ≤ pmfExpect (peelingPMF oracle m ∅) f :=
        pmfExpect_mono _ fun Q ↦ nonneg_of_empty_nonneg_of_monotone hf0 hmono Q
  exact (mul_le_mul_of_nonneg_right hfrac hE_nonneg).trans hrob

/-- Formalization note counterexample (`main.tex:899-900`): for any monotone `f`, any
`ε ∈ (0, 1)`, any distribution `μ` with `𝔼[f(Q)] > 0`, and any deletion set `D`, the literal
sign-swapped bound `𝔼[f(Q \ D)] ≥ ((1 + ε)/(1 - ε)) 𝔼[f(Q)]` printed at `main.tex:900` is
strictly violated. -/
theorem counterexample_robustness_sign_swap {f : Finset α → ℝ} (hmono : Monotone f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (μ : PMF (Finset α)) (hpos : 0 < pmfExpect μ f) (D : Finset α) :
    pmfExpect μ (fun Q ↦ f (Q \ D)) < ((1 + ε) / (1 - ε)) * pmfExpect μ f := by
  have hle : pmfExpect μ (fun Q ↦ f (Q \ D)) ≤ pmfExpect μ f :=
    pmfExpect_mono μ fun Q ↦ hmono Finset.sdiff_subset
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have hgt1 : (1 : ℝ) < (1 + ε) / (1 - ε) := by
    rw [one_lt_div h1mε]
    linarith
  have hmul : pmfExpect μ f < ((1 + ε) / (1 - ε)) * pmfExpect μ f := by
    nlinarith
  exact lt_of_le_of_lt hle hmul

end PeelingRobustness

/-! ## End-to-End Deletion-Robust `(1/2 - O(ε))` Approximation -/

section RobustCompletion

/-- Pointwise deletion-robust completion bound: for any single realization `Q` satisfying the
`Robust1FromDynamic` Size and Value invariants, running `thresholdComplete` on `R \ D` starting
from `Q \ D` with threshold `γ / (2k)` yields a feasible set `S_out ⊆ V \ D` of size at most `k`
satisfying `f(S_out) ≥ γ / 2 - δ - (f(Q) - f(Q \ D))`. -/
theorem robust_threshold_completion_pointwise {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f)
    {V R D Q : Finset α} {cand : List α} {k : ℕ} {γ δ : ℝ}
    (hk : 0 < k) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hQsub : Q ⊆ V) (hQcard : Q.card ≤ k)
    (hcand : cand.toFinset = R \ D) (hRsub : R ⊆ V)
    (hval_low : (γ / (2 * (k : ℝ))) * (Q.card : ℝ) ≤ f Q)
    (hval_marg : Q.card < k → ∀ S ⊆ V \ R,
      setMarginalGain f Q S ≤ (S.card : ℝ) * (γ / (2 * (k : ℝ))) + δ)
    (hγ_le_opt : γ ≤ optVal f (V \ D) k) :
    let S_out := thresholdComplete f cand (γ / (2 * (k : ℝ))) k (Q \ D)
    S_out ⊆ V \ D ∧ S_out.card ≤ k ∧
      γ / 2 - δ - (f Q - f (Q \ D)) ≤ f S_out := by
  intro S_out
  let τ : ℝ := γ / (2 * (k : ℝ))
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hτ0 : 0 ≤ τ := by positivity
  have hkτ : (k : ℝ) * τ = γ / 2 := by
    dsimp only [τ]
    field_simp [hkpos.ne']
  have hQD_sub : Q \ D ⊆ V \ D := Finset.sdiff_subset_sdiff hQsub Finset.Subset.rfl
  have hQD_card : (Q \ D).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hQcard
  have hS_sub : S_out ⊆ V \ D := by
    refine (thresholdComplete_subset_union f cand τ k (Q \ D)).trans ?_
    rw [hcand]
    exact Finset.union_subset hQD_sub (Finset.sdiff_subset_sdiff hRsub Finset.Subset.rfl)
  have hS_card : S_out.card ≤ k := card_thresholdComplete_le f cand τ hQD_card
  refine ⟨hS_sub, hS_card, ?_⟩
  by_cases hfull : S_out.card = k
  · have hgain := thresholdComplete_value_ge f cand τ k (Q \ D)
    have hQD_le_Q : (Q \ D).card ≤ Q.card := Finset.card_le_card Finset.sdiff_subset
    have hdiff_ge : ((k - Q.card : ℕ) : ℝ) ≤ ((S_out.card - (Q \ D).card : ℕ) : ℝ) := by
      rw [hfull]
      exact_mod_cast Nat.sub_le_sub_left hQD_le_Q k
    have hmul_ge : ((k - Q.card : ℕ) : ℝ) * τ ≤ ((S_out.card - (Q \ D).card : ℕ) : ℝ) * τ :=
      mul_le_mul_of_nonneg_right hdiff_ge hτ0
    have hcast : ((k - Q.card : ℕ) : ℝ) = (k : ℝ) - (Q.card : ℝ) := by
      rw [Nat.cast_sub hQcard]
    rw [hcast] at hmul_ge
    change f (Q \ D) + ((S_out.card - (Q \ D).card : ℕ) : ℝ) * τ ≤ f S_out at hgain
    have h1 : (k : ℝ) * τ = γ / 2 := hkτ
    nlinarith
  · have hSlt : S_out.card < k := lt_of_le_of_ne hS_card hfull
    by_cases hQfull : Q.card = k
    · have hmonoS : f (Q \ D) ≤ f S_out :=
        hmono (init_subset_thresholdComplete f cand τ k (Q \ D))
      rw [hQfull] at hval_low
      have h1 : τ * (k : ℝ) = γ / 2 := by
        dsimp only [τ]
        field_simp [hkpos.ne']
      linarith
    · have hQlt : Q.card < k := lt_of_le_of_ne hQcard hQfull
      obtain ⟨O, hOsub, hOcard, hOeq⟩ := exists_eq_optVal f (V \ D) k
      let O₁ := O ∩ (R \ D)
      let O₂ := O \ R
      have hOeq_union : O = O₁ ∪ O₂ := by
        ext x
        simp only [O₁, O₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hxO
          by_cases hxR : x ∈ R
          · exact Or.inl ⟨hxO, hxR, (Finset.mem_sdiff.mp (hOsub hxO)).2⟩
          · exact Or.inr ⟨hxO, hxR⟩
        · rintro (⟨hxO, _⟩ | ⟨hxO, _⟩) <;> exact hxO
      have hdisjO : Disjoint O₁ O₂ :=
        Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).1
      have hcardO : O₁.card + O₂.card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisjO, ← hOeq_union]
        exact hOcard
      have hO1_bound : setMarginalGain f S_out O₁ ≤ (O₁.card : ℝ) * τ := by
        refine (setMarginalGain_le_sum_marginalGain hf hmono S_out O₁).trans ?_
        calc
          ∑ e ∈ O₁, marginalGain f S_out e ≤ ∑ _e ∈ O₁, τ := by
            refine Finset.sum_le_sum fun e he1 ↦ ?_
            have heCand : e ∈ cand := by
              rw [← List.mem_toFinset, hcand]
              exact (Finset.mem_inter.mp he1).2
            exact thresholdComplete_marginal_le hf hmono cand hτ0 k (Q \ D) hSlt e heCand
          _ = (O₁.card : ℝ) * τ := by simp
      have hO2_sub : O₂ ⊆ V \ R := fun x hx ↦ by
        obtain ⟨hxO, hxNotR⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hOsub hxO)).1, hxNotR⟩
      have hO2_bound : setMarginalGain f Q O₂ ≤ (O₂.card : ℝ) * τ + δ :=
        hval_marg hQlt O₂ hO2_sub
      have hO_le :
          f O - f (S_out ∪ Q) ≤ setMarginalGain f S_out O₁ + setMarginalGain f Q O₂ := by
        have hm1 : f O ≤ f ((S_out ∪ Q) ∪ O) := hmono Finset.subset_union_right
        have hm2 :
            setMarginalGain f (S_out ∪ Q) (O₁ ∪ O₂) ≤
              setMarginalGain f (S_out ∪ Q) O₁ + setMarginalGain f (S_out ∪ Q) O₂ :=
          setMarginalGain_union_le hf hmono (S_out ∪ Q) O₁ O₂
        have ha1 : setMarginalGain f (S_out ∪ Q) O₁ ≤ setMarginalGain f S_out O₁ :=
          setMarginalGain_anti_left hf hmono Finset.subset_union_left O₁
        have ha2 : setMarginalGain f (S_out ∪ Q) O₂ ≤ setMarginalGain f Q O₂ :=
          setMarginalGain_anti_left hf hmono Finset.subset_union_right O₂
        rw [← hOeq_union, setMarginalGain_eq] at hm2
        linarith
      have hdrop : f (S_out ∪ Q) - f S_out ≤ f Q - f (Q \ D) := by
        have hsub := hf S_out Q
        have hQD_inter : Q \ D ⊆ S_out ∩ Q :=
          Finset.subset_inter (init_subset_thresholdComplete f cand τ k (Q \ D)) Finset.sdiff_subset
        have hmon_inter := hmono hQD_inter
        linarith
      have hcard_real : (O₁.card : ℝ) + (O₂.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcardO
      have hmulO : ((O₁.card : ℝ) + (O₂.card : ℝ)) * τ ≤ γ / 2 := by
        rw [← hkτ]
        exact mul_le_mul_of_nonneg_right hcard_real hτ0
      linarith

/-- **End-to-End Deletion-Robust `(1/2 - O(ε))` Approximation Theorem**:
combining the Size, Value, and Probabilistic Robustness guarantees of `(Q ~ μ, R)` with
threshold-greedy completion on `R \ D` yields a feasible solution in `V \ D` whose expected
value is at least `((1/2 - 2ε - ε(1+ε)/(1-ε)) / (1+ε)) · OPT_k(V \ D)`. -/
theorem robust_threshold_completion_approx {α : Type*} [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {V R D : Finset α} {cand : List α} {k : ℕ} {γ ε : ℝ}
    (hk : 0 < k) (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcand : cand.toFinset = R \ D) (hRsub : R ⊆ V)
    (μ : PMF (Finset α))
    (hQsub : ∀ Q ∈ μ.support, Q ⊆ V)
    (hQcard : ∀ Q ∈ μ.support, Q.card ≤ k)
    (hQupper : ∀ Q ∈ μ.support, f Q ≤ (1 + ε) * γ)
    (hval_low : ∀ Q ∈ μ.support, (γ / (2 * (k : ℝ))) * (Q.card : ℝ) ≤ f Q)
    (hval_marg : ∀ Q ∈ μ.support, Q.card < k → ∀ S ⊆ V \ R,
      setMarginalGain f Q S ≤
        (S.card : ℝ) * (γ / (2 * (k : ℝ))) + ε * ((1 + ε) / (1 - ε)) * γ)
    (hrob : ((1 - ε) / (1 + ε)) * pmfExpect μ f ≤ pmfExpect μ (fun Q ↦ f (Q \ D)))
    (hγ_lo : γ ≤ optVal f (V \ D) k)
    (hγ_hi : optVal f (V \ D) k ≤ (1 + ε) * γ) :
    let outDist := μ.map fun Q ↦ thresholdComplete f cand (γ / (2 * (k : ℝ))) k (Q \ D)
    (∀ S ∈ outDist.support, S ⊆ V \ D ∧ S.card ≤ k) ∧
    ((1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))) / (1 + ε)) * optVal f (V \ D) k ≤
      pmfExpect outDist f := by
  intro outDist
  let δ : ℝ := ε * ((1 + ε) / (1 - ε)) * γ
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1pε : 0 < 1 + ε := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  refine ⟨?_, ?_⟩
  · intro S hS
    rw [PMF.mem_support_map_iff] at hS
    obtain ⟨Q, hQsupp, rfl⟩ := hS
    have hpt := robust_threshold_completion_pointwise hf hmono hk hγ hδ0
      (hQsub Q hQsupp) (hQcard Q hQsupp) hcand hRsub (hval_low Q hQsupp) (hval_marg Q hQsupp) hγ_lo
    exact ⟨hpt.1, hpt.2.1⟩
  · rw [pmfExpect_map]
    have hpt_exp :
        pmfExpect μ (fun Q ↦ γ / 2 - δ - (f Q - f (Q \ D))) ≤
          pmfExpect μ (fun Q ↦ f (thresholdComplete f cand (γ / (2 * (k : ℝ))) k (Q \ D))) :=
      pmfExpect_mono_on_support μ fun Q hQsupp ↦
        (robust_threshold_completion_pointwise hf hmono hk hγ hδ0
          (hQsub Q hQsupp) (hQcard Q hQsupp) hcand hRsub
          (hval_low Q hQsupp) (hval_marg Q hQsupp) hγ_lo).2.2
    have hlin :
        pmfExpect μ (fun Q ↦ γ / 2 - δ - (f Q - f (Q \ D))) =
          γ / 2 - δ - (pmfExpect μ f - pmfExpect μ (fun Q ↦ f (Q \ D))) := by
      rw [pmfExpect_sub, pmfExpect_const, pmfExpect_sub]
    have hEQ_le : pmfExpect μ f ≤ (1 + ε) * γ := by
      calc
        pmfExpect μ f ≤ pmfExpect μ (fun _ ↦ (1 + ε) * γ) :=
          pmfExpect_mono_on_support μ hQupper
        _ = (1 + ε) * γ := pmfExpect_const μ _
    have hdrop_exp : pmfExpect μ f - pmfExpect μ (fun Q ↦ f (Q \ D)) ≤ 2 * ε * γ := by
      have h1 : pmfExpect μ f - pmfExpect μ (fun Q ↦ f (Q \ D)) ≤
          (1 - (1 - ε) / (1 + ε)) * pmfExpect μ f := by linarith
      have hcoef : 1 - (1 - ε) / (1 + ε) = 2 * ε / (1 + ε) := by
        field_simp [h1pε.ne']
        ring
      rw [hcoef] at h1
      have h2 : (2 * ε / (1 + ε)) * pmfExpect μ f ≤ (2 * ε / (1 + ε)) * ((1 + ε) * γ) :=
        mul_le_mul_of_nonneg_left hEQ_le (by positivity)
      have h3 : (2 * ε / (1 + ε)) * ((1 + ε) * γ) = 2 * ε * γ := by
        field_simp [h1pε.ne']
      linarith
    have hγ_lower :
        (1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))) * γ ≤
          pmfExpect μ (fun Q ↦ f (thresholdComplete f cand (γ / (2 * (k : ℝ))) k (Q \ D))) := by
      dsimp only [δ] at hlin hpt_exp
      linarith
    by_cases hc : 0 ≤ 1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))
    · have hdiv_nonneg : 0 ≤ (1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))) / (1 + ε) :=
        div_nonneg hc h1pε.le
      have h1 := mul_le_mul_of_nonneg_left hγ_hi hdiv_nonneg
      have h2 :
          ((1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))) / (1 + ε)) * ((1 + ε) * γ) =
            (1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))) * γ := by
        field_simp [h1pε.ne']
      linarith
    · have hc_neg : 1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε)) ≤ 0 := le_of_not_ge hc
      have hdiv_neg : (1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))) / (1 + ε) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hc_neg h1pε.le
      have hopt_nonneg : 0 ≤ optVal f (V \ D) k := optVal_nonneg hf0 (V \ D) k
      have hlhs_nonpos :
          ((1 / 2 - 2 * ε - ε * ((1 + ε) / (1 - ε))) / (1 + ε)) * optVal f (V \ D) k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hdiv_neg hopt_nonneg
      have hrhs_nonneg :
          0 ≤ pmfExpect μ (fun Q ↦ f (thresholdComplete f cand (γ / (2 * (k : ℝ))) k (Q \ D))) := by
        calc
          (0 : ℝ) = pmfExpect μ (fun _ ↦ 0) := (pmfExpect_const μ 0).symm
          _ ≤ pmfExpect μ (fun Q ↦ f (thresholdComplete f cand (γ / (2 * (k : ℝ))) k (Q \ D))) :=
            pmfExpect_mono μ fun Q ↦ nonneg_of_empty_nonneg_of_monotone hf0 hmono _
      exact hlhs_nonpos.trans hrhs_nonneg

end RobustCompletion

/-! ## Non-vacuity witness for Appendix C -/

/-- Joint non-vacuity witness for Appendix C: constructs a concrete `BucketHierarchy` on `Fin 6`
and a concrete 2-step `PeelingOracle` sampling uniformly from disjoint pools of size `3 ≥ d/ε`,
verifying `robust1FromDynamic_size_Q`, `robust1FromDynamic_size_R`, and `peelingPMF_robustness`
simultaneously on a non-degenerate instance with `d = 1`, `ε = 1 / 2`, `D = {0}`. -/
theorem precomp_nonvacuity_witness :
    ∃ (H : BucketHierarchy (Fin 6) 2 3) (f : Finset (Fin 6) → ℝ)
      (oracle : PeelingOracle (Fin 6) f 1 (1 / 2)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧
        (robust1Q H 1 (1 / 2)).card ≤ H.k ∧
        ((robust1R H 1 (1 / 2)).card : ℝ) ≤ 2 * ((2 : ℝ) + 1) * ((1 : ℝ) / (1 / 2) + (H.k : ℝ)) ∧
        ((1 - (1 / 2 : ℝ)) / (1 + (1 / 2 : ℝ))) * pmfExpect (peelingPMF oracle 2 ∅) f ≤
          pmfExpect (peelingPMF oracle 2 ∅) (fun Q ↦ f (Q \ {0})) ∧
        0 < pmfExpect (peelingPMF oracle 2 ∅) f := by
  let f : Finset (Fin 6) → ℝ := modularSum (fun _ : Fin 6 ↦ (1 : ℝ))
  have hf_sub : IsSubmodular f := isSubmodular_modularSum _
  have hf_mono : Monotone f := monotone_modularSum (fun _ ↦ by norm_num)
  have hf0 : 0 ≤ f ∅ := by simp [f]
  let H : BucketHierarchy (Fin 6) 2 3 :=
    { ground := Finset.univ
      n := 16
      hn := by norm_num
      k := 2
      τ := ![1, 1]
      bucket := fun _ l ↦ if l.1 = 0 then {0, 1, 2} else if l.1 = 1 then {3, 4} else {5}
      buffer := fun l ↦ if l.1 = 2 then {5} else ∅
      solBucket := fun i l ↦ if i.1 = 0 ∧ l.1 = 0 then {0, 1} else ∅
      bucket_subset := fun _ _ ↦ Finset.subset_univ _
      buffer_subset := fun _ ↦ Finset.subset_univ _
      solBucket_subset := by
        intro i l x hx
        split_ifs at hx
        · rename_i h
          have hl : l.1 = 0 := h.2
          simp only [hl, ↓reduceIte]
          fin_cases x <;> simp_all
        · simp at hx
      buffer_card_le := by
        intro l
        fin_cases l <;> norm_num
      bucket_card_le := by
        intro i l
        fin_cases i <;> fin_cases l <;> norm_num
      totalSol_card_le := by
        have hsub :
            (Finset.univ.biUnion fun p : Fin 2 × Fin 3 ↦
              if p.1.1 = 0 ∧ p.2.1 = 0 then ({0, 1} : Finset (Fin 6)) else ∅) ⊆ {0, 1} := by
          intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
          obtain ⟨p, hp⟩ := hx
          split_ifs at hp
          · exact hp
          · simp at hp
        exact (Finset.card_le_card hsub).trans (by decide) }
  let oracle : PeelingOracle (Fin 6) f 1 (1 / 2) :=
    { step := fun S ↦
        if S = ∅ then some ({0, 1, 2}, 1)
        else if S ⊆ {0, 1, 2} then some ({3, 4, 5}, 1)
        else none
      pool_nonempty := by
        intro S N τ h
        split_ifs at h
        · injection h with hEq
          cases congrArg Prod.fst hEq
          exact ⟨0, by decide⟩
        · injection h with hEq
          cases congrArg Prod.fst hEq
          exact ⟨3, by decide⟩
      pool_disjoint := by
        intro S N τ h
        split_ifs at h with h1 h2
        · injection h with hEq
          cases congrArg Prod.fst hEq
          subst h1
          exact Finset.disjoint_empty_left _
        · injection h with hEq
          cases congrArg Prod.fst hEq
          refine Finset.disjoint_left.mpr fun x hxS hxN ↦ ?_
          have hx1 := h2 hxS
          fin_cases x <;> simp_all
      pool_size := by
        intro S N τ h
        split_ifs at h
        · injection h with hEq
          have hN : N = ({0, 1, 2} : Finset (Fin 6)) := (congrArg Prod.fst hEq).symm
          have hc : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
          rw [hN, hc]
          norm_num
        · injection h with hEq
          have hN : N = ({3, 4, 5} : Finset (Fin 6)) := (congrArg Prod.fst hEq).symm
          have hc : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
          rw [hN, hc]
          norm_num
      tau_nonneg := by
        intro S N τ h
        split_ifs at h
        · injection h with hEq
          have hτ : τ = 1 := (congrArg Prod.snd hEq).symm
          rw [hτ]
          norm_num
        · injection h with hEq
          have hτ : τ = 1 := (congrArg Prod.snd hEq).symm
          rw [hτ]
          norm_num
      gain_bounds := by
        intro S N τ h x hx
        have hdisj : Disjoint S N := by
          split_ifs at h with h1 h2
          · injection h with hEq
            have hN : N = ({0, 1, 2} : Finset (Fin 6)) := (congrArg Prod.fst hEq).symm
            rw [h1, hN]
            exact Finset.disjoint_empty_left _
          · injection h with hEq
            have hN : N = ({3, 4, 5} : Finset (Fin 6)) := (congrArg Prod.fst hEq).symm
            rw [hN]
            refine Finset.disjoint_left.mpr fun y hyS hyN ↦ ?_
            have hy1 := h2 hyS
            fin_cases y <;> simp_all
        have hτ1 : τ = 1 := by
          split_ifs at h
          · injection h with hEq
            exact (congrArg Prod.snd hEq).symm
          · injection h with hEq
            exact (congrArg Prod.snd hEq).symm
        have hxS : x ∉ S := Finset.disjoint_right.mp hdisj hx
        have hmg : marginalGain f S x = 1 := by
          simp [marginalGain, f, modularSum, Finset.sum_insert hxS]
        rw [hτ1, hmg]
        constructor <;> norm_num }
  have hpos : 0 < pmfExpect (peelingPMF oracle 2 ∅) f := by
    have hstep0 : oracle.step ∅ = some ({0, 1, 2}, 1) := by simp [oracle]
    have hpeel2 := peelingPMF_succ_some oracle (m := 1) hstep0
    rw [hpeel2, pmfExpect_bind, pmfExpect_uniformOfFinset]
    have hcard3 : (({0, 1, 2} : Finset (Fin 6)).card : ℝ) = 3 := by
      have : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
      exact_mod_cast this
    rw [hcard3]
    have hinner :
        ∀ e₁ ∈ ({0, 1, 2} : Finset (Fin 6)),
          (1 : ℝ) ≤ pmfExpect (peelingPMF oracle 1 (insert e₁ ∅)) f := by
      intro e₁ he₁
      have hne : insert e₁ (∅ : Finset (Fin 6)) ≠ ∅ := Finset.insert_ne_empty e₁ ∅
      have hsub1 : insert e₁ (∅ : Finset (Fin 6)) ⊆ {0, 1, 2} := by
        intro y hy
        have : y = e₁ := by simpa using hy
        rwa [this]
      have hstep1 : oracle.step (insert e₁ ∅) = some ({3, 4, 5}, 1) := by
        dsimp only [oracle]
        split_ifs
        · contradiction
        · rfl
      have hpeel1 := peelingPMF_succ_some oracle (m := 0) hstep1
      rw [hpeel1, pmfExpect_bind, pmfExpect_uniformOfFinset]
      have hcard3' : (({3, 4, 5} : Finset (Fin 6)).card : ℝ) = 3 := by
        have : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
        exact_mod_cast this
      rw [hcard3']
      have hsum_ge :
          (3 : ℝ) ≤
            ∑ e₂ ∈ ({3, 4, 5} : Finset (Fin 6)),
              pmfExpect (peelingPMF oracle 0 (insert e₂ (insert e₁ ∅))) f := by
        have hterm :
            ∀ e₂ ∈ ({3, 4, 5} : Finset (Fin 6)),
              (1 : ℝ) ≤ pmfExpect (peelingPMF oracle 0 (insert e₂ (insert e₁ ∅))) f := by
          intro e₂ _
          simp only [peelingPMF, pmfExpect_pure]
          have hval : f (insert e₂ (insert e₁ ∅)) =
              ((insert e₂ (insert e₁ (∅ : Finset (Fin 6)))).card : ℝ) := by
            simp [f, modularSum]
          rw [hval]
          have hc1 : 1 ≤ (insert e₂ (insert e₁ (∅ : Finset (Fin 6)))).card :=
            Finset.card_pos.mpr ⟨e₂, Finset.mem_insert_self _ _⟩
          exact_mod_cast hc1
        calc
          (3 : ℝ) = ∑ _e₂ ∈ ({3, 4, 5} : Finset (Fin 6)), (1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard3']
          _ ≤ ∑ e₂ ∈ ({3, 4, 5} : Finset (Fin 6)),
              pmfExpect (peelingPMF oracle 0 (insert e₂ (insert e₁ ∅))) f :=
            Finset.sum_le_sum hterm
      linarith
    have hsum_outer :
        (3 : ℝ) ≤ ∑ e₁ ∈ ({0, 1, 2} : Finset (Fin 6)),
          pmfExpect (peelingPMF oracle 1 (insert e₁ ∅)) f := by
      calc
        (3 : ℝ) = ∑ _e₁ ∈ ({0, 1, 2} : Finset (Fin 6)), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard3]
        _ ≤ ∑ e₁ ∈ ({0, 1, 2} : Finset (Fin 6)),
            pmfExpect (peelingPMF oracle 1 (insert e₁ ∅)) f :=
          Finset.sum_le_sum hinner
    linarith
  refine ⟨H, f, oracle, hf_sub, hf_mono, hf0,
    robust1FromDynamic_size_Q H 1 (1 / 2),
    by simpa using robust1FromDynamic_size_R H 1 (ε := 1 / 2) (by norm_num),
    peelingPMF_robustness hf_sub hf_mono hf0 (by norm_num) oracle (by decide) 2,
    hpos⟩

end Papers.arxiv_2311_13006
