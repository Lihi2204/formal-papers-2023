module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal and Nesar Hossain, "Rough
   Statistical Convergence of Double Sequences in Probabilistic Normed Spaces", arXiv:2302.11142
   (2023-02-21), https://arxiv.org/abs/2302.11142. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors or licensors
   is implied. See README.md.
-/

public import Papers.arxiv_2302_11142.Defs
public import Papers.arxiv_2302_11142.ClusterPoints

/-!
# Counterexamples and Non-Vacuity Witnesses for Rough Double Statistical Convergence

Statement-discrepancy counterexamples on genuine probabilistic normed spaces and positive
non-degenerate witnesses for Mondal–Hossain, *Rough statistical convergence of double sequences
in probabilistic normed spaces* (`arXiv:2302.11142`, Section 3):

1. Counterexamples on `(ℝ, normProbNorm ℝ, TNorm.godel)`, `(ℝ, heavisideProbNorm ℝ, TNorm.godel)`,
   and `(lp (fun _ : ℕ ↦ ℝ) 2, heavisideProbNorm _, TNorm.godel)` refuting literal fixed-radius
   algebraic closure, the general forward statistical boundedness implication, and the
   `λ`-dependent closed-ball cluster and limit characterizations for all `r > 0` and `λ ∈ (0, 1)`.
2. Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` under `prodProbNorm2` (`TNorm.product`),
   on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2` under `heavisideProbNorm`, and for non-identity
   dense double subsequences and approximation sufficiency.

## Main declarations (`namespace Papers.arxiv_2302_11142`)

- `exists_isPnsStatBounded_and_forall_pnsRoughStatDoubleLimSet_empty`,
  `not_forall_pns_isPnsStatBounded_imp_exists_pos_nonempty`,
  `not_pnsRoughStatDoubleTendsto_add_same_radius`,
  `not_pnsRoughStatDoubleTendsto_smul_same_radius`,
  `exists_mem_pnsStatClusterSet_mem_pnsRoughStatClusterSet_not_lt`,
  `not_forall_pns_mem_pnsStatClusterSet_lt`,
  `not_iUnion_pnsClosedBall_subset_pnsRoughStatClusterSet_normProbNorm`,
  `not_pnsRoughStatClusterSet_subset_iUnion_pnsClosedBall_heaviside`,
  `exists_empty_pnsStatClusterSet_nonempty_pnsRoughStatClusterSet_lpTwo`,
  `not_pnsRoughStatDoubleLimSet_subset_pnsClosedBall_heaviside`,
  `not_iInter_pnsClosedBall_subset_pnsRoughStatDoubleLimSet_normProbNorm`,
  `not_iInter_pnsClosedBall_subset_pnsRoughStatDoubleLimSet_unbounded`,
  `not_pnsRoughStatDoubleLimSet_eq_pnsClosedBall_normProbNorm`,
  `not_pnsRoughStatDoubleLimSet_eq_pnsClosedBall_heaviside`.
- `exists_nondegenerate_pns_joint_witness_euclideanTwo`,
  `exists_nondegenerate_pns_joint_witness_lpTwo`,
  `exists_nondegenerate_dense_subseq_and_approx_witness`.

## Source correspondence

From `main.tex` (`arXiv:2302.11142`, Section 3):

- Statistical boundedness theorem (`main.tex` lines 202–207):
  `exists_isPnsStatBounded_and_forall_pnsRoughStatDoubleLimSet_empty`,
  `not_forall_pns_isPnsStatBounded_imp_exists_pos_nonempty`.
- Algebraic properties theorem (`main.tex` lines 214–228):
  `not_pnsRoughStatDoubleTendsto_add_same_radius`,
  `not_pnsRoughStatDoubleTendsto_smul_same_radius`.
- Cluster-point and closed-ball theorems (–, `main.tex` lines
  289–331): `exists_mem_pnsStatClusterSet_mem_pnsRoughStatClusterSet_not_lt`,
  `not_forall_pns_mem_pnsStatClusterSet_lt`,
  `not_iUnion_pnsClosedBall_subset_pnsRoughStatClusterSet_normProbNorm`,
  `not_pnsRoughStatClusterSet_subset_iUnion_pnsClosedBall_heaviside`,
  `exists_empty_pnsStatClusterSet_nonempty_pnsRoughStatClusterSet_lpTwo`,
  `not_pnsRoughStatDoubleLimSet_subset_pnsClosedBall_heaviside`,
  `not_iInter_pnsClosedBall_subset_pnsRoughStatDoubleLimSet_normProbNorm`,
  `not_iInter_pnsClosedBall_subset_pnsRoughStatDoubleLimSet_unbounded`,
  `not_pnsRoughStatDoubleLimSet_eq_pnsClosedBall_normProbNorm`,
  `not_pnsRoughStatDoubleLimSet_eq_pnsClosedBall_heaviside`.

## Formalization notes

- **Statistical boundedness forward implication (`main.tex` lines 202–207)**: `(-1)^(m + n)` is
  statistically bounded in `normProbNorm ℝ`, yet `pnsRoughStatDoubleLimSet = ∅` for all `r > 0`.
- **Algebraic closure at unscaled radius `r` (`main.tex` lines 214–228)**: addition and nonzero
  scalar multiplication rescale roughness to `2r` and `|α| r` rather than preserving `r`.
- **Cluster-point and closed-ball identities (–, `main.tex` lines
  289–331)**: `λ`-dependent radii in `normProbNorm`, strict-inequality closed balls in
  `heavisideProbNorm`, and empty ordinary cluster sets in unbounded or infinite-dimensional
  sequences yield the statement discrepancies formalized below for all `r > 0` and `λ ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2302_11142

open Filter Set PaperLib
open scoped ENNReal Topology
open ProbabilisticNorm

/-! ### Private Density, Threshold, and Coercivity Helpers -/

private lemma not_hasDoubleDensity_zero_of_subset_pos {S K : Set (ℕ × ℕ)} {d : ℝ}
    (hS : DoubleSequence.HasDoubleDensity S d) (hd : 0 < d) (hsub : S ⊆ K) :
    ¬ DoubleSequence.HasDoubleDensity K 0 :=
  fun hK ↦ by linarith [hS.mono_le hsub hK]

private lemma normProbNorm_thresh_div {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    c / (t + c) ∈ Set.Ioo (0 : ℝ) 1 ∧ (c / (t + c)) * t / (1 - c / (t + c)) = c := by
  have hden : 0 < t + c := add_pos ht hc
  refine ⟨⟨div_pos hc hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
  have h1 : 1 - c / (t + c) = t / (t + c) := by rw [one_sub_div hden.ne']; ring
  have h2 : c / (t + c) * t = c * (t / (t + c)) := by ring
  rw [h1, h2, mul_div_cancel_right₀ c (div_pos ht hden).ne']

private lemma pnsDoubleTendsto_const {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ϑ : X → ℝ → ℝ} {T : TNorm} (hϑ : IsProbabilisticNorm ϑ T) (c : X) :
    PnsDoubleTendsto ϑ (fun _ _ ↦ c) c := by
  rw [pnsDoubleTendsto_iff]
  refine fun ε hε lam hlam ↦ ⟨0, fun _ _ _ _ ↦ ?_⟩
  rw [sub_self, hϑ.zero_apply_pos hε]; linarith [hlam.1]

private lemma pnsRoughDoubleTendsto_heaviside_const_of_norm_le {X : Type*}
    [SeminormedAddCommGroup X] (c β : X) {r : ℝ} (hle : ‖c - β‖ ≤ r) :
    PnsRoughDoubleTendsto (heavisideProbNorm X) (fun _ _ ↦ c) r β := by
  rw [pnsRoughDoubleTendsto_iff]
  refine fun ε hε lam hlam ↦ ⟨0, fun _ _ _ _ ↦ ?_⟩
  rw [heavisideProbNorm_of_lt (lt_of_le_of_lt hle (by linarith))]; linarith [hlam.1]

private lemma mem_pnsStatClusterSet_of_eq_on_pos {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ϑ : X → ℝ → ℝ} {T : TNorm} (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → X} {ξ : X}
    {S : Set (ℕ × ℕ)} {d : ℝ} (hS : DoubleSequence.HasDoubleDensity S d) (hd : 0 < d)
    (hx : ∀ p ∈ S, x p.1 p.2 = ξ) : ξ ∈ pnsStatClusterSet ϑ x := by
  rw [mem_pnsStatClusterSet_iff]
  refine fun ε hε l hl ↦ not_hasDoubleDensity_zero_of_subset_pos hS hd fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq, hx p hp, sub_self, hϑ.zero_apply_pos hε]; linarith [hl.1]

private lemma pnsRoughStatClusterSet_normProbNorm_mul_empty {r : ℝ} (hr : 0 ≤ r) :
    pnsRoughStatClusterSet (normProbNorm ℝ) (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)) r = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro ξ hξ
  rcases exists_nat_gt (|ξ| + r + 1) with ⟨N, hN⟩
  refine (mem_pnsRoughStatClusterSet_iff.mp hξ) 1 one_pos (1 / 2) ⟨by norm_num, by norm_num⟩
    ((DoubleSequence.hasDoubleDensity_fst_lt_or_snd_lt_zero (N + 1)).zero_of_subset fun p hp ↦ ?_)
  rw [Set.mem_ofPred_eq] at hp ⊢
  by_contra! hge
  rw [one_sub_lt_normProbNorm_iff (by linarith) (by norm_num), Real.norm_eq_abs] at hp
  have h1 : (1 : ℝ) ≤ (p.2 : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr (by omega)
  have hN1 : |ξ| + r + 1 < (p.1 : ℝ) := hN.trans_le (by exact_mod_cast (by omega : N ≤ p.1))
  have hmul : (p.1 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  have hlt : r + 1 < |(p.1 : ℝ) * (p.2 : ℝ) - ξ| := by
    linarith [le_abs_self ξ, le_abs_self ((p.1 : ℝ) * (p.2 : ℝ) - ξ)]
  have hdiv : (1 / 2 : ℝ) * (r + 1) / (1 - 1 / 2) = r + 1 := by ring
  linarith

private lemma not_mem_pnsRoughStatClusterSet_normProbNorm_const_zero_of_ne_zero
    {r y : ℝ} (hy : y ≠ 0) :
    y ∉ pnsRoughStatClusterSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r := by
  rw [mem_pnsRoughStatClusterSet_iff]
  intro hy_mem
  by_cases hr1 : r + 1 ≤ 0
  · refine hy_mem 1 one_pos (1 / 2) ⟨by norm_num, by norm_num⟩
      (DoubleSequence.hasDoubleDensity_empty.zero_of_subset fun p hp ↦ ?_)
    rw [Set.mem_ofPred_eq, normProbNorm_of_nonpos _ hr1] at hp; linarith
  · obtain ⟨hlam, hthresh⟩ :=
      normProbNorm_thresh_div (lt_of_not_ge hr1) (abs_pos.mpr hy)
    refine hy_mem 1 one_pos _ hlam
      (DoubleSequence.hasDoubleDensity_empty.zero_of_subset fun p hp ↦ ?_)
    rw [Set.mem_ofPred_eq, one_sub_lt_normProbNorm_iff (lt_of_not_ge hr1) hlam.2, hthresh,
      zero_sub, norm_neg, Real.norm_eq_abs] at hp
    exact lt_irrefl |y| hp

/-! ### Counterexamples to Statement Discrepancies on Probabilistic Normed Spaces -/

/-- Counterexample to the forward implication from `IsPnsStatBounded` to nonemptiness of
`pnsRoughStatDoubleLimSet`: on `(ℝ, normProbNorm ℝ, TNorm.godel)`, `(m, n) ↦ (-1)^(m + n)` is
statistically bounded yet has empty `pnsRoughStatDoubleLimSet` for every `r > 0`. -/
theorem exists_isPnsStatBounded_and_forall_pnsRoughStatDoubleLimSet_empty :
    ∃ x : ℕ → ℕ → ℝ, IsPnsStatBounded (normProbNorm ℝ) x ∧
      ∀ r > 0, pnsRoughStatDoubleLimSet (normProbNorm ℝ) x r = ∅ := by
  refine ⟨fun m n ↦ (-1 : ℝ) ^ (m + n), isPnsStatBounded_iff.mpr fun lam hlam ↦ ?_,
    fun r hr ↦ ?_⟩
  · set G : ℝ := 2 * (1 - lam) / lam
    have hG_pos : 0 < G := div_pos (by linarith [hlam.2]) hlam.1
    refine ⟨G, hG_pos, DoubleSequence.hasDoubleDensity_empty.zero_of_subset fun p hp ↦ ?_⟩
    rw [Set.mem_ofPred_eq, normProbNorm_le_one_sub_iff hG_pos hlam.2] at hp
    have hnorm : ‖(-1 : ℝ) ^ (p.1 + p.2)‖ = 1 := by simp
    have hthresh : lam * G / (1 - lam) = 2 := by
      dsimp only [G]; field_simp [hlam.1.ne', (sub_pos.mpr hlam.2).ne']
    rw [hnorm, hthresh] at hp; norm_num at hp
  · rw [Set.eq_empty_iff_forall_notMem]
    intro β hβ
    obtain ⟨hlam, hthresh⟩ := normProbNorm_thresh_div (t := r + 1) (c := 1) (by linarith) one_pos
    have hd := (pnsRoughStatDoubleTendsto_iff.mp (mem_pnsRoughStatDoubleLimSet_iff.mp hβ))
      1 one_pos _ hlam
    by_cases hβ0 : 0 ≤ β
    · refine not_hasDoubleDensity_zero_of_subset_pos
        DoubleSequence.hasDoubleDensity_odd_add_odd (by norm_num) (fun p hp ↦ ?_) hd
      rw [Set.mem_ofPred_eq, normProbNorm_le_one_sub_iff (by linarith) hlam.2, hthresh,
        hp.neg_one_pow, Real.norm_eq_abs, show (-1 : ℝ) - β = -(β + 1) by ring, abs_neg,
        abs_of_pos (by linarith)]
      linarith
    · refine not_hasDoubleDensity_zero_of_subset_pos
        DoubleSequence.hasDoubleDensity_even_add_even (by norm_num) (fun p hp ↦ ?_) hd
      rw [Set.mem_ofPred_eq, normProbNorm_le_one_sub_iff (by linarith) hlam.2, hthresh,
        hp.neg_one_pow, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith

/-- Across arbitrary Šerstnev probabilistic normed spaces, statistical boundedness does not imply
nonemptiness of `pnsRoughStatDoubleLimSet ϑ x r` for some `r > 0`. -/
theorem not_forall_pns_isPnsStatBounded_imp_exists_pos_nonempty :
    ¬ ∀ (X : Type) [AddCommGroup X] [Module ℝ X] (ϑ : X → ℝ → ℝ) (T : TNorm),
      IsProbabilisticNorm ϑ T → ∀ x : ℕ → ℕ → X, IsPnsStatBounded ϑ x →
        ∃ r > 0, (pnsRoughStatDoubleLimSet ϑ x r).Nonempty := by
  intro hall
  rcases exists_isPnsStatBounded_and_forall_pnsRoughStatDoubleLimSet_empty with ⟨x, hx, hempty⟩
  rcases hall ℝ (normProbNorm ℝ) TNorm.godel isProbabilisticNorm_normProbNorm_real x hx with
    ⟨r, hr, β, hβ⟩
  rw [hempty r hr] at hβ
  exact hβ

/-- Counterexample to same-radius additive closure of `PnsRoughStatDoubleTendsto`: on
`(ℝ, heavisideProbNorm ℝ, TNorm.godel)`, for every `r > 0`, constant `r` rough-statistically
converges to `0` at degree `r`, whereas `r + r` fails to do so for `0 + 0`. -/
theorem not_pnsRoughStatDoubleTendsto_add_same_radius {r : ℝ} (hr : 0 < r) :
    ¬ ∀ (x y : ℕ → ℕ → ℝ) (β η : ℝ),
      PnsRoughStatDoubleTendsto (heavisideProbNorm ℝ) x r β →
      PnsRoughStatDoubleTendsto (heavisideProbNorm ℝ) y r η →
      PnsRoughStatDoubleTendsto (heavisideProbNorm ℝ) (fun m n ↦ x m n + y m n) r (β + η) := by
  intro hall
  have hx := (pnsRoughDoubleTendsto_heaviside_const_of_norm_le r 0 (r := r)
    (by simp [Real.norm_eq_abs, abs_of_pos hr])).pnsRoughStatDoubleTendsto
  refine not_hasDoubleDensity_zero_of_subset_pos DoubleSequence.hasDoubleDensity_univ zero_lt_one
    (fun p _ ↦ ?_) ((pnsRoughStatDoubleTendsto_iff.mp (hall _ _ 0 0 hx hx))
      (r / 2) (half_pos hr) (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hle : r + r / 2 ≤ ‖(r + r) - ((0 : ℝ) + 0)‖ := by
    rw [add_zero, sub_zero, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  rw [Set.mem_ofPred_eq, heavisideProbNorm_of_le hle]; norm_num

/-- Counterexample to same-radius scalar-multiplication closure of `PnsRoughStatDoubleTendsto`: on
`(ℝ, heavisideProbNorm ℝ, TNorm.godel)`, for every `r > 0`, constant `r` rough-statistically
converges to `0` at degree `r`, whereas `2 • r` fails to do so for `2 • 0`. -/
theorem not_pnsRoughStatDoubleTendsto_smul_same_radius {r : ℝ} (hr : 0 < r) :
    ¬ ∀ (x : ℕ → ℕ → ℝ) (β α : ℝ), α ≠ 0 →
      PnsRoughStatDoubleTendsto (heavisideProbNorm ℝ) x r β →
      PnsRoughStatDoubleTendsto (heavisideProbNorm ℝ) (fun m n ↦ α • x m n) r (α • β) := by
  intro hall
  have hx := (pnsRoughDoubleTendsto_heaviside_const_of_norm_le r 0 (r := r)
    (by simp [Real.norm_eq_abs, abs_of_pos hr])).pnsRoughStatDoubleTendsto
  refine not_hasDoubleDensity_zero_of_subset_pos DoubleSequence.hasDoubleDensity_univ zero_lt_one
    (fun p _ ↦ ?_) ((pnsRoughStatDoubleTendsto_iff.mp (hall _ 0 2 two_ne_zero hx))
      (r / 2) (half_pos hr) (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hle : r + r / 2 ≤ ‖(2 : ℝ) • r - (2 : ℝ) • (0 : ℝ)‖ := by
    rw [smul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  rw [Set.mem_ofPred_eq, heavisideProbNorm_of_le hle]; norm_num

/-- Counterexamples showing that `ζ ∈ pnsStatClusterSet ϑ x` and `γ ∈ pnsRoughStatClusterSet ϑ x r`
do not imply `1 - lam < ϑ (γ - ζ) r` for arbitrary `lam ∈ (0, 1)`, under both `normProbNorm ℝ`
(via `(-1)^(m + n)`) and `heavisideProbNorm ℝ` (via constant `0`). -/
theorem exists_mem_pnsStatClusterSet_mem_pnsRoughStatClusterSet_not_lt :
    (∃ (x : ℕ → ℕ → ℝ) (r ζ γ lam : ℝ),
      0 < r ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      ζ ∈ pnsStatClusterSet (normProbNorm ℝ) x ∧
      γ ∈ pnsRoughStatClusterSet (normProbNorm ℝ) x r ∧
      ¬ 1 - lam < normProbNorm ℝ (γ - ζ) r) ∧
    (∃ (x : ℕ → ℕ → ℝ) (r ζ γ lam : ℝ),
      0 < r ∧ lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      ζ ∈ pnsStatClusterSet (heavisideProbNorm ℝ) x ∧
      γ ∈ pnsRoughStatClusterSet (heavisideProbNorm ℝ) x r ∧
      ¬ 1 - lam < heavisideProbNorm ℝ (γ - ζ) r) :=
  ⟨⟨fun m n ↦ (-1 : ℝ) ^ (m + n), 1, -1, 1, 1 / 2, one_pos, ⟨by norm_num, by norm_num⟩,
      mem_pnsStatClusterSet_of_eq_on_pos isProbabilisticNorm_normProbNorm_real
        DoubleSequence.hasDoubleDensity_odd_add_odd (by norm_num) (fun _ h ↦ h.neg_one_pow),
      pnsStatClusterSet_subset_pnsRoughStatClusterSet isProbabilisticNorm_normProbNorm_real _
        zero_le_one (mem_pnsStatClusterSet_of_eq_on_pos isProbabilisticNorm_normProbNorm_real
          DoubleSequence.hasDoubleDensity_even_add_even (by norm_num) (fun _ h ↦ h.neg_one_pow)),
      by norm_num [normProbNorm_apply]⟩,
    ⟨fun _ _ ↦ 0, 1, 0, 1, 1 / 2, one_pos, ⟨by norm_num, by norm_num⟩,
      ((pnsDoubleTendsto_const isProbabilisticNorm_heavisideProbNorm_real 0)
        |>.pnsStatDoubleTendsto).mem_pnsStatClusterSet,
      pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet (heavisideProbNorm ℝ) _ 1
        ((pnsRoughDoubleTendsto_heaviside_const_of_norm_le 0 1
          (by norm_num)).pnsRoughStatDoubleTendsto),
      by norm_num [heavisideProbNorm_apply]⟩⟩

/-- Across arbitrary Šerstnev probabilistic normed spaces, `ζ ∈ pnsStatClusterSet ϑ x` and
`γ ∈ pnsRoughStatClusterSet ϑ x r` (`r > 0`) do not imply `1 - lam < ϑ (γ - ζ) r` for all
`lam ∈ (0, 1)`. -/
theorem not_forall_pns_mem_pnsStatClusterSet_lt :
    ¬ ∀ (X : Type) [AddCommGroup X] [Module ℝ X] (ϑ : X → ℝ → ℝ) (T : TNorm),
      IsProbabilisticNorm ϑ T → ∀ (x : ℕ → ℕ → X) (r : ℝ), 0 < r →
        ∀ ζ ∈ pnsStatClusterSet ϑ x, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
          ∀ γ ∈ pnsRoughStatClusterSet ϑ x r, 1 - lam < ϑ (γ - ζ) r := by
  intro hall
  rcases exists_mem_pnsStatClusterSet_mem_pnsRoughStatClusterSet_not_lt.1 with
    ⟨x, r, ζ, γ, lam, hr, hlam, hζ, hγ, hnot⟩
  exact hnot (hall ℝ (normProbNorm ℝ) TNorm.godel isProbabilisticNorm_normProbNorm_real
    x r hr ζ hζ lam hlam γ hγ)

/-- Under `normProbNorm ℝ`, the union of probabilistic closed balls around statistical cluster
points need not be contained in the rough statistical cluster set: for constant `0`, every
`r > 0`, and every `lam ∈ (0, 1)`, `lam * r / (1 - lam)` belongs to
`pnsClosedBall (normProbNorm ℝ) 0 lam r` yet not to
`pnsRoughStatClusterSet (normProbNorm ℝ) (fun _ _ ↦ 0) r`. -/
theorem not_iUnion_pnsClosedBall_subset_pnsRoughStatClusterSet_normProbNorm :
    ∀ r > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      ¬ (⋃ x₀ ∈ pnsStatClusterSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)),
          pnsClosedBall (normProbNorm ℝ) x₀ lam r) ⊆
        pnsRoughStatClusterSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r := by
  intro r hr lam hlam hsub
  have h0_mem : (0 : ℝ) ∈ pnsStatClusterSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) :=
    ((pnsDoubleTendsto_const isProbabilisticNorm_normProbNorm_real 0)
      |>.pnsStatDoubleTendsto).mem_pnsStatClusterSet
  have hy_pos : 0 < lam * r / (1 - lam) := div_pos (mul_pos hlam.1 hr) (sub_pos.mpr hlam.2)
  have hy_ball : lam * r / (1 - lam) ∈ pnsClosedBall (normProbNorm ℝ) 0 lam r := by
    rw [mem_pnsClosedBall_iff, one_sub_le_normProbNorm_iff hr hlam.2, sub_zero, Real.norm_eq_abs,
      abs_of_pos hy_pos]
  exact not_mem_pnsRoughStatClusterSet_normProbNorm_const_zero_of_ne_zero hy_pos.ne'
    (hsub (Set.mem_biUnion h0_mem hy_ball))

/-- Under `heavisideProbNorm ℝ`, the rough statistical cluster set need not be contained in the
union of probabilistic closed balls around statistical cluster points: for constant `0`, every
`r > 0`, and every `lam ∈ (0, 1)`, `r` belongs to
`pnsRoughStatClusterSet (heavisideProbNorm ℝ) (fun _ _ ↦ 0) r` yet not to the union of closed
balls. -/
theorem not_pnsRoughStatClusterSet_subset_iUnion_pnsClosedBall_heaviside :
    ∀ r > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      ¬ pnsRoughStatClusterSet (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r ⊆
        (⋃ x₀ ∈ pnsStatClusterSet (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)),
          pnsClosedBall (heavisideProbNorm ℝ) x₀ lam r) := by
  intro r hr lam hlam hsub
  have hcl : pnsStatClusterSet (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) = {0} :=
    pnsStatClusterSet_eq_singleton_of_pnsStatDoubleTendsto
      isProbabilisticNorm_heavisideProbNorm_real
      ((pnsDoubleTendsto_const isProbabilisticNorm_heavisideProbNorm_real 0).pnsStatDoubleTendsto)
  have hr_union := hsub (pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet _ _ r
    ((pnsRoughDoubleTendsto_heaviside_const_of_norm_le (0 : ℝ) r
      (by simp [Real.norm_eq_abs, abs_of_pos hr])).pnsRoughStatDoubleTendsto))
  rw [hcl, Set.biUnion_singleton, mem_pnsClosedBall_iff, one_sub_le_heavisideProbNorm_iff hlam,
    sub_zero, Real.norm_eq_abs, abs_of_pos hr] at hr_union
  exact lt_irrefl r hr_union

private noncomputable def lpHalfSingleSeq (_ n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  (1 / 2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) n (1 : ℝ)

private lemma norm_lpHalfSingleSeq (m n : ℕ) : ‖lpHalfSingleSeq m n‖ = 1 / 2 := by
  rw [lpHalfSingleSeq, norm_smul,
    lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) n (1 : ℝ)]
  norm_num

private lemma mem_limSet_lpHalfSingleSeq_of_norm_le {β : lp (fun _ : ℕ ↦ ℝ) 2}
    (hβ : ‖β‖ ≤ 1 / 2) :
    β ∈ pnsRoughStatDoubleLimSet (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) lpHalfSingleSeq 1 := by
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff]
  intro ε hε lam hlam
  refine DoubleSequence.hasDoubleDensity_empty.zero_of_subset fun p hp ↦ ?_
  have hlt : ‖lpHalfSingleSeq p.1 p.2 - β‖ < 1 + ε :=
    (norm_sub_le _ _).trans_lt (by rw [norm_lpHalfSingleSeq]; linarith)
  rw [Set.mem_ofPred_eq, heavisideProbNorm_of_lt hlt] at hp; linarith [hlam.1]

/-- Infinite-dimensional counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` under `heavisideProbNorm`: the
bounded sequence `(m, n) ↦ (1 / 2) • lp.single 2 n 1` has empty `pnsStatClusterSet` while `0`
belongs to its `1`-rough statistical cluster set. -/
theorem exists_empty_pnsStatClusterSet_nonempty_pnsRoughStatClusterSet_lpTwo :
    ∃ x : ℕ → ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      pnsStatClusterSet (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) x = ∅ ∧
      0 ∈ pnsRoughStatClusterSet (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) x 1 := by
  refine ⟨lpHalfSingleSeq, ?_, pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet _ _ 1
    (mem_limSet_lpHalfSingleSeq_of_norm_le (by simp))⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro ξ hξ
  rw [mem_pnsStatClusterSet_iff] at hξ
  have hsum : Summable (fun n : ℕ ↦ ‖ξ n‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp ξ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hev : ∀ᶠ n in Filter.atTop, ‖ξ n‖ ^ (2 : ℝ) < (1 / 16 : ℝ) :=
    hsum.tendsto_atTop_zero (IsOpen.mem_nhds isOpen_Iio (by norm_num))
  rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
  refine hξ (1 / 4) (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩
    ((DoubleSequence.hasDoubleDensity_fst_lt_or_snd_lt_zero N₀).zero_of_subset fun p hp ↦ ?_)
  rw [Set.mem_ofPred_eq] at hp ⊢
  by_contra! hge
  have hlt_norm : ‖lpHalfSingleSeq p.1 p.2 - ξ‖ < 1 / 4 :=
    (one_sub_lt_heavisideProbNorm_iff (lam := 1 / 2) ⟨by norm_num, by norm_num⟩).mp (by linarith)
  have hsq_lt : (ξ p.2) ^ 2 < 1 / 16 := by
    have hrpow := hN₀ p.2 hge.2
    rwa [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hrpow
  have hcoord_abs : |ξ p.2| < 1 / 4 := by
    by_contra! hge_abs
    have hsq_ge : (1 / 16 : ℝ) ≤ (ξ p.2) ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  rw [abs_lt] at hcoord_abs
  have hcoord_le : |(lpHalfSingleSeq p.1 p.2 - ξ) p.2| ≤ ‖lpHalfSingleSeq p.1 p.2 - ξ‖ := by
    simpa [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (lpHalfSingleSeq p.1 p.2 - ξ) p.2
  have hsub_val : (lpHalfSingleSeq p.1 p.2 - ξ) p.2 = 1 / 2 - ξ p.2 := by
    rw [lp.coeFn_sub, Pi.sub_apply, lpHalfSingleSeq, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_self, smul_eq_mul, mul_one]
  rw [hsub_val] at hcoord_le
  linarith [le_abs_self (1 / 2 - ξ p.2)]

/-- Boundary counterexample under `heavisideProbNorm ℝ`: `0` belongs to `pnsStatClusterSet` of the
constant zero sequence, yet for every `r > 0` and every `lam ∈ (0, 1)`, `pnsRoughStatDoubleLimSet`
at radius `r` (which contains `r`) is not contained in
`pnsClosedBall (heavisideProbNorm ℝ) 0 lam r`. -/
theorem not_pnsRoughStatDoubleLimSet_subset_pnsClosedBall_heaviside :
    (0 : ℝ) ∈ pnsStatClusterSet (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) ∧
    ∀ r > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      ¬ pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r ⊆
        pnsClosedBall (heavisideProbNorm ℝ) 0 lam r := by
  refine ⟨((pnsDoubleTendsto_const isProbabilisticNorm_heavisideProbNorm_real 0)
    |>.pnsStatDoubleTendsto).mem_pnsStatClusterSet, fun r hr lam hlam hsub ↦ ?_⟩
  have hr_mem := hsub ((pnsRoughDoubleTendsto_heaviside_const_of_norm_le (0 : ℝ) r
    (by simp [Real.norm_eq_abs, abs_of_pos hr])).pnsRoughStatDoubleTendsto)
  rw [mem_pnsClosedBall_iff, one_sub_le_heavisideProbNorm_iff hlam, sub_zero, Real.norm_eq_abs,
    abs_of_pos hr] at hr_mem
  exact lt_irrefl r hr_mem

/-- Counterexample under `normProbNorm ℝ`: for the constant zero sequence, every `r > 0`, and
every `lam ∈ (0, 1)`, the intersection of closed balls over `pnsStatClusterSet` contains
`lam * r / (1 - lam)` and is not contained in `pnsRoughStatDoubleLimSet`. -/
theorem not_iInter_pnsClosedBall_subset_pnsRoughStatDoubleLimSet_normProbNorm :
    ∀ r > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      ¬ (⋂ x₀ ∈ pnsStatClusterSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)),
          pnsClosedBall (normProbNorm ℝ) x₀ lam r) ⊆
        pnsRoughStatDoubleLimSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r := by
  intro r hr lam hlam hsub
  have hcl := pnsStatClusterSet_eq_singleton_of_pnsStatDoubleTendsto
    isProbabilisticNorm_normProbNorm_real
    ((pnsDoubleTendsto_const isProbabilisticNorm_normProbNorm_real 0).pnsStatDoubleTendsto)
  have hy_pos : 0 < lam * r / (1 - lam) := div_pos (mul_pos hlam.1 hr) (sub_pos.mpr hlam.2)
  have hy_mem : lam * r / (1 - lam) ∈
      ⋂ x₀ ∈ pnsStatClusterSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)),
        pnsClosedBall (normProbNorm ℝ) x₀ lam r := by
    rw [hcl, Set.biInter_singleton, mem_pnsClosedBall_iff, one_sub_le_normProbNorm_iff hr hlam.2,
      sub_zero, Real.norm_eq_abs, abs_of_pos hy_pos]
  exact not_mem_pnsRoughStatClusterSet_normProbNorm_const_zero_of_ne_zero hy_pos.ne'
    (pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet (normProbNorm ℝ) _ r (hsub hy_mem))

/-- Unbounded counterexample under `normProbNorm ℝ`: for `(m, n) ↦ m * n`, `pnsStatClusterSet` is
empty so the intersection of closed balls over `pnsStatClusterSet` is `Set.univ` for every `r > 0`
and `lam ∈ (0, 1)`, whereas `pnsRoughStatDoubleLimSet` is `∅`. -/
theorem not_iInter_pnsClosedBall_subset_pnsRoughStatDoubleLimSet_unbounded :
    ∀ r > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      (⋂ x₀ ∈ pnsStatClusterSet (normProbNorm ℝ) (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)),
          pnsClosedBall (normProbNorm ℝ) x₀ lam r) = Set.univ ∧
      pnsRoughStatDoubleLimSet (normProbNorm ℝ) (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)) r = ∅ ∧
      ¬ (⋂ x₀ ∈ pnsStatClusterSet (normProbNorm ℝ) (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)),
          pnsClosedBall (normProbNorm ℝ) x₀ lam r) ⊆
        pnsRoughStatDoubleLimSet (normProbNorm ℝ) (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)) r := by
  intro r hr lam _
  have hcl0 : pnsStatClusterSet (normProbNorm ℝ) (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)) = ∅ :=
    (pnsRoughStatClusterSet_zero (normProbNorm ℝ) _).symm.trans
      (pnsRoughStatClusterSet_normProbNorm_mul_empty le_rfl)
  have hlim : pnsRoughStatDoubleLimSet (normProbNorm ℝ)
      (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)) r = ∅ :=
    Set.eq_empty_of_subset
      (pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet (normProbNorm ℝ) _ r)
      (pnsRoughStatClusterSet_normProbNorm_mul_empty hr.le)
  have hinter : (⋂ x₀ ∈ pnsStatClusterSet (normProbNorm ℝ) (fun m n : ℕ ↦ (m : ℝ) * (n : ℝ)),
      pnsClosedBall (normProbNorm ℝ) x₀ lam r) = Set.univ := by rw [hcl0, Set.biInter_empty]
  exact ⟨hinter, hlim, fun hsub ↦ by rw [hinter, hlim] at hsub; exact hsub (Set.mem_univ 0)⟩

/-- Under `normProbNorm ℝ`, the constant zero double sequence statistically converges to `0`, yet
for every `r > 0` and every `lam ∈ (0, 1)`, `pnsRoughStatDoubleLimSet` does not equal
`pnsClosedBall (normProbNorm ℝ) 0 lam r`. -/
theorem not_pnsRoughStatDoubleLimSet_eq_pnsClosedBall_normProbNorm :
    PnsStatDoubleTendsto (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) 0 ∧
    ∀ r > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      pnsRoughStatDoubleLimSet (normProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r ≠
        pnsClosedBall (normProbNorm ℝ) 0 lam r := by
  refine ⟨(pnsDoubleTendsto_const isProbabilisticNorm_normProbNorm_real 0).pnsStatDoubleTendsto,
    fun r hr lam hlam heq ↦ ?_⟩
  have hy_pos : 0 < lam * r / (1 - lam) := div_pos (mul_pos hlam.1 hr) (sub_pos.mpr hlam.2)
  have hy_ball : lam * r / (1 - lam) ∈ pnsClosedBall (normProbNorm ℝ) 0 lam r := by
    rw [mem_pnsClosedBall_iff, one_sub_le_normProbNorm_iff hr hlam.2, sub_zero, Real.norm_eq_abs,
      abs_of_pos hy_pos]
  rw [← heq] at hy_ball
  exact not_mem_pnsRoughStatClusterSet_normProbNorm_const_zero_of_ne_zero hy_pos.ne'
    (pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet (normProbNorm ℝ) _ r hy_ball)

/-- Under `heavisideProbNorm ℝ`, the constant zero double sequence statistically converges to `0`,
yet for every `r > 0` and every `lam ∈ (0, 1)`, `pnsRoughStatDoubleLimSet` (which contains `r`)
does not equal `pnsClosedBall (heavisideProbNorm ℝ) 0 lam r`. -/
theorem not_pnsRoughStatDoubleLimSet_eq_pnsClosedBall_heaviside :
    PnsStatDoubleTendsto (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) 0 ∧
    ∀ r > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r ≠
        pnsClosedBall (heavisideProbNorm ℝ) 0 lam r := by
  refine ⟨(pnsDoubleTendsto_const isProbabilisticNorm_heavisideProbNorm_real 0)
      |>.pnsStatDoubleTendsto, fun r hr lam hlam heq ↦ ?_⟩
  have hr_lim : r ∈ pnsRoughStatDoubleLimSet (heavisideProbNorm ℝ) (fun _ _ : ℕ ↦ (0 : ℝ)) r :=
    (pnsRoughDoubleTendsto_heaviside_const_of_norm_le 0 r
      (by simp [Real.norm_eq_abs, abs_of_pos hr])).pnsRoughStatDoubleTendsto
  rw [heq, mem_pnsClosedBall_iff, one_sub_le_heavisideProbNorm_iff hlam, sub_zero,
    Real.norm_eq_abs, abs_of_pos hr] at hr_lim
  exact lt_irrefl r hr_lim

/-! ### Positive Non-Vacuity Witnesses on Non-Degenerate Probabilistic Normed Spaces -/

/-- Non-vacuity witness on two-dimensional `EuclideanSpace ℝ (Fin 2)` equipped with the genuine
product-t-norm probabilistic norm `prodProbNorm2` (which fails the Gödel triangle inequality): the
non-constant sequence `(m, n) ↦ !₂[1 / (m + 1), 1 / (n + 1)]` statistically converges to `0`, is
uniformly statistically bounded, and for every `r ≥ 0` has a nonempty, proper
`pnsRoughStatDoubleLimSet` coinciding with `pnsRoughStatClusterSet`. -/
theorem exists_nondegenerate_pns_joint_witness_euclideanTwo :
    IsProbabilisticNorm prodProbNorm2 TNorm.product ∧
    ¬ IsProbabilisticNorm prodProbNorm2 TNorm.godel ∧
    ∃ x : ℕ → ℕ → EuclideanSpace ℝ (Fin 2),
      x 0 0 ≠ x 1 1 ∧ PnsStatDoubleTendsto prodProbNorm2 x 0 ∧
      IsPnsUniformStatBounded prodProbNorm2 x ∧
      ∀ r ≥ 0, pnsRoughStatDoubleLimSet prodProbNorm2 x r ≠ ∅ ∧
        pnsRoughStatDoubleLimSet prodProbNorm2 x r ≠ Set.univ ∧
        pnsRoughStatClusterSet prodProbNorm2 x r = pnsRoughStatDoubleLimSet prodProbNorm2 x r := by
  let x : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun m n ↦ !₂[1 / ((m : ℝ) + 1), 1 / ((n : ℝ) + 1)]
  have hx_tendsto : PnsDoubleTendsto prodProbNorm2 x 0 := by
    rw [pnsDoubleTendsto_iff]
    intro ε hε lam hlam
    set s : ℝ := lam / 2
    have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨half_pos hlam.1, by dsimp [s]; linarith [hlam.2]⟩
    set δ : ℝ := s * ε / (1 - s)
    have hδ_pos : 0 < δ := div_pos (mul_pos hs.1 hε) (sub_pos.mpr hs.2)
    rcases exists_nat_gt (1 / δ) with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun m n hm hn ↦ ?_⟩
    have hcoord : ∀ k ≥ n₀, 1 - s < normProbNorm ℝ (1 / ((k : ℝ) + 1)) ε := fun k hk ↦ by
      rw [one_sub_lt_normProbNorm_iff hε hs.2, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hk_gt : 1 / δ < (k : ℝ) + 1 := hn₀.trans_le ((Nat.cast_le.mpr hk).trans (by linarith))
      exact (div_lt_iff₀ (by positivity)).mpr
        (by simpa [δ, mul_comm] using (div_lt_iff₀ hδ_pos).mp hk_gt)
    have hprod_eq : prodProbNorm2 (x m n - 0) ε =
        normProbNorm ℝ (1 / ((m : ℝ) + 1)) ε * normProbNorm ℝ (1 / ((n : ℝ) + 1)) ε := by
      simp [x, prodProbNorm2_apply]
    rw [hprod_eq]
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
    have hsq : 1 - lam < (1 - s) * (1 - s) := by dsimp only [s]; nlinarith [sq_pos_of_pos hlam.1]
    exact hsq.trans (mul_lt_mul'' (hcoord m hm) (hcoord n hn) h1s_pos.le h1s_pos.le)
  have hx_stat : PnsStatDoubleTendsto prodProbNorm2 x 0 := hx_tendsto.pnsStatDoubleTendsto
  refine ⟨isProbabilisticNorm_prodProbNorm2_product, not_isProbabilisticNorm_prodProbNorm2_godel,
    x, fun heq ↦ ?_, hx_stat, isPnsUniformStatBounded_iff.mpr ⟨1, one_pos, fun lam hlam ↦ by
      simpa only [sub_zero] using (pnsStatDoubleTendsto_iff.mp hx_stat) 1 one_pos lam hlam⟩,
    fun r hr ↦ ⟨fun hempty ↦ ?_, fun huniv ↦ ?_,
      pnsRoughStatClusterSet_eq_pnsRoughStatDoubleLimSet_of_pnsStatDoubleTendsto
        isProbabilisticNorm_prodProbNorm2_product hr hx_stat⟩⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; norm_num [x] at h0
  · have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ pnsRoughStatDoubleLimSet prodProbNorm2 x r :=
      pnsRoughStatDoubleLimSet_mono_r isProbabilisticNorm_prodProbNorm2_product x hr
        (pnsRoughStatDoubleTendsto_zero_iff.mpr hx_stat)
    rw [hempty] at h0_mem; exact h0_mem
  · let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    have he₀_mem : e₀ ∈ pnsRoughStatDoubleLimSet prodProbNorm2 x r := huniv.symm ▸ Set.mem_univ e₀
    rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff] at he₀_mem
    obtain ⟨hlam, hthresh⟩ :=
      normProbNorm_thresh_div (t := r + 1) (c := 1 / 2) (by linarith) (by norm_num)
    obtain ⟨m, n, hm1, _, hnot⟩ := (he₀_mem 1 one_pos _ hlam).exists_not_mem_ge 1
    refine hnot ?_
    rw [Set.mem_ofPred_eq, prodProbNorm2_apply]
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hm1])
    have hf0_le : normProbNorm ℝ ((x m n - e₀) 0) (r + 1) ≤ 1 - (1 / 2) / (r + 1 + 1 / 2) := by
      rw [normProbNorm_le_one_sub_iff (by linarith) hlam.2, hthresh]
      have hc0 : (x m n - e₀) 0 = 1 / ((m : ℝ) + 1) - 1 := by simp [x, e₀]
      rw [hc0, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    exact (mul_le_of_le_one_right (isProbabilisticNorm_normProbNorm_real.nonneg _ _)
      (isProbabilisticNorm_normProbNorm_real.le_one _ _)).trans hf0_le

/-- Non-vacuity witness on infinite-dimensional `lp (fun _ : ℕ ↦ ℝ) 2` under `heavisideProbNorm`:
the non-constant sequence `(m, n) ↦ (1 / 2) • lp.single 2 n 1` is statistically bounded, admits a
nonempty `1`-rough statistical cluster set, and has a proper non-singleton `1`-rough statistical
double limit set containing both `0` and the nonzero vector `(1 / 2) • lp.single 2 0 1`. -/
theorem exists_nondegenerate_pns_joint_witness_lpTwo :
    ∃ (x : ℕ → ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (β : lp (fun _ : ℕ ↦ ℝ) 2),
      x 0 0 ≠ x 0 1 ∧ β ≠ 0 ∧
      IsPnsStatBounded (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) x ∧
      0 ∈ pnsRoughStatDoubleLimSet (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) x 1 ∧
      β ∈ pnsRoughStatDoubleLimSet (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) x 1 ∧
      pnsRoughStatDoubleLimSet (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) x 1 ≠ Set.univ ∧
      (pnsRoughStatClusterSet (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) x 1).Nonempty := by
  let β : lp (fun _ : ℕ ↦ ℝ) 2 := lpHalfSingleSeq 0 0
  have h0_mem := mem_limSet_lpHalfSingleSeq_of_norm_le (β := 0) (by simp)
  have hβ_mem := mem_limSet_lpHalfSingleSeq_of_norm_le (norm_lpHalfSingleSeq 0 0).le
  refine ⟨lpHalfSingleSeq, β, fun heq ↦ ?_, fun h0 ↦ ?_, ?_, h0_mem, hβ_mem, fun huniv ↦ ?_,
    ⟨0, pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet _ _ 1 h0_mem⟩⟩
  · have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) heq; simp [lpHalfSingleSeq] at h0
  · have hc := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0; simp [β, lpHalfSingleSeq] at hc
  · refine (isPnsUniformStatBounded_iff.mpr ⟨1, one_pos, fun lam hlam ↦ ?_⟩).isPnsStatBounded
    refine DoubleSequence.hasDoubleDensity_empty.zero_of_subset fun p hp ↦ ?_
    have hlt : ‖lpHalfSingleSeq p.1 p.2‖ < 1 := by rw [norm_lpHalfSingleSeq]; norm_num
    rw [Set.mem_ofPred_eq, heavisideProbNorm_of_lt hlt] at hp; linarith [hlam.1]
  · let y : lp (fun _ : ℕ ↦ ℝ) 2 :=
      (2 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) 0 (1 : ℝ)
    have hy_norm : ‖y‖ = 2 := by
      rw [norm_smul, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℝ)]
      norm_num
    have hy_mem : y ∈ pnsRoughStatDoubleLimSet
        (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) lpHalfSingleSeq 1 :=
      huniv.symm ▸ Set.mem_univ y
    have hd := (pnsRoughStatDoubleTendsto_iff.mp (mem_pnsRoughStatDoubleLimSet_iff.mp hy_mem))
      (1 / 4) (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩
    refine not_hasDoubleDensity_zero_of_subset_pos DoubleSequence.hasDoubleDensity_univ zero_lt_one
      (fun p _ ↦ ?_) hd
    have hle : (1 : ℝ) + 1 / 4 ≤ ‖lpHalfSingleSeq p.1 p.2 - y‖ := by
      have hrev := norm_sub_norm_le y (lpHalfSingleSeq p.1 p.2)
      rw [norm_sub_rev, hy_norm, norm_lpHalfSingleSeq] at hrev; linarith
    rw [Set.mem_ofPred_eq, heavisideProbNorm_of_le hle]; norm_num

/-- Non-vacuity witness for dense double subsequences and approximation sufficiency:
`(n ↦ n + 1, n ↦ n + 1)` is a non-identity dense double subsequence, and on
`lp (fun _ : ℕ ↦ ℝ) 2` under `heavisideProbNorm`, the distinct sequence
`(m, n) ↦ (1 / 2) • lp.single 2 n 1` lies strictly within probabilistic radius `1` of the
statistically convergent zero sequence. -/
theorem exists_nondegenerate_dense_subseq_and_approx_witness :
    (∃ j k : ℕ → ℕ, j ≠ id ∧ k ≠ id ∧ DoubleSequence.IsDenseDoubleSubseq j k) ∧
    (∃ x y : ℕ → ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      x ≠ y ∧ PnsStatDoubleTendsto (heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2)) y 0 ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ m n : ℕ,
        1 - lam < heavisideProbNorm (lp (fun _ : ℕ ↦ ℝ) 2) (x m n - y m n) 1) := by
  refine ⟨⟨fun n ↦ n + 1, fun n ↦ n + 1, ?_, ?_, ?_⟩, ⟨lpHalfSingleSeq, fun _ _ ↦ 0, ?_, ?_, ?_⟩⟩
  · intro h; have := congrFun h 0; simp at this
  · intro h; have := congrFun h 0; simp at this
  · rw [DoubleSequence.isDenseDoubleSubseq_iff]
    refine ⟨fun _ _ h ↦ Nat.add_lt_add_right h 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, ?_⟩
    have hset : Set.range (fun n : ℕ ↦ n + 1) ×ˢ Set.range (fun n : ℕ ↦ n + 1) =
        {p : ℕ × ℕ | p.1 < 1 ∨ p.2 < 1}ᶜ := by
      ext ⟨a, b⟩
      simp only [Set.mem_prod, Set.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_lt]
      constructor
      · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩; omega
      · rintro ⟨ha, hb⟩; exact ⟨⟨a - 1, by omega⟩, ⟨b - 1, by omega⟩⟩
    rw [hset]
    simpa only [sub_zero] using (DoubleSequence.hasDoubleDensity_fst_lt_or_snd_lt_zero 1).compl
  · intro h
    have h0 := congrArg (fun f : ℕ → ℕ → lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0 0 0) h
    simp [lpHalfSingleSeq] at h0
  · exact (pnsDoubleTendsto_const
      (instIsProbabilisticNormHeavisideProbNormGodel (lp (fun _ : ℕ ↦ ℝ) 2)) 0)
      |>.pnsStatDoubleTendsto
  · intro lam hlam m n
    have hlt : ‖lpHalfSingleSeq m n - 0‖ < 1 := by
      rw [sub_zero, norm_lpHalfSingleSeq]; norm_num
    rw [heavisideProbNorm_of_lt hlt]; linarith [hlam.1]

end Papers.arxiv_2302_11142
