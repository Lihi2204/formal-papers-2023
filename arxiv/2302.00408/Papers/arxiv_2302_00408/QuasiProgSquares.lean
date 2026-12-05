module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvári, "Covering shrinking
   polynomials by quasi progressions", arXiv:2302.00408, https://arxiv.org/abs/2302.00408, DOI:
   https://doi.org/10.1007/s11139-024-00997-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00408/README.md.
-/

public import Papers.arxiv_2302_00408.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quasi-Progression Covering of Squares (`arXiv:2302.00408`, Section 2)

This module formalizes Section 2 of Norbert Hegyvári, *Covering shrinking polynomials by quasi
progressions* (`arXiv:2302.00408`, `main.tex`), proving the
sublinear upper bound on the step-pair quasi-progression covering cost
`quasiProgSquareCoverCost N` for all $N \ge 2$:
$$G(\mathcal{Q}_N) < \frac{\sqrt[4]{3}}{2}\cdot \frac{2^{3/4}}{2^{3/4} - 1} \cdot N^{3/4}\log_2 N.$$

## Main declarations

- `exists_isStepPairQuasiProg_cover_squares_Icc`: constructive bridging lemma building a
  `CP-{D, D + 1}` step-pair quasi-progression $X \subseteq [A, B] \subseteq [1, N]$ covering all
  squares in $\mathcal{Q}_N \cap [A, B]$ of cardinality at most $1 + \lfloor (B - A) / D \rfloor$,
  whenever every consecutive pair of squares $m^2, (m + 1)^2 \in [A, B]$ satisfies
  $D^2 \le 2m + 1$.
- `quasiProgSquareCoverCost_lt`: the main upper bound on `quasiProgSquareCoverCost N`
  for all $N \ge 2$, proved across three regimes ($2 \le N \le 2^{20}$, $2^{20} < N < 2^{24}$, and
  $2^{24} \le N$).
- `quasiProgSquareCoverCost_two`, `quasiProgSquareCoverCost_four`,
  `quasiProgSquareCoverCost_two_lt`, `quasiProgSquareCoverCost_four_lt`: concrete
  non-vacuity evaluations ($G(\mathcal{Q}_2) = 1$, $G(\mathcal{Q}_4) = 2$) and strict inequality
  checks at $N = 2$ and $N = 4$.

## Source correspondence

- `main.tex` Section 2 (lines 185–212):
  `exists_isStepPairQuasiProg_cover_squares_Icc` and `quasiProgSquareCoverCost_lt` (taking
  $N \ge 2$ so $\log_2 N > 0$; at $N = 1$, $\log_2 1 = 0$ whereas `quasiProgSquareCoverCost 1 = 1`).

## Formalization Notes

- The dyadic proof in `main.tex` (lines 189–212) sets $T = \lfloor \log_2 N \rfloor$ and
  $I_i = [N / 2^i, N / 2^{i - 1}]$ with $D_i = \lfloor \sqrt{n_1} \rfloor$, omits the $+1$
  endpoint term in $|X_i| \le 1 + (N / 2^i) / D_i$, places $\sqrt[4]{3}/2$ in front of
  $\sum_{i=1}^T (N/2^i)^{3/4}$ on line 209, requires $N / 2^i$ large enough for
  $\sqrt[4]{N / 2^i} - 1 > \sqrt[4]{N / (3 \cdot 2^{i - 1})}$ and for at least two squares to
  lie in $I_i$, and omits $1^2 = 1$ when $N / 2^T > 1$. Our proof keeps the exact statement for all
  $N \ge 2$ by combining `quasiProgSquareCoverCost_le_self` on $2 \le N \le 2^{20}$ with a
  truncated dyadic decomposition ($1 \le i \le \lfloor \log_2 N \rfloor - 6$) plus a single
  step-$1$ tail interval covering $[1, \lceil N / 2^{T_0} \rceil - 1]$ for $N > 2^{20}$.
-/

@[expose] public section

namespace Papers.arxiv_2302_00408


/-! ### Constructive Step-Pair Bridging Lemma -/

private def scanAdd (start : ℕ) : List ℕ → List ℕ
  | [] => [start]
  | g :: gs => start :: scanAdd (start + g) gs

private lemma scanAdd_head_mem (start : ℕ) : ∀ gs : List ℕ, start ∈ scanAdd start gs
  | [] => by simp [scanAdd]
  | _ :: _ => by simp [scanAdd]

private lemma mem_scanAdd_bounds {x : ℕ} :
    ∀ {start : ℕ} {gs : List ℕ}, x ∈ scanAdd start gs → start ≤ x ∧ x ≤ start + gs.sum
  | _, [], hx => by
    simp only [scanAdd, List.mem_singleton] at hx
    omega
  | start, g :: gs, hx => by
    simp only [scanAdd, List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | hx'
    · omega
    · have ih := mem_scanAdd_bounds hx'
      omega

private lemma sortedLT_scanAdd :
    ∀ (start : ℕ) (gs : List ℕ), (∀ g ∈ gs, 1 ≤ g) → (scanAdd start gs).SortedLT
  | start, [], _ => by
    simp [scanAdd, List.sortedLT_iff_pairwise]
  | start, g :: gs, hgs => by
    have hg1 : 1 ≤ g := hgs g (by simp)
    have ih := sortedLT_scanAdd (start + g) gs (fun u hu ↦ hgs u (by simp [hu]))
    rw [scanAdd, List.sortedLT_cons]
    refine ⟨fun y hy ↦ ?_, ih⟩
    have hyb := (mem_scanAdd_bounds hy).1
    omega

private lemma zipWith_sub_scanAdd :
    ∀ (start : ℕ) (gs : List ℕ),
      List.zipWith (fun a b ↦ b - a) (scanAdd start gs) (scanAdd start gs).tail = gs
  | _, [] => rfl
  | start, g :: [] => by simp [scanAdd]
  | start, g :: g' :: gs => by
    have ih := zipWith_sub_scanAdd (start + g) (g' :: gs)
    change List.zipWith (fun a b ↦ b - a)
      (start :: (start + g) :: scanAdd (start + g + g') gs)
      ((start + g) :: scanAdd (start + g + g') gs) = g :: g' :: gs
    rw [List.zipWith_cons_cons, Nat.add_sub_cancel_left]
    exact congrArg (g :: ·) ih

private lemma mem_scanAdd_of_prefix {x : ℕ} :
    ∀ {start : ℕ} {g₁ g₂ : List ℕ}, x ∈ scanAdd start g₁ → x ∈ scanAdd start (g₁ ++ g₂)
  | start, [], g₂, hx => by
    simp only [scanAdd, List.mem_singleton] at hx
    rcases hx with rfl
    exact scanAdd_head_mem _ g₂
  | start, _ :: _, g₂, hx => by
    simp only [scanAdd, List.mem_cons, List.cons_append] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (mem_scanAdd_of_prefix hx')

private lemma add_sum_mem_scanAdd :
    ∀ (start : ℕ) (gs : List ℕ), start + gs.sum ∈ scanAdd start gs
  | start, [] => by simp [scanAdd]
  | start, g :: gs => by
    simp only [scanAdd, List.sum_cons, List.mem_cons]
    right
    simpa [Nat.add_assoc] using add_sum_mem_scanAdd (start + g) gs

private def blockGaps (m D : ℕ) : List ℕ :=
  List.replicate ((2 * m + 1) % D) (D + 1) ++
    List.replicate ((2 * m + 1) / D - (2 * m + 1) % D) D

private lemma mem_blockGaps {m D g : ℕ} (hg : g ∈ blockGaps m D) : g = D ∨ g = D + 1 := by
  simp only [blockGaps, List.mem_append, List.mem_replicate] at hg
  rcases hg with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma sum_blockGaps {m D : ℕ} (hD1 : 1 ≤ D) (hDsq : D * D ≤ 2 * m + 1) :
    (blockGaps m D).sum = (m + 1) ^ 2 - m ^ 2 := by
  let d := 2 * m + 1
  have hr : d % D < D := Nat.mod_lt d hD1
  have hq : D ≤ d / D := (Nat.le_div_iff_mul_le hD1).mpr hDsq
  have hsum : (blockGaps m D).sum = (d % D) * (D + 1) + (d / D - d % D) * D := by
    simp [blockGaps, d, List.sum_append, List.sum_replicate, smul_eq_mul]
  have hdiv : D * (d / D) + d % D = d := Nat.div_add_mod d D
  have hsub : (m + 1) ^ 2 - m ^ 2 = d := by
    dsimp [d]
    have hsq : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
    omega
  rw [hsum, hsub]
  have hle : d % D ≤ d / D := hr.le.trans hq
  calc
    d % D * (D + 1) + (d / D - d % D) * D
      = (d % D + (d / D - d % D)) * D + d % D := by ring
    _ = d / D * D + d % D := by rw [Nat.add_sub_of_le hle]
    _ = D * (d / D) + d % D := by ring
    _ = d := hdiv

private def allGaps (m₀ D : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => allGaps m₀ D k ++ blockGaps (m₀ + k) D

private lemma mem_allGaps {m₀ D : ℕ} :
    ∀ {k g : ℕ}, g ∈ allGaps m₀ D k → g = D ∨ g = D + 1
  | 0, _, hg => by simp [allGaps] at hg
  | _ + 1, _, hg => by
    simp only [allGaps, List.mem_append] at hg
    rcases hg with hg1 | hg2
    · exact mem_allGaps hg1
    · exact mem_blockGaps hg2

private lemma sum_allGaps (m₀ D : ℕ) (hD1 : 1 ≤ D) :
    ∀ k : ℕ, (∀ j < k, D * D ≤ 2 * (m₀ + j) + 1) →
      m₀ ^ 2 + (allGaps m₀ D k).sum = (m₀ + k) ^ 2
  | 0, _ => by simp [allGaps]
  | k + 1, hstep => by
    have ih := sum_allGaps m₀ D hD1 k (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    have hblk := sum_blockGaps hD1 (hstep k (Nat.lt_succ_self k))
    have hle : (m₀ + k) ^ 2 ≤ (m₀ + k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    simp only [allGaps, List.sum_append]
    rw [← Nat.add_assoc, ih, hblk, Nat.add_sub_of_le hle, Nat.add_assoc]

private lemma sq_mem_scanAdd_allGaps (m₀ D : ℕ) (hD1 : 1 ≤ D) :
    ∀ k j : ℕ, j ≤ k → (∀ i < k, D * D ≤ 2 * (m₀ + i) + 1) →
      (m₀ + j) ^ 2 ∈ scanAdd (m₀ ^ 2) (allGaps m₀ D k)
  | 0, j, hj, _ => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [allGaps, scanAdd]
  | k + 1, j, hj, hstep => by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · rw [← sum_allGaps m₀ D hD1 (k + 1) hstep]
      exact add_sum_mem_scanAdd (m₀ ^ 2) (allGaps m₀ D (k + 1))
    · have ih := sq_mem_scanAdd_allGaps m₀ D hD1 k j (Nat.lt_succ_iff.mp hlt)
        (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
      simp only [allGaps]
      exact mem_scanAdd_of_prefix ih

/-- Given an interval $[A, B] \subseteq [1, N]$ and step $D \ge 1$ such that every pair of
consecutive squares $m^2, (m + 1)^2 \in [A, B]$ satisfies $D^2 \le 2m + 1$, there exists a
`CP-{D, D + 1}` step-pair quasi-progression $X \subseteq [A, B]$ (hence $X \subseteq [1, N]$)
covering $\mathcal{Q}_N \cap [A, B]$ with $|X| \le 1 + \lfloor (B - A) / D \rfloor$. -/
theorem exists_isStepPairQuasiProg_cover_squares_Icc {N A B D : ℕ}
    (hA1 : 1 ≤ A) (hAB : A ≤ B) (hBN : B ≤ N) (hD1 : 1 ≤ D)
    (hstep : ∀ m : ℕ, A ≤ m ^ 2 → (m + 1) ^ 2 ≤ B → D * D ≤ 2 * m + 1) :
    ∃ X : Finset ℕ, X ⊆ Finset.Icc A B ∧ X ⊆ Finset.Icc 1 N ∧
      IsStepPairQuasiProg D X ∧
      (∀ q ∈ squaresUpTo N, A ≤ q → q ≤ B → q ∈ X) ∧
      X.card ≤ 1 + (B - A) / D := by
  let S : Finset ℕ := (Finset.Icc 1 B.sqrt).filter (fun m ↦ A ≤ m ^ 2)
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨{A}, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩),
      Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hA1, hAB.trans hBN⟩),
      isStepPairQuasiProg_singleton D A, ?_, by simp⟩
    intro q hq hAq hqB
    obtain ⟨m, hm1, _, rfl⟩ := mem_squaresUpTo.mp hq
    have hmB : m ≤ B.sqrt := Nat.le_sqrt'.mpr (by simpa [sq] using hqB)
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmB⟩, hAq⟩
    rw [hS_empty] at hmS
    simp at hmS
  · let m₀ := S.min' hS_ne
    let m₁ := S.max' hS_ne
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hS_ne
    have hm₁_mem : m₁ ∈ S := Finset.max'_mem S hS_ne
    have hm₀_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₀_mem).1
    have hm₁_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁_mem).1
    have hm₀_sq : A ≤ m₀ ^ 2 := (Finset.mem_filter.mp hm₀_mem).2
    have hm₁_sq : m₁ ^ 2 ≤ B := by simpa [sq] using Nat.le_sqrt'.mp hm₁_icc.2
    have hm₀_le_m₁ : m₀ ≤ m₁ := Finset.min'_le S m₁ hm₁_mem
    let k := m₁ - m₀
    have hk_eq : m₀ + k = m₁ := Nat.add_sub_of_le hm₀_le_m₁
    have hstep_k : ∀ i < k, D * D ≤ 2 * (m₀ + i) + 1 := by
      intro i hi
      have hiA : A ≤ (m₀ + i) ^ 2 := hm₀_sq.trans (Nat.pow_le_pow_left (by omega) 2)
      have hiB : (m₀ + i + 1) ^ 2 ≤ B :=
        (Nat.pow_le_pow_left (by omega : m₀ + i + 1 ≤ m₁) 2).trans hm₁_sq
      exact hstep (m₀ + i) hiA hiB
    let gs := allGaps m₀ D k
    let l := scanAdd (m₀ ^ 2) gs
    let X := l.toFinset
    have hgs_ge : ∀ g ∈ gs, 1 ≤ g := fun g hg ↦ by
      rcases mem_allGaps hg with rfl | rfl <;> omega
    have hl_sorted : l.SortedLT := sortedLT_scanAdd (m₀ ^ 2) gs hgs_ge
    have hsum_eq : m₀ ^ 2 + gs.sum = m₁ ^ 2 := by
      simpa [gs, hk_eq] using sum_allGaps m₀ D hD1 k hstep_k
    have hX_sub_AB : X ⊆ Finset.Icc A B := by
      intro x hx
      have hxb := mem_scanAdd_bounds (List.mem_toFinset.mp hx)
      rw [hsum_eq] at hxb
      exact Finset.mem_Icc.mpr ⟨hm₀_sq.trans hxb.1, hxb.2.trans hm₁_sq⟩
    have hX_sub_1N : X ⊆ Finset.Icc 1 N := fun x hx ↦
      let hxAB := Finset.mem_Icc.mp (hX_sub_AB hx)
      Finset.mem_Icc.mpr ⟨hA1.trans hxAB.1, hxAB.2.trans hBN⟩
    have hX_ne : X.Nonempty :=
      ⟨m₀ ^ 2, List.mem_toFinset.mpr (scanAdd_head_mem (m₀ ^ 2) gs)⟩
    have hgaps_eq : consecutiveGaps X = gs := by
      rw [consecutiveGaps_toFinset_of_sorted hl_sorted]
      exact zipWith_sub_scanAdd (m₀ ^ 2) gs
    have hX_qp : IsStepPairQuasiProg D X := by
      rw [isStepPairQuasiProg_iff]
      exact ⟨hX_ne, fun g hg ↦ mem_allGaps (hgaps_eq ▸ hg)⟩
    have hX_cov : ∀ q ∈ squaresUpTo N, A ≤ q → q ≤ B → q ∈ X := by
      intro q hq hAq hqB
      obtain ⟨m, hm1, _, rfl⟩ := mem_squaresUpTo.mp hq
      have hmB : m ≤ B.sqrt := Nat.le_sqrt'.mpr (by simpa [sq] using hqB)
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmB⟩, hAq⟩
      have hm_ge : m₀ ≤ m := Finset.min'_le S m hmS
      have hm_le : m ≤ m₁ := Finset.le_max' S m hmS
      have hm_eq : m₀ + (m - m₀) = m := Nat.add_sub_of_le hm_ge
      rw [← hm_eq]
      exact List.mem_toFinset.mpr
        (sq_mem_scanAdd_allGaps m₀ D hD1 k (m - m₀) (by omega) hstep_k)
    have hX_card : X.card ≤ 1 + (B - A) / D := by
      have hD_gaps : ∀ g ∈ consecutiveGaps X, D ≤ g := fun g hg ↦ by
        rcases mem_allGaps (hgaps_eq ▸ hg) with rfl | rfl <;> omega
      have hmul := card_sub_one_mul_le_max'_sub_min' hX_ne hD_gaps
      have hmin : A ≤ X.min' hX_ne :=
        (Finset.mem_Icc.mp (hX_sub_AB (Finset.min'_mem X hX_ne))).1
      have hmax : X.max' hX_ne ≤ B :=
        (Finset.mem_Icc.mp (hX_sub_AB (Finset.max'_mem X hX_ne))).2
      have hle_div : X.card - 1 ≤ (B - A) / D :=
        (Nat.le_div_iff_mul_le hD1).mpr (hmul.trans (by omega))
      omega
    exact ⟨X, hX_sub_AB, hX_sub_1N, hX_qp, hX_cov, hX_card⟩

/-! ### Rational Bounds and Small-`N` Regime ($2 \le N \le 2^{20}$) -/

private lemma rpow_four_one_quarter {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 4) ^ (1 / 4 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have h1 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
  rw [h1, Real.rpow_one]

private lemma rpow_one_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have h1 : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
  rw [h1, Real.rpow_one]

private lemma two_pow_mul_four_rpow (k : ℕ) :
    ((2 ^ (4 * k) : ℕ) : ℝ) ^ (3 / 4 : ℝ) = ((2 ^ (3 * k) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hexp : ((4 * k : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 * k : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_natCast]
  norm_cast

private lemma rpow_three_quarter_pow_four : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 8 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma rpow_three_quarter_gt : (16817 / 10000 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
  rw [rpow_three_quarter_pow_four]
  norm_num

private lemma rpow_three_quarter_lt : (2 : ℝ) ^ (3 / 4 : ℝ) < (16818 / 10000 : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
  rw [rpow_three_quarter_pow_four]
  norm_num

private lemma three_rpow_one_quarter_gt : (1316 / 1000 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ) := by
  refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
  rw [rpow_one_quarter_pow_four (by norm_num)]
  norm_num

private lemma qpConst_gt :
    (162309 / 100000 : ℝ) <
      ((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1)) := by
  have hx_gt := rpow_three_quarter_gt
  have hx_lt := rpow_three_quarter_lt
  have h3 := three_rpow_one_quarter_gt
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) - 1 := by linarith
  have hfrac : (16818 / 6818 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) := by
    rw [lt_div_iff₀ hsub_pos]
    nlinarith
  have hleft : (658 / 1000 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ) / 2 := by linarith
  nlinarith

private lemma div_le_logb_two {a m k : ℕ} (hk : 1 ≤ k) (ha : 1 ≤ a) (hpow : 2 ^ m ≤ a ^ k) :
    (m : ℝ) / (k : ℝ) ≤ Real.logb 2 (a : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hreal : (2 : ℝ) ^ m ≤ (a : ℝ) ^ k := by exact_mod_cast hpow
  have hlog : (m : ℝ) ≤ (k : ℝ) * Real.logb 2 (a : ℝ) := by
    calc
      (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ (m : ℝ)) :=
        (Real.logb_rpow (by norm_num) (by norm_num)).symm
      _ = Real.logb 2 ((2 : ℝ) ^ m) := by rw [Real.rpow_natCast]
      _ ≤ Real.logb 2 ((a : ℝ) ^ k) :=
        (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr hreal
      _ = (k : ℝ) * Real.logb 2 (a : ℝ) := Real.logb_pow 2 (a : ℝ) k
  exact (div_le_iff₀ hk_pos).mpr (by linarith)

private lemma regime_one_int {N a b m k : ℕ} {qb : ℝ}
    (ha : a ≤ N) (hb : N ≤ b) (ha2 : 2 ≤ a) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hpow : 2 ^ m ≤ a ^ k) (hqb0 : 0 ≤ qb) (hqb : (b : ℝ) ≤ qb ^ 4)
    (hcmp : qb ≤ (162309 / 100000 : ℝ) * ((m : ℝ) / (k : ℝ))) :
    (N : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hN14 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ qb := by
    calc
      (N : ℝ) ^ (1 / 4 : ℝ) ≤ (b : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hN_pos.le (by exact_mod_cast hb) (by norm_num)
      _ ≤ (qb ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hqb (by norm_num)
      _ = qb := rpow_four_one_quarter hqb0
  have hqlog : (m : ℝ) / (k : ℝ) ≤ Real.logb 2 (a : ℝ) := div_le_logb_two hk (by omega) hpow
  have hlogN : (m : ℝ) / (k : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    hqlog.trans ((Real.logb_le_logb (by norm_num) ha_pos hN_pos).mpr (by exact_mod_cast ha))
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hqlog0 : (0 : ℝ) < (m : ℝ) / (k : ℝ) := _root_.div_pos hm0 hk0
  have hlog_pos : 0 < Real.logb 2 (N : ℝ) := hqlog0.trans_le hlogN
  have hC := qpConst_gt
  have hlt14 : (N : ℝ) ^ (1 / 4 : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) * Real.logb 2 (N : ℝ) := by
    have h1 : (162309 / 100000 : ℝ) * ((m : ℝ) / (k : ℝ)) ≤
        (162309 / 100000 : ℝ) * Real.logb 2 (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlogN (by norm_num)
    have h2 : (162309 / 100000 : ℝ) * Real.logb 2 (N : ℝ) <
        (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) * Real.logb 2 (N : ℝ) :=
      mul_lt_mul_of_pos_right hC hlog_pos
    linarith
  have hN_eq : (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  have hN34_pos : 0 < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
  calc
    (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := hN_eq
    _ < ((((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
          Real.logb 2 (N : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) :=
      mul_lt_mul_of_pos_right hlt14 hN34_pos
    _ = (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
          (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by ring

private lemma regime_one_lt {N : ℕ} (hN2 : 2 ≤ N) (hN_le : N ≤ 2 ^ 20) :
    (quasiProgSquareCoverCost N : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
  have hcost : (quasiProgSquareCoverCost N : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast quasiProgSquareCoverCost_le_self N
  refine hcost.trans_lt ?_
  rcases (show N ≤ 3 ∨ (4 ≤ N ∧ N ≤ 15) ∨ (16 ≤ N ∧ N ≤ 255) ∨ (256 ≤ N ∧ N ≤ 4095) ∨
      (4096 ≤ N ∧ N ≤ 65535) ∨ (65536 ≤ N ∧ N ≤ 262143) ∨ (262144 ≤ N ∧ N ≤ 524287) ∨
      (524288 ≤ N ∧ N ≤ 750000) ∨ (750000 ≤ N ∧ N ≤ 920000) ∨
      (920000 ≤ N ∧ N ≤ 2 ^ 20) by norm_num at hN_le; omega) with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact regime_one_int (a := 2) (b := 3) (m := 1) (k := 1) (qb := 132 / 100)
      hN2 h (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 4) (b := 15) (m := 2) (k := 1) (qb := 2)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 16) (b := 255) (m := 4) (k := 1) (qb := 4)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 256) (b := 4095) (m := 8) (k := 1) (qb := 8)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 4096) (b := 65535) (m := 12) (k := 1) (qb := 16)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 65536) (b := 262143) (m := 16) (k := 1) (qb := 23)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 262144) (b := 524287) (m := 18) (k := 1) (qb := 27)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 524288) (b := 750000) (m := 19) (k := 1) (qb := 30)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 750000) (b := 920000) (m := 39) (k := 2) (qb := 31)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact regime_one_int (a := 920000) (b := 2 ^ 20) (m := 79) (k := 4) (qb := 32)
      h1 h2 (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-! ### Dyadic Cover Construction for $N > 2^{20}$ -/

private lemma mul_pow_le_of_le_log {N k : ℕ} (hk : k + 6 ≤ Nat.log 2 N) (hN : N ≠ 0) :
    64 * 2 ^ k ≤ N := by
  calc
    64 * 2 ^ k = 2 ^ 6 * 2 ^ k := by norm_num
    _ = 2 ^ (k + 6) := by rw [Nat.pow_add]; ring
    _ ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) hk
    _ ≤ N := Nat.pow_log_le_self 2 hN

private lemma dyadic_ceil_le_succ (N k : ℕ) : (N + 2 ^ k - 1) / 2 ^ k ≤ N / 2 ^ k + 1 := by
  have h2pos : 0 < 2 ^ k := by positivity
  have hdiv : N = 2 ^ k * (N / 2 ^ k) + N % 2 ^ k := (Nat.div_add_mod N (2 ^ k)).symm
  have hmod : N % 2 ^ k < 2 ^ k := Nat.mod_lt N h2pos
  have hlt : N + 2 ^ k - 1 < 2 ^ k * (N / 2 ^ k + 2) := by
    have hmul : 2 ^ k * (N / 2 ^ k + 2) = 2 ^ k * (N / 2 ^ k) + 2 ^ k + 2 ^ k := by ring
    omega
  have hdiv_lt : (N + 2 ^ k - 1) / 2 ^ k < N / 2 ^ k + 2 :=
    Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)
  omega

private lemma le_dyadic_ceil_mul (N k : ℕ) : N ≤ ((N + 2 ^ k - 1) / 2 ^ k) * 2 ^ k := by
  have h2pos : 0 < 2 ^ k := by positivity
  have hdiv : N = (N / 2 ^ k) * 2 ^ k + N % 2 ^ k := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod N (2 ^ k)).symm
  rcases Nat.eq_zero_or_pos (N % 2 ^ k) with hmod | hmod
  · have hle : N / 2 ^ k ≤ (N + 2 ^ k - 1) / 2 ^ k :=
      Nat.div_le_div_right (by omega)
    calc
      N = (N / 2 ^ k) * 2 ^ k := by omega
      _ ≤ ((N + 2 ^ k - 1) / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hle
  · have hle : N / 2 ^ k + 1 ≤ (N + 2 ^ k - 1) / 2 ^ k := by
      refine (Nat.le_div_iff_mul_le h2pos).mpr ?_
      have : (N / 2 ^ k + 1) * 2 ^ k = (N / 2 ^ k) * 2 ^ k + 2 ^ k := by ring
      omega
    have hmod_lt : N % 2 ^ k < 2 ^ k := Nat.mod_lt N h2pos
    exact Nat.le_of_lt <| calc
      N < (N / 2 ^ k + 1) * 2 ^ k := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ ((N + 2 ^ k - 1) / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hle

private lemma dyadic_interval_bounds {N T₀ k : ℕ} (hN : N ≠ 0)
    (hT₀ : T₀ + 6 ≤ Nat.log 2 N) (hk1 : 1 ≤ k) (hk : k ≤ T₀) :
    64 ≤ (N + 2 ^ k - 1) / 2 ^ k ∧
      (N + 2 ^ k - 1) / 2 ^ k ≤ N / 2 ^ (k - 1) ∧
      N / 2 ^ (k - 1) ≤ N ∧
      2 ≤ ⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ ∧
      (∀ m : ℕ, (N + 2 ^ k - 1) / 2 ^ k ≤ m ^ 2 → (m + 1) ^ 2 ≤ N / 2 ^ (k - 1) →
        ⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ *
          ⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ ≤ 2 * m + 1) := by
  let A := (N + 2 ^ k - 1) / 2 ^ k
  let B := N / 2 ^ (k - 1)
  let D := ⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊
  have hpow_le : 64 * 2 ^ k ≤ N := mul_pow_le_of_le_log (by omega) hN
  have hdiv64 : 64 ≤ N / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr hpow_le
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have hA_ge : 64 ≤ A := hdiv64.trans (Nat.div_le_div_right (by omega))
  have hB_ge : 2 * (N / 2 ^ k) ≤ B := by
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => rw [pow_add, pow_one, Nat.add_sub_cancel]; ring
    calc
      2 * (N / 2 ^ k) * 2 ^ (k - 1) = (N / 2 ^ k) * 2 ^ k := by rw [h2]; ring
      _ ≤ N := Nat.div_mul_le_self N (2 ^ k)
  have hAB : A ≤ B := by
    have hA_le := dyadic_ceil_le_succ N k
    omega
  have hBN : B ≤ N := Nat.div_le_self N (2 ^ (k - 1))
  have hA_real : (N : ℝ) / (2 : ℝ) ^ k ≤ (A : ℝ) := by
    have hmul : (N : ℝ) ≤ (A : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast le_dyadic_ceil_mul N k
    exact (div_le_iff₀ (by positivity)).mpr hmul
  have hD_ge : 2 ≤ D := by
    refine Nat.le_floor ?_
    have hmul : (16 : ℝ) * (2 : ℝ) ^ k ≤ (N : ℝ) := by
      exact_mod_cast (by omega : 16 * 2 ^ k ≤ N)
    have h16 : (16 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ k := (le_div_iff₀ (by positivity)).mpr hmul
    have hrpow : (2 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, rpow_four_one_quarter (by norm_num)]
    exact hrpow.trans (Real.rpow_le_rpow (by norm_num) h16 (by norm_num))
  refine ⟨hA_ge, hAB, hBN, hD_ge, fun m hmA _ ↦ ?_⟩
  have hx_nonneg : 0 ≤ (N : ℝ) / (2 : ℝ) ^ k := by positivity
  have hD_real : (D : ℝ) ≤ (A : ℝ) ^ (1 / 4 : ℝ) :=
    (Nat.floor_le (Real.rpow_nonneg hx_nonneg _)).trans
      (Real.rpow_le_rpow hx_nonneg hA_real (by norm_num))
  have hD4_real : ((D ^ 4 : ℕ) : ℝ) ≤ (A : ℝ) := by
    have hpow4 : (D : ℝ) ^ 4 ≤ ((A : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hD_real 4
    rw [rpow_one_quarter_pow_four (Nat.cast_nonneg _)] at hpow4
    exact_mod_cast hpow4
  have hD4 : D ^ 4 ≤ A := by exact_mod_cast hD4_real
  have hsq2 : (D * D) ^ 2 ≤ m ^ 2 := by
    calc
      (D * D) ^ 2 = D ^ 4 := by ring
      _ ≤ A := hD4
      _ ≤ m ^ 2 := hmA
  have hsq : D * D ≤ m := by
    by_contra hlt
    have hlt1 : m + 1 ≤ D * D := Nat.lt_of_not_ge hlt
    nlinarith
  exact hsq.trans (by omega)

private lemma dyadic_q_mem_interval {N T₀ q : ℕ} (hT₀ : 1 ≤ T₀)
    (hAT : (N + 2 ^ T₀ - 1) / 2 ^ T₀ ≤ q) (hqN : q ≤ N) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ T₀ ∧ (N + 2 ^ k - 1) / 2 ^ k ≤ q ∧ q ≤ N / 2 ^ (k - 1) := by
  by_contra hnone
  push Not at hnone
  have hlt_A : ∀ t : ℕ, 1 ≤ t → t ≤ T₀ → q < (N + 2 ^ t - 1) / 2 ^ t := by
    intro t ht1 htT
    induction t, ht1 using Nat.le_induction with
    | base =>
      have hB1 : q ≤ N / 2 ^ (1 - 1) := by simpa using hqN
      by_contra hge
      exact absurd hB1 (Nat.not_le_of_gt (hnone 1 le_rfl hT₀ (Nat.le_of_not_lt hge)))
    | succ t' ht1' ih =>
      have hq_lt : q < (N + 2 ^ t' - 1) / 2 ^ t' := ih (by omega)
      have hA_le : (N + 2 ^ t' - 1) / 2 ^ t' ≤ N / 2 ^ t' + 1 := dyadic_ceil_le_succ N t'
      have hq_leB : q ≤ N / 2 ^ ((t' + 1) - 1) := by simpa using (by omega : q ≤ N / 2 ^ t')
      by_contra hge
      exact absurd hq_leB (Nat.not_le_of_gt (hnone (t' + 1) (by omega) htT (Nat.le_of_not_lt hge)))
  have := hlt_A T₀ hT₀ le_rfl
  omega

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) := by
  have h : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hkn⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨a, han, rfl⟩
      omega
  rw [h, Finset.sum_image (fun a _ b _ hab ↦ by omega)]

private lemma dyadic_cover_cost_bound {N : ℕ} (hN : 2 ^ 20 < N) :
    (quasiProgSquareCoverCost N : ℝ) ≤
      (((Nat.log 2 N - 6) + 1 : ℕ) : ℝ) *
        (128 + ((Nat.log 2 N - 6 : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc 1 (Nat.log 2 N - 6),
            ((N : ℝ) / (2 : ℝ) ^ k) /
              ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ)) := by
  let T₀ := Nat.log 2 N - 6
  have hN0 : N ≠ 0 := by omega
  have hlog20 : 20 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  have hT₀_ge : 14 ≤ T₀ := by omega
  let A : ℕ → ℕ := fun k ↦ (N + 2 ^ k - 1) / 2 ^ k
  let B : ℕ → ℕ := fun k ↦ N / 2 ^ (k - 1)
  let Dstep : ℕ → ℕ := fun k ↦ ⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊
  have hbnd : ∀ i : Fin T₀,
      64 ≤ A (i.1 + 1) ∧ A (i.1 + 1) ≤ B (i.1 + 1) ∧ B (i.1 + 1) ≤ N ∧ 2 ≤ Dstep (i.1 + 1) ∧
        (∀ m, A (i.1 + 1) ≤ m ^ 2 → (m + 1) ^ 2 ≤ B (i.1 + 1) →
          Dstep (i.1 + 1) * Dstep (i.1 + 1) ≤ 2 * m + 1) := fun i ↦
    dyadic_interval_bounds hN0 (by omega) (by omega) i.isLt
  have hbridge : ∀ i : Fin T₀,
      ∃ X : Finset ℕ, X ⊆ Finset.Icc (A (i.1 + 1)) (B (i.1 + 1)) ∧ X ⊆ Finset.Icc 1 N ∧
        IsStepPairQuasiProg (Dstep (i.1 + 1)) X ∧
        (∀ q ∈ squaresUpTo N, A (i.1 + 1) ≤ q → q ≤ B (i.1 + 1) → q ∈ X) ∧
        X.card ≤ 1 + (B (i.1 + 1) - A (i.1 + 1)) / Dstep (i.1 + 1) := fun i ↦
    exists_isStepPairQuasiProg_cover_squares_Icc (by have := (hbnd i).1; omega)
      (hbnd i).2.1 (hbnd i).2.2.1 (by have := (hbnd i).2.2.2.1; omega) (hbnd i).2.2.2.2
  choose Xm hXm using hbridge
  have hbndT := dyadic_interval_bounds hN0 (by omega) (by omega : 1 ≤ T₀) le_rfl
  change 64 ≤ A T₀ ∧ A T₀ ≤ B T₀ ∧ B T₀ ≤ N ∧ 2 ≤ Dstep T₀ ∧ _ at hbndT
  have hAT₀_le : A T₀ ≤ 128 := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hlog_eq : (Nat.log 2 N).succ = T₀ + 7 := by omega
    rw [hlog_eq, Nat.pow_add] at hlt
    have hdiv : N / 2 ^ T₀ < 128 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hlt)
    have := dyadic_ceil_le_succ N T₀
    change (N + 2 ^ T₀ - 1) / 2 ^ T₀ ≤ 128
    omega
  have hAT₀_sub_le_N : A T₀ - 1 ≤ N :=
    (Nat.sub_le (A T₀) 1).trans (hbndT.2.1.trans hbndT.2.2.1)
  let D : Fin (T₀ + 1) → ℕ := fun i ↦ if hi : i.1 < T₀ then Dstep (i.1 + 1) else 1
  let X : Fin (T₀ + 1) → Finset ℕ := fun i ↦
    if hi : i.1 < T₀ then Xm ⟨i.1, hi⟩ else Finset.Icc 1 (A T₀ - 1)
  have hcov : IsQuasiProgSquareCover N (T₀ + 1) D X := by
    rw [isQuasiProgSquareCover_iff]
    refine ⟨by omega, fun i ↦ ?_, fun i ↦ ?_, fun q hq ↦ ?_⟩
    · by_cases hi : i.1 < T₀
      · simp only [X, hi, ↓reduceDIte]; exact (hXm ⟨i.1, hi⟩).2.1
      · simp only [X, hi, ↓reduceDIte]; exact Finset.Icc_subset_Icc_right hAT₀_sub_le_N
    · by_cases hi : i.1 < T₀
      · simp only [D, X, hi, ↓reduceDIte]; exact (hXm ⟨i.1, hi⟩).2.2.1
      · simp only [D, X, hi, ↓reduceDIte]
        exact isStepPairQuasiProg_Icc (by have := hbndT.1; omega)
    · have hq_icc := Finset.mem_Icc.mp (squaresUpTo_subset_Icc N hq)
      by_cases hq_tail : q ≤ A T₀ - 1
      · refine ⟨Fin.last T₀, ?_⟩
        simp only [X, Fin.val_last, lt_self_iff_false, ↓reduceDIte, Finset.mem_Icc]
        exact ⟨hq_icc.1, hq_tail⟩
      · have hq_geA : (N + 2 ^ T₀ - 1) / 2 ^ T₀ ≤ q := by
          have := hbndT.1
          change 64 ≤ (N + 2 ^ T₀ - 1) / 2 ^ T₀ at this
          change ¬ q ≤ (N + 2 ^ T₀ - 1) / 2 ^ T₀ - 1 at hq_tail
          omega
        obtain ⟨k, hk1, hkT, hAq, hqB⟩ :=
          dyadic_q_mem_interval (by omega : 1 ≤ T₀) hq_geA hq_icc.2
        let i : Fin (T₀ + 1) := ⟨k - 1, by omega⟩
        have hi : i.1 < T₀ := by dsimp [i]; omega
        have hk_eq : i.1 + 1 = k := by dsimp [i]; omega
        refine ⟨i, ?_⟩
        simp only [X, hi, ↓reduceDIte]
        exact (hXm ⟨i.1, hi⟩).2.2.2.1 q hq (hk_eq.symm ▸ hAq) (hk_eq.symm ▸ hqB)
  have hcost_real : (quasiProgSquareCoverCost N : ℝ) ≤
      ((T₀ + 1 : ℕ) : ℝ) * ((∑ i : Fin (T₀ + 1), (X i).card : ℕ) : ℝ) := by
    exact_mod_cast quasiProgSquareCoverCost_le_of_cover hcov
  refine hcost_real.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hsplit : ∑ i : Fin (T₀ + 1), (X i).card = (∑ i : Fin T₀, (Xm i).card) + (A T₀ - 1) := by
    rw [Fin.sum_univ_castSucc]
    have hleft : ∑ i : Fin T₀, (X i.castSucc).card = ∑ i : Fin T₀, (Xm i).card :=
      Finset.sum_congr rfl fun i _ ↦ by simp [X, i.isLt]
    have hright : (X (Fin.last T₀)).card = A T₀ - 1 := by simp [X, Nat.card_Icc]
    rw [hleft, hright]
  rw [hsplit]
  have htail_le : ((A T₀ - 1 : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (by omega : A T₀ - 1 ≤ 128)
  have h1r : ((∑ i : Fin T₀, (Xm i).card : ℕ) : ℝ) ≤
      ∑ i : Fin T₀, ((1 + (B (i.1 + 1) - A (i.1 + 1)) / Dstep (i.1 + 1) : ℕ) : ℝ) := by
    exact_mod_cast Finset.sum_le_sum fun i _ ↦ (hXm i).2.2.2.2
  have hterm : ∀ i : Fin T₀,
      ((1 + (B (i.1 + 1) - A (i.1 + 1)) / Dstep (i.1 + 1) : ℕ) : ℝ) ≤
        1 + ((N : ℝ) / (2 : ℝ) ^ (i.1 + 1)) / ((Dstep (i.1 + 1) : ℕ) : ℝ) := fun i ↦ by
    let k := i.1 + 1
    have hDpos : (0 : ℝ) < (Dstep k : ℝ) := by
      have hD2 : 2 ≤ Dstep (i.1 + 1) := (hbnd i).2.2.2.1
      exact_mod_cast (by omega : 0 < Dstep (i.1 + 1))
    have hA_real : (N : ℝ) / (2 : ℝ) ^ k ≤ (A k : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast le_dyadic_ceil_mul N k)
    have hBA : ((B k - A k : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ k := by
      rw [Nat.cast_sub (hbnd i).2.1]
      have hB_real : (B k : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ (k - 1) :=
        (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N (2 ^ (k - 1)))
      have hpow_eq : (N : ℝ) / (2 : ℝ) ^ (k - 1) = 2 * ((N : ℝ) / (2 : ℝ) ^ k) := by
        have hk1 : k = i.1 + 1 := rfl
        rw [hk1, Nat.add_sub_cancel, pow_add, pow_one]
        field_simp
      linarith [hA_real]
    have hdiv_le : (((B k - A k) / Dstep k : ℕ) : ℝ) ≤ ((N : ℝ) / (2 : ℝ) ^ k) / (Dstep k : ℝ) :=
      Nat.cast_div_le.trans (div_le_div_of_nonneg_right hBA hDpos.le)
    push_cast
    linarith
  have hmain_le : ((∑ i : Fin T₀, (Xm i).card : ℕ) : ℝ) ≤
      (T₀ : ℝ) + ∑ k ∈ Finset.Icc 1 T₀, ((N : ℝ) / (2 : ℝ) ^ k) / ((Dstep k : ℕ) : ℝ) := by
    refine h1r.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sum_Icc_one_eq_sum_range,
      Fin.sum_univ_eq_sum_range (fun j ↦ ((N : ℝ) / (2 : ℝ) ^ (j + 1)) / ((Dstep (j + 1) : ℕ) : ℝ))]
  dsimp only [T₀, Dstep] at hmain_le
  push_cast at hmain_le
  push_cast
  linarith

/-! ### Dyadic Sum Splitting and Large-`N` Regimes ($N > 2^{20}$) -/

private def smallDivisor : ℕ → ℕ
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 9 => 4
  | 10 => 5
  | 11 => 6
  | 12 => 8
  | 13 => 9
  | 14 => 11
  | 15 => 13
  | _ => 1

private lemma smallDivisor_pos (j : ℕ) : 1 ≤ smallDivisor j := by
  rcases (show j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
      j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ 16 ≤ j ∨ j < 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h | h
  all_goals try decide
  · have hne : j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 ∧
        j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by omega
    simp [smallDivisor, hne]
  · have hne : j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 ∧
        j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by omega
    simp [smallDivisor, hne]

private lemma smallDivisor_pow_four_le {j : ℕ} (hj6 : 6 ≤ j) (hj16 : j < 16) :
    smallDivisor j ^ 4 ≤ 2 ^ j := by
  rcases (show j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
      j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma sum_Icc_one_rpow_inv_lt (T₀ : ℕ) :
    ∑ k ∈ Finset.Icc 1 T₀, (((2 : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ k <
      1 / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) := by
  let x : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ)
  let r : ℝ := x⁻¹
  have hx1 : 1 < x := by have := rpow_three_quarter_gt; linarith
  have hx0 : 0 < x := by linarith
  have hr0 : 0 < r := inv_pos.mpr hx0
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hx1
  have hsum : ∑ k ∈ Finset.Icc 1 T₀, r ^ k = r * ∑ j ∈ Finset.range T₀, r ^ j := by
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_one, mul_comm]
  rw [hsum, geom_sum_eq hr1.ne]
  have hr_pow : 0 < r ^ T₀ := pow_pos hr0 T₀
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hdiv : r * ((r ^ T₀ - 1) / (r - 1)) = r * (1 - r ^ T₀) / (1 - r) := by
    have hne : r - 1 ≠ 0 := by linarith
    have hne' : 1 - r ≠ 0 := by linarith
    field_simp
    ring
  rw [hdiv]
  have hlt1 : r * (1 - r ^ T₀) < r := by nlinarith
  have hlt2 : r * (1 - r ^ T₀) / (1 - r) < r / (1 - r) :=
    div_lt_div_of_pos_right hlt1 h1r
  have hident : r / (1 - r) = 1 / (x - 1) := by
    have hne : x ≠ 0 := hx0.ne'
    have hne1 : x - 1 ≠ 0 := by linarith
    dsimp [r]
    field_simp
  exact hlt2.trans_eq hident

private lemma dyadic_x_ge64 {N T₀ k : ℕ} (hN0 : N ≠ 0) (hT₀ : T₀ + 6 ≤ Nat.log 2 N)
    (hk : k ≤ T₀) : (64 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ k :=
  (le_div_iff₀ (by positivity)).mpr
    (by exact_mod_cast mul_pow_le_of_le_log (by omega) hN0)

private lemma dyadic_D_pos {N T₀ k : ℕ} (hN0 : N ≠ 0) (hT₀ : T₀ + 6 ≤ Nat.log 2 N)
    (hk : k ≤ T₀) : (0 : ℝ) < (⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by
  have h16 : (16 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ k :=
    (by norm_num : (16 : ℝ) ≤ 64).trans (dyadic_x_ge64 hN0 hT₀ hk)
  have hrpow : (2 : ℝ) ≤ ((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ) := by
    have h2 : (2 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, rpow_four_one_quarter (by norm_num)]
    exact h2.trans (Real.rpow_le_rpow (by norm_num) h16 (by norm_num))
  have hD2 : 2 ≤ ⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ := Nat.le_floor hrpow
  exact_mod_cast (by omega : 0 < ⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊)

private lemma dyadic_large_sum_lt {N m : ℕ} (hN : 2 ^ 20 < N) :
    ∑ k ∈ (Finset.Icc 1 (Nat.log 2 N - 6)).filter
        (fun k ↦ ((2 ^ (4 * m) : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ k),
        ((N : ℝ) / (2 : ℝ) ^ k) / ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) <
      (((2 ^ m + 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) * (N : ℝ) ^ (3 / 4 : ℝ) := by
  let T₀ := Nat.log 2 N - 6
  let d₀ : ℕ := 2 ^ m
  let S := Finset.Icc 1 T₀
  let x : ℕ → ℝ := fun k ↦ (N : ℝ) / (2 : ℝ) ^ k
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog20 : 20 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  have hT₀_pos : 1 ≤ T₀ := by omega
  let Dstep : ℕ → ℕ := fun k ↦ ⌊(x k) ^ (1 / 4 : ℝ)⌋₊
  let S_large := S.filter (fun k ↦ ((2 ^ (4 * m) : ℕ) : ℝ) ≤ x k)
  have hterm_large : ∀ k ∈ S_large,
      x k / (Dstep k : ℝ) ≤ (((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)) * (x k) ^ (3 / 4 : ℝ) := by
    intro k hk
    have hk_le : k ≤ T₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    have hxk_ge : ((2 ^ (4 * m) : ℕ) : ℝ) ≤ x k := (Finset.mem_filter.mp hk).2
    have hxk_pos : 0 < x k := lt_of_lt_of_le (by norm_num) (dyadic_x_ge64 hN0 (by omega) hk_le)
    have hD_pos : (0 : ℝ) < (Dstep k : ℝ) := dyadic_D_pos hN0 (by omega) hk_le
    have hd₀_pow : (d₀ : ℝ) ^ 4 = ((2 ^ (4 * m) : ℕ) : ℝ) := by
      dsimp [d₀]; push_cast; rw [← pow_mul, mul_comm m 4]
    have hd₀_le_D : d₀ ≤ Dstep k := Nat.le_floor <| by
      have h1 := Real.rpow_le_rpow (by positivity) (hd₀_pow ▸ hxk_ge)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [rpow_four_one_quarter (Nat.cast_nonneg _)] at h1
    have hD_lt : (x k) ^ (1 / 4 : ℝ) < (Dstep k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by positivity
    have hD_add_le : (Dstep k : ℝ) + 1 ≤ (Dstep k : ℝ) * (((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (Dstep k : ℝ) / (d₀ : ℝ) :=
        (one_le_div hd₀_pos).mpr (by exact_mod_cast hd₀_le_D)
      push_cast
      have : (Dstep k : ℝ) * (((d₀ : ℝ) + 1) / (d₀ : ℝ)) =
          (Dstep k : ℝ) + (Dstep k : ℝ) / (d₀ : ℝ) := by field_simp
      linarith
    have hfrac14 : (x k) ^ (1 / 4 : ℝ) / (Dstep k : ℝ) ≤ (((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)) :=
      (div_le_iff₀ hD_pos).mpr ((hD_lt.le.trans hD_add_le).trans_eq (by ring))
    have hxk_eq : x k = (x k) ^ (1 / 4 : ℝ) * (x k) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hxk_pos]; norm_num
    have hdiv_eq : x k / (Dstep k : ℝ) =
        ((x k) ^ (1 / 4 : ℝ) / (Dstep k : ℝ)) * (x k) ^ (3 / 4 : ℝ) := by
      nth_rw 1 [hxk_eq]
      ring
    exact hdiv_eq ▸ mul_le_mul_of_nonneg_right hfrac14 (Real.rpow_nonneg hxk_pos.le _)
  have hsum1 : ∑ k ∈ S_large, x k / (Dstep k : ℝ) ≤
      (((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)) * ∑ k ∈ S_large, (x k) ^ (3 / 4 : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_large
  have hsum2 : ∑ k ∈ S_large, (x k) ^ (3 / 4 : ℝ) ≤ ∑ k ∈ S, (x k) ^ (3 / 4 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _)
  have hsum3 : ∑ k ∈ S, (x k) ^ (3 / 4 : ℝ) =
      (N : ℝ) ^ (3 / 4 : ℝ) * ∑ k ∈ S, (((2 : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [x]
    rw [Real.div_rpow hN_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
      ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (3 / 4 : ℝ),
      Real.rpow_mul (by norm_num), Real.rpow_natCast, div_eq_mul_inv, inv_pow]
  have hc_pos : 0 < (((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)) := by positivity
  have hlt_all : (((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)) * ∑ k ∈ S, (x k) ^ (3 / 4 : ℝ) <
      (((d₀ + 1 : ℕ) : ℝ) / (d₀ : ℝ)) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hsum3]
    have hmul := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_left (sum_Icc_one_rpow_inv_lt T₀)
        (Real.rpow_pos_of_pos hN_pos (3 / 4 : ℝ))) hc_pos
    exact hmul.trans_eq (by ring)
  exact (hsum1.trans (mul_le_mul_of_nonneg_left hsum2 hc_pos.le)).trans_lt hlt_all

private lemma dyadic_div_pow_two_le {N k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    (N : ℝ) / (2 : ℝ) ^ k₂ ≤ ((N : ℝ) / (2 : ℝ) ^ k₁) / 2 := by
  have hpow : (2 : ℝ) * (2 : ℝ) ^ k₁ ≤ (2 : ℝ) ^ k₂ := by
    calc
      (2 : ℝ) * (2 : ℝ) ^ k₁ = (2 : ℝ) ^ (k₁ + 1) := by rw [pow_add, pow_one, mul_comm]
      _ ≤ (2 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
  rw [div_div, mul_comm ((2 : ℝ) ^ k₁) 2]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hpow

private lemma dyadic_small_sum_le {N m : ℕ} (hN : 2 ^ 20 < N) (hm4 : m ≤ 4) :
    ∑ k ∈ (Finset.Icc 1 (Nat.log 2 N - 6)).filter
        (fun k ↦ ¬ ((2 ^ (4 * m) : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ k),
        ((N : ℝ) / (2 : ℝ) ^ k) / ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.Ico 6 (4 * m), ((2 ^ (j + 1) : ℕ) : ℝ) / (smallDivisor j : ℝ) := by
  let T₀ := Nat.log 2 N - 6
  let S := Finset.Icc 1 T₀
  let x : ℕ → ℝ := fun k ↦ (N : ℝ) / (2 : ℝ) ^ k
  have hN0 : N ≠ 0 := by omega
  have hlog20 : 20 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  let Dstep : ℕ → ℕ := fun k ↦ ⌊(x k) ^ (1 / 4 : ℝ)⌋₊
  let S_small := S.filter (fun k ↦ ¬ ((2 ^ (4 * m) : ℕ) : ℝ) ≤ x k)
  let idx : ℕ → ℕ := fun k ↦ Nat.log 2 (N / 2 ^ k)
  have hidx_bounds : ∀ k ∈ S_small, 6 ≤ idx k ∧ idx k < 4 * m ∧
      ((2 ^ idx k : ℕ) : ℝ) ≤ x k ∧ x k < ((2 ^ (idx k + 1) : ℕ) : ℝ) := by
    intro k hk
    have hk_le : k ≤ T₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    have hxk_lt : x k < ((2 ^ (4 * m) : ℕ) : ℝ) :=
      lt_of_not_ge (Finset.mem_filter.mp hk).2
    have hmul64 : 64 * 2 ^ k ≤ N := mul_pow_le_of_le_log (by omega) hN0
    have hdiv64 : 2 ^ 6 ≤ N / 2 ^ k := by
      simpa using (Nat.le_div_iff_mul_le (by positivity)).mpr hmul64
    have h6_le : 6 ≤ idx k := Nat.le_log_of_pow_le (by decide) hdiv64
    have hdiv_pos : N / 2 ^ k ≠ 0 := by omega
    have hpow_le_div : 2 ^ idx k ≤ N / 2 ^ k := Nat.pow_log_le_self 2 hdiv_pos
    have hdiv_lt_pow : N / 2 ^ k < 2 ^ (idx k + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (N / 2 ^ k)
    have hpow_le_x : ((2 ^ idx k : ℕ) : ℝ) ≤ x k :=
      (le_div_iff₀ (by positivity)).mpr
        (by exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hpow_le_div)
    have hx_lt_pow : x k < ((2 ^ (idx k + 1) : ℕ) : ℝ) := by
      have h1 : N < 2 ^ (idx k + 1) * 2 ^ k := by
        by_contra hge
        push Not at hge
        have : 2 ^ (idx k + 1) ≤ N / 2 ^ k :=
          (Nat.le_div_iff_mul_le (by positivity)).mpr hge
        omega
      exact (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
    have hlt_4m : idx k < 4 * m := by
      have hpow_lt : (2 : ℝ) ^ idx k < (2 : ℝ) ^ (4 * m) := by
        simpa using hpow_le_x.trans_lt hxk_lt
      by_contra hge
      push Not at hge
      have : (2 : ℝ) ^ (4 * m) ≤ (2 : ℝ) ^ idx k := pow_le_pow_right₀ (by norm_num) hge
      linarith
    exact ⟨h6_le, hlt_4m, hpow_le_x, hx_lt_pow⟩
  have hinj : Set.InjOn idx S_small := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    wlog h12 : k₁ < k₂ generalizing k₁ k₂
    · exact this hk₂ hk₁ heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (Nat.le_of_not_lt h12) (Ne.symm hne))
    have h1 := (hidx_bounds k₁ hk₁).2.2.2
    have h2 := (hidx_bounds k₂ hk₂).2.2.1
    rw [← heq] at h2
    have hhalf := dyadic_div_pow_two_le (N := N) h12
    have hpow2 : ((2 ^ (idx k₁ + 1) : ℕ) : ℝ) = 2 * ((2 ^ idx k₁ : ℕ) : ℝ) := by
      push_cast; rw [pow_add, pow_one, mul_comm]
    linarith
  have hterm_small : ∀ k ∈ S_small,
      x k / (Dstep k : ℝ) ≤ ((2 ^ (idx k + 1) : ℕ) : ℝ) / (smallDivisor (idx k) : ℝ) := by
    intro k hk
    have hb := hidx_bounds k hk
    have hk_le : k ≤ T₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    have hD_pos := dyadic_D_pos hN0 (by omega) hk_le
    have hsd4 : ((smallDivisor (idx k) : ℝ) ^ 4) ≤ ((2 ^ idx k : ℕ) : ℝ) := by
      exact_mod_cast smallDivisor_pow_four_le hb.1 (lt_of_lt_of_le hb.2.1 (by omega))
    have hsd_rpow : (smallDivisor (idx k) : ℝ) ≤ (x k) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) (hsd4.trans hb.2.2.1)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [rpow_four_one_quarter (Nat.cast_nonneg _)] at h1
    have hsd_le_D : (smallDivisor (idx k) : ℝ) ≤ (Dstep k : ℝ) := by
      exact_mod_cast Nat.le_floor hsd_rpow
    have hsd_pos : (0 : ℝ) < (smallDivisor (idx k) : ℝ) := by
      exact_mod_cast smallDivisor_pos (idx k)
    exact (div_le_div_of_nonneg_right hb.2.2.2.le hD_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hsd_pos hsd_le_D)
  have hsum_img : ∑ k ∈ S_small, x k / (Dstep k : ℝ) ≤
      ∑ j ∈ S_small.image idx, ((2 ^ (j + 1) : ℕ) : ℝ) / (smallDivisor j : ℝ) := by
    calc
      ∑ k ∈ S_small, x k / (Dstep k : ℝ) ≤
          ∑ k ∈ S_small, ((2 ^ (idx k + 1) : ℕ) : ℝ) / (smallDivisor (idx k) : ℝ) :=
        Finset.sum_le_sum hterm_small
      _ = ∑ j ∈ S_small.image idx, ((2 ^ (j + 1) : ℕ) : ℝ) / (smallDivisor j : ℝ) :=
        (Finset.sum_image (f := fun j : ℕ ↦ ((2 ^ (j + 1) : ℕ) : ℝ) / (smallDivisor j : ℝ))
          (fun a ha b hb hab ↦ hinj ha hb hab)).symm
  refine hsum_img.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity))
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  exact Finset.mem_Ico.mpr ⟨(hidx_bounds k hk).1, (hidx_bounds k hk).2.1⟩

private lemma dyadic_sum_split_le {N m : ℕ} (hN : 2 ^ 20 < N) (hm4 : m ≤ 4) :
    ∑ k ∈ Finset.Icc 1 (Nat.log 2 N - 6),
        ((N : ℝ) / (2 : ℝ) ^ k) / ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) <
      (((2 ^ m + 1 : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) * (N : ℝ) ^ (3 / 4 : ℝ) +
        ∑ j ∈ Finset.Ico 6 (4 * m), ((2 ^ (j + 1) : ℕ) : ℝ) / (smallDivisor j : ℝ) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (Nat.log 2 N - 6))
    (fun k ↦ ((2 ^ (4 * m) : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ k)
    (fun k ↦ ((N : ℝ) / (2 : ℝ) ^ k) /
      ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ))).symm
  rw [hpart]
  exact add_lt_add_of_lt_of_le (dyadic_large_sum_lt hN) (dyadic_small_sum_le hN hm4)

private lemma nat_pow_four_le_two_pow : ∀ L : ℕ, 16 ≤ L → L ^ 4 ≤ 2 ^ L
  | 16, _ => by norm_num
  | L + 1, hL => by
    rcases eq_or_lt_of_le hL with h16 | hgt
    · rw [← h16]; norm_num
    · have ih := nat_pow_four_le_two_pow L (by omega)
      have hL16 : 16 ≤ L := by omega
      have h1 : 16 * L ^ 3 ≤ L ^ 4 := by
        have := Nat.mul_le_mul_right (L ^ 3) hL16
        simpa [pow_succ'] using this.trans_eq (by ring)
      have h2 : 16 * L ^ 2 ≤ L ^ 3 := by
        have := Nat.mul_le_mul_right (L ^ 2) hL16
        simpa [pow_succ'] using this.trans_eq (by ring)
      have h3 : 16 * L ≤ L ^ 2 := by
        have := Nat.mul_le_mul_right L hL16
        simpa [sq] using this
      have hstep : (L + 1) ^ 4 ≤ 2 * L ^ 4 := by
        have hexp : (L + 1) ^ 4 = L ^ 4 + 4 * L ^ 3 + 6 * L ^ 2 + 4 * L + 1 := by ring
        omega
      calc
        (L + 1) ^ 4 ≤ 2 * L ^ 4 := hstep
        _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (L + 1) := by rw [pow_add, pow_one, mul_comm]

private lemma regime_finish {N : ℕ} {Tcoeff sum_bound : ℝ}
    (hN : 1 ≤ N) (hlog_pos : 0 < Real.logb 2 (N : ℝ))
    (hbase : (quasiProgSquareCoverCost N : ℝ) ≤
      Tcoeff * (128 + (Nat.log 2 N - 6 : ℕ) +
        ∑ k ∈ Finset.Icc 1 (Nat.log 2 N - 6),
          ((N : ℝ) / (2 : ℝ) ^ k) / ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ)))
    (hT_nonneg : 0 ≤ Tcoeff)
    (hsum_lt : 128 + ((Nat.log 2 N - 6 : ℕ) : ℝ) +
        ∑ k ∈ Finset.Icc 1 (Nat.log 2 N - 6),
          ((N : ℝ) / (2 : ℝ) ^ k) / ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) <
      sum_bound * (N : ℝ) ^ (3 / 4 : ℝ))
    (hT_mul_lt : Tcoeff * (sum_bound * (N : ℝ) ^ (3 / 4 : ℝ)) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ)) :
    (quasiProgSquareCoverCost N : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
  rcases eq_or_lt_of_le hT_nonneg with h0 | hT_pos
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hRHS_pos : 0 <
        (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
          (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
      have := qpConst_gt
      have hN34 := Real.rpow_pos_of_pos hN_pos (3 / 4 : ℝ)
      positivity
    rw [← h0, zero_mul] at hbase
    exact hbase.trans_lt hRHS_pos
  · exact (hbase.trans_lt (mul_lt_mul_of_pos_left hsum_lt hT_pos)).trans hT_mul_lt

/-! ### Mid-Range ($2^{20} < N < 2^{24}$) and Asymptotic ($2^{24} \le N$) Regimes -/

private lemma regime_two_lt {N : ℕ} (hN_gt : 2 ^ 20 < N) (hN_lt : N < 2 ^ 24) :
    (quasiProgSquareCoverCost N : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
  have hlog20 : 20 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega)
  have hlog24 : Nat.log 2 N < 24 := Nat.log_lt_of_lt_pow (by omega) hN_lt
  let T₀ := Nat.log 2 N - 6
  have hT₀_le : T₀ ≤ 17 := by omega
  have hT_le : ((T₀ + 1 : ℕ) : ℝ) ≤ 18 := by exact_mod_cast (by omega : T₀ + 1 ≤ 18)
  have hsplit := dyadic_sum_split_le hN_gt (m := 3) (by decide)
  have hsmall_sum : ∑ j ∈ Finset.Ico 6 12,
      ((2 ^ (j + 1) : ℕ) : ℝ) / (smallDivisor j : ℝ) ≤ 1626 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, smallDivisor]
    norm_num
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN34_gt : (32768 : ℝ) < (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h20 : (32768 : ℝ) = ((2 ^ (4 * 5) : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [two_pow_mul_four_rpow 5]; norm_num
    rw [h20]
    exact Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hN_gt) (by norm_num)
  have hsum_lt : 128 + (T₀ : ℝ) +
      ∑ k ∈ Finset.Icc 1 T₀,
        ((N : ℝ) / (2 : ℝ) ^ k) / ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) <
      ((9 / 8 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 1771 / 32768) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hT₀_real : (T₀ : ℝ) ≤ 17 := by exact_mod_cast hT₀_le
    have hconst : (128 + 17 + 1626 : ℝ) < (1771 / 32768 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
      linarith
    have h1 : (((2 ^ 3 + 1 : ℕ) : ℝ) / ((2 ^ 3 : ℕ) : ℝ)) = 9 / 8 := by norm_num
    have h2 : 4 * 3 = 12 := rfl
    rw [h1, h2] at hsplit
    linarith
  have hlog_gt : (20 : ℝ) < Real.logb 2 (N : ℝ) := by
    refine (Real.lt_logb_iff_rpow_lt (by norm_num) hN_pos).mpr ?_
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hN_gt
  have hT_log : ((T₀ + 1 : ℕ) : ℝ) < (9 / 10 : ℝ) * Real.logb 2 (N : ℝ) := by linarith
  have hx_gt := rpow_three_quarter_gt
  have hfrac_lt : (9 / 8 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) < (9 / 8 : ℝ) / (6817 / 10000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hcoeff_lt :
      (9 / 10 : ℝ) * ((9 / 8 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 1771 / 32768) <
        ((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1)) := by
    have hC := qpConst_gt
    linarith
  have hRHS_pos : 0 < ((9 / 8 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 1771 / 32768) *
      (N : ℝ) ^ (3 / 4 : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) - 1 := by linarith
    positivity
  have hT_mul_lt : ((T₀ + 1 : ℕ) : ℝ) *
      (((9 / 8 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 1771 / 32768) * (N : ℝ) ^ (3 / 4 : ℝ)) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hT_log hRHS_pos
    have h2 := mul_lt_mul_of_pos_right hcoeff_lt
      (mul_pos (Real.rpow_pos_of_pos hN_pos (3 / 4 : ℝ))
        (by linarith : 0 < Real.logb 2 (N : ℝ)))
    exact (h1.trans_eq (by ring)).trans (h2.trans_eq (by ring))
  exact regime_finish (by omega) (by linarith) (dyadic_cover_cost_bound hN_gt)
    (Nat.cast_nonneg _) hsum_lt hT_mul_lt

private lemma regime_three_lt {N : ℕ} (hN : 2 ^ 24 ≤ N) :
    (quasiProgSquareCoverCost N : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
  have hN_gt : 2 ^ 20 < N := lt_of_lt_of_le (by norm_num) hN
  have hlog24 : 24 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  let T₀ := Nat.log 2 N - 6
  have hsplit := dyadic_sum_split_le hN_gt (m := 4) (by decide)
  have hsmall_sum : ∑ j ∈ Finset.Ico 6 16,
      ((2 ^ (j + 1) : ℕ) : ℝ) / (smallDivisor j : ℝ) ≤ 12491 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, smallDivisor]
    norm_num
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN34_ge : (262144 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    have h24 : (262144 : ℝ) = ((2 ^ (4 * 6) : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [two_pow_mul_four_rpow 6]; norm_num
    rw [h24]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
  have hL4_le : Nat.log 2 N ^ 4 ≤ N :=
    (nat_pow_four_le_two_pow (Nat.log 2 N) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
  have hT₀_le_N14 : (T₀ : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hL4_real : ((Nat.log 2 N ^ 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hL4_le
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg (Nat.log 2 N ^ 4))
      hL4_real (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Nat.cast_pow, rpow_four_one_quarter (Nat.cast_nonneg _)] at h1
    exact (by exact_mod_cast Nat.sub_le (Nat.log 2 N) 6 : (T₀ : ℝ) ≤ Nat.log 2 N).trans h1
  have hN12_ge : (4096 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h24 : (4096 : ℝ) = ((2 ^ 24 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have : ((2 ^ 24 : ℕ) : ℝ) = (4096 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h1 : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h1, Real.rpow_one]
    rw [h24]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
  have hT₀_le_N34 : (T₀ : ℝ) ≤ (1 / 4096 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hN14_eq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have h1 : (4096 : ℝ) * (T₀ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul hN12_ge hT₀_le_N14 (Nat.cast_nonneg _) (by positivity)
    linarith [hN14_eq]
  have hsum_lt : 128 + (T₀ : ℝ) +
      ∑ k ∈ Finset.Icc 1 T₀,
        ((N : ℝ) / (2 : ℝ) ^ k) / ((⌊((N : ℝ) / (2 : ℝ) ^ k) ^ (1 / 4 : ℝ)⌋₊ : ℕ) : ℝ) <
      ((17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) +
        12619 / 262144 + 1 / 4096) * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hconst : (128 + 12491 : ℝ) ≤ (12619 / 262144 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by linarith
    have h1 : (((2 ^ 4 + 1 : ℕ) : ℝ) / ((2 ^ 4 : ℕ) : ℝ)) = 17 / 16 := by norm_num
    have h2 : 4 * 4 = 16 := rfl
    rw [h1, h2] at hsplit
    linarith
  have hlog_ge : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    refine (Real.le_logb_iff_rpow_le (by norm_num) hN_pos).mpr ?_
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hT_le_log : ((T₀ + 1 : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    (by exact_mod_cast (by omega : T₀ + 1 ≤ Nat.log 2 N) : ((T₀ + 1 : ℕ) : ℝ) ≤ Nat.log 2 N).trans
      hlog_ge
  have hx_gt := rpow_three_quarter_gt
  have hfrac_lt : (17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) < (17 / 16 : ℝ) / (6817 / 10000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hcoeff_lt :
      (17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 12619 / 262144 + 1 / 4096 <
        ((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
          ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1)) := by
    have hC := qpConst_gt
    linarith
  have hlog_pos : 0 < Real.logb 2 (N : ℝ) := by
    have : (24 : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hlog24
    linarith
  have hT_mul_lt : ((T₀ + 1 : ℕ) : ℝ) *
      (((17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 12619 / 262144 + 1 / 4096) *
        (N : ℝ) ^ (3 / 4 : ℝ)) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by
    have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) - 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hT_le_log
      (by positivity : 0 ≤ ((17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) +
        12619 / 262144 + 1 / 4096) * (N : ℝ) ^ (3 / 4 : ℝ))
    have h2 := mul_lt_mul_of_pos_right hcoeff_lt
      (mul_pos (Real.rpow_pos_of_pos hN_pos (3 / 4 : ℝ)) hlog_pos)
    calc
      ((T₀ + 1 : ℕ) : ℝ) *
          (((17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 12619 / 262144 + 1 / 4096) *
            (N : ℝ) ^ (3 / 4 : ℝ))
          ≤ Real.logb 2 (N : ℝ) *
            (((17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 12619 / 262144 + 1 / 4096) *
              (N : ℝ) ^ (3 / 4 : ℝ)) := h1
      _ = ((17 / 16 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1) + 12619 / 262144 + 1 / 4096) *
            ((N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ)) := by ring
      _ < (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
            ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
            ((N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ)) := h2
      _ = (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
            ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
            (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 (N : ℝ) := by ring
  exact regime_finish (by omega) hlog_pos (dyadic_cover_cost_bound hN_gt)
    (Nat.cast_nonneg _) hsum_lt hT_mul_lt

/-- For every $N \ge 2$, the step-pair quasi-progression covering cost of $\mathcal{Q}_N$
satisfies $G(\mathcal{Q}_N) < \frac{\sqrt[4]{3}}{2}\cdot \frac{2^{3/4}}{2^{3/4} - 1} \cdot
N^{3/4}\log_2 N$. -/
theorem quasiProgSquareCoverCost_lt {N : ℕ} (hN : 2 ≤ N) :
    (quasiProgSquareCoverCost N : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (N : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 N := by
  by_cases h1 : N ≤ 2 ^ 20
  · exact regime_one_lt hN h1
  · by_cases h2 : N < 2 ^ 24
    · exact regime_two_lt (Nat.lt_of_not_ge h1) h2
    · exact regime_three_lt (Nat.le_of_not_gt h2)

/-! ### Concrete Non-Vacuity Sanity Checks ($N = 2$ and $N = 4$) -/

/-- Exact evaluation $G(\mathcal{Q}_2) = 1$. -/
theorem quasiProgSquareCoverCost_two : quasiProgSquareCoverCost 2 = 1 := by
  have hupper : quasiProgSquareCoverCost 2 ≤ 1 := by
    have hcov : IsQuasiProgSquareCover 2 1 (fun _ ↦ 1) (fun _ ↦ {1}) := by
      rw [isQuasiProgSquareCover_iff]
      refine ⟨le_rfl,
        fun _ ↦ Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩),
        fun _ ↦ isStepPairQuasiProg_singleton 1 1, fun q hq ↦ ?_⟩
      obtain ⟨n, hn1, hnsq, rfl⟩ := mem_squaresUpTo.mp hq
      have hsq : Nat.sqrt 2 = 1 := (Nat.eq_sqrt'.mpr (by decide)).symm
      rw [hsq] at hnsq
      have hn_eq : n = 1 := by omega
      subst hn_eq
      exact ⟨0, Finset.mem_singleton_self 1⟩
    simpa using quasiProgSquareCoverCost_le_of_cover hcov
  have hlower : 1 ≤ quasiProgSquareCoverCost 2 := by
    refine (le_quasiProgSquareCoverCost_iff (by decide)).mpr fun T D X hcov ↦ ?_
    rw [isQuasiProgSquareCover_iff] at hcov
    have hT : 1 ≤ T := hcov.1
    have hcard0 : 1 ≤ (X ⟨0, hT⟩).card := Finset.card_pos.mpr (hcov.2.2.1 ⟨0, hT⟩).1
    have hsum : 1 ≤ ∑ i : Fin T, (X i).card :=
      hcard0.trans (Finset.single_le_sum (f := fun i ↦ (X i).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hT⟩ : Fin T)))
    exact Nat.mul_pos hT hsum
  exact le_antisymm hupper hlower

/-- Exact evaluation $G(\mathcal{Q}_4) = 2$. -/
theorem quasiProgSquareCoverCost_four : quasiProgSquareCoverCost 4 = 2 := by
  have hupper : quasiProgSquareCoverCost 4 ≤ 2 := by
    have hcov : IsQuasiProgSquareCover 4 1 (fun _ ↦ 3) (fun _ ↦ {1, 4}) := by
      rw [isQuasiProgSquareCover_iff]
      refine ⟨le_rfl, fun _ x hx ↦ ?_, fun _ ↦ ?_, fun q hq ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr (by decide)
      · rw [isStepPairQuasiProg_iff]
        refine ⟨⟨1, Finset.mem_insert_self 1 {4}⟩, fun g hg ↦ ?_⟩
        rw [consecutiveGaps_pair (by decide : 1 < 4), List.mem_singleton] at hg
        exact Or.inl (by omega)
      · rw [squaresUpTo_four] at hq
        exact ⟨0, hq⟩
    simpa using quasiProgSquareCoverCost_le_of_cover hcov
  have hlower : 2 ≤ quasiProgSquareCoverCost 4 := by
    refine (le_quasiProgSquareCoverCost_iff (by decide)).mpr fun T D X hcov ↦ ?_
    rw [isQuasiProgSquareCover_iff] at hcov
    have hT : 1 ≤ T := hcov.1
    have hcard_pos : ∀ i : Fin T, 1 ≤ (X i).card := fun i ↦
      Finset.card_pos.mpr (hcov.2.2.1 i).1
    have hsum_ge_T : T ≤ ∑ i : Fin T, (X i).card := by
      have := Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin T ↦ 1) (g := fun i ↦ (X i).card) (fun i _ ↦ hcard_pos i)
      simpa using this
    by_contra hlt
    have hT1 : T = 1 := by nlinarith
    subst hT1
    have hsum_eq : ∑ i : Fin 1, (X i).card = (X 0).card := by simp
    rw [hsum_eq] at hlt
    have hsum1 : (X 0).card ≤ 1 := by omega
    have h1 : 1 ∈ X 0 := by
      obtain ⟨i, hi⟩ := hcov.2.2.2 1 (by rw [squaresUpTo_four]; simp)
      rwa [Fin.eq_zero i] at hi
    have h4 : 4 ∈ X 0 := by
      obtain ⟨i, hi⟩ := hcov.2.2.2 4 (by rw [squaresUpTo_four]; simp)
      rwa [Fin.eq_zero i] at hi
    have hsub : ({1, 4} : Finset ℕ) ⊆ X 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ (X 0).card := (by decide : ({1, 4} : Finset ℕ).card = 2) ▸
      Finset.card_le_card hsub
    omega
  exact le_antisymm hupper hlower

/-- Concrete non-vacuity check of the strict upper bound at $N = 2$. -/
theorem quasiProgSquareCoverCost_two_lt :
    (quasiProgSquareCoverCost 2 : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (2 : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 2 := by
  simpa using quasiProgSquareCoverCost_lt (N := 2) (by decide)

/-- Concrete non-vacuity check of the strict upper bound at $N = 4$. -/
theorem quasiProgSquareCoverCost_four_lt :
    (quasiProgSquareCoverCost 4 : ℝ) <
      (((3 : ℝ) ^ (1 / 4 : ℝ) / 2) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (3 / 4 : ℝ) - 1))) *
        (4 : ℝ) ^ (3 / 4 : ℝ) * Real.logb 2 4 := by
  simpa using quasiProgSquareCoverCost_lt (N := 4) (by decide)

end Papers.arxiv_2302_00408
