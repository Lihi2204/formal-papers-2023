module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yotaro Takazawa, "Precomputable Trade-off
   Between Error and Breakpoints in Piecewise Linearization for First-Order Loss Functions",
   arXiv:2309.10666, https://arxiv.org/abs/2309.10666. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10666.PartitionAlgorithm

/-!
# Discrete-Support Breakpoint Upper Bounds and Termination

Formalization of the discrete-distribution algorithm execution and breakpoint bounds of Section 4.1
(`main.tex:689-692`) and Section 4.3 Theorem `\label{theorem_discrete}` (`main.tex:780-814`) of
Takazawa (2023), `arXiv:2309.10666`:
* `DiscreteSupportInIoc`: finite ordered support $\{z_0 < \dots < z_{K-1}\} \subseteq (a, b]$.
* `IsDiscreteAlgorithmOutput`: faithful specification of Algorithm 1 on discrete supports,
  capturing both the standard greedy step $B(a_j, z_{k[j]}) \le \varepsilon < B(a_j, z_{k[j]+1})$
  and Section 4.1's single-atom advance $b_j = z_{k[j-1]+1}$ when even one atom exceeds
  tolerance $\varepsilon$ under $B_{1/4}$ or $B_{1/8}$.
* `discrete_breakpoints_le_boundQuarter`, `discrete_breakpoints_le_boundEighth`, and
  `discrete_breakpoints_le_boundExact`: Theorem 4.4.
* `exists_discreteAlgorithmOutput`: constructive termination and existence of a discrete
  Algorithm 1 execution for any bound `B`, finite support `D`, and tolerance `ε`.

## Main declarations

* `DiscreteSupportInIoc`: ordered finite support inside `(a, b]`.
* `IsDiscreteAlgorithmOutput`: execution trace for Algorithm 1 with single-atom fallback.
* `discrete_breakpoints_le_boundQuarter`: Theorem 4.4 for $B_{1/4}$.
* `discrete_breakpoints_le_boundEighth`: Theorem 4.4 for $B_{1/8}$.
* `discrete_breakpoints_le_boundExact`: Theorem 4.4 for $B_{\mathrm{exact}}$.
* `exists_discreteAlgorithmOutput`: constructive termination of discrete Algorithm 1.

## Source correspondence

Compiled source `main.tex` (`arXiv:2309.10666`):
* Section 4.1 (`main.tex:689-692`): `DiscreteSupportInIoc`, `IsDiscreteAlgorithmOutput`,
  `exists_discreteAlgorithmOutput`.
* Section 4.3, Theorem `\label{theorem_discrete}` (`main.tex:780-814`):
  `discrete_breakpoints_le_boundQuarter`, `discrete_breakpoints_le_boundEighth`,
  `discrete_breakpoints_le_boundExact`.

## Formalization Notes

None. Note that in Section 4.1 (`main.tex:690-692`), if advancing by a single atom already gives
$B(a_j, x_{k[j]+1}) > \varepsilon$ under $B_{1/4}$ or $B_{1/8}$, the algorithm advances to
$b_j = x_{k[j]+1}$ (where the exact single-atom cell error $B_{\mathrm{exact}}(a_j, b_j) = 0$).
And if $x_K < b$ and $x_{K-1}$ satisfies $B(a_j, x_{K-1}) \le \varepsilon < B(a_j, x_K)$, then
choosing $b_j = x_{K-1}$ leaves $x_K < b$ as the remaining atom before closing the last cell at
`b`, keeping $\mathrm{idx}(j) + 1 < K$ valid across all cases.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2309_10666

section DiscreteUpperBounds

/-- Ordered finite support $Z = \{z_0 < z_1 < \dots < z_{K-1}\}$ of `μ` inside `(a, b]`,
following Section 4.1 (`main.tex:689`) and the proof of Theorem 4.4 (`main.tex:790`):
all mass of `μ` on `(a, b]` sits on `{z_0, ..., z_{K-1}}`, with $a < z_0$ and $z_{K-1} \le b$. -/
structure DiscreteSupportInIoc (μ : Measure ℝ) (a b : ℝ) (K : ℕ) where
  /-- Number of support points in `(a, b]` is positive (`1 ≤ K`). -/
  one_le : 1 ≤ K
  /-- Strictly increasing support atoms $z_0 < z_1 < \dots < z_{K-1}$ in `(a, b]`. -/
  pts : Fin K → ℝ
  /-- Strict monotonicity of `pts`. -/
  strictMono : StrictMono pts
  /-- First support atom lies strictly above `a`. -/
  left_lt : a < pts ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one one_le⟩
  /-- Last support atom lies at most at `b`. -/
  right_le : pts ⟨K - 1, Nat.sub_lt one_le Nat.zero_lt_one⟩ ≤ b
  /-- Complement of `pts` inside `(a, b]` has `μ`-measure zero. -/
  compl_zero : μ (Set.Ioc a b \ Set.range pts) = 0

/-- Discrete execution specification of Algorithm 1 with Section 4.1's single-atom advance
(`main.tex:689-692`, `main.tex:790-800`) on a finite support `D : DiscreteSupportInIoc μ a b K`:
each non-terminal right endpoint $b_k$ ($k + 1 < n$) equals a support point $z_{\mathrm{idx}(k)}$
with $\mathrm{idx}(k) + 1 < K$ such that moving to the next support atom $z_{\mathrm{idx}(k) + 1}$
exceeds tolerance: $B(a_k, z_{\mathrm{idx}(k) + 1}) > \varepsilon$ (which holds both in the
standard greedy step and in the single-atom advance fallback). -/
structure IsDiscreteAlgorithmOutput (B : ℝ → ℝ → ℝ) {μ : Measure ℝ} {a b : ℝ} {K : ℕ}
    (D : DiscreteSupportInIoc μ a b K) (ε : ℝ) {n : ℕ} (P : IntervalPartition a b n) where
  /-- Selected support index `idx k` for each non-terminal step `k.1 + 1 < n`. -/
  idx : ∀ k : Fin n, k.1 + 1 < n → Fin K
  /-- Each non-terminal step leaves at least one remaining support atom (`idx < K - 1`). -/
  idx_succ_lt : ∀ (k : Fin n) (hk : k.1 + 1 < n), (idx k hk).1 + 1 < K
  /-- Each non-terminal right endpoint equals `D.pts (idx k hk)`. -/
  rightEnd_eq : ∀ (k : Fin n) (hk : k.1 + 1 < n), P.rightEnd k = D.pts (idx k hk)
  /-- Advancing to the next support atom `D.pts ⟨idx + 1, ...⟩` exceeds `ε` (`main.tex:799`). -/
  next_gt_eps : ∀ (k : Fin n) (hk : k.1 + 1 < n),
    ε < B (P.leftEnd k) (D.pts ⟨(idx k hk).1 + 1, idx_succ_lt k hk⟩)

private theorem discrete_breakpoints_le_general {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    {n : ℕ} (P : IntervalPartition a b n)
    (hdisc : IsDiscreteAlgorithmOutput
      (fun x y ↦ μ.real (Set.Ioc x y) * ((y - x) / (4 * M))) D ε P) :
    (n : ℝ) ≤ (1 + μ.real (Set.Ioc a b)) / (2 * Real.sqrt M) *
      Real.sqrt ((b - a) / ε) + 1 := by
  have hab : 0 < b - a := sub_pos.mpr P.left_lt_right
  set prob := μ.real (Set.Ioc a b)
  let nextPt : ∀ k : Fin n, k.1 + 1 < n → ℝ :=
    fun k hk ↦ D.pts ⟨(hdisc.idx k hk).1 + 1, hdisc.idx_succ_lt k hk⟩
  have hnext_gt : ∀ (k : Fin n) (hk : k.1 + 1 < n), P.rightEnd k < nextPt k hk := by
    intro k hk
    rw [hdisc.rightEnd_eq k hk]
    exact D.strictMono (by rw [Fin.lt_def]; dsimp; omega)
  have hnext_le_succ : ∀ (k : Fin n) (hk : k.1 + 1 < n),
      nextPt k hk ≤ P.rightEnd ⟨k.1 + 1, hk⟩ := by
    intro k hk
    by_cases hk2 : k.1 + 2 < n
    · have hk1 : (⟨k.1 + 1, hk⟩ : Fin n).1 + 1 < n := hk2
      rw [hdisc.rightEnd_eq ⟨k.1 + 1, hk⟩ hk1]
      have hlt_pts : D.pts (hdisc.idx k hk) < D.pts (hdisc.idx ⟨k.1 + 1, hk⟩ hk1) := by
        rw [← hdisc.rightEnd_eq k hk, ← hdisc.rightEnd_eq ⟨k.1 + 1, hk⟩ hk1]
        have heq_end : P.rightEnd k = P.leftEnd ⟨k.1 + 1, hk⟩ := by
          rw [P.rightEnd_def, P.leftEnd_def]; congr 1
        rw [heq_end]
        exact P.leftEnd_lt_rightEnd ⟨k.1 + 1, hk⟩
      have hidx_lt : hdisc.idx k hk < hdisc.idx ⟨k.1 + 1, hk⟩ hk1 :=
        D.strictMono.lt_iff_lt.mp hlt_pts
      exact D.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hidx_lt)
    · have hlast_idx : (⟨k.1 + 1, hk⟩ : Fin n) =
          ⟨n - 1, Nat.sub_lt P.one_le Nat.zero_lt_one⟩ := by
        ext; dsimp; omega
      rw [hlast_idx, P.rightEnd_last]
      have hle_K : (⟨(hdisc.idx k hk).1 + 1, hdisc.idx_succ_lt k hk⟩ : Fin K) ≤
          ⟨K - 1, Nat.sub_lt D.one_le Nat.zero_lt_one⟩ := by
        rw [Fin.le_def]; dsimp; exact Nat.le_sub_one_of_lt (hdisc.idx_succ_lt k hk)
      exact (D.strictMono.monotone hle_K).trans D.right_le
  set p : Fin n → ℝ := fun k ↦
    if hk : k.1 + 1 < n then μ.real (Set.Ioc (P.leftEnd k) (nextPt k hk)) else 0
  set r : Fin n → ℝ := fun k ↦
    if hk : k.1 + 1 < n then (nextPt k hk - P.leftEnd k) / (b - a) else 0
  have hp_bound : ∀ (k : Fin n) (hk : k.1 + 1 < n),
      p k ≤ μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) +
        μ.real (Set.Ioc (P.leftEnd ⟨k.1 + 1, hk⟩) (P.rightEnd ⟨k.1 + 1, hk⟩)) := by
    intro k hk
    dsimp [p]
    simp only [hk, ↓reduceDIte]
    have heq_end : P.rightEnd k = P.leftEnd ⟨k.1 + 1, hk⟩ := by
      rw [P.rightEnd_def, P.leftEnd_def]; congr 1
    have hsub_union : Set.Ioc (P.leftEnd k) (nextPt k hk) ⊆
        Set.Ioc (P.leftEnd k) (P.rightEnd ⟨k.1 + 1, hk⟩) :=
      Set.Ioc_subset_Ioc_right (hnext_le_succ k hk)
    have hunion : Set.Ioc (P.leftEnd k) (P.rightEnd ⟨k.1 + 1, hk⟩) =
        Set.Ioc (P.leftEnd k) (P.rightEnd k) ∪
          Set.Ioc (P.leftEnd ⟨k.1 + 1, hk⟩) (P.rightEnd ⟨k.1 + 1, hk⟩) := by
      rw [← heq_end]
      exact (Set.Ioc_union_Ioc_eq_Ioc (P.leftEnd_lt_rightEnd k).le
        (heq_end ▸ (P.leftEnd_lt_rightEnd ⟨k.1 + 1, hk⟩).le)).symm
    calc
      μ.real (Set.Ioc (P.leftEnd k) (nextPt k hk))
          ≤ μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd ⟨k.1 + 1, hk⟩)) :=
            measureReal_mono hsub_union (measure_ne_top μ _)
      _ = μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) +
            μ.real (Set.Ioc (P.leftEnd ⟨k.1 + 1, hk⟩) (P.rightEnd ⟨k.1 + 1, hk⟩)) := by
            rw [hunion, measureReal_union
              (heq_end ▸ Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have hr_bound : ∀ (k : Fin n) (hk : k.1 + 1 < n),
      r k ≤ (P.rightEnd k - P.leftEnd k) / (b - a) +
        (P.rightEnd ⟨k.1 + 1, hk⟩ - P.leftEnd ⟨k.1 + 1, hk⟩) / (b - a) := by
    intro k hk
    dsimp [r]
    simp only [hk, ↓reduceDIte]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hab.le
    have heq_end : P.rightEnd k = P.leftEnd ⟨k.1 + 1, hk⟩ := by
      rw [P.rightEnd_def, P.leftEnd_def]; congr 1
    linarith [hnext_le_succ k hk]
  have hsum_shift : ∀ f : Fin n → ℝ, (∀ k : Fin n, 0 ≤ f k) →
      ∑ k : Fin n with k.1 + 1 < n, (f k + if hk : k.1 + 1 < n then f ⟨k.1 + 1, hk⟩ else 0) ≤
        2 * ∑ k : Fin n, f k := by
    intro f hf
    rw [Finset.sum_add_distrib, two_mul]
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ ↦ hf k)
    · let S_nt : Finset (Fin n) := {k : Fin n | k.1 + 1 < n}
      have hinj : ∑ k ∈ S_nt, (if hk : k.1 + 1 < n then f ⟨k.1 + 1, hk⟩ else 0) =
          ∑ j ∈ Finset.image (fun k : {k : Fin n // k.1 + 1 < n} ↦ (⟨k.1.1 + 1, k.2⟩ : Fin n))
            Finset.univ, f j := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ by
          apply Subtype.ext; ext; have := congrArg Fin.val hxy; dsimp at this; omega)]
        rw [← Finset.sum_attach (s := S_nt)]
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun x _ y _ hxy ↦ Subtype.ext (by
            have := congrArg Fin.val (congrArg Subtype.val hxy)
            ext; exact this))
          (fun y _ ↦ ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩)
          (fun x _ ↦ ?_)
        have hx2 := (Finset.mem_filter.mp x.2).2
        simp only [hx2, ↓reduceDIte]
      rw [hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ ↦ hf k)
  have hsum_pr : ∑ k : Fin n with k.1 + 1 < n, (p k + r k) ≤ 2 * (1 + prob) := by
    rw [Finset.sum_add_distrib]
    have hp_sum : ∑ k : Fin n with k.1 + 1 < n, p k ≤ 2 * prob := by
      calc
        ∑ k : Fin n with k.1 + 1 < n, p k
            ≤ ∑ k : Fin n with k.1 + 1 < n,
                (μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) +
                  if hk : k.1 + 1 < n then
                    μ.real (Set.Ioc (P.leftEnd ⟨k.1 + 1, hk⟩) (P.rightEnd ⟨k.1 + 1, hk⟩))
                  else 0) := by
              refine Finset.sum_le_sum (fun k hk_mem ↦ ?_)
              have hk : k.1 + 1 < n := (Finset.mem_filter.mp hk_mem).2
              have hle := hp_bound k hk
              change p k ≤ μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) + _ at hle
              simp only [hk, ↓reduceDIte]
              exact hle
        _ ≤ 2 * ∑ k : Fin n, μ.real (Set.Ioc (P.leftEnd k) (P.rightEnd k)) :=
              hsum_shift _ (fun _ ↦ measureReal_nonneg)
        _ ≤ 2 * prob := mul_le_mul_of_nonneg_left (sum_inner_prob_le P Finset.univ) zero_le_two
    have hr_sum : ∑ k : Fin n with k.1 + 1 < n, r k ≤ 2 * 1 := by
      calc
        ∑ k : Fin n with k.1 + 1 < n, r k
            ≤ ∑ k : Fin n with k.1 + 1 < n,
                ((P.rightEnd k - P.leftEnd k) / (b - a) +
                  if hk : k.1 + 1 < n then
                    (P.rightEnd ⟨k.1 + 1, hk⟩ - P.leftEnd ⟨k.1 + 1, hk⟩) / (b - a)
                  else 0) := by
              refine Finset.sum_le_sum (fun k hk_mem ↦ ?_)
              have hk : k.1 + 1 < n := (Finset.mem_filter.mp hk_mem).2
              have hle := hr_bound k hk
              change r k ≤ (P.rightEnd k - P.leftEnd k) / (b - a) + _ at hle
              simp only [hk, ↓reduceDIte]
              exact hle
        _ ≤ 2 * ∑ k : Fin n, (P.rightEnd k - P.leftEnd k) / (b - a) :=
              hsum_shift _ (fun k ↦ div_nonneg (sub_nonneg.mpr (P.leftEnd_lt_rightEnd k).le) hab.le)
        _ = 2 * 1 := by
              rw [← Finset.sum_div, sum_inner_length_eq P, div_self (ne_of_gt hab)]
    linarith
  have hprod : ∀ k : Fin n, k.1 + 1 < n → 4 * M * ε / (b - a) ≤ p k * r k := by
    intro k hk
    dsimp [p, r]
    simp only [hk, ↓reduceDIte]
    have hgt := (hdisc.next_gt_eps k hk).le
    have hcalc : μ.real (Set.Ioc (P.leftEnd k) (nextPt k hk)) *
        ((nextPt k hk - P.leftEnd k) / (b - a)) =
        4 * M * (μ.real (Set.Ioc (P.leftEnd k) (nextPt k hk)) *
          ((nextPt k hk - P.leftEnd k) / (4 * M))) / (b - a) := by
      field_simp [ne_of_gt hab, ne_of_gt hM]
    rw [hcalc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgt (by linarith)) hab.le
  have hbound := breakpoints_le_of_step_product P hε hM p r
    (fun k hk ↦ by
      change 0 ≤ if hk : k.1 + 1 < n then μ.real (Set.Ioc (P.leftEnd k) (nextPt k hk)) else 0
      simp only [hk, ↓reduceDIte]; exact measureReal_nonneg)
    (fun k hk ↦ by
      change 0 ≤ if hk : k.1 + 1 < n then (nextPt k hk - P.leftEnd k) / (b - a) else 0
      simp only [hk, ↓reduceDIte]
      exact div_nonneg (sub_nonneg.mpr ((P.leftEnd_lt_rightEnd k).trans (hnext_gt k hk)).le) hab.le)
    hsum_pr hprod
  have hrew : 2 * (1 + prob) / (4 * Real.sqrt M) = (1 + prob) / (2 * Real.sqrt M) := by
    have hsqrt_ne : Real.sqrt M ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM)
    field_simp [hsqrt_ne]
    ring
  rwa [hrew] at hbound

/-- Theorem 4.4 (`\label{theorem_discrete}`, `main.tex:780`), case $B = B_{1/4}$:
$n \le \frac{1 + P}{2} \sqrt{\frac{b - a}{\varepsilon}} + 1 \le
\sqrt{\frac{b - a}{\varepsilon}} + 1$. -/
theorem discrete_breakpoints_le_boundQuarter {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (P : IntervalPartition a b n)
    (hdisc : IsDiscreteAlgorithmOutput (boundQuarter μ) D ε P) :
    let prob := μ.real (Set.Ioc a b)
    (n : ℝ) ≤ (1 + prob) / 2 * Real.sqrt ((b - a) / ε) + 1 ∧
      (1 + prob) / 2 * Real.sqrt ((b - a) / ε) + 1 ≤ Real.sqrt ((b - a) / ε) + 1 := by
  intro prob
  have hfn : (fun x y ↦ μ.real (Set.Ioc x y) * ((y - x) / (4 * (1 : ℝ)))) = boundQuarter μ := by
    ext x y; rw [boundQuarter_def]; ring
  have hb1 := discrete_breakpoints_le_general D hε zero_lt_one P (hfn.symm ▸ hdisc)
  rw [Real.sqrt_one, mul_one] at hb1
  have hprob_le : prob ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
  refine ⟨hb1, ?_⟩
  have hcoeff : (1 + prob) / 2 ≤ 1 := by linarith
  nlinarith [Real.sqrt_nonneg ((b - a) / ε)]

/-- Theorem 4.4 (`\label{theorem_discrete}`, `main.tex:780`), case $B = B_{1/8}$:
$n \le \frac{1 + P}{2\sqrt{2}} \sqrt{\frac{b - a}{\varepsilon}} + 1 \le
\frac{1}{\sqrt{2}} \sqrt{\frac{b - a}{\varepsilon}} + 1$. -/
theorem discrete_breakpoints_le_boundEighth {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (P : IntervalPartition a b n)
    (hdisc : IsDiscreteAlgorithmOutput (boundEighth μ) D ε P) :
    let prob := μ.real (Set.Ioc a b)
    (n : ℝ) ≤ (1 + prob) / (2 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) + 1 ∧
      (1 + prob) / (2 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) + 1 ≤
        (1 / Real.sqrt 2) * Real.sqrt ((b - a) / ε) + 1 := by
  intro prob
  have hfn : (fun x y ↦ μ.real (Set.Ioc x y) * ((y - x) / (4 * (2 : ℝ)))) = boundEighth μ := by
    ext x y; rw [boundEighth_def]; ring
  have hb1 := discrete_breakpoints_le_general D hε zero_lt_two P (hfn.symm ▸ hdisc)
  have hprob_le : prob ≤ 1 :=
    (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
  refine ⟨hb1, ?_⟩
  have hden_pos : 0 < 2 * Real.sqrt 2 := mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two)
  have hcoeff : (1 + prob) / (2 * Real.sqrt 2) ≤ 1 / Real.sqrt 2 := by
    have h1 : (1 + prob) / (2 * Real.sqrt 2) ≤ 2 / (2 * Real.sqrt 2) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have h2 : (2 : ℝ) / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 := by ring
    linarith
  have hmul : (1 + prob) / (2 * Real.sqrt 2) * Real.sqrt ((b - a) / ε) ≤
      (1 / Real.sqrt 2) * Real.sqrt ((b - a) / ε) :=
    mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
  linarith

/-- Theorem 4.4 (`\label{theorem_discrete}`, `main.tex:780`), case $B = B_{\mathrm{exact}}$:
since $B_{\mathrm{exact}}(x, y) \le B_{1/4}(x, y)$ on every cell, any discrete execution of
Algorithm $B_{\mathrm{exact}}$ satisfies $n \le \frac{1 + P}{2} \sqrt{\frac{b - a}{\varepsilon}} + 1
\le \sqrt{\frac{b - a}{\varepsilon}} + 1$. -/
theorem discrete_breakpoints_le_boundExact {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (P : IntervalPartition a b n)
    (hdisc : IsDiscreteAlgorithmOutput (boundExact μ) D ε P) :
    let prob := μ.real (Set.Ioc a b)
    (n : ℝ) ≤ (1 + prob) / 2 * Real.sqrt ((b - a) / ε) + 1 ∧
      (1 + prob) / 2 * Real.sqrt ((b - a) / ε) + 1 ≤ Real.sqrt ((b - a) / ε) + 1 := by
  have hdisc_q : IsDiscreteAlgorithmOutput (boundQuarter μ) D ε P :=
    { idx := hdisc.idx
      idx_succ_lt := hdisc.idx_succ_lt
      rightEnd_eq := hdisc.rightEnd_eq
      next_gt_eps := fun k hk ↦ by
        have hgt := hdisc.next_gt_eps k hk
        let z := D.pts ⟨(hdisc.idx k hk).1 + 1, hdisc.idx_succ_lt k hk⟩
        have hak_lt_z : P.leftEnd k < z :=
          (P.leftEnd_lt_rightEnd k).trans
            (hdisc.rightEnd_eq k hk ▸ D.strictMono (by rw [Fin.lt_def]; dsimp; omega))
        by_cases hpos : 0 < μ.real (Set.Ioc (P.leftEnd k) z)
        · exact hgt.trans_le (boundExact_le_boundQuarter hμ hak_lt_z hpos)
        · exfalso
          have hk0 : μ.real (Set.Ioc (P.leftEnd k) z) = 0 :=
            le_antisymm (not_lt.mp hpos) measureReal_nonneg
          have hm0 : μ (Set.Ioc (P.leftEnd k) z) = 0 := by
            rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hk0
            exact hk0.resolve_right (measure_ne_top μ _)
          have hex0 : boundExact μ (P.leftEnd k) z ≤ 0 := by
            rw [boundExact_def, intervalError_def]
            refine csSup_le ((Set.nonempty_Ioc.mpr hak_lt_z).image _) ?_
            rintro _ ⟨s, _, rfl⟩
            simp [hk0, setIntegral_measure_zero _ hm0]
          linarith }
  exact discrete_breakpoints_le_boundQuarter D hε P hdisc_q

private structure DiscreteStepSpec (B : ℝ → ℝ → ℝ) {K : ℕ} (pts : Fin K → ℝ) (ε a b : ℝ)
    {n : ℕ} (P : IntervalPartition a b n) where
  idx : ∀ k : Fin n, k.1 + 1 < n → Fin K
  idx_succ_lt : ∀ (k : Fin n) (hk : k.1 + 1 < n), (idx k hk).1 + 1 < K
  rightEnd_eq : ∀ (k : Fin n) (hk : k.1 + 1 < n), P.rightEnd k = pts (idx k hk)
  next_gt_eps : ∀ (k : Fin n) (hk : k.1 + 1 < n),
    ε < B (P.leftEnd k) (pts ⟨(idx k hk).1 + 1, idx_succ_lt k hk⟩)

private lemma exists_discreteStepSpec_of_pts {K : ℕ} (B : ℝ → ℝ → ℝ) (pts : Fin K → ℝ)
    (hmono : StrictMono pts) {a b ε : ℝ} (hleft : ∀ i : Fin K, a < pts i)
    (hright : ∀ i : Fin K, pts i ≤ b)
    (h_same_if_no_atom : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      (∀ i : Fin K, ¬ (v < pts i ∧ pts i ≤ b)) → B u b = B u v) :
    ∀ (r : ℕ) (_hr : r ≤ K) (u : ℝ),
      a ≤ u →
      (∀ i : Fin K, i.1 < K - r → pts i ≤ u) →
      (∀ i : Fin K, K - r ≤ i.1 → u < pts i) →
      u < b →
      ∃ (n : ℕ) (P : IntervalPartition u b n), Nonempty (DiscreteStepSpec B pts ε u b P) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro _hr u hau hle_u hgt_u hub
    let rem : Finset (Fin K) := {i : Fin K | K - r ≤ i.1 ∧ i.1 + 1 < K}
    by_cases hdone : B u b ≤ ε ∨ rem = ∅
    · refine ⟨1, {
        one_le := le_rfl
        breakpoints := ![u, b]
        strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simpa using hub
        left_eq := rfl
        right_eq := rfl }, ⟨{
        idx := fun k hk ↦ absurd hk (by omega)
        idx_succ_lt := fun k hk ↦ absurd hk (by omega)
        rightEnd_eq := fun k hk ↦ absurd hk (by omega)
        next_gt_eps := fun k hk ↦ absurd hk (by omega) }⟩⟩
    · push Not at hdone
      obtain ⟨hB_gt, hrem_ne⟩ := hdone
      have hrem_nonempty : rem.Nonempty := hrem_ne
      let valid : Finset (Fin K) := rem.filter (fun i ↦ B u (pts i) ≤ ε)
      let idx0 : Fin K :=
        if hv : valid.Nonempty then valid.max' hv else rem.min' hrem_nonempty
      have hidx0_rem : idx0 ∈ rem := by
        dsimp [idx0]
        split_ifs with hv
        · exact (Finset.mem_filter.mp (Finset.max'_mem valid hv)).1
        · exact Finset.min'_mem rem hrem_nonempty
      have hidx0_mem_ge : K - r ≤ idx0.1 := (Finset.mem_filter.mp hidx0_rem).2.1
      have hidx0_succ_lt : idx0.1 + 1 < K := (Finset.mem_filter.mp hidx0_rem).2.2
      have hidx0_lt_b : pts idx0 < b := by
        have hsucc_le := hright ⟨idx0.1 + 1, hidx0_succ_lt⟩
        have hlt_succ : pts idx0 < pts ⟨idx0.1 + 1, hidx0_succ_lt⟩ :=
          hmono (by rw [Fin.lt_def]; dsimp; omega)
        exact hlt_succ.trans_le hsucc_le
      have hu_lt_idx0 : u < pts idx0 := hgt_u idx0 hidx0_mem_ge
      let nextIdx : Fin K := ⟨idx0.1 + 1, hidx0_succ_lt⟩
      have hnext_gt_eps : ε < B u (pts nextIdx) := by
        by_contra hle_next
        push Not at hle_next
        by_cases hnext_succ : nextIdx.1 + 1 < K
        · have hnext_rem : nextIdx ∈ rem :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [nextIdx]; omega, hnext_succ⟩
          have hnext_val : nextIdx ∈ valid := Finset.mem_filter.mpr ⟨hnext_rem, hle_next⟩
          have hv : valid.Nonempty := ⟨nextIdx, hnext_val⟩
          have hle_max : nextIdx ≤ valid.max' hv := Finset.le_max' valid nextIdx hnext_val
          have hidx0_eq : idx0 = valid.max' hv := by
            dsimp [idx0]; simp only [hv, ↓reduceDIte]
          rw [← hidx0_eq, Fin.le_def] at hle_max
          dsimp [nextIdx] at hle_max
          omega
        · have hno_more : ∀ i : Fin K, ¬ (pts nextIdx < pts i ∧ pts i ≤ b) := by
            intro i ⟨hi_gt, _⟩
            have hi_lt : nextIdx < i := hmono.lt_iff_lt.mp hi_gt
            rw [Fin.lt_def] at hi_lt
            omega
          have heq_b : B u b = B u (pts nextIdx) :=
            h_same_if_no_atom hau
              (hu_lt_idx0.trans (hmono (by rw [Fin.lt_def]; dsimp [nextIdx]; omega))).le
              (hright nextIdx) hno_more
          rw [← heq_b] at hle_next
          exact absurd hle_next (not_le.mpr hB_gt)
      let r' : ℕ := K - (idx0.1 + 1)
      have hr'_lt : r' < r := by dsimp [r']; omega
      have hr'_le : r' ≤ K := Nat.sub_le _ _
      have hK_sub : K - r' = idx0.1 + 1 := by dsimp [r']; omega
      have hle_u' : ∀ i : Fin K, i.1 < K - r' → pts i ≤ pts idx0 := by
        intro i hi
        rw [hK_sub] at hi
        exact hmono.monotone (by rw [Fin.le_def]; omega)
      have hgt_u' : ∀ i : Fin K, K - r' ≤ i.1 → pts idx0 < pts i := by
        intro i hi
        rw [hK_sub] at hi
        exact hmono (by rw [Fin.lt_def]; omega)
      obtain ⟨n', P', ⟨hspec'⟩⟩ :=
        ih r' hr'_lt hr'_le (pts idx0) (hleft idx0).le hle_u' hgt_u' hidx0_lt_b
      let P : IntervalPartition u b (n' + 1) :=
        { one_le := Nat.le_add_left 1 n'
          breakpoints := Fin.cons u P'.breakpoints
          strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp [P'.left_eq, hu_lt_idx0]
            · simpa using P'.strictMono Fin.castSucc_lt_succ
          left_eq := rfl
          right_eq := by
            change Fin.cons (α := fun _ ↦ ℝ) u P'.breakpoints (Fin.last n').succ = b
            rw [Fin.cons_succ]
            exact P'.right_eq }
      let idxFn : ∀ k : Fin (n' + 1), k.1 + 1 < n' + 1 → Fin K := fun k hk ↦
        match k, hk with
        | ⟨0, _⟩, _ => idx0
        | ⟨j + 1, hj⟩, hkj => hspec'.idx ⟨j, Nat.succ_lt_succ_iff.mp hj⟩
            (Nat.succ_lt_succ_iff.mp hkj)
      refine ⟨n' + 1, P, ⟨{
        idx := idxFn
        idx_succ_lt := fun k hk ↦ by
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
          · exact hidx0_succ_lt
          · exact hspec'.idx_succ_lt j (by simp at hk; omega)
        rightEnd_eq := fun k hk ↦ by
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
          · rw [P.rightEnd_def]
            change Fin.cons (α := fun _ ↦ ℝ) u P'.breakpoints 1 = pts idx0
            rw [Fin.cons_one]
            exact P'.left_eq
          · have hre : P.rightEnd j.succ = P'.rightEnd j := by
              rw [P.rightEnd_def, P'.rightEnd_def]; rfl
            rw [hre]
            exact hspec'.rightEnd_eq j (by simp at hk; omega)
        next_gt_eps := fun k hk ↦ by
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
          · have hle0 : P.leftEnd 0 = u := by rw [P.leftEnd_def]; rfl
            rw [hle0]
            exact hnext_gt_eps
          · have hle_j : P.leftEnd j.succ = P'.leftEnd j := by
              rw [P.leftEnd_def, P'.leftEnd_def]; rfl
            rw [hle_j]
            exact hspec'.next_gt_eps j (by simp at hk; omega) }⟩⟩

private lemma measureReal_Ioc_eq_of_no_atoms {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b u v : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) (hno : ∀ i : Fin K, ¬ (v < D.pts i ∧ D.pts i ≤ b)) :
    μ.real (Set.Ioc u b) = μ.real (Set.Ioc u v) := by
  have hunion : Set.Ioc u b = Set.Ioc u v ∪ Set.Ioc v b :=
    (Set.Ioc_union_Ioc_eq_Ioc huv hvb).symm
  have hsub : Set.Ioc v b ⊆ Set.Ioc a b \ Set.range D.pts := by
    intro x hx
    refine ⟨⟨lt_of_le_of_lt hau (lt_of_le_of_lt huv hx.1), hx.2⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact hno i hx
  have hzero : μ (Set.Ioc v b) = 0 := measure_mono_null hsub D.compl_zero
  have hm0 : μ.real (Set.Ioc v b) = 0 := by
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  rw [hunion, measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, hm0,
    add_zero]

private lemma setIntegral_Ioc_eq_of_no_atoms {μ : Measure ℝ}
    {a b u v : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) (hno : ∀ i : Fin K, ¬ (v < D.pts i ∧ D.pts i ≤ b))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc u b) μ) :
    ∫ x in Set.Ioc u b, g x ∂μ = ∫ x in Set.Ioc u v, g x ∂μ := by
  have hsub : Set.Ioc v b ⊆ Set.Ioc a b \ Set.range D.pts := by
    intro x hx
    refine ⟨⟨lt_of_le_of_lt hau (lt_of_le_of_lt huv hx.1), hx.2⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact hno i hx
  have hzero : μ (Set.Ioc v b) = 0 := measure_mono_null hsub D.compl_zero
  have hunion : Set.Ioc u b = Set.Ioc u v ∪ Set.Ioc v b :=
    (Set.Ioc_union_Ioc_eq_Ioc huv hvb).symm
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg.mono_set (Set.Ioc_subset_Ioc_right hvb))
    (hg.mono_set (Set.Ioc_subset_Ioc_left huv)),
    setIntegral_measure_zero _ hzero, add_zero]

/-- Constructive termination and existence of `IsDiscreteAlgorithmOutput` on any finite support
`D : DiscreteSupportInIoc μ a b K` when `B u b = B u v` whenever `(v, b]` contains no support
atom (`main.tex:689-692`). -/
theorem exists_discreteAlgorithmOutput {μ : Measure ℝ}
    (B : ℝ → ℝ → ℝ) {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) (ε : ℝ)
    (h_same : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      (∀ i : Fin K, ¬ (v < D.pts i ∧ D.pts i ≤ b)) → B u b = B u v) :
    ∃ (n : ℕ) (P : IntervalPartition a b n), Nonempty (IsDiscreteAlgorithmOutput B D ε P) := by
  have hleft : ∀ i : Fin K, a < D.pts i := fun i ↦
    D.left_lt.trans_le (D.strictMono.monotone (Fin.le_def.mpr (Nat.zero_le _)))
  have hright : ∀ i : Fin K, D.pts i ≤ b := fun i ↦
    (D.strictMono.monotone (by
      rw [Fin.le_def]; dsimp; exact Nat.le_sub_one_of_lt i.isLt :
        i ≤ ⟨K - 1, Nat.sub_lt D.one_le Nat.zero_lt_one⟩)).trans D.right_le
  have hab : a < b :=
    D.left_lt.trans_le ((D.strictMono.monotone (by
      rw [Fin.le_def]; dsimp
      exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one D.one_le) :
        (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one D.one_le⟩ : Fin K) ≤
          ⟨K - 1, Nat.sub_lt D.one_le Nat.zero_lt_one⟩)).trans D.right_le)
  obtain ⟨n, P, ⟨hspec⟩⟩ := exists_discreteStepSpec_of_pts B D.pts D.strictMono hleft hright
    h_same K le_rfl a le_rfl (fun i hi ↦ absurd hi (by omega))
    (fun i _ ↦ hleft i) hab
  exact ⟨n, P, ⟨{
    idx := hspec.idx
    idx_succ_lt := hspec.idx_succ_lt
    rightEnd_eq := hspec.rightEnd_eq
    next_gt_eps := hspec.next_gt_eps }⟩⟩

private lemma bddAbove_intervalError_image_disc {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (u v : ℝ) :
    BddAbove ((fun s ↦ μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
      ∫ x in Set.Ioc u v, min s x ∂μ) '' Set.Ioc u v) := by
  refine ⟨μ.real (Set.Ioc u v) * (|v| + |cellMean μ (Set.Ioc u v)|) +
    ∫ x in Set.Ioc u v, (|u| + |v| + |x|) ∂μ, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 : μ.real (Set.Ioc u v) * min t (cellMean μ (Set.Ioc u v)) ≤
      μ.real (Set.Ioc u v) * (|v| + |cellMean μ (Set.Ioc u v)|) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (le_add_of_nonneg_of_le (abs_nonneg _) (le_abs_self _))) measureReal_nonneg
  have h2 : -(∫ x in Set.Ioc u v, min t x ∂μ) ≤
      ∫ x in Set.Ioc u v, (|u| + |v| + |x|) ∂μ := by
    rw [← integral_neg]
    refine setIntegral_mono_on (integrable_min_const hμ t).neg.integrableOn
      ((integrable_const (|u| + |v|)).add hμ.abs).integrableOn measurableSet_Ioc
      fun x _ ↦ ?_
    have hmin_ge : -(|u| + |v| + |x|) ≤ min t x := le_min
      (by linarith [neg_abs_le u, ht.1, abs_nonneg v, abs_nonneg x])
      (by linarith [neg_abs_le x, abs_nonneg u, abs_nonneg v])
    linarith
  linarith

/-- Existence of a discrete Algorithm 1 output for $B = B_{\mathrm{exact}}$ (`main.tex:689`). -/
theorem exists_discreteAlgorithmOutput_boundExact {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) (ε : ℝ) :
    ∃ (n : ℕ) (P : IntervalPartition a b n),
      Nonempty (IsDiscreteAlgorithmOutput (boundExact μ) D ε P) := by
  refine exists_discreteAlgorithmOutput (boundExact μ) D ε ?_
  intro u v hau huv hvb hno
  rw [boundExact_def, boundExact_def, intervalError_def, intervalError_def]
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hμ
  have hm_eq : μ.real (Set.Ioc u b) = μ.real (Set.Ioc u v) :=
    measureReal_Ioc_eq_of_no_atoms D hau huv hvb hno
  have hc_eq : cellMean μ (Set.Ioc u b) = cellMean μ (Set.Ioc u v) := by
    rw [cellMean_def, cellMean_def, hm_eq,
      setIntegral_Ioc_eq_of_no_atoms D hau huv hvb hno hint_id.integrableOn]
  have hint_fn : ∀ s : ℝ, μ.real (Set.Ioc u b) * min s (cellMean μ (Set.Ioc u b)) -
      ∫ x in Set.Ioc u b, min s x ∂μ =
      μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
        ∫ x in Set.Ioc u v, min s x ∂μ := by
    intro s
    rw [hm_eq, hc_eq,
      setIntegral_Ioc_eq_of_no_atoms D hau huv hvb hno (integrable_min_const hμ s).integrableOn]
  simp_rw [hint_fn]
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · rw [Set.Ioc_self, image_empty, Real.sSup_empty]
    rcases eq_or_lt_of_le hvb with rfl | hub_lt
    · rw [Set.Ioc_self, image_empty, Real.sSup_empty]
    · refine le_antisymm ?_ ?_
      · refine csSup_le ((Set.nonempty_Ioc.mpr hub_lt).image _) ?_
        rintro _ ⟨s, _, rfl⟩
        simp
      · refine le_csSup_of_le ?_ ⟨b, right_mem_Ioc.mpr hub_lt, rfl⟩ ?_
        · refine ⟨0, ?_⟩
          rintro _ ⟨s, _, rfl⟩
          simp
        · simp
  · have hbdd_ub : BddAbove ((fun s ↦ μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
        ∫ x in Set.Ioc u v, min s x ∂μ) '' Set.Ioc u b) := by
      obtain ⟨M, hM⟩ := bddAbove_intervalError_image_disc hμ u v
      refine ⟨max M 0, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsv : s ≤ v
      · exact (hM ⟨s, ⟨hs.1, hsv⟩, rfl⟩).trans (le_max_left _ _)
      · push Not at hsv
        have hzero_val : μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
            ∫ x in Set.Ioc u v, min s x ∂μ = 0 := by
          have hint_eq : ∫ x in Set.Ioc u v, min s x ∂μ = ∫ x in Set.Ioc u v, x ∂μ :=
            setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ min_eq_right (hx.2.trans hsv.le)
          rw [hint_eq]
          by_cases hpos : 0 < μ.real (Set.Ioc u v)
          · have hcm := (lt_cellMean_Ioc_and_le hμ hpos).2
            rw [min_eq_right (hcm.trans hsv.le), cellMean_def, mul_inv_cancel_left₀ (ne_of_gt hpos),
              sub_self]
          · have hk0 : μ.real (Set.Ioc u v) = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
            have hm0 : μ (Set.Ioc u v) = 0 := by
              rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hk0
              exact hk0.resolve_right (measure_ne_top μ _)
            simp [hk0, setIntegral_measure_zero _ hm0]
        change μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
          ∫ x in Set.Ioc u v, min s x ∂μ ≤ max M 0
        rw [hzero_val]
        exact le_max_right _ _
    refine le_antisymm ?_ ?_
    · refine csSup_le ((Set.nonempty_Ioc.mpr (huv_lt.trans_le hvb)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsv : s ≤ v
      · exact le_csSup (bddAbove_intervalError_image_disc hμ u v) ⟨s, ⟨hs.1, hsv⟩, rfl⟩
      · push Not at hsv
        have hzero_val : μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
            ∫ x in Set.Ioc u v, min s x ∂μ = 0 := by
          have hint_eq : ∫ x in Set.Ioc u v, min s x ∂μ = ∫ x in Set.Ioc u v, x ∂μ :=
            setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ min_eq_right (hx.2.trans hsv.le)
          rw [hint_eq]
          by_cases hpos : 0 < μ.real (Set.Ioc u v)
          · have hcm := (lt_cellMean_Ioc_and_le hμ hpos).2
            rw [min_eq_right (hcm.trans hsv.le), cellMean_def, mul_inv_cancel_left₀ (ne_of_gt hpos),
              sub_self]
          · have hk0 : μ.real (Set.Ioc u v) = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
            have hm0 : μ (Set.Ioc u v) = 0 := by
              rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hk0
              exact hk0.resolve_right (measure_ne_top μ _)
            simp [hk0, setIntegral_measure_zero _ hm0]
        have hle_sup := zero_le_prob_mul_min_cellMean_sub_setIntegral_min hμ (I := Set.Ioc u v)
          measurableSet_Ioc v
        have hmem_sup := le_csSup (bddAbove_intervalError_image_disc hμ u v)
          ⟨v, right_mem_Ioc.mpr huv_lt, rfl⟩
        change μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
          ∫ x in Set.Ioc u v, min s x ∂μ ≤ _
        rw [hzero_val]
        exact hle_sup.trans hmem_sup
    · refine csSup_le ((Set.nonempty_Ioc.mpr huv_lt).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact le_csSup hbdd_ub ⟨s, ⟨hs.1, hs.2.trans hvb⟩, rfl⟩

/-- Existence of a discrete Algorithm 1 output for $B = B_{1/4}$ when the rightmost support atom
coincides with `b` (as in Section 5's discrete construction $x_K = b$). -/
theorem exists_discreteAlgorithmOutput_boundQuarter {μ : Measure ℝ}
    {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) (ε : ℝ)
    (hright_eq : D.pts ⟨K - 1, Nat.sub_lt D.one_le Nat.zero_lt_one⟩ = b) :
    ∃ (n : ℕ) (P : IntervalPartition a b n),
      Nonempty (IsDiscreteAlgorithmOutput (boundQuarter μ) D ε P) := by
  refine exists_discreteAlgorithmOutput (boundQuarter μ) D ε ?_
  intro u v _ _ hvb hno
  have hlast_le : b ≤ v := by
    by_contra hlt
    push Not at hlt
    have hk_last : (⟨K - 1, Nat.sub_lt D.one_le Nat.zero_lt_one⟩ : Fin K).1 < K :=
      Nat.sub_lt D.one_le Nat.zero_lt_one
    exact hno ⟨K - 1, hk_last⟩ ⟨hright_eq.symm ▸ hlt, hright_eq.symm ▸ le_rfl⟩
  have hvb_eq : v = b := le_antisymm hvb hlast_le
  rw [hvb_eq]

/-- Existence of a discrete Algorithm 1 output for $B = B_{1/8}$ when the rightmost support atom
coincides with `b`. -/
theorem exists_discreteAlgorithmOutput_boundEighth {μ : Measure ℝ}
    {a b : ℝ} {K : ℕ} (D : DiscreteSupportInIoc μ a b K) (ε : ℝ)
    (hright_eq : D.pts ⟨K - 1, Nat.sub_lt D.one_le Nat.zero_lt_one⟩ = b) :
    ∃ (n : ℕ) (P : IntervalPartition a b n),
      Nonempty (IsDiscreteAlgorithmOutput (boundEighth μ) D ε P) := by
  refine exists_discreteAlgorithmOutput (boundEighth μ) D ε ?_
  intro u v _ _ hvb hno
  have hlast_le : b ≤ v := by
    by_contra hlt
    push Not at hlt
    have hk_last : (⟨K - 1, Nat.sub_lt D.one_le Nat.zero_lt_one⟩ : Fin K).1 < K :=
      Nat.sub_lt D.one_le Nat.zero_lt_one
    exact hno ⟨K - 1, hk_last⟩ ⟨hright_eq.symm ▸ hlt, hright_eq.symm ▸ le_rfl⟩
  have hvb_eq : v = b := le_antisymm hvb hlast_le
  rw [hvb_eq]

/-- Section 4.1 single-atom exact error identity (`main.tex:692`): if `(u, v]` (`u < v`) has no
`μ`-mass in `(u, v)` (all mass in `(u, v]` sits at `v`), then $B_{\mathrm{exact}}(u, v) = 0$. -/
theorem boundExact_eq_zero_of_single_atom {μ : Measure ℝ} [IsFiniteMeasure μ]
    {u v : ℝ} (huv : u < v) (hno : μ (Set.Ioo u v) = 0) :
    boundExact μ u v = 0 := by
  have hunion : Set.Ioc u v = Set.Ioo u v ∪ {v} := (Set.Ioo_union_right huv).symm
  have hdisj : Disjoint (Set.Ioo u v) {v} :=
    Set.disjoint_singleton_right.mpr (fun h ↦ lt_irrefl v h.2)
  have hfin_oo : μ (Set.Ioo u v) ≠ ⊤ := measure_ne_top μ _
  have hfin_s : μ {v} ≠ ⊤ := measure_ne_top μ _
  have hm_eq : μ.real (Set.Ioc u v) = μ.real {v} := by
    rw [hunion, measureReal_union hdisj (measurableSet_singleton v) hfin_oo hfin_s,
      measureReal_def, hno, ENNReal.toReal_zero, zero_add]
  have hint_eq : ∀ g : ℝ → ℝ, ∫ x in Set.Ioc u v, g x ∂μ = μ.real {v} * g v := by
    intro g
    rw [hunion, Measure.restrict_union hdisj (measurableSet_singleton v),
      Measure.restrict_zero_set hno, zero_add,
      Measure.restrict_singleton, integral_smul_measure, integral_dirac,
      ← measureReal_def, smul_eq_mul]
  rw [boundExact_def, intervalError_def]
  have hzero_term : ∀ s ∈ Set.Ioc u v,
      μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
        ∫ x in Set.Ioc u v, min s x ∂μ = 0 := by
    intro s hs
    rw [hm_eq, hint_eq (fun x ↦ min s x)]
    by_cases hp : μ.real {v} = 0
    · simp [hp]
    · have hcm : cellMean μ (Set.Ioc u v) = v := by
        rw [cellMean_def, hm_eq, hint_eq (fun x ↦ x), inv_mul_cancel_left₀ hp]
      rw [hcm, min_eq_left hs.2]
      ring
  have himg : ((fun s ↦ μ.real (Set.Ioc u v) * min s (cellMean μ (Set.Ioc u v)) -
      ∫ x in Set.Ioc u v, min s x ∂μ) '' Set.Ioc u v) = {0} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hzero_term s hs
    · rintro rfl
      exact ⟨v, right_mem_Ioc.mpr huv, hzero_term v (right_mem_Ioc.mpr huv)⟩
  rw [himg, csSup_singleton]

end DiscreteUpperBounds

end Papers.arxiv_2309_10666
