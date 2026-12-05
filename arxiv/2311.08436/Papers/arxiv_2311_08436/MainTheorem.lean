module

/- Source paper attribution (adapted work):
   Adapted from: Ruth Raistrick, "Dependence of the coarse wiring profile on the choice of
   parameter", arXiv:2311.08436 (v1), https://arxiv.org/abs/2311.08436. Copyright (c) 2023 Ruth
   Raistrick, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2311_08436.LowerBound
public import Papers.arxiv_2311_08436.UpperBound

/-!
# Main Theorems: Parameter Dependence of the Coarse Wiring Profile

This module combines the subdivided grid constructions in `Defs`, the double-exponential and
quadratic `(f(n) - 1)`-wiring lower bounds in `LowerBound`, and the linear `f(n)`-wiring upper
bounds and finiteness theorems in `UpperBound` to establish the main results of
`arXiv:2311.08436v1`:

1. **Main quadratic-versus-linear gap for subgraphs of $\mathbb{Z}^2$**: there exist two subgraphs
   $X, Y$ of the $2$-dimensional integer grid `intGridGraph 2` (specifically
   `intGridSubgraphX paramFunc` and `intGridSubgraphY paramFunc`) such that for every $k \ge 2$, the
   evaluation set $I_k = \mathrm{indexSet}(f, k)$ is infinite and for every $n \in I_k$:
   - $\mathrm{wir}^{k-1}_{X \to Y}(n) \ge \bigl(\frac{n}{k(k+1)}\bigr)^2$ (both in $\mathbb{R}_{\ge
     0,\infty}$ and on the finite natural-number values of the wiring profile in $\mathbb{R}$), and
   - $\mathrm{wir}^k_{X \to Y}(n) \le 2n$.
2. **Pairwise parameter gap for arbitrary $k < l$**: for the same subgraphs $X, Y$ of $\mathbb{Z}^2$
   and any $1 \le k < l$, there exists an infinite subset $I \subseteq \mathbb{N}$ on which
   $\mathrm{wir}^k_{X \to Y}$ grows at least quadratically while $\mathrm{wir}^l_{X \to Y}$ grows at
   most linearly ($\le 2n$).
3. **Resolution of Barrett–Hume Question 7.8**: for every $k \in \mathbb{N}$, there exists $l > k$
   such that $\mathrm{wir}^k_{X \to Y} \not\simeq \mathrm{wir}^l_{X \to Y}$ (in $\mathbb{N} \to
   \mathbb{N}_\infty$ for all $k \in \mathbb{N}$, as well as via finite $\mathbb{N} \to \mathbb{N}$
   representatives for all $k \ge 1$).

## Main declarations

- `Papers.arxiv_2311_08436.intGridSubgraph_wiringProfile_gap_of_isParamFunc`,
  `Papers.arxiv_2311_08436.intGridSubgraph_wiringProfile_gap`: concrete quadratic lower
  bound and linear upper bound on `indexSet` for `(intGridSubgraphX f).coe` and
  `(intGridSubgraphY f).coe`.
- `Papers.arxiv_2311_08436.exists_intGridSubgraphs_wiringProfile_gap`,
  `Papers.arxiv_2311_08436.exists_intGridSubgraphs_wiringProfile_gap_nat`: existential
  main theorem on subgraphs of `intGridGraph 2` in `ℝ≥0∞`/`ℕ∞` and via finite
  `ℕ → ℕ` profile functions.
- `Papers.arxiv_2311_08436.exists_intGridSubgraphs_quadratic_vs_linear_of_lt`: pairwise
  parameter gap for all $1 \le k < l$ matching the abstract.
- `Papers.arxiv_2311_08436.not_enatAsympLE_intGridSubgraphs`,
  `Papers.arxiv_2311_08436.exists_gt_not_enatAsympEquiv_intGridSubgraphs`,
  `Papers.arxiv_2311_08436.exists_intGridSubgraphs_forall_exists_gt_not_enatAsympEquiv`,
  `Papers.arxiv_2311_08436.exists_intGridSubgraphs_forall_exists_gt_not_natAsympEquiv`:
  asymptotic non-equivalence resolving Question 7.8 of Barrett–Hume.

## Source correspondence

- `main.tex` (`arXiv:2311.08436v1`):
  - Abstract (`lines 39–41`): `exists_intGridSubgraphs_quadratic_vs_linear_of_lt`.
  - Section 1, Question 7.8 (`line 65`): `not_enatAsympLE_intGridSubgraphs`,
    `exists_gt_not_enatAsympEquiv_intGridSubgraphs`,
    `exists_intGridSubgraphs_forall_exists_gt_not_enatAsympEquiv`,
    `exists_intGridSubgraphs_forall_exists_gt_not_natAsympEquiv`.
  - Section 1 (Theorem 1.2, lines 67–72): `intGridSubgraph_wiringProfile_gap_of_isParamFunc`,
    `intGridSubgraph_wiringProfile_gap`, `exists_intGridSubgraphs_wiringProfile_gap`,
    `exists_intGridSubgraphs_wiringProfile_gap_nat`.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2311_08436

section GridSubgraphTransfer

/-- Isomorphism invariance transfers `SimpleGraph.wiringProfile` from `(intGridSubgraphX f).coe` and
`(intGridSubgraphY f).coe` to `graphX f` and `graphY f`. -/
theorem wiringProfile_intGridSubgraph_eq (k : ℕ) (f : ℕ+ → ℕ) (N : ℕ) :
    SimpleGraph.wiringProfile k (intGridSubgraphX f).coe (intGridSubgraphY f).coe N =
      SimpleGraph.wiringProfile k (graphX f) (graphY f) N :=
  wiringProfile_eq_of_iso k (graphXIsoIntGridSubgraph f).symm (graphYIsoIntGridSubgraph f).symm N

/-- Finiteness (`≠ ⊤`) of the coarse `k`-wiring profile between `(intGridSubgraphX f).coe` and
`(intGridSubgraphY f).coe` for any parameter function `f`, `k ≥ 1`, and `N : ℕ`. -/
theorem wiringProfile_intGridSubgraph_ne_top {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) :
    SimpleGraph.wiringProfile k (intGridSubgraphX f).coe (intGridSubgraphY f).coe N ≠ ⊤ := by
  rw [wiringProfile_intGridSubgraph_eq]
  exact wiringProfile_graphX_graphY_ne_top hf hk N

/-- Existence of a natural-number function `w : ℕ → ℕ` realizing the coarse `k`-wiring profile
between `(intGridSubgraphX f).coe` and `(intGridSubgraphY f).coe` for any parameter function `f` and
`k ≥ 1`. -/
theorem exists_nat_fun_wiringProfile_intGridSubgraph {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ w : ℕ → ℕ, ∀ N : ℕ,
      SimpleGraph.wiringProfile k (intGridSubgraphX f).coe (intGridSubgraphY f).coe N =
        (w N : ℕ∞) := by
  have hall : ∀ N : ℕ, ∃ m : ℕ,
      SimpleGraph.wiringProfile k (intGridSubgraphX f).coe (intGridSubgraphY f).coe N =
        (m : ℕ∞) := fun N ↦ by
    rw [wiringProfile_intGridSubgraph_eq]
    exact exists_wiringProfile_graphX_graphY_eq_natCast hf hk N
  exact ⟨fun N ↦ (hall N).choose, fun N ↦ (hall N).choose_spec⟩

end GridSubgraphTransfer

section MainGapTheorem

/-- Concrete quadratic lower bound and linear upper bound on `indexSet f k` for the integer-grid
subgraphs `intGridSubgraphX f` and `intGridSubgraphY f` associated with any parameter function `f`
and any `k ≥ 2`. -/
theorem intGridSubgraph_wiringProfile_gap_of_isParamFunc {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {k : ℕ} (hk : 2 ≤ k) :
    (indexSet f k).Infinite ∧
      ∀ n ∈ indexSet f k,
        ENNReal.ofReal (((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2) ≤
            (SimpleGraph.wiringProfile (k - 1)
              (intGridSubgraphX f).coe (intGridSubgraphY f).coe n : ℝ≥0∞) ∧
          (∃ m : ℕ,
            SimpleGraph.wiringProfile (k - 1)
                (intGridSubgraphX f).coe (intGridSubgraphY f).coe n = (m : ℕ∞) ∧
              ((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 ≤ (m : ℝ)) ∧
          SimpleGraph.wiringProfile k
              (intGridSubgraphX f).coe (intGridSubgraphY f).coe n ≤ ((2 * n : ℕ) : ℕ∞) := by
  refine ⟨infinite_indexSet hf hk, ?_⟩
  intro N hN
  obtain ⟨n, hfn, rfl⟩ := mem_indexSet_iff.mp hN
  have hfn2 : 2 ≤ f n := hfn ▸ hk
  have hk1 : 1 ≤ k - 1 := by omega
  rw [wiringProfile_intGridSubgraph_eq (k - 1), wiringProfile_intGridSubgraph_eq k]
  refine ⟨?_, ?_, ?_⟩
  · simpa [hfn] using ennreal_sq_div_volX_le_wiringProfile_pred hf hfn2
  · obtain ⟨m, hm⟩ := exists_wiringProfile_graphX_graphY_eq_natCast hf hk1 (volX f n)
    refine ⟨m, hm, ?_⟩
    have hm' : SimpleGraph.wiringProfile (f n - 1) (graphX f) (graphY f) (volX f n) = (m : ℕ∞) := by
      simpa [hfn] using hm
    simpa [hfn] using real_sq_div_volX_le_of_wiringProfile_pred_eq hf hfn2 hm'
  · simpa [hfn] using wiringProfile_apply_volX_le hf hfn2

/-- Specialization of `intGridSubgraph_wiringProfile_gap_of_isParamFunc` to the explicit canonical
parameter function `paramFunc`. -/
theorem intGridSubgraph_wiringProfile_gap {k : ℕ} (hk : 2 ≤ k) :
    (indexSet paramFunc k).Infinite ∧
      ∀ n ∈ indexSet paramFunc k,
        ENNReal.ofReal (((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2) ≤
            (SimpleGraph.wiringProfile (k - 1)
              (intGridSubgraphX paramFunc).coe (intGridSubgraphY paramFunc).coe n : ℝ≥0∞) ∧
          (∃ m : ℕ,
            SimpleGraph.wiringProfile (k - 1)
                (intGridSubgraphX paramFunc).coe (intGridSubgraphY paramFunc).coe n = (m : ℕ∞) ∧
              ((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 ≤ (m : ℝ)) ∧
          SimpleGraph.wiringProfile k
              (intGridSubgraphX paramFunc).coe (intGridSubgraphY paramFunc).coe n ≤
            ((2 * n : ℕ) : ℕ∞) :=
  intGridSubgraph_wiringProfile_gap_of_isParamFunc isParamFunc_paramFunc hk

/-- Existence of two subgraphs `X` and `Y` of the $2$-dimensional integer grid
`intGridGraph 2` such that for every `k ≥ 2`, there is an infinite subset `I_k ⊆ ℕ` on
which the `(k - 1)`-wiring profile is at least `(n / (k * (k + 1))) ^ 2` while the `k`-wiring
profile is at most `2 * n`. -/
theorem exists_intGridSubgraphs_wiringProfile_gap :
    ∃ X Y : (intGridGraph 2).Subgraph,
      ∀ k : ℕ, 2 ≤ k →
        ∃ I : Set ℕ, I.Infinite ∧
          ∀ n ∈ I,
            ENNReal.ofReal (((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2) ≤
                (SimpleGraph.wiringProfile (k - 1) X.coe Y.coe n : ℝ≥0∞) ∧
              SimpleGraph.wiringProfile k X.coe Y.coe n ≤ ((2 * n : ℕ) : ℕ∞) := by
  refine ⟨intGridSubgraphX paramFunc, intGridSubgraphY paramFunc, fun k hk ↦ ?_⟩
  obtain ⟨hinf, hbounds⟩ := intGridSubgraph_wiringProfile_gap hk
  exact ⟨indexSet paramFunc k, hinf, fun n hn ↦ ⟨(hbounds n hn).1, (hbounds n hn).2.2⟩⟩

/-- Finite natural-number function formulation of the main gap theorem: there exist two subgraphs
`X` and `Y` of `intGridGraph 2` together with finite `ℕ → ℕ` representatives `w k` of
`SimpleGraph.wiringProfile k X.coe Y.coe` for all `k ≥ 1`, such that for every `k ≥ 2` there is an
infinite set `I ⊆ ℕ` on which `((n : ℝ) / (k * (k + 1))) ^ 2 ≤ w (k - 1) n` and `w k n ≤ 2 * n`. -/
theorem exists_intGridSubgraphs_wiringProfile_gap_nat :
    ∃ (X Y : (intGridGraph 2).Subgraph) (w : ℕ → ℕ → ℕ),
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, SimpleGraph.wiringProfile k X.coe Y.coe n = (w k n : ℕ∞)) ∧
        ∀ k : ℕ, 2 ≤ k →
          ∃ I : Set ℕ, I.Infinite ∧
            ∀ n ∈ I,
              ((n : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 ≤ (w (k - 1) n : ℝ) ∧
                w k n ≤ 2 * n := by
  let X := intGridSubgraphX paramFunc
  let Y := intGridSubgraphY paramFunc
  have hw_ex : ∀ k : ℕ, ∃ wk : ℕ → ℕ,
      1 ≤ k → ∀ n : ℕ, SimpleGraph.wiringProfile k X.coe Y.coe n = (wk n : ℕ∞) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨wk, hwk⟩ := exists_nat_fun_wiringProfile_intGridSubgraph isParamFunc_paramFunc hk
      exact ⟨wk, fun _ ↦ hwk⟩
    · exact ⟨fun _ ↦ 0, fun hk' ↦ absurd hk' hk⟩
  let w : ℕ → ℕ → ℕ := fun k ↦ (hw_ex k).choose
  have hw_spec : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      SimpleGraph.wiringProfile k X.coe Y.coe n = (w k n : ℕ∞) :=
    fun k hk ↦ (hw_ex k).choose_spec hk
  refine ⟨X, Y, w, hw_spec, fun k hk ↦ ?_⟩
  obtain ⟨hinf, hbounds⟩ := intGridSubgraph_wiringProfile_gap hk
  refine ⟨indexSet paramFunc k, hinf, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨m, hm_eq, hm_ge⟩, hle_two⟩ := hbounds n hn
  have hk1 : 1 ≤ k - 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hwm : w (k - 1) n = m := by
    have hcast : ((w (k - 1) n : ℕ) : ℕ∞) = (m : ℕ∞) :=
      (hw_spec (k - 1) hk1 n).symm.trans hm_eq
    exact Nat.cast_injective hcast
  have hwk_le : w k n ≤ 2 * n := by
    rw [hw_spec k hk_pos n] at hle_two
    exact Nat.cast_le.mp hle_two
  exact ⟨hwm ▸ hm_ge, hwk_le⟩

/-- Pairwise parameter gap for all `1 ≤ k < l`: there exist two subgraphs `X` and `Y` of
`intGridGraph 2` such that for any `1 ≤ k` and `k < l`, there is an infinite set
`I ⊆ ℕ` on which `wir^k` grows at least quadratically
(`((n : ℝ) / ((k + 1) * (k + 2))) ^ 2 ≤ wir^k(n)`) while `wir^l(n) ≤ 2 * n`. -/
theorem exists_intGridSubgraphs_quadratic_vs_linear_of_lt :
    ∃ X Y : (intGridGraph 2).Subgraph,
      ∀ k l : ℕ, 1 ≤ k → k < l →
        ∃ I : Set ℕ, I.Infinite ∧
          ∀ n ∈ I,
            ENNReal.ofReal (((n : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ^ 2) ≤
                (SimpleGraph.wiringProfile k X.coe Y.coe n : ℝ≥0∞) ∧
              SimpleGraph.wiringProfile l X.coe Y.coe n ≤ ((2 * n : ℕ) : ℕ∞) := by
  refine ⟨intGridSubgraphX paramFunc, intGridSubgraphY paramFunc, fun k l hk hkl ↦ ?_⟩
  have hk1_ge2 : 2 ≤ k + 1 := by omega
  have hkl1 : k + 1 ≤ l := by omega
  obtain ⟨hinf, hbounds⟩ := intGridSubgraph_wiringProfile_gap hk1_ge2
  refine ⟨indexSet paramFunc (k + 1), hinf, fun n hn ↦ ?_⟩
  obtain ⟨hquad, _, hlin⟩ := hbounds n hn
  refine ⟨?_, ?_⟩
  · have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
    have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub, hcast1, hcast2] at hquad
    exact hquad
  · exact (SimpleGraph.wiringProfile_mono_k hkl1 _ _ n).trans hlin

end MainGapTheorem

section QuestionSevenEight

private lemma mul_volX_lt_twoExpTower_two_mul_add_one {f : ℕ+ → ℕ} (hf : IsParamFunc f)
    {C : ℕ} {n : ℕ+} (hCn : C + 1 ≤ (n : ℕ)) :
    C * volX f n < twoExpTower (2 * (n : ℕ) + 1) := by
  have hfn : f n ≤ (n : ℕ) := hf.le_val n
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hcube : (n : ℕ) ^ 3 + 1 ≤ twoExpTower (2 * (n : ℕ) - 1) :=
    cube_lt_twoExpTower_two_mul_sub_one hn1
  have hmon : twoExpTower (2 * (n : ℕ) - 1) ≤ twoExpTower (2 * (n : ℕ)) :=
    twoExpTower_mono (by omega)
  let T := twoExpTower (2 * (n : ℕ))
  let m := (n : ℕ)
  have ht : m ^ 3 + 1 ≤ T := hcube.trans hmon
  have hT1 : 1 ≤ T := one_le_twoExpTower _
  have hvol : volX f n ≤ (T * m + 1) * m := by
    rw [volX_def]
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ hfn) 1) hfn
  have hstep1 : C * volX f n ≤ (m - 1) * ((T * m + 1) * m) :=
    (Nat.mul_le_mul_left C hvol).trans (Nat.mul_le_mul_right _ (by omega : C ≤ m - 1))
  have hstep2 : (m - 1) * ((T * m + 1) * m) < T * T := by
    have hm3 : (m - 1) * m ^ 2 + (m - 1) * m < m ^ 3 := by
      obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
      rw [hd, Nat.add_sub_cancel]
      nlinarith
    have h1 : (m - 1) * ((T * m + 1) * m) = T * ((m - 1) * m ^ 2) + (m - 1) * m := by ring
    have h2 : T * ((m - 1) * m ^ 2) + (m - 1) * m ≤ T * ((m - 1) * m ^ 2 + (m - 1) * m) := by
      rw [mul_add]
      exact Nat.add_le_add_left (le_mul_of_one_le_left (Nat.zero_le _) hT1) _
    have h3 : T * ((m - 1) * m ^ 2 + (m - 1) * m) < T * T :=
      (Nat.mul_lt_mul_left (by omega : 0 < T)).mpr (lt_of_lt_of_le hm3 (by omega : m ^ 3 ≤ T))
    omega
  rw [twoExpTower_succ]
  exact lt_of_le_of_lt hstep1 hstep2

/-- For any parameter function `f` and any `2 ≤ k ≤ l`, the `(k - 1)`-wiring profile of
`(intGridSubgraphX f).coe` into `(intGridSubgraphY f).coe` is not coarsely bounded above (`≲`) by
the `l`-wiring profile. -/
theorem not_enatAsympLE_intGridSubgraphs {f : ℕ+ → ℕ} (hf : IsParamFunc f) {k l : ℕ}
    (hk : 2 ≤ k) (hkl : k ≤ l) :
    ¬ ENatAsympLE
        (SimpleGraph.wiringProfile (k - 1) (intGridSubgraphX f).coe (intGridSubgraphY f).coe)
        (SimpleGraph.wiringProfile l (intGridSubgraphX f).coe (intGridSubgraphY f).coe) := by
  intro hasymp
  obtain ⟨C, hC_pos, hC⟩ := enatAsympLE_iff_exists_pos.mp hasymp
  let B : Finset ℕ+ := Finset.Iic ⟨C * (C + 1) + 1, Nat.succ_pos _⟩
  have hnot_sub : ¬ (f ⁻¹' {k} ⊆ ↑B) := fun hsub ↦
    (hf.infinite_preimage_of_two_le hk) ((Finset.finite_toSet B).subset hsub)
  obtain ⟨n, hn_mem, hn_not_B⟩ := Set.not_subset.mp hnot_sub
  have hfn : f n = k := hn_mem
  have hfn2 : 2 ≤ f n := hfn ▸ hk
  have hn_gt : C * (C + 1) + 2 ≤ (n : ℕ) := by
    have hle_not : ¬ (n ≤ ⟨C * (C + 1) + 1, Nat.succ_pos _⟩) := fun hle ↦
      hn_not_B (Finset.mem_coe.mpr (Finset.mem_Iic.mpr hle))
    change ¬ ((n : ℕ) ≤ C * (C + 1) + 1) at hle_not
    omega
  let N := volX f n
  have hlow : ((2 * twoExpTower (2 * (n : ℕ) + 1) + 1 : ℕ) : ℕ∞) ≤
      SimpleGraph.wiringProfile (k - 1)
        (intGridSubgraphX f).coe (intGridSubgraphY f).coe N := by
    rw [wiringProfile_intGridSubgraph_eq, ← hfn]
    exact wiringProfile_pred_volX_ge_two_mul_add_one hf hfn2
  have hCN_lt_tower1 : C * N < twoExpTower (2 * (n : ℕ) + 1) :=
    mul_volX_lt_twoExpTower_two_mul_add_one hf (by nlinarith : C + 1 ≤ (n : ℕ))
  have hCN_lt_tower2 : C * N < twoExpTower (2 * (n : ℕ) + 2) :=
    lt_of_lt_of_le hCN_lt_tower1 (twoExpTower_mono (by omega))
  have hup_l : SimpleGraph.wiringProfile l
      (intGridSubgraphX f).coe (intGridSubgraphY f).coe (C * N) ≤
      ((N + C * N : ℕ) : ℕ∞) := by
    rw [wiringProfile_intGridSubgraph_eq]
    have hfl : f n ≤ l := hfn ▸ hkl
    exact (SimpleGraph.wiringProfile_mono_k hfl _ _ (C * N)).trans
      (wiringProfile_apply_le_add_of_lt_twoExpTower_succ hf hfn2 hCN_lt_tower2)
  have hcomb : ((2 * twoExpTower (2 * (n : ℕ) + 1) + 1 : ℕ) : ℕ∞) ≤
      ((C * (N + C * N) + C : ℕ) : ℕ∞) := by
    calc ((2 * twoExpTower (2 * (n : ℕ) + 1) + 1 : ℕ) : ℕ∞)
        ≤ SimpleGraph.wiringProfile (k - 1)
            (intGridSubgraphX f).coe (intGridSubgraphY f).coe N := hlow
      _ ≤ (C : ℕ∞) * SimpleGraph.wiringProfile l
            (intGridSubgraphX f).coe (intGridSubgraphY f).coe (C * N) + C := hC N
      _ ≤ (C : ℕ∞) * ((N + C * N : ℕ) : ℕ∞) + C :=
          add_le_add_left (mul_le_mul_right hup_l (C : ℕ∞)) _
      _ = ((C * (N + C * N) + C : ℕ) : ℕ∞) := by norm_cast
  have hnat : 2 * twoExpTower (2 * (n : ℕ) + 1) + 1 ≤ C * (N + C * N) + C :=
    Nat.cast_le.mp hcomb
  have hprod_lt : (C * (C + 1)) * N < twoExpTower (2 * (n : ℕ) + 1) :=
    mul_volX_lt_twoExpTower_two_mul_add_one hf (by omega : C * (C + 1) + 1 ≤ (n : ℕ))
  have hC_lt : C < twoExpTower (2 * (n : ℕ) + 1) := by
    have hN1 : 1 ≤ N := by
      dsimp only [N]
      rw [volX_def]
      exact Nat.mul_pos (Nat.succ_pos _) (hf.pos n)
    nlinarith
  have hring : C * (N + C * N) = (C * (C + 1)) * N := by ring
  omega

/-- For any parameter function `f` and every `k : ℕ`, there exists `l > k` such that the coarse
`k`-wiring profile and `l`-wiring profile from `(intGridSubgraphX f).coe` to
`(intGridSubgraphY f).coe` are not coarsely asymptotically equivalent (`¬ ENatAsympEquiv`). -/
theorem exists_gt_not_enatAsympEquiv_intGridSubgraphs {f : ℕ+ → ℕ} (hf : IsParamFunc f) (k : ℕ) :
    ∃ l : ℕ, k < l ∧
      ¬ ENatAsympEquiv
          (SimpleGraph.wiringProfile k (intGridSubgraphX f).coe (intGridSubgraphY f).coe)
          (SimpleGraph.wiringProfile l (intGridSubgraphX f).coe (intGridSubgraphY f).coe) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨2, by omega, fun heq ↦ ?_⟩
    exact not_enatAsympLE_intGridSubgraphs hf (k := 2) (l := 2) (by omega) le_rfl
      ((SimpleGraph.wiringProfile_mono_k (by omega : 0 ≤ 1) _ _) |> fun hmono ↦
        ⟨heq.1.choose, fun n ↦ (hmono n).trans (heq.1.choose_spec n)⟩)
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    refine ⟨k + 1, by omega, fun heq ↦ ?_⟩
    have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
    have hnot := not_enatAsympLE_intGridSubgraphs hf (k := k + 1) (l := k + 1) (by omega) le_rfl
    rw [hsub] at hnot
    exact hnot heq.1

/-- Resolution of Question 7.8 of Barrett–Hume in `ℕ → ℕ∞`: there exist two subgraphs `X` and `Y`
of `intGridGraph 2` such that for every `k : ℕ`, there is `l > k` with
`¬ ENatAsympEquiv (wiringProfile k X.coe Y.coe) (wiringProfile l X.coe Y.coe)`. -/
theorem exists_intGridSubgraphs_forall_exists_gt_not_enatAsympEquiv :
    ∃ X Y : (intGridGraph 2).Subgraph,
      ∀ k : ℕ, ∃ l : ℕ, k < l ∧
        ¬ ENatAsympEquiv
            (SimpleGraph.wiringProfile k X.coe Y.coe)
            (SimpleGraph.wiringProfile l X.coe Y.coe) :=
  ⟨intGridSubgraphX paramFunc, intGridSubgraphY paramFunc,
    exists_gt_not_enatAsympEquiv_intGridSubgraphs isParamFunc_paramFunc⟩

/-- Resolution of Question 7.8 of Barrett–Hume on finite `ℕ → ℕ` wiring-profile functions: there
exist two subgraphs `X` and `Y` of `intGridGraph 2` and natural-number functions
`w : ℕ → ℕ → ℕ` agreeing with `SimpleGraph.wiringProfile k X.coe Y.coe` for all `k ≥ 1`, such that
for every `k ≥ 1` there exists `l > k` with `¬ NatAsympEquiv (w k) (w l)`. -/
theorem exists_intGridSubgraphs_forall_exists_gt_not_natAsympEquiv :
    ∃ (X Y : (intGridGraph 2).Subgraph) (w : ℕ → ℕ → ℕ),
      (∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, SimpleGraph.wiringProfile k X.coe Y.coe n = (w k n : ℕ∞)) ∧
        ∀ k : ℕ, 1 ≤ k → ∃ l : ℕ, k < l ∧ ¬ NatAsympEquiv (w k) (w l) := by
  let X := intGridSubgraphX paramFunc
  let Y := intGridSubgraphY paramFunc
  have hw_ex : ∀ k : ℕ, ∃ wk : ℕ → ℕ,
      1 ≤ k → ∀ n : ℕ, SimpleGraph.wiringProfile k X.coe Y.coe n = (wk n : ℕ∞) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨wk, hwk⟩ := exists_nat_fun_wiringProfile_intGridSubgraph isParamFunc_paramFunc hk
      exact ⟨wk, fun _ ↦ hwk⟩
    · exact ⟨fun _ ↦ 0, fun hk' ↦ absurd hk' hk⟩
  let w : ℕ → ℕ → ℕ := fun k ↦ (hw_ex k).choose
  have hw_spec : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      SimpleGraph.wiringProfile k X.coe Y.coe n = (w k n : ℕ∞) :=
    fun k hk ↦ (hw_ex k).choose_spec hk
  refine ⟨X, Y, w, hw_spec, fun k hk ↦ ?_⟩
  refine ⟨k + 1, by omega, fun hnat_eq ↦ ?_⟩
  have hfeq_k : SimpleGraph.wiringProfile k X.coe Y.coe = fun n ↦ (w k n : ℕ∞) :=
    funext (hw_spec k hk)
  have hfeq_l : SimpleGraph.wiringProfile (k + 1) X.coe Y.coe = fun n ↦ (w (k + 1) n : ℕ∞) :=
    funext (hw_spec (k + 1) (by omega))
  have henat_eq : ENatAsympEquiv (SimpleGraph.wiringProfile k X.coe Y.coe)
      (SimpleGraph.wiringProfile (k + 1) X.coe Y.coe) := by
    rw [hfeq_k, hfeq_l, enatAsympEquiv_natCast_iff]
    exact hnat_eq
  have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
  have hnot := not_enatAsympLE_intGridSubgraphs isParamFunc_paramFunc
    (k := k + 1) (l := k + 1) (by omega) le_rfl
  rw [hsub] at hnot
  exact hnot henat_eq.1

end QuestionSevenEight

end Papers.arxiv_2311_08436
