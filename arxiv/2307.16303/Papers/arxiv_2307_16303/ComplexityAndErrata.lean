module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16303.HODLR3D

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# HODLR3D Complexity Analysis, Non-Vacuity Witness, and Section 4 Errata

Formalizes almost-linear complexity (Footnote 1 and Remark 1), exact geometric level-sum bounds
and non-asymptotic leaf/interaction-list operation counts for HODLR3D matrix-vector products,
an explicit 4-particle non-vacuity witness on `[0, 1]^3`, and compiling counterexamples to the two
discrepancies in Section 4 Algorithm 1 (`\label{alg:initialization}`).

## Main declarations

- `IsAlmostLinearComplexity`, `isAlmostLinearComplexity_def`,
  `isAlmostLinearComplexity_of_isBigO_mul_log_pow`, `isAlmostLinearComplexity_mul_log_pow`,
  `remark1_stored_factors_almostLinear`, `remark1_hodlr3d_memory_almostLinear`,
  `remark1_hodlr3d_time_almostLinear`, `not_isAlmostLinearComplexity_rpow_gt_one`: Footnote 1 and
  Remark 1 asymptotic complexity results.
- `hodlr3d_level_work_sum_eq`, `hodlr3d_matvec_ops_bound`: non-asymptotic HODLR3D operation
  bounds.
- `fourPts`, `hodlr3d_concrete_witness`, `alg1_leaf_lt_empty_counterexample`,
  `alg1_transposed_pivot_counterexample`: concrete non-vacuity witness and Section 4
  counterexamples.

## Source correspondence

- `mainArticle.tex`: Footnote 1 (line 167), Remark 1 (lines 821–823),
  Algorithm 1 (`\label{alg:initialization}`, lines 825–844), Algorithm 2 (`\label{alg:matvec}`,
  lines 845–876).

## Formalization notes

Documents two literal discrepancies in Algorithm 1 (`\label{alg:initialization}`): line 831's strict
leaf-size inequality `< N_max` fails for `N_max = 1` with `N ≥ 1`, and line 838's pivot LU target
`K(τ_{XY}, σ_{XY})` is the transpose of `K(σ_{XY}, τ_{XY})` from `\eqref{eq:LR}` and
Algorithm 2 (`\label{alg:matvec}`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

open scoped Matrix

/-! ### 1. Complexity Analysis (Footnote 1 and Remark 1) -/

section ComplexityAnalysis

/-- Almost linear computational complexity (Footnote 1): `f N = O(N ^ (1 + ε))` for all `ε > 0`. -/
def IsAlmostLinearComplexity (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → f =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 + ε)

/-- Definitional characterization of `IsAlmostLinearComplexity`. -/
theorem isAlmostLinearComplexity_def (f : ℕ → ℝ) :
    IsAlmostLinearComplexity f ↔
      ∀ ε : ℝ, 0 < ε → f =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) ^ (1 + ε) := Iff.rfl

/-- Any function bounded by `O(N * (log N) ^ k)` has almost linear complexity. -/
theorem isAlmostLinearComplexity_of_isBigO_mul_log_pow {f : ℕ → ℝ} {k : ℕ}
    (hf : f =O[Filter.atTop] fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ) ^ k) :
    IsAlmostLinearComplexity f := by
  intro ε hε
  have hlog : (fun N : ℕ ↦ Real.log (N : ℝ) ^ (k : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ ε :=
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).comp_tendsto tendsto_natCast_atTop_atTop).isBigO
  refine hf.trans (((Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ)) Filter.atTop).mul hlog).congr'
    (by filter_upwards with N; simp only [Real.rpow_natCast]) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
  rw [← Real.rpow_add hNpos]

/-- `N * (log N)^k` has almost linear complexity for every `k : ℕ`. -/
theorem isAlmostLinearComplexity_mul_log_pow (k : ℕ) :
    IsAlmostLinearComplexity (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ) ^ k) :=
  isAlmostLinearComplexity_of_isBigO_mul_log_pow (Asymptotics.isBigO_refl _ _)

/-- Remark 1 (stored low-rank factors): when `p N = O((log N)^3)`, storing all factors gives
complexity `O(p N * N * log N) = O(N * (log N)^4)`, which is almost linear. -/
theorem remark1_stored_factors_almostLinear {p : ℕ → ℝ}
    (hp : p =O[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ) ^ 3) :
    IsAlmostLinearComplexity (fun N : ℕ ↦ p N * (N : ℝ) * Real.log (N : ℝ)) :=
  isAlmostLinearComplexity_of_isBigO_mul_log_pow (k := 4)
    ((hp.mul (Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ)) Filter.atTop)).congr
      (fun _ ↦ by ring) (fun _ ↦ by ring))

/-- Remark 1 (HODLR3D memory): storing only pivot indices and `L, R` factors uses
`O((p N)^2 * N) = O(N * (log N)^6)` memory, which is almost linear. -/
theorem remark1_hodlr3d_memory_almostLinear {p : ℕ → ℝ}
    (hp : p =O[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ) ^ 3) :
    IsAlmostLinearComplexity (fun N : ℕ ↦ p N ^ 2 * (N : ℝ)) :=
  isAlmostLinearComplexity_of_isBigO_mul_log_pow (k := 6)
    (((hp.pow 2).mul (Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ)) Filter.atTop)).congr
      (fun _ ↦ by ring) (fun _ ↦ by ring))

/-- Remark 1 (HODLR3D matvec time): matrix-vector evaluation takes
`O((p N)^2 * N + p N * N * log N) = O(N * (log N)^6)` time, which is almost linear. -/
theorem remark1_hodlr3d_time_almostLinear {p : ℕ → ℝ}
    (hp : p =O[Filter.atTop] fun N : ℕ ↦ Real.log (N : ℝ) ^ 3) :
    IsAlmostLinearComplexity
      (fun N : ℕ ↦ p N ^ 2 * (N : ℝ) + p N * (N : ℝ) * Real.log (N : ℝ)) := by
  refine isAlmostLinearComplexity_of_isBigO_mul_log_pow (k := 6) ?_
  have h1 : (fun N : ℕ ↦ p N ^ 2 * (N : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ) ^ 6 :=
    ((hp.pow 2).mul (Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ)) Filter.atTop)).congr
      (fun _ ↦ by ring) (fun _ ↦ by ring)
  have hlog46 : (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ) ^ 4) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ) ^ 6 := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      1] with N hN
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by decide)) (Nat.cast_nonneg N)
  have h2 : (fun N : ℕ ↦ p N * (N : ℝ) * Real.log (N : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ) ^ 6 :=
    ((hp.mul (Asymptotics.isBigO_refl (fun N : ℕ ↦ (N : ℝ) * Real.log (N : ℝ))
      Filter.atTop)).congr (fun _ ↦ by ring) (fun _ ↦ by ring)).trans hlog46
  exact h1.add h2

/-- Superlinear powers `N^α` (`α > 1`, e.g., `N^(3/2)` or `N^(5/3)`) are not almost linear. -/
theorem not_isAlmostLinearComplexity_rpow_gt_one {α : ℝ} (hα : 1 < α) :
    ¬ IsAlmostLinearComplexity (fun N : ℕ ↦ (N : ℝ) ^ α) := by
  intro h
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (h ((α - 1) / 2) (by linarith))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hC
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < (α - 1) / 2 by linarith)).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop (max C 0 + 1))
  let N := max N0 (max N1 1)
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast Nat.zero_lt_one.trans_le (le_trans (le_max_right _ _) (le_max_right _ _))
  have hCbd := hN0 N (le_max_left _ _)
  have hgt : max C 0 + 1 < (N : ℝ) ^ ((α - 1) / 2) :=
    hN1 N (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hCbd
  have hexp : (N : ℝ) ^ α = (N : ℝ) ^ (1 + (α - 1) / 2) * (N : ℝ) ^ ((α - 1) / 2) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have h1 : C * (N : ℝ) ^ (1 + (α - 1) / 2) < (N : ℝ) ^ α := by
    rw [hexp, mul_comm ((N : ℝ) ^ (1 + (α - 1) / 2))]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_left C 0) (by linarith))
      (Real.rpow_pos_of_pos hNpos (1 + (α - 1) / 2))
  linarith

/-- Exact geometric octree level sum identity `7 * ∑ l < L, 8^(l + 1) = 8 * (8^L - 1)` and bound
`∑ l < L, 8^(l + 1) ≤ 2 * 8^L`. -/
theorem hodlr3d_level_work_sum_eq (L : ℕ) :
    7 * (∑ l : Fin L, 8 ^ (l.val + 1)) = 8 * (8 ^ L - 1) ∧
      ∑ l : Fin L, 8 ^ (l.val + 1) ≤ 2 * 8 ^ L := by
  have h7 : 7 * (∑ l : Fin L, 8 ^ (l.val + 1)) = 8 * (8 ^ L - 1) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      simp only [pow_succ]
      have h8pos : 1 ≤ 8 ^ L := Nat.one_le_pow L 8 (by decide); omega
  exact ⟨h7, by omega⟩

private lemma mem_interactionList_symm {l : ℕ} {i j : OctreeCoord (l + 1)} :
    j ∈ interactionList i ↔ i ∈ interactionList j := by
  simp only [mem_interactionList_iff, classify_symm]

/-- Non-asymptotic operation count for HODLR3D matrix-vector multiplication: leaf dense work is at
most `19 * Nmax * N`, and level-`1..L` rank-`p` CUR interaction-list work is at most
`266 * p * N * L + 266 * p ^ 2 * 8 ^ L`. -/
theorem hodlr3d_matvec_ops_bound {N L Nmax p : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (hNmax : ∀ i : OctreeCoord L, (cluster B L r i).card ≤ Nmax) :
    (∑ i : OctreeCoord L, (cluster B L r i).card * ((cluster B L r i).card +
        ∑ j ∈ finsetE i, (cluster B L r j).card + ∑ j ∈ finsetF i, (cluster B L r j).card)) ≤
        19 * Nmax * N ∧
      (∑ l : Fin L, ∑ i : OctreeCoord (l.val + 1), ∑ j ∈ interactionList i,
          (p * ((cluster B (l.val + 1) r i).card + (cluster B (l.val + 1) r j).card) + p ^ 2)) ≤
        266 * p * N * L + 266 * p ^ 2 * 8 ^ L := by
  refine ⟨?_, ?_⟩
  · have hrow : ∀ i : OctreeCoord L, (cluster B L r i).card +
        ∑ j ∈ finsetE i, (cluster B L r j).card + ∑ j ∈ finsetF i, (cluster B L r j).card ≤
        19 * Nmax := fun i ↦ by
      have hdisj1 : i ∉ finsetE i := fun h ↦ by rw [mem_finsetE, classify_self] at h; cases h
      have hdisj2 : i ∉ finsetF i := fun h ↦ by rw [mem_finsetF, classify_self] at h; cases h
      have hdisjEF : Disjoint (finsetE i) (finsetF i) := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        rw [mem_finsetE] at h1; rw [mem_finsetF] at h2; rw [h1] at h2; cases h2
      have hcard := card_insert_finsetE_union_finsetF_le i
      rw [Finset.card_insert_of_notMem (by simp [hdisj1, hdisj2]),
        Finset.card_union_of_disjoint hdisjEF] at hcard
      calc _ ≤ Nmax + ∑ _j ∈ finsetE i, Nmax + ∑ _j ∈ finsetF i, Nmax :=
            Nat.add_le_add (Nat.add_le_add (hNmax i) (Finset.sum_le_sum fun j _ ↦ hNmax j))
              (Finset.sum_le_sum fun j _ ↦ hNmax j)
        _ = ((finsetE i).card + (finsetF i).card + 1) * Nmax := by
            simp only [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 19 * Nmax := Nat.mul_le_mul_right Nmax hcard
    calc _ ≤ ∑ i : OctreeCoord L, (cluster B L r i).card * (19 * Nmax) :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hrow i)
      _ = 19 * Nmax * N := by rw [← Finset.sum_mul, cluster_sum_card, Nat.mul_comm]
  · have hlvl : ∀ l : Fin L, (∑ i : OctreeCoord (l.val + 1), ∑ j ∈ interactionList i,
          (p * ((cluster B (l.val + 1) r i).card + (cluster B (l.val + 1) r j).card) + p ^ 2)) ≤
        266 * p * N + 133 * p ^ 2 * 8 ^ (l.val + 1) := fun l ↦ by
      have hs1 : ∑ i : OctreeCoord (l.val + 1), ∑ _j ∈ interactionList i,
          (cluster B (l.val + 1) r i).card ≤ 133 * N := by
        simp_rw [Finset.sum_const, smul_eq_mul]
        exact (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _
          (card_interactionList_le i)).trans_eq (by rw [← Finset.mul_sum, cluster_sum_card])
      have hs2 : ∑ i : OctreeCoord (l.val + 1), ∑ j ∈ interactionList i,
          (cluster B (l.val + 1) r j).card ≤ 133 * N := by
        have hite : ∀ i : OctreeCoord (l.val + 1), (∑ j ∈ interactionList i,
            (cluster B (l.val + 1) r j).card) = ∑ j : OctreeCoord (l.val + 1),
              if j ∈ interactionList i then (cluster B (l.val + 1) r j).card else 0 :=
          fun i ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
        have hswap : (∑ i : OctreeCoord (l.val + 1), ∑ j ∈ interactionList i,
            (cluster B (l.val + 1) r j).card) = ∑ j : OctreeCoord (l.val + 1),
              (interactionList j).card * (cluster B (l.val + 1) r j).card := by
          simp_rw [hite]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [mem_interactionList_symm]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
        rw [hswap]
        exact (Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _
          (card_interactionList_le j)).trans_eq (by rw [← Finset.mul_sum, cluster_sum_card])
      have hs3 : ∑ i : OctreeCoord (l.val + 1), ∑ _j ∈ interactionList i, p ^ 2 ≤
          133 * p ^ 2 * 8 ^ (l.val + 1) := by
        simp_rw [Finset.sum_const, smul_eq_mul]
        exact (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _
          (card_interactionList_le i)).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, card_octreeCoord, smul_eq_mul, Nat.mul_comm])
      calc _ = p * (∑ i : OctreeCoord (l.val + 1), ∑ _j ∈ interactionList i,
              (cluster B (l.val + 1) r i).card) + p * (∑ i : OctreeCoord (l.val + 1),
              ∑ j ∈ interactionList i, (cluster B (l.val + 1) r j).card) +
              ∑ i : OctreeCoord (l.val + 1), ∑ _j ∈ interactionList i, p ^ 2 := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ p * (133 * N) + p * (133 * N) + 133 * p ^ 2 * 8 ^ (l.val + 1) := by gcongr
        _ = 266 * p * N + 133 * p ^ 2 * 8 ^ (l.val + 1) := by ring
    calc _ ≤ ∑ l : Fin L, (266 * p * N + 133 * p ^ 2 * 8 ^ (l.val + 1)) :=
          Finset.sum_le_sum fun l _ ↦ hlvl l
      _ = 266 * p * N * L + 133 * p ^ 2 * ∑ l : Fin L, 8 ^ (l.val + 1) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ 266 * p * N * L + 133 * p ^ 2 * (2 * 8 ^ L) := by
          gcongr; exact (hodlr3d_level_work_sum_eq L).2
      _ = 266 * p * N * L + 266 * p ^ 2 * 8 ^ L := by ring

end ComplexityAnalysis

/-! ### 2. Concrete Non-Vacuity Witness and Section 4 Algorithm 1 Counterexamples -/

section NonVacuityAndErrata

/-- Explicit 4-particle configuration in `[0, 1]^3` realizing exact 3D Laplace CUR asymmetry. -/
noncomputable def fourPts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1 / 8, 0, 0],
    WithLp.toLp 2 ![3 / 4, 0, 0], WithLp.toLp 2 ![7 / 8, 0, 0]]

private lemma fourPts_mem_unit (j : Fin 4) : fourPts j ∈ (canonCube 1 one_pos).toSet := by
  rw [Cube3D.mem_toSet_iff]
  intro d
  simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add]
  fin_cases j <;> fin_cases d <;> norm_num [fourPts]

private lemma fourPts_qu : IsQuasiUniformInCube (canonCube 1 one_pos) 2 2 fourPts := by
  classical
  rw [isQuasiUniformInCube_def]
  refine ⟨fourPts_mem_unit, fun c ↦ ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases hc : (c 0).val = 0
  · refine (Finset.card_le_card (show Finset.univ.filter (fun j : Fin 4 ↦
        fourPts j ∈ ((canonCube 1 one_pos).subcube 2 c).toSet) ⊆ {0, 1} from fun j hj ↦ ?_)).trans
      (by decide)
    have h0 := ((Cube3D.mem_toSet_iff _ _).mp (Finset.mem_filter.mp hj).2 0).2
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin, canonCube_side,
      PiLp.zero_apply, hc, Nat.cast_zero, zero_add, zero_mul] at h0
    fin_cases j
    · simp
    · simp
    · exfalso; change (3 : ℝ) / 4 ≤ _ at h0; norm_num at h0
    · exfalso; change (7 : ℝ) / 8 ≤ _ at h0; norm_num at h0
  · refine (Finset.card_le_card (show Finset.univ.filter (fun j : Fin 4 ↦
        fourPts j ∈ ((canonCube 1 one_pos).subcube 2 c).toSet) ⊆ {2, 3} from fun j hj ↦ ?_)).trans
      (by decide)
    have h0 := ((Cube3D.mem_toSet_iff _ _).mp (Finset.mem_filter.mp hj).2 0).1
    have h1 : (1 : ℝ) ≤ (c 0).val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
    simp only [Cube3D.subcube_origin_apply, canonCube_origin, canonCube_side,
      PiLp.zero_apply, zero_add] at h0
    fin_cases j
    · exfalso; change _ ≤ (0 : ℝ) at h0; nlinarith
    · exfalso; change _ ≤ (1 : ℝ) / 8 at h0; nlinarith
    · simp
    · simp

private lemma dist_x_axis (a b : ℝ) :
    dist (WithLp.toLp 2 ![a, 0, 0]) (WithLp.toLp 2 ![b, 0, 0]) = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  have h0 : dist (WithLp.toLp 2 ![a, 0, 0] 0) (WithLp.toLp 2 ![b, 0, 0] 0) ^ 2 = (a - b) ^ 2 := by
    change dist a b ^ 2 = _; rw [Real.dist_eq, sq_abs]
  have h1 : dist (WithLp.toLp 2 ![a, 0, 0] 1) (WithLp.toLp 2 ![b, 0, 0] 1) ^ 2 = 0 := by
    change dist (0 : ℝ) 0 ^ 2 = 0; simp
  have h2 : dist (WithLp.toLp 2 ![a, 0, 0] 2) (WithLp.toLp 2 ![b, 0, 0] 2) ^ 2 = 0 := by
    change dist (0 : ℝ) 0 ^ 2 = 0; simp
  rw [h0, h1, h2, add_zero, add_zero]; exact Real.sqrt_sq_eq_abs _

private lemma fourPts_dist :
    dist (fourPts 0) (fourPts 2) = 3 / 4 ∧ dist (fourPts 0) (fourPts 3) = 7 / 8 ∧
      dist (fourPts 1) (fourPts 2) = 5 / 8 ∧ dist (fourPts 1) (fourPts 3) = 3 / 4 := by
  change dist (WithLp.toLp 2 ![(0 : ℝ), 0, 0]) (WithLp.toLp 2 ![3 / 4, 0, 0]) = 3 / 4 ∧
    dist (WithLp.toLp 2 ![(0 : ℝ), 0, 0]) (WithLp.toLp 2 ![7 / 8, 0, 0]) = 7 / 8 ∧
    dist (WithLp.toLp 2 ![(1 : ℝ) / 8, 0, 0]) (WithLp.toLp 2 ![3 / 4, 0, 0]) = 5 / 8 ∧
    dist (WithLp.toLp 2 ![(1 : ℝ) / 8, 0, 0]) (WithLp.toLp 2 ![7 / 8, 0, 0]) = 3 / 4
  simp only [dist_x_axis]; norm_num

/-- Non-vacuity witness: the 4-particle 3D Laplace system `fourPts` inside `canonCube 1 one_pos` at
depth `L = 2` jointly inhabits `IsQuasiUniformInCube`, `hodlr3dMatVec_exact`, and
`laplace_hodlr3d_approx` (`ε = 1/2`). -/
theorem hodlr3d_concrete_witness :
    let B := canonCube 1 one_pos
    let K := kernelMatrix (fun t ↦ t⁻¹) fourPts
    let ψ : Fin 4 → ℝ := ![1, 0, 1, 0]
    IsQuasiUniformInCube B 2 2 fourPts ∧
      hodlr3dMatVec K B 2 fourPts (fun _ _ _ ↦ K) ψ = K *ᵥ ψ ∧
      ∃ M : (l : Fin 2) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
          Matrix (Fin 4) (Fin 4) ℝ,
        ∀ p : Fin 4, |hodlr3dMatVec K B 2 fourPts M ψ p - (K *ᵥ ψ) p| < 1 / 2 := by
  refine ⟨fourPts_qu, hodlr3dMatVec_exact (kernelMatrix (fun t ↦ t⁻¹) fourPts)
    (canonCube 1 one_pos) 2 fourPts fourPts_mem_unit
    (fun _ _ _ ↦ kernelMatrix (fun t ↦ t⁻¹) fourPts) (fun _ _ _ _ _ _ _ _ ↦ rfl) ![1, 0, 1, 0],
    ?_⟩
  obtain ⟨M, _, hM⟩ := laplace_hodlr3d_approx (canonCube 1 one_pos) fourPts ![1, 0, 1, 0]
    fourPts_qu (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨M, hM⟩

/-- Section 4 (Algorithm 1, line 831) counterexample: with `Nmax = 1` and `N = 1` particle, the
literal strict leaf criterion `|C_i^{(l)}| < 1` is empty at every depth (`minLeafDepthStrict = 0`),
whereas the repaired criterion `minLeafDepth` (`|C_i^{(l)}| ≤ 1`) holds at depth `0`. -/
theorem alg1_leaf_lt_empty_counterexample :
    let B := canonCube 1 one_pos
    let r : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    (¬ ∃ l : ℕ, ∀ i : OctreeCoord l, (cluster B l r i).card < 1) ∧
      minLeafDepthStrict B r 1 = 0 ∧
      (∀ i : OctreeCoord (minLeafDepth B r 1), (cluster B (minLeafDepth B r 1) r i).card ≤ 1) ∧
      minLeafDepth B r 1 = 0 := by
  intro B r
  have hr : ∀ j, r j ∈ B.toSet := fun _ ↦ (B.mem_toSet_iff _).mpr fun d ↦ by
    simp [B, r, canonCube_origin, canonCube_side]
  have hinj : Function.Injective r := fun a b _ ↦ Subsingleton.elim a b
  exact ⟨(not_forall_cluster_card_lt_one le_rfl B r).1,
    (not_forall_cluster_card_lt_one le_rfl B r).2, (minLeafDepth_spec le_rfl hr hinj).1,
    Nat.eq_zero_of_le_zero (Nat.sInf_le fun i ↦ by simp)⟩

/-- Section 4 (Algorithm 1, line 838) counterexample: on the 4-particle 3D Laplace interaction
matrix `K = kernelMatrix (fun t ↦ t⁻¹) fourPts` with row pivots `σ = ![0, 1]` and column pivots
`τ = ![2, 3]`, factoring `K(σ, τ) = L * R` recovers `K.pinvCurApprox σ τ *ᵥ v`, whereas
factoring `K(τ, σ) = L_t * R_t` per Algorithm 1 line 838 fails (`716 / 105 ≠ 4 / 3` at
entry `0`). -/
theorem alg1_transposed_pivot_counterexample :
    let K := kernelMatrix (fun t ↦ t⁻¹) fourPts
    let σ : Fin 2 → Fin 4 := ![0, 1]
    let τ : Fin 2 → Fin 4 := ![2, 3]
    let L : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 6 / 5 else 0
    let R : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 4 / 3 else 8 / 7) else if j = 1 then -4 / 105 else 0
    let L_t : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 6 / 7 else 0
    let R_t : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 4 / 3 else 8 / 5) else if j = 1 then -4 / 105 else 0
    let v : Fin 4 → ℝ := ![0, 0, 1, 0]
    K.submatrix τ σ ≠ K.submatrix σ τ ∧
      (K.submatrix σ τ = L * R ∧ L.IsUnitLowerTriangular ∧ R.IsUpperTriangular ∧
        ∀ k, R k k ≠ 0) ∧
      (K.submatrix τ σ = L_t * R_t ∧ L_t.IsUnitLowerTriangular ∧ R_t.IsUpperTriangular ∧
        ∀ k, R_t k k ≠ 0) ∧
      applyPivotLUMatVec K σ τ L R v = K.pinvCurApprox σ τ *ᵥ v ∧
      applyPivotLUMatVec K σ τ L_t R_t v ≠ K.pinvCurApprox σ τ *ᵥ v := by
  intro K σ τ L R L_t R_t v
  obtain ⟨hd02, hd03, hd12, hd13⟩ := fourPts_dist
  have hKst : K.submatrix σ τ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 4 / 3 else 8 / 7) else if j = 0 then 8 / 5 else 4 / 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, σ, τ, kernelMatrix_apply] <;> norm_num [hd02, hd03, hd12, hd13]
  have hKts : K.submatrix τ σ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 4 / 3 else 8 / 5) else if j = 0 then 8 / 7 else 4 / 3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K, σ, τ, kernelMatrix_apply] <;>
      simp only [dist_comm (fourPts 2), dist_comm (fourPts 3)] <;>
      norm_num [hd02, hd03, hd12, hd13]
  have hLR : K.submatrix σ τ = L * R := by
    rw [hKst]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [L, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hLRt : K.submatrix τ σ = L_t * R_t := by
    rw [hKts]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [L_t, R_t, Matrix.mul_apply, Fin.sum_univ_two]
  have hL : L.IsUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp [L]⟩
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp [L] at hij' ⊢
  have hR : R.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [R] at hij ⊢
  have hRd : ∀ k, R k k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [R]
  have hLt : L_t.IsUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ by fin_cases i <;> simp [L_t]⟩
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp [L_t] at hij' ⊢
  have hRt : R_t.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [R_t] at hij ⊢
  have hRtd : ∀ k, R_t k k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [R_t]
  have hgood := applyPivotLUMatVec_eq_pinvCurApprox K σ τ hLR hL hR hRd v
  refine ⟨fun h ↦ by
      have h01 := congrArg (fun M ↦ M 0 1) h; rw [hKts, hKst] at h01; norm_num at h01,
    ⟨hLR, hL, hR, hRd⟩, ⟨hLRt, hLt, hRt, hRtd⟩, hgood, fun hbad ↦ ?_⟩
  have h0 : applyPivotLUMatVec K σ τ L_t R_t v 0 = applyPivotLUMatVec K σ τ L R v 0 :=
    congrArg (fun x ↦ x 0) (hbad.trans hgood.symm)
  have hf : ∀ (L' : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      forwardSubst L' b 0 = b 0 ∧ forwardSubst L' b 1 = b 1 - L' 1 0 * b 0 := fun L' b ↦ by
    have hs0 : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
    have hs1 : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    have h0' : forwardSubst L' b 0 = b 0 := by
      rw [forwardSubst_apply, hs0, Finset.sum_empty, sub_zero]
    exact ⟨h0', by rw [forwardSubst_apply, hs1, Finset.sum_singleton, h0']⟩
  have hb : ∀ (R' : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      backwardSubst R' b 1 = b 1 / R' 1 1 ∧
      backwardSubst R' b 0 = (b 0 - R' 0 1 * (b 1 / R' 1 1)) / R' 0 0 := fun R' b ↦ by
    have hs1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
    have hs0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
    have h1' : backwardSubst R' b 1 = b 1 / R' 1 1 := by
      rw [backwardSubst_apply, hs1, Finset.sum_empty, sub_zero]
    exact ⟨h1', by rw [backwardSubst_apply, hs0, Finset.sum_singleton, h1']⟩
  simp only [applyPivotLUMatVec_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.submatrix_apply, id_eq, (hb _ _).1, (hb _ _).2, (hf _ _).1, (hf _ _).2,
    Fin.sum_univ_four] at h0
  simp only [K, σ, τ, v, L, R, L_t, R_t, kernelMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h0
  norm_num [hd02, hd03, hd12] at h0

end NonVacuityAndErrata

end Papers.arxiv_2307_16303
