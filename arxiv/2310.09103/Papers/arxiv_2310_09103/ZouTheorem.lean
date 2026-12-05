module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wu, Guangwu Xu, "Qin's Algorithm,
   Continued Fractions and 2-dimensional Lattices", arXiv:2310.09103,
   https://arxiv.org/abs/2310.09103v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09103.InnerProduct
public import Papers.arxiv_2310_09103.ShortestVector

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zou's Shortest-Vector Location Theorem

Formalization of Zou's theorem and its unconditional corollary from Section 4
(`QinAlgoirthmAndConsequences.tex`, lines 1471–1502) of Han Wu and
Guangwu Xu, *Qin's Algorithm, Continued Fractions and 2-dimensional Lattices*
(`arXiv:2310.09103v3`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Elimination of sums and differences**: `exists_sState_row_shortestVector`.
- **Monotonicity of s-state row norms away from the sign change**:
  `norm_sq_sStateVec_le_of_inner_nonpos`, `norm_sq_sStateVec_le_of_inner_pos`.
- **Zou's shortest-vector location theorem**: `exists_shortestVector_row_of_sign_change` (sharp
  sign change `I_{k₀} ≤ 0 < I_{k₀ + 1}`) and `zou_shortestVector_of_strict_sign_change`
  (`\label{thm:zou}`, strict sign change `I_{k₀} < 0 < I_{k₀ + 1}`).
- **Unique sign change and shortest vector**: `existsUnique_qinInner_sign_change`,
  `existsUnique_qinInner_sign_change_and_shortestVector`.
- **Non-vacuity witnesses**: `example_zou_38887_41130`, `example_two_five_sharp_sign_change`.
-/

public section

namespace Papers.arxiv_2310_09103

/-! ### 1. Step transitions, norm identities, and elimination of sums and differences -/

private theorem isShortestVector_of_norm_sq_le {a m : ℕ} (hm : 0 < m)
    {v w : EuclideanSpace ℝ (Fin 2)} (hv : IsShortestVector a m v)
    (hw_mem : w ∈ qinLattice a m) (hw_ne : w ≠ 0) (hsq : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2) :
    IsShortestVector a m w := by
  rw [isShortestVector_iff_forall_le hm] at hv ⊢
  have hvw : ‖v‖ ≤ ‖w‖ := hv.2.2 w hw_mem hw_ne
  have hle : ‖w‖ ≤ ‖v‖ := by nlinarith [norm_nonneg w, norm_nonneg v]
  exact ⟨hw_mem, hw_ne, fun u hu hu0 ↦ hle.trans (hv.2.2 u hu hu0)⟩

private theorem not_sv_row1 {a m k : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (hk : k ≤ qinSteps a m ha hm hcop) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : IsShortestVector a m v) (hlt : ‖sStateVec1 a m k‖ ^ 2 < ‖v‖ ^ 2) : False := by
  have hvw := ((isShortestVector_iff_forall_le (by omega)).mp hv).2.2 _
    (sStateVec1_mem_qinLattice ha hm hcop hk) (sStateVec1_ne_zero ha hm hcop hk)
  nlinarith [norm_nonneg (sStateVec1 a m k), norm_nonneg v]

private theorem not_sv_row2 {a m k : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (hk : k ≤ qinSteps a m ha hm hcop) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : IsShortestVector a m v) (hlt : ‖sStateVec2 a m k‖ ^ 2 < ‖v‖ ^ 2) : False := by
  have hvw := ((isShortestVector_iff_forall_le (by omega)).mp hv).2.2 _
    (sStateVec2_mem_qinLattice ha hm hcop hk) (sStateVec2_ne_zero ha hm hcop hk)
  nlinarith [norm_nonneg (sStateVec2 a m k), norm_nonneg v]

private theorem norm_add_sStateVec_sq (a m k : ℕ) :
    ‖sStateVec1 a m k + sStateVec2 a m k‖ ^ 2 =
      ‖sStateVec1 a m k‖ ^ 2 + ‖sStateVec2 a m k‖ ^ 2 + 2 * (qinInner a m k : ℝ) := by
  rw [sStateVec1_def, sStateVec2_def, intVec2_add, norm_intVec2_sq, norm_intVec2_sq,
    norm_intVec2_sq, qinInner_def]
  push_cast; ring

private theorem sStateVec_step_even {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {j : ℕ} (hj : j < qinSteps a m ha hm hcop) (he : Even j) :
    sStateVec1 a m (j + 1) = sStateVec1 a m j ∧
      sStateVec2 a m (j + 1) = sStateVec2 a m j + (qinQuot a m (j + 1) : ℤ) • sStateVec1 a m j := by
  have hpos := qinState_pos_entries ha hm hcop hj.le
  obtain ⟨hq, hst⟩ := qinState_step_even_eq ha hm hcop hj he
  have hqmul : qinQuot a m (j + 1) * qinState a m j 0 1 ≤ qinState a m j 1 1 := by
    rw [hq]; nlinarith [(leastPosDiv_spec hpos.2.2.1 hpos.2.1).2.2]
  refine ⟨by simp [sStateVec1_def, hst], ?_⟩
  rw [sStateVec2_def, sStateVec2_def, sStateVec1_def, hst, leastPosRem_def, hq,
    intVec2_smul, intVec2_add]
  simp only [mat2_10, mat2_11, intVec2_inj]
  exact ⟨by push_cast; ring, by rw [← hq]; push_cast [hqmul]; ring⟩

private theorem sStateVec_step_odd {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {j : ℕ} (hj : j < qinSteps a m ha hm hcop) (ho : Odd j) :
    sStateVec1 a m (j + 1) = sStateVec1 a m j + (qinQuot a m (j + 1) : ℤ) • sStateVec2 a m j ∧
      sStateVec2 a m (j + 1) = sStateVec2 a m j := by
  have hpos := qinState_pos_entries ha hm hcop hj.le
  obtain ⟨hq, hst⟩ := qinState_step_odd_eq ha hm hcop hj ho
  have hqmul : qinQuot a m (j + 1) * qinState a m j 1 1 ≤ qinState a m j 0 1 := by
    rw [hq]; nlinarith [(leastPosDiv_spec hpos.2.1 hpos.2.2.1).2.2]
  refine ⟨?_, by simp [sStateVec2_def, hst]⟩
  rw [sStateVec1_def, sStateVec1_def, sStateVec2_def, hst, leastPosRem_def, hq,
    intVec2_smul, intVec2_add]
  simp only [mat2_00, mat2_01, intVec2_inj]
  exact ⟨by push_cast; ring, by rw [← hq]; push_cast [hqmul]; ring⟩

private theorem norm_sq_sStateVec_succ_sub {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {j : ℕ} (hj : j < qinSteps a m ha hm hcop) :
    (Even j → ‖sStateVec1 a m (j + 1)‖ ^ 2 = ‖sStateVec1 a m j‖ ^ 2 ∧
      ‖sStateVec2 a m (j + 1)‖ ^ 2 - ‖sStateVec2 a m j‖ ^ 2 =
        (qinQuot a m (j + 1) : ℝ) * ((qinInner a m (j + 1) : ℝ) + (qinInner a m j : ℝ))) ∧
    (Odd j → ‖sStateVec2 a m (j + 1)‖ ^ 2 = ‖sStateVec2 a m j‖ ^ 2 ∧
      ‖sStateVec1 a m (j + 1)‖ ^ 2 - ‖sStateVec1 a m j‖ ^ 2 =
        (qinQuot a m (j + 1) : ℝ) * ((qinInner a m (j + 1) : ℝ) + (qinInner a m j : ℝ))) := by
  have hreal := qinInner_step_real ha hm hcop (Nat.succ_pos j) hj
  set q : ℝ := (qinQuot a m (j + 1) : ℝ)
  constructor
  · intro he
    obtain ⟨hv1, hv2⟩ := sStateVec_step_even ha hm hcop hj he
    have h1 : ‖sStateVec1 a m (j + 1)‖ ^ 2 = ‖sStateVec1 a m j‖ ^ 2 := by rw [hv1]
    have hnorm : ‖sStateVec2 a m (j + 1)‖ ^ 2 = ‖sStateVec2 a m j‖ ^ 2 +
        q ^ 2 * ‖sStateVec1 a m j‖ ^ 2 + 2 * q * (qinInner a m j : ℝ) := by
      conv_lhs => rw [hv2, sStateVec2_def, sStateVec1_def, intVec2_smul, intVec2_add,
        norm_intVec2_sq]
      rw [norm_sStateVec2_sq, norm_sStateVec1_sq, qinInner_def]; push_cast; ring
    have hi : (qinInner a m (j + 1) : ℝ) = (qinInner a m j : ℝ) + q * ‖sStateVec1 a m j‖ ^ 2 := by
      simpa [h1, q] using hreal.1 he.add_one
    exact ⟨h1, by rw [hnorm, hi]; ring⟩
  · intro ho
    obtain ⟨hv1, hv2⟩ := sStateVec_step_odd ha hm hcop hj ho
    have h2 : ‖sStateVec2 a m (j + 1)‖ ^ 2 = ‖sStateVec2 a m j‖ ^ 2 := by rw [hv2]
    have hnorm : ‖sStateVec1 a m (j + 1)‖ ^ 2 = ‖sStateVec1 a m j‖ ^ 2 +
        q ^ 2 * ‖sStateVec2 a m j‖ ^ 2 + 2 * q * (qinInner a m j : ℝ) := by
      conv_lhs => rw [hv1, sStateVec1_def, sStateVec2_def, intVec2_smul, intVec2_add,
        norm_intVec2_sq]
      rw [norm_sStateVec1_sq, norm_sStateVec2_sq, qinInner_def]; push_cast; ring
    have hi : (qinInner a m (j + 1) : ℝ) = (qinInner a m j : ℝ) + q * ‖sStateVec2 a m j‖ ^ 2 := by
      simpa [h2, q] using hreal.2 ho.add_one
    exact ⟨h2, by rw [hnorm, hi]; ring⟩

private theorem not_shortest_add_of_ge_two {a m k : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hk : k < qinSteps a m ha hm hcop) (hq : 2 ≤ qinQuot a m (k + 1)) :
    (Even k → ‖sStateVec1 a m k‖ ^ 2 < ‖sStateVec1 a m k + sStateVec2 a m k‖ ^ 2) ∧
    (Odd k → ‖sStateVec2 a m k‖ ^ 2 < ‖sStateVec1 a m k + sStateVec2 a m k‖ ^ 2) := by
  have hpos := qinState_pos_entries ha hm hcop hk.le
  have hx11 : (1 : ℝ) ≤ qinState a m k 0 0 := by exact_mod_cast hpos.1
  have hx21 : (0 : ℝ) ≤ qinState a m k 1 0 := Nat.cast_nonneg _
  constructor
  · intro he
    obtain ⟨hq_eq, _⟩ := qinState_step_even_eq ha hm hcop hk he
    have hdiv := leastPosDiv_spec hpos.2.2.1 hpos.2.1; rw [← hq_eq] at hdiv
    have hnat : 2 * qinState a m k 0 1 < qinState a m k 1 1 := by nlinarith [hdiv.1, hdiv.2.2]
    have hdiff : (qinState a m k 0 1 : ℝ) < qinState a m k 1 1 - qinState a m k 0 1 := by
      exact_mod_cast (by omega : (qinState a m k 0 1 : ℤ) < qinState a m k 1 1 - qinState a m k 0 1)
    rw [norm_sStateVec1_sq, sStateVec1_def, sStateVec2_def, intVec2_add, norm_intVec2_sq]
    have hx12 : (1 : ℝ) ≤ qinState a m k 0 1 := by exact_mod_cast hpos.2.1
    push_cast; nlinarith
  · intro ho
    obtain ⟨hq_eq, _⟩ := qinState_step_odd_eq ha hm hcop hk ho
    have hdiv := leastPosDiv_spec hpos.2.1 hpos.2.2.1; rw [← hq_eq] at hdiv
    have hnat : 2 * qinState a m k 1 1 < qinState a m k 0 1 := by nlinarith [hdiv.1, hdiv.2.2]
    have hdiff : (qinState a m k 1 1 : ℝ) < qinState a m k 0 1 - qinState a m k 1 1 := by
      exact_mod_cast (by omega : (qinState a m k 1 1 : ℤ) < qinState a m k 0 1 - qinState a m k 1 1)
    rw [norm_sStateVec2_sq, sStateVec1_def, sStateVec2_def, intVec2_add, norm_intVec2_sq]
    have hx22 : (1 : ℝ) ≤ qinState a m k 1 1 := by exact_mod_cast hpos.2.2.1
    push_cast; nlinarith

private theorem not_shortest_sub_of_ge_two {a m j : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hj : j < qinSteps a m ha hm hcop) (hq : 2 ≤ qinQuot a m (j + 1)) :
    (Even j →
      ‖sStateVec1 a m (j + 1)‖ ^ 2 < ‖sStateVec1 a m (j + 1) - sStateVec2 a m (j + 1)‖ ^ 2) ∧
    (Odd j →
      ‖sStateVec2 a m (j + 1)‖ ^ 2 < ‖sStateVec1 a m (j + 1) - sStateVec2 a m (j + 1)‖ ^ 2) := by
  have hpos := qinState_pos_entries ha hm hcop hj
  have hpos_j := qinState_pos_entries ha hm hcop hj.le
  have hx12 : (1 : ℝ) ≤ qinState a m (j + 1) 0 1 := by exact_mod_cast hpos.2.1
  have hx22 : (1 : ℝ) ≤ qinState a m (j + 1) 1 1 := by exact_mod_cast hpos.2.2.1
  constructor
  · intro he
    obtain ⟨_, hst⟩ := qinState_step_even_eq ha hm hcop hj he
    have hnat : 2 * qinState a m (j + 1) 0 0 ≤ qinState a m (j + 1) 1 0 := by
      rw [hst, mat2_00, mat2_10]; nlinarith [hpos_j.1]
    have hx_ge : (qinState a m (j + 1) 0 0 : ℝ) ≤
        qinState a m (j + 1) 1 0 - qinState a m (j + 1) 0 0 := by
      exact_mod_cast (by omega : (qinState a m (j + 1) 0 0 : ℤ) ≤
        qinState a m (j + 1) 1 0 - qinState a m (j + 1) 0 0)
    rw [norm_sStateVec1_sq, sStateVec1_def, sStateVec2_def, intVec2_sub, norm_intVec2_sq]
    have hx11 : (1 : ℝ) ≤ qinState a m (j + 1) 0 0 := by exact_mod_cast hpos.1
    push_cast; nlinarith
  · intro ho
    obtain ⟨_, hst⟩ := qinState_step_odd_eq ha hm hcop hj ho
    have hnat : 2 * qinState a m (j + 1) 1 0 < qinState a m (j + 1) 0 0 := by
      rw [hst, mat2_10, mat2_00]; nlinarith [hpos_j.1]
    have hx_gt : (qinState a m (j + 1) 1 0 : ℝ) <
        qinState a m (j + 1) 0 0 - qinState a m (j + 1) 1 0 := by
      exact_mod_cast (by omega : (qinState a m (j + 1) 1 0 : ℤ) <
        qinState a m (j + 1) 0 0 - qinState a m (j + 1) 1 0)
    rw [norm_sStateVec2_sq, sStateVec1_def, sStateVec2_def, intVec2_sub, norm_intVec2_sq]
    have hx21 : (0 : ℝ) ≤ qinState a m (j + 1) 1 0 := Nat.cast_nonneg _
    push_cast; nlinarith

/-- Every lattice $\Lambda(a, m)$ (`1 < a < m`, `Nat.Coprime a m`) admits a shortest vector
appearing directly as a row vector of some s-state $\widehat{\mathcal{X}_k}$ (`k ≤ N`). -/
theorem exists_sState_row_shortestVector {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    ∃ k ≤ qinSteps a m ha hm hcop,
      IsShortestVector a m (sStateVec1 a m k) ∨ IsShortestVector a m (sStateVec2 a m k) := by
  set N := qinSteps a m ha hm hcop
  obtain ⟨k, hkN, v, hv_mem, hv_sv⟩ := exists_sState_shortestVector ha hm hcop
  rcases hv_mem with rfl | rfl | rfl | rfl
  · exact ⟨k, hkN, Or.inl hv_sv⟩
  · exact ⟨k, hkN, Or.inr hv_sv⟩
  · rcases eq_or_lt_of_le hkN with rfl | hk_lt
    · refine ⟨N, le_rfl, Or.inl ?_⟩
      by_contra hns
      have hpos := qinInner_final_pos_of_sStateVec1_not_shortest ha hm hcop hns
      refine not_sv_row1 ha hm hcop le_rfl hv_sv ?_
      rw [norm_add_sStateVec_sq, norm_sStateVec2_sq]
      have h22 : (1 : ℝ) ≤ qinState a m N 1 1 := by
        exact_mod_cast (qinState_pos_entries ha hm hcop le_rfl).2.2.1
      have hi : (0 : ℝ) < qinInner a m N := by exact_mod_cast hpos
      nlinarith
    · have hq1 : 1 ≤ qinQuot a m (k + 1) := one_le_qinQuot ha hm hcop (Nat.succ_pos k) hk_lt
      rcases Nat.even_or_odd k with he | ho
      · rcases eq_or_lt_of_le hq1 with hq_eq | hq_gt
        · obtain ⟨_, hv2⟩ := sStateVec_step_even ha hm hcop hk_lt he
          exact ⟨k + 1, hk_lt, Or.inr (by simpa [hv2, ← hq_eq, add_comm] using hv_sv)⟩
        · exact False.elim (not_sv_row1 ha hm hcop hk_lt.le hv_sv
            ((not_shortest_add_of_ge_two ha hm hcop hk_lt hq_gt).1 he))
      · rcases eq_or_lt_of_le hq1 with hq_eq | hq_gt
        · obtain ⟨hv1, _⟩ := sStateVec_step_odd ha hm hcop hk_lt ho
          exact ⟨k + 1, hk_lt, Or.inl (by simpa [hv1, ← hq_eq] using hv_sv)⟩
        · exact False.elim (not_sv_row2 ha hm hcop hk_lt.le hv_sv
            ((not_shortest_add_of_ge_two ha hm hcop hk_lt hq_gt).2 ho))
  · rcases eq_or_ne k 0 with rfl | hk0
    · refine False.elim (not_sv_row1 ha hm hcop (Nat.zero_le _) hv_sv ?_)
      rw [sStateVec1_init, sStateVec2_init, intVec2_sub, norm_intVec2_sq, norm_intVec2_sq]
      push_cast
      have haR : (1 : ℝ) < a := by exact_mod_cast ha
      have hmR : (a : ℝ) < m := by exact_mod_cast hm
      nlinarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
      have hj : j < N := hkN
      have hq1 : 1 ≤ qinQuot a m (j + 1) := one_le_qinQuot ha hm hcop (Nat.succ_pos j) hj
      rcases Nat.even_or_odd j with he | ho
      · rcases eq_or_lt_of_le hq1 with hq_eq | hq_gt
        · obtain ⟨hv1, hv2⟩ := sStateVec_step_even ha hm hcop hj he
          exact ⟨j, hj.le, Or.inr (isShortestVector_neg_iff.mp
            (by simpa [hv1, hv2, ← hq_eq] using hv_sv))⟩
        · exact False.elim (not_sv_row1 ha hm hcop hkN hv_sv
            ((not_shortest_sub_of_ge_two ha hm hcop hj hq_gt).1 he))
      · rcases eq_or_lt_of_le hq1 with hq_eq | hq_gt
        · obtain ⟨hv1, hv2⟩ := sStateVec_step_odd ha hm hcop hj ho
          exact ⟨j, hj.le, Or.inl (by simpa [hv1, hv2, ← hq_eq] using hv_sv)⟩
        · exact False.elim (not_sv_row2 ha hm hcop hkN hv_sv
            ((not_shortest_sub_of_ge_two ha hm hcop hj hq_gt).2 ho))

/-! ### 2. Norm monotonicity away from the sign change and Zou's theorem -/

/-- When $\mathcal{I}_{k_0} \le 0$ and $k \le k_0 \le N$, the Euclidean norms of both s-state
row vectors are no larger at $k_0$ than at $k$. -/
theorem norm_sq_sStateVec_le_of_inner_nonpos {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k k₀ : ℕ} (hk : k ≤ k₀) (hk₀ : k₀ ≤ qinSteps a m ha hm hcop)
    (hnonpos : qinInner a m k₀ ≤ 0) :
    ‖sStateVec1 a m k₀‖ ^ 2 ≤ ‖sStateVec1 a m k‖ ^ 2 ∧
      ‖sStateVec2 a m k₀‖ ^ 2 ≤ ‖sStateVec2 a m k‖ ^ 2 := by
  induction k₀ with
  | zero => rcases Nat.eq_zero_of_le_zero hk with rfl; exact ⟨le_rfl, le_rfl⟩
  | succ k₀ ih =>
    rcases eq_or_lt_of_le hk with rfl | hk_lt
    · exact ⟨le_rfl, le_rfl⟩
    · have hk₀_lt : k₀ < qinSteps a m ha hm hcop := hk₀
      have hinc := qinInner_lt_succ ha hm hcop hk₀_lt
      obtain ⟨ih1, ih2⟩ := ih (Nat.lt_succ_iff.mp hk_lt) hk₀_lt.le (by omega)
      have hsub := norm_sq_sStateVec_succ_sub ha hm hcop hk₀_lt
      have hprod : (qinQuot a m (k₀ + 1) : ℝ) *
          ((qinInner a m (k₀ + 1) : ℝ) + (qinInner a m k₀ : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : qinInner a m (k₀ + 1) + qinInner a m k₀ ≤ 0))
      rcases Nat.even_or_odd k₀ with he | ho
      · obtain ⟨h1, h2⟩ := hsub.1 he; exact ⟨by linarith, by linarith⟩
      · obtain ⟨h2, h1⟩ := hsub.2 ho; exact ⟨by linarith, by linarith⟩

/-- When $0 < \mathcal{I}_{k_1}$ and $k_1 \le k \le N$, the Euclidean norms of both s-state
row vectors are no larger at $k_1$ than at $k$. -/
theorem norm_sq_sStateVec_le_of_inner_pos {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k₁ k : ℕ} (hk₁ : k₁ ≤ k) (hk : k ≤ qinSteps a m ha hm hcop)
    (hpos : 0 < qinInner a m k₁) :
    ‖sStateVec1 a m k₁‖ ^ 2 ≤ ‖sStateVec1 a m k‖ ^ 2 ∧
      ‖sStateVec2 a m k₁‖ ^ 2 ≤ ‖sStateVec2 a m k‖ ^ 2 := by
  induction k with
  | zero => rcases Nat.eq_zero_of_le_zero hk₁ with rfl; exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rcases eq_or_lt_of_le hk₁ with rfl | hk_lt
    · exact ⟨le_rfl, le_rfl⟩
    · have hk_lt_N : k < qinSteps a m ha hm hcop := hk
      have hk₁_le : k₁ ≤ k := Nat.lt_succ_iff.mp hk_lt
      obtain ⟨ih1, ih2⟩ := ih hk₁_le hk_lt_N.le
      have hk_pos : 0 < qinInner a m k := by
        rcases eq_or_lt_of_le hk₁_le with rfl | hlt
        · exact hpos
        · exact hpos.trans (qinInner_strictMono ha hm hcop hlt hk_lt_N.le)
      have hk1_pos := hk_pos.trans (qinInner_lt_succ ha hm hcop hk_lt_N)
      have hsub := norm_sq_sStateVec_succ_sub ha hm hcop hk_lt_N
      have hprod : (0 : ℝ) ≤ (qinQuot a m (k + 1) : ℝ) *
          ((qinInner a m (k + 1) : ℝ) + (qinInner a m k : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : 0 ≤ qinInner a m (k + 1) + qinInner a m k))
      rcases Nat.even_or_odd k with he | ho
      · obtain ⟨h1, h2⟩ := hsub.1 he; exact ⟨by linarith, by linarith⟩
      · obtain ⟨h2, h1⟩ := hsub.2 ho; exact ⟨by linarith, by linarith⟩

/-- Sharp form of Zou's theorem: whenever $\mathcal{I}_{k_0} \le 0 < \mathcal{I}_{k_0 + 1}$, we
have $k_0 < N$ and at least one of the four row vectors of $\widehat{\mathcal{X}_{k_0}}$ and
$\widehat{\mathcal{X}_{k_0 + 1}}$ is a shortest vector of $\Lambda(a, m)$. -/
theorem exists_shortestVector_row_of_sign_change {a m k₀ : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hk0_nonpos : qinInner a m k₀ ≤ 0)
    (hk1_pos : 0 < qinInner a m (k₀ + 1)) :
    k₀ < qinSteps a m ha hm hcop ∧
      (IsShortestVector a m (sStateVec1 a m k₀) ∨ IsShortestVector a m (sStateVec2 a m k₀) ∨
        IsShortestVector a m (sStateVec1 a m (k₀ + 1)) ∨
        IsShortestVector a m (sStateVec2 a m (k₀ + 1))) := by
  have hm0 : 0 < m := by omega
  have hk0_lt : k₀ < qinSteps a m ha hm hcop := by
    by_contra hge; push Not at hge
    have hst0 := qinState_eq_final_of_le ha hm hcop hge
    have hst1 := qinState_eq_final_of_le ha hm hcop (by omega : qinSteps a m ha hm hcop ≤ k₀ + 1)
    have heq : qinInner a m k₀ = qinInner a m (k₀ + 1) := by
      rw [qinInner_def, qinInner_def, hst0, hst1]
    omega
  refine ⟨hk0_lt, ?_⟩
  obtain ⟨k, hkN, hrow⟩ := exists_sState_row_shortestVector ha hm hcop
  rcases le_or_gt k k₀ with hk_le | hk_gt
  · obtain ⟨h1, h2⟩ := norm_sq_sStateVec_le_of_inner_nonpos ha hm hcop hk_le hk0_lt.le hk0_nonpos
    rcases hrow with hsv | hsv
    · exact Or.inl (isShortestVector_of_norm_sq_le hm0 hsv
        (sStateVec1_mem_qinLattice ha hm hcop hk0_lt.le)
        (sStateVec1_ne_zero ha hm hcop hk0_lt.le) h1)
    · exact Or.inr (Or.inl (isShortestVector_of_norm_sq_le hm0 hsv
        (sStateVec2_mem_qinLattice ha hm hcop hk0_lt.le)
        (sStateVec2_ne_zero ha hm hcop hk0_lt.le) h2))
  · obtain ⟨h1, h2⟩ := norm_sq_sStateVec_le_of_inner_pos ha hm hcop hk_gt hkN hk1_pos
    rcases hrow with hsv | hsv
    · exact Or.inr (Or.inr (Or.inl (isShortestVector_of_norm_sq_le hm0 hsv
        (sStateVec1_mem_qinLattice ha hm hcop hk0_lt)
        (sStateVec1_ne_zero ha hm hcop hk0_lt) h1)))
    · exact Or.inr (Or.inr (Or.inr (isShortestVector_of_norm_sq_le hm0 hsv
        (sStateVec2_mem_qinLattice ha hm hcop hk0_lt)
        (sStateVec2_ne_zero ha hm hcop hk0_lt) h2)))

/-- Zou's theorem: if $\mathcal{I}_{k_0} < 0 < \mathcal{I}_{k_0 + 1}$, then
at least one of the four row vectors of $\widehat{\mathcal{X}_{k_0}}$ and
$\widehat{\mathcal{X}_{k_0 + 1}}$ is a shortest vector of $\Lambda(a, m)$. -/
theorem zou_shortestVector_of_strict_sign_change {a m k₀ : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hk0_neg : qinInner a m k₀ < 0)
    (hk1_pos : 0 < qinInner a m (k₀ + 1)) :
    IsShortestVector a m (sStateVec1 a m k₀) ∨ IsShortestVector a m (sStateVec2 a m k₀) ∨
      IsShortestVector a m (sStateVec1 a m (k₀ + 1)) ∨
      IsShortestVector a m (sStateVec2 a m (k₀ + 1)) :=
  (exists_shortestVector_row_of_sign_change ha hm hcop hk0_neg.le hk1_pos).2

/-- Whenever $\mathcal{I}_N > 0$, there exists a unique index $k_0 < N$ where the inner product
crosses zero ($\mathcal{I}_{k_0} \le 0 < \mathcal{I}_{k_0 + 1}$). -/
theorem existsUnique_qinInner_sign_change {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) (hpos : 0 < qinInner a m (qinSteps a m ha hm hcop)) :
    ∃! k₀ : ℕ, k₀ < qinSteps a m ha hm hcop ∧
      qinInner a m k₀ ≤ 0 ∧ 0 < qinInner a m (k₀ + 1) := by
  obtain ⟨k₀, hk0_lt, hk0_nonpos, hk0_pos, _⟩ :=
    exists_qinInner_sign_change_and_min_abs ha hm hcop hpos
  refine ⟨k₀, ⟨hk0_lt, hk0_nonpos, hk0_pos⟩, fun k₁ ⟨hk1_lt, hk1_nonpos, hk1_pos⟩ ↦ ?_⟩
  rcases lt_trichotomy k₁ k₀ with hlt | rfl | hgt
  · have hle : qinInner a m (k₁ + 1) ≤ qinInner a m k₀ :=
      (Nat.add_one_le_of_lt hlt).eq_or_lt.elim (fun he ↦ he ▸ le_rfl)
        fun hlt' ↦ (qinInner_strictMono ha hm hcop hlt' hk0_lt.le).le
    omega
  · rfl
  · have hle : qinInner a m (k₀ + 1) ≤ qinInner a m k₁ :=
      (Nat.add_one_le_of_lt hgt).eq_or_lt.elim (fun he ↦ he ▸ le_rfl)
        fun hlt' ↦ (qinInner_strictMono ha hm hcop hlt' hk1_lt.le).le
    omega

/-- Unconditional corollary in the nontrivial case where $\widehat{v_1}^{(N)} = (a^{-1}, -1)$ is
not a shortest vector: there exists a unique sign-change index $k_0 < N$ with
$\mathcal{I}_{k_0} \le 0 < \mathcal{I}_{k_0 + 1}$, and at least one of the four row vectors of
$\widehat{\mathcal{X}_{k_0}}$ and $\widehat{\mathcal{X}_{k_0 + 1}}$ is a shortest vector of
$\Lambda(a, m)$. -/
theorem existsUnique_qinInner_sign_change_and_shortestVector {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m)
    (hns : ¬ IsShortestVector a m (sStateVec1 a m (qinSteps a m ha hm hcop))) :
    ∃! k₀ : ℕ, k₀ < qinSteps a m ha hm hcop ∧ qinInner a m k₀ ≤ 0 ∧ 0 < qinInner a m (k₀ + 1) ∧
      (IsShortestVector a m (sStateVec1 a m k₀) ∨ IsShortestVector a m (sStateVec2 a m k₀) ∨
        IsShortestVector a m (sStateVec1 a m (k₀ + 1)) ∨
        IsShortestVector a m (sStateVec2 a m (k₀ + 1))) := by
  have hpos := qinInner_final_pos_of_sStateVec1_not_shortest ha hm hcop hns
  obtain ⟨k₀, ⟨hk0_lt, hk0_nonpos, hk0_pos⟩, huniq⟩ :=
    existsUnique_qinInner_sign_change ha hm hcop hpos
  have hrow := (exists_shortestVector_row_of_sign_change ha hm hcop hk0_nonpos hk0_pos).2
  exact ⟨k₀, ⟨hk0_lt, hk0_nonpos, hk0_pos, hrow⟩,
    fun k₁ ⟨hk1_lt, hk1_nonpos, hk1_pos, _⟩ ↦ huniq k₁ ⟨hk1_lt, hk1_nonpos, hk1_pos⟩⟩

/-! ### 3. Non-vacuity witnesses -/

/-- Non-vacuity witness for Zou's strict sign-change theorem on $\Lambda(38887, 41130)$. -/
theorem example_zou_38887_41130 :
    1 < 38887 ∧ 38887 < 41130 ∧ Nat.Coprime 38887 41130 ∧
      qinInner 38887 41130 4 < 0 ∧ 0 < qinInner 38887 41130 5 ∧
      IsShortestVector 38887 41130 (sStateVec1 38887 41130 4) := by
  have hss := example_sStates_and_inner; have hsv := example_shortestVector
  refine ⟨example_params.1, example_params.2.1, example_params.2.2,
    hss.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hss.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  rw [← hsv.2.1]; exact hsv.1

/-- Non-vacuity witness for the sharp sign-change theorem on $\Lambda(2, 5)$ where
$\mathcal{I}_1 = 0 \le 0 < \mathcal{I}_2 = 5$ and $\widehat{v_1}^{(1)} = (1, -2)$ is shortest. -/
theorem example_two_five_sharp_sign_change :
    1 < 2 ∧ 2 < 5 ∧ Nat.Coprime 2 5 ∧ qinInner 2 5 1 ≤ 0 ∧ 0 < qinInner 2 5 2 ∧
      IsShortestVector 2 5 (sStateVec1 2 5 1) := by
  have hs1 : qinState 2 5 1 = mat2 1 2 2 1 := by
    rw [qinState_succ, qinState_zero, qinInit_def, mat2_01,
      ite_eq_right (by decide : (2 : ℕ) ≠ 1), qinStep_of_gt (by simp)]
    simp [leastPosQuot_def, leastPosRem_def]
  have hs2 : qinState 2 5 2 = mat2 3 1 2 1 := by
    rw [qinState_succ, hs1, mat2_01,
      ite_eq_right (by decide : (2 : ℕ) ≠ 1), qinStep_of_lt (by simp)]
    simp [leastPosQuot_def, leastPosRem_def]
  refine ⟨by decide, by decide, by decide,
    by simp [qinInner_def, hs1], by simp [qinInner_def, hs2], ?_⟩
  have hv : sStateVec1 2 5 1 = intVec2 1 (-2) := by simp [sStateVec1_def, hs1]
  rw [hv, isShortestVector_iff_forall_le (by decide : 0 < 5)]
  refine ⟨by rw [intVec2_mem_qinLattice_iff]; norm_num,
    intVec2_ne_zero_iff.mpr (Or.inl one_ne_zero), ?_⟩
  rintro w hwL hw0
  obtain ⟨x, y, rfl, t, ht⟩ := mem_qinLattice_iff.mp hwL
  have hxy0 : x ≠ 0 ∨ y ≠ 0 := intVec2_ne_zero_iff.mp hw0
  have hsq_int : (5 : ℤ) ≤ x ^ 2 + y ^ 2 := by
    by_contra hlt
    obtain ⟨hx1, hx2⟩ : -2 ≤ x ∧ x ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hy1, hy2⟩ : -2 ≤ y ∧ y ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨ht1, ht2⟩ : -1 ≤ t ∧ t ≤ 1 := by omega
    have hy_eq : y = 5 * t - 2 * x := by omega
    rw [hy_eq] at hlt hxy0
    interval_cases t <;> interval_cases x <;> first | (norm_num at hlt; done) | norm_num at hxy0
  have hsq_real : ‖intVec2 1 (-2)‖ ^ 2 ≤ ‖intVec2 x y‖ ^ 2 := by
    rw [norm_intVec2_sq, norm_intVec2_sq]
    have hr : (5 : ℝ) ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by exact_mod_cast hsq_int
    norm_num; linarith
  nlinarith [norm_nonneg (intVec2 1 (-2)), norm_nonneg (intVec2 x y)]

end Papers.arxiv_2310_09103
