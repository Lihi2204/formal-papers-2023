module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.ShellDiagBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Off-Diagonal Shell Creation Upper Bounds and Counterexample

This module formalizes the off-diagonal shell creation upper bounds ($r \ne l$), the genuine-carrier
counterexample refuting the un-squared linear factor $(i_n + 1)$ in Eq.
`\label{F_n_A_l_upper_bound_v1}`,
the multiplicity-controlled off-diagonal finite-sum upper bound, and the uniform $\varepsilon_3$
dominance estimate from Section 7 of Mads J. Damgaard, *Self-adjointness of a simplified Dirac
interaction operator without any cutoffs* (`arXiv:2311.12870v1`), proved under standard Lean
axioms.

## Main declarations and source correspondence

* Section 7, Eqs. `\label{F_n_A_l_upper_bound_v1}`, `\label{F_n_A_l_upper_bound_sum}`,
  `\label{epsilon_3_bound}`: `offDiag_shell_norm_sq_le`, `offDiag_shell_20000_norm_sq_ge`,
  `offDiag_20000_linear_coeff_lt`, `offDiag_shell_20000_linear_lt`,
  `not_offDiag_shell_norm_sq_le_linear`, `card_offDiag_active_shell_le`,
  `offDiag_sum_norm_sq_le`, `offDiag_coeff_le_eps_of_pWeightNat_ge`,
  `exists_nat_offDiag_coeff_le_eps`, `exists_box_offDiag_coeff_le_eps`.

## Formalization notes

* In Section 7, Eq. `\label{F_n_A_l_upper_bound_v1}` (`main.tex` line 2162), rewriting
  $e^{-(N+1)/2} \big/ \prod_{j \ne n} (i_j^2 + 1)$ in terms of
  $\sqrt{p'_{N+1}(i_1, \dots, i_N)} = e^{(N+1)/2} \prod_{j=1}^N (i_j^2 + 1)$ requires the
  quadratic numerator factor $(i_n^2 + 1)$ rather than $(i_n + 1)$. With $(i_n + 1)$, the display
  fails for $N = 1$, $i_0 = 20000$ (`not_offDiag_shell_norm_sq_le_linear`). Replacing $(i_n + 1)$
  by $(i_n^2 + 1)$ (`offDiag_shell_norm_sq_le`) leaves Eq. `\label{epsilon_3_bound}` and all
  subsequent arguments unchanged because $(i_n^2 + 1) / \sqrt{p'_{N+1}(\mathbf{i})} \le 1$.
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12870

private theorem one_le_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, (1 : ℝ) ≤ f j) : (1 : ℝ) ≤ ∏ j ∈ s, f j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    have h1 : (1 : ℝ) ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : (1 : ℝ) ≤ ∏ j ∈ s, f j := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    nlinarith

private theorem prod_le_prod_finset {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j) (hfg : ∀ j ∈ s, f j ≤ g j) :
    (∏ j ∈ s, f j) ≤ ∏ j ∈ s, g j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_cons_self a s))
    have hp : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj ↦
      hf j (Finset.mem_cons_of_mem hj)
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_cons_of_mem hj))) hp hga

private theorem offDiag_slice_subset_ball3 {N : ℕ} {r l : Fin (N + 1)} {n' : Fin N}
    (hn' : l.succAbove n' = r) (i : Fin N → ℕ) {y : ConfigSpace N} (hys : y.1 ∈ shellBox N i) :
    {q : Vec3 | insertCoord l q y.1 ∈ setFAt N r} ⊆
      ball3 (Real.sqrt (Real.sqrt 2 * (((i n' : ℝ) ^ 2 + 1) *
        Real.sqrt (Real.log ((i n' : ℝ) + 1)) / Real.sqrt (pWeightNat N i)))) := by
  classical
  intro q hq
  let k := insertCoord l q y.1
  have hkr : k r = y.1 n' := by rw [← hn']; exact insertCoord_apply_succAbove l q y.1 n'
  have hkE : Real.exp (pWeight N (removeCoord r k) / 2) < ‖y.1 n'‖ := by
    simpa [hkr] using ((mem_shellEAt_iff N r k).mp ((mem_setFAt_iff N r _).mp hq).2).1
  have h1_lt : 1 < ‖y.1 n'‖ :=
    (Real.one_lt_exp_iff.mpr (div_pos (pWeight_pos N _) zero_lt_two)).trans hkE
  have hp_lt_log : pWeight N (removeCoord r k) < 2 * Real.log ((i n' : ℝ) + 1) := by
    have hlog1 := (Real.lt_log_iff_exp_lt (zero_lt_one.trans h1_lt)).mpr hkE
    have hlog2 := Real.log_le_log (zero_lt_one.trans h1_lt)
      ((mem_unitShell3_iff _ _).mp ((mem_shellBox_iff N i _).mp hys n')).1.le
    linarith
  have hprod_r : ∏ m : Fin (N + 1), (‖k m‖ ^ 2 + 1) ^ 2 =
      (‖y.1 n'‖ ^ 2 + 1) ^ 2 * ∏ j : Fin N, (‖removeCoord r k j‖ ^ 2 + 1) ^ 2 := by
    simp only [removeCoord_apply, ← hkr]
    exact Fin.prod_univ_succAbove (fun m ↦ (‖k m‖ ^ 2 + 1) ^ 2) r
  have hprod_l : ∏ m : Fin (N + 1), (‖k m‖ ^ 2 + 1) ^ 2 =
      (‖q‖ ^ 2 + 1) ^ 2 * ((‖y.1 n'‖ ^ 2 + 1) ^ 2 *
        ∏ j ∈ Finset.univ.erase n', (‖y.1 j‖ ^ 2 + 1) ^ 2) := by
    rw [Fin.prod_univ_succAbove (fun m ↦ (‖k m‖ ^ 2 + 1) ^ 2) l]
    simp only [k, insertCoord_apply_self, insertCoord_apply_succAbove]
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin N ↦ (‖y.1 j‖ ^ 2 + 1) ^ 2)
      (Finset.mem_univ n')]
  have hrem_eq : ∏ j : Fin N, (‖removeCoord r k j‖ ^ 2 + 1) ^ 2 =
      (‖q‖ ^ 2 + 1) ^ 2 * ∏ j ∈ Finset.univ.erase n', (‖y.1 j‖ ^ 2 + 1) ^ 2 := by
    have hc : (‖y.1 n'‖ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
    have heq := hprod_r.symm.trans hprod_l
    rw [mul_left_comm] at heq
    exact mul_left_cancel₀ hc heq
  have herase_ge : ∏ j ∈ Finset.univ.erase n', ((i j : ℝ) ^ 2 + 1) ^ 2 ≤
      ∏ j ∈ Finset.univ.erase n', (‖y.1 j‖ ^ 2 + 1) ^ 2 :=
    prod_le_prod_finset _ _ _ (fun _ _ ↦ by positivity) fun j _ ↦ by
      have hj : (i j : ℝ) ≤ ‖y.1 j‖ :=
        ((mem_unitShell3_iff _ _).mp ((mem_shellBox_iff N i _).mp hys j)).2
      have h0 : (0 : ℝ) ≤ (i j : ℝ) := Nat.cast_nonneg _
      gcongr
  have hp_nat : pWeightNat N i = Real.exp ((N + 1 : ℕ) : ℝ) *
      (((i n' : ℝ) ^ 2 + 1) ^ 2 * ∏ j ∈ Finset.univ.erase n', ((i j : ℝ) ^ 2 + 1) ^ 2) := by
    rw [pWeightNat_apply, ← Finset.mul_prod_erase Finset.univ
      (fun j : Fin N ↦ ((i j : ℝ) ^ 2 + 1) ^ 2) (Finset.mem_univ n')]
  have hq4 : (‖q‖ ^ 2) ^ 2 * pWeightNat N i <
      2 * ((i n' : ℝ) ^ 2 + 1) ^ 2 * Real.log ((i n' : ℝ) + 1) := by
    have hq_le : (‖q‖ ^ 2) ^ 2 ≤ (‖q‖ ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖q‖]
    have hmul1 : (‖q‖ ^ 2 + 1) ^ 2 * pWeightNat N i ≤
        ((i n' : ℝ) ^ 2 + 1) ^ 2 * pWeight N (removeCoord r k) := by
      rw [hp_nat, pWeight_apply, hrem_eq]
      have hexp : 0 ≤ Real.exp ((N + 1 : ℕ) : ℝ) * ((i n' : ℝ) ^ 2 + 1) ^ 2 *
          (‖q‖ ^ 2 + 1) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left herase_ge hexp]
    have hpos_i : 0 < ((i n' : ℝ) ^ 2 + 1) ^ 2 := by positivity
    have hp_pos' : 0 < pWeightNat N i := pWeightNat_pos N i
    nlinarith
  let B := Real.sqrt 2 * (((i n' : ℝ) ^ 2 + 1) *
    Real.sqrt (Real.log ((i n' : ℝ) + 1)) / Real.sqrt (pWeightNat N i))
  have hlog_nn : 0 ≤ Real.log ((i n' : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (i n') : (0 : ℝ) ≤ i n')])
  have hB_sq : B ^ 2 =
      2 * ((i n' : ℝ) ^ 2 + 1) ^ 2 * Real.log ((i n' : ℝ) + 1) / pWeightNat N i := by
    dsimp [B]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hlog_nn,
      Real.sq_sqrt (pWeightNat_pos N i).le]
    ring
  have hsq_lt : (‖q‖ ^ 2) ^ 2 < B ^ 2 := by
    rw [hB_sq, lt_div_iff₀ (pWeightNat_pos N i)]; exact hq4
  have hB_nn : 0 ≤ B := by positivity
  have hq2_lt_B : ‖q‖ ^ 2 < B := by
    by_contra hge; rw [not_lt] at hge
    exact hsq_lt.not_ge (pow_le_pow_left₀ hB_nn hge 2)
  rw [mem_ball3_iff]; exact (Real.lt_sqrt (norm_nonneg q)).mpr hq2_lt_B

/-- For $r \ne l$ ($l.\mathrm{succAbove}\, n' = r$), the off-diagonal shell creation piece lies in
$L^2$ and satisfies the repaired quadratic upper bound (`\label{F_n_A_l_upper_bound_v1}`). -/
theorem offDiag_shell_norm_sq_le {N : ℕ} {r l : Fin (N + 1)} {n' : Fin N}
    (hn' : l.succAbove n' = r) (i : Fin N → ℕ) (g : SectorHilbert N) :
    MemLp ((setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusTerm N l (shellPiece N i g))) 2 volume ∧
      (eLpNorm ((setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
          (aPlusTerm N l (shellPiece N i g))) 2 volume).toReal ^ 2 ≤
        2 * Real.sqrt 2 * Real.pi *
          (((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)) /
            Real.sqrt (pWeightNat N i)) * ‖shellPiece N i g‖ ^ 2 := by
  let B := Real.sqrt 2 * (((i n' : ℝ) ^ 2 + 1) *
    Real.sqrt (Real.log ((i n' : ℝ) + 1)) / Real.sqrt (pWeightNat N i))
  have hB_nn : 0 ≤ B := by positivity
  have hmain := memLp_and_norm_sq_indicator_aPlusTerm_le l (measurableSet_setFAt N r)
    (shellPiece N i g) (C := 2 * Real.pi * B) (by positivity) (by
      filter_upwards [coeFn_shellPiece N i g] with y hy hne
      have hys := mem_shellBox_of_shellPiece_ne_zero hy hne
      refine ⟨ball3 (Real.sqrt B), measurableSet_ball3 _, integrableOn_inv_norm_ball3 _,
        offDiag_slice_subset_ball3 hn' i hys, ?_⟩
      rw [integral_ball3_inv_norm (Real.sqrt_nonneg B), Real.sq_sqrt hB_nn])
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  have h1_le : (1 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hinv : (N + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
  have hnn : 0 ≤ (2 * Real.pi * B) * ‖shellPiece N i g‖ ^ 2 := by positivity
  calc
    (N + 1 : ℝ)⁻¹ * (2 * Real.pi * B) * ‖shellPiece N i g‖ ^ 2
      ≤ 1 * ((2 * Real.pi * B) * ‖shellPiece N i g‖ ^ 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hinv hnn
    _ = _ := by dsimp [B]; ring

/-- Quantitative lower bound on the $N = 1$, $i_0 = 20000$, $r = 0$, $l = 1$ off-diagonal shell
piece for an arbitrary $1$-photon state $g \in \mathrm{SectorHilbert}\, 1$. -/
theorem offDiag_shell_20000_norm_sq_ge (g : SectorHilbert 1) :
    Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt (Real.log 20000) *
        ‖shellPiece 1 (fun _ ↦ 20000) g‖ ^ 2 ≤
      (eLpNorm ((setFAt 1 0 ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusTerm 1 1 (shellPiece 1 (fun _ ↦ 20000) g))) 2 volume).toReal ^ 2 := by
  let i₀ : Fin 1 → ℕ := fun _ ↦ 20000
  have hlp := (offDiag_shell_norm_sq_le (rfl : (1 : Fin 2).succAbove (0 : Fin 1) = (0 : Fin 2))
    i₀ g).1
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hc_nn : 0 ≤ 2 * Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt (Real.log 20000) :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt2_gt.le))
      (Real.exp_pos 1).le) (Real.sqrt_nonneg _)
  have hge := norm_sq_indicator_aPlusTerm_ge_of_shellIoo3_subset 1 (measurableSet_setFAt 1 0)
    (shellPiece 1 i₀ g) hlp hc_nn (by
      have hexp2_lt : Real.exp 2 < Real.log 20000 := by
        have he3 := Real.exp_one_lt_three
        have he2 : Real.exp 2 < 9 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
        have he9 : Real.exp 9 < 20000 := by
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact (pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
        exact he2.trans ((Real.lt_log_iff_exp_lt (by norm_num)).mpr he9)
      filter_upwards [coeFn_shellPiece 1 i₀ g] with y hy hne
      have hys := mem_shellBox_of_shellPiece_ne_zero hy hne
      have hy0 : (20000 : ℝ) ≤ ‖y.1 0‖ := by
        simpa [i₀] using
          ((mem_unitShell3_iff 20000 (y.1 0)).mp ((mem_shellBox_iff 1 i₀ _).mp hys 0)).2
      let u := Real.log ‖y.1 0‖
      have hu_ge : Real.log 20000 ≤ u := Real.log_le_log (by norm_num) hy0
      have hu_gt : Real.exp 2 < u := hexp2_lt.trans_le hu_ge
      have he2_eq : Real.exp 1 ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
      have he_lt_sqrtu : Real.exp 1 < Real.sqrt u :=
        (Real.lt_sqrt (Real.exp_pos 1).le).mpr (he2_eq.trans_lt hu_gt)
      let a := Real.sqrt (Real.sqrt u / Real.exp 1 - 1)
      let b := Real.sqrt (Real.sqrt (2 * u) / Real.exp 1 - 1)
      have ha_sq_nn : 0 ≤ Real.sqrt u / Real.exp 1 - 1 := by
        rw [sub_nonneg, le_div_iff₀ (Real.exp_pos 1)]; linarith
      have hu_pos : 0 < u := (Real.exp_pos 2).trans hu_gt
      have hb_sq_gt : Real.sqrt u / Real.exp 1 - 1 < Real.sqrt (2 * u) / Real.exp 1 - 1 := by
        gcongr; linarith
      refine ⟨a, b, Real.sqrt_nonneg _, Real.sqrt_le_sqrt hb_sq_gt.le, fun q hq ↦ ?_, ?_⟩
      · obtain ⟨hqa, hqb⟩ := (mem_shellIoo3_iff a b q).mp hq
        have hqa2 : Real.sqrt u / Real.exp 1 < ‖q‖ ^ 2 + 1 := by
          have := pow_lt_pow_left₀ hqa (Real.sqrt_nonneg _) two_ne_zero
          rw [Real.sq_sqrt ha_sq_nn] at this; linarith
        have hqb2 : ‖q‖ ^ 2 + 1 < Real.sqrt (2 * u) / Real.exp 1 := by
          have := pow_lt_pow_left₀ hqb (norm_nonneg q) two_ne_zero
          rw [Real.sq_sqrt (ha_sq_nn.trans hb_sq_gt.le)] at this; linarith
        rw [Set.mem_ofPred_eq, mem_setFAt_iff_removeCoord_compl le_rfl, compl_setF_one]
        refine ⟨trivial, (mem_shellEAt_iff 1 0 _).mpr ?_⟩
        have hp_eq : pWeight 1 (removeCoord 0 (insertCoord 1 q y.1)) =
            Real.exp 2 * (‖q‖ ^ 2 + 1) ^ 2 := by
          rw [pWeight_apply, Fin.prod_univ_one]
          have hr0 : removeCoord (0 : Fin 2) (insertCoord (1 : Fin 2) q y.1) 0 = q := by
            rw [removeCoord_apply]; exact insertCoord_apply_self 1 q y.1
          rw [hr0]; push_cast; ring
        have hval0 : insertCoord (1 : Fin 2) q y.1 (0 : Fin 2) = y.1 0 :=
          insertCoord_apply_succAbove 1 q y.1 (0 : Fin 1)
        rw [hp_eq, hval0]
        have hleft : Real.exp 2 * (‖q‖ ^ 2 + 1) ^ 2 / 2 < u := by
          have hsq := pow_lt_pow_left₀ hqb2 (by positivity) two_ne_zero
          rw [div_pow, Real.sq_sqrt (by linarith), he2_eq, lt_div_iff₀ (Real.exp_pos 2)] at hsq
          linarith
        have hright : u < Real.exp 2 * (‖q‖ ^ 2 + 1) ^ 2 := by
          have hsq := pow_lt_pow_left₀ hqa2 (by positivity) two_ne_zero
          rw [div_pow, Real.sq_sqrt hu_pos.le, he2_eq, div_lt_iff₀ (Real.exp_pos 2)] at hsq
          linarith
        have hexp_u : Real.exp u = ‖y.1 0‖ := Real.exp_log (by linarith)
        exact ⟨(Real.exp_lt_exp.mpr hleft).trans_eq hexp_u,
          hexp_u.symm.trans_lt (Real.exp_lt_exp.mpr hright)⟩
      · rw [Real.sq_sqrt ha_sq_nn, Real.sq_sqrt (ha_sq_nn.trans hb_sq_gt.le),
          Real.sqrt_mul zero_le_two u]
        have hpos_c : 0 ≤ 2 * Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 :=
          div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt2_gt.le)) (Real.exp_pos 1).le
        calc
          2 * Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt (Real.log 20000)
            ≤ 2 * Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt u :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_ge) hpos_c
          _ = 2 * Real.pi * ((Real.sqrt 2 * Real.sqrt u / Real.exp 1 - 1) -
                (Real.sqrt u / Real.exp 1 - 1)) := by ring)
  have hcast : (((1 : ℕ) + 1 : ℝ)⁻¹ *
      (2 * Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt (Real.log 20000))) =
      Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt (Real.log 20000) := by
    push_cast; ring
  rwa [hcast] at hge

/-- At $N = 1$, $i_0 = 20000$, the un-squared linear factor $(i_0 + 1)$ in the source display is
strictly smaller than the actual off-diagonal shell coefficient. -/
theorem offDiag_20000_linear_coeff_lt :
    2 * Real.sqrt 2 * Real.pi *
        (((20000 : ℝ) + 1) * Real.sqrt (Real.log ((20000 : ℝ) + 1)) /
          Real.sqrt (pWeightNat 1 (fun _ ↦ 20000))) <
      Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt (Real.log 20000) := by
  have hp : Real.sqrt (pWeightNat 1 (fun _ ↦ 20000)) = Real.exp 1 * 400000001 := by
    have he2 : Real.exp ((1 + 1 : ℕ) : ℝ) = Real.exp 1 ^ 2 := by
      push_cast; rw [sq, ← Real.exp_add]; norm_num
    rw [pWeightNat_apply, Fin.prod_univ_one, he2]
    have h4 : ((20000 : ℕ) : ℝ) ^ 2 + 1 = 400000001 := by norm_num
    rw [h4, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hlog : Real.sqrt (Real.log ((20000 : ℝ) + 1)) ≤
      Real.sqrt 2 * Real.sqrt (Real.log 20000) := by
    rw [← Real.sqrt_mul zero_le_two]
    refine Real.sqrt_le_sqrt ?_
    calc
      Real.log ((20000 : ℝ) + 1) ≤ Real.log ((20000 : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      _ = 2 * Real.log 20000 := by rw [Real.log_pow]; norm_num
  have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlog_pos : 0 < Real.sqrt (Real.log 20000) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  have hbase_pos : 0 < Real.pi / Real.exp 1 * Real.sqrt (Real.log 20000) := by positivity
  rw [hp]
  calc
    2 * Real.sqrt 2 * Real.pi *
        (((20000 : ℝ) + 1) * Real.sqrt (Real.log ((20000 : ℝ) + 1)) / (Real.exp 1 * 400000001))
      ≤ 2 * Real.sqrt 2 * Real.pi *
          (((20000 : ℝ) + 1) * (Real.sqrt 2 * Real.sqrt (Real.log 20000)) /
            (Real.exp 1 * 400000001)) := by gcongr
    _ = (4 * 20001 / 400000001 : ℝ) * (Real.pi / Real.exp 1 * Real.sqrt (Real.log 20000)) := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        calc
          _ = 2 * (Real.sqrt 2 * Real.sqrt 2) * 20001 / 400000001 *
                (Real.pi / Real.exp 1 * Real.sqrt (Real.log 20000)) := by ring
          _ = _ := by rw [hsq2]; ring
    _ < (Real.sqrt 2 - 1) * (Real.pi / Real.exp 1 * Real.sqrt (Real.log 20000)) :=
        mul_lt_mul_of_pos_right (by linarith) hbase_pos
    _ = Real.pi * (Real.sqrt 2 - 1) / Real.exp 1 * Real.sqrt (Real.log 20000) := by ring

/-- Strict violation of the un-squared linear off-diagonal bound for any $g \in
\mathrm{SectorHilbert}\, 1$ whose $i_0 = 20000$ shell piece is nonzero. -/
theorem offDiag_shell_20000_linear_lt {g : SectorHilbert 1}
    (hg : shellPiece 1 (fun _ ↦ 20000) g ≠ 0) :
    2 * Real.sqrt 2 * Real.pi *
        (((20000 : ℝ) + 1) * Real.sqrt (Real.log ((20000 : ℝ) + 1)) /
          Real.sqrt (pWeightNat 1 (fun _ ↦ 20000))) *
        ‖shellPiece 1 (fun _ ↦ 20000) g‖ ^ 2 <
      (eLpNorm ((setFAt 1 0 ×ˢ (Set.univ : Set Vec3)).indicator
        (aPlusTerm 1 1 (shellPiece 1 (fun _ ↦ 20000) g))) 2 volume).toReal ^ 2 :=
  (mul_lt_mul_of_pos_right offDiag_20000_linear_coeff_lt
    (sq_pos_of_pos (norm_pos_iff.mpr hg))).trans_le (offDiag_shell_20000_norm_sq_ge g)

/-- **Genuine-carrier counterexample** refuting the un-squared linear factor $(i_n + 1)$ in
`main.tex` line 2162 (`\label{F_n_A_l_upper_bound_v1}`), witnessed at $N = 1$, $i_0 = 20000$. -/
theorem not_offDiag_shell_norm_sq_le_linear :
    ¬ (∀ (N : ℕ), 1 ≤ N → ∀ (r l : Fin (N + 1)) (n' : Fin N), l.succAbove n' = r →
        ∀ (i : Fin N → ℕ) (g : SectorHilbert N),
        (eLpNorm ((setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
            (aPlusTerm N l (shellPiece N i (projTComplSector N g)))) 2 volume).toReal ^ 2 ≤
          2 * Real.sqrt 2 * Real.pi *
            (((i n' : ℝ) + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)) /
              Real.sqrt (pWeightNat N i)) *
            ‖shellPiece N i (projTComplSector N g)‖ ^ 2) := by
  intro hall
  let i₀ : Fin 1 → ℕ := fun _ ↦ 20000
  let S : Set (ConfigSpace 1) := shellBox 1 i₀ ×ˢ ball3 1
  have hS_meas : MeasurableSet S := (measurableSet_shellBox 1 i₀).prod (measurableSet_ball3 1)
  have hS_sub : S ⊆ Metric.ball (0 : ConfigSpace 1) 20002 := fun y hy ↦ by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    have hy1 : ‖y.1‖ < 20001 := (pi_norm_lt_iff (by norm_num)).mpr fun j ↦ by
      fin_cases j
      have h := ((mem_unitShell3_iff 20000 (y.1 0)).mp ((mem_shellBox_iff 1 i₀ _).mp hy.1 0)).1
      norm_num at h; exact h
    exact max_lt (hy1.trans (by norm_num)) (((mem_ball3_iff 1 y.2).mp hy.2).trans (by norm_num))
  have hS_fin : volume S < ⊤ := (measure_mono hS_sub).trans_lt measure_ball_lt_top
  let hlp : MemLp (S.indicator (fun _ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet 1 (Or.inr hS_fin.ne)
  let g : SectorHilbert 1 := hlp.toLp (S.indicator (fun _ ↦ (1 : ℂ)))
  have hS_pos : 0 < volume S := by
    let u₀ : Vec3 := EuclideanSpace.single 0 1
    have hu₀ : ‖u₀‖ = 1 := by simp [u₀, PiLp.norm_single]
    let c : ConfigSpace 1 := (fun _ ↦ (20000 + 1 / 2 : ℝ) • u₀, 0)
    have hball_sub : Metric.ball c (1 / 4) ⊆ S := fun y hy ↦ by
      rw [Metric.mem_ball, Prod.dist_eq] at hy
      have hd1 : ‖y.1 0 - c.1 0‖ < 1 / 4 :=
        (norm_le_pi_norm (y.1 - c.1) 0).trans_lt (lt_of_le_of_lt (le_max_left _ _) hy)
      have hd2 : ‖y.2‖ < 1 / 4 := by
        simpa [c, dist_zero_right] using lt_of_le_of_lt (le_max_right _ _) hy
      have hc0 : ‖c.1 0‖ = 20000 + 1 / 2 := by simp [c, norm_smul, hu₀]; norm_num
      refine ⟨(mem_shellBox_iff 1 i₀ _).mpr fun j ↦ ?_,
        (mem_ball3_iff 1 y.2).mpr (hd2.trans (by norm_num))⟩
      fin_cases j; rw [mem_unitShell3_iff]
      have htri1 := norm_add_le (y.1 0 - c.1 0) (c.1 0)
      have htri2 := norm_add_le (c.1 0 - y.1 0) (y.1 0)
      rw [sub_add_cancel] at htri1 htri2
      rw [norm_sub_rev] at htri2
      dsimp [i₀]; norm_num; constructor <;> linarith
    exact (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).trans_le
      (measure_mono hball_sub)
  have hg_ne : shellPiece 1 i₀ (projTComplSector 1 g) ≠ 0 := by
    have hg_eq : shellPiece 1 i₀ (projTComplSector 1 g) = g := Lp.ext <| by
      filter_upwards [coeFn_shellPiece 1 i₀ (projTComplSector 1 g), coeFn_projTComplSector 1 g,
        MemLp.coeFn_toLp hlp] with y hy1 hy2 hy3
      rw [hy1]
      by_cases hbox : y ∈ shellBox 1 i₀ ×ˢ (Set.univ : Set Vec3)
      · rw [Set.indicator_of_mem hbox, hy2, indicatorTCompl_apply, compl_setF_one,
          Set.univ_prod_univ, Set.indicator_univ]
      · have hnotS : y ∉ S := fun hm ↦ hbox ⟨hm.1, trivial⟩
        rw [Set.indicator_of_notMem hbox, hy3, Set.indicator_of_notMem hnotS]
    rw [hg_eq]; intro hg0
    have hsq : ‖g‖ ^ 2 = (volume S).toReal := by
      rw [lp_norm_sq_eq_toReal_lintegral]
      have hae : (fun y : ConfigSpace 1 ↦ ENNReal.ofReal (‖g y‖ ^ 2)) =ᵐ[volume] S.indicator 1 := by
        filter_upwards [MemLp.coeFn_toLp hlp] with y hy
        rw [hy]; by_cases hys : y ∈ S <;> simp [hys]
      rw [lintegral_congr_ae hae, lintegral_indicator_one hS_meas]
    rw [hg0, norm_zero, sq, zero_mul] at hsq
    exact (ENNReal.toReal_pos hS_pos.ne' hS_fin.ne).ne' hsq.symm
  exact (offDiag_shell_20000_linear_lt hg_ne).not_ge (hall 1 le_rfl 0 1 0 rfl i₀ g)

/-- Pointwise off-diagonal shell multiplicity bound (`main.tex` lines 2184–2185). -/
theorem card_offDiag_active_shell_le (N : ℕ) (r : Fin (N + 1)) (s : Finset (Fin N → ℕ))
    (k : PhotonMomenta (N + 1))
    [DecidablePred (fun i : Fin N → ℕ ↦
      ∃ l : Fin (N + 1), l ≠ r ∧ removeCoord l k ∈ shellBox N i)] :
    (s.filter (fun i ↦ ∃ l : Fin (N + 1), l ≠ r ∧ removeCoord l k ∈ shellBox N i)).card ≤ N := by
  classical
  have hsub : s.filter (fun i ↦ ∃ l : Fin (N + 1), l ≠ r ∧ removeCoord l k ∈ shellBox N i) ⊆
      (Finset.univ.erase r).image
        (fun l : Fin (N + 1) ↦ fun j : Fin N ↦ ⌊‖removeCoord l k j‖⌋₊) :=
    fun _ hi ↦ let ⟨_, l, hlr, hm⟩ := Finset.mem_filter.mp hi
      Finset.mem_image.mpr ⟨l, Finset.mem_erase.mpr ⟨hlr, Finset.mem_univ l⟩,
        (eq_floor_of_mem_shellBox hm).symm⟩
  have hcard : (Finset.univ.erase r).card = N := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
  convert (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard.le)

/-- **Off-diagonal finite-sum upper bound** (repaired `\label{F_n_A_l_upper_bound_sum}`). -/
theorem offDiag_sum_norm_sq_le {N : ℕ} (hN : 1 ≤ N) (s : Finset (Fin N → ℕ))
    (g : SectorHilbert N) :
    MemLp
        (∑ i ∈ s, ∑ l : Fin (N + 1), ∑ r ∈ Finset.univ.erase l,
          (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
            (aPlusTerm N l (shellPiece N i g))) 2 volume ∧
      (eLpNorm
          (∑ i ∈ s, ∑ l : Fin (N + 1), ∑ r ∈ Finset.univ.erase l,
            (setFAt N r ×ˢ (Set.univ : Set Vec3)).indicator
              (aPlusTerm N l (shellPiece N i g))) 2 volume).toReal ^ 2 ≤
        ∑ i ∈ s, 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
          (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
            (fun n' : Fin N ↦ ((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1))) /
            Real.sqrt (pWeightNat N i)) *
          ‖shellPiece N i g‖ ^ 2 := by
  classical
  let pairs : Finset (Fin (N + 1) × Fin (N + 1)) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  let term : (Fin (N + 1) × Fin (N + 1)) → (Fin N → ℕ) → ConfigSpace (N + 1) → ℂ :=
    fun p i ↦ (setFAt N p.1 ×ˢ (Set.univ : Set Vec3)).indicator
      (aPlusTerm N p.2 (shellPiece N i g))
  have hterm_lp : ∀ p ∈ pairs, ∀ i : Fin N → ℕ, MemLp (term p i) 2 volume := fun p hp i ↦
    let ⟨_, hn'⟩ := Fin.exists_succAbove_eq (Finset.mem_filter.mp hp).2
    (offDiag_shell_norm_sq_le hn' i g).1
  have hsum_eq : (∑ i ∈ s, ∑ l : Fin (N + 1), ∑ r ∈ Finset.univ.erase l, term (r, l) i) =
      ∑ p ∈ pairs, ∑ i ∈ s, term p i := by
    have hinner : ∀ i : Fin N → ℕ,
        (∑ l : Fin (N + 1), ∑ r ∈ Finset.univ.erase l, term (r, l) i) =
          ∑ p ∈ pairs, term p i := fun i ↦ by
      dsimp only [pairs]
      rw [Finset.sum_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_comm]
  rw [hsum_eq]
  have hU_lp : ∀ p ∈ pairs, MemLp (∑ i ∈ s, term p i) 2 volume :=
    fun p hp ↦ memLp_finset_sum_local s fun i _ ↦ hterm_lp p hp i
  refine ⟨memLp_finset_sum_local pairs hU_lp, (eLpNorm_sum_sq_le_card_mul_sum pairs hU_lp).trans ?_⟩
  let S_bound := ∑ i ∈ s, 2 * Real.sqrt 2 * Real.pi *
    (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun n' : Fin N ↦ ((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1))) /
      Real.sqrt (pWeightNat N i)) * ‖shellPiece N i g‖ ^ 2
  have hU_orth : ∀ p ∈ pairs, (eLpNorm (∑ i ∈ s, term p i) 2 volume).toReal ^ 2 ≤ S_bound := by
    intro p hp
    rw [← ENNReal.toReal_pow,
      ← lintegral_ofReal_norm_sq_eq_eLpNorm_sq (hU_lp p hp).aestronglyMeasurable]
    have hdisj : ∀ i₁ ∈ s, ∀ i₂ ∈ s, i₁ ≠ i₂ → ∀ᵐ x ∂volume, term p i₁ x = 0 ∨ term p i₂ x = 0 := by
      intro i₁ _ i₂ _ hi
      filter_upwards [ae_disjoint_aPlusTerm_shellPiece p.2 hi g] with x hx
      rcases hx with h0 | h0
      · left; by_cases hxF : x ∈ setFAt N p.1 ×ˢ (Set.univ : Set Vec3) <;> simp [term, hxF, h0]
      · right; by_cases hxF : x ∈ setFAt N p.1 ×ˢ (Set.univ : Set Vec3) <;> simp [term, hxF, h0]
    rw [lintegral_norm_sq_sum_of_ae_disjoint s
      (fun i _ ↦ (hterm_lp p hp i).aestronglyMeasurable) hdisj,
      ENNReal.toReal_sum (fun i _ ↦ by
        rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq (hterm_lp p hp i).aestronglyMeasurable]
        exact ENNReal.pow_ne_top (hterm_lp p hp i).eLpNorm_lt_top.ne)]
    obtain ⟨n', hn'⟩ := Fin.exists_succAbove_eq (Finset.mem_filter.mp hp).2
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq (hterm_lp p hp i).aestronglyMeasurable,
      ENNReal.toReal_pow]
    refine (offDiag_shell_norm_sq_le hn' i g).2.trans ?_
    have hle_sup := Finset.le_sup'
      (fun m : Fin N ↦ ((i m : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i m : ℝ) + 1)))
      (Finset.mem_univ n')
    have hp_pos : 0 < Real.sqrt (pWeightNat N i) := Real.sqrt_pos.mpr (pWeightNat_pos N i)
    gcongr
  have hS_nn : 0 ≤ S_bound := Finset.sum_nonneg fun i _ ↦ by
    have hsup_nn := le_trans (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (Finset.le_sup' (fun m : Fin N ↦ ((i m : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i m : ℝ) + 1)))
        (Finset.mem_univ ⟨0, hN⟩))
    exact mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg hsup_nn (Real.sqrt_nonneg _))) (sq_nonneg _)
  have hcard_le : (pairs.card : ℝ) ≤ (N + 1 : ℝ) ^ 3 := by
    have hc1 : pairs.card ≤ (N + 1) ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [sq])
    exact_mod_cast hc1.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc
    (pairs.card : ℝ) * ∑ p ∈ pairs, (eLpNorm (∑ i ∈ s, term p i) 2 volume).toReal ^ 2
      ≤ (pairs.card : ℝ) * ∑ _p ∈ pairs, S_bound :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hU_orth) (Nat.cast_nonneg _)
    _ = (pairs.card : ℝ) ^ 2 * S_bound := by simp [sq, mul_assoc]
    _ ≤ ((N + 1 : ℝ) ^ 3) ^ 2 * S_bound :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2) hS_nn
    _ = _ := by
        dsimp [S_bound]; rw [← pow_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem one_add_sq_le_sqrt_pWeightNat {N : ℕ} (i : Fin N → ℕ) (n' : Fin N) :
    (i n' : ℝ) ^ 2 + 1 ≤ Real.sqrt (pWeightNat N i) := by
  classical
  refine Real.le_sqrt_of_sq_le ?_
  rw [pWeightNat_apply, ← Finset.mul_prod_erase Finset.univ
    (fun j : Fin N ↦ ((i j : ℝ) ^ 2 + 1) ^ 2) (Finset.mem_univ n')]
  have hrest := one_le_prod_finset (Finset.univ.erase n')
    (fun j : Fin N ↦ ((i j : ℝ) ^ 2 + 1) ^ 2) fun j _ ↦ by nlinarith [sq_nonneg (i j : ℝ)]
  exact (le_mul_of_one_le_right (by positivity) hrest).trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity)))

/-- Quantitative weight threshold ensuring that the off-diagonal coefficient is at most
$\varepsilon_3 \cdot 2\pi e^{p'_{N+1}(i)}$. -/
theorem offDiag_coeff_le_eps_of_pWeightNat_ge {N : ℕ} (i : Fin N → ℕ) (n' : Fin N)
    {ε₃ : ℝ} (hε₃ : 0 < ε₃) (hp : Real.sqrt 2 * 6 ^ 6 * 27 / ε₃ ≤ pWeightNat N i) :
    2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
        (((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)) /
          Real.sqrt (pWeightNat N i)) ≤
      ε₃ * (2 * Real.pi * Real.exp (pWeightNat N i)) := by
  let P := pWeightNat N i
  have hP_pos : 0 < P := pWeightNat_pos N i
  have hin_le_sqrtP : (i n' : ℝ) ^ 2 + 1 ≤ Real.sqrt P := one_add_sq_le_sqrt_pWeightNat i n'
  have hdiv_le_one : ((i n' : ℝ) ^ 2 + 1) / Real.sqrt P ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hP_pos)).mpr hin_le_sqrtP
  have hsqrt_log_le_P : Real.sqrt (Real.log ((i n' : ℝ) + 1)) ≤ P := by
    have hlog_le : Real.log ((i n' : ℝ) + 1) ≤ (i n' : ℝ) ^ 2 + 1 := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < (i n' : ℝ) + 1)
      nlinarith [sq_nonneg (i n' : ℝ)]
    have hP1 : 1 ≤ P := (Real.one_le_exp (by positivity)).trans (exp_le_pWeightNat N i)
    have hsqrt_le : Real.sqrt (Real.log ((i n' : ℝ) + 1)) ≤ (i n' : ℝ) ^ 2 + 1 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg ((i n' : ℝ) ^ 2 + 1)]
    refine hsqrt_le.trans (hin_le_sqrtP.trans ?_)
    nlinarith [Real.sq_sqrt hP_pos.le, sq_nonneg (Real.sqrt P - 1)]
  have hN6_le : (N + 1 : ℝ) ^ 6 ≤ 6 ^ 6 * P := by
    have hN_le : (N + 1 : ℝ) ≤ 6 * Real.exp (((N + 1 : ℕ) : ℝ) / 6) := by
      have := Real.add_one_le_exp (((N + 1 : ℕ) : ℝ) / 6); push_cast at this ⊢; linarith
    calc
      (N + 1 : ℝ) ^ 6 ≤ (6 * Real.exp (((N + 1 : ℕ) : ℝ) / 6)) ^ 6 :=
        pow_le_pow_left₀ (by positivity) hN_le 6
      _ = 6 ^ 6 * Real.exp ((N + 1 : ℕ) : ℝ) := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ 6 ^ 6 * P := mul_le_mul_of_nonneg_left (exp_le_pWeightNat N i) (by positivity)
  have hP3_le : P ^ 3 ≤ 27 * Real.exp P := by
    have hP_div : P ≤ 3 * Real.exp (P / 3) := by linarith [Real.add_one_le_exp (P / 3)]
    calc
      P ^ 3 ≤ (3 * Real.exp (P / 3)) ^ 3 := pow_le_pow_left₀ hP_pos.le hP_div 3
      _ = 27 * Real.exp P := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
  have hP2_le : Real.sqrt 2 * 6 ^ 6 * P ^ 2 ≤ ε₃ * Real.exp P := by
    have hmul_eps : Real.sqrt 2 * 6 ^ 6 * 27 ≤ P * ε₃ := (div_le_iff₀ hε₃).mp hp
    have h1 : Real.sqrt 2 * 6 ^ 6 * P ^ 3 ≤ Real.sqrt 2 * 6 ^ 6 * (27 * Real.exp P) :=
      mul_le_mul_of_nonneg_left hP3_le (by positivity)
    have h2 : (Real.sqrt 2 * 6 ^ 6 * 27) * Real.exp P ≤ (P * ε₃) * Real.exp P :=
      mul_le_mul_of_nonneg_right hmul_eps (Real.exp_pos P).le
    exact le_of_mul_le_mul_right (show (Real.sqrt 2 * 6 ^ 6 * P ^ 2) * P ≤
      (ε₃ * Real.exp P) * P by linarith) hP_pos
  have hstep1 : 2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
      (((i n' : ℝ) ^ 2 + 1) / Real.sqrt P) ≤ 2 * Real.sqrt 2 * Real.pi * (6 ^ 6 * P) := by
    have hprod := mul_le_mul hN6_le hdiv_le_one (by positivity) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * Real.sqrt 2 * Real.pi)
    linarith
  calc
    2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
        (((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)) / Real.sqrt P)
      = (2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 * (((i n' : ℝ) ^ 2 + 1) / Real.sqrt P)) *
          Real.sqrt (Real.log ((i n' : ℝ) + 1)) := by ring
    _ ≤ (2 * Real.sqrt 2 * Real.pi * (6 ^ 6 * P)) * P :=
        mul_le_mul hstep1 hsqrt_log_le_P (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * Real.pi * (Real.sqrt 2 * 6 ^ 6 * P ^ 2) := by ring
    _ ≤ 2 * Real.pi * (ε₃ * Real.exp P) := mul_le_mul_of_nonneg_left hP2_le (by positivity)
    _ = ε₃ * (2 * Real.pi * Real.exp P) := by ring

/-- One-dimensional off-diagonal dominance threshold in $N$. -/
theorem exists_nat_offDiag_coeff_le_eps {ε₃ : ℝ} (hε₃ : 0 < ε₃) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      Real.sqrt 2 * 6 ^ 6 * 27 / ε₃ ≤ Real.exp ((N + 1 : ℕ) : ℝ) := by
  refine ⟨max 1 ⌈Real.sqrt 2 * 6 ^ 6 * 27 / ε₃⌉₊, le_max_left _ _, fun N hN ↦ ?_⟩
  have h1 : Real.sqrt 2 * 6 ^ 6 * 27 ≤ (⌈Real.sqrt 2 * 6 ^ 6 * 27 / ε₃⌉₊ : ℝ) * ε₃ :=
    (div_le_iff₀ hε₃).mp (Nat.le_ceil _)
  have h2 : (⌈Real.sqrt 2 * 6 ^ 6 * 27 / ε₃⌉₊ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (le_max_right 1 _).trans hN
  have h3 : (N : ℝ) ≤ Real.exp ((N + 1 : ℕ) : ℝ) := by
    have := Real.add_one_le_exp ((N + 1 : ℕ) : ℝ); push_cast at this ⊢; linarith
  exact (div_le_iff₀ hε₃).mpr (h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) hε₃.le))

/-- **Uniform off-diagonal dominance** (`\label{epsilon_3_bound}`). -/
theorem exists_box_offDiag_coeff_le_eps {ε₃ : ℝ} (hε₃ : 0 < ε₃) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (i : Fin N → ℕ) (n' : Fin N),
      2 * Real.sqrt 2 * Real.pi * (N + 1 : ℝ) ^ 6 *
          (((i n' : ℝ) ^ 2 + 1) * Real.sqrt (Real.log ((i n' : ℝ) + 1)) /
            Real.sqrt (pWeightNat N i)) ≤
        ε₃ * (2 * Real.pi * Real.exp (pWeightNat N i)) := by
  obtain ⟨N₀, hN₀, hthresh⟩ := exists_nat_offDiag_coeff_le_eps hε₃
  exact ⟨N₀, hN₀, fun N hN i n' ↦
    offDiag_coeff_le_eps_of_pWeightNat_ge i n' hε₃ ((hthresh N hN).trans (exp_le_pWeightNat N i))⟩

end Papers.arxiv_2311_12870
end
end
