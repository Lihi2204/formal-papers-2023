module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipeng Liu, Ran Raz, Wei Zhan,
   "Memory-Sample Lower Bounds for Learning with Classical-Quantum Hybrid Memory",
   arXiv:2303.00209, https://arxiv.org/abs/2303.00209. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00209.Defs
public import Papers.arxiv_2303_00209.FidelityAndTruncation
public import Papers.arxiv_2303_00209.Whitening
public import Papers.arxiv_2303_00209.TruncatedProgram
public import Papers.arxiv_2303_00209.TargetSystem
public import Papers.arxiv_2303_00209.LoewnerBadness

/-!
# Main Technical Lemma and Main Theorem (`lemma:main`, `cor:g_2`, `thm:main`)

This module combines the repaired Loewner badness invariants (`loewnerBadness_invariants`) with
the truncation bounds from `TruncatedProgram.lean` to prove:

* **Lemma 4.5** (`lemma_main`, `lemma:main`, `main.tex:498-500`): every state `(v, w)` violating
  `G_2` at stage `t ≤ T` has trace weight `Tr[τ^{(t)}_{X|v,w}] < 2^{-2m} · 2^{-4r}`.
* **Corollary 4.6** (`cor_g_2`, `cor:g_2`, `main.tex:507-509`):
  `‖τ^{(t,⋆)}_{XVW} - τ^{(t)}_{XVW}‖_Tr ≤ 3 · 2^{q - 2r}`.
* **Theorem 4.1 (Explicit Constants)** (`thm_main_explicit`): under `15 ≤ k'`, `660 ≤ ℓ'`,
  `28 ≤ r'`, `ℓ' ≤ n`, `m ≤ (k' - 1) ℓ' / 44`, `q ≤ r - 7`, and `T ≤ 2^{r - 2}`, any hybrid
  branching program succeeds with probability at most `20 · 2^{q - r}`.
* **Theorem 4.1** (`thm_main`, `thm:main`, `main.tex:384-388`) and **Theorem 1.1**
  (`thm_main_informal`, `thm:main_informal`, `intro.tex:42-50`).
-/

public section

namespace Papers.arxiv_2303_00209

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder

section MainResults

variable {X A : Type*}

/-- Bernoulli's inequality: `1 - n x ≤ (1 - x) ^ n` for `x ≤ 1`. -/
private theorem one_sub_mul_le_pow_nat {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]

/-- Binomial bound `C(t, b) ≤ t ^ b` in `ℝ`. -/
private theorem choose_le_pow_real (t b : ℕ) : (Nat.choose t b : ℝ) ≤ (t : ℝ) ^ b := by
  have h1 : Nat.choose t b ≤ t.descFactorial b := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact Nat.div_le_self _ _
  have h2 : t.descFactorial b ≤ t ^ b := Nat.descFactorial_le_pow t b
  exact_mod_cast h1.trans h2

/-- Finite geometric series bound `∑_{j < N} (1 / 2) ^ j ≤ 2`. -/
private theorem sum_half_pow_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have heq : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq N]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- **Lemma 4.5** (`lemma:main`, `main.tex:498-500`):
for every `0 ≤ t ≤ T`, unit vector `v`, and classical state `w` such that `G_2(v, w)` is
violated (`‖P^{τ^{(t)}}_{X|v,w}‖₂ > 2^ℓ · 2^{-n/2}`), we have
`Tr[τ^{(t)}_{X|v,w}] < 2^{-2m} · 2^{-4r}`. -/
theorem lemma_main [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) {M : A → X → ℝ} {k' ℓ' r' : ℝ}
    (hM_sign : IsSignMatrix M) (hM : IsL2Extractor M k' ℓ' r')
    (hk' : 15 ≤ k') (hℓ' : 660 ≤ ℓ') (hr' : 28 ≤ r')
    (hm : (m : ℝ) ≤ (k' - 1) * ℓ' / 44)
    (hq : (q : ℝ) ≤ paramR k' ℓ' r' - 7)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ (paramR k' ℓ' r' - 2))
    (t : ℕ) (ht : t ≤ T) (v : EuclideanSpace ℂ (QubitBasis q)) (hv : ‖v‖ = 1)
    (w : BitSpace m)
    (hpos : 0 < (condXOfVec (truncTau bp M (paramL k' ℓ' r') (paramR k' ℓ' r') t ht) v w).trace.re)
    (hviol : (2 : ℝ) ^ (paramL k' ℓ' r') *
        (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) <
      vecL2Norm (inducedDist (truncTau bp M (paramL k' ℓ' r') (paramR k' ℓ' r') t ht) v w)) :
    (condXOfVec (truncTau bp M (paramL k' ℓ' r') (paramR k' ℓ' r') t ht) v w).trace.re <
      (2 : ℝ) ^ (-(2 * (m : ℝ))) * (2 : ℝ) ^ (-4 * paramR k' ℓ' r') := by
  classical
  set r : ℝ := paramR k' ℓ' r'
  set ℓ : ℝ := paramL k' ℓ' r'
  set n : ℝ := Real.logb 2 (Fintype.card X)
  set τt := truncTau bp M ℓ r t ht
  set P : X → ℝ := inducedDist τt v w
  have hr7 : 7 ≤ r := paramR_ge_seven hk' hℓ' hr'
  have hℓ3 : 3 ≤ ℓ := paramL_ge_three hℓ'
  have hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6 := eq_qr_strong hq
  have hℓ_eq : 5 * ℓ + 13 * r + 2 = ℓ' := by
    dsimp only [ℓ, r]; rw [paramL_eq]; ring
  have hkr_half : r ≤ (k' - 1) / 2 := paramR_le_k_term k' ℓ' r'
  have hm_ineq : 2 * (m : ℝ) + 4 * r + 1 ≤ ((k' - 1) - r) * ℓ := by
    simpa only [paramK_eq] using eq_m hk' hℓ' hr' hm
  have hτt_cq : IsCQSystem τt := truncTau_isCQSystem bp M ℓ r t ht
  have hP_dist : IsDistribution P :=
    isDistribution_inducedDist hτt_cq.partialDensity.posSemidef hpos
  have hP_l2 : vecL2Norm P ≤ 4 * (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2) :=
    lemma_tau_l2_bound bp hM_sign (by linarith : 0 ≤ ℓ) (by linarith : 2 ≤ r) t ht v hv w hpos
  obtain ⟨hR_psd, _, hI1, hI2, _, hI3hi⟩ :=
    loewnerBadness_invariants bp hM_sign hM hr7 hqr hq hℓ_eq hP_dist hP_l2 t ht
  set R := loewnerBadness bp M ℓ r P t ht
  set p0 : ℝ := (condXOfVec τt v w).trace.re
  set qβ : Fin (T + 1) → ℝ := fun β => (star v.ofLp ⬝ᵥ (R w β *ᵥ v.ofLp)).re
  have hqβ_nn : ∀ β, 0 ≤ qβ β := fun β =>
    (Complex.nonneg_iff.mp ((hR_psd w β).dotProduct_mulVec_nonneg v.ofLp)).1
  have hqβ_le_sum_tr : ∀ β, qβ β ≤ ∑ w' : BitSpace m, (R w' β).trace.re := fun β =>
    (quadForm_re_le_trace_of_posSemidef (hR_psd w β) hv).trans
      (Finset.single_le_sum (f := fun w' => (R w' β).trace.re)
        (fun w' _ => (Complex.nonneg_iff.mp (hR_psd w' β).trace_nonneg).1) (Finset.mem_univ w))
  have ht_le_T : (t : ℝ) ≤ (2 : ℝ) ^ (r - 2) := (Nat.cast_le.mpr ht).trans hT
  have ht_2r : (t : ℝ) * (2 : ℝ) ^ (-r) ≤ 1 / 4 := by
    calc (t : ℝ) * (2 : ℝ) ^ (-r)
        ≤ (2 : ℝ) ^ (r - 2) * (2 : ℝ) ^ (-r) :=
          mul_le_mul_of_nonneg_right ht_le_T (by positivity)
      _ = (2 : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      _ = 1 / 4 := by norm_num
  have h2r_le_1 : (2 : ℝ) ^ (-r) ≤ 1 := by
    calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-r) := by
    have h1 : (2 : ℝ) ^ (-r) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    linarith
  -- Step 1: Total weight bound `∑ β, qβ β ≤ 4 * p0` from (I3) + Bernoulli.
  have hsum_qβ_le : ∑ β : Fin (T + 1), qβ β ≤ 4 * p0 := by
    have hI3_v := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp (hI3hi w)).dotProduct_mulVec_nonneg v.ofLp)).1
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sum_mulVec, dotProduct_sum, Complex.sub_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← trace_condXOfVec_eq_quadForm τt v w] at hI3_v
    have hpow_le : (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ))) ≤ 4 := by
      have hbern : (1 / 4 : ℝ) ≤ (1 - (2 : ℝ) ^ (-r)) ^ (3 * t) := by
        have hb := one_sub_mul_le_pow_nat h2r_le_1 (3 * t)
        rw [Nat.cast_mul, Nat.cast_ofNat] at hb
        linarith
      have heq : (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ))) =
          ((1 - (2 : ℝ) ^ (-r)) ^ (3 * t))⁻¹ := by
        rw [Real.rpow_neg h1mr_pos.le, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      rw [heq, inv_le_comm₀ (pow_pos h1mr_pos _) (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h1 : ∑ β : Fin (T + 1), qβ β ≤ (1 - (2 : ℝ) ^ (-r)) ^ (-(3 * (t : ℝ))) * p0 := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_le hpos.le)
  -- Step 2: Lower bound `p0 * 2^{2ℓ} < ∑ β, 2^β * qβ β` from (I1) + violation of `G_2`.
  have hlower : p0 * (2 : ℝ) ^ (2 * ℓ) < ∑ β : Fin (T + 1), (2 : ℝ) ^ β.val * qβ β := by
    have hI1_v := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp (hI1 w)).dotProduct_mulVec_nonneg v.ofLp)).1
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sum_mulVec, dotProduct_sum, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
      ← trace_condXOfVec_eq_quadForm (sigmaOfTau τt P) v w] at hI1_v
    have hrhs_eq : ∑ β : Fin (T + 1), (star v.ofLp ⬝ᵥ
        ((((2 : ℝ) ^ β.val : ℝ) : ℂ) • R w β) *ᵥ v.ofLp).re =
        ∑ β : Fin (T + 1), (2 : ℝ) ^ β.val * qβ β := by
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hrhs_eq] at hI1_v
    have htr_sig : (condXOfVec (sigmaOfTau τt P) v w).trace.re = p0 * (vecL2Norm P) ^ 2 := by
      rw [condXOfVec_eq_condXOfVecBip, condXV_sigmaOfTau,
        trace_condXOfVecBip_sigmaBipOfTau (condXV τt w) hP_dist.1 v
          (by rwa [← condXOfVec_eq_condXOfVecBip])]
      rw [← condXOfVec_eq_condXOfVecBip, ← inducedDist_eq_inducedDistBip]
      have hsq : realInner P P = (vecL2Norm P) ^ 2 := by
        rw [vecL2Norm_sq, realInner_eq_sum]
        exact Finset.sum_congr rfl fun x _ => (sq (P x)).symm
      rw [hsq]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
    have hl2_sq : (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n) < (vecL2Norm P) ^ 2 := by
      have hsq_lhs : ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-n / 2)) ^ 2 =
          (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1 <;> (congr 1; push_cast; ring)
      rw [← hsq_lhs]
      exact pow_lt_pow_left₀ hviol (by positivity) (by norm_num)
    have hstrict : p0 * ((2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n)) <
        (2 : ℝ) ^ (-n) * ∑ β : Fin (T + 1), (2 : ℝ) ^ β.val * qβ β := by
      have h1 : p0 * ((2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-n)) < p0 * (vecL2Norm P) ^ 2 :=
        mul_lt_mul_of_pos_left hl2_sq hpos
      linarith
    have hmul : (2 : ℝ) ^ (-n) * (p0 * (2 : ℝ) ^ (2 * ℓ)) <
        (2 : ℝ) ^ (-n) * ∑ β : Fin (T + 1), (2 : ℝ) ^ β.val * qβ β := by linarith
    exact lt_of_mul_lt_mul_left hmul h2n_pos.le
  -- Step 3: Split at `L = ⌈ℓ⌉` and absorb the low tail `β < L`.
  set L : ℕ := Nat.ceil ℓ
  have hℓ_le_L : ℓ ≤ (L : ℝ) := Nat.le_ceil ℓ
  have hlow_le : ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => β.val < L),
      (2 : ℝ) ^ β.val * qβ β ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ℓ) * p0 := by
    have h1 : ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => β.val < L),
        (2 : ℝ) ^ β.val * qβ β ≤ (2 : ℝ) ^ ℓ * ∑ β : Fin (T + 1), qβ β := by
      calc ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => β.val < L), (2 : ℝ) ^ β.val * qβ β
          ≤ ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => β.val < L), (2 : ℝ) ^ ℓ * qβ β := by
            refine Finset.sum_le_sum fun β hβ => mul_le_mul_of_nonneg_right ?_ (hqβ_nn β)
            have hlt : (β.val : ℝ) < ℓ := by
              by_contra hge
              push Not at hge
              have hleL : L ≤ β.val := Nat.ceil_le.mpr hge
              have hltL : β.val < L := (Finset.mem_filter.mp hβ).2
              omega
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt.le
        _ = (2 : ℝ) ^ ℓ * ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => β.val < L), qβ β :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ ℓ * ∑ β : Fin (T + 1), qβ β :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg hqβ_nn) (by positivity)
    have h8_le : (8 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ℓ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ3
    have h4_le : 4 * (2 : ℝ) ^ ℓ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ℓ) := by
      have hsq : (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show ℓ + ℓ = 2 * ℓ by ring]
      rw [hsq]
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ℓ]
    calc ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => β.val < L), (2 : ℝ) ^ β.val * qβ β
        ≤ (2 : ℝ) ^ ℓ * (4 * p0) := h1.trans (mul_le_mul_of_nonneg_left hsum_qβ_le (by positivity))
      _ = (4 * (2 : ℝ) ^ ℓ) * p0 := by ring
      _ ≤ ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ℓ)) * p0 := mul_le_mul_of_nonneg_right h4_le hpos.le
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ℓ) * p0 := by ring
  have htail_gt : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ℓ) * p0 <
      ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => ¬ β.val < L), (2 : ℝ) ^ β.val * qβ β := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun β : Fin (T + 1) => β.val < L) (fun β => (2 : ℝ) ^ β.val * qβ β)).symm
    linarith
  -- Step 4: Upper bound the high tail `L ≤ β` via (I2) + geometric sum.
  have h1pr_t : (1 + (2 : ℝ) ^ (-r)) ^ t ≤ 2 := by
    have h1pr : 1 + (2 : ℝ) ^ (-r) ≤ (1 - (2 : ℝ) ^ (-r))⁻¹ := by
      have hle1 : (1 + (2 : ℝ) ^ (-r)) * (1 - (2 : ℝ) ^ (-r)) ≤ 1 := by
        nlinarith [sq_nonneg ((2 : ℝ) ^ (-r))]
      rw [← one_div, le_div_iff₀ h1mr_pos]; exact hle1
    have hbern : (3 / 4 : ℝ) ≤ (1 - (2 : ℝ) ^ (-r)) ^ t := by
      have hb := one_sub_mul_le_pow_nat h2r_le_1 t
      linarith
    calc (1 + (2 : ℝ) ^ (-r)) ^ t
        ≤ ((1 - (2 : ℝ) ^ (-r))⁻¹) ^ t := pow_le_pow_left₀ (by positivity) h1pr t
      _ = ((1 - (2 : ℝ) ^ (-r)) ^ t)⁻¹ := inv_pow _ t
      _ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbern
      _ ≤ 2 := by norm_num
  have hterm_le : ∀ β : Fin (T + 1), L ≤ β.val →
      (2 : ℝ) ^ β.val * qβ β ≤
        2 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) * (1 / 2 : ℝ) ^ (β.val - L) := by
    intro β hβL
    have hI2_β : qβ β ≤ (1 + (2 : ℝ) ^ (-r)) ^ t * (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) *
        (Nat.choose t β.val : ℝ) := (hqβ_le_sum_tr β).trans (hI2 β)
    have ht_pow : (Nat.choose t β.val : ℝ) ≤ (2 : ℝ) ^ ((r - 2) * (β.val : ℝ)) := by
      calc (Nat.choose t β.val : ℝ) ≤ (t : ℝ) ^ β.val := choose_le_pow_real t β.val
        _ ≤ ((2 : ℝ) ^ (r - 2)) ^ β.val := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_T β.val
        _ = (2 : ℝ) ^ ((r - 2) * (β.val : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (2 : ℝ) ^ β.val * qβ β ≤ 2 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (β.val : ℝ)) := by
      calc (2 : ℝ) ^ β.val * qβ β
          ≤ (2 : ℝ) ^ β.val * ((1 + (2 : ℝ) ^ (-r)) ^ t *
              (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) * (Nat.choose t β.val : ℝ)) :=
            mul_le_mul_of_nonneg_left hI2_β (by positivity)
        _ ≤ (2 : ℝ) ^ β.val * (2 * (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) *
              (2 : ℝ) ^ ((r - 2) * (β.val : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1pr_t (by positivity))
              ht_pow (Nat.cast_nonneg _) (by positivity)
        _ = 2 * ((2 : ℝ) ^ (β.val : ℝ) * (2 : ℝ) ^ (-(k' - 1) * (β.val : ℝ)) *
              (2 : ℝ) ^ ((r - 2) * (β.val : ℝ))) := by rw [Real.rpow_natCast]; ring
        _ = 2 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (β.val : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2; ring
    have hsplit_β : (β.val : ℝ) = (L : ℝ) + ((β.val - L : ℕ) : ℝ) := by
      have : β.val = L + (β.val - L) := (Nat.add_sub_of_le hβL).symm
      exact_mod_cast this
    have hratio : (2 : ℝ) ^ (-((k' - 1) - r + 1) * ((β.val - L : ℕ) : ℝ)) ≤
        (1 / 2 : ℝ) ^ (β.val - L) := by
      have hbase : (2 : ℝ) ^ (-((k' - 1) - r + 1)) ≤ 1 / 2 := by
        calc (2 : ℝ) ^ (-((k' - 1) - r + 1))
            ≤ (2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by norm_num
      calc (2 : ℝ) ^ (-((k' - 1) - r + 1) * ((β.val - L : ℕ) : ℝ))
          = ((2 : ℝ) ^ (-((k' - 1) - r + 1))) ^ (β.val - L) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (1 / 2 : ℝ) ^ (β.val - L) := pow_le_pow_left₀ (by positivity) hbase _
    refine h1.trans ?_
    rw [hsplit_β, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  have htail_le : ∑ β ∈ Finset.univ.filter (fun β : Fin (T + 1) => ¬ β.val < L),
      (2 : ℝ) ^ β.val * qβ β ≤ 4 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) := by
    let S := Finset.univ.filter (fun β : Fin (T + 1) => ¬ β.val < L)
    calc ∑ β ∈ S, (2 : ℝ) ^ β.val * qβ β
        ≤ ∑ β ∈ S, 2 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) * (1 / 2 : ℝ) ^ (β.val - L) :=
          Finset.sum_le_sum fun β hβ => hterm_le β (not_lt.mp (Finset.mem_filter.mp hβ).2)
      _ = 2 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) * ∑ β ∈ S, (1 / 2 : ℝ) ^ (β.val - L) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) *
            ∑ j ∈ Finset.range (T + 1), (1 / 2 : ℝ) ^ j := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : S.image (fun β : Fin (T + 1) => β.val - L) ⊆ Finset.range (T + 1) := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨β, _, rfl⟩
            exact Finset.mem_range.mpr (by omega)
          have hinj : Set.InjOn (fun β : Fin (T + 1) => β.val - L) (S : Set (Fin (T + 1))) := by
            intro β1 hβ1 β2 hβ2 heq
            dsimp only at heq
            have h1 : L ≤ β1.val := not_lt.mp (Finset.mem_filter.mp hβ1).2
            have h2 : L ≤ β2.val := not_lt.mp (Finset.mem_filter.mp hβ2).2
            exact Fin.ext (by omega)
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two (T + 1)) (by positivity)
      _ = 4 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) := by ring
  -- Step 5: Combine and conclude `p0 < 2^{-2m} · 2^{-4r}`.
  have hp0_lt : p0 < 8 * (2 : ℝ) ^ (-(2 * ℓ)) * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) := by
    have hcomb : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ℓ) * p0 <
        4 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) := htail_gt.trans_le htail_le
    have hmul : p0 * (2 : ℝ) ^ (2 * ℓ) < 8 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) := by
      linarith
    have hpos2l : (0 : ℝ) < (2 : ℝ) ^ (2 * ℓ) := by positivity
    calc p0 = p0 * (2 : ℝ) ^ (2 * ℓ) * (2 : ℝ) ^ (-(2 * ℓ)) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
              Real.rpow_zero, mul_one]
      _ < 8 * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) * (2 : ℝ) ^ (-(2 * ℓ)) :=
            mul_lt_mul_of_pos_right hmul (by positivity)
      _ = 8 * (2 : ℝ) ^ (-(2 * ℓ)) * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) := by ring
  have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
  have hkr_L : 2 * (m : ℝ) + 4 * r + 1 ≤ ((k' - 1) - r) * (L : ℝ) :=
    hm_ineq.trans (mul_le_mul_of_nonneg_left hℓ_le_L (by linarith))
  have hexp : 3 + -(2 * ℓ) + -((k' - 1) - r + 1) * (L : ℝ) ≤ -(2 * (m : ℝ)) + -4 * r := by
    linarith
  have hbound : 8 * (2 : ℝ) ^ (-(2 * ℓ)) * (2 : ℝ) ^ (-((k' - 1) - r + 1) * (L : ℝ)) ≤
      (2 : ℝ) ^ (-(2 * (m : ℝ))) * (2 : ℝ) ^ (-4 * r) := by
    rw [h8, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  exact hp0_lt.trans_le hbound

/-- **Corollary 4.6** (`cor:g_2`, `main.tex:507-509`):
for every `0 ≤ t ≤ T`, `‖τ^{(t,⋆)}_{XVW} - τ^{(t)}_{XVW}‖_Tr ≤ 3 · 2^{q - 2r}`. -/
theorem cor_g_2 [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) {M : A → X → ℝ} {k' ℓ' r' : ℝ}
    (hM_sign : IsSignMatrix M) (hM : IsL2Extractor M k' ℓ' r')
    (hk' : 15 ≤ k') (hℓ' : 660 ≤ ℓ') (hr' : 28 ≤ r')
    (hm : (m : ℝ) ≤ (k' - 1) * ℓ' / 44)
    (hq : (q : ℝ) ≤ paramR k' ℓ' r' - 7)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ (paramR k' ℓ' r' - 2))
    (t : ℕ) (ht : t ≤ T) :
    (truncTauStar bp M (paramL k' ℓ' r') (paramR k' ℓ' r') t ht -
      truncTau bp M (paramL k' ℓ' r') (paramR k' ℓ' r') t ht).traceNorm ≤
        3 * (2 : ℝ) ^ ((q : ℝ) - 2 * paramR k' ℓ' r') := by
  set r : ℝ := paramR k' ℓ' r'
  set ℓ : ℝ := paramL k' ℓ' r'
  set τt := truncTau bp M ℓ r t ht
  have hτt : IsCQSystem τt := truncTau_isCQSystem bp M ℓ r t ht
  have hneg : (truncTauStar bp M ℓ r t ht - τt).traceNorm =
      (τt - truncateCQ τt (propG2 τt ℓ)).traceNorm := by
    rw [truncTauStar_eq, tauStarOf_eq]
    have h1 : truncateCQ τt (propG2 τt ℓ) - τt = (-1 : ℂ) • (τt - truncateCQ τt (propG2 τt ℓ)) := by
      ext p q'; simp
    rw [h1, traceNorm_smul]; simp
  rw [hneg]
  refine (cor_traced hτt (propG2 τt ℓ)).trans ?_
  have hterm : ∀ w : BitSpace m,
      ∑ i : Fin (chosenTruncationWitness (condXV τt w) (fun v => propG2 τt ℓ v w)).vecs.length,
        Real.sqrt ((condXOfVec τt
          (chosenTruncationWitness (condXV τt w) (fun v => propG2 τt ℓ v w)).vecs[i] w).trace.re) ≤
        (2 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r)) := by
    intro w
    let wt := chosenTruncationWitness (condXV τt w) (fun v => propG2 τt ℓ v w)
    have hi_le : ∀ i : Fin wt.vecs.length,
        Real.sqrt ((condXOfVec τt wt.vecs[i] w).trace.re) ≤
          (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r) := by
      intro i
      have hv_norm : ‖wt.vecs[i]‖ = 1 := (wt.orthonormal i).1
      have hviol_pair := wt.violated i
      have hpos : 0 < (condXOfVec τt wt.vecs[i] w).trace.re := by
        rw [condXOfVec_eq_condXOfVecBip]; exact hviol_pair.1
      have hviol : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ (-(Real.logb 2 (Fintype.card X)) / 2) <
          vecL2Norm (inducedDist τt wt.vecs[i] w) := by
        have hnv := hviol_pair.2
        rw [propG2_iff] at hnv
        exact not_le.mp hnv
      have hlt := lemma_main bp hM_sign hM hk' hℓ' hr' hm hq hT t ht wt.vecs[i] hv_norm w hpos hviol
      have hsq : ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r)) ^ 2 =
          (2 : ℝ) ^ (-(2 * (m : ℝ))) * (2 : ℝ) ^ (-4 * r) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1 <;> (congr 1; push_cast; ring)
      calc Real.sqrt ((condXOfVec τt wt.vecs[i] w).trace.re)
          ≤ Real.sqrt ((2 : ℝ) ^ (-(2 * (m : ℝ))) * (2 : ℝ) ^ (-4 * r)) :=
            Real.sqrt_le_sqrt hlt.le
        _ = (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r) := by
            rw [← hsq, Real.sqrt_sq (by positivity)]
    calc ∑ i : Fin wt.vecs.length, Real.sqrt ((condXOfVec τt wt.vecs[i] w).trace.re)
        ≤ ∑ _i : Fin wt.vecs.length, (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r) :=
          Finset.sum_le_sum fun i _ => hi_le i
      _ = (wt.vecs.length : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hlen : wt.vecs.length ≤ 2 ^ q := by
            have := wt.length_le_card
            rw [← card_qubitBasis]; exact this
          exact_mod_cast hlen
  calc 3 * ∑ w : BitSpace m,
        ∑ i : Fin (chosenTruncationWitness (condXV τt w) (fun v => propG2 τt ℓ v w)).vecs.length,
          Real.sqrt ((condXOfVec τt
            (chosenTruncationWitness (condXV τt w) (fun v => propG2 τt ℓ v w)).vecs[i] w).trace.re)
      ≤ 3 * ∑ _w : BitSpace m, (2 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hterm w) (by norm_num)
    _ = 3 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcm : (Fintype.card (BitSpace m) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
          rw [card_bitSpace]; norm_cast
        rw [hcm]
        have hcancel : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
        have hqr_eq : (2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (-2 * r) = (2 : ℝ) ^ ((q : ℝ) - 2 * r) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        calc 3 * ((2 : ℝ) ^ (m : ℝ) *
              ((2 : ℝ) ^ (q : ℝ) * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ (-2 * r))))
            = 3 * (((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) *
                ((2 : ℝ) ^ (q : ℝ) * (2 : ℝ) ^ (-2 * r))) := by ring
          _ = 3 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) := by rw [hcancel, one_mul, hqr_eq]

/-- **Theorem 4.1 (Explicit Constants Form)** (`thm:main`, `main.tex:384-388`):
if `M` is a `(k', ℓ')`-`L_2` extractor with error `2^{-r'}`, `15 ≤ k'`, `660 ≤ ℓ'`, `28 ≤ r'`,
`ℓ' ≤ log₂ |X|`, `m ≤ (k' - 1) ℓ' / 44`, `q ≤ r - 7`, and `T ≤ 2^{r - 2}`, then any hybrid
branching program with `q` qubits, `m` classical bits, and length `T` succeeds with probability
at most `20 · 2^{q - r}`. -/
theorem thm_main_explicit [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
    {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) {M : A → X → ℝ} {k' ℓ' r' : ℝ}
    (hM_sign : IsSignMatrix M) (hM : IsL2Extractor M k' ℓ' r')
    (hk' : 15 ≤ k') (hℓ' : 660 ≤ ℓ') (hr' : 28 ≤ r')
    (hℓ'n : ℓ' ≤ Real.logb 2 (Fintype.card X))
    (hm : (m : ℝ) ≤ (k' - 1) * ℓ' / 44)
    (hq : (q : ℝ) ≤ paramR k' ℓ' r' - 7)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ (paramR k' ℓ' r' - 2)) :
    bp.successProb M ≤ 20 * (2 : ℝ) ^ ((q : ℝ) - paramR k' ℓ' r') := by
  set r : ℝ := paramR k' ℓ' r'
  set ℓ : ℝ := paramL k' ℓ' r'
  set n : ℝ := Real.logb 2 (Fintype.card X)
  have hr7 : 7 ≤ r := paramR_ge_seven hk' hℓ' hr'
  have hqr : (q : ℝ) + r + 1 - r' ≤ -2 * r - 6 := eq_qr_strong hq
  have hkr : 2 * r ≤ k' - 1 := by linarith [paramR_le_k_term k' ℓ' r']
  have hl_le : ℓ + 1 ≤ ℓ' := paramL_add_one_le hk' hℓ' hr'
  have hlr : 2 * ℓ + 9 * r - n ≤ -r := eq_lr (by linarith) hℓ'n
  have hVcard : Fintype.card (QubitBasis q) ≤ 2 ^ q := by rw [card_qubitBasis]
  have h2q_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q : ℝ) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
      _ ≤ (2 : ℝ) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.cast_nonneg q)
  have h2_5r : (2 : ℝ) ^ (-5 * r) ≤ (2 : ℝ) ^ ((q : ℝ) - 2 * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have h2_2r : (2 : ℝ) ^ (-2 * r) ≤ (2 : ℝ) ^ ((q : ℝ) - 2 * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) q])
  -- Step 1: Trace-norm bound `‖τ^{(t,∞)} - τ^{(t)}‖_Tr ≤ 9 · 2^{q - 2r}` for all `t ≤ T`.
  have hinf_diff : ∀ t (ht : t ≤ T),
      (truncTauInf bp M ℓ r t ht - truncTau bp M ℓ r t ht).traceNorm ≤
        9 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) := by
    intro t ht
    have hτt := truncTau_isCQSystem bp M ℓ r t ht
    have h1 := cor_g_2 bp hM_sign hM hk' hℓ' hr' hm hq hT t ht
    have h2 : (truncTauCirc bp M ℓ r t ht - truncTauStar bp M ℓ r t ht).traceNorm ≤
        (2 : ℝ) ^ (-5 * r) := by
      simpa only [truncTauCirc_eq, truncTauStar_eq] using (cor_g_inf1 hτt ℓ r).2.2
    have h3 : (truncTauInf bp M ℓ r t ht - truncTauCirc bp M ℓ r t ht).traceNorm ≤
        5 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) := by
      simpa only [truncTauInf_eq, truncTauCirc_eq, truncTauStar_eq] using
        cor_g_inf2 hτt hVcard (by linarith : 1 ≤ r)
    have hsplit : truncTauInf bp M ℓ r t ht - truncTau bp M ℓ r t ht =
        (truncTauInf bp M ℓ r t ht - truncTauCirc bp M ℓ r t ht) +
        ((truncTauCirc bp M ℓ r t ht - truncTauStar bp M ℓ r t ht) +
         (truncTauStar bp M ℓ r t ht - truncTau bp M ℓ r t ht)) := by abel
    rw [hsplit]
    let d1 := truncTauInf bp M ℓ r t ht - truncTauCirc bp M ℓ r t ht
    let d2 := truncTauCirc bp M ℓ r t ht - truncTauStar bp M ℓ r t ht
    let d3 := truncTauStar bp M ℓ r t ht - truncTau bp M ℓ r t ht
    have htri : (d1 + (d2 + d3)).traceNorm ≤ d1.traceNorm + (d2.traceNorm + d3.traceNorm) :=
      (traceNorm_add_le d1 (d2 + d3)).trans (add_le_add le_rfl (traceNorm_add_le d2 d3))
    change (d1 + (d2 + d3)).traceNorm ≤ _
    linarith
  -- Step 2: Inductive bound `‖τ^{(t)} - ρ^{(t)}‖_Tr ≤ t · 10 · 2^{q - 2r}`.
  have hdrift : ∀ t (ht : t ≤ T),
      (truncTau bp M ℓ r t ht - bp.state M t ht).traceNorm ≤
        (t : ℝ) * (10 * (2 : ℝ) ^ ((q : ℝ) - 2 * r)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [truncTau_zero, HybridBranchingProgram.state_zero, sub_self, traceNorm_zero]
      simp
    | succ t ih =>
      intro ht
      have ht' : t ≤ T := Nat.le_of_succ_le ht
      have hτt := truncTau_isCQSystem bp M ℓ r t ht'
      have hcardA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
      have hev := lemma_evol bp M ℓ r t ht
      have hga : (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, (truncTauA bp M ℓ r t ht' a - truncTauInf bp M ℓ r t ht').traceNorm ≤
            (2 : ℝ) ^ (-2 * r) := by
        simpa only [truncTauA_eq, truncTauInf_eq, truncTauCirc_eq, truncTauStar_eq] using
          cor_g_a hM hVcard hr7 hqr hkr hl_le hτt
      have ha_tri : ∀ a : A,
          (truncTauA bp M ℓ r t ht' a - bp.state M t ht').traceNorm ≤
            (truncTauA bp M ℓ r t ht' a - truncTauInf bp M ℓ r t ht').traceNorm +
              (truncTauInf bp M ℓ r t ht' - truncTau bp M ℓ r t ht').traceNorm +
              (truncTau bp M ℓ r t ht' - bp.state M t ht').traceNorm := by
        intro a
        let e1 := truncTauA bp M ℓ r t ht' a - truncTauInf bp M ℓ r t ht'
        let e2 := truncTauInf bp M ℓ r t ht' - truncTau bp M ℓ r t ht'
        let e3 := truncTau bp M ℓ r t ht' - bp.state M t ht'
        have hsp : truncTauA bp M ℓ r t ht' a - bp.state M t ht' = (e1 + e2) + e3 := by
          dsimp only [e1, e2, e3]; abel
        rw [hsp]
        exact (traceNorm_add_le (e1 + e2) e3).trans
          (add_le_add (traceNorm_add_le e1 e2) le_rfl)
      have havg : (Fintype.card A : ℝ)⁻¹ *
            ∑ a : A, (truncTauA bp M ℓ r t ht' a - bp.state M t ht').traceNorm ≤
          (2 : ℝ) ^ (-2 * r) + 9 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) +
            (t : ℝ) * (10 * (2 : ℝ) ^ ((q : ℝ) - 2 * r)) := by
        calc (Fintype.card A : ℝ)⁻¹ *
              ∑ a : A, (truncTauA bp M ℓ r t ht' a - bp.state M t ht').traceNorm
            ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a : A,
                ((truncTauA bp M ℓ r t ht' a - truncTauInf bp M ℓ r t ht').traceNorm +
                 (truncTauInf bp M ℓ r t ht' - truncTau bp M ℓ r t ht').traceNorm +
                 (truncTau bp M ℓ r t ht' - bp.state M t ht').traceNorm) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha_tri a)
                (inv_nonneg.mpr hcardA.le)
          _ = (Fintype.card A : ℝ)⁻¹ *
                ∑ a : A, (truncTauA bp M ℓ r t ht' a - truncTauInf bp M ℓ r t ht').traceNorm +
                (truncTauInf bp M ℓ r t ht' - truncTau bp M ℓ r t ht').traceNorm +
                (truncTau bp M ℓ r t ht' - bp.state M t ht').traceNorm := by
              simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              field_simp [hcardA.ne']
          _ ≤ (2 : ℝ) ^ (-2 * r) + 9 * (2 : ℝ) ^ ((q : ℝ) - 2 * r) +
                (t : ℝ) * (10 * (2 : ℝ) ^ ((q : ℝ) - 2 * r)) :=
              add_le_add (add_le_add hga (hinf_diff t ht')) (ih ht')
      have hfin := hev.trans havg
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  -- Step 3: Total trace distance `‖ρ^{(T)} - τ^{(T,∞)}‖_Tr ≤ 19 · 2^{q - r}`.
  have hT_diff : (bp.state M T le_rfl - truncTauInf bp M ℓ r T le_rfl).traceNorm ≤
      19 * (2 : ℝ) ^ ((q : ℝ) - r) := by
    have hsp : bp.state M T le_rfl - truncTauInf bp M ℓ r T le_rfl =
        (-1 : ℂ) • ((truncTauInf bp M ℓ r T le_rfl - truncTau bp M ℓ r T le_rfl) +
          (truncTau bp M ℓ r T le_rfl - bp.state M T le_rfl)) := by ext p q'; simp
    rw [hsp, traceNorm_smul]
    simp only [norm_neg, norm_one, one_mul]
    have h1 := (traceNorm_add_le _ _).trans
      (add_le_add (hinf_diff T le_rfl) (hdrift T le_rfl))
    have hT_mul : (T : ℝ) * (10 * (2 : ℝ) ^ ((q : ℝ) - 2 * r)) ≤
        10 * (2 : ℝ) ^ ((q : ℝ) - r) := by
      calc (T : ℝ) * (10 * (2 : ℝ) ^ ((q : ℝ) - 2 * r))
          ≤ (2 : ℝ) ^ (r - 2) * (10 * (2 : ℝ) ^ ((q : ℝ) - 2 * r)) :=
            mul_le_mul_of_nonneg_right hT (by positivity)
        _ = 10 * ((2 : ℝ) ^ (r - 2) * (2 : ℝ) ^ ((q : ℝ) - 2 * r)) := by ring
        _ = 10 * (2 : ℝ) ^ ((q : ℝ) - r - 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
        _ ≤ 10 * (2 : ℝ) ^ ((q : ℝ) - r) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
    have hq2r_le : (2 : ℝ) ^ ((q : ℝ) - 2 * r) ≤ (2 : ℝ) ^ ((q : ℝ) - r) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  -- Step 4: Bound success probability on `τ^{(T,∞)}` by `2^{-r} ≤ 2^{q - r}`.
  set τTinf := truncTauInf bp M ℓ r T le_rfl
  have hτTinf_cq : IsCQSystem τTinf := truncTauInf_isCQSystem bp M ℓ r T le_rfl
  have htrunc_succ : ∑ v : QubitBasis q, ∑ w : BitSpace m,
      (τTinf (bp.decode v w, v, w) (bp.decode v w, v, w)).re ≤ (2 : ℝ) ^ ((q : ℝ) - r) := by
    have hterm_le : ∀ v : QubitBasis q, ∀ w : BitSpace m,
        (τTinf (bp.decode v w, v, w) (bp.decode v w, v, w)).re ≤
          (2 : ℝ) ^ (-r) * (condXOfVec τTinf (EuclideanSpace.single v 1) w).trace.re := by
      intro v w
      let ev : EuclideanSpace ℂ (QubitBasis q) := EuclideanSpace.single v 1
      have hdiag : ∀ x : X, condXOfVec τTinf ev w x x = τTinf (x, v, w) (x, v, w) := by
        intro x
        rw [condXOfVec_apply]
        rw [Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single v]
          · simp [ev, EuclideanSpace.single]
          · intro j _ hj; simp [ev, EuclideanSpace.single, hj]
          · intro h; exact absurd (Finset.mem_univ v) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by simp [ev, EuclideanSpace.single, hi]
        · intro h; exact absurd (Finset.mem_univ v) h
      by_cases hpos : 0 < (condXOfVec τTinf ev w).trace.re
      · have hlinf : lInfNorm (inducedDist τTinf ev w) ≤
            (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-n) := by
          obtain ⟨v', _, _, _, ⟨hGinf, _⟩, hdist, _⟩ :=
            lemma_id_dist (truncTauCirc bp M ℓ r T le_rfl)
              (fun u w => propGInf (truncTauCirc bp M ℓ r T le_rfl) ℓ r u w ∧
                propGt (truncTauStar bp M ℓ r T le_rfl) (truncTauCirc bp M ℓ r T le_rfl) r u w)
              ev w (by rw [← tauInfOf_eq, ← truncTauInf_eq]; exact hpos)
          rw [show τTinf = truncateCQ (truncTauCirc bp M ℓ r T le_rfl)
                (fun u w => propGInf (truncTauCirc bp M ℓ r T le_rfl) ℓ r u w ∧
                  propGt (truncTauStar bp M ℓ r T le_rfl) (truncTauCirc bp M ℓ r T le_rfl) r u w)
                from (truncTauInf_eq bp M ℓ r T le_rfl).trans (tauInfOf_eq _ _ ℓ r), hdist]
          exact (propGInf_iff _ ℓ r v' w).mp hGinf
        have hpx_le : inducedDist τTinf ev w (bp.decode v w) ≤ (2 : ℝ) ^ (-r) := by
          have h1 : inducedDist τTinf ev w (bp.decode v w) ≤ lInfNorm (inducedDist τTinf ev w) :=
            (le_abs_self _).trans (abs_le_lInfNorm _ _)
          have h2 : (2 : ℝ) ^ (2 * ℓ + 9 * r) * (2 : ℝ) ^ (-n) ≤ (2 : ℝ) ^ (-r) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact h1.trans (hlinf.trans h2)
        have heq : (τTinf (bp.decode v w, v, w) (bp.decode v w, v, w)).re =
            inducedDist τTinf ev w (bp.decode v w) * (condXOfVec τTinf ev w).trace.re := by
          rw [← hdiag, inducedDist_apply, div_mul_cancel₀ _ hpos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right hpx_le hpos.le
      · have htr0 : (condXOfVec τTinf ev w).trace.re = 0 := by
          have hnn := trace_condXOfVec_nonneg hτTinf_cq.partialDensity.posSemidef ev w
          linarith
        have hdiag0 : (τTinf (bp.decode v w, v, w) (bp.decode v w, v, w)).re = 0 := by
          rw [← hdiag]
          have hsum0 : ∑ x : X, (condXOfVec τTinf ev w x x).re = 0 := by
            simpa [Matrix.trace, diag_apply, Complex.re_sum] using htr0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            condXOfVec_diag_nonneg hτTinf_cq.partialDensity.posSemidef ev w x).mp hsum0
            (bp.decode v w) (Finset.mem_univ _)
        rw [hdiag0, htr0, mul_zero]
    have hsum_tr : ∑ v : QubitBasis q, ∑ w : BitSpace m,
        (condXOfVec τTinf (EuclideanSpace.single v 1) w).trace.re = τTinf.trace.re := by
      have hdiag : ∀ v w x, (condXOfVec τTinf (EuclideanSpace.single v 1) w x x).re =
          (τTinf (x, v, w) (x, v, w)).re := by
        intro v w x
        congr 1
        rw [condXOfVec_apply, Finset.sum_eq_single v]
        · rw [Finset.sum_eq_single v]
          · simp [EuclideanSpace.single]
          · intro j _ hj; simp [EuclideanSpace.single, hj]
          · intro h; exact absurd (Finset.mem_univ v) h
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by simp [EuclideanSpace.single, hi]
        · intro h; exact absurd (Finset.mem_univ v) h
      simp only [Matrix.trace, diag_apply, Complex.re_sum, hdiag, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      calc ∑ w : BitSpace m, ∑ v : QubitBasis q, ∑ x : X, (τTinf (x, v, w) (x, v, w)).re
          = ∑ w : BitSpace m, ∑ x : X, ∑ v : QubitBasis q, (τTinf (x, v, w) (x, v, w)).re :=
            Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ x : X, ∑ w : BitSpace m, ∑ v : QubitBasis q, (τTinf (x, v, w) (x, v, w)).re :=
            Finset.sum_comm
        _ = ∑ x : X, ∑ v : QubitBasis q, ∑ w : BitSpace m, (τTinf (x, v, w) (x, v, w)).re :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
    calc ∑ v : QubitBasis q, ∑ w : BitSpace m,
          (τTinf (bp.decode v w, v, w) (bp.decode v w, v, w)).re
        ≤ ∑ v : QubitBasis q, ∑ w : BitSpace m,
            (2 : ℝ) ^ (-r) * (condXOfVec τTinf (EuclideanSpace.single v 1) w).trace.re :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hterm_le v w
      _ = (2 : ℝ) ^ (-r) * τTinf.trace.re := by
          simp_rw [← Finset.mul_sum, hsum_tr]
      _ ≤ (2 : ℝ) ^ (-r) * 1 :=
          mul_le_mul_of_nonneg_left hτTinf_cq.partialDensity.trace_le_one (by positivity)
      _ ≤ (2 : ℝ) ^ ((q : ℝ) - r) := by
          rw [mul_one]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) q])
  -- Step 5: Difference in success probability is bounded by `‖ρ^{(T)} - τ^{(T,∞)}‖_Tr`.
  have hdiff_succ : bp.successProb M -
      ∑ v : QubitBasis q, ∑ w : BitSpace m,
        (τTinf (bp.decode v w, v, w) (bp.decode v w, v, w)).re ≤
      (bp.state M T le_rfl - τTinf).traceNorm := by
    rw [HybridBranchingProgram.successProb_eq, ← Finset.sum_sub_distrib]
    have hsub : ∑ v : QubitBasis q, (∑ w : BitSpace m,
          (bp.state M T le_rfl (bp.decode v w, v, w) (bp.decode v w, v, w)).re -
        ∑ w : BitSpace m, (τTinf (bp.decode v w, v, w) (bp.decode v w, v, w)).re) ≤
        ∑ v : QubitBasis q, ∑ w : BitSpace m,
          ‖(bp.state M T le_rfl - τTinf) (bp.decode v w, v, w) (bp.decode v w, v, w)‖ := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← Complex.sub_re, ← Matrix.sub_apply]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    refine hsub.trans ?_
    let f : QubitBasis q × BitSpace m → X × (QubitBasis q × BitSpace m) :=
      fun p => (bp.decode p.1 p.2, p.1, p.2)
    have hf_inj : Function.Injective f := by
      intro ⟨v1, w1⟩ ⟨v2, w2⟩ h
      have h2 := (Prod.mk.inj h).2
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2
    have hsum_img : ∑ v : QubitBasis q, ∑ w : BitSpace m,
        ‖(bp.state M T le_rfl - τTinf) (bp.decode v w, v, w) (bp.decode v w, v, w)‖ ≤
        ∑ p : X × (QubitBasis q × BitSpace m), ‖(bp.state M T le_rfl - τTinf) p p‖ := by
      rw [← Fintype.sum_prod_type']
      have h1 : ∑ p : QubitBasis q × BitSpace m, ‖(bp.state M T le_rfl - τTinf) (f p) (f p)‖ =
          ∑ q' ∈ Finset.univ.image f, ‖(bp.state M T le_rfl - τTinf) q' q'‖ :=
        (Finset.sum_image (f := fun q' => ‖(bp.state M T le_rfl - τTinf) q' q'‖) (g := f)
          fun a _ b _ h => hf_inj h).symm
      rw [h1]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
    exact hsum_img.trans (sum_norm_diag_le_traceNorm _)
  linarith

/-- **Theorem 4.1** (`thm:main`, `main.tex:384-388`):
for sufficiently large `k'`, `ℓ'`, `r'` (namely `k' ≥ 15`, `ℓ' ≥ 660`, `r' ≥ 28`), there exists
an absolute constant `C > 0` (`C = 20`) such that for every `(k', ℓ')`-`L_2` extractor `M` with
error `2^{-r'}` and `ℓ' ≤ log₂ |X|`, every hybrid branching program with `q ≤ r - 7` qubits,
`m ≤ (k' - 1) ℓ' / 44` classical bits, and `T ≤ 2^{r - 2}` samples succeeds with probability at
most `C · 2^{q - r}`, where `r = min { r' / 4, ℓ' / 26 + 1 / 6, (k' - 1) / 2 }`. -/
theorem thm_main :
    ∃ (K₀ L₀ R₀ C : ℝ), 0 < C ∧
      ∀ {X A : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
        {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) {M : A → X → ℝ} {k' ℓ' r' : ℝ},
        IsSignMatrix M → IsL2Extractor M k' ℓ' r' →
        K₀ ≤ k' → L₀ ≤ ℓ' → R₀ ≤ r' → ℓ' ≤ Real.logb 2 (Fintype.card X) →
        (m : ℝ) ≤ (k' - 1) * ℓ' / 44 →
        (q : ℝ) ≤ paramR k' ℓ' r' - 7 →
        (T : ℝ) ≤ (2 : ℝ) ^ (paramR k' ℓ' r' - 2) →
        bp.successProb M ≤ C * (2 : ℝ) ^ ((q : ℝ) - paramR k' ℓ' r') := by
  refine ⟨15, 660, 28, 20, by norm_num, ?_⟩
  intro X A _ _ _ _ _ q m T bp M k' ℓ' r' hM_sign hM hk' hℓ' hr' hℓ'n hm hq hT
  exact thm_main_explicit bp hM_sign hM hk' hℓ' hr' hℓ'n hm hq hT

/-- **Theorem 1.1 (Main Theorem, Informal)** (`thm:main_informal`, `intro.tex:42-50`):
if `M` is a `(k', ℓ')`-`L_2` extractor with error `2^{-r'}` (for `k', ℓ', r'` sufficiently large
with `ℓ' ≤ log₂ |X|`), any hybrid learning algorithm succeeding with probability strictly greater
than `C · 2^{-r / 2}` requires either `m > (k' - 1) ℓ' / 44` classical bits, `q > r / 2` qubits
(in fact `q > r - 7`), or `T > 2^{r - 2}` samples. -/
theorem thm_main_informal :
    ∃ (K₀ L₀ R₀ C : ℝ), 0 < C ∧
      ∀ {X A : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype A] [Nonempty A]
        {q m T : ℕ} (bp : HybridBranchingProgram X A q m T) {M : A → X → ℝ} {k' ℓ' r' : ℝ},
        IsSignMatrix M → IsL2Extractor M k' ℓ' r' →
        K₀ ≤ k' → L₀ ≤ ℓ' → R₀ ≤ r' → ℓ' ≤ Real.logb 2 (Fintype.card X) →
        C * (2 : ℝ) ^ (-paramR k' ℓ' r' / 2) < bp.successProb M →
        (k' - 1) * ℓ' / 44 < (m : ℝ) ∨
        paramR k' ℓ' r' / 2 < (q : ℝ) ∨
        (2 : ℝ) ^ (paramR k' ℓ' r' - 2) < (T : ℝ) := by
  refine ⟨29, 660, 56, 20, by norm_num, ?_⟩
  intro X A _ _ _ _ _ q m T bp M k' ℓ' r' hM_sign hM hk' hℓ' hr' hℓ'n hsucc
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hm, hq_half, hT⟩
  have hr14 : 14 ≤ paramR k' ℓ' r' := by
    rw [paramR_eq]
    exact le_min (by linarith) (le_min (by linarith) (by linarith))
  have hq : (q : ℝ) ≤ paramR k' ℓ' r' - 7 := by linarith
  have hbound := thm_main_explicit bp hM_sign hM (by linarith) hℓ' (by linarith) hℓ'n hm hq hT
  have hle : (2 : ℝ) ^ ((q : ℝ) - paramR k' ℓ' r') ≤ (2 : ℝ) ^ (-paramR k' ℓ' r' / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

end MainResults

end Papers.arxiv_2303_00209
