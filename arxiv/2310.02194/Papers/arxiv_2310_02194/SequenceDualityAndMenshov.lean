module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02194.Defs
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Sequence Duality, Menchov–Rademacher Convergence, and Main Unconditional Convergence Theorems

Formalization of Sections 2 and 3 of V. Tsagareishvili, G. Tutberidze, and G. Cagareishvili,
*Unconditional convergence of general Fourier series* (`arXiv:2310.02194`), under standard Lean
axioms: Theorem C (`lp_dual_summable`, `lp_of_bounded_lp_dual_partial_sums`,
`lp_dual_summable_iff`), Theorem B (`rademacher_menshov_ae_convergent`,
`menshov_rademacher_unconditional_ae`), Theorem 3.1 (`theorem1`), Corollary 3.3 (`cor1`), and
Theorems 3.4–3.5 (`theorem4`, `theorem5`).
-/
public section
namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal

/-! ### Theorem C: `ℓ^p`–`ℓ^q` Sequence Duality -/

private lemma mul_sign_self (x : ℝ) : x * Real.sign x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

private noncomputable def partialPairingCLM {q : ℝ} (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal q)] (a : ℕ → ℝ) (N : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q) →L[ℝ] ℝ :=
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let L : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q) →ₗ[ℝ] ℝ :=
    { toFun := fun b ↦ ∑ k ∈ Finset.range N, a k * b k
      map_add' := fun b₁ b₂ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c b ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  L.mkContinuous (∑ k ∈ Finset.range N, |a k|) fun b ↦ by
    rw [Real.norm_eq_abs]
    change |∑ k ∈ Finset.range N, a k * b k| ≤ (∑ k ∈ Finset.range N, |a k|) * ‖b‖
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ((ENNReal.ofReal_pos.mpr hq_pos).ne') b k

/-- **Theorem C (forward direction)**: If `p, q` are Hölder conjugate, `a ∈ ℓ^p`, and `b ∈ ℓ^q`,
then `∑' n, a n * b n` is summable. -/
theorem lp_dual_summable {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (a : lpSeq p) (b : lpSeq q) : Summable (fun n ↦ a n * b n) :=
  Summable.of_abs (by simpa only [abs_mul] using
    (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq (fun _ ↦ abs_nonneg _)
      (fun _ ↦ abs_nonneg _) (summable_rpow_norm_lpSeq hpq.pos a)
      (summable_rpow_norm_lpSeq hpq.symm.pos b)).1)

/-- **Theorem C (converse direction)**: If `p, q` are Hölder conjugate and the partial sums
`∑_{k < N} a_k b_k` are uniformly bounded in `N` for every `b ∈ ℓ^q`, then `a ∈ ℓ^p`. -/
theorem lp_of_bounded_lp_dual_partial_sums {p q : ℝ} (hpq : Real.HolderConjugate p q) (a : ℕ → ℝ)
    (hbound : ∀ b : lpSeq q, ∃ C : ℝ, ∀ N : ℕ, |∑ k ∈ Finset.range N, a k * b k| ≤ C) :
    Memℓp a (ENNReal.ofReal p) := by
  have hp : 0 < p := hpq.pos; have hq : 0 < q := hpq.symm.pos
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have hpq_rel : (p - 1) * q = p := by
    have hinv := hpq.inv_add_inv_eq_one; have := hp.ne'; have := hq.ne'
    field_simp at hinv; linarith
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus (g := partialPairingCLM hpq.symm.lt.le a)
    fun (b : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q)) ↦ by
      obtain ⟨C, hC⟩ := hbound b
      exact ⟨C, fun N ↦ by rw [Real.norm_eq_abs]; dsimp [partialPairingCLM]; exact hC N⟩
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrange_bound : ∀ N : ℕ, ∑ k ∈ Finset.range N, |a k| ^ p ≤ C ^ p := by
    intro N; let fN : ℕ → ℝ := fun k ↦ if k < N then Real.sign (a k) * |a k| ^ (p - 1) else 0
    have hfN_supp : ∀ k ∉ Finset.range N, ‖fN k‖ ^ (ENNReal.ofReal q).toReal = 0 := by
      intro k hk; rw [Finset.mem_range, not_lt] at hk
      simp [fN, not_lt.mpr hk, ENNReal.toReal_ofReal hq.le, Real.zero_rpow hq.ne']
    let bN : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q) :=
      ⟨fN, memℓp_gen (summable_of_ne_finset_zero hfN_supp)⟩
    have hpair : ∑ k ∈ Finset.range N, a k * bN k = ∑ k ∈ Finset.range N, |a k| ^ p := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk; change a k * fN k = |a k| ^ p
      simp only [fN, hkN, ↓reduceIte]; rw [← mul_assoc, mul_sign_self]
      by_cases hak : a k = 0
      · simp [hak, Real.zero_rpow hp.ne']
      · conv_lhs => arg 1; rw [← Real.rpow_one |a k|]
        rw [← Real.rpow_add (abs_pos.mpr hak)]; congr 1; ring
    have hnorm_bN : ‖bN‖ ^ q ≤ ∑ k ∈ Finset.range N, |a k| ^ p := by
      have hq0 : 0 < (ENNReal.ofReal q).toReal := by rw [ENNReal.toReal_ofReal hq.le]; exact hq
      rw [lp.norm_eq_tsum_rpow hq0 bN, ENNReal.toReal_ofReal hq.le,
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), one_div_mul_cancel hq.ne',
        Real.rpow_one, tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk; change ‖fN k‖ ^ q = 0
          simp [fN, not_lt.mpr hk, Real.zero_rpow hq.ne']]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : k < N := Finset.mem_range.mp hk; change |fN k| ^ q ≤ |a k| ^ p
      simp only [fN, hkN, ↓reduceIte, abs_mul]
      have hle : |Real.sign (a k)| * |(|a k| ^ (p - 1))| ≤ |a k| ^ (p - 1) := by
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        simpa using mul_le_mul_of_nonneg_right (abs_sign_le_one (a k))
          (Real.rpow_nonneg (abs_nonneg _) _)
      exact (Real.rpow_le_rpow (by positivity) hle hq.le).trans_eq
        ((Real.rpow_mul (abs_nonneg _) _ _).symm.trans (by rw [hpq_rel]))
    let S : ℝ := ∑ k ∈ Finset.range N, |a k| ^ p
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    by_cases hS0 : S = 0
    · dsimp [S] at hS0; rw [hS0]; positivity
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hbN_le : ‖bN‖ ≤ S ^ (1 / q) := by
        have h1 := Real.rpow_le_rpow (by positivity) hnorm_bN (one_div_nonneg.mpr hq.le)
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one] at h1
      have hT_le : |∑ k ∈ Finset.range N, a k * bN k| ≤ C * ‖bN‖ := by
        have h1 := (partialPairingCLM hpq.symm.lt.le a N).le_opNorm bN
        rw [Real.norm_eq_abs] at h1; dsimp [partialPairingCLM] at h1
        exact h1.trans
          (mul_le_mul_of_nonneg_right ((hC₀ N).trans (le_max_left _ _)) (norm_nonneg _))
      have hS_ineq : S ≤ C * S ^ (1 / q) :=
        (by rw [hpair, abs_of_nonneg hS_nn] : S = |∑ k ∈ Finset.range N, a k * bN k|).trans_le
          (hT_le.trans (mul_le_mul_of_nonneg_left hbN_le hC_pos.le))
      have hS_pow : S ^ (1 / p) ≤ C := by
        have hexp : 1 / p = 1 - 1 / q := by
          have := hpq.inv_add_inv_eq_one; rw [one_div, one_div]; linarith
        rw [hexp, Real.rpow_sub hS_pos, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)]
        exact hS_ineq
      have hfinal := Real.rpow_le_rpow (by positivity) hS_pow hp.le
      rwa [← Real.rpow_mul hS_nn, one_div_mul_cancel hp.ne', Real.rpow_one] at hfinal
  rw [memℓp_gen_iff'' (by rw [ENNReal.toReal_ofReal hp.le]; exact hp), ENNReal.toReal_ofReal hp.le]
  refine ⟨C ^ p, by positivity, fun s ↦ ?_⟩
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (by simpa [Real.norm_eq_abs] using hrange_bound (s.sup id + 1))

/-- **Theorem C** (`HardyLittlewoodPolya`, Ch. II p. 40): For Hölder conjugate `1 < p, q < ∞`,
`a ∈ ℓ^p` if and only if `∑' n, a n * b n` converges for every `b ∈ ℓ^q`. -/
theorem lp_dual_summable_iff {p q : ℝ} (hpq : Real.HolderConjugate p q) (a : ℕ → ℝ) :
    Memℓp a (ENNReal.ofReal p) ↔ ∀ b : lpSeq q, Summable (fun n ↦ a n * b n) := by
  refine ⟨fun ha b ↦ lp_dual_summable hpq ⟨a, ha⟩ b, fun hsum ↦ ?_⟩
  refine lp_of_bounded_lp_dual_partial_sums hpq a fun b ↦ ?_
  obtain ⟨C, hC⟩ := (hsum b).hasSum.tendsto_sum_nat.norm.isBoundedUnder_le
  rw [Filter.eventually_map, Filter.eventually_atTop] at hC; obtain ⟨N₀, hN₀⟩ := hC
  refine ⟨max (max C 0) ((Finset.range (N₀ + 1)).sup' ⟨0, by simp⟩
    (fun N ↦ |∑ k ∈ Finset.range N, a k * b k|)), fun N ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans'
      (by simpa [Real.norm_eq_abs] using hN₀ N hN)
  · push Not at hN; exact (Finset.le_sup' (fun m ↦ |∑ k ∈ Finset.range m, a k * b k|)
      (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

/-! ### Theorem B: Rademacher–Menchov and Orlicz Unconditional Convergence -/

private noncomputable def dyadicBlockMax (g : ℕ → ℝ) (l start : ℕ) : ℝ :=
  (Finset.Icc start (start + 2 ^ l)).sup' ⟨start, Finset.left_mem_Icc.mpr (Nat.le_add_right _ _)⟩
    (fun j ↦ |∑ m ∈ Finset.Ico start j, g m|)

private lemma dyadicBlockMax_nonneg (g : ℕ → ℝ) (l start : ℕ) : 0 ≤ dyadicBlockMax g l start := by
  rw [← show |∑ m ∈ Finset.Ico start start, g m| = 0 by simp]
  exact Finset.le_sup' (fun j ↦ |∑ m ∈ Finset.Ico start j, g m|)
    (Finset.left_mem_Icc.mpr (Nat.le_add_right _ _))

private lemma abs_sum_Ico_le_dyadicBlockMax (g : ℕ → ℝ) (l start j : ℕ)
    (hj1 : start ≤ j) (hj2 : j ≤ start + 2 ^ l) :
    |∑ m ∈ Finset.Ico start j, g m| ≤ dyadicBlockMax g l start :=
  Finset.le_sup' (fun i ↦ |∑ m ∈ Finset.Ico start i, g m|) (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)

private lemma sq_le_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_le_sq.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)])

private lemma dyadicBlockMax_sq_le (g : ℕ → ℝ) (l start : ℕ) :
    (dyadicBlockMax g l start) ^ 2 ≤
      ((l : ℝ) + 1) * ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (2 ^ (l - s)),
        (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s), g m) ^ 2 := by
  induction l generalizing start with
  | zero =>
    have hle : dyadicBlockMax g 0 start ≤ |g start| := Finset.sup'_le _ _ fun j hj ↦ by
      simp only [Finset.mem_Icc, pow_zero] at hj
      rcases Nat.eq_or_lt_of_le hj.1 with rfl | hgt
      · simp
      · have : j = start + 1 := by omega
        subst this; simp
    simpa [Nat.Ico_succ_singleton] using
      (sq_le_of_nonneg_le (dyadicBlockMax_nonneg _ _ _) hle).trans_eq (sq_abs _)
  | succ l ih =>
    let mid := start + 2 ^ l; let B := ∑ m ∈ Finset.Ico start mid, g m
    let T_L : ℕ → ℝ := fun s ↦ ∑ t ∈ Finset.range (2 ^ (l - s)),
      (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s), g m) ^ 2
    let T_R : ℕ → ℝ := fun s ↦ ∑ t ∈ Finset.range (2 ^ (l - s)),
      (∑ m ∈ Finset.Ico (mid + t * 2 ^ s) (mid + (t + 1) * 2 ^ s), g m) ^ 2
    let T : ℕ → ℝ := fun s ↦ ∑ t ∈ Finset.range (2 ^ (l + 1 - s)),
      (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s), g m) ^ 2
    have hTL_nn : ∀ s, 0 ≤ T_L s := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hTR_nn : ∀ s, 0 ≤ T_R s := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hT_nn : ∀ s, 0 ≤ T s := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcombine : ∀ s ∈ Finset.range (l + 1), T_L s + T_R s = T s := fun s hs ↦ by
      have hsl : s ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hs); dsimp [T_L, T_R, T]
      rw [show 2 ^ (l + 1 - s) = 2 ^ (l - s) + 2 ^ (l - s) by
        rw [show l + 1 - s = (l - s) + 1 by omega, pow_succ]; ring, Finset.sum_range_add]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h1 : start + (2 ^ (l - s) + t) * 2 ^ s = mid + t * 2 ^ s := by
        rw [add_mul, ← pow_add, Nat.sub_add_cancel hsl]; dsimp [mid]; ring
      have h2 : start + (2 ^ (l - s) + t + 1) * 2 ^ s = mid + (t + 1) * 2 ^ s := by
        calc start + (2 ^ (l - s) + t + 1) * 2 ^ s
              = start + (2 ^ (l - s) + t) * 2 ^ s + 2 ^ s := by ring
          _ = mid + (t + 1) * 2 ^ s := by rw [h1]; ring
      rw [h1, h2]
    have hB_le : B ^ 2 ≤ ∑ s ∈ Finset.range (l + 1), T_L s := by
      have hTL_l : T_L l = B ^ 2 := by simp [T_L, B, mid]
      rw [← hTL_l]; exact Finset.single_le_sum (f := T_L) (fun _ _ ↦ hTL_nn _)
        (Finset.mem_range.mpr (Nat.lt_succ_self l))
    have hpoint : ∀ j ∈ Finset.Icc start (start + 2 ^ (l + 1)),
        |∑ m ∈ Finset.Ico start j, g m| ^ 2 ≤
          (((l + 1 : ℕ) : ℝ) + 1) * ∑ s ∈ Finset.range (l + 2), T s := by
      intro j hj; simp only [Finset.mem_Icc] at hj
      have h2pow : start + 2 ^ (l + 1) = mid + 2 ^ l := by dsimp [mid]; rw [pow_succ]; ring
      by_cases hjm : j ≤ mid
      · have hsqL := sq_le_of_nonneg_le (abs_nonneg _)
          (abs_sum_Ico_le_dyadicBlockMax g l start j hj.1 hjm)
        have hTL_le_T : ∑ s ∈ Finset.range (l + 1), T_L s ≤ ∑ s ∈ Finset.range (l + 2), T s :=
          (Finset.sum_le_sum fun s hs ↦ by rw [← hcombine s hs]; linarith [hTR_nn s]).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun _ _ _ ↦ hT_nn _)
        exact hsqL.trans ((ih start).trans (mul_le_mul (by push_cast; linarith) hTL_le_T
          (Finset.sum_nonneg fun _ _ ↦ hTL_nn _) (by positivity)))
      · push Not at hjm; have hleR := abs_sum_Ico_le_dyadicBlockMax g l mid j hjm.le (by omega)
        have hsplit : ∑ m ∈ Finset.Ico start j, g m = B + ∑ m ∈ Finset.Ico mid j, g m := by
          rw [← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right start (2 ^ l)) hjm.le,
            Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive start mid j)]
        have habs_le : |∑ m ∈ Finset.Ico start j, g m| ≤ |B| + dyadicBlockMax g l mid := by
          rw [hsplit]; linarith [abs_add_le B (∑ m ∈ Finset.Ico mid j, g m)]
        have hMR := ih mid; have hl1_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
        have hid : ((l : ℝ) + 2) * (B ^ 2 + (dyadicBlockMax g l mid) ^ 2 / ((l : ℝ) + 1)) -
            (|B| + dyadicBlockMax g l mid) ^ 2 =
            (((l : ℝ) + 1) * |B| - dyadicBlockMax g l mid) ^ 2 / ((l : ℝ) + 1) := by
          rw [← sq_abs B]; field_simp; ring
        have h1 : (|B| + dyadicBlockMax g l mid) ^ 2 ≤
            ((l : ℝ) + 2) * (B ^ 2 + (dyadicBlockMax g l mid) ^ 2 / ((l : ℝ) + 1)) := by
          linarith [div_nonneg
            (sq_nonneg (((l : ℝ) + 1) * |B| - dyadicBlockMax g l mid)) hl1_pos.le]
        have h2 : (dyadicBlockMax g l mid) ^ 2 / ((l : ℝ) + 1) ≤
            ∑ s ∈ Finset.range (l + 1), T_R s := by rw [div_le_iff₀ hl1_pos]; linarith
        have hsum_le : B ^ 2 + (dyadicBlockMax g l mid) ^ 2 / ((l : ℝ) + 1) ≤
            ∑ s ∈ Finset.range (l + 2), T s := by
          have hadd := add_le_add hB_le h2; rw [← Finset.sum_add_distrib] at hadd
          exact hadd.trans ((Finset.sum_le_sum fun s hs ↦ (hcombine s hs).le).trans
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) fun _ _ _ ↦ hT_nn _))
        calc |∑ m ∈ Finset.Ico start j, g m| ^ 2 ≤ (|B| + dyadicBlockMax g l mid) ^ 2 :=
            sq_le_of_nonneg_le (abs_nonneg _) habs_le
          _ ≤ (((l + 1 : ℕ) : ℝ) + 1) * (B ^ 2 + (dyadicBlockMax g l mid) ^ 2 / ((l : ℝ) + 1)) := by
            push_cast; linarith
          _ ≤ (((l + 1 : ℕ) : ℝ) + 1) * ∑ s ∈ Finset.range (l + 2), T s :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hsup : dyadicBlockMax g (l + 1) start ≤
        Real.sqrt ((((l + 1 : ℕ) : ℝ) + 1) * ∑ s ∈ Finset.range (l + 2), T s) :=
      Finset.sup'_le _ _ fun j hj ↦ Real.le_sqrt_of_sq_le (hpoint j hj)
    exact (sq_le_of_nonneg_le (dyadicBlockMax_nonneg _ _ _) hsup).trans_eq
      (Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hT_nn _)))

private lemma sum_range_ite_ge {M : Type*} [AddCommMonoid M] (f : ℕ → M) {u v : ℕ}
    (huv : u ≤ v) :
    (∑ k ∈ Finset.range v, if u ≤ k then f k else 0) = ∑ k ∈ Finset.Ico u v, f k := by
  rw [← Finset.sum_range_add_sum_Ico (fun k ↦ if u ≤ k then f k else 0) huv,
    Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hk)), zero_add]
  exact Finset.sum_congr rfl fun k hk ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mp hk).1 h

private lemma sum_Ico_add (f : ℕ → ℝ) (a d : ℕ) :
    ∑ j ∈ Finset.Ico a (a + d), f j = ∑ i ∈ Finset.range d, f (a + i) := by
  have hbi : Finset.Ico a (a + d) = (Finset.range d).image (fun i ↦ a + i) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - a, by omega, by omega⟩, fun ⟨i, hi, h⟩ ↦ by omega⟩
  rw [hbi, Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h]

private lemma integral_Ico_system_sq {ψ : ℕ → L2Unit} (hψ : Orthonormal ℝ ψ)
    (b : ℕ → ℝ) (u v : ℕ) (huv : u ≤ v) :
    ∫ x in (0 : ℝ)..1, (∑ m ∈ Finset.Ico u v, b m * (ψ m : ℝ → ℝ) x) ^ 2 =
      ∑ m ∈ Finset.Ico u v, b m ^ 2 := by
  let b' : ℕ → ℝ := fun m ↦ if u ≤ m then b m else 0
  have hsum_eq : ∀ x, ∑ m ∈ Finset.Ico u v, b m * (ψ m : ℝ → ℝ) x = partialSystemSum ψ b' v x :=
    fun x ↦ by
      rw [partialSystemSum_def, ← sum_range_ite_ge (fun m ↦ b m * (ψ m : ℝ → ℝ) x) huv]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [b']; split_ifs <;> ring
  simp_rw [hsum_eq]
  rw [integral_partialSystemSum_sq hψ b' v, ← sum_range_ite_ge (fun m ↦ b m ^ 2) huv]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [b']; split_ifs <;> ring

private lemma sum_dyadic_subblocks (f : ℕ → ℝ) (start l s : ℕ) (hsl : s ≤ l) :
    (∑ t ∈ Finset.range (2 ^ (l - s)),
      ∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s), f m) =
    ∑ m ∈ Finset.Ico start (start + 2 ^ l), f m := by
  have hgen : ∀ r : ℕ, (∑ t ∈ Finset.range r,
      ∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s), f m) =
      ∑ m ∈ Finset.Ico start (start + r * 2 ^ s), f m := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive
        start (start + r * 2 ^ s) (start + (r + 1) * 2 ^ s)), Finset.Ico_union_Ico_eq_Ico
        (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ r)) _)]
  rw [hgen (2 ^ (l - s))]; congr 2; rw [← pow_add, Nat.sub_add_cancel hsl]

private lemma integrable_Ico_system_sq (ψ : ℕ → L2Unit) (b : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    Integrable (fun x ↦ (∑ m ∈ Finset.Ico u v, b m * (ψ m : ℝ → ℝ) x) ^ 2) unitMeasure := by
  let b' : ℕ → ℝ := fun m ↦ if u ≤ m then b m else 0
  refine ((Lp.memLp (partialSystemSumLp ψ b' v)).integrable_sq).congr ?_
  filter_upwards [partialSystemSumLp_ae_eq ψ b' v] with x hx
  rw [hx]; congr 1; rw [partialSystemSum_def, ← sum_range_ite_ge _ huv]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp [b']; split_ifs <;> ring

private lemma integrable_finset_sum_unit {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, Integrable (f i) unitMeasure) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) unitMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_unit {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, Integrable (f i) unitMeasure) :
    ∫ x, (∑ i ∈ S, f i x) ∂unitMeasure = ∑ i ∈ S, ∫ x, f i x ∂unitMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a S))
      (integrable_finset_sum_unit S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_dyadicBlockMax_dom (ψ : ℕ → L2Unit) (b : ℕ → ℝ) (l start : ℕ) :
    Integrable (fun x ↦ ((l : ℝ) + 1) * ∑ s ∈ Finset.range (l + 1),
      ∑ t ∈ Finset.range (2 ^ (l - s)),
        (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s),
          b m * (ψ m : ℝ → ℝ) x) ^ 2) unitMeasure :=
  Integrable.const_mul (integrable_finset_sum_unit _ fun _ _ ↦
    integrable_finset_sum_unit _ fun t _ ↦ integrable_Ico_system_sq ψ b
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ t)) _)) _

private lemma integrable_dyadicBlockMax_sq_at (ψ : ℕ → L2Unit) (b : ℕ → ℝ) (l start : ℕ) :
    Integrable (fun x ↦ (dyadicBlockMax (fun m ↦ b m * (ψ m : ℝ → ℝ) x) l start) ^ 2)
      unitMeasure := by
  have hmeas_sum : ∀ u v : ℕ,
      AEMeasurable (fun x ↦ ∑ m ∈ Finset.Ico u v, b m * (ψ m : ℝ → ℝ) x) unitMeasure := fun u v ↦ by
    induction Finset.Ico u v using Finset.induction_on with
    | empty => simp [aemeasurable_const]
    | @insert m S hm ih =>
      simp_rw [Finset.sum_insert hm]
      exact ((Lp.aestronglyMeasurable (ψ m)).aemeasurable.const_mul (b m)).add ih
  have hfin : ∀ S : Finset ℕ, (hS : S.Nonempty) →
      AEMeasurable (fun x ↦ S.sup' hS (fun j ↦ |∑ m ∈ Finset.Ico start j, b m * (ψ m : ℝ → ℝ) x|))
        unitMeasure := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => rintro ⟨_, h⟩; exact absurd h (Finset.notMem_empty _)
    | @insert a S ha ih =>
      intro _; by_cases hS : S.Nonempty
      · simp_rw [Finset.sup'_insert hS]; exact ((hmeas_sum start a).norm).sup (ih hS)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS; simpa [Finset.sup'_singleton] using (hmeas_sum start a).norm
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (dyadicBlockMax (fun m ↦ b m * (ψ m : ℝ → ℝ) x) l start) ^ 2) unitMeasure := by
    have hsup := hfin (Finset.Icc start (start + 2 ^ l))
      ⟨start, Finset.left_mem_Icc.mpr (Nat.le_add_right _ _)⟩
    simp_rw [sq]; exact (hsup.mul hsup).aestronglyMeasurable
  exact (integrable_dyadicBlockMax_dom ψ b l start).mono' hmeas
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact dyadicBlockMax_sq_le _ l start)

private lemma integral_dyadicBlockMax_sq_le {ψ : ℕ → L2Unit} (hψ : Orthonormal ℝ ψ)
    (b : ℕ → ℝ) (start l : ℕ) :
    ∫ x, (dyadicBlockMax (fun m ↦ b m * (ψ m : ℝ → ℝ) x) l start) ^ 2 ∂unitMeasure ≤
      ((l : ℝ) + 1) ^ 2 * ∑ m ∈ Finset.Ico start (start + 2 ^ l), b m ^ 2 := by
  have hint_le := integral_mono (integrable_dyadicBlockMax_sq_at ψ b l start)
    (integrable_dyadicBlockMax_dom ψ b l start) (fun x ↦ dyadicBlockMax_sq_le _ l start)
  rw [integral_const_mul] at hint_le
  have hint_block : ∀ s t : ℕ, Integrable
      (fun x ↦ (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s),
        b m * (ψ m : ℝ → ℝ) x) ^ 2) unitMeasure := fun _ t ↦
    integrable_Ico_system_sq ψ b (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ t)) _)
  have hsum_int : ∫ x, ∑ s ∈ Finset.range (l + 1), ∑ t ∈ Finset.range (2 ^ (l - s)),
      (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s),
        b m * (ψ m : ℝ → ℝ) x) ^ 2 ∂unitMeasure =
      ((l : ℝ) + 1) * ∑ m ∈ Finset.Ico start (start + 2 ^ l), b m ^ 2 := by
    rw [integral_finset_sum_unit _ fun s _ ↦ integrable_finset_sum_unit _ fun t _ ↦ hint_block s t]
    have hinner : ∀ s ∈ Finset.range (l + 1),
        (∫ x, ∑ t ∈ Finset.range (2 ^ (l - s)),
          (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s),
            b m * (ψ m : ℝ → ℝ) x) ^ 2 ∂unitMeasure) =
        ∑ m ∈ Finset.Ico start (start + 2 ^ l), b m ^ 2 := fun s hs ↦ by
      rw [integral_finset_sum_unit _ fun t _ ↦ hint_block s t]
      have heach : ∀ t ∈ Finset.range (2 ^ (l - s)),
          (∫ x, (∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s),
            b m * (ψ m : ℝ → ℝ) x) ^ 2 ∂unitMeasure) =
          ∑ m ∈ Finset.Ico (start + t * 2 ^ s) (start + (t + 1) * 2 ^ s), b m ^ 2 := fun t _ ↦ by
        simp_rw [unitMeasure_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        exact integral_Ico_system_sq hψ b _ _
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ t)) _)
      rw [Finset.sum_congr rfl heach]; exact sum_dyadic_subblocks (fun m ↦ b m ^ 2) start l s
        (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  rw [hsum_int] at hint_le; linarith

private lemma sq_integral_le_integral_sq_unit {f : ℝ → ℝ} (hf : Integrable f unitMeasure)
    (hf2 : Integrable (fun x ↦ f x ^ 2) unitMeasure) :
    (∫ x, f x ∂unitMeasure) ^ 2 ≤ ∫ x, f x ^ 2 ∂unitMeasure := by
  have : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hunit : unitMeasure.real Set.univ = 1 := by
    simp [Measure.real, unitMeasure_eq_Ioc, Real.volume_Ioc]
  let c : ℝ := ∫ x, f x ∂unitMeasure
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂unitMeasure := integral_nonneg fun _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∫ x, ((f x ^ 2 - (2 * c) * f x) + c ^ 2) ∂unitMeasure :=
    hnn.trans_eq (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring))
  have hlin : ∫ x, ((f x ^ 2 - (2 * c) * f x) + c ^ 2) ∂unitMeasure =
      (∫ x, f x ^ 2 ∂unitMeasure) - (2 * c) * (∫ x, f x ∂unitMeasure) + c ^ 2 := by
    rw [integral_add (f := fun x ↦ f x ^ 2 - (2 * c) * f x) (g := fun _ ↦ c ^ 2)
      (hf2.sub (hf.const_mul (2 * c))) (integrable_const _),
      integral_sub (f := fun x ↦ f x ^ 2) (g := fun x ↦ (2 * c) * f x) hf2 (hf.const_mul (2 * c)),
      integral_const_mul, integral_const, smul_eq_mul, hunit, one_mul]
  rw [hlin] at hnn2; dsimp [c] at hnn2; linarith

private lemma tendsto_zero_of_summable_sq {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hg : Summable (fun k ↦ (g k) ^ 2)) : Filter.Tendsto g Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hg.tendsto_atTop_zero (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk1 := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nn k)]; nlinarith [hg_nn k]

private lemma k_add_one_le_log {k m : ℕ} (hm : 2 ^ k ≤ m) :
    (k : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log ((m : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ m + 2))
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.cast_zero, zero_add]
    exact (by field_simp; linarith : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log 2).trans
      (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
  · have hlog_pow : (k : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) + 2) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 2 ^ k ≤ m + 2))
    calc (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
      _ = (2 / Real.log 2) * ((k : ℝ) * Real.log 2) := by field_simp
      _ ≤ (2 / Real.log 2) * Real.log ((m : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hlog_pow (by positivity)

private lemma summable_sum_Ico_two_pow {f : ℕ → ℝ} (hf_nn : ∀ m, 0 ≤ f m) (hf : Summable f) :
    Summable (fun j : ℕ ↦ ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f m) := by
  refine summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hf_nn _)
    (c := ∑' m, f m) fun J ↦ ?_
  have hcollapse : ∑ j ∈ Finset.range J, ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f m =
      ∑ m ∈ Finset.Ico 1 (2 ^ J), f m := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih,
        ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ J) (2 ^ (J + 1))),
        Finset.Ico_union_Ico_eq_Ico Nat.one_le_two_pow
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ J))]
  rw [hcollapse]; exact hf.sum_le_tsum (Finset.Ico 1 (2 ^ J)) fun _ _ ↦ hf_nn _

private lemma ae_summable_of_summable_integral {g : ℕ → ℝ → ℝ}
    (hg_int : ∀ k, Integrable (g k) unitMeasure) (hg_nonneg : ∀ k x, 0 ≤ g k x)
    (hsum : Summable (fun k ↦ ∫ x, g k x ∂unitMeasure)) :
    ∀ᵐ x ∂unitMeasure, Summable (fun k ↦ g k x) := by
  have hlint : ∫⁻ x, ∑' k, ENNReal.ofReal (g k x) ∂unitMeasure ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (hg_int k).aemeasurable.ennreal_ofReal]
    have heq : ∀ k, ∫⁻ x, ENNReal.ofReal (g k x) ∂unitMeasure =
        ENNReal.ofReal (∫ x, g k x ∂unitMeasure) := fun k ↦
      (ofReal_integral_eq_lintegral_ofReal
        (hg_int k) (Filter.Eventually.of_forall (hg_nonneg k))).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hg_nonneg k)) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top'
    (AEMeasurable.tsum fun k ↦ (hg_int k).aemeasurable.ennreal_ofReal) hlint] with x hx
  refine summable_of_sum_range_le (hg_nonneg · x)
    (c := (∑' k, ENNReal.ofReal (g k x)).toReal) fun N ↦ ?_
  have hfin : ∑ k ∈ Finset.range N, ENNReal.ofReal (g k x) ≤ ∑' k, ENNReal.ofReal (g k x) :=
    sum_le_tsum (Finset.range N)
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hg_nonneg k x] at hfin
  exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp hfin

/-- **Rademacher–Menchov Theorem**: If `(ψ_n)` is an orthonormal system in `L²([0, 1])` and
`∑ b_n² (log(n + 2))² < ∞`, then `∑ b_n ψ_n(x)` converges for almost every `x ∈ [0, 1]`. -/
theorem rademacher_menshov_ae_convergent {ψ : ℕ → L2Unit} (hψ : Orthonormal ℝ ψ)
    {b : ℕ → ℝ} (hb : Summable (fun n ↦ b n ^ 2 * (Real.log (n + 2)) ^ 2)) :
    ∀ᵐ x ∂unitMeasure, ∃ s : ℝ,
      Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b k * (ψ k : ℝ → ℝ) x)
        Filter.atTop (nhds s) := by
  let Clog : ℝ := (2 / Real.log 2) ^ 2; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let B : ℕ → ℝ := fun j ↦ ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b m ^ 2
  have hB_nn : ∀ j, 0 ≤ B j := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_weighted : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * B j) := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (sq_nonneg _) (hB_nn j)) (fun j ↦ ?_)
      ((summable_sum_Ico_two_pow (fun _ ↦ by positivity) hb).mul_left Clog)
    simp only [B, Clog, Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    have hkl_sq : ((j : ℝ) + 1) ^ 2 ≤ (2 / Real.log 2) ^ 2 * (Real.log ((m : ℝ) + 2)) ^ 2 :=
      (sq_le_of_nonneg_le (by positivity)
        (k_add_one_le_log (Finset.mem_Ico.mp hm).1)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hkl_sq (sq_nonneg _)).trans_eq (by ring)
  have hB_sum : Summable B := Summable.of_nonneg_of_le hB_nn (fun j ↦ by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact le_mul_of_one_le_left (hB_nn j) (by nlinarith)) hB_weighted
  let T : ℕ → L2Unit := fun k ↦ partialSystemSumLp ψ b (2 ^ k)
  have hT_diff : ∀ {k l : ℕ}, k ≤ l → ‖T l - T k‖ ^ 2 = ∑ j ∈ Finset.Ico k l, B j := by
    intro k l hkl; have hpow_le : 2 ^ k ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) hkl
    have hsub_eq : T l - T k = ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ l), b m • ψ m := by
      refine sub_eq_of_eq_add ?_; dsimp [T]
      rw [partialSystemSumLp_def, partialSystemSumLp_def, add_comm]
      exact (Finset.sum_range_add_sum_Ico (fun m ↦ b m • ψ m) hpow_le).symm
    let b' : ℕ → ℝ := fun m ↦ if 2 ^ k ≤ m then b m else 0
    have heq' : T l - T k = partialSystemSumLp ψ b' (2 ^ l) := by
      rw [hsub_eq, partialSystemSumLp_def, ← sum_range_ite_ge (fun m ↦ b m • ψ m) hpow_le]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [b']; split_ifs <;> simp
    have hsum_b : ∑ m ∈ Finset.range (2 ^ l), b' m ^ 2 =
        ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ l), b m ^ 2 := by
      rw [← sum_range_ite_ge (fun m ↦ b m ^ 2) hpow_le]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp [b']; split_ifs <;> ring
    rw [heq', norm_partialSystemSumLp_sq hψ b' (2 ^ l), hsum_b]; clear hpow_le hsub_eq heq' hsum_b
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hkl ih =>
      rw [Finset.sum_Ico_succ_top hkl, ← ih,
        ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive (2 ^ k) (2 ^ l) (2 ^ (l + 1))),
        Finset.Ico_union_Ico_eq_Ico (Nat.pow_le_pow_right (by omega) hkl)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ l))]
  have hT_cauchy : CauchySeq T := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hB_sum.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩; wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, ← norm_neg, neg_sub]; have h1 := hK n (by omega) m (by omega)
    rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ hB_nn _), ← hT_diff hmn] at h1
    nlinarith [norm_nonneg (T n - T m)]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  have hFT_sq : ∀ k : ℕ, ‖F - T k‖ ^ 2 ≤ ∑' d, B (k + d) := fun k ↦ by
    have htend1 : Filter.Tendsto (fun d ↦ ‖T (k + d) - T k‖ ^ 2)
        Filter.atTop (nhds (‖F - T k‖ ^ 2)) := by
      simpa only [Function.comp_apply, Nat.add_comm] using
        ((hF.comp (tendsto_add_atTop_nat k)).sub_const (T k)).norm.pow 2
    have htend2 : Filter.Tendsto (fun d ↦ ∑ j ∈ Finset.Ico k (k + d), B j)
        Filter.atTop (nhds (∑' d, B (k + d))) := by
      simp_rw [sum_Ico_add B k]
      exact (hB_sum.comp_injective (add_right_injective k)).hasSum.tendsto_sum_nat
    simp_rw [fun d ↦ hT_diff (Nat.le_add_right k d)] at htend1
    exact le_of_eq (tendsto_nhds_unique htend1 htend2)
  have hFT_summable : Summable (fun k ↦ ‖F - T k‖ ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * B j)
      fun K ↦ ?_
    have hdiag : ∀ M : ℕ, ∑ k ∈ Finset.range K, ∑ d ∈ Finset.range M, B (k + d) ≤
        ∑ j ∈ Finset.range (K + M), ((j : ℝ) + 1) ^ 2 * B j := fun M ↦ by
      have hterm : ∀ k ∈ Finset.range K, ∑ d ∈ Finset.range M, B (k + d) =
          ∑ j ∈ Finset.range (K + M), if k ≤ j ∧ j < k + M then B j else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [← sum_Ico_add B k M, ← Finset.sum_filter]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      calc ∑ k ∈ Finset.range K, ∑ d ∈ Finset.range M, B (k + d)
          = ∑ j ∈ Finset.range (K + M),
              (∑ k ∈ Finset.range K, if k ≤ j ∧ j < k + M then (1 : ℝ) else 0) * B j := by
              rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
        _ ≤ ∑ j ∈ Finset.range (K + M), ((j : ℝ) + 1) ^ 2 * B j := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hB_nn j)
          have hsub : ∑ k ∈ Finset.range K, (if k ≤ j ∧ j < k + M then (1 : ℝ) else 0) ≤
              ∑ k ∈ Finset.range K, if k < j + 1 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun k _ ↦ by split_ifs <;> linarith
          have hcard : (∑ k ∈ Finset.range K, if k < j + 1 then (1 : ℝ) else 0) ≤ (j : ℝ) + 1 := by
            rw [← Finset.sum_filter]
            have hle : ((Finset.range K).filter (· < j + 1)).card ≤ j + 1 :=
              (Finset.card_le_card fun k hk ↦
                Finset.mem_range.mpr (Finset.mem_filter.mp hk).2).trans
                (Finset.card_range (j + 1)).le
            simpa using (Nat.cast_le (α := ℝ).mpr hle)
          have h1j : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
          nlinarith
    have htend_M : ∀ K₀ : ℕ, Filter.Tendsto
        (fun M ↦ ∑ k ∈ Finset.range K₀, ∑ d ∈ Finset.range M, B (k + d))
        Filter.atTop (nhds (∑ k ∈ Finset.range K₀, ∑' d, B (k + d))) := fun K₀ ↦ by
      induction K₀ with
      | zero => simp
      | succ K₀ ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((hB_sum.comp_injective (add_right_injective K₀)).hasSum.tendsto_sum_nat)
    exact (Finset.sum_le_sum fun k _ ↦ hFT_sq k).trans
      (le_of_tendsto (htend_M K) (Filter.Eventually.of_forall fun M ↦ (hdiag M).trans
        (hB_weighted.sum_le_tsum (Finset.range (K + M)) fun _ _ ↦
          mul_nonneg (sq_nonneg _) (hB_nn _))))
  let S : ℕ → ℝ → ℝ := fun N x ↦ ∑ m ∈ Finset.range N, b m * (ψ m : ℝ → ℝ) x
  let δ : ℕ → ℝ → ℝ := fun k x ↦ dyadicBlockMax (fun m ↦ b m * (ψ m : ℝ → ℝ) x) k (2 ^ k)
  have hae_FT : ∀ᵐ x ∂unitMeasure, Summable (fun k ↦ ((F : ℝ → ℝ) x - S (2 ^ k) x) ^ 2) := by
    have hae_sq : ∀ k, (fun x ↦ ((F : ℝ → ℝ) x - S (2 ^ k) x) ^ 2) =ᵐ[unitMeasure]
        (fun x ↦ ((F - T k : L2Unit) : ℝ → ℝ) x ^ 2) := fun k ↦ by
      filter_upwards [partialSystemSumLp_ae_eq ψ b (2 ^ k), MeasureTheory.Lp.coeFn_sub F (T k)]
        with x hx1 hx2; rw [hx2, Pi.sub_apply, hx1]; dsimp [S]; rw [partialSystemSum_def]
    refine ae_summable_of_summable_integral
      (fun k ↦ ((Lp.memLp (F - T k)).integrable_sq).congr (hae_sq k).symm)
      (fun _ _ ↦ sq_nonneg _) ?_
    have hint_eq : ∀ k,
        ∫ x, ((F : ℝ → ℝ) x - S (2 ^ k) x) ^ 2 ∂unitMeasure = ‖F - T k‖ ^ 2 := fun k ↦ by
      rw [MeasureTheory.integral_congr_ae (hae_sq k), ← real_inner_self_eq_norm_sq,
        MeasureTheory.L2.inner_def]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])
    simp_rw [hint_eq]; exact hFT_summable
  have hae_δ : ∀ᵐ x ∂unitMeasure, Summable (fun k ↦ (δ k x) ^ 2) :=
    ae_summable_of_summable_integral (fun k ↦ integrable_dyadicBlockMax_sq_at ψ b k (2 ^ k))
      (fun _ _ ↦ sq_nonneg _) (Summable.of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ by
          have h := integral_dyadicBlockMax_sq_le hψ b (2 ^ k) k
          rw [← two_mul, mul_comm 2 (2 ^ k), ← pow_succ] at h; exact h) hB_weighted)
  filter_upwards [hae_FT, hae_δ] with x hx1 hx2
  refine ⟨(F : ℝ → ℝ) x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have htend_dyadic : Filter.Tendsto (fun k ↦ S (2 ^ k) x) Filter.atTop (nhds ((F : ℝ → ℝ) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [Real.norm_eq_abs, abs_sub_comm] using
      tendsto_zero_of_summable_sq (fun _ ↦ abs_nonneg _) (by simpa [sq_abs] using hx1)
  have htend_δ : Filter.Tendsto (fun k ↦ δ k x) Filter.atTop (nhds 0) :=
    tendsto_zero_of_summable_sq (fun _ ↦ dyadicBlockMax_nonneg _ _ _) hx2
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htend_dyadic (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp htend_δ (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp
    (tendsto_atTop_atTop.mpr fun K ↦ ⟨2 ^ K, fun N hN ↦ Nat.le_log_of_pow_le one_lt_two hN⟩)
    (max K₁ K₂)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN; let k := Nat.log 2 N
  have hk_ge : max K₁ K₂ ≤ k := hN₀ N ((le_max_left _ _).trans hN)
  have hpow1 : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpow2 : N ≤ 2 ^ k + 2 ^ k := by
    have hlt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two N; rw [pow_succ] at hlt; omega
  have hosc : |S N x - S (2 ^ k) x| ≤ δ k x := by
    have hsub : S N x - S (2 ^ k) x = ∑ m ∈ Finset.Ico (2 ^ k) N, b m * (ψ m : ℝ → ℝ) x := by
      refine sub_eq_of_eq_add ?_; dsimp [S]; rw [add_comm]
      exact (Finset.sum_range_add_sum_Ico (fun m ↦ b m * (ψ m : ℝ → ℝ) x) hpow1).symm
    rw [hsub]; exact abs_sum_Ico_le_dyadicBlockMax _ k (2 ^ k) N hpow1 hpow2
  have hd1 := hK₁ k ((le_max_left _ _).trans hk_ge)
  have hd2 := hK₂ k ((le_max_right _ _).trans hk_ge)
  rw [Real.dist_eq] at hd1 hd2 ⊢; rw [sub_zero, abs_of_nonneg (dyadicBlockMax_nonneg _ _ _)] at hd2
  linarith [abs_sub_le (S N x) (S (2 ^ k) x) ((F : ℝ → ℝ) x)]

private lemma exists_dyadic_level {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) < y ∧ y ≤ (1 / 2 : ℝ) ^ j := by
  have hy_inv : 1 ≤ y⁻¹ := one_le_inv₀ hy0 |>.mpr hy1; let j := Nat.log 2 (Nat.floor y⁻¹)
  refine ⟨j, ?_, ?_⟩
  · have hlt_succ : Nat.floor y⁻¹ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have hy_inv_lt : y⁻¹ < (2 : ℝ) ^ (j + 1) := by
      have h1 : y⁻¹ < (Nat.floor y⁻¹ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((Nat.floor y⁻¹ + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hlt_succ
      push_cast at h2; linarith
    rw [one_div, inv_pow, inv_lt_comm₀ (by positivity) hy0]; exact hy_inv_lt
  · have hle_self : 2 ^ j ≤ Nat.floor y⁻¹ := Nat.pow_log_le_self 2 (by
      have : 1 ≤ Nat.floor y⁻¹ := Nat.le_floor (by simpa using hy_inv : ((1 : ℕ) : ℝ) ≤ y⁻¹); omega)
    have hpow_le : (2 : ℝ) ^ j ≤ y⁻¹ :=
      (by exact_mod_cast hle_self : (2 : ℝ) ^ j ≤ (Nat.floor y⁻¹ : ℝ)).trans
        (Nat.floor_le (by positivity))
    rw [one_div, inv_pow]
    have hinv := (inv_le_inv₀ (inv_pos.mpr hy0) (by positivity)).mpr hpow_le; rwa [inv_inv] at hinv

private lemma bounded_ae_convergent_of_rpow_summable {ψ : ℕ → L2Unit} (hψ : Orthonormal ℝ ψ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {c : ℕ → ℝ}
    (hc_le_one : ∀ k, |c k| ≤ 1) (hc_sum : Summable (fun k ↦ |c k| ^ (2 - ε))) :
    ∀ᵐ x ∂unitMeasure, ∃ s : ℝ,
      Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, c k * (ψ k : ℝ → ℝ) x)
        Filter.atTop (nhds s) := by
  have : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  let S_tot : ℝ := ∑' k, |c k| ^ (2 - ε)
  have hStot_nn : 0 ≤ S_tot := tsum_nonneg fun _ ↦ by positivity
  have hlev_fin : ∀ j : ℕ,
      {k : ℕ | (1 / 2 : ℝ) ^ (j + 1) < |c k| ∧ |c k| ≤ (1 / 2 : ℝ) ^ j}.Finite := fun j ↦ by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hc_sum.tendsto_atTop_zero
      (((1 / 2 : ℝ) ^ (j + 1)) ^ (2 - ε)) (by positivity)
    refine (Set.finite_lt_nat K).subset fun k hk ↦ ?_
    by_contra hlt; have hge : K ≤ k := not_lt.mp hlt
    have h1 := hK k hge; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 := Real.rpow_le_rpow (by positivity) hk.1.le (by linarith : 0 ≤ 2 - ε); linarith
  let E : ℕ → Finset ℕ := fun j ↦ (hlev_fin j).toFinset
  have hE_mem : ∀ j k, k ∈ E j ↔ (1 / 2 : ℝ) ^ (j + 1) < |c k| ∧ |c k| ≤ (1 / 2 : ℝ) ^ j :=
    fun j k ↦ by simp [E]
  have hE_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (E j₁) (E j₂)) := by
    intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro k hk1 hk2; rw [hE_mem] at hk1 hk2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) (by omega : j₁ + 1 ≤ j₂); linarith [hk1.1, hk2.2]
    · have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) (by omega : j₂ + 1 ≤ j₁); linarith [hk2.1, hk1.2]
  have hE_card : ∀ j : ℕ, ((E j).card : ℝ) ≤ (S_tot * 2 ^ (2 - ε)) * (2 ^ (2 - ε)) ^ j := fun j ↦ by
    have h1 : ((E j).card : ℝ) * ((1 / 2 : ℝ) ^ (j + 1)) ^ (2 - ε) ≤
        ∑ k ∈ E j, |c k| ^ (2 - ε) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun k hk ↦
        Real.rpow_le_rpow (by positivity) ((hE_mem j k).mp hk).1.le (by linarith)
    have hpow_eq : ((1 / 2 : ℝ) ^ (j + 1)) ^ (2 - ε) = ((2 ^ (2 - ε)) * (2 ^ (2 - ε)) ^ j)⁻¹ := by
      have h12 : (1 / 2 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1))⁻¹ := by rw [one_div, inv_pow]
      rw [h12, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (j + 1),
        ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        Real.rpow_add (by positivity), ← Real.rpow_natCast (2 ^ (2 - ε)) j,
        ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) (2 - ε), mul_comm]
    rw [hpow_eq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_right
      (hc_sum.sum_le_tsum (E j) fun _ _ ↦ by positivity) (by positivity))).trans_eq (by ring)
  let emb : ∀ j : ℕ, ℕ → ℕ := fun j m ↦
    if hm : m < (E j).card then (E j).orderEmbOfFin rfl ⟨m, hm⟩
    else Nat.nth (· ∉ E j) (m - (E j).card)
  have hemb_inj : ∀ j : ℕ, Function.Injective (emb j) := fun j m₁ m₂ heq ↦ by
    have hcomp_inf : Set.Infinite {k : ℕ | k ∉ E j} := (E j).finite_toSet.infinite_compl
    dsimp [emb] at heq; split_ifs at heq with h1 h2 h2
    · exact Fin.ext_iff.mp (((E j).orderEmbOfFin rfl).injective heq)
    · exact absurd (heq ▸ Finset.orderEmbOfFin_mem (E j) rfl ⟨m₁, h1⟩)
        (Nat.nth_mem_of_infinite hcomp_inf _)
    · exact absurd (heq.symm ▸ Finset.orderEmbOfFin_mem (E j) rfl ⟨m₂, h2⟩)
        (Nat.nth_mem_of_infinite hcomp_inf _)
    · have hsub := Nat.nth_injective hcomp_inf heq; omega
  have himg_range : ∀ j : ℕ, (Finset.range (E j).card).image (emb j) = E j := fun j ↦ by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk; have hm' := Finset.mem_range.mp hm
      simp only [emb, hm', ↓reduceDIte]; exact Finset.orderEmbOfFin_mem (E j) rfl ⟨m, hm'⟩
    · rw [Finset.card_image_of_injective _ (hemb_inj j), Finset.card_range]
  let b_j : ℕ → ℕ → ℝ := fun j m ↦ if m < (E j).card then c (emb j m) else 0
  let ψ_j : ℕ → ℕ → L2Unit := fun j m ↦ ψ (emb j m)
  let l : ℕ → ℕ := fun j ↦ Nat.clog 2 ((E j).card + 1)
  let M : ℕ → ℝ → ℝ := fun j x ↦ dyadicBlockMax (fun m ↦ b_j j m * (ψ_j j m : ℝ → ℝ) x) (l j) 0
  have hM_bound_block : ∀ (j N : ℕ) (x : ℝ),
      |∑ k ∈ (E j).filter (· < N), c k * (ψ k : ℝ → ℝ) x| ≤ M j x := fun j N x ↦ by
    let S_idx := (Finset.range (E j).card).filter (fun m ↦ emb j m < N)
    have hbij : (E j).filter (· < N) = S_idx.image (emb j) := by
      conv_lhs => rw [← himg_range j]
      ext k; simp only [Finset.mem_filter, Finset.mem_image, S_idx]
      exact ⟨fun ⟨⟨m, hm, hmk⟩, hkN⟩ ↦ ⟨m, ⟨hm, hmk ▸ hkN⟩, hmk⟩,
        fun ⟨m, ⟨hm, hmN⟩, hmk⟩ ↦ ⟨⟨m, hm, hmk⟩, hmk ▸ hmN⟩⟩
    have hseg : ∃ r ≤ (E j).card, S_idx = Finset.range r := by
      by_cases hemp : S_idx = ∅
      · exact ⟨0, Nat.zero_le _, by simp [hemp]⟩
      · have hne : S_idx.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        let r := S_idx.max' hne + 1
        refine ⟨r, Nat.succ_le_of_lt (Finset.mem_range.mp
          (Finset.mem_filter.mp (S_idx.max'_mem hne)).1), ?_⟩
        ext m; simp only [Finset.mem_range]
        refine ⟨fun hm ↦ Nat.lt_succ_of_le (Finset.le_max' S_idx m hm), fun hm ↦ ?_⟩
        have hmax := S_idx.max'_mem hne
        simp only [S_idx, Finset.mem_filter, Finset.mem_range] at hmax ⊢
        have hm1 : m < (E j).card := lt_of_le_of_lt (Nat.le_of_lt_succ hm) hmax.1
        refine ⟨hm1, ?_⟩; simp only [emb, hm1, hmax.1, ↓reduceDIte] at hmax ⊢
        exact lt_of_le_of_lt
          (((E j).orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hm))) hmax.2
    obtain ⟨r, hr_le, hr_eq⟩ := hseg
    rw [hbij, Finset.sum_image (hemb_inj j).injOn, hr_eq, ← Nat.Ico_zero_eq_range]
    have hsum_g : ∑ m ∈ Finset.Ico 0 r, c (emb j m) * (ψ (emb j m) : ℝ → ℝ) x =
        ∑ m ∈ Finset.Ico 0 r, b_j j m * (ψ_j j m : ℝ → ℝ) x :=
      Finset.sum_congr rfl fun m hm ↦ by
        simp [b_j, ψ_j, lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hr_le]
    rw [hsum_g]; exact abs_sum_Ico_le_dyadicBlockMax _ (l j) 0 r (Nat.zero_le _)
      (by rw [zero_add]; exact hr_le.trans ((Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)))
  have hM_int : ∀ j : ℕ, Integrable (M j) unitMeasure := fun j ↦ by
    have hsq := integrable_dyadicBlockMax_sq_at (ψ_j j) (b_j j) (l j) 0
    have habs_eq : (fun x ↦ Real.sqrt ((M j x) ^ 2)) = M j :=
      funext fun x ↦ Real.sqrt_sq (dyadicBlockMax_nonneg _ _ _)
    have hmeas : AEStronglyMeasurable (M j) unitMeasure := by
      rw [← habs_eq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq.aestronglyMeasurable
    refine (hsq.add (integrable_const (1 : ℝ))).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (dyadicBlockMax_nonneg _ _ _), Pi.add_apply]
    nlinarith [sq_nonneg (M j x - 1)]
  have hM_L1 : Summable (fun j : ℕ ↦ ∫ x, M j x ∂unitMeasure) := by
    let C_lj : ℝ := (2 / Real.log 2) * ((S_tot + 3) + 2 * Real.log 2) + 2
    let C_geom : ℝ := C_lj * Real.sqrt (S_tot * 2 ^ (2 - ε))
    let r_geom : ℝ := (1 / 2 : ℝ) ^ (ε / 2)
    have hr_lt : r_geom < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
    have hr_norm : ‖r_geom‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hr_lt
    have hgeom_sum : Summable (fun j : ℕ ↦ C_geom * (((j : ℝ) + 1) * r_geom ^ j)) := by
      have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).add
        (summable_geometric_of_lt_one (by positivity) hr_lt)
      refine (h1.mul_left C_geom).congr fun j ↦ ?_; simp only [pow_one]; ring
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ dyadicBlockMax_nonneg _ _ _)
      (fun j ↦ ?_) hgeom_sum
    have h1 := sq_integral_le_integral_sq_unit (hM_int j)
      (integrable_dyadicBlockMax_sq_at (ψ_j j) (b_j j) (l j) 0)
    have hsum_block : ∑ m ∈ Finset.Ico 0 (0 + 2 ^ l j), b_j j m ^ 2 ≤ ∑ k ∈ E j, c k ^ 2 :=
      le_of_eq (by
        rw [zero_add]
        have hle_pow : (E j).card ≤ 2 ^ l j := (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
        calc ∑ m ∈ Finset.Ico 0 (2 ^ l j), b_j j m ^ 2
            = ∑ m ∈ Finset.range (E j).card, c (emb j m) ^ 2 := by
                rw [Nat.Ico_zero_eq_range, ← Finset.sum_subset (Finset.range_mono hle_pow)
                  (fun m _ hm ↦ by simp [b_j, Finset.mem_range.not.mp hm])]
                exact Finset.sum_congr rfl fun m hm ↦ by simp [b_j, Finset.mem_range.mp hm]
          _ = ∑ k ∈ (Finset.range (E j).card).image (emb j), c k ^ 2 :=
                (Finset.sum_image (f := fun k ↦ c k ^ 2) (hemb_inj j).injOn).symm
          _ = ∑ k ∈ E j, c k ^ 2 := by rw [himg_range j])
    have hEj_sq : ∑ k ∈ E j, c k ^ 2 ≤ (S_tot * 2 ^ (2 - ε)) * (r_geom ^ j) ^ 2 := by
      have h1 : ∑ k ∈ E j, c k ^ 2 ≤ ((E j).card : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun k hk ↦
          (sq_abs (c k)).symm.trans_le (sq_le_of_nonneg_le (abs_nonneg _) ((hE_mem j k).mp hk).2)
      have hL : (1 / 2 : ℝ) ^ (j * 2) = (2 : ℝ) ^ (-(j * 2 : ℝ)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by positivity)]
        push_cast; rfl
      have hR : ((1 / 2 : ℝ) ^ (ε / 2)) ^ (j * 2) = (2 : ℝ) ^ (-(ε / 2 * (j * 2))) := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast _ (j * 2), ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      calc ∑ k ∈ E j, c k ^ 2
            ≤ ((S_tot * 2 ^ (2 - ε)) * (2 ^ (2 - ε)) ^ j) * ((1 / 2 : ℝ) ^ j) ^ 2 :=
              h1.trans (mul_le_mul_of_nonneg_right (hE_card j) (sq_nonneg _))
        _ = (S_tot * 2 ^ (2 - ε)) * (r_geom ^ j) ^ 2 := by
              rw [mul_assoc]; congr 1; dsimp [r_geom]
              rw [← pow_mul, ← pow_mul, hL, hR, ← Real.rpow_natCast (2 ^ (2 - ε)) j,
                ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
    have hlj_bound : (l j : ℝ) + 1 ≤ C_lj * ((j : ℝ) + 1) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlj_le : (l j : ℝ) ≤ (2 / Real.log 2) * Real.log ((E j).card + 3) + 1 := by
        by_cases hcard0 : (E j).card = 0
        · simp only [l, hcard0, zero_add, Nat.clog_one_right, Nat.cast_zero]; positivity
        · have hclog_le : l j ≤ Nat.log 2 ((E j).card + 1) + 1 := by
            dsimp [l]; by_cases hpow2 : ∃ r, (E j).card + 1 = 2 ^ r
            · rcases hpow2 with ⟨r, hr⟩
              rw [hr, Nat.clog_pow _ _ one_lt_two, Nat.log_pow one_lt_two]; omega
            · exact (Nat.clog_le_iff_le_pow one_lt_two).mpr
                (Nat.lt_pow_succ_log_self one_lt_two _).le
          have hlog_step : (Nat.log 2 ((E j).card + 1) : ℝ) + 1 ≤
              (2 / Real.log 2) * Real.log (((E j).card + 1 : ℕ) + 2) :=
            k_add_one_le_log (Nat.pow_log_le_self 2 (by omega))
          have hcast : (((E j).card + 1 : ℕ) : ℝ) + 2 = ((E j).card : ℝ) + 3 := by push_cast; ring
          rw [hcast] at hlog_step
          have h1 : (l j : ℝ) ≤ (Nat.log 2 ((E j).card + 1) : ℝ) + 1 := by exact_mod_cast hclog_le
          linarith
      have hlog_card : Real.log (((E j).card : ℝ) + 3) ≤
          Real.log ((S_tot + 3) * (4 : ℝ) ^ (j + 1)) := by
        refine Real.log_le_log (by positivity) ?_
        have h2pow : (2 : ℝ) ^ (2 - ε) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 - ε ≤ 2)).trans
            (by norm_num)
        have hpow_j : (2 ^ (2 - ε)) ^ j ≤ (4 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) h2pow j
        have h4j : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hfac1 : S_tot * 2 ^ (2 - ε) ≤ S_tot * 4 := mul_le_mul_of_nonneg_left h2pow hStot_nn
        have hprod : (S_tot * 2 ^ (2 - ε)) * (2 ^ (2 - ε)) ^ j ≤ (S_tot * 4) * (4 : ℝ) ^ j :=
          mul_le_mul hfac1 hpow_j (by positivity) (by positivity)
        have hstep1 : ((E j).card : ℝ) + 3 ≤ (S_tot * 4) * (4 : ℝ) ^ j + 12 * (4 : ℝ) ^ j :=
          add_le_add ((hE_card j).trans hprod) (by linarith)
        exact hstep1.trans_eq (by rw [pow_succ]; ring)
      have hlog_prod : Real.log ((S_tot + 3) * (4 : ℝ) ^ (j + 1)) ≤
          ((S_tot + 3) + 2 * Real.log 2) * ((j : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        have hlogS : Real.log (S_tot + 3) ≤ (S_tot + 3) * ((j : ℝ) + 1) :=
          (Real.log_le_self (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
        push_cast; nlinarith
      have h1j : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      dsimp [C_lj]; have hlog_mono := mul_le_mul_of_nonneg_left (hlog_card.trans hlog_prod)
        (by positivity : 0 ≤ 2 / Real.log 2); linarith
    have hsq_M : ∫ x, (M j x) ^ 2 ∂unitMeasure ≤ (C_geom * (((j : ℝ) + 1) * r_geom ^ j)) ^ 2 := by
      calc ∫ x, (M j x) ^ 2 ∂unitMeasure ≤ ((l j : ℝ) + 1) ^ 2 * ∑ k ∈ E j, c k ^ 2 :=
          (integral_dyadicBlockMax_sq_le (hψ.comp (emb j) (hemb_inj j)) (b_j j) 0 (l j)).trans
            (mul_le_mul_of_nonneg_left hsum_block (by positivity))
        _ ≤ (C_lj * ((j : ℝ) + 1)) ^ 2 * ((S_tot * 2 ^ (2 - ε)) * (r_geom ^ j) ^ 2) :=
          mul_le_mul (sq_le_of_nonneg_le (by positivity) hlj_bound)
            hEj_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (C_geom * (((j : ℝ) + 1) * r_geom ^ j)) ^ 2 := by
          symm; dsimp [C_geom]
          rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hStot_nn (by positivity))]; ring
    have hM_nn : 0 ≤ ∫ x, M j x ∂unitMeasure := integral_nonneg fun _ ↦ dyadicBlockMax_nonneg _ _ _
    have hR_nn : 0 ≤ C_geom * (((j : ℝ) + 1) * r_geom ^ j) := by
      dsimp [C_geom, C_lj, r_geom]; positivity
    nlinarith [h1.trans hsq_M]
  filter_upwards [ae_summable_of_summable_integral hM_int
    (fun _ _ ↦ dyadicBlockMax_nonneg _ _ _) hM_L1] with x hxM
  let B_val : ℕ → ℝ := fun j ↦ ∑ k ∈ E j, c k * (ψ k : ℝ → ℝ) x
  have hB_le_M : ∀ j, |B_val j| ≤ M j x := fun j ↦ by
    have hfilt : (E j).filter (· < (E j).sup id + 1) = E j := Finset.filter_true_of_mem fun k hk ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    have hb := hM_bound_block j ((E j).sup id + 1) x; rwa [hfilt] at hb
  have hB_summable : Summable B_val :=
    Summable.of_norm_bounded hxM fun j ↦ by rw [Real.norm_eq_abs]; exact hB_le_M j
  have hpart_fin : ∀ (N J₀ : ℕ), ∃ J ≥ J₀, ∑ k ∈ Finset.range N, c k * (ψ k : ℝ → ℝ) x =
      ∑ j ∈ Finset.range J, ∑ k ∈ (E j).filter (· < N), c k * (ψ k : ℝ → ℝ) x := fun N J₀ ↦ by
    let supp := (Finset.range N).filter (fun k ↦ c k ≠ 0)
    have hlev_k : ∀ k ∈ supp, ∃ j, k ∈ E j := fun k hk ↦ by
      obtain ⟨j, hj⟩ := exists_dyadic_level (abs_pos.mpr (Finset.mem_filter.mp hk).2) (hc_le_one k)
      exact ⟨j, (hE_mem j k).mpr hj⟩
    choose j_of hj_of using hlev_k
    let J := max J₀ (supp.attach.sup (fun k ↦ j_of k.1 k.2) + 1)
    have hj_lt_J : ∀ (k : ℕ) (hk : k ∈ supp), j_of k hk < J := fun k hk ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup
        (f := fun p : {k // k ∈ supp} ↦ j_of p.1 p.2) (Finset.mem_attach supp ⟨k, hk⟩)))
        (le_max_right _ _)
    have hmem_supp : ∀ {j k}, k ∈ E j → k < N → k ∈ supp := fun {j k} hkE hkN ↦
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN,
        abs_pos.mp (lt_trans (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) ((hE_mem j k).mp hkE).1)⟩
    have hbi : (Finset.range J).biUnion (fun j ↦ (E j).filter (· < N)) = supp := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hkE, hkN⟩ ↦ hmem_supp hkE hkN, fun hk ↦
        ⟨j_of k hk, hj_lt_J k hk, hj_of k hk, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩⟩
    refine ⟨J, le_max_left _ _, ?_⟩
    rw [← Finset.sum_biUnion
      (fun j₁ _ j₂ _ hne ↦ Finset.disjoint_filter_filter (hE_disj hne)), hbi]
    rw [← Finset.sum_subset (f := fun k ↦ c k * (ψ k : ℝ → ℝ) x)
      (Finset.filter_subset (fun k ↦ c k ≠ 0) (Finset.range N)) fun k hkN hkNot ↦ by
        simp only [Finset.mem_filter, hkN, true_and, ne_eq, Decidable.not_not] at hkNot
        simp [hkNot]]
  refine ⟨∑' j, B_val j, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hxM.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
  have htail_M : ∑' j, M j x - ∑ j ∈ Finset.range J₀, M j x < ε / 2 := by
    have h1 := hJ₀ J₀ le_rfl; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hxM.sum_le_tsum (Finset.range J₀) fun _ _ ↦ dyadicBlockMax_nonneg _ _ _))] at h1; exact h1
  let N₀ := (Finset.range J₀).sup (fun j ↦ (E j).sup id + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨J, hJ₀J, hpart⟩ := hpart_fin N J₀
  rw [Real.dist_eq, hpart, ← Finset.sum_range_add_sum_Ico _ hJ₀J]
  have hhead : ∑ j ∈ Finset.range J₀, ∑ k ∈ (E j).filter (· < N), c k * (ψ k : ℝ → ℝ) x =
      ∑ j ∈ Finset.range J₀, B_val j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hfilt : (E j).filter (· < N) = E j := Finset.filter_true_of_mem fun k hk ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        ((Finset.le_sup (f := fun j ↦ (E j).sup id + 1) hj).trans hN)
    simp [B_val, hfilt]
  rw [hhead, ← hB_summable.sum_add_tsum_nat_add J₀, add_sub_add_left_eq_sub]
  have h1 : |∑ j ∈ Finset.Ico J₀ J, ∑ k ∈ (E j).filter (· < N), c k * (ψ k : ℝ → ℝ) x| ≤
      ∑' j, M j x - ∑ j ∈ Finset.range J₀, M j x :=
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hM_bound_block j N x)).trans
      ((Finset.sum_Ico_eq_sub _ hJ₀J).trans_le
        (sub_le_sub_right (hxM.sum_le_tsum _ fun _ _ ↦ dyadicBlockMax_nonneg _ _ _) _))
  have h2 : |∑' d, B_val (d + J₀)| ≤ ∑' j, M j x - ∑ j ∈ Finset.range J₀, M j x :=
    (norm_tsum_le_tsum_norm (((summable_nat_add_iff J₀).mpr hB_summable).norm)).trans
      (((((summable_nat_add_iff J₀).mpr hB_summable).norm).tsum_mono
        ((summable_nat_add_iff J₀).mpr hxM)
        fun d ↦ by rw [Real.norm_eq_abs]; exact hB_le_M (d + J₀)).trans_eq
        (eq_sub_of_add_eq' (hxM.sum_add_tsum_nat_add J₀)))
  calc |∑ j ∈ Finset.Ico J₀ J, ∑ k ∈ (E j).filter (· < N), c k * (ψ k : ℝ → ℝ) x -
        ∑' d, B_val (d + J₀)|
      ≤ |∑ j ∈ Finset.Ico J₀ J, ∑ k ∈ (E j).filter (· < N), c k * (ψ k : ℝ → ℝ) x| +
          |∑' d, B_val (d + J₀)| := abs_sub _ _
    _ ≤ (∑' j, M j x - ∑ j ∈ Finset.range J₀, M j x) +
          (∑' j, M j x - ∑ j ∈ Finset.range J₀, M j x) := add_le_add h1 h2
    _ < ε := by linarith

/-- **Menchov's Theorem** (`\label{theorem1.1}`): If `(φ_n)` is an orthonormal system in
`L²([0, 1])` and `∑ |a_n|^{2 - ε} < ∞` for `ε ∈ (0, 1)`, `∑ a_n φ_n(x)` converges
unconditionally almost everywhere on `[0, 1]`. -/
theorem menshov_rademacher_unconditional_ae {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ |a n| ^ (2 - ε))) (σ : ℕ ≃ ℕ) :
    ∀ᵐ x ∂unitMeasure, ∃ s : ℝ,
      Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k) * (φ (σ k) : ℝ → ℝ) x)
        Filter.atTop (nhds s) := by
  let c₀ : ℕ → ℝ := fun k ↦ a (σ k); let ψ : ℕ → L2Unit := fun k ↦ φ (σ k)
  have hψ : Orthonormal ℝ ψ := hφ.comp σ σ.injective
  have hc₀ : Summable (fun k ↦ |c₀ k| ^ (2 - ε)) := σ.summable_iff.mpr ha
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hc₀.tendsto_atTop_zero 1 zero_lt_one
  let c : ℕ → ℝ := fun k ↦ if K₀ ≤ k then c₀ k else 0
  have hc_le_one : ∀ k, |c k| ≤ 1 := fun k ↦ by
    dsimp [c]; split_ifs with hk
    · have h1 := hK₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at h1
      by_contra hgt; push Not at hgt
      have : 1 ≤ |c₀ k| ^ (2 - ε) := Real.one_le_rpow hgt.le (by linarith); linarith
    · simp
  have hc_sum : Summable (fun k ↦ |c k| ^ (2 - ε)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
      dsimp [c]; split_ifs
      · exact le_rfl
      · simp [Real.zero_rpow (by linarith : (2 - ε) ≠ 0), Real.rpow_nonneg (abs_nonneg _) _]) hc₀
  filter_upwards [bounded_ae_convergent_of_rpow_summable hψ hε0 hε1 hc_le_one hc_sum] with x ⟨s, hs⟩
  refine ⟨(∑ k ∈ Finset.range K₀, c₀ k * (ψ k : ℝ → ℝ) x) + s, ?_⟩
  refine (tendsto_const_nhds.add hs).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K₀] with N hN
  rw [← Finset.sum_range_add_sum_Ico (fun k ↦ c₀ k * (ψ k : ℝ → ℝ) x) hN]
  congr 1; rw [← sum_range_ite_ge (fun k ↦ c₀ k * (ψ k : ℝ → ℝ) x) hN]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; split_ifs <;> ring

/-! ### Theorem 3.1 and Corollary 3.3 -/

private lemma abs_coeffFunctional_lipOne_le {ψ : ℕ → L2Unit} (hψ : Orthonormal ℝ ψ)
    (w : ℕ → ℝ) (f : LipOneUnit) {n : ℕ} (hn : 1 ≤ n) :
    |coeffFunctional ψ w n (lipOneExtend f)| ≤
      ‖f‖ * meanAntiderivativeNorm ψ w n +
      ‖f‖ * ((1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (w k) ^ 2)) +
      ‖f‖ * |∑ k ∈ Finset.range n, onsCoeff ψ (fun _ ↦ (1 : ℝ)) k * w k| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg n)
  have hcont := (continuous_lipOneExtend f).continuousOn (s := Set.Icc (0 : ℝ) 1)
  have hP_int := intervalIntegrable_partialSystemSum ψ w n
  rw [coeffFunctional_eq_integral ψ w n hcont, abel_integral_identity
    (hP_int.continuousOn_mul (by rwa [Set.uIcc_of_le zero_le_one])) hP_int hn]
  set I₁ := ∑ i ∈ Finset.Icc 1 (n - 1),
    (lipOneExtend f ((i : ℝ) / n) - lipOneExtend f (((i + 1 : ℕ) : ℝ) / n)) *
      ∫ x in (0 : ℝ)..((i : ℝ) / n), partialSystemSum ψ w n x
  set I₂ := ∑ i ∈ Finset.Icc 1 n,
    ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n),
      (lipOneExtend f x - lipOneExtend f ((i : ℝ) / n)) * partialSystemSum ψ w n x
  set I₃ := lipOneExtend f 1 * ∫ x in (0 : ℝ)..1, partialSystemSum ψ w n x
  have hI1 : |I₁| ≤ ‖f‖ * meanAntiderivativeNorm ψ w n := by
    dsimp [I₁]; rw [meanAntiderivativeNorm_def, ← mul_assoc, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hlip : |lipOneExtend f ((i : ℝ) / n) - lipOneExtend f (((i + 1 : ℕ) : ℝ) / n)| ≤
        ‖f‖ * |(i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n| := by
      simpa [Real.dist_eq] using
        (lipschitzWith_lipOneExtend f).dist_le_mul ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)
    have hdiff : |(i : ℝ) / n - ((i + 1 : ℕ) : ℝ) / n| = 1 / (n : ℝ) := by
      push_cast; rw [show (i : ℝ) / n - ((i : ℝ) + 1) / n = -(1 / (n : ℝ)) by ring,
        abs_neg, abs_of_pos (one_div_pos.mpr hn_pos)]
    rwa [hdiff] at hlip
  have hI2 : |I₂| ≤ ‖f‖ * ((1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (w k) ^ 2)) := by
    have hstep : ∀ i ∈ Finset.Icc 1 n,
        |∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n),
          (lipOneExtend f x - lipOneExtend f ((i : ℝ) / n)) * partialSystemSum ψ w n x| ≤
        (‖f‖ * (1 / (n : ℝ))) *
          ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), |partialSystemSum ψ w n x| := by
      intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      have hle_pt : (((i - 1 : ℕ) : ℝ) / n) ≤ (i : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le i 1) hn_pos.le
      have hsub_uIcc : Set.uIcc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n) ⊆ Set.uIcc (0 : ℝ) 1 := by
        rw [Set.uIcc_of_le hle_pt, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc (by positivity) ((div_le_one hn_pos).mpr (by exact_mod_cast hin))
      refine (intervalIntegral.abs_integral_le_integral_abs hle_pt).trans
        ((intervalIntegral.integral_mono_on hle_pt
          (((hP_int.mono_set hsub_uIcc).continuousOn_mul
            ((continuous_lipOneExtend f).sub continuous_const).continuousOn).abs)
          ((hP_int.abs.mono_set hsub_uIcc).const_mul _) fun x hx ↦ ?_).trans_eq
          (intervalIntegral.integral_const_mul _ _))
      rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hlip : |lipOneExtend f x - lipOneExtend f ((i : ℝ) / n)| ≤
          ‖f‖ * |x - (i : ℝ) / n| := by
        simpa [Real.dist_eq] using (lipschitzWith_lipOneExtend f).dist_le_mul x ((i : ℝ) / n)
      have hdx : |x - (i : ℝ) / n| ≤ 1 / (n : ℝ) := by
        rw [abs_sub_le_iff]
        have hcast : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
        refine ⟨by linarith [hx.2], ?_⟩
        have : (i : ℝ) / n - ((i - 1 : ℕ) : ℝ) / n = 1 / (n : ℝ) := by rw [← hcast]; ring
        linarith [hx.1]
      exact hlip.trans (mul_le_mul_of_nonneg_left hdx (norm_nonneg f))
    have hsum_adj : ∑ i ∈ Finset.Icc 1 n,
        ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n), |partialSystemSum ψ w n x| =
        ∫ x in (0 : ℝ)..1, |partialSystemSum ψ w n x| := by
      have hbi : Finset.Icc 1 n = Finset.image (fun j ↦ j + 1) (Finset.range n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ by subst hk; omega⟩
      rw [hbi, Finset.sum_image fun _ _ _ _ h ↦ by omega]
      conv_rhs => rw [← show ((0 : ℕ) : ℝ) / (n : ℝ) = 0 by simp, ← div_self hn_pos.ne']
      refine intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦ ?_
      simp only [Nat.add_sub_cancel]; refine hP_int.abs.mono_set ?_
      have hle1 : ((j : ℝ) / n) ≤ ((j + 1 : ℕ) : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn_pos.le
      rw [Set.uIcc_of_le hle1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by positivity)
        ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj))
    calc |I₂| ≤ (‖f‖ * (1 / (n : ℝ))) * ∫ x in (0 : ℝ)..1, |partialSystemSum ψ w n x| := by
          dsimp [I₂]; rw [← hsum_adj, Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep)
      _ ≤ ‖f‖ * ((1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (w k) ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (integral_abs_partialSystemSum_le hψ w n) hinv_nn)
            (norm_nonneg f)
  have hI3 : |I₃| ≤ ‖f‖ * |∑ k ∈ Finset.range n, onsCoeff ψ (fun _ ↦ (1 : ℝ)) k * w k| := by
    have hint1 : ∫ x in (0 : ℝ)..1, (1 : ℝ) * partialSystemSum ψ w n x =
        ∑ k ∈ Finset.range n, onsCoeff ψ (fun _ ↦ (1 : ℝ)) k * w k := by
      rw [← coeffFunctional_def]; exact (coeffFunctional_eq_integral ψ w n continuousOn_const).symm
    simp only [one_mul] at hint1; dsimp [I₃]; rw [abs_mul, hint1]
    exact mul_le_mul_of_nonneg_right (abs_lipOneExtend_le_norm f 1) (abs_nonneg _)
  linarith [abs_add_le (I₁ + I₂) I₃, abs_add_le I₁ I₂]

private lemma finite_holder_bound_lpSeq {p q : ℝ} (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (u : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal p))
    (v : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal q)) (n : ℕ) :
    ∑ k ∈ Finset.range n, |u k| * |v k| ≤ ‖u‖ * ‖v‖ := by
  have hp_pos : 0 < p := hpq.pos; have hq_pos : 0 < q := hpq.symm.pos
  have hp0 : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp_pos.le]; exact hp_pos
  have hq0 : 0 < (ENNReal.ofReal q).toReal := by rw [ENNReal.toReal_ofReal hq_pos.le]; exact hq_pos
  calc ∑ k ∈ Finset.range n, |u k| * |v k| ≤
        (∑ k ∈ Finset.range n, |u k| ^ p) ^ (1 / p) *
          (∑ k ∈ Finset.range n, |v k| ^ q) ^ (1 / q) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range n) hpq
        (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    _ ≤ ‖u‖ * ‖v‖ := by
      refine mul_le_mul ?_ ?_
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (norm_nonneg u)
      · rw [lp.norm_eq_tsum_rpow hp0 u, ENNReal.toReal_ofReal hp_pos.le]
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          ((summable_rpow_norm_lpSeq hp_pos u).sum_le_tsum (Finset.range n)
            fun _ _ ↦ by positivity) (one_div_nonneg.mpr hp_pos.le)
      · rw [lp.norm_eq_tsum_rpow hq0 v, ENNReal.toReal_ofReal hq_pos.le]
        exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
          ((summable_rpow_norm_lpSeq hq_pos v).sum_le_tsum (Finset.range n)
            fun _ _ ↦ by positivity) (one_div_nonneg.mpr hq_pos.le)

/-- **Theorem 3.1** (`\label{theorem1}`, `\eqref{eq5}`): If `(C_n(1)) ∈ ℓ^{2-ε}` and
`M_n(a) = O_ε(1)` for all `a ∈ ℓ^{q(ε)}`, then `∑ |C_n(f)|^{2-ε} < ∞` for `f ∈ Lip₁([0, 1])`. -/
theorem theorem1 {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl : Memℓp (fun n ↦ onsCoeff φ (fun _ ↦ (1 : ℝ)) n) (ENNReal.ofReal (conjP ε)))
    (hM : ∀ a : lpSeq (conjQ ε), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm φ a n ≤ C) :
    ∀ f : LipOneUnit, Summable (fun n ↦ |onsCoeff φ (lipOneExtend f) n| ^ (2 - ε)) := by
  intro f; have hpq := holderConjugate_conjP_conjQ hε0 hε1
  have : Fact (1 ≤ ENNReal.ofReal (conjP ε)) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (conjQ ε)) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let lSeq : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjP ε)) := ⟨_, hl⟩
  have hmem : Memℓp (fun n ↦ onsCoeff φ (lipOneExtend f) n) (ENNReal.ofReal (conjP ε)) := by
    refine lp_of_bounded_lp_dual_partial_sums hpq _ fun a ↦ ?_
    let a' : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjQ ε)) := a; obtain ⟨C_M, hC_M⟩ := hM a
    refine ⟨max 0 (‖f‖ * C_M + ‖f‖ * ‖a'‖ + ‖f‖ * (‖lSeq‖ * ‖a'‖)), fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 := abs_coeffFunctional_lipOne_le hφ a' f hn; rw [coeffFunctional_def] at h1
      have hterm3 : ‖f‖ * |∑ k ∈ Finset.range n, onsCoeff φ (fun _ ↦ (1 : ℝ)) k * a' k| ≤
          ‖f‖ * (‖lSeq‖ * ‖a'‖) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (by simpa only [abs_mul] using finite_holder_bound_lpSeq hpq lSeq a' n)) (norm_nonneg f)
      exact (h1.trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hC_M n hn) (norm_nonneg f))
        (mul_le_mul_of_nonneg_left (l2_partial_bound_lpSeq hε0 hε1 a hn) (norm_nonneg f)))
        hterm3)).trans (le_max_right _ _)
  simpa only [conjP_def] using summable_rpow_norm_lpSeq hpq.pos ⟨_, hmem⟩

/-- **Corollary 3.3** (`\label{cor1}`): Under the hypotheses of Theorem 3.1, `∑ C_n(f) φ_n(x)`
converges unconditionally almost everywhere on `[0, 1]` for every `f ∈ Lip₁([0, 1])`. -/
theorem cor1 {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl : Memℓp (fun n ↦ onsCoeff φ (fun _ ↦ (1 : ℝ)) n) (ENNReal.ofReal (conjP ε)))
    (hM : ∀ a : lpSeq (conjQ ε), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → meanAntiderivativeNorm φ a n ≤ C)
    (f : LipOneUnit) (σ : ℕ ≃ ℕ) :
    ∀ᵐ x ∂unitMeasure, ∃ s : ℝ,
      Filter.Tendsto
        (fun N ↦ ∑ k ∈ Finset.range N, onsCoeff φ (lipOneExtend f) (σ k) * (φ (σ k) : ℝ → ℝ) x)
        Filter.atTop (nhds s) :=
  menshov_rademacher_unconditional_ae hφ hε0 hε1 (theorem1 hφ hε0 hε1 hl hM f) σ

/-! ### Theorems 3.4 and 3.5: Subsystem Extraction -/

private lemma memLp_indicator_unit (u v : ℝ) :
    MemLp ((Set.Ioc u v).indicator fun _ ↦ (1 : ℝ)) 2 unitMeasure :=
  have : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  memLp_indicator_const (s := Set.Ioc u v) (μ := unitMeasure) 2
    measurableSet_Ioc.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top unitMeasure _))

private noncomputable def indicatorL2Unit (u v : ℝ) : L2Unit := (memLp_indicator_unit u v).toLp _

private lemma unitMeasure_restrict_Ioc {u v : ℝ} (hu0 : 0 ≤ u) (hv1 : v ≤ 1) :
    unitMeasure.restrict (Set.Ioc u v) = volume.restrict (Set.Ioc u v) := by
  have hsub : Set.Ioc u v ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc u v :=
    Set.inter_eq_left.mpr fun x hx ↦ ⟨hu0.trans_lt hx.1, hx.2.trans hv1⟩
  rw [unitMeasure_eq_Ioc, MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, hsub]

private lemma inner_indicatorL2Unit_eq (g : L2Unit) {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    inner ℝ (indicatorL2Unit u v) g = ∫ x in u..v, (g : ℝ → ℝ) x := by
  rw [intervalIntegral.integral_of_le huv, MeasureTheory.L2.inner_def]
  have h1 : ∫ x, inner ℝ ((indicatorL2Unit u v : ℝ → ℝ) x) ((g : ℝ → ℝ) x) ∂unitMeasure =
      ∫ x, (Set.Ioc u v).indicator (fun _ ↦ (1 : ℝ)) x * (g : ℝ → ℝ) x ∂unitMeasure := by
    refine MeasureTheory.integral_congr_ae ?_; dsimp [indicatorL2Unit]
    filter_upwards [(memLp_indicator_unit u v).coeFn_toLp] with x hx; rw [hx]; simp [mul_comm]
  have h2 : ∫ x, (Set.Ioc u v).indicator (fun _ ↦ (1 : ℝ)) x * (g : ℝ → ℝ) x ∂unitMeasure =
      ∫ x in Set.Ioc u v, (g : ℝ → ℝ) x ∂unitMeasure := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1 with x; by_cases hx : x ∈ Set.Ioc u v <;> simp [hx]
  rw [h1, h2, unitMeasure_restrict_Ioc hu0 hv1]

private lemma norm_indicatorL2Unit_le {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    ‖indicatorL2Unit u v‖ ≤ Real.sqrt (v - u) := by
  have hsq : ‖indicatorL2Unit u v‖ ^ 2 = v - u := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have h1 : ∫ x, inner ℝ ((indicatorL2Unit u v : ℝ → ℝ) x)
        ((indicatorL2Unit u v : ℝ → ℝ) x) ∂unitMeasure =
        ∫ x, (Set.Ioc u v).indicator (fun _ ↦ (1 : ℝ)) x ∂unitMeasure := by
      refine MeasureTheory.integral_congr_ae ?_; dsimp [indicatorL2Unit]
      filter_upwards [(memLp_indicator_unit u v).coeFn_toLp] with x hx
      rw [hx]; simp [Set.indicator_apply]
    rw [h1, MeasureTheory.integral_indicator measurableSet_Ioc, unitMeasure_restrict_Ioc hu0 hv1]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma tendsto_uniform_antiderivative_zero {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, |∫ u in (0 : ℝ)..x, (φ n : ℝ → ℝ) u| ≤ η := by
  let m : ℕ := Nat.ceil ((2 / η) ^ 2) + 1; have hm_pos : (0 : ℝ) < m := by positivity
  have hm_sqrt : 1 / Real.sqrt (m : ℝ) ≤ η / 2 := by
    have hceil : (2 / η) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hle : 2 / η ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / η)]; exact Real.sqrt_le_sqrt hceil
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos), div_mul_eq_mul_div, one_le_div zero_lt_two]
    linarith [(div_le_iff₀ hη).mp hle]
  have hgrid_tend : ∀ j ∈ Finset.range (m + 1),
      ∃ N : ℕ, ∀ n ≥ N, |∫ u in (0 : ℝ)..((j : ℝ) / (m : ℝ)), (φ n : ℝ → ℝ) u| ≤ η / 2 := by
    intro j hj; have hjm : (j : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let w := indicatorL2Unit 0 ((j : ℝ) / (m : ℝ))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (hφ.inner_products_summable (x := w)).tendsto_atTop_zero
      ((η / 2) ^ 2) (sq_pos_of_pos (half_pos hη))
    refine ⟨N, fun n hn ↦ ?_⟩; have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs] at h1
    rw [← inner_indicatorL2Unit_eq (φ n) le_rfl (by positivity) hjm, real_inner_comm]
    change |inner ℝ (φ n) w| ≤ η / 2
    nlinarith [sq_abs (inner ℝ (φ n) w), abs_nonneg (inner ℝ (φ n) w)]
  have hall_grid : ∀ S : Finset ℕ,
      (∀ j ∈ S, ∃ N : ℕ, ∀ n ≥ N,
        |∫ u in (0 : ℝ)..((j : ℝ) / (m : ℝ)), (φ n : ℝ → ℝ) u| ≤ η / 2) →
      ∃ N : ℕ, ∀ j ∈ S, ∀ n ≥ N,
        |∫ u in (0 : ℝ)..((j : ℝ) / (m : ℝ)), (φ n : ℝ → ℝ) u| ≤ η / 2 := by
    intro S; induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert a S ha ih =>
      intro hS; obtain ⟨N₁, hN₁⟩ := hS a (Finset.mem_insert_self a S)
      obtain ⟨N₂, hN₂⟩ := ih fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)
      refine ⟨max N₁ N₂, fun j hj n hn ↦ ?_⟩; rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hN₁ n ((le_max_left _ _).trans hn)
      · exact hN₂ j hjS n ((le_max_right _ _).trans hn)
  obtain ⟨N, hN⟩ := hall_grid (Finset.range (m + 1)) hgrid_tend
  refine ⟨N, fun n hn x hx ↦ ?_⟩; let j : ℕ := Nat.floor (x * (m : ℝ))
  have hjm_le : (j : ℝ) ≤ x * (m : ℝ) := Nat.floor_le (mul_nonneg hx.1 hm_pos.le)
  have hjm_lt : x * (m : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_mem : j ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    have : j ≤ m := by exact_mod_cast hjm_le.trans (mul_le_of_le_one_left hm_pos.le hx.2)
    omega
  have hjx : (j : ℝ) / (m : ℝ) ≤ x := (div_le_iff₀ hm_pos).mpr hjm_le
  have hxj_diff : x - (j : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm_pos]; linarith
  have hsplit : ∫ u in (0 : ℝ)..x, (φ n : ℝ → ℝ) u =
      (∫ u in (0 : ℝ)..((j : ℝ) / (m : ℝ)), (φ n : ℝ → ℝ) u) +
      (∫ u in ((j : ℝ) / (m : ℝ))..x, (φ n : ℝ → ℝ) u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_of_L2Unit (φ n)).mono_set (by
        rw [Set.uIcc_of_le (by positivity), Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl (hjx.trans hx.2)))
      ((intervalIntegrable_of_L2Unit (φ n)).mono_set (by
        rw [Set.uIcc_of_le hjx, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc (by positivity) hx.2))).symm
  have htail : |∫ u in ((j : ℝ) / (m : ℝ))..x, (φ n : ℝ → ℝ) u| ≤ η / 2 := by
    calc |∫ u in ((j : ℝ) / (m : ℝ))..x, (φ n : ℝ → ℝ) u|
        ≤ Real.sqrt (x - (j : ℝ) / (m : ℝ)) * ‖φ n‖ := by
            rw [← inner_indicatorL2Unit_eq (φ n) (by positivity) hjx hx.2]
            exact (abs_real_inner_le_norm _ (φ n)).trans (mul_le_mul_of_nonneg_right
              (norm_indicatorL2Unit_le (by positivity) hjx hx.2) (norm_nonneg _))
      _ ≤ Real.sqrt (1 / (m : ℝ)) * 1 := by
            rw [hφ.1 n, mul_one]; exact (Real.sqrt_le_sqrt hxj_diff).trans_eq (mul_one _).symm
      _ = 1 / Real.sqrt (m : ℝ) := by rw [mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
      _ ≤ η / 2 := hm_sqrt
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add (hN j hj_mem n hn) htail)).trans_eq (add_halves η)

private lemma exists_subseq_antiderivative_bound {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n)
    {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧
      ∀ (k : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
        |∫ u in (0 : ℝ)..x, (φ (sub k) : ℝ → ℝ) u| ≤ 1 / (d k * ((k : ℝ) + 1) ^ 2) := by
  choose N_min hN_min using fun k : ℕ ↦ tendsto_uniform_antiderivative_zero hφ
    (one_div_pos.mpr (mul_pos (hd_pos k) (sq_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1))))
  let sub : ℕ → ℕ := Nat.rec (N_min 0) fun k prev ↦ max (prev + 1) (N_min (k + 1))
  refine ⟨sub, strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), fun k x hx ↦ ?_⟩
  have hge : N_min k ≤ sub k := by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  exact hN_min k (sub k) hge x hx

private noncomputable def invSqLp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjP ε)) :=
  let hp_pos : 0 < conjP ε := (holderConjugate_conjP_conjQ hε0 hε1).pos
  let w : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)
  have hw_sum : Summable (fun k : ℕ ↦ ‖w k‖ ^ (ENNReal.ofReal (conjP ε)).toReal) := by
    rw [ENNReal.toReal_ofReal hp_pos.le]
    have hgt1 : 1 < 2 * conjP ε := by have := one_lt_conjP hε1; linarith
    refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hgt1)).congr fun k ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [w]
    have hexp : (-2 : ℝ) * conjP ε = -(2 * conjP ε) := by ring
    rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), hexp, Real.rpow_neg (by positivity)]
    congr 2; push_cast; ring
  ⟨w, memℓp_gen hw_sum⟩

private lemma weighted_antiderivative_sum_le {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n)
    {ψ : ℕ → L2Unit}
    (hbound : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |∫ u in (0 : ℝ)..x, (ψ k : ℝ → ℝ) u| ≤ 1 / (d k * ((k : ℝ) + 1) ^ 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    [Fact (1 ≤ ENNReal.ofReal (conjP ε))]
    (a : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjQ ε))) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.range n, |∫ x in (0 : ℝ)..t, (ψ k : ℝ → ℝ) x| * (d k * |a k|) ≤
      ‖invSqLp hε0 hε1‖ * ‖a‖ := by
  have hpq := holderConjugate_conjP_conjQ hε0 hε1
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (finite_holder_bound_lpSeq hpq _ a n)
  change |∫ x in (0 : ℝ)..t, (ψ k : ℝ → ℝ) x| * (d k * |a k|) ≤
    |((k : ℝ) + 1) ^ (-2 : ℝ)| * |a k|
  rw [abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  calc |∫ x in (0 : ℝ)..t, (ψ k : ℝ → ℝ) x| * (d k * |a k|)
      ≤ (1 / (d k * ((k : ℝ) + 1) ^ 2)) * (d k * |a k|) :=
        mul_le_mul_of_nonneg_right (hbound k t ht) (mul_nonneg (hd_pos k).le (abs_nonneg _))
    _ = ((k : ℝ) + 1) ^ (-2 : ℝ) * |a k| := by
        have hdk : d k ≠ 0 := (hd_pos k).ne'; have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [Real.rpow_neg (by positivity)]; norm_num; field_simp

private lemma meanAntiderivativeNorm_subseq_le {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n)
    {ψ : ℕ → L2Unit}
    (hbound : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      |∫ u in (0 : ℝ)..x, (ψ k : ℝ → ℝ) u| ≤ 1 / (d k * ((k : ℝ) + 1) ^ 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (a : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjQ ε))) {n : ℕ} (hn : 1 ≤ n) :
    meanAntiderivativeNorm ψ (fun k ↦ d k * a k) n ≤ ‖invSqLp hε0 hε1‖ * ‖a‖ := by
  have hpq := holderConjugate_conjP_conjQ hε0 hε1
  have : Fact (1 ≤ ENNReal.ofReal (conjP ε)) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (conjQ ε)) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg n)
  rw [meanAntiderivativeNorm_def]
  have hterm : ∀ i ∈ Finset.Icc 1 (n - 1),
      |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum ψ (fun k ↦ d k * a k) n x| ≤
        ‖invSqLp hε0 hε1‖ * ‖a‖ := fun i hi ↦ by
    have hmem : (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr ((Finset.mem_Icc.mp hi).2.trans (Nat.sub_le n 1)))⟩
    have hint_k : ∀ k, IntervalIntegrable (fun x ↦ (d k * a k) * (ψ k : ℝ → ℝ) x)
        volume 0 ((i : ℝ) / (n : ℝ)) := fun k ↦
      ((intervalIntegrable_of_L2Unit (ψ k)).mono_set (by
        rw [Set.uIcc_of_le hmem.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc le_rfl hmem.2)).const_mul _
    have hpush : ∀ r : ℕ, IntervalIntegrable
        (fun y ↦ ∑ k ∈ Finset.range r, (d k * a k) * (ψ k : ℝ → ℝ) y)
        volume 0 ((i : ℝ) / (n : ℝ)) ∧
        ∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)),
          partialSystemSum ψ (fun k ↦ d k * a k) r x =
        ∑ k ∈ Finset.range r, (d k * a k) *
          ∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), (ψ k : ℝ → ℝ) x := fun r ↦ by
      simp_rw [partialSystemSum_def]; induction r with
      | zero => simp [intervalIntegrable_const]
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ⟨ih.1.add (hint_k m), by
          rw [intervalIntegral.integral_add ih.1 (hint_k m), ih.2,
            intervalIntegral.integral_const_mul]⟩
    rw [(hpush n).2]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have habs : ∀ k ∈ Finset.range n,
        |(d k * a k) * ∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), (ψ k : ℝ → ℝ) x| =
        |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), (ψ k : ℝ → ℝ) x| * (d k * |a k|) :=
      fun k _ ↦ by rw [abs_mul, abs_mul, abs_of_pos (hd_pos k)]; ring
    rw [Finset.sum_congr rfl habs]
    exact weighted_antiderivative_sum_le hd_pos hbound hε0 hε1 a n hmem
  calc (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1),
        |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum ψ (fun k ↦ d k * a k) n x|
      ≤ (1 / (n : ℝ)) * ∑ _ ∈ Finset.Icc 1 (n - 1), (‖invSqLp hε0 hε1‖ * ‖a‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hinv_nn
    _ ≤ 1 * (‖invSqLp hε0 hε1‖ * ‖a‖) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [one_div_mul_eq_div, div_le_one hn_pos]; exact_mod_cast (show n - 1 + 1 - 1 ≤ n by omega)
    _ = ‖invSqLp hε0 hε1‖ * ‖a‖ := one_mul _

/-- **Theorem 3.4** (`\label{theorem4}`, `\eqref{eq22}`): Every orthonormal system `(φ_n)`
contains a subsystem `(φ_{n_k})` with `M_n(d a) = O_ε(1)` for `ε ∈ (0, 1)`, `a ∈ ℓ^{q(ε)}`,
for every positive weight sequence `(d_n)`. -/
theorem theorem4 {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ a : lpSeq (conjQ ε),
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        meanAntiderivativeNorm (fun k ↦ φ (sub k)) (fun k ↦ d k * a k) n ≤ C := by
  obtain ⟨sub, hstrict, hbound⟩ := exists_subseq_antiderivative_bound hd_pos hφ
  refine ⟨sub, hstrict, fun ε hε a ↦ ?_⟩
  have hpq := holderConjugate_conjP_conjQ hε.1 hε.2
  have : Fact (1 ≤ ENNReal.ofReal (conjP ε)) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (conjQ ε)) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let a' : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjQ ε)) := a
  exact ⟨‖invSqLp hε.1 hε.2‖ * ‖a'‖,
    fun _ hn ↦ meanAntiderivativeNorm_subseq_le hd_pos hbound hε.1 hε.2 a' hn⟩

private lemma weighted_l2_partial_bound {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_mono : Monotone d)
    {C_d : ℝ} (hC_d_nn : 0 ≤ C_d) (hd_le_sqrt : ∀ n : ℕ, d n ≤ C_d * Real.sqrt ((n : ℝ) + 1))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (a : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjQ ε))) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (d k * a k) ^ 2) ≤ C_d * ‖a‖ := by
  have hpq := holderConjugate_conjP_conjQ hε0 hε1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg n)
  have hq0 : 0 < (ENNReal.ofReal (conjQ ε)).toReal := by
    rw [ENNReal.toReal_ofReal hpq.symm.pos.le]; exact hpq.symm.pos
  have hsqrt_le : Real.sqrt (∑ k ∈ Finset.range n, (d k * a k) ^ 2) ≤
      (C_d * Real.sqrt (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) := by
    have hd_unif : ∀ k ∈ Finset.range n, (d k * a k) ^ 2 ≤ (C_d ^ 2 * (n : ℝ)) * (a k) ^ 2 := by
      intro k hk
      have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      have hdk_le : d k ≤ C_d * Real.sqrt (n : ℝ) :=
        (hd_mono (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))).trans
          ((hd_le_sqrt (n - 1)).trans (by rw [hcast]))
      have hdk_sq : (d k) ^ 2 ≤ C_d ^ 2 * (n : ℝ) :=
        (sq_le_of_nonneg_le (hd_pos k).le hdk_le).trans_eq (by rw [mul_pow, Real.sq_sqrt hn_pos.le])
      calc (d k * a k) ^ 2 = (d k) ^ 2 * (a k) ^ 2 := by ring
        _ ≤ (C_d ^ 2 * (n : ℝ)) * (a k) ^ 2 := mul_le_mul_of_nonneg_right hdk_sq (sq_nonneg _)
    calc Real.sqrt (∑ k ∈ Finset.range n, (d k * a k) ^ 2)
        ≤ Real.sqrt ((C_d ^ 2 * (n : ℝ)) * ∑ k ∈ Finset.range n, (a k) ^ 2) := by
          rw [Finset.mul_sum]; exact Real.sqrt_le_sqrt (Finset.sum_le_sum hd_unif)
      _ = (C_d * Real.sqrt (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC_d_nn]
  have hexp : (1 / 2 : ℝ) + (-(1 / 2 : ℝ) - 1 / conjQ ε) = -1 / conjQ ε := by ring
  calc (1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (d k * a k) ^ 2)
      ≤ (C_d * Real.sqrt (n : ℝ)) *
          ((1 / (n : ℝ)) * Real.sqrt (∑ k ∈ Finset.range n, (a k) ^ 2)) := by
        linarith [mul_le_mul_of_nonneg_left hsqrt_le hinv_nn]
    _ ≤ (C_d * Real.sqrt (n : ℝ)) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ) - 1 / conjQ ε) *
            (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε)) :=
        mul_le_mul_of_nonneg_left (l2_partial_bound hε0 hε1 a hn) (by positivity)
    _ = C_d * ((n : ℝ) ^ (-1 / conjQ ε) *
          (∑ k ∈ Finset.range n, |a k| ^ conjQ ε) ^ (1 / conjQ ε)) := by
        rw [Real.sqrt_eq_rpow, ← mul_assoc, mul_assoc C_d, ← Real.rpow_add hn_pos, hexp, mul_assoc]
    _ ≤ C_d * (1 * ‖a‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) zero_le_one) hC_d_nn
        · refine Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) ?_
          rw [neg_div]; exact neg_nonpos.mpr (one_div_nonneg.mpr hpq.symm.pos.le)
        · rw [lp.norm_eq_tsum_rpow hq0 a, ENNReal.toReal_ofReal hpq.symm.pos.le]
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            ((summable_rpow_norm_lpSeq hpq.symm.pos a).sum_le_tsum (Finset.range n)
              fun _ _ ↦ by positivity) (one_div_nonneg.mpr hpq.symm.pos.le)
    _ = C_d * ‖a‖ := by rw [one_mul]

/-- **Theorem 3.5** (`\label{theorem5}`): If `(d_n)` is positive, nondecreasing, and
`d_n = O(√n)`, every `(φ_n)` contains `(φ_{n_k})` such that `∑ d_k C_{n_k}(f) φ_{n_k}(x)`
converges unconditionally almost everywhere on `[0, 1]` for every `f ∈ Lip₁([0, 1])`. -/
theorem theorem5 {d : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n) (hd_mono : Monotone d)
    (hd_sqrt : ∃ C : ℝ, ∀ n : ℕ, d n ≤ C * Real.sqrt ((n : ℝ) + 1))
    {φ : ℕ → L2Unit} (hφ : Orthonormal ℝ φ) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ (f : LipOneUnit) (σ : ℕ ≃ ℕ),
      ∀ᵐ x ∂unitMeasure, ∃ s : ℝ, Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        d (σ k) * onsCoeff φ (lipOneExtend f) (sub (σ k)) * (φ (sub (σ k)) : ℝ → ℝ) x)
        Filter.atTop (nhds s) := by
  obtain ⟨sub, hstrict, hbound⟩ := exists_subseq_antiderivative_bound hd_pos hφ
  obtain ⟨C_d₀, hC_d₀⟩ := hd_sqrt; let C_d : ℝ := max C_d₀ 0
  have hC_d_nn : 0 ≤ C_d := le_max_right _ _
  have hd_le_sqrt : ∀ n : ℕ, d n ≤ C_d * Real.sqrt ((n : ℝ) + 1) := fun n ↦
    (hC_d₀ n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  let ψ : ℕ → L2Unit := fun k ↦ φ (sub k)
  have hψ : Orthonormal ℝ ψ := hφ.comp sub hstrict.injective
  have hε0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hpq := holderConjugate_conjP_conjQ hε0 hε1
  have : Fact (1 ≤ ENNReal.ofReal (conjP (1 / 2))) := ⟨ENNReal.one_le_ofReal.mpr hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal (conjQ (1 / 2))) := ⟨ENNReal.one_le_ofReal.mpr hpq.symm.lt.le⟩
  let wLp := invSqLp hε0 hε1; refine ⟨sub, hstrict, fun f σ ↦ ?_⟩
  have hcoeff_sum :
      Summable (fun k ↦ |d k * onsCoeff ψ (lipOneExtend f) k| ^ (2 - (1 / 2 : ℝ))) := by
    have hmem :
        Memℓp (fun k ↦ d k * onsCoeff ψ (lipOneExtend f) k) (ENNReal.ofReal (conjP (1 / 2))) := by
      refine lp_of_bounded_lp_dual_partial_sums hpq _ fun a ↦ ?_
      let a' : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (conjQ (1 / 2))) := a
      refine ⟨max 0 (‖f‖ * (‖wLp‖ * ‖a'‖) + ‖f‖ * (C_d * ‖a'‖) + ‖f‖ * (‖wLp‖ * ‖a'‖)), fun n ↦ ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [show ∑ k ∈ Finset.range n, (d k * onsCoeff ψ (lipOneExtend f) k) * a' k =
            coeffFunctional ψ (fun k ↦ d k * a' k) n (lipOneExtend f) by
          rw [coeffFunctional_def]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
        have hS3 : ‖f‖ * |∑ k ∈ Finset.range n, onsCoeff ψ (fun _ ↦ (1 : ℝ)) k * (d k * a' k)| ≤
            ‖f‖ * (‖wLp‖ * ‖a'‖) := by
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (norm_nonneg f)
          have habs : ∀ k ∈ Finset.range n,
              |onsCoeff ψ (fun _ ↦ (1 : ℝ)) k * (d k * a' k)| =
              |∫ x in (0 : ℝ)..1, (ψ k : ℝ → ℝ) x| * (d k * |a' k|) := fun k _ ↦ by
            rw [abs_mul, abs_mul, abs_of_pos (hd_pos k), onsCoeff_def]; simp only [one_mul]
          rw [Finset.sum_congr rfl habs]
          exact weighted_antiderivative_sum_le hd_pos hbound hε0 hε1 a' n ⟨zero_le_one, le_rfl⟩
        exact ((abs_coeffFunctional_lipOne_le hψ (fun k ↦ d k * a' k) f hn).trans
          (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left
              (meanAntiderivativeNorm_subseq_le hd_pos hbound hε0 hε1 a' hn) (norm_nonneg f))
            (mul_le_mul_of_nonneg_left
              (weighted_l2_partial_bound hd_pos hd_mono hC_d_nn hd_le_sqrt hε0 hε1 a' hn)
              (norm_nonneg f))) hS3)).trans (le_max_right _ _)
    simpa only [conjP_def] using summable_rpow_norm_lpSeq hpq.pos ⟨_, hmem⟩
  filter_upwards [menshov_rademacher_unconditional_ae hψ hε0 hε1 hcoeff_sum σ] with x ⟨s, hs⟩
  exact ⟨s, by simpa only [ψ, onsCoeff_def, mul_assoc] using hs⟩

end Papers.arxiv_2310_02194
