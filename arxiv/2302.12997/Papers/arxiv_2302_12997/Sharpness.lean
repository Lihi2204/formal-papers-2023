module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davit Baramidze, Lars-Erik Persson, George
   Tephnadze, "Some new restricted maximal operators of Fej\'er means of Walsh-Fourier series in
   the space $H_{1/2}$", arXiv:2302.12997, https://arxiv.org/abs/2302.12997. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12997.Boundedness

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness and Corollaries for Restricted Maximal Walsh–Fejér Operators on `H_{1/2}(G)`

Formalizes Theorem 1(b) (`\label{theorem1}`, sharpness when `\sup_s |A_s| = \infty`),
Corollary 1 (`\label{theorem3}`, necessary and sufficient characterization via finiteness in each
dyadic shell and uniform dyadic variation), Corollary 3 (`\label{theorem5}`, counterexample
`\alpha_k^s`), Corollary 4 (`\label{theorem6}`, counterexample `\beta_k^s`), and Remark 4
(`\label{theorem50}`, uniform variation bounds `V(\alpha_k^s) \le 6` and `V(\beta_k^s) \le 4`)
from Baramidze–Persson–Tephnadze (`arXiv:2302.12997`).
-/

public section

namespace Papers.arxiv_2302_12997

open CantorDyadicGroup Filter Function MeasureTheory Set
open scoped ENNReal NNReal

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

/-! ### 1. Subsequence Selection and `H_{1/2}` Test Martingale -/

private theorem card_shellEndpointSet_le_succ (seq : ℕ → ℕ) (s : ℕ) :
    (shellEndpointSet seq s).card ≤ s + 1 := by
  have hsub : shellEndpointSet seq s ⊆ Finset.Icc 0 s := fun u hu ↦ by
    rw [shellEndpointSet_def, Set.Finite.mem_toFinset] at hu; exact hu.1
  exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])

private theorem exists_seq_card_shellEndpointSet_ge {seq : ℕ → ℕ}
    (hunbdd : ¬∃ C : ℕ, ∀ s : ℕ, (shellEndpointSet seq s).card ≤ C) :
    ∃ s : ℕ → ℕ, 2 ≤ s 0 ∧ (∀ k : ℕ, s k + 2 ≤ s (k + 1)) ∧
      (∀ k : ℕ, 2 ^ (k + 2) ≤ (shellEndpointSet seq (s k)).card) := by
  have hex : ∀ B : ℕ, ∃ m : ℕ, B ≤ (shellEndpointSet seq m).card := by
    intro B
    by_contra h
    push Not at h
    exact hunbdd ⟨B, fun m ↦ (h m).le⟩
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 4))
    (fun k prev ↦ Classical.choose (hex (max (prev + 3) (2 ^ (k + 3)))))
  have hstep_zero : 4 ≤ (shellEndpointSet seq (step 0)).card := Classical.choose_spec (hex 4)
  have hstep_succ : ∀ k, max (step k + 3) (2 ^ (k + 3)) ≤
      (shellEndpointSet seq (step (k + 1))).card :=
    fun k ↦ Classical.choose_spec (hex (max (step k + 3) (2 ^ (k + 3))))
  refine ⟨step, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have := card_shellEndpointSet_le_succ seq (step 0); omega
  · have h1 := (le_max_left _ _).trans (hstep_succ k)
    have h2 := card_shellEndpointSet_le_succ seq (step (k + 1))
    omega
  · cases k with
    | zero => simpa using hstep_zero
    | succ k => exact (le_max_right _ _).trans (hstep_succ k)

private noncomputable def sharpnessAtom (m : ℕ) (x : CantorDyadicGroup) : ℝ :=
  (2 : ℝ) ^ m * (dirichletKernel (2 ^ (m + 1)) x - dirichletKernel (2 ^ m) x)

private theorem isDyadicHardyAtom_sharpnessAtom {m : ℕ} (_hm : 1 ≤ m) :
    IsDyadicHardyAtom (1 / 2) (sharpnessAtom m) := by
  refine Or.inr ⟨m, 0, ?_, ?_, ?_, ?_⟩
  · exact ((isCosetConst_dirichletKernel le_rfl).measurable.sub
      (isCosetConst_dirichletKernel le_rfl).measurable).const_mul _
  · intro x hx
    have hx_m : x ∉ dyadicSubgroup m := by simpa [dyadicCoset_zero_right] using hx
    have hx_m1 : x ∉ dyadicSubgroup (m + 1) :=
      fun h ↦ hx_m (dyadicSubgroup_antitone (Nat.le_succ m) h)
    simp [sharpnessAtom, dirichletKernel_two_pow, hx_m, hx_m1]
  · rw [dyadicCoset_zero_right]
    have hint_two_pow : ∀ r, m ≤ r →
        ∫ x in (dyadicSubgroup m : Set CantorDyadicGroup),
          dirichletKernel (2 ^ r) x ∂haar = 1 := by
      intro r hmr
      have heq : ∫ x in (dyadicSubgroup m : Set CantorDyadicGroup),
          dirichletKernel (2 ^ r) x ∂haar =
          ∫ x, dirichletKernel (2 ^ r) x ∂haar := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        have hxr : x ∉ dyadicSubgroup r := fun h ↦ hx (dyadicSubgroup_antitone hmr h)
        simp [dirichletKernel_two_pow, hxr]
      rw [heq, integral_dirichletKernel]
      simp
    simp_rw [sharpnessAtom]
    rw [integral_const_mul, integral_sub
      (isCosetConst_dirichletKernel le_rfl).integrable.integrableOn
      (isCosetConst_dirichletKernel le_rfl).integrable.integrableOn,
      hint_two_pow (m + 1) (Nat.le_succ m), hint_two_pow m le_rfl]
    ring
  · intro x
    have h2m : (2 : ℝ) ^ ((m : ℝ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 * m) := by
      rw [div_div_eq_mul_div, div_one, show (m : ℝ) * 2 = ((2 * m : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [sharpnessAtom, abs_mul, abs_of_nonneg (by positivity), h2m, two_mul, pow_add]
    have hsub_le : |dirichletKernel (2 ^ (m + 1)) x - dirichletKernel (2 ^ m) x| ≤
        (2 : ℝ) ^ m := by
      rw [dirichletKernel_two_pow, dirichletKernel_two_pow]
      by_cases hx1 : x ∈ dyadicSubgroup (m + 1)
      · have hxm : x ∈ dyadicSubgroup m := dyadicSubgroup_antitone (Nat.le_succ m) hx1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hxm h, pow_succ',
          abs_of_nonneg (sub_nonneg.mpr (by
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
            linarith))]
        linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
        split_ifs with hxm
        · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        · simp
    calc (2 : ℝ) ^ m * |dirichletKernel (2 ^ (m + 1)) x - dirichletKernel (2 ^ m) x|
        ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = (2 : ℝ) ^ (m + m) := (pow_add (2 : ℝ) m m).symm

private theorem walshCoeff_sharpnessAtom (m j : ℕ) :
    walshCoeff (sharpnessAtom m) j =
      if 2 ^ m ≤ j ∧ j < 2 ^ (m + 1) then (2 : ℝ) ^ m else 0 := by
  have hdiff : sharpnessAtom m = fun x ↦
      (2 : ℝ) ^ m * ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), walsh k x := by
    ext x
    rw [sharpnessAtom, dirichletKernel_def, dirichletKernel_def,
      Finset.sum_Ico_eq_sub _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))]
  rw [hdiff, walshCoeff_const_mul, walshCoeff_finset_sum _ fun _ _ ↦ integrable_walsh _]
  simp_rw [walshCoeff_walsh]
  by_cases hj : 2 ^ m ≤ j ∧ j < 2 ^ (m + 1)
  · have hmem : j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := Finset.mem_Ico.mpr hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Finset.sum_eq_single j
      (fun k _ hkj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hkj) (fun h ↦ absurd hmem h),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, Finset.sum_eq_zero fun k hk ↦ ?_, mul_zero]
    exact ite_eq_right_iff.mpr fun hkj ↦ absurd (Finset.mem_Ico.mp (hkj ▸ hk)) hj

private theorem walshPartialSum_two_pow_sharpnessAtom_eq_zero {m A : ℕ} (hAm : A ≤ m)
    (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ A) (sharpnessAtom m) x = 0 := by
  rw [walshPartialSum_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < 2 ^ m :=
    (Finset.mem_range.mp hj).trans_le (Nat.pow_le_pow_right (by decide) hAm)
  rw [walshCoeff_sharpnessAtom, ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]

private theorem walshPartialSum_two_pow_sharpnessAtom_eq_self {m A : ℕ} (hmA : m < A)
    (x : CantorDyadicGroup) :
    walshPartialSum (2 ^ A) (sharpnessAtom m) x = sharpnessAtom m x := by
  have h1 : IsCosetConst (m + 1) (dirichletKernel (2 ^ (m + 1))) :=
    isCosetConst_dirichletKernel le_rfl
  have h2 : IsCosetConst (m + 1) (dirichletKernel (2 ^ m)) :=
    isCosetConst_dirichletKernel (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))
  have hcos : IsCosetConst A (sharpnessAtom m) :=
    ((h1.sub h2).smul ((2 : ℝ) ^ m)).mono (Nat.succ_le_of_lt hmA)
  rw [walshPartialSum_def]
  exact (hcos.eq_sum_walshCoeff_mul_walsh x).symm

private noncomputable def sharpnessMartingale (s : ℕ → ℕ) (c : ℕ → ℝ)
    (A : ℕ) (x : CantorDyadicGroup) : ℝ :=
  ∑' k : ℕ, c k * walshPartialSum (2 ^ A) (sharpnessAtom (s k)) x

private theorem hasSum_sharpnessMartingale {s : ℕ → ℕ}
    (hs0 : 2 ≤ s 0) (hs_step : ∀ k, s k + 2 ≤ s (k + 1))
    (c : ℕ → ℝ) (A : ℕ) (x : CantorDyadicGroup) :
    HasSum (fun k ↦ c k * walshPartialSum (2 ^ A) (sharpnessAtom (s k)) x)
      (sharpnessMartingale s c A x) := by
  have hs_ge : ∀ k, k ≤ s k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := hs_step k; omega
  have hfin : ∀ k ∉ Finset.range A, c k * walshPartialSum (2 ^ A) (sharpnessAtom (s k)) x = 0 :=
    fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [walshPartialSum_two_pow_sharpnessAtom_eq_zero (hk.trans (hs_ge k)), mul_zero]
  rw [sharpnessMartingale, tsum_eq_sum hfin]
  exact hasSum_sum_of_ne_finset_zero hfin

private theorem memDyadicHardy_sharpnessMartingale {s : ℕ → ℕ}
    (hs0 : 2 ≤ s 0) (hs_step : ∀ k, s k + 2 ≤ s (k + 1))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_le : ∀ k, c k ≤ (2 : ℝ)⁻¹ ^ (k + 2)) :
    MemDyadicHardy (1 / 2) (sharpnessMartingale s c) := by
  have hs1 : ∀ k, 1 ≤ s k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := hs_step k; omega
  have hsumm : Summable fun k : ℕ ↦ |c k| ^ (1 / 2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0))).mul_left
        (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2))
    rw [abs_of_nonneg (hc_nn k)]
    refine (Real.rpow_le_rpow (hc_nn k) (hc_le k) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  obtain ⟨F', hF', hF'_sum⟩ := memDyadicHardy_of_summable_atoms (by norm_num) (by norm_num)
    (fun k ↦ isDyadicHardyAtom_sharpnessAtom (hs1 k)) hsumm
  have heq : F' = sharpnessMartingale s c := by
    ext A x
    exact (hF'_sum.1 A x).unique (hasSum_sharpnessMartingale hs0 hs_step c A x)
  rwa [← heq]

/-! ### 2. Fejér-Mean Decomposition -/

private theorem walshCoeff_sharpnessMartingale_succ {s : ℕ → ℕ}
    (hs0 : 2 ≤ s 0) (hs_step : ∀ k, s k + 2 ≤ s (k + 1))
    (c : ℕ → ℝ) (k j : ℕ) (hj_lo : 2 ^ (s k) ≤ j) (hj_hi : j < 2 ^ (s k + 1)) :
    walshCoeff (sharpnessMartingale s c (s k + 1)) j = c k * (2 : ℝ) ^ (s k) := by
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun m ↦ by have := hs_step m; omega
  have hsum_eq : sharpnessMartingale s c (s k + 1) = fun x ↦
      ∑ i ∈ Finset.range (k + 1),
        c i * walshPartialSum (2 ^ (s k + 1)) (sharpnessAtom (s i)) x := by
    ext x
    rw [sharpnessMartingale]
    refine tsum_eq_sum fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    have hsi : s k + 1 ≤ s i := by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · have := hs_step k; omega
      · have h1 := hs_mono hlt
        have h2 := hs_step k
        omega
    rw [walshPartialSum_two_pow_sharpnessAtom_eq_zero hsi, mul_zero]
  have hint_atom : ∀ i ∈ Finset.range (k + 1),
      Integrable (fun x ↦ c i * walshPartialSum (2 ^ (s k + 1)) (sharpnessAtom (s i)) x) haar :=
    fun i _ ↦ by
      have hs1 : 1 ≤ s i := by
        induction i with
        | zero => omega
        | succ m ih => have := hs_step m; omega
      exact ((isDyadicMartingale_walshPartialSum_two_pow
        (isDyadicHardyAtom_sharpnessAtom hs1).integrable).integrable (s k + 1)).const_mul _
  rw [hsum_eq, walshCoeff_finset_sum (Finset.range (k + 1)) hint_atom]
  rw [Finset.sum_eq_single k]
  · rw [walshCoeff_const_mul,
      funext (walshPartialSum_two_pow_sharpnessAtom_eq_self (Nat.lt_succ_self (s k))),
      walshCoeff_sharpnessAtom, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj_lo, hj_hi⟩ h]
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have hik : i < k := by omega
    have hsi : s i + 1 ≤ s k := by
      have h1 := hs_step i
      have hle : s (i + 1) ≤ s k := hs_mono.monotone (Nat.succ_le_of_lt hik)
      omega
    rw [walshCoeff_const_mul,
      funext (walshPartialSum_two_pow_sharpnessAtom_eq_self (by omega)),
      walshCoeff_sharpnessAtom,
      ite_eq_right_iff.mpr (by
        intro h
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsi
        omega),
      mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

private theorem martingaleFejerMean_sharpnessMartingale_lower {s : ℕ → ℕ}
    (hs0 : 2 ≤ s 0) (hs_step : ∀ k, s k + 2 ≤ s (k + 1))
    {c : ℕ → ℝ} (hc_nn : ∀ k, 0 ≤ c k) (hc_le : ∀ k, c k ≤ (2 : ℝ)⁻¹ ^ (k + 2))
    {k m : ℕ} (hm_lo : 2 ^ (s k) ≤ m) (hm_hi : m < 2 ^ (s k + 1))
    (x : CantorDyadicGroup) :
    ENNReal.ofReal ((1 / 2 : ℝ) * c k * ((m - 2 ^ (s k) : ℕ) : ℝ) *
        |fejerKernel (m - 2 ^ (s k)) x|) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal |martingaleFejerMean m (sharpnessMartingale s c) x| ^ (1 / 2 : ℝ) +
        (restrictedFejerMaximal seqTwoPow (sharpnessMartingale s c) x ^ (1 / 2 : ℝ) +
          dyadicMaximal (sharpnessMartingale s c) x ^ (1 / 2 : ℝ)) := by
  let F := sharpnessMartingale s c
  have hF_mart : IsDyadicMartingale F :=
    (memDyadicHardy_sharpnessMartingale hs0 hs_step hc_nn hc_le).1
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow.trans hm_lo
  let r := m - 2 ^ (s k)
  have hmr : m = 2 ^ (s k) + r := (Nat.add_sub_of_le hm_lo).symm
  have hr_lt : r < 2 ^ (s k) := by rw [pow_succ'] at hm_hi; omega
  have hfejer_m : martingaleFejerMean m F x = walshFejerMean m (F (s k + 1)) x :=
    hF_mart.martingaleFejerMean_eq hm_hi.le x
  have hfejer_2s : martingaleFejerMean (2 ^ (s k)) F x =
      walshFejerMean (2 ^ (s k)) (F (s k + 1)) x :=
    hF_mart.martingaleFejerMean_eq
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ (s k))) x
  have hps_2s : walshPartialSum (2 ^ (s k)) (F (s k + 1)) x = F (s k) x :=
    hF_mart.walshPartialSum_two_pow_eq (Nat.le_succ (s k)) x
  have hps_step : ∀ i < r,
      walshPartialSum (2 ^ (s k) + (i + 1)) (F (s k + 1)) x =
        F (s k) x + c k * (2 : ℝ) ^ (s k) *
          (dirichletKernel (2 ^ (s k) + (i + 1)) x -
            dirichletKernel (2 ^ (s k)) x) := by
    intro i hi
    have hsub_range : Finset.range (2 ^ (s k) + (i + 1)) =
        Finset.range (2 ^ (s k)) ∪ Finset.Ico (2 ^ (s k)) (2 ^ (s k) + (i + 1)) := by
      ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (2 ^ (s k)))
        (Finset.Ico (2 ^ (s k)) (2 ^ (s k) + (i + 1))) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [walshPartialSum_def, hsub_range, Finset.sum_union hdisj, ← walshPartialSum_def, hps_2s]
    congr 1
    have hcoeff_eq : ∑ v ∈ Finset.Ico (2 ^ (s k)) (2 ^ (s k) + (i + 1)),
        walshCoeff (F (s k + 1)) v * walsh v x =
        c k * (2 : ℝ) ^ (s k) *
          ∑ v ∈ Finset.Ico (2 ^ (s k)) (2 ^ (s k) + (i + 1)), walsh v x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨hv_lo, hv_hi⟩ := Finset.mem_Ico.mp hv
      have hv_hi' : v < 2 ^ (s k + 1) := by rw [pow_succ']; omega
      rw [walshCoeff_sharpnessMartingale_succ hs0 hs_step c k v hv_lo hv_hi']
    rw [hcoeff_eq, dirichletKernel_def, dirichletKernel_def,
      Finset.sum_Ico_eq_sub _ (by omega)]
  have hsum_split : ∑ j ∈ Finset.range m, walshPartialSum (j + 1) (F (s k + 1)) x =
      (2 : ℝ) ^ (s k) * martingaleFejerMean (2 ^ (s k)) F x +
        (r : ℝ) * F (s k) x +
        c k * (2 : ℝ) ^ (s k) *
          ∑ i ∈ Finset.range r,
            (dirichletKernel (2 ^ (s k) + (i + 1)) x -
              dirichletKernel (2 ^ (s k)) x) := by
    have hrange_m : Finset.range m =
        Finset.range (2 ^ (s k)) ∪ Finset.Ico (2 ^ (s k)) m := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_m : Disjoint (Finset.range (2 ^ (s k))) (Finset.Ico (2 ^ (s k)) m) :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hrange_m, Finset.sum_union hdisj_m]
    have hpart1 : ∑ j ∈ Finset.range (2 ^ (s k)), walshPartialSum (j + 1) (F (s k + 1)) x =
        (2 : ℝ) ^ (s k) * martingaleFejerMean (2 ^ (s k)) F x := by
      rw [hfejer_2s, walshFejerMean_def]
      have hpos : (2 : ℝ) ^ (s k) ≠ 0 := by positivity
      push_cast
      field_simp [hpos]
    have hpart2 : ∑ j ∈ Finset.Ico (2 ^ (s k)) m, walshPartialSum (j + 1) (F (s k + 1)) x =
        (r : ℝ) * F (s k) x + c k * (2 : ℝ) ^ (s k) *
          ∑ i ∈ Finset.range r,
            (dirichletKernel (2 ^ (s k) + (i + 1)) x -
              dirichletKernel (2 ^ (s k)) x) := by
      have hbij : ∑ j ∈ Finset.Ico (2 ^ (s k)) m, walshPartialSum (j + 1) (F (s k + 1)) x =
          ∑ i ∈ Finset.range r, walshPartialSum (2 ^ (s k) + (i + 1)) (F (s k + 1)) x := by
        refine Finset.sum_bij (fun j _ ↦ j - 2 ^ (s k))
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
          (fun i hi ↦ ⟨2 ^ (s k) + i, Finset.mem_Ico.mpr (by
            have := Finset.mem_range.mp hi; omega), by omega⟩)
          (fun j hj ↦ by
            have := (Finset.mem_Ico.mp hj).1
            congr 1; omega)
      rw [hbij]
      rw [Finset.sum_congr rfl fun i hi ↦ hps_step i (Finset.mem_range.mp hi)]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [hpart1, hpart2, add_assoc]
  let III₁ := (m : ℝ)⁻¹ * ((2 : ℝ) ^ (s k) * martingaleFejerMean (2 ^ (s k)) F x)
  let III₂ := (m : ℝ)⁻¹ * ((r : ℝ) * F (s k) x)
  let III₃ := (m : ℝ)⁻¹ * (c k * (2 : ℝ) ^ (s k) *
    ∑ i ∈ Finset.range r,
      (dirichletKernel (2 ^ (s k) + (i + 1)) x -
        dirichletKernel (2 ^ (s k)) x))
  have hdecomp : martingaleFejerMean m F x = III₁ + III₂ + III₃ := by
    rw [hfejer_m, walshFejerMean_def, hsum_split]
    dsimp only [III₁, III₂, III₃]
    ring
  have hIII₁ : |III₁| ≤ |martingaleFejerMean (2 ^ (s k)) F x| := by
    dsimp only [III₁]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hle1 : (m : ℝ)⁻¹ * (2 : ℝ) ^ (s k) ≤ 1 := by
      have hm_ge : (2 : ℝ) ^ (s k) ≤ (m : ℝ) := by exact_mod_cast hm_lo
      rw [inv_mul_le_one₀ (by positivity)]
      exact hm_ge
    nlinarith [abs_nonneg (martingaleFejerMean (2 ^ (s k)) F x)]
  have hIII₂ : |III₂| ≤ |F (s k) x| := by
    dsimp only [III₂]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hle1 : (m : ℝ)⁻¹ * (r : ℝ) ≤ 1 := by
      have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (2 ^ (s k))
      rw [inv_mul_le_one₀ (by positivity)]
      exact hr_le
    nlinarith [abs_nonneg (F (s k) x)]
  have hIII₃ : (1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x| ≤ |III₃| := by
    have hker_sum : |∑ i ∈ Finset.range r,
        (dirichletKernel (2 ^ (s k) + (i + 1)) x -
          dirichletKernel (2 ^ (s k)) x)| = (r : ℝ) * |fejerKernel r x| := by
      have hterm : ∀ i ∈ Finset.range r,
          dirichletKernel (2 ^ (s k) + (i + 1)) x -
            dirichletKernel (2 ^ (s k)) x =
            walsh (2 ^ (s k)) x * dirichletKernel (i + 1) x := fun i hi ↦ by
        have hi1 : i + 1 < 2 ^ (s k) := by have := Finset.mem_range.mp hi; omega
        rw [dirichletKernel_two_pow_add hi1 x, rademacher_def]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, abs_mul, abs_walsh, one_mul]
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · rw [← natCast_mul_fejerKernel (Nat.pos_of_ne_zero hr0) x, abs_mul,
          abs_of_nonneg (by positivity)]
    have hhalf : (1 / 2 : ℝ) ≤ (m : ℝ)⁻¹ * (2 : ℝ) ^ (s k) := by
      have hm_lt : (m : ℝ) < 2 * (2 : ℝ) ^ (s k) := by
        have : (m : ℝ) < (2 : ℝ) ^ (s k + 1) := by exact_mod_cast hm_hi
        rwa [pow_succ'] at this
      have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      rw [one_div, le_inv_mul_iff₀ hm_pos']
      linarith
    have hnonneg : 0 ≤ c k * ((r : ℝ) * |fejerKernel r x|) :=
      mul_nonneg (hc_nn k) (mul_nonneg (Nat.cast_nonneg r) (abs_nonneg _))
    have hIII_eq : |III₃| = (m : ℝ)⁻¹ * (c k * (2 : ℝ) ^ (s k)) *
        ((r : ℝ) * |fejerKernel r x|) := by
      dsimp only [III₃]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ)⁻¹),
        abs_of_nonneg (hc_nn k),
        abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (s k)), hker_sum]
      ring
    rw [hIII_eq]
    calc (1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|
        = (1 / 2 : ℝ) * (c k * ((r : ℝ) * |fejerKernel r x|)) := by ring
      _ ≤ ((m : ℝ)⁻¹ * (2 : ℝ) ^ (s k)) * (c k * ((r : ℝ) * |fejerKernel r x|)) :=
          mul_le_mul_of_nonneg_right hhalf hnonneg
      _ = (m : ℝ)⁻¹ * (c k * (2 : ℝ) ^ (s k)) * ((r : ℝ) * |fejerKernel r x|) := by ring
  have htri : (1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x| ≤
      |martingaleFejerMean m F x| +
        (|martingaleFejerMean (2 ^ (s k)) F x| + |F (s k) x|) := by
    have h1 : |III₃| ≤ |martingaleFejerMean m F x| + (|III₁| + |III₂|) := by
      have heq : III₃ = martingaleFejerMean m F x - (III₁ + III₂) := by linarith
      rw [heq]
      exact (abs_sub _ _).trans
        (add_le_add_right (abs_add_le III₁ III₂) |martingaleFejerMean m F x|)
    linarith
  have h1_enn : ENNReal.ofReal |martingaleFejerMean (2 ^ (s k)) F x| ≤
      restrictedFejerMaximal seqTwoPow F x := by
    rw [restrictedFejerMaximal_def]
    exact le_iSup (fun idx ↦ ENNReal.ofReal |martingaleFejerMean (seqTwoPow idx) F x|) (s k)
  have h2_enn : ENNReal.ofReal |F (s k) x| ≤ dyadicMaximal F x :=
    le_iSup (fun n ↦ ENNReal.ofReal |F n x|) (s k)
  refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htri) (by norm_num)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  let xM : ℝ≥0∞ := ENNReal.ofReal |martingaleFejerMean m F x|
  let xS : ℝ≥0∞ := ENNReal.ofReal |martingaleFejerMean (2 ^ (s k)) F x|
  let xF : ℝ≥0∞ := ENNReal.ofReal |F (s k) x|
  calc (xM + (xS + xF)) ^ (1 / 2 : ℝ)
      ≤ xM ^ (1 / 2 : ℝ) + (xS + xF) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_add_le_add_rpow xM (xS + xF) (by norm_num) (by norm_num)
    _ ≤ xM ^ (1 / 2 : ℝ) + (xS ^ (1 / 2 : ℝ) + xF ^ (1 / 2 : ℝ)) :=
        add_le_add_right (ENNReal.rpow_add_le_add_rpow xS xF (by norm_num) (by norm_num)) _
    _ ≤ xM ^ (1 / 2 : ℝ) +
          (restrictedFejerMaximal seqTwoPow F x ^ (1 / 2 : ℝ) + dyadicMaximal F x ^ (1 / 2 : ℝ)) :=
        add_le_add_right (add_le_add (ENNReal.rpow_le_rpow h1_enn (by norm_num))
          (ENNReal.rpow_le_rpow h2_enn (by norm_num))) _

/-! ### 3. Block-Endpoint Reduction and Disjoint Test Sets -/

private theorem testBit_sub_two_pow_of_lt {m s i : ℕ} (hm_lo : 2 ^ s ≤ m) (_hm_hi : m < 2 ^ (s + 1))
    (his : i < s) : (m - 2 ^ s).testBit i = m.testBit i := by
  have hm_eq : m = 2 ^ s + (m - 2 ^ s) := (Nat.add_sub_of_le hm_lo).symm
  conv_rhs => rw [hm_eq]
  rw [Nat.testBit_two_pow_add_gt his (m - 2 ^ s)]

private theorem testBit_sub_two_pow_of_ge {m s i : ℕ} (hm_hi : m < 2 ^ (s + 1)) (hsi : s ≤ i) :
    (m - 2 ^ s).testBit i = false := by
  have hr_lt : m - 2 ^ s < 2 ^ i := by
    have h1 : m - 2 ^ s < 2 ^ s := by rw [pow_succ'] at hm_hi; omega
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) hsi)
  exact Nat.testBit_lt_two_pow hr_lt

private theorem blockPairs_sub_two_pow_of_lt_snd {m s l t : ℕ}
    (hm_lo : 2 ^ s ≤ m) (hm_hi : m < 2 ^ (s + 1))
    (hp : (l, t) ∈ blockPairs m) (hts : t < s) :
    (l, t) ∈ blockPairs (m - 2 ^ s) := by
  have hp' := mem_blockPairs_iff.mp hp
  have hlt : l ≤ t := hp'.1
  refine mem_blockPairs_iff.mpr ⟨hlt, ?_, ?_, ?_⟩
  · intro i hi
    have hit : i < s := (Finset.mem_Icc.mp hi).2.trans_lt hts
    rw [testBit_sub_two_pow_of_lt hm_lo hm_hi hit]
    exact hp'.2.1 i hi
  · rcases hp'.2.2.1 with h0 | hf
    · exact Or.inl h0
    · right
      have hl_lt_s : l - 1 < s := by omega
      rw [testBit_sub_two_pow_of_lt hm_lo hm_hi hl_lt_s]
      exact hf
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hts) with ht1 | ht1
    · rw [show t + 1 = s from ht1]; exact testBit_sub_two_pow_of_ge hm_hi le_rfl
    · rw [testBit_sub_two_pow_of_lt hm_lo hm_hi ht1]
      exact hp'.2.2.2

private theorem blockPairs_sub_two_pow_of_eq_snd {m s l : ℕ}
    (hm_lo : 2 ^ s ≤ m) (hm_hi : m < 2 ^ (s + 1))
    (hp : (l, s) ∈ blockPairs m) (hls : l < s) :
    (l, s - 1) ∈ blockPairs (m - 2 ^ s) := by
  have hp' := mem_blockPairs_iff.mp hp
  refine mem_blockPairs_iff.mpr ⟨by omega, ?_, ?_, ?_⟩
  · intro i hi
    have hit : i < s := by have := (Finset.mem_Icc.mp hi).2; omega
    rw [testBit_sub_two_pow_of_lt hm_lo hm_hi hit]
    exact hp'.2.1 i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by omega⟩)
  · rcases hp'.2.2.1 with h0 | hf
    · exact Or.inl h0
    · right
      rw [testBit_sub_two_pow_of_lt hm_lo hm_hi (by omega)]
      exact hf
  · have hsucc : s - 1 + 1 = s := by omega
    rw [hsucc, testBit_sub_two_pow_of_ge hm_hi le_rfl]

private theorem mem_lowerTestSet_coords {l : ℕ} (hl : 1 ≤ l) {x : CantorDyadicGroup}
    (hx : x ∈ lowerTestSet l) :
    (∀ i < l - 1, x i = 0) ∧ x (l - 1) = 1 ∧ x l = 1 := by
  rw [lowerTestSet_of_pos hl, shellPairCoset_def] at hx
  refine ⟨fun i hil ↦ ?_, ?_, ?_⟩
  · have h := mem_dyadicCoset_iff.mp hx i (by omega)
    simp only [CantorDyadicGroup.add_apply, basisElem_apply] at h
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero] at h
    exact h
  · have h := mem_dyadicCoset_iff.mp hx (l - 1) (by omega)
    simp only [CantorDyadicGroup.add_apply, basisElem_apply, ↓reduceIte] at h
    rw [ite_eq_right_iff.mpr (by omega), add_zero] at h
    exact h
  · have h := mem_dyadicCoset_iff.mp hx l (by omega)
    simp only [CantorDyadicGroup.add_apply, basisElem_apply, ↓reduceIte] at h
    rw [ite_eq_right_iff.mpr (by omega), zero_add] at h
    exact h

private theorem mem_upperTestSet_coords {t : ℕ} {x : CantorDyadicGroup}
    (hx : x ∈ upperTestSet t) :
    (∀ i < t + 1, x i = 0) ∧ x (t + 1) = 1 ∧ x (t + 2) = 1 := by
  rw [upperTestSet_def, shellPairCoset_def] at hx
  refine ⟨fun i hit ↦ ?_, ?_, ?_⟩
  · have h := mem_dyadicCoset_iff.mp hx i (by omega)
    simp only [CantorDyadicGroup.add_apply, basisElem_apply] at h
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero] at h
    exact h
  · have h := mem_dyadicCoset_iff.mp hx (t + 1) (by omega)
    simp only [CantorDyadicGroup.add_apply, basisElem_apply, ↓reduceIte] at h
    rw [ite_eq_right_iff.mpr (by omega), add_zero] at h
    exact h
  · have h := mem_dyadicCoset_iff.mp hx (t + 2) (by omega)
    simp only [CantorDyadicGroup.add_apply, basisElem_apply, ↓reduceIte] at h
    rw [ite_eq_right_iff.mpr (by omega), zero_add] at h
    exact h

private theorem disjoint_lowerTestSet {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hne : l₁ ≠ l₂) :
    Disjoint (lowerTestSet l₁) (lowerTestSet l₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨h0₁, h1₁, _⟩ := mem_lowerTestSet_coords hl₁ hx₁
  obtain ⟨h0₂, h1₂, _⟩ := mem_lowerTestSet_coords hl₂ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h0₂ (l₁ - 1) (by omega); rw [h1₁] at this; cases this
  · have := h0₁ (l₂ - 1) (by omega); rw [h1₂] at this; cases this

private theorem disjoint_upperTestSet {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (upperTestSet t₁) (upperTestSet t₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨h0₁, h1₁, _⟩ := mem_upperTestSet_coords hx₁
  obtain ⟨h0₂, h1₂, _⟩ := mem_upperTestSet_coords hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h0₂ (t₁ + 1) (by omega); rw [h1₁] at this; cases this
  · have := h0₁ (t₂ + 1) (by omega); rw [h1₂] at this; cases this


private theorem setLIntegral_biUnion_disjoint {ι : Type*} (s : Finset ι)
    (E : ι → Set CantorDyadicGroup) (hmeas : ∀ i ∈ s, MeasurableSet (E i))
    (hdisj : (s : Set ι).PairwiseDisjoint E) (f : CantorDyadicGroup → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ s, E i, f x ∂haar = ∑ i ∈ s, ∫⁻ x in E i, f x ∂haar := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      lintegral_union (Finset.measurableSet_biUnion s fun i hi ↦
        hmeas i (Finset.mem_insert_of_mem hi))
        (Set.disjoint_iUnion_right.mpr fun i ↦ Set.disjoint_iUnion_right.mpr fun hi ↦
          hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
            (fun h ↦ ha (h ▸ hi))),
      ih (fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private theorem pow_half_sub_ge (k : ℕ) (hk : 30 ≤ k) : k + 9 ≤ 2 ^ (k / 2 - 8) := by
  have haux : ∀ m : ℕ, 15 ≤ m → 2 * m + 10 ≤ 2 ^ (m - 8) := by
    intro m hm
    obtain ⟨d, rfl⟩ : ∃ d, m = 15 + d := ⟨m - 15, by omega⟩
    induction d with
    | zero => decide
    | succ d ih =>
      have hexp : 15 + (d + 1) - 8 = (15 + d - 8) + 1 := by omega
      have hih := ih (by omega)
      rw [hexp, pow_succ']; omega
  have h := haux (k / 2) (by omega)
  have hdiv : k ≤ 2 * (k / 2) + 1 := by omega
  omega

private theorem measurable_martingaleFejerMean {F : ℕ → CantorDyadicGroup → ℝ}
    (hF : IsDyadicMartingale F) (n : ℕ) :
    Measurable (fun x ↦ martingaleFejerMean n F x) := by
  have hf : martingaleFejerMean n F = walshFejerMean n (F (Nat.log 2 n + 1)) :=
    funext fun x ↦ hF.martingaleFejerMean_eq (Nat.lt_pow_succ_log_self (by decide) _).le x
  rw [hf]
  have hf1 : ∀ m, Measurable (walshPartialSum m (F (Nat.log 2 n + 1))) := fun m ↦ by
    have heq : walshPartialSum m (F (Nat.log 2 n + 1)) =
        fun x ↦ ∑ j ∈ Finset.range m, walshCoeff (F (Nat.log 2 n + 1)) j * walsh j x :=
      funext (walshPartialSum_def m _)
    rw [heq]
    exact Finset.measurable_sum _ fun j _ ↦ (measurable_walsh j).const_mul _
  have hf2 : walshFejerMean n (F (Nat.log 2 n + 1)) =
      fun x ↦ ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        walshPartialSum (j + 1) (F (Nat.log 2 n + 1)) x) :=
    funext (walshFejerMean_def _ _)
  rw [hf2]
  exact (Finset.measurable_sum _ fun j _ ↦ hf1 (j + 1)).const_mul _

/-! ### 4. Theorem 1(b), Corollary 1, Corollary 3, Corollary 4, and Remark 4 -/

/-- **Theorem 1(b)** (`\label{theorem1}`, sharpness): If `\sup_{s \in \mathbb{N}} |A_s| = \infty`,
there exists a dyadic martingale `F \in H_{1/2}(G)` such that
`\int_G (\widetilde{\sigma}^{\ast,\nabla} F)^{1/2} \, d\mu = \infty`. -/
theorem exists_memDyadicHardy_not_bounded_restrictedFejerMaximal {seq : ℕ → ℕ}
    (hunbdd : ¬∃ C : ℕ, ∀ s : ℕ, (shellEndpointSet seq s).card ≤ C) :
    ∃ F : ℕ → CantorDyadicGroup → ℝ, MemDyadicHardy (1 / 2) F ∧
      ∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar = ⊤ := by
  classical
  obtain ⟨s, hs0, hs_step, hs_card⟩ := exists_seq_card_shellEndpointSet_ge hunbdd
  let c : ℕ → ℝ := fun k ↦ 1 / ((shellEndpointSet seq (s k)).card : ℝ)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by
    have : 1 ≤ (shellEndpointSet seq (s k)).card :=
      (Nat.one_le_two_pow (n := k + 2)).trans (hs_card k)
    dsimp only [c]; positivity
  have hc_le : ∀ k, c k ≤ (2 : ℝ)⁻¹ ^ (k + 2) := fun k ↦ by
    dsimp only [c]
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by exact_mod_cast hs_card k)
  let F := sharpnessMartingale s c
  have hF : MemDyadicHardy (1 / 2) F :=
    memDyadicHardy_sharpnessMartingale hs0 hs_step (fun k ↦ (hc_pos k).le) hc_le
  refine ⟨F, hF, ?_⟩
  let G_err : CantorDyadicGroup → ℝ≥0∞ := fun x ↦
    restrictedFejerMaximal seqTwoPow F x ^ (1 / 2 : ℝ) + dyadicMaximal F x ^ (1 / 2 : ℝ)
  have hG_err_fin : ∫⁻ x, G_err x ∂haar < ⊤ := by
    have hm1 : AEMeasurable (fun x ↦ restrictedFejerMaximal seqTwoPow F x ^ (1 / 2 : ℝ)) haar := by
      have hr : restrictedFejerMaximal seqTwoPow F =
          fun x ↦ ⨆ k : ℕ, ENNReal.ofReal |martingaleFejerMean (seqTwoPow k) F x| :=
        funext (restrictedFejerMaximal_def seqTwoPow F)
      rw [hr]
      exact (AEMeasurable.iSup fun k ↦
        (measurable_martingaleFejerMean hF.1
          (seqTwoPow k)).norm.ennreal_ofReal.aemeasurable).pow_const _
    rw [lintegral_add_left' hm1]
    exact ENNReal.add_lt_top.mpr
      ⟨(lintegral_rpow_restrictedFejerMaximal_seqTwoPow_le hF).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF.2), hF.2⟩
  -- Lower bound `∫⁻ x, restrictedFejerMaximal seq F x ^ (1/2) + ∫⁻ x, G_err x` for every `k`:
  have hk_lower : ∀ k : ℕ,
      ENNReal.ofReal ((((shellEndpointSet seq (s k)).card : ℝ) - 8) /
        (2 ^ 8 * ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ))) ≤
        (∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar) +
          ∫⁻ x, G_err x ∂haar := by
    intro k
    let A_k := shellEndpointSet seq (s k)
    have hV_fin : (shellValues seq (s k)).Finite :=
      (shellValues_finite_and_ncard_le seq (s k)).1
    let V_fin := hV_fin.toFinset
    let L_k := V_fin.biUnion lowerEndpoints
    let U_k := V_fin.biUnion upperEndpoints
    have hA_sub : A_k ⊆ L_k ∪ U_k := by
      intro u hu
      obtain ⟨m, hm, hlu⟩ := mem_shellEndpointSet_iff.mp hu
      have hmV : m ∈ V_fin := hV_fin.mem_toFinset.mpr hm
      rw [Finset.mem_union]
      rcases hlu with hl | hu'
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨m, hmV, hl⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨m, hmV, hu'⟩)
    let L_clean := L_k.filter fun l ↦ 3 ≤ l ∧ l < s k
    let U_clean := U_k.filter fun t ↦ 3 ≤ t ∧ t < s k
    have hL_rem : L_k.card ≤ L_clean.card + 4 := by
      have hsub : L_k ⊆ L_clean ∪ {0, 1, 2, s k} := by
        intro l hl
        have hls : l ≤ s k := by
          obtain ⟨m, hm, hlm⟩ := Finset.mem_biUnion.mp hl
          have hm' := hV_fin.mem_toFinset.mp hm
          have hhs : highBit m = s k := highBit_eq_of_pow_le_of_lt hm'.2.1 hm'.2.2
          obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hlm
          have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2
          omega
        by_cases hc' : 3 ≤ l ∧ l < s k
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, hc'⟩)
        · apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc L_k.card ≤ (L_clean ∪ {0, 1, 2, s k}).card := Finset.card_le_card hsub
        _ ≤ L_clean.card + ({0, 1, 2, s k} : Finset ℕ).card := Finset.card_union_le _ _
        _ ≤ L_clean.card + 4 := by
            have : ({0, 1, 2, s k} : Finset ℕ).card ≤ 4 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (by simp)))))
            omega
    have hU_rem : U_k.card ≤ U_clean.card + 4 := by
      have hsub : U_k ⊆ U_clean ∪ {0, 1, 2, s k} := by
        intro t ht
        have hts : t ≤ s k := by
          obtain ⟨m, hm, htm⟩ := Finset.mem_biUnion.mp ht
          have hm' := hV_fin.mem_toFinset.mp hm
          have hhs : highBit m = s k := highBit_eq_of_pow_le_of_lt hm'.2.1 hm'.2.2
          obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp htm
          have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
          omega
        by_cases hc' : 3 ≤ t ∧ t < s k
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hc'⟩)
        · apply Finset.mem_union_right
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc U_k.card ≤ (U_clean ∪ {0, 1, 2, s k}).card := Finset.card_le_card hsub
        _ ≤ U_clean.card + ({0, 1, 2, s k} : Finset ℕ).card := Finset.card_union_le _ _
        _ ≤ U_clean.card + 4 := by
            have : ({0, 1, 2, s k} : Finset ℕ).card ≤ 4 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
                  ((Finset.card_insert_le _ _).trans (by simp)))))
            omega
    have hcard_clean : A_k.card ≤ L_clean.card + U_clean.card + 8 := by
      have h1 := (Finset.card_le_card hA_sub).trans (Finset.card_union_le L_k U_k)
      omega
    -- Lower endpoint integral bound for each `l ∈ L_clean`:
    have hL_int : ∀ l ∈ L_clean,
        ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 6) ≤
          ∫⁻ x in lowerTestSet l,
            (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := by
      intro l hl
      obtain ⟨hl_mem, hl3, hls⟩ := Finset.mem_filter.mp hl
      obtain ⟨m, hmV, hlm⟩ := Finset.mem_biUnion.mp hl_mem
      obtain ⟨⟨idx, hidx⟩, hm_lo, hm_hi⟩ := hV_fin.mem_toFinset.mp hmV
      obtain ⟨⟨l', t⟩, hp, rfl⟩ := Finset.mem_image.mp hlm
      have hlt : l' ≤ t := (mem_blockPairs_iff.mp hp).1
      have hhs : highBit m = s k := highBit_eq_of_pow_le_of_lt hm_lo hm_hi
      have hts : t ≤ s k := by
        have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2
        omega
      let r := m - 2 ^ (s k)
      have hr_pos : 1 ≤ r := by
        by_contra hr0; push Not at hr0
        obtain rfl : m = 2 ^ (s k) := by omega
        have hbp : blockPairs (2 ^ (s k)) = {(s k, s k)} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun q hq ↦ ?_⟩
          · refine mem_blockPairs_iff.mpr ⟨le_rfl, ?_, Or.inr ?_, ?_⟩
            · intro i hi; simp only [Finset.mem_Icc] at hi
              obtain rfl : i = s k := by omega
              exact Nat.testBit_two_pow_self
            · exact Nat.testBit_two_pow_of_ne (by omega)
            · exact Nat.testBit_two_pow_of_ne (by omega)
          · have hq' := mem_blockPairs_iff.mp hq
            have hq1 := hq'.2.1 q.1 (Finset.left_mem_Icc.mpr hq'.1)
            have hq2 := hq'.2.1 q.2 (Finset.right_mem_Icc.mpr hq'.1)
            rw [Nat.testBit_two_pow] at hq1 hq2
            simp only [decide_eq_true_eq] at hq1 hq2
            exact Prod.ext hq1.symm hq2.symm
        rw [hbp, Finset.mem_singleton] at hp
        have := congrArg Prod.fst hp; dsimp only at this; omega
      have hex_bp : ∃ t', (l', t') ∈ blockPairs r := by
        rcases lt_or_eq_of_le hts with hlt_s | rfl
        · exact ⟨t, blockPairs_sub_two_pow_of_lt_snd hm_lo hm_hi hp hlt_s⟩
        · exact ⟨s k - 1, blockPairs_sub_two_pow_of_eq_snd hm_lo hm_hi hp hls⟩
      obtain ⟨t', hp_r⟩ := hex_bp
      have hpt : ∀ x ∈ lowerTestSet l',
          ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((l' : ℝ) - 4)) ≤
            restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x := fun x hx ↦ by
        have hker := (lower_bound_fejerKernel_endpoints hp_r (Or.inl (by omega))).2 x hx
        have hker_rw : (2 : ℝ) ^ (2 * l' - 5 : ℤ) ≥ (2 : ℝ) ^ ((2 * l' - 6 : ℕ) : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hker' : ((2 : ℝ) ^ (l' - 3)) ^ 2 ≤ (r : ℝ) * |fejerKernel r x| := by
          have hpow : ((2 : ℝ) ^ (l' - 3)) ^ 2 = (2 : ℝ) ^ ((2 * l' - 6 : ℕ) : ℤ) := by
            rw [← pow_mul, zpow_natCast]; congr 1; omega
          rw [hpow]; exact hker_rw.trans hker
        have hlow_real : (c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((l' : ℝ) - 4) ≤
            ((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^ (1 / 2 : ℝ) := by
          have h1 : c k * ((2 : ℝ) ^ (l' - 3)) ^ 2 * (1 / 2 : ℝ) ≤
              (1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x| := by
            have := mul_le_mul_of_nonneg_left hker' (by positivity : 0 ≤ (1 / 2 : ℝ) * c k)
            linarith
          have h2 : (c k * ((2 : ℝ) ^ (l' - 3)) ^ 2 * (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤
              ((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          refine le_trans ?_ h2
          rw [Real.mul_rpow (mul_nonneg (hc_pos k).le (by positivity)) (by norm_num),
            Real.mul_rpow (hc_pos k).le (by positivity),
            ← Real.rpow_natCast ((2 : ℝ) ^ (l' - 3)),
            ← Real.rpow_mul (by norm_num),
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
            ← Real.rpow_natCast (2 : ℝ) (l' - 3),
            show ((l' - 3 : ℕ) : ℝ) = (l' : ℝ) - 3 by
              rw [Nat.cast_sub (by omega)]; norm_num]
          have hinv_le : (2 : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 / 2 : ℝ) ≤ 1)
            simpa using this
          have hpow_split : (2 : ℝ) ^ ((l' : ℝ) - 4) =
              (2 : ℝ) ^ ((l' : ℝ) - 3) * (2 : ℝ)⁻¹ := by
            rw [show (l' : ℝ) - 4 = ((l' : ℝ) - 3) + (-1 : ℝ) by ring,
              Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one]
          rw [hpow_split, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
        have hmax_ge : ENNReal.ofReal |martingaleFejerMean m F x| ≤
            restrictedFejerMaximal seq F x := by
          rw [← hidx, restrictedFejerMaximal_def]
          exact le_iSup (fun j ↦ ENNReal.ofReal |martingaleFejerMean (seq j) F x|) idx
        calc ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((l' : ℝ) - 4))
            ≤ ENNReal.ofReal
                (((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^ (1 / 2 : ℝ)) :=
              ENNReal.ofReal_le_ofReal hlow_real
          _ = ENNReal.ofReal ((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^
                (1 / 2 : ℝ) :=
              (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
          _ ≤ ENNReal.ofReal |martingaleFejerMean m F x| ^ (1 / 2 : ℝ) + G_err x :=
              martingaleFejerMean_sharpnessMartingale_lower hs0 hs_step
                (fun j ↦ (hc_pos j).le) hc_le hm_lo hm_hi x
          _ ≤ restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x :=
              add_le_add (ENNReal.rpow_le_rpow hmax_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)) le_rfl
      have hint_mono := setLIntegral_mono' (μ := haar) (measurableSet_lowerTestSet l') hpt
      rw [setLIntegral_const] at hint_mono
      have hmeas_ge := haar_lowerTestSet l'
      have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      calc ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 6)
          ≤ ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((l' : ℝ) - 4)) *
              (2 : ℝ≥0∞)⁻¹ ^ (l' + 2) := by
            rw [h2inv, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast (2 : ℝ)⁻¹ (l' + 2),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_add (by norm_num)]
            have hexp : ((l' : ℝ) - 4) + -((l' + 2 : ℕ) : ℝ) = -((6 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        _ ≤ ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((l' : ℝ) - 4)) *
              haar (lowerTestSet l') :=
            mul_le_mul_of_nonneg_left hmeas_ge zero_le
        _ ≤ ∫⁻ x in lowerTestSet l',
              (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := hint_mono
    -- Upper endpoint integral bound for each `t ∈ U_clean`:
    have hU_int : ∀ t ∈ U_clean,
        ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) ≤
          ∫⁻ x in upperTestSet t,
            (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := by
      intro t ht
      obtain ⟨ht_mem, ht3, hts⟩ := Finset.mem_filter.mp ht
      obtain ⟨m, hmV, htm⟩ := Finset.mem_biUnion.mp ht_mem
      obtain ⟨⟨idx, hidx⟩, hm_lo, hm_hi⟩ := hV_fin.mem_toFinset.mp hmV
      obtain ⟨⟨l, t'⟩, hp, rfl⟩ := Finset.mem_image.mp htm
      let r := m - 2 ^ (s k)
      have hr_pos : 1 ≤ r := by
        by_contra hr0; push Not at hr0
        obtain rfl : m = 2 ^ (s k) := by omega
        have hp' := mem_blockPairs_iff.mp hp
        have hq2 := hp'.2.1 t' (Finset.right_mem_Icc.mpr hp'.1)
        rw [Nat.testBit_two_pow] at hq2
        simp only [decide_eq_true_eq] at hq2; omega
      have hp_r : (l, t') ∈ blockPairs r :=
        blockPairs_sub_two_pow_of_lt_snd hm_lo hm_hi hp hts
      have hpt : ∀ x ∈ upperTestSet t',
          ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((t' : ℝ) - 4)) ≤
            restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x := fun x hx ↦ by
        have hker := lower_bound_fejerKernel_upperTestSet hp_r hx
        have hker_rw : (2 : ℝ) ^ ((2 * t' - 6 : ℕ) : ℤ) ≤ (2 : ℝ) ^ ((2 * t' : ℤ) - 2) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hker' : ((2 : ℝ) ^ (t' - 3)) ^ 2 ≤ (r : ℝ) * |fejerKernel r x| := by
          have hpow : ((2 : ℝ) ^ (t' - 3)) ^ 2 = (2 : ℝ) ^ ((2 * t' - 6 : ℕ) : ℤ) := by
            rw [← pow_mul, zpow_natCast]; congr 1; omega
          rw [hpow]; exact hker_rw.trans hker
        have hlow_real : (c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((t' : ℝ) - 4) ≤
            ((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^ (1 / 2 : ℝ) := by
          have h1 : c k * ((2 : ℝ) ^ (t' - 3)) ^ 2 * (1 / 2 : ℝ) ≤
              (1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x| := by
            have := mul_le_mul_of_nonneg_left hker' (by positivity : 0 ≤ (1 / 2 : ℝ) * c k)
            linarith
          have h2 : (c k * ((2 : ℝ) ^ (t' - 3)) ^ 2 * (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤
              ((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          refine le_trans ?_ h2
          rw [Real.mul_rpow (mul_nonneg (hc_pos k).le (by positivity)) (by norm_num),
            Real.mul_rpow (hc_pos k).le (by positivity),
            ← Real.rpow_natCast ((2 : ℝ) ^ (t' - 3)),
            ← Real.rpow_mul (by norm_num),
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
            ← Real.rpow_natCast (2 : ℝ) (t' - 3),
            show ((t' - 3 : ℕ) : ℝ) = (t' : ℝ) - 3 by
              rw [Nat.cast_sub (by omega)]; norm_num]
          have hinv_le : (2 : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 / 2 : ℝ) ≤ 1)
            simpa using this
          have hpow_split : (2 : ℝ) ^ ((t' : ℝ) - 4) =
              (2 : ℝ) ^ ((t' : ℝ) - 3) * (2 : ℝ)⁻¹ := by
            rw [show (t' : ℝ) - 4 = ((t' : ℝ) - 3) + (-1 : ℝ) by ring,
              Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one]
          rw [hpow_split, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
        have hmax_ge : ENNReal.ofReal |martingaleFejerMean m F x| ≤
            restrictedFejerMaximal seq F x := by
          rw [← hidx, restrictedFejerMaximal_def]
          exact le_iSup (fun j ↦ ENNReal.ofReal |martingaleFejerMean (seq j) F x|) idx
        calc ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((t' : ℝ) - 4))
            ≤ ENNReal.ofReal
                (((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^ (1 / 2 : ℝ)) :=
              ENNReal.ofReal_le_ofReal hlow_real
          _ = ENNReal.ofReal ((1 / 2 : ℝ) * c k * (r : ℝ) * |fejerKernel r x|) ^
                (1 / 2 : ℝ) :=
              (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
          _ ≤ ENNReal.ofReal |martingaleFejerMean m F x| ^ (1 / 2 : ℝ) + G_err x :=
              martingaleFejerMean_sharpnessMartingale_lower hs0 hs_step
                (fun j ↦ (hc_pos j).le) hc_le hm_lo hm_hi x
          _ ≤ restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x :=
              add_le_add (ENNReal.rpow_le_rpow hmax_ge (by norm_num : (0 : ℝ) ≤ 1 / 2)) le_rfl
      have hint_mono := setLIntegral_mono' (μ := haar) (measurableSet_upperTestSet t') hpt
      rw [setLIntegral_const, haar_upperTestSet] at hint_mono
      have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      calc ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7)
          ≤ ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((t' : ℝ) - 4)) *
              (2 : ℝ≥0∞)⁻¹ ^ (t' + 3) := by
            rw [h2inv, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast (2 : ℝ)⁻¹ (t' + 3),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
              ← Real.rpow_add (by norm_num)]
            have hexp : ((t' : ℝ) - 4) + -((t' + 3 : ℕ) : ℝ) = -((7 : ℕ) : ℝ) := by
              push_cast; ring
            rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        _ ≤ ∫⁻ x in upperTestSet t',
              (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := hint_mono
    -- Combine disjoint unions `⋃ l ∈ L_clean, lowerTestSet l` and `⋃ t ∈ U_clean, upperTestSet t`
    -- independently via `setLIntegral_le_lintegral`
    -- (using `A_k.card - 8 ≤ 2 * max |L_clean| |U_clean|`):
    let E_L := ⋃ l ∈ L_clean, lowerTestSet l
    let E_U := ⋃ t ∈ U_clean, upperTestSet t
    have hEL_sum : (L_clean.card : ℝ≥0∞) * ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) ≤
        ∫⁻ x, (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := by
      have hsub_sum : (L_clean.card : ℝ≥0∞) * ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) ≤
          ∫⁻ x in E_L, (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := by
        rw [setLIntegral_biUnion_disjoint L_clean lowerTestSet
          (fun l _ ↦ measurableSet_lowerTestSet l)
          (fun l₁ hl₁ l₂ hl₂ hne ↦ disjoint_lowerTestSet
            (by have := (Finset.mem_filter.mp hl₁).2.1; omega)
            (by have := (Finset.mem_filter.mp hl₂).2.1; omega) hne)]
        calc (L_clean.card : ℝ≥0∞) * ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7)
            = ∑ _l ∈ L_clean, ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) := by
              simp [nsmul_eq_mul]
          _ ≤ ∑ l ∈ L_clean, ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 6) :=
              Finset.sum_le_sum fun _ _ ↦ ENNReal.ofReal_le_ofReal
                (div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num))
          _ ≤ ∑ l ∈ L_clean,
                ∫⁻ x in lowerTestSet l,
                  (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar :=
              Finset.sum_le_sum hL_int
      exact hsub_sum.trans (setLIntegral_le_lintegral _ _)
    have hEU_sum : (U_clean.card : ℝ≥0∞) * ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) ≤
        ∫⁻ x, (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := by
      have hsub_sum : (U_clean.card : ℝ≥0∞) * ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) ≤
          ∫⁻ x in E_U, (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := by
        rw [setLIntegral_biUnion_disjoint U_clean upperTestSet
          (fun t _ ↦ measurableSet_upperTestSet t)
          (fun t₁ _ t₂ _ hne ↦ disjoint_upperTestSet hne)]
        calc (U_clean.card : ℝ≥0∞) * ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7)
            = ∑ _t ∈ U_clean, ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) := by
              simp [nsmul_eq_mul]
          _ ≤ ∑ t ∈ U_clean,
                ∫⁻ x in upperTestSet t,
                  (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar :=
              Finset.sum_le_sum hU_int
      exact hsub_sum.trans (setLIntegral_le_lintegral _ _)
    by_cases hA_card_lt8 : A_k.card < 8
    · have hnonpos :
          (((A_k.card : ℝ) - 8) / (2 ^ 8 * (A_k.card : ℝ) ^ (1 / 2 : ℝ))) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (by exact_mod_cast hA_card_lt8.le)) (by positivity)
      dsimp only [A_k] at hnonpos
      rw [ENNReal.ofReal_of_nonpos hnonpos]
      exact zero_le
    have hA_card_ge8 : 8 ≤ A_k.card := Nat.le_of_not_lt hA_card_lt8
    have hmax_ge : A_k.card - 8 ≤ 2 * max L_clean.card U_clean.card := by
      have hsum_le : L_clean.card + U_clean.card ≤ 2 * max L_clean.card U_clean.card := by
        have h1 : L_clean.card ≤ max L_clean.card U_clean.card := le_max_left _ _
        have h2 : U_clean.card ≤ max L_clean.card U_clean.card := le_max_right _ _
        omega
      exact Nat.sub_le_iff_le_add.mpr (hcard_clean.trans (by linarith))
    have hmax_real : ((A_k.card : ℝ) - 8) ≤ 2 * (max L_clean.card U_clean.card : ℝ) := by
      have : ((A_k.card - 8 : ℕ) : ℝ) ≤ ((2 * max L_clean.card U_clean.card : ℕ) : ℝ) := by
        exact_mod_cast hmax_ge
      rw [Nat.cast_sub hA_card_ge8] at this
      push_cast at this ⊢; exact this
    have hck_sqrt : (c k) ^ (1 / 2 : ℝ) = ((A_k.card : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      dsimp only [c, A_k]
      have hcard_pos : (0 : ℝ) < ((shellEndpointSet seq (s k)).card : ℝ) := by
        exact_mod_cast (by omega : 0 < A_k.card)
      rw [one_div, Real.inv_rpow hcard_pos.le]
    have hreal_alg :
        (((A_k.card : ℝ) - 8) / (2 ^ 8 * (A_k.card : ℝ) ^ (1 / 2 : ℝ))) ≤
          ((max L_clean.card U_clean.card : ℕ) : ℝ) * ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) := by
      have hcard_pos : (0 : ℝ) < (A_k.card : ℝ) := by exact_mod_cast (by omega : 0 < A_k.card)
      rw [hck_sqrt]
      have hmul : (((A_k.card : ℝ) - 8) / (2 ^ 8 * (A_k.card : ℝ) ^ (1 / 2 : ℝ))) =
          ((A_k.card : ℝ) - 8) / 2 * ((A_k.card : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ 7)⁻¹ := by
        field_simp
      rw [hmul, div_eq_mul_inv ((A_k.card : ℝ) ^ (1 / 2 : ℝ))⁻¹ ((2 : ℝ) ^ 7), ← mul_inv]
      have hmax_nat : ((A_k.card : ℝ) - 8) / 2 ≤ ((max L_clean.card U_clean.card : ℕ) : ℝ) := by
        push_cast; linarith
      exact mul_le_mul_of_nonneg_right hmax_nat (by positivity)
    have hmax_sum : ((max L_clean.card U_clean.card : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) ≤
        ∫⁻ x, (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := by
      rcases le_total L_clean.card U_clean.card with hLU | hUL
      · rwa [max_eq_right hLU]
      · rwa [max_eq_left hUL]
    have hm_seq : AEMeasurable (fun x ↦ restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ)) haar := by
      have hr : restrictedFejerMaximal seq F =
          fun x ↦ ⨆ idx : ℕ, ENNReal.ofReal |martingaleFejerMean (seq idx) F x| :=
        funext (restrictedFejerMaximal_def seq F)
      rw [hr]
      exact (AEMeasurable.iSup fun idx ↦
        (measurable_martingaleFejerMean hF.1
          (seq idx)).norm.ennreal_ofReal.aemeasurable).pow_const _
    calc ENNReal.ofReal ((((shellEndpointSet seq (s k)).card : ℝ) - 8) /
            (2 ^ 8 * ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ)))
        ≤ ENNReal.ofReal (((max L_clean.card U_clean.card : ℕ) : ℝ) *
            ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7)) :=
          ENNReal.ofReal_le_ofReal hreal_alg
      _ = ((max L_clean.card U_clean.card : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal ((c k) ^ (1 / 2 : ℝ) / 2 ^ 7) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ∫⁻ x, (restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) + G_err x) ∂haar := hmax_sum
      _ = (∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar) +
            ∫⁻ x, G_err x ∂haar :=
          lintegral_add_left' hm_seq _
  -- Deduce `∫⁻ x, restrictedFejerMaximal seq F x ^ (1/2) = ⊤` by contradiction:
  by_contra hfin
  have hsum_lt : (∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar) +
      ∫⁻ x, G_err x ∂haar < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, hG_err_fin⟩
  set M_top : ℝ := ((∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar) +
    ∫⁻ x, G_err x ∂haar).toReal
  have hM_nn : 0 ≤ M_top := ENNReal.toReal_nonneg
  let k := Nat.ceil (M_top + 1) + 30
  have hcard_k : (2 : ℝ) ^ (k + 2) ≤ ((shellEndpointSet seq (s k)).card : ℝ) := by
    exact_mod_cast hs_card k
  have hcard_pos : (0 : ℝ) < ((shellEndpointSet seq (s k)).card : ℝ) := by
    have : 0 < (2 : ℝ) ^ (k + 2) := by positivity
    linarith
  have hbig : M_top < (((shellEndpointSet seq (s k)).card : ℝ) - 8) /
      (2 ^ 8 * ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ)) := by
    have h2k : (2 : ℝ) ^ (k + 2) ≥ 2 ^ 32 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hhalf_card : ((shellEndpointSet seq (s k)).card : ℝ) / 2 ≤
        ((shellEndpointSet seq (s k)).card : ℝ) - 8 := by linarith
    have hquot : (((shellEndpointSet seq (s k)).card : ℝ) - 8) /
        (2 ^ 8 * ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ)) ≥
        ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ) / 2 ^ 9 := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ) *
          ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ) =
          ((shellEndpointSet seq (s k)).card : ℝ) := by
        rw [← Real.rpow_add hcard_pos]; norm_num
      nlinarith
    have h2_ge : (2 : ℝ) ^ ((k + 2 : ℕ) : ℝ) ≤ ((shellEndpointSet seq (s k)).card : ℝ) := by
      rwa [Real.rpow_natCast]
    have hsqrt_ge : (2 : ℝ) ^ ((k + 2 : ℝ) / 2) ≤
        ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ) := by
      calc (2 : ℝ) ^ ((k + 2 : ℝ) / 2)
          = ((2 : ℝ) ^ ((k + 2 : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
        _ ≤ ((shellEndpointSet seq (s k)).card : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2_ge (by norm_num)
    have hlin : (k : ℝ) ≤ (2 : ℝ) ^ ((k + 2 : ℝ) / 2) / 2 ^ 9 := by
      have hexp_ge : (2 : ℝ) ^ (k / 2 + 1) ≤ (2 : ℝ) ^ ((k + 2 : ℝ) / 2) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hdiv : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
        push_cast; linarith
      have hnat_pow : ((k + 9 : ℕ) : ℝ) * 2 ^ 9 ≤ (2 : ℝ) ^ (k / 2 + 1) := by
        have hk30 : 30 ≤ k := by omega
        have hnat : (k + 9) * 2 ^ 9 ≤ 2 ^ (k / 2 + 1) := by
          calc (k + 9) * 2 ^ 9 ≤ 2 ^ (k / 2 - 8) * 2 ^ 9 :=
                Nat.mul_le_mul_right _ (pow_half_sub_ge k hk30)
            _ = 2 ^ (k / 2 + 1) := by rw [← pow_add]; congr 1; omega
        exact_mod_cast hnat
      push_cast at hnat_pow
      linarith
    have hceil : M_top + 1 ≤ (k : ℝ) := by
      have : (Nat.ceil (M_top + 1) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (M_top + 1) ≤ k)
      exact (Nat.le_ceil _).trans this
    linarith
  have hle_top := hk_lower k
  have h_eq_ofReal : (∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar) +
      ∫⁻ x, G_err x ∂haar = ENNReal.ofReal M_top :=
    (ENNReal.ofReal_toReal hsum_lt.ne).symm
  rw [h_eq_ofReal, ENNReal.ofReal_le_ofReal_iff hM_nn] at hle_top
  linarith

/-- Operator-norm negation form of **Theorem 1(b)**. -/
theorem not_bounded_restrictedFejerMaximal_of_not_bddAbove {seq : ℕ → ℕ}
    (hunbdd : ¬∃ C : ℕ, ∀ s : ℕ, (shellEndpointSet seq s).card ≤ C) :
    ¬∃ C : ℝ, ∀ {F : ℕ → CantorDyadicGroup → ℝ}, MemDyadicHardy (1 / 2) F →
      ∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar ≤
        ENNReal.ofReal C * eDyadicHardyQuasiNorm (1 / 2) F := by
  rintro ⟨C, hC⟩
  obtain ⟨F, hF, htop⟩ := exists_memDyadicHardy_not_bounded_restrictedFejerMaximal hunbdd
  have hle := hC hF
  rw [htop] at hle
  have hrhs : ENNReal.ofReal C * eDyadicHardyQuasiNorm (1 / 2) F < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hF.2
  exact not_lt_of_ge hle hrhs

/-- **Corollary 1** (`\label{theorem3}`, sharp repaired form): Let `seq : ℕ → ℕ` satisfy
`∀ k, 1 ≤ seq k`. Then `\widetilde{\sigma}^{\ast,\nabla}` is bounded from `H_{1/2}(G)` to
`L_{1/2}(G)` if and only if the shell sets `shellValues seq s` have uniformly bounded
cardinality across `s : ℕ` and the dyadic variations `dyadicVariation (seq k)` are uniformly
bounded across `k : ℕ`. (See `not_corollary1_pointwise_finite` and the
`Formalization Notes` section of `Papers/arxiv_2302_12997/README.md` for why pointwise shell
finiteness `∀ s, (shellValues seq s).Finite` does not suffice.) -/
theorem bounded_restrictedFejerMaximal_iff {seq : ℕ → ℕ} (hseq : ∀ k, 1 ≤ seq k) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ {F : ℕ → CantorDyadicGroup → ℝ}, MemDyadicHardy (1 / 2) F →
      ∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar ≤
        ENNReal.ofReal C * eDyadicHardyQuasiNorm (1 / 2) F) ↔
      (∃ C₁ : ℕ, ∀ s : ℕ, (shellValues seq s).ncard ≤ C₁) ∧
        (∃ V : ℕ, ∀ k : ℕ, dyadicVariation (seq k) ≤ V) := by
  rw [← bddAbove_card_shellEndpointSet_iff hseq]
  refine ⟨fun ⟨C, _, hC⟩ ↦ ?_, fun ⟨R, hR⟩ ↦ ?_⟩
  · by_contra hunbdd
    exact not_bounded_restrictedFejerMaximal_of_not_bddAbove hunbdd ⟨C, fun hF ↦ hC hF⟩
  · refine ⟨((2 : ℝ) ^ (1 / 2 : ℝ) + 384 * (R : ℝ)) *
      (2 * (9 : ℝ) ^ (1 / 2 : ℝ) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))), ?_,
      fun hF ↦ lintegral_rpow_restrictedFejerMaximal_le hR hF⟩
    have hden : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -(1 / 2 : ℝ) < 0)]
    positivity

/-- Explicit enumeration of `{α_k^s : 1 ≤ s, k < s}` with `1 ≤ seq n` for all `n`, witnessing
non-vacuity of Corollary 3. -/
theorem exists_seq_range_alphaSeq :
    ∃ seq : ℕ → ℕ, (∀ n, 1 ≤ seq n) ∧
      Set.range seq = {m | ∃ s k, 1 ≤ s ∧ k < s ∧ alphaSeq s k = m} := by
  classical
  let S : Set ℕ := {m | ∃ s k, 1 ≤ s ∧ k < s ∧ alphaSeq s k = m}
  have hne : S.Nonempty := ⟨alphaSeq 1 0, 1, 0, le_rfl, zero_lt_one, rfl⟩
  let seq : ℕ → ℕ := fun n ↦ if n ∈ S then n else Classical.choose hne
  refine ⟨seq, fun n ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
  · have hmem : seq n ∈ S := by
      dsimp only [seq]
      split_ifs with hn
      · exact hn
      · exact Classical.choose_spec hne
    obtain ⟨s, k, hs, _, hα⟩ := hmem
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [← hα, alphaSeq_def]
    omega
  · rintro _ ⟨n, rfl⟩
    dsimp only [seq]
    split_ifs with hn
    · exact hn
    · exact Classical.choose_spec hne
  · intro m hm
    refine ⟨m, ?_⟩
    dsimp only [seq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- Explicit enumeration of `{β_k^s : 1 ≤ s, k < s}` with `1 ≤ seq n` for all `n`, witnessing
non-vacuity of Corollary 4. -/
theorem exists_seq_range_betaSeq :
    ∃ seq : ℕ → ℕ, (∀ n, 1 ≤ seq n) ∧
      Set.range seq = {m | ∃ s k, 1 ≤ s ∧ k < s ∧ betaSeq s k = m} := by
  classical
  let S : Set ℕ := {m | ∃ s k, 1 ≤ s ∧ k < s ∧ betaSeq s k = m}
  have hne : S.Nonempty := ⟨betaSeq 1 0, 1, 0, le_rfl, zero_lt_one, rfl⟩
  let seq : ℕ → ℕ := fun n ↦ if n ∈ S then n else Classical.choose hne
  refine ⟨seq, fun n ↦ ?_, Set.Subset.antisymm ?_ ?_⟩
  · have hmem : seq n ∈ S := by
      dsimp only [seq]
      split_ifs with hn
      · exact hn
      · exact Classical.choose_spec hne
    obtain ⟨s, k, hs, hk, hβ⟩ := hmem
    rw [← hβ, betaSeq_def]
    exact Nat.one_le_two_pow.trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.right_mem_Icc.mpr hk.le))
  · rintro _ ⟨n, rfl⟩
    dsimp only [seq]
    split_ifs with hn
    · exact hn
    · exact Classical.choose_spec hne
  · intro m hm
    refine ⟨m, ?_⟩
    dsimp only [seq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- **Corollary 3**: For any enumeration `seq` of
`\{\alpha_k^s = 2^s + \sum_{j=0}^k 2^j : 1 \le s,\, 0 \le k < s\}`, the restricted maximal
operator `\widetilde{\sigma}_4^{\ast,\nabla}` is not bounded from `H_{1/2}(G)` to `L_{1/2}(G)`. -/
theorem not_bounded_restrictedFejerMaximal_alphaSeq {seq : ℕ → ℕ}
    (hseq : Set.range seq = {m | ∃ s k, 1 ≤ s ∧ k < s ∧ alphaSeq s k = m}) :
    ∃ F : ℕ → CantorDyadicGroup → ℝ, MemDyadicHardy (1 / 2) F ∧
      ∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar = ⊤ :=
  exists_memDyadicHardy_not_bounded_restrictedFejerMaximal
    (not_bddAbove_card_shellEndpointSet_alphaSeq hseq)

/-- **Corollary 4**: For any enumeration `seq` of
`\{\beta_k^s = \sum_{j=k}^s 2^j : 1 \le s,\, 0 \le k < s\}`, the restricted maximal operator
`\widetilde{\sigma}_5^{\ast,\nabla}` is not bounded from `H_{1/2}(G)` to `L_{1/2}(G)`. -/
theorem not_bounded_restrictedFejerMaximal_betaSeq {seq : ℕ → ℕ}
    (hseq : Set.range seq = {m | ∃ s k, 1 ≤ s ∧ k < s ∧ betaSeq s k = m}) :
    ∃ F : ℕ → CantorDyadicGroup → ℝ, MemDyadicHardy (1 / 2) F ∧
      ∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar = ⊤ := by
  refine exists_memDyadicHardy_not_bounded_restrictedFejerMaximal fun ⟨C, hC⟩ ↦ ?_
  have h := hC (C + 1)
  rw [card_shellEndpointSet_betaSeq hseq (by omega)] at h
  omega

/-- Disproof of the literal pointwise-finite wording of **Corollary 1**:
an enumeration of `betaSeq` satisfies `∀ n, 1 ≤ seq n`, pointwise finiteness of each shell
`∀ s, (shellValues seq s).Finite`, and uniform variation bound `∀ n, dyadicVariation (seq n) ≤ 4`,
yet `\widetilde{\sigma}^{\ast,\nabla}` is unbounded from `H_{1/2}(G)` to `L_{1/2}(G)`. -/
theorem not_corollary1_pointwise_finite :
    ∃ seq : ℕ → ℕ, (∀ n, 1 ≤ seq n) ∧
      (∀ s : ℕ, (shellValues seq s).Finite) ∧
      (∀ n : ℕ, dyadicVariation (seq n) ≤ 4) ∧
      ¬∃ C : ℝ, ∀ {F : ℕ → CantorDyadicGroup → ℝ}, MemDyadicHardy (1 / 2) F →
        ∫⁻ x, restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ∂haar ≤
          ENNReal.ofReal C * eDyadicHardyQuasiNorm (1 / 2) F := by
  obtain ⟨seq, hpos, hrange⟩ := exists_seq_range_betaSeq
  refine ⟨seq, hpos, fun s ↦ (shellValues_finite_and_ncard_le seq s).1, fun n ↦ ?_, ?_⟩
  · have hn : seq n ∈ Set.range seq := ⟨n, rfl⟩
    rw [hrange] at hn
    obtain ⟨s, k, hs, hk, hβ⟩ := hn
    rw [← hβ]
    exact dyadicVariation_betaSeq_le_four hs hk
  · refine not_bounded_restrictedFejerMaximal_of_not_bddAbove fun ⟨C, hC⟩ ↦ ?_
    have h := hC (C + 1)
    rw [card_shellEndpointSet_betaSeq hrange (by omega)] at h
    omega

/-- **Remark 4** (`\label{theorem50}`, variation bounds): Every index `\alpha_k^s` has dyadic
variation `V(\alpha_k^s) \le 6` and every index `\beta_k^s` has dyadic variation
`V(\beta_k^s) \le 4`. (Together with the single-operator bound `\Vert \sigma_n F \Vert_{H_{1/2}}
\le c V^2(n) \Vert F \Vert_{H_{1/2}}` of Tephnadze 2016, this implies uniform `H_{1/2}`
boundedness of the individual operators `\sigma_{\alpha_k^s}` and `\sigma_{\beta_k^s}`.) -/
theorem dyadicVariation_alphaSeq_and_betaSeq_le {s k : ℕ} (hs : 1 ≤ s) (hk : k < s) :
    dyadicVariation (alphaSeq s k) ≤ 6 ∧ dyadicVariation (betaSeq s k) ≤ 4 :=
  ⟨dyadicVariation_alphaSeq_le_six hs hk, dyadicVariation_betaSeq_le_four hs hk⟩

end Papers.arxiv_2302_12997
