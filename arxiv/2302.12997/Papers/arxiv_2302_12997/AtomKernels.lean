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

public import PaperLib.Analysis.CantorDyadicGroup.DyadicAtomicDecomp
public import Papers.arxiv_2302_12997.KernelEstimates

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricted Maximal Fejér Operator and Atom-Kernel L^{1/2} Bounds

Formalizes the restricted maximal Walsh–Fejér operator `\widetilde{\sigma}^{\ast,\nabla}`,
measurability and `\sigma`-sublinearity on atomic series, the `L^\infty` bound on `1/2`-atoms,
and the off-support `L^{1/2}` estimates for the dyadic atom kernels `atomKernelI` and
`atomKernelII` from Baramidze–Persson–Tephnadze (`arXiv:2302.12997`).
-/

public section

namespace Papers.arxiv_2302_12997

open CantorDyadicGroup Filter Function MeasureTheory Set
open scoped ENNReal NNReal

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

/-! ### 1. Restricted Maximal Walsh–Fejér Operator -/

/-- The restricted maximal Walsh–Fejér operator
`\widetilde{\sigma}^{\ast,\nabla} F(x) = \sup_{k \in \mathbb{N}} |\sigma_{n_k} F(x)|`
in `ℝ≥0∞`. -/
noncomputable def restrictedFejerMaximal (seq : ℕ → ℕ)
    (F : ℕ → CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal |martingaleFejerMean (seq k) F x|

theorem restrictedFejerMaximal_def (seq : ℕ → ℕ)
    (F : ℕ → CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    restrictedFejerMaximal seq F x =
      ⨆ k : ℕ, ENNReal.ofReal |martingaleFejerMean (seq k) F x| := by
  rw [restrictedFejerMaximal]

@[simp] theorem restrictedFejerMaximal_zero (seq : ℕ → ℕ) (x : CantorDyadicGroup) :
    restrictedFejerMaximal seq 0 x = 0 := by
  simp [restrictedFejerMaximal_def]

/-! ### 2. Measurability, Sublinearity, and `L^∞` Bounds for `restrictedFejerMaximal` -/

private theorem measurable_walshFejerMean (n : ℕ) (g : CantorDyadicGroup → ℝ) :
    Measurable (walshFejerMean n g) := by
  have h1 : ∀ m, Measurable (walshPartialSum m g) := fun m ↦ by
    have heq : walshPartialSum m g = fun x ↦ ∑ k ∈ Finset.range m, walshCoeff g k * walsh k x :=
      funext (walshPartialSum_def m g)
    rw [heq]
    exact Finset.measurable_sum _ fun k _ ↦ (measurable_walsh k).const_mul _
  have heq2 : walshFejerMean n g =
      fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, walshPartialSum (k + 1) g x :=
    funext (walshFejerMean_def n g)
  rw [heq2]
  exact (Finset.measurable_sum _ fun k _ ↦ h1 (k + 1)).const_mul _

theorem martingaleFejerMean_atom_eq (n : ℕ) {a : CantorDyadicGroup → ℝ}
    (ha : IsDyadicHardyAtom (1 / 2) a) (x : CantorDyadicGroup) :
    martingaleFejerMean n (fun m y ↦ walshPartialSum (2 ^ m) a y) x = walshFejerMean n a x := by
  have hmart := isDyadicMartingale_walshPartialSum_two_pow ha.integrable
  let m := Nat.log 2 n + 1
  have hnm : n ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide) n).le
  rw [hmart.martingaleFejerMean_eq hnm x, walshFejerMean_def, walshFejerMean_def]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k + 1 ≤ 2 ^ m := (Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans hnm
  rw [walshPartialSum_def, walshPartialSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < 2 ^ m := (Finset.mem_range.mp hj).trans_le hk_lt
  have hj_log : Nat.log 2 j + 1 ≤ m := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [m]
    · exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hj0 hj_lt)
  rw [← martingaleWalshCoeff_walshPartialSum_two_pow ha.integrable j,
    martingaleWalshCoeff_def, hmart.walshCoeff_eq (Nat.lt_pow_succ_log_self (by decide) j) hj_log]

theorem measurable_restrictedFejerMaximal_atom (seq : ℕ → ℕ)
    {a : CantorDyadicGroup → ℝ} (ha : IsDyadicHardyAtom (1 / 2) a) :
    Measurable (fun x ↦
      restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) x ^ (1 / 2 : ℝ)) := by
  refine (Measurable.iSup fun k ↦ ?_).pow_const _
  simp_rw [martingaleFejerMean_atom_eq (seq k) ha]
  exact (measurable_walshFejerMean (seq k) a).norm.ennreal_ofReal

private theorem abs_walshPartialSum_two_pow_half_atom_le
    {a : CantorDyadicGroup → ℝ} (ha : IsDyadicHardyAtom (1 / 2) a)
    (n : ℕ) (x : CantorDyadicGroup) :
    |walshPartialSum (2 ^ n) a x| ≤ (2 : ℝ) ^ (2 * n) := by
  rcases ha with rfl | ⟨M, x₀, _, hsupp, hmean, hbdd⟩
  · have hbound : ∀ y, |walshPartialSum (2 ^ n) (fun _ ↦ (1 : ℝ)) y| ≤ 1 := fun y ↦ by
      rw [walshPartialSum_def]
      calc |∑ k ∈ Finset.range (2 ^ n), walshCoeff (fun _ ↦ (1 : ℝ)) k * walsh k y|
          ≤ ∑ k ∈ Finset.range (2 ^ n), |walshCoeff (fun _ ↦ (1 : ℝ)) k * walsh k y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (2 ^ n), if k = 0 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [walshCoeff_const]; split_ifs with hk <;> simp [hk]
        _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    exact (hbound x).trans (one_le_pow₀ (by norm_num))
  · by_cases hMn : M ≤ n
    · rw [walshPartialSum_eq_integral (IsDyadicHardyAtom.integrable
          (Or.inr ⟨M, x₀, ‹_›, hsupp, hmean, hbdd⟩)) (2 ^ n) x]
      have h2m : (2 : ℝ) ^ ((M : ℝ) / (1 / 2 : ℝ)) = (2 : ℝ) ^ (2 * M) := by
        rw [div_div_eq_mul_div, div_one, show (M : ℝ) * 2 = ((2 * M : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hint_le : |∫ t, a t * dirichletKernel (2 ^ n) (x + t) ∂haar| ≤
          ∫ t, (2 : ℝ) ^ (2 * n) * |dirichletKernel (2 ^ n) (x + t)| ∂haar := by
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_)
        · have hcos : IsCosetConst n (fun t ↦ |dirichletKernel (2 ^ n) (x + t)|) :=
            isCosetConst_iff_add_dyadicSubgroup.mpr fun t h hh ↦ by
              rw [← add_assoc]
              congr 1
              exact isCosetConst_iff_add_dyadicSubgroup.mp
                (isCosetConst_dirichletKernel le_rfl) (x + t) hh
          exact hcos.integrable.const_mul _
        · refine Filter.Eventually.of_forall fun t ↦ ?_
          dsimp only
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact (hbdd t).trans (h2m ▸ pow_le_pow_right₀ (by norm_num) (by omega))
      refine hint_le.trans ?_
      rw [integral_const_mul]
      have hker_int : ∫ t, |dirichletKernel (2 ^ n) (x + t)| ∂haar ≤ 1 := by
        have htrans : ∫ t, |dirichletKernel (2 ^ n) (x + t)| ∂haar =
            ∫ u, |dirichletKernel (2 ^ n) u| ∂haar :=
          integral_add_left_eq_self (fun u ↦ |dirichletKernel (2 ^ n) u|) x
        have hker : ∀ u, |dirichletKernel (2 ^ n) u| =
            (dyadicSubgroup n : Set CantorDyadicGroup).indicator (fun _ ↦ (2 : ℝ) ^ n) u :=
          fun u ↦ by rw [dirichletKernel_two_pow]; split_ifs with hu <;> simp [hu]
        rw [htrans]; simp_rw [hker]
        rw [integral_indicator (measurableSet_dyadicSubgroup n), setIntegral_const, smul_eq_mul,
          ← dyadicFirstCoset_def, haarReal_dyadicFirstCoset, ← mul_pow,
          inv_mul_cancel₀ two_ne_zero, one_pow]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * n)]
    · have hzero : walshPartialSum (2 ^ n) a x = 0 := by
        rw [walshPartialSum_def]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < 2 ^ M := (Finset.mem_range.mp hj).trans
          (Nat.pow_lt_pow_right (by omega) (by omega))
        have hcoeff0 : walshCoeff a j = 0 := by
          rw [walshCoeff_def]
          have hsupp_eq : ∫ t, a t * walsh j t ∂haar =
              ∫ t in dyadicCoset M x₀, a t * walsh j t ∂haar := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
            simp [hsupp t ht]
          rw [hsupp_eq, setIntegral_congr_fun (measurableSet_dyadicCoset M x₀)
            (fun t ht ↦ by rw [isCosetConst_walsh hj_lt ht]), integral_mul_const, hmean, zero_mul]
        rw [hcoeff0, zero_mul]
      rw [hzero, abs_zero]; positivity

private theorem summable_abs_of_summable_half {c : ℕ → ℝ}
    (hc : Summable (fun k ↦ |c k| ^ (1 / 2 : ℝ))) : Summable (fun k ↦ |c k|) := by
  refine Summable.of_norm_bounded_eventually (g := fun k ↦ |c k| ^ (1 / 2 : ℝ)) hc ?_
  filter_upwards [hc.tendsto_cofinite_zero.eventually (Iic_mem_nhds zero_lt_one)] with k hk
  rw [Real.norm_eq_abs, abs_abs]
  have hle1 : |c k| ≤ 1 := by
    by_contra hgt; push Not at hgt
    linarith [Real.one_lt_rpow hgt (by norm_num : (0 : ℝ) < 1 / 2)]
  rcases eq_or_ne (c k) 0 with hck | hck
  · simp [hck]
  · simpa using
      Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hck) hle1 (by norm_num : (1 / 2 : ℝ) ≤ 1)

private theorem hasSum_martingaleFejerMean (m : ℕ) {c : ℕ → ℝ}
    {a : ℕ → CantorDyadicGroup → ℝ} {F : ℕ → CantorDyadicGroup → ℝ}
    (ha : ∀ k, IsDyadicHardyAtom (1 / 2) (a k))
    (hc : Summable (fun k ↦ |c k|))
    (hF_sum : ∀ n x, HasSum (fun k ↦ c k * walshPartialSum (2 ^ n) (a k) x) (F n x))
    (x : CantorDyadicGroup) :
    HasSum (fun k ↦ c k * martingaleFejerMean m (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x)
      (martingaleFejerMean m F x) := by
  have hcoeff : ∀ j, HasSum
      (fun k ↦ c k * martingaleWalshCoeff (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) j)
      (martingaleWalshCoeff F j) := fun j ↦ by
    let r := Nat.log 2 j + 1
    have hint_atom : ∀ k, Integrable
        (fun y ↦ c k * (walshPartialSum (2 ^ r) (a k) y * walsh j y)) haar := fun k ↦
      ((((isDyadicMartingale_walshPartialSum_two_pow (ha k).integrable).integrable r).bdd_mul
        (measurable_walsh j).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_walsh])).const_mul
        (c k)).congr (Filter.Eventually.of_forall fun y ↦ by ring)
    have hdom_summ : Summable fun k ↦ |c k| * (2 : ℝ) ^ (2 * r) := hc.mul_right _
    have hterm_summ : Summable fun k ↦
        c k * martingaleWalshCoeff (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) j := by
      refine Summable.of_norm_bounded hdom_summ fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, martingaleWalshCoeff_def, walshCoeff_def]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∫ y, walshPartialSum (2 ^ r) (a k) y * walsh j y ∂haar|
          ≤ ∫ y, |walshPartialSum (2 ^ r) (a k) y * walsh j y| ∂haar :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _y, (2 : ℝ) ^ (2 * r) ∂haar :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun y ↦ by
                dsimp only
                rw [abs_mul, abs_walsh, mul_one]
                exact abs_walshPartialSum_two_pow_half_atom_le (ha k) r y)
        _ = (2 : ℝ) ^ (2 * r) := by
            rw [integral_const, smul_eq_mul, Measure.real,
              show haar (Set.univ : Set CantorDyadicGroup) = 1 from by
                simp,
              ENNReal.toReal_one, one_mul]
    have hint := tendsto_integral_of_dominated_convergence
      (F := fun N y ↦ ∑ k ∈ Finset.range N, c k * (walshPartialSum (2 ^ r) (a k) y * walsh j y))
      (fun _ ↦ ∑' k, |c k| * (2 : ℝ) ^ (2 * r))
      (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
        (hint_atom k).aestronglyMeasurable)
      (integrable_const _)
      (fun N ↦ Filter.Eventually.of_forall fun y ↦ by
        refine (norm_sum_le (Finset.range N) _).trans ?_
        calc ∑ k ∈ Finset.range N, ‖c k * (walshPartialSum (2 ^ r) (a k) y * walsh j y)‖
            ≤ ∑ k ∈ Finset.range N, |c k| * (2 : ℝ) ^ (2 * r) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_walsh, mul_one]
              exact mul_le_mul_of_nonneg_left
                (abs_walshPartialSum_two_pow_half_atom_le (ha k) r y) (abs_nonneg _)
          _ ≤ ∑' k, |c k| * (2 : ℝ) ^ (2 * r) :=
              hdom_summ.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
      (Filter.Eventually.of_forall fun y ↦ by
        have hmul : HasSum (fun k ↦ c k * (walshPartialSum (2 ^ r) (a k) y * walsh j y))
            (F r y * walsh j y) := by
          simpa [mul_assoc] using (hF_sum r y).mul_right (walsh j y)
        exact hmul.tendsto_sum_nat)
    rw [hterm_summ.hasSum_iff_tendsto_nat, martingaleWalshCoeff_def, walshCoeff_def]
    refine hint.congr fun N ↦ ?_
    have hint_N : ∀ N, Integrable (fun y ↦ ∑ i ∈ Finset.range N,
        c i * (walshPartialSum (2 ^ r) (a i) y * walsh j y)) haar := by
      intro N
      induction N with
      | zero => simp
      | succ m ihm =>
        simp only [Finset.sum_range_succ]
        exact ihm.add (hint_atom m)
    have hint_eq : ∀ M, (∫ y, ∑ i ∈ Finset.range M,
        c i * (walshPartialSum (2 ^ r) (a i) y * walsh j y) ∂haar) =
        ∑ i ∈ Finset.range M,
          c i * martingaleWalshCoeff (fun n y ↦ walshPartialSum (2 ^ n) (a i) y) j := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        simp only [Finset.sum_range_succ]
        rw [integral_add (hint_N m) (hint_atom m), ih]
        congr 1
        rw [martingaleWalshCoeff_def, walshCoeff_def, ← integral_const_mul]
    exact hint_eq N
  have hps : ∀ i, HasSum
      (fun k ↦ c k * martingalePartialSum (i + 1) (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x)
      (martingalePartialSum (i + 1) F x) := fun i ↦ by
    simp_rw [martingalePartialSum_def, Finset.mul_sum]
    exact hasSum_sum fun j _ ↦ by simpa [mul_assoc] using (hcoeff j).mul_right (walsh j x)
  simp_rw [martingaleFejerMean_def, Finset.mul_sum]
  exact hasSum_sum fun i _ ↦ by simpa [mul_left_comm] using (hps i).mul_left ((m : ℝ)⁻¹)

theorem ennreal_rpow_half_finset_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞) :
    (∑ i ∈ s, u i) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ s, u i ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow (u a) (∑ k ∈ s, u k) (by norm_num) (by norm_num)).trans
      (add_le_add_right ih _)

theorem restrictedFejerMaximal_sublinear (seq : ℕ → ℕ)
    (c : ℕ → ℝ) (a : ℕ → CantorDyadicGroup → ℝ) (F : ℕ → CantorDyadicGroup → ℝ)
    (ha : ∀ k, IsDyadicHardyAtom (1 / 2) (a k))
    (hc : Summable (fun k ↦ |c k| ^ (1 / 2 : ℝ)))
    (hF_sum : ∀ n x, HasSum (fun k ↦ c k * walshPartialSum (2 ^ n) (a k) x) (F n x))
    (x : CantorDyadicGroup) :
    restrictedFejerMaximal seq F x ^ (1 / 2 : ℝ) ≤
      ∑' k, ENNReal.ofReal (|c k| ^ (1 / 2 : ℝ)) *
        restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x ^ (1 / 2 : ℝ) := by
  have hc_abs : Summable (fun k ↦ |c k|) := summable_abs_of_summable_half hc
  have hmax : restrictedFejerMaximal seq F x ≤ ∑' k, ENNReal.ofReal |c k| *
      restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x := by
    refine iSup_le fun m ↦ ?_
    have hsum_m := hasSum_martingaleFejerMean (seq m) ha hc_abs hF_sum x
    have hnorm := hsum_m.summable.norm
    have habs : |martingaleFejerMean (seq m) F x| ≤ ∑' k, |c k| *
        |martingaleFejerMean (seq m) (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x| := by
      rw [← hsum_m.tsum_eq]
      simpa [Real.norm_eq_abs, abs_mul] using norm_tsum_le_tsum_norm hnorm
    have hnn : Summable (fun k ↦ |c k| *
        |martingaleFejerMean (seq m) (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x|) := by
      simpa [Real.norm_eq_abs, abs_mul] using hnorm
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hnn]
    refine tsum_le_tsum fun k ↦ ?_
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (le_iSup (fun j ↦ ENNReal.ofReal
        |martingaleFejerMean (seq j) (fun n y ↦ walshPartialSum (2 ^ n) (a k) y) x|) m)
      zero_le
  have htsum_half : ∀ u : ℕ → ℝ≥0∞, (∑' k, u k) ^ (1 / 2 : ℝ) ≤ ∑' k, u k ^ (1 / 2 : ℝ) := by
    intro u
    rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
    exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
      (iSup_le fun s ↦ (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr
        ((ennreal_rpow_half_finset_sum_le s u).trans
          (le_iSup (fun t : Finset ℕ ↦ ∑ k ∈ t, u k ^ (1 / 2 : ℝ)) s)))
  refine (ENNReal.rpow_le_rpow hmax (by norm_num)).trans ((htsum_half _).trans (tsum_le_tsum ?_))
  intro k
  dsimp only
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]

theorem restrictedFejerMaximal_atom_le (seq : ℕ → ℕ)
    {a : CantorDyadicGroup → ℝ} (ha : IsDyadicHardyAtom (1 / 2) a)
    {B : ℝ} (hbdd : ∀ y, |a y| ≤ B) (x : CantorDyadicGroup) :
    restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) x ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((2 * B) ^ (1 / 2 : ℝ)) := by
  have hB : 0 ≤ B := (abs_nonneg (a x)).trans (hbdd x)
  have hle : restrictedFejerMaximal seq (fun n y ↦ walshPartialSum (2 ^ n) a y) x ≤
      ENNReal.ofReal (2 * B) := iSup_le fun k ↦ by
    rw [martingaleFejerMean_atom_eq (seq k) ha x]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_ne (seq k) 0 with h0 | hne
    · rw [h0, walshFejerMean_zero, abs_zero]; positivity
    · exact abs_walshFejerMean_le_of_bdd ha.integrable hB hbdd (Nat.pos_of_ne_zero hne) x
  refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-! ### 3. Off-Support `1/2`-Atom Estimate -/

theorem integrable_dirichlet_shift (k : ℕ) (z : CantorDyadicGroup) :
    Integrable (fun t ↦ dirichletKernel (2 ^ k) (z + t)) haar := by
  have hcos : IsCosetConst k (fun t ↦ dirichletKernel (2 ^ k) (z + t)) :=
    isCosetConst_iff_add_dyadicSubgroup.mpr fun t h hh ↦ by
      rw [← add_assoc]
      exact isCosetConst_iff_add_dyadicSubgroup.mp
        (isCosetConst_dirichletKernel le_rfl) (z + t) hh
  exact hcos.integrable

private theorem integrable_fejer_shift (k : ℕ) (z : CantorDyadicGroup) :
    Integrable (fun t ↦ fejerKernel (2 ^ k) (z + t)) haar := by
  have hcos : IsCosetConst k (fun t ↦ fejerKernel (2 ^ k) (z + t)) :=
    isCosetConst_iff_add_dyadicSubgroup.mpr fun t h hh ↦ by
      rw [← add_assoc]
      exact isCosetConst_iff_add_dyadicSubgroup.mp (isCosetConst_fejerKernel le_rfl) (z + t) hh
  exact hcos.integrable

theorem integrable_finset_sum_shift {ι : Type*} (s : Finset ι)
    {f : ι → CantorDyadicGroup → ℝ} (hf : ∀ i ∈ s, Integrable (f i) haar) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) haar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem two_pow_mul_setIntegral_dyadicSubgroup_le_of_bdd (M : ℕ)
    {g : CantorDyadicGroup → ℝ} (hg : Integrable g haar) {C : ℝ}
    (hpt : ∀ t ∈ (dyadicSubgroup M : Set CantorDyadicGroup), g t ≤ C) :
    (2 : ℝ) ^ M * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), g t ∂haar ≤ C := by
  have hint := setIntegral_mono_on hg.integrableOn
    (integrableOn_const (hs := measure_ne_top haar _)) (measurableSet_dyadicSubgroup M) hpt
  rw [setIntegral_const, smul_eq_mul, ← dyadicFirstCoset_def, haarReal_dyadicFirstCoset] at hint
  calc (2 : ℝ) ^ M * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), g t ∂haar
      ≤ (2 : ℝ) ^ M * ((2 : ℝ)⁻¹ ^ M * C) := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = C := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]

/-- The dyadic-shifted Fejér atom kernel `2^{M + α} ∫_{I_M} K_{2^α}(z + t) dt` (`|z|` regime). -/
noncomputable def atomKernelI (M α : ℕ) (z : CantorDyadicGroup) : ℝ :=
  (2 : ℝ) ^ M * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
    (2 : ℝ) ^ α * fejerKernel (2 ^ α) (z + t) ∂haar

theorem atomKernelI_def (M α : ℕ) (z : CantorDyadicGroup) :
    atomKernelI M α z = (2 : ℝ) ^ M * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
      (2 : ℝ) ^ α * fejerKernel (2 ^ α) (z + t) ∂haar := by
  rw [atomKernelI]

/-- The dyadic-shifted Dirichlet sum kernel `2^{M + α} ∫_{I_M} ∑_{r=α}^{M-1} D_{2^r}(z + t) dt`. -/
noncomputable def atomKernelII (M α : ℕ) (z : CantorDyadicGroup) : ℝ :=
  (2 : ℝ) ^ M * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
    (2 : ℝ) ^ α * ∑ r ∈ Finset.Ico α M, dirichletKernel (2 ^ r) (z + t) ∂haar

theorem atomKernelII_def (M α : ℕ) (z : CantorDyadicGroup) :
    atomKernelII M α z = (2 : ℝ) ^ M * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
      (2 : ℝ) ^ α * ∑ r ∈ Finset.Ico α M, dirichletKernel (2 ^ r) (z + t) ∂haar := by
  rw [atomKernelII]

theorem atomKernelI_nonneg (M α : ℕ) (z : CantorDyadicGroup) : 0 ≤ atomKernelI M α z :=
  mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_dyadicSubgroup M) fun _ _ ↦
    mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg α _))

theorem atomKernelII_nonneg (M α : ℕ) (z : CantorDyadicGroup) : 0 ≤ atomKernelII M α z :=
  mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_dyadicSubgroup M) fun _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦
      dirichletKernel_two_pow_nonneg r _))

private theorem fejerKernel_two_pow_of_not_mem {n : ℕ} {x : CantorDyadicGroup}
    (h1 : x ∉ dyadicSubgroup n)
    (h2 : ¬∃ t < n, x ∈ dyadicCoset n (ofSeq fun i ↦ if i = t then 1 else 0)) :
    fejerKernel (2 ^ n) x = 0 := by
  rw [fejerKernel_two_pow]
  split_ifs; rfl

private theorem add_dyadicSubgroup_mem_shellPairCoset {M k l : ℕ} (hkl : k < l) (hlM : l < M)
    {z t : CantorDyadicGroup} (hz : z ∈ shellPairCoset k l)
    (ht : t ∈ dyadicSubgroup M) : z + t ∈ shellPairCoset k l := by
  obtain ⟨hzk, hzl, hz0⟩ := (mem_shellPairCoset_iff hkl).mp hz
  have ht_lt : ∀ i ≤ l, t i = 0 := fun i hil ↦ mem_dyadicSubgroup_iff.mp ht i (by omega)
  exact (mem_shellPairCoset_iff hkl).mpr
    ⟨by simp [hzk, ht_lt k hkl.le], by simp [hzl, ht_lt l le_rfl],
      fun i hil hik hil' ↦ by simp [hz0 i hil hik hil', ht_lt i hil]⟩

private theorem add_dyadicSubgroup_mem_shellSingleCoset {M k : ℕ} (hkM : k < M)
    {z t : CantorDyadicGroup} (hz : z ∈ shellSingleCoset M k)
    (ht : t ∈ dyadicSubgroup M) : z + t ∈ shellSingleCoset M k := by
  obtain ⟨hzk, hz0⟩ := (mem_shellSingleCoset_iff hkM).mp hz
  have ht_lt : ∀ i < M, t i = 0 := fun i hi ↦ mem_dyadicSubgroup_iff.mp ht i hi
  exact (mem_shellSingleCoset_iff hkM).mpr
    ⟨by simp [hzk, ht_lt k hkM], fun i hi hik ↦ by simp [hz0 i hi hik, ht_lt i hi]⟩

private theorem atomKernelI_eq_zero_of_shellPair {M k l α : ℕ} (hkl : k < l) (hlM : l < M)
    (hlα : l < α) {z : CantorDyadicGroup} (hz : z ∈ shellPairCoset k l) :
    atomKernelI M α z = 0 := by
  rw [atomKernelI]
  suffices h : ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
      (2 : ℝ) ^ α * fejerKernel (2 ^ α) (z + t) ∂haar = 0 by rw [h, mul_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  obtain ⟨hxk, hxl, _⟩ := (mem_shellPairCoset_iff hkl).mp
    (add_dyadicSubgroup_mem_shellPairCoset hkl hlM hz ht)
  have hker : fejerKernel (2 ^ α) (z + t) = 0 := by
    refine fejerKernel_two_pow_of_not_mem (fun hsub ↦ ?_) ?_
    · have := mem_dyadicSubgroup_iff.mp hsub k (hkl.trans hlα); simp [hxk] at this
    · rintro ⟨r, _, hxr⟩
      by_cases hrk : r = k
      · subst hrk; have := mem_dyadicCoset_iff.mp hxr l hlα; simp [hxl, hkl.ne'] at this
      · have := mem_dyadicCoset_iff.mp hxr k (hkl.trans hlα); simp [hxk, Ne.symm hrk] at this
  rw [hker, mul_zero]

private theorem atomKernelI_le_of_shellPair_mid {M k l α : ℕ} (hkl : k < l) (hlM : l < M)
    (hkα : k < α) (hαl : α ≤ l) {z : CantorDyadicGroup} (hz : z ∈ shellPairCoset k l) :
    atomKernelI M α z ≤ (2 : ℝ) ^ (α + k) := by
  refine two_pow_mul_setIntegral_dyadicSubgroup_le_of_bdd M
    ((integrable_fejer_shift α z).const_mul _) fun t ht ↦ ?_
  obtain ⟨hxk, _, hx0⟩ := (mem_shellPairCoset_iff hkl).mp
    (add_dyadicSubgroup_mem_shellPairCoset hkl hlM hz ht)
  have hxcos : z + t ∈ dyadicCoset α (ofSeq fun i ↦ if i = k then 1 else 0) :=
    mem_dyadicCoset_iff.mpr fun i hi ↦ by
      simp only [ofSeq_apply]
      split_ifs with hik
      · subst hik; exact hxk
      · exact hx0 i (hi.trans_le hαl).le hik (by omega)
  rw [fejerKernel_two_pow_of_mem_dyadicCoset_single hkα hxcos, pow_add]
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ α * (2 : ℝ) ^ k by positivity]

private theorem atomKernelI_le_of_le_firstNonzero {M k α : ℕ} (hkM : k < M) (hαk : α ≤ k)
    {z : CantorDyadicGroup} (hz : ∀ i < k, z i = 0) :
    atomKernelI M α z ≤ (2 : ℝ) ^ (2 * α) := by
  refine two_pow_mul_setIntegral_dyadicSubgroup_le_of_bdd M
    ((integrable_fejer_shift α z).const_mul _) fun t ht ↦ ?_
  have hxsub : z + t ∈ dyadicSubgroup α := mem_dyadicSubgroup_iff.mpr fun i hi ↦ by
    have hti : t i = 0 := mem_dyadicSubgroup_iff.mp ht i (by omega)
    simp [hz i (hi.trans_le hαk), hti]
  rw [fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub, two_mul, pow_add]
  have hle : ((2 : ℝ) ^ α + 1) / 2 ≤ (2 : ℝ) ^ α := by
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ α by exact one_le_pow₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private theorem atomKernelI_le_of_shellSingle_hi {M k α : ℕ} (hkM : k < M) (hkα : k < α)
    {z : CantorDyadicGroup} (hz : z ∈ shellSingleCoset M k) :
    atomKernelI M α z ≤ (2 : ℝ) ^ (min α M + k) := by
  rcases le_or_gt α M with hαM | hMα
  · rw [min_eq_left hαM]
    refine two_pow_mul_setIntegral_dyadicSubgroup_le_of_bdd M
      ((integrable_fejer_shift α z).const_mul _) fun t ht ↦ ?_
    obtain ⟨hxk, hx0⟩ := (mem_shellSingleCoset_iff hkM).mp
      (add_dyadicSubgroup_mem_shellSingleCoset hkM hz ht)
    have hxcos : z + t ∈ dyadicCoset α (ofSeq fun i ↦ if i = k then 1 else 0) :=
      mem_dyadicCoset_iff.mpr fun i hi ↦ by
        simp only [ofSeq_apply]
        split_ifs with hik
        · subst hik; exact hxk
        · exact hx0 i (hi.trans_le hαM) hik
    rw [fejerKernel_two_pow_of_mem_dyadicCoset_single hkα hxcos, pow_add]
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ α * (2 : ℝ) ^ k by positivity]
  · rw [min_eq_right hMα.le, atomKernelI]
    obtain ⟨hzk, hz0⟩ := (mem_shellSingleCoset_iff hkM).mp hz
    let w : CantorDyadicGroup := ofSeq fun i ↦ if i < M then 0 else z i
    have hcos_sub : dyadicCoset α w ⊆ (dyadicSubgroup M : Set CantorDyadicGroup) :=
      (dyadicCoset_antitone w hMα.le).trans fun t ht ↦
        mem_dyadicSubgroup_iff.mpr fun i hi ↦ by
          have h1 := mem_dyadicCoset_iff.mp ht i hi
          simp only [w, ofSeq_apply, hi, ↓reduceIte] at h1; exact h1
    have hpt : ∀ t ∈ (dyadicSubgroup M : Set CantorDyadicGroup),
        (2 : ℝ) ^ α * fejerKernel (2 ^ α) (z + t) ≤
          (dyadicCoset α w).indicator (fun _ ↦ (2 : ℝ) ^ (α + k)) t := fun t ht ↦ by
      by_cases htw : t ∈ dyadicCoset α w
      · rw [indicator_of_mem htw]
        have hxcos : z + t ∈ dyadicCoset α (ofSeq fun i ↦ if i = k then 1 else 0) :=
          mem_dyadicCoset_iff.mpr fun i hi ↦ by
            simp only [ofSeq_apply, CantorDyadicGroup.add_apply]
            by_cases hiM : i < M
            · have hti : t i = 0 := mem_dyadicSubgroup_iff.mp ht i hiM
              split_ifs with hik
              · subst hik; simp [hzk, hti]
              · simp [hz0 i hiM hik, hti]
            · have hti := mem_dyadicCoset_iff.mp htw i hi
              simp only [w, ofSeq_apply, hiM, ↓reduceIte] at hti
              have hik : i ≠ k := by omega
              simp only [hik, ↓reduceIte, hti]
              rcases zmod2_cases (z i) with hzi | hzi <;>
                simp [hzi, show (1 : ZMod 2) + 1 = 0 by decide]
        rw [fejerKernel_two_pow_of_mem_dyadicCoset_single hkα hxcos, pow_add]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ α * (2 : ℝ) ^ k by positivity]
      · rw [indicator_of_notMem htw]
        have hker0 : fejerKernel (2 ^ α) (z + t) = 0 := by
          refine fejerKernel_two_pow_of_not_mem (fun hsub ↦ ?_) ?_
          · have := mem_dyadicSubgroup_iff.mp hsub k (hkM.trans hMα)
            have htk : t k = 0 := mem_dyadicSubgroup_iff.mp ht k hkM
            simp [hzk, htk] at this
          · rintro ⟨r, _, hxr⟩
            have hrk : r = k := by
              by_contra hrne
              have := mem_dyadicCoset_iff.mp hxr k (hkM.trans hMα)
              have htk : t k = 0 := mem_dyadicSubgroup_iff.mp ht k hkM
              simp [hzk, htk, Ne.symm hrne] at this
            subst hrk
            refine htw (mem_dyadicCoset_iff.mpr fun i hi ↦ ?_)
            simp only [w, ofSeq_apply]
            split_ifs with hiM
            · exact mem_dyadicSubgroup_iff.mp ht i hiM
            · have h1 := mem_dyadicCoset_iff.mp hxr i hi
              have hik : i ≠ r := by omega
              simp only [CantorDyadicGroup.add_apply, ofSeq_apply, hik, ↓reduceIte] at h1
              rcases zmod2_cases (z i) with hzi | hzi <;>
                rcases zmod2_cases (t i) with hti | hti <;>
                simp_all [show (1 : ZMod 2) + 1 = 0 by decide]
        rw [hker0, mul_zero]
    have hint := setIntegral_mono_on
      ((integrable_fejer_shift α z).const_mul _).integrableOn
      ((integrableOn_const (hs := measure_ne_top haar _)).indicator
        (measurableSet_dyadicCoset α w))
      (measurableSet_dyadicSubgroup M) hpt
    rw [setIntegral_indicator (measurableSet_dyadicCoset α w),
      inter_eq_right.mpr hcos_sub, setIntegral_const, smul_eq_mul, haarReal_dyadicCoset] at hint
    calc (2 : ℝ) ^ M * ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
          (2 : ℝ) ^ α * fejerKernel (2 ^ α) (z + t) ∂haar
        ≤ (2 : ℝ) ^ M * ((2 : ℝ)⁻¹ ^ α * (2 : ℝ) ^ (α + k)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = (2 : ℝ) ^ (M + k) := by
          rw [pow_add (2 : ℝ) α k, ← mul_assoc ((2 : ℝ)⁻¹ ^ α), ← mul_pow,
            inv_mul_cancel₀ two_ne_zero, one_pow, one_mul, ← pow_add]

private theorem atomKernelII_eq_zero_of_lt {M k α : ℕ} (hkα : k < α)
    {z : CantorDyadicGroup} (hzk : z k = 1) (hkM : k < M) :
    atomKernelII M α z = 0 := by
  rw [atomKernelII]
  suffices h : ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup),
      (2 : ℝ) ^ α * ∑ r ∈ Finset.Ico α M, dirichletKernel (2 ^ r) (z + t) ∂haar = 0 by
    rw [h, mul_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hsum0 : ∑ r ∈ Finset.Ico α M, dirichletKernel (2 ^ r) (z + t) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hαr := (Finset.mem_Ico.mp hr).1
    rw [dirichletKernel_two_pow]
    refine ite_eq_right_iff.mpr fun hsub ↦ ?_
    have := mem_dyadicSubgroup_iff.mp hsub k (by omega)
    have htk : t k = 0 := mem_dyadicSubgroup_iff.mp ht k hkM
    simp [hzk, htk] at this
  rw [hsum0, mul_zero]

private theorem atomKernelII_le_of_le {M k α : ℕ} (hkM : k < M) (hαk : α ≤ k)
    {z : CantorDyadicGroup} (hzk : z k = 1) (hz0 : ∀ i < k, z i = 0) :
    atomKernelII M α z ≤ (2 : ℝ) ^ (α + k + 1) := by
  refine two_pow_mul_setIntegral_dyadicSubgroup_le_of_bdd M
    ((integrable_finset_sum_shift (Finset.Ico α M) fun r _ ↦
      integrable_dirichlet_shift r z).const_mul _) fun t _ ↦ ?_
  have hsplit : Finset.Ico α M = Finset.Icc α k ∪ Finset.Ico (k + 1) M := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc α k) (Finset.Ico (k + 1) M) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhi0 : ∑ r ∈ Finset.Ico (k + 1) M, dirichletKernel (2 ^ r) (z + t) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hkr := (Finset.mem_Ico.mp hr).1
    rw [dirichletKernel_two_pow]
    refine ite_eq_right_iff.mpr fun hsub ↦ ?_
    have := mem_dyadicSubgroup_iff.mp hsub k (by omega)
    have htk : t k = 0 := mem_dyadicSubgroup_iff.mp ‹t ∈ dyadicSubgroup M› k hkM
    simp [hzk, htk] at this
  have hlo_le : ∑ r ∈ Finset.Icc α k, dirichletKernel (2 ^ r) (z + t) ≤ (2 : ℝ) ^ (k + 1) := by
    have hsub : Finset.Icc α k ⊆ Finset.range (k + 1) := fun r hr ↦ by
      simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
    calc ∑ r ∈ Finset.Icc α k, dirichletKernel (2 ^ r) (z + t)
        ≤ ∑ r ∈ Finset.range (k + 1), dirichletKernel (2 ^ r) (z + t) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦
            dirichletKernel_two_pow_nonneg r _
      _ = ∑ r ∈ Finset.range (k + 1), (2 : ℝ) ^ r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
          have hsub_r : z + t ∈ dyadicSubgroup r := mem_dyadicSubgroup_iff.mpr fun i hi ↦ by
            have hti : t i = 0 := mem_dyadicSubgroup_iff.mp ‹t ∈ dyadicSubgroup M› i (by omega)
            simp [hz0 i (hi.trans_le hrk), hti]
          rw [dirichletKernel_two_pow, ite_eq_left_iff.mpr fun h ↦ absurd hsub_r h]
      _ ≤ (2 : ℝ) ^ (k + 1) := by
          have hsum : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), (2 : ℝ) ^ r = (2 : ℝ) ^ (n + 1) - 1 := by
            intro n
            induction n with
            | zero => norm_num
            | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
          linarith [hsum k]
  have hpow : (2 : ℝ) ^ (α + k + 1) = (2 : ℝ) ^ α * (2 : ℝ) ^ (k + 1) := by
    rw [← pow_add, show α + (k + 1) = α + k + 1 by omega]
  rw [hhi0, add_zero, hpow]
  exact mul_le_mul_of_nonneg_left hlo_le (by positivity)

private theorem geom_sum_inv_two_le (N : ℕ) :
    ∑ i ∈ Finset.range N, (2 : ℝ)⁻¹ ^ i ≤ 2 := by
  have hmul := geom_sum_mul_neg ((2 : ℝ)⁻¹) N
  have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
  linarith

theorem geom_sum_half_rpow_le (N : ℕ) :
    ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i ≤ 4 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  have hr_sq : r ^ 2 = 1 / 2 := by
    rw [← Real.rpow_natCast]
    simp only [r, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr_lt : r < 3 / 4 := by nlinarith
  have hmul := geom_sum_mul_neg r N
  have hrN : 0 ≤ r ^ N := pow_nonneg hr_nn N
  nlinarith

private theorem two_pow_half_mul_inv_pow_eq {a b : ℕ} (ha2b : a ≤ 2 * b) :
    (2 : ℝ) ^ ((a : ℝ) / 2) * (2 : ℝ)⁻¹ ^ b =
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * b - a) := by
  have hcast : (a : ℝ) / 2 - (b : ℝ) = -((1 / 2 : ℝ) * ((2 * b - a : ℕ) : ℝ)) := by
    rw [Nat.cast_sub ha2b, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [← Real.rpow_natCast, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
    ← Real.rpow_add (by norm_num), ← sub_eq_add_neg, hcast, ← neg_mul,
    ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (by norm_num), mul_comm]

private theorem sum_Ico_inv_two_pow_succ_le (a b : ℕ) :
    ∑ l ∈ Finset.Ico a b, (2 : ℝ)⁻¹ ^ (l + 1) ≤ (2 : ℝ)⁻¹ ^ a := by
  rcases le_or_gt b a with hba | hab
  · simp [Finset.Ico_eq_empty_of_le hba]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hab
    have hbij : ∑ l ∈ Finset.Ico a b, (2 : ℝ)⁻¹ ^ (l + 1) =
        ∑ i ∈ Finset.range (d + 1), (2 : ℝ)⁻¹ ^ a * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i := by
      refine Finset.sum_bij (fun l _ ↦ l - a)
        (fun l hl ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by simp only [Finset.mem_Ico] at hl₁ hl₂; omega)
        (fun i hi ↦ ⟨a + i, by simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega,
          by omega⟩)
        (fun l hl ↦ by
          have hla := (Finset.mem_Ico.mp hl).1
          rw [← pow_succ, ← pow_add]; congr 1; omega)
    rw [hbij, ← Finset.mul_sum]
    have h2 := geom_sum_inv_two_le (d + 1)
    nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ a by positivity]

private theorem sum_image_rpow_le_four {α : Type*} (s : Finset α)
    (f : α → ℕ) (N : ℕ) (hf_lt : ∀ x ∈ s, f x < N)
    (hf_inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    ∑ x ∈ s, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (f x) ≤ 4 := by
  classical
  let r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_nn : 0 ≤ r := by positivity
  calc ∑ x ∈ s, r ^ (f x)
      = ∑ i ∈ s.image f, r ^ i := (Finset.sum_image hf_inj).symm
    _ ≤ ∑ i ∈ Finset.range N, r ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_range.mpr (hf_lt x hx))
          (fun _ _ _ ↦ pow_nonneg hr_nn _)
    _ ≤ 4 := geom_sum_half_rpow_le N

private theorem sum_range_half_rpow_mid_le (u : ℕ) :
    ∑ k ∈ Finset.range u, (2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u ≤ 4 := by
  calc ∑ k ∈ Finset.range u, (2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u
      = ∑ k ∈ Finset.range u, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (u - k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_range.mp hk
          simpa [show 2 * u - (u + k) = u - k by omega] using
            two_pow_half_mul_inv_pow_eq (a := u + k) (b := u) (by omega)
    _ ≤ 4 := sum_image_rpow_le_four (Finset.range u) (fun k ↦ u - k) (u + 1)
          (fun k hk ↦ by have := Finset.mem_range.mp hk; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂; omega)

private theorem sum_Ico_half_rpow_hi_le (u M : ℕ) :
    ∑ k ∈ Finset.Ico u M, (2 : ℝ) ^ (((u + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ (k + 1) ≤ 4 := by
  calc ∑ k ∈ Finset.Ico u M, (2 : ℝ) ^ (((u + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ (k + 1)
      = ∑ k ∈ Finset.Ico u M, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1 - u) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_Ico.mp hk
          simpa [show 2 * (k + 1) - (u + k + 1) = k + 1 - u by omega] using
            two_pow_half_mul_inv_pow_eq (a := u + k + 1) (b := k + 1) (by omega)
    _ ≤ 4 := sum_image_rpow_le_four (Finset.Ico u M) (fun k ↦ k + 1 - u) (M + 1)
          (fun k hk ↦ by have := Finset.mem_Ico.mp hk; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have h1 := Finset.mem_Ico.mp hk₁; have h2 := Finset.mem_Ico.mp hk₂; omega)

private theorem sum_Ico_half_rpow_single_le (u M : ℕ) :
    ∑ k ∈ Finset.Ico u M, (2 : ℝ) ^ (((u + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ M ≤ 4 := by
  calc ∑ k ∈ Finset.Ico u M, (2 : ℝ) ^ (((u + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ M
      = ∑ k ∈ Finset.Ico u M, ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * M - (u + k + 1)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' := Finset.mem_Ico.mp hk
          exact two_pow_half_mul_inv_pow_eq (a := u + k + 1) (b := M) (by omega)
    _ ≤ 4 := sum_image_rpow_le_four (Finset.Ico u M) (fun k ↦ 2 * M - (u + k + 1)) (2 * M + 1)
          (fun k hk ↦ by have := Finset.mem_Ico.mp hk; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by
            have h1 := Finset.mem_Ico.mp hk₁; have h2 := Finset.mem_Ico.mp hk₂; omega)

private theorem lintegral_biUnion_finset_le {α : Type*} (s : Finset α)
    (S : α → Set CantorDyadicGroup) (f : CantorDyadicGroup → ℝ≥0∞) :
    ∫⁻ z in ⋃ i ∈ s, S i, f z ∂haar ≤ ∑ i ∈ s, ∫⁻ z in S i, f z ∂haar := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)

private theorem setLIntegral_rpow_half_le_of_bdd {f : CantorDyadicGroup → ℝ}
    (S : Set CantorDyadicGroup) (B : ℝ) (hB : 0 ≤ B) (hpt : ∀ z ∈ S, f z ≤ B) :
    ∫⁻ z in S, ENNReal.ofReal (f z) ^ (1 / 2 : ℝ) ∂haar ≤
      ENNReal.ofReal (B ^ (1 / 2 : ℝ)) * haar S := by
  refine (setLIntegral_mono
    (measurable_const : Measurable fun _ : CantorDyadicGroup ↦ ENNReal.ofReal (B ^ (1 / 2 : ℝ)))
    fun z hz ↦ ?_).trans_eq ?_
  · refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpt z hz)) (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hB (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · rw [setLIntegral_const]

theorem lintegral_rpow_atomKernelI_le (M α : ℕ) :
    ∫⁻ z in (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ,
      ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 16 := by
  let u := min α M
  have huM : u ≤ M := min_le_right α M
  have huα : u ≤ α := min_le_left α M
  have hsplit : Finset.range M = Finset.range u ∪ Finset.Ico u M := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range u) (Finset.Ico u M) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [compl_dyadicSubgroup_eq_union M]
  refine (lintegral_union_le _ _ _).trans ?_
  have hpair_all : ∫⁻ z in ⋃ k ∈ Finset.range M, ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
      ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 10 := by
    refine (lintegral_biUnion_finset_le _ _ _).trans ?_
    rw [hsplit, Finset.sum_union hdisj]
    have hlo : ∑ k ∈ Finset.range u,
        ∫⁻ z in ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
          ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 8 := by
      calc ∑ k ∈ Finset.range u,
              ∫⁻ z in ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
                ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar
          ≤ ∑ k ∈ Finset.range u, ∑ l ∈ Finset.Ico (k + 1) M,
              ∫⁻ z in shellPairCoset k l,
                ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar :=
            Finset.sum_le_sum fun k _ ↦ lintegral_biUnion_finset_le _ _ _
        _ ≤ ∑ k ∈ Finset.range u, ∑ l ∈ Finset.Ico u M,
              ENNReal.ofReal ((2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ (l + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hku : k < u := Finset.mem_range.mp hk
            have hkα : k < α := hku.trans_le huα
            have hsub_l : Finset.Ico (k + 1) M = Finset.Ico (k + 1) u ∪ Finset.Ico u M := by
              ext l; simp only [Finset.mem_Ico, Finset.mem_union]; omega
            have hdisj_l : Disjoint (Finset.Ico (k + 1) u) (Finset.Ico u M) :=
              Finset.disjoint_left.mpr fun l h1 h2 ↦ by
                simp only [Finset.mem_Ico] at h1 h2; omega
            rw [hsub_l, Finset.sum_union hdisj_l]
            have hzero_part : ∑ l ∈ Finset.Ico (k + 1) u,
                ∫⁻ z in shellPairCoset k l,
                  ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar = 0 :=
              Finset.sum_eq_zero fun l hl ↦ by
                obtain ⟨hkl, hlu⟩ := Finset.mem_Ico.mp hl
                simpa using setLIntegral_rpow_half_le_of_bdd (shellPairCoset k l) 0 le_rfl
                  fun z hz ↦ (atomKernelI_eq_zero_of_shellPair (by omega) (hlu.trans_le huM)
                    (hlu.trans_le huα) hz).le
            rw [hzero_part, zero_add]
            refine Finset.sum_le_sum fun l hl ↦ ?_
            obtain ⟨hul, hlM⟩ := Finset.mem_Ico.mp hl
            have hu_eq : u = α := min_eq_left (by omega : α ≤ M)
            have hbound := setLIntegral_rpow_half_le_of_bdd (shellPairCoset k l)
              ((2 : ℝ) ^ (u + k)) (by positivity)
              fun z hz ↦ by
                simpa only [hu_eq] using
                  atomKernelI_le_of_shellPair_mid (by omega) hlM hkα (by omega) hz
            rw [haar_shellPairCoset, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              div_eq_mul_inv] at hbound
            refine hbound.trans_eq ?_
            rw [div_eq_mul_inv, one_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal (∑ k ∈ Finset.range u,
              (2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) *
                ∑ l ∈ Finset.Ico u M, (2 : ℝ)⁻¹ ^ (l + 1)) := by
            rw [Finset.sum_congr rfl fun k _ ↦
                (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm,
              ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ by positivity]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal 8 := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum_inner : ∑ k ∈ Finset.range u,
                (2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) *
                  ∑ l ∈ Finset.Ico u M, (2 : ℝ)⁻¹ ^ (l + 1) ≤
                ∑ k ∈ Finset.range u,
                  (2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (sum_Ico_inv_two_pow_succ_le u M) (by positivity)
            exact hsum_inner.trans (by linarith [sum_range_half_rpow_mid_le u])
    have hhi : ∑ k ∈ Finset.Ico u M,
        ∫⁻ z in ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
          ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 2 := by
      calc ∑ k ∈ Finset.Ico u M,
              ∫⁻ z in ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
                ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar
          ≤ ∑ k ∈ Finset.Ico u M, ∑ l ∈ Finset.Ico (k + 1) M,
              ENNReal.ofReal ((2 : ℝ) ^ u * (2 : ℝ)⁻¹ ^ (l + 1)) := by
            refine Finset.sum_le_sum fun k hk ↦
              (lintegral_biUnion_finset_le _ _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
            have huk := (Finset.mem_Ico.mp hk).1
            have hkM := (Finset.mem_Ico.mp hk).2
            have hkl := (Finset.mem_Ico.mp hl).1
            have hu_eq : u = α := min_eq_left (by omega : α ≤ M)
            have hbound := setLIntegral_rpow_half_le_of_bdd (shellPairCoset k l)
              ((2 : ℝ) ^ (2 * u)) (by positivity)
              fun z hz ↦ by
                have h := atomKernelI_le_of_le_firstNonzero hkM (hu_eq ▸ huk) fun i hi ↦
                  ((mem_shellPairCoset_iff (by omega : k < l)).mp hz).2.2 i
                    (by omega) (by omega) (by omega)
                simpa only [hu_eq] using h
            have hrpow : ((2 : ℝ) ^ (2 * u)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ u := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                show ((2 * u : ℕ) : ℝ) * (1 / 2 : ℝ) = (u : ℝ) by push_cast; ring,
                Real.rpow_natCast]
            rw [haar_shellPairCoset, hrpow] at hbound
            refine hbound.trans_eq ?_
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal (∑ k ∈ Finset.Ico u M,
              (2 : ℝ) ^ u * ∑ l ∈ Finset.Ico (k + 1) M, (2 : ℝ)⁻¹ ^ (l + 1)) := by
            rw [Finset.sum_congr rfl fun k _ ↦
                (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm,
              ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ by positivity]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal 2 := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc ∑ k ∈ Finset.Ico u M,
                    (2 : ℝ) ^ u * ∑ l ∈ Finset.Ico (k + 1) M, (2 : ℝ)⁻¹ ^ (l + 1)
                ≤ ∑ k ∈ Finset.Ico u M, (2 : ℝ) ^ u * (2 : ℝ)⁻¹ ^ (k + 1) :=
                  Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_left
                      (sum_Ico_inv_two_pow_succ_le (k + 1) M) (by positivity)
              _ ≤ 2 := by
                  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huM
                  have hbij : ∑ k ∈ Finset.Ico u M, (2 : ℝ) ^ u * (2 : ℝ)⁻¹ ^ (k + 1) =
                      ∑ i ∈ Finset.range d, (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i := by
                    refine Finset.sum_bij (fun k _ ↦ k - u)
                      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
                      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
                      (fun i hi ↦ ⟨u + i, Finset.mem_Ico.mpr (by
                        have := Finset.mem_range.mp hi; omega), by omega⟩)
                      (fun k hk ↦ by
                        have huk := (Finset.mem_Ico.mp hk).1
                        rw [show k + 1 = u + (1 + (k - u)) by omega, pow_add, pow_add,
                          ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero,
                          one_pow, one_mul, pow_one])
                  rw [hbij, ← Finset.mul_sum]
                  nlinarith [geom_sum_inv_two_le d]
    refine (add_le_add hlo hhi).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hsingle_all : ∫⁻ z in ⋃ k ∈ Finset.range M, shellSingleCoset M k,
      ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 6 := by
    refine (lintegral_biUnion_finset_le _ _ _).trans ?_
    rw [hsplit, Finset.sum_union hdisj]
    have hlo : ∑ k ∈ Finset.range u,
        ∫⁻ z in shellSingleCoset M k,
          ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 4 := by
      calc ∑ k ∈ Finset.range u,
              ∫⁻ z in shellSingleCoset M k,
                ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar
          ≤ ∑ k ∈ Finset.range u,
              ENNReal.ofReal ((2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hku := Finset.mem_range.mp hk
            have hbound := setLIntegral_rpow_half_le_of_bdd (shellSingleCoset M k)
              ((2 : ℝ) ^ (u + k)) (by positivity)
              fun z hz ↦ atomKernelI_le_of_shellSingle_hi (hku.trans_le huM)
                (hku.trans_le huα) hz
            rw [haar_shellSingleCoset, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              div_eq_mul_inv] at hbound
            refine hbound.trans ?_
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
              Nat.cast_add, one_mul, ← div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one zero_le (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) huM) zero_le
        _ = ENNReal.ofReal (∑ k ∈ Finset.range u,
              (2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u) := by
            have hnn : ∀ k ∈ Finset.range u,
                0 ≤ (2 : ℝ) ^ (((u + k : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ u := fun _ _ ↦ by positivity
            rw [← ENNReal.ofReal_sum_of_nonneg hnn]
        _ ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal (sum_range_half_rpow_mid_le u)
    have hhi : ∑ k ∈ Finset.Ico u M,
        ∫⁻ z in shellSingleCoset M k,
          ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 2 := by
      calc ∑ k ∈ Finset.Ico u M,
              ∫⁻ z in shellSingleCoset M k,
                ENNReal.ofReal (atomKernelI M α z) ^ (1 / 2 : ℝ) ∂haar
          ≤ ∑ k ∈ Finset.Ico u M, ENNReal.ofReal ((2 : ℝ) ^ u * (2 : ℝ)⁻¹ ^ M) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have huk := (Finset.mem_Ico.mp hk).1
            have hkM := (Finset.mem_Ico.mp hk).2
            have hu_eq : u = α := min_eq_left (by omega : α ≤ M)
            have hbound := setLIntegral_rpow_half_le_of_bdd (shellSingleCoset M k)
              ((2 : ℝ) ^ (2 * u)) (by positivity)
              fun z hz ↦ by
                have h := atomKernelI_le_of_le_firstNonzero hkM (hu_eq ▸ huk) fun i hi ↦
                  ((mem_shellSingleCoset_iff hkM).mp hz).2 i (hi.trans hkM) (by omega)
                simpa only [hu_eq] using h
            have hrpow : ((2 : ℝ) ^ (2 * u)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ u := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                show ((2 * u : ℕ) : ℝ) * (1 / 2 : ℝ) = (u : ℝ) by push_cast; ring,
                Real.rpow_natCast]
            rw [haar_shellSingleCoset, hrpow] at hbound
            refine hbound.trans_eq ?_
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        _ = ENNReal.ofReal (((M - u : ℕ) : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ)⁻¹ ^ M)) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.sum_const,
              Nat.card_Ico u M, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal 2 := by
            refine ENNReal.ofReal_le_ofReal ?_
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huM
            have hsub : M - u = d := by omega
            have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ d := by
              exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
            have h2d : (2 : ℝ)⁻¹ ^ d * (d : ℝ) ≤ 1 := by
              calc (2 : ℝ)⁻¹ ^ d * (d : ℝ) ≤ (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d :=
                    mul_le_mul_of_nonneg_left hd_le (by positivity)
                _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
            have h2u : (2 : ℝ)⁻¹ ^ u * (2 : ℝ) ^ u = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
            calc ((M - u : ℕ) : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ)⁻¹ ^ M)
                = ((2 : ℝ)⁻¹ ^ u * (2 : ℝ) ^ u) * ((2 : ℝ)⁻¹ ^ d * (d : ℝ)) := by
                  rw [hsub, hd, pow_add (2 : ℝ)⁻¹ u d]; ring
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg (le_of_eq h2u) h2d (by positivity) (by positivity)
              _ ≤ 2 := by norm_num
    refine (add_le_add hlo hhi).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  refine (add_le_add hpair_all hsingle_all).trans_eq ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem lintegral_rpow_atomKernelII_le (M α : ℕ) :
    ∫⁻ z in (dyadicSubgroup M : Set CantorDyadicGroup)ᶜ,
      ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 16 := by
  by_cases hMα : M ≤ α
  · have hzero : ∀ z, atomKernelII M α z = 0 := fun z ↦ by
      simp [atomKernelII, Finset.Ico_eq_empty_of_le hMα]
    simp [hzero]
  · have hαM : α < M := by omega
    have hsplit : Finset.range M = Finset.range α ∪ Finset.Ico α M := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range α) (Finset.Ico α M) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [compl_dyadicSubgroup_eq_union M]
    refine (lintegral_union_le _ _ _).trans ?_
    have hpair_all : ∫⁻ z in ⋃ k ∈ Finset.range M, ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
        ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 8 := by
      refine (lintegral_biUnion_finset_le _ _ _).trans ?_
      rw [hsplit, Finset.sum_union hdisj]
      have hlo : ∑ k ∈ Finset.range α,
          ∫⁻ z in ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
            ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          refine le_antisymm ((lintegral_biUnion_finset_le _ _ _).trans ?_) zero_le
          refine (Finset.sum_le_sum (g := fun _ ↦ (0 : ℝ≥0∞)) fun l hl ↦ ?_).trans_eq
            Finset.sum_const_zero
          have hkl := (Finset.mem_Ico.mp hl).1
          have hlM := (Finset.mem_Ico.mp hl).2
          have hkM : k < M := (Finset.mem_range.mp hk).trans hαM
          refine (setLIntegral_rpow_half_le_of_bdd (shellPairCoset k l) 0 le_rfl
            fun z hz ↦ (atomKernelII_eq_zero_of_lt (Finset.mem_range.mp hk)
              ((mem_shellPairCoset_iff (by omega : k < l)).mp hz).1 hkM).le).trans_eq ?_
          simp
      have hhi : ∑ k ∈ Finset.Ico α M,
          ∫⁻ z in ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
            ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 8 := by
        calc ∑ k ∈ Finset.Ico α M,
                ∫⁻ z in ⋃ l ∈ Finset.Ico (k + 1) M, shellPairCoset k l,
                  ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar
            ≤ ∑ k ∈ Finset.Ico α M, ∑ l ∈ Finset.Ico (k + 1) M,
                ENNReal.ofReal ((2 : ℝ) ^ (((α + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ (l + 1)) := by
              refine Finset.sum_le_sum fun k hk ↦
                (lintegral_biUnion_finset_le _ _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
              have hαk := (Finset.mem_Ico.mp hk).1
              have hkl := (Finset.mem_Ico.mp hl).1
              have hlM := (Finset.mem_Ico.mp hl).2
              have hkM : k < M := by omega
              have hbound := setLIntegral_rpow_half_le_of_bdd (shellPairCoset k l)
                ((2 : ℝ) ^ (α + k + 1)) (by positivity)
                fun z hz ↦ by
                  obtain ⟨hzk, _, hz0⟩ := (mem_shellPairCoset_iff (by omega : k < l)).mp hz
                  exact atomKernelII_le_of_le (M := M) hkM hαk hzk
                    fun i hi ↦ hz0 i (by omega) (by omega) (by omega)
              rw [haar_shellPairCoset, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                div_eq_mul_inv] at hbound
              refine hbound.trans_eq ?_
              rw [div_eq_mul_inv, one_mul, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          _ = ENNReal.ofReal (∑ k ∈ Finset.Ico α M,
                (2 : ℝ) ^ (((α + k + 1 : ℕ) : ℝ) / 2) *
                  ∑ l ∈ Finset.Ico (k + 1) M, (2 : ℝ)⁻¹ ^ (l + 1)) := by
              rw [Finset.sum_congr rfl fun k _ ↦
                  (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm,
                ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
                  Finset.sum_nonneg fun _ _ ↦ by positivity]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ENNReal.ofReal 8 := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hsum_in : ∑ k ∈ Finset.Ico α M,
                  (2 : ℝ) ^ (((α + k + 1 : ℕ) : ℝ) / 2) *
                    ∑ l ∈ Finset.Ico (k + 1) M, (2 : ℝ)⁻¹ ^ (l + 1) ≤
                  ∑ k ∈ Finset.Ico α M,
                    (2 : ℝ) ^ (((α + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ (k + 1) :=
                Finset.sum_le_sum fun k _ ↦
                  mul_le_mul_of_nonneg_left (sum_Ico_inv_two_pow_succ_le (k + 1) M) (by positivity)
              exact hsum_in.trans (by linarith [sum_Ico_half_rpow_hi_le α M])
      rw [hlo, zero_add]; exact hhi
    have hsingle_all : ∫⁻ z in ⋃ k ∈ Finset.range M, shellSingleCoset M k,
        ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 8 := by
      refine (lintegral_biUnion_finset_le _ _ _).trans ?_
      rw [hsplit, Finset.sum_union hdisj]
      have hlo : ∑ k ∈ Finset.range α,
          ∫⁻ z in shellSingleCoset M k,
            ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          le_antisymm ((setLIntegral_rpow_half_le_of_bdd (shellSingleCoset M k) 0 le_rfl
            fun z hz ↦ (atomKernelII_eq_zero_of_lt (Finset.mem_range.mp hk)
              ((mem_shellSingleCoset_iff ((Finset.mem_range.mp hk).trans hαM)).mp hz).1
              ((Finset.mem_range.mp hk).trans hαM)).le).trans_eq (by simp)) zero_le
      have hhi : ∑ k ∈ Finset.Ico α M,
          ∫⁻ z in shellSingleCoset M k,
            ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar ≤ ENNReal.ofReal 8 := by
        calc ∑ k ∈ Finset.Ico α M,
                ∫⁻ z in shellSingleCoset M k,
                  ENNReal.ofReal (atomKernelII M α z) ^ (1 / 2 : ℝ) ∂haar
            ≤ ∑ k ∈ Finset.Ico α M,
                ENNReal.ofReal ((2 : ℝ) ^ (((α + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ M) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hαk := (Finset.mem_Ico.mp hk).1
              have hkM := (Finset.mem_Ico.mp hk).2
              have hbound := setLIntegral_rpow_half_le_of_bdd (shellSingleCoset M k)
                ((2 : ℝ) ^ (α + k + 1)) (by positivity)
                fun z hz ↦ by
                  obtain ⟨hzk, hz0⟩ := (mem_shellSingleCoset_iff hkM).mp hz
                  exact atomKernelII_le_of_le hkM hαk hzk
                    fun i hi ↦ hz0 i (hi.trans hkM) (by omega)
              rw [haar_shellSingleCoset, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                div_eq_mul_inv] at hbound
              refine hbound.trans_eq ?_
              rw [div_eq_mul_inv, one_mul, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
                ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          _ = ENNReal.ofReal (∑ k ∈ Finset.Ico α M,
                (2 : ℝ) ^ (((α + k + 1 : ℕ) : ℝ) / 2) * (2 : ℝ)⁻¹ ^ M) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
          _ ≤ ENNReal.ofReal 8 :=
              ENNReal.ofReal_le_ofReal (by linarith [sum_Ico_half_rpow_single_le α M])
      rw [hlo, zero_add]; exact hhi
    refine (add_le_add hpair_all hsingle_all).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num


end Papers.arxiv_2302_12997
