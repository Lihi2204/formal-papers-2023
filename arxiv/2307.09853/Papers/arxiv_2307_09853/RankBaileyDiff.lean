module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.RankBaileyPrep
import PaperLib.NumberTheory.QSeries.WatsonBailey
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Perturbative Differentiation of Watson's Rank Bailey Pair and Mao's Lemma 2.1

Extracts the order-1 `ε`-derivative of Watson's rank Bailey pair over `(ℂ⸨X⸩)⸨X⸩` and applies
root-of-unity projection to prove Mao's generating-function identity (`\eqref{gen7121}`) for
$\sum_{n=0}^\infty (NT(b, k, n) - NT(k - b, k, n)) q^n$.

## Main declarations

* `Papers.arxiv_2307_09853.mao_nt_diff_genfun`: Mao's Lemma 2.1 (`\eqref{gen7121}`) for
  $1 \le b \le k - 1$ over `ℚ⸨X⸩`.

## Source correspondence

`main.tex`: `\eqref{gen7121}` (lines 778–784).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries PowerSeries.WithPiTopology

private lemma finset_sum_Icc_symm {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n =
      f 0 + ∑ r ∈ Finset.range N, (f ((r + 1 : ℕ) : ℤ) + f (-((r + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hdisj : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert (((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hdisj, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]; abel

private lemma summableFamily_sum_apply {Γ R α ι : Type*} [PartialOrder Γ] [AddCommMonoid R]
    (s : Finset ι) (f : ι → HahnSeries.SummableFamily Γ R α) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih => simp [Finset.sum_cons, HahnSeries.SummableFamily.add_apply, ih]

private lemma single_one_zpow {R : Type*} [Field R] (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : R)) ^ n = HahnSeries.single n (1 : R) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one₀ (by simp), ih, HahnSeries.single_mul_single, one_mul]
  | pred i ih =>
    rw [zpow_sub_one₀ (by simp), ih, HahnSeries.inv_single, inv_one,
      HahnSeries.single_mul_single, one_mul]; rfl

private lemma rankBailey_extractEps1 (ζ : ℂˣ) :
    let x₀ : ℂ⸨X⸩ := HahnSeries.single 1 (1 : ℂ)
    jSeries 1 x₀ * (rankZetaWeightedSeries ζ : ℂ⸨X⸩) =
      -(rankZetaBilateralFamily ζ x₀).hsum := by
  intro x₀
  let ε : ℂ⸨X⸩ := HahnSeries.single 1 (1 : ℂ)
  let z_val : ℂ⸨X⸩ := HahnSeries.C (ζ : ℂ) * (1 + ε)
  have hz_ne : z_val ≠ 0 := fun h ↦ by
    have hc := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff 0) h
    have hC_ord : 0 ≤ (HahnSeries.C (ζ : ℂ) : ℂ⸨X⸩).orderTop := by simp [ζ.ne_zero]
    have h0 := hahn_coeff_zero_mul hC_ord (one_add_eps_zpow_coeffs 1).1
    have hc0 : (HahnSeries.C (ζ : ℂ) : ℂ⸨X⸩).coeff 0 = (ζ : ℂ) := by simp [HahnSeries.C_apply]
    have hz_eq : z_val = HahnSeries.C (ζ : ℂ) * (1 + ε) ^ (1 : ℤ) := by simp [z_val]
    rw [hz_eq, h0, hc0, (one_add_eps_zpow_coeffs 1).2.1, mul_one, HahnSeries.coeff_zero] at hc
    exact ζ.ne_zero hc
  let z_eps : (ℂ⸨X⸩)ˣ := Units.mk0 z_val hz_ne
  let x : (ℂ⸨X⸩)⸨X⸩ := ((PowerSeries.X : (ℂ⸨X⸩)⟦X⟧) : (ℂ⸨X⸩)⸨X⸩)
  let z_L : (ℂ⸨X⸩)⸨X⸩ := HahnSeries.C (z_eps : ℂ⸨X⸩)
  have hx_eq : x = HahnSeries.single (1 : ℤ) (1 : ℂ⸨X⸩) := PowerSeries.coe_X
  have hx_emb : x = embL x₀ := by
    ext d; rw [hx_eq, embL_coeff]; by_cases hd : d = 1 <;> simp [x₀, hd]
  have hx_ord : 0 < x.orderTop := by rw [hx_eq]; simp
  have hpoch_ne : ∀ (c : ℂ⸨X⸩) (m : ℕ), TauCeti.qPochhammer (HahnSeries.C c * x) x m ≠ 0 :=
    fun c m ↦ by
      rw [TauCeti.qPochhammer_ne_zero_iff]; intro k _ hk
      have h0 := congrArg (fun f : (ℂ⸨X⸩)⸨X⸩ ↦ f.coeff 0) hk
      rw [mul_assoc (HahnSeries.C c) x (x ^ k), ← pow_succ', hx_eq, HahnSeries.single_pow,
        nsmul_eq_mul, mul_one, one_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
        mul_one, HahnSeries.coeff_single_of_ne (by omega)] at h0
      have h10 : (1 : (ℂ⸨X⸩)⸨X⸩).coeff 0 = 1 := by simp
      rw [h10] at h0
      exact one_ne_zero h0.symm
  have hzL_ne : z_L ≠ 0 := fun h ↦ by
    have hc := congrArg (fun f : (ℂ⸨X⸩)⸨X⸩ ↦ f.coeff 0) h; simp [z_L] at hc
  have hzL_inv : z_L⁻¹ = HahnSeries.C ((z_eps⁻¹ : (ℂ⸨X⸩)ˣ) : ℂ⸨X⸩) := by
    apply inv_eq_of_mul_eq_one_right; rw [← map_mul]; simp
  have hbp : QCalculus.IsBaileyPair 1 x (QCalculus.rankBaileyAlpha z_L x)
      (QCalculus.rankBaileyBeta z_L x) :=
    QCalculus.isBaileyPair_rank (by simpa using hpoch_ne 1) hzL_ne
      (hpoch_ne (z_eps : ℂ⸨X⸩)) (by rw [hzL_inv]; exact hpoch_ne _)
  have hpoch_ord0 : ∀ (c : ℂ⸨X⸩) (m : ℕ),
      (TauCeti.qPochhammer (HahnSeries.C c * x) x m).orderTop = 0 := fun c m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ, orderTop_mul, ih, zero_add]
      have hpos : 0 < (HahnSeries.C c * x * x ^ m).orderTop := by
        rw [mul_assoc (HahnSeries.C c) x (x ^ m), ← pow_succ', hx_eq, HahnSeries.single_pow,
          nsmul_eq_mul, mul_one, one_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
          zero_add, mul_one]
        by_cases hc0 : c = 0
        · simp [hc0]
        · rw [HahnSeries.orderTop_single hc0, WithTop.coe_pos]; omega
      exact orderTop_one_sub_eq_zero hpos
  have hβ_ord : ∃ L : ℤ, ∀ n : ℕ, (L : WithTop ℤ) ≤ (QCalculus.rankBaileyBeta z_L x n).orderTop :=
    ⟨0, fun n ↦ by
      rw [QCalculus.rankBaileyBeta_def, div_eq_mul_inv, one_mul, mul_inv, orderTop_mul,
        orderTop_inv_eq_zero (hpoch_ord0 _ n), hzL_inv, orderTop_inv_eq_zero (hpoch_ord0 _ n)]
      rfl⟩
  have hα_ord : ∃ L : ℤ, ∀ r : ℕ, (L : WithTop ℤ) ≤ (QCalculus.rankBaileyAlpha z_L x r).orderTop :=
    ⟨0, fun r ↦ by
      rcases r with _ | r
      · simp
      · rw [QCalculus.rankBaileyAlpha_succ, orderTop_mul, orderTop_mul,
          show ((-1 : (ℂ⸨X⸩)⸨X⸩) ^ (r + 1)).orderTop = 0 by
            rw [← zpow_natCast (-1 : (ℂ⸨X⸩)⸨X⸩) (r + 1)]; exact neg_one_zpow_orderTop_zero _,
          zero_add]
        have hxp : (0 : WithTop ℤ) ≤ (x ^ ((r + 1) * (r + 2) / 2)).orderTop :=
          (nsmul_nonneg hx_ord.le _).trans orderTop_nsmul_le_orderTop_pow
        have hbr : ∀ (c : ℂ⸨X⸩),
            (0 : WithTop ℤ) ≤
              ((1 - HahnSeries.C c) / (1 - HahnSeries.C c * x ^ (r + 1))).orderTop :=
          fun c ↦ by
            have h1c : (0 : WithTop ℤ) ≤ (1 - HahnSeries.C c).orderTop := by
              rw [le_orderTop_iff_forall]; intro g hg
              have hg0 : g < 0 := WithTop.coe_lt_coe.mp hg; simp [show g ≠ 0 by omega]
            have h1cx : (1 - HahnSeries.C c * x ^ (r + 1)).orderTop = 0 :=
              orderTop_one_sub_eq_zero (by
                rw [hx_eq, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
                  HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
                by_cases hc0 : c = 0
                · simp [hc0]
                · rw [HahnSeries.orderTop_single hc0, WithTop.coe_pos]; omega)
            rw [div_eq_mul_inv, orderTop_mul, orderTop_inv_eq_zero h1cx, add_zero]; exact h1c
        exact add_nonneg hxp (le_trans (le_min (hbr (z_eps : ℂ⸨X⸩)) (by rw [hzL_inv]; exact hbr _))
          min_orderTop_le_orderTop_add)⟩
  obtain ⟨Fβ, Fα, hFβ, hFα, hwb⟩ := hbp.weakBailey_hsum hx_ord (by simp)
    (by simpa using hpoch_ne 1) (by simpa using hpoch_ne 1) hβ_ord hα_ord
  have hFβ_eq : Fβ.hsum = ((PowerSeries.rankSeries' z_eps : (ℂ⸨X⸩)⟦X⟧) : (ℂ⸨X⸩)⸨X⸩) := by
    let : TopologicalSpace (ℂ⸨X⸩) := ⊥
    have : DiscreteTopology (ℂ⸨X⸩) := ⟨rfl⟩
    let term : ℕ → (ℂ⸨X⸩)⟦X⟧ := fun d ↦ (X : (ℂ⸨X⸩)⟦X⟧) ^ (d ^ 2) *
      PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.C (z_eps : ℂ⸨X⸩) * X) X d) 1 *
      PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.C ((z_eps⁻¹ : (ℂ⸨X⸩)ˣ) : ℂ⸨X⸩) * X)
        X d) 1
    have hsum := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff (ℂ⸨X⸩)).mp
      (PowerSeries.hasSum_rankSeries_durfee z_eps)
    have hpoch_coe : ∀ (a : ℂ⸨X⸩) (d : ℕ),
        ((TauCeti.qPochhammer (PowerSeries.C a * X) X d : (ℂ⸨X⸩)⟦X⟧) : (ℂ⸨X⸩)⸨X⸩) =
          TauCeti.qPochhammer (HahnSeries.C a * x) x d := fun a d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, PowerSeries.coe_mul, ih,
          PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_mul,
          PowerSeries.coe_C, PowerSeries.coe_pow]
    have hinv_coe : ∀ (a : ℂ⸨X⸩) (d : ℕ),
        ((PowerSeries.invOfUnit (TauCeti.qPochhammer (PowerSeries.C a * X) X d) 1 : (ℂ⸨X⸩)⟦X⟧) :
          (ℂ⸨X⸩)⸨X⸩) = (TauCeti.qPochhammer (HahnSeries.C a * x) x d)⁻¹ := fun a d ↦ by
      have hcc : PowerSeries.constantCoeff
          (TauCeti.qPochhammer (PowerSeries.C a * X) X d) = 1 := by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [TauCeti.qPochhammer_succ, map_mul, ih, map_sub, map_one, map_mul, map_mul,
            map_pow]; simp
      have hmul := congrArg (fun p : (ℂ⸨X⸩)⟦X⟧ ↦ (p : (ℂ⸨X⸩)⸨X⸩))
        (PowerSeries.mul_invOfUnit _ 1 hcc)
      rw [PowerSeries.coe_mul, PowerSeries.coe_one, hpoch_coe] at hmul
      exact (inv_eq_of_mul_eq_one_right hmul).symm
    have hterm_coe : ∀ d : ℕ, ((term d : (ℂ⸨X⸩)⟦X⟧) : (ℂ⸨X⸩)⸨X⸩) = Fβ d := fun d ↦ by
      dsimp only [term]
      rw [PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow, hinv_coe, hinv_coe,
        hFβ, one_pow, one_mul, QCalculus.rankBaileyBeta_def, hzL_inv, div_eq_mul_inv, one_mul,
        mul_inv, mul_comm (TauCeti.qPochhammer (HahnSeries.C (z_eps : ℂ⸨X⸩) * x) x d)⁻¹]
      rw [mul_assoc, mul_comm (TauCeti.qPochhammer (HahnSeries.C (z_eps : ℂ⸨X⸩) * x) x d)⁻¹]
    apply HahnSeries.ext; funext m
    rcases lt_or_ge m 0 with hm | hm
    · rw [PowerSeries.coeff_coe, ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
        HahnSeries.SummableFamily.coeff_hsum]
      exact finsum_eq_zero_of_forall_eq_zero fun d ↦ HahnSeries.coeff_eq_zero_of_lt_orderTop (by
        have hord : ((0 : ℤ) : WithTop ℤ) ≤ (Fβ d).orderTop := by
          rw [← hterm_coe d, le_orderTop_iff_forall]; intro g hg
          rw [PowerSeries.coeff_coe]; split_ifs with hgn
          · rfl
          · exfalso; exact (WithTop.coe_lt_coe.mp hg).not_ge (not_lt.mp hgn)
        exact (WithTop.coe_lt_coe.mpr hm).trans_le hord)
    · lift m to ℕ using hm
      rw [PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega), Int.natAbs_natCast]
      have hfin_d : ∀ d : ℕ, m + 1 ≤ d → PowerSeries.coeff m (term d) = 0 := fun d hd ↦
        PowerSeries.X_pow_dvd_iff.mp
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _)
          m (Nat.lt_succ_self m)
      have hsum_m := (hsum m).unique (hasSum_sum_of_ne_finset_zero fun d hd ↦
        hfin_d d (Nat.le_of_not_lt (Finset.mem_range.not.mp hd)))
      have hsupp_m : Function.support (fun i : ℕ ↦ (Fβ i).coeff ↑m) ⊆ Finset.range (m + 1) := by
        intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        rw [Finset.mem_coe, Finset.mem_range]; by_contra hle; apply hd
        rw [← hterm_coe d, PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega),
          Int.natAbs_natCast]
        exact hfin_d d (Nat.le_of_not_lt hle)
      rw [HahnSeries.SummableFamily.coeff_hsum, finsum_eq_sum_of_support_subset _ hsupp_m,
        hsum_m]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [← hterm_coe d, PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega),
          Int.natAbs_natCast]
  have hj_emb : jSeries 1 x = embL (jSeries 1 x₀) := by
    have hqm : 0 < (x₀.map (HahnSeries.C : ℂ →+* ℂ⸨X⸩)).orderTop := by
      rw [← embL_apply, ← hx_emb]; exact hx_ord
    rw [jSeries_def, jSeries_def, pow_one, pow_one, hx_emb, embL_apply, embL_apply]
    symm
    exact map_qPochInf (HahnSeries.C : ℂ →+* ℂ⸨X⸩) x₀ (by simp [x₀]) hqm
  have hz_eps_zpow : ∀ r : ℤ, 0 ≤ ((z_eps ^ r : (ℂ⸨X⸩)ˣ) : ℂ⸨X⸩).orderTop ∧
      ((z_eps ^ r : (ℂ⸨X⸩)ˣ) : ℂ⸨X⸩).coeff 0 = ((ζ ^ r : ℂˣ) : ℂ) ∧
      ((z_eps ^ r : (ℂ⸨X⸩)ˣ) : ℂ⸨X⸩).coeff 1 = (r : ℂ) * ((ζ ^ r : ℂˣ) : ℂ) := fun r ↦ by
    have hval : ((z_eps ^ r : (ℂ⸨X⸩)ˣ) : ℂ⸨X⸩) =
        HahnSeries.C ((ζ ^ r : ℂˣ) : ℂ) * (1 + ε) ^ r := by
      rw [Units.val_zpow_eq_zpow_val, show (z_eps : ℂ⸨X⸩) = HahnSeries.C (ζ : ℂ) * (1 + ε) from rfl,
        mul_zpow, ← map_zpow₀ HahnSeries.C (ζ : ℂ) r, Units.val_zpow_eq_zpow_val]
    have hc_ord : 0 ≤ (HahnSeries.C ((ζ ^ r : ℂˣ) : ℂ) : ℂ⸨X⸩).orderTop := by
      rw [HahnSeries.C_apply, HahnSeries.orderTop_single (ζ ^ r).ne_zero]; exact le_rfl
    have h1r := one_add_eps_zpow_coeffs r
    rw [hval]
    refine ⟨(add_nonneg hc_ord h1r.1).trans orderTop_add_le_mul, ?_, ?_⟩
    · rw [hahn_coeff_zero_mul hc_ord h1r.1, h1r.2.1, HahnSeries.C_apply, HahnSeries.coeff_single]
      simp
    · rw [hahn_coeff_one_mul hc_ord h1r.1, h1r.2.1, h1r.2.2, HahnSeries.C_apply,
        HahnSeries.coeff_single, HahnSeries.coeff_single]; simp; ring
  have hLHS_ord : EpsOrderGe 0 ((PowerSeries.rankSeries' z_eps : (ℂ⸨X⸩)⟦X⟧) : (ℂ⸨X⸩)⸨X⸩) := by
    rw [epsOrderGe_iff]; intro d
    rw [PowerSeries.coeff_coe]; split_ifs
    · simp
    · rw [PowerSeries.coeff_rankSeries']
      exact hahn_orderTop_sum _ _ 0 fun p _ ↦ (hz_eps_zpow p.rank).1
  have hLHS_eps1 : extractEps1 (qPochInf (1 * x) x * Fβ.hsum) =
      jSeries 1 x₀ * (rankZetaWeightedSeries ζ : ℂ⸨X⸩) := by
    have h1x : qPochInf (1 * x) x = jSeries 1 x := by rw [one_mul x, jSeries_def, pow_one]
    rw [h1x, hj_emb, hFβ_eq,
      extractEps1_mul (epsOrderGe_zero_embL (jSeries 1 x₀)) hLHS_ord,
      extractEps0_embL, extractEps1_embL, zero_mul, add_zero]
    congr 1; ext d
    rw [extractEps1_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split_ifs
    · simp
    · rw [PowerSeries.coeff_rankSeries', coeff_rankZetaWeightedSeries]
      simp only [HahnSeries.coeff_sum]
      exact Finset.sum_congr rfl fun p _ ↦ (hz_eps_zpow p.rank).2.2
  have hzL_eps : EpsOrderGe 0 z_L ∧ extractEps0 z_L = HahnSeries.C (ζ : ℂ) ∧
      extractEps1 z_L = HahnSeries.C (ζ : ℂ) := by
    have h1 := hz_eps_zpow 1
    simp only [zpow_one, Int.cast_one, one_mul] at h1
    refine ⟨(epsOrderGe_iff 0 z_L).mpr fun d ↦ by by_cases hd : d = 0 <;> simp [z_L, hd, h1.1],
      ?_, ?_⟩
    · ext d; by_cases hd : d = 0 <;> simp [z_L, hd, h1.2.1]
    · ext d; by_cases hd : d = 0 <;> simp [z_L, hd, h1.2.2]
  have hzLinv_eps : EpsOrderGe 0 z_L⁻¹ ∧ extractEps0 z_L⁻¹ = HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) ∧
      extractEps1 z_L⁻¹ = -HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) := by
    have h1 := hz_eps_zpow (-1)
    simp only [zpow_neg, zpow_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Units.val_inv_eq_inv_val] at h1
    rw [hzL_inv]
    refine ⟨(epsOrderGe_iff 0 _).mpr fun d ↦ by by_cases hd : d = 0 <;> simp [hd, h1.1],
      ?_, ?_⟩
    · ext d; by_cases hd : d = 0 <;> simp [hd, h1.2.1]
    · ext d; by_cases hd : d = 0 <;> simp [hd, h1.2.2]
  have hFα_eps1 : ∀ r : ℕ, extractEps1 (Fα (r + 1)) =
      -(rankZetaBilateralFamily ζ x₀ ((r + 1 : ℕ) : ℤ) +
        rankZetaBilateralFamily ζ x₀ (-((r + 1 : ℕ) : ℤ))) := by
    intro r
    set m : ℕ := r + 1
    have hm1 : 1 ≤ m := by omega
    have hxm_ord : 0 < (x ^ m).orderTop := by
      rw [hx_eq, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
      simp [show 0 < m by omega]
    have hxm_emb : x ^ m = embL (x₀ ^ m) := by rw [hx_emb, map_pow]
    have hx0m_ord : 0 < (x₀ ^ m).orderTop := by simp [x₀, show 0 < m by omega]
    have hbr : ∀ (c : (ℂ⸨X⸩)⸨X⸩) (c₀ c₁ : ℂ⸨X⸩), 0 ≤ c.orderTop → 0 ≤ c₀.orderTop →
        EpsOrderGe 0 c → extractEps0 c = c₀ → extractEps1 c = c₁ →
        extractEps1 ((1 - c) / (1 - c * x ^ m)) =
          ((1 - c₀) * (c₁ * x₀ ^ m) + (-c₁) * (1 - c₀ * x₀ ^ m)) /
            (1 - c₀ * x₀ ^ m) ^ 2 := fun c c₀ c₁ hc_ord hc0_ord hc hc0 hc1 ↦ by
      have hcx_pos : 0 < (c * x ^ m).orderTop := by
        rw [orderTop_mul]
        cases hco : c.orderTop using WithTop.recTopCoe with
        | top => simp
        | coe a =>
          cases hxo : (x ^ m).orderTop using WithTop.recTopCoe with
          | top => simp
          | coe b =>
            rw [hco, WithTop.coe_nonneg] at hc_ord
            rw [hxo, WithTop.coe_pos] at hxm_ord
            rw [← WithTop.coe_add, WithTop.coe_pos]; omega
      have hc0x_pos : 0 < (c₀ * x₀ ^ m).orderTop := by
        rw [orderTop_mul]
        cases hco : c₀.orderTop using WithTop.recTopCoe with
        | top => simp
        | coe a =>
          cases hxo : (x₀ ^ m).orderTop using WithTop.recTopCoe with
          | top => simp
          | coe b =>
            rw [hco, WithTop.coe_nonneg] at hc0_ord
            rw [hxo, WithTop.coe_pos] at hx0m_ord
            rw [← WithTop.coe_add, WithTop.coe_pos]; omega
      have h1c0 : 1 - c₀ * x₀ ^ m ≠ 0 := fun h ↦ by
        have h0 := orderTop_one_sub_eq_zero hc0x_pos
        rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
      have hcx_eps : EpsOrderGe 0 (c * x ^ m) := by
        rw [hxm_emb]; exact epsOrderGe_zero_mul hc (epsOrderGe_zero_embL _)
      have h1c_eps : EpsOrderGe 0 (1 - c) := epsOrderGe_zero_sub epsOrderGe_zero_one hc
      rw [div_eq_mul_inv, extractEps1_mul h1c_eps (epsOrderGe_zero_one_sub_inv hcx_pos hcx_eps),
        extractEps0_one_sub_inv hcx_pos hcx_eps, extractEps1_one_sub_inv hcx_pos hcx_eps,
        extractEps0_sub, extractEps0_one, extractEps1_sub, extractEps1_one, zero_sub,
        hc0, hc1,
        show extractEps0 (c * x ^ m) = c₀ * x₀ ^ m by
          rw [hxm_emb, extractEps0_mul hc (epsOrderGe_zero_embL _), extractEps0_embL, hc0],
        show extractEps1 (c * x ^ m) = c₁ * x₀ ^ m by
          rw [hxm_emb, extractEps1_mul hc (epsOrderGe_zero_embL _), extractEps0_embL,
            extractEps1_embL, mul_zero, zero_add, hc1]]
      field_simp [h1c0]
    have hexp_nat : m ^ 2 + m * (m + 1) / 2 = (m * (3 * m + 1) / 2 : ℤ).toNat := by
      have hd2 : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
      have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' hd2
      have h2' : 2 * (m ^ 2 + m * (m + 1) / 2) = m * (3 * m + 1) := by rw [mul_add, h2]; ring
      have h2z : (2 : ℤ) * ((m ^ 2 + m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * (3 * (m : ℤ) + 1) := by
        exact_mod_cast h2'
      have h1 := two_mul_pentagonal_add (m : ℤ)
      have hnn : 0 ≤ (m : ℤ) * (3 * (m : ℤ) + 1) / 2 :=
        Int.ediv_nonneg (by nlinarith) (by norm_num)
      rw [← Int.ofNat_inj, Int.toNat_of_nonneg hnn]; omega
    have hexp_int :
        ((m * (3 * m + 1) / 2 : ℤ).toNat : ℤ) = (m : ℤ) * (3 * (m : ℤ) + 1) / 2 := by
      have hnn : 0 ≤ (m : ℤ) * (3 * (m : ℤ) + 1) / 2 :=
        Int.ediv_nonneg (by nlinarith) (by norm_num)
      exact Int.toNat_of_nonneg hnn
    have hpre_emb : ((-1 : (ℂ⸨X⸩)⸨X⸩) ^ m * x ^ (m ^ 2)) * x ^ (m * (m + 1) / 2) =
        embL ((-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2)) := by
      have hmul : ((-1 : (ℂ⸨X⸩)⸨X⸩) ^ m * x ^ (m ^ 2)) * x ^ (m * (m + 1) / 2) =
          (-1 : (ℂ⸨X⸩)⸨X⸩) ^ m * (x ^ (m ^ 2) * x ^ (m * (m + 1) / 2)) := by ring
      rw [hmul, ← pow_add, hexp_nat, hx_emb, ← map_pow, ← zpow_natCast x₀, hexp_int, map_mul,
        map_pow, map_neg, map_one]
    have hFα_rw : Fα (r + 1) = embL ((-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2)) *
        ((1 - z_L) / (1 - z_L * x ^ m) + (1 - z_L⁻¹) / (1 - z_L⁻¹ * x ^ m)) := by
      rw [hFα, one_pow, one_mul, QCalculus.rankBaileyAlpha_succ, ← hpre_emb]
      change x ^ (m ^ 2) * ((-1) ^ m * x ^ (m * (m + 1) / 2) * _) = _; ring
    have hmul_pos : ∀ (a b : (ℂ⸨X⸩)⸨X⸩),
        0 ≤ a.orderTop → 0 < b.orderTop → 0 < (a * b).orderTop := fun a b ha hb ↦ by
      rw [orderTop_mul]
      cases h1 : a.orderTop using WithTop.recTopCoe with
      | top => simp
      | coe x1 =>
        cases h2 : b.orderTop using WithTop.recTopCoe with
        | top => simp
        | coe y1 =>
          rw [h1, WithTop.coe_nonneg] at ha; rw [h2, WithTop.coe_pos] at hb
          rw [← WithTop.coe_add, WithTop.coe_pos]; omega
    have hcx1_pos : 0 < (z_L * x ^ m).orderTop := hmul_pos z_L (x ^ m) (by simp [z_L]) hxm_ord
    have hcx2_pos : 0 < (z_L⁻¹ * x ^ m).orderTop :=
      hmul_pos z_L⁻¹ (x ^ m) (by rw [hzL_inv]; simp) hxm_ord
    have hbr_ord : EpsOrderGe 0 ((1 - z_L) / (1 - z_L * x ^ m) +
        (1 - z_L⁻¹) / (1 - z_L⁻¹ * x ^ m)) := by
      refine epsOrderGe_zero_add ?_ ?_
      · rw [div_eq_mul_inv]
        exact epsOrderGe_zero_mul (epsOrderGe_zero_sub epsOrderGe_zero_one hzL_eps.1)
          (epsOrderGe_zero_one_sub_inv hcx1_pos (by
            rw [hxm_emb]; exact epsOrderGe_zero_mul hzL_eps.1 (epsOrderGe_zero_embL _)))
      · rw [div_eq_mul_inv]
        exact epsOrderGe_zero_mul (epsOrderGe_zero_sub epsOrderGe_zero_one hzLinv_eps.1)
          (epsOrderGe_zero_one_sub_inv hcx2_pos (by
            rw [hxm_emb]; exact epsOrderGe_zero_mul hzLinv_eps.1 (epsOrderGe_zero_embL _)))
    have hbr1 := hbr z_L (HahnSeries.C (ζ : ℂ)) (HahnSeries.C (ζ : ℂ)) (by simp [z_L])
      (by simp [ζ.ne_zero]) hzL_eps.1 hzL_eps.2.1 hzL_eps.2.2
    have hbr2 := hbr z_L⁻¹ (HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ)) (-HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ))
      (by rw [hzL_inv]; simp) (by simp [ζ.ne_zero]) hzLinv_eps.1 hzLinv_eps.2.1 hzLinv_eps.2.2
    rw [hFα_rw, extractEps1_mul (epsOrderGe_zero_embL _) hbr_ord, extractEps0_embL,
      extractEps1_embL, zero_mul, add_zero, extractEps1_add, hbr1, hbr2]
    have hm_pos : (m : ℤ) ≠ 0 := by omega
    have hx0_ne : x₀ ≠ 0 := by simp [x₀]
    have hpow_m : x₀ ^ (m : ℤ) = x₀ ^ m := zpow_natCast x₀ m
    have hpow_neg_m : x₀ ^ (-(m : ℤ)) = (x₀ ^ m)⁻¹ := by rw [zpow_neg, hpow_m]
    have hneg1_m : (-1 : ℂ⸨X⸩) ^ (-(m : ℤ)) = (-1 : ℂ⸨X⸩) ^ m := by
      rw [neg_one_zpow_neg, zpow_natCast]
    have hpent_m : (-(m : ℤ)) * (3 * -(m : ℤ) + 1) / 2 = (m : ℤ) * (3 * m + 1) / 2 - m :=
      pentagonal_neg m
    have h1zm : 1 - HahnSeries.C (ζ : ℂ) * x₀ ^ m ≠ 0 := fun h ↦ by
      have h0 := orderTop_one_sub_eq_zero (u := HahnSeries.C (ζ : ℂ) * x₀ ^ m)
        (by simp [x₀, show 0 < m by omega])
      rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
    have h1zinv : 1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m ≠ 0 := fun h ↦ by
      have h0 := orderTop_one_sub_eq_zero (u := HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m)
        (by simp [x₀, show 0 < m by omega])
      rw [h, orderTop_zero] at h0; exact WithTop.top_ne_zero h0
    have hbil_pos : rankZetaBilateralFamily ζ x₀ (m : ℤ) =
        (-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2) * (1 - x₀ ^ m) *
          HahnSeries.C (ζ : ℂ) / (1 - HahnSeries.C (ζ : ℂ) * x₀ ^ m) ^ 2 := by
      rw [rankZetaBilateralFamily_apply ζ (by simp [x₀]), ite_eq_right hm_pos, zpow_natCast, hpow_m]
    have hbil_neg : rankZetaBilateralFamily ζ x₀ (-(m : ℤ)) =
        -((-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2) * (1 - x₀ ^ m) *
          HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) / (1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) ^ 2) := by
      rw [rankZetaBilateralFamily_apply ζ (by simp [x₀]), ite_eq_right (by omega), hneg1_m, hpent_m,
        zpow_sub₀ hx0_ne, hpow_m, hpow_neg_m]
      have hcζ : (HahnSeries.C (ζ : ℂ) : ℂ⸨X⸩) * HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by
        rw [← map_mul]; simp
      have hden_neg : 1 - HahnSeries.C (ζ : ℂ) * (x₀ ^ m)⁻¹ ≠ 0 := fun h ↦ by
        have hmul := congrArg (· * (HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m)) h
        rw [zero_mul] at hmul
        have h2 : HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m - 1 = 0 := by
          calc HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m - 1
              = HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m -
                  (HahnSeries.C (ζ : ℂ) * HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ)) *
                    (x₀ ^ m * (x₀ ^ m)⁻¹) := by
                  rw [hcζ, mul_inv_cancel₀ (pow_ne_zero m hx0_ne), mul_one]
            _ = (1 - HahnSeries.C (ζ : ℂ) * (x₀ ^ m)⁻¹) *
                  (HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) := by ring
            _ = 0 := hmul
        exact h1zinv (by linear_combination -h2)
      have hlin : (x₀ ^ m - HahnSeries.C (ζ : ℂ)) * HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) =
          -(1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) := by linear_combination -hcζ
      have hlin2 : -(x₀ ^ m - HahnSeries.C (ζ : ℂ)) =
          HahnSeries.C (ζ : ℂ) * (1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) := by
        rw [mul_sub, mul_one, ← mul_assoc, hcζ, one_mul]; ring
      have hsq_rel : (x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2 * HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) =
          HahnSeries.C (ζ : ℂ) * (1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) ^ 2 := by
        calc (x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2 * HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ)
            = (-(x₀ ^ m - HahnSeries.C (ζ : ℂ))) *
                (-((x₀ ^ m - HahnSeries.C (ζ : ℂ)) * HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ))) := by ring
          _ = (HahnSeries.C (ζ : ℂ) * (1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m)) *
                (1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) := by rw [hlin2, hlin, neg_neg]
          _ = HahnSeries.C (ζ : ℂ) * (1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) ^ 2 := by ring
      have hxm_ne : x₀ ^ m ≠ 0 := pow_ne_zero m hx0_ne
      have h1_neg_rw : 1 - (x₀ ^ m)⁻¹ = -(x₀ ^ m)⁻¹ * (1 - x₀ ^ m) := by
        field_simp [hxm_ne]; ring
      have h2_neg_rw : 1 - HahnSeries.C (ζ : ℂ) * (x₀ ^ m)⁻¹ =
          (x₀ ^ m)⁻¹ * (x₀ ^ m - HahnSeries.C (ζ : ℂ)) := by
        field_simp [hxm_ne]
      have hsub_ne : x₀ ^ m - HahnSeries.C (ζ : ℂ) ≠ 0 := fun h ↦ by
        apply hden_neg; rw [h2_neg_rw, h, mul_zero]
      rw [h1_neg_rw, h2_neg_rw, mul_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
        mul_inv, inv_inv]
      have hcancel_xm : (-1 : ℂ⸨X⸩) ^ m * (x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2) * (x₀ ^ m)⁻¹) *
            (-(x₀ ^ m)⁻¹ * (1 - x₀ ^ m)) * HahnSeries.C (ζ : ℂ) *
            (((x₀ ^ m) ^ 2) * ((x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2)⁻¹) =
          -((-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2) * (1 - x₀ ^ m) *
            HahnSeries.C (ζ : ℂ) * ((x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2)⁻¹) := by
        calc _ = -((-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2) *
                (((x₀ ^ m)⁻¹ ^ 2) * (x₀ ^ m) ^ 2) * (1 - x₀ ^ m) *
                HahnSeries.C (ζ : ℂ) * ((x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2)⁻¹) := by ring
          _ = _ := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hxm_ne), mul_one]
      rw [hcancel_xm]
      have hswap_den : HahnSeries.C (ζ : ℂ) * ((x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2)⁻¹ =
          HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * ((1 - HahnSeries.C ((ζ⁻¹ : ℂˣ) : ℂ) * x₀ ^ m) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero 2 hsub_ne)
          (pow_ne_zero 2 h1zinv), mul_comm _ ((x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2)]
        exact hsq_rel.symm
      calc -((-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2) * (1 - x₀ ^ m) *
              HahnSeries.C (ζ : ℂ) * ((x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2)⁻¹)
          = -((-1 : ℂ⸨X⸩) ^ m * x₀ ^ ((m : ℤ) * (3 * (m : ℤ) + 1) / 2) * (1 - x₀ ^ m) *
              (HahnSeries.C (ζ : ℂ) * ((x₀ ^ m - HahnSeries.C (ζ : ℂ)) ^ 2)⁻¹)) := by ring
        _ = _ := by rw [hswap_den]; ring
    rw [hbil_pos, hbil_neg]
    field_simp [h1zm, h1zinv]; ring
  have hRHS_eps1 : extractEps1 Fα.hsum = -(rankZetaBilateralFamily ζ x₀).hsum := by
    ext d
    have hfin1 := Fα.finite_co_support d
    have hfin2 := (rankZetaBilateralFamily ζ x₀).finite_co_support d
    set N : ℕ := max (hfin1.toFinset.sup id + 1) (hfin2.toFinset.sup Int.natAbs + 1)
    have hN1 : hfin1.toFinset.sup id + 1 ≤ N := le_max_left _ _
    have hN2 : hfin2.toFinset.sup Int.natAbs + 1 ≤ N := le_max_right _ _
    have hsupp1 : Function.support (fun r ↦ (Fα r).coeff d) ⊆ Finset.range (N + 1) := by
      intro r hr; rw [Finset.mem_coe, Finset.mem_range]
      have hle := Finset.le_sup (f := id) (hfin1.mem_toFinset.mpr hr); dsimp at hle; omega
    have hsupp2 : Function.support (fun n ↦ (rankZetaBilateralFamily ζ x₀ n).coeff d) ⊆
        Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro n hn; rw [Finset.mem_coe, Finset.mem_Icc]
      have hle := Finset.le_sup (f := Int.natAbs) (hfin2.mem_toFinset.mpr hn); omega
    rw [extractEps1_coeff, HahnSeries.SummableFamily.coeff_hsum,
      finsum_eq_sum_of_support_subset _ hsupp1, ← HahnSeries.coeff_sum,
      Finset.sum_range_succ', hFα, pow_zero, show (0 : ℕ) ^ 2 = 0 by norm_num, pow_zero,
      one_mul, one_mul, QCalculus.rankBaileyAlpha_zero, HahnSeries.coeff_add,
      HahnSeries.coeff_add]
    have h10 : ((1 : (ℂ⸨X⸩)⸨X⸩).coeff d).coeff 1 = 0 := by
      by_cases hd : d = 0 <;> simp [hd]
    rw [h10, add_zero, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
    have hsum1 : ∑ r ∈ Finset.range N, ((Fα (r + 1)).coeff d).coeff 1 =
        ∑ r ∈ Finset.range N, (extractEps1 (Fα (r + 1))).coeff d := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [extractEps1_coeff]
    rw [hsum1]
    simp_rw [hFα_eps1, HahnSeries.coeff_neg, HahnSeries.coeff_add]
    rw [HahnSeries.SummableFamily.coeff_hsum,
      finsum_eq_sum_of_support_subset _ hsupp2, finset_sum_Icc_symm _ N,
      rankZetaBilateralFamily_apply ζ (by simp [x₀]), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      HahnSeries.coeff_zero, zero_add, ← Finset.sum_neg_distrib]
  rw [← hLHS_eps1, hwb, hRHS_eps1]

private lemma sum_isPrimitiveRoot_zpow {ζ : ℂ} {k : ℕ} (hζ : IsPrimitiveRoot ζ k)
    (l : ℤ) : ∑ j ∈ Finset.range k, (ζ ^ l) ^ j = if (k : ℤ) ∣ l then (k : ℂ) else 0 := by
  split_ifs with hdiv
  · have h1 : ζ ^ l = 1 := (hζ.zpow_eq_one_iff_dvd l).mpr hdiv
    simp [h1]
  · have hne : ζ ^ l ≠ 1 := fun h ↦ hdiv ((hζ.zpow_eq_one_iff_dvd l).mp h)
    have hpowk : (ζ ^ l) ^ k = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hmul : (∑ j ∈ Finset.range k, (ζ ^ l) ^ j) * (1 - ζ ^ l) = 0 := by
      rw [geom_sum_mul_neg, hpowk, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne.symm)

private lemma ntDiffSeries_eq_sum_rankZetaWeighted {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k - 1) :
    let ζ₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
    let u₀ : ℂˣ := Units.mk0 ζ₁ (Complex.exp_ne_zero _)
    (ntDiffSeries ℂ b k : ℂ⸨X⸩) = -(1 / (k : ℂ⸨X⸩)) *
      ∑ j ∈ Finset.range k, HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) *
        (rankZetaWeightedSeries (u₀ ^ (j : ℤ)) : ℂ⸨X⸩) := by
  intro ζ₁ u₀
  have hk_pos : 0 < k := by omega
  have hζ₁ : IsPrimitiveRoot ζ₁ k := Complex.isPrimitiveRoot_exp k hk_pos.ne'
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hps : ntDiffSeries ℂ b k = -(1 / (k : ℂ)) •
      ∑ j ∈ Finset.range k, (ζ₁ ^ (-(b : ℤ) * j)) • rankZetaWeightedSeries (u₀ ^ (j : ℤ)) := by
    ext n
    rw [coeff_ntDiffSeries, map_smul, map_sum, smul_eq_mul]
    have hsum_j : ∑ j ∈ Finset.range k,
          PowerSeries.coeff n ((ζ₁ ^ (-(b : ℤ) * j)) • rankZetaWeightedSeries (u₀ ^ (j : ℤ))) =
        ∑ p : n.Partition, (p.rank : ℂ) *
          ∑ j ∈ Finset.range k, (ζ₁ ^ (p.rank - (b : ℤ))) ^ j := by
      simp_rw [map_smul, smul_eq_mul, coeff_rankZetaWeightedSeries, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hzpow : ((u₀ ^ (j : ℤ)) ^ p.rank : ℂˣ) = (u₀ ^ (p.rank * (j : ℤ)) : ℂˣ) := by
        rw [← zpow_mul, mul_comm]
      have hval : (((u₀ ^ (j : ℤ)) ^ p.rank : ℂˣ) : ℂ) = ζ₁ ^ (p.rank * (j : ℤ)) := by
        rw [hzpow, Units.val_zpow_eq_zpow_val]; rfl
      rw [hval, show (ζ₁ ^ (p.rank - (b : ℤ))) ^ j =
          ζ₁ ^ (-(b : ℤ) * (j : ℤ)) * ζ₁ ^ (p.rank * (j : ℤ)) by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Complex.exp_ne_zero _)]; congr 1; ring]
      ring
    rw [hsum_j]
    simp_rw [sum_isPrimitiveRoot_zpow hζ₁]
    have hflt : -(1 / (k : ℂ)) * ∑ p : n.Partition, (p.rank : ℂ) *
          (if (k : ℤ) ∣ p.rank - (b : ℤ) then (k : ℂ) else 0) =
        -∑ p ∈ (Finset.univ : Finset n.Partition).filter
          (fun p ↦ p.rank ≡ (b : ℤ) [ZMOD (k : ℤ)]), (p.rank : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hdvd_iff : (k : ℤ) ∣ p.rank - (b : ℤ) ↔ p.rank ≡ (b : ℤ) [ZMOD (k : ℤ)] := by
        rw [Int.modEq_comm, Int.modEq_iff_dvd]
      split_ifs with h1 h2 h2
      · field_simp [hkC]
      · exact False.elim (h2 (hdvd_iff.mp h1))
      · exact False.elim (h1 (hdvd_iff.mpr h2))
      · ring
    rw [hflt]
    have hnt := congrArg (Int.cast (R := ℂ))
      (Nat.Partition.beckNT_sub_conjugate_eq_sum_rank (by omega : b ≤ k) n)
    simpa [Nat.cast_sub (by omega : b ≤ k)] using hnt
  have hcoe := congrArg (fun p : ℂ⟦X⟧ ↦ (p : ℂ⸨X⸩)) hps
  rw [PowerSeries.coe_smul, map_sum] at hcoe
  simp_rw [PowerSeries.coe_smul, ← HahnSeries.C_mul_eq_smul] at hcoe
  refine hcoe.trans ?_
  have hC : (HahnSeries.C (-(1 / (k : ℂ))) : ℂ⸨X⸩) = -(1 / (k : ℂ⸨X⸩)) := by
    rw [map_neg, map_div₀, map_one, map_natCast]
  rw [hC]

private lemma root_of_unity_sum_inv_one_sub_sq {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k - 1)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) {u : ℂ⸨X⸩} (hu : u ^ k ≠ 1) :
    ∑ j ∈ Finset.range k,
        HahnSeries.C (ζ ^ (((1 : ℤ) - b) * j)) / (1 - HahnSeries.C (ζ ^ j) * u) ^ 2 =
      (k : ℂ⸨X⸩) * ((k : ℂ⸨X⸩) * u ^ (b - 1) / (1 - u ^ k) ^ 2 -
        ((k - b : ℕ) : ℂ⸨X⸩) * u ^ (b - 1) / (1 - u ^ k)) := by
  have hk_pos : 0 < k := by omega
  have h1uk : 1 - u ^ k ≠ 0 := sub_ne_zero.mpr hu.symm
  have hden : ∀ j : ℕ, 1 - HahnSeries.C (ζ ^ j) * u ≠ 0 := fun j h0 ↦ by
    have h1 : (HahnSeries.C (ζ ^ j) * u) ^ k = u ^ k := by
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j k, pow_mul, hζ.pow_eq_one, one_pow, map_one,
        one_mul]
    have h2 : HahnSeries.C (ζ ^ j) * u = 1 := (sub_eq_zero.mp h0).symm
    rw [h2, one_pow] at h1; exact hu h1.symm
  have hgeom : ∀ j : ℕ, (1 - u ^ k) / (1 - HahnSeries.C (ζ ^ j) * u) =
      ∑ m ∈ Finset.range k, HahnSeries.C (ζ ^ (m * j)) * u ^ m := fun j ↦ by
    rw [div_eq_iff (hden j)]
    have h1 : (HahnSeries.C (ζ ^ j) * u) ^ k = u ^ k := by
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j k, pow_mul, hζ.pow_eq_one, one_pow, map_one,
        one_mul]
    rw [← h1, ← geom_sum_mul_neg]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j m]
  have hsq : (1 - u ^ k) ^ 2 * ∑ j ∈ Finset.range k,
        HahnSeries.C (ζ ^ (((1 : ℤ) - b) * j)) / (1 - HahnSeries.C (ζ ^ j) * u) ^ 2 =
      ∑ m₁ ∈ Finset.range k, ∑ m₂ ∈ Finset.range k, u ^ (m₁ + m₂) *
        HahnSeries.C (∑ j ∈ Finset.range k, (ζ ^ ((m₁ + m₂ : ℤ) + 1 - b)) ^ j) := by
    rw [Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range k,
          (1 - u ^ k) ^ 2 * (HahnSeries.C (ζ ^ (((1 : ℤ) - b) * j)) /
            (1 - HahnSeries.C (ζ ^ j) * u) ^ 2) =
        ∑ j ∈ Finset.range k, ∑ m₁ ∈ Finset.range k, ∑ m₂ ∈ Finset.range k,
          u ^ (m₁ + m₂) * HahnSeries.C ((ζ ^ ((m₁ + m₂ : ℤ) + 1 - b)) ^ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : (1 - u ^ k) ^ 2 * (HahnSeries.C (ζ ^ (((1 : ℤ) - b) * j)) /
            (1 - HahnSeries.C (ζ ^ j) * u) ^ 2) =
          HahnSeries.C (ζ ^ (((1 : ℤ) - b) * j)) *
            ((1 - u ^ k) / (1 - HahnSeries.C (ζ ^ j) * u)) ^ 2 := by
        field_simp [hden j]
      rw [hterm, hgeom j, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hzpow : (ζ ^ ((m₁ + m₂ : ℤ) + 1 - b)) ^ j =
          ζ ^ (((1 : ℤ) - b) * j) * (ζ ^ (m₁ * j) * ζ ^ (m₂ * j)) := by
        rw [← zpow_natCast, ← zpow_mul, ← pow_add, ← zpow_natCast,
          ← zpow_add₀ (hζ.ne_zero hk_pos.ne')]
        congr 1; push_cast; ring
      rw [hzpow, map_mul, map_mul, pow_add]; ring
    rw [hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [← Finset.mul_sum, ← map_sum]
  have hRHS_eq : (1 - u ^ k) ^ 2 * ((k : ℂ⸨X⸩) * ((k : ℂ⸨X⸩) * u ^ (b - 1) / (1 - u ^ k) ^ 2 -
        ((k - b : ℕ) : ℂ⸨X⸩) * u ^ (b - 1) / (1 - u ^ k))) =
      (k : ℂ⸨X⸩) * ((b : ℂ⸨X⸩) * u ^ (b - 1) + ((k - b : ℕ) : ℂ⸨X⸩) * u ^ (k + b - 1)) := by
    have hpow_kb : u ^ (k + b - 1) = u ^ (b - 1) * u ^ k := by
      rw [← pow_add, show b - 1 + k = k + b - 1 by omega]
    have hnat : ((k - b : ℕ) : ℂ⸨X⸩) = (k : ℂ⸨X⸩) - (b : ℂ⸨X⸩) := by
      rw [Nat.cast_sub (by omega)]
    rw [hpow_kb]; field_simp [h1uk]; rw [hnat]; ring
  have hmain : (1 - u ^ k) ^ 2 * ∑ j ∈ Finset.range k,
        HahnSeries.C (ζ ^ (((1 : ℤ) - b) * j)) / (1 - HahnSeries.C (ζ ^ j) * u) ^ 2 =
      (k : ℂ⸨X⸩) * ((b : ℂ⸨X⸩) * u ^ (b - 1) + ((k - b : ℕ) : ℂ⸨X⸩) * u ^ (k + b - 1)) := by
    rw [hsq]
    simp_rw [sum_isPrimitiveRoot_zpow hζ]
    have hterm_eq : ∀ m₁ ∈ Finset.range k, ∀ m₂ ∈ Finset.range k,
        u ^ (m₁ + m₂) * HahnSeries.C (if (k : ℤ) ∣ (m₁ + m₂ : ℤ) + 1 - b then (k : ℂ) else 0) =
          (if m₁ + m₂ = b - 1 then (k : ℂ⸨X⸩) * u ^ (b - 1) else 0) +
          (if m₁ + m₂ = k + b - 1 then (k : ℂ⸨X⸩) * u ^ (k + b - 1) else 0) := by
      intro m₁ hm₁ m₂ hm₂
      rw [Finset.mem_range] at hm₁ hm₂
      have hdvd_iff : (k : ℤ) ∣ (m₁ + m₂ : ℤ) + 1 - b ↔
          m₁ + m₂ = b - 1 ∨ m₁ + m₂ = k + b - 1 := by
        constructor
        · rintro ⟨t, ht⟩
          have hk_ge : (1 : ℤ) ≤ k := by omega
          have hlt1 : -1 < t := by
            by_contra h
            have hle : t ≤ -1 := by omega
            have hkt : (k : ℤ) * t ≤ -(k : ℤ) := by nlinarith
            omega
          have hlt2 : t < 2 := by
            by_contra h
            have hge : 2 ≤ t := by omega
            have hkt : 2 * (k : ℤ) ≤ (k : ℤ) * t := by nlinarith
            omega
          have ht0 : t = 0 ∨ t = 1 := by omega
          rcases ht0 with rfl | rfl <;> omega
        · rintro (h | h)
          · exact ⟨0, by omega⟩
          · exact ⟨1, by omega⟩
      by_cases h1 : m₁ + m₂ = b - 1
      · have h2 : m₁ + m₂ ≠ k + b - 1 := by omega
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hdvd_iff.mpr (Or.inl h1)) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn),
          ite_eq_right_iff.mpr (fun hn ↦ absurd hn h2), h1, add_zero]
        simp [mul_comm]
      · by_cases h2 : m₁ + m₂ = k + b - 1
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (hdvd_iff.mpr (Or.inr h2)) hn),
            ite_eq_right_iff.mpr (fun hn ↦ absurd hn h1),
            ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn), h2, zero_add]
          simp [mul_comm]
        · have hnot : ¬ (k : ℤ) ∣ (m₁ + m₂ : ℤ) + 1 - b := by rw [hdvd_iff]; tauto
          simp [hnot, h1, h2]
    have hsum_congr : (∑ m₁ ∈ Finset.range k, ∑ m₂ ∈ Finset.range k,
          u ^ (m₁ + m₂) * HahnSeries.C (if (k : ℤ) ∣ (m₁ + m₂ : ℤ) + 1 - b then (k : ℂ) else 0)) =
        (∑ m₁ ∈ Finset.range k, ∑ m₂ ∈ Finset.range k,
          if m₁ + m₂ = b - 1 then (k : ℂ⸨X⸩) * u ^ (b - 1) else 0) +
        (∑ m₁ ∈ Finset.range k, ∑ m₂ ∈ Finset.range k,
          if m₁ + m₂ = k + b - 1 then (k : ℂ⸨X⸩) * u ^ (k + b - 1) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m₂ hm₂ ↦ hterm_eq m₁ hm₁ m₂ hm₂
    rw [hsum_congr]
    have hc1 : ∑ m₁ ∈ Finset.range k, ∑ m₂ ∈ Finset.range k,
          (if m₁ + m₂ = b - 1 then (k : ℂ⸨X⸩) * u ^ (b - 1) else 0) =
        (k : ℂ⸨X⸩) * ((b : ℂ⸨X⸩) * u ^ (b - 1)) := by
      have hinner : ∀ m₁ ∈ Finset.range k,
          ∑ m₂ ∈ Finset.range k, (if m₁ + m₂ = b - 1 then (k : ℂ⸨X⸩) * u ^ (b - 1) else 0) =
            if m₁ < b then (k : ℂ⸨X⸩) * u ^ (b - 1) else 0 := fun m₁ _ ↦ by
        split_ifs with hm1
        · rw [Finset.sum_eq_single (b - 1 - m₁)]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m₁ + (b - 1 - m₁) = b - 1) h)]
          · intro m₂ _ hne; rw [ite_eq_right_iff.mpr (by omega)]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · exact Finset.sum_eq_zero fun m₂ _ ↦ ite_eq_right_iff.mpr (by omega)
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
        show (Finset.range k).filter (· < b) = Finset.range b by
          ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hc2 : ∑ m₁ ∈ Finset.range k, ∑ m₂ ∈ Finset.range k,
          (if m₁ + m₂ = k + b - 1 then (k : ℂ⸨X⸩) * u ^ (k + b - 1) else 0) =
        (k : ℂ⸨X⸩) * (((k - b : ℕ) : ℂ⸨X⸩) * u ^ (k + b - 1)) := by
      have hinner : ∀ m₁ ∈ Finset.range k,
          ∑ m₂ ∈ Finset.range k, (if m₁ + m₂ = k + b - 1 then (k : ℂ⸨X⸩) * u ^ (k + b - 1) else 0) =
            if b ≤ m₁ then (k : ℂ⸨X⸩) * u ^ (k + b - 1) else 0 := fun m₁ hm1 ↦ by
        rw [Finset.mem_range] at hm1
        split_ifs with hm1'
        · rw [Finset.sum_eq_single (k + b - 1 - m₁)]
          · rw [ite_eq_left_iff.mpr (fun h ↦
              absurd (by omega : m₁ + (k + b - 1 - m₁) = k + b - 1) h)]
          · intro m₂ hm₂ hne; rw [Finset.mem_range] at hm₂; rw [ite_eq_right_iff.mpr (by omega)]
          · intro hnot; exfalso; apply hnot; rw [Finset.mem_range]; omega
        · exact Finset.sum_eq_zero fun m₂ hm₂ ↦ by
            rw [Finset.mem_range] at hm₂; exact ite_eq_right_iff.mpr (by omega)
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter,
        show (Finset.range k).filter (b ≤ ·) = Finset.Ico b k by
          ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    rw [hc1, hc2]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 h1uk) (hmain.trans hRHS_eq.symm)

private lemma mapRingHom_hsum {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : HahnSeries.SummableFamily ℤ R ι) (t : HahnSeries.SummableFamily ℤ S ι)
    (hst : ∀ i : ι, HahnSeries.mapRingHom φ (s i) = t i) :
    HahnSeries.mapRingHom φ s.hsum = t.hsum := by
  ext d
  simp only [HahnSeries.coeff_mapRingHom, HahnSeries.SummableFamily.coeff_hsum,
    map_finsum φ (s.finite_co_support d)]
  congr 1; ext i; rw [← hst i, HahnSeries.coeff_mapRingHom]

/-- **Mao's Lemma 2.1 (`\eqref{gen7121}`)**: for $1 \le b \le k - 1$,
$\sum_{n=0}^\infty (NT(b, k, n) - NT(k - b, k, n)) q^n = \frac{k}{J_1} \sum_{n \neq 0}
\frac{(-1)^n q^{n(3n+1)/2 + (b-1)n}(1 - q^n)}{(1 - q^{kn})^2} - \frac{k - b}{J_1}
\sum_{n \neq 0} \frac{(-1)^n q^{n(3n+1)/2 + (b-1)n}(1 - q^n)}{1 - q^{kn}}$. -/
theorem mao_nt_diff_genfun {b k : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k - 1) :
    let q : ℚ⸨X⸩ := HahnSeries.single 1 (1 : ℚ)
    ((ntDiffSeries ℚ b k : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ((k : ℚ⸨X⸩) / jSeries 1 q) * (rankTermSqFamily b k q).hsum -
        (((k - b : ℕ) : ℚ⸨X⸩) / jSeries 1 q) * (rankTermLinFamily b k q).hsum := by
  intro q
  let φ : ℚ⸨X⸩ →+* ℂ⸨X⸩ := HahnSeries.mapRingHom (Rat.castHom ℂ)
  have hφ_inj : Function.Injective φ := HahnSeries.mapRingHom_injective Rat.cast_injective
  let x₀ : ℂ⸨X⸩ := HahnSeries.single 1 (1 : ℂ)
  have hq_map : φ q = x₀ := by
    ext d; by_cases hd : d = 1 <;> simp [φ, q, x₀, HahnSeries.coeff_mapRingHom, hd]
  have hk_pos : 0 < k := by omega
  have hζ₁ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / k)) k :=
    Complex.isPrimitiveRoot_exp k hk_pos.ne'
  let ζ₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  let u₀ : ℂˣ := Units.mk0 ζ₁ (Complex.exp_ne_zero _)
  have hLHS_ℂ : jSeries 1 x₀ * (ntDiffSeries ℂ b k : ℂ⸨X⸩) =
      -(1 / (k : ℂ⸨X⸩)) * ∑ j ∈ Finset.range k, HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) *
        (jSeries 1 x₀ * (rankZetaWeightedSeries (u₀ ^ (j : ℤ)) : ℂ⸨X⸩)) := by
    have h1 := ntDiffSeries_eq_sum_rankZetaWeighted hb hbk
    change (ntDiffSeries ℂ b k : ℂ⸨X⸩) = -(1 / (k : ℂ⸨X⸩)) *
      ∑ j ∈ Finset.range k, HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) *
        (rankZetaWeightedSeries (u₀ ^ (j : ℤ)) : ℂ⸨X⸩) at h1
    rw [h1, ← mul_assoc, mul_comm (jSeries 1 x₀) (-(1 / (k : ℂ⸨X⸩))), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrex : ∀ j : ℕ, jSeries 1 x₀ * (rankZetaWeightedSeries (u₀ ^ (j : ℤ)) : ℂ⸨X⸩) =
      -(rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀).hsum := fun j ↦
    rankBailey_extractEps1 (u₀ ^ (j : ℤ))
  simp_rw [hrex] at hLHS_ℂ
  have hsum_comm : ∑ j ∈ Finset.range k, HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) *
        (-(rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀).hsum) =
      -(∑ j ∈ Finset.range k,
        ((HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) : ℂ⸨X⸩) •
          rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀)).hsum := by
    have hsm : ∀ j : ℕ, HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) *
          (-(rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀).hsum) =
        -(((HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) : ℂ⸨X⸩) •
          rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀).hsum) := fun j ↦ by
      rw [HahnSeries.SummableFamily.hsum_smul]; ring
    simp_rw [hsm, Finset.sum_neg_distrib]; congr 1
    induction Finset.range k using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.SummableFamily.hsum_add, ih]
  rw [hsum_comm] at hLHS_ℂ
  have hfam_eq : (1 / (k : ℂ⸨X⸩)) * (∑ j ∈ Finset.range k,
        ((HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) : ℂ⸨X⸩) •
          rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀)).hsum =
      (k : ℂ⸨X⸩) * (rankTermSqFamily b k x₀).hsum -
        ((k - b : ℕ) : ℂ⸨X⸩) * (rankTermLinFamily b k x₀).hsum := by
    rw [← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_smul,
      ← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_sub]
    congr 1; ext n d
    change (((1 / (k : ℂ⸨X⸩)) • ∑ j ∈ Finset.range k,
        (HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) •
          rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀)) n).coeff d =
      (((k : ℂ⸨X⸩) • rankTermSqFamily b k x₀ -
        ((k - b : ℕ) : ℂ⸨X⸩) • rankTermLinFamily b k x₀) n).coeff d
    congr 1
    have hx0_ord : (0 : WithTop ℤ) < x₀.orderTop := by simp [x₀]
    simp only [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
      HahnSeries.SummableFamily.sub_apply, summableFamily_sum_apply]
    by_cases hn : n = 0
    · subst hn
      rw [rankTermSqFamily_apply hx0_ord hb hbk 0, rankTermLinFamily_apply hx0_ord hb hbk 0]
      simp [rankZetaBilateralFamily_apply _ hx0_ord 0]
    · have hx0_ne : x₀ ≠ 0 := by simp [x₀]
      have hpow_kn : (x₀ ^ n) ^ k ≠ 1 := fun h1 ↦ by
        have hc := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff 0) h1
        have hpow_eq : x₀ ^ (n * (k : ℤ)) = HahnSeries.single (n * (k : ℤ)) (1 : ℂ) :=
          single_one_zpow (n * (k : ℤ))
        rw [← zpow_natCast, ← zpow_mul, hpow_eq,
          HahnSeries.coeff_single_of_ne (mul_ne_zero hn (by omega)).symm] at hc
        simp at hc
      have hrou := root_of_unity_sum_inv_one_sub_sq hb hbk hζ₁ hpow_kn
      have hkC : (k : ℂ⸨X⸩) ≠ 0 := by
        rw [← map_natCast (HahnSeries.C : ℂ →+* ℂ⸨X⸩)]
        exact HahnSeries.C_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne')
      simp only [rankZetaBilateralFamily_apply _ hx0_ord n, ite_eq_right hn,
        rankTermSqFamily_apply hx0_ord hb hbk n, rankTermLinFamily_apply hx0_ord hb hbk n]
      have hterm_rw : ∀ j ∈ Finset.range k,
          HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) *
            ((-1 : ℂ⸨X⸩) ^ n * x₀ ^ (n * (3 * n + 1) / 2) * (1 - x₀ ^ n) *
              HahnSeries.C (((u₀ ^ (j : ℤ) : ℂˣ) : ℂ)) /
              (1 - HahnSeries.C (((u₀ ^ (j : ℤ) : ℂˣ) : ℂ)) * x₀ ^ n) ^ 2) =
          ((-1 : ℂ⸨X⸩) ^ n * x₀ ^ (n * (3 * n + 1) / 2) * (1 - x₀ ^ n)) *
            (HahnSeries.C (ζ₁ ^ (((1 : ℤ) - b) * j)) /
              (1 - HahnSeries.C (ζ₁ ^ j) * x₀ ^ n) ^ 2) := fun j _ ↦ by
        have hval : (((u₀ ^ (j : ℤ) : ℂˣ) : ℂ)) = ζ₁ ^ j := by
          rw [Units.val_zpow_eq_zpow_val, zpow_natCast]; rfl
        have hc_mul : (HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) : ℂ⸨X⸩) * HahnSeries.C (ζ₁ ^ j) =
            HahnSeries.C (ζ₁ ^ (((1 : ℤ) - b) * j)) := by
          rw [← map_mul]; apply congrArg (HahnSeries.C : ℂ →+* ℂ⸨X⸩)
          rw [← zpow_natCast ζ₁ j, ← zpow_add₀ (Complex.exp_ne_zero _)]
          exact congrArg (ζ₁ ^ ·) (by ring)
        rw [hval, ← hc_mul]; ring
      rw [Finset.sum_congr rfl hterm_rw, ← Finset.mul_sum, hrou]
      have hxb : x₀ ^ (n * (3 * n + 1) / 2) * (x₀ ^ n) ^ (b - 1) =
          x₀ ^ (n * (3 * n + 1) / 2 + ((b : ℤ) - 1) * n) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hx0_ne, Nat.cast_sub hb]; congr 1; ring
      have hxk : (x₀ ^ n) ^ k = x₀ ^ ((k : ℤ) * n) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      have h1xk : 1 - x₀ ^ ((k : ℤ) * n) ≠ 0 := fun h0 ↦
        hpow_kn (by rw [hxk]; exact (sub_eq_zero.mp h0).symm)
      rw [hxk]; field_simp [hkC, h1xk]
      rw [← hxb]; ring
  have hℂ : ((ntDiffSeries ℂ b k : ℂ⟦X⟧) : ℂ⸨X⸩) =
      ((k : ℂ⸨X⸩) / jSeries 1 x₀) * (rankTermSqFamily b k x₀).hsum -
        (((k - b : ℕ) : ℂ⸨X⸩) / jSeries 1 x₀) * (rankTermLinFamily b k x₀).hsum := by
    have hj_ne : jSeries 1 x₀ ≠ 0 := jSeries_ne_zero one_pos (by simp [x₀])
    rw [show -(1 / (k : ℂ⸨X⸩)) * -(∑ j ∈ Finset.range k,
        ((HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) : ℂ⸨X⸩) •
          rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀)).hsum =
      (1 / (k : ℂ⸨X⸩)) * (∑ j ∈ Finset.range k,
        ((HahnSeries.C (ζ₁ ^ (-(b : ℤ) * j)) : ℂ⸨X⸩) •
          rankZetaBilateralFamily (u₀ ^ (j : ℤ)) x₀)).hsum
      by ring, hfam_eq] at hLHS_ℂ
    have hdiv := congrArg (· / jSeries 1 x₀) hLHS_ℂ
    field_simp [hj_ne] at hdiv ⊢
    linear_combination hdiv
  apply hφ_inj
  have hnt_map : φ ((ntDiffSeries ℚ b k : ℚ⟦X⟧) : ℚ⸨X⸩) = ((ntDiffSeries ℂ b k : ℂ⟦X⟧) : ℂ⸨X⸩) := by
    ext d; simp only [φ, HahnSeries.coeff_mapRingHom, PowerSeries.coeff_coe]; split_ifs <;> simp
  have hj_map : φ (jSeries 1 q) = jSeries 1 x₀ := by
    have hq_ord : 0 < q.orderTop := by simp [q]
    have hx_ord : 0 < (q.map (Rat.castHom ℂ)).orderTop := by
      rw [← HahnSeries.mapRingHom_apply]
      change 0 < (φ q).orderTop
      rw [hq_map]; simp [x₀]
    rw [jSeries_def, jSeries_def, pow_one, pow_one]
    dsimp only [φ]
    rw [HahnSeries.mapRingHom_apply, map_qPochInf (Rat.castHom ℂ) q hq_ord hx_ord,
      ← HahnSeries.mapRingHom_apply]
    have hq_map' : HahnSeries.mapRingHom (Rat.castHom ℂ) q = x₀ := hq_map
    rw [hq_map']
  have hsq_map : φ (rankTermSqFamily b k q).hsum = (rankTermSqFamily b k x₀).hsum :=
    mapRingHom_hsum (Rat.castHom ℂ) _ _ fun n ↦ by
      by_cases hn : n = 0
      · simp [hn, rankTermSqFamily_apply, show (0 : WithTop ℤ) < q.orderTop by simp [q],
          show (0 : WithTop ℤ) < x₀.orderTop by simp [x₀], hb, hbk]
      · simp only [rankTermSqFamily_apply (show (0 : WithTop ℤ) < q.orderTop by simp [q]) hb hbk n,
          rankTermSqFamily_apply (show (0 : WithTop ℤ) < x₀.orderTop by simp [x₀]) hb hbk n,
          ite_eq_right hn, map_div₀, map_mul, map_sub, map_one, map_pow, map_zpow₀, map_neg]
        change ((-1 : ℂ⸨X⸩) ^ n) * (φ q) ^ _ * (1 - (φ q) ^ n) / (1 - (φ q) ^ ((k : ℤ) * n)) ^ 2 = _
        rw [hq_map]
  have hlin_map : φ (rankTermLinFamily b k q).hsum = (rankTermLinFamily b k x₀).hsum :=
    mapRingHom_hsum (Rat.castHom ℂ) _ _ fun n ↦ by
      by_cases hn : n = 0
      · simp [hn, rankTermLinFamily_apply, show (0 : WithTop ℤ) < q.orderTop by simp [q],
          show (0 : WithTop ℤ) < x₀.orderTop by simp [x₀], hb, hbk]
      · simp only [rankTermLinFamily_apply (show (0 : WithTop ℤ) < q.orderTop by simp [q]) hb hbk n,
          rankTermLinFamily_apply (show (0 : WithTop ℤ) < x₀.orderTop by simp [x₀]) hb hbk n,
          ite_eq_right hn, map_div₀, map_mul, map_sub, map_one, map_zpow₀, map_neg]
        change ((-1 : ℂ⸨X⸩) ^ n) * (φ q) ^ _ * (1 - (φ q) ^ n) / (1 - (φ q) ^ ((k : ℤ) * n)) = _
        rw [hq_map]
  rw [hnt_map, map_sub, map_mul, map_mul, map_div₀, map_div₀, map_natCast, map_natCast,
    hj_map, hsq_map, hlin_map]
  exact hℂ

end Papers.arxiv_2307_09853
