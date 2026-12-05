/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted from Jiangtao Li (https://arxiv.org/abs/2309.10259v1); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2309_10259/README.md. -/
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2309_10259.CantorSetProperties
public import Papers.arxiv_2309_10259.LimitingIntegrals
/-!
# Deformation Function, Jump Function, and Cantor Image Structure
Formalizes the deformation function $F_n = \eta_n \circ \tau^{-1}$ and its continuity off
dyadic rationals and at $0^+$ and $1^-$, the dyadic jump weight $h_n(y)$ supported on
$\tau(\widehat{\mathcal{T}}^R)$ (Lemma 4.2), absolute convergence of $\sum h_n(y)$
(Lemma 4.3), the jump function $H_n(x) = \sum_{y < x} h_n(y)$ with its bounded
variation, left-continuity, right limits, discontinuity on $\tau(\widehat{\mathcal{T}}^R)$, and
$0^+$ limit (Theorem 1.2), and the bi-Lipschitz equivalence between
$C_{\frac{1}{n+2}} \setminus C_{\frac{1}{n+2}}^b$ and $\mathrm{Im}(H_n)$ yielding
$\dim_{\mathrm{H}} \mathrm{Im}(H_n) = \frac{\log 2}{\log(n+2)}$ (Lemma 4.4).
## Main declarations (`Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation`)
- **Deformation function $F_n$**: `deformFn`, `deformFn_mem_Ioc`, `mapsTo_deformFn_Ioi_one`,
  `eta_tailConstSeq_one_sub_rationalDeform_le`, `tendsto_deformFn_nhdsWithin_zero`,
  `continuousWithinAt_deformFn_of_notMem_dyadic`, `continuousWithinAt_deformFn_Iio_one`.
- **Dyadic jump weights (Lemma 4.2, Lemma 4.3)**: `dyadicRepList`, `jumpWeightList`,
  `jumpWeight`, `jumpWeight_tau_dyadicFinRep_eq_sub`, `jumpWeight_bounds`, `jumpWeight_pos`,
  `summable_jumpWeight`, `summable_abs_jumpWeight`, `tsum_jumpWeight_le`.
- **Jump function $H_n$ (Theorem 1.2, Lemma 4.4)**: `jumpFn`, `jumpFn_strictMonoOn`,
  `boundedVariationOn_jumpFn`, `continuousWithinAt_jumpFn_Iio`, `tendsto_jumpFn_nhdsWithin_Ioi`,
  `tendsto_jumpFn_nhdsWithin_zero`, `not_mapsTo_jumpFn_Ioi_one`,
  `not_continuousWithinAt_jumpFn_of_mem_dyadic`, `continuousAt_jumpFn_of_notMem_dyadic`,
  `jumpFn_tau_sub_bounds`, `cantorToJumpFn`, `biLipschitzOnWith_cantorToJumpFn`,
  `bijOn_cantorToJumpFn`, `dimH_image_jumpFn`.
## Source correspondence
Corresponds to `main.tex`, Section 1 (`lines 157–158`,
Theorem 1.2) and Section 4 (`lines 603–899`, Lemma 4.2, Lemma 4.3,
Lemma 4.4, and the continuity/tail analysis in Theorem 4.5).
-/

@[expose] public section

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private Cube-Integral, Tail-Difference, and Series Helpers -/

private abbrev PosList := {u : List ℕ // u ≠ [] ∧ ∀ c ∈ u, 1 ≤ c}

private lemma integrableOn_box_of_continuous {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (hφ : Continuous φ) : IntegrableOn φ (box N) :=
  hφ.continuousOn.integrableOn_compact (isCompact_box N)

private lemma boxIntegral_mono_on_openBox {N : ℕ} {φ ψ : (Fin N → ℝ) → ℝ}
    (hφ : IntegrableOn φ (box N)) (hψ : IntegrableOn ψ (box N))
    (hle : ∀ x ∈ Set.univ.pi (fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1), φ x ≤ ψ x) :
    boxIntegral N φ ≤ boxIntegral N ψ := by
  have hae_set : (Set.univ.pi fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume] box N := by
    rw [box_def, Set.pi_univ_Icc]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  exact setIntegral_mono_ae_restrict hφ hψ ((by
    rw [← Measure.restrict_congr_set hae_set]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) :
    ∀ᵐ x ∂(volume.restrict (box N)), x ∈ Set.univ.pi fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1).mono
    fun x hx ↦ hle x hx)

private lemma subProd_pos_of_mem_openBox {N : ℕ} {x : Fin N → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) : 0 < subProd x N :=
  (subProd_eq_prod_of_le x le_rfl).symm ▸ Finset.prod_pos fun i _ ↦ (hx i (Set.mem_univ i)).1

private lemma subProd_lt_one_of_mem_openBox {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin N ↦ Set.Ioo (0 : ℝ) 1) : subProd x N < 1 := by
  rw [subProd_eq_prod_of_le x le_rfl]; let i0 : Fin N := ⟨0, hN⟩
  rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i0)]
  have hx0 := hx i0 (Set.mem_univ i0)
  nlinarith [hx0.1, hx0.2, Finset.prod_nonneg (s := Finset.univ.erase i0)
      fun i _ ↦ (hx i (Set.mem_univ i)).1.le,
    show ∏ i ∈ Finset.univ.erase i0, x i ≤ 1 by
      simpa using Finset.prod_le_prod₀ (fun i _ ↦ (hx i (Set.mem_univ i)).1.le)
        (fun i _ ↦ (hx i (Set.mem_univ i)).2.le)]

private lemma subProd_cast {M N : ℕ} (h : M = N) (x : Fin N → ℝ) (m : ℕ) :
    subProd (fun i ↦ x (Fin.cast h i)) m = subProd x m := by subst h; rfl

private lemma subProd_castLE {M N : ℕ} (h : M ≤ N) (z : Fin N → ℝ) {m : ℕ} (hm : m ≤ M) :
    subProd (fun i ↦ z (Fin.castLE h i)) m = subProd z m := by
  rw [subProd_def, subProd_def]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < M),
      if i.1 < m then z i else 1) = 1 := Finset.prod_eq_one fun i hi ↦ by
    simp [show ¬ i.1 < m by have := (Finset.mem_filter.mp hi).2; omega]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N ↦ i.1 < M), h1, mul_one]
  exact Finset.prod_bij (fun i _ ↦ Fin.castLE h i)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ hi ↦ Fin.ext (by simpa [Fin.ext_iff] using hi))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma dropLast_sum_add_one_le {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) :
    u.dropLast.sum + 1 ≤ u.sum := by
  have hs := congrArg List.sum (List.dropLast_append_getLast hu)
  rw [List.sum_append, List.sum_singleton] at hs
  have hlast : 1 ≤ u.getLast hu := hu1 _ (List.getLast_mem hu); omega

private lemma rationalDeformIntegrand_append_singleton (n : ℕ) (v : List ℕ) (b : ℕ)
    (z : Fin (v.sum + b) → ℝ) :
    rationalDeformIntegrand n (v ++ [b])
        (fun i ↦ z (Fin.cast (by simp : (v ++ [b]).sum = v.sum + b) i)) =
      rationalDeformIntegrand n v (fun i ↦ z (Fin.castAdd b i)) *
        (1 + geomTailSum n (subProd z (v.sum + b))) := by
  have hsum : (v ++ [b]).sum = v.sum + b := by simp
  have hlen : (v ++ [b]).length = v.length + 1 := by simp
  rw [rationalDeformIntegrand_def, ← (finCongr hlen).symm.prod_comp, Fin.prod_univ_castSucc]
  congr 1
  · rw [rationalDeformIntegrand_def]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [show prefixSum (v ++ [b]) (((finCongr hlen).symm m.castSucc).1 + 1) =
        prefixSum v (m.1 + 1) by simp [finCongr, prefixSum_def,
          List.take_append_of_le_length m.isLt], subProd_cast hsum,
      ← subProd_castLE (Nat.le_add_right v.sum b) z (prefixSum_le_sum v (m.1 + 1))]; rfl
  · rw [show prefixSum (v ++ [b]) (((finCongr hlen).symm (Fin.last v.length)).1 + 1) = v.sum + b
      by rw [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, ← hlen,
        prefixSum_eq_sum_of_le _ le_rfl, hsum], subProd_cast hsum]

private lemma eFn_sub_one_le (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    eFn n t - 1 ≤ (n : ℝ) * Real.exp (n : ℝ) * t := by
  let S : ℝ := ∑ j ∈ Finset.Icc 1 n, t ^ j / (j : ℝ)
  have hS_nt : S ≤ (n : ℝ) * t := (Finset.sum_le_sum fun j hj ↦ (div_le_div_of_nonneg_right
    ((pow_le_pow_of_le_one ht.1 ht.2 (Finset.mem_Icc.mp hj).1).trans_eq (pow_one t))
    (Nat.cast_nonneg j)).trans (div_le_self ht.1 (by
      exact_mod_cast (Finset.mem_Icc.mp hj).1))).trans_eq (by simp [Nat.card_Icc])
  have hexp_sub : Real.exp S - 1 ≤ S * Real.exp S := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-S)) (Real.exp_pos S).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos S).ne'] at h; linarith
  rw [eFn_def]; calc Real.exp S - 1 ≤ S * Real.exp S := hexp_sub
    _ ≤ ((n : ℝ) * t) * Real.exp (n : ℝ) := mul_le_mul hS_nt
        (Real.exp_le_exp.mpr (hS_nt.trans (mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2)))
        (Real.exp_pos S).le (mul_nonneg (Nat.cast_nonneg n) ht.1)
    _ = (n : ℝ) * Real.exp (n : ℝ) * t := by ring

private lemma boxIntegral_rationalDeformIntegrand_mul_subProd_le {n : ℕ} (hn : 1 ≤ n)
    {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * subProd x u.sum) ≤
      Real.exp (2 * (n : ℝ)) * (2 : ℝ)⁻¹ ^ u.sum := by
  rcases Nat.eq_zero_or_pos u.sum with hu0 | _
  · obtain rfl : u = [] := by
      cases u with | nil => rfl | cons c _ => have := hu c List.mem_cons_self; simp at hu0; omega
    simp_rw [show ∀ x : Fin [].sum → ℝ, rationalDeformIntegrand n [] x = 1 from
      fun x ↦ by rw [rationalDeformIntegrand_def]; simp]
    simp only [List.sum_nil, pow_zero, mul_one, boxIntegral_zero, subProd_zero]
    exact Real.one_le_exp (by positivity)
  · have hmono : boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * subProd x u.sum) ≤
        boxIntegral u.sum (fun x ↦
          (∏ i : Fin u.sum, (1 + (n : ℝ) * subProd x (i.1 + 1))) * (subProd x u.sum) ^ 1) :=
      boxIntegral_mono_on (integrableOn_box_of_continuous (by fun_prop))
        (integrableOn_box_of_continuous (by fun_prop)) fun x hx ↦ by
        rw [pow_one]; exact mul_le_mul_of_nonneg_right
          (rationalDeformIntegrand_le_prod_linear n hu hx) (subProd_nonneg_of_mem_box hx _)
    have hlt := boxIntegral_subProd_prod_lt (r := u.sum + 1) (by omega) 1 (u := (n : ℝ))
      (by exact_mod_cast hn)
    simp only [Nat.add_sub_cancel] at hlt; exact (hmono.trans hlt.le).trans_eq (by
      rw [show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num, div_eq_mul_inv, ← inv_pow])

private lemma summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun z : α × β ↦ f z.1 * g z.2) := by
  rw [summable_prod_of_nonneg (fun z ↦ mul_nonneg (hf0 z.1) (hg0 z.2))]
  exact ⟨fun a ↦ hg.mul_left (f a), by simpa [hg.tsum_mul_left] using hf.mul_right (∑' b, g b)⟩

private lemma finPosSeq_summable_and_tsum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) (r : ℕ) :
    Summable (fun p : Fin r → ℕ ↦ q ^ (∑ i : Fin r, (p i + 1))) ∧
      (∑' p : Fin r → ℕ, q ^ (∑ i : Fin r, (p i + 1))) = (q / (1 - q)) ^ r := by
  have hq_lt1 : q < 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ q ^ (k + 1)) :=
    (summable_geometric_of_lt_one hq₀ hq_lt1).comp_injective Nat.succ_injective
  have hgeom_tsum : (∑' k : ℕ, q ^ (k + 1)) = q / (1 - q) := by
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq_lt1, div_eq_mul_inv]
  induction r with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ r ih =>
    let e : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) :=
      { toFun := fun p ↦ (p 0, Fin.tail p), invFun := fun z ↦ Fin.cons z.1 z.2
        left_inv := Fin.cons_self_tail, right_inv := fun z ↦ Prod.ext rfl (by ext i; simp) }
    have hsplit : ∀ z : ℕ × (Fin r → ℕ), q ^ (∑ i : Fin (r + 1), (e.symm z i + 1)) =
        q ^ (z.1 + 1) * q ^ (∑ i : Fin r, (z.2 i + 1)) := fun z ↦ by
      change q ^ (∑ i : Fin (r + 1), (Fin.cons z.1 z.2 i + 1)) = _
      rw [Fin.sum_univ_succ]; simp [pow_add]
    have hprod_sum :=
      summable_prod_mul_of_nonneg hgeom ih.1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine ⟨e.symm.summable_iff.mp (hprod_sum.congr fun z ↦ (hsplit z).symm), ?_⟩
    rw [← e.symm.tsum_eq, tsum_congr hsplit, ← hgeom.tsum_mul_tsum ih.1 hprod_sum,
      hgeom_tsum, ih.2, pow_succ']

private def dyadicSigmaEquiv : (Σ r : ℕ, Fin (r + 1) → ℕ) ≃ PosList where
  toFun p := ⟨List.ofFn fun i : Fin (p.1 + 1) ↦ p.2 i + 1,
    fun h ↦ by have := congrArg List.length h; simp at this,
    fun _ hc ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; omega⟩
  invFun u := ⟨u.1.length - 1, fun i ↦ u.1[i.1]'(by
    have hpos := List.length_pos_of_ne_nil u.2.1; omega) - 1⟩
  left_inv p := by
    have hlen : (List.ofFn fun j : Fin (p.1 + 1) ↦ p.2 j + 1).length - 1 + 1 = p.1 + 1 := by simp
    refine Sigma.ext (by simp) ?_; rw [Fin.heq_fun_iff hlen]; intro i
    have hi : i.1 < p.1 + 1 := by have := i.isLt; simp_all
    change (List.ofFn fun j : Fin (p.1 + 1) ↦ p.2 j + 1)[i.1]'(by simpa using hi) - 1 =
      p.2 (Fin.cast hlen i)
    rw [List.getElem_ofFn]; change p.2 ⟨i.1, hi⟩ + 1 - 1 = p.2 ⟨i.1, hi⟩; omega
  right_inv u := Subtype.ext (by
    have hpos := List.length_pos_of_ne_nil u.2.1
    refine List.ext_getElem (by simp; omega) fun i _ hi₂ ↦ ?_
    rw [List.getElem_ofFn]; exact Nat.sub_add_cancel (u.2.2 u.1[i] (List.getElem_mem hi₂)))

private lemma dyadicList_tail_sum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) (R : ℕ) :
    Summable (fun u : PosList ↦ q ^ u.1.sum) ∧
      (∑' u : PosList, if R < u.1.length then q ^ u.1.sum else 0) =
        (q / (1 - q)) ^ R * (q / (1 - 2 * q)) := by
  let s : ℝ := q / (1 - q); have h1q_pos : 0 < 1 - q := by linarith
  have hs_geom : Summable (fun r : ℕ ↦ s ^ (r + 1)) :=
    (summable_geometric_of_lt_one (div_nonneg hq₀ h1q_pos.le)
      ((div_lt_one h1q_pos).mpr (by linarith))).comp_injective Nat.succ_injective
  have hs_tsum : (∑' r : ℕ, s ^ (r + 1)) = q / (1 - 2 * q) := by
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hq₀ h1q_pos.le)
      ((div_lt_one h1q_pos).mpr (by linarith))]
    dsimp only [s]; field_simp [h1q_pos.ne', (by linarith : 1 - 2 * q ≠ 0)]; ring
  have hsig_sum : Summable (fun p : Σ r : ℕ, Fin (r + 1) → ℕ ↦
      q ^ (∑ i : Fin (p.1 + 1), (p.2 i + 1))) :=
    (summable_sigma_of_nonneg (fun _ ↦ by positivity)).2
      ⟨fun r ↦ (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).1, by
        simpa [s, fun r ↦ (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).2] using hs_geom⟩
  refine ⟨dyadicSigmaEquiv.summable_iff.mp (hsig_sum.congr fun p ↦ by
    change q ^ (∑ i : Fin (p.1 + 1), (p.2 i + 1)) = q ^ (List.ofFn _).sum; rw [List.sum_ofFn]), ?_⟩
  let f : (Σ r : ℕ, Fin (r + 1) → ℕ) → ℝ := fun p ↦
    if R ≤ p.1 then q ^ (∑ i : Fin (p.1 + 1), (p.2 i + 1)) else 0
  have hf_r : ∀ r, Summable (fun p : Fin (r + 1) → ℕ ↦ f ⟨r, p⟩) := fun r ↦ by
    by_cases hr : R ≤ r
    · simpa [f, hr] using (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).1
    · simp [f, hr, summable_zero]
  have hf_sum : Summable f := (summable_sigma_of_nonneg fun p ↦ by
    dsimp [f]; split_ifs <;> positivity).2 ⟨hf_r, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun r ↦ by
        by_cases hr : R ≤ r
        · simp [f, hr, (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).2, s]
        · simp only [f, hr, ↓reduceIte, tsum_zero]; positivity) hs_geom⟩
  have h0 : Summable (fun r : ℕ ↦ if R ≤ r then s ^ (r + 1) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ by split_ifs <;> [exact le_rfl; positivity]) hs_geom
  rw [← Equiv.tsum_eq dyadicSigmaEquiv (fun u ↦ if R < u.1.length then q ^ u.1.sum else 0),
    tsum_congr (fun p ↦ show (if R < (dyadicSigmaEquiv p).1.length then
        q ^ (dyadicSigmaEquiv p).1.sum else 0) = f p by
      have hlen : (dyadicSigmaEquiv p).1.length = p.1 + 1 := by
        change (List.ofFn fun i : Fin (p.1 + 1) ↦ p.2 i + 1).length = p.1 + 1; simp
      have hsum_p : (dyadicSigmaEquiv p).1.sum = ∑ i : Fin (p.1 + 1), (p.2 i + 1) := by
        change (List.ofFn fun i : Fin (p.1 + 1) ↦ p.2 i + 1).sum = _; rw [List.sum_ofFn]
      simp only [hlen, hsum_p, show R < p.1 + 1 ↔ R ≤ p.1 by omega, f]),
    hf_sum.tsum_sigma' hf_r, show (fun r : ℕ ↦ ∑' p : Fin (r + 1) → ℕ, f ⟨r, p⟩) =
      fun r : ℕ ↦ if R ≤ r then s ^ (r + 1) else 0 from funext fun r ↦ by
        by_cases hr : R ≤ r <;> simp [f, hr, (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).2, s],
    ← h0.sum_add_tsum_nat_add R, Finset.sum_eq_zero fun r hr ↦
      ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hr)), zero_add,
    show (∑' k : ℕ, if R ≤ k + R then s ^ (k + R + 1) else 0) = s ^ R * ∑' k : ℕ, s ^ (k + 1) by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
        rw [ite_eq_left (Nat.le_add_left R k), show k + R + 1 = R + (k + 1) by omega, pow_add],
    hs_tsum]

private lemma dyadicList_pow_sum_summable_and_tsum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) :
    Summable (fun u : PosList ↦ q ^ u.1.sum) ∧ (∑' u : PosList, q ^ u.1.sum) = q / (1 - 2 * q) :=
  have h := dyadicList_tail_sum hq₀ hq₁ 0
  ⟨h.1, by rw [tsum_congr fun u ↦ (ite_eq_left (List.length_pos_of_ne_nil u.2.1)).symm,
    h.2, pow_zero, one_mul]⟩

private lemma prod_nat_option_dyadic_summable_and_tsum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) :
    Summable (fun z : ℕ × Option PosList ↦ q ^ (z.1 + Option.elim z.2 0 (fun v ↦ v.1.sum))) ∧
      (∑' z : ℕ × Option PosList, q ^ (z.1 + Option.elim z.2 0 (fun v ↦ v.1.sum))) =
        1 / (1 - 2 * q) := by
  have hq_lt1 : q < 1 := by linarith
  have hgeom : Summable (fun a : ℕ ↦ q ^ a) := summable_geometric_of_lt_one hq₀ hq_lt1
  let f : Option PosList → ℝ := fun o ↦ q ^ Option.elim o 0 (fun v ↦ v.1.sum)
  let e : PosList ⊕ PUnit.{1} ≃ Option PosList := (Equiv.optionEquivSumPUnit PosList).symm
  have h1 : Summable ((f ∘ e) ∘ Sum.inl) := (dyadicList_pow_sum_summable_and_tsum hq₀ hq₁).1
  have h2 : Summable ((f ∘ e) ∘ Sum.inr) := (hasSum_fintype _).summable
  have hopt_sum : Summable f := e.summable_iff.mp (Summable.sum (f ∘ e) h1 h2)
  have hopt_t : (∑' o, f o) = (1 - q) / (1 - 2 * q) := by
    rw [← e.tsum_eq]; change (∑' x, (f ∘ e) x) = _
    rw [h1.tsum_sum h2, show (∑' x : PUnit.{1}, (f ∘ e) (Sum.inr x)) = 1 by
      rw [tsum_fintype]; simp [f, e]]
    change (∑' v, f (some v)) + 1 = _
    rw [show (fun v : PosList ↦ f (some v)) = fun v ↦ q ^ v.1.sum from rfl,
      (dyadicList_pow_sum_summable_and_tsum hq₀ hq₁).2, div_add_one (by linarith)]; ring
  have hprod_mul :=
    summable_prod_mul_of_nonneg hgeom hopt_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hsplit : (fun z : ℕ × Option PosList ↦ q ^ (z.1 + Option.elim z.2 0 (fun v ↦ v.1.sum))) =
      fun z ↦ q ^ z.1 * f z.2 := funext fun z ↦ pow_add _ _ _
  refine ⟨hsplit ▸ hprod_mul, ?_⟩
  rw [hsplit, ← hgeom.tsum_mul_tsum hopt_sum hprod_mul, tsum_geometric_of_lt_one hq₀ hq_lt1, hopt_t,
    one_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by linarith : 1 - q ≠ 0), one_mul]

private def listToOption (l : List ℕ) (hl : ∀ c ∈ l, 1 ≤ c) : Option PosList :=
  if h : l = [] then none else some ⟨l, h, hl⟩

private lemma listToOption_sum {l : List ℕ} (hl : ∀ c ∈ l, 1 ≤ c) :
    Option.elim (listToOption l hl) 0 (fun v ↦ v.1.sum) = l.sum := by
  dsimp only [listToOption]; split_ifs with h <;> simp [h]

private lemma listToOption_eq_imp {l₁ l₂ : List ℕ} (hl₁ : ∀ c ∈ l₁, 1 ≤ c)
    (hl₂ : ∀ c ∈ l₂, 1 ≤ c) (heq : listToOption l₁ hl₁ = listToOption l₂ hl₂) : l₁ = l₂ := by
  dsimp only [listToOption] at heq; split_ifs at heq with h₁ h₂ <;> simp_all

private lemma q_inv_lt_half {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ) + 2)⁻¹ < 1 / 2 := by
  rw [one_div, inv_lt_inv₀ (by positivity) two_pos]
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

/-! ### Section 1: Deformation Function $F_n = \eta_n \circ \tau^{-1}$ and Continuity -/

section DeformationFunction

/-- The deformation function $F_n(x) = \eta_n(\tau^{-1}(x))$ on $\mathbb{R}$, matching
$F_n : (0, 1] \to (1, +\infty)$ from Theorem 1.2. -/
noncomputable def deformFn (n : ℕ) (x : ℝ) : ℝ := eta n (tauInv x)

/-- Definitional formula for `deformFn`. -/
theorem deformFn_def (n : ℕ) (x : ℝ) : deformFn n x = eta n (tauInv x) := rfl

/-- Pointwise evaluation formula for `deformFn`. -/
@[simp, grind =]
theorem deformFn_apply (n : ℕ) (x : ℝ) : deformFn n x = eta n (tauInv x) := rfl

/-- At truncation parameter $n = 0$, $F_0(x) = 1$. -/
theorem deformFn_zero (x : ℝ) : deformFn 0 x = 1 := by simp [eta_zero]

/-- On binary encodings, $F_n(\tau(k)) = \eta_n(k)$ for all $k \in \widehat{\mathcal{T}}$. -/
theorem deformFn_tau (n : ℕ) {k : ℕ → ℕ} (hk : k ∈ infIndexSet) : deformFn n (tau k) = eta n k := by
  rw [deformFn_def, tauInv_tau hk]

/-- Endpoint value $F_n(1) = e_n(1) = \exp(1 + 1/2 + \dots + 1/n)$. -/
theorem deformFn_one (n : ℕ) : deformFn n 1 = eFn n 1 := by
  rw [deformFn_def, tauInv_one, eta_constOneSeq]

/-- Range bound $F_n(x) \in (1, e_n(1)]$ for all $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem deformFn_mem_Ioc {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : deformFn n x ∈ Set.Ioc 1 (eFn n 1) := by
  have hk := tauInv_mem_infIndexSet x; refine ⟨one_lt_eta hn hk, ?_⟩
  rw [deformFn_def, ← eta_constOneSeq n]
  exact eta_antitone_pointwise n constOneSeq_mem_infIndexSet hk (fun i ↦ hk i)

/-- `deformFn` maps $(0, 1]$ into $(1, +\infty)$ for $n \ge 1$ (Theorem 1.2). -/
theorem mapsTo_deformFn_Ioi_one {n : ℕ} (hn : 1 ≤ n) :
    Set.MapsTo (deformFn n) (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
  fun x _ ↦ (deformFn_mem_Ioc hn x).1

private lemma tendsto_const_mul_inv_two_pow (C : ℝ) :
    Tendsto (fun m : ℕ ↦ C * (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := C)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))

/-- Tail-constant-$1$ gap estimate:
$\eta_n(\mathrm{tailConstSeq}\,u\,1) - T_n(u) \le n(e_n(1) + e^n) e^{2n} 2^{-\mathrm{sum}\,u}$. -/
theorem eta_tailConstSeq_one_sub_rationalDeform_le (n : ℕ) {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    eta n (tailConstSeq u 1) - rationalDeform n u ≤
      ((n : ℝ) * (eFn n 1 + Real.exp n)) * Real.exp (2 * n) * (2 : ℝ)⁻¹ ^ u.sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eta_zero, rationalDeform_zero]
  · rw [eta_tailConstSeq_one n hu, rationalDeform_def]
    have hcont1 : Continuous (fun x : Fin u.sum → ℝ ↦
        rationalDeformIntegrand n u x * eFn n (subProd x u.sum)) := by simp only [eFn_def]; fun_prop
    rw [← boxIntegral_sub_fun (integrableOn_box_of_continuous hcont1)
      (integrableOn_box_of_continuous (continuous_rationalDeformIntegrand n u))]
    have hconst_nn : 0 ≤ (n : ℝ) * (eFn n 1 + Real.exp (n : ℝ)) := by
      have := one_le_eFn_of_nonneg n zero_le_one; positivity
    have hle_int : boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x *
          eFn n (subProd x u.sum) - rationalDeformIntegrand n u x) ≤
        ((n : ℝ) * (eFn n 1 + Real.exp (n : ℝ))) *
          boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * subProd x u.sum) := by
      rw [← boxIntegral_const_mul]; refine boxIntegral_mono_on
        (integrableOn_box_of_continuous (hcont1.sub (continuous_rationalDeformIntegrand n u)))
        (integrableOn_box_of_continuous (by fun_prop)) fun x hx ↦ ?_
      have hsub := eFn_sub_one_le n
        ⟨subProd_nonneg_of_mem_box hx u.sum, subProd_le_one_of_mem_box hx u.sum⟩
      have := one_le_eFn_of_nonneg n zero_le_one
      have := rationalDeformIntegrand_nonneg_of_mem_box (n := n) hx
      have := subProd_nonneg_of_mem_box hx u.sum
      calc rationalDeformIntegrand n u x * eFn n (subProd x u.sum) - rationalDeformIntegrand n u x
          = rationalDeformIntegrand n u x * (eFn n (subProd x u.sum) - 1) := by ring
        _ ≤ rationalDeformIntegrand n u x * ((n : ℝ) * Real.exp (n : ℝ) * subProd x u.sum) := by
            gcongr
        _ ≤ rationalDeformIntegrand n u x *
              ((n : ℝ) * (eFn n 1 + Real.exp (n : ℝ)) * subProd x u.sum) := by gcongr; linarith
        _ = ((n : ℝ) * (eFn n 1 + Real.exp (n : ℝ))) *
              (rationalDeformIntegrand n u x * subProd x u.sum) := by ring
    exact hle_int.trans ((mul_le_mul_of_nonneg_left
      (boxIntegral_rationalDeformIntegrand_mul_subProd_le hn hu) hconst_nn).trans_eq (by ring))

/-- Single-step tail-constant-$1$ gap estimate:
$\eta_n(\mathrm{tailConstSeq}\,(u \mathbin{+\!\!+} [l])\,1) - T_n(u)
\le n(1 + e_n(1) + e^n) e^{2n} 2^{-(\mathrm{sum}\,u + l)}$. -/
theorem eta_tailConstSeq_append_singleton_one_sub_rationalDeform_le (n : ℕ) {u : List ℕ}
    (hu : ∀ c ∈ u, 1 ≤ c) {l : ℕ} (hl : 1 ≤ l) :
    eta n (tailConstSeq (u ++ [l]) 1) - rationalDeform n u ≤
      ((n : ℝ) * (1 + eFn n 1 + Real.exp n)) * Real.exp (2 * n) * (2 : ℝ)⁻¹ ^ (u.sum + l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eta_zero, rationalDeform_zero]
  · have hu' : ∀ c ∈ u ++ [l], 1 ≤ c := fun c hc ↦ by
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl <;> [exact hu c hc; exact hl]
    have hsum : (u ++ [l]).sum = u.sum + l := by simp
    let F : (Fin (u.sum + l) → ℝ) → ℝ :=
      fun z ↦ rationalDeformIntegrand n u (fun i ↦ z (Fin.castAdd l i))
    rw [eta_tailConstSeq_one n hu', boxIntegral_cast hsum, rationalDeform_def,
      ← boxIntegral_castAdd (b := l) (continuous_rationalDeformIntegrand n u).continuousOn,
      ← boxIntegral_sub_fun (integrableOn_box_of_continuous (by simp only [eFn_def]; fun_prop))
        (integrableOn_box_of_continuous (by fun_prop)),
      show (fun z : Fin (u.sum + l) → ℝ ↦
        rationalDeformIntegrand n (u ++ [l]) (fun i ↦ z (Fin.cast hsum i)) *
          eFn n (subProd (fun i ↦ z (Fin.cast hsum i)) (u ++ [l]).sum) - F z) =
        fun z ↦ F z * ((1 + geomTailSum n (subProd z (u.sum + l))) *
          eFn n (subProd z (u.sum + l)) - 1) from funext fun z ↦ by
        dsimp [F]; rw [rationalDeformIntegrand_append_singleton,
          (subProd_cast hsum z (u ++ [l]).sum).trans (congrArg (subProd z) hsum)]; ring]
    let C := (n : ℝ) * (1 + eFn n 1 + Real.exp (n : ℝ))
    have hC_nn : 0 ≤ C := by have := one_le_eFn_of_nonneg n zero_le_one; dsimp [C]; positivity
    have hmono : boxIntegral (u.sum + l) (fun z ↦ F z * ((1 + geomTailSum n
          (subProd z (u.sum + l))) * eFn n (subProd z (u.sum + l)) - 1)) ≤
        C * boxIntegral (u.sum + l) (fun z ↦ F z * subProd z (u.sum + l)) := by
      rw [← boxIntegral_const_mul]; refine boxIntegral_mono_on (integrableOn_box_of_continuous (by
          dsimp [F]; simp only [eFn_def]; fun_prop))
        (integrableOn_box_of_continuous (by dsimp [F]; fun_prop)) fun z hz ↦ ?_
      let t := subProd z (u.sum + l); have ht0 := subProd_nonneg_of_mem_box hz (u.sum + l)
      have ht1 := subProd_le_one_of_mem_box hz (u.sum + l)
      have he_le : eFn n t ≤ eFn n 1 := by
        rw [eFn_def, eFn_def, Real.exp_le_exp]; exact Finset.sum_le_sum fun j _ ↦
          div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 ht1 j) (Nat.cast_nonneg j)
      have hterm : (1 + geomTailSum n t) * eFn n t - 1 ≤ C * t := calc
        (1 + geomTailSum n t) * eFn n t - 1 = geomTailSum n t * eFn n t + (eFn n t - 1) := by ring
        _ ≤ ((n : ℝ) * t) * eFn n 1 + (n : ℝ) * Real.exp (n : ℝ) * t :=
            add_le_add (mul_le_mul (geomTailSum_le_mul_of_mem_Icc n ⟨ht0, ht1⟩) he_le
              ((one_le_eFn_of_nonneg n ht0).trans' zero_le_one) (by positivity))
              (eFn_sub_one_le n ⟨ht0, ht1⟩)
        _ ≤ C * t := by rw [show ((n : ℝ) * t) * eFn n 1 + (n : ℝ) * Real.exp (n : ℝ) * t =
              ((n : ℝ) * (eFn n 1 + Real.exp (n : ℝ))) * t by ring]; gcongr; dsimp [C]; linarith
      exact (mul_le_mul_of_nonneg_left hterm (rationalDeformIntegrand_nonneg_of_mem_box
        (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz (Fin.castAdd l i)))).trans_eq (by ring)
    have hfub : boxIntegral (u.sum + l) (fun z ↦ F z * subProd z (u.sum + l)) =
        boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u x * subProd x u.sum) *
          (2 : ℝ)⁻¹ ^ l := by
      rw [boxIntegral_add_of_continuousOn (Continuous.continuousOn (by dsimp [F]; fun_prop))]
      have hinner : ∀ x : Fin u.sum → ℝ,
          boxIntegral l (fun y ↦ F (Fin.append x y) * subProd (Fin.append x y) (u.sum + l)) =
            (rationalDeformIntegrand n u x * subProd x u.sum) * (2 : ℝ)⁻¹ ^ l := fun x ↦ by
        rw [show (fun y : Fin l → ℝ ↦ F (Fin.append x y) * subProd (Fin.append x y) (u.sum + l)) =
            fun y ↦ (rationalDeformIntegrand n u x * subProd x u.sum) * subProd y l from
          funext fun y ↦ by
            dsimp [F]; rw [show (fun i : Fin u.sum ↦ Fin.append x y (Fin.castAdd l i)) = x from
              funext fun i ↦ Fin.append_left x y i, subProd_append_add]; ring,
          boxIntegral_const_mul, show (fun y : Fin l → ℝ ↦ subProd y l) = fun y ↦ subProd y l ^ 1
            from funext fun y ↦ (pow_one _).symm, boxIntegral_subProd_pow l l 1, min_self,
          one_div, inv_pow, show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]
      simp_rw [hinner, boxIntegral_mul_const]
    rw [hfub] at hmono; refine hmono.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (boxIntegral_rationalDeformIntegrand_mul_subProd_le hn hu) (by positivity)) hC_nn).trans_eq
      (by dsimp [C]; rw [pow_add]; ring))

/-- Right limit $\lim_{x \to 0^+} F_n(x) = 1$ for all $n \in \mathbb{N}$. -/
theorem tendsto_deformFn_nhdsWithin_zero (n : ℕ) : Tendsto (deformFn n) (𝓝[>] 0) (𝓝 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact tendsto_const_nhds.congr (fun x ↦ (deformFn_zero x).symm)
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    let C : ℝ := ((n : ℝ) * (eFn n 1 + Real.exp (n : ℝ))) * Real.exp (2 * (n : ℝ))
    obtain ⟨m, hm_lt, hm1⟩ := (((tendsto_order.1
      (tendsto_const_mul_inv_two_pow ((n : ℝ) + C))).2 ε hε).and (eventually_ge_atTop 1)).exists
    refine ⟨(2 : ℝ)⁻¹ ^ m, by positivity, fun x hx_gt hx_dist ↦ ?_⟩
    have hx_lt_pow : x < (2 : ℝ)⁻¹ ^ m := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_gt] at hx_dist; exact hx_dist
    have hx_mem : x ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨hx_gt, hx_lt_pow.le.trans (pow_le_one₀ (by positivity) (by norm_num))⟩
    let k := tauInv x; have hk := tauInv_mem_infIndexSet x
    have hk0_pow_lt : (2 : ℝ)⁻¹ ^ k 0 < (2 : ℝ)⁻¹ ^ m := by
      have hpos_tail := tau_pos_of_mem (fun i ↦ hk (i + 1))
      have hle_tau : (2 : ℝ)⁻¹ ^ k 0 ≤ tau k := by
        rw [tau_succ_shift hk]; exact le_mul_of_one_le_right (by positivity) (by linarith)
      exact hle_tau.trans_lt (tau_tauInv hx_mem ▸ hx_lt_pow)
    have hm_le_k0 : m ≤ k 0 := by
      by_contra hlt_k0; have := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num) (show k 0 ≤ m by omega); linarith
    have hm_list : ∀ c ∈ ([m] : List ℕ), 1 ≤ c := fun c hc ↦ by
      simp only [List.mem_singleton] at hc; subst hc; exact hm1
    have heta_le : eta n k ≤ eta n (tailConstSeq [m] 1) := eta_antitone_pointwise n
      (tailConstSeq_mem_infIndexSet hm_list le_rfl) hk fun i ↦ by
        cases i with
        | zero => simpa using hm_le_k0
        | succ i => rw [tailConstSeq_of_le (by simp)]; exact hk (i + 1)
    have hgap := eta_tailConstSeq_one_sub_rationalDeform_le n hm_list
    simp only [List.sum_cons, List.sum_nil, add_zero] at hgap
    have hrdi_le : rationalDeform n [m] ≤ 1 + (n : ℝ) * (2 : ℝ)⁻¹ ^ m := by
      rw [rationalDeform_def, show rationalDeformIntegrand n [m] =
        fun z : Fin [m].sum → ℝ ↦ 1 + ∑ j ∈ Finset.Icc 1 n, (subProd z m) ^ j from funext fun z ↦ by
          rw [rationalDeformIntegrand_def, List.length_singleton, Fin.prod_univ_one]
          simp [geomTailSum_def],
        boxIntegral_add_fun (integrableOn_box_of_continuous continuous_const)
          (integrableOn_box_of_continuous (by fun_prop)), boxIntegral_const, boxIntegral_def,
        integral_finsetSum _ fun j _ ↦ integrableOn_box_of_continuous (by fun_prop)]
      have hsum_le : ∑ j ∈ Finset.Icc 1 n, (∫ x in box [m].sum, (subProd x m) ^ j) ≤
          (n : ℝ) * (2 : ℝ)⁻¹ ^ m := calc
        _ = ∑ j ∈ Finset.Icc 1 n, 1 / ((j : ℝ) + 1) ^ m := Finset.sum_congr rfl fun j _ ↦ by
              change boxIntegral [m].sum (fun x ↦ (subProd x m) ^ j) = _
              rw [boxIntegral_subProd_pow [m].sum m j]; simp
        _ ≤ ∑ _j ∈ Finset.Icc 1 n, (2 : ℝ)⁻¹ ^ m := Finset.sum_le_sum fun j hj ↦ by
              rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num)
                (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hj).1) m)
        _ = (n : ℝ) * (2 : ℝ)⁻¹ ^ m := by simp [Nat.card_Icc]
      linarith
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (deformFn_mem_Ioc hn x).1)]
    have hdeform_eq : deformFn n x = eta n k := rfl; linarith

/-- Within $(0, 1]$, $F_n$ is continuous at every non-dyadic point
$x_0 \in (0, 1] \setminus \tau(\widehat{\mathcal{T}}^R)$. -/
theorem continuousWithinAt_deformFn_of_notMem_dyadic (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1 \ tau '' dyadicIndexSet) :
    ContinuousWithinAt (deformFn n) (Set.Ioc (0 : ℝ) 1) x₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact continuousWithinAt_const.congr (fun x _ ↦ deformFn_zero x) (deformFn_zero x₀)
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    let C : ℝ := ((n : ℝ) * (eFn n 1 + Real.exp (n : ℝ))) * Real.exp (2 * (n : ℝ))
    have hC_nn : 0 ≤ C := by have := one_le_eFn_of_nonneg n zero_le_one; dsimp [C]; positivity
    obtain ⟨r, hr_lt⟩ := ((tendsto_order.1 (tendsto_const_mul_inv_two_pow C)).2 ε hε).exists
    obtain ⟨δ, hδ, hstab⟩ := eventually_tauInv_eq_prefix_of_notMem_dyadic hx₀ r
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩; rw [Real.dist_eq] at hyd ⊢
    let k := tauInv x₀; let l := tauInv y; let u : List ℕ := List.ofFn fun i : Fin r ↦ k i
    have hk := tauInv_mem_infIndexSet x₀; have hl := tauInv_mem_infIndexSet y
    have hu1 : ∀ c ∈ u, 1 ≤ c := fun c hc ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; exact hk i.1
    have hagree := hstab y hy hyd; have hlo_k := rationalDeform_prefix_lt_eta hn hk r
    have hlo_l : rationalDeform n u < eta n l := by
      rw [show u = List.ofFn fun i : Fin r ↦ l i from List.ext_getElem (by simp [u])
        fun i _ _ ↦ by simp only [u, List.getElem_ofFn]; exact (hagree i (by simp_all [u])).symm]
      exact rationalDeform_prefix_lt_eta hn hl r
    have ht_mem := tailConstSeq_mem_infIndexSet hu1 le_rfl
    have hhi_k := eta_antitone_pointwise n ht_mem hk fun i ↦ by
      by_cases hi : i < r
      · rw [tailConstSeq_of_lt (by simpa [u] using hi)]; dsimp only [u]; rw [List.getElem_ofFn]
      · rw [tailConstSeq_of_le (by simpa [u] using Nat.le_of_not_lt hi)]; exact hk i
    have hhi_l := eta_antitone_pointwise n ht_mem hl fun i ↦ by
      by_cases hi : i < r
      · rw [tailConstSeq_of_lt (by simpa [u] using hi)]; dsimp only [u]
        rw [List.getElem_ofFn]; exact (hagree i hi).symm.le
      · rw [tailConstSeq_of_le (by simpa [u] using Nat.le_of_not_lt hi)]; exact hl i
    have hpow_le : (2 : ℝ)⁻¹ ^ u.sum ≤ (2 : ℝ)⁻¹ ^ r := pow_le_pow_of_le_one (by positivity)
      (by norm_num) (by
        rw [show u.sum = prefixSumSeq k r by
          rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range, prefixSumSeq_def]]
        exact le_prefixSumSeq_of_mem hk r)
    have hdiff_lt : eta n (tailConstSeq u 1) - rationalDeform n u < ε :=
      ((eta_tailConstSeq_one_sub_rationalDeform_le n hu1).trans
        (mul_le_mul_of_nonneg_left hpow_le hC_nn)).trans_lt hr_lt
    rw [deformFn_def, deformFn_def]; change |eta n l - eta n k| < ε
    rw [abs_lt]; constructor <;> linarith

/-- Every non-dyadic point $x_0 \in (0, 1) \setminus \tau(\widehat{\mathcal{T}}^R)$ is a point
of continuity of $F_n$. -/
theorem continuousAt_deformFn_of_mem_Ioo_sdiff_dyadic (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1 \ tau '' dyadicIndexSet) : ContinuousAt (deformFn n) x₀ :=
  (continuousWithinAt_deformFn_of_notMem_dyadic n
    ⟨Set.Ioo_subset_Ioc_self hx₀.1, hx₀.2⟩).continuousAt (Ioc_mem_nhds hx₀.1.1 hx₀.1.2)

/-- Left-continuity of $F_n$ at $x_0 = 1$. -/
theorem continuousWithinAt_deformFn_Iio_one (n : ℕ) :
    ContinuousWithinAt (deformFn n) (Set.Iio 1) 1 :=
  (continuousWithinAt_deformFn_of_notMem_dyadic n
    ⟨⟨zero_lt_one, le_rfl⟩, fun ⟨_, hk, htau⟩ ↦ absurd htau (tau_lt_one_of_dyadic hk).ne⟩).mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩))

end DeformationFunction

/-! ### Section 2: Dyadic Jump Weights $h_n$ (Lemma 4.2) and Summability (Lemma 4.3) -/

section DyadicJump

/-- Every dyadic sequence $k \in \widehat{\mathcal{T}}^R$ admits a nonempty positive finite
representation $u$ with $k = \mathrm{dyadicFinRep}(u)$. -/
theorem exists_dyadicFinRep_of_mem_dyadicIndexSet {k : ℕ → ℕ} (hk : k ∈ dyadicIndexSet) :
    ∃ u : List ℕ, u ≠ [] ∧ (∀ c ∈ u, 1 ≤ c) ∧ k = dyadicFinRep u := by
  rw [mem_dyadicIndexSet_iff] at hk; obtain ⟨hk1, s, hs2, htail⟩ := hk
  let u : List ℕ := List.ofFn fun i : Fin (s + 1) ↦ if i.1 = s then k s - 1 else k i.1
  have hu_ne : u ≠ [] := fun h ↦ by have := congrArg List.length h; simp [u] at this
  have hu1 : ∀ c ∈ u, 1 ≤ c := fun c hc ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; by_cases his : i.1 = s
    · simp only [his, ↓reduceIte]; omega
    · simp only [his, ↓reduceIte]; exact mem_infIndexSet_iff.mp hk1 i.1
  refine ⟨u, hu_ne, hu1, funext fun i ↦ ?_⟩; rcases lt_trichotomy i s with his | rfl | his
  · rw [dyadicFinRep_of_lt_pred (by simp [u]; omega)]; dsimp only [u]
    rw [List.getElem_ofFn]; simp [Nat.ne_of_lt his]
  · rw [dyadicFinRep_apply, dite_eq_left (by simp [u] : i < u.length),
      ite_eq_left (by simp [u] : i + 1 = u.length)]
    dsimp only [u]; rw [List.getElem_ofFn]; simp; omega
  · rw [dyadicFinRep_of_le (by simp [u]; omega), htail i his]

/-- For every list `u : List ℕ`, `u.dropLast.sum ≤ u.sum`. -/
theorem dropLast_sum_le_sum (u : List ℕ) : u.dropLast.sum ≤ u.sum := by
  cases u with | nil => simp | cons a t =>
    have hs := congrArg List.sum (List.dropLast_append_getLast (List.cons_ne_nil a t))
    rw [List.sum_append, List.sum_singleton] at hs; omega

/-- Canonical finite list $u = (k_1, \dots, k_r)$ associated to a dyadic rational
$y = \tau(\mathrm{dyadicFinRep}(u)) \in \tau(\widehat{\mathcal{T}}^R)$, and `[]` elsewhere. -/
noncomputable def dyadicRepList (y : ℝ) : List ℕ := by
  classical
  exact if hy : y ∈ tau '' dyadicIndexSet then Classical.choose
    (exists_dyadicFinRep_of_mem_dyadicIndexSet (Classical.choose_spec hy).1) else []

/-- Definitional formula for `dyadicRepList`. -/
theorem dyadicRepList_def (y : ℝ) : dyadicRepList y = (by
    classical
    exact if hy : y ∈ tau '' dyadicIndexSet then Classical.choose
      (exists_dyadicFinRep_of_mem_dyadicIndexSet (Classical.choose_spec hy).1) else []) := rfl

/-- Specification of `dyadicRepList y` for $y \in \tau(\widehat{\mathcal{T}}^R)$. -/
theorem dyadicRepList_spec {y : ℝ} (hy : y ∈ tau '' dyadicIndexSet) :
    dyadicRepList y ≠ [] ∧ (∀ c ∈ dyadicRepList y, 1 ≤ c) ∧
      tau (dyadicFinRep (dyadicRepList y)) = y := by
  classical
  have hy_spec := Classical.choose_spec hy
  have hrep := Classical.choose_spec (exists_dyadicFinRep_of_mem_dyadicIndexSet hy_spec.1)
  rw [show dyadicRepList y = Classical.choose (exists_dyadicFinRep_of_mem_dyadicIndexSet
    hy_spec.1) by rw [dyadicRepList_def, dite_eq_left hy]]
  exact ⟨hrep.1, hrep.2.1, by rw [← hrep.2.2]; exact hy_spec.2⟩

/-- Left-inverse identity `dyadicRepList (tau (dyadicFinRep u)) = u` for nonempty positive `u`. -/
@[simp]
theorem dyadicRepList_tau_dyadicFinRep {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) :
    dyadicRepList (tau (dyadicFinRep u)) = u := by
  have hspec := dyadicRepList_spec (⟨dyadicFinRep u,
    dyadicFinRep_mem_dyadicIndexSet hu hu1, rfl⟩ : tau (dyadicFinRep u) ∈ tau '' dyadicIndexSet)
  exact dyadicFinRep_injOn hspec.2.1 hu1 (tau_injOn
    (dyadicFinRep_mem_infIndexSet hspec.2.1) (dyadicFinRep_mem_infIndexSet hu1) hspec.2.2)

/-- Cube-integral jump formula for a finite list `u`. -/
noncomputable def jumpWeightList (n : ℕ) (u : List ℕ) : ℝ :=
  if u ≠ [] then boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u.dropLast
    (fun i ↦ x (Fin.castLE (dropLast_sum_le_sum u) i)) * deltaFn n (subProd x u.sum)) else 0

/-- Definitional formula for `jumpWeightList`. -/
theorem jumpWeightList_def (n : ℕ) (u : List ℕ) :
    jumpWeightList n u = if u ≠ [] then boxIntegral u.sum (fun x ↦
      rationalDeformIntegrand n u.dropLast (fun i ↦ x (Fin.castLE (dropLast_sum_le_sum u) i)) *
        deltaFn n (subProd x u.sum)) else 0 := rfl

/-- At a nonempty positive list `u`,
`jumpWeightList n u = eta n (dyadicFinRep u) - rationalDeform n u`. -/
theorem jumpWeightList_eq_eta_sub (n : ℕ) {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) :
    jumpWeightList n u = eta n (dyadicFinRep u) - rationalDeform n u := by
  rw [jumpWeightList_def, ite_eq_left hu]; exact (eta_dyadicFinRep_sub_rationalDeform n hu hu1).symm

/-- The dyadic jump weight $h_n(y)$ supported on $\tau(\widehat{\mathcal{T}}^R)$, defined for
$y = \tau(\mathrm{dyadicFinRep}(u))$ by the iterated cube integral with $\Delta_n$ and $0$ off
$\tau(\widehat{\mathcal{T}}^R)$. -/
noncomputable def jumpWeight (n : ℕ) (y : ℝ) : ℝ := by
  classical
  exact if y ∈ tau '' dyadicIndexSet then jumpWeightList n (dyadicRepList y) else 0

/-- Definitional formula for `jumpWeight`. -/
theorem jumpWeight_def (n : ℕ) (y : ℝ) : jumpWeight n y = (by
    classical
    exact if y ∈ tau '' dyadicIndexSet then jumpWeightList n (dyadicRepList y) else 0) := rfl

/-- `jumpWeight` vanishes outside $\tau(\widehat{\mathcal{T}}^R)$. -/
@[simp]
theorem jumpWeight_eq_zero_of_notMem (n : ℕ) {y : ℝ} (hy : y ∉ tau '' dyadicIndexSet) :
    jumpWeight n y = 0 := by
  classical
  rw [jumpWeight_def]; exact ite_eq_right hy

/-- Evaluation of `jumpWeight` on $y = \tau(\mathrm{dyadicFinRep}(u))$ via `jumpWeightList`. -/
theorem jumpWeight_tau_dyadicFinRep (n : ℕ) {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) :
    jumpWeight n (tau (dyadicFinRep u)) = jumpWeightList n u := by
  classical
  have hy : tau (dyadicFinRep u) ∈ tau '' dyadicIndexSet :=
    ⟨dyadicFinRep u, dyadicFinRep_mem_dyadicIndexSet hu hu1, rfl⟩
  rw [jumpWeight_def, ite_eq_left hy, dyadicRepList_tau_dyadicFinRep hu hu1]

/-- At $y = \tau(\mathrm{dyadicFinRep}(u))$,
$h_n(y) = \eta_n(\mathrm{dyadicFinRep}(u)) - T_n(u)$. -/
theorem jumpWeight_tau_dyadicFinRep_eq_sub (n : ℕ) {u : List ℕ} (hu : u ≠ [])
    (hu1 : ∀ c ∈ u, 1 ≤ c) :
    jumpWeight n (tau (dyadicFinRep u)) = eta n (dyadicFinRep u) - rationalDeform n u := by
  rw [jumpWeight_tau_dyadicFinRep n hu hu1, jumpWeightList_eq_eta_sub n hu hu1]

/-- For $n = 0$, `jumpWeight 0 y = 0`. -/
theorem jumpWeight_zero (y : ℝ) : jumpWeight 0 y = 0 := by
  by_cases hy : y ∈ tau '' dyadicIndexSet
  · have hspec := dyadicRepList_spec hy
    rw [← hspec.2.2, jumpWeight_tau_dyadicFinRep_eq_sub 0 hspec.1 hspec.2.1,
      eta_zero, rationalDeform_zero, sub_self]
  · exact jumpWeight_eq_zero_of_notMem 0 hy

private lemma rationalDeformIntegrand_dropLast_le_prod_linear (n : ℕ) {u : List ℕ} (hu : u ≠ [])
    (hu1 : ∀ c ∈ u, 1 ≤ c) {x : Fin u.sum → ℝ} (hx : x ∈ box u.sum) :
    rationalDeformIntegrand n u.dropLast (fun i ↦ x (Fin.castLE (dropLast_sum_le_sum u) i)) ≤
      ∏ i : Fin (u.sum - 1), (1 + (n : ℝ) * subProd x (i.1 + 1)) := by
  have hdrop_le : u.dropLast.sum ≤ u.sum - 1 := by have := dropLast_sum_add_one_le hu hu1; omega
  let x' : Fin u.dropLast.sum → ℝ := fun i ↦ x (Fin.castLE (dropLast_sum_le_sum u) i)
  have h1 := rationalDeformIntegrand_le_prod_linear n
    (fun c hc ↦ hu1 c (List.dropLast_subset u hc))
    (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hx _ : x' ∈ box u.dropLast.sum)
  have hprod_eq : (∏ i : Fin u.dropLast.sum, (1 + (n : ℝ) * subProd x' (i.1 + 1))) =
      ∏ i ∈ Finset.univ.image (Fin.castLE hdrop_le), (1 + (n : ℝ) * subProd x (i.1 + 1)) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hdrop_le h)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [subProd_castLE (dropLast_sum_le_sum u) x (by omega)]; rfl
  refine h1.trans (hprod_eq ▸ Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
    (fun i _ ↦ by
      linarith [mul_nonneg (Nat.cast_nonneg n) (subProd_nonneg_of_mem_box hx (i.1 + 1))])
    (fun i _ _ ↦ by
      linarith [mul_nonneg (Nat.cast_nonneg n) (subProd_nonneg_of_mem_box hx (i.1 + 1))]))

private lemma continuous_jumpIntegrand (n : ℕ) (u : List ℕ) (h : u.dropLast.sum ≤ u.sum)
    {M : ℕ} (hm : u.sum = M) : Continuous (fun z : Fin M → ℝ ↦
      rationalDeformIntegrand n u.dropLast (fun i ↦ z (Fin.cast hm (Fin.castLE h i))) *
        deltaFn n (subProd (fun i ↦ z (Fin.cast hm i)) u.sum)) := by
  simp only [deltaFn_def, eFn_def]; fun_prop

/-- **Lemma 4.2**: for $n \ge 1$ and $u = (k_1, \dots, k_r)$ nonempty positive,
$\frac{n/(n+1)}{(n+2)^{\sum k_i}} \le h_n(\tau(\mathrm{dyadicFinRep}(u)))
\le \frac{2n e^{(n+2)n}}{(n+2)^{\sum k_i}}$. -/
theorem jumpWeight_bounds {n : ℕ} (hn : 1 ≤ n) {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) :
    ((n : ℝ) / ((n : ℝ) + 1)) / ((n : ℝ) + 2) ^ u.sum ≤ jumpWeight n (tau (dyadicFinRep u)) ∧
      jumpWeight n (tau (dyadicFinRep u)) ≤
        (2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))) / ((n : ℝ) + 2) ^ u.sum := by
  rw [jumpWeight_tau_dyadicFinRep n hu hu1, jumpWeightList_def, ite_eq_left hu]
  have hu_pos : 1 ≤ u.sum := by have := dropLast_sum_add_one_le hu hu1; omega
  have hcast_drop : u.dropLast.sum ≤ u.sum := dropLast_sum_le_sum u
  have hΦ_int := integrableOn_box_of_continuous (continuous_jumpIntegrand n u hcast_drop rfl)
  have hlo : ((n : ℝ) / ((n : ℝ) + 1)) / ((n : ℝ) + 2) ^ u.sum ≤ boxIntegral u.sum (fun x ↦
      rationalDeformIntegrand n u.dropLast (fun i ↦ x (Fin.castLE hcast_drop i)) *
        deltaFn n (subProd x u.sum)) := by
    rw [show ((n : ℝ) / ((n : ℝ) + 1)) / ((n : ℝ) + 2) ^ u.sum =
        boxIntegral u.sum (fun x ↦ ((n : ℝ) / ((n : ℝ) + 1)) * (subProd x u.sum) ^ (n + 1)) by
      rw [boxIntegral_const_mul, boxIntegral_subProd_pow u.sum u.sum (n + 1), min_self]
      push_cast; ring]
    refine boxIntegral_mono_on_openBox (integrableOn_box_of_continuous (by fun_prop)) hΦ_int
      fun x hx ↦ ?_
    have hsub_oo : subProd x u.sum ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨subProd_pos_of_mem_openBox hx, subProd_lt_one_of_mem_openBox hu_pos hx⟩
    have hdel_ge : ((n : ℝ) / ((n : ℝ) + 1)) * (subProd x u.sum) ^ (n + 1) ≤
        deltaFn n (subProd x u.sum) :=
      calc ((n : ℝ) / ((n : ℝ) + 1)) * (subProd x u.sum) ^ (n + 1)
          = (n : ℝ) * (subProd x u.sum) ^ (n + 1) / ((n : ℝ) + 1) := by ring
        _ ≤ deltaFn n (subProd x u.sum) := (deltaFn_bounds hn hsub_oo).1.le
    exact hdel_ge.trans (le_mul_of_one_le_left
      ((mul_nonneg (by positivity) (pow_nonneg hsub_oo.1.le _)).trans hdel_ge)
      (one_le_rationalDeformIntegrand_of_mem_box
        (mem_box_iff.mpr fun i ↦ Set.Ioo_subset_Icc_self (hx _ (Set.mem_univ _)))))
  refine ⟨hlo, ?_⟩; rcases eq_or_lt_of_le hu_pos with hu1_eq | hu2_le
  · have hdrop0 : u.dropLast.sum = 0 := by have := dropLast_sum_add_one_le hu hu1; omega
    have hu_drop_nil : u.dropLast = [] := by
      cases hdl : u.dropLast with | nil => rfl | cons c _ =>
        have := hu1 c (List.dropLast_subset u (hdl ▸ List.mem_cons_self))
        have hsum_c := congrArg List.sum hdl; rw [hdrop0, List.sum_cons] at hsum_c; omega
    have hzero : u.dropLast.length = 0 := by rw [hu_drop_nil, List.length_nil]
    have hle1 : boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u.dropLast
        (fun i ↦ x (Fin.castLE hcast_drop i)) * deltaFn n (subProd x u.sum)) ≤
        boxIntegral u.sum (fun x ↦ (2 * (n : ℝ)) * (subProd x u.sum) ^ (n + 1)) := by
      refine boxIntegral_mono_on_openBox hΦ_int (integrableOn_box_of_continuous (by fun_prop))
        fun x hx ↦ ?_
      have hdel := (deltaFn_bounds hn
        ⟨subProd_pos_of_mem_openBox hx, subProd_lt_one_of_mem_openBox hu_pos hx⟩).2
      have hrdi1 : rationalDeformIntegrand n u.dropLast
          (fun i ↦ x (Fin.castLE hcast_drop i)) = 1 := by
        rw [rationalDeformIntegrand_def]
        exact Finset.prod_eq_one fun m _ ↦ absurd (lt_of_lt_of_eq m.isLt hzero) (Nat.not_lt_zero _)
      rw [hrdi1, one_mul]; exact hdel.le
    rw [boxIntegral_const_mul, boxIntegral_subProd_pow u.sum u.sum (n + 1), min_self] at hle1
    push_cast at hle1
    have hexp1 : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * (n : ℝ)) := Real.one_le_exp (by positivity)
    calc _ ≤ (2 * (n : ℝ)) * (1 / ((n : ℝ) + 1 + 1) ^ u.sum) := hle1
      _ = (2 * (n : ℝ) * 1) / ((n : ℝ) + 2) ^ u.sum := by ring
      _ ≤ (2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))) / ((n : ℝ) + 2) ^ u.sum := by gcongr
  · let N := u.sum - 1; have hsum_eq : u.sum = N + 1 := by omega
    let g : (Fin (N + 1) → ℝ) → ℝ := fun z ↦
      (∏ i : Fin N, (1 + (n : ℝ) * subProd z (i.1 + 1))) * (subProd z (N + 1)) ^ (n + 1)
    have hg_cont : Continuous g :=
      (continuous_finsetProd Finset.univ fun i _ ↦ continuous_const.add
        (continuous_const.mul (continuous_subProd (N + 1) (i.1 + 1)))).mul
        ((continuous_subProd (N + 1) (N + 1)).pow (n + 1))
    have hle_prod : boxIntegral u.sum (fun x ↦ rationalDeformIntegrand n u.dropLast
        (fun i ↦ x (Fin.castLE hcast_drop i)) * deltaFn n (subProd x u.sum)) ≤
        2 * (n : ℝ) * boxIntegral (N + 1) g := by
      rw [← boxIntegral_const_mul, boxIntegral_cast hsum_eq]; refine boxIntegral_mono_on_openBox
        (integrableOn_box_of_continuous (continuous_jumpIntegrand n u hcast_drop hsum_eq))
        (integrableOn_box_of_continuous (continuous_const.mul hg_cont)) fun z hz ↦ ?_
      let x : Fin u.sum → ℝ := fun i ↦ z (Fin.cast hsum_eq i)
      have hx_oo : x ∈ Set.univ.pi fun _ : Fin u.sum ↦ Set.Ioo (0 : ℝ) 1 :=
        fun i _ ↦ hz (Fin.cast hsum_eq i) (Set.mem_univ _)
      have hx_box : x ∈ box u.sum := fun i _ ↦ Set.Ioo_subset_Icc_self (hx_oo i (Set.mem_univ i))
      have hdel := (deltaFn_bounds hn
        ⟨subProd_pos_of_mem_openBox hx_oo, subProd_lt_one_of_mem_openBox hu_pos hx_oo⟩).2
      have hrdi := rationalDeformIntegrand_dropLast_le_prod_linear n hu hu1 hx_box
      have hrdi_nn := rationalDeformIntegrand_nonneg_of_mem_box (n := n) (k := u.dropLast)
        (x := fun i ↦ x (Fin.castLE hcast_drop i)) (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hx_box _)
      have hprod_eq : (∏ i : Fin N, (1 + (n : ℝ) * subProd x (i.1 + 1))) =
          ∏ i : Fin N, (1 + (n : ℝ) * subProd z (i.1 + 1)) :=
        Finset.prod_congr rfl fun i _ ↦ subProd_cast hsum_eq z (i.1 + 1) ▸ rfl
      have hsub_eq : subProd x u.sum = subProd z (N + 1) :=
        (subProd_cast hsum_eq z u.sum).trans (congrArg (subProd z) hsum_eq)
      dsimp only [g]
      calc rationalDeformIntegrand n u.dropLast (fun i ↦ x (Fin.castLE hcast_drop i)) *
            deltaFn n (subProd x u.sum)
          ≤ rationalDeformIntegrand n u.dropLast (fun i ↦ x (Fin.castLE hcast_drop i)) *
              (2 * (n : ℝ) * (subProd x u.sum) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hdel.le hrdi_nn
        _ ≤ (∏ i : Fin N, (1 + (n : ℝ) * subProd x (i.1 + 1))) *
              (2 * (n : ℝ) * (subProd x u.sum) ^ (n + 1)) := mul_le_mul_of_nonneg_right hrdi
              (mul_nonneg (by positivity) (pow_nonneg (subProd_pos_of_mem_openBox hx_oo).le _))
        _ = 2 * (n : ℝ) * ((∏ i : Fin N, (1 + (n : ℝ) * subProd z (i.1 + 1))) *
              (subProd z (N + 1)) ^ (n + 1)) := by rw [hprod_eq, hsub_eq]; ring
    rw [boxIntegral_add_of_continuousOn hg_cont.continuousOn] at hle_prod
    have hsplit_int : (fun x : Fin N → ℝ ↦ boxIntegral 1 (fun y : Fin 1 → ℝ ↦ g (Fin.append x y))) =
        fun x ↦ ((∏ i : Fin N, (1 + (n : ℝ) * subProd x (i.1 + 1))) * (subProd x N) ^ (n + 1)) *
          (1 / ((n : ℝ) + 2)) := funext fun x ↦ by
      rw [show (fun y : Fin 1 → ℝ ↦ g (Fin.append x y)) = fun y ↦
          ((∏ i : Fin N, (1 + (n : ℝ) * subProd x (i.1 + 1))) * (subProd x N) ^ (n + 1)) *
            y 0 ^ (n + 1) from funext fun y ↦ by dsimp only [g]; rw [Finset.prod_congr rfl fun i _ ↦
              by rw [subProd_append_le x y (Nat.succ_le_of_lt i.isLt)],
            subProd_append_add, subProd_eq_prod_of_le y le_rfl, Fin.prod_univ_one, mul_pow]; ring,
        boxIntegral_const_mul, boxIntegral_one, integral_pow]
      push_cast; simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, zero_pow, sub_zero, one_div]; ring
    rw [hsplit_int, boxIntegral_mul_const] at hle_prod
    have hlt := boxIntegral_subProd_prod_lt (r := u.sum) hu2_le (n + 1) (u := (n : ℝ))
      (by exact_mod_cast hn); push_cast at hlt; dsimp only [N] at hle_prod hlt
    have hn2_pos : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hpow : ((n : ℝ) + 2) ^ u.sum = ((n : ℝ) + 2) ^ (u.sum - 1) * ((n : ℝ) + 2) := by
      conv_lhs => rw [show u.sum = (u.sum - 1) + 1 by omega, pow_succ]
    calc _ ≤ 2 * (n : ℝ) * (boxIntegral (u.sum - 1) (fun x ↦ (∏ i : Fin (u.sum - 1),
            (1 + (n : ℝ) * subProd x (i.1 + 1))) * (subProd x (u.sum - 1)) ^ (n + 1)) *
            (1 / ((n : ℝ) + 2))) := hle_prod
      _ ≤ 2 * (n : ℝ) * ((Real.exp (((n : ℝ) + 1 + 1) * (n : ℝ)) /
            ((n : ℝ) + 1 + 1) ^ (u.sum - 1)) * (1 / ((n : ℝ) + 2))) := by gcongr
      _ = (2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))) / ((n : ℝ) + 2) ^ u.sum := by
          rw [hpow, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; field_simp [hn2_pos]

/-- For $n \ge 1$ and $y \in \tau(\widehat{\mathcal{T}}^R)$, $0 < h_n(y)$. -/
theorem jumpWeight_pos {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ∈ tau '' dyadicIndexSet) :
    0 < jumpWeight n y := by
  have hspec := dyadicRepList_spec hy; have hlo := (jumpWeight_bounds hn hspec.1 hspec.2.1).1
  rw [hspec.2.2] at hlo; exact (by positivity :
    0 < ((n : ℝ) / ((n : ℝ) + 1)) / ((n : ℝ) + 2) ^ (dyadicRepList y).sum).trans_le hlo

/-- For all $n \in \mathbb{N}$ and $y \in \mathbb{R}$, $0 \le h_n(y)$. -/
theorem jumpWeight_nonneg (n : ℕ) (y : ℝ) : 0 ≤ jumpWeight n y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jumpWeight_zero]
  · by_cases hy : y ∈ tau '' dyadicIndexSet
    · exact (jumpWeight_pos hn hy).le
    · simp [jumpWeight_eq_zero_of_notMem n hy]

private noncomputable def tauDyadicEquiv : PosList ≃ (tau '' dyadicIndexSet) where
  toFun u := ⟨tau (dyadicFinRep u.1),
    ⟨dyadicFinRep u.1, dyadicFinRep_mem_dyadicIndexSet u.2.1 u.2.2, rfl⟩⟩
  invFun y := ⟨dyadicRepList y.1, (dyadicRepList_spec y.2).1, (dyadicRepList_spec y.2).2.1⟩
  left_inv u := Subtype.ext (dyadicRepList_tau_dyadicFinRep u.2.1 u.2.2)
  right_inv y := Subtype.ext (dyadicRepList_spec y.2).2.2

/-- **Lemma 4.3**: the series $\sum_{y \in \mathbb{R}} h_n(y)$ is summable. -/
theorem summable_jumpWeight (n : ℕ) : Summable (jumpWeight n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show jumpWeight 0 = fun _ ↦ 0 from funext jumpWeight_zero]; exact summable_zero
  · let C : ℝ := 2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))
    have hdom_list :=
      (dyadicList_pow_sum_summable_and_tsum (by positivity) (q_inv_lt_half hn)).1.mul_left C
    have hsum_sub : Summable (fun y : (tau '' dyadicIndexSet) ↦ jumpWeight n y.1) := by
      rw [← tauDyadicEquiv.summable_iff]
      refine Summable.of_nonneg_of_le (fun u ↦ jumpWeight_nonneg n (tauDyadicEquiv u).1)
        (fun u ↦ by simpa [tauDyadicEquiv, C, div_eq_mul_inv, inv_pow] using
          (jumpWeight_bounds hn u.2.1 u.2.2).2) hdom_list
    refine ((summable_subtype_iff_indicator (s := tau '' dyadicIndexSet)
      (f := jumpWeight n)).mp hsum_sub).congr fun y ↦ ?_
    by_cases hy : y ∈ tau '' dyadicIndexSet <;> simp [hy]

/-- **Lemma 4.3** (absolute convergence): $\sum_{y \in \mathbb{R}} |h_n(y)|$ is
summable. -/
theorem summable_abs_jumpWeight (n : ℕ) : Summable (fun y : ℝ ↦ |jumpWeight n y|) :=
  (summable_jumpWeight n).abs

/-- Explicit upper bound $\sum_y h_n(y) \le 2 e^{(n+2)n}$ for $n \ge 1$ (Lemma 4.3). -/
theorem tsum_jumpWeight_le {n : ℕ} (hn : 1 ≤ n) :
    (∑' y : ℝ, jumpWeight n y) ≤ 2 * Real.exp (((n : ℝ) + 2) * (n : ℝ)) := by
  have hsub_eq : (∑' y : ℝ, jumpWeight n y) = ∑' y : (tau '' dyadicIndexSet), jumpWeight n y.1 := by
    rw [← tsum_subtype_eq_of_support_subset]
    intro y hy; by_contra hnot; exact hy (jumpWeight_eq_zero_of_notMem n hnot)
  let C : ℝ := 2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))
  have hdom_list := dyadicList_pow_sum_summable_and_tsum (by positivity) (q_inv_lt_half hn)
  have hsum_list : Summable (fun u : PosList ↦ jumpWeight n (tauDyadicEquiv u).1) :=
    tauDyadicEquiv.summable_iff.mpr ((summable_jumpWeight n).subtype _)
  rw [hsub_eq, ← tauDyadicEquiv.tsum_eq]
  calc ∑' u : PosList, jumpWeight n (tauDyadicEquiv u).1
      ≤ ∑' u : PosList, C * ((n : ℝ) + 2)⁻¹ ^ u.1.sum :=
        hsum_list.tsum_le_tsum (fun u ↦ by
          simpa [C, tauDyadicEquiv, div_eq_mul_inv, inv_pow] using
            (jumpWeight_bounds hn u.2.1 u.2.2).2) (hdom_list.1.mul_left C)
    _ = C * (((n : ℝ) + 2)⁻¹ / (1 - 2 * ((n : ℝ) + 2)⁻¹)) := by rw [tsum_mul_left, hdom_list.2]
    _ = 2 * Real.exp (((n : ℝ) + 2) * (n : ℝ)) := by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        dsimp only [C]; field_simp [hn0, hn2]; ring

end DyadicJump

/-! ### Section 3: Jump Function $H_n$, Regularity, and Cantor Image (Lemma 4.4) -/

section JumpFunction

/-- The jump function $H_n(x) = \sum_{y < x,\, y \in \tau(\widehat{\mathcal{T}}^R)} h_n(y)$
(note $h_n(y) = 0$ off $\tau(\widehat{\mathcal{T}}^R)$). -/
noncomputable def jumpFn (n : ℕ) (x : ℝ) : ℝ := ∑' y : ℝ, if y < x then jumpWeight n y else 0

/-- Definitional formula for `jumpFn`. -/
theorem jumpFn_def (n : ℕ) (x : ℝ) :
    jumpFn n x = ∑' y : ℝ, if y < x then jumpWeight n y else 0 := rfl

/-- Pointwise evaluation formula for `jumpFn`. -/
@[simp, grind =]
theorem jumpFn_apply (n : ℕ) (x : ℝ) :
    jumpFn n x = ∑' y : ℝ, if y < x then jumpWeight n y else 0 := rfl

private lemma summable_jumpFn_ite (n : ℕ) (P : ℝ → Prop) [DecidablePred P] :
    Summable (fun y : ℝ ↦ if P y then jumpWeight n y else 0) :=
  Summable.of_nonneg_of_le (fun y ↦ by split_ifs <;> [exact jumpWeight_nonneg n y; exact le_rfl])
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg n y]) (summable_jumpWeight n)

/-- For $n = 0$, $H_0(x) = 0$. -/
theorem jumpFn_zero (x : ℝ) : jumpFn 0 x = 0 := by simp [jumpWeight_zero]

/-- At $x = 0$, $H_n(0) = 0$. -/
theorem jumpFn_apply_zero (n : ℕ) : jumpFn n 0 = 0 := by
  rw [jumpFn_def, show (fun y : ℝ ↦ if y < 0 then jumpWeight n y else 0) = fun _ ↦ 0 from
    funext fun y ↦ by
      by_cases hy : y < 0
      · rw [ite_eq_left hy, jumpWeight_eq_zero_of_notMem]
        intro hy_mem; rw [tau_image_dyadicIndexSet] at hy_mem; linarith [hy_mem.1.1]
      · exact ite_eq_right hy, tsum_zero]

/-- For $x \ge 1$, $H_n(x) = H_n(1)$. -/
theorem jumpFn_eq_jumpFn_one_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : jumpFn n x = jumpFn n 1 := by
  rw [jumpFn_def, jumpFn_def]; refine tsum_congr fun y ↦ ?_
  by_cases hy_dyad : y ∈ tau '' dyadicIndexSet
  · obtain ⟨p, hp, rfl⟩ := hy_dyad; have hp1 : tau p < 1 := tau_lt_one_of_dyadic hp
    rw [ite_eq_left (hp1.trans_le hx), ite_eq_left hp1]
  · simp [jumpWeight_eq_zero_of_notMem n hy_dyad]

/-- Global upper bound $H_n(x) \le \sum_y h_n(y)$ for all $x \in \mathbb{R}$. -/
theorem jumpFn_le_tsum_jumpWeight (n : ℕ) (x : ℝ) : jumpFn n x ≤ ∑' y : ℝ, jumpWeight n y :=
  (summable_jumpFn_ite n (· < x)).tsum_le_tsum
    (fun y ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg n y]) (summable_jumpWeight n)

/-- Nonnegativity $0 \le H_n(x)$ for all $x \in \mathbb{R}$. -/
theorem jumpFn_nonneg (n : ℕ) (x : ℝ) : 0 ≤ jumpFn n x :=
  tsum_nonneg fun y ↦ by split_ifs <;> [exact jumpWeight_nonneg n y; exact le_rfl]

/-- Interval difference formula $H_n(x_2) - H_n(x_1) = \sum_{x_1 \le y < x_2} h_n(y)$ for
$x_1 \le x_2$. -/
theorem jumpFn_sub_jumpFn_of_le (n : ℕ) {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    jumpFn n x₂ - jumpFn n x₁ = ∑' y : ℝ, if x₁ ≤ y ∧ y < x₂ then jumpWeight n y else 0 := by
  classical
  have hadd : (fun y : ℝ ↦ if y < x₂ then jumpWeight n y else 0) = fun y ↦
      (if y < x₁ then jumpWeight n y else 0) + (if x₁ ≤ y ∧ y < x₂ then jumpWeight n y else 0) :=
    funext fun y ↦ by
      by_cases hy1 : y < x₁
      · simp [hy1, lt_of_lt_of_le hy1 hle, not_le_of_gt hy1]
      · by_cases hy2 : y < x₂ <;> simp [hy1, le_of_not_gt hy1, hy2]
  rw [jumpFn_def, jumpFn_def, hadd,
    (summable_jumpFn_ite n (· < x₁)).tsum_add (summable_jumpFn_ite n _)]; ring

/-- Monotonicity of $H_n$ on $\mathbb{R}$. -/
theorem jumpFn_monotone (n : ℕ) : Monotone (jumpFn n) := fun _ _ hle ↦ by
  rw [← sub_nonneg, jumpFn_sub_jumpFn_of_le n hle]
  exact tsum_nonneg fun y ↦ by split_ifs <;> [exact jumpWeight_nonneg n y; exact le_rfl]

/-- For $n \ge 1$ and $x > 0$, $0 < H_n(x)$. -/
theorem jumpFn_pos_of_mem_Ioi {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    0 < jumpFn n x := by
  obtain ⟨y, hy_dyad, _, hyx⟩ :=
    dense_tau_dyadicIndexSet 0 (min x 1) le_rfl (lt_min hx zero_lt_one) (min_le_right _ _)
  exact (jumpWeight_pos hn hy_dyad).trans_le (by
    rw [jumpFn_def]; simpa [hyx.trans_le (min_le_left _ _)] using
      (summable_jumpFn_ite n (· < x)).le_tsum y
        (fun z _ ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl]))

/-- Strict monotonicity of $H_n$ on $(0, 1]$ for $n \ge 1$. -/
theorem jumpFn_strictMonoOn {n : ℕ} (hn : 1 ≤ n) : StrictMonoOn (jumpFn n) (Set.Ioc (0 : ℝ) 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  obtain ⟨y, hy_dyad, hy1, hy2⟩ := dense_tau_dyadicIndexSet x₁ x₂ hx₁.1.le hlt hx₂.2
  have hle : jumpWeight n y ≤ jumpFn n x₂ - jumpFn n x₁ := by
    rw [jumpFn_sub_jumpFn_of_le n hlt.le]
    simpa [hy1.le, hy2] using (summable_jumpFn_ite n (fun z ↦ x₁ ≤ z ∧ z < x₂)).le_tsum y
      (fun z _ ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
  linarith [jumpWeight_pos hn hy_dyad]

/-- $H_n$ has bounded variation on $(0, 1]$ (Theorem 1.2). -/
theorem boundedVariationOn_jumpFn (n : ℕ) : BoundedVariationOn (jumpFn n) (Set.Ioc (0 : ℝ) 1) :=
  (jumpFn_monotone n).monotoneOn (Set.Ioc (0 : ℝ) 1) |>.boundedVariationOn
    (C := ∑' y : ℝ, jumpWeight n y) fun x _ ↦
      (abs_of_nonneg (jumpFn_nonneg n x)).symm ▸ jumpFn_le_tsum_jumpWeight n x

private lemma sum_filter_ite_eq {α : Type*} (F : Finset α) (P : α → Prop) [DecidablePred P]
    (g : α → ℝ) :
    ∑ y ∈ F, (if P y then g y else 0) = ∑ y ∈ F.filter P, (if P y then g y else 0) := by
  have h0 : ∑ y ∈ F.filter (fun z ↦ ¬ P z), (if P y then g y else 0) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
  rw [← Finset.sum_filter_add_sum_filter_not F P, h0, add_zero]

private lemma tsum_ite_sub_finset_lt {n : ℕ} {P : ℝ → Prop} [DecidablePred P]
    {F : Finset ℝ} {ε : ℝ} (hF : ∀ G ⊇ F, dist (∑ b ∈ G, if P b then jumpWeight n b else 0)
      (∑' b : ℝ, if P b then jumpWeight n b else 0) < ε) :
    (∑' y : ℝ, if P y then jumpWeight n y else 0) -
      ∑ y ∈ F, (if P y then jumpWeight n y else 0) < ε := by
  have hF_abs := hF F le_rfl; rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    ((summable_jumpFn_ite n P).sum_le_tsum F fun z _ ↦ by
      split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl]))] at hF_abs; exact hF_abs

/-- Left-continuity of $H_n$ at every $x_0 \in \mathbb{R}$. -/
theorem continuousWithinAt_jumpFn_Iio (n : ℕ) (x₀ : ℝ) :
    ContinuousWithinAt (jumpFn n) (Set.Iio x₀) x₀ := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp (summable_jumpFn_ite n (· < x₀)).hasSum ε hε
  let Flt := F.filter (· < x₀)
  have hFlt_lt : ∀ y ∈ Flt, y < x₀ := fun y hy ↦ (Finset.mem_filter.mp hy).2
  let a : ℝ := if hFne : Flt.Nonempty then Flt.max' hFne else x₀ - 1
  have ha_lt : a < x₀ := by
    dsimp only [a]; split_ifs with hFne <;> [exact hFlt_lt _ (Finset.max'_mem Flt hFne); linarith]
  filter_upwards [Ioo_mem_nhdsLT ha_lt] with x hx
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (jumpFn_monotone n hx.2.le))]
  have hsub_le : jumpFn n x₀ - jumpFn n x ≤ (∑' y : ℝ, if y < x₀ then jumpWeight n y else 0) -
      ∑ y ∈ F, (if y < x₀ then jumpWeight n y else 0) := by
    rw [jumpFn_def, sum_filter_ite_eq F (· < x₀)]; refine sub_le_sub_left ((Finset.sum_le_sum
      fun y hy ↦ by
        have hy_le : y ≤ a := by
          have hFne : Flt.Nonempty := ⟨y, hy⟩
          dsimp only [a]; rw [dite_eq_left hFne]; exact Finset.le_max' Flt y hy
        rw [ite_eq_left (hFlt_lt y hy), ite_eq_left (lt_of_le_of_lt hy_le hx.1)]).trans
      ((summable_jumpFn_ite n (· < x)).sum_le_tsum Flt fun z _ ↦ by
        split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])) _
  exact hsub_le.trans_lt (tsum_ite_sub_finset_lt hF)

/-- Right limit $\lim_{x \to x_0^+} H_n(x) = H_n(x_0) + h_n(x_0)$ at every $x_0 \in \mathbb{R}$. -/
theorem tendsto_jumpFn_nhdsWithin_Ioi (n : ℕ) (x₀ : ℝ) :
    Tendsto (jumpFn n) (𝓝[>] x₀) (𝓝 (jumpFn n x₀ + jumpWeight n x₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp (summable_jumpFn_ite n (x₀ < ·)).hasSum ε hε
  let Fgt := F.filter (x₀ < ·)
  have hFgt_gt : ∀ y ∈ Fgt, x₀ < y := fun y hy ↦ (Finset.mem_filter.mp hy).2
  let b : ℝ := if hFne : Fgt.Nonempty then Fgt.min' hFne else x₀ + 1
  have hb_gt : x₀ < b := by
    dsimp only [b]; split_ifs with hFne <;> [exact hFgt_gt _ (Finset.min'_mem Fgt hFne); linarith]
  have hsum_pt : Summable (fun y : ℝ ↦ if y = x₀ then jumpWeight n y else 0) :=
    (hasSum_single x₀ fun _ hne ↦ ite_eq_right hne).summable
  filter_upwards [Ioo_mem_nhdsGT hb_gt] with x hx
  have hadd_pt : jumpFn n x₀ + jumpWeight n x₀ ≤ jumpFn n x := by
    rw [jumpFn_def, ← tsum_ite_eq x₀ (jumpWeight n),
      ← (summable_jumpFn_ite n (· < x₀)).tsum_add hsum_pt]
    refine ((summable_jumpFn_ite n (· < x₀)).add hsum_pt).tsum_le_tsum (fun y ↦ ?_)
      (summable_jumpFn_ite n (· < x))
    rcases lt_trichotomy y x₀ with hy | rfl | hy
    · simp [hy, hy.trans hx.1, hy.ne]
    · simp [hx.1]
    · simp only [hy.not_gt, ↓reduceIte, hy.ne', add_zero]
      split_ifs <;> [exact jumpWeight_nonneg n y; exact le_rfl]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hadd_pt)]
  have hdiff_eq : jumpFn n x - (jumpFn n x₀ + jumpWeight n x₀) =
      ∑' y : ℝ, if x₀ < y ∧ y < x then jumpWeight n y else 0 := by
    rw [← sub_sub, jumpFn_sub_jumpFn_of_le n hx.1.le, show (fun y : ℝ ↦
        if x₀ ≤ y ∧ y < x then jumpWeight n y else 0) = fun y ↦ (if y = x₀ then jumpWeight n y
          else 0) + (if x₀ < y ∧ y < x then jumpWeight n y else 0) from funext fun y ↦ by
        rcases lt_trichotomy y x₀ with hy | rfl | hy
        · simp [hy.not_ge, hy.not_gt, hy.ne]
        · simp [hx.1]
        · simp [hy.le, hy, hy.ne'],
      hsum_pt.tsum_add (summable_jumpFn_ite n (fun y ↦ x₀ < y ∧ y < x)), tsum_ite_eq]; ring
  have hsub_le : jumpFn n x - (jumpFn n x₀ + jumpWeight n x₀) ≤
      (∑' y : ℝ, if x₀ < y then jumpWeight n y else 0) -
        ∑ y ∈ F, (if x₀ < y then jumpWeight n y else 0) := by
    rw [hdiff_eq, sum_filter_ite_eq F (x₀ < ·), le_sub_iff_add_le']
    have hFgt_sum : Summable (fun y : ℝ ↦
        if y ∈ Fgt then (if x₀ < y then jumpWeight n y else 0) else 0) :=
      summable_of_ne_finset_zero (s := Fgt) fun _ hy ↦ ite_eq_right hy
    have hsum_Fgt : (∑ y ∈ Fgt, if x₀ < y then jumpWeight n y else 0) =
        ∑' y : ℝ, if y ∈ Fgt then (if x₀ < y then jumpWeight n y else 0) else 0 := by
      rw [tsum_eq_sum (s := Fgt) (fun y hy ↦ ite_eq_right hy)]
      exact Finset.sum_congr rfl fun y hy ↦ (ite_eq_left hy).symm
    rw [hsum_Fgt, ← hFgt_sum.tsum_add (summable_jumpFn_ite n (fun y ↦ x₀ < y ∧ y < x))]
    refine (hFgt_sum.add (summable_jumpFn_ite n _)).tsum_le_tsum (fun y ↦ ?_)
      (summable_jumpFn_ite n (x₀ < ·))
    by_cases hyF : y ∈ Fgt
    · have hb_le : b ≤ y := by
        have hFne : Fgt.Nonempty := ⟨y, hyF⟩
        dsimp only [b]; rw [dite_eq_left hFne]; exact Finset.min'_le Fgt y hyF
      simp [hyF, hFgt_gt y hyF, not_lt_of_ge (hx.2.le.trans hb_le)]
    · simp only [hyF, ↓reduceIte, zero_add]
      by_cases hyx : x₀ < y <;> by_cases hyx' : y < x <;> simp [hyx, hyx', jumpWeight_nonneg n y]
  exact hsub_le.trans_lt (tsum_ite_sub_finset_lt hF)

/-- Right limit $\lim_{x \to 0^+} H_n(x) = 0$. -/
theorem tendsto_jumpFn_nhdsWithin_zero (n : ℕ) : Tendsto (jumpFn n) (𝓝[>] 0) (𝓝 0) := by
  have h0 : jumpWeight n 0 = 0 := jumpWeight_eq_zero_of_notMem n fun h ↦ by
    rw [tau_image_dyadicIndexSet] at h; exact lt_irrefl 0 h.1.1
  have htend := tendsto_jumpFn_nhdsWithin_Ioi n 0
  rw [jumpFn_apply_zero, h0, zero_add] at htend; exact htend

/-- For every $n$, the jump function $H_n$ does not map $(0, 1]$ into $(1, +\infty)$, because
$\lim_{x \to 0^+} H_n(x) = 0$. -/
theorem not_mapsTo_jumpFn_Ioi_one (n : ℕ) :
    ¬ Set.MapsTo (jumpFn n) (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := by
  intro hmaps; have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), jumpFn n x < 1 :=
    (tendsto_jumpFn_nhdsWithin_zero n).eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨x, hx_lt, hx_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hgt : 1 < jumpFn n x := hmaps ⟨hx_mem.1, hx_mem.2.le⟩; linarith

/-- For $n \ge 1$, $H_n$ is discontinuous at every $x_0 \in \tau(\widehat{\mathcal{T}}^R)$
within $(0, 1]$. -/
theorem not_continuousWithinAt_jumpFn_of_mem_dyadic {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : x₀ ∈ tau '' dyadicIndexSet) :
    ¬ ContinuousWithinAt (jumpFn n) (Set.Ioc (0 : ℝ) 1) x₀ := by
  intro hcont; obtain ⟨k, hk, rfl⟩ := hx₀; have hlt1 : tau k < 1 := tau_lt_one_of_dyadic hk
  have hjump_pos : 0 < jumpWeight n (tau k) := jumpWeight_pos hn ⟨k, hk, rfl⟩
  obtain ⟨δ, hδ, hδ_prop⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hcont (jumpWeight n (tau k)) hjump_pos
  let y := min (tau k + δ / 2) ((tau k + 1) / 2)
  have hy_gt : tau k < y := lt_min (by linarith) (by linarith)
  have hle_jump : jumpWeight n (tau k) ≤ jumpFn n y - jumpFn n (tau k) := by
    rw [jumpFn_sub_jumpFn_of_le n hy_gt.le]
    simpa [hy_gt] using (summable_jumpFn_ite n (fun z ↦ tau k ≤ z ∧ z < y)).le_tsum (tau k)
      (fun z _ ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
  have hdist := hδ_prop ⟨(tau_pos_of_mem hk.1).trans hy_gt, (min_le_right _ _).trans (by linarith)⟩
    (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
        exact lt_of_le_of_lt (sub_le_sub_right (min_le_left _ _) _) (by linarith))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (jumpFn_monotone n hy_gt.le))] at hdist; linarith

/-- For $n \ge 1$, $H_n$ is discontinuous at every $x_0 \in \tau(\widehat{\mathcal{T}}^R)$. -/
theorem not_continuousAt_jumpFn_of_mem_dyadic {n : ℕ} (hn : 1 ≤ n) {x₀ : ℝ}
    (hx₀ : x₀ ∈ tau '' dyadicIndexSet) : ¬ ContinuousAt (jumpFn n) x₀ :=
  fun h ↦ not_continuousWithinAt_jumpFn_of_mem_dyadic hn hx₀ h.continuousWithinAt

private lemma jumpFn_sub_eq_tsum_list (n : ℕ) {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    jumpFn n x₂ - jumpFn n x₁ = ∑' u : PosList,
      if x₁ ≤ tau (dyadicFinRep u.1) ∧ tau (dyadicFinRep u.1) < x₂ then
        jumpWeight n (tau (dyadicFinRep u.1)) else 0 := by
  rw [jumpFn_sub_jumpFn_of_le n hle]
  have hsub_eq : (∑' y : ℝ, if x₁ ≤ y ∧ y < x₂ then jumpWeight n y else 0) =
      ∑' y : (tau '' dyadicIndexSet), if x₁ ≤ y.1 ∧ y.1 < x₂ then jumpWeight n y.1 else 0 := by
    rw [← tsum_subtype_eq_of_support_subset]; intro y hy; by_contra hnot
    exact hy (by simp [jumpWeight_eq_zero_of_notMem n hnot])
  rw [hsub_eq, ← tauDyadicEquiv.tsum_eq]; rfl

private lemma summable_jumpFn_tau_sub_ite (n : ℕ) (P : PosList → Prop) [DecidablePred P] :
    Summable (fun u : PosList ↦ if P u then jumpWeight n (tau (dyadicFinRep u.1)) else 0) :=
  Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact jumpWeight_nonneg n _; exact le_rfl])
    (fun _ ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg n _])
    (tauDyadicEquiv.summable_iff.mpr ((summable_jumpWeight n).subtype _) :
      Summable (fun u : PosList ↦ jumpWeight n (tau (dyadicFinRep u.1))))

private lemma exists_prefix_witness_of_notMem_dyadic {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1 \ tau '' dyadicIndexSet) (hx1 : x₀ < 1) (r : ℕ) :
    ∃ R : ℕ, r ≤ R ∧ ∃ j, r ≤ j ∧ j < R ∧ 2 ≤ tauInv x₀ j := by
  let k := tauInv x₀; have hk := tauInv_mem_infIndexSet x₀
  have htau_k : tau k = x₀ := tau_tauInv hx₀.1
  have hk1 : ∀ i, 1 ≤ k i := mem_infIndexSet_iff.mp hk
  have hex_j : ∃ j ≥ r, 2 ≤ k j := by
    by_contra hnot; push Not at hnot
    have htail : ∀ i, r ≤ i → k i = 1 := fun i hi ↦ by have := hnot i hi; have := hk1 i; omega
    refine hx₀.2 ⟨k, ?_, htau_k⟩
    have hex2 : ∃ i ∈ Finset.range r, 2 ≤ k i := by
      by_contra hnone; push Not at hnone
      have hk1_eq : k = constOneSeq := funext fun i ↦ by
        rw [constOneSeq_apply]; by_cases hi : i < r
        · have := hnone i (Finset.mem_range.mpr hi); have := hk1 i; omega
        · exact htail i (Nat.le_of_not_lt hi)
      exact hx1.ne (by rw [← htau_k, hk1_eq, tau_constOne])
    let S := (Finset.range r).filter (fun i ↦ 2 ≤ k i); obtain ⟨i₀, hi₀, h2⟩ := hex2
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, h2⟩⟩; rw [mem_dyadicIndexSet_iff]
    refine ⟨hk, S.max' hS, (Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun i hi ↦ ?_⟩
    by_cases hir : i < r
    · have hlt2 : ¬ 2 ≤ k i := fun h2' ↦ Nat.not_lt_of_ge
        (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, h2'⟩)) hi
      have := hk1 i; omega
    · exact htail i (Nat.le_of_not_lt hir)
  obtain ⟨j, hjr, hj2⟩ := hex_j; exact ⟨j + 1, by omega, j, hjr, by omega, hj2⟩

/-- Continuity of $H_n$ at every non-dyadic point
$x_0 \in (0, 1] \setminus \tau(\widehat{\mathcal{T}}^R)$. -/
theorem continuousAt_jumpFn_of_notMem_dyadic (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1 \ tau '' dyadicIndexSet) : ContinuousAt (jumpFn n) x₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact continuousAt_const.congr (Eventually.of_forall fun x ↦ (jumpFn_zero x).symm)
  · rcases eq_or_lt_of_le hx₀.1.2 with rfl | hx_lt
    · simpa [Set.Iic_union_Ici, continuousWithinAt_univ] using
        (continuousWithinAt_Iio_iff_Iic.mp (continuousWithinAt_jumpFn_Iio n 1)).union
          (continuousWithinAt_const.congr
            (fun x (hx : x ∈ Set.Ici (1 : ℝ)) ↦ jumpFn_eq_jumpFn_one_of_one_le n hx) rfl)
    · rw [Metric.continuousAt_iff]; intro ε hε
      have hq0 : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
      have hq1 : ((n : ℝ) + 2)⁻¹ < 1 / 2 := q_inv_lt_half hn
      let C : ℝ := 2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))
      let s : ℝ := ((n : ℝ) + 2)⁻¹ / (1 - ((n : ℝ) + 2)⁻¹)
      have htend : Tendsto (fun r : ℕ ↦
          C * (s ^ r * (((n : ℝ) + 2)⁻¹ / (1 - 2 * ((n : ℝ) + 2)⁻¹)))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0 (by linarith))
            ((div_lt_one (by linarith [hq1])).mpr (by linarith [hq1]))).mul_const _)
      obtain ⟨r, hr_lt⟩ := ((tendsto_order.1 htend).2 ε hε).exists
      obtain ⟨R, _, j, _, hjR, hj2⟩ := exists_prefix_witness_of_notMem_dyadic hx₀ hx_lt r
      obtain ⟨δ₀, hδ₀, hstab⟩ := eventually_tauInv_eq_prefix_of_notMem_dyadic hx₀ R
      refine ⟨min δ₀ (min x₀ (1 - x₀)), lt_min hδ₀ (lt_min hx₀.1.1 (sub_pos.mpr hx_lt)),
        fun y hy ↦ ?_⟩; rw [Real.dist_eq] at hy ⊢
      have hy_mem : y ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨by linarith [(abs_lt.mp (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1],
         by linarith [(abs_lt.mp (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2]⟩
      have hagree_y := hstab y hy_mem (hy.trans_le (min_le_left _ _))
      let k := tauInv x₀; have hk := tauInv_mem_infIndexSet x₀
      have htau_k : tau k = x₀ := tau_tauInv hx₀.1
      rw [show |jumpFn n y - jumpFn n x₀| = jumpFn n (max y x₀) - jumpFn n (min y x₀) from by
          rcases le_total y x₀ with hyx | hxy
          · rw [max_eq_right hyx, min_eq_left hyx, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (jumpFn_monotone n hyx))]
          · rw [max_eq_left hxy, min_eq_right hxy,
              abs_of_nonneg (sub_nonneg.mpr (jumpFn_monotone n hxy))],
        jumpFn_sub_eq_tsum_list n (@min_le_max ℝ _ y x₀)]
      have hlen_bound : ∀ u : PosList, min y x₀ ≤ tau (dyadicFinRep u.1) →
          tau (dyadicFinRep u.1) < max y x₀ → r < u.1.length := by
        intro u hlo hhi; let q := dyadicFinRep u.1; have hq := dyadicFinRep_mem_infIndexSet u.2.2
        have hagree_q : ∀ i < R, q i = k i := by
          rcases le_total y x₀ with hyx | hxy
          · rw [min_eq_left hyx] at hlo; rw [max_eq_right hyx] at hhi
            have hkq : RevLexGt k q := (tau_lt_tau_iff hk hq).mpr (by rw [htau_k]; exact hhi)
            rcases eq_or_lt_of_le hlo with heq | hlt_y
            · have hq_eq : q = tauInv y :=
                tau_injOn hq (tauInv_mem_infIndexSet y) (heq.symm.trans (tau_tauInv hy_mem).symm)
              intro i hi; rw [hq_eq]; exact hagree_y i hi
            · exact revLexGt_sandwich hkq ((tau_lt_tau_iff hq (tauInv_mem_infIndexSet y)).mpr
                (by rw [tau_tauInv hy_mem]; exact hlt_y)) (fun m hm ↦ (hagree_y m hm).symm)
          · rw [min_eq_right hxy] at hlo; rw [max_eq_left hxy] at hhi
            have hyq : RevLexGt (tauInv y) q := (tau_lt_tau_iff (tauInv_mem_infIndexSet y) hq).mpr
              (by rw [tau_tauInv hy_mem]; exact hhi)
            have hqk : RevLexGt q k := by
              rcases eq_or_lt_of_le hlo with heq | hlt_x
              · exact absurd ⟨q, dyadicFinRep_mem_dyadicIndexSet u.2.1 u.2.2, heq.symm⟩ hx₀.2
              · exact (tau_lt_tau_iff hq hk).mpr (by rw [htau_k]; exact hlt_x)
            intro i hi; exact (revLexGt_sandwich hyq hqk hagree_y i hi).trans (hagree_y i hi)
        have hqj2 : 2 ≤ q j := (hagree_q j hjR).symm ▸ hj2
        by_contra hle_len; have hq1 : q j = 1 := dyadicFinRep_of_le (by omega); omega
      have hsum_le := (summable_jumpFn_tau_sub_ite n (fun u ↦ min y x₀ ≤ tau (dyadicFinRep u.1) ∧
          tau (dyadicFinRep u.1) < max y x₀)).tsum_le_tsum
        (g := fun u : PosList ↦ if r < u.1.length then C * ((n : ℝ) + 2)⁻¹ ^ u.1.sum else 0)
        (fun u ↦ by
          by_cases hcond : min y x₀ ≤ tau (dyadicFinRep u.1) ∧ tau (dyadicFinRep u.1) < max y x₀
          · rw [ite_eq_left hcond, ite_eq_left (hlen_bound u hcond.1 hcond.2)]
            simpa [C, div_eq_mul_inv, inv_pow] using (jumpWeight_bounds hn u.2.1 u.2.2).2
          · rw [ite_eq_right hcond]; split_ifs <;> positivity)
        (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
          ((dyadicList_pow_sum_summable_and_tsum hq0 hq1).1.mul_left C))
      rw [show (∑' u : PosList, if r < u.1.length then C * ((n : ℝ) + 2)⁻¹ ^ u.1.sum else 0) =
        C * ∑' u : PosList, if r < u.1.length then ((n : ℝ) + 2)⁻¹ ^ u.1.sum else 0 by
          rw [← tsum_mul_left]; exact tsum_congr fun u ↦ by split_ifs <;> ring,
        (dyadicList_tail_sum hq0 hq1 r).2] at hsum_le; exact hsum_le.trans_lt hr_lt

/-- Within $(0, 1]$, $H_n$ is continuous at every point of
$(0, 1] \setminus \tau(\widehat{\mathcal{T}}^R)$. -/
theorem continuousWithinAt_jumpFn_of_notMem_dyadic (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1 \ tau '' dyadicIndexSet) :
    ContinuousWithinAt (jumpFn n) (Set.Ioc (0 : ℝ) 1) x₀ :=
  (continuousAt_jumpFn_of_notMem_dyadic n hx₀).continuousWithinAt

private lemma jumpFn_tau_sub_ge {n : ℕ} (hn : 1 ≤ n) {k l : ℕ → ℕ} (hk : k ∈ infIndexSet)
    (hl : l ∈ infIndexSet) {r₀ : ℕ} (hpre : ∀ i < r₀, k i = l i) (hlt : k r₀ < l r₀) :
    ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 2)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤
      jumpFn n (tau k) - jumpFn n (tau l) := by
  have htau_lt : tau l < tau k := (tau_lt_tau_iff hk hl).mp ⟨r₀, hpre, hlt⟩
  let u₀ : List ℕ := List.ofFn fun i : Fin (r₀ + 1) ↦ k i
  have hu₀_ne : u₀ ≠ [] := fun h ↦ by have := congrArg List.length h; simp [u₀] at this
  have hu₀_1 : ∀ c ∈ u₀, 1 ≤ c := fun c hc ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; exact hk i.1
  let p := dyadicFinRep u₀; have hp_mem : p ∈ infIndexSet := dyadicFinRep_mem_infIndexSet hu₀_1
  have hlast : p r₀ = u₀[u₀.length - 1]'(by simp [u₀]) + 1 := by
    simpa [show u₀.length - 1 = r₀ by simp [u₀]] using dyadicFinRep_last hu₀_ne
  have hu₀_r : u₀[u₀.length - 1]'(by simp [u₀]) = k r₀ := by
    dsimp only [u₀]; rw [List.getElem_ofFn]; simp
  have hpre_p : ∀ i < r₀, p i = k i := fun i hi ↦ by
    have hi_pred : i + 1 < u₀.length := by simp [u₀]; omega
    rw [show p i = u₀[i]'(Nat.lt_of_succ_lt hi_pred) from dyadicFinRep_of_lt_pred hi_pred]
    dsimp only [u₀]; rw [List.getElem_ofFn]
  have hkp : RevLexGt k p :=
    ⟨r₀, fun i hi ↦ (hpre_p i hi).symm, by rw [hlast, hu₀_r]; exact Nat.lt_succ_self _⟩
  have hpl_le : tau l ≤ tau p := by
    by_cases hpl_eq : p = l
    · rw [hpl_eq]
    · refine ((tau_lt_tau_iff hp_mem hl).mp ?_).le
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hstrict
      · refine revLexGt_of_le_ne (fun j ↦ ?_) hpl_eq
        rcases lt_trichotomy j r₀ with hj | rfl | hj
        · rw [hpre_p j hj, hpre j hj]
        · rw [hlast, hu₀_r]; exact hsucc.le
        · rw [show p j = 1 from dyadicFinRep_of_le (by simp [u₀]; omega)]; exact hl j
      · exact ⟨r₀, fun i hi ↦ (hpre_p i hi).trans (hpre i hi),
          by rw [hlast, hu₀_r]; exact hstrict⟩
  have hpk_lt : tau p < tau k := (tau_lt_tau_iff hk hp_mem).mp hkp
  have hle_jump : jumpWeight n (tau p) ≤ jumpFn n (tau k) - jumpFn n (tau l) := by
    rw [jumpFn_sub_jumpFn_of_le n htau_lt.le]
    simpa [hpl_le, hpk_lt] using (summable_jumpFn_ite n (fun z ↦ tau l ≤ z ∧ z < tau k)).le_tsum
      (tau p) (fun z _ ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
  have hlo := (jumpWeight_bounds hn hu₀_ne hu₀_1).1
  rw [show u₀.sum = prefixSumSeq k (r₀ + 1) by
    rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range, prefixSumSeq_def]] at hlo
  rw [inv_pow, ← div_eq_mul_inv]; exact hlo.trans hle_jump

/-- Quantitative prefix-difference bounds for $H_n \circ \tau$ on $\widehat{\mathcal{T}}$: for
$n \ge 1$ and $k, l \in \widehat{\mathcal{T}}$ agreeing before $r_0$ with $k_{r_0} < l_{r_0}$,
$\frac{n}{n+1}(n+2)^{-(k_0+\dots+k_{r_0})} \le H_n(\tau(k)) - H_n(\tau(l))
\le (6n+4)e^{(n+2)n}(n+2)^{-(k_0+\dots+k_{r_0})}$. -/
theorem jumpFn_tau_sub_bounds {n : ℕ} (hn : 1 ≤ n) {k l : ℕ → ℕ} (hk : k ∈ infIndexSet)
    (hl : l ∈ infIndexSet) {r₀ : ℕ} (hpre : ∀ i < r₀, k i = l i) (hlt : k r₀ < l r₀) :
    ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) + 2)⁻¹ ^ prefixSumSeq k (r₀ + 1) ≤
        jumpFn n (tau k) - jumpFn n (tau l) ∧ jumpFn n (tau k) - jumpFn n (tau l) ≤
        ((6 * (n : ℝ) + 4) * Real.exp (((n : ℝ) + 2) * (n : ℝ))) *
          ((n : ℝ) + 2)⁻¹ ^ prefixSumSeq k (r₀ + 1) := by
  have htau_lt : tau l < tau k := (tau_lt_tau_iff hk hl).mp ⟨r₀, hpre, hlt⟩
  refine ⟨jumpFn_tau_sub_ge hn hk hl hpre hlt, ?_⟩
  let P : PosList → Prop :=
    fun u ↦ tau l ≤ tau (dyadicFinRep u.1) ∧ tau (dyadicFinRep u.1) < tau k
  have hu_prop : ∀ u : PosList, P u →
      (∀ i < r₀, u.1[i]! = k i) ∧ r₀ < u.1.length ∧ k r₀ ≤ u.1[r₀]! := by
    intro u ⟨hlo, hhi⟩; let q := dyadicFinRep u.1; have hq := dyadicFinRep_mem_infIndexSet u.2.2
    have hkq : RevLexGt k q := (tau_lt_tau_iff hk hq).mpr hhi
    have hq_pre : ∀ i < r₀, q i = k i := by
      rcases eq_or_lt_of_le hlo with heq | hlt_l
      · have hql : q = l := tau_injOn hq hl heq.symm; intro i hi; rw [hql, hpre i hi]
      · exact revLexGt_sandwich hkq ((tau_lt_tau_iff hq hl).mpr hlt_l) hpre
    have hlen : r₀ + 1 ≤ u.1.length := by
      by_contra hle_r₀; exact revLexGt_asymm hkq (revLexGt_of_le_ne (fun i ↦ by
        by_cases hi : i < r₀
        · rw [hq_pre i hi]
        · rw [show q i = 1 from dyadicFinRep_of_le (by omega)]; exact hk i)
        fun heq ↦ hhi.ne (congrArg tau heq))
    have hu_pre : ∀ i < r₀, u.1[i]! = k i := fun i hi ↦ by
      rw [getElem!_pos u.1 i (by omega),
        ← dyadicFinRep_of_lt_pred (by omega : i + 1 < u.1.length)]; exact hq_pre i hi
    have hu_r₀ : k r₀ ≤ u.1[r₀]! := by
      rw [getElem!_pos u.1 r₀ (by omega)]; rcases eq_or_lt_of_le hlen with heq_len | hlt_len
      · have hlast : q r₀ = u.1[r₀]'(by omega) + 1 := by
          simpa [← heq_len] using dyadicFinRep_last u.2.1
        by_contra hlt_k; exact revLexGt_asymm hkq (revLexGt_of_le_ne (fun i ↦ by
          rcases lt_trichotomy i r₀ with hi | rfl | hi
          · rw [hq_pre i hi]
          · omega
          · rw [show q i = 1 from dyadicFinRep_of_le (by omega)]; exact hk i)
          fun heq ↦ hhi.ne (congrArg tau heq))
      · have hqr : q r₀ = u.1[r₀]'(by omega) := dyadicFinRep_of_lt_pred hlt_len
        by_contra hlt_k; exact revLexGt_asymm hkq ⟨r₀, hq_pre, by rw [hqr]; omega⟩
    exact ⟨hu_pre, hlen, hu_r₀⟩
  let q : ℝ := ((n : ℝ) + 2)⁻¹; have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 / 2 := q_inv_lt_half hn
  let C : ℝ := 2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))
  let ι : {u : PosList // P u} → ℕ × Option PosList := fun u ↦ (u.1.1[r₀]! - k r₀,
    listToOption (u.1.1.drop (r₀ + 1)) fun c hc ↦ u.1.2.2 c (List.mem_of_mem_drop hc))
  have hι_inj : Function.Injective ι := by
    rintro ⟨⟨u₁, hu₁_ne, hu₁_1⟩, hP₁⟩ ⟨⟨u₂, hu₂_ne, hu₂_1⟩, hP₂⟩ heq
    obtain ⟨hpre₁, hlen₁, hr₁⟩ := hu_prop ⟨u₁, hu₁_ne, hu₁_1⟩ hP₁
    obtain ⟨hpre₂, hlen₂, hr₂⟩ := hu_prop ⟨u₂, hu₂_ne, hu₂_1⟩ hP₂
    dsimp only [ι] at heq; dsimp only at hpre₁ hlen₁ hr₁ hpre₂ hlen₂ hr₂
    have ha_eq : u₁[r₀]! - k r₀ = u₂[r₀]! - k r₀ := congrArg Prod.fst heq
    have hu_r_eq : u₁[r₀]! = u₂[r₀]! := by omega
    have hdrop_eq := listToOption_eq_imp (fun c hc ↦ hu₁_1 c (List.mem_of_mem_drop hc))
      (fun c hc ↦ hu₂_1 c (List.mem_of_mem_drop hc)) (congrArg Prod.snd heq)
    have hlen_eq : u₁.length = u₂.length := by
      have hdl := congrArg List.length hdrop_eq; simp only [List.length_drop] at hdl; omega
    refine Subtype.ext (Subtype.ext (List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ ?_))
    dsimp only at hi₁ hi₂; rcases lt_trichotomy i r₀ with hi | rfl | hi
    · rw [← getElem!_pos u₁ i hi₁, ← getElem!_pos u₂ i hi₂, hpre₁ i hi, hpre₂ i hi]
    · rw [← getElem!_pos u₁ i hi₁, ← getElem!_pos u₂ i hi₂, hu_r_eq]
    · have hd1 : (u₁.drop (r₀ + 1))[i - (r₀ + 1)]'(by simp; omega) = u₁[i] := by
        rw [List.getElem_drop]; congr 1; omega
      have hd2 : (u₂.drop (r₀ + 1))[i - (r₀ + 1)]'(by simp; omega) = u₂[i] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hd1, ← hd2]; simp [hdrop_eq]
  have hsum_eq_u : ∀ u : {u : PosList // P u}, u.1.1.sum =
      prefixSumSeq k (r₀ + 1) + ((ι u).1 + Option.elim (ι u).2 0 (fun v ↦ v.1.sum)) := by
    intro ⟨⟨u, hu_ne, hu_1⟩, hP⟩; obtain ⟨hpre_u, hlen_u, hr_u⟩ := hu_prop ⟨u, hu_ne, hu_1⟩ hP
    dsimp only at hpre_u hlen_u hr_u
    have hsum_take : (u.take (r₀ + 1)).sum = prefixSumSeq k r₀ + u[r₀]! := by
      have h1 : (u.take (r₀ + 1)) = List.ofFn fun i : Fin (r₀ + 1) ↦ u[i.1]! := by
        refine List.ext_getElem (by simp [List.length_take_of_le hlen_u]) fun i _ hi₂ ↦ ?_
        have hi_lt : i < r₀ + 1 := by simpa using hi₂
        rw [List.getElem_ofFn, List.getElem_take]; exact (getElem!_pos u i (by omega)).symm
      rw [h1, List.sum_ofFn, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Fin.sum_univ_eq_sum_range, prefixSumSeq_apply]; exact congrArg (· + u[r₀]!)
        (Finset.sum_congr rfl fun i hi ↦ hpre_u i (Finset.mem_range.mp hi))
    have hopt : Option.elim (ι ⟨⟨u, hu_ne, hu_1⟩, hP⟩).2 0 (fun v ↦ v.1.sum) =
        (u.drop (r₀ + 1)).sum := listToOption_sum fun c hc ↦ hu_1 c (List.mem_of_mem_drop hc)
    rw [show u.sum = (u.take (r₀ + 1)).sum + (u.drop (r₀ + 1)).sum from by
        conv_lhs => rw [← List.take_append_drop (r₀ + 1) u, List.sum_append],
      hsum_take, hopt, prefixSumSeq_succ]; change _ = _ + ((u[r₀]! - k r₀) + _); omega
  have hprod_sum := prod_nat_option_dyadic_summable_and_tsum hq0 hq1
  have hsupp : Function.support (fun u : PosList ↦
      if P u then jumpWeight n (tau (dyadicFinRep u.1)) else 0) ⊆ {u | P u} := fun u hu ↦ by
    by_contra hnot; exact hu (ite_eq_right hnot)
  have hsub_type : (∑' u : PosList, if P u then jumpWeight n (tau (dyadicFinRep u.1)) else 0) =
      ∑' u : {u : PosList // P u}, jumpWeight n (tau (dyadicFinRep u.1.1)) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]; exact tsum_congr fun u ↦ ite_eq_left u.2
  rw [jumpFn_sub_eq_tsum_list n htau_lt.le, hsub_type]
  have hterm_le : ∀ u : {u : PosList // P u}, jumpWeight n (tau (dyadicFinRep u.1.1)) ≤
      (C * q ^ prefixSumSeq k (r₀ + 1)) *
        q ^ ((ι u).1 + Option.elim (ι u).2 0 (fun v ↦ v.1.sum)) := fun u ↦ by
    calc jumpWeight n (tau (dyadicFinRep u.1.1))
        ≤ C / ((n : ℝ) + 2) ^ (prefixSumSeq k (r₀ + 1) +
            ((ι u).1 + Option.elim (ι u).2 0 (fun v ↦ v.1.sum))) := by
          simpa [C, hsum_eq_u u] using (jumpWeight_bounds hn u.1.2.1 u.1.2.2).2
      _ = (C * q ^ prefixSumSeq k (r₀ + 1)) *
            q ^ ((ι u).1 + Option.elim (ι u).2 0 (fun v ↦ v.1.sum)) := by
          simp only [q, div_eq_mul_inv, inv_pow, pow_add]; ring
  have hsum_P : Summable (fun u : {u : PosList // P u} ↦
      jumpWeight n (tau (dyadicFinRep u.1.1))) :=
    (tauDyadicEquiv.summable_iff.mpr ((summable_jumpWeight n).subtype _)).subtype P
  have hle1 : (∑' u : {u : PosList // P u}, jumpWeight n (tau (dyadicFinRep u.1.1))) ≤
      (C * q ^ prefixSumSeq k (r₀ + 1)) * (1 / (1 - 2 * q)) := by
    rw [← hprod_sum.2]; calc _ ≤ ∑' u : {u : PosList // P u}, (C * q ^ prefixSumSeq k (r₀ + 1)) *
              q ^ ((ι u).1 + Option.elim (ι u).2 0 (fun v ↦ v.1.sum)) :=
          hsum_P.tsum_le_tsum hterm_le ((hprod_sum.1.comp_injective hι_inj).mul_left _)
      _ = (C * q ^ prefixSumSeq k (r₀ + 1)) * ∑' u : {u : PosList // P u},
            q ^ ((ι u).1 + Option.elim (ι u).2 0 (fun v ↦ v.1.sum)) := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_inj hprod_sum.1 (fun _ ↦ by positivity) hι_inj) (by positivity)
  have hconst : (C * q ^ prefixSumSeq k (r₀ + 1)) * (1 / (1 - 2 * q)) =
      (2 * ((n : ℝ) + 2) * Real.exp (((n : ℝ) + 2) * (n : ℝ))) *
        ((n : ℝ) + 2)⁻¹ ^ prefixSumSeq k (r₀ + 1) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [C, q]; field_simp [hn0, hn2]; ring
  have h64 : 2 * ((n : ℝ) + 2) ≤ 6 * (n : ℝ) + 4 := by
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  exact hle1.trans (hconst.le.trans (by gcongr))

/-- The canonical map $j_n : C_{\frac{1}{n+2}} \setminus C_{\frac{1}{n+2}}^b \to \mathrm{Im}(H_n)$
given by $x \mapsto H_n(\tau(\mathrm{cantorSeriesInv}\,(n+2)\,x))$ (Lemma 4.4). -/
noncomputable def cantorToJumpFn (n : ℕ) (x : ℝ) : ℝ := jumpFn n (tau (cantorSeriesInv (n + 2) x))

/-- Definitional formula for `cantorToJumpFn`. -/
theorem cantorToJumpFn_def (n : ℕ) (x : ℝ) :
    cantorToJumpFn n x = jumpFn n (tau (cantorSeriesInv (n + 2) x)) := rfl

/-- Pointwise evaluation formula for `cantorToJumpFn`. -/
theorem cantorToJumpFn_apply (n : ℕ) (x : ℝ) :
    cantorToJumpFn n x = jumpFn n (tau (cantorSeriesInv (n + 2) x)) := rfl

/-- **Lemma 4.4** (bi-Lipschitz equivalence): for $n \ge 1$, `cantorToJumpFn n` is
bi-Lipschitz on $C_{\frac{1}{n+2}} \setminus C_{\frac{1}{n+2}}^b$. -/
theorem biLipschitzOnWith_cantorToJumpFn {n : ℕ} (hn : 1 ≤ n) :
    BiLipschitzOnWith (Real.toNNReal (((n : ℝ) + 2) / ((n : ℝ) / ((n : ℝ) + 1))))
      (Real.toNNReal (((6 * (n : ℝ) + 4) * Real.exp (((n : ℝ) + 2) * (n : ℝ))) / (n : ℝ)))
      (cantorToJumpFn n) (cantorSetGen (n + 2) \ cantorSetGenFinite (n + 2)) := by
  have hm : 3 ≤ n + 2 := by omega
  have hbi := biLipschitzOnWith_of_cantorSeriesEval_bounds hm
    (by positivity : 0 < (n : ℝ) / ((n : ℝ) + 1))
    (by positivity : 0 < (6 * (n : ℝ) + 4) * Real.exp (((n : ℝ) + 2) * (n : ℝ)))
    fun k hk l hl r₀ hpre hlt ↦ by
      simpa [Nat.cast_add, Nat.cast_ofNat] using jumpFn_tau_sub_bounds hn hk hl hpre hlt
  rw [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring,
    show (n : ℝ) + 2 - 2 = (n : ℝ) by ring] at hbi; exact hbi

/-- **Lemma 4.4** (bijection onto $\mathrm{Im}(H_n)$): for $n \ge 1$,
`cantorToJumpFn n` maps $C_{\frac{1}{n+2}} \setminus C_{\frac{1}{n+2}}^b$ bijectively onto
$H_n((0, 1])$. -/
theorem bijOn_cantorToJumpFn {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (cantorToJumpFn n) (cantorSetGen (n + 2) \ cantorSetGenFinite (n + 2))
      (jumpFn n '' Set.Ioc (0 : ℝ) 1) := by
  have hm : 3 ≤ n + 2 := by omega
  rw [cantorSetGen_sdiff_finite_eq hm]; refine ⟨fun x hx ↦ ?_, ?_, fun y hy ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hx; exact ⟨tau k, tau_bijOn.mapsTo hk,
      by rw [cantorToJumpFn_def, cantorSeriesInv_cantorSeriesEval hm hk]⟩
  · have hinj := (biLipschitzOnWith_cantorToJumpFn hn).injOn
    rwa [cantorSetGen_sdiff_finite_eq hm] at hinj
  · obtain ⟨x, hx, rfl⟩ := hy; have hk := tauInv_mem_infIndexSet x
    exact ⟨cantorSeriesEval (n + 2) (tauInv x), ⟨tauInv x, hk, rfl⟩, by
      rw [cantorToJumpFn_def, cantorSeriesInv_cantorSeriesEval hm hk, tau_tauInv hx]⟩

/-- **Lemma 4.4** (Hausdorff dimension): for $n \ge 1$,
$\dim_{\mathrm{H}} \mathrm{Im}\,(H_n) = \frac{\log 2}{\log(n+2)}$. -/
theorem dimH_image_jumpFn {n : ℕ} (hn : 1 ≤ n) :
    dimH (jumpFn n '' Set.Ioc (0 : ℝ) 1) =
      ENNReal.ofReal (Real.log 2 / Real.log ((n : ℝ) + 2)) := by
  rw [dimH_eq_of_biLipschitzOnWith_bijOn (biLipschitzOnWith_cantorToJumpFn hn)
    (bijOn_cantorToJumpFn hn), dimH_cantorSetGen_sdiff_finite (by omega)]; push_cast; rfl

end JumpFunction

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
