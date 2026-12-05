/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Rational deformations of the
   set of multiple zeta-star values", arXiv:2309.10259v1, https://arxiv.org/abs/2309.10259v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10259.CantorSetProperties
public import Papers.arxiv_2309_10259.LimitingIntegrals

/-!
# Order Structure, Cantor Bi-Lipschitz Embedding, and MZV-Star Limit Identity

Formalizes the MZV-star limit identification, image bounds, order-theoretic structure, Cantor
bi-Lipschitz embedding, and Hausdorff dimension results from `arXiv:2309.10259`:

1. **MZV-star limit set**: $\lim_{n \to \infty} \eta_n(\mathrm{dyadicFinRep}(a :: ks)) =
   \zeta^\star(a :: ks)$ and $\{ \lim_{n \to \infty} \eta_n(k) \mid k \in \widehat{\mathcal{T}}^R
   \cap \mathcal{T} \} = \mathcal{Z}^\star$.
2. **Image bounds & constant-$1$ evaluation**: $\eta_n(\widehat{\mathcal{T}}) \subseteq
   (1, e_n(1)]$, $\eta_n(\widehat{\mathcal{T}}^R) \subseteq (1, e_n(1))$, and
   $\eta_n(1, 1, \dots) = \exp(\sum_{j=1}^n 1/j)$.
3. **Gap bounds & order isomorphism on $\widehat{\mathcal{T}}_2$**: strict two-sided
   $2^{-(k_1+\cdots+k_{r_0})}$ gap bounds, `RevLexGt k l ↔ eta n l < eta n k`, and injectivity of
   $\eta_n$ on $\widehat{\mathcal{T}}_2$ for $n \ge 1$.
4. **Order incompatibility & non-vacuity**: constructive counterexamples on $\widehat{\mathcal{T}}$
   for every $n \ge 1$, plus concrete non-vacuity witnesses (`constTwoSeq`, `constThreeSeq`) in
   $\widehat{\mathcal{T}}_2$.
5. **Bi-Lipschitz embedding & Hausdorff dimension**: `cantorE2ToEta n` maps $E_2$ bi-Lipschitz
   bijectively onto $\eta_n(\widehat{\mathcal{T}}_2)$, giving
   $\dim_{\mathrm{H}} \eta_n(\widehat{\mathcal{T}}_2) = \log((1 + \sqrt{5})/2) / \log 2$.

## Main declarations

- **MZV-star limit set**:
  - `MultipleZeta.RationalDeformation.multipleZetaStarSet`
  - `MultipleZeta.RationalDeformation.multipleZetaStarSet_def`
  - `MultipleZeta.RationalDeformation.mem_multipleZetaStarSet_iff`
  - `MultipleZeta.RationalDeformation.rationalDeform_le_eta_dyadicFinRep`
  - `MultipleZeta.RationalDeformation.eta_dyadicFinRep_le_multipleZetaStar`
  - `MultipleZeta.RationalDeformation.tendsto_eta_dyadicFinRep_multipleZetaStar`
  - `MultipleZeta.RationalDeformation.tendsto_eta_set_eq_multipleZetaStarSet`
  - `MultipleZeta.RationalDeformation.limUnder_eta_image_dyadic_inter_admissible_eq`
- **Image bounds & constant-$1$ evaluation (Theorem 1.1(i) partial, Remark 3.6)**:
  - `MultipleZeta.RationalDeformation.mapsTo_eta_Ioi_one`
  - `MultipleZeta.RationalDeformation.eta_image_infIndexSet_subset_Ioc`
  - `MultipleZeta.RationalDeformation.eta_image_dyadicIndexSet_subset_Ioo`
  - `MultipleZeta.RationalDeformation.eta_constOneSeq_eq_exp_sum`
- **Gap bounds & order structure on $\widehat{\mathcal{T}}_2$ (Theorem 1.1(ii))**:
  - `MultipleZeta.RationalDeformation.eta_sub_eta_bounds_ge_two`
  - `MultipleZeta.RationalDeformation.eta_lt_eta_of_revLexGt_ge_two`
  - `MultipleZeta.RationalDeformation.eta_lt_eta_iff_revLexGt_ge_two`
  - `MultipleZeta.RationalDeformation.eta_injOn_infIndexSetGe_two`
- **Order-reversal counterexample & non-vacuity witnesses**:
  - `MultipleZeta.RationalDeformation.exists_revLexGt_and_eta_lt`
  - `MultipleZeta.RationalDeformation.constThreeSeq`
  - `MultipleZeta.RationalDeformation.constThreeSeq_def`
  - `MultipleZeta.RationalDeformation.constThreeSeq_apply`
  - `MultipleZeta.RationalDeformation.constThreeSeq_mem_infIndexSetGe_two`
  - `MultipleZeta.RationalDeformation.constTwoSeq_revLexGt_constThreeSeq_and_eta_lt`
- **Bi-Lipschitz embedding & Hausdorff dimension (Theorem 1.1(iii))**:
  - `MultipleZeta.RationalDeformation.cantorE2ToEta`
  - `MultipleZeta.RationalDeformation.cantorE2ToEta_def`
  - `MultipleZeta.RationalDeformation.cantorE2ToEta_apply`
  - `MultipleZeta.RationalDeformation.cantorE2ToEta_tau`
  - `MultipleZeta.RationalDeformation.cantorE2ToEta_zero`
  - `MultipleZeta.RationalDeformation.strictMonoOn_cantorE2ToEta`
  - `MultipleZeta.RationalDeformation.biLipschitzOnWith_cantorE2ToEta`
  - `MultipleZeta.RationalDeformation.cantorE2ToEta_bijOn`
  - `MultipleZeta.RationalDeformation.dimH_eta_infIndexSetGe_two`

## Source correspondence

Corresponds to `main.tex`:
- **Section 1 (`lines 81–84`, `140–153`)**: `multipleZetaStarSet`,
  `tendsto_eta_set_eq_multipleZetaStarSet`, `limUnder_eta_image_dyadic_inter_admissible_eq`,
  Theorem 1.1(i)–(iii).
- **Section 3 (`lines 410–561`)**: `mapsTo_eta_Ioi_one`, `eta_image_infIndexSet_subset_Ioc`,
  `eta_image_dyadicIndexSet_subset_Ioo`, `eta_constOneSeq_eq_exp_sum`,
  `eta_sub_eta_bounds_ge_two`, `eta_lt_eta_iff_revLexGt_ge_two`, `cantorE2ToEta`,
  `biLipschitzOnWith_cantorE2ToEta`, `dimH_eta_infIndexSetGe_two`, and Remark 3.6.
-/

@[expose] public section

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

open Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Private Sequence, Continuity, and Integral Helpers -/

private lemma prefixSumSeq_eq_sum_ofFn (k : ℕ → ℕ) (r : ℕ) :
    (List.ofFn fun i : Fin r ↦ k i).sum = prefixSumSeq k r := by
  rw [List.sum_ofFn, Fin.sum_univ_eq_sum_range, prefixSumSeq_apply]

private lemma tailConstSeq_append_singleton_lt {u : List ℕ} {a c i : ℕ} (hi : i < u.length) :
    tailConstSeq (u ++ [a]) c i = u[i] := by
  rw [tailConstSeq_of_lt (Nat.lt_trans hi (by simp)), List.getElem_append_left hi]

private lemma tailConstSeq_append_singleton_self (u : List ℕ) (a c : ℕ) :
    tailConstSeq (u ++ [a]) c u.length = a := by
  rw [tailConstSeq_of_lt (by simp), List.getElem_append_right le_rfl]
  simp

private lemma tailConstSeq_append_singleton_ge {u : List ℕ} {a c i : ℕ} (hi : u.length + 1 ≤ i) :
    tailConstSeq (u ++ [a]) c i = c :=
  tailConstSeq_of_le (by simpa using hi)

private lemma continuous_eFn (n : ℕ) : Continuous (eFn n) := by
  have h : eFn n = fun u ↦ Real.exp (∑ j ∈ Finset.Icc 1 n, u ^ j / (j : ℝ)) :=
    funext (eFn_def n)
  rw [h]
  fun_prop

private lemma continuous_deltaFn (n : ℕ) : Continuous (deltaFn n) := by
  have h : deltaFn n = fun u ↦ eFn n u - (1 + ∑ j ∈ Finset.Icc 1 n, u ^ j) :=
    funext (deltaFn_def n)
  rw [h]
  exact (continuous_eFn n).sub (by fun_prop)

private lemma deltaFn_nonneg_of_nonneg (n : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ deltaFn n w := by
  rw [deltaFn_def, sub_nonneg, ← (hasSum_eCoeff_mul_pow_all n w).tsum_eq]
  have hhead : 1 + ∑ j ∈ Finset.Icc 1 n, w ^ j =
      ∑ m ∈ Finset.range (n + 1), eCoeff n m * w ^ m := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n), Nat.succ_eq_add_one,
      Finset.Ico_add_one_right_eq_Icc, eCoeff_zero, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eCoeff_eq_one_of_le (Finset.mem_Icc.mp hm).2, one_mul]
  rw [hhead]
  refine (summable_eCoeff_mul_pow_all n w).sum_le_tsum (Finset.range (n + 1)) fun m _ ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases m <;> simp
  · exact mul_nonneg (eCoeff_pos hn m).le (pow_nonneg hw m)

private lemma eFn_sub_one_le_mul_eFn_one (n : ℕ) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    eFn n w - 1 ≤ eFn n 1 * w := by
  have htsum_w : eFn n w = ∑' m : ℕ, eCoeff n m * w ^ m :=
    (hasSum_eCoeff_mul_pow_all n w).tsum_eq.symm
  have htsum_1 : eFn n 1 = ∑' m : ℕ, eCoeff n m * (1 : ℝ) ^ m :=
    (hasSum_eCoeff_mul_pow_all n 1).tsum_eq.symm
  have hcoeff_nn : ∀ m : ℕ, 0 ≤ eCoeff n m := fun m ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases m <;> simp
    · exact (eCoeff_pos hn m).le
  have hsplit_w := (summable_eCoeff_mul_pow_all n w).tsum_eq_zero_add
  have hsplit_1 := (summable_eCoeff_mul_pow_all n 1).tsum_eq_zero_add
  simp only [pow_zero, eCoeff_zero, mul_one] at hsplit_w hsplit_1
  have hrew : eFn n w - 1 = w * ∑' m : ℕ, eCoeff n (m + 1) * w ^ m := by
    rw [htsum_w, hsplit_w, add_sub_cancel_left, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by rw [pow_succ']; ring
  have hsumm_w : Summable (fun m : ℕ ↦ eCoeff n (m + 1) * w ^ m) := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (hcoeff_nn _) (pow_nonneg hw.1 m))
      (fun m ↦ ?_) ((summable_nat_add_iff 1).mpr (summable_eCoeff_mul_pow_all n 1))
    simpa [one_pow] using mul_le_mul_of_nonneg_left (pow_le_one₀ hw.1 hw.2) (hcoeff_nn (m + 1))
  have hsumm_1 : Summable (fun m : ℕ ↦ eCoeff n (m + 1) * (1 : ℝ) ^ m) := by
    simpa [pow_succ] using (summable_nat_add_iff 1).mpr (summable_eCoeff_mul_pow_all n 1)
  have hle_sum : ∑' m : ℕ, eCoeff n (m + 1) * w ^ m ≤
      ∑' m : ℕ, eCoeff n (m + 1) * (1 : ℝ) ^ m :=
    hsumm_w.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
      (by simpa [one_pow] using pow_le_one₀ hw.1 hw.2) (hcoeff_nn _)) hsumm_1
  have hle_one : ∑' m : ℕ, eCoeff n (m + 1) * (1 : ℝ) ^ m ≤ eFn n 1 := by
    have hshift : ∑' m : ℕ, eCoeff n (m + 1) * (1 : ℝ) ^ m =
        ∑' m : ℕ, eCoeff n (m + 1) * (1 : ℝ) ^ (m + 1) :=
      tsum_congr fun m ↦ by simp
    rw [hshift, htsum_1, hsplit_1]
    linarith
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left (hle_sum.trans hle_one) hw.1).trans_eq (mul_comm _ _)

private lemma subProd_cast' {M N : ℕ} (h : M = N) (x : Fin N → ℝ) (m : ℕ) :
    subProd (fun i ↦ x (Fin.cast h i)) m = subProd x m := by
  subst h
  rfl

private lemma subProd_castLE' {M N : ℕ} (h : M ≤ N) (z : Fin N → ℝ) {m : ℕ} (hm : m ≤ M) :
    subProd (fun i ↦ z (Fin.castLE h i)) m = subProd z m := by
  rw [subProd_def, subProd_def]
  have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin N ↦ i.1 < M) (fun i ↦ if i.1 < m then z i else 1)).symm
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ i.1 < M),
      if i.1 < m then z i else 1) = 1 := Finset.prod_eq_one fun i hi ↦ by
    simp [show ¬ i.1 < m by have := (Finset.mem_filter.mp hi).2; omega]
  rw [hpart, h1, mul_one]
  exact Finset.prod_bij (fun i _ ↦ Fin.castLE h i)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun _ _ _ _ hi ↦ Fin.ext (by simpa [Fin.ext_iff] using hi))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma subProd_one_eq_zero {N : ℕ} (hN : 0 < N) (z : Fin N → ℝ) :
    subProd z 1 = z ⟨0, hN⟩ := by
  rw [subProd_def, Finset.prod_eq_single ⟨0, hN⟩]
  · simp
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [show ¬ i.1 < 1 by omega]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma eFn_le_one_div_one_sub (n : ℕ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    eFn n w ≤ 1 / (1 - w) := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hw1⟩)
  have hsum_eq : ∑ j ∈ Finset.Icc 1 n, w ^ j / (j : ℝ) =
      ∑ m ∈ Finset.range n, w ^ (m + 1) / ((m : ℝ) + 1) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ (fun j hj ↦ ?_)
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hj
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub]
      push_cast [Nat.cast_sub hj.1]
      ring_nf
  have hle : ∑ j ∈ Finset.Icc 1 n, w ^ j / (j : ℝ) ≤ -Real.log (1 - w) := by
    rw [hsum_eq, ← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range n) fun m _ ↦
      div_nonneg (pow_nonneg hw0 _) (by positivity)
  rw [eFn_def]
  calc Real.exp (∑ j ∈ Finset.Icc 1 n, w ^ j / (j : ℝ))
      ≤ Real.exp (-Real.log (1 - w)) := Real.exp_le_exp.mpr hle
    _ = 1 / (1 - w) := by rw [Real.exp_neg, Real.exp_log (sub_pos.mpr hw1), one_div]

private lemma integrableOn_mzvStar_integrand {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) :
    IntegrableOn (fun x : Fin (a :: ks).sum → ℝ ↦
      ∏ m : Fin (a :: ks).length, 1 / (1 - subProd x (prefixSum (a :: ks) (m.1 + 1))))
      (box (a :: ks).sum) := by
  by_contra hnot
  have h1 : 1 ≤ _root_.MultipleZeta.multipleZetaStar (a :: ks) :=
    (one_le_rationalDeform 1 (a :: ks)).trans (rationalDeform_le_multipleZetaStar ha hks 1)
  rw [multipleZetaStar_eq_integral ha hks, boxIntegral_def, integral_undef hnot] at h1
  linarith

/-! ### Section 1: Multiple Zeta-Star Value Set and Limit Identity -/

section MZVStarLimit

/-- The set $\mathcal{Z}^\star \subseteq \mathbb{R}$ of admissible multiple zeta-star values
$\zeta^\star(a, k_1, \dots, k_r)$ with $a \ge 2$ and $k_i \ge 1$. -/
def multipleZetaStarSet : Set ℝ :=
  {z : ℝ | ∃ (a : ℕ) (ks : List ℕ), 2 ≤ a ∧ (∀ c ∈ ks, 1 ≤ c) ∧
    z = _root_.MultipleZeta.multipleZetaStar (a :: ks)}

/-- Definitional formula for `MultipleZeta.RationalDeformation.multipleZetaStarSet`. -/
theorem multipleZetaStarSet_def :
    multipleZetaStarSet =
      {z : ℝ | ∃ (a : ℕ) (ks : List ℕ), 2 ≤ a ∧ (∀ c ∈ ks, 1 ≤ c) ∧
        z = _root_.MultipleZeta.multipleZetaStar (a :: ks)} := rfl

/-- Membership characterization for `MultipleZeta.RationalDeformation.multipleZetaStarSet`. -/
@[simp, grind =]
theorem mem_multipleZetaStarSet_iff {z : ℝ} :
    z ∈ multipleZetaStarSet ↔
      ∃ (a : ℕ) (ks : List ℕ), 2 ≤ a ∧ (∀ c ∈ ks, 1 ≤ c) ∧
        z = _root_.MultipleZeta.multipleZetaStar (a :: ks) := Iff.rfl

/-- Lower squeeze bound $T_n(a :: ks) \le \eta_n(\mathrm{dyadicFinRep}(a :: ks))$ for admissible
indices $a \ge 2$ and $k_i \ge 1$. -/
theorem rationalDeform_le_eta_dyadicFinRep {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) (n : ℕ) :
    rationalDeform n (a :: ks) ≤ eta n (dyadicFinRep (a :: ks)) := by
  let k : List ℕ := a :: ks
  have hk_ne : k ≠ [] := List.cons_ne_nil a ks
  have hk1 : ∀ c ∈ k, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hmem
    · omega
    · exact hks c hmem
  rw [← sub_nonneg, eta_dyadicFinRep_sub_rationalDeform n hk_ne hk1]
  refine boxIntegral_nonneg_of_nonneg fun x hx ↦ mul_nonneg ?_ ?_
  · exact rationalDeformIntegrand_nonneg_of_mem_box
      (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hx _)
  · exact deltaFn_nonneg_of_nonneg n (subProd_nonneg_of_mem_box hx k.sum)

/-- Upper squeeze bound $\eta_n(\mathrm{dyadicFinRep}(a :: ks)) \le \zeta^\star(a :: ks)$ for
admissible indices $a \ge 2$ and $k_i \ge 1$. -/
theorem eta_dyadicFinRep_le_multipleZetaStar {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) (n : ℕ) :
    eta n (dyadicFinRep (a :: ks)) ≤ _root_.MultipleZeta.multipleZetaStar (a :: ks) := by
  let k : List ℕ := a :: ks
  have hk_ne : k ≠ [] := List.cons_ne_nil a ks
  have hk1 : ∀ c ∈ k, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hmem
    · omega
    · exact hks c hmem
  have hle_sum : k.dropLast.sum ≤ k.sum := by
    have h := congrArg List.sum (List.dropLast_append_getLast hk_ne)
    rw [List.sum_append] at h
    exact h ▸ Nat.le_add_right _ _
  let Φ : (Fin k.sum → ℝ) → ℝ := fun x ↦
    rationalDeformIntegrand n k.dropLast (fun i ↦ x (Fin.castLE hle_sum i)) *
      eFn n (subProd x k.sum)
  let F : (Fin k.sum → ℝ) → ℝ := fun x ↦
    ∏ m : Fin k.length, 1 / (1 - subProd x (prefixSum k (m.1 + 1)))
  have hΦ_int : IntegrableOn Φ (box k.sum) :=
    (((continuous_rationalDeformIntegrand n k.dropLast).comp
      (continuous_pi fun i ↦ continuous_apply _)).mul
      ((continuous_eFn n).comp (continuous_subProd k.sum k.sum))).continuousOn.integrableOn_compact
      (isCompact_box _)
  have hF_int : IntegrableOn F (box k.sum) := integrableOn_mzvStar_integrand ha hks
  let openBox : Set (Fin k.sum → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hae : openBox =ᵐ[volume] box k.sum := by
    dsimp only [openBox]
    rw [box_def, Set.pi_univ_Icc]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hopen_sub : openBox ⊆ box k.sum := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
  have hae_mem : ∀ᵐ x ∂(volume.restrict (box k.sum)), x ∈ openBox := by
    rw [← Measure.restrict_congr_set hae]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have hpos_sum : 0 < k.sum := Nat.lt_of_lt_of_le (by omega) (by simp [k] : a ≤ k.sum)
  have hsub_lt : ∀ x ∈ openBox, ∀ m : Fin k.length, subProd x (prefixSum k (m.1 + 1)) < 1 := by
    intro x hx m
    have hpre1 : 1 ≤ prefixSum k (m.1 + 1) := by
      have : a ≤ prefixSum k (m.1 + 1) := by
        simp only [k, prefixSum_cons_succ]; exact Nat.le_add_right _ _
      omega
    calc subProd x (prefixSum k (m.1 + 1))
        ≤ subProd x 1 := subProd_antitone_in_idx (hopen_sub hx) hpre1
      _ = x ⟨0, hpos_sum⟩ := subProd_one_eq_zero hpos_sum x
      _ < 1 := (hx ⟨0, hpos_sum⟩ (Set.mem_univ _)).2
  have hlen : k.length = k.dropLast.length + 1 := by
    have h := congrArg List.length (List.dropLast_append_getLast hk_ne)
    rw [List.length_append, List.length_singleton] at h
    exact h.symm
  have hsplit_F : ∀ x : Fin k.sum → ℝ,
      F x = (∏ m : Fin k.dropLast.length, 1 / (1 - subProd x (prefixSum k (m.1 + 1)))) *
        (1 / (1 - subProd x k.sum)) := fun x ↦ by
    dsimp only [F]
    rw [← (finCongr hlen).symm.prod_comp, Fin.prod_univ_castSucc]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp [finCongr]
    · simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_last, ← hlen,
        prefixSum_eq_sum_of_le _ le_rfl]
  have hsplit_Φ : ∀ x : Fin k.sum → ℝ,
      Φ x = (∏ m : Fin k.dropLast.length,
          (1 + geomTailSum n (subProd x (prefixSum k (m.1 + 1))))) *
        eFn n (subProd x k.sum) := fun x ↦ by
    dsimp only [Φ]
    congr 1
    rw [rationalDeformIntegrand_def]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hk_eq : k.dropLast ++ [k.getLast hk_ne] = k := List.dropLast_append_getLast hk_ne
    have hpre_eq : prefixSum k.dropLast (m.1 + 1) = prefixSum k (m.1 + 1) := by
      rw [prefixSum_def, prefixSum_def,
        ← congrArg (fun u' : List ℕ ↦ (u'.take (m.1 + 1)).sum) hk_eq,
        List.take_append_of_le_length (by omega)]
    rw [hpre_eq, subProd_castLE' hle_sum x (hpre_eq ▸ prefixSum_le_sum k.dropLast (m.1 + 1))]
  have h_ae_le : Φ ≤ᵐ[volume.restrict (box k.sum)] F := hae_mem.mono fun x hx ↦ by
    have hbox := hopen_sub hx
    rw [hsplit_Φ, hsplit_F]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun m _ ↦ by
        linarith [geomTailSum_nonneg (n := n)
          (subProd_nonneg_of_mem_box hbox (prefixSum k (m.1 + 1)))])
      fun m _ ↦ ?_) ?_ (one_le_eFn_of_nonneg n (subProd_nonneg_of_mem_box hbox k.sum) |>.trans'
        zero_le_one) (Finset.prod_nonneg fun m _ ↦ by
        have hlt := hsub_lt x hx ⟨m.1, by rw [hlen]; omega⟩
        exact one_div_nonneg.mpr (sub_nonneg.mpr hlt.le))
    · let m' : Fin k.length := ⟨m.1, by rw [hlen]; omega⟩
      have hu0 := subProd_nonneg_of_mem_box hbox (prefixSum k (m.1 + 1))
      have hu1 : subProd x (prefixSum k (m.1 + 1)) < 1 := hsub_lt x hx m'
      rw [one_add_geomTailSum_eq, one_div, ← tsum_geometric_of_lt_one hu0 hu1]
      exact (summable_geometric_of_lt_one hu0 hu1).sum_le_tsum (Finset.range (n + 1))
        fun j _ ↦ pow_nonneg hu0 j
    · have hw0 := subProd_nonneg_of_mem_box hbox k.sum
      have hw1 : subProd x k.sum < 1 := by
        have hlast : prefixSum k k.length = k.sum := prefixSum_eq_sum_of_le _ le_rfl
        simpa only [hlast, show k.length - 1 + 1 = k.length by simp [k]] using
          hsub_lt x hx ⟨k.length - 1, by simp [k]⟩
      exact eFn_le_one_div_one_sub n hw0 hw1
  rw [eta_dyadicFinRep n hk_ne hk1, multipleZetaStar_eq_integral ha hks,
    boxIntegral_def, boxIntegral_def]
  exact integral_mono_ae hΦ_int hF_int h_ae_le

/-- For any admissible index tuple $a :: ks$ with $a \ge 2$ and $k_i \ge 1$,
$\lim_{n \to \infty} \eta_n(\mathrm{dyadicFinRep}(a :: ks)) = \zeta^\star(a :: ks)$. -/
theorem tendsto_eta_dyadicFinRep_multipleZetaStar {a : ℕ} {ks : List ℕ}
    (ha : 2 ≤ a) (hks : ∀ c ∈ ks, 1 ≤ c) :
    Tendsto (fun n ↦ eta n (dyadicFinRep (a :: ks))) atTop
      (𝓝 (_root_.MultipleZeta.multipleZetaStar (a :: ks))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_rationalDeform_eq_multipleZetaStar ha hks) tendsto_const_nhds
    (rationalDeform_le_eta_dyadicFinRep ha hks) (eta_dyadicFinRep_le_multipleZetaStar ha hks)

/-- Exact identification of the $\eta_n$-limit set over $\widehat{\mathcal{T}}^R \cap \mathcal{T}$
with the multiple zeta-star value set $\mathcal{Z}^\star$:
$$\{ z \in \mathbb{R} \mid \exists k \in \widehat{\mathcal{T}}^R \cap \mathcal{T},\;
  \lim_{n \to \infty} \eta_n(k) = z \} = \mathcal{Z}^\star.$$ -/
theorem tendsto_eta_set_eq_multipleZetaStarSet :
    {z : ℝ | ∃ k ∈ dyadicIndexSet ∩ admissibleInfIndexSet,
      Tendsto (fun n ↦ eta n k) atTop (𝓝 z)} = multipleZetaStarSet := by
  ext z
  constructor
  · rintro ⟨k, hk, hz⟩
    obtain ⟨u, hu_ne, hhead, hu1, rfl⟩ := dyadicIndexSet_inter_admissibleInfIndexSet.mp hk
    rcases u with _ | ⟨a, ks⟩
    · exact absurd rfl hu_ne
    · have ha : 2 ≤ a := by simpa using hhead
      have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc ↦ hu1 c (List.mem_cons_of_mem a hc)
      exact mem_multipleZetaStarSet_iff.mpr ⟨a, ks, ha, hks,
        tendsto_nhds_unique hz (tendsto_eta_dyadicFinRep_multipleZetaStar ha hks)⟩
  · intro hz
    obtain ⟨a, ks, ha, hks, rfl⟩ := mem_multipleZetaStarSet_iff.mp hz
    have hu1 : ∀ c ∈ a :: ks, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_cons.mp hc with rfl | hmem
      · omega
      · exact hks c hmem
    exact ⟨dyadicFinRep (a :: ks),
      dyadicIndexSet_inter_admissibleInfIndexSet.mpr
        ⟨a :: ks, List.cons_ne_nil a ks, by simpa using ha, hu1, rfl⟩,
      tendsto_eta_dyadicFinRep_multipleZetaStar ha hks⟩

/-- Image form of the MZV-star limit set identification:
$(\lambda k,\, \lim_{n \to \infty} \eta_n(k))(\widehat{\mathcal{T}}^R \cap \mathcal{T}) =
\mathcal{Z}^\star$. -/
theorem limUnder_eta_image_dyadic_inter_admissible_eq :
    (fun k ↦ limUnder atTop (fun n ↦ eta n k)) '' (dyadicIndexSet ∩ admissibleInfIndexSet) =
      multipleZetaStarSet := by
  ext z
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨u, hu_ne, hhead, hu1, rfl⟩ := dyadicIndexSet_inter_admissibleInfIndexSet.mp hk
    rcases u with _ | ⟨a, ks⟩
    · exact absurd rfl hu_ne
    · have ha : 2 ≤ a := by simpa using hhead
      have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc ↦ hu1 c (List.mem_cons_of_mem a hc)
      exact mem_multipleZetaStarSet_iff.mpr ⟨a, ks, ha, hks,
        (tendsto_eta_dyadicFinRep_multipleZetaStar ha hks).limUnder_eq⟩
  · intro hz
    obtain ⟨a, ks, ha, hks, rfl⟩ := mem_multipleZetaStarSet_iff.mp hz
    have hu1 : ∀ c ∈ a :: ks, 1 ≤ c := fun c hc ↦ by
      rcases List.mem_cons.mp hc with rfl | hmem
      · omega
      · exact hks c hmem
    exact ⟨dyadicFinRep (a :: ks),
      dyadicIndexSet_inter_admissibleInfIndexSet.mpr
        ⟨a :: ks, List.cons_ne_nil a ks, by simpa using ha, hu1, rfl⟩,
      (tendsto_eta_dyadicFinRep_multipleZetaStar ha hks).limUnder_eq⟩

end MZVStarLimit

/-! ### Section 2: Image Bounds and Constant-$1$ Evaluation (Theorem 1.1(i) Partial) -/

section ImageBounds

/-- For $n \ge 1$, $\eta_n$ maps $\widehat{\mathcal{T}}$ into $(1, +\infty)$
(Theorem 1.1(i)). -/
theorem mapsTo_eta_Ioi_one {n : ℕ} (hn : 1 ≤ n) :
    Set.MapsTo (eta n) infIndexSet (Set.Ioi 1) :=
  fun _ hk ↦ one_lt_eta hn hk

/-- For $n \ge 1$, $\eta_n(\widehat{\mathcal{T}}) \subseteq (1, e_n(1)]$
(Theorem 1.1(i)). -/
theorem eta_image_infIndexSet_subset_Ioc {n : ℕ} (hn : 1 ≤ n) :
    eta n '' infIndexSet ⊆ Set.Ioc 1 (eFn n 1) := by
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨one_lt_eta hn hk, ?_⟩
  rw [← eta_constOneSeq n]
  exact eta_antitone_pointwise n constOneSeq_mem_infIndexSet hk fun i ↦ hk i

/-- For $n \ge 1$, $\eta_n(\widehat{\mathcal{T}}^R) \subseteq (1, e_n(1))$
(Theorem 1.1(i) and Remark 3.6). -/
theorem eta_image_dyadicIndexSet_subset_Ioo {n : ℕ} (hn : 1 ≤ n) :
    eta n '' dyadicIndexSet ⊆ Set.Ioo 1 (eFn n 1) := by
  rintro _ ⟨k, hk, rfl⟩
  have hk1 : k ∈ infIndexSet := dyadicIndexSet_subset_infIndexSet hk
  have hne : k ≠ constOneSeq := fun hEq ↦ constOneSeq_notMem_dyadicIndexSet (hEq ▸ hk)
  exact ⟨one_lt_eta hn hk1, eta_lt_eFn_one_of_ne hn hk1 hne⟩

/-- Explicit harmonic exponential value $\eta_n(1, 1, 1, \dots) =
\exp\bigl(\sum_{j=1}^n \frac{1}{j}\bigr)$ (Theorem 1.1(i)). -/
theorem eta_constOneSeq_eq_exp_sum (n : ℕ) :
    eta n constOneSeq = Real.exp (∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ)) := by
  rw [eta_constOneSeq, eFn_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow]

end ImageBounds

/-! ### Section 3: Gap Bounds, Order Isomorphism, and Injectivity on $\widehat{\mathcal{T}}_2$ -/

section OrderOnGeTwo

/-- **Theorem 1.1(iii)** (strict two-sided gap bounds on $\widehat{\mathcal{T}}_2$):
for $n \ge 1$ and $k, l \in \widehat{\mathcal{T}}_2$ agreeing strictly before $r_0$ with
$k_{r_0} < l_{r_0}$,
$$c_1 2^{-(k_0 + \cdots + k_{r_0})} < \eta_n(k) - \eta_n(l)
  < 8 e^{2n} 2^{-(k_0 + \cdots + k_{r_0})}.$$ -/
theorem eta_sub_eta_bounds_ge_two {n : ℕ} (hn : 1 ≤ n) {k l : ℕ → ℕ}
    (hk : k ∈ infIndexSetGe 2) (hl : l ∈ infIndexSetGe 2)
    {r₀ : ℕ} (hpre : ∀ i < r₀, k i = l i) (hlt : k r₀ < l r₀) :
    bilipC1 * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) < eta n k - eta n l ∧
      eta n k - eta n l < (8 * Real.exp (2 * (n : ℝ))) * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) := by
  have hk1 : k ∈ infIndexSet := infIndexSetGe_subset_infIndexSet (by decide) hk
  have hl1 : l ∈ infIndexSet := infIndexSetGe_subset_infIndexSet (by decide) hl
  let u : List ℕ := List.ofFn fun i : Fin r₀ ↦ k i
  have hu_len : u.length = r₀ := by simp [u]
  have hu1 : ∀ c ∈ u, 1 ≤ c := fun c hc ↦ by
    simp only [u, List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    exact hk1 i.1
  have hu_sum : u.sum = prefixSumSeq k r₀ := prefixSumSeq_eq_sum_ofFn k r₀
  have hpre_succ : u.sum + k r₀ = prefixSumSeq k (r₀ + 1) := by
    rw [hu_sum, prefixSumSeq_succ]
  have hu_k : u ++ [k r₀] = List.ofFn fun i : Fin (r₀ + 1) ↦ k i := by
    dsimp only [u]
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  have hu_l : u = List.ofFn fun i : Fin r₀ ↦ l i := by
    dsimp only [u]
    congr 1
    ext i
    exact hpre i.1 i.2
  let k_succ_tail := tailConstSeq (u ++ [k r₀ + 1]) 2
  let k_tail := tailConstSeq (u ++ [k r₀]) 2
  have hk_succ_mem : k_succ_tail ∈ infIndexSet :=
    tailConstSeq_mem_infIndexSet (fun c hc ↦ by
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl <;> [exact hu1 c hc; omega]) (by decide)
  have hk_tail_mem : k_tail ∈ infIndexSet :=
    tailConstSeq_mem_infIndexSet (fun c hc ↦ by
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl <;> [exact hu1 c hc; exact hk1 r₀]) (by decide)
  have hk_succ_le_l : ∀ i, k_succ_tail i ≤ l i := fun i ↦ by
    rcases lt_trichotomy i r₀ with hi | rfl | hi
    · have hi' : i < u.length := hu_len ▸ hi
      dsimp only [k_succ_tail]
      rw [tailConstSeq_append_singleton_lt hi']
      simp [u, hpre i hi]
    · dsimp only [k_succ_tail]
      have h1 : tailConstSeq (u ++ [k i + 1]) 2 i = k i + 1 := by
        calc tailConstSeq (u ++ [k i + 1]) 2 i
            = tailConstSeq (u ++ [k i + 1]) 2 u.length := by rw [hu_len]
          _ = k i + 1 := tailConstSeq_append_singleton_self u (k i + 1) 2
      rw [h1]
      exact hlt
    · have hi' : u.length + 1 ≤ i := by rw [hu_len]; exact hi
      dsimp only [k_succ_tail]
      rw [tailConstSeq_append_singleton_ge hi']
      exact mem_infIndexSetGe_iff.mp hl i
  have hk_tail_le_k : ∀ i, k_tail i ≤ k i := fun i ↦ by
    rcases lt_trichotomy i r₀ with hi | rfl | hi
    · have hi' : i < u.length := hu_len ▸ hi
      dsimp only [k_tail]
      rw [tailConstSeq_append_singleton_lt hi']
      simp [u]
    · dsimp only [k_tail]
      have h2 : tailConstSeq (u ++ [k i]) 2 i = k i := by
        calc tailConstSeq (u ++ [k i]) 2 i
            = tailConstSeq (u ++ [k i]) 2 u.length := by rw [hu_len]
          _ = k i := tailConstSeq_append_singleton_self u (k i) 2
      rw [h2]
    · have hi' : u.length + 1 ≤ i := by rw [hu_len]; exact hi
      dsimp only [k_tail]
      rw [tailConstSeq_append_singleton_ge hi']
      exact mem_infIndexSetGe_iff.mp hk i
  have h_l_le : eta n l ≤ eta n k_succ_tail :=
    eta_antitone_pointwise n hk_succ_mem hl1 hk_succ_le_l
  have h_gap_lo := rationalDeform_sub_eta_tailConstSeq_succ_constTwo_ge hn hu1 (hk1 r₀)
  have h_k_lt : rationalDeform n (u ++ [k r₀]) < eta n k := by
    rw [hu_k]
    exact rationalDeform_prefix_lt_eta hn hk1 (r₀ + 1)
  have h_k_le : eta n k ≤ eta n k_tail :=
    eta_antitone_pointwise n hk_tail_mem hk1 hk_tail_le_k
  have h_gap_hi := eta_tailConstSeq_constTwo_sub_rationalDeform_le hn hu1
    (mem_infIndexSetGe_iff.mp hk r₀)
  have h_l_lt : rationalDeform n u < eta n l := by
    rw [hu_l]
    exact rationalDeform_prefix_lt_eta hn hl1 r₀
  rw [hpre_succ] at h_gap_lo h_gap_hi
  exact ⟨by linarith, by linarith⟩

/-- Forward order reversal on $\widehat{\mathcal{T}}_2$: for $n \ge 1$ and
$k, l \in \widehat{\mathcal{T}}_2$, $k \succ l$ implies $\eta_n(l) < \eta_n(k)$. -/
theorem eta_lt_eta_of_revLexGt_ge_two {n : ℕ} (hn : 1 ≤ n) {k l : ℕ → ℕ}
    (hk : k ∈ infIndexSetGe 2) (hl : l ∈ infIndexSetGe 2) (hkl : RevLexGt k l) :
    eta n l < eta n k := by
  obtain ⟨r₀, hpre, hlt⟩ := hkl
  have hlo := (eta_sub_eta_bounds_ge_two hn hk hl hpre hlt).1
  have hpos : 0 < bilipC1 * (2 : ℝ)⁻¹ ^ prefixSumSeq k (r₀ + 1) :=
    mul_pos bilipC1_pos (by positivity)
  linarith

/-- **Theorem 1.1(ii)**: for $n \ge 1$ and $k, l \in \widehat{\mathcal{T}}_2$,
$\eta_n(l) < \eta_n(k)$ if and only if $k \succ l$ in reverse lexicographic order. -/
theorem eta_lt_eta_iff_revLexGt_ge_two {n : ℕ} (hn : 1 ≤ n) {k l : ℕ → ℕ}
    (hk : k ∈ infIndexSetGe 2) (hl : l ∈ infIndexSetGe 2) :
    eta n l < eta n k ↔ RevLexGt k l := by
  refine ⟨fun hlt ↦ ?_, eta_lt_eta_of_revLexGt_ge_two hn hk hl⟩
  rcases revLexGt_trichotomous k l with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (eta_lt_eta_of_revLexGt_ge_two hn hl hk h)) (lt_irrefl _)

/-- For $n \ge 1$, $\eta_n$ is injective on $\widehat{\mathcal{T}}_2$. -/
theorem eta_injOn_infIndexSetGe_two {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (eta n) (infIndexSetGe 2) := by
  intro k hk l hl hEq
  rcases revLexGt_trichotomous k l with h | rfl | h
  · exact absurd (eta_lt_eta_of_revLexGt_ge_two hn hk hl h) (by rw [hEq]; exact lt_irrefl _)
  · rfl
  · exact absurd (eta_lt_eta_of_revLexGt_ge_two hn hl hk h) (by rw [hEq]; exact lt_irrefl _)

end OrderOnGeTwo

/-! ### Section 4: Order-Reversal Counterexample and Non-Vacuity Witnesses -/

section CounterexampleAndWitnesses

private lemma eta_tailConstSeq_one_pair_sub_le (n : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    eta n (tailConstSeq [1, N] 1) - rationalDeform n [1] ≤
      ((n + 1 : ℝ) ^ 2 * eFn n 1) * (2 : ℝ)⁻¹ ^ (1 + N) := by
  let C : ℝ := (n + 1 : ℝ) ^ 2 * eFn n 1
  have hk_list : ∀ c ∈ ([1, N] : List ℕ), 1 ≤ c := fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> [exact le_rfl; exact hN]
  have hsum1N : ([1, N] : List ℕ).sum = 1 + N := by simp
  have hsum1 : ([1] : List ℕ).sum = 1 := rfl
  have hcont1 : Continuous (fun z : Fin (1 + N) → ℝ ↦
      rationalDeformIntegrand n [1, N] (fun i ↦ z (Fin.cast hsum1N i)) *
        eFn n (subProd (fun i ↦ z (Fin.cast hsum1N i)) ([1, N] : List ℕ).sum)) :=
    ((continuous_rationalDeformIntegrand n [1, N]).comp
      (continuous_pi fun i ↦ continuous_apply _)).mul
      ((continuous_eFn n).comp ((continuous_subProd _ _).comp
        (continuous_pi fun i ↦ continuous_apply _)))
  have hcont2 : Continuous (fun z : Fin (1 + N) → ℝ ↦
      rationalDeformIntegrand n [1] (fun i ↦ z (Fin.castAdd N (Fin.cast hsum1 i)))) :=
    (continuous_rationalDeformIntegrand n [1]).comp
      (continuous_pi fun i ↦ continuous_apply _)
  have h_eta_eq : eta n (tailConstSeq [1, N] 1) = boxIntegral (1 + N) (fun z ↦
      rationalDeformIntegrand n [1, N] (fun i ↦ z (Fin.cast hsum1N i)) *
        eFn n (subProd (fun i ↦ z (Fin.cast hsum1N i)) ([1, N] : List ℕ).sum)) := by
    rw [eta_tailConstSeq_one n hk_list, boxIntegral_cast hsum1N]
  have h_rat_eq : rationalDeform n [1] = boxIntegral (1 + N) (fun z ↦
      rationalDeformIntegrand n [1] (fun i ↦ z (Fin.castAdd N (Fin.cast hsum1 i)))) := by
    rw [rationalDeform_def, boxIntegral_cast hsum1]
    exact (boxIntegral_castAdd ((continuous_rationalDeformIntegrand n [1]).comp
      (continuous_pi fun _ ↦ continuous_apply _)).continuousOn).symm
  have h_sub_pow : C * (2 : ℝ)⁻¹ ^ (1 + N) =
      boxIntegral (1 + N) (fun z ↦ C * subProd z (1 + N)) := by
    rw [boxIntegral_const_mul]
    have hpow := boxIntegral_subProd_pow (1 + N) (1 + N) 1
    rw [min_self, show ((1 : ℕ) + 1 : ℝ) = 2 by norm_num, one_div, ← inv_pow] at hpow
    simpa only [pow_one] using congrArg (C * ·) hpow.symm
  rw [h_eta_eq, h_rat_eq, ← boxIntegral_sub_fun
    (hcont1.continuousOn.integrableOn_compact (isCompact_box _))
    (hcont2.continuousOn.integrableOn_compact (isCompact_box _)), h_sub_pow]
  refine boxIntegral_mono_on
    ((hcont1.sub hcont2).continuousOn.integrableOn_compact (isCompact_box _))
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_box _))
    fun z hz ↦ ?_
  have hsub_cast : subProd (fun i ↦ z (Fin.cast hsum1N i)) ([1, N] : List ℕ).sum =
      subProd z (1 + N) := by
    rw [subProd_cast' hsum1N z, hsum1N]
  have hsub1 : subProd (fun i ↦ z (Fin.cast hsum1N i)) (prefixSum [1, N] 1) = subProd z 1 := by
    rw [subProd_cast' hsum1N z, prefixSum_cons_succ, prefixSum_zero]
  have hsub1' : subProd (fun i ↦ z (Fin.castAdd N (Fin.cast hsum1 i))) (prefixSum [1] 1) =
      subProd z 1 := by
    have hle : 1 ≤ 1 + N := Nat.le_add_right 1 N
    calc subProd (fun i ↦ z (Fin.castAdd N (Fin.cast hsum1 i))) (prefixSum [1] 1)
        = subProd (fun i ↦ z (Fin.castAdd N i)) 1 := by
          rw [prefixSum_cons_succ, prefixSum_zero,
            subProd_cast' hsum1 (fun i ↦ z (Fin.castAdd N i)) 1]
      _ = subProd z 1 := subProd_castLE' hle z le_rfl
  have hrdi_1N : rationalDeformIntegrand n [1, N] (fun i ↦ z (Fin.cast hsum1N i)) =
      (1 + geomTailSum n (subProd z 1)) * (1 + geomTailSum n (subProd z (1 + N))) := by
    have hlen2 : ([1, N] : List ℕ).length = 2 := by simp
    rw [rationalDeformIntegrand_def, ← (finCongr hlen2).symm.prod_comp, Fin.prod_univ_two]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.isValue, Fin.val_zero, zero_add,
      Fin.val_one, Nat.reduceAdd,
      show prefixSum [1, N] 2 = ([1, N] : List ℕ).sum by
        rw [prefixSum_eq_sum_of_le _ (by simp)],
      hsub1, hsub_cast]
  have hrdi_1 : rationalDeformIntegrand n [1] (fun i ↦ z (Fin.castAdd N (Fin.cast hsum1 i))) =
      1 + geomTailSum n (subProd z 1) := by
    have hlen1 : ([1] : List ℕ).length = 1 := by simp
    rw [rationalDeformIntegrand_def, ← (finCongr hlen1).symm.prod_comp, Fin.prod_univ_one]
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.isValue, Fin.val_zero, zero_add,
      hsub1']
  rw [hrdi_1N, hrdi_1, hsub_cast]
  have hrew_diff :
      (1 + geomTailSum n (subProd z 1)) * (1 + geomTailSum n (subProd z (1 + N))) *
          eFn n (subProd z (1 + N)) -
        (1 + geomTailSum n (subProd z 1)) =
      (1 + geomTailSum n (subProd z 1)) *
        ((1 + geomTailSum n (subProd z (1 + N))) * eFn n (subProd z (1 + N)) - 1) := by
    ring
  rw [hrew_diff]
  have hw_mem : subProd z (1 + N) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨subProd_nonneg_of_mem_box hz _, subProd_le_one_of_mem_box hz _⟩
  have hz1_mem : subProd z 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨subProd_nonneg_of_mem_box hz _, subProd_le_one_of_mem_box hz _⟩
  have hfront_le : 1 + geomTailSum n (subProd z 1) ≤ (n : ℝ) + 1 := by
    have hgt := geomTailSum_le_mul_of_mem_Icc n hz1_mem
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hz1_mem.2]
  have hback_le :
      (1 + geomTailSum n (subProd z (1 + N))) * eFn n (subProd z (1 + N)) - 1 ≤
        ((n : ℝ) + 1) * eFn n 1 * subProd z (1 + N) := by
    have he1 : eFn n (subProd z (1 + N)) - 1 ≤ eFn n 1 * subProd z (1 + N) :=
      eFn_sub_one_le_mul_eFn_one n hw_mem
    have he2 : eFn n (subProd z (1 + N)) ≤ eFn n 1 := by
      rw [eFn_def, eFn_def, Real.exp_le_exp]
      exact Finset.sum_le_sum fun j _ ↦
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hw_mem.1 hw_mem.2 j) (Nat.cast_nonneg j)
    have ht2 : geomTailSum n (subProd z (1 + N)) ≤ (n : ℝ) * subProd z (1 + N) :=
      geomTailSum_le_mul_of_mem_Icc n hw_mem
    have hprod_le :
        geomTailSum n (subProd z (1 + N)) * eFn n (subProd z (1 + N)) ≤
          ((n : ℝ) * subProd z (1 + N)) * eFn n 1 :=
      mul_le_mul ht2 he2 (one_le_eFn_of_nonneg n hw_mem.1 |>.trans' zero_le_one)
        (mul_nonneg (Nat.cast_nonneg n) hw_mem.1)
    linarith
  have hback_nn :
      0 ≤ (1 + geomTailSum n (subProd z (1 + N))) * eFn n (subProd z (1 + N)) - 1 := by
    have h1 : 1 ≤ 1 + geomTailSum n (subProd z (1 + N)) := by
      linarith [geomTailSum_nonneg (n := n) hw_mem.1]
    have h2 : 1 ≤ eFn n (subProd z (1 + N)) := one_le_eFn_of_nonneg n hw_mem.1
    nlinarith
  calc (1 + geomTailSum n (subProd z 1)) *
        ((1 + geomTailSum n (subProd z (1 + N))) * eFn n (subProd z (1 + N)) - 1)
      ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * eFn n 1 * subProd z (1 + N)) :=
        mul_le_mul hfront_le hback_le hback_nn (by positivity)
    _ = C * subProd z (1 + N) := by dsimp only [C]; ring

/-- Failure of reverse-lexicographic order preservation on the full infinite index set
$\widehat{\mathcal{T}}$: for every $n \ge 1$, there exist $k, l \in \widehat{\mathcal{T}}$ with
$k \succ l$ and $\eta_n(k) < \eta_n(l)$. -/
theorem exists_revLexGt_and_eta_lt {n : ℕ} (hn : 1 ≤ n) :
    ∃ k ∈ infIndexSet, ∃ l ∈ infIndexSet, RevLexGt k l ∧ eta n k < eta n l := by
  let l : ℕ → ℕ := dyadicFinRep [1]
  have hl : l ∈ infIndexSet := dyadicFinRep_mem_infIndexSet (by simp)
  have hl_pos : 0 < eta n l - rationalDeform n [1] := by
    have hsum1 : ([1] : List ℕ).sum = 1 := rfl
    have hrew_diff : eta n l - rationalDeform n [1] =
        boxIntegral 1 (fun x ↦ deltaFn n (subProd x 1)) := by
      rw [eta_dyadicFinRep_sub_rationalDeform n (by simp) (by simp), boxIntegral_cast hsum1]
      refine boxIntegral_congr_box fun x _ ↦ ?_
      have hrdi_one : rationalDeformIntegrand n ([1] : List ℕ).dropLast
          (fun i ↦ x (Fin.cast hsum1 (Fin.castLE (by simp) i))) = 1 := by
        rw [rationalDeformIntegrand_def]; simp
      rw [hrdi_one, one_mul, subProd_cast' hsum1, hsum1]
    rw [hrew_diff]
    have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ deltaFn n (subProd x 1)) (box 1) :=
      ((continuous_deltaFn n).comp (continuous_subProd 1 1)).continuousOn
    refine boxIntegral_pos_of_continuousOn_nonneg_exists_pos hcont
      (fun x hx ↦ deltaFn_nonneg_of_nonneg n (subProd_nonneg_of_mem_box hx 1))
      ⟨fun _ ↦ 1 / 2, mem_box_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    have hsub_half : subProd (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 1 = 1 / 2 :=
      subProd_one_eq_zero zero_lt_one _
    have hbd := (deltaFn_bounds hn (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).1
    have hpos_bd : 0 < (n : ℝ) * (1 / 2 : ℝ) ^ (n + 1) / (n + 1 : ℝ) := by positivity
    rw [hsub_half]; exact hpos_bd.trans hbd
  let C : ℝ := (n + 1 : ℝ) ^ 2 * eFn n 1
  have htend : Tendsto (fun N : ℕ ↦ C * (2 : ℝ)⁻¹ ^ (1 + (N + 1))) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have ht2 : Tendsto (fun N : ℕ ↦ C * ((2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ N)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = C * ((2 : ℝ)⁻¹ ^ 2 * 0) by ring]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)
    refine ht2.congr fun N ↦ ?_
    rw [show 1 + (N + 1) = 2 + N by omega, pow_add]
  obtain ⟨N₀, hN₀⟩ := (htend.eventually (Iio_mem_nhds hl_pos)).exists
  let N : ℕ := N₀ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 N₀
  let k : ℕ → ℕ := tailConstSeq [1, N] 1
  have hk_list : ∀ c ∈ ([1, N] : List ℕ), 1 ≤ c := fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> [exact le_rfl; exact hN1]
  have hk : k ∈ infIndexSet := tailConstSeq_mem_infIndexSet hk_list le_rfl
  have hrev : RevLexGt k l := by
    refine ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), ?_⟩
    have hk0 : k 0 = 1 := by dsimp only [k]; rw [tailConstSeq_of_lt (by simp)]; rfl
    have hl0 : l 0 = 2 := by
      dsimp only [l]
      have h0 : (0 : ℕ) = ([1] : List ℕ).length - 1 := rfl
      rw [h0, dyadicFinRep_last (u := [1]) (by simp)]; rfl
    omega
  have hupper := eta_tailConstSeq_one_pair_sub_le n hN1
  exact ⟨k, hk, l, hl, hrev, by linarith⟩

/-- Constant sequence $(3, 3, 3, \dots)$. -/
def constThreeSeq : ℕ → ℕ := fun _ ↦ 3

/-- Definitional formula for `MultipleZeta.RationalDeformation.constThreeSeq`. -/
theorem constThreeSeq_def : constThreeSeq = fun _ : ℕ ↦ 3 := rfl

/-- Pointwise evaluation formula for `MultipleZeta.RationalDeformation.constThreeSeq`. -/
@[simp, grind =]
theorem constThreeSeq_apply (i : ℕ) : constThreeSeq i = 3 := rfl

/-- `constThreeSeq` belongs to $\widehat{\mathcal{T}}_2$. -/
theorem constThreeSeq_mem_infIndexSetGe_two : constThreeSeq ∈ infIndexSetGe 2 :=
  fun _ ↦ by rw [constThreeSeq_apply]; decide

/-- Intended-domain non-vacuity witness on $\widehat{\mathcal{T}}_2$: `constTwoSeq` and
`constThreeSeq` are distinct non-degenerate elements of $\widehat{\mathcal{T}}_2$ satisfying
`RevLexGt constTwoSeq constThreeSeq` and `eta n constThreeSeq < eta n constTwoSeq` for $n \ge 1$. -/
theorem constTwoSeq_revLexGt_constThreeSeq_and_eta_lt {n : ℕ} (hn : 1 ≤ n) :
    constTwoSeq ∈ infIndexSetGe 2 ∧ constThreeSeq ∈ infIndexSetGe 2 ∧
      RevLexGt constTwoSeq constThreeSeq ∧ eta n constThreeSeq < eta n constTwoSeq := by
  have hrev : RevLexGt constTwoSeq constThreeSeq :=
    ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simp⟩
  exact ⟨constTwoSeq_mem_infIndexSetGe_two, constThreeSeq_mem_infIndexSetGe_two, hrev,
    eta_lt_eta_of_revLexGt_ge_two hn constTwoSeq_mem_infIndexSetGe_two
      constThreeSeq_mem_infIndexSetGe_two hrev⟩

end CounterexampleAndWitnesses

/-! ### Section 5: Bi-Lipschitz Embedding and Golden-Ratio Hausdorff Dimension -/

section CantorBiLipschitzAndDim

/-- The canonical map $i_n : x \mapsto \eta_n(\tau^{-1}(x))$ embedding the golden-ratio Cantor set
$E_2$ into $\eta_n(\widehat{\mathcal{T}}_2)$ (`Theorem \label{rat}(iii)`). -/
noncomputable def cantorE2ToEta (n : ℕ) (x : ℝ) : ℝ :=
  eta n (tauInv x)

/-- Definitional formula for `MultipleZeta.RationalDeformation.cantorE2ToEta`. -/
theorem cantorE2ToEta_def (n : ℕ) :
    cantorE2ToEta n = fun x : ℝ ↦ eta n (tauInv x) := rfl

/-- Pointwise evaluation formula for `MultipleZeta.RationalDeformation.cantorE2ToEta`. -/
@[simp, grind =]
theorem cantorE2ToEta_apply (n : ℕ) (x : ℝ) :
    cantorE2ToEta n x = eta n (tauInv x) := rfl

/-- Evaluation of `cantorE2ToEta n` on $\tau(k)$ for $k \in \widehat{\mathcal{T}}$. -/
theorem cantorE2ToEta_tau (n : ℕ) {k : ℕ → ℕ} (hk : k ∈ infIndexSet) :
    cantorE2ToEta n (tau k) = eta n k := by
  rw [cantorE2ToEta_apply, tauInv_tau hk]

/-- Evaluation of `cantorE2ToEta` at parameter $n = 0$. -/
theorem cantorE2ToEta_zero (x : ℝ) : cantorE2ToEta 0 x = 1 := by
  rw [cantorE2ToEta_apply, eta_zero]

/-- For $n \ge 1$, `cantorE2ToEta n` is strictly increasing on $E_2$. -/
theorem strictMonoOn_cantorE2ToEta {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (cantorE2ToEta n) cantorSetE2 := by
  intro x hx y hy hxy
  obtain ⟨k, hk, rfl⟩ := mem_cantorSetE2_iff.mp hx
  obtain ⟨l, hl, rfl⟩ := mem_cantorSetE2_iff.mp hy
  rw [cantorE2ToEta_tau n (infIndexSetGe_subset_infIndexSet (by decide) hk),
    cantorE2ToEta_tau n (infIndexSetGe_subset_infIndexSet (by decide) hl),
    eta_lt_eta_iff_revLexGt_ge_two hn hl hk]
  exact (tau_lt_tau_iff (infIndexSetGe_subset_infIndexSet (by decide) hl)
    (infIndexSetGe_subset_infIndexSet (by decide) hk)).mpr hxy

/-- **Theorem `\label{rat}`(iii)** (bi-Lipschitz equivalence): for $n \ge 1$, `cantorE2ToEta n` is
bi-Lipschitz on $E_2$ with explicit constants `(4/3) / bilipC1` and `24 * exp(2n)`. -/
theorem biLipschitzOnWith_cantorE2ToEta {n : ℕ} (hn : 1 ≤ n) :
    BiLipschitzOnWith (Real.toNNReal ((4 / 3 : ℝ) / bilipC1))
      (Real.toNNReal (24 * Real.exp (2 * (n : ℝ))))
      (cantorE2ToEta n) cantorSetE2 := by
  have hbi := biLipschitzOnWith_of_tau_sub_bounds_ge_two (f := eta n) bilipC1_pos
    (by positivity : 0 < 8 * Real.exp (2 * (n : ℝ)))
    fun k hk l hl r₀ hpre hlt ↦
      have hb := eta_sub_eta_bounds_ge_two hn hk hl hpre hlt
      ⟨hb.1.le, hb.2.le⟩
  have hconst : (8 * Real.exp (2 * (n : ℝ))) / (1 / 3 : ℝ) = 24 * Real.exp (2 * (n : ℝ)) := by
    ring
  have hfun : (eta n ∘ tauInv) = cantorE2ToEta n := by
    ext x
    exact (cantorE2ToEta_apply n x).symm
  rwa [hconst, hfun] at hbi

/-- **Theorem `\label{rat}`(iii)** (bijection): for $n \ge 1$, `cantorE2ToEta n` maps $E_2$
bijectively onto $\eta_n(\widehat{\mathcal{T}}_2)$. -/
theorem cantorE2ToEta_bijOn {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (cantorE2ToEta n) cantorSetE2 (eta n '' infIndexSetGe 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    rw [cantorE2ToEta_tau n (infIndexSetGe_subset_infIndexSet (by decide) hk)]
    exact ⟨k, hk, rfl⟩
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hEq
    rw [cantorE2ToEta_tau n (infIndexSetGe_subset_infIndexSet (by decide) hk),
      cantorE2ToEta_tau n (infIndexSetGe_subset_infIndexSet (by decide) hl)] at hEq
    exact congrArg tau (eta_injOn_infIndexSetGe_two hn hk hl hEq)
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨tau k, ⟨k, hk, rfl⟩,
      cantorE2ToEta_tau n (infIndexSetGe_subset_infIndexSet (by decide) hk)⟩

/-- **Theorem `\label{rat}`(iii)** (Hausdorff dimension): for $n \ge 1$,
$\dim_{\mathrm{H}} \eta_n(\widehat{\mathcal{T}}_2) = \frac{\log((1 + \sqrt{5})/2)}{\log 2}$. -/
theorem dimH_eta_infIndexSetGe_two {n : ℕ} (hn : 1 ≤ n) :
    dimH (eta n '' infIndexSetGe 2) =
      ENNReal.ofReal (Real.log ((1 + Real.sqrt 5) / 2) / Real.log 2) :=
  dimH_image_of_tau_sub_bounds_ge_two bilipC1_pos
    (by positivity : 0 < 8 * Real.exp (2 * (n : ℝ)))
    fun k hk l hl r₀ hpre hlt ↦
      have hb := eta_sub_eta_bounds_ge_two hn hk hl hpre hlt
      ⟨hb.1.le, hb.2.le⟩

end CantorBiLipschitzAndDim

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
