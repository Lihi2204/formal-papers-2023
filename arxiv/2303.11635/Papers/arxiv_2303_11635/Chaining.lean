module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Huo, Yasutaka Shimizu, "A tail estimate
   for empirical processes of multivariate Gaussian under general dependence", arXiv:2303.11635,
   https://arxiv.org/abs/2303.11635. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11635.EmpiricalProcess

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Gaussian Empirical Process Chaining Tail and Expectation Bounds

Polynomial tail and expectation size estimates via generic chaining for empirical processes of
stationary centered Gaussian sequences under general covariance dependence, proved in Lean with
standard axioms.

## Main declarations

- **Nearest-point net projections & chaining constants**: `closestInNet`, `closestInNet_mem`,
  `l2Dist_closestInNet_le`, `chainingC1`, `netLinkCount`, `chainingC2`, `card_le_netLinkCount`.
- **Chaining polynomial tail bound**: `measureReal_empiricalProcessSup_ge_le`,
  `measureReal_empiricalProcessSup_finset_ge_le`.
- **Chaining expectation size bound**: `integrable_empiricalProcessSup`,
  `empiricalProcessSize_le`, `empiricalProcessSize_finset_le`,
  `empiricalProcessSize_finset_le_of_finite_chain`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.11635v1`):
- Section 4, Theorem 4.2: `measureReal_empiricalProcessSup_ge_le` and
  `measureReal_empiricalProcessSup_finset_ge_le`.
- Section 4, Corollary 4.3: `integrable_empiricalProcessSup`, `empiricalProcessSize_le`,
  `empiricalProcessSize_finset_le`, and `empiricalProcessSize_finset_le_of_finite_chain`.

## Formalization Notes

In Theorem 4.2 and Corollary 4.3 (`arXiv:2303.11635v1`, lines 146–179), uncountable suprema
over $F \subseteq L^2(\gamma)$ require pointwise sequential separability
(`IsPointwiseMeasurable`) together with $L^2(\gamma)$ representative separation
(`f =ᵐ[γ] g → f = g`) and series summability of $C_1$ and $C_2$, and the chaining step chains
backwards through near-optimal internal covers of sizes $|\pi_k| \le N_k$ rather than assuming
the fixed nets $\pi_k$ attain every entropy number simultaneously.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_11635

/-! ### 1. Nearest-Point Selector and Chaining Constants -/

/-- Canonical nearest-point selector in a finite net `S` with respect to `l2Dist γ`
(defaults to `0` when `S` is empty). -/
def closestInNet (γ : Measure ℝ) (S : Finset (ℝ → ℝ)) (f : ℝ → ℝ) : ℝ → ℝ :=
  if hS : S.Nonempty then Classical.choose (Finset.exists_min_image S (fun g ↦ l2Dist γ f g) hS)
  else 0

lemma closestInNet_def (γ : Measure ℝ) (S : Finset (ℝ → ℝ)) (f : ℝ → ℝ) :
    closestInNet γ S f =
      if hS : S.Nonempty then
        Classical.choose (Finset.exists_min_image S (fun g ↦ l2Dist γ f g) hS)
      else 0 := by unfold closestInNet; rfl

theorem closestInNet_mem {γ : Measure ℝ} {S : Finset (ℝ → ℝ)} (hS : S.Nonempty) (f : ℝ → ℝ) :
    closestInNet γ S f ∈ S := by
  rw [closestInNet_def]; split_ifs
  exact (Classical.choose_spec (Finset.exists_min_image S (fun g ↦ l2Dist γ f g) hS)).1

theorem l2Dist_closestInNet_le {γ : Measure ℝ} {S : Finset (ℝ → ℝ)} {f g : ℝ → ℝ} (hg : g ∈ S) :
    l2Dist γ f (closestInNet γ S f) ≤ l2Dist γ f g := by
  have hS : S.Nonempty := ⟨g, hg⟩
  rw [closestInNet_def]; split_ifs
  exact (Classical.choose_spec (Finset.exists_min_image S (fun h ↦ l2Dist γ f h) hS)).2 g hg

theorem l2Dist_closestInNet_eq_inf' {γ : Measure ℝ} {S : Finset (ℝ → ℝ)} (hS : S.Nonempty)
    (f : ℝ → ℝ) :
    l2Dist γ f (closestInNet γ S f) = S.inf' hS (fun g ↦ l2Dist γ f g) :=
  le_antisymm (Finset.le_inf' hS _ fun _ hg ↦ l2Dist_closestInNet_le hg)
    (Finset.inf'_le _ (closestInNet_mem hS f))

@[simp] theorem closestInNet_singleton (γ : Measure ℝ) (g f : ℝ → ℝ) :
    closestInNet γ {g} f = g :=
  Finset.mem_singleton.mp (closestInNet_mem (Finset.singleton_nonempty g) f)

theorem closestInNet_eq_self_of_sep {γ : Measure ℝ} {F : Set (ℝ → ℝ)} {S : Finset (ℝ → ℝ)}
    (hSF : (S : Set (ℝ → ℝ)) ⊆ F) (hsep : ∀ u ∈ F, ∀ v ∈ F, l2Dist γ u v = 0 → u = v)
    {g : ℝ → ℝ} (hg : g ∈ S) : closestInNet γ S g = g :=
  (hsep g (hSF hg) _ (hSF (closestInNet_mem ⟨g, hg⟩ g))
    (le_antisymm ((l2Dist_closestInNet_le hg).trans_eq (l2Dist_self γ g))
      (l2Dist_nonneg γ _ _))).symm

/-- First chaining constant `C₁ = 2 * ∑' k, entropyNumber F (l2Dist γ) (J k) * q k`. -/
def chainingC1 (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (J : ℕ → ℕ) (q : ℕ → ℝ) : ℝ :=
  2 * ∑' k : ℕ, entropyNumber F (l2Dist γ) (J k) * q k

lemma chainingC1_def (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (J : ℕ → ℕ) (q : ℕ → ℝ) :
    chainingC1 γ F J q = 2 * ∑' k : ℕ, entropyNumber F (l2Dist γ) (J k) * q k := by
  unfold chainingC1; rfl

theorem chainingC1_nonneg (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (J : ℕ → ℕ) {q : ℕ → ℝ}
    (hq : ∀ k, 0 ≤ q k) : 0 ≤ chainingC1 γ F J q :=
  mul_nonneg zero_le_two (tsum_nonneg fun k ↦ mul_nonneg (entropyNumber_nonneg _ _ _) (hq k))

/-- Number `N_k` of distinct nearest-point link pairs `(closestInNet γ (π (k + 1)) f,
closestInNet γ (π k) f)` as `f` varies over `F`. -/
def netLinkCount (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (π : ℕ → Finset (ℝ → ℝ)) (k : ℕ) : ℕ :=
  Set.ncard ((fun f ↦ (closestInNet γ (π (k + 1)) f, closestInNet γ (π k) f)) '' F)

lemma netLinkCount_def (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (π : ℕ → Finset (ℝ → ℝ)) (k : ℕ) :
    netLinkCount γ F π k =
      Set.ncard ((fun f ↦ (closestInNet γ (π (k + 1)) f, closestInNet γ (π k) f)) '' F) := by
  unfold netLinkCount; rfl

private lemma finite_image_closestInNet_pair (γ : Measure ℝ) (F : Set (ℝ → ℝ))
    (π : ℕ → Finset (ℝ → ℝ)) (k : ℕ) :
    ((fun f ↦ (closestInNet γ (π (k + 1)) f, closestInNet γ (π k) f)) '' F).Finite := by
  classical
  refine ((insert 0 (π (k + 1)) ×ˢ insert 0 (π k)).finite_toSet).subset ?_
  rintro _ ⟨f, -, rfl⟩
  have hmem : ∀ S : Finset (ℝ → ℝ), closestInNet γ S f ∈ insert (0 : ℝ → ℝ) S := fun S ↦ by
    rw [closestInNet_def]; split_ifs with hne
    · exact Finset.mem_insert_of_mem (Classical.choose_spec (Finset.exists_min_image _ _ hne)).1
    · exact Finset.mem_insert_self 0 _
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hmem _, hmem _⟩)

/-- Product-cardinality upper bound `netLinkCount γ F π k ≤ (π (k + 1)).card * (π k).card` when
both nets are nonempty. -/
theorem netLinkCount_le_mul_card {γ : Measure ℝ} (F : Set (ℝ → ℝ)) {π : ℕ → Finset (ℝ → ℝ)}
    {k : ℕ} (h1 : (π (k + 1)).Nonempty) (h0 : (π k).Nonempty) :
    netLinkCount γ F π k ≤ (π (k + 1)).card * (π k).card := by
  classical
  rw [netLinkCount_def]
  have hsub : ((fun f ↦ (closestInNet γ (π (k + 1)) f, closestInNet γ (π k) f)) '' F) ⊆
      ((π (k + 1) ×ˢ π k : Finset _) : Set _) := by
    rintro _ ⟨f, -, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨closestInNet_mem h1 f, closestInNet_mem h0 f⟩)
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (by simp [Set.ncard_coe_finset])

/-- When `π (k + 1) ⊆ F` and `l2Dist γ` separates points of `F`, `(π (k + 1)).card` is bounded
above by `netLinkCount γ F π k`. -/
theorem card_le_netLinkCount {γ : Measure ℝ} {F : Set (ℝ → ℝ)} {π : ℕ → Finset (ℝ → ℝ)} {k : ℕ}
    (hsub : (π (k + 1) : Set (ℝ → ℝ)) ⊆ F)
    (hsep : ∀ f ∈ F, ∀ g ∈ F, l2Dist γ f g = 0 → f = g) :
    (π (k + 1)).card ≤ netLinkCount γ F π k := by
  classical
  let Φ : (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ) :=
    fun f ↦ (closestInNet γ (π (k + 1)) f, closestInNet γ (π k) f)
  have hinj : Set.InjOn Φ (π (k + 1) : Set (ℝ → ℝ)) := fun u hu v hv huv ↦ by
    have hfst := congrArg Prod.fst huv; dsimp only [Φ] at hfst
    rwa [closestInNet_eq_self_of_sep hsub hsep (Finset.mem_coe.mp hu),
      closestInNet_eq_self_of_sep hsub hsep (Finset.mem_coe.mp hv)] at hfst
  rw [netLinkCount_def, ← Finset.card_image_of_injOn hinj,
    ← Set.ncard_coe_finset ((π (k + 1)).image Φ), Finset.coe_image]
  exact Set.ncard_le_ncard (Set.image_mono hsub) (finite_image_closestInNet_pair γ F π k)

/-- Second chaining constant `C₂ = ∑' k, (netLinkCount γ F π k : ℝ) / (q k) ^ 2`. -/
def chainingC2 (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (π : ℕ → Finset (ℝ → ℝ)) (q : ℕ → ℝ) :
    ℝ :=
  ∑' k : ℕ, (netLinkCount γ F π k : ℝ) / (q k) ^ 2

lemma chainingC2_def (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (π : ℕ → Finset (ℝ → ℝ)) (q : ℕ → ℝ) :
    chainingC2 γ F π q = ∑' k : ℕ, (netLinkCount γ F π k : ℝ) / (q k) ^ 2 := by
  unfold chainingC2; rfl

theorem chainingC2_nonneg (γ : Measure ℝ) (F : Set (ℝ → ℝ)) (π : ℕ → Finset (ℝ → ℝ))
    (q : ℕ → ℝ) : 0 ≤ chainingC2 γ F π q :=
  tsum_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-! ### 2. Private Chaining and Layer-Cake Infrastructure -/

private def centeredEmp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  empiricalExpectation (fun k : Fin n ↦ X k ω) f -
    ∫ ω', empiricalExpectation (fun k : Fin n ↦ X k ω') f ∂P

@[simp] private lemma centeredEmp_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : centeredEmp P X n 0 ω = 0 := by simp [centeredEmp]

private lemma memLp_centeredEmp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {γ : Measure ℝ} {n : ℕ} (hLaw : ∀ k, HasLaw (X k) γ P)
    {f : ℝ → ℝ} (hf : MemLp f 2 γ) : MemLp (centeredEmp P X n f) 2 P :=
  ((memLp_finsetSum (Finset.univ : Finset (Fin n))
    fun (k : Fin n) _ ↦ (hLaw k.1).memLp_fun_comp hf).const_mul _).sub (memLp_const _)

private lemma measureReal_ge_le_sq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℝ} (hW : MemLp W 2 P) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (hnorm : lpNorm W 2 P ≤ M) : P.real {ω | t ≤ |W ω|} ≤ M ^ 2 / t ^ 2 := by
  have hsub : {ω | t ≤ |W ω|} ⊆ {ω | ENNReal.ofReal t ≤ ‖W ω‖ₑ} := fun ω hω ↦ by
    have hle : t ≤ ‖W ω‖ := by rwa [Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ofReal_norm (W ω))
  have hcheb := mul_meas_ge_le_pow_eLpNorm' P (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    (f := W) (ENNReal.ofReal t)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hcheb
  have hreal := ENNReal.toReal_mono (ENNReal.pow_ne_top hW.eLpNorm_ne_top) hcheb
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_pow, toReal_eLpNorm, ← measureReal_def] at hreal
  have hsq : lpNorm W 2 P ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [lpNorm_nonneg (f := W) (p := 2) (μ := P)]) hnorm
  have hmul : t ^ 2 * P.real {ω | t ≤ |W ω|} ≤ M ^ 2 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub
      (ne_top_of_lt (hW.meas_ge_lt_top'_eNorm two_ne_zero ENNReal.ofNat_ne_top
        (ENNReal.ofReal_pos.mpr ht).ne' (by simp)))) (sq_nonneg t)).trans (hreal.trans hsq)
  rwa [le_div_iff₀ (sq_pos_of_pos ht), mul_comm]

private lemma measureReal_abs_centeredEmp_sub_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P) {n : ℕ} (hn : 0 < n)
    {u v : ℝ → ℝ} (hu : MemLp u 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    (hv : MemLp v 2 (gaussianReal 0 (NNReal.mk σ hσ.le))) {α qk : ℝ} (hα : 0 < α) (hqk : 0 < qk) :
    P.real {ω | α * qk * l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) u v *
        (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) <
          |centeredEmp P X n u ω - centeredEmp P X n v ω|} ≤ 1 / (α ^ 2 * qk ^ 2) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  let B : ℝ := Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
  have hB_pos : 0 < B := div_pos (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (Nat.cast_pos.mpr hn) (le_absCorrSum_of_hasLaw hσ hLaw)))
    (Nat.cast_pos.mpr hn)
  let W : Ω → ℝ := fun ω ↦ centeredEmp P X n u ω - centeredEmp P X n v ω
  have hW : MemLp W 2 P := (memLp_centeredEmp hLaw hu).sub (memLp_centeredEmp hLaw hv)
  have hnorm : lpNorm W 2 P ≤ B * l2Dist γ u v :=
    lpNorm_centered_empiricalExpectation_sub_le hX hσ hLaw hn hu hv
  rcases eq_or_lt_of_le (l2Dist_nonneg γ u v) with hd0 | hd_pos
  · rw [← hd0, mul_zero, zero_mul]
    have hnorm0 : lpNorm W 2 P = 0 :=
      le_antisymm (hnorm.trans_eq (by rw [← hd0, mul_zero])) lpNorm_nonneg
    have htoLp0 : hW.toLp W = 0 := by rw [← norm_eq_zero, Lp.norm_toLp, toReal_eLpNorm, hnorm0]
    have hae0 : W =ᵐ[P] 0 := hW.coeFn_toLp.symm.trans (htoLp0 ▸ Lp.coeFn_zero ℝ 2 P)
    have hsub0 : {ω | 0 < |W ω|} ⊆ {ω | W ω ≠ 0} := fun ω (hω : 0 < |W ω|) hW0 ↦ by
      simp [hW0] at hω
    have hmeas0 : P {ω | 0 < |W ω|} = 0 := measure_mono_null hsub0 (ae_iff.mp hae0)
    rw [measureReal_def, hmeas0, ENNReal.toReal_zero]; positivity
  · let t : ℝ := α * qk * l2Dist γ u v * B
    have ht_pos : 0 < t := by positivity
    have hsub_lt : {ω | t < |W ω|} ⊆ {ω | t ≤ |W ω|} := fun _ (h : t < _) ↦ le_of_lt h
    refine ((measureReal_mono hsub_lt (measure_ne_top P _)).trans
      (measureReal_ge_le_sq_div hW (mul_nonneg hB_pos.le hd_pos.le) ht_pos hnorm)).trans_eq ?_
    dsimp only [t]; field_simp [hd_pos.ne', hB_pos.ne', hα.ne', hqk.ne']

private lemma measureReal_finset_chain_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
    (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P) {n : ℕ} (hn : 0 < n)
    {F : Set (ℝ → ℝ)} (hF_memLp : ∀ f ∈ F, MemLp f 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    {K : ℕ} {L : ℕ → Finset ((ℝ → ℝ) × (ℝ → ℝ))} (hL_sub : ∀ k < K, ∀ p ∈ L k, p.1 ∈ F ∧ p.2 ∈ F)
    {q : ℕ → ℝ} (hq_pos : ∀ k < K, 0 < q k)
    {S : Finset (ℝ → ℝ)} {c : ℕ → (ℝ → ℝ) → (ℝ → ℝ)} (hc0 : ∀ f ∈ S, c 0 f = 0)
    (hc_mem : ∀ k < K, ∀ f ∈ S, (c (k + 1) f, c k f) ∈ L k) {W : ℝ} (hW_pos : 0 < W)
    (hW_sum : ∀ f ∈ S,
      (∑ k ∈ Finset.range K,
        l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) (c (k + 1) f) (c k f) * q k) < W)
    {τ : ℝ} (hτ : 0 < τ) {Ev : Set Ω}
    (hEv : ∀ ω ∈ Ev, ∃ f ∈ S, τ ≤ |centeredEmp P X n (c K f) ω|) :
    P.real Ev ≤ W ^ 2 * (∑ k ∈ Finset.range K, ((L k).card : ℝ) / (q k) ^ 2) *
      (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) ^ 2 / τ ^ 2 := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  let B : ℝ := Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
  have hB_pos : 0 < B := div_pos (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (Nat.cast_pos.mpr hn) (le_absCorrSum_of_hasLaw hσ hLaw)))
    (Nat.cast_pos.mpr hn)
  let α : ℝ := τ / (W * B)
  have hα_pos : 0 < α := div_pos hτ (mul_pos hW_pos hB_pos)
  let Bad : ℕ → Set Ω := fun k ↦
    ⋃ p ∈ L k, {ω | α * q k * l2Dist γ p.1 p.2 * B <
      |centeredEmp P X n p.1 ω - centeredEmp P X n p.2 ω|}
  have hsub : Ev ⊆ ⋃ k ∈ Finset.range K, Bad k := by
    intro ω hω; obtain ⟨f, hfS, hfτ⟩ := hEv ω hω; by_contra hnot
    have htele : centeredEmp P X n (c K f) ω =
        ∑ k ∈ Finset.range K,
          (centeredEmp P X n (c (k + 1) f) ω - centeredEmp P X n (c k f) ω) := by
      rw [Finset.sum_range_sub (fun k ↦ centeredEmp P X n (c k f) ω) K,
        hc0 f hfS, centeredEmp_zero, sub_zero]
    have hlt : |centeredEmp P X n (c K f) ω| < τ := by
      calc |centeredEmp P X n (c K f) ω|
          ≤ ∑ k ∈ Finset.range K,
              |centeredEmp P X n (c (k + 1) f) ω - centeredEmp P X n (c k f) ω| := by
              rw [htele]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, α * B * (l2Dist γ (c (k + 1) f) (c k f) * q k) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hp := hc_mem k (Finset.mem_range.mp hk) f hfS
              have hle_k : |centeredEmp P X n (c (k + 1) f) ω - centeredEmp P X n (c k f) ω| ≤
                  α * q k * l2Dist γ (c (k + 1) f) (c k f) * B := by
                by_contra hgt
                exact hnot (Set.mem_iUnion₂.mpr ⟨k, hk, Set.mem_iUnion₂.mpr ⟨_, hp, not_le.mp hgt⟩⟩)
              exact hle_k.trans_eq (by ring)
        _ = α * B * ∑ k ∈ Finset.range K, l2Dist γ (c (k + 1) f) (c k f) * q k :=
            (Finset.mul_sum _ _ _).symm
        _ < α * B * W := mul_lt_mul_of_pos_left (hW_sum f hfS) (mul_pos hα_pos hB_pos)
        _ = τ := by dsimp only [α]; field_simp [hW_pos.ne', hB_pos.ne']
    exact (not_le_of_gt hlt) hfτ
  calc P.real Ev
      ≤ P.real (⋃ k ∈ Finset.range K, Bad k) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ k ∈ Finset.range K, P.real (Bad k) := measureReal_biUnion_finset_le (Finset.range K) Bad
    _ ≤ ∑ k ∈ Finset.range K, ((L k).card : ℝ) / (q k) ^ 2 / α ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkK : k < K := Finset.mem_range.mp hk
        refine (measureReal_biUnion_finset_le (L k) _).trans
          ((Finset.sum_le_sum fun p hp ↦ measureReal_abs_centeredEmp_sub_gt_le hX hσ hLaw hn
            (hF_memLp p.1 (hL_sub k hkK p hp).1) (hF_memLp p.2 (hL_sub k hkK p hp).2)
            hα_pos (hq_pos k hkK)).trans_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ = (∑ k ∈ Finset.range K, ((L k).card : ℝ) / (q k) ^ 2) / α ^ 2 := (Finset.sum_div _ _ _).symm
    _ = W ^ 2 * (∑ k ∈ Finset.range K, ((L k).card : ℝ) / (q k) ^ 2) * B ^ 2 / τ ^ 2 := by
        dsimp only [α]; field_simp [hW_pos.ne', hB_pos.ne', hτ.ne']

private def iterDown (ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)) : ℕ → ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | _, 0, h => h
  | k, d + 1, h => ψ k (iterDown ψ (k + 1) d h)

private lemma iterDown_mem {ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)} {T : ℕ → Finset (ℝ → ℝ)}
    {F : Set (ℝ → ℝ)} (hTF : ∀ m ≥ 1, (T m : Set (ℝ → ℝ)) ⊆ F)
    (hψ : ∀ m ≥ 1, ∀ h ∈ F, ψ m h ∈ T m) :
    ∀ (d k : ℕ), 1 ≤ k → ∀ x ∈ T (k + d), iterDown ψ k d x ∈ T k
  | 0, k, _, x, hx => by simpa [iterDown] using hx
  | d + 1, k, hk, x, hx => by
    have hx' : x ∈ T ((k + 1) + d) := by rwa [show (k + 1) + d = k + (d + 1) by omega]
    exact hψ k hk _ (hTF (k + 1) (by omega) (iterDown_mem hTF hψ d (k + 1) (by omega) x hx'))

private def chainPt (ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)) (K k : ℕ) (h : ℝ → ℝ) : ℝ → ℝ :=
  if k = 0 then 0 else iterDown ψ k (K - k) (ψ K h)

private lemma chainPt_zero (ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)) (K : ℕ) (h : ℝ → ℝ) :
    chainPt ψ K 0 h = 0 := rfl

private lemma chainPt_top (ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)) {K : ℕ} (hK : 1 ≤ K) (h : ℝ → ℝ) :
    chainPt ψ K K h = ψ K h := by simp [chainPt, show K ≠ 0 by omega, iterDown]

private lemma chainPt_mem {ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)} {T : ℕ → Finset (ℝ → ℝ)}
    {F : Set (ℝ → ℝ)} (hTF : ∀ m ≥ 1, (T m : Set (ℝ → ℝ)) ⊆ F)
    (hψ : ∀ m ≥ 1, ∀ h ∈ F, ψ m h ∈ T m) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {h : ℝ → ℝ} (hh : h ∈ F) : chainPt ψ K k h ∈ T k := by
  simp only [chainPt, show k ≠ 0 by omega, ↓reduceIte]
  exact iterDown_mem hTF hψ (K - k) k hk1 (ψ K h)
    ((Nat.add_sub_of_le hkK).symm ▸ hψ K (hk1.trans hkK) h hh)

private lemma chainPt_step {ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ)} {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K)
    (h : ℝ → ℝ) : chainPt ψ K k h = ψ k (chainPt ψ K (k + 1) h) := by
  simp only [chainPt, show k ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte,
    show K - k = (K - (k + 1)) + 1 by omega, iterDown]

private lemma dyadic_slack_sum_le {q : ℕ → ℝ} (hq_pos : ∀ k, 0 < q k) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hK1 : 1 ≤ K) :
    (∑ k ∈ Finset.range K,
      (if k = 0 then 2 * (ε / (8 * q 0)) * q 0
       else (ε / ((2 : ℝ) ^ (k + 2) * q k)) * q k)) ≤ 3 * ε / 4 := by
  have hhalf : (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    have heq : ∀ m : ℕ, (∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => norm_num
      | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [heq K]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hK1)]
  simp only [↓reduceIte]
  have hfirst : 2 * (ε / (8 * q 0)) * q 0 = ε / 4 := by
    field_simp [(hq_pos 0).ne']; ring
  have hrest : (∑ k ∈ (Finset.range K).erase 0,
      (if k = 0 then 2 * (ε / (8 * q 0)) * q 0
       else (ε / ((2 : ℝ) ^ (k + 2) * q k)) * q k)) ≤ ε / 2 := by
    calc _ = ∑ k ∈ (Finset.range K).erase 0, (ε / 4) * (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
            simp only [hk0, ↓reduceIte]
            have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by rw [pow_add]; ring
            rw [hpow, one_div_pow]
            field_simp [(hq_pos k).ne', (by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
      _ ≤ ∑ k ∈ Finset.range K, (ε / 4) * (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
              fun _ _ _ ↦ by positivity
      _ = (ε / 4) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (ε / 4) * 2 := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = ε / 2 := by ring
  linarith

private lemma bounded_l2Dist_of_compact_lp {γ : Measure ℝ} {F : Set (ℝ → ℝ)}
    (hF_memLp : ∀ f ∈ F, MemLp f 2 γ)
    (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ))
    (h0F : (0 : ℝ → ℝ) ∈ F) : ∃ R ≥ 0, ∀ f ∈ F, l2Dist γ f 0 ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hF_compact.isBounded.subset_closedBall (0 : Lp ℝ 2 γ)
  refine ⟨max R₀ 0, le_max_right _ _, fun f hf ↦ ?_⟩
  have hmem : (hF_memLp f hf).toLp f ∈ Metric.closedBall (0 : Lp ℝ 2 γ) R₀ :=
    hR₀ ⟨⟨f, hf⟩, Set.mem_univ _, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  rw [l2Dist_eq_norm_toLp_sub (hF_memLp f hf) (hF_memLp 0 h0F), MemLp.toLp_zero, sub_zero]
  exact hmem.trans (le_max_left _ _)

private lemma ennrealEntropyNumber_ne_top_of_bounded_zero {γ : Measure ℝ} {F : Set (ℝ → ℝ)}
    (h0F : (0 : ℝ → ℝ) ∈ F) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ f ∈ F, l2Dist γ f 0 ≤ R)
    {m : ℕ} (hm : 1 ≤ m) : ennrealEntropyNumber F (l2Dist γ) m ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    (ennrealEntropyNumber_anti F (l2Dist γ) hm).trans <|
      ennrealEntropyNumber_le_of_hasQuasiCover hR0
        ⟨{0}, le_rfl, by simpa using h0F, fun f hf ↦ ⟨0, Finset.mem_singleton_self 0, hR f hf⟩⟩

private lemma integrable_and_integral_le_two_mul_of_tail_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_mble : AEMeasurable Z P)
    {M : ℝ} (hM : 0 ≤ M) (htail : ∀ t > 0, P.real {ω | t ≤ Z ω} ≤ M ^ 2 / t ^ 2) :
    Integrable Z P ∧ ∫ ω, Z ω ∂P ≤ 2 * M := by
  have hlint_le : ∀ {u : ℝ}, 0 < u →
      ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ ENNReal.ofReal (u + M ^ 2 / u) := by
    intro u hu
    rw [lintegral_eq_lintegral_meas_le P (Eventually.of_forall hZ_nn) hZ_mble,
      ← Set.Ioc_union_Ioi_eq_Ioi hu.le,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    have h1 : ∫⁻ t in Set.Ioc 0 u, P {ω | t ≤ Z ω} ≤ ENNReal.ofReal u :=
      (lintegral_mono fun _ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_eq
        (by simp [Real.volume_Ioc])
    have hderiv : ∀ x ∈ Set.Ici u, HasDerivAt (fun t : ℝ ↦ -(M ^ 2 * t⁻¹)) (M ^ 2 / x ^ 2) x := by
      intro x hx; have hx0 : x ≠ 0 := (lt_of_lt_of_le hu hx).ne'
      exact (((hasDerivAt_inv hx0).const_mul (M ^ 2)).neg).congr_deriv (by field_simp [hx0])
    have htop : Tendsto (fun t : ℝ ↦ -(M ^ 2 * t⁻¹)) atTop (𝓝 0) := by
      have hz : Tendsto (fun t : ℝ ↦ M ^ 2 * t⁻¹) atTop (𝓝 (M ^ 2 * 0)) :=
        tendsto_const_nhds.mul tendsto_inv_atTop_zero
      rw [mul_zero] at hz; simpa using hz.neg
    have hint_tail : IntegrableOn (fun t : ℝ ↦ M ^ 2 / t ^ 2) (Set.Ioi u) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ by positivity) htop
    have hval_tail : ∫ t in Set.Ioi u, M ^ 2 / t ^ 2 = M ^ 2 / u := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ by positivity) htop,
        div_eq_mul_inv]; ring
    have h2 : ∫⁻ t in Set.Ioi u, P {ω | t ≤ Z ω} ≤ ENNReal.ofReal (M ^ 2 / u) :=
      ((setLIntegral_mono (by fun_prop) fun t (ht : u < t) ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
        exact ENNReal.ofReal_le_ofReal (htail t (hu.trans ht))).trans_eq
        (ofReal_integral_eq_lintegral_ofReal hint_tail
          (Eventually.of_forall fun _ ↦ by positivity)).symm).trans_eq (by rw [hval_tail])
    exact (add_le_add h1 h2).trans_eq (ENNReal.ofReal_add hu.le (by positivity)).symm
  have hint : Integrable Z P := by
    refine ⟨hZ_mble.aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖Z ω‖ₑ) = fun ω ↦ ENNReal.ofReal (Z ω) := by
      ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (hZ_nn ω)]
    change ∫⁻ ω, ‖Z ω‖ₑ ∂P < ⊤
    rw [heq]; exact lt_of_le_of_lt (hlint_le zero_lt_one) ENNReal.ofReal_lt_top
  have hint_le : ∀ {u : ℝ}, 0 < u → ∫ ω, Z ω ∂P ≤ u + M ^ 2 / u := fun {u} hu ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hZ_nn)
      hZ_mble.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlint_le hu)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨hint, ?_⟩
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · rw [mul_zero]
    exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun m ↦ by
      simpa only [zero_pow two_ne_zero, zero_div, add_zero] using
        hint_le (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  · simpa [sq, mul_div_cancel_right₀ M hM_pos.ne', two_mul] using hint_le hM_pos

/-! ### 3. General Chaining Tail and Expectation Bounds -/

section ChainingGeneral

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
  (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
  (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
  {n : ℕ} (hn : 0 < n) {F : Set (ℝ → ℝ)}

include hX hσ hLaw hn in
private lemma measureReal_empiricalProcessSup_finset_subset_ge_le
    (hF_memLp : ∀ f ∈ F, MemLp f 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
    (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ))
    (hF_sep_l2 : ∀ f ∈ F, ∀ g ∈ F, f =ᵐ[gaussianReal 0 (NNReal.mk σ hσ.le)] g → f = g)
    {π : ℕ → Finset (ℝ → ℝ)} (hπ0 : π 0 = {0}) (hπ_mono : ∀ k, π k ⊆ π (k + 1))
    (hπ_sub : ∀ k, (π k : Set (ℝ → ℝ)) ⊆ F)
    (hπ_lim : ∀ f ∈ F, Tendsto
      (fun k ↦ l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) f
        (closestInNet (gaussianReal 0 (NNReal.mk σ hσ.le)) (π k) f)) atTop (𝓝 0))
    {q : ℕ → ℝ} (hq_pos : ∀ k, 0 < q k) (hq_mono : Monotone q)
    (hC1_sum : Summable (fun k ↦
      entropyNumber F (l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le))) (π k).card * q k))
    (hC2_sum : Summable (fun k ↦
      (netLinkCount (gaussianReal 0 (NNReal.mk σ hσ.le)) F π k : ℝ) / (q k) ^ 2))
    {S : Finset (ℝ → ℝ)} (hSF : (S : Set (ℝ → ℝ)) ⊆ F) {μ : ℝ} (hμ : 0 < μ) :
    P.real {ω | μ ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ≤
      chainingC1 (gaussianReal 0 (NNReal.mk σ hσ.le)) F (fun k ↦ (π k).card) q ^ 2 *
        chainingC2 (gaussianReal 0 (NNReal.mk σ hσ.le)) F π q *
        (absCorrSum P X σ n / (μ ^ 2 * (n : ℝ) ^ 2)) := by
  classical
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  let C₁ : ℝ := chainingC1 γ F (fun k ↦ (π k).card) q
  let C₂ : ℝ := chainingC2 γ F π q
  let B : ℝ := Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
  have hB_pos : 0 < B := div_pos (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (Nat.cast_pos.mpr hn) (le_absCorrSum_of_hasLaw hσ hLaw)))
    (Nat.cast_pos.mpr hn)
  have hC1_nn : 0 ≤ C₁ := chainingC1_nonneg γ F _ fun k ↦ (hq_pos k).le
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have hemp : {ω | μ ≤ empiricalProcessSup P X n (∅ : Set (ℝ → ℝ)) ω} = ∅ := by
      ext ω; simp [hμ.not_ge]
    simp only [Finset.coe_empty, hemp, measureReal_empty]
    have hC2_nn := chainingC2_nonneg γ F π q
    have hcorr_nn := absCorrSum_nonneg P X σ n
    positivity
  have h0F : (0 : ℝ → ℝ) ∈ F := hπ_sub 0 (by simp [hπ0])
  have hπ_card_pos : ∀ k, 1 ≤ (π k).card := fun k ↦ by
    simpa [hπ0] using Finset.card_le_card (monotone_nat_of_le_succ hπ_mono (Nat.zero_le k))
  obtain ⟨R, hR0, hR⟩ := bounded_l2Dist_of_compact_lp hF_memLp hF_compact h0F
  have hent_ne_top : ∀ k, ennrealEntropyNumber F (l2Dist γ) (π k).card ≠ ⊤ := fun k ↦
    ennrealEntropyNumber_ne_top_of_bounded_zero h0F hR0 hR (hπ_card_pos k)
  have hsep_dist : ∀ u ∈ F, ∀ v ∈ F, l2Dist γ u v = 0 → u = v := fun u hu v hv huv ↦
    hF_sep_l2 u hu v hv (ae_eq_of_l2Dist_eq_zero (hF_memLp u hu) (hF_memLp v hv) huv)
  have hent_lim : Tendsto (fun k ↦ entropyNumber F (l2Dist γ) (π k).card) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ entropyNumber_nonneg _ _ _)
      (fun k ↦ (le_div_iff₀ (hq_pos 0)).mpr <|
        mul_le_mul_of_nonneg_left (hq_mono (Nat.zero_le k)) (entropyNumber_nonneg _ _ _)) ?_
    simpa using hC1_sum.tendsto_atTop_zero.div_const (q 0)
  have hstep_η : ∀ {η : ℝ}, 0 < η → η < 1 →
      P.real {ω | μ ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ≤
        (C₁ + η) ^ 2 * C₂ * B ^ 2 / ((1 - η) ^ 2 * μ ^ 2) := by
    intro η hη0 hη1
    let δ : ℕ → ℝ := fun k ↦ if k = 0 then η / (8 * q 0) else η / ((2 : ℝ) ^ (k + 2) * q k)
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by
      dsimp only [δ]; split_ifs
      · exact div_pos hη0 (mul_pos (by norm_num) (hq_pos 0))
      · exact div_pos hη0 (mul_pos (by positivity) (hq_pos k))
    let e : ℕ → ℝ := fun k ↦ entropyNumber F (l2Dist γ) (π k).card
    have hcov_all : ∀ k, HasQuasiCover F (l2Dist γ) (π k).card (e k + δ k) := fun k ↦ by
      refine hasQuasiCover_of_ennrealEntropyNumber_lt ?_
      rw [← ENNReal.ofReal_toReal (hent_ne_top k)]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (add_pos_of_nonneg_of_pos (entropyNumber_nonneg _ _ _) (hδ_pos k))).mpr
        (lt_add_of_pos_right _ (hδ_pos k))
    choose T hT_card hT_sub hT_cov using hcov_all
    have hT_ne : ∀ k, (T k).Nonempty := fun k ↦ let ⟨c, hc, _⟩ := hT_cov k 0 h0F; ⟨c, hc⟩
    have h0_rad : ∀ h ∈ F, l2Dist γ h 0 ≤ 2 * (e 0 + δ 0) := fun h hh ↦ by
      obtain ⟨c₀, hc₀, h0c⟩ := hT_cov 0 0 h0F
      obtain ⟨c₁, hc₁, hhc⟩ := hT_cov 0 h hh
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp
        (le_antisymm (by simpa [hπ0] using hT_card 0) (Finset.card_pos.mpr ⟨c₀, hc₀⟩))
      rw [hc, Finset.mem_singleton] at hc₀ hc₁
      have htri := l2Dist_triangle (hF_memLp h hh) (hF_memLp c (hT_sub 0 (by simp [hc])))
        (hF_memLp 0 h0F)
      rw [hc₀] at h0c; rw [hc₁] at hhc; rw [l2Dist_comm γ c 0] at htri; linarith
    let ψ : ℕ → (ℝ → ℝ) → (ℝ → ℝ) := fun k ↦ closestInNet γ (T k)
    have hψ_mem : ∀ m ≥ 1, ∀ h ∈ F, ψ m h ∈ T m := fun m _ h _ ↦ closestInNet_mem (hT_ne m) h
    have hψ_dist : ∀ m ≥ 1, ∀ h ∈ F, l2Dist γ h (ψ m h) ≤ e m + δ m := fun m _ h hh ↦
      let ⟨y, hy, hhy⟩ := hT_cov m h hh; (l2Dist_closestInNet_le hy).trans hhy
    let remTerm : ℕ → ℝ := fun K ↦
      ∑ f ∈ S, B ^ 2 * (l2Dist γ f (closestInNet γ (π K) f) + (e K + δ K)) ^ 2 / (η * μ) ^ 2
    have hK_bound : ∀ K : ℕ, 1 ≤ K →
        P.real {ω | μ ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ≤
          (C₁ + η) ^ 2 * C₂ * B ^ 2 / ((1 - η) ^ 2 * μ ^ 2) + remTerm K := by
      intro K hK1
      let L : ℕ → Finset ((ℝ → ℝ) × (ℝ → ℝ)) := fun k ↦
        if k = 0 then (T 1).image (fun u ↦ (u, (0 : ℝ → ℝ)))
        else (T (k + 1)).image (fun u ↦ (u, ψ k u))
      have hL_card : ∀ k < K, (L k).card ≤ netLinkCount γ F π k := fun k _ ↦ by
        dsimp only [L]; split_ifs with hk0
        · subst hk0; exact Finset.card_image_le.trans ((hT_card 1).trans
            (card_le_netLinkCount (hπ_sub 1) hsep_dist))
        · exact Finset.card_image_le.trans ((hT_card (k + 1)).trans
            (card_le_netLinkCount (hπ_sub (k + 1)) hsep_dist))
      have hL_sub : ∀ k < K, ∀ p ∈ L k, p.1 ∈ F ∧ p.2 ∈ F := fun k _ p hp ↦ by
        dsimp only [L] at hp; split_ifs at hp with hk0
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp; exact ⟨hT_sub 1 hu, h0F⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
          exact ⟨hT_sub (k + 1) hu, hT_sub k (closestInNet_mem (hT_ne k) u)⟩
      let gK : (ℝ → ℝ) → (ℝ → ℝ) := fun f ↦ closestInNet γ (π K) f
      have hgK_mem : ∀ f, gK f ∈ F := fun f ↦
        hπ_sub K (closestInNet_mem (Finset.card_pos.mp (hπ_card_pos K)) f)
      let c : ℕ → (ℝ → ℝ) → (ℝ → ℝ) := fun k f ↦ chainPt ψ K k (gK f)
      have hc_sum_lt : ∀ f ∈ S,
          (∑ k ∈ Finset.range K, l2Dist γ (c (k + 1) f) (c k f) * q k) < C₁ + η := by
        intro f _
        have hterm_le : ∀ k ∈ Finset.range K,
            l2Dist γ (c (k + 1) f) (c k f) * q k ≤
              2 * (e k * q k) + (if k = 0 then 2 * δ 0 * q 0 else δ k * q k) := by
          intro k hk; have hkK : k < K := Finset.mem_range.mp hk
          by_cases hk0 : k = 0
          · subst hk0
            have hd0 := h0_rad _ (hT_sub 1
              (chainPt_mem (fun m _ ↦ hT_sub m) hψ_mem le_rfl hK1 (hgK_mem f)))
            have hmul := mul_le_mul_of_nonneg_right hd0 (hq_pos 0).le
            simp only [c, chainPt_zero, ↓reduceIte]; linarith
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hu := chainPt_mem (fun m _ ↦ hT_sub m) hψ_mem (by omega) (by omega)
              (hgK_mem f) (k := k + 1) (K := K)
            have hmul := mul_le_mul_of_nonneg_right (hψ_dist k hk1 _ (hT_sub (k + 1) hu))
              (hq_pos k).le
            have he_nn : 0 ≤ e k * q k := mul_nonneg (entropyNumber_nonneg _ _ _) (hq_pos k).le
            simp only [c, chainPt_step hk1 hkK (gK f), hk0, ↓reduceIte]; linarith
        have hsum1 : (∑ k ∈ Finset.range K, 2 * (e k * q k)) ≤ C₁ := by
          dsimp only [C₁, e]; rw [← Finset.mul_sum, chainingC1_def]
          exact mul_le_mul_of_nonneg_left
            (hC1_sum.sum_le_tsum (Finset.range K) fun k _ ↦
              mul_nonneg (entropyNumber_nonneg _ _ _) (hq_pos k).le) zero_le_two
        have hsum2 : (∑ k ∈ Finset.range K,
            (if k = 0 then 2 * δ 0 * q 0 else δ k * q k)) ≤ 3 * η / 4 := by
          refine (dyadic_slack_sum_le hq_pos hη0 hK1).trans_eq' (Finset.sum_congr rfl fun k _ ↦ ?_)
          by_cases hk0 : k = 0 <;> simp [δ, hk0]
        have htot := Finset.sum_le_sum hterm_le
        rw [Finset.sum_add_distrib] at htot; linarith
      let EvChain : Set Ω := {ω | ∃ f ∈ S, (1 - η) * μ ≤ |centeredEmp P X n (c K f) ω|}
      let Rem : Set Ω := ⋃ f ∈ S,
        {ω | η * μ ≤ |centeredEmp P X n f ω - centeredEmp P X n (c K f) ω|}
      have hsub_union : {ω | μ ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ⊆
          EvChain ∪ Rem := by
        intro ω hω
        rw [Set.mem_ofPred_eq, empiricalProcessSup_coe_finset_eq_sup' P X n hSne] at hω
        by_contra hnot; rw [Set.mem_union, not_or] at hnot
        have hlt_all : ∀ f ∈ S, |centeredEmp P X n f ω| < μ := fun f hf ↦ by
          have h1 : |centeredEmp P X n (c K f) ω| < (1 - η) * μ :=
            not_le.mp fun hge ↦ hnot.1 ⟨f, hf, hge⟩
          have h2 : |centeredEmp P X n f ω - centeredEmp P X n (c K f) ω| < η * μ :=
            not_le.mp fun hge ↦ hnot.2 (Set.mem_iUnion₂.mpr ⟨f, hf, hge⟩)
          have htri := abs_add_le (centeredEmp P X n f ω - centeredEmp P X n (c K f) ω)
            (centeredEmp P X n (c K f) ω)
          rw [sub_add_cancel] at htri; linarith
        exact (not_le_of_gt ((Finset.sup'_lt_iff hSne).mpr hlt_all)) hω
      have hChain_prob : P.real EvChain ≤
          (C₁ + η) ^ 2 * C₂ * B ^ 2 / ((1 - η) ^ 2 * μ ^ 2) := by
        have hraw := measureReal_finset_chain_ge_le hX hσ hLaw hn hF_memLp hL_sub
          (fun k _ ↦ hq_pos k) (fun _ _ ↦ rfl) (fun k hk f _ ↦ by
            dsimp only [L, c]; split_ifs with hk0
            · subst hk0; rw [chainPt_zero]
              exact Finset.mem_image_of_mem _
                (chainPt_mem (fun m _ ↦ hT_sub m) hψ_mem le_rfl hK1 (hgK_mem f))
            · rw [chainPt_step (Nat.pos_of_ne_zero hk0) hk]
              exact Finset.mem_image_of_mem _
                (chainPt_mem (fun m _ ↦ hT_sub m) hψ_mem (by omega) (by omega) (hgK_mem f)))
          (add_pos_of_nonneg_of_pos hC1_nn hη0) hc_sum_lt (mul_pos (sub_pos.mpr hη1) hμ)
          (Ev := EvChain) (fun _ hω ↦ hω)
        have hsum_L_le : (∑ k ∈ Finset.range K, ((L k).card : ℝ) / (q k) ^ 2) ≤ C₂ :=
          (Finset.sum_le_sum fun k hk ↦ by
            gcongr; exact_mod_cast hL_card k (Finset.mem_range.mp hk)).trans
            (hC2_sum.sum_le_tsum (Finset.range K) fun _ _ ↦
              div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        exact hraw.trans ((div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_L_le (sq_nonneg _))
            (sq_nonneg B)) (sq_nonneg _)).trans_eq (by rw [mul_pow]))
      have hRem_prob : P.real Rem ≤ remTerm K :=
        (measureReal_biUnion_finset_le S _).trans <| Finset.sum_le_sum fun f hf ↦ by
          have hfF : f ∈ F := hSF hf
          have hcKf_eq : c K f = ψ K (gK f) := chainPt_top ψ hK1 (gK f)
          have hrKf : c K f ∈ F := hcKf_eq ▸ hT_sub K (hψ_mem K hK1 (gK f) (hgK_mem f))
          have hd_le : l2Dist γ f (c K f) ≤ l2Dist γ f (gK f) + (e K + δ K) := by
            have htri := l2Dist_triangle (hF_memLp f hfF) (hF_memLp (gK f) (hgK_mem f))
              (hF_memLp (c K f) hrKf)
            have h2 : l2Dist γ (gK f) (c K f) ≤ e K + δ K :=
              hcKf_eq ▸ hψ_dist K hK1 (gK f) (hgK_mem f)
            linarith
          have hW_mem := (memLp_centeredEmp (n := n) hLaw (hF_memLp f hfF)).sub
            (memLp_centeredEmp (n := n) hLaw (hF_memLp (c K f) hrKf))
          have hnorm_le := (lpNorm_centered_empiricalExpectation_sub_le hX hσ hLaw hn
              (hF_memLp f hfF) (hF_memLp (c K f) hrKf)).trans
              (mul_le_mul_of_nonneg_left hd_le hB_pos.le)
          have hM_nn : 0 ≤ B * (l2Dist γ f (gK f) + (e K + δ K)) :=
            mul_nonneg hB_pos.le (add_nonneg (l2Dist_nonneg _ _ _)
              (add_nonneg (entropyNumber_nonneg _ _ _) (hδ_pos K).le))
          exact (measureReal_ge_le_sq_div hW_mem hM_nn (mul_pos hη0 hμ) hnorm_le).trans_eq
            (by rw [mul_pow])
      exact ((measureReal_mono hsub_union (measure_ne_top P _)).trans
        (measureReal_union_le _ _)).trans (add_le_add hChain_prob hRem_prob)
    have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h := fun k : ℕ ↦ η / ((2 : ℝ) ^ (k + 2) * q 0))
        (tendsto_const_nhds.div_atTop (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
          (tendsto_add_atTop_nat 2)).atTop_mul_const (hq_pos 0)))
        (Eventually.of_forall fun k ↦ (hδ_pos k).le) ?_
      filter_upwards [eventually_ge_atTop 1] with k hk1
      simp only [δ, show k ≠ 0 by omega, ↓reduceIte]
      exact div_le_div_of_nonneg_left hη0.le (mul_pos (by positivity) (hq_pos 0))
        (mul_le_mul_of_nonneg_left (hq_mono (Nat.zero_le k)) (by positivity))
    have hrem_lim : Tendsto remTerm atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _f ∈ S, (0 : ℝ) by simp]
      refine tendsto_finsetSum S fun f hf ↦ ?_
      have hsum_z : Tendsto (fun K ↦ l2Dist γ f (closestInNet γ (π K) f) + (e K + δ K))
          atTop (𝓝 0) := by simpa using (hπ_lim f (hSF hf)).add (hent_lim.add hδ_lim)
      simpa using ((hsum_z.pow 2).const_mul (B ^ 2)).div_const ((η * μ) ^ 2)
    have hrhs_lim : Tendsto
        (fun K ↦ (C₁ + η) ^ 2 * C₂ * B ^ 2 / ((1 - η) ^ 2 * μ ^ 2) + remTerm (K + 1)) atTop
        (𝓝 ((C₁ + η) ^ 2 * C₂ * B ^ 2 / ((1 - η) ^ 2 * μ ^ 2) + 0)) :=
      tendsto_const_nhds.add (hrem_lim.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at hrhs_lim
    exact ge_of_tendsto' hrhs_lim fun K ↦ hK_bound (K + 1) (Nat.le_add_left 1 K)
  have hη_seq : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
      dsimp only [Function.comp_apply]; push_cast; congr 1; ring
  have hlim_final : Tendsto
      (fun m : ℕ ↦ (C₁ + 1 / ((m : ℝ) + 2)) ^ 2 * C₂ * B ^ 2 /
        ((1 - 1 / ((m : ℝ) + 2)) ^ 2 * μ ^ 2))
      atTop (𝓝 ((C₁ + 0) ^ 2 * C₂ * B ^ 2 / ((1 - 0) ^ 2 * μ ^ 2))) :=
    ((((tendsto_const_nhds.add hη_seq).pow 2).mul_const C₂).mul_const (B ^ 2)).div
      (((tendsto_const_nhds.sub hη_seq).pow 2).mul_const (μ ^ 2)) (by positivity)
  have hle_final : P.real {ω | μ ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ≤
      (C₁ + 0) ^ 2 * C₂ * B ^ 2 / ((1 - 0) ^ 2 * μ ^ 2) := by
    refine ge_of_tendsto' hlim_final fun m ↦
      hstep_η (show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity) ?_
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine hle_final.trans_eq ?_
  dsimp only [C₁, C₂, B, γ]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [add_zero, sub_zero, one_pow, one_mul, div_pow, Real.sq_sqrt (absCorrSum_nonneg P X σ n)]
  field_simp [hn_ne, hμ.ne']

variable [IsPointwiseMeasurable F] (hF_meas : ∀ f ∈ F, Measurable f)
  (hF_memLp : ∀ f ∈ F, MemLp f 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
  (hF_compact : IsCompact ((fun f : F ↦ (hF_memLp f.1 f.2).toLp f.1) '' Set.univ))
  (hF_sep_l2 : ∀ f ∈ F, ∀ g ∈ F, f =ᵐ[gaussianReal 0 (NNReal.mk σ hσ.le)] g → f = g)
  {π : ℕ → Finset (ℝ → ℝ)} (hπ0 : π 0 = {0}) (hπ_mono : ∀ k, π k ⊆ π (k + 1))
  (hπ_sub : ∀ k, (π k : Set (ℝ → ℝ)) ⊆ F)
  (hπ_lim : ∀ f ∈ F, Tendsto
    (fun k ↦ l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) f
      (closestInNet (gaussianReal 0 (NNReal.mk σ hσ.le)) (π k) f)) atTop (𝓝 0))
  {q : ℕ → ℝ} (hq_pos : ∀ k, 0 < q k) (hq_mono : Monotone q)
  (hC1_sum : Summable (fun k ↦
    entropyNumber F (l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le))) (π k).card * q k))
  (hC2_sum : Summable (fun k ↦
    (netLinkCount (gaussianReal 0 (NNReal.mk σ hσ.le)) F π k : ℝ) / (q k) ^ 2))

include hX hσ hLaw hn hF_meas hF_memLp hF_compact hF_sep_l2 hπ0 hπ_mono hπ_sub hπ_lim
  hq_pos hq_mono hC1_sum hC2_sum in
/-- **Chaining polynomial tail bound for Gaussian empirical processes**:
for a stationary centered Gaussian sequence `X` with marginal law `gaussianReal 0 (NNReal.mk σ _)`,
a pointwise measurable class `F` whose image in `Lp ℝ 2 γ` is compact and point-separated, nested
finite nets `π` converging to every `f ∈ F` in `L²(γ)` with `π 0 = {0}`, and positive monotone
weights `q` with summable chaining constants `C₁` and `C₂`, the upper tail of `empiricalProcessSup`
decays as `O(absCorrSum / (lam ^ 2 * n ^ 2))`. -/
theorem measureReal_empiricalProcessSup_ge_le {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam ≤ empiricalProcessSup P X n F ω} ≤
      chainingC1 (gaussianReal 0 (NNReal.mk σ hσ.le)) F (fun k ↦ (π k).card) q ^ 2 *
        chainingC2 (gaussianReal 0 (NNReal.mk σ hσ.le)) F π q *
        (absCorrSum P X σ n / (lam ^ 2 * (n : ℝ) ^ 2)) := by
  classical
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  have hZ_aemeas : AEMeasurable (empiricalProcessSup P X n F) P :=
    aemeasurable_empiricalProcessSup hn (fun k _ ↦ hLaw k) hF_meas hF_memLp hF_compact
  obtain ⟨D, hDF, hDcount, hFD_eq⟩ :=
    exists_countable_subset_empiricalProcessSup_eq hn (fun k _ ↦ hLaw k) hF_memLp hF_compact
  rcases D.eq_empty_or_nonempty with hD_emp | hD_ne
  · have hemp : {ω | lam ≤ empiricalProcessSup P X n F ω} = ∅ := by
      ext ω; simp [hFD_eq ω, hD_emp, hlam.not_ge]
    rw [hemp, measureReal_empty]
    have hC1_nn := chainingC1_nonneg γ F (fun k ↦ (π k).card) fun k ↦ (hq_pos k).le
    have hC2_nn := chainingC2_nonneg γ F π q
    have hcorr_nn := absCorrSum_nonneg P X σ n
    positivity
  obtain ⟨enumD, henumD⟩ := hDcount.exists_eq_range hD_ne
  let S : ℕ → Finset (ℝ → ℝ) := fun N ↦ (Finset.range (N + 1)).image enumD
  have hS_mono : Monotone S := fun N₁ N₂ hN ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hN 1))
  have hSD : ∀ N, (S N : Set (ℝ → ℝ)) ⊆ D := fun N g hg ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    rw [henumD]; exact Set.mem_range_self i
  let μ_seq : ℕ → ℝ := fun m ↦ (1 - 1 / ((m : ℝ) + 2)) * lam
  have hμ_lt_lam : ∀ m, μ_seq m < lam := fun m ↦
    mul_lt_of_lt_one_left hlam (sub_lt_self 1 (by positivity))
  have hμ_pos : ∀ m, 0 < μ_seq m := fun m ↦ by
    have h1_lt : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact mul_pos (sub_pos.mpr h1_lt) hlam
  have hμ_lim : Tendsto μ_seq atTop (𝓝 lam) := by
    have hz : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m ↦ by
        dsimp only [Function.comp_apply]; push_cast; congr 1; ring
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hz).mul_const lam
    rwa [sub_zero, one_mul] at h1
  let E : ℕ → Set Ω := fun m ↦ {ω | μ_seq m < empiricalProcessSup P X n F ω}
  have hE_null : ∀ m, NullMeasurableSet (E m) P := fun _ ↦
    nullMeasurableSet_lt aemeasurable_const hZ_aemeas
  have hE_anti : Antitone E := fun m₁ m₂ hm ω (hω : μ_seq m₂ < _) ↦ by
    refine lt_of_le_of_lt ?_ hω
    dsimp only [μ_seq]; refine mul_le_mul_of_nonneg_right ?_ hlam.le; gcongr
  have hE_inter : (⋂ m : ℕ, E m) = {ω | lam ≤ empiricalProcessSup P X n F ω} := by
    ext ω; simp only [E, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hall ↦ le_of_tendsto' hμ_lim fun m ↦ (hall m).le,
      fun hle m ↦ (hμ_lt_lam m).trans_le hle⟩
  have hE_bound : ∀ m : ℕ, P.real (E m) ≤
      chainingC1 γ F (fun k ↦ (π k).card) q ^ 2 * chainingC2 γ F π q *
        (absCorrSum P X σ n / (μ_seq m ^ 2 * (n : ℝ) ^ 2)) := by
    intro m
    let U : ℕ → Set Ω := fun N ↦ {ω | μ_seq m ≤ empiricalProcessSup P X n (S N : Set (ℝ → ℝ)) ω}
    have hU_mono : Monotone U := fun N₁ N₂ hN ω (hω : μ_seq m ≤ _) ↦ by
      refine hω.trans ?_
      rw [empiricalProcessSup_def, empiricalProcessSup_def]
      refine csSup_le_csSup (((S N₂).finite_toSet.image _).bddAbove) ?_
        (Set.image_mono (Finset.coe_subset.mpr (hS_mono hN)))
      exact ⟨_, ⟨enumD 0, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp)), rfl⟩⟩
    have hEU_sub : E m ⊆ ⋃ N : ℕ, U N := by
      intro ω (hω : μ_seq m < empiricalProcessSup P X n F ω)
      rw [hFD_eq ω, empiricalProcessSup_def] at hω
      let AD : Set ℝ := (fun f ↦ |centeredEmp P X n f ω|) '' D
      change μ_seq m < sSup AD at hω
      have hbddAD : BddAbove AD := by
        by_contra hnb; rw [Real.sSup_of_not_bddAbove hnb] at hω
        exact (not_lt_of_ge (hμ_pos m).le) hω
      obtain ⟨_, ⟨g, hgD, rfl⟩, hgt⟩ := (lt_csSup_iff hbddAD (hD_ne.image _)).mp hω
      rw [henumD] at hgD; obtain ⟨N, rfl⟩ := hgD
      refine Set.mem_iUnion.mpr ⟨N, hgt.le.trans ?_⟩
      rw [empiricalProcessSup_def]
      exact le_csSup (((S N).finite_toSet.image _).bddAbove)
        ⟨enumD N, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp)), rfl⟩
    have hU_lim : Tendsto (fun N ↦ P.real (U N)) atTop (𝓝 (P.real (⋃ N : ℕ, U N))) := by
      simp_rw [measureReal_def]
      exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
        (tendsto_measure_iUnion_atTop hU_mono)
    exact (measureReal_mono hEU_sub (measure_ne_top P _)).trans <|
      le_of_tendsto' hU_lim fun N ↦
        measureReal_empiricalProcessSup_finset_subset_ge_le hX hσ hLaw hn hF_memLp hF_compact
          hF_sep_l2 hπ0 hπ_mono hπ_sub hπ_lim hq_pos hq_mono hC1_sum hC2_sum
          ((hSD N).trans hDF) (hμ_pos m)
  have hE_lim : Tendsto (fun m ↦ P.real (E m)) atTop (𝓝 (P.real (⋂ m : ℕ, E m))) := by
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
      (tendsto_measure_iInter_atTop hE_null hE_anti ⟨0, measure_ne_top P _⟩)
  rw [← hE_inter]
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hn)
  exact le_of_tendsto_of_tendsto' hE_lim (tendsto_const_nhds.mul
    (tendsto_const_nhds.div ((hμ_lim.pow 2).mul_const ((n : ℝ) ^ 2)) (by positivity))) hE_bound

include hX hσ hLaw hn hF_meas hF_memLp hF_compact hF_sep_l2 hπ0 hπ_mono hπ_sub hπ_lim
  hq_pos hq_mono hC1_sum hC2_sum in
private lemma integrable_and_empiricalProcessSize_le_aux :
    Integrable (empiricalProcessSup P X n F) P ∧
      empiricalProcessSize P X n F ≤
        2 * chainingC1 (gaussianReal 0 (NNReal.mk σ hσ.le)) F (fun k ↦ (π k).card) q *
          Real.sqrt (chainingC2 (gaussianReal 0 (NNReal.mk σ hσ.le)) F π q) *
          (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  let M : ℝ := chainingC1 γ F (fun k ↦ (π k).card) q * Real.sqrt (chainingC2 γ F π q) *
    (Real.sqrt (absCorrSum P X σ n) / (n : ℝ))
  have hM : 0 ≤ M := mul_nonneg
    (mul_nonneg (chainingC1_nonneg γ F _ fun k ↦ (hq_pos k).le) (Real.sqrt_nonneg _))
    (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n))
  obtain ⟨hint, hle⟩ := integrable_and_integral_le_two_mul_of_tail_sq
    (empiricalProcessSup_nonneg P X n F)
    (aemeasurable_empiricalProcessSup hn (fun k _ ↦ hLaw k) hF_meas hF_memLp hF_compact)
    hM fun t ht ↦ by
      refine (measureReal_empiricalProcessSup_ge_le hX hσ hLaw hn hF_meas hF_memLp hF_compact
        hF_sep_l2 hπ0 hπ_mono hπ_sub hπ_lim hq_pos hq_mono hC1_sum hC2_sum ht).trans_eq ?_
      dsimp only [M, γ]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (chainingC2_nonneg _ F π q),
        Real.sq_sqrt (absCorrSum_nonneg P X σ n)]
      field_simp [hn_ne, ht.ne']
  exact ⟨hint, by rw [empiricalProcessSize_def]; exact hle.trans_eq (by dsimp only [M, γ]; ring)⟩

include hX hσ hLaw hn hF_meas hF_memLp hF_compact hF_sep_l2 hπ0 hπ_mono hπ_sub hπ_lim
  hq_pos hq_mono hC1_sum hC2_sum in
/-- Under the hypotheses of `measureReal_empiricalProcessSup_ge_le`, `empiricalProcessSup P X n F`
is `P`-integrable (`L¹(P)`), ensuring `empiricalProcessSize` is a genuine Bochner expectation. -/
theorem integrable_empiricalProcessSup : Integrable (empiricalProcessSup P X n F) P :=
  (integrable_and_empiricalProcessSize_le_aux hX hσ hLaw hn hF_meas hF_memLp hF_compact hF_sep_l2
    hπ0 hπ_mono hπ_sub hπ_lim hq_pos hq_mono hC1_sum hC2_sum).1

include hX hσ hLaw hn hF_meas hF_memLp hF_compact hF_sep_l2 hπ0 hπ_mono hπ_sub hπ_lim
  hq_pos hq_mono hC1_sum hC2_sum in
/-- **Chaining expectation size bound for Gaussian empirical processes**:
under the hypotheses of `measureReal_empiricalProcessSup_ge_le`, the expected empirical process
supremum `empiricalProcessSize P X n F` is bounded above by
`2 * chainingC1 * √chainingC2 * (√absCorrSum / n)`. -/
theorem empiricalProcessSize_le :
    empiricalProcessSize P X n F ≤
      2 * chainingC1 (gaussianReal 0 (NNReal.mk σ hσ.le)) F (fun k ↦ (π k).card) q *
        Real.sqrt (chainingC2 (gaussianReal 0 (NNReal.mk σ hσ.le)) F π q) *
        (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) :=
  (integrable_and_empiricalProcessSize_le_aux hX hσ hLaw hn hF_meas hF_memLp hF_compact hF_sep_l2
    hπ0 hπ_mono hπ_sub hπ_lim hq_pos hq_mono hC1_sum hC2_sum).2

end ChainingGeneral

/-! ### 4. Finite-Class and Finite-Horizon Net Specializations -/

section ChainingFinset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
  (hX : IsGaussianProcess X P) {σ : ℝ} (hσ : 0 < σ)
  (hLaw : ∀ k, HasLaw (X k) (gaussianReal 0 (NNReal.mk σ hσ.le)) P)
  {n : ℕ} (hn : 0 < n) {S : Finset (ℝ → ℝ)}
  (hS_meas : ∀ f ∈ S, Measurable f)
  (hS_memLp : ∀ f ∈ (S : Set (ℝ → ℝ)), MemLp f 2 (gaussianReal 0 (NNReal.mk σ hσ.le)))
  (hS_sep_l2 : ∀ f ∈ S, ∀ g ∈ S, f =ᵐ[gaussianReal 0 (NNReal.mk σ hσ.le)] g → f = g)

include hX hσ hLaw hn hS_meas hS_memLp hS_sep_l2 in
/-- Finite-set specialization of `measureReal_empiricalProcessSup_ge_le` for `S : Finset (ℝ → ℝ)`,
automatically discharging pointwise measurability and compactness in `Lp ℝ 2 γ`. -/
theorem measureReal_empiricalProcessSup_finset_ge_le
    {π : ℕ → Finset (ℝ → ℝ)} (hπ0 : π 0 = {0}) (hπ_mono : ∀ k, π k ⊆ π (k + 1))
    (hπ_sub : ∀ k, π k ⊆ S)
    (hπ_lim : ∀ f ∈ S, Tendsto
      (fun k ↦ l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) f
        (closestInNet (gaussianReal 0 (NNReal.mk σ hσ.le)) (π k) f)) atTop (𝓝 0))
    {q : ℕ → ℝ} (hq_pos : ∀ k, 0 < q k) (hq_mono : Monotone q)
    (hC1_sum : Summable (fun k ↦
      entropyNumber (S : Set (ℝ → ℝ))
        (l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le))) (π k).card * q k))
    (hC2_sum : Summable (fun k ↦
      (netLinkCount (gaussianReal 0 (NNReal.mk σ hσ.le))
        (S : Set (ℝ → ℝ)) π k : ℝ) / (q k) ^ 2))
    {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ≤
      chainingC1 (gaussianReal 0 (NNReal.mk σ hσ.le))
        (S : Set (ℝ → ℝ)) (fun k ↦ (π k).card) q ^ 2 *
        chainingC2 (gaussianReal 0 (NNReal.mk σ hσ.le)) (S : Set (ℝ → ℝ)) π q *
        (absCorrSum P X σ n / (lam ^ 2 * (n : ℝ) ^ 2)) := by
  have _ : Finite (S : Set (ℝ → ℝ)) := S.finite_toSet
  exact measureReal_empiricalProcessSup_ge_le hX hσ hLaw hn
    (fun f hf ↦ hS_meas f (Finset.mem_coe.mp hf)) hS_memLp (Set.toFinite _).isCompact
    (fun f hf g hg ↦ hS_sep_l2 f (Finset.mem_coe.mp hf) g (Finset.mem_coe.mp hg))
    hπ0 hπ_mono (fun k ↦ Finset.coe_subset.mpr (hπ_sub k))
    (fun f hf ↦ hπ_lim f (Finset.mem_coe.mp hf)) hq_pos hq_mono hC1_sum hC2_sum hlam

include hX hσ hLaw hn hS_meas hS_memLp hS_sep_l2 in
/-- Finite-set specialization of `empiricalProcessSize_le` for `S : Finset (ℝ → ℝ)`, automatically
discharging pointwise measurability and compactness in `Lp ℝ 2 γ`. -/
theorem empiricalProcessSize_finset_le
    {π : ℕ → Finset (ℝ → ℝ)} (hπ0 : π 0 = {0}) (hπ_mono : ∀ k, π k ⊆ π (k + 1))
    (hπ_sub : ∀ k, π k ⊆ S)
    (hπ_lim : ∀ f ∈ S, Tendsto
      (fun k ↦ l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le)) f
        (closestInNet (gaussianReal 0 (NNReal.mk σ hσ.le)) (π k) f)) atTop (𝓝 0))
    {q : ℕ → ℝ} (hq_pos : ∀ k, 0 < q k) (hq_mono : Monotone q)
    (hC1_sum : Summable (fun k ↦
      entropyNumber (S : Set (ℝ → ℝ))
        (l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le))) (π k).card * q k))
    (hC2_sum : Summable (fun k ↦
      (netLinkCount (gaussianReal 0 (NNReal.mk σ hσ.le))
        (S : Set (ℝ → ℝ)) π k : ℝ) / (q k) ^ 2)) :
    empiricalProcessSize P X n (S : Set (ℝ → ℝ)) ≤
      2 * chainingC1 (gaussianReal 0 (NNReal.mk σ hσ.le))
        (S : Set (ℝ → ℝ)) (fun k ↦ (π k).card) q *
        Real.sqrt (chainingC2 (gaussianReal 0 (NNReal.mk σ hσ.le)) (S : Set (ℝ → ℝ)) π q) *
        (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by
  have _ : Finite (S : Set (ℝ → ℝ)) := S.finite_toSet
  exact empiricalProcessSize_le hX hσ hLaw hn
    (fun f hf ↦ hS_meas f (Finset.mem_coe.mp hf)) hS_memLp (Set.toFinite _).isCompact
    (fun f hf g hg ↦ hS_sep_l2 f (Finset.mem_coe.mp hf) g (Finset.mem_coe.mp hg))
    hπ0 hπ_mono (fun k ↦ Finset.coe_subset.mpr (hπ_sub k))
    (fun f hf ↦ hπ_lim f (Finset.mem_coe.mp hf)) hq_pos hq_mono hC1_sum hC2_sum

include hX hσ hLaw hn hS_meas hS_memLp hS_sep_l2 in
/-- Direct finite-horizon net-step chaining bound on a finite function set `S`:
given nets `π 0 = {0}, ..., π M = S` with `π k ⊆ S` (`k ≤ M`), step bounds `r k` on
`l2Dist γ (closestInNet γ (π (k + 1)) f) (closestInNet γ (π k) f)` (`k < M`, `f ∈ S`), and positive
weights `q k > 0` (`k < M`), bounds `empiricalProcessSize P X n S` directly by finite sums over
`Finset.range M` without requiring infinite series summability. -/
theorem empiricalProcessSize_finset_le_of_finite_chain
    {M : ℕ} {π : ℕ → Finset (ℝ → ℝ)} (hπ0 : π 0 = {0}) (hπM : π M = S)
    (hπ_sub : ∀ k ≤ M, π k ⊆ S) (hπ_ne : ∀ k ≤ M, (π k).Nonempty)
    {r q : ℕ → ℝ} (hr_nn : ∀ k < M, 0 ≤ r k) (hq_pos : ∀ k < M, 0 < q k)
    (hstep : ∀ k < M, ∀ f ∈ S,
      l2Dist (gaussianReal 0 (NNReal.mk σ hσ.le))
        (closestInNet (gaussianReal 0 (NNReal.mk σ hσ.le)) (π (k + 1)) f)
        (closestInNet (gaussianReal 0 (NNReal.mk σ hσ.le)) (π k) f) ≤ r k) :
    empiricalProcessSize P X n (S : Set (ℝ → ℝ)) ≤
      2 * (∑ k ∈ Finset.range M, r k * q k) *
        Real.sqrt (∑ k ∈ Finset.range M,
          (netLinkCount (gaussianReal 0 (NNReal.mk σ hσ.le))
            (S : Set (ℝ → ℝ)) π k : ℝ) / (q k) ^ 2) *
        (Real.sqrt (absCorrSum P X σ n) / (n : ℝ)) := by
  classical
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have _ : Finite (S : Set (ℝ → ℝ)) := S.finite_toSet
  let γ : Measure ℝ := gaussianReal 0 (NNReal.mk σ hσ.le)
  let K₁ : ℝ := ∑ k ∈ Finset.range M, r k * q k
  let K₂ : ℝ := ∑ k ∈ Finset.range M, (netLinkCount γ (S : Set (ℝ → ℝ)) π k : ℝ) / (q k) ^ 2
  let B : ℝ := Real.sqrt (absCorrSum P X σ n) / (n : ℝ)
  have hK1_nn : 0 ≤ K₁ := Finset.sum_nonneg fun k hk ↦
    mul_nonneg (hr_nn k (Finset.mem_range.mp hk)) (hq_pos k (Finset.mem_range.mp hk)).le
  have hK2_nn : 0 ≤ K₂ := Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hZ_mble : AEMeasurable (empiricalProcessSup P X n (S : Set (ℝ → ℝ))) P :=
    aemeasurable_empiricalProcessSup hn (fun k _ ↦ hLaw k)
      (fun f hf ↦ hS_meas f (Finset.mem_coe.mp hf)) hS_memLp (Set.toFinite _).isCompact
  have hsep_dist : ∀ u ∈ (S : Set (ℝ → ℝ)), ∀ v ∈ (S : Set (ℝ → ℝ)), l2Dist γ u v = 0 → u = v :=
    fun u hu v hv huv ↦ hS_sep_l2 u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv)
      (ae_eq_of_l2Dist_eq_zero (hS_memLp u hu) (hS_memLp v hv) huv)
  have hSne : S.Nonempty := hπM ▸ hπ_ne M le_rfl
  have htail : ∀ t > 0, P.real {ω | t ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ≤
      (K₁ * Real.sqrt K₂ * B) ^ 2 / t ^ 2 := by
    intro t ht
    have hε_bound : ∀ {ε : ℝ}, 0 < ε →
        P.real {ω | t ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω} ≤
          ((K₁ + ε) * Real.sqrt K₂ * B) ^ 2 / t ^ 2 := by
      intro ε hε
      let Φ : ℕ → (ℝ → ℝ) → (ℝ → ℝ) × (ℝ → ℝ) := fun k f ↦
        (closestInNet γ (π (k + 1)) f, closestInNet γ (π k) f)
      let L : ℕ → Finset ((ℝ → ℝ) × (ℝ → ℝ)) := fun k ↦ S.image (Φ k)
      have hL_sub : ∀ k < M, ∀ p ∈ L k, p.1 ∈ (S : Set (ℝ → ℝ)) ∧ p.2 ∈ (S : Set (ℝ → ℝ)) :=
        fun k hkM p hp ↦ by
          obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hp
          exact ⟨Finset.mem_coe.mpr (hπ_sub (k + 1) (by omega)
            (closestInNet_mem (hπ_ne (k + 1) (by omega)) f)),
            Finset.mem_coe.mpr (hπ_sub k hkM.le (closestInNet_mem (hπ_ne k hkM.le) f))⟩
      have hraw := measureReal_finset_chain_ge_le hX hσ hLaw hn hS_memLp hL_sub hq_pos
        (c := fun k f ↦ closestInNet γ (π k) f)
        (fun f _ ↦ by rw [hπ0, closestInNet_singleton])
        (fun k _ f hf ↦ Finset.mem_image_of_mem (Φ k) hf)
        (add_pos_of_nonneg_of_pos hK1_nn hε)
        (fun f hf ↦ (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (hstep k (Finset.mem_range.mp hk) f hf)
          (hq_pos k (Finset.mem_range.mp hk)).le).trans_lt (lt_add_of_pos_right K₁ hε))
        ht (Ev := {ω | t ≤ empiricalProcessSup P X n (S : Set (ℝ → ℝ)) ω}) fun ω hω ↦ by
          rw [Set.mem_ofPred_eq, empiricalProcessSup_coe_finset_eq_sup' P X n hSne] at hω
          obtain ⟨f, hf, hsup⟩ := S.exists_mem_eq_sup' hSne (fun g ↦ |centeredEmp P X n g ω|)
          have hfM : closestInNet γ (π M) f = f := by
            rw [hπM]; exact closestInNet_eq_self_of_sep Subset.rfl hsep_dist hf
          exact ⟨f, hf, hfM.symm ▸ (hsup ▸ hω)⟩
      refine hraw.trans_eq ?_
      have hsum_eq : (∑ k ∈ Finset.range M, ((L k).card : ℝ) / (q k) ^ 2) = K₂ :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [netLinkCount_def, ← Set.ncard_coe_finset (L k), Finset.coe_image]
      rw [hsum_eq, mul_pow, mul_pow, Real.sq_sqrt hK2_nn]
    have hlim : Tendsto
        (fun m : ℕ ↦ ((K₁ + 1 / ((m : ℝ) + 1)) * Real.sqrt K₂ * B) ^ 2 / t ^ 2)
        atTop (𝓝 (((K₁ + 0) * Real.sqrt K₂ * B) ^ 2 / t ^ 2)) :=
      ((((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
        _).mul_const B).pow 2).div_const (t ^ 2)
    rw [add_zero] at hlim
    exact ge_of_tendsto' hlim fun m ↦
      hε_bound (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  have hB_nn : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)
  have hres := (integrable_and_integral_le_two_mul_of_tail_sq
    (empiricalProcessSup_nonneg P X n _) hZ_mble
    (mul_nonneg (mul_nonneg hK1_nn (Real.sqrt_nonneg _)) hB_nn) htail).2
  rw [empiricalProcessSize_def]
  exact hres.trans_eq (by dsimp only [K₁, K₂, B, γ]; ring)

end ChainingFinset

end Papers.arxiv_2303_11635
