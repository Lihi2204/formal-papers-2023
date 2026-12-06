module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.TradeoffCurves

/-!
# Geometry of the Utility-Privacy Trade-Off Curve

Concavity and strict monotonicity of $G_\epsilon(X, Y)$ and $g_\epsilon(X, Y)$ in $\epsilon$,
privacy-budget tightness $I(X; U^*) = \epsilon$, upper and lower line bounds, linear-program
characterizations of $G_0(X, Y)$ and $g_0(X, Y)$ (`Remark 1`), and upper
concave envelope achievability (`Remark 2`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.concaveOn_fullTradeoff`,
  `Papers.arxiv_2301_11754.concaveOn_publicTradeoff`,
  `Papers.arxiv_2301_11754.strictMonoOn_fullTradeoff`,
  `Papers.arxiv_2301_11754.strictMonoOn_publicTradeoff`: concavity and strict monotonicity on
  $[0, I(X; Y)]$.
- `Papers.arxiv_2301_11754.fullTradeoff_maximizer_eq`,
  `Papers.arxiv_2301_11754.publicTradeoff_maximizer_eq`: budget equality $I(X; U^*) = \epsilon$
  for optimal mechanisms on $[0, I(X; Y)]$.
- `Papers.arxiv_2301_11754.fullTradeoff_le_add_condEntropy`,
  `Papers.arxiv_2301_11754.line_le_fullTradeoff`,
  `Papers.arxiv_2301_11754.line_le_publicTradeoff`: upper and lower line bounds on the U-P plane.
- `Papers.arxiv_2301_11754.fullPerfectPrivacyPolytope`,
  `Papers.arxiv_2301_11754.publicPerfectPrivacyPolytope`,
  `Papers.arxiv_2301_11754.fullTradeoff_zero_lp`,
  `Papers.arxiv_2301_11754.publicTradeoff_zero_lp`: backward-model LP formulations at
  $\epsilon = 0$.
- `Papers.arxiv_2301_11754.IsFullAchievable`, `Papers.arxiv_2301_11754.IsPublicAchievable`,
  `Papers.arxiv_2301_11754.upperConcaveEnvelope_fullAchievable`,
  `Papers.arxiv_2301_11754.upperConcaveEnvelope_le_fullTradeoff`,
  `Papers.arxiv_2301_11754.upperConcaveEnvelope_publicAchievable`,
  `Papers.arxiv_2301_11754.upperConcaveEnvelope_le_publicTradeoff`,
  `Papers.arxiv_2301_11754.monotoneOn_upperConcaveEnvelope_of_mem_right`: achievability and
  monotonicity of the upper concave envelope (`Remark 2`, `Footnote 4`).

## Source correspondence

- Section II (`Remark 1`, `Eq. (5)`): concavity, strict monotonicity, line
  bounds, tightness, and backward-model LPs.
- Section II (`Remark 2`, `Footnote 4`): U-P achievability and upper concave envelope bounds.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

/-! ### Concavity, Monotonicity, Line Bounds, and Polytope LPs (`Remark 1`) -/

section Remark1

variable {X Y U V : Type*}

private lemma negMulLog_mul (c t : ℝ) :
    Real.negMulLog (c * t) = c * Real.negMulLog t + Real.negMulLog c * t := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  simp only [Real.negMulLog, Real.log_mul hc ht]
  ring

private lemma entropy2_sum_mix [Fintype U] [Fintype V] {a b : ℝ≥0} (hab : a + b = 1)
    (p₁ : PMF U) (p₂ : PMF V) :
    entropy2 ((p₁.map Sum.inl).mix hab (p₂.map Sum.inr)) =
      (a : ℝ) * entropy2 p₁ + (b : ℝ) * entropy2 p₂ + binEntropy2 a := by
  let p : PMF (U ⊕ V) := (p₁.map Sum.inl).mix hab (p₂.map Sum.inr)
  have hsum : ∑ z : U ⊕ V, Real.negMulLog (pmfReal p z) =
      (a : ℝ) * (∑ u : U, Real.negMulLog (pmfReal p₁ u)) +
        (b : ℝ) * (∑ v : V, Real.negMulLog (pmfReal p₂ v)) +
        (Real.negMulLog a + Real.negMulLog b) := by
    rw [Fintype.sum_sum_type]
    have hL : ∀ u : U, Real.negMulLog (pmfReal p (Sum.inl u)) =
        (a : ℝ) * Real.negMulLog (pmfReal p₁ u) + Real.negMulLog a * pmfReal p₁ u := fun u ↦ by
      have hp : pmfReal p (Sum.inl u) = (a : ℝ) * pmfReal p₁ u := by
        rw [pmfReal_mix, pmfReal_def, PMF.map_apply,
          tsum_eq_single u (fun u' hu' ↦ ite_eq_right fun h ↦ hu' (Sum.inl.inj h).symm),
          ite_eq_left rfl, pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := (∅ : Finset V)) (fun v _ ↦ ite_eq_right fun h ↦ by cases h),
          Finset.sum_empty, ENNReal.toReal_zero, mul_zero, add_zero, pmfReal_def]
      rw [hp, negMulLog_mul]
    have hR : ∀ v : V, Real.negMulLog (pmfReal p (Sum.inr v)) =
        (b : ℝ) * Real.negMulLog (pmfReal p₂ v) + Real.negMulLog b * pmfReal p₂ v := fun v ↦ by
      have hp : pmfReal p (Sum.inr v) = (b : ℝ) * pmfReal p₂ v := by
        rw [pmfReal_mix, pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := (∅ : Finset U)) (fun u _ ↦ ite_eq_right fun h ↦ by cases h),
          Finset.sum_empty, ENNReal.toReal_zero, mul_zero, zero_add, pmfReal_def, PMF.map_apply,
          tsum_eq_single v (fun v' hv' ↦ ite_eq_right fun h ↦ hv' (Sum.inr.inj h).symm),
          ite_eq_left rfl, pmfReal_def]
      rw [hp, negMulLog_mul]
    simp_rw [hL, hR, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
    ring
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hb : (b : ℝ) = 1 - (a : ℝ) := eq_sub_of_add_eq' hab_r
  rw [entropy2_def, entropy2_def, entropy2_def, binEntropy2_eq_negMulLog, hsum, hb]
  ring

/-- Disjoint-union convex mixture of full-data mechanisms `W₁ : X × Y → PMF U` and
`W₂ : X × Y → PMF V`. -/
@[nolint defsWithUnderscore]
def fullChannelMix (a b : ℝ≥0) (hab : a + b = 1) (W₁ : X × Y → PMF U) (W₂ : X × Y → PMF V) :
    X × Y → PMF (U ⊕ V) :=
  fun z ↦ ((W₁ z).map Sum.inl).mix hab ((W₂ z).map Sum.inr)

/-- Disjoint-union convex mixture of public-data mechanisms `W₁ : Y → PMF U` and
`W₂ : Y → PMF V`. -/
@[nolint defsWithUnderscore]
def publicChannelMix (a b : ℝ≥0) (hab : a + b = 1) (W₁ : Y → PMF U) (W₂ : Y → PMF V) :
    Y → PMF (U ⊕ V) :=
  fun y ↦ ((W₁ y).map Sum.inl).mix hab ((W₂ y).map Sum.inr)

/-- Privacy leakage of a disjoint-union mixture of full-data mechanisms is the linear combination
$a I(X; U_1) + b I(X; U_2)$. -/
lemma mutualInfo2_fullXU_mix [Fintype X] [Finite Y] [Fintype U] [Fintype V]
    (pXY : PMF (X × Y)) {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ : X × Y → PMF U) (W₂ : X × Y → PMF V) :
    mutualInfo2 (fullXU pXY (fullChannelMix a b hab W₁ W₂)) =
      (a : ℝ) * mutualInfo2 (fullXU pXY W₁) + (b : ℝ) * mutualInfo2 (fullXU pXY W₂) := by
  have := Fintype.ofFinite Y
  let W := fullChannelMix a b hab W₁ W₂
  have hU : fullU pXY W = ((fullU pXY W₁).map Sum.inl).mix hab ((fullU pXY W₂).map Sum.inr) := by
    refine pmf_ext_real fun z ↦ ?_
    rw [pmfReal_fullU, pmfReal_mix]
    cases z with
    | inl u =>
      have h1 : ∀ x y, pmfReal (W (x, y)) (Sum.inl u) = (a : ℝ) * pmfReal (W₁ (x, y)) u :=
        fun x y ↦ by
          dsimp only [W, fullChannelMix]
          rw [pmfReal_mix, pmfReal_def, PMF.map_apply,
            tsum_eq_single u (fun u' hu' ↦ ite_eq_right fun h ↦ hu' (Sum.inl.inj h).symm),
            ite_eq_left rfl, pmfReal_def, PMF.map_apply,
            tsum_eq_sum (s := (∅ : Finset V)) (fun v _ ↦ ite_eq_right fun h ↦ by cases h),
            Finset.sum_empty, ENNReal.toReal_zero, mul_zero, add_zero, pmfReal_def]
      have h2 : pmfReal ((fullU pXY W₁).map (Sum.inl : U → U ⊕ V)) (Sum.inl u) =
          pmfReal (fullU pXY W₁) u := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_single u (fun u' hu' ↦ ite_eq_right fun h ↦ hu' (Sum.inl.inj h).symm),
          ite_eq_left rfl, pmfReal_def]
      have h3 : pmfReal ((fullU pXY W₂).map (Sum.inr : V → U ⊕ V)) (Sum.inl u) = 0 := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := (∅ : Finset V)) (fun v _ ↦ ite_eq_right fun h ↦ by cases h),
          Finset.sum_empty, ENNReal.toReal_zero]
      simp_rw [h1, mul_left_comm _ (a : ℝ), ← Finset.mul_sum, ← pmfReal_fullU]
      rw [h2, h3, mul_zero, add_zero]
    | inr v =>
      have h1 : ∀ x y, pmfReal (W (x, y)) (Sum.inr v) = (b : ℝ) * pmfReal (W₂ (x, y)) v :=
        fun x y ↦ by
          dsimp only [W, fullChannelMix]
          rw [pmfReal_mix, pmfReal_def, PMF.map_apply,
            tsum_eq_sum (s := (∅ : Finset U)) (fun u _ ↦ ite_eq_right fun h ↦ by cases h),
            Finset.sum_empty, ENNReal.toReal_zero, mul_zero, zero_add, pmfReal_def, PMF.map_apply,
            tsum_eq_single v (fun v' hv' ↦ ite_eq_right fun h ↦ hv' (Sum.inr.inj h).symm),
            ite_eq_left rfl, pmfReal_def]
      have h2 : pmfReal ((fullU pXY W₁).map (Sum.inl : U → U ⊕ V)) (Sum.inr v) = 0 := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := (∅ : Finset U)) (fun u _ ↦ ite_eq_right fun h ↦ by cases h),
          Finset.sum_empty, ENNReal.toReal_zero]
      have h3 : pmfReal ((fullU pXY W₂).map (Sum.inr : V → U ⊕ V)) (Sum.inr v) =
          pmfReal (fullU pXY W₂) v := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_single v (fun v' hv' ↦ ite_eq_right fun h ↦ hv' (Sum.inr.inj h).symm),
          ite_eq_left rfl, pmfReal_def]
      simp_rw [h1, mul_left_comm _ (b : ℝ), ← Finset.mul_sum, ← pmfReal_fullU]
      rw [h2, h3, mul_zero, zero_add]
  let e : (X × U) ⊕ (X × V) ≃ X × (U ⊕ V) :=
    { toFun := Sum.elim (fun p ↦ (p.1, Sum.inl p.2)) (fun p ↦ (p.1, Sum.inr p.2))
      invFun := fun p ↦ Sum.elim (fun u ↦ Sum.inl (p.1, u)) (fun v ↦ Sum.inr (p.1, v)) p.2
      left_inv := fun p ↦ by cases p <;> rfl
      right_inv := fun ⟨x, z⟩ ↦ by cases z <;> rfl }
  have hXU : fullXU pXY W =
      (((fullXU pXY W₁).map Sum.inl).mix hab ((fullXU pXY W₂).map Sum.inr)).map e := by
    refine pmf_ext_real fun ⟨x, z⟩ ↦ ?_
    rw [pmfReal_map_equiv, pmfReal_fullXU, pmfReal_mix]
    cases z with
    | inl u =>
      simp only [e, Equiv.coe_fn_symm_mk, Sum.elim_inl]
      have h1 : ∀ y, pmfReal (W (x, y)) (Sum.inl u) = (a : ℝ) * pmfReal (W₁ (x, y)) u :=
        fun y ↦ by
          dsimp only [W, fullChannelMix]
          rw [pmfReal_mix, pmfReal_def, PMF.map_apply,
            tsum_eq_single u (fun u' hu' ↦ ite_eq_right fun h ↦ hu' (Sum.inl.inj h).symm),
            ite_eq_left rfl, pmfReal_def, PMF.map_apply,
            tsum_eq_sum (s := (∅ : Finset V)) (fun v _ ↦ ite_eq_right fun h ↦ by cases h),
            Finset.sum_empty, ENNReal.toReal_zero, mul_zero, add_zero, pmfReal_def]
      have h2 : pmfReal ((fullXU pXY W₁).map (Sum.inl : X × U → (X × U) ⊕ (X × V)))
          (Sum.inl (x, u)) = pmfReal (fullXU pXY W₁) (x, u) := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_single (x, u) (fun p hp ↦ ite_eq_right fun h ↦ hp (Sum.inl.inj h).symm),
          ite_eq_left rfl, pmfReal_def]
      have h3 : pmfReal ((fullXU pXY W₂).map (Sum.inr : X × V → (X × U) ⊕ (X × V)))
          (Sum.inl (x, u)) = 0 := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := (∅ : Finset (X × V))) (fun p _ ↦ ite_eq_right fun h ↦ by cases h),
          Finset.sum_empty, ENNReal.toReal_zero]
      simp_rw [h1, mul_left_comm _ (a : ℝ), ← Finset.mul_sum, ← pmfReal_fullXU]
      rw [h2, h3, mul_zero, add_zero]
    | inr v =>
      simp only [e, Equiv.coe_fn_symm_mk, Sum.elim_inr]
      have h1 : ∀ y, pmfReal (W (x, y)) (Sum.inr v) = (b : ℝ) * pmfReal (W₂ (x, y)) v :=
        fun y ↦ by
          dsimp only [W, fullChannelMix]
          rw [pmfReal_mix, pmfReal_def, PMF.map_apply,
            tsum_eq_sum (s := (∅ : Finset U)) (fun u _ ↦ ite_eq_right fun h ↦ by cases h),
            Finset.sum_empty, ENNReal.toReal_zero, mul_zero, zero_add, pmfReal_def, PMF.map_apply,
            tsum_eq_single v (fun v' hv' ↦ ite_eq_right fun h ↦ hv' (Sum.inr.inj h).symm),
            ite_eq_left rfl, pmfReal_def]
      have h2 : pmfReal ((fullXU pXY W₁).map (Sum.inl : X × U → (X × U) ⊕ (X × V)))
          (Sum.inr (x, v)) = 0 := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := (∅ : Finset (X × U))) (fun p _ ↦ ite_eq_right fun h ↦ by cases h),
          Finset.sum_empty, ENNReal.toReal_zero]
      have h3 : pmfReal ((fullXU pXY W₂).map (Sum.inr : X × V → (X × U) ⊕ (X × V)))
          (Sum.inr (x, v)) = pmfReal (fullXU pXY W₂) (x, v) := by
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_single (x, v) (fun p hp ↦ ite_eq_right fun h ↦ hp (Sum.inr.inj h).symm),
          ite_eq_left rfl, pmfReal_def]
      simp_rw [h1, mul_left_comm _ (b : ℝ), ← Finset.mul_sum, ← pmfReal_fullXU]
      rw [h2, h3, mul_zero, zero_add]
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  rw [mutualInfo2_def, mutualInfo2_def, mutualInfo2_def, jointFst_fullXU, jointSnd_fullXU,
    jointFst_fullXU, jointSnd_fullXU, jointFst_fullXU, jointSnd_fullXU, hU, hXU,
    entropy2_map_equiv e, entropy2_sum_mix hab, entropy2_sum_mix hab]
  calc entropy2 (jointFst pXY) +
          ((a : ℝ) * entropy2 (fullU pXY W₁) + (b : ℝ) * entropy2 (fullU pXY W₂) + binEntropy2 a) -
          ((a : ℝ) * entropy2 (fullXU pXY W₁) + (b : ℝ) * entropy2 (fullXU pXY W₂) +
            binEntropy2 a)
      = 1 * entropy2 (jointFst pXY) +
          ((a : ℝ) * entropy2 (fullU pXY W₁) + (b : ℝ) * entropy2 (fullU pXY W₂) -
            ((a : ℝ) * entropy2 (fullXU pXY W₁) + (b : ℝ) * entropy2 (fullXU pXY W₂))) := by
          ring
    _ = ((a : ℝ) + (b : ℝ)) * entropy2 (jointFst pXY) +
          ((a : ℝ) * entropy2 (fullU pXY W₁) + (b : ℝ) * entropy2 (fullU pXY W₂) -
            ((a : ℝ) * entropy2 (fullXU pXY W₁) + (b : ℝ) * entropy2 (fullXU pXY W₂))) := by
          rw [hab_r]
    _ = (a : ℝ) * (entropy2 (jointFst pXY) + entropy2 (fullU pXY W₁) - entropy2 (fullXU pXY W₁)) +
          (b : ℝ) * (entropy2 (jointFst pXY) + entropy2 (fullU pXY W₂) -
            entropy2 (fullXU pXY W₂)) := by ring

private lemma fullYU_eq_fullXU_swap {X Y A : Type*} [Finite X]
    (pXY : PMF (X × Y)) (W : X × Y → PMF A) :
    fullYU pXY W = fullXU (pXY.map Prod.swap) (fun z ↦ W z.swap) := by
  have := Fintype.ofFinite X
  refine pmf_ext_real fun ⟨y, u⟩ ↦ ?_
  have hmap : pXY.map Prod.swap = pXY.map (Equiv.prodComm X Y) := rfl
  rw [pmfReal_fullYU, pmfReal_fullXU, hmap]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pmfReal_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]

/-- Utility of a disjoint-union mixture of full-data mechanisms is the linear combination
$a I(Y; U_1) + b I(Y; U_2)$. -/
lemma mutualInfo2_fullYU_mix [Finite X] [Fintype Y] [Fintype U] [Fintype V]
    (pXY : PMF (X × Y)) {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ : X × Y → PMF U) (W₂ : X × Y → PMF V) :
    mutualInfo2 (fullYU pXY (fullChannelMix a b hab W₁ W₂)) =
      (a : ℝ) * mutualInfo2 (fullYU pXY W₁) + (b : ℝ) * mutualInfo2 (fullYU pXY W₂) := by
  have := Fintype.ofFinite X
  rw [fullYU_eq_fullXU_swap pXY (fullChannelMix a b hab W₁ W₂),
    fullYU_eq_fullXU_swap pXY W₁, fullYU_eq_fullXU_swap pXY W₂]
  exact mutualInfo2_fullXU_mix (pXY.map Prod.swap) hab (fun z ↦ W₁ z.swap) (fun z ↦ W₂ z.swap)

private lemma publicToFull_publicChannelMix {X Y U V : Type*}
    (a b : ℝ≥0) (hab : a + b = 1) (W₁ : Y → PMF U) (W₂ : Y → PMF V) :
    publicToFull (X := X) (publicChannelMix a b hab W₁ W₂) =
      fullChannelMix a b hab (publicToFull W₁) (publicToFull W₂) := by
  funext ⟨x, y⟩
  rw [publicToFull_apply]
  dsimp only [publicChannelMix, fullChannelMix]
  rw [publicToFull_apply, publicToFull_apply]

/-- Privacy leakage of a disjoint-union mixture of public-data mechanisms is $a I(X; U_1) +
b I(X; U_2)$. -/
lemma mutualInfo2_publicXU_mix [Fintype X] [Finite Y] [Fintype U] [Fintype V]
    (pXY : PMF (X × Y)) {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ : Y → PMF U) (W₂ : Y → PMF V) :
    mutualInfo2 (publicXU pXY (publicChannelMix a b hab W₁ W₂)) =
      (a : ℝ) * mutualInfo2 (publicXU pXY W₁) + (b : ℝ) * mutualInfo2 (publicXU pXY W₂) := by
  rw [publicXU_def, publicXU_def, publicXU_def, publicToFull_publicChannelMix]
  exact mutualInfo2_fullXU_mix pXY hab (publicToFull W₁) (publicToFull W₂)

/-- Utility of a disjoint-union mixture of public-data mechanisms is $a I(Y; U_1) +
b I(Y; U_2)$. -/
lemma mutualInfo2_publicYU_mix [Finite X] [Fintype Y] [Fintype U] [Fintype V]
    (pXY : PMF (X × Y)) {a b : ℝ≥0} (hab : a + b = 1)
    (W₁ : Y → PMF U) (W₂ : Y → PMF V) :
    mutualInfo2 (publicYU pXY (publicChannelMix a b hab W₁ W₂)) =
      (a : ℝ) * mutualInfo2 (publicYU pXY W₁) + (b : ℝ) * mutualInfo2 (publicYU pXY W₂) := by
  rw [publicYU_def, publicYU_def, publicYU_def, publicToFull_publicChannelMix]
  exact mutualInfo2_fullYU_mix pXY hab (publicToFull W₁) (publicToFull W₂)

private lemma concaveOn_Ici_of_nnreal (f : ℝ → ℝ)
    (hf : ∀ {a b : ℝ≥0}, a + b = 1 → ∀ {ε₁ ε₂ : ℝ}, 0 ≤ ε₁ → 0 ≤ ε₂ →
      (a : ℝ) * f ε₁ + (b : ℝ) * f ε₂ ≤ f ((a : ℝ) * ε₁ + (b : ℝ) * ε₂)) :
    ConcaveOn ℝ (Set.Ici 0) f :=
  ⟨convex_Ici 0, fun _ hε₁ _ hε₂ a b ha hb hab ↦
    hf (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Subtype.ext hab) hε₁ hε₂⟩

/-- Concavity of $G_\epsilon(X, Y)$ as a function of $\epsilon \in [0, \infty)$. -/
theorem concaveOn_fullTradeoff_Ici [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    ConcaveOn ℝ (Set.Ici 0) (fullTradeoff pXY) := by
  refine concaveOn_Ici_of_nnreal _ fun {a b} hab {ε₁ ε₂} hε₁ hε₂ ↦ ?_
  obtain ⟨W₁, hX₁, hY₁⟩ := exists_fullTradeoff_maximizer pXY hε₁
  obtain ⟨W₂, hX₂, hY₂⟩ := exists_fullTradeoff_maximizer pXY hε₂
  let W := fullChannelMix a b hab W₁ W₂
  have hX : mutualInfo2 (fullXU pXY W) ≤ (a : ℝ) * ε₁ + (b : ℝ) * ε₂ := by
    rw [mutualInfo2_fullXU_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left hX₁ a.coe_nonneg)
      (mul_le_mul_of_nonneg_left hX₂ b.coe_nonneg)
  have hY : (a : ℝ) * fullTradeoff pXY ε₁ + (b : ℝ) * fullTradeoff pXY ε₂ =
      mutualInfo2 (fullYU pXY W) := by
    rw [mutualInfo2_fullYU_mix, hY₁, hY₂]
  exact hY ▸ le_fullTradeoff hX

/-- Concavity of $G_\epsilon(X, Y)$ as a function of $\epsilon \in [0, I(X; Y)]$. -/
theorem concaveOn_fullTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    ConcaveOn ℝ (Set.Icc 0 (mutualInfo2 pXY)) (fullTradeoff pXY) :=
  (concaveOn_fullTradeoff_Ici pXY).subset Set.Icc_subset_Ici_self (convex_Icc 0 _)

/-- Concavity of $g_\epsilon(X, Y)$ as a function of $\epsilon \in [0, \infty)$. -/
theorem concaveOn_publicTradeoff_Ici [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    ConcaveOn ℝ (Set.Ici 0) (publicTradeoff pXY) := by
  refine concaveOn_Ici_of_nnreal _ fun {a b} hab {ε₁ ε₂} hε₁ hε₂ ↦ ?_
  obtain ⟨W₁, hX₁, hY₁⟩ := exists_publicTradeoff_maximizer pXY hε₁
  obtain ⟨W₂, hX₂, hY₂⟩ := exists_publicTradeoff_maximizer pXY hε₂
  let W := publicChannelMix a b hab W₁ W₂
  have hX : mutualInfo2 (publicXU pXY W) ≤ (a : ℝ) * ε₁ + (b : ℝ) * ε₂ := by
    rw [mutualInfo2_publicXU_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left hX₁ a.coe_nonneg)
      (mul_le_mul_of_nonneg_left hX₂ b.coe_nonneg)
  have hY : (a : ℝ) * publicTradeoff pXY ε₁ + (b : ℝ) * publicTradeoff pXY ε₂ =
      mutualInfo2 (publicYU pXY W) := by
    rw [mutualInfo2_publicYU_mix, hY₁, hY₂]
  exact hY ▸ le_publicTradeoff hX

/-- Concavity of $g_\epsilon(X, Y)$ as a function of $\epsilon \in [0, I(X; Y)]$. -/
theorem concaveOn_publicTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    ConcaveOn ℝ (Set.Icc 0 (mutualInfo2 pXY)) (publicTradeoff pXY) :=
  (concaveOn_publicTradeoff_Ici pXY).subset Set.Icc_subset_Ici_self (convex_Icc 0 _)

private lemma mutualInfo2_lt_entropy_of_mutualInfo2_lt [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {W : X × Y → PMF U} (hlt : mutualInfo2 (fullXU pXY W) < mutualInfo2 pXY) :
    mutualInfo2 (fullYU pXY W) < entropy2 (jointSnd pXY) := by
  classical
  refine lt_of_le_of_ne
    ((mutualInfo2_le_entropy_left _).trans_eq (congrArg entropy2 (jointFst_fullYU pXY W)))
    fun heq ↦ ?_
  have hcm0 : condEntropy2 (fullYU pXY W) = 0 := by
    rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU] at heq
    linarith
  rw [condEntropy2_eq_zero_iff] at hcm0
  obtain ⟨⟨_, y₀⟩, _⟩ := pXY.support_nonempty
  let f : U → Y := fun u ↦
    if hu : jointSnd (fullYU pXY W) u ≠ 0 then (hcm0 u hu).choose else y₀
  have hXY_eq : pXY = (fullXU pXY W).map fun z ↦ (z.1, f z.2) := by
    refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
    rw [pmfReal_def, pmfReal_def, PMF.map_apply]
    have hcase : ∀ u : U,
        (y = f u → pmfReal (fullXU pXY W) (x, u) = pmfReal (fullJoint pXY W) ((x, y), u)) ∧
        (y ≠ f u → pmfReal (fullJoint pXY W) ((x, y), u) = 0) := fun u ↦ by
      by_cases hu : jointSnd (fullYU pXY W) u = 0
      · have hL : fullXU pXY W (x, u) = 0 := by
          rw [← pmfReal_eq_zero_iff, pmfReal_fullXU]
          have hu_r : pmfReal (jointSnd (fullYU pXY W)) u = 0 := (pmfReal_eq_zero_iff _ _).2 hu
          refine Finset.sum_eq_zero fun y' _ ↦ ?_
          have h1 : pmfReal pXY (x, y') * pmfReal (W (x, y')) u ≤
              pmfReal (fullYU pXY W) (y', u) := by
            rw [pmfReal_fullYU]
            exact Finset.single_le_sum
              (f := fun x' ↦ pmfReal pXY (x', y') * pmfReal (W (x', y')) u)
              (fun x' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
              (Finset.mem_univ x)
          have h2 : pmfReal (fullYU pXY W) (y', u) ≤ pmfReal (jointSnd (fullYU pXY W)) u := by
            rw [pmfReal_jointSnd]
            exact Finset.single_le_sum (f := fun y'' ↦ pmfReal (fullYU pXY W) (y'', u))
              (fun y'' _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y')
          have hle := h1.trans h2
          rw [hu_r] at hle
          exact le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
        have hL_r : pmfReal (fullXU pXY W) (x, u) = 0 := (pmfReal_eq_zero_iff _ _).2 hL
        have hR : pmfReal (fullJoint pXY W) ((x, y), u) = 0 := by
          rw [pmfReal_fullJoint]
          have hle : pmfReal pXY (x, y) * pmfReal (W (x, y)) u ≤
              pmfReal (fullXU pXY W) (x, u) := by
            rw [pmfReal_fullXU]
            exact Finset.single_le_sum
              (f := fun y' ↦ pmfReal pXY (x, y') * pmfReal (W (x, y')) u)
              (fun y' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
              (Finset.mem_univ y)
          rw [hL_r] at hle
          exact le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
        exact ⟨fun _ ↦ hL_r.trans hR.symm, fun _ ↦ hR⟩
      · have hfu : f u = (hcm0 u hu).choose := dite_eq_left hu
        have hspec := (hcm0 u hu).choose_spec
        rw [← hfu] at hspec
        have hspec_r : pmfReal (fullYU pXY W) (f u, u) =
            pmfReal (jointSnd (fullYU pXY W)) u := by
          rw [pmfReal_def, pmfReal_def, hspec]
        have hother : ∀ y' ≠ f u, pmfReal (fullYU pXY W) (y', u) = 0 := fun y' hy' ↦ by
          have hsum : pmfReal (fullYU pXY W) (y', u) + pmfReal (fullYU pXY W) (f u, u) ≤
              ∑ y'' : Y, pmfReal (fullYU pXY W) (y'', u) :=
            Finset.add_le_sum (f := fun y'' ↦ pmfReal (fullYU pXY W) (y'', u))
              (fun y'' _ ↦ pmfReal_nonneg _ _) (Finset.mem_univ y') (Finset.mem_univ (f u)) hy'
          rw [← pmfReal_jointSnd, hspec_r] at hsum
          linarith [pmfReal_nonneg (fullYU pXY W) (y', u)]
        refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
        · subst hy
          rw [pmfReal_fullXU, pmfReal_fullJoint]
          refine Finset.sum_eq_single (f u) (fun y' _ hy' ↦ ?_)
            (fun h ↦ False.elim (h (Finset.mem_univ _)))
          have hle : pmfReal pXY (x, y') * pmfReal (W (x, y')) u ≤
              pmfReal (fullYU pXY W) (y', u) := by
            rw [pmfReal_fullYU]
            exact Finset.single_le_sum
              (f := fun x' ↦ pmfReal pXY (x', y') * pmfReal (W (x', y')) u)
              (fun x' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
              (Finset.mem_univ x)
          rw [hother y' hy'] at hle
          exact le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
        · rw [pmfReal_fullJoint]
          have hle : pmfReal pXY (x, y) * pmfReal (W (x, y)) u ≤
              pmfReal (fullYU pXY W) (y, u) := by
            rw [pmfReal_fullYU]
            exact Finset.single_le_sum
              (f := fun x' ↦ pmfReal pXY (x', y) * pmfReal (W (x', y)) u)
              (fun x' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
              (Finset.mem_univ x)
          rw [hother y hy] at hle
          exact le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
    let eU : U ↪ X × U := ⟨fun u ↦ (x, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    rw [tsum_eq_sum (s := (Finset.univ : Finset U).map eU)
        (L := SummationFilter.unconditional (X × U)) fun ⟨x', u'⟩ hmem ↦ by
          refine ite_eq_right fun h ↦ hmem ?_
          have hx' : x' = x := (Prod.mk.inj h).1.symm
          subst hx'
          exact Finset.mem_map.2 ⟨u', Finset.mem_univ u', rfl⟩]
    rw [Finset.sum_map, ENNReal.toReal_sum fun u _ ↦ by
      split_ifs <;> simp [(fullXU pXY W).apply_ne_top _]]
    symm
    trans (∑ u : U, pmfReal (fullJoint pXY W) ((x, y), u))
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hy : y = f u
      · have hcond : (x, y) = ((eU u).1, f (eU u).2) := Prod.ext rfl hy
        rw [ite_eq_left hcond, ← pmfReal_def]
        exact (hcase u).1 hy
      · have hcond : ¬((x, y) = ((eU u).1, f (eU u).2)) := fun h ↦ hy (Prod.mk.inj h).2
        rw [ite_eq_right hcond, ENNReal.toReal_zero]
        exact ((hcase u).2 hy).symm
    · simp_rw [pmfReal_fullJoint, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one, pmfReal_def]
  have hdp := mutualInfo2_data_processing_func (fullXU pXY W) f
  rw [← hXY_eq] at hdp
  linarith

private lemma exists_nnreal_mix_of_lt_le {a₀ b₀ c₀ y₀ H₀ : ℝ}
    (hab : a₀ < b₀) (hbc : b₀ ≤ c₀) (hyH : y₀ < H₀) :
    ∃ (a b : ℝ≥0), a + b = 1 ∧
      (a : ℝ) * a₀ + (b : ℝ) * c₀ = b₀ ∧ y₀ < (a : ℝ) * y₀ + (b : ℝ) * H₀ := by
  have hdenom : 0 < c₀ - a₀ := by linarith
  let t : ℝ := (b₀ - a₀) / (c₀ - a₀)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hab) hdenom
  have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right hbc _)
  refine ⟨⟨1 - t, sub_nonneg.mpr ht1⟩, ⟨t, ht0.le⟩, Subtype.ext (sub_add_cancel 1 t), ?_, ?_⟩
  · change (1 - t) * a₀ + t * c₀ = b₀
    dsimp only [t]
    field_simp
    ring
  · have hlin : (1 - t) * y₀ + t * H₀ = y₀ + t * (H₀ - y₀) := by ring
    have hprod : 0 < t * (H₀ - y₀) := mul_pos ht0 (sub_pos.mpr hyH)
    change y₀ < (1 - t) * y₀ + t * H₀
    linarith

/-- For any optimal full-data mechanism `W` with budget $\epsilon \in [0, I(X; Y)]$, the privacy
budget binds with equality: $I(X; U) = \epsilon$. -/
theorem fullTradeoff_maximizer_eq [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε ≤ mutualInfo2 pXY)
    {W : X × Y → PMF U} (hW_le : mutualInfo2 (fullXU pXY W) ≤ ε)
    (hW_eq : mutualInfo2 (fullYU pXY W) = fullTradeoff pXY ε) :
    mutualInfo2 (fullXU pXY W) = ε := by
  by_contra hne
  have hlt : mutualInfo2 (fullXU pXY W) < ε := lt_of_le_of_ne hW_le hne
  have hY_lt : mutualInfo2 (fullYU pXY W) < entropy2 (jointSnd pXY) :=
    mutualInfo2_lt_entropy_of_mutualInfo2_lt (hlt.trans_le hε1)
  obtain ⟨a, b, hab, hX_eq, hY_gt⟩ := exists_nnreal_mix_of_lt_le hlt hε1 hY_lt
  let W_id : Y → PMF Y := fun y ↦ PMF.pure y
  have hW_id := mutualInfo2_id_public pXY
  let W' := fullChannelMix a b hab W (publicToFull W_id)
  have hX' : mutualInfo2 (fullXU pXY W') = ε := by
    rw [mutualInfo2_fullXU_mix, ← publicXU_def, hW_id.1]
    exact hX_eq
  have hY'_gt : fullTradeoff pXY ε < mutualInfo2 (fullYU pXY W') := by
    rw [mutualInfo2_fullYU_mix, ← publicYU_def, hW_id.2, ← hW_eq]
    exact hY_gt
  exact hY'_gt.not_ge (le_fullTradeoff hX'.le)

/-- For any optimal public-data mechanism `W` with budget $\epsilon \in [0, I(X; Y)]$, the privacy
budget binds with equality: $I(X; U) = \epsilon$. -/
theorem publicTradeoff_maximizer_eq [Fintype X] [Fintype Y] [Fintype U]
    {pXY : PMF (X × Y)} {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε ≤ mutualInfo2 pXY)
    {W : Y → PMF U} (hW_le : mutualInfo2 (publicXU pXY W) ≤ ε)
    (hW_eq : mutualInfo2 (publicYU pXY W) = publicTradeoff pXY ε) :
    mutualInfo2 (publicXU pXY W) = ε := by
  by_contra hne
  have hlt : mutualInfo2 (publicXU pXY W) < ε := lt_of_le_of_ne hW_le hne
  have hY_lt : mutualInfo2 (publicYU pXY W) < entropy2 (jointSnd pXY) := by
    rw [publicYU_def]
    rw [publicXU_def] at hlt
    exact mutualInfo2_lt_entropy_of_mutualInfo2_lt (hlt.trans_le hε1)
  obtain ⟨a, b, hab, hX_eq, hY_gt⟩ := exists_nnreal_mix_of_lt_le hlt hε1 hY_lt
  let W_id : Y → PMF Y := fun y ↦ PMF.pure y
  have hW_id := mutualInfo2_id_public pXY
  let W' := publicChannelMix a b hab W W_id
  have hX' : mutualInfo2 (publicXU pXY W') = ε := by
    rw [mutualInfo2_publicXU_mix, hW_id.1]
    exact hX_eq
  have hY'_gt : publicTradeoff pXY ε < mutualInfo2 (publicYU pXY W') := by
    rw [mutualInfo2_publicYU_mix, hW_id.2, ← hW_eq]
    exact hY_gt
  exact hY'_gt.not_ge (le_publicTradeoff hX'.le)

/-- Strict monotonicity of $G_\epsilon(X, Y)$ on $[0, I(X; Y)]$. -/
theorem strictMonoOn_fullTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    StrictMonoOn (fullTradeoff pXY) (Set.Icc 0 (mutualInfo2 pXY)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  obtain ⟨W₁, hX₁, hY₁⟩ := exists_fullTradeoff_maximizer pXY hε₁.1
  have hY₁_lt : mutualInfo2 (fullYU pXY W₁) < entropy2 (jointSnd pXY) :=
    mutualInfo2_lt_entropy_of_mutualInfo2_lt (hX₁.trans_lt (hlt.trans_le hε₂.2))
  obtain ⟨a, b, hab, hX_eq, hY_gt⟩ :=
    exists_nnreal_mix_of_lt_le (hX₁.trans_lt hlt) hε₂.2 hY₁_lt
  let W_id : Y → PMF Y := fun y ↦ PMF.pure y
  have hW_id := mutualInfo2_id_public pXY
  let W' := fullChannelMix a b hab W₁ (publicToFull W_id)
  have hX' : mutualInfo2 (fullXU pXY W') = ε₂ := by
    rw [mutualInfo2_fullXU_mix, ← publicXU_def, hW_id.1]
    exact hX_eq
  have hY'_gt : fullTradeoff pXY ε₁ < mutualInfo2 (fullYU pXY W') := by
    rw [mutualInfo2_fullYU_mix, ← publicYU_def, hW_id.2, ← hY₁]
    exact hY_gt
  exact hY'_gt.trans_le (le_fullTradeoff hX'.le)

/-- Strict monotonicity of $g_\epsilon(X, Y)$ on $[0, I(X; Y)]$. -/
theorem strictMonoOn_publicTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    StrictMonoOn (publicTradeoff pXY) (Set.Icc 0 (mutualInfo2 pXY)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  obtain ⟨W₁, hX₁, hY₁⟩ := exists_publicTradeoff_maximizer pXY hε₁.1
  have hY₁_lt : mutualInfo2 (publicYU pXY W₁) < entropy2 (jointSnd pXY) := by
    rw [publicYU_def]
    rw [publicXU_def] at hX₁
    exact mutualInfo2_lt_entropy_of_mutualInfo2_lt (hX₁.trans_lt (hlt.trans_le hε₂.2))
  obtain ⟨a, b, hab, hX_eq, hY_gt⟩ :=
    exists_nnreal_mix_of_lt_le (hX₁.trans_lt hlt) hε₂.2 hY₁_lt
  let W_id : Y → PMF Y := fun y ↦ PMF.pure y
  have hW_id := mutualInfo2_id_public pXY
  let W' := publicChannelMix a b hab W₁ W_id
  have hX' : mutualInfo2 (publicXU pXY W') = ε₂ := by
    rw [mutualInfo2_publicXU_mix, hW_id.1]
    exact hX_eq
  have hY'_gt : publicTradeoff pXY ε₁ < mutualInfo2 (publicYU pXY W') := by
    rw [mutualInfo2_publicYU_mix, hW_id.2, ← hY₁]
    exact hY_gt
  exact hY'_gt.trans_le (le_publicTradeoff hX'.le)

/-- Right-endpoint value $G_{I(X; Y)}(X, Y) = H(Y)$. -/
@[simp] lemma fullTradeoff_mutualInfo2 [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    fullTradeoff pXY (mutualInfo2 pXY) = entropy2 (jointSnd pXY) := by
  have hW_id := mutualInfo2_id_public pXY
  refine le_antisymm (fullTradeoff_le_entropy pXY _) ?_
  rw [← hW_id.2, publicYU_def]
  refine le_fullTradeoff ?_
  rw [← publicXU_def]
  exact hW_id.1.le

/-- Right-endpoint value $g_{I(X; Y)}(X, Y) = H(Y)$. -/
@[simp] lemma publicTradeoff_mutualInfo2 [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    publicTradeoff pXY (mutualInfo2 pXY) = entropy2 (jointSnd pXY) := by
  have hW_id := mutualInfo2_id_public pXY
  exact le_antisymm (publicTradeoff_le_entropy pXY _)
    (hW_id.2 ▸ le_publicTradeoff hW_id.1.le)

private lemma condMutualInfo2_le_condEntropy2 [Fintype X] [Fintype Y] {Z : Type*} [Fintype Z]
    (pXYZ : PMF (X × Y × Z)) :
    condMutualInfo2 pXYZ ≤ condEntropy2 (tripleXZ pXYZ) := by
  let e : X × Y × Z ≃ X × (Y × Z) :=
    { toFun := fun t ↦ (t.1, (t.2.1, t.2.2))
      invFun := fun t ↦ (t.1, t.2.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let q : PMF (X × (Y × Z)) := pXYZ.map e
  have h1 : entropy2 q = entropy2 pXYZ := entropy2_map_equiv e pXYZ
  have h2 : jointSnd q = tripleYZ pXYZ := by
    refine pmf_ext_real fun ⟨y, z⟩ ↦ ?_
    rw [pmfReal_jointSnd, pmfReal_tripleYZ]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pmfReal_map_equiv]
    rfl
  have h3 : jointSnd (tripleXZ pXYZ) = tripleZ pXYZ :=
    pmf_ext_real fun z ↦ by
      rw [pmfReal_jointSnd, pmfReal_tripleZ]
      simp_rw [pmfReal_tripleXZ]
  have hq_nn : 0 ≤ condEntropy2 q := condEntropy2_nonneg q
  rw [condEntropy2_def, h1, h2] at hq_nn
  rw [condMutualInfo2_def, condEntropy2_def, h3]
  linarith

/-- Upper line bound $g_\epsilon(X, Y) \le G_\epsilon(X, Y) \le \epsilon + H(Y \mid X)$ for all
$\epsilon \ge 0$. -/
theorem fullTradeoff_le_add_condEntropy [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {ε : ℝ} (hε : 0 ≤ ε) :
    fullTradeoff pXY ε ≤ ε + condEntropy2 (pXY.map Prod.swap) := by
  refine fullTradeoff_le hε fun W hW ↦ ?_
  let pXYU : PMF (X × Y × Fin (Fintype.card (X × Y) + 3)) :=
    (fullJoint pXY W).map fun t ↦ (t.1.1, t.1.2, t.2)
  have hch1 := mutualInfo2_chain_rule pXYU
  have hyu : tripleYZ pXYU = fullYU pXY W := by
    refine pmf_ext_real fun ⟨y, u⟩ ↦ ?_
    let e : (X × Y) × Fin (Fintype.card (X × Y) + 3) ≃
        X × Y × Fin (Fintype.card (X × Y) + 3) :=
      { toFun := fun t ↦ (t.1.1, t.1.2, t.2)
        invFun := fun t ↦ ((t.1, t.2.1), t.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have hp : pXYU = (fullJoint pXY W).map e := rfl
    rw [pmfReal_tripleYZ, pmfReal_fullYU]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp, pmfReal_map_equiv, pmfReal_fullJoint]
    rfl
  rw [hyu] at hch1
  have hle1 : mutualInfo2 (fullYU pXY W) ≤
      mutualInfo2 (pXYU.map fun t ↦ ((t.1, t.2.1), t.2.2)) := by
    linarith [condMutualInfo2_nonneg (pXYU.map fun t ↦ (t.1, t.2.2, t.2.1))]
  let pYXU : PMF (Y × X × Fin (Fintype.card (X × Y) + 3)) :=
    pXYU.map fun t ↦ (t.2.1, t.1, t.2.2)
  have hch2 := mutualInfo2_chain_rule pYXU
  have htot : (pXYU.map fun t ↦ ((t.1, t.2.1), t.2.2)) =
      (pYXU.map fun t ↦ ((t.1, t.2.1), t.2.2)).map
        (Equiv.prodCongr (Equiv.prodComm (α := Y) (β := X)) (Equiv.refl _)) := by
    refine pmf_ext_real fun ⟨⟨x, y⟩, u⟩ ↦ ?_
    rw [pmfReal_map_equiv]
    simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodComm_symm, Equiv.refl_symm]
    let UFin := Fin (Fintype.card (X × Y) + 3)
    let e₀ : (X × Y) × UFin ≃ X × Y × UFin :=
      { toFun := fun t ↦ (t.1.1, t.1.2, t.2)
        invFun := fun t ↦ ((t.1, t.2.1), t.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have h0 : pXYU = (fullJoint pXY W).map e₀ := rfl
    have h1' : (pXYU.map fun t ↦ ((t.1, t.2.1), t.2.2)) = pXYU.map e₀.symm := rfl
    have h1 : (pXYU.map fun t ↦ ((t.1, t.2.1), t.2.2)) = fullJoint pXY W := by
      rw [h1', h0, PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
    let e : (X × Y) × UFin ≃ (Y × X) × UFin :=
      Equiv.prodCongr (Equiv.prodComm X Y) (Equiv.refl _)
    have h2 : (pYXU.map fun t ↦ ((t.1, t.2.1), t.2.2)) = (fullJoint pXY W).map e := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [h1, h2, pmfReal_map_equiv]
    rfl
  rw [htot, mutualInfo2_map_prodCongr] at hle1
  have hxu : tripleYZ pYXU = fullXU pXY W := by
    refine pmf_ext_real fun ⟨x, u⟩ ↦ ?_
    let e : (X × Y) × Fin (Fintype.card (X × Y) + 3) ≃
        Y × X × Fin (Fintype.card (X × Y) + 3) :=
      { toFun := fun t ↦ (t.1.2, t.1.1, t.2)
        invFun := fun t ↦ ((t.2.1, t.1), t.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    have hp : pYXU = (fullJoint pXY W).map e := by
      dsimp only [pYXU, pXYU]
      rw [PMF.map_comp]
      rfl
    rw [pmfReal_tripleYZ, pmfReal_fullXU]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hp, pmfReal_map_equiv, pmfReal_fullJoint]
    rfl
  have hyx : tripleXZ (pYXU.map fun t ↦ (t.1, t.2.2, t.2.1)) = pXY.map Prod.swap := by
    refine pmf_ext_real fun ⟨y, x⟩ ↦ ?_
    have hswap : pXY.map Prod.swap = pXY.map (Equiv.prodComm X Y) := rfl
    rw [pmfReal_tripleXZ, hswap, pmfReal_map_equiv]
    have hinner : ∀ u, pmfReal (pYXU.map fun t ↦ (t.1, t.2.2, t.2.1)) (y, u, x) =
        pmfReal pXY (x, y) * pmfReal (W (x, y)) u := fun u ↦ by
      let e : (X × Y) × Fin (Fintype.card (X × Y) + 3) ≃
          Y × Fin (Fintype.card (X × Y) + 3) × X :=
        { toFun := fun t ↦ (t.1.2, t.2, t.1.1)
          invFun := fun t ↦ ((t.2.2, t.1), t.2.1)
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      have hmap : (pYXU.map fun t ↦ (t.1, t.2.2, t.2.1)) = (fullJoint pXY W).map e := by
        rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [hmap, pmfReal_map_equiv, pmfReal_fullJoint]
      rfl
    simp_rw [hinner, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  have hcm2 := condMutualInfo2_le_condEntropy2 (pYXU.map fun t ↦ (t.1, t.2.2, t.2.1))
  rw [hyx] at hcm2
  rw [hch2, hxu] at hle1
  linarith

/-- Lower line bound: $G_\epsilon(X, Y)$ lies above the segment connecting $(0, G_0(X, Y))$ to
$(I(X; Y), H(Y))$. -/
theorem line_le_fullTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * fullTradeoff pXY 0 + t * entropy2 (jointSnd pXY) ≤
      fullTradeoff pXY (t * mutualInfo2 pXY) := by
  have hconc := (concaveOn_fullTradeoff pXY).2
    ⟨le_rfl, mutualInfo2_nonneg pXY⟩ ⟨mutualInfo2_nonneg pXY, le_rfl⟩
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simpa [smul_eq_mul, fullTradeoff_mutualInfo2] using hconc

/-- Lower line bound: $g_\epsilon(X, Y)$ lies above the segment connecting $(0, g_0(X, Y))$ to
$(I(X; Y), H(Y))$. -/
theorem line_le_publicTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * publicTradeoff pXY 0 + t * entropy2 (jointSnd pXY) ≤
      publicTradeoff pXY (t * mutualInfo2 pXY) := by
  have hconc := (concaveOn_publicTradeoff pXY).2
    ⟨le_rfl, mutualInfo2_nonneg pXY⟩ ⟨mutualInfo2_nonneg pXY, le_rfl⟩
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simpa [smul_eq_mul, publicTradeoff_mutualInfo2] using hconc

/-- Backward-model feasible polytope for full-data perfect privacy: joint PMFs on `X × Y`
preserving the prior marginal $p_X$. -/
@[expose, nolint defsWithUnderscore]
def fullPerfectPrivacyPolytope (pXY : PMF (X × Y)) : Set (PMF (X × Y)) :=
  { q : PMF (X × Y) | jointFst q = jointFst pXY }

/-- Backward-model feasible polytope $\mathbb{S}_{X, Y}$ for public-data perfect privacy: PMFs
$q \in \Delta(\mathcal{Y})$ supported in $\mathrm{supp}(Y)$ with
$\sum_{y : p_Y(y) > 0} p_{X \mid Y}(x \mid y) q(y) = p_X(x)$ for all $x \in \mathcal{X}$. -/
@[expose, nolint defsWithUnderscore]
def publicPerfectPrivacyPolytope [Fintype Y] (pXY : PMF (X × Y)) : Set (PMF Y) :=
  { q : PMF Y | (∀ y : Y, jointSnd pXY y = 0 → q y = 0) ∧
    ∀ x : X, (∑ y : Y, if hy : jointSnd pXY y ≠ 0 then
      pmfReal (condPMF pXY y hy) x * pmfReal q y else 0) = pmfReal (jointFst pXY) x }

/-- Linear-program (backward-model) characterization of $G_0(X, Y)$:
$G_0(X, Y) = H(Y) - \min \sum_i w_i H(q_{i, Y})$ over convex decompositions
$\sum_i w_i q_i = p_{XY}$ with $q_i$ in `fullPerfectPrivacyPolytope pXY`. -/
theorem fullTradeoff_zero_lp [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (q : Fin N → PMF (X × Y)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, q i ∈ fullPerfectPrivacyPolytope pXY) ∧
      (∀ x y, ∑ i, w i * pmfReal (q i) (x, y) = pmfReal pXY (x, y)) ∧
      fullTradeoff pXY 0 = entropy2 (jointSnd pXY) - ∑ i, w i * entropy2 (jointSnd (q i)) ∧
      (∀ (M : ℕ) (w' : Fin M → ℝ) (q' : Fin M → PMF (X × Y)),
        (∀ j, 0 ≤ w' j) → (∑ j, w' j = 1) →
        (∀ j, q' j ∈ fullPerfectPrivacyPolytope pXY) →
        (∀ x y, ∑ j, w' j * pmfReal (q' j) (x, y) = pmfReal pXY (x, y)) →
        ∑ i, w i * entropy2 (jointSnd (q i)) ≤ ∑ j, w' j * entropy2 (jointSnd (q' j))) := by
  classical
  obtain ⟨W, hWX, hWY⟩ := exists_fullTradeoff_maximizer pXY le_rfl
  let N := Fintype.card (X × Y) + 3
  have hW_indep : ∀ x u, pmfReal (fullXU pXY W) (x, u) =
      pmfReal (jointFst pXY) x * pmfReal (fullU pXY W) u := by
    have h0 : mutualInfo2 (fullXU pXY W) = 0 :=
      le_antisymm hWX (mutualInfo2_nonneg _)
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU] at h0
    exact h0
  have hsnd_full : jointSnd (fullJoint pXY W) = fullU pXY W := by
    refine pmf_ext_real fun u ↦ ?_
    rw [pmfReal_jointSnd, pmfReal_fullU, Fintype.sum_prod_type]
    simp_rw [pmfReal_fullJoint]
  let q : Fin N → PMF (X × Y) := fun i ↦
    if hi : fullU pXY W i ≠ 0 then
      condPMF (fullJoint pXY W) i (hsnd_full ▸ hi)
    else pXY
  let w : Fin N → ℝ := fun i ↦ pmfReal (fullU pXY W) i
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ pmfReal_nonneg _ _
  have hw1 : ∑ i, w i = 1 := sum_pmfReal_eq_one _
  have hq_mem : ∀ i, q i ∈ fullPerfectPrivacyPolytope pXY := fun i ↦ by
    by_cases hi : fullU pXY W i = 0
    · simp [q, hi, fullPerfectPrivacyPolytope]
    · simp only [q, dite_eq_left hi, fullPerfectPrivacyPolytope, Set.mem_ofPred_eq]
      refine pmf_ext_real fun x ↦ ?_
      rw [pmfReal_jointFst]
      have hi_pos : 0 < pmfReal (fullU pXY W) i := (pmfReal_pos_iff _ _).2 hi
      have hterm : ∀ y : Y,
          pmfReal (condPMF (fullJoint pXY W) i (hsnd_full ▸ hi)) (x, y) =
            pmfReal pXY (x, y) * pmfReal (W (x, y)) i / pmfReal (fullU pXY W) i := fun y ↦ by
        rw [pmfReal_condPMF, pmfReal_fullJoint, hsnd_full]
      simp_rw [hterm, ← Finset.sum_div, ← pmfReal_fullXU, hW_indep x i,
        mul_div_cancel_right₀ _ hi_pos.ne']
  have hq_mix : ∀ x y, ∑ i, w i * pmfReal (q i) (x, y) = pmfReal pXY (x, y) := fun x y ↦ by
    have hterm : ∀ i : Fin N, w i * pmfReal (q i) (x, y) =
        pmfReal pXY (x, y) * pmfReal (W (x, y)) i := fun i ↦ by
      by_cases hi : fullU pXY W i = 0
      · have hir : pmfReal (fullU pXY W) i = 0 := (pmfReal_eq_zero_iff _ _).2 hi
        have hle : pmfReal pXY (x, y) * pmfReal (W (x, y)) i ≤
            ∑ x' : X, ∑ y' : Y, pmfReal pXY (x', y') * pmfReal (W (x', y')) i :=
          (Finset.single_le_sum (f := fun y' ↦ pmfReal pXY (x, y') * pmfReal (W (x, y')) i)
            (fun y' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
            (Finset.mem_univ y)).trans
            (Finset.single_le_sum
              (f := fun x' ↦ ∑ y' : Y, pmfReal pXY (x', y') * pmfReal (W (x', y')) i)
              (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦
                mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
              (Finset.mem_univ x))
        rw [← pmfReal_fullU, hir] at hle
        have hprod0 : pmfReal pXY (x, y) * pmfReal (W (x, y)) i = 0 :=
          le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
        simp only [w, hir, hprod0, zero_mul]
      · have hir : 0 < pmfReal (fullU pXY W) i := (pmfReal_pos_iff _ _).2 hi
        simp only [w, q, dite_eq_left hi, pmfReal_condPMF, pmfReal_fullJoint, hsnd_full]
        exact mul_div_cancel₀ _ hir.ne'
    simp_rw [hterm, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hval : fullTradeoff pXY 0 =
      entropy2 (jointSnd pXY) - ∑ i, w i * entropy2 (jointSnd (q i)) := by
    rw [← hWY, mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU]
    congr 1
    rw [condEntropy2_fullYU_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : fullU pXY W i = 0
    · have hir : pmfReal (fullU pXY W) i = 0 := (pmfReal_eq_zero_iff _ _).2 hi
      rw [dite_eq_right (not_not.mpr hi)]
      change 0 = w i * entropy2 (jointSnd (q i))
      rw [show w i = pmfReal (fullU pXY W) i from rfl, hir, zero_mul]
    · simp only [w, q, dite_eq_left hi]
      congr 2
      refine pmf_ext_real fun y ↦ ?_
      rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, pmfReal_jointSnd, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pmfReal_condPMF, pmfReal_fullJoint, hsnd_full]
  refine ⟨N, w, q, hw0, hw1, hq_mem, hq_mix, hval, ?_⟩
  intro M w' q' hw'0 hw'1 hq'_mem hq'_mix
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · simp at hw'1
  have hQ_sum : ∑ t : (X × Y) × Fin M, ENNReal.ofReal (w' t.2 * pmfReal (q' t.2) t.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg (hw'0 t.2) (pmfReal_nonneg _ _)]
    have hr : ∑ t : (X × Y) × Fin M, w' t.2 * pmfReal (q' t.2) t.1 = 1 := by
      rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
      exact hw'1
    rw [hr, ENNReal.ofReal_one]
  let Q : PMF ((X × Y) × Fin M) :=
    PMF.ofFintype (fun t ↦ ENNReal.ofReal (w' t.2 * pmfReal (q' t.2) t.1)) hQ_sum
  have hQ_real : ∀ xy j, pmfReal Q (xy, j) = w' j * pmfReal (q' j) xy := fun xy j ↦ by
    rw [pmfReal_def, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (mul_nonneg (hw'0 j) (pmfReal_nonneg _ _))]
  have hQ_fst : jointFst Q = pXY := by
    refine pmf_ext_real fun ⟨x, y⟩ ↦ ?_
    rw [pmfReal_jointFst]
    simp_rw [hQ_real]
    exact hq'_mix x y
  let W' : X × Y → PMF (Fin M) := fun xy ↦
    if hxy : pXY xy ≠ 0 then
      have hQxy : jointFst Q xy ≠ 0 := by rwa [hQ_fst]
      (Q.fiberCond Prod.fst xy (by simpa [jointFst_def] using hQxy)).map Prod.snd
    else PMF.pure ⟨0, hM_pos⟩
  have hfullJoint' : fullJoint pXY W' = Q := by
    refine pmf_ext_real fun ⟨xy, j⟩ ↦ ?_
    rw [pmfReal_fullJoint, hQ_real]
    by_cases hxy : pXY xy = 0
    · have hxy_r : pmfReal pXY xy = 0 := (pmfReal_eq_zero_iff _ _).2 hxy
      have hQ_r : w' j * pmfReal (q' j) xy = 0 := by
        have hle : w' j * pmfReal (q' j) xy ≤ ∑ j' : Fin M, w' j' * pmfReal (q' j') xy :=
          Finset.single_le_sum (fun j' _ ↦ mul_nonneg (hw'0 j') (pmfReal_nonneg _ _))
            (Finset.mem_univ j)
        rw [hq'_mix xy.1 xy.2, hxy_r] at hle
        exact le_antisymm hle (mul_nonneg (hw'0 j) (pmfReal_nonneg _ _))
      rw [hxy_r, zero_mul, hQ_r]
    · have hW' : pmfReal (W' xy) j = (w' j * pmfReal (q' j) xy) / pmfReal pXY xy := by
        have hQxy : jointFst Q xy ≠ 0 := by rwa [hQ_fst]
        simp only [W', dite_eq_left hxy]
        rw [pmfReal_map_snd_fiberCond Q xy hQxy j, hQ_real, hQ_fst]
      rw [hW', mul_div_cancel₀ _ ((pmfReal_pos_iff pXY xy).2 hxy).ne']
  have hU'_real : ∀ j : Fin M, pmfReal (fullU pXY W') j = w' j := fun j ↦ by
    have h1 : fullU pXY W' = jointSnd Q :=
      pmf_ext_real fun k ↦ by
        rw [pmfReal_fullU, pmfReal_jointSnd, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← pmfReal_fullJoint, hfullJoint']
    rw [h1, pmfReal_jointSnd]
    simp_rw [hQ_real, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hW'_indep : mutualInfo2 (fullXU pXY W') = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_fullXU, jointSnd_fullXU]
    intro x j
    rw [hU'_real j, pmfReal_fullXU]
    have h1 : ∀ y, pmfReal pXY (x, y) * pmfReal (W' (x, y)) j = w' j * pmfReal (q' j) (x, y) :=
      fun y ↦ by rw [← pmfReal_fullJoint, hfullJoint', hQ_real]
    simp_rw [h1]
    rw [← Finset.mul_sum, ← pmfReal_jointFst, hq'_mem j, mul_comm]
  have hYU'_ent : condEntropy2 (fullYU pXY W') = ∑ j, w' j * entropy2 (jointSnd (q' j)) := by
    rw [condEntropy2_fullYU_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : fullU pXY W' j = 0
    · have hjr : w' j = 0 := by rw [← hU'_real j]; exact (pmfReal_eq_zero_iff _ _).2 hj
      simp [hj, hjr]
    · have hj_pos : 0 < w' j := by rw [← hU'_real j]; exact (pmfReal_pos_iff _ _).2 hj
      rw [dite_eq_left hj, hU'_real j]
      congr 2
      refine pmf_ext_real fun y ↦ ?_
      rw [pmfReal_condPMF, jointSnd_fullYU, hU'_real j, pmfReal_jointSnd, pmfReal_fullYU]
      have h1 : ∀ x, pmfReal pXY (x, y) * pmfReal (W' (x, y)) j = w' j * pmfReal (q' j) (x, y) :=
        fun x ↦ by rw [← pmfReal_fullJoint, hfullJoint', hQ_real]
      simp_rw [h1]
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hj_pos.ne']
  have hle_G := le_fullTradeoff hW'_indep.le
  rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU, hYU'_ent, hval] at hle_G
  linarith

/-- Linear-program (backward-model) characterization of $g_0(X, Y)$:
$g_0(X, Y) = H(Y) - \min \sum_i w_i H(q_i)$ over convex decompositions
$\sum_i w_i q_i = p_Y$ with $q_i \in \mathbb{S}_{X, Y}$. -/
theorem publicTradeoff_zero_lp [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    ∃ (M : ℕ) (w : Fin M → ℝ) (q : Fin M → PMF Y),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, q i ∈ publicPerfectPrivacyPolytope pXY) ∧
      (∀ y, ∑ i, w i * pmfReal (q i) y = pmfReal (jointSnd pXY) y) ∧
      publicTradeoff pXY 0 = entropy2 (jointSnd pXY) - ∑ i, w i * entropy2 (q i) ∧
      (∀ (K : ℕ) (w' : Fin K → ℝ) (q' : Fin K → PMF Y),
        (∀ j, 0 ≤ w' j) → (∑ j, w' j = 1) →
        (∀ j, q' j ∈ publicPerfectPrivacyPolytope pXY) →
        (∀ y, ∑ j, w' j * pmfReal (q' j) y = pmfReal (jointSnd pXY) y) →
        ∑ i, w i * entropy2 (q i) ≤ ∑ j, w' j * entropy2 (q' j)) := by
  classical
  obtain ⟨W, hWX, hWY⟩ := exists_publicTradeoff_maximizer pXY le_rfl
  let M := Fintype.card Y + 3
  have hW_indep : ∀ x u, pmfReal (publicXU pXY W) (x, u) =
      pmfReal (jointFst pXY) x * pmfReal (publicU pXY W) u := by
    have h0 : mutualInfo2 (publicXU pXY W) = 0 :=
      le_antisymm hWX (mutualInfo2_nonneg _)
    rw [mutualInfo2_eq_zero_iff, jointFst_publicXU, jointSnd_publicXU] at h0
    exact h0
  let q : Fin M → PMF Y := fun i ↦
    if hi : publicU pXY W i ≠ 0 then
      condPMF (publicYU pXY W) i (by simpa [jointSnd_publicYU] using hi)
    else jointSnd pXY
  let w : Fin M → ℝ := fun i ↦ pmfReal (publicU pXY W) i
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ pmfReal_nonneg _ _
  have hw1 : ∑ i, w i = 1 := sum_pmfReal_eq_one _
  have hq_mem : ∀ i, q i ∈ publicPerfectPrivacyPolytope pXY := fun i ↦ by
    by_cases hi : publicU pXY W i = 0
    · have hqi : q i = jointSnd pXY := dite_eq_right (not_not.mpr hi)
      simp only [publicPerfectPrivacyPolytope, Set.mem_ofPred_eq, hqi]
      refine ⟨fun y hy ↦ hy, fun x ↦ ?_⟩
      rw [pmfReal_jointFst pXY x]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : jointSnd pXY y = 0
      · rw [dite_eq_right (not_not.mpr hy), pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x]
      · rw [dite_eq_left hy, pmfReal_condPMF,
          div_mul_cancel₀ _ ((pmfReal_pos_iff _ _).2 hy).ne']
    · simp only [q, dite_eq_left hi, publicPerfectPrivacyPolytope, Set.mem_ofPred_eq]
      have hi_pos : 0 < pmfReal (publicU pXY W) i := (pmfReal_pos_iff _ _).2 hi
      refine ⟨fun y hy ↦ ?_, fun x ↦ ?_⟩
      · rw [← pmfReal_eq_zero_iff, pmfReal_condPMF, pmfReal_publicYU,
          (pmfReal_eq_zero_iff _ _).2 hy, zero_mul, zero_div]
      · have hterm : ∀ y : Y,
            (if hy : jointSnd pXY y ≠ 0 then
              pmfReal (condPMF pXY y hy) x *
                pmfReal (condPMF (publicYU pXY W) i (by simpa [jointSnd_publicYU] using hi)) y
            else 0) = pmfReal pXY (x, y) * pmfReal (W y) i / pmfReal (publicU pXY W) i := fun y ↦ by
          rw [pmfReal_condPMF, pmfReal_publicYU, jointSnd_publicYU]
          by_cases hy : jointSnd pXY y = 0
          · rw [dite_eq_right (not_not.mpr hy),
              pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x, zero_mul, zero_div]
          · have hyr : pmfReal (jointSnd pXY) y ≠ 0 := ((pmfReal_pos_iff _ _).2 hy).ne'
            rw [dite_eq_left hy, pmfReal_condPMF]
            field_simp
        simp_rw [hterm, ← Finset.sum_div, ← pmfReal_publicXU, hW_indep x i,
          mul_div_cancel_right₀ _ hi_pos.ne']
  have hq_mix : ∀ y, ∑ i, w i * pmfReal (q i) y = pmfReal (jointSnd pXY) y := fun y ↦ by
    have hterm : ∀ i : Fin M, w i * pmfReal (q i) y =
        pmfReal (jointSnd pXY) y * pmfReal (W y) i := fun i ↦ by
      by_cases hi : publicU pXY W i = 0
      · have hir : pmfReal (publicU pXY W) i = 0 := (pmfReal_eq_zero_iff _ _).2 hi
        have hle : pmfReal (jointSnd pXY) y * pmfReal (W y) i ≤
            ∑ y' : Y, pmfReal (jointSnd pXY) y' * pmfReal (W y') i :=
          Finset.single_le_sum (f := fun y' ↦ pmfReal (jointSnd pXY) y' * pmfReal (W y') i)
            (fun y' _ ↦ mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
            (Finset.mem_univ y)
        rw [← pmfReal_publicU, hir] at hle
        have hprod0 : pmfReal (jointSnd pXY) y * pmfReal (W y) i = 0 :=
          le_antisymm hle (mul_nonneg (pmfReal_nonneg _ _) (pmfReal_nonneg _ _))
        simp only [w, hir, hprod0, zero_mul]
      · have hir : 0 < pmfReal (publicU pXY W) i := (pmfReal_pos_iff _ _).2 hi
        simp only [w, q, dite_eq_left hi, pmfReal_condPMF, pmfReal_publicYU, jointSnd_publicYU,
          mul_div_cancel₀ _ hir.ne']
    simp_rw [hterm, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hval : publicTradeoff pXY 0 = entropy2 (jointSnd pXY) - ∑ i, w i * entropy2 (q i) := by
    rw [← hWY, mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU, condEntropy2_publicYU_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : publicU pXY W i = 0
    · have hir : pmfReal (publicU pXY W) i = 0 := (pmfReal_eq_zero_iff _ _).2 hi
      rw [dite_eq_right (not_not.mpr hi)]
      change 0 = w i * entropy2 (q i)
      rw [show w i = pmfReal (publicU pXY W) i from rfl, hir, zero_mul]
    · simp only [w, q, dite_eq_left hi]
  refine ⟨M, w, q, hw0, hw1, hq_mem, hq_mix, hval, ?_⟩
  intro K w' q' hw'0 hw'1 hq'_mem hq'_mix
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp at hw'1
  have hQ_sum : ∑ t : Y × Fin K, ENNReal.ofReal (w' t.2 * pmfReal (q' t.2) t.1) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg (hw'0 t.2) (pmfReal_nonneg _ _)]
    have hr : ∑ t : Y × Fin K, w' t.2 * pmfReal (q' t.2) t.1 = 1 := by
      rw [Fintype.sum_prod_type_right]
      simp_rw [← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
      exact hw'1
    rw [hr, ENNReal.ofReal_one]
  let Q : PMF (Y × Fin K) :=
    PMF.ofFintype (fun t ↦ ENNReal.ofReal (w' t.2 * pmfReal (q' t.2) t.1)) hQ_sum
  have hQ_real : ∀ y j, pmfReal Q (y, j) = w' j * pmfReal (q' j) y := fun y j ↦ by
    rw [pmfReal_def, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (mul_nonneg (hw'0 j) (pmfReal_nonneg _ _))]
  have hQ_fst : jointFst Q = jointSnd pXY := by
    refine pmf_ext_real fun y ↦ ?_
    rw [pmfReal_jointFst]
    simp_rw [hQ_real]
    exact hq'_mix y
  let W' : Y → PMF (Fin K) := fun y ↦
    if hy : jointSnd pXY y ≠ 0 then
      have hQy : jointFst Q y ≠ 0 := by rwa [hQ_fst]
      (Q.fiberCond Prod.fst y (by simpa [jointFst_def] using hQy)).map Prod.snd
    else PMF.pure ⟨0, hK_pos⟩
  have hpublicYU' : publicYU pXY W' = Q := by
    refine pmf_ext_real fun ⟨y, j⟩ ↦ ?_
    rw [pmfReal_publicYU, hQ_real]
    by_cases hy : jointSnd pXY y = 0
    · have hy_r : pmfReal (jointSnd pXY) y = 0 := (pmfReal_eq_zero_iff _ _).2 hy
      have hQ_r : w' j * pmfReal (q' j) y = 0 := by
        have hq0 : pmfReal (q' j) y = 0 := (pmfReal_eq_zero_iff _ _).2 ((hq'_mem j).1 y hy)
        rw [hq0, mul_zero]
      rw [hy_r, zero_mul, hQ_r]
    · have hW' : pmfReal (W' y) j = (w' j * pmfReal (q' j) y) / pmfReal (jointSnd pXY) y := by
        have hQy : jointFst Q y ≠ 0 := by rwa [hQ_fst]
        simp only [W', dite_eq_left hy]
        rw [pmfReal_map_snd_fiberCond Q y hQy j, hQ_real, hQ_fst]
      rw [hW', mul_div_cancel₀ _ ((pmfReal_pos_iff (jointSnd pXY) y).2 hy).ne']
  have hU'_real : ∀ j : Fin K, pmfReal (publicU pXY W') j = w' j := fun j ↦ by
    have h1 : publicU pXY W' = jointSnd Q := by rw [← jointSnd_publicYU pXY W', hpublicYU']
    rw [h1, pmfReal_jointSnd]
    simp_rw [hQ_real, ← Finset.mul_sum, sum_pmfReal_eq_one, mul_one]
  have hW'_indep : mutualInfo2 (publicXU pXY W') = 0 := by
    rw [mutualInfo2_eq_zero_iff, jointFst_publicXU, jointSnd_publicXU]
    intro x j
    rw [hU'_real j, pmfReal_publicXU, ← (hq'_mem j).2 x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : jointSnd pXY y = 0
    · simp [hy, pmfReal_eq_zero_of_jointSnd_eq_zero pXY hy x]
    · have hprod : pmfReal (jointSnd pXY) y * pmfReal (W' y) j = w' j * pmfReal (q' j) y := by
        rw [← pmfReal_publicYU, hpublicYU', hQ_real]
      have hyr : pmfReal (jointSnd pXY) y ≠ 0 := ((pmfReal_pos_iff _ _).2 hy).ne'
      rw [dite_eq_left hy, pmfReal_condPMF]
      calc pmfReal pXY (x, y) * pmfReal (W' y) j
          = (pmfReal pXY (x, y) / pmfReal (jointSnd pXY) y) *
              (pmfReal (jointSnd pXY) y * pmfReal (W' y) j) := by field_simp
        _ = (pmfReal pXY (x, y) / pmfReal (jointSnd pXY) y) * (w' j * pmfReal (q' j) y) := by
              rw [hprod]
        _ = (pmfReal pXY (x, y) / pmfReal (jointSnd pXY) y) * pmfReal (q' j) y * w' j := by ring
  have hYU'_ent : condEntropy2 (publicYU pXY W') = ∑ j, w' j * entropy2 (q' j) := by
    rw [condEntropy2_publicYU_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : publicU pXY W' j = 0
    · have hjr : w' j = 0 := by rw [← hU'_real j]; exact (pmfReal_eq_zero_iff _ _).2 hj
      simp [hj, hjr]
    · have hj_pos : 0 < w' j := by rw [← hU'_real j]; exact (pmfReal_pos_iff _ _).2 hj
      rw [dite_eq_left hj, hU'_real j]
      congr 2
      refine pmf_ext_real fun y ↦ ?_
      rw [pmfReal_condPMF, jointSnd_publicYU, hU'_real j, hpublicYU', hQ_real,
        mul_div_cancel_left₀ _ hj_pos.ne']
  have hle_g := le_publicTradeoff hW'_indep.le
  rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_publicYU, hYU'_ent, hval] at hle_g
  linarith

end Remark1

/-! ### Upper Concave Envelope Achievability (`Remark 2`, `Footnote 4`) -/

section EnvelopeAchievability

variable {X Y U : Type*}

/-- Achievability predicate on the U-P plane under full data observation. -/
@[nolint defsWithUnderscore]
def IsFullAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (P : ℝ × ℝ) : Prop :=
  ∃ W : X × Y → PMF (Fin (Fintype.card (X × Y) + 3)),
    mutualInfo2 (fullXU pXY W) = P.1 ∧ mutualInfo2 (fullYU pXY W) = P.2

/-- Achievability predicate on the U-P plane under public data observation. -/
@[nolint defsWithUnderscore]
def IsPublicAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) (P : ℝ × ℝ) : Prop :=
  ∃ W : Y → PMF (Fin (Fintype.card Y + 3)),
    mutualInfo2 (publicXU pXY W) = P.1 ∧ mutualInfo2 (publicYU pXY W) = P.2

/-- Any full-data mechanism `W : X × Y → PMF U` on any finite alphabet `U` witnesses
`IsFullAchievable pXY (I(X; U), I(Y; U))`. -/
lemma isFullAchievable_of_channel [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : X × Y → PMF U) :
    IsFullAchievable pXY (mutualInfo2 (fullXU pXY W), mutualInfo2 (fullYU pXY W)) :=
  exists_fullChannel_fin_card pXY W

/-- Any public-data mechanism `W : Y → PMF U` on any finite alphabet `U` witnesses
`IsPublicAchievable pXY (I(X; U), I(Y; U))`. -/
lemma isPublicAchievable_of_channel [Fintype X] [Fintype Y] [Fintype U]
    (pXY : PMF (X × Y)) (W : Y → PMF U) :
    IsPublicAchievable pXY (mutualInfo2 (publicXU pXY W), mutualInfo2 (publicYU pXY W)) :=
  exists_publicChannel_fin_card pXY W

/-- Every achievable point `(P_x, P_y)` in the full-data model satisfies $0 \le P_x$ and
$P_y \le G_{P_x}(X, Y)$. -/
lemma isFullAchievable_le_tradeoff [Fintype X] [Fintype Y] {pXY : PMF (X × Y)} {P : ℝ × ℝ}
    (hP : IsFullAchievable pXY P) :
    0 ≤ P.1 ∧ P.2 ≤ fullTradeoff pXY P.1 := by
  obtain ⟨W, h1, h2⟩ := hP
  exact ⟨h1 ▸ mutualInfo2_nonneg _, h2 ▸ le_fullTradeoff h1.le⟩

/-- Every achievable point `(P_x, P_y)` in the public-data model satisfies $0 \le P_x$ and
$P_y \le g_{P_x}(X, Y)$. -/
lemma isPublicAchievable_le_tradeoff [Fintype X] [Fintype Y] {pXY : PMF (X × Y)} {P : ℝ × ℝ}
    (hP : IsPublicAchievable pXY P) :
    0 ≤ P.1 ∧ P.2 ≤ publicTradeoff pXY P.1 := by
  obtain ⟨W, h1, h2⟩ := hP
  exact ⟨h1 ▸ mutualInfo2_nonneg _, h2 ▸ le_publicTradeoff h1.le⟩

/-- The rightmost point $(I(X; Y), H(Y))$ is achievable in the public-data model. -/
lemma rightmost_isPublicAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    IsPublicAchievable pXY (mutualInfo2 pXY, entropy2 (jointSnd pXY)) := by
  rcases mutualInfo2_id_public pXY with ⟨hW1, hW2⟩
  rw [← hW1, ← hW2]
  exact isPublicAchievable_of_channel pXY (fun y : Y ↦ PMF.pure y)

/-- The rightmost point $(I(X; Y), H(Y))$ is achievable in the full-data model. -/
lemma rightmost_isFullAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    IsFullAchievable pXY (mutualInfo2 pXY, entropy2 (jointSnd pXY)) := by
  rcases mutualInfo2_id_public pXY with ⟨hW1, hW2⟩
  have h := isFullAchievable_of_channel pXY (publicToFull (fun y : Y ↦ PMF.pure y))
  rwa [← publicXU_def, ← publicYU_def, hW1, hW2] at h

private lemma convex_of_nnreal (S : Set (ℝ × ℝ))
    (hS : ∀ {a b : ℝ≥0}, a + b = 1 → ∀ {P₁ P₂ : ℝ × ℝ}, P₁ ∈ S → P₂ ∈ S →
      ((a : ℝ) • P₁ + (b : ℝ) • P₂) ∈ S) :
    Convex ℝ S :=
  fun _ hP₁ _ hP₂ a b ha hb hab ↦
    hS (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Subtype.ext hab) hP₁ hP₂

/-- Convexity of the set of full-data achievable points on the U-P plane. -/
lemma convex_isFullAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    Convex ℝ { P : ℝ × ℝ | IsFullAchievable pXY P } := by
  refine convex_of_nnreal _ fun {a b} hab {P₁ P₂} ⟨W₁, hX₁, hY₁⟩ ⟨W₂, hX₂, hY₂⟩ ↦ ?_
  let W := fullChannelMix a b hab W₁ W₂
  have hX : mutualInfo2 (fullXU pXY W) = ((a : ℝ) • P₁ + (b : ℝ) • P₂).1 := by
    rw [mutualInfo2_fullXU_mix, hX₁, hX₂]
    rfl
  have hY : mutualInfo2 (fullYU pXY W) = ((a : ℝ) • P₁ + (b : ℝ) • P₂).2 := by
    rw [mutualInfo2_fullYU_mix, hY₁, hY₂]
    rfl
  obtain ⟨W', hW'X, hW'Y⟩ := isFullAchievable_of_channel pXY W
  exact ⟨W', hW'X.trans hX, hW'Y.trans hY⟩

/-- Convexity of the set of public-data achievable points on the U-P plane. -/
lemma convex_isPublicAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y)) :
    Convex ℝ { P : ℝ × ℝ | IsPublicAchievable pXY P } := by
  refine convex_of_nnreal _ fun {a b} hab {P₁ P₂} ⟨W₁, hX₁, hY₁⟩ ⟨W₂, hX₂, hY₂⟩ ↦ ?_
  let W := publicChannelMix a b hab W₁ W₂
  have hX : mutualInfo2 (publicXU pXY W) = ((a : ℝ) • P₁ + (b : ℝ) • P₂).1 := by
    rw [mutualInfo2_publicXU_mix, hX₁, hX₂]
    rfl
  have hY : mutualInfo2 (publicYU pXY W) = ((a : ℝ) • P₁ + (b : ℝ) • P₂).2 := by
    rw [mutualInfo2_publicYU_mix, hY₁, hY₂]
    rfl
  obtain ⟨W', hW'X, hW'Y⟩ := isPublicAchievable_of_channel pXY W
  exact ⟨W', hW'X.trans hX, hW'Y.trans hY⟩

/-- Achievability of the upper concave envelope under full observation: if every point in a
nonempty finite set $\mathcal{P} \subset \mathbb{R}^2$ is full-data achievable, then for every
$\epsilon \in [\min p_x, \max p_x]$, the point $(\epsilon, \mathrm{uce}_{[\mathcal{P}]}(\epsilon))$
is achievable and $\mathrm{uce}_{[\mathcal{P}]}(\epsilon) \le G_\epsilon(X, Y)$. -/
theorem upperConcaveEnvelope_fullAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {P : Finset (ℝ × ℝ)} (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, IsFullAchievable pXY p)
    {ε : ℝ} (hε : ε ∈ Set.Icc ((P.image Prod.fst).min' (hP_ne.image Prod.fst))
      ((P.image Prod.fst).max' (hP_ne.image Prod.fst))) :
    IsFullAchievable pXY (ε, upperConcaveEnvelope P ε) ∧
      upperConcaveEnvelope P ε ≤ fullTradeoff pXY ε := by
  have hmem := mem_convexHull_upperConcaveEnvelope hP_ne hε
  have hsub : (P : Set (ℝ × ℝ)) ⊆ { p : ℝ × ℝ | IsFullAchievable pXY p } := hP
  have hach : IsFullAchievable pXY (ε, upperConcaveEnvelope P ε) :=
    convexHull_min hsub (convex_isFullAchievable pXY) hmem
  exact ⟨hach, (isFullAchievable_le_tradeoff hach).2⟩

/-- Lower bound on $G_\epsilon(X, Y)$ by the upper concave envelope: if every point
$(p_x, p_y) \in \mathcal{P}$ satisfies $0 \le p_x$ and $p_y \le G_{p_x}(X, Y)$, then
$\mathrm{uce}_{[\mathcal{P}]}(\epsilon) \le G_\epsilon(X, Y)$ for all
$\epsilon \in [\min p_x, \max p_x]$. -/
theorem upperConcaveEnvelope_le_fullTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {P : Finset (ℝ × ℝ)} (hP_ne : P.Nonempty)
    (hP : ∀ p ∈ P, 0 ≤ p.1 ∧ p.2 ≤ fullTradeoff pXY p.1)
    {ε : ℝ} (hε : ε ∈ Set.Icc ((P.image Prod.fst).min' (hP_ne.image Prod.fst))
      ((P.image Prod.fst).max' (hP_ne.image Prod.fst))) :
    upperConcaveEnvelope P ε ≤ fullTradeoff pXY ε := by
  let xmin := (P.image Prod.fst).min' (hP_ne.image Prod.fst)
  let xmax := (P.image Prod.fst).max' (hP_ne.image Prod.fst)
  have hsub : Set.Icc xmin xmax ⊆ Set.Ici 0 := by
    intro x hx
    obtain ⟨p, hp, hp1⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (P.image Prod.fst) (hP_ne.image Prod.fst))
    exact (hP p hp).1.trans (hp1 ▸ hx.1)
  exact upperConcaveEnvelope_le_of_concaveOn hP_ne
    ((concaveOn_fullTradeoff_Ici pXY).subset hsub (convex_Icc xmin xmax))
    (fun p hp ↦ (hP p hp).2) hε

/-- Achievability of the upper concave envelope under public observation: if every point in
$\mathcal{P}$ is public-data achievable, then $(\epsilon, \mathrm{uce}_{[\mathcal{P}]}(\epsilon))$
is public-data achievable and $\mathrm{uce}_{[\mathcal{P}]}(\epsilon) \le g_\epsilon(X, Y)$. -/
theorem upperConcaveEnvelope_publicAchievable [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {P : Finset (ℝ × ℝ)} (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, IsPublicAchievable pXY p)
    {ε : ℝ} (hε : ε ∈ Set.Icc ((P.image Prod.fst).min' (hP_ne.image Prod.fst))
      ((P.image Prod.fst).max' (hP_ne.image Prod.fst))) :
    IsPublicAchievable pXY (ε, upperConcaveEnvelope P ε) ∧
      upperConcaveEnvelope P ε ≤ publicTradeoff pXY ε := by
  have hmem := mem_convexHull_upperConcaveEnvelope hP_ne hε
  have hsub : (P : Set (ℝ × ℝ)) ⊆ { p : ℝ × ℝ | IsPublicAchievable pXY p } := hP
  have hach : IsPublicAchievable pXY (ε, upperConcaveEnvelope P ε) :=
    convexHull_min hsub (convex_isPublicAchievable pXY) hmem
  exact ⟨hach, (isPublicAchievable_le_tradeoff hach).2⟩

/-- Lower bound on $g_\epsilon(X, Y)$ by the upper concave envelope: if every point
$(p_x, p_y) \in \mathcal{P}$ satisfies $0 \le p_x$ and $p_y \le g_{p_x}(X, Y)$, then
$\mathrm{uce}_{[\mathcal{P}]}(\epsilon) \le g_\epsilon(X, Y)$ for all
$\epsilon \in [\min p_x, \max p_x]$. -/
theorem upperConcaveEnvelope_le_publicTradeoff [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {P : Finset (ℝ × ℝ)} (hP_ne : P.Nonempty)
    (hP : ∀ p ∈ P, 0 ≤ p.1 ∧ p.2 ≤ publicTradeoff pXY p.1)
    {ε : ℝ} (hε : ε ∈ Set.Icc ((P.image Prod.fst).min' (hP_ne.image Prod.fst))
      ((P.image Prod.fst).max' (hP_ne.image Prod.fst))) :
    upperConcaveEnvelope P ε ≤ publicTradeoff pXY ε := by
  let xmin := (P.image Prod.fst).min' (hP_ne.image Prod.fst)
  let xmax := (P.image Prod.fst).max' (hP_ne.image Prod.fst)
  have hsub : Set.Icc xmin xmax ⊆ Set.Ici 0 := by
    intro x hx
    obtain ⟨p, hp, hp1⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (P.image Prod.fst) (hP_ne.image Prod.fst))
    exact (hP p hp).1.trans (hp1 ▸ hx.1)
  exact upperConcaveEnvelope_le_of_concaveOn hP_ne
    ((concaveOn_publicTradeoff_Ici pXY).subset hsub (convex_Icc xmin xmax))
    (fun p hp ↦ (hP p hp).2) hε

/-- Monotonicity of $\mathrm{uce}_{[\mathcal{P}]}(\epsilon)$ when $(I(X; Y), H(Y)) \in \mathcal{P}$
and every point in $\mathcal{P}$ is dominated by $(I(X; Y), H(Y))$. -/
theorem monotoneOn_upperConcaveEnvelope_of_mem_right [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {P : Finset (ℝ × ℝ)} (hR_mem : (mutualInfo2 pXY, entropy2 (jointSnd pXY)) ∈ P)
    (hP_le : ∀ p ∈ P, p.1 ≤ mutualInfo2 pXY ∧ p.2 ≤ entropy2 (jointSnd pXY)) :
    MonotoneOn (upperConcaveEnvelope P)
      (Set.Icc ((P.image Prod.fst).min' (Finset.image_nonempty.mpr ⟨_, hR_mem⟩))
        ((P.image Prod.fst).max' (Finset.image_nonempty.mpr ⟨_, hR_mem⟩))) := by
  have hP_ne : P.Nonempty := ⟨_, hR_mem⟩
  let xmin := (P.image Prod.fst).min' (hP_ne.image Prod.fst)
  let xmax := (P.image Prod.fst).max' (hP_ne.image Prod.fst)
  have hmax_eq : xmax = mutualInfo2 pXY := by
    refine le_antisymm
      (Finset.max'_le (P.image Prod.fst) (hP_ne.image Prod.fst) (mutualInfo2 pXY) fun x hx ↦ ?_)
      (Finset.le_max' (P.image Prod.fst) (mutualInfo2 pXY)
        (Finset.mem_image_of_mem Prod.fst hR_mem))
    obtain ⟨p, hp, hp1⟩ := Finset.mem_image.mp hx
    exact hp1 ▸ (hP_le p hp).1
  have huce_le : ∀ x ∈ Set.Icc xmin xmax,
      upperConcaveEnvelope P x ≤ entropy2 (jointSnd pXY) := by
    intro x hx
    exact upperConcaveEnvelope_le_of_concaveOn hP_ne
      (concaveOn_const (entropy2 (jointSnd pXY)) (convex_Icc xmin xmax))
      (fun p hp ↦ (hP_le p hp).2) hx
  have huce_max : upperConcaveEnvelope P xmax = entropy2 (jointSnd pXY) := by
    have h1 := huce_le xmax ⟨Finset.min'_le_max' (P.image Prod.fst) (hP_ne.image Prod.fst), le_rfl⟩
    have h2 : entropy2 (jointSnd pXY) ≤ upperConcaveEnvelope P xmax := by
      simpa [hmax_eq] using le_upperConcaveEnvelope_of_mem hR_mem
    exact le_antisymm h1 h2
  intro x₁ hx₁ x₂ hx₂ hx_le
  rcases eq_or_lt_of_le hx₁.2 with rfl | hx₁_lt
  · have : x₂ = xmax := le_antisymm hx₂.2 hx_le
    subst this
    exact le_rfl
  · have hdenom : 0 < xmax - x₁ := sub_pos.mpr hx₁_lt
    let t : ℝ := (x₂ - x₁) / (xmax - x₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx_le) hdenom.le
    have ht1 : t ≤ 1 := (div_le_one hdenom).mpr (sub_le_sub_right hx₂.2 x₁)
    have hcomb : (1 - t) • x₁ + t • xmax = x₂ := by
      dsimp [t]; field_simp; ring
    have hconc := (concaveOn_upperConcaveEnvelope hP_ne).2
      hx₁ ⟨Finset.min'_le_max' (P.image Prod.fst) (hP_ne.image Prod.fst), le_rfl⟩
      (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul, huce_max] at hconc
    have h1 : upperConcaveEnvelope P x₁ ≤ entropy2 (jointSnd pXY) := huce_le x₁ hx₁
    nlinarith

end EnvelopeAchievability

end Papers.arxiv_2301_11754
