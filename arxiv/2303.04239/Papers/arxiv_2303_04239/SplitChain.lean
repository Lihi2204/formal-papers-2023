module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher DuPre, "Yet Another
   Quantitative Harris Theorem", arXiv:2303.04239v1, https://arxiv.org/abs/2303.04239v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04239.TransferTools

/-!
# Split-Chain Constants and Return-Time Moment Transfers (`arXiv:2303.04239`)

Formalization of the split-chain moment transfer steps in Appendix C (L217–254 and L304–310) of
Christopher DuPre, *Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* Effective split-chain constants `harrisURate`, `harrisUConst`, `harrisAlphaPetiteConst`,
  `harrisSplitRate`, `harrisSplitConst`, and `splitAtomReturnStepBound`.
* Transfer `C → U` lifted to `U₀₁ = splitSmallSet U` (`lintegral_weightedReturnSum_U_le`,
  `mul_lintegral_weightedEntrySum_U_le`, `lintegral_weightedReturnSum_splitSmallSet_le`).
* Transfer `U₀₁ → α = splitAtom U` (`splitMeasure_splitAtom`, `isQuantPetite_splitAtom`,
  `splitReturnAtom_moment_bound`, `splitReturnAtom_untop_integrable_le`).
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Effective Split-Chain Constants -/

section SplitConstants

/-- Effective exponent `r_U ∈ (1, mainCorDriftRate lam b c (max M_C 0) N₀)` for `C → U`. -/
def harrisURate (lam b c M_C : ℝ) (N₀ : ℕ) : ℝ :=
  (1 + mainCorDriftRate lam b c (max M_C 0) N₀) / 2

/-- Definitional unfolding of `harrisURate`. -/
theorem harrisURate_def (lam b c M_C : ℝ) (N₀ : ℕ) :
    harrisURate lam b c M_C N₀ = (1 + mainCorDriftRate lam b c (max M_C 0) N₀) / 2 := by rfl

/-- Effective global `τ_U`-sum constant `D_U` from `mainCor_of_drift` at `harrisURate`. -/
def harrisUConst (lam b c M_C : ℝ) (N₀ : ℕ) : ℝ :=
  mainCorDriftConst lam b c (max M_C 0) N₀ (harrisURate lam b c M_C N₀)

/-- Definitional unfolding of `harrisUConst`. -/
theorem harrisUConst_def (lam b c M_C : ℝ) (N₀ : ℕ) :
    harrisUConst lam b c M_C N₀ =
      mainCorDriftConst lam b c (max M_C 0) N₀ (harrisURate lam b c M_C N₀) := by rfl

/-- Quantitative petiteness constant `(δ / (2 - δ)) * (δ / 2)` for `U₀₁ → α` (L248–253). -/
def harrisAlphaPetiteConst (δ : ℝ) : ℝ := (δ / (2 - δ)) * (δ / 2)

/-- Definitional unfolding of `harrisAlphaPetiteConst`. -/
theorem harrisAlphaPetiteConst_def (δ : ℝ) :
    harrisAlphaPetiteConst δ = (δ / (2 - δ)) * (δ / 2) := by rfl

/-- Effective exponent `r_α` for the split chain `U₀₁ → α = splitAtom U`. -/
def harrisSplitRate (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  (1 + mainCorRate (harrisURate lam b c M_C N₀)
    ((1 + 2 * harrisUConst lam b c M_C N₀) * max M_U 1) (harrisAlphaPetiteConst δ) 1) / 2

/-- Definitional unfolding of `harrisSplitRate`. -/
theorem harrisSplitRate_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    harrisSplitRate δ lam b c M_U M_C N₀ =
      (1 + mainCorRate (harrisURate lam b c M_C N₀)
        ((1 + 2 * harrisUConst lam b c M_C N₀) * max M_U 1)
        (harrisAlphaPetiteConst δ) 1) / 2 := by rfl

/-- Effective global `τ_α`-sum constant `D_α` from `mainCor_global` at `harrisSplitRate`. -/
def harrisSplitConst (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  mainCorConst ((1 + 2 * harrisUConst lam b c M_C N₀) * max M_U 1)
    (1 + 2 * harrisUConst lam b c M_C N₀)
    (harrisAlphaPetiteConst δ) 1 (harrisSplitRate δ lam b c M_U M_C N₀)

/-- Definitional unfolding of `harrisSplitConst`. -/
theorem harrisSplitConst_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    harrisSplitConst δ lam b c M_U M_C N₀ =
      mainCorConst ((1 + 2 * harrisUConst lam b c M_C N₀) * max M_U 1)
        (1 + 2 * harrisUConst lam b c M_C N₀)
        (harrisAlphaPetiteConst δ) 1 (harrisSplitRate δ lam b c M_U M_C N₀) := by rfl

/-- Effective upper bound multiplier for `∑_{n=1}^{τ_α} V̂(ω n) r_α^n` (Appendix C, L306–307). -/
def splitAtomReturnStepBound (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  max M_U 1 *
      (1 + (harrisSplitRate δ lam b c M_U M_C N₀ - 1) * harrisSplitConst δ lam b c M_U M_C N₀) +
    harrisSplitConst δ lam b c M_U M_C N₀

/-- Definitional unfolding of `splitAtomReturnStepBound`. -/
theorem splitAtomReturnStepBound_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    splitAtomReturnStepBound δ lam b c M_U M_C N₀ =
      max M_U 1 *
          (1 + (harrisSplitRate δ lam b c M_U M_C N₀ - 1) *
            harrisSplitConst δ lam b c M_U M_C N₀) +
        harrisSplitConst δ lam b c M_U M_C N₀ := by rfl

/-- Strict lower bound `1 < harrisURate lam b c M_C N₀`. -/
theorem one_lt_harrisURate {lam b c M_C : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) : 1 < harrisURate lam b c M_C N₀ := by
  have := one_lt_mainCorDriftRate hlam0 hlam1 b hc (max M_C 0) hN₀; rw [harrisURate_def]; linarith

/-- Strict upper bound `harrisURate lam b c M_C N₀ < mainCorDriftRate lam b c (max M_C 0) N₀`. -/
theorem harrisURate_lt_mainCorDriftRate {lam b c M_C : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    harrisURate lam b c M_C N₀ < mainCorDriftRate lam b c (max M_C 0) N₀ := by
  have := one_lt_mainCorDriftRate hlam0 hlam1 b hc (max M_C 0) hN₀; rw [harrisURate_def]; linarith

/-- Nonnegativity of `harrisUConst`. -/
theorem harrisUConst_nonneg {lam b c M_C : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hb : 0 ≤ b) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    0 ≤ harrisUConst lam b c M_C N₀ := by
  rw [harrisUConst_def, mainCorDriftConst_def]
  refine mainCorConst_nonneg (r₁ := mainCorDriftR1 lam) hc hN₀
    (mainCorDriftM1_nonneg hlam0 hlam1 hb)
    (one_lt_harrisURate (b := b) (M_C := M_C) hlam0 hlam1 hc hN₀) ?_
  rw [← mainCorDriftRate_def]; exact harrisURate_lt_mainCorDriftRate hlam0 hlam1 hc hN₀

/-- Positivity of `harrisAlphaPetiteConst δ` for `0 < δ ≤ 1`. -/
theorem harrisAlphaPetiteConst_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < harrisAlphaPetiteConst δ := by
  rw [harrisAlphaPetiteConst_def]
  have h2 : 0 < 2 - δ := by linarith
  positivity

/-- Upper bound `harrisAlphaPetiteConst δ ≤ δ / 2` for `0 < δ ≤ 1`. -/
theorem harrisAlphaPetiteConst_le_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    harrisAlphaPetiteConst δ ≤ δ / 2 := by
  rw [harrisAlphaPetiteConst_def]
  have hle1 : δ / (2 - δ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); nlinarith

/-- Strict lower bound `1 < harrisSplitRate δ lam b c M_U M_C N₀`. -/
theorem one_lt_harrisSplitRate {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    1 < harrisSplitRate δ lam b c M_U M_C N₀ := by
  have := one_lt_mainCorRate (r₁ := harrisURate lam b c M_C N₀)
    (M₀ := (1 + 2 * harrisUConst lam b c M_C N₀) * max M_U 1)
    (one_lt_harrisURate (b := b) (M_C := M_C) hlam0 hlam1 hc hN₀)
    (harrisAlphaPetiteConst_pos hδ0 hδ1) le_rfl
  rw [harrisSplitRate_def]; linarith

/-- Strict upper bound `harrisSplitRate < mainCorRate ...`. -/
theorem harrisSplitRate_lt_mainCorRate {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    harrisSplitRate δ lam b c M_U M_C N₀ <
      mainCorRate (harrisURate lam b c M_C N₀)
        ((1 + 2 * harrisUConst lam b c M_C N₀) * max M_U 1) (harrisAlphaPetiteConst δ) 1 := by
  have := one_lt_mainCorRate (r₁ := harrisURate lam b c M_C N₀)
    (M₀ := (1 + 2 * harrisUConst lam b c M_C N₀) * max M_U 1)
    (one_lt_harrisURate (b := b) (M_C := M_C) hlam0 hlam1 hc hN₀)
    (harrisAlphaPetiteConst_pos hδ0 hδ1) le_rfl
  rw [harrisSplitRate_def]; linarith

/-- Nonnegativity of `harrisSplitConst`. -/
theorem harrisSplitConst_nonneg {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 0 ≤ b) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    0 ≤ harrisSplitConst δ lam b c M_U M_C N₀ := by
  have hDU := harrisUConst_nonneg (M_C := M_C) hlam0 hlam1 hb hc hN₀; rw [harrisSplitConst_def]
  exact mainCorConst_nonneg (r₁ := harrisURate lam b c M_C N₀)
    (harrisAlphaPetiteConst_pos hδ0 hδ1) le_rfl (by linarith)
    (one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1 hc hN₀)
    (harrisSplitRate_lt_mainCorRate (b := b) (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1 hc hN₀)

/-- Nonnegativity of `splitAtomReturnStepBound`. -/
theorem splitAtomReturnStepBound_nonneg {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 0 ≤ b) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    0 ≤ splitAtomReturnStepBound δ lam b c M_U M_C N₀ := by
  have hr1 := (one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C)
    hδ0 hδ1 hlam0 hlam1 hc hN₀).le
  have hD := harrisSplitConst_nonneg (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1 hb hc hN₀
  have hM1 : (0 : ℝ) ≤ max M_U 1 := zero_le_one.trans (le_max_right M_U 1)
  have hsub : 0 ≤ harrisSplitRate δ lam b c M_U M_C N₀ - 1 := sub_nonneg.mpr hr1
  rw [splitAtomReturnStepBound_def]; positivity

/-- When `U` is nonempty and `1 ≤ V`, any upper bound `M_U` on `U` satisfies `1 ≤ M_U`. -/
theorem one_le_of_forall_le_on_nonempty {S : Type*} {V : S → ℝ} {U : Set S}
    (hne : U.Nonempty) (hV1 : ∀ x, 1 ≤ V x) {M_U : ℝ} (hMU : ∀ x ∈ U, V x ≤ M_U) : 1 ≤ M_U :=
  let ⟨x, hx⟩ := hne; (hV1 x).trans (hMU x hx)

end SplitConstants

/-! ### 2. Transfer `C → U` and Lifted Bound to `U₀₁ = splitSmallSet U` -/

section LiftedTransfer

variable {S : Type*} [MeasurableSpace S]

/-- Measurability of the split atom `splitAtom U = U ×ˢ {true}`. -/
theorem measurableSet_splitAtom {U : Set S} (hU : MeasurableSet U) :
    MeasurableSet (splitAtom U) :=
  (Set.ext fun _ ↦ by simp : splitAtom U = U ×ˢ ({true} : Set Bool)) ▸
    hU.prod (measurableSet_singleton true)

/-- Measurability of the split small set `splitSmallSet U = U ×ˢ Set.univ`. -/
theorem measurableSet_splitSmallSet {U : Set S} (hU : MeasurableSet U) :
    MeasurableSet (splitSmallSet U) :=
  (Set.ext fun _ ↦ by simp : splitSmallSet U = U ×ˢ (Set.univ : Set Bool)) ▸
    hU.prod MeasurableSet.univ

/-- Measurability of the lifted Lyapunov function `splitV V`. -/
theorem measurable_splitV {V : S → ℝ} (hVm : Measurable V) : Measurable (splitV V) :=
  (funext (splitV_apply V) : splitV V = fun p : S × Bool ↦ V p.1) ▸ hVm.comp measurable_fst

private lemma markovChainLaw_congr_kernel {α : Type*} [MeasurableSpace α]
    (ξ : Measure α) {κ₁ κ₂ : Kernel α α} (h : κ₁ = κ₂)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    markovChainLaw ξ κ₁ = markovChainLaw ξ κ₂ := by subst h; congr 1

omit [MeasurableSpace S] in
private lemma firstEntryTime_splitSmallSet_eq (U : Set S) (ω : ℕ → S × Bool) :
    firstEntryTime (splitSmallSet U) ω = firstEntryTime U (fun k ↦ (ω k).1) := by
  apply WithTop.eq_of_forall_le_coe_iff; intro n
  rw [← Nat.cast_withTop, firstEntryTime_le_iff, firstEntryTime_le_iff]
  simp only [mem_splitSmallSet_iff]

omit [MeasurableSpace S] in
private lemma weightedSumUpTo_splitSmallSet_eq (V : S → ℝ) (U : Set S) (r : ℝ)
    (ω : ℕ → S × Bool) :
    weightedSumUpTo (splitV V) r (firstEntryTime (splitSmallSet U) ω) ω =
      weightedSumUpTo V r (firstEntryTime U (fun k ↦ (ω k).1)) (fun k ↦ (ω k).1) := by
  rw [firstEntryTime_splitSmallSet_eq, weightedSumUpTo_def, weightedSumUpTo_def]
  simp only [splitV_apply]

/-- `C → U` return-sum bound from `mainCor_of_drift`, in `ℝ≥0∞`. -/
theorem lintegral_weightedReturnSum_U_le (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} {lam b : ℝ} {C U : Set S}
    (hdr : IsFosterDrift κ V lam b C) (hU : MeasurableSet U)
    {N₀ : ℕ} {c M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMC : ∀ x ∈ C, V x ≤ M_C) (x : S) :
    ∫⁻ ω, weightedSumUpTo V (harrisURate lam b c M_C N₀) (firstReturnTime U ω) ω
        ∂markovChainLaw (Measure.dirac x) κ ≤
      ENNReal.ofReal (harrisUConst lam b c M_C N₀ * V x) := by
  set rU := harrisURate lam b c M_C N₀
  have hr1 := one_lt_harrisURate (b := b) (M_C := M_C) hdr.lam_pos hdr.lam_lt_one hpet.c_pos
    hpet.one_le
  have hr_lt := harrisURate_lt_mainCorDriftRate (b := b) (M_C := M_C) hdr.lam_pos hdr.lam_lt_one
    hpet.c_pos hpet.one_le
  rcases mainCor_of_drift κ hdr hU hpet (le_max_right M_C 0)
      (fun y hy ↦ (hMC y hy).trans (le_max_left M_C 0)) hr1 hr_lt x with ⟨hfin, hint, _, _, hbnd⟩
  have hV0 : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (hdr.one_le y)
  have hr0 : 0 ≤ rU := zero_le_one.trans hr1.le
  rw [lintegral_congr_ae (hfin.mono fun _ hω ↦
      weightedSumUpTo_eq_ofReal_realWeightedReturnSum hV0 hr0 hω),
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ realWeightedReturnSum_nonneg hV0 U hr0 ω), harrisUConst_def]
  exact ENNReal.ofReal_le_ofReal hbnd

/-- Shifted one-step entry-sum bound `r_U * E_{κ(x)}[∑_{k < H_U} V(Φ^k) r_U^k] ≤ D_U V(x)`. -/
theorem mul_lintegral_weightedEntrySum_U_le (κ : Kernel S S) [IsMarkovKernel κ]
    {V : S → ℝ} {lam b : ℝ} {C U : Set S}
    (hdr : IsFosterDrift κ V lam b C) (hU : MeasurableSet U)
    {N₀ : ℕ} {c M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMC : ∀ x ∈ C, V x ≤ M_C) (x : S) :
    ENNReal.ofReal (harrisURate lam b c M_C N₀) *
        ∫⁻ w, weightedSumUpTo V (harrisURate lam b c M_C N₀) (firstEntryTime U w) w
          ∂markovChainLaw (κ x) κ ≤
      ENNReal.ofReal (harrisUConst lam b c M_C N₀ * V x) := by
  set rU := harrisURate lam b c M_C N₀
  have hr0 : 0 ≤ rU := zero_le_one.trans (one_lt_harrisURate (b := b) (M_C := M_C)
    hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le).le
  have hm := measurable_weightedSumUpTo hdr.measurable rU (measurable_firstEntryTime hU)
  have hmap : (markovChainLaw (Measure.dirac x) κ).map (shift S) = markovChainLaw (κ x) κ := by
    simpa [pow_one, Measure.dirac_bind κ.measurable] using
      Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
  have hle_pt : ∀ ω : ℕ → S,
      ENNReal.ofReal rU * weightedSumUpTo V rU (firstEntryTime U (shift S ω)) (shift S ω) ≤
        weightedSumUpTo V rU (firstReturnTime U ω) ω := fun ω ↦ by
    rw [firstReturnTime_eq_one_add_firstEntryTime_shift U ω,
      show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl,
      weightedSumUpTo_add_coe hr0 1 (firstEntryTime U (shift S ω)) ω]
    simp only [Function.iterate_one, pow_one]; exact le_add_self
  refine (le_of_eq ?_).trans ((lintegral_mono hle_pt).trans
    (lintegral_weightedReturnSum_U_le κ hdr hU hpet hMC x))
  rw [← lintegral_const_mul _ hm, ← hmap,
    MeasureTheory.lintegral_map (hm.const_mul _) measurable_shift]

/-- **Lifted return-sum bound to `U₀₁ = splitSmallSet U`** for the split chain from every
starting point `p : S × Bool` (Appendix C, L224 & L245). -/
theorem lintegral_weightedReturnSum_splitSmallSet_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c) (hMC : ∀ x ∈ C, V x ≤ M_C)
    (p : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    ∫⁻ ω, weightedSumUpTo (splitV V) (harrisURate lam b c M_C N₀)
          (firstReturnTime (splitSmallSet U) ω) ω
        ∂markovChainLaw (Measure.dirac p) K ≤
      ENNReal.ofReal ((1 + 2 * harrisUConst lam b c M_C N₀) * splitV V p) := by
  intro K hKm; have hU := hsm.measurableSet; have hU01 := measurableSet_splitSmallSet hU
  set hmin' := isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin
  set rU := harrisURate lam b c M_C N₀; set DU := harrisUConst lam b c M_C N₀
  have hδ0 : 0 ≤ δ / 2 := by linarith [hsm.delta_pos]
  have hδ1 : δ / 2 ≤ 1 := by linarith [hsm.delta_le_one]
  have := hsm.isProbabilityMeasure; have := isMarkovKernel_nummelinSplitKernel κ hU hmin' hδ1
  have hr0 : 0 ≤ rU := zero_le_one.trans (one_lt_harrisURate (b := b) (M_C := M_C)
    hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le).le
  have hDU0 := harrisUConst_nonneg (M_C := M_C)
    hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
  have hVm_split := measurable_splitV hdr.measurable
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ zero_le_one.trans (hdr.one_le x)
  have hK_def : K = nummelinSplitKernel κ hU (δ / 2) μ hmin' :=
    splitKernel_def κ hU δ μ hsm.smallSetDoeblin
  rcases p with ⟨x, b'⟩
  have heval0 : ∫⁻ ω, ENNReal.ofReal (splitV V (ω 0))
      ∂markovChainLaw (Measure.dirac (x, b')) K = ENNReal.ofReal (V x) := by
    rw [← MeasureTheory.lintegral_map hVm_split.ennreal_ofReal (measurable_pi_apply 0),
      markovChainLaw_map_eval_zero, lintegral_dirac' _ hVm_split.ennreal_ofReal, splitV_apply]
  cases b' with
  | true =>
    have hK_U : K (x, true) (splitSmallSet U) = 1 := by
      have hfst : splitSmallSet U = Prod.fst ⁻¹' U := Set.ext fun _ ↦ mem_splitSmallSet_iff
      rw [hK_def, nummelinSplitKernel_apply_true, hfst, ← Measure.map_apply measurable_fst hU,
        nummelinLiftMeasure_map_fst μ hU hδ0 hδ1, hsm.measure_eq_one]
    have hmem1 : markovChainLaw (Measure.dirac (x, true)) K
        ((fun ω : ℕ → S × Bool ↦ ω 1) ⁻¹' splitSmallSet U) = 1 := by
      rw [← Measure.map_apply (measurable_pi_apply 1) hU01, Measure.markovChainLaw_map_eval,
        pow_one, Measure.dirac_bind K.measurable, hK_U]
    have hae1 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac (x, true)) K,
        firstReturnTime (splitSmallSet U) ω = 1 :=
      (ae_iff.mpr (by rw [show {ω : ℕ → S × Bool | ¬ω 1 ∈ splitSmallSet U} =
            ((fun ω ↦ ω 1) ⁻¹' splitSmallSet U)ᶜ from rfl,
          prob_compl_eq_one_sub (hU01.preimage (measurable_pi_apply 1)), hmem1, tsub_self])).mono
        fun ω hω ↦ le_antisymm (firstReturnTime_le_iff.mpr ⟨1, ⟨le_rfl, le_rfl⟩, hω⟩)
          (one_le_firstReturnTime _ ω)
    have hae_sum : (fun ω ↦ weightedSumUpTo (splitV V) rU (firstReturnTime (splitSmallSet U) ω) ω)
        =ᵐ[markovChainLaw (Measure.dirac (x, true)) K] fun ω ↦ ENNReal.ofReal (splitV V (ω 0)) :=
      hae1.mono fun ω hω ↦ by
        dsimp only; rw [hω, show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl,
          weightedSumUpTo_coe]; simp
    rw [lintegral_congr_ae hae_sum, heval0, splitV_apply]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hV0 x])
  | false =>
    set res := nummelinResidualKernel κ hU (δ / 2) μ hmin'
    have := isMarkovKernel_nummelinResidualKernel κ hU hmin'
    have hsplit_sum : ∀ ω : ℕ → S × Bool,
        weightedSumUpTo (splitV V) rU (firstReturnTime (splitSmallSet U) ω) ω =
          ENNReal.ofReal (splitV V (ω 0)) + ENNReal.ofReal rU *
            weightedSumUpTo (splitV V) rU (firstEntryTime (splitSmallSet U)
              (shift (S × Bool) ω)) (shift (S × Bool) ω) := fun ω ↦ by
      rw [firstReturnTime_eq_one_add_firstEntryTime_shift (splitSmallSet U) ω,
        show (1 : WithTop ℕ) = ((1 : ℕ) : WithTop ℕ) from rfl,
        weightedSumUpTo_add_coe hr0 1 _ ω, weightedSumUpTo_coe]; simp
    have hm_ent_split := measurable_weightedSumUpTo hVm_split rU (measurable_firstEntryTime hU01)
    have hm_ent_S := measurable_weightedSumUpTo hdr.measurable rU (measurable_firstEntryTime hU)
    have hm_fst_proj : Measurable fun w : ℕ → S × Bool ↦ fun k ↦ (w k).1 :=
      measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
    have hKx_eq : K (x, false) = nummelinLiftMeasure (res x) hU (δ / 2) := by
      rw [hK_def, nummelinSplitKernel_apply_false]
    have hmap_sh : (markovChainLaw (Measure.dirac (x, false)) K).map (shift (S × Bool)) =
        markovChainLaw (nummelinLiftMeasure (res x) hU (δ / 2))
          (nummelinSplitKernel κ hU (δ / 2) μ hmin') := by
      have h := Measure.markovChainLaw_map_shift_iterate (Measure.dirac (x, false)) K 1
      rw [Function.iterate_one, pow_one, Measure.dirac_bind K.measurable, hKx_eq] at h
      exact h.trans (markovChainLaw_congr_kernel _ hK_def)
    have htail_eq :
        ∫⁻ ω, weightedSumUpTo (splitV V) rU (firstEntryTime (splitSmallSet U)
              (shift (S × Bool) ω)) (shift (S × Bool) ω)
            ∂markovChainLaw (Measure.dirac (x, false)) K =
          ∫⁻ u, weightedSumUpTo V rU (firstEntryTime U u) u ∂markovChainLaw (res x) κ := by
      rw [← MeasureTheory.lintegral_map hm_ent_split measurable_shift, hmap_sh,
        lintegral_congr fun w ↦ weightedSumUpTo_splitSmallSet_eq V U rU w,
        ← markovChainLaw_nummelinSplitKernel_map_fst κ hU hδ1 hmin' (res x),
        MeasureTheory.lintegral_map hm_ent_S hm_fst_proj]
    have htail_bound :
        ENNReal.ofReal rU * ∫⁻ u, weightedSumUpTo V rU (firstEntryTime U u) u
            ∂markovChainLaw (res x) κ ≤ ENNReal.ofReal (2 * DU * V x) := by
      by_cases hx : x ∈ U
      · have hres_le : res x ≤ (2 : ℝ≥0∞) • κ x := Measure.le_iff'.mpr fun A ↦ by
          have h12 : (2 : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (1 - δ / 2) := by
            rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
            exact ENNReal.ofReal_le_ofReal (by linarith [hsm.delta_le_one])
          have hA : ENNReal.ofReal (1 - δ / 2) * res x A ≤ κ x A := by
            have := congrArg (fun m : Measure S ↦ m A) (nummelin_mixture_eq κ hU hmin' hx)
            simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at this
            exact le_add_self.trans_eq this
          calc res x A = 2 * ((2 : ℝ≥0∞)⁻¹ * res x A) := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
            _ ≤ 2 * κ x A := mul_le_mul_right ((mul_le_mul_left h12 _).trans hA) 2
        have hlaw_le : markovChainLaw (res x) κ ≤ (2 : ℝ≥0∞) • markovChainLaw (κ x) κ :=
          Measure.le_iff.mpr fun E hE ↦ by
            rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
              Measure.bind_apply hE κ.markovChainKernel.aemeasurable, _root_.smul_apply,
              smul_eq_mul, Measure.bind_apply hE κ.markovChainKernel.aemeasurable,
              ← smul_eq_mul (2 : ℝ≥0∞), ← lintegral_smul_measure]
            exact lintegral_mono' hres_le le_rfl
        calc ENNReal.ofReal rU * ∫⁻ u, weightedSumUpTo V rU (firstEntryTime U u) u
                ∂markovChainLaw (res x) κ
            ≤ ENNReal.ofReal rU * (2 * ∫⁻ u, weightedSumUpTo V rU (firstEntryTime U u) u
                ∂markovChainLaw (κ x) κ) := by
                gcongr; exact (lintegral_mono' hlaw_le le_rfl).trans_eq
                  (by rw [lintegral_smul_measure, smul_eq_mul])
          _ = 2 * (ENNReal.ofReal rU * ∫⁻ u, weightedSumUpTo V rU (firstEntryTime U u) u
                ∂markovChainLaw (κ x) κ) := by ac_rfl
          _ ≤ 2 * ENNReal.ofReal (DU * V x) := by
              have := mul_lintegral_weightedEntrySum_U_le κ hdr hU hpet hMC x; gcongr
          _ = ENNReal.ofReal (2 * DU * V x) := by
              rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
      · rw [nummelinResidualKernel_apply_of_notMem κ hU hmin' hx]
        exact (mul_lintegral_weightedEntrySum_U_le κ hdr hU hpet hMC x).trans
          (ENNReal.ofReal_le_ofReal (by nlinarith [hV0 x]))
    have hm0 : Measurable fun ω : ℕ → S × Bool ↦ ENNReal.ofReal (splitV V (ω 0)) :=
      (hVm_split.comp (measurable_pi_apply 0)).ennreal_ofReal
    have hm1 : Measurable fun ω : ℕ → S × Bool ↦ weightedSumUpTo (splitV V) rU
        (firstEntryTime (splitSmallSet U) (shift (S × Bool) ω)) (shift (S × Bool) ω) :=
      hm_ent_split.comp measurable_shift
    calc ∫⁻ ω, weightedSumUpTo (splitV V) rU (firstReturnTime (splitSmallSet U) ω) ω
            ∂markovChainLaw (Measure.dirac (x, false)) K
        = ENNReal.ofReal (V x) + ENNReal.ofReal rU * ∫⁻ u,
            weightedSumUpTo V rU (firstEntryTime U u) u ∂markovChainLaw (res x) κ := by
          simp_rw [hsplit_sum]
          rw [lintegral_add_left hm0, lintegral_const_mul _ hm1, heval0, htail_eq]
      _ ≤ ENNReal.ofReal (V x) + ENNReal.ofReal (2 * DU * V x) := add_le_add le_rfl htail_bound
      _ = ENNReal.ofReal ((1 + 2 * DU) * splitV V (x, false)) := by
          rw [splitV_apply, ← ENNReal.ofReal_add (hV0 x)
            (mul_nonneg (mul_nonneg (by norm_num) hDU0) (hV0 x))]; congr 1; ring

end LiftedTransfer

/-! ### 3. Transfer `U₀₁ → α = splitAtom U` -/

section AtomTransfer

variable {S : Type*} [MeasurableSpace S]

/-- Evaluation of `splitMeasure hU δ ξ` on `splitAtom U = U ×ˢ {true}`. -/
theorem splitMeasure_splitAtom {U : Set S} (hU : MeasurableSet U) (δ : ℝ) (ξ : Measure S) :
    splitMeasure hU δ ξ (splitAtom U) = ENNReal.ofReal (δ / 2) * ξ U := by
  have hA := measurableSet_splitAtom hU
  rw [splitMeasure_def, nummelinLiftMeasure_def,
    Measure.bind_apply hA (nummelinCoinKernel hU (δ / 2)).aemeasurable,
    ← lintegral_indicator_const hU]
  exact lintegral_congr fun y ↦ by by_cases hy : y ∈ U <;> simp [hy, Measure.dirac_apply' _ hA]

/-- Quantitative petiteness from `U₀₁ = splitSmallSet U` to `α = splitAtom U` in `1` step
(Appendix C, L248–253). -/
theorem isQuantPetite_splitAtom (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    IsQuantPetite K (splitSmallSet U) (splitAtom U) 1 (harrisAlphaPetiteConst δ) := by
  intro K hKm; have hU := hsm.measurableSet; have hαA := measurableSet_splitAtom hU
  have hmin' := isSmallSetDoeblinMinorized_half hsm.smallSetDoeblin
  have := hsm.isProbabilityMeasure
  have : IsFiniteMeasure (ENNReal.ofReal (δ / 2) • μ) :=
    ⟨by simp [_root_.smul_apply, smul_eq_mul, measure_univ]⟩
  have hK_def : K = nummelinSplitKernel κ hU (δ / 2) μ hmin' :=
    splitKernel_def κ hU δ μ hsm.smallSetDoeblin
  refine isQuantPetite_iff.mpr
    ⟨le_rfl, harrisAlphaPetiteConst_pos hsm.delta_pos hsm.delta_le_one, fun p hp ↦ ?_⟩
  rw [mem_splitSmallSet_iff] at hp
  have hmem1 : ENNReal.ofReal (harrisAlphaPetiteConst δ) ≤ K p (splitAtom U) := by
    rcases p with ⟨x, b'⟩; dsimp only at hp; cases b' with
    | true =>
      rw [hK_def, nummelinSplitKernel_apply_true, ← splitMeasure_def,
        splitMeasure_splitAtom hU δ μ, hsm.measure_eq_one, mul_one]
      exact ENNReal.ofReal_le_ofReal
        (harrisAlphaPetiteConst_le_half hsm.delta_pos hsm.delta_le_one)
    | false =>
      rw [hK_def, nummelinSplitKernel_apply_false, ← splitMeasure_def,
        splitMeasure_splitAtom hU δ _,
        nummelinResidualKernel_apply_of_mem_of_lt κ hU hmin' hp (by linarith [hsm.delta_le_one]),
        _root_.smul_apply, smul_eq_mul, Measure.sub_apply hU (hmin'.smul_le hp),
        _root_.smul_apply, smul_eq_mul, hsm.measure_eq_one, mul_one]
      have hminor : ENNReal.ofReal δ ≤ κ x U := by
        simpa [hsm.measure_eq_one] using hsm.smallSetDoeblin.le_apply hp hU
      have hsub_ge : ENNReal.ofReal (δ / 2) ≤ κ x U - ENNReal.ofReal (δ / 2) :=
        calc ENNReal.ofReal (δ / 2) = ENNReal.ofReal (δ - δ / 2) := by ring_nf
          _ = ENNReal.ofReal δ - ENNReal.ofReal (δ / 2) :=
              ENNReal.ofReal_sub δ (q := δ / 2) (by linarith [hsm.delta_pos])
          _ ≤ κ x U - ENNReal.ofReal (δ / 2) := tsub_le_tsub_right hminor _
      have h1d : 0 < 1 - δ / 2 := by linarith [hsm.delta_le_one]
      have hdiv_ge : ENNReal.ofReal (δ / (2 - δ)) ≤
          (ENNReal.ofReal (1 - δ / 2))⁻¹ * (κ x U - ENNReal.ofReal (δ / 2)) := by
        rw [show δ / (2 - δ) = (1 - δ / 2)⁻¹ * (δ / 2) by
              field_simp [h1d.ne', (show 2 - δ ≠ 0 by linarith [hsm.delta_le_one])],
          ENNReal.ofReal_mul (inv_nonneg.mpr h1d.le), ENNReal.ofReal_inv_of_pos h1d]; gcongr
      rw [harrisAlphaPetiteConst_def, mul_comm,
        ENNReal.ofReal_mul (div_nonneg hsm.delta_pos.le (by linarith [hsm.delta_le_one]))]
      gcongr
  have hsub : (fun ω : ℕ → S × Bool ↦ ω 1) ⁻¹' splitAtom U ⊆
      {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω ≤ ((1 : ℕ) : WithTop ℕ)} :=
    fun ω hω ↦ firstReturnTime_le_iff.mpr ⟨1, ⟨le_rfl, le_rfl⟩, hω⟩
  refine hmem1.trans ((le_of_eq ?_).trans (measure_mono hsub))
  rw [← Measure.map_apply (measurable_pi_apply 1) hαA, Measure.markovChainLaw_map_eval, pow_one,
    Measure.dirac_bind K.measurable]

private lemma measurable_stepOneWeightedReturnSum {V : S → ℝ} (hVm : Measurable V)
    {B : Set (S × Bool)} (hB : MeasurableSet B) (r : ℝ) :
    Measurable fun ω : ℕ → S × Bool ↦
      ∑ n ∈ Finset.Ico 1 ((firstReturnTime B ω).untopD 0 + 1), splitV V (ω n) * r ^ n := by
  let f : ℕ → (ℕ → S × Bool) → ℝ := fun n ω ↦
    if 1 ≤ n ∧ n < (firstReturnTime B ω).untopD 0 + 1 then splitV V (ω n) * r ^ n else 0
  have heq : (fun ω ↦ ∑ n ∈ Finset.Ico 1 ((firstReturnTime B ω).untopD 0 + 1),
        splitV V (ω n) * r ^ n) = fun ω ↦ ∑' n : ℕ, f n ω := funext fun ω ↦ by
    rw [tsum_eq_sum (s := Finset.Ico 1 ((firstReturnTime B ω).untopD 0 + 1)) fun n hn ↦ by
      have hico : ¬(1 ≤ n ∧ n < (firstReturnTime B ω).untopD 0 + 1) := by
        simpa [Finset.mem_Ico] using hn
      simp only [f, hico, ↓reduceIte]]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩; simp only [f, h1, h2, and_self, ↓reduceIte]
  have hm_untop : Measurable fun ω : ℕ → S × Bool ↦ (firstReturnTime B ω).untopD 0 :=
    (measurable_of_countable fun t : WithTop ℕ ↦ t.untopD 0).comp (measurable_firstReturnTime hB)
  rw [heq]; refine measurable_of_tendsto_metrizable (f := fun N ω ↦ ∑ n ∈ Finset.range N, f n ω)
    (fun N ↦ Finset.measurable_sum _ fun n _ ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦
      (summable_of_ne_finset_zero (s := Finset.Ico 1 ((firstReturnTime B ω).untopD 0 + 1))
        fun n hn ↦ by
          have hico : ¬(1 ≤ n ∧ n < (firstReturnTime B ω).untopD 0 + 1) := by
            simpa [Finset.mem_Ico] using hn
          simp only [f, hico, ↓reduceIte]).hasSum.tendsto_sum_nat)
  by_cases hn : 1 ≤ n
  · have hs : MeasurableSet {ω | 1 ≤ n ∧ n < (firstReturnTime B ω).untopD 0 + 1} :=
      (show {ω : ℕ → S × Bool | 1 ≤ n ∧ n < (firstReturnTime B ω).untopD 0 + 1} =
          {ω | n - 1 < (firstReturnTime B ω).untopD 0} by ext; simp; omega) ▸
        measurableSet_Ioi.preimage hm_untop
    exact Measurable.ite hs (((measurable_splitV hVm).comp (measurable_pi_apply n)).mul
      measurable_const) measurable_const
  · simp [f, hn]

/-- **Moment transfer to the split atom `α = splitAtom U`** (Appendix C, L254 & L306–307):
for every `p : S × Bool`, `τ_α` is `ℙ_p^K`-a.s. finite, `r_α^{τ_α}`, `realWeightedReturnSum`,
and the step-`1`-to-`τ_α` weighted sum are integrable, and their expectations are controlled
effectively in terms of `splitV V p`. -/
theorem splitReturnAtom_moment_bound (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) (p : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let P := markovChainLaw (Measure.dirac p) K
    let rα := harrisSplitRate δ lam b c M_U M_C N₀
    let Dα := harrisSplitConst δ lam b c M_U M_C N₀
    (∀ᵐ ω ∂P, firstReturnTime (splitAtom U) ω ≠ ⊤) ∧
      Integrable (realWeightedReturnSum (splitV V) (splitAtom U) rα) P ∧
      Integrable (fun ω ↦ rα ^ (firstReturnTime (splitAtom U) ω).untopD 0) P ∧
      Integrable (fun ω ↦ ∑ n ∈ Finset.Ico 1 ((firstReturnTime (splitAtom U) ω).untopD 0 + 1),
        splitV V (ω n) * rα ^ n) P ∧
      ((∫ ω, rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 ∂P) - 1) / (rα - 1) ≤
        ∫ ω, realWeightedReturnSum (splitV V) (splitAtom U) rα ω ∂P ∧
      ∫ ω, realWeightedReturnSum (splitV V) (splitAtom U) rα ω ∂P ≤ Dα * splitV V p ∧
      ∫ ω, rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 ∂P ≤
        (1 + (rα - 1) * Dα) * splitV V p ∧
      ∫ ω, ∑ n ∈ Finset.Ico 1 ((firstReturnTime (splitAtom U) ω).untopD 0 + 1),
          splitV V (ω n) * rα ^ n ∂P ≤
        splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V p := by
  intro K hKm P rα Dα
  have hU01 := measurableSet_splitSmallSet hsm.measurableSet
  have hα := measurableSet_splitAtom hsm.measurableSet
  have hVm_split := measurable_splitV hdr.measurable
  have hV1_split : ∀ q : S × Bool, 1 ≤ splitV V q := fun q ↦ by
    rw [splitV_apply]; exact hdr.one_le q.1
  have hrU1 := one_lt_harrisURate (b := b) (M_C := M_C)
    hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  have hDU0 := harrisUConst_nonneg (M_C := M_C)
    hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
  set M₁' := 1 + 2 * harrisUConst lam b c M_C N₀; set M₀' := M₁' * max M_U 1
  have hM₁'0 : 0 ≤ M₁' := by linarith
  have hret_glob : ∀ q : S × Bool,
      ∫⁻ ω, weightedSumUpTo (splitV V) (harrisURate lam b c M_C N₀)
          (firstReturnTime (splitSmallSet U) ω) ω ∂markovChainLaw (Measure.dirac q) K ≤
        ENNReal.ofReal (M₁' * splitV V q) := fun q ↦
    lintegral_weightedReturnSum_splitSmallSet_le κ hsm hdr hpet hMC q
  have hret_C : ∀ q ∈ splitSmallSet U,
      ∫⁻ ω, weightedSumUpTo (splitV V) (harrisURate lam b c M_C N₀)
          (firstReturnTime (splitSmallSet U) ω) ω ∂markovChainLaw (Measure.dirac q) K ≤
        ENNReal.ofReal M₀' := fun q hq ↦ by
    rw [mem_splitSmallSet_iff] at hq; refine (hret_glob q).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [splitV_apply]
    exact mul_le_mul_of_nonneg_left ((hMU q.1 hq).trans (le_max_left M_U 1)) hM₁'0
  have hrα1 := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  have hrα_lt := harrisSplitRate_lt_mainCorRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  rcases mainCor_global K hVm_split hV1_split hU01 hα hrU1
      (mul_nonneg hM₁'0 (zero_le_one.trans (le_max_right M_U 1))) hM₁'0 le_rfl
      (harrisAlphaPetiteConst_pos hsm.delta_pos hsm.delta_le_one) hret_C hret_glob
      (isQuantPetite_splitAtom κ hsm) hrα1 hrα_lt p with ⟨hfin, hint_sum, hint_pow, hlow, hupp⟩
  rw [← harrisSplitConst_def] at hupp
  have hDα0 := harrisSplitConst_nonneg (M_U := M_U) (M_C := M_C) hsm.delta_pos hsm.delta_le_one
    hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
  have hpow_le : ∫ ω, rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 ∂P ≤
      (1 + (rα - 1) * Dα) * splitV V p := by
    have h1 := (div_le_iff₀ (sub_pos.mpr hrα1)).mp (hlow.trans hupp)
    have hD_le : Dα ≤ Dα * splitV V p := le_mul_of_one_le_right hDα0 (hV1_split p)
    nlinarith [hV1_split p, sub_pos.mpr hrα1]
  let Sstep : (ℕ → S × Bool) → ℝ := fun ω ↦
    ∑ n ∈ Finset.Ico 1 ((firstReturnTime (splitAtom U) ω).untopD 0 + 1), splitV V (ω n) * rα ^ n
  have hrα0 : 0 ≤ rα := zero_le_one.trans hrα1.le
  have hV0_split : ∀ q, 0 ≤ splitV V q := fun q ↦ zero_le_one.trans (hV1_split q)
  have hpt_step : ∀ᵐ ω ∂P, Sstep ω ≤ max M_U 1 * rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 +
      realWeightedReturnSum (splitV V) (splitAtom U) rα ω := by
    filter_upwards [hfin] with ω hω; obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hω
    have hm1 : 1 ≤ m := by
      have h1 := one_le_firstReturnTime (splitAtom U) ω
      rw [← hm, show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.coe_le_coe] at h1
      exact h1
    have hu : (firstReturnTime (splitAtom U) ω).untopD 0 = m := by rw [← hm]; rfl
    have hmem_m : ω m ∈ splitAtom U := by
      have hh := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → S × Bool) ↦ w k)
        (s := splitAtom U) (n := 1) (ω := ω) (by simpa [firstReturnTime_def] using hω)
      change ω (firstReturnTime (splitAtom U) ω).untopA ∈ splitAtom U at hh
      rwa [show (firstReturnTime (splitAtom U) ω).untopA = m by rw [← hm]; rfl] at hh
    rw [mem_splitAtom_iff] at hmem_m
    have hVm_le : splitV V (ω m) ≤ max M_U 1 := by
      rw [splitV_apply]; exact (hMU _ hmem_m.1).trans (le_max_left M_U 1)
    have hico_sub : ∑ n ∈ Finset.Ico 1 m, splitV V (ω n) * rα ^ n ≤
        realWeightedReturnSum (splitV V) (splitAtom U) rα ω := by
      rw [realWeightedReturnSum_def, hu]; exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2)
        fun n _ _ ↦ mul_nonneg (hV0_split _) (pow_nonneg hrα0 n)
    dsimp only [Sstep]; rw [hu, show Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp : m ∉ Finset.Ico 1 m)]
    have hterm_le := mul_le_mul_of_nonneg_right hVm_le (pow_nonneg hrα0 m); linarith
  have hint_step : Integrable Sstep P :=
    ((hint_pow.const_mul (max M_U 1)).add hint_sum).mono'
      (measurable_stepOneWeightedReturnSum hdr.measurable hα rα).aestronglyMeasurable
      (hpt_step.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦
          mul_nonneg (hV0_split _) (pow_nonneg hrα0 n))]; exact hω)
  have hint_step_le : ∫ ω, Sstep ω ∂P ≤
      splitAtomReturnStepBound δ lam b c M_U M_C N₀ * splitV V p := by
    have h1 := integral_mono_ae hint_step ((hint_pow.const_mul (max M_U 1)).add hint_sum) hpt_step
    change _ ≤ ∫ ω, max M_U 1 * rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 +
        realWeightedReturnSum (splitV V) (splitAtom U) rα ω ∂P at h1
    rw [integral_add (hint_pow.const_mul (max M_U 1)) hint_sum, integral_const_mul] at h1
    have h2 := add_le_add
      (mul_le_mul_of_nonneg_left hpow_le (zero_le_one.trans (le_max_right M_U 1))) hupp
    refine h1.trans (h2.trans_eq ?_); rw [splitAtomReturnStepBound_def]; ring
  exact ⟨hfin, hint_sum, hint_pow, hint_step, hlow, hupp, hpow_le, hint_step_le⟩

/-- Expected return time `E_p[(τ_α).untopD 0]` bounded by `harrisSplitConst * splitV V p`. -/
theorem splitReturnAtom_untop_integrable_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) (p : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let P := markovChainLaw (Measure.dirac p) K
    Integrable (fun ω ↦ ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ)) P ∧
      ∫ ω, ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) ∂P ≤
        harrisSplitConst δ lam b c M_U M_C N₀ * splitV V p := by
  intro K hKm P; set rα := harrisSplitRate δ lam b c M_U M_C N₀
  have hrα1 := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  obtain ⟨_, _, hint_pow, _, hlow, hupp, _, _⟩ :=
    splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC p
  have hbern : ∀ ω : ℕ → S × Bool,
      ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) ≤
        (rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 - 1) / (rα - 1) := fun ω ↦ by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ rα - 1)
      ((firstReturnTime (splitAtom U) ω).untopD 0)
    rw [add_sub_cancel] at h1; exact (le_div_iff₀ (sub_pos.mpr hrα1)).mpr (by linarith)
  have hint_sub : Integrable
      (fun ω ↦ (rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 - 1) / (rα - 1)) P :=
    (hint_pow.sub (integrable_const 1)).div_const (rα - 1)
  have hint_untop : Integrable
      (fun ω ↦ ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ)) P :=
    hint_sub.mono' ((measurable_of_countable fun t : WithTop ℕ ↦
        ((WithTop.untopD 0 t : ℕ) : ℝ)).comp
      (measurable_firstReturnTime
        (measurableSet_splitAtom hsm.measurableSet))).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hbern ω)
  have hmono := integral_mono hint_untop hint_sub hbern
  rw [integral_div, integral_sub hint_pow (integrable_const 1), integral_const, smul_eq_mul,
    Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hmono
  exact ⟨hint_untop, hmono.trans (hlow.trans hupp)⟩

end AtomTransfer

end

end Papers.arxiv_2303_04239
