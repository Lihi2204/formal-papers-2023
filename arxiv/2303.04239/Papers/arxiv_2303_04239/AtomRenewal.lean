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

public import Papers.arxiv_2303_04239.KendallRenewal
public import Papers.arxiv_2303_04239.SplitRegeneration

/-!
# Effective Harris Constants and Atom Renewal Bridge (`arXiv:2303.04239`)

Formalization of the effective Harris theorem constants and split-atom renewal bridge in
Theorem 2.1 (`MainTheorem`, L76–90) and Appendix C (L311–312) of Christopher DuPre,
*Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`):

* Effective parameters `harrisAtomMomentBound`, `harrisRate`, `harrisGamma`,
  `harrisSplitSeriesBound`, and `harrisConst`, depending explicitly and exclusively on
  `(δ, lam, b, N₀, c, M_U, M_C)`.
* Split-atom taboo distribution `tsum_tabooMeasure_splitAtom_eq_one`,
  `sum_range_disjoint_taboo_pow_le`, and the atom increment law `atomReturnDist`.
* Exact identification of `renewalSeq (atomReturnDist κ hsm x₀)` and
  `stationaryLimit (atomReturnDist κ hsm x₀)` with `((K ^ n) (x₀, true)).real (splitAtom U)` and
  `(splitInvariantMeasure κ hsm).real (splitAtom U)`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

private lemma isMarkov_split' {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) :
    IsMarkovKernel (splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin) :=
  isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
    (by linarith [hsm.delta_le_one])

/-! ### 1. Effective Constants for Theorem 2.1 (`MainTheorem`) -/

section HarrisConstants

/-- Effective bound `B_α = (1 + (r_α - 1) D_α) max M_U 1` on `𝔼_α[r_α^{τ_α}]`. -/
def harrisAtomMomentBound (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  (1 + (harrisSplitRate δ lam b c M_U M_C N₀ - 1) * harrisSplitConst δ lam b c M_U M_C N₀) *
    max M_U 1

/-- Definitional unfolding of `harrisAtomMomentBound`. -/
theorem harrisAtomMomentBound_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    harrisAtomMomentBound δ lam b c M_U M_C N₀ =
      (1 + (harrisSplitRate δ lam b c M_U M_C N₀ - 1) * harrisSplitConst δ lam b c M_U M_C N₀) *
        max M_U 1 := by rfl

/-- Lower bound `1 ≤ harrisAtomMomentBound` under standard parameter positivity. -/
theorem one_le_harrisAtomMomentBound {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 0 ≤ b) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    1 ≤ harrisAtomMomentBound δ lam b c M_U M_C N₀ := by
  have hr := (one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1
    hc hN₀).le
  have hD := harrisSplitConst_nonneg (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1 hb hc hN₀
  rw [harrisAtomMomentBound_def]
  exact one_le_mul_of_one_le_of_one_le (by nlinarith) (le_max_right M_U 1)

/-- Effective geometric inverse-decay rate `r > 1` for Theorem 2.1 (`MainTheorem`). -/
def harrisRate (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  kendallRate (harrisSplitRate δ lam b c M_U M_C N₀) (δ / 2)
    (harrisAtomMomentBound δ lam b c M_U M_C N₀)

/-- Definitional unfolding of `harrisRate`. -/
theorem harrisRate_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    harrisRate δ lam b c M_U M_C N₀ =
      kendallRate (harrisSplitRate δ lam b c M_U M_C N₀) (δ / 2)
        (harrisAtomMomentBound δ lam b c M_U M_C N₀) := by rfl

/-- Bounds `1 < harrisRate < harrisSplitRate`. -/
theorem harrisRate_bounds {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    1 < harrisRate δ lam b c M_U M_C N₀ ∧
      harrisRate δ lam b c M_U M_C N₀ < harrisSplitRate δ lam b c M_U M_C N₀ := by
  have hrα := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1
    hc hN₀
  obtain ⟨h1, _, hlt⟩ := kendallRate_bounds hrα (half_pos hδ0)
    (B := harrisAtomMomentBound δ lam b c M_U M_C N₀)
  rw [harrisRate_def]
  exact ⟨h1, hlt⟩

/-- Effective contraction base `γ = (harrisRate ...)⁻¹ ∈ (0, 1)` for Theorem 2.1. -/
def harrisGamma (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  (harrisRate δ lam b c M_U M_C N₀)⁻¹

/-- Definitional unfolding of `harrisGamma`. -/
theorem harrisGamma_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    harrisGamma δ lam b c M_U M_C N₀ = (harrisRate δ lam b c M_U M_C N₀)⁻¹ := by rfl

/-- Bounds `0 < harrisGamma < 1` under standard parameter hypotheses. -/
theorem harrisGamma_bounds {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    0 < harrisGamma δ lam b c M_U M_C N₀ ∧ harrisGamma δ lam b c M_U M_C N₀ < 1 := by
  have hr := (harrisRate_bounds (b := b) (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1 hc hN₀).1
  rw [harrisGamma_def]
  exact ⟨inv_pos.mpr (zero_lt_one.trans hr), inv_lt_one_of_one_lt₀ hr⟩

/-- Effective bound on `∑_{n ≥ 1} |P̂^n(p, g) - π̂(g)| r^n` for `‖g‖_{V̂} ≤ 1`. -/
def harrisSplitSeriesBound (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  let rα := harrisSplitRate δ lam b c M_U M_C N₀
  let Dα := harrisSplitConst δ lam b c M_U M_C N₀
  let Sα := splitAtomReturnStepBound δ lam b c M_U M_C N₀
  let Bα := harrisAtomMomentBound δ lam b c M_U M_C N₀
  let r := harrisRate δ lam b c M_U M_C N₀
  let L := kendallConst rα (δ / 2) Bα
  let M := max M_U 1
  Sα + (Sα * M) / (r - 1) + (1 + (rα - 1) * Dα) * (r / (r - 1) + L) * (Sα * M)

/-- Definitional unfolding of `harrisSplitSeriesBound`. -/
theorem harrisSplitSeriesBound_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    harrisSplitSeriesBound δ lam b c M_U M_C N₀ =
      let rα := harrisSplitRate δ lam b c M_U M_C N₀
      let Dα := harrisSplitConst δ lam b c M_U M_C N₀
      let Sα := splitAtomReturnStepBound δ lam b c M_U M_C N₀
      let Bα := harrisAtomMomentBound δ lam b c M_U M_C N₀
      let r := harrisRate δ lam b c M_U M_C N₀
      let L := kendallConst rα (δ / 2) Bα
      let M := max M_U 1
      Sα + (Sα * M) / (r - 1) + (1 + (rα - 1) * Dα) * (r / (r - 1) + L) * (Sα * M) := by rfl

/-- Nonnegativity of `harrisSplitSeriesBound`. -/
theorem harrisSplitSeriesBound_nonneg {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 0 ≤ b) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    0 ≤ harrisSplitSeriesBound δ lam b c M_U M_C N₀ := by
  have hrα := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1
    hc hN₀
  have hDα := harrisSplitConst_nonneg (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1 hb hc hN₀
  have hSα := splitAtomReturnStepBound_nonneg (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1
    hb hc hN₀
  have hBα := zero_le_one.trans (one_le_harrisAtomMomentBound (M_U := M_U) (M_C := M_C)
    hδ0 hδ1 hlam0 hlam1 hb hc hN₀)
  have hr1 := (harrisRate_bounds (b := b) (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1 hc hN₀).1
  have hL := kendallConst_nonneg hrα (half_pos hδ0) hBα
  have hM : (0 : ℝ) ≤ max M_U 1 := zero_le_one.trans (le_max_right M_U 1)
  have hsub1 : 0 ≤ harrisSplitRate δ lam b c M_U M_C N₀ - 1 := sub_nonneg.mpr hrα.le
  have hsub2 : 0 ≤ harrisRate δ lam b c M_U M_C N₀ - 1 := sub_nonneg.mpr hr1.le
  have hr0 : 0 ≤ harrisRate δ lam b c M_U M_C N₀ := zero_le_one.trans hr1.le
  rw [harrisSplitSeriesBound_def]
  dsimp only
  positivity

/-- Effective constant `D ≥ 1` in Theorem 2.1 (`MainTheorem`), covering all `n : ℕ`
(including `n = 0`). -/
def harrisConst (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) : ℝ :=
  max (harrisSplitSeriesBound δ lam b c M_U M_C N₀)
    (1 + splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1)

/-- Definitional unfolding of `harrisConst`. -/
theorem harrisConst_def (δ lam b c M_U M_C : ℝ) (N₀ : ℕ) :
    harrisConst δ lam b c M_U M_C N₀ =
      max (harrisSplitSeriesBound δ lam b c M_U M_C N₀)
        (1 + splitAtomReturnStepBound δ lam b c M_U M_C N₀ * max M_U 1) := by rfl

/-- Lower bound `1 ≤ harrisConst` under standard parameter hypotheses. -/
theorem one_le_harrisConst {δ lam b c M_U M_C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hb : 0 ≤ b) (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    1 ≤ harrisConst δ lam b c M_U M_C N₀ := by
  have hSα := splitAtomReturnStepBound_nonneg (M_U := M_U) (M_C := M_C) hδ0 hδ1 hlam0 hlam1
    hb hc hN₀
  have hM : (0 : ℝ) ≤ max M_U 1 := zero_le_one.trans (le_max_right M_U 1)
  rw [harrisConst_def]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hSα hM)) (le_max_right _ _)

end HarrisConstants

/-! ### 2. Atom Return Increment Distribution and Renewal Equivalence -/

section AtomRenewal

variable {S : Type*} [MeasurableSpace S]

/-- Countable disjoint partition of `{ω | firstReturnTime α ω ≠ ⊤}` by `{τ_α = n + 1}`. -/
theorem firstReturnTime_succ_partition {S' : Type*} (α : Set S') :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦
        {ω : ℕ → S' | firstReturnTime α ω = ((n + 1 : ℕ) : WithTop ℕ)}) ∧
      (⋃ n : ℕ, {ω : ℕ → S' | firstReturnTime α ω = ((n + 1 : ℕ) : WithTop ℕ)}) =
        {ω : ℕ → S' | firstReturnTime α ω ≠ ⊤} := by
  refine ⟨fun a b hab ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
    have h1 : ((a + 1 : ℕ) : WithTop ℕ) = ((b + 1 : ℕ) : WithTop ℕ) := ha.symm.trans hb
    have h2 : a + 1 = b + 1 := WithTop.coe_inj.mp (by exact_mod_cast h1)
    exact hab (by omega)
  · ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, ne_eq]
    refine ⟨fun ⟨n, hn⟩ htop ↦ ?_, fun hne ↦ ?_⟩
    · rw [hn] at htop; exact WithTop.coe_ne_top htop
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have h1 := one_le_firstReturnTime α ω
      rw [← hm, show (1 : WithTop ℕ) = WithTop.some 1 from rfl, WithTop.coe_le_coe] at h1
      exact ⟨m - 1, by rw [← hm, show m - 1 + 1 = m by omega]; rfl⟩

/-- Atom return-time increment distribution `p(n) = ℙ_{(x₀, true)}(τ_α = n)` (`p(0) = 0`) for
`x₀ ∈ U` and `α = splitAtom U` (Appendix C, L311). -/
def atomReturnDist (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ} {μ : Measure S}
    (hsm : IsQuantSmallSet κ U δ μ) (x₀ : S) (n : ℕ) : ℝ :=
  let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
  have : IsMarkovKernel K :=
    isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
      (by linarith [hsm.delta_le_one])
  if n = 0 then 0
  else (markovChainLaw (Measure.dirac (x₀, true)) K).real
    {ω | firstReturnTime (splitAtom U) ω = (n : WithTop ℕ)}

/-- Definitional unfolding of `atomReturnDist`. -/
theorem atomReturnDist_def (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ} {μ : Measure S}
    (hsm : IsQuantSmallSet κ U δ μ) (x₀ : S) (n : ℕ) :
    atomReturnDist κ hsm x₀ n =
      let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
      have : IsMarkovKernel K :=
        isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
          (by linarith [hsm.delta_le_one])
      if n = 0 then 0
      else (markovChainLaw (Measure.dirac (x₀, true)) K).real
        {ω | firstReturnTime (splitAtom U) ω = (n : WithTop ℕ)} := by rfl

/-- At `n = 0`, `atomReturnDist κ hsm x₀ 0 = 0`. -/
@[simp]
theorem atomReturnDist_zero (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) (x₀ : S) :
    atomReturnDist κ hsm x₀ 0 = 0 := by
  rw [atomReturnDist_def]; simp

/-- For `k ≥ 1`, `atomReturnDist` equals the split-chain probability of `τ_α = k`. -/
theorem atomReturnDist_of_pos (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S} {δ : ℝ}
    {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) (x₀ : S) {k : ℕ} (hk : 1 ≤ k) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    atomReturnDist κ hsm x₀ k =
      (markovChainLaw (Measure.dirac (x₀, true)) K).real
        {ω | firstReturnTime (splitAtom U) ω = (k : WithTop ℕ)} := by
  rw [atomReturnDist_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- Identification `(tabooMeasure K (splitAtom U) k (x₀, true)).real (splitAtom U) = atomReturnDist`
for `k ≥ 1`. -/
theorem tabooMeasure_splitAtom_real_eq_atomReturnDist (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) (x₀ : S)
    {k : ℕ} (hk : 1 ≤ k) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    (tabooMeasure K (splitAtom U) k (x₀, true)).real (splitAtom U) =
      atomReturnDist κ hsm x₀ k := by
  intro K hKm
  dsimp only [K]
  rw [atomReturnDist_of_pos κ hsm x₀ hk, Measure.real, Measure.real,
    tabooMeasure_self_eq_prob_firstReturnTime_eq (splitKernel κ hsm.measurableSet δ μ
      hsm.smallSetDoeblin) (measurableSet_splitAtom hsm.measurableSet) hk (x₀, true)]

/-- For every starting point `p : S × Bool`, the atom-hitting taboo masses sum to `1`. -/
theorem tsum_tabooMeasure_splitAtom_eq_one (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) (p : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let aSeq : ℕ → ℝ := fun k ↦
      if k = 0 then 0 else (tabooMeasure K (splitAtom U) k p).real (splitAtom U)
    Summable aSeq ∧ ∑' k : ℕ, aSeq k = 1 ∧ HasSum (fun k : ℕ ↦ aSeq (k + 1)) 1 := by
  intro K hKm aSeq
  have hα := measurableSet_splitAtom hsm.measurableSet
  obtain ⟨hfin, _, _, _, _, _, _, _⟩ :=
    splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC p
  let E : ℕ → Set (ℕ → S × Bool) := fun n ↦
    {ω | firstReturnTime (splitAtom U) ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_singleton _).preimage (measurable_firstReturnTime hα)
  have hdisj : Pairwise (Function.onFun Disjoint E) :=
    (firstReturnTime_succ_partition (splitAtom U)).1
  have hfin_eq : (⋃ n : ℕ, E n) =
      {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω ≠ ⊤} :=
    (firstReturnTime_succ_partition (splitAtom U)).2
  have hnull : markovChainLaw (Measure.dirac p) K
      {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω = ⊤} = 0 := by
    have h0 := ae_iff.mp hfin
    simpa [not_ne_iff] using h0
  have hP_fin : markovChainLaw (Measure.dirac p) K
      {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω ≠ ⊤} = 1 := by
    have hm_top : MeasurableSet {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω = ⊤} :=
      (measurableSet_singleton ⊤).preimage (measurable_firstReturnTime hα)
    rw [show {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω ≠ ⊤} =
        ({ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω = ⊤})ᶜ from rfl,
      prob_compl_eq_one_sub hm_top, hnull, tsub_zero]
  have htsum_enn : (∑' n : ℕ, ENNReal.ofReal (aSeq (n + 1))) = 1 := by
    have hterm (n : ℕ) : ENNReal.ofReal (aSeq (n + 1)) =
        markovChainLaw (Measure.dirac p) K (E n) := by
      simp only [aSeq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        tabooMeasure_self_eq_prob_firstReturnTime_eq K hα (Nat.succ_pos n) p, measureReal_def]
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    calc (∑' n : ℕ, ENNReal.ofReal (aSeq (n + 1)))
        = ∑' n : ℕ, markovChainLaw (Measure.dirac p) K (E n) := tsum_congr hterm
      _ = markovChainLaw (Measure.dirac p) K (⋃ n : ℕ, E n) := (measure_iUnion hdisj hEm).symm
      _ = 1 := by rw [hfin_eq, hP_fin]
  have hnn (n : ℕ) : 0 ≤ aSeq (n + 1) := by
    simp [aSeq, measureReal_nonneg]
  have hrange (N : ℕ) : ∑ n ∈ Finset.range N, aSeq (n + 1) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n, ENNReal.ofReal_one, ← htsum_enn]
      exact sum_le_tsum (Finset.range N)
  have hsumm_succ : Summable fun n : ℕ ↦ aSeq (n + 1) := summable_of_sum_range_le hnn hrange
  have hsum_one : ∑' n : ℕ, aSeq (n + 1) = 1 :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) zero_le_one).mp <| by
      rw [ENNReal.ofReal_tsum_of_nonneg hnn hsumm_succ, htsum_enn, ENNReal.ofReal_one]
  have hsumm : Summable aSeq := (summable_nat_add_iff 1).mp hsumm_succ
  have hts : ∑' k : ℕ, aSeq k = 1 := by
    rw [hsumm.tsum_eq_zero_add, hsum_one]; simp [aSeq]
  exact ⟨hsumm, hts, hsum_one ▸ hsumm_succ.hasSum⟩

/-- `atomReturnDist κ hsm x₀` is a genuine discrete increment distribution. -/
theorem isIncrementDist_atomReturnDist (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) (x₀ : S) :
    IsIncrementDist (atomReturnDist κ hsm x₀) := by
  set K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
  have := isMarkov_split' κ hsm
  obtain ⟨_, _, hhas⟩ :=
    tsum_tabooMeasure_splitAtom_eq_one κ hsm hdr hpet hMU hMC (x₀, true)
  have heq : (fun k : ℕ ↦ if k = 0 then (0 : ℝ)
        else (tabooMeasure K (splitAtom U) k (x₀, true)).real (splitAtom U)) =
      atomReturnDist κ hsm x₀ := by
    funext k; by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      exact tabooMeasure_splitAtom_real_eq_atomReturnDist κ hsm x₀ (Nat.pos_of_ne_zero hk)
  rw [heq] at hhas
  refine isIncrementDist_iff.mpr ⟨atomReturnDist_zero κ hsm x₀, fun n ↦ ?_, hhas⟩
  by_cases hn : n = 0
  · simp [hn]
  · rw [atomReturnDist_of_pos κ hsm x₀ (Nat.pos_of_ne_zero hn)]
    exact measureReal_nonneg

/-- First-step return atom probability `atomReturnDist κ hsm x₀ 1 = δ / 2` (Appendix C, L311). -/
theorem atomReturnDist_one_eq (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ) (x₀ : S) :
    atomReturnDist κ hsm x₀ 1 = δ / 2 := by
  set K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
  have := isMarkov_split' κ hsm
  have hU := hsm.measurableSet; have hα := measurableSet_splitAtom hU
  have hset : {ω : ℕ → S × Bool | firstReturnTime (splitAtom U) ω = ((1 : ℕ) : WithTop ℕ)} =
      (fun ω : ℕ → S × Bool ↦ ω 1) ⁻¹' splitAtom U := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h ↦ (firstReturnTime_eq_coe_iff le_rfl).mp h |>.2,
      fun h ↦ (firstReturnTime_eq_coe_iff le_rfl).mpr ⟨fun j hj ↦ by
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; omega, h⟩⟩
  rw [atomReturnDist_of_pos κ hsm x₀ le_rfl, hset, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply 1) hα, Measure.markovChainLaw_map_eval, pow_one,
    Measure.dirac_bind K.measurable, show K = splitKernel κ hU δ μ hsm.smallSetDoeblin from rfl,
    splitKernel_def, nummelinSplitKernel_apply_true, ← splitMeasure_def,
    splitMeasure_splitAtom hU δ μ, hsm.measure_eq_one, mul_one,
    ENNReal.toReal_ofReal (by linarith [hsm.delta_pos])]

/-- Exponential moment bound on atom-hitting taboo probabilities from any `p : S × Bool`. -/
theorem sum_range_disjoint_taboo_pow_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) (p : S × Bool) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    have : IsMarkovKernel K :=
      isMarkovKernel_splitKernel κ hsm.measurableSet hsm.smallSetDoeblin
        (by linarith [hsm.delta_le_one])
    let rα := harrisSplitRate δ lam b c M_U M_C N₀
    let Dα := harrisSplitConst δ lam b c M_U M_C N₀
    (Summable fun k : ℕ ↦
        (if k = 0 then (0 : ℝ) else (tabooMeasure K (splitAtom U) k p).real (splitAtom U)) *
          rα ^ k) ∧
      ∑' k : ℕ,
          (if k = 0 then (0 : ℝ) else (tabooMeasure K (splitAtom U) k p).real (splitAtom U)) *
            rα ^ k ≤
        (1 + (rα - 1) * Dα) * splitV V p := by
  intro K hKm rα Dα
  set P := markovChainLaw (Measure.dirac p) K
  have hα := measurableSet_splitAtom hsm.measurableSet
  obtain ⟨_, _, hint_pow, _, _, _, hpow_le, _⟩ :=
    splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC p
  have hrα1 := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  have hrα0 : 0 ≤ rα := zero_le_one.trans hrα1.le
  let E : ℕ → Set (ℕ → S × Bool) := fun k ↦
    {ω | firstReturnTime (splitAtom U) ω = (k : WithTop ℕ)}
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_singleton _).preimage (measurable_firstReturnTime hα)
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun a b hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω ha hb
    exact hab (WithTop.coe_inj.mp (by rw [← Nat.cast_withTop, ← Nat.cast_withTop, ← ha, hb]))
  let a : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else (tabooMeasure K (splitAtom U) k p).real (splitAtom U)
  have ha_nn (k : ℕ) : 0 ≤ a k * rα ^ k := by
    by_cases hk : k = 0
    · simp [a, hk]
    · simp only [a, hk, ↓reduceIte]; exact mul_nonneg measureReal_nonneg (pow_nonneg hrα0 _)
  have hrange (N : ℕ) : ∑ k ∈ Finset.range N, a k * rα ^ k ≤ (1 + (rα - 1) * Dα) * splitV V p := by
    have hterm_eq (k : ℕ) (hk : k ∈ Finset.Ico 1 N) :
        a k * rα ^ k = ∫ ω in E k, rα ^ (firstReturnTime (splitAtom U) ω).untopD 0 ∂P := by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hcongr : Set.EqOn
          (fun ω : ℕ → S × Bool ↦ rα ^ (firstReturnTime (splitAtom U) ω).untopD 0)
          (fun _ ↦ rα ^ k) (E k) := fun ω hω ↦ by
        have hu : (firstReturnTime (splitAtom U) ω).untopD 0 = k := by
          change (firstReturnTime (splitAtom U) ω).untopD 0 = ((k : ℕ) : WithTop ℕ).untopD 0
          congr 1
        dsimp only; rw [hu]
      rw [setIntegral_congr_fun (hEm k) hcongr, setIntegral_const, smul_eq_mul]
      dsimp only [a, E, P]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), measureReal_def, measureReal_def,
        tabooMeasure_self_eq_prob_firstReturnTime_eq K hα hk1 p]
    have hsum_ico : ∑ k ∈ Finset.range N, a k * rα ^ k = ∑ k ∈ Finset.Ico 1 N, a k * rα ^ k := by
      cases N with
      | zero => simp
      | succ M =>
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
        simp [a]
    rw [hsum_ico, Finset.sum_congr rfl hterm_eq,
      ← integral_biUnion_finset (Finset.Ico 1 N) (fun k _ ↦ hEm k)
        (hdisj.set_pairwise _) (fun k _ ↦ hint_pow.integrableOn)]
    refine (setIntegral_le_integral hint_pow (ae_of_all _ fun _ ↦ pow_nonneg hrα0 _)).trans hpow_le
  exact ⟨summable_of_sum_range_le ha_nn hrange, Real.tsum_le_of_sum_range_le ha_nn hrange⟩

/-- Exponential moment bound `∑' n, atomReturnDist κ hsm x₀ n * r_α^n ≤ harrisAtomMomentBound`
for `x₀ ∈ U`. -/
theorem summable_atomReturnDist_mul_pow_le (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) {x₀ : S} (hx₀ : x₀ ∈ U) :
    let rα := harrisSplitRate δ lam b c M_U M_C N₀
    (Summable fun n : ℕ ↦ atomReturnDist κ hsm x₀ n * rα ^ n) ∧
      ∑' n : ℕ, atomReturnDist κ hsm x₀ n * rα ^ n ≤
        harrisAtomMomentBound δ lam b c M_U M_C N₀ := by
  intro rα
  set K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
  have := isMarkov_split' κ hsm
  obtain ⟨hsumm, htsum⟩ := sum_range_disjoint_taboo_pow_le κ hsm hdr hpet hMU hMC (x₀, true)
  have heq : (fun n : ℕ ↦ atomReturnDist κ hsm x₀ n * rα ^ n) = fun k : ℕ ↦
      (if k = 0 then (0 : ℝ) else (tabooMeasure K (splitAtom U) k (x₀, true)).real (splitAtom U)) *
        rα ^ k := by
    funext k; by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      rw [tabooMeasure_splitAtom_real_eq_atomReturnDist κ hsm x₀ (Nat.pos_of_ne_zero hk)]
  rw [heq]
  have hrα := (one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le).le
  have hDα := harrisSplitConst_nonneg (M_U := M_U) (M_C := M_C) hsm.delta_pos hsm.delta_le_one
    hdr.lam_pos hdr.lam_lt_one hdr.b_nonneg hpet.c_pos hpet.one_le
  have hle_B : (1 + (rα - 1) * harrisSplitConst δ lam b c M_U M_C N₀) * splitV V (x₀, true) ≤
      harrisAtomMomentBound δ lam b c M_U M_C N₀ := by
    rw [splitV_apply, harrisAtomMomentBound_def]
    exact mul_le_mul_of_nonneg_left ((hMU x₀ hx₀).trans (le_max_left M_U 1)) (by nlinarith)
  exact ⟨hsumm, htsum.trans hle_B⟩

/-- Identification `renewalSeq (atomReturnDist κ hsm x₀) n = ((K ^ n) (x₀, true)).real α` for
all `n : ℕ` when `x₀ ∈ U`. -/
theorem renewalSeq_atomReturnDist_eq (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {x₀ : S} (hx₀ : x₀ ∈ U) (n : ℕ) :
    let K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
    renewalSeq (atomReturnDist κ hsm x₀) n = ((K ^ n) (x₀, true)).real (splitAtom U) := by
  intro K
  have := isMarkov_split' κ hsm
  have hα := measurableSet_splitAtom hsm.measurableSet
  have hat := isAtom_splitAtom κ hsm
  have hxα : (x₀, true) ∈ splitAtom U := mem_splitAtom_iff.mpr ⟨hx₀, rfl⟩
  have hfin_k (k : ℕ) : IsFiniteMeasure (tabooMeasure K (splitAtom U) k (x₀, true)) :=
    isFiniteMeasure_of_le ((K ^ k) (x₀, true)) (tabooMeasure_le_pow K _ _ _)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [renewalSeq_zero, pow_zero, Kernel.one_def, Kernel.id_apply, measureReal_def,
        Measure.dirac_apply_of_mem hxα, ENNReal.toReal_one]
    | succ n =>
      have hpow := kernel_pow_inter_eq_sum_taboo K hα MeasurableSet.univ (Nat.succ_pos n) (x₀, true)
      simp only [Set.inter_univ] at hpow
      have hconst (k : ℕ) (_ : k ∈ Finset.Ico 1 (n + 2)) :
          ∫⁻ v in splitAtom U, (K ^ (n + 1 - k)) v (splitAtom U)
              ∂(tabooMeasure K (splitAtom U) k (x₀, true)) =
            tabooMeasure K (splitAtom U) k (x₀, true) (splitAtom U) *
              (K ^ (n + 1 - k)) (x₀, true) (splitAtom U) := by
        rw [setLIntegral_congr_fun hα fun v hv ↦ by
            rw [kernel_pow_atom_apply_atom_eq hat hxα hv (n + 1 - k)],
          setLIntegral_const, mul_comm]
      rw [Finset.sum_congr rfl hconst] at hpow
      have hreal : ((K ^ (n + 1)) (x₀, true)).real (splitAtom U) =
          ∑ k ∈ Finset.Ico 1 (n + 2),
            (tabooMeasure K (splitAtom U) k (x₀, true)).real (splitAtom U) *
              ((K ^ (n + 1 - k)) (x₀, true)).real (splitAtom U) := by
        rw [measureReal_def, hpow, ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top
          (measure_ne_top _ _) (measure_ne_top _ _)]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [ENNReal.toReal_mul]; rfl
      rw [hreal, renewalSeq_succ, ← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_add' _ 0 (n + 1) 1]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hkn : k < n + 1 := (Finset.mem_Ico.mp hk).2
      rw [← tabooMeasure_splitAtom_real_eq_atomReturnDist κ hsm x₀ hk1,
        show n + 1 - (k + 1) = n - k by omega, ih (n - k) (by omega)]

/-- Identification
`stationaryLimit (atomReturnDist κ hsm x₀) = (splitInvariantMeasure κ hsm).real α`
when `x₀ ∈ U`. -/
theorem stationaryLimit_atomReturnDist_eq (κ : Kernel S S) [IsMarkovKernel κ]
    {U : Set S} {δ : ℝ} {μ : Measure S} (hsm : IsQuantSmallSet κ U δ μ)
    {V : S → ℝ} {lam b : ℝ} {C : Set S} (hdr : IsFosterDrift κ V lam b C)
    {N₀ : ℕ} {c M_U M_C : ℝ} (hpet : IsQuantPetite κ C U N₀ c)
    (hMU : ∀ x ∈ U, V x ≤ M_U) (hMC : ∀ x ∈ C, V x ≤ M_C) {x₀ : S} (hx₀ : x₀ ∈ U) :
    stationaryLimit (atomReturnDist κ hsm x₀) =
      (splitInvariantMeasure κ hsm).real (splitAtom U) := by
  set K := splitKernel κ hsm.measurableSet δ μ hsm.smallSetDoeblin
  have := isMarkov_split' κ hsm
  set Px := markovChainLaw (Measure.dirac (x₀, true)) K
  have hα := measurableSet_splitAtom hsm.measurableSet
  obtain ⟨_, hint_eq⟩ := splitInvariantMeasure_real_splitAtom_eq κ hsm hdr hpet hMU hMC hx₀
  obtain ⟨hfin, _, _, _, _, _, _, _⟩ :=
    splitReturnAtom_moment_bound κ hsm hdr hpet hMU hMC (x₀, true)
  obtain ⟨hint_untop, _⟩ := splitReturnAtom_untop_integrable_le κ hsm hdr hpet hMU hMC (x₀, true)
  have hp := isIncrementDist_atomReturnDist κ hsm hdr hpet hMU hMC x₀
  have hrα := one_lt_harrisSplitRate (b := b) (M_U := M_U) (M_C := M_C) hsm.delta_pos
    hsm.delta_le_one hdr.lam_pos hdr.lam_lt_one hpet.c_pos hpet.one_le
  have hmean := (summable_nat_mul_increment hp hrα
    (summable_atomReturnDist_mul_pow_le κ hsm hdr hpet hMU hMC hx₀).1).1
  let E : ℕ → Set (ℕ → S × Bool) := fun n ↦
    {ω | firstReturnTime (splitAtom U) ω = ((n + 1 : ℕ) : WithTop ℕ)}
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_singleton _).preimage (measurable_firstReturnTime hα)
  have hdisj : Pairwise (Function.onFun Disjoint E) :=
    (firstReturnTime_succ_partition (splitAtom U)).1
  have hae_mem : ∀ᵐ ω ∂Px, ω ∈ ⋃ n : ℕ, E n := by
    filter_upwards [hfin] with ω hω
    change ω ∈ ⋃ n : ℕ, {w | firstReturnTime (splitAtom U) w = ((n + 1 : ℕ) : WithTop ℕ)}
    rw [(firstReturnTime_succ_partition (splitAtom U)).2]
    exact hω
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (((firstReturnTime (splitAtom U) ω).untopD 0 : ℕ) : ℝ) ∂Px =
      ENNReal.ofReal (∑' k : ℕ, (k : ℝ) * atomReturnDist κ hsm x₀ k) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_mem, lintegral_iUnion hEm hdisj]
    have hterm (n : ℕ) :
        ∫⁻ ω in E n, ENNReal.ofReal (((firstReturnTime (splitAtom U) ω).untopD 0 : ℕ) : ℝ) ∂Px =
          ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * atomReturnDist κ hsm x₀ (n + 1)) := by
      have hcongr : Set.EqOn
          (fun ω : ℕ → S × Bool ↦
            ENNReal.ofReal (((firstReturnTime (splitAtom U) ω).untopD 0 : ℕ) : ℝ))
          (fun _ ↦ ENNReal.ofReal ((n + 1 : ℕ) : ℝ)) (E n) := fun ω hω ↦ by
        have hu : (firstReturnTime (splitAtom U) ω).untopD 0 = n + 1 := by
          change (firstReturnTime (splitAtom U) ω).untopD 0 =
            (((n + 1 : ℕ) : WithTop ℕ)).untopD 0
          congr 1
        dsimp only; rw [hu]
      rw [setLIntegral_congr_fun (hEm n) hcongr, setLIntegral_const,
        atomReturnDist_of_pos κ hsm x₀ (Nat.succ_pos n), measureReal_def,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _),
        mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (hp.nonneg _))
        ((summable_nat_add_iff 1).mpr hmean),
      hmean.tsum_eq_zero_add]
    simp [hp.zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_untop (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
    at hlint_eq
  have hmean_eq : ∫ ω, ((WithTop.untopD 0 (firstReturnTime (splitAtom U) ω) : ℕ) : ℝ) ∂Px =
      ∑' k : ℕ, (k : ℝ) * atomReturnDist κ hsm x₀ k :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hp.nonneg k))).mp hlint_eq
  rw [stationaryLimit_def, hint_eq, hmean_eq]

end AtomRenewal

end

end Papers.arxiv_2303_04239
