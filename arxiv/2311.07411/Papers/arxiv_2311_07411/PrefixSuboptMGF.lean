module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Jongeneel, Daniel Kuhn, Mengmeng Li,
   "A Large Deviations Perspective on Policy Gradient Algorithms", arXiv:2311.07411v3,
   https://arxiv.org/abs/2311.07411v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07411.PolyakLojasiewicz

/-!
# Prefix PL Events, Harvey Claim A.7, and One-Step Suboptimality MGF Recursions

This module formalizes the prefix Polyak–Łojasiewicz superlevel events `plPrefixEvent`, Harvey
et al. (2019) Claim A.7 (`harvey_claim_a7`), the global upper bound `softmaxPlConst ≤ 2 * L₁`
for `2 ≤ card A`, the deterministic initial suboptimality bound, and the step-size / conditional
MGF recursion estimates from Jongeneel, Kuhn, and Li, *A Large Deviations Perspective on Policy
Gradient Algorithms* (`arXiv:2311.07411v3`, `mainVDec9.tex`, lines 250–399, 416–422), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_07411.plPrefixEvent`,
  `Papers.arxiv_2311_07411.plPrefixEvent_subset_of_le`,
  `Papers.arxiv_2311_07411.plPrefixEvent_succ_subset`,
  `Papers.arxiv_2311_07411.plGlobalEvent_subset_plPrefixEvent`,
  `Papers.arxiv_2311_07411.exists_measurable_plPrefixEvent_eq_spgHistory`,
  `Papers.arxiv_2311_07411.measurableSet_plPrefixEvent`.
- `Papers.arxiv_2311_07411.harvey_claim_a7`.
- `Papers.arxiv_2311_07411.softmaxPlConst_le_two_mul_lipschitz`,
  `Papers.arxiv_2311_07411.subopt_init_le_half_lipschitz_mul_sq`.
- `Papers.arxiv_2311_07411.rec_coeff_lt_one_and_ratio_le`,
  `Papers.arxiv_2311_07411.spg_one_step_subopt_le`,
  `Papers.arxiv_2311_07411.exp_subopt_cond_step_le`.

## Source correspondence

- `mainVDec9.tex`: Section 3, eqs. `(\ref{recursion:start})`,
  `(\ref{equ:phi:rec})`, `(\ref{equ:phi:rec:2})`, `(\ref{equ:at})`, `(\ref{equ:at:2})`, Harvey et
  al. (2019) Claim A.7 (lines 250–399, 416–422).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2311_07411

/-! ### 1. Prefix PL Events and Harvey et al. (2019) Claim A.7 -/

section PrefixAndHarvey

/-- Prefix PL superlevel event
`A_n = {ω | ∀ k ≤ n, μ ≤ softmaxPlConst ... (spgIterate ... k ω)}`. At `n = 0`,
`A_0 = {ω | μ ≤ softmaxPlConst ... (θ₁ ω)}`; at `n`, `A_n` is measurable w.r.t.
`spgHistory θ₁ Z n`. -/
def plPrefixEvent {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ k ≤ n, μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
    (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z k ω)}

lemma plPrefixEvent_def {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) (n : ℕ) :
    plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n =
      {ω | ∀ k ≤ n, μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z k ω)} := by rfl

@[simp, grind =]
lemma mem_plPrefixEvent_iff {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {c : S → A → ℝ} {γ τ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {hτ : 0 < τ} {ρ : PMF S} {ηSeq : ℕ → ℝ}
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    {μ : ℝ} {n : ℕ} {ω : Ω} :
    ω ∈ plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n ↔
      ∀ k ≤ n, μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z k ω) := by rfl

/-- Antitonicity of `plPrefixEvent` in the horizon index `n`. -/
theorem plPrefixEvent_subset_of_le {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n ⊆
      plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ m := fun _ h k hk ↦ h k (hk.trans hmn)

/-- One-step nestedness `A_{n+1} ⊆ A_n`. -/
theorem plPrefixEvent_succ_subset {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) (n : ℕ) :
    plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ (n + 1) ⊆
      plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n :=
  plPrefixEvent_subset_of_le P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ (Nat.le_succ n)

/-- Containment of the global uniform PL superlevel event `E_μ` inside every `plPrefixEvent`. -/
theorem plGlobalEvent_subset_plPrefixEvent {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A]
    [Nonempty A] (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) (n : ℕ) :
    {ω | ∀ k : ℕ, μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ
        (spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z k ω)} ⊆
      plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n := fun _ h k _ ↦ h k

/-- Every prefix PL event `A_n` is the preimage of a measurable history set under `spgHistory θ₁ Z
n`, and hence is measurable whenever `θ₁` and `(Z k)` are measurable. -/
theorem exists_measurable_plPrefixEvent_eq_spgHistory
    {S A Ω : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    (θ₁ : Ω → EuclideanSpace ℝ (S × A)) (Z : ℕ → Ω → EuclideanSpace ℝ (S × A))
    (μ : ℝ) (n : ℕ) :
    ∃ B : Set (EuclideanSpace ℝ (S × A) × (Fin n → EuclideanSpace ℝ (S × A))),
      MeasurableSet B ∧
        plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n = (spgHistory θ₁ Z n) ⁻¹' B := by
  have hk_fn : ∀ k : Finset.Iic n,
      ∃ gk : (EuclideanSpace ℝ (S × A) × (Fin n → EuclideanSpace ℝ (S × A))) →
          EuclideanSpace ℝ (S × A),
        Measurable gk ∧
          ∀ ω : Ω, spgIterate P c τ hγ₀ hγ₁ ρ ηSeq θ₁ Z k.1 ω = gk (spgHistory θ₁ Z n ω) := by
    rintro ⟨k, hk⟩
    obtain ⟨fn, hfn, hfn_eq⟩ := exists_measurable_spgIterate_eq_spgHistory P c τ hγ₀ hγ₁ ρ ηSeq
      θ₁ Z k
    let proj : EuclideanSpace ℝ (S × A) × (Fin n → EuclideanSpace ℝ (S × A)) →
        EuclideanSpace ℝ (S × A) × (Fin k → EuclideanSpace ℝ (S × A)) :=
      fun h ↦ (h.1, fun i ↦ h.2 (Fin.castLE (Finset.mem_Iic.mp hk) i))
    have hproj : Measurable proj := measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (Fin.castLE (Finset.mem_Iic.mp hk) i)).comp measurable_snd)
    exact ⟨fn ∘ proj, hfn.comp hproj, fun ω ↦ by rw [hfn_eq ω]; simp [proj, spgHistory_apply]⟩
  choose gk hgk_meas hgk_eq using hk_fn
  let B := ⋂ k : Finset.Iic n, {h | μ ≤ softmaxPlConst P c hγ₀ hγ₁ hτ ρ (gk k h)}
  refine ⟨B, MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const
    ((continuous_softmaxPlConst P c hγ₀ hγ₁ hτ ρ).measurable.comp (hgk_meas k)), ?_⟩
  ext ω; simp only [B, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, mem_plPrefixEvent_iff]
  exact ⟨fun h ⟨k, hk⟩ ↦ by rw [← hgk_eq ⟨k, hk⟩ ω]; exact h k (Finset.mem_Iic.mp hk),
    fun h k hk ↦ by rw [hgk_eq ⟨k, Finset.mem_Iic.mpr hk⟩ ω]; exact h ⟨k, Finset.mem_Iic.mpr hk⟩⟩

/-- Measurability of `plPrefixEvent P ... μ n` under measurability of `θ₁` and `(Z k)`. -/
theorem measurableSet_plPrefixEvent
    {S A Ω : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hτ : 0 < τ) (ρ : PMF S) (ηSeq : ℕ → ℝ)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} {Z : ℕ → Ω → EuclideanSpace ℝ (S × A)}
    (hθ₁ : Measurable θ₁) (hZ : ∀ k : ℕ, Measurable (Z k)) (μ : ℝ) (n : ℕ) :
    MeasurableSet (plPrefixEvent P c hγ₀ hγ₁ hτ ρ ηSeq θ₁ Z μ n) := by
  obtain ⟨B, hB, heq⟩ := exists_measurable_plPrefixEvent_eq_spgHistory P c hγ₀ hγ₁ hτ ρ ηSeq
    θ₁ Z μ n
  rw [heq]; exact (measurable_spgHistory hθ₁ hZ n) hB

/-- **Harvey et al. (2019), Claim A.7**: On a measure space, if a measurable real random
variable `X` satisfies `∫ ω in A, Real.exp (lam * X ω) ∂μ ≤ C₁ * Real.exp (lam * C₂)` for
`0 ≤ lam ≤ C₂⁻¹`, then `μ.real (A ∩ {ω | C₃ ≤ X ω}) ≤ C₁ * Real.exp (1 - C₃ / C₂)` for every
`C₃ : ℝ`, and `μ.real (A ∩ {ω | C₂ * Real.log p⁻¹ ≤ X ω}) ≤ C₁ * Real.exp 1 * p` for `p > 0`. -/
theorem harvey_claim_a7 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) {X : Ω → ℝ}
    (hX : Measurable X) {C₁ C₂ : ℝ} (hC₂ : 0 < C₂)
    (hMGF : ∀ lam : ℝ, 0 ≤ lam → lam ≤ C₂⁻¹ →
      IntegrableOn (fun ω ↦ Real.exp (lam * X ω)) A μ ∧
        ∫ ω in A, Real.exp (lam * X ω) ∂μ ≤ C₁ * Real.exp (lam * C₂)) :
    (∀ C₃ : ℝ, μ.real (A ∩ {ω | C₃ ≤ X ω}) ≤ C₁ * Real.exp (1 - C₃ / C₂)) ∧
    (∀ {p : ℝ}, 0 < p →
      μ.real (A ∩ {ω | C₂ * Real.log p⁻¹ ≤ X ω}) ≤ C₁ * Real.exp 1 * p) := by
  let _ := hA
  obtain ⟨hint, hbd⟩ := hMGF C₂⁻¹ (inv_pos.mpr hC₂).le le_rfl
  rw [inv_mul_cancel₀ hC₂.ne'] at hbd
  have hmain : ∀ C₃ : ℝ, μ.real (A ∩ {ω | C₃ ≤ X ω}) ≤ C₁ * Real.exp (1 - C₃ / C₂) :=
    fun C₃ ↦ by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.restrict A)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (C₂⁻¹ * C₃))
      have hS_meas : MeasurableSet {ω | C₃ ≤ X ω} := measurableSet_le measurable_const hX
      have hset_eq : {ω | Real.exp (C₂⁻¹ * C₃) ≤ Real.exp (C₂⁻¹ * X ω)} = {ω | C₃ ≤ X ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
        exact mul_le_mul_iff_right₀ (inv_pos.mpr hC₂)
      have hmeas_eq : (μ.restrict A).real {ω | Real.exp (C₂⁻¹ * C₃) ≤ Real.exp (C₂⁻¹ * X ω)} =
          μ.real (A ∩ {ω | C₃ ≤ X ω}) := by
        rw [hset_eq, Measure.real, Measure.restrict_apply hS_meas, Set.inter_comm]; rfl
      rw [hmeas_eq] at hmarkov
      exact ((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hbd)).trans_eq
        (by rw [mul_div_assoc, ← Real.exp_sub, div_eq_inv_mul])
  refine ⟨hmain, fun {p} hp ↦ (hmain (C₂ * Real.log p⁻¹)).trans_eq ?_⟩
  rw [mul_div_cancel_left₀ _ hC₂.ne', Real.log_inv, sub_neg_eq_add, Real.exp_add, Real.exp_log hp,
    mul_assoc]

end PrefixAndHarvey

/-! ### 2. PL Upper Bound and One-Step Suboptimality MGF Estimates -/

section SuboptMGFSteps

private lemma ciInf_eq_finset_inf' {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (⨅ i : ι, f i) = Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact le_antisymm (by rw [hi₀]; exact ciInf_le (Set.finite_range f).bddBelow i₀)
    (le_ciInf fun i ↦ Finset.inf'_le f (Finset.mem_univ i))

/-- Under $|A| \ge 2$ and full-support $\rho$, the non-uniform PL constant `softmaxPlConst ... θ`
is globally bounded above by $2 L_1$ for any Lipschitz modulus $L_1$ of `softmaxRegGrad`. -/
theorem softmaxPlConst_le_two_mul_lipschitz
    {S A : Type*} [Fintype S] [Nonempty S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ L₁ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (hA : 2 ≤ Fintype.card A)
    (hL₁ : 0 < L₁) (hLip : LipschitzWith ⟨L₁, hL₁.le⟩ (softmaxRegGrad P c τ hγ₀ hγ₁ ρ))
    (θ : EuclideanSpace ℝ (S × A)) :
    softmaxPlConst P c hγ₀ hγ₁ hτ ρ θ ≤ 2 * L₁ := by
  classical
  let θ₀ := softmaxOptLogits P c hγ₀ hγ₁ hτ
  have hsmooth := abs_mdpRegCostValue_sub_inner_le_of_lipschitzWith P c τ hγ₀ hγ₁ ρ hLip
  by_cases hrc : rowCenterLogits θ = θ₀
  · rw [← softmaxPlConst_rowCenterLogits P c hγ₀ hγ₁ hτ ρ θ, hrc]
    have hopt_le := softmaxPlConst_softmaxOptLogits_le P c hγ₀ hγ₁ hτ hA ρ
    obtain ⟨s₀⟩ := ‹Nonempty S›
    obtain ⟨a₀, a₁, ha⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card A)
    let u : EuclideanSpace ℝ (S × A) :=
      EuclideanSpace.single (s₀, a₀) (1 : ℝ) - EuclideanSpace.single (s₀, a₁) (1 : ℝ)
    have hu_rc : rowCenterLogits u = u := by
      ext ⟨s, a⟩
      have hsum : ∑ b : A, u (s, b) = 0 := by
        dsimp only [u]; simp only [PiLp.sub_apply, Finset.sum_sub_distrib, PiLp.single_apply]
        by_cases hs : s = s₀ <;> simp [Prod.ext_iff, hs]
      rw [rowCenterLogits_apply, rowMeanLogits_apply, hsum, mul_zero, sub_zero]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hv := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v (s₀, a₀)) h0
      dsimp only [u] at hv
      rw [PiLp.sub_apply, PiLp.single_apply, PiLp.single_apply, PiLp.zero_apply] at hv
      simp [Prod.ext_iff, ha] at hv
    have hcoerc := le_inner_softmaxOptHessian_of_rowCenterLogits_eq P c hγ₀ hγ₁ hτ ρ hu_rc
    have hhess := (inner_softmaxOptHessian_le_lipschitz P c hγ₀ hγ₁ hτ ρ hLip u).2
    have hinf_le : τ * Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ (ρ s).toReal) *
        Finset.univ.inf' Finset.univ_nonempty
          (fun sa : S × A ↦ (softmaxPolicy θ₀ sa.1 sa.2).toReal) ≤ L₁ := by
      rw [← ciInf_eq_finset_inf', ← ciInf_eq_finset_inf']
      exact le_of_mul_le_mul_right (hcoerc.trans hhess) (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
    exact hopt_le.trans (by linarith)
  · have hneq : mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ ≠
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ :=
      fun h ↦ hrc ((mdpRegCostValue_eq_min_iff_rowCenterLogits_eq P c hγ₀ hγ₁ hτ hρ θ).mp h)
    have hgap : 0 < mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ -
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₀) ρ :=
      sub_pos.mpr (lt_of_le_of_ne (mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ _)
        (Ne.symm hneq))
    exact le_of_mul_le_mul_right
      ((norm_softmaxRegGrad_sq_ge_softmaxPlConst_mul_sub P c hγ₀ hγ₁ hτ hρ θ).trans
        (norm_softmaxRegGrad_sq_le_two_mul_mul_sub P c τ hγ₀ hγ₁ ρ hL₁.le hsmooth
          (fun θ' _ ↦ mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ _) θ)) hgap

/-- Under warm-start initialization (`IsWarmStart`), $0 \le L_1$, and $L_1$-smoothness, the
initial value gap is deterministically bounded by $(L_1 / 2) \Delta^2$. -/
theorem subopt_init_le_half_lipschitz_mul_sq
    {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (c : S → A → ℝ) {γ τ Δ L₁ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S) (hL₁ : 0 ≤ L₁)
    {θ₁ : Ω → EuclideanSpace ℝ (S × A)} (hWarm : IsWarmStart P c τ hγ₀ hγ₁ ρ Δ θ₁)
    (hsmooth : ∀ θ₁' θ₂' : EuclideanSpace ℝ (S × A),
      |mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₂') ρ -
          mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ₁') ρ -
          ⟪softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ₁', θ₂' - θ₁'⟫_ℝ| ≤
        (L₁ / 2) * ‖θ₂' - θ₁'‖ ^ 2)
    {θStar : EuclideanSpace ℝ (S × A)} (hθStar : θStar ∈ optimalParamSet P c τ hγ₀ hγ₁ ρ)
    (ω : Ω) :
    mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (θ₁ ω)) ρ -
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ ≤ (L₁ / 2) * Δ ^ 2 := by
  rw [mdpRegCostValue_eq_of_mem_optimalParamSet P c hγ₀ hγ₁ hτ hθStar]
  obtain ⟨θOpt, hθOpt, hdist⟩ := hWarm.exists_optimalParam
  have hrc := (mem_optimalParamSet_iff_rowCenterLogits_eq P c hγ₀ hγ₁ hτ hWarm.pos_rho θOpt).mp
    hθOpt
  have hg0 : softmaxRegGrad P c τ hγ₀ hγ₁ ρ θOpt = 0 := by
    rw [← softmaxRegGrad_rowCenterLogits, hrc, softmaxRegGrad_softmaxOptLogits]
  have hV_eq := mdpRegCostValue_eq_of_mem_optimalParamSet P c hγ₀ hγ₁ hτ hθOpt
  have hsm := (abs_le.mp (hsmooth θOpt (θ₁ ω))).2
  rw [hg0, inner_zero_left, sub_zero, hV_eq] at hsm
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hdist ω) 2)
    (by positivity : 0 ≤ L₁ / 2)]

/-- Algebra for `eqs. (equ:at)` and `(equ:at:2)`: verifies `a_k + B_0 C_0 b_k^2 < 1` and the
uniform upper bound on `2 c_k C_M / (1 - (a_k + B_0 C_0 b_k^2))`. -/
theorem rec_coeff_lt_one_and_ratio_le
    {σ η t₀ L₁ μ : ℝ} {d : ℕ} (hd : 0 < d) (hσ : 0 < σ) (hL₁ : 0 < L₁) (hη : 0 < η)
    (hμ_eta : σ ^ 2 / (2 * σ * √(d : ℝ)) ^ 2 < μ * η - 1)
    (ht₀_1 : let C_M := (2 * σ * √(d : ℝ)) ^ 2
      let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
      let C₀ := 2 * L₁ * σ ^ 2
      μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) - 1 ≤ t₀) (k : ℕ) :
    let C_M := (2 * σ * √(d : ℝ)) ^ 2
    let B₀ := (2 * η ^ 2 * L₁ * C_M)⁻¹
    let C₀ := 2 * L₁ * σ ^ 2
    let ηk := spgStepSize η t₀ k
    let ak := (((k : ℝ) + 1 + t₀ + 1) / ((k : ℝ) + 1 + t₀)) * (1 - μ * ηk + μ * ηk ^ 2 * L₁)
    let bk := η / √((k : ℝ) + 1 + t₀)
    let ck := η ^ 2 * L₁ / ((k : ℝ) + 1 + t₀ + 1)
    0 < μ ∧ -1 < t₀ ∧
      0 < (μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2) ∧
      ak + B₀ * C₀ * bk ^ 2 < 1 ∧
      2 * ck * C_M / (1 - (ak + B₀ * C₀ * bk ^ 2)) ≤
        (2 * η ^ 2 * L₁ * C_M) / ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2)) := by
  intro C_M B₀ C₀ ηk ak bk ck
  dsimp only at ht₀_1
  have hCM_pos : 0 < C_M := by
    have : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    dsimp only [C_M]; positivity
  have hμ_pos : 0 < μ :=
    pos_of_mul_pos_left (zero_lt_one.trans (by linarith [div_pos (sq_pos_of_pos hσ) hCM_pos])) hη.le
  have hBC : B₀ * C₀ * η ^ 2 = σ ^ 2 / C_M := by
    dsimp only [B₀, C₀]; field_simp [hη.ne', hL₁.ne', hCM_pos.ne']
  have hE_pos : 0 < (μ * η - 1) - B₀ * C₀ * η ^ 2 := by rw [hBC]; linarith
  have ht₀_gt : -1 < t₀ := by
    have : 0 < μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) := by positivity
    linarith
  have hk0 : 0 < (k : ℝ) + 1 + t₀ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1 : 0 < (k : ℝ) + 1 + t₀ + 1 := by linarith
  have ht2 : 0 < t₀ + 2 := by linarith
  have hEt2 : 0 < (μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2) := by
    have h1 : μ * η ^ 2 * L₁ / ((μ * η - 1) - B₀ * C₀ * η ^ 2) < t₀ + 2 := by
      dsimp only [B₀, C₀, C_M] at ht₀_1 ⊢; linarith
    linarith [(div_lt_iff₀' ht2).mpr ((div_lt_iff₀ hE_pos).mp h1)]
  have hEk : (μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / (t₀ + 2) ≤
      (μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / ((k : ℝ) + 1 + t₀ + 1) := by
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ μ * η ^ 2 * L₁) ht2
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : t₀ + 2 ≤ (k : ℝ) + 1 + t₀ + 1)]
  have hbk : bk ^ 2 = η ^ 2 / ((k : ℝ) + 1 + t₀) := by
    dsimp only [bk]; rw [div_pow, Real.sq_sqrt hk0.le]
  have hid : 1 - (ak + B₀ * C₀ * bk ^ 2) =
      ((k : ℝ) + 1 + t₀)⁻¹ *
        ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / ((k : ℝ) + 1 + t₀ + 1)) := by
    dsimp only [ak, ηk]; rw [hbk, spgStepSize_apply]; field_simp [hk0.ne', hk1.ne']; ring
  have hpos_den : 0 < 1 - (ak + B₀ * C₀ * bk ^ 2) := by
    rw [hid]; exact mul_pos (inv_pos.mpr hk0) (lt_of_lt_of_le hEt2 hEk)
  have hratio_eq : 2 * ck * C_M / (1 - (ak + B₀ * C₀ * bk ^ 2)) =
      (2 * η ^ 2 * L₁ * C_M) * (((k : ℝ) + 1 + t₀) / ((k : ℝ) + 1 + t₀ + 1)) /
        ((μ * η - 1) - B₀ * C₀ * η ^ 2 - μ * η ^ 2 * L₁ / ((k : ℝ) + 1 + t₀ + 1)) := by
    rw [hid]; dsimp only [ck]; field_simp [hk0.ne', hk1.ne']
  refine ⟨hμ_pos, ht₀_gt, hEt2, by linarith, ?_⟩
  rw [hratio_eq]
  exact div_le_div₀ (by positivity)
    ((mul_le_mul_of_nonneg_left ((div_le_one hk1).mpr (by linarith)) (by positivity)).trans_eq
      (mul_one _)) hEt2 hEk

/-- Pathwise one-step suboptimality recursion `eq. (recursion:start)`. -/
theorem spg_one_step_subopt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V0 V1 VStar ηk L₁ μ : ℝ} {g Z : E} (hηk : 0 ≤ ηk) (hL₁ : 0 ≤ L₁) (hLηk : L₁ * ηk ≤ 1)
    (hpl : μ * (V0 - VStar) ≤ ‖g‖ ^ 2)
    (hsm : V1 - V0 - ⟪g, ηk • (Z - g)⟫_ℝ ≤ (L₁ / 2) * ‖ηk • (Z - g)‖ ^ 2) :
    V1 - VStar ≤ (1 - μ * ηk + μ * ηk ^ 2 * L₁) * (V0 - VStar) +
      ηk * ⟪g, Z⟫_ℝ + ηk ^ 2 * L₁ * ‖Z‖ ^ 2 := by
  have hinner : ⟪g, ηk • (Z - g)⟫_ℝ = -ηk * ‖g‖ ^ 2 + ηk * ⟪g, Z⟫_ℝ := by
    rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hnorm_sq : ‖ηk • (Z - g)‖ ^ 2 ≤ 2 * ηk ^ 2 * ‖Z‖ ^ 2 + 2 * ηk ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : ‖Z - g‖ ^ 2 ≤ (‖Z‖ + ‖g‖) ^ 2 := by
      have := norm_sub_le Z g
      gcongr
    have h2 : (‖Z‖ + ‖g‖) ^ 2 ≤ 2 * ‖Z‖ ^ 2 + 2 * ‖g‖ ^ 2 := by nlinarith [sq_nonneg (‖Z‖ - ‖g‖)]
    nlinarith [sq_nonneg ηk]
  have hsm' : V1 - V0 - (-ηk * ‖g‖ ^ 2 + ηk * ⟪g, Z⟫_ℝ) ≤
      L₁ * ηk ^ 2 * ‖Z‖ ^ 2 + L₁ * ηk ^ 2 * ‖g‖ ^ 2 := by
    linarith [hinner, mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ L₁ / 2)]
  have hpl_mul : (L₁ * ηk ^ 2 - ηk) * ‖g‖ ^ 2 ≤ (L₁ * ηk ^ 2 - ηk) * (μ * (V0 - VStar)) :=
    mul_le_mul_of_nonpos_left hpl (by nlinarith)
  linarith

/-- Conditional exponential-moment step `eqs. (equ:phi:rec)` and `(equ:phi:rec:2)` via Hölder's
inequality and `condNormSqMGF_le_exp_of_isSubGaussianNoise`. -/
theorem exp_subopt_cond_step_le
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [IsMarkovKernel κ]
    {σ L₁ : ℝ} (hSG : IsSubGaussianNoise κ σ) (hL₁ : 0 < L₁)
    {θ g : EuclideanSpace ℝ ι} {gap Y ν ak η bk ck ν' B₀ C₀ C_M : ℝ}
    (_hgap : 0 ≤ gap) (hY : 0 ≤ Y) (hν₀ : 0 ≤ ν) (hν_B0 : ν ≤ B₀)
    (hB₀ : B₀ = (2 * η ^ 2 * L₁ * C_M)⁻¹) (hCM : C_M = (2 * σ * √(Fintype.card ι : ℝ)) ^ 2)
    (hC₀ : C₀ = 2 * L₁ * σ ^ 2) (hη : 0 < η) (_hbk : 0 < bk) (hbkY : Y * bk ^ 2 = η ^ 2 * gap)
    (hck_le : ck ≤ η ^ 2 * L₁) (hck₀ : 0 ≤ ck)
    (hgsq : ‖g‖ ^ 2 ≤ 2 * L₁ * gap) (hν' : ν' = ν * (ak + B₀ * C₀ * bk ^ 2)) :
    ENNReal.ofReal (Real.exp (ν * ak * Y)) *
      ∫⁻ z, ENNReal.ofReal (Real.exp (ν * η * ⟪g, z⟫_ℝ)) *
        ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2)) ∂(κ θ) ≤
      ENNReal.ofReal (Real.exp (2 * ck * ν * C_M)) * ENNReal.ofReal (Real.exp (ν' * Y)) := by
  have hσ := hSG.pos_sigma
  have hCM_pos : 0 < C_M := by
    have : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hCM]; positivity
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (κ θ) Real.HolderConjugate.two_two
    (f := fun z ↦ ENNReal.ofReal (Real.exp (ν * η * ⟪g, z⟫_ℝ)))
    (g := fun z ↦ ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2)))
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_const.inner continuous_id).measurable))).aemeasurable
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_norm.pow 2).measurable))).aemeasurable
  have hf1 : (∫⁻ z, ENNReal.ofReal (Real.exp (ν * η * ⟪g, z⟫_ℝ)) ^ (2 : ℝ) ∂(κ θ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (ν * (B₀ * C₀ * bk ^ 2) * Y)) := by
    rw [show (fun z ↦ ENNReal.ofReal (Real.exp (ν * η * ⟪g, z⟫_ℝ)) ^ (2 : ℝ)) =
        fun z ↦ ENNReal.ofReal (Real.exp ⟪(2 * ν * η) • g, z⟫_ℝ) from funext fun z ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le zero_le_two, ← Real.exp_mul,
        real_inner_smul_left]; congr 2; ring,
      ← ofReal_integral_eq_lintegral_ofReal (hSG.integrable_exp_inner ((2 * ν * η) • g) θ)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    have hnorm_smul : ‖(2 * ν * η) • g‖ ^ 2 = 4 * ν ^ 2 * η ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    have hexp_sg : (1 / 2 : ℝ) * σ ^ 2 * ‖(2 * ν * η) • g‖ ^ 2 ≤
        2 * (ν ^ 2 * C₀ * bk ^ 2 * Y) := by
      rw [hnorm_smul]
      calc (1 / 2 : ℝ) * σ ^ 2 * (4 * ν ^ 2 * η ^ 2 * ‖g‖ ^ 2)
        _ = (2 * σ ^ 2 * ν ^ 2 * η ^ 2) * ‖g‖ ^ 2 := by ring
        _ ≤ (2 * σ ^ 2 * ν ^ 2 * η ^ 2) * (2 * L₁ * gap) :=
            mul_le_mul_of_nonneg_left hgsq (by positivity)
        _ = 4 * ν ^ 2 * L₁ * σ ^ 2 * (η ^ 2 * gap) := by ring
        _ = 4 * ν ^ 2 * L₁ * σ ^ 2 * (Y * bk ^ 2) := by rw [hbkY]
        _ = 2 * (ν ^ 2 * C₀ * bk ^ 2 * Y) := by rw [hC₀]; ring
    have hnu_sq_le : ν ^ 2 * C₀ * bk ^ 2 * Y ≤ ν * (B₀ * C₀ * bk ^ 2) * Y := by
      have hC₀_nn : 0 ≤ C₀ := by rw [hC₀]; positivity
      calc ν ^ 2 * C₀ * bk ^ 2 * Y = ν * (ν * (C₀ * bk ^ 2 * Y)) := by ring
        _ ≤ B₀ * (ν * (C₀ * bk ^ 2 * Y)) := mul_le_mul_of_nonneg_right hν_B0 (by positivity)
        _ = ν * (B₀ * C₀ * bk ^ 2) * Y := by ring
    have hint_nn : 0 ≤ ∫ z, Real.exp ⟪(2 * ν * η) • g, z⟫_ℝ ∂(κ θ) :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    rw [ENNReal.ofReal_rpow_of_nonneg hint_nn (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow hint_nn
      ((hSG.integral_exp_inner_le ((2 * ν * η) • g) θ).trans (Real.exp_le_exp.mpr hexp_sg))
      (by norm_num)).trans ?_)
    rw [← Real.exp_mul, show 2 * (ν ^ 2 * C₀ * bk ^ 2 * Y) * (1 / 2 : ℝ) =
      ν ^ 2 * C₀ * bk ^ 2 * Y by ring]
    exact Real.exp_le_exp.mpr hnu_sq_le
  have hf2 : (∫⁻ z, ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2)) ^ (2 : ℝ) ∂(κ θ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (2 * ck * ν * C_M)) := by
    rw [show (fun z ↦ ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2)) ^ (2 : ℝ)) =
        fun z ↦ ENNReal.ofReal (Real.exp ((2 * ck * ν) * ‖z‖ ^ 2)) from funext fun z ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le zero_le_two, ← Real.exp_mul]
      congr 2; ring]
    have h2ckν_le : 2 * ck * ν ≤ ((2 * σ * √(Fintype.card ι : ℝ)) ^ 2)⁻¹ := by
      rw [← hCM]
      calc 2 * ck * ν ≤ 2 * (η ^ 2 * L₁) * B₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hck_le zero_le_two) hν_B0 hν₀ (by positivity)
        _ = C_M⁻¹ := by rw [hB₀]; field_simp [hη.ne', hL₁.ne', hCM_pos.ne']
    obtain ⟨hint2, hmgf2⟩ :=
      condNormSqMGF_le_exp_of_isSubGaussianNoise hSG θ (by positivity) h2ckν_le
    rw [condNormSqMGF_def, ← hCM] at hmgf2
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      hmgf2 (by norm_num)).trans_eq (by rw [← Real.exp_mul])).trans
      (Real.exp_le_exp.mpr
        (by linarith [mul_nonneg (show 0 ≤ 2 * ck * ν by positivity) hCM_pos.le]))
  calc ENNReal.ofReal (Real.exp (ν * ak * Y)) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (ν * η * ⟪g, z⟫_ℝ)) *
          ENNReal.ofReal (Real.exp (ν * ck * ‖z‖ ^ 2)) ∂(κ θ)
    _ ≤ ENNReal.ofReal (Real.exp (ν * ak * Y)) *
          (ENNReal.ofReal (Real.exp (ν * (B₀ * C₀ * bk ^ 2) * Y)) *
            ENNReal.ofReal (Real.exp (2 * ck * ν * C_M))) :=
        mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul hf1 hf2 bot_le bot_le)) bot_le
    _ = ENNReal.ofReal (Real.exp (2 * ck * ν * C_M)) * ENNReal.ofReal (Real.exp (ν' * Y)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; rw [hν']; ring

end SuboptMGFSteps

end Papers.arxiv_2311_07411

end
end
