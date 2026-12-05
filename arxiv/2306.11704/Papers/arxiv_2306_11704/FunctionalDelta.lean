module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos García-Meixide, Marcos Matabuena,
   "Causal survival embeddings: non-parametric counterfactual inference under censoring",
   arXiv:2306.11704, https://arxiv.org/abs/2306.11704, DOI:
   https://doi.org/10.1177/09622802241311455. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11704.HadamardDiff
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Topology.Sequences

/-!
# Hadamard Chain Rule, Reciprocal `B ↦ 1/B`, Composite `ν(A, B)`, and `BVFeatRKHS` Witness

Formalization of Section 5.1 / 5.3 (`Chapter1.tex` lines 699--703) of *Causal survival embeddings:
non-parametric counterfactual inference under censoring* (`arXiv:2306.11704v1`) under standard Lean
axioms:

- Almost-sure domination combinators (`isBigOInProbability_of_ae_le`,
  `isLittleOInProbability_of_ae_le`).
- General Hadamard chain rule (`hasHadamardDerivAt_comp`) on normed spaces.
- Fréchet and Hadamard differentiability of `B ↦ 1/B` on `{B ∈ ℓ^∞(𝒳) : inf |B| > 0}`
  (`hasHadamardDerivAt_ellInftyRecip`) and on `BoundedVariationFun ℝ ℝ`
  (`hasHadamardDerivAt_bvRecip`).
- Composite Hadamard differentiability of `ν(A, B) = ∫_{[a, b]} k(·, x) B(x)⁻¹ dA(x)`
  (`hasHadamardDerivAt_nuStieltjesOp`) and concrete `BVFeatRKHS` witness
  (`repairedLemma6_witness`).
-/

namespace Papers.arxiv_2306_11704

public section

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

/-! ### Stochastic Domination Helpers -/

section StochasticHelpers

/-- Almost-sure domination transfers `IsBigOInProbability`. -/
theorem isBigOInProbability_of_ae_le {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    {X Y : ∀ k, Ω k → ℝ} {r : ι → ℝ} (hY : IsBigOInProbability P Y r)
    (hle : ∀ k, ∀ᵐ ω ∂(P k), |X k ω| ≤ |Y k ω|) :
    IsBigOInProbability P X r := by
  rw [isBigOInProbability_def] at hY ⊢
  intro ε hε
  obtain ⟨M, hM, htail⟩ := hY ε hε
  refine ⟨M, hM, fun k ↦ ?_⟩
  let E_bad : Set (Ω k) := {ω | ¬ |X k ω| ≤ |Y k ω|}
  have hnull : (P k).real E_bad = 0 := by
    rw [measureReal_def, ae_iff.mp (hle k), ENNReal.toReal_zero]
  have hsub : {ω | M * |r k| < |X k ω|} ⊆ {ω | M * |r k| < |Y k ω|} ∪ E_bad := fun ω hω ↦ by
    by_cases h : |X k ω| ≤ |Y k ω|
    · exact Or.inl (lt_of_lt_of_le hω h)
    · exact Or.inr h
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by rw [hnull, add_zero]; exact htail k))

/-- Eventual almost-sure domination transfers `IsLittleOInProbability`. -/
theorem isLittleOInProbability_of_ae_le {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)]
    {X Y : ∀ k, Ω k → ℝ} {r : ℕ → ℝ} (hY : IsLittleOInProbability P Y r)
    (hle : ∀ᶠ k in atTop, ∀ᵐ ω ∂(P k), |X k ω| ≤ |Y k ω|) :
    IsLittleOInProbability P X r := by
  rw [isLittleOInProbability_iff] at hY ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with k hk
  let E_bad : Set (Ω k) := {ω | ¬ |X k ω| ≤ |Y k ω|}
  have hnull : (P k).real E_bad = 0 := by
    rw [measureReal_def, ae_iff.mp hk, ENNReal.toReal_zero]
  have hsub : {ω | ε * |r k| < |X k ω|} ⊆ {ω | ε * |r k| < |Y k ω|} ∪ E_bad := fun ω hω ↦ by
    by_cases h : |X k ω| ≤ |Y k ω|
    · exact Or.inl (lt_of_lt_of_le hω h)
    · exact Or.inr h
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by rw [hnull, add_zero]))

end StochasticHelpers

/-! ### Hadamard Chain Rule, Reciprocal `B ↦ 1/B`, `ν(A, B)`, and `BVFeatRKHS` Witness -/

section HadamardChainAndReciprocal

/-- **Hadamard Chain Rule (`Chapter1.tex` L703)**: composition of Hadamard-differentiable maps
on normed spaces is Hadamard differentiable with derivative `Tg.comp Tf`. -/
theorem hasHadamardDerivAt_comp {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : E₁ → E₂} {Tf : E₁ →L[ℝ] E₂} {x : E₁}
    {g : E₂ → E₃} {Tg : E₂ →L[ℝ] E₃}
    (hf : VariationalAnalysis.HasHadamardDerivAt f Tf x)
    (hg : VariationalAnalysis.HasHadamardDerivAt g Tg (f x)) :
    VariationalAnalysis.HasHadamardDerivAt (g ∘ f) (Tg.comp Tf) x := by
  rw [VariationalAnalysis.hasHadamardDerivAt_iff]
  intro C hC ε hε
  rcases C.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, zero_lt_one, fun _ _ _ hv ↦ hv.elim⟩
  · by_contra! hbad
    have hseq : ∀ k : ℕ, ∃ t_k : ℝ, t_k ∈ Set.Ioo 0 ((k + 1 : ℝ)⁻¹) ∧
        ∃ v_k : E₁, v_k ∈ C ∧
          ε ≤ ‖t_k⁻¹ • (g (f (x + t_k • v_k)) - g (f x)) - (Tg.comp Tf) v_k‖ :=
      fun k ↦ hbad ((k + 1 : ℝ)⁻¹) (by positivity)
    choose t ht v hv hge using hseq
    obtain ⟨v₀, _, φ, hφ_mono, hv_lim⟩ :=
      hC.isSeqCompact.subseq_of_frequently_in (Frequently.of_forall hv)
    let s : ℕ → ℝ := fun k ↦ t (φ k)
    let u : ℕ → E₁ := fun k ↦ v (φ k)
    have hs_pos : ∀ k, 0 < s k := fun k ↦ (ht (φ k)).1
    have hs_lim : Tendsto s atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hs_pos k).le) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hle_φ : (k : ℝ) ≤ φ k := Nat.cast_le.mpr (hφ_mono.id_le k)
      rw [one_div]
      exact (ht (φ k)).2.le.trans (inv_anti₀ (by positivity) (by linarith))
    let w : ℕ → E₂ := fun k ↦ (s k)⁻¹ • (f (x + s k • u k) - f x)
    have hw_eq : ∀ k, f x + s k • w k = f (x + s k • u k) := fun k ↦ by
      simp [w, smul_inv_smul₀ (hs_pos k).ne']
    have hw_diff : Tendsto (fun k ↦ w k - Tf (u k)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δ_f, hδ_f, hf_spec⟩ := hf C hC η hη
      filter_upwards [(tendsto_order.mp hs_lim).2 δ_f hδ_f] with k hsk
      rw [dist_zero_right]
      exact hf_spec (s k) ⟨hs_pos k, hsk⟩ (u k) (hv (φ k))
    have hTfu_lim : Tendsto (fun k ↦ Tf (u k)) atTop (𝓝 (Tf v₀)) :=
      (Tf.continuous.tendsto v₀).comp hv_lim
    have hw_lim : Tendsto w atTop (𝓝 (Tf v₀)) := by
      have hsum := hw_diff.add hTfu_lim
      rw [zero_add] at hsum
      exact hsum.congr fun k ↦ sub_add_cancel (w k) (Tf (u k))
    let K : Set E₂ := insert (Tf v₀) (Set.range w)
    obtain ⟨δ_g, hδ_g, hg_spec⟩ := hg K hw_lim.isCompact_insert_range (ε / 2) (half_pos hε)
    have hTg_diff : Tendsto (fun k ↦ Tg (w k) - Tg (Tf (u k))) atTop (𝓝 0) := by
      have hcomp := (Tg.continuous.tendsto 0).comp hw_diff
      rw [map_zero] at hcomp
      exact hcomp.congr fun k ↦ Tg.map_sub (w k) (Tf (u k))
    obtain ⟨k, hsk_lt, hTg_lt⟩ := (((tendsto_order.mp hs_lim).2 δ_g hδ_g).and
      (Metric.tendsto_nhds.mp hTg_diff (ε / 2) (half_pos hε))).exists
    rw [dist_zero_right] at hTg_lt
    have hg_lt := hg_spec (s k) ⟨hs_pos k, hsk_lt⟩ (w k) (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    rw [hw_eq k] at hg_lt
    have htri : ‖(s k)⁻¹ • (g (f (x + s k • u k)) - g (f x)) - (Tg.comp Tf) (u k)‖ < ε := by
      rw [ContinuousLinearMap.comp_apply,
        show (s k)⁻¹ • (g (f (x + s k • u k)) - g (f x)) - Tg (Tf (u k)) =
          ((s k)⁻¹ • (g (f (x + s k • u k)) - g (f x)) - Tg (w k)) +
            (Tg (w k) - Tg (Tf (u k))) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact htri.not_ge (hge (φ k))

/-- Pointwise reciprocal operator `B ↦ 1/B` on `ℓ^∞(𝒳)` (`lp (fun _ : 𝒳 ↦ ℝ) ⊤`), set to `0`
outside the domain `{B ∈ ℓ^∞(𝒳) : ∃ c > 0, ∀ x, c ≤ |B x|}`. -/
noncomputable def ellInftyRecip {𝒳 : Type*} (B : lp (fun _ : 𝒳 ↦ ℝ) ⊤) :
    lp (fun _ : 𝒳 ↦ ℝ) ⊤ := by
  classical
  exact if h : ∃ c : ℝ, 0 < c ∧ ∀ x : 𝒳, c ≤ |B x| then
    ⟨fun x ↦ (B x)⁻¹, by
      obtain ⟨c, hc0, hc⟩ := h
      exact memℓp_infty (f := fun x : 𝒳 ↦ (B x)⁻¹) ⟨c⁻¹, by
        rintro _ ⟨x, rfl⟩
        change |(B x)⁻¹| ≤ c⁻¹
        rw [abs_inv]
        exact inv_anti₀ hc0 (hc x)⟩⟩
  else 0

/-- Candidate Fréchet / Hadamard derivative `v ↦ -v / B²` of `ellInftyRecip` at `B`. -/
noncomputable def ellInftyRecipDeriv {𝒳 : Type*} (B : lp (fun _ : 𝒳 ↦ ℝ) ⊤)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ x : 𝒳, c ≤ |B x|) :
    lp (fun _ : 𝒳 ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : 𝒳 ↦ ℝ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (⟨fun x ↦ -(v x / (B x) ^ 2),
        memℓp_infty (f := fun x : 𝒳 ↦ -(v x / (B x) ^ 2)) ⟨‖v‖ / c ^ 2, by
          rintro _ ⟨x, rfl⟩
          have hBx : c ^ 2 ≤ (B x) ^ 2 := by
            rw [← sq_abs (B x)]; exact pow_le_pow_left₀ hc0.le (hc x) 2
          have hvx : |v x| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero v x
          change |-(v x / (B x) ^ 2)| ≤ ‖v‖ / c ^ 2
          rw [abs_neg, abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hc0) hBx)]
          exact div_le_div₀ (norm_nonneg v) hvx (sq_pos_of_pos hc0) hBx⟩⟩ : lp (fun _ : 𝒳 ↦ ℝ) ⊤)
      map_add' := fun u v ↦ by
        ext x
        change -((u x + v x) / (B x) ^ 2) = -(u x / (B x) ^ 2) + -(v x / (B x) ^ 2)
        ring
      map_smul' := fun r v ↦ by
        ext x
        change -((r * v x) / (B x) ^ 2) = r * -(v x / (B x) ^ 2)
        ring }
    (c ^ 2)⁻¹ fun v ↦ by
      refine lp.norm_le_of_forall_le (mul_nonneg (inv_nonneg.mpr (sq_nonneg c)) (norm_nonneg v))
        fun x ↦ ?_
      have hBx : c ^ 2 ≤ (B x) ^ 2 := by
        rw [← sq_abs (B x)]; exact pow_le_pow_left₀ hc0.le (hc x) 2
      have hvx : |v x| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero v x
      change |-(v x / (B x) ^ 2)| ≤ (c ^ 2)⁻¹ * ‖v‖
      rw [abs_neg, abs_div, abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hc0) hBx),
        inv_mul_eq_div]
      exact div_le_div₀ (norm_nonneg v) hvx (sq_pos_of_pos hc0) hBx

/-- **Reciprocal Hadamard Differentiability on `ℓ^∞(𝒳)` (`Chapter1.tex` L703)**:
`B ↦ 1/B` is Fréchet and Hadamard differentiable at every `B ∈ ℓ^∞(𝒳)` bounded away from `0`. -/
theorem hasHadamardDerivAt_ellInftyRecip {𝒳 : Type*} (B : lp (fun _ : 𝒳 ↦ ℝ) ⊤)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ x : 𝒳, c ≤ |B x|) :
    HasFDerivAt ellInftyRecip (ellInftyRecipDeriv B hc0 hc) B ∧
      VariationalAnalysis.HasHadamardDerivAt ellInftyRecip (ellInftyRecipDeriv B hc0 hc) B := by
  have hfderiv : HasFDerivAt ellInftyRecip (ellInftyRecipDeriv B hc0 hc) B := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let K : ℝ := 2 / c ^ 3
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := min (c / 2) (ε / K)
    have hδ_pos : 0 < δ := lt_min (half_pos hc0) (div_pos hε hK_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : lp (fun _ : 𝒳 ↦ ℝ) ⊤) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh_c : ‖h‖ < c / 2 := hh.trans_le (min_le_left _ _)
    have hh_ε : ‖h‖ ≤ ε / K := hh.le.trans (min_le_right _ _)
    have hBh_lb : ∀ x : 𝒳, c / 2 ≤ |(B + h) x| := fun x ↦ by
      have hx : |h x| ≤ ‖h‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero h x
      have htri := abs_sub_le (B x) (B x + h x) 0
      simp only [sub_zero, sub_add_cancel_left, abs_neg] at htri
      have hsum : |(B + h) x| = |B x + h x| := rfl
      linarith [hc x]
    have hexB : ∃ c' : ℝ, 0 < c' ∧ ∀ x : 𝒳, c' ≤ |B x| := ⟨c, hc0, hc⟩
    have hexBh : ∃ c' : ℝ, 0 < c' ∧ ∀ x : 𝒳, c' ≤ |(B + h) x| := ⟨c / 2, half_pos hc0, hBh_lb⟩
    refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
    have hval : (ellInftyRecip (B + h) - ellInftyRecip B - ellInftyRecipDeriv B hc0 hc h) x =
        (h x) ^ 2 / ((B x + h x) * (B x) ^ 2) := by
      have hB_ne : B x ≠ 0 := fun hz ↦ by linarith [hc x, abs_eq_zero.mpr hz]
      have hBh_ne : B x + h x ≠ 0 := fun hz ↦ by
        have : |(B + h) x| = 0 := abs_eq_zero.mpr hz
        linarith [hBh_lb x]
      have hrec_Bh : ellInftyRecip (B + h) x = (B x + h x)⁻¹ := by
        rw [ellInftyRecip, dite_eq_left hexBh]; rfl
      have hrec_B : ellInftyRecip B x = (B x)⁻¹ := by
        rw [ellInftyRecip, dite_eq_left hexB]
      have hder : ellInftyRecipDeriv B hc0 hc h x = -(h x / (B x) ^ 2) := rfl
      change ellInftyRecip (B + h) x - ellInftyRecip B x - ellInftyRecipDeriv B hc0 hc h x = _
      rw [hrec_Bh, hrec_B, hder]
      field_simp [hB_ne, hBh_ne]
      ring
    have hx_le : |h x| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero h x
    have hden_ge : c ^ 3 / 2 ≤ |B x + h x| * (B x) ^ 2 := by
      have h1 : c / 2 ≤ |B x + h x| := hBh_lb x
      have h2 : c ^ 2 ≤ (B x) ^ 2 := by
        rw [← sq_abs (B x)]; exact pow_le_pow_left₀ hc0.le (hc x) 2
      nlinarith [mul_le_mul h1 h2 (sq_nonneg c) (abs_nonneg _)]
    rw [Real.norm_eq_abs, hval, abs_div, abs_pow, abs_mul, abs_pow]
    calc |h x| ^ 2 / (|B x + h x| * |B x| ^ 2)
        ≤ ‖h‖ ^ 2 / (c ^ 3 / 2) := by
          rw [sq_abs (B x)]
          exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hx_le 2)
            (by positivity) hden_ge
      _ = K * ‖h‖ * ‖h‖ := by dsimp [K]; field_simp [hc0.ne']
      _ ≤ ε * ‖h‖ := by
          have hK_mul : K * ‖h‖ ≤ ε := (le_div_iff₀' hK_pos).mp hh_ε
          exact mul_le_mul_of_nonneg_right hK_mul (norm_nonneg h)
  exact ⟨hfderiv, VariationalAnalysis.hasHadamardDerivAt_of_hasFDerivAt hfderiv⟩

/-- Pointwise unit constructor on `BoundedVariationFun ℝ ℝ` from `∀ x, c ≤ |B x|` (`0 < c`). -/
noncomputable def bvUnitOfAbsGe (B : BoundedVariationFun ℝ ℝ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x : ℝ, c ≤ |B x|) : (BoundedVariationFun ℝ ℝ)ˣ :=
  B.unitOfPointwise
    (fun x ↦ Units.mk0 (B x) fun hz ↦ by linarith [hc x, abs_eq_zero.mpr hz])
    (M := c⁻¹) (fun _ ↦ rfl) fun x ↦ by
      change |(B x)⁻¹| ≤ c⁻¹
      rw [abs_inv]
      exact inv_anti₀ hc0 (hc x)

/-- Continuous linear derivative `h ↦ -(U⁻¹ * h * U⁻¹)` of `Ring.inverse` on
`BoundedVariationFun ℝ ℝ` at `B`. -/
noncomputable def bvRecipDeriv (B : BoundedVariationFun ℝ ℝ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x : ℝ, c ≤ |B x|) :
    BoundedVariationFun ℝ ℝ →L[ℝ] BoundedVariationFun ℝ ℝ :=
  let U_inv : BoundedVariationFun ℝ ℝ := ↑(bvUnitOfAbsGe B hc0 hc)⁻¹
  LinearMap.mkContinuous
    { toFun := fun h ↦ -(U_inv * h * U_inv)
      map_add' := fun h₁ h₂ ↦ by ring
      map_smul' := fun r h ↦ by simp [Algebra.smul_def]; ring }
    (‖U_inv‖ ^ 2) fun h ↦ by
      change ‖-(U_inv * h * U_inv)‖ ≤ ‖U_inv‖ ^ 2 * ‖h‖
      rw [norm_neg]
      calc ‖U_inv * h * U_inv‖
          ≤ ‖U_inv * h‖ * ‖U_inv‖ := BoundedVariationFun.norm_mul_le _ _
        _ ≤ (‖U_inv‖ * ‖h‖) * ‖U_inv‖ := by
            gcongr; exact BoundedVariationFun.norm_mul_le _ _
        _ = ‖U_inv‖ ^ 2 * ‖h‖ := by ring

/-- **Reciprocal Fréchet and Hadamard Differentiability on `BoundedVariationFun ℝ ℝ`**:
`Ring.inverse` is Fréchet and Hadamard differentiable at every `B` bounded away from `0`. -/
theorem hasHadamardDerivAt_bvRecip (B : BoundedVariationFun ℝ ℝ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ x : ℝ, c ≤ |B x|) :
    HasFDerivAt (Ring.inverse : BoundedVariationFun ℝ ℝ → BoundedVariationFun ℝ ℝ)
        (bvRecipDeriv B hc0 hc) B ∧
      VariationalAnalysis.HasHadamardDerivAt
        (Ring.inverse : BoundedVariationFun ℝ ℝ → BoundedVariationFun ℝ ℝ)
        (bvRecipDeriv B hc0 hc) B := by
  let U := bvUnitOfAbsGe B hc0 hc
  let U_inv : BoundedVariationFun ℝ ℝ := ↑U⁻¹
  have hfderiv : HasFDerivAt (Ring.inverse : BoundedVariationFun ℝ ℝ → BoundedVariationFun ℝ ℝ)
      (bvRecipDeriv B hc0 hc) B := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hBvar_nn : 0 ≤ B.variation := B.variation_nonneg
    let M_u : ℝ := (2 / c) + (2 / c) ^ 2 * (B.variation + c / 2)
    let K : ℝ := M_u * ‖U_inv‖ ^ 2 + 1
    have hK_pos : 0 < K := by positivity
    let δ : ℝ := min (c / 2) (ε / K)
    have hδ_pos : 0 < δ := lt_min (half_pos hc0) (div_pos hε hK_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : BoundedVariationFun ℝ ℝ) hδ_pos] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh_c : ‖h‖ < c / 2 := hh.trans_le (min_le_left _ _)
    have hh_ε : ‖h‖ ≤ ε / K := hh.le.trans (min_le_right _ _)
    have hBh_lb : ∀ x : ℝ, c / 2 ≤ |(B + h) x| := fun x ↦ by
      have hx : |h x| ≤ ‖h‖ := (h.norm_apply_le_supNorm x).trans h.supNorm_le_norm
      have htri := abs_sub_le (B x) (B x + h x) 0
      simp only [sub_zero, sub_add_cancel_left, abs_neg] at htri
      have hsum : |(B + h) x| = |B x + h x| := rfl
      linarith [hc x]
    let Uh := bvUnitOfAbsGe (B + h) (half_pos hc0) hBh_lb
    let Uh_inv : BoundedVariationFun ℝ ℝ := ↑Uh⁻¹
    have hUh_norm : ‖Uh_inv‖ ≤ M_u := by
      have h1 : ‖Uh_inv‖ ≤ (c / 2)⁻¹ + (c / 2)⁻¹ ^ 2 * (B + h).variation :=
        (B + h).norm_inv_unitOfPointwise_le
          (fun x ↦ Units.mk0 ((B + h) x) fun hz ↦ by linarith [hBh_lb x, abs_eq_zero.mpr hz])
          (M := (c / 2)⁻¹) (by positivity) (fun _ ↦ rfl) fun x ↦ by
            change |((B + h) x)⁻¹| ≤ (c / 2)⁻¹
            rw [abs_inv]; exact inv_anti₀ (half_pos hc0) (hBh_lb x)
      have hvar : (B + h).variation ≤ B.variation + c / 2 := by
        have hv1 : (B + h).variation ≤ B.variation + h.variation := by
          have he := eVariationOn.add_le (f := B) (g := h) (s := Set.univ)
          have htr := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨B.boundedVariationOn, h.boundedVariationOn⟩) he
          rwa [ENNReal.toReal_add B.boundedVariationOn h.boundedVariationOn] at htr
        linarith [h.variation_le_norm]
      have hinv_eq : ((c / 2)⁻¹ : ℝ) = 2 / c := by field_simp [hc0.ne']
      rw [hinv_eq] at h1
      exact h1.trans (by dsimp [M_u]; gcongr)
    have hU_val : (U : BoundedVariationFun ℝ ℝ) = B := rfl
    have hUh_val : (Uh : BoundedVariationFun ℝ ℝ) = B + h := rfl
    have halg : Ring.inverse (B + h) - Ring.inverse B - bvRecipDeriv B hc0 hc h =
        Uh_inv * h * U_inv * h * U_inv := by
      have hri_B : Ring.inverse B = U_inv := by rw [← hU_val, Ring.inverse_unit]
      have hri_Bh : Ring.inverse (B + h) = Uh_inv := by rw [← hUh_val, Ring.inverse_unit]
      have hder : bvRecipDeriv B hc0 hc h = -(U_inv * h * U_inv) := rfl
      rw [hri_Bh, hri_B, hder]
      have hu2 : B * U_inv = 1 := U.val_inv
      have huh : Uh_inv * (B + h) = 1 := Uh.inv_val
      have hdiff1 : Uh_inv - U_inv = -(Uh_inv * h * U_inv) := by
        calc Uh_inv - U_inv
            = Uh_inv * (B * U_inv) - (Uh_inv * (B + h)) * U_inv := by
              rw [hu2, huh, mul_one, one_mul]
          _ = -(Uh_inv * h * U_inv) := by ring
      have hdiff2 : U_inv - Uh_inv = Uh_inv * h * U_inv := by
        rw [← neg_sub, hdiff1, neg_neg]
      calc Uh_inv - U_inv - -(U_inv * h * U_inv)
          = (Uh_inv - U_inv) + U_inv * h * U_inv := by ring
        _ = -(Uh_inv * h * U_inv) + U_inv * h * U_inv := by rw [hdiff1]
        _ = (U_inv - Uh_inv) * h * U_inv := by ring
        _ = Uh_inv * h * U_inv * h * U_inv := by rw [hdiff2]
    rw [halg]
    have hmul_norm :
        ‖Uh_inv * h * U_inv * h * U_inv‖ ≤ ‖Uh_inv‖ * ‖U_inv‖ ^ 2 * ‖h‖ ^ 2 := by
      calc ‖Uh_inv * h * U_inv * h * U_inv‖
          ≤ ‖Uh_inv * h * U_inv * h‖ * ‖U_inv‖ := BoundedVariationFun.norm_mul_le _ _
        _ ≤ (‖Uh_inv * h * U_inv‖ * ‖h‖) * ‖U_inv‖ := by
            gcongr; exact BoundedVariationFun.norm_mul_le _ _
        _ ≤ ((‖Uh_inv * h‖ * ‖U_inv‖) * ‖h‖) * ‖U_inv‖ := by
            gcongr; exact BoundedVariationFun.norm_mul_le _ _
        _ ≤ (((‖Uh_inv‖ * ‖h‖) * ‖U_inv‖) * ‖h‖) * ‖U_inv‖ := by
            gcongr; exact BoundedVariationFun.norm_mul_le _ _
        _ = ‖Uh_inv‖ * ‖U_inv‖ ^ 2 * ‖h‖ ^ 2 := by ring
    calc ‖Uh_inv * h * U_inv * h * U_inv‖
        ≤ M_u * ‖U_inv‖ ^ 2 * ‖h‖ ^ 2 := hmul_norm.trans (by gcongr)
      _ ≤ K * ‖h‖ * ‖h‖ := by dsimp [K]; nlinarith [sq_nonneg ‖h‖]
      _ ≤ ε * ‖h‖ :=
          mul_le_mul_of_nonneg_right ((le_div_iff₀' hK_pos).mp hh_ε) (norm_nonneg h)
  exact ⟨hfderiv, VariationalAnalysis.hasHadamardDerivAt_of_hasFDerivAt hfderiv⟩

/-- Composite operator `ν(A, B) = ∫_{[a, b]} k(·, x) B(x)⁻¹ dA(x)` (`Chapter1.tex` L699--700). -/
noncomputable def nuStieltjesOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ)
    (p : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ) : H :=
  rkhsStieltjesOp H a b (Ring.inverse p.2) p.1

/-- Definitional unfolding of `nuStieltjesOp`. -/
theorem nuStieltjesOp_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ)
    (p : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ) :
    nuStieltjesOp H a b p = rkhsStieltjesOp H a b (Ring.inverse p.2) p.1 := by rfl

/-- **Hadamard Differentiability of `ν(A, B) = ∫_{[a, b]} k(·, x) B(x)⁻¹ dA(x)`** (`Chapter1.tex`
L699--703): proved by composing `(A, B) ↦ (Ring.inverse B, A)` with `rkhsStieltjesOp` via the
Hadamard chain rule `hasHadamardDerivAt_comp`. -/
theorem hasHadamardDerivAt_nuStieltjesOp (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℝ ℝ] (a b : ℝ)
    (hφ : ContinuousOn (fun x : ℝ ↦ RKHS.kerFun H x 1) (Set.Icc a b))
    (A B : BoundedVariationFun ℝ ℝ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ x : ℝ, c ≤ |B x|) :
    let T_inner : (BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ) →L[ℝ]
        (BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ) :=
      ((bvRecipDeriv B hc0 hc).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (ContinuousLinearMap.fst ℝ _ _)
    VariationalAnalysis.HasHadamardDerivAt (nuStieltjesOp H a b)
      (((isBoundedBilinearMap_rkhsStieltjesOp H a b hφ).deriv (Ring.inverse B, A)).comp T_inner)
      (A, B) := by
  intro T_inner
  let ψ1 : BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ →
      BoundedVariationFun ℝ ℝ × BoundedVariationFun ℝ ℝ :=
    fun p ↦ ((Ring.inverse ∘ ContinuousLinearMap.snd ℝ _ _) p, ContinuousLinearMap.fst ℝ _ _ p)
  have h1 : HasFDerivAt ψ1 T_inner (A, B) :=
    ((hasHadamardDerivAt_bvRecip B hc0 hc).1.comp (A, B)
      (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt).prodMk
      (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
  exact hasHadamardDerivAt_comp
    (VariationalAnalysis.hasHadamardDerivAt_of_hasFDerivAt h1)
    (hasHadamardDerivAt_rkhsStieltjesOp H a b hφ (Ring.inverse B, A))

end HadamardChainAndReciprocal

end

/-! ### Reusable 1D Feature RKHS and `BVFeatRKHS` Witness -/

@[expose] public section

open scoped InnerProductSpace

/-- Clamped unit feature `clampUnit x = max 0 (min x 1)` on `ℝ`. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min x 1)

/-- Definitional formula for `clampUnit`. -/
theorem clampUnit_def (x : ℝ) : clampUnit x = max 0 (min x 1) := rfl

/-- Continuity of `clampUnit`. -/
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Monotonicity of `clampUnit`. -/
theorem monotone_clampUnit : Monotone clampUnit := fun _ _ hxy ↦
  max_le_max le_rfl (min_le_min hxy le_rfl)

/-- Nonnegativity of `clampUnit`. -/
theorem clampUnit_nonneg (x : ℝ) : 0 ≤ clampUnit x := le_max_left 0 _

/-- Upper bound `clampUnit x ≤ 1`. -/
theorem clampUnit_le_one (x : ℝ) : clampUnit x ≤ 1 :=
  max_le zero_le_one (min_le_right x 1)

/-- Total bounded variation of `clampUnit` on `Set.univ`. -/
theorem boundedVariationOn_clampUnit : BoundedVariationOn clampUnit Set.univ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 1)) ?_
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  have hsum : ∑ i ∈ Finset.range n, edist (clampUnit (u (i + 1))) (clampUnit (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, (clampUnit (u (i + 1)) - clampUnit (u i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      sub_nonneg.mpr (monotone_clampUnit (hu (Nat.le_succ i)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (monotone_clampUnit (hu (Nat.le_succ i))))]
  rw [hsum, Finset.sum_range_sub (fun i ↦ clampUnit (u i))]
  exact ENNReal.ofReal_le_ofReal (by linarith [clampUnit_le_one (u n), clampUnit_nonneg (u 0)])

/-- Concrete 1D RKHS on `ℝ` spanned by `clampUnit`, providing a non-vacuous bounded-variation
kernel witness for Repaired Lemma 6 (`hadamard_tangential_rkhsStieltjesInt` and
`hasHadamardDerivAt_nuStieltjesOp`). -/
structure BVFeatRKHS where
  /-- Scalar coordinate along `clampUnit`. -/
  val : ℝ

/-- Coordinate equivalence between `BVFeatRKHS` and `ℝ`. -/
noncomputable def bvFeatEquiv : BVFeatRKHS ≃ ℝ where
  toFun x := x.val
  invFun r := ⟨r⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive group structure on `BVFeatRKHS`. -/
noncomputable instance : AddCommGroup BVFeatRKHS := bvFeatEquiv.addCommGroup

/-- Real module structure on `BVFeatRKHS`. -/
noncomputable instance : Module ℝ BVFeatRKHS :=
  let _ := bvFeatEquiv.addCommGroup
  let e : BVFeatRKHS ≃+ ℝ := bvFeatEquiv.addEquiv
  e.module ℝ

/-- Coordinatewise addition on `BVFeatRKHS`. -/
theorem bvFeat_add (x y : BVFeatRKHS) : (x + y).val = x.val + y.val := rfl

/-- Coordinatewise subtraction on `BVFeatRKHS`. -/
theorem bvFeat_sub (x y : BVFeatRKHS) : (x - y).val = x.val - y.val := rfl

/-- Coordinatewise scalar multiplication on `BVFeatRKHS`. -/
theorem bvFeat_smul (c : ℝ) (x : BVFeatRKHS) : (c • x).val = c * x.val := rfl

/-- Pre-inner product core on `BVFeatRKHS`. -/
@[instance_reducible]
noncomputable def bvFeatPreCore : PreInnerProductSpace.Core ℝ BVFeatRKHS where
  inner x y := x.val * y.val
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial]; ring
  re_inner_nonneg x := by simp only [RCLike.re_to_real]; exact mul_self_nonneg x.val
  add_left x y z := by simp only [bvFeat_add]; ring
  smul_left x y r := by simp only [bvFeat_smul, RCLike.conj_to_real]; ring

/-- Inner product core on `BVFeatRKHS`. -/
@[instance_reducible]
noncomputable def bvFeatCore : InnerProductSpace.Core ℝ BVFeatRKHS where
  toCore := bvFeatPreCore
  definite x hx := by
    have hmul : x.val * x.val = 0 := hx
    have hx0 : x.val = 0 := mul_self_eq_zero.mp hmul
    cases x; congr

/-- Inner product core instance on `BVFeatRKHS`. -/
noncomputable instance : InnerProductSpace.Core ℝ BVFeatRKHS := bvFeatCore

/-- Normed group structure on `BVFeatRKHS`. -/
noncomputable instance : NormedAddCommGroup BVFeatRKHS :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on `BVFeatRKHS`. -/
noncomputable instance : InnerProductSpace ℝ BVFeatRKHS :=
  InnerProductSpace.ofCore bvFeatCore.toCore

/-- Inner product formula on `BVFeatRKHS`. -/
theorem bvFeat_inner (x y : BVFeatRKHS) : ⟪x, y⟫_ℝ = x.val * y.val := rfl

/-- Norm formula on `BVFeatRKHS`. -/
theorem bvFeat_norm (x : BVFeatRKHS) : ‖x‖ = |x.val| := by
  have hsq : ‖x‖ ^ 2 = |x.val| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, bvFeat_inner, sq_abs, sq]
  nlinarith [norm_nonneg x, abs_nonneg x.val]

/-- Completeness of `BVFeatRKHS`. -/
noncomputable instance : CompleteSpace BVFeatRKHS := by
  let e : BVFeatRKHS ≃ᵢ ℝ :=
    { toFun := fun x ↦ x.val
      invFun := fun r ↦ ⟨r⟩
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ by
        change dist x.val y.val = dist x y
        rw [Real.dist_eq, dist_eq_norm, bvFeat_norm, bvFeat_sub] }
  exact e.completeSpace

/-- Function evaluation linear map `f ↦ (x ↦ f.val * clampUnit x)` on `BVFeatRKHS`. -/
noncomputable def bvFeatCoeLM : BVFeatRKHS →ₗ[ℝ] ℝ → ℝ where
  toFun f x := f.val * clampUnit x
  map_add' f g := by ext x; simp [bvFeat_add, add_mul]
  map_smul' c f := by ext x; simp [bvFeat_smul, mul_assoc]

/-- Scalar real RKHS structure on `BVFeatRKHS`. -/
noncomputable instance : RKHS ℝ BVFeatRKHS ℝ ℝ where
  coeCLM :=
    { toLinearMap := bvFeatCoeLM
      cont := by
        refine continuous_pi fun x ↦ ?_
        have hlip : LipschitzWith 1 (fun f : BVFeatRKHS ↦ f.val) :=
          LipschitzWith.of_dist_le_mul fun f g ↦ by
            simp [dist_eq_norm, bvFeat_norm, bvFeat_sub]
        have hcont : Continuous (fun f : BVFeatRKHS ↦ f.val * clampUnit x) :=
          hlip.continuous.mul continuous_const
        simpa [bvFeatCoeLM] using hcont }
  coeCLM_injective f g h := by
    have h1 : f.val * clampUnit 1 = g.val * clampUnit 1 := congr_fun h 1
    simp only [clampUnit, min_self, max_eq_right zero_le_one, mul_one] at h1
    cases f; cases g; congr

/-- Pointwise evaluation formula `g x = g.val * clampUnit x` on `BVFeatRKHS`. -/
theorem bvFeat_coe (g : BVFeatRKHS) (x : ℝ) : g x = g.val * clampUnit x := by
  change (RKHS.coeCLM ℝ g) x = g.val * clampUnit x
  rfl

/-- Canonical feature map `RKHS.kerFun BVFeatRKHS x 1 = ⟨clampUnit x⟩`. -/
theorem bvFeatRKHS_kerFun_one (x : ℝ) :
    RKHS.kerFun BVFeatRKHS x 1 = ⟨clampUnit x⟩ := by
  apply ext_inner_right ℝ fun g ↦ ?_
  rw [RKHS.kerFun_inner, bvFeat_coe g x, bvFeat_inner]
  simp only [RCLike.inner_apply, conj_trivial, mul_one]
  ring

/-- Reproducing kernel `RKHS.kernel BVFeatRKHS x y 1 = clampUnit x * clampUnit y`. -/
theorem bvFeatRKHS_kernel_one (x y : ℝ) :
    RKHS.kernel BVFeatRKHS x y 1 = clampUnit x * clampUnit y := by
  rw [← RKHS.kerFun_apply BVFeatRKHS y 1 x, bvFeatRKHS_kerFun_one, bvFeat_coe]
  ring

/-- **Non-vacuity witness for Repaired Lemma 6 and `nuStieltjesOp`**: `BVFeatRKHS` has non-zero
kernel (`k(1, 1) = 1`), continuous bounded-variation feature map `x ↦ k(·, x)` on `[0, 1]`, and
satisfies both `hasHadamardDerivAt_nuStieltjesOp` and `hadamard_tangential_rkhsStieltjesInt`. -/
theorem repairedLemma6_witness :
    RKHS.kernel BVFeatRKHS 1 1 1 = 1 ∧
      ContinuousOn (fun x : ℝ ↦ RKHS.kerFun BVFeatRKHS x 1) (Set.Icc 0 1) ∧
      BoundedVariationOn (fun x : ℝ ↦ RKHS.kerFun BVFeatRKHS x 1) (Set.Icc 0 1) := by
  have hiso : Isometry (fun r : ℝ ↦ (⟨r⟩ : BVFeatRKHS)) :=
    isometry_iff_dist_eq.mpr fun x y ↦ by
      rw [dist_eq_norm, bvFeat_norm, bvFeat_sub, Real.dist_eq]
  have hker_eq : (fun x : ℝ ↦ RKHS.kerFun BVFeatRKHS x 1) = fun x ↦ ⟨clampUnit x⟩ :=
    funext bvFeatRKHS_kerFun_one
  refine ⟨?_, ?_, ?_⟩
  · rw [bvFeatRKHS_kernel_one]; simp [clampUnit]
  · rw [hker_eq]
    exact (hiso.continuous.comp continuous_clampUnit).continuousOn
  · rw [hker_eq]
    refine ne_top_of_le_ne_top (boundedVariationOn_clampUnit.mono (Set.subset_univ (Set.Icc 0 1)))
      ?_
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have heq : ∀ i, edist (⟨clampUnit (u (i + 1))⟩ : BVFeatRKHS) ⟨clampUnit (u i)⟩ =
        edist (clampUnit (u (i + 1))) (clampUnit (u i)) := fun i ↦ hiso.edist_eq _ _
    simp_rw [heq]
    exact eVariationOn.sum_le hu hus

end

end Papers.arxiv_2306_11704
