module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Levine, Vittoria Silvestri,
   "Universality Conjectures for Activated Random Walk", arXiv:2306.01698,
   https://arxiv.org/abs/2306.01698, DOI: https://doi.org/10.1214/24-ps25. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2306_01698.FreeAndWakeChains
public import Papers.arxiv_2306_01698.WiredMarkovChain

import TauCeti.Probability.Independence.InfinitePi

/-!
# Hyperuniformity for Activated Random Walk Markov Chains

Formalization of Section 8 (`\label{s:hyperuniformity}`, lines 608–677) of Lionel Levine and
Vittoria Silvestri, *Universality Conjectures for Activated Random Walk* (`arXiv:2306.01698v1`,
`universality-conjectures-ARW_arxiv_v1.tex`) under standard Lean axioms.
- **Section 8.1**: `cubeCountVariance`, `WiredHyperuniformityProp`,
  `WiredHyperuniformityProp.sublinear_volume_ratio`, `iidBernoulliLatticeLaw`,
  `cubeCountVariance_iidBernoulliLatticeLaw`.
- **Section 8.2 (`\label{c:hyperunif_free}` / `\label{c.hyperfree}`)**: `torusBox`,
  `card_torusBox`, `torusBoxCount`, `torusBoxVariance`, `FreeChainHyperuniformityProp`.
- **Section 8.3**: `WakeChainHyperuniformityProp`,
  `torusBoxVariance_univ_eq_zero`, `torusBoxVariance_zero_eq_zero`,
  `torusBoxVariance_pred_oneDim_le_quarter`, `not_unrestricted_subbox_linear_lower_bound`,
  `exists_d2_hyperuniformity_witness`.

Source discrepancies: See `README.md#formalization-notes` — Conjecture 27
(`\label{c:hyperunif_free}` / `\label{c.hyperfree}`) and Question 28 state `Θ(∏ ℓ_i)` without
bounding `|B|` away from `L^d`, which fails at `B = ℤ_L^d` (`torusBoxVariance_full_eq_zero`) and
on `B = [0, L - 2] ⊂neq ℤ_L` (`torusBoxVariance_pred_oneDim_le_quarter`,
`not_unrestricted_subbox_linear_lower_bound`), and are repaired via `2 * (∏ i, ℓ i) ≤ L ^ d`.
-/

public section

namespace Papers.arxiv_2306_01698

open ProbabilityTheory PaperLib.ProbabilityTheory MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

private lemma measure_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (μ : ι → Measure Ω) (t : Set Ω) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma variance_eq_zero_of_ae_eq_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (c : ℝ) (h : ∀ᵐ ω ∂μ, X ω = c) :
    ProbabilityTheory.variance X μ = 0 := by
  have hc : (fun _ : Ω ↦ c) = fun _ : Ω ↦ (0 : ℝ) + c := by simp
  rw [ProbabilityTheory.variance_congr h, hc,
    ProbabilityTheory.variance_add_const aestronglyMeasurable_const c,
    show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, ProbabilityTheory.variance_zero]

private lemma variance_pos_of_two_points {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {x₁ x₂ : Ω}
    (hx₁ : μ {x₁} ≠ 0) (hx₂ : μ {x₂} ≠ 0) (hne : X x₁ ≠ X x₂) :
    0 < ProbabilityTheory.variance X μ := by
  refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg X μ) fun hzero ↦ ?_
  have hnull : μ {x | X x ≠ μ[X]} = 0 :=
    ae_iff.mp (ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hX hzero.symm)
  have hpt : ∀ x, μ {x} ≠ 0 → X x = μ[X] := fun x hx ↦ by
    by_contra h; exact hx (measure_mono_null (Set.singleton_subset_iff.mpr h) hnull)
  exact hne ((hpt x₁ hx₁).trans (hpt x₂ hx₂).symm)

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have h : z.val < 2 := ZMod.val_lt z
  rcases (by omega : z.val = 0 ∨ z.val = 1) with h0 | h1
  · left; rw [← ZMod.natCast_zmod_val z, h0]; rfl
  · right; rw [← ZMod.natCast_zmod_val z, h1]; rfl

/-! ### 1. Section 8.1: Wired chain hyperuniformity and i.i.d. linear-variance benchmark -/

section Section8_1

/-- Sum-of-indicators expression for `cubeParticleCount d L η` cast to `ℝ`. -/
theorem cubeParticleCount_eq_sum (d L : ℕ) (η : (Fin d → ℤ) → Bool) :
    (cubeParticleCount d L η : ℝ) = ∑ x ∈ posLatticeBox d L, if η x then (1 : ℝ) else 0 := by
  rw [cubeParticleCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by cases η x <;> simp
/-- Measurability of the positive-cube particle count `η ↦ (cubeParticleCount d L η : ℝ)`. -/
@[fun_prop] theorem measurable_cubeParticleCount (d L : ℕ) :
    Measurable (fun η : (Fin d → ℤ) → Bool ↦ (cubeParticleCount d L η : ℝ)) := by
  rw [show (fun η : (Fin d → ℤ) → Bool ↦ (cubeParticleCount d L η : ℝ)) =
      fun η ↦ ∑ x ∈ posLatticeBox d L, if η x then (1 : ℝ) else 0 from
    funext (cubeParticleCount_eq_sum d L)]
  exact Finset.measurable_sum (posLatticeBox d L) fun x _ ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply x)
/-- Square-integrability of `η ↦ (cubeParticleCount d L η : ℝ)` under any finite measure. -/
theorem memLp_cubeParticleCount (d L : ℕ) (μ : Measure ((Fin d → ℤ) → Bool)) [IsFiniteMeasure μ] :
    MemLp (fun η : (Fin d → ℤ) → Bool ↦ (cubeParticleCount d L η : ℝ)) 2 μ :=
  memLp_of_bounded (a := 0) (b := (L : ℝ) ^ d)
    (Eventually.of_forall fun η ↦ ⟨Nat.cast_nonneg _,
      by simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr (cubeParticleCount_le d L η)⟩)
    (measurable_cubeParticleCount d L).aestronglyMeasurable 2
/-- Variance of `|η|_L` in the positive cube `[1, L]^d` under `μ` on `(Fin d → ℤ) → Bool`. -/
noncomputable def cubeCountVariance (d L : ℕ) (μ : Measure ((Fin d → ℤ) → Bool)) : ℝ :=
  ProbabilityTheory.variance (fun η : (Fin d → ℤ) → Bool ↦ (cubeParticleCount d L η : ℝ)) μ
/-- Definitional expansion of `cubeCountVariance`. -/
theorem cubeCountVariance_def (d L : ℕ) (μ : Measure ((Fin d → ℤ) → Bool)) :
    cubeCountVariance d L μ =
      ProbabilityTheory.variance (fun η : (Fin d → ℤ) → Bool ↦ (cubeParticleCount d L η : ℝ)) μ :=
  by rfl
/-- `cubeCountVariance` is always nonnegative. -/
theorem cubeCountVariance_nonneg (d L : ℕ) (μ : Measure ((Fin d → ℤ) → Bool)) :
    0 ≤ cubeCountVariance d L μ := ProbabilityTheory.variance_nonneg _ _
/-- Bounded-range variance upper bound `cubeCountVariance d L μ ≤ L ^ (2 * d)`. -/
theorem cubeCountVariance_le (d L : ℕ) (μ : Measure ((Fin d → ℤ) → Bool))
    [IsProbabilityMeasure μ] : cubeCountVariance d L μ ≤ (L : ℝ) ^ (2 * d) := by
  have hpop := ProbabilityTheory.variance_le_sq_of_bounded (μ := μ) (a := 0) (b := (L : ℝ) ^ d)
    (Eventually.of_forall fun η ↦ ⟨Nat.cast_nonneg _,
      by simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr (cubeParticleCount_le d L η)⟩)
    (measurable_cubeParticleCount d L).aemeasurable
  have hsq : (((L : ℝ) ^ d - 0) / 2) ^ 2 = ((L : ℝ) ^ (2 * d)) / 4 := by
    rw [sub_zero, div_pow, ← pow_mul, mul_comm d 2]; norm_num
  have hnn : 0 ≤ (L : ℝ) ^ (2 * d) := by positivity
  rw [cubeCountVariance_def]; linarith [hpop, hsq]
/-- **Hyperuniformity conjecture for the ARW wired chain** (`\label{c.hyperwired}`, Section 8.1):
under the infinite-volume wired limit `π`, `Var_π(|η|_L) = O(L^α)` for some `α < d`. -/
def WiredHyperuniformityProp (d : ℕ) (lam : ℝ) : Prop :=
  ∃ (π : Measure ((Fin d → ℤ) → Bool)) (α C : ℝ) (L₀ : ℕ), IsWiredInfiniteVolumeLimit d lam π ∧
    α < (d : ℝ) ∧ 0 < C ∧ ∀ L : ℕ, max L₀ 1 ≤ L → cubeCountVariance d L π ≤ C * ((L : ℝ) ^ α)
/-- Definitional expansion of `WiredHyperuniformityProp`. -/
theorem wiredHyperuniformityProp_def (d : ℕ) (lam : ℝ) :
    WiredHyperuniformityProp d lam = (∃ (π : Measure ((Fin d → ℤ) → Bool)) (α C : ℝ) (L₀ : ℕ),
      IsWiredInfiniteVolumeLimit d lam π ∧ α < (d : ℝ) ∧ 0 < C ∧
        ∀ L : ℕ, max L₀ 1 ≤ L → cubeCountVariance d L π ≤ C * ((L : ℝ) ^ α)) := by rfl
/-- Logical characterization of `WiredHyperuniformityProp`. -/
@[simp] theorem wiredHyperuniformityProp_iff (d : ℕ) (lam : ℝ) :
    WiredHyperuniformityProp d lam ↔ ∃ (π : Measure ((Fin d → ℤ) → Bool)) (α C : ℝ) (L₀ : ℕ),
      IsWiredInfiniteVolumeLimit d lam π ∧ α < (d : ℝ) ∧ 0 < C ∧
        ∀ L : ℕ, max L₀ 1 ≤ L → cubeCountVariance d L π ≤ C * ((L : ℝ) ^ α) := by exact Iff.rfl
/-- Sublinear volume-ratio decay under `WiredHyperuniformityProp`: `Var_π(|η|_L) / L^d → 0`. -/
theorem WiredHyperuniformityProp.sublinear_volume_ratio {d : ℕ} {lam : ℝ}
    (h : WiredHyperuniformityProp d lam) :
    ∃ π : Measure ((Fin d → ℤ) → Bool), IsWiredInfiniteVolumeLimit d lam π ∧
      Tendsto (fun L : ℕ ↦ cubeCountVariance d L π / ((L : ℝ) ^ d)) atTop (𝓝 0) := by
  rcases h with ⟨π, α, C, L₀, hπ, hα, hC, hbound⟩; refine ⟨π, hπ, ?_⟩
  have hpow : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ ((d : ℝ) - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun L : ℕ ↦ C * ((L : ℝ) ^ ((d : ℝ) - α))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Pi.inv_apply] using tendsto_const_nhds.mul hpow.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun L ↦ div_nonneg (cubeCountVariance_nonneg d L π) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop (max L₀ 1)] with L hL
  have h1L : 1 ≤ L := (le_max_right L₀ 1).trans hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  calc cubeCountVariance d L π / ((L : ℝ) ^ d)
      ≤ (C * (L : ℝ) ^ α) / ((L : ℝ) ^ d) :=
        div_le_div_of_nonneg_right (hbound L hL) (pow_pos hL_pos d).le
    _ = C * ((L : ℝ) ^ α * ((L : ℝ) ^ (d : ℝ))⁻¹) := by
        rw [Real.rpow_natCast, div_eq_mul_inv, mul_assoc]
    _ = C * ((L : ℝ) ^ ((d : ℝ) - α))⁻¹ := by
        rw [← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos, ← Real.rpow_neg hL_pos.le]
        congr 2; ring
/-- Specialization of `WiredHyperuniformityProp.sublinear_volume_ratio` to any witness `π`. -/
theorem WiredHyperuniformityProp.tendsto_volume_ratio_of_limit {d : ℕ} {lam : ℝ}
    (h : WiredHyperuniformityProp d lam) {π : Measure ((Fin d → ℤ) → Bool)}
    (hπ : IsWiredInfiniteVolumeLimit d lam π) :
    Tendsto (fun L : ℕ ↦ cubeCountVariance d L π / ((L : ℝ) ^ d)) atTop (𝓝 0) := by
  rcases h.sublinear_volume_ratio with ⟨π', hπ', ht⟩; rwa [hπ.unique hπ']
/-- Single-site Bernoulli measure on `Bool` assigning mass `ofReal p` to `true`. -/
noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
/-- Definitional expansion of `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (p : ℝ) : bernoulliBoolMeasure p =
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := by rfl
/-- `bernoulliBoolMeasure p` is a probability measure for `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := ⟨by
  rw [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  simp_rw [measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩
/-- Mass of `{true}` under `bernoulliBoolMeasure p` for `0 ≤ p`. -/
@[simp] theorem bernoulliBoolMeasure_real_singleton_true {p : ℝ} (hp0 : 0 ≤ p) :
    (bernoulliBoolMeasure p).real {true} = p := by
  rw [bernoulliBoolMeasure_def, Measure.real_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton true),
    Measure.dirac_apply' _ (measurableSet_singleton true)]; simp [ENNReal.toReal_ofReal hp0]
/-- Product i.i.d. Bernoulli(`p`) law on `(Fin d → ℤ) → Bool`. -/
noncomputable def iidBernoulliLatticeLaw (d : ℕ) (p : ℝ) : Measure ((Fin d → ℤ) → Bool) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ bernoulliBoolMeasure p
/-- Definitional expansion of `iidBernoulliLatticeLaw`. -/
theorem iidBernoulliLatticeLaw_def (d : ℕ) (p : ℝ) :
    iidBernoulliLatticeLaw d p = Measure.infinitePi fun _ : Fin d → ℤ ↦ bernoulliBoolMeasure p :=
  by rfl
/-- `iidBernoulliLatticeLaw d p` is a probability measure for `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_iidBernoulliLatticeLaw (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : IsProbabilityMeasure (iidBernoulliLatticeLaw d p) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  rw [iidBernoulliLatticeLaw_def]; infer_instance
/-- **I.i.d. linear-variance benchmark** (Section 8.1, lines 627–628): under i.i.d.
Bernoulli(`p`) placement on `ℤ^d`, the `[1, L]^d` count variance equals `p * (1 - p) * L^d`. -/
theorem cubeCountVariance_iidBernoulliLatticeLaw (d L : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cubeCountVariance d L (iidBernoulliLatticeLaw d p) = p * (1 - p) * ((L : ℝ) ^ d) := by
  have : IsProbabilityMeasure (bernoulliBoolMeasure p) :=
    isProbabilityMeasure_bernoulliBoolMeasure hp0 hp1
  have : IsProbabilityMeasure (iidBernoulliLatticeLaw d p) :=
    isProbabilityMeasure_iidBernoulliLatticeLaw d hp0 hp1
  let μ₀ := bernoulliBoolMeasure p; let μ := iidBernoulliLatticeLaw d p
  let g : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : (Fin d → ℤ) → ((Fin d → ℤ) → Bool) → ℝ := fun x η ↦ g (η x)
  have hg_meas : Measurable g := Measurable.of_discrete
  have hX_lp : ∀ x ∈ posLatticeBox d L, MemLp (X x) 2 μ := fun x _ ↦
    memLp_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun η ↦
      ⟨by dsimp [X, g]; split_ifs <;> norm_num, by dsimp [X, g]; split_ifs <;> norm_num⟩)
      (hg_meas.comp (measurable_pi_apply x)).aestronglyMeasurable 2
  have hpair : Set.Pairwise (posLatticeBox d L : Set (Fin d → ℤ)) fun x y ↦ X x ⟂ᵢ[μ] X y :=
    fun _ _ _ _ hxy ↦ ((TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Fin d → ℤ ↦ μ₀)).comp (fun _ ↦ g) (fun _ ↦ hg_meas)).indepFun hxy
  have hsum_fn : (fun η : (Fin d → ℤ) → Bool ↦ (cubeParticleCount d L η : ℝ)) =
      ∑ x ∈ posLatticeBox d L, X x := by ext η; rw [cubeParticleCount_eq_sum, Finset.sum_apply]
  have hg_lp : MemLp g 2 μ₀ := memLp_of_bounded (a := 0) (b := 1) (Eventually.of_forall fun b ↦
    ⟨by dsimp [g]; split_ifs <;> norm_num, by dsimp [g]; split_ifs <;> norm_num⟩)
    hg_meas.aestronglyMeasurable 2
  have hg_int : ∫ b : Bool, g b ∂μ₀ = p := by
    let m₁ : Measure Bool := ENNReal.ofReal p • Measure.dirac true
    let m₂ : Measure Bool := ENNReal.ofReal (1 - p) • Measure.dirac false
    have : IsFiniteMeasure m₁ := ⟨by simp [m₁]⟩; have : IsFiniteMeasure m₂ := ⟨by simp [m₂]⟩
    rw [show μ₀ = m₁ + m₂ from bernoulliBoolMeasure_def p,
      integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; simp [g, ENNReal.toReal_ofReal hp0]
  have hg_sq : g ^ 2 = g := by ext b; cases b <;> simp [g]
  have hvar_site : ∀ x : Fin d → ℤ, ProbabilityTheory.variance (X x) μ = p * (1 - p) := fun x ↦ by
    have hmap : μ.map (fun η : (Fin d → ℤ) → Bool ↦ η x) = μ₀ :=
      Measure.infinitePi_map_eval (fun _ : Fin d → ℤ ↦ μ₀) x
    have hvm := ProbabilityTheory.variance_map (X := g) (μ := μ)
      (Y := fun η : (Fin d → ℤ) → Bool ↦ η x)
      (hmap ▸ hg_meas.aemeasurable) (measurable_pi_apply x).aemeasurable
    change ProbabilityTheory.variance (g ∘ fun η ↦ η x) μ = p * (1 - p)
    rw [← hvm, hmap, ProbabilityTheory.variance_eq_sub hg_lp, hg_sq, hg_int]; ring
  rw [cubeCountVariance_def, hsum_fn, ProbabilityTheory.IndepFun.variance_sum hX_lp hpair]
  calc ∑ x ∈ posLatticeBox d L, ProbabilityTheory.variance (X x) μ
      = ∑ _ ∈ posLatticeBox d L, p * (1 - p) := Finset.sum_congr rfl fun x _ ↦ hvar_site x
    _ = ((posLatticeBox d L).card : ℝ) * (p * (1 - p)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = p * (1 - p) * ((L : ℝ) ^ d) := by rw [card_posLatticeBox, Nat.cast_pow, mul_comm]
/-- Volume-normalized cube variance under `iidBernoulliLatticeLaw` converges to `p * (1 - p)`. -/
theorem tendsto_cubeCountVariance_iidBernoulliLatticeLaw_div (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    Tendsto (fun L : ℕ ↦ cubeCountVariance d L (iidBernoulliLatticeLaw d p) / ((L : ℝ) ^ d))
      atTop (𝓝 (p * (1 - p))) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop 1] with L hL
  rw [cubeCountVariance_iidBernoulliLatticeLaw _ _ hp0 hp1,
    mul_div_cancel_right₀ _ (pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega)))]

end Section8_1

/-! ### 2. Section 8.2: Torus boxes and free-chain hyperuniformity -/

section Section8_2

/-- Coordinatewise torus box `[0, ℓ₁ - 1] × ⋯ × [0, ℓ_d - 1]` inside `Fin d → ZMod L`. -/
def torusBox (d L : ℕ) (ℓ : Fin d → ℕ) : Finset (Fin d → ZMod L) :=
  Fintype.piFinset fun i : Fin d ↦ (Finset.range (ℓ i)).image (Nat.cast : ℕ → ZMod L)
/-- Definitional expansion of `torusBox`. -/
theorem torusBox_def (d L : ℕ) (ℓ : Fin d → ℕ) : torusBox d L ℓ =
    Fintype.piFinset fun i : Fin d ↦ (Finset.range (ℓ i)).image (Nat.cast : ℕ → ZMod L) := by rfl
/-- Membership characterization for `torusBox d L ℓ`. -/
@[simp] theorem mem_torusBox_iff {d L : ℕ} {ℓ : Fin d → ℕ} {x : Fin d → ZMod L} :
    x ∈ torusBox d L ℓ ↔ ∀ i : Fin d, ∃ k : ℕ, k < ℓ i ∧ (k : ZMod L) = x i := by
  simp [torusBox_def, Fintype.mem_piFinset]
/-- `ZMod.val` membership characterization of `torusBox d L ℓ` for `[NeZero L]` and `ℓ i ≤ L`. -/
theorem mem_torusBox_iff_val {d L : ℕ} [NeZero L] {ℓ : Fin d → ℕ} (hℓ : ∀ i, ℓ i ≤ L)
    {x : Fin d → ZMod L} : x ∈ torusBox d L ℓ ↔ ∀ i : Fin d, (x i).val < ℓ i := by
  rw [mem_torusBox_iff]
  refine forall_congr' fun i ↦ ⟨?_, fun h ↦ ⟨(x i).val, h, ZMod.natCast_zmod_val (x i)⟩⟩
  rintro ⟨k, hk, hkx⟩; rw [← hkx, ZMod.val_cast_of_lt (lt_of_lt_of_le hk (hℓ i))]; exact hk
/-- Exact cardinality `(torusBox d L ℓ).card = ∏ i, ℓ i` when `∀ i, ℓ i ≤ L`. -/
theorem card_torusBox (d L : ℕ) {ℓ : Fin d → ℕ} (hℓ : ∀ i, ℓ i ≤ L) :
    (torusBox d L ℓ).card = ∏ i : Fin d, ℓ i := by
  rw [torusBox_def, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.card_image_of_injOn, Finset.card_range]; intro a ha b hb hab
  have ha_lt : a < L := lt_of_lt_of_le (Finset.mem_coe.mp ha |> Finset.mem_range.mp) (hℓ i)
  have hb_lt : b < L := lt_of_lt_of_le (Finset.mem_coe.mp hb |> Finset.mem_range.mp) (hℓ i)
  simpa only [ZMod.val_cast_of_lt ha_lt, ZMod.val_cast_of_lt hb_lt] using congrArg ZMod.val hab
/-- When `[NeZero L]`, the box with all side lengths equal to `L` equals `Finset.univ`. -/
@[simp] theorem torusBox_full (d L : ℕ) [NeZero L] : torusBox d L (fun _ ↦ L) = Finset.univ := by
  ext x; simp only [mem_torusBox_iff_val (fun _ ↦ le_rfl), Finset.mem_univ, iff_true]
  exact fun i ↦ ZMod.val_lt (x i)
/-- Every torus box with `∀ i, 1 ≤ ℓ i` contains `0` and is nonempty. -/
theorem torusBox_nonempty (d L : ℕ) {ℓ : Fin d → ℕ} (hℓ : ∀ i, 1 ≤ ℓ i) :
    (torusBox d L ℓ).Nonempty := ⟨0, mem_torusBox_iff.mpr fun i ↦ ⟨0, hℓ i, by simp⟩⟩
/-- Particle count `|φ|_B` in a finite torus subset `B ⊆ Fin d → ZMod L`. -/
def torusBoxCount {d L : ℕ} (B : Finset (Fin d → ZMod L)) (φ : (Fin d → ZMod L) → Bool) : ℕ :=
  (B.filter fun x ↦ φ x = true).card
/-- Definitional expansion of `torusBoxCount`. -/
theorem torusBoxCount_def {d L : ℕ} (B : Finset (Fin d → ZMod L)) (φ : (Fin d → ZMod L) → Bool) :
    torusBoxCount B φ = (B.filter fun x ↦ φ x = true).card := by rfl
/-- `torusBoxCount B φ` is bounded above by `B.card`. -/
theorem torusBoxCount_le_card {d L : ℕ} (B : Finset (Fin d → ZMod L))
    (φ : (Fin d → ZMod L) → Bool) : torusBoxCount B φ ≤ B.card :=
  (Finset.card_filter_le _ _).trans_eq rfl
/-- On the full torus `Finset.univ`, `torusBoxCount` equals `freeConfigCount`. -/
@[simp] theorem torusBoxCount_univ {d L : ℕ} [NeZero L] (φ : (Fin d → ZMod L) → Bool) :
    torusBoxCount (Finset.univ : Finset (Fin d → ZMod L)) φ = freeConfigCount φ := by rfl
/-- Measurability of `φ ↦ (torusBoxCount B φ : ℝ)`. -/
@[fun_prop] theorem measurable_torusBoxCount {d L : ℕ} (B : Finset (Fin d → ZMod L)) :
    Measurable (fun φ : (Fin d → ZMod L) → Bool ↦ (torusBoxCount B φ : ℝ)) := by
  have heq : (fun φ : (Fin d → ZMod L) → Bool ↦ (torusBoxCount B φ : ℝ)) =
      fun φ ↦ ∑ x ∈ B, if φ x then (1 : ℝ) else 0 := by
    ext φ; rw [torusBoxCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by cases φ x <;> simp
  rw [heq]; exact Finset.measurable_sum B fun x _ ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply x)
/-- Square-integrability of `φ ↦ (torusBoxCount B φ : ℝ)` under any finite measure. -/
theorem memLp_torusBoxCount {d L : ℕ} (B : Finset (Fin d → ZMod L))
    (μ : Measure ((Fin d → ZMod L) → Bool)) [IsFiniteMeasure μ] :
    MemLp (fun φ : (Fin d → ZMod L) → Bool ↦ (torusBoxCount B φ : ℝ)) 2 μ :=
  memLp_of_bounded (a := 0) (b := (B.card : ℝ))
    (Eventually.of_forall fun φ ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (torusBoxCount_le_card B φ)⟩)
    (measurable_torusBoxCount B).aestronglyMeasurable 2
/-- Variance `Var(|φ|_B)` of the box particle count under a measure `μ` on torus configurations. -/
noncomputable def torusBoxVariance {d L : ℕ} (B : Finset (Fin d → ZMod L))
    (μ : Measure ((Fin d → ZMod L) → Bool)) : ℝ :=
  ProbabilityTheory.variance (fun φ ↦ (torusBoxCount B φ : ℝ)) μ
/-- Definitional expansion of `torusBoxVariance`. -/
theorem torusBoxVariance_def {d L : ℕ} (B : Finset (Fin d → ZMod L))
    (μ : Measure ((Fin d → ZMod L) → Bool)) :
    torusBoxVariance B μ = ProbabilityTheory.variance (fun φ ↦ (torusBoxCount B φ : ℝ)) μ := by
  rfl
/-- `torusBoxVariance` is always nonnegative. -/
theorem torusBoxVariance_nonneg {d L : ℕ} (B : Finset (Fin d → ZMod L))
    (μ : Measure ((Fin d → ZMod L) → Bool)) : 0 ≤ torusBoxVariance B μ :=
  ProbabilityTheory.variance_nonneg _ _
/-- Universal upper bound `torusBoxVariance B μ ≤ (B.card : ℝ) ^ 2` for probability measures. -/
theorem torusBoxVariance_le_card_sq {d L : ℕ} (B : Finset (Fin d → ZMod L))
    (μ : Measure ((Fin d → ZMod L) → Bool)) [IsProbabilityMeasure μ] :
    torusBoxVariance B μ ≤ (B.card : ℝ) ^ 2 := by
  have hpop := ProbabilityTheory.variance_le_sq_of_bounded (μ := μ) (a := 0) (b := (B.card : ℝ))
    (Eventually.of_forall fun φ ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (torusBoxCount_le_card B φ)⟩)
    (measurable_torusBoxCount B).aemeasurable
  have hsq : (((B.card : ℝ) - 0) / 2) ^ 2 = ((B.card : ℝ) ^ 2) / 4 := by
    rw [sub_zero, div_pow]; norm_num
  have hnn : 0 ≤ (B.card : ℝ) ^ 2 := sq_nonneg _
  rw [torusBoxVariance_def]; linarith [hpop, hsq]
/-- **Onset of hyperuniformity in the free chain** (`\label{c.hyperfree}` /
`\label{c:hyperunif_free}`, Section 8.2): there exists `ε > 0` such that `Var(|φ_{⌊ζ L^d⌋}|_B)`
is `Θ(∏ ℓ_i)` for `0 < ζ < ζ_c` (`L ≥ max L₀ 2`, `2 * ∏ ℓ_i ≤ L^d`) and `O((∏ ℓ_i)^{1 - ε})`
for `ζ_c ≤ ζ ≤ 1`. -/
def FreeChainHyperuniformityProp (d : ℕ) (lam : ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧
  (∀ ζ : ℝ, 0 < ζ → ζ < arwCriticalDensity d lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ,
    ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L → ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) →
      2 * (∏ i, ℓ i) ≤ L ^ d → c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox d L ℓ)
        (torusFreeChainLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊) ∧ torusBoxVariance (torusBox d L ℓ)
        (torusFreeChainLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * (∏ i, (ℓ i : ℝ))) ∧
  (∀ ζ : ℝ, arwCriticalDensity d lam ≤ ζ → ζ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → torusBoxVariance (torusBox d L ℓ)
      (torusFreeChainLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * ((∏ i, (ℓ i : ℝ)) ^ (1 - ε)))
/-- Definitional expansion of `FreeChainHyperuniformityProp`. -/
theorem freeChainHyperuniformityProp_def (d : ℕ) (lam : ℝ) :
    FreeChainHyperuniformityProp d lam = (∃ ε : ℝ, 0 < ε ∧ (∀ ζ : ℝ, 0 < ζ →
      ζ < arwCriticalDensity d lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
        max L₀ 2 ≤ L → ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → 2 * (∏ i, ℓ i) ≤ L ^ d →
          c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox d L ℓ) (torusFreeChainLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ∧ torusBoxVariance (torusBox d L ℓ) (torusFreeChainLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * (∏ i, (ℓ i : ℝ))) ∧ (∀ ζ : ℝ, arwCriticalDensity d lam ≤ ζ →
      ζ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ ℓ : Fin d → ℕ,
        (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → torusBoxVariance (torusBox d L ℓ) (torusFreeChainLaw d L lam
          ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * ((∏ i, (ℓ i : ℝ)) ^ (1 - ε)))) := by rfl
/-- Logical characterization of `FreeChainHyperuniformityProp`. -/
@[simp] theorem freeChainHyperuniformityProp_iff (d : ℕ) (lam : ℝ) :
    FreeChainHyperuniformityProp d lam ↔ ∃ ε : ℝ, 0 < ε ∧ (∀ ζ : ℝ, 0 < ζ →
      ζ < arwCriticalDensity d lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
        max L₀ 2 ≤ L → ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → 2 * (∏ i, ℓ i) ≤ L ^ d →
          c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox d L ℓ) (torusFreeChainLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ∧ torusBoxVariance (torusBox d L ℓ) (torusFreeChainLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * (∏ i, (ℓ i : ℝ))) ∧ (∀ ζ : ℝ, arwCriticalDensity d lam ≤ ζ →
      ζ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ ℓ : Fin d → ℕ,
        (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → torusBoxVariance (torusBox d L ℓ) (torusFreeChainLaw d L lam
          ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * ((∏ i, (ℓ i : ℝ)) ^ (1 - ε))) := by exact Iff.rfl

end Section8_2

/-! ### 3. Section 8.3: Wake chain hyperuniformity, conservation laws, and `d = 2` witness -/

section Section8_3

/-- **Hyperuniformity dichotomy for the ARW wake chain stationary distribution**
(`\label{q.hyperwake}`, Section 8.3): there exists `ε > 0` such that under
`wakeStationaryLaw d L lam ⌊ζ L^d⌋`, `Var(|η|_B)` is `Θ(∏ ℓ_i)` for `0 < ζ < ζ_c`
(`L ≥ max L₀ 2`, `2 * ∏ ℓ_i ≤ L^d`) and `O((∏ ℓ_i)^{1 - ε})` for `ζ_c ≤ ζ ≤ 1`. -/
def WakeChainHyperuniformityProp (d : ℕ) (lam : ℝ) : Prop := ∃ ε : ℝ, 0 < ε ∧
  (∀ ζ : ℝ, 0 < ζ → ζ < arwCriticalDensity d lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ,
    ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L → ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) →
      2 * (∏ i, ℓ i) ≤ L ^ d → c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox d L ℓ)
        (wakeStationaryLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊) ∧ torusBoxVariance (torusBox d L ℓ)
        (wakeStationaryLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * (∏ i, (ℓ i : ℝ))) ∧
  (∀ ζ : ℝ, arwCriticalDensity d lam ≤ ζ → ζ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → torusBoxVariance (torusBox d L ℓ)
      (wakeStationaryLaw d L lam ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * ((∏ i, (ℓ i : ℝ)) ^ (1 - ε)))
/-- Definitional expansion of `WakeChainHyperuniformityProp`. -/
theorem wakeChainHyperuniformityProp_def (d : ℕ) (lam : ℝ) :
    WakeChainHyperuniformityProp d lam = (∃ ε : ℝ, 0 < ε ∧ (∀ ζ : ℝ, 0 < ζ →
      ζ < arwCriticalDensity d lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
        max L₀ 2 ≤ L → ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → 2 * (∏ i, ℓ i) ≤ L ^ d →
          c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox d L ℓ) (wakeStationaryLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ∧ torusBoxVariance (torusBox d L ℓ) (wakeStationaryLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * (∏ i, (ℓ i : ℝ))) ∧ (∀ ζ : ℝ, arwCriticalDensity d lam ≤ ζ →
      ζ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ ℓ : Fin d → ℕ,
        (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → torusBoxVariance (torusBox d L ℓ) (wakeStationaryLaw d L lam
          ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * ((∏ i, (ℓ i : ℝ)) ^ (1 - ε)))) := by rfl
/-- Logical characterization of `WakeChainHyperuniformityProp`. -/
@[simp] theorem wakeChainHyperuniformityProp_iff (d : ℕ) (lam : ℝ) :
    WakeChainHyperuniformityProp d lam ↔ ∃ ε : ℝ, 0 < ε ∧ (∀ ζ : ℝ, 0 < ζ →
      ζ < arwCriticalDensity d lam → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
        max L₀ 2 ≤ L → ∀ ℓ : Fin d → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → 2 * (∏ i, ℓ i) ≤ L ^ d →
          c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox d L ℓ) (wakeStationaryLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ∧ torusBoxVariance (torusBox d L ℓ) (wakeStationaryLaw d L lam
            ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * (∏ i, (ℓ i : ℝ))) ∧ (∀ ζ : ℝ, arwCriticalDensity d lam ≤ ζ →
      ζ ≤ 1 → ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ ℓ : Fin d → ℕ,
        (∀ i, 1 ≤ ℓ i ∧ ℓ i ≤ L) → torusBoxVariance (torusBox d L ℓ) (wakeStationaryLaw d L lam
          ⌊ζ * ((L : ℝ) ^ d)⌋₊) ≤ C * ((∏ i, (ℓ i : ℝ)) ^ (1 - ε))) := by exact Iff.rfl
private lemma ae_freeConfigCount_eq_wakeStationaryLaw (d L : ℕ) [NeZero d] [NeZero L]
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L ^ d) :
    ∀ᵐ φ ∂wakeStationaryLaw d L lam m, freeConfigCount φ = m := by
  have _ := isProbabilityMeasure_wakeStationaryLaw d L hlam hm
  rw [ae_iff, wakeStationaryLaw_def, measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun χ _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_notMem, mul_zero]; simp [χ.2]

private lemma ae_freeConfigCount_eq_torusFreeChainLaw (d L : ℕ) [NeZero d] [NeZero L]
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L ^ d) :
    ∀ᵐ φ ∂torusFreeChainLaw d L lam m, freeConfigCount φ = m := by
  have _ := isProbabilityMeasure_torusFreeChainLaw d L lam m
  have hcard : Fintype.card (Fin d → ZMod L) = L ^ d := by simp [ZMod.card]
  have hae_src := ae_freeChainTrajectory_count_eq (torusNeighbors_nonempty d L)
    (isAdjConnected_torusNeighbors d L) hlam (fun _ : Fin d → ZMod L ↦ false) m
    (by simp [hcard, hm])
  rw [torusFreeChainLaw_def, ae_map_iff (measurable_freeChainTrajectory _ m).aemeasurable
    MeasurableSet.of_discrete]
  filter_upwards [hae_src] with s hs; simpa using hs.1

/-- Full-torus zero-variance conservation for `wakeStationaryLaw`. -/
theorem torusBoxVariance_univ_wakeStationaryLaw_eq_zero (d L : ℕ) [NeZero d] [NeZero L]
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L ^ d) :
    torusBoxVariance (Finset.univ : Finset (Fin d → ZMod L)) (wakeStationaryLaw d L lam m) = 0 := by
  have _ := isProbabilityMeasure_wakeStationaryLaw d L hlam hm
  refine variance_eq_zero_of_ae_eq_const (m : ℝ) ?_
  filter_upwards [ae_freeConfigCount_eq_wakeStationaryLaw d L hlam hm] with φ hφ
  simp [hφ]
/-- Full-torus zero-variance conservation for `torusFreeChainLaw`. -/
theorem torusBoxVariance_univ_torusFreeChainLaw_eq_zero (d L : ℕ) [NeZero d] [NeZero L]
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L ^ d) :
    torusBoxVariance (Finset.univ : Finset (Fin d → ZMod L)) (torusFreeChainLaw d L lam m) = 0 := by
  have _ := isProbabilityMeasure_torusFreeChainLaw d L lam m
  refine variance_eq_zero_of_ae_eq_const (m : ℝ) ?_
  filter_upwards [ae_freeConfigCount_eq_torusFreeChainLaw d L hlam hm] with φ hφ
  simp [hφ]
/-- **Full-torus deterministic zero-variance conservation identity** (Sections 8.2–8.3): on
`B = Finset.univ` (`ℤ_L^d`) for `m ≤ L^d`, both `wakeStationaryLaw` and `torusFreeChainLaw` have
zero variance, showing why strict subboxes (`2 * ∏ ℓ_i ≤ L^d`) are essential in `Θ(∏ ℓ_i)`. -/
theorem torusBoxVariance_univ_eq_zero (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : m ≤ L ^ d) :
    torusBoxVariance Finset.univ (wakeStationaryLaw d L lam m) = 0 ∧
      torusBoxVariance Finset.univ (torusFreeChainLaw d L lam m) = 0 :=
  ⟨torusBoxVariance_univ_wakeStationaryLaw_eq_zero d L hlam hm,
    torusBoxVariance_univ_torusFreeChainLaw_eq_zero d L hlam hm⟩
/-- Coordinatewise full-torus box form of `torusBoxVariance_univ_eq_zero`. -/
theorem torusBoxVariance_full_eq_zero (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : m ≤ L ^ d) :
    torusBoxVariance (torusBox d L (fun _ ↦ L)) (wakeStationaryLaw d L lam m) = 0 ∧
      torusBoxVariance (torusBox d L (fun _ ↦ L)) (torusFreeChainLaw d L lam m) = 0 := by
  simpa only [torusBox_full] using torusBoxVariance_univ_eq_zero d L hlam hm
/-- At particle count `m = 0`, any box `B ⊆ ℤ_L^d` has zero count variance under both
`wakeStationaryLaw` and `torusFreeChainLaw`, explaining why `0 < ζ` and `L ≥ L₀` (`1 ≤ ⌊ζ L^d⌋`)
are needed in the subcritical `Θ` lower bounds. -/
theorem torusBoxVariance_zero_eq_zero (d L : ℕ) [NeZero d] [NeZero L] {lam : ℝ} (hlam : 0 < lam)
    (B : Finset (Fin d → ZMod L)) :
    torusBoxVariance B (wakeStationaryLaw d L lam 0) = 0 ∧
      torusBoxVariance B (torusFreeChainLaw d L lam 0) = 0 := by
  have : IsProbabilityMeasure (wakeStationaryLaw d L lam 0) :=
    isProbabilityMeasure_wakeStationaryLaw d L hlam (Nat.zero_le _)
  have : IsProbabilityMeasure (torusFreeChainLaw d L lam 0) :=
    isProbabilityMeasure_torusFreeChainLaw d L lam 0
  refine ⟨variance_eq_zero_of_ae_eq_const (0 : ℝ) ?_,
    variance_eq_zero_of_ae_eq_const (0 : ℝ) ?_⟩
  · rw [ae_iff, wakeStationaryLaw_def, measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    have h0 : torusBoxCount B χ.1 = 0 := Nat.eq_zero_of_le_zero
      ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))).trans_eq χ.2)
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem, mul_zero]; simp [h0]
  · rw [ae_iff, torusFreeChainLaw_def,
      Measure.map_apply (measurable_freeChainTrajectory _ 0) MeasurableSet.of_discrete]
    simp [torusBoxCount_def]

private lemma pred_oneDim_ssubset_univ {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    (fun _ : Fin 1 ↦ ((L - 1 : ℕ) : ZMod L)) ∉ torusBox 1 L (fun _ ↦ L - 1) ∧
      (Finset.univ : Finset (Fin 1 → ZMod L)) =
        insert (fun _ : Fin 1 ↦ ((L - 1 : ℕ) : ZMod L)) (torusBox 1 L (fun _ ↦ L - 1)) := by
  let p : Fin 1 → ZMod L := fun _ ↦ ((L - 1 : ℕ) : ZMod L)
  have hp_not : p ∉ torusBox 1 L (fun _ ↦ L - 1) := by
    intro hp
    have hlt := (mem_torusBox_iff_val (fun _ ↦ Nat.sub_le L 1)).mp hp 0
    have hval : (p 0).val = L - 1 := ZMod.val_cast_of_lt (by omega)
    omega
  refine ⟨hp_not, ?_⟩
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
  by_cases hxp : x 0 = p 0
  · left; ext i; rw [Fin.eq_zero i]; exact hxp
  · right; refine (mem_torusBox_iff_val (fun _ ↦ Nat.sub_le L 1)).mpr fun i ↦ ?_
    rw [Fin.eq_zero i]
    have hlt : (x 0).val < L := ZMod.val_lt (x 0)
    have hne : (x 0).val ≠ L - 1 := fun hval ↦ hxp (by
      have hx : ((x 0).val : ZMod L) = x 0 := ZMod.natCast_zmod_val (x 0)
      rw [← hx, hval])
    omega

private lemma torusBoxVariance_pred_oneDim_le_of_ae_count {L : ℕ} [NeZero L] (hL : 2 ≤ L) (m : ℕ)
    {μ : Measure ((Fin 1 → ZMod L) → Bool)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ φ ∂μ, freeConfigCount φ = m) :
    torusBoxVariance (torusBox 1 L (fun _ ↦ L - 1)) μ ≤ 1 / 4 := by
  let B := torusBox 1 L (fun _ ↦ L - 1)
  let p : Fin 1 → ZMod L := fun _ ↦ ((L - 1 : ℕ) : ZMod L)
  obtain ⟨hp_not, huniv⟩ := pred_oneDim_ssubset_univ hL
  have hcount : ∀ φ : (Fin 1 → ZMod L) → Bool,
      (torusBoxCount B φ : ℝ) + (if φ p then (1 : ℝ) else 0) = (freeConfigCount φ : ℝ) := fun φ ↦ by
    have hnat : freeConfigCount φ = torusBoxCount B φ + (if φ p then 1 else 0) := by
      rw [← torusBoxCount_univ, torusBoxCount_def, huniv, Finset.filter_insert]
      cases hfp : φ p
      · simp [torusBoxCount_def, B]
      · simp only [↓reduceIte,
          Finset.card_insert_of_notMem fun hm ↦ hp_not (Finset.mem_filter.mp hm).1]
        rfl
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
    cases hfp : φ p <;> simp_all [Nat.cast_add]
  let X : ((Fin 1 → ZMod L) → Bool) → ℝ := fun φ ↦ if φ p then 1 else 0
  have hX_meas : Measurable X :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (measurable_pi_apply p)
  have hcongr : (fun φ ↦ (torusBoxCount B φ : ℝ)) =ᵐ[μ] fun φ ↦ (m : ℝ) - X φ := by
    filter_upwards [hμ] with φ hφ
    have hc := hcount φ
    rw [hφ] at hc
    dsimp [X] at *; linarith
  have hpop := ProbabilityTheory.variance_le_sq_of_bounded (μ := μ) (a := 0) (b := 1)
    (Eventually.of_forall fun φ ↦ by dsimp [X]; split_ifs <;> constructor <;> norm_num)
    hX_meas.aemeasurable
  rw [torusBoxVariance_def, ProbabilityTheory.variance_congr hcongr,
    ProbabilityTheory.variance_const_sub hX_meas.aestronglyMeasurable (m : ℝ)]
  exact hpop.trans_eq (by norm_num)

/-- **Strict-subbox counterexample bound** (Sections 8.2–8.3): for `d = 1` and `L ≥ 2`, the strict
sub-box `B = [0, L - 2] ⊂neq ℤ_L` has cardinality `L - 1`, yet under both `wakeStationaryLaw` and
`torusFreeChainLaw` (`0 < lam`, `m ≤ L`), global particle conservation forces `Var(|·|_B) ≤ 1 / 4`
uniformly in `L`. -/
theorem torusBoxVariance_pred_oneDim_le_quarter (L : ℕ) [NeZero L] (hL : 2 ≤ L) {lam : ℝ}
    (hlam : 0 < lam) {m : ℕ} (hm : m ≤ L) :
    let B := torusBox 1 L (fun _ ↦ L - 1)
    B ⊂ Finset.univ ∧ B.card = L - 1 ∧
      torusBoxVariance B (wakeStationaryLaw 1 L lam m) ≤ 1 / 4 ∧
      torusBoxVariance B (torusFreeChainLaw 1 L lam m) ≤ 1 / 4 := by
  obtain ⟨hp_not, _⟩ := pred_oneDim_ssubset_univ hL
  have hssub : torusBox 1 L (fun _ ↦ L - 1) ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun heq ↦
    hp_not (heq.symm ▸ Finset.mem_univ _)
  have hcard : (torusBox 1 L (fun _ ↦ L - 1)).card = L - 1 := by
    rw [card_torusBox 1 L (fun _ ↦ Nat.sub_le L 1), Finset.prod_const, Finset.card_fin, pow_one]
  have _ := isProbabilityMeasure_wakeStationaryLaw 1 L hlam (m := m) (by simpa [pow_one] using hm)
  have _ := isProbabilityMeasure_torusFreeChainLaw 1 L lam m
  refine ⟨hssub, hcard, ?_, ?_⟩
  · exact torusBoxVariance_pred_oneDim_le_of_ae_count hL m
      (ae_freeConfigCount_eq_wakeStationaryLaw 1 L hlam (by simpa [pow_one] using hm))
  · exact torusBoxVariance_pred_oneDim_le_of_ae_count hL m
      (ae_freeConfigCount_eq_torusFreeChainLaw 1 L hlam (by simpa [pow_one] using hm))

/-- **Erratum disproof for unrestricted box sizes** (Section 8.2 Conjecture 27
`\label{c:hyperunif_free}` / `\label{c.hyperfree}` and Section 8.3 Question 28
`\label{q.hyperwake}`): without keeping `|B|` bounded away from `L^d` (such as
`2 * ∏ ℓ_i ≤ L^d`), even restricting to strict sub-boxes `1 ≤ ℓ i < L` falsifies the
`Θ(∏ ℓ_i)` variance lower bound in `d = 1` for every `lam > 0` and `ζ ≤ 1`. -/
theorem not_unrestricted_subbox_linear_lower_bound {lam ζ : ℝ} (hlam : 0 < lam)
    (hζ1 : ζ ≤ 1) :
    (¬ ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L →
      ∀ ℓ : Fin 1 → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i < L) →
        c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox 1 L ℓ)
          (torusFreeChainLaw 1 L lam ⌊ζ * ((L : ℝ) ^ 1)⌋₊)) ∧
    (¬ ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L →
      ∀ ℓ : Fin 1 → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i < L) →
        c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox 1 L ℓ)
          (wakeStationaryLaw 1 L lam ⌊ζ * ((L : ℝ) ^ 1)⌋₊)) := by
  have hcontra : ∀ (law : ∀ (L : ℕ) [NeZero L], ℕ → Measure ((Fin 1 → ZMod L) → Bool)),
      (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ m ≤ L,
        torusBoxVariance (torusBox 1 L (fun _ ↦ L - 1)) (law L m) ≤ 1 / 4) →
      ¬ ∃ (c : ℝ) (L₀ : ℕ), 0 < c ∧ ∀ (L : ℕ) [NeZero L], max L₀ 2 ≤ L →
        ∀ ℓ : Fin 1 → ℕ, (∀ i, 1 ≤ ℓ i ∧ ℓ i < L) →
          c * (∏ i, (ℓ i : ℝ)) ≤ torusBoxVariance (torusBox 1 L ℓ)
            (law L ⌊ζ * ((L : ℝ) ^ 1)⌋₊) := by
    intro law hle ⟨c, L₀, hc, hbound⟩
    let L : ℕ := max (max L₀ 2) (Nat.ceil (1 / (4 * c)) + 2)
    have hL2 : 2 ≤ L := (le_max_right L₀ 2).trans (le_max_left _ _)
    have : NeZero L := ⟨by omega⟩
    have hm : ⌊ζ * ((L : ℝ) ^ 1)⌋₊ ≤ L := by
      refine Nat.floor_le_of_le ?_
      rw [pow_one]
      exact mul_le_of_le_one_left (Nat.cast_nonneg L) hζ1
    have hvar := hbound L (le_max_left _ _) (fun _ ↦ L - 1) (fun _ ↦ ⟨by omega, by omega⟩)
    have hupper := hle L hL2 ⌊ζ * ((L : ℝ) ^ 1)⌋₊ hm
    have hL_ceil : Nat.ceil (1 / (4 * c)) + 1 ≤ L - 1 := by
      have h : Nat.ceil (1 / (4 * c)) + 2 ≤ L := le_max_right _ _
      omega
    have hcast_lt : (Nat.ceil (1 / (4 * c)) : ℝ) < ((L - 1 : ℕ) : ℝ) := by
      have h1 : ((Nat.ceil (1 / (4 * c)) + 1 : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hL_ceil
      rw [Nat.cast_add, Nat.cast_one] at h1; linarith
    have hinv_lt : 1 / (4 * c) < ((L - 1 : ℕ) : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) hcast_lt
    have hprod_gt : 1 / 4 < c * (∏ _ : Fin 1, ((L - 1 : ℕ) : ℝ)) := by
      rw [Finset.prod_const, Finset.card_fin, pow_one]
      calc 1 / 4 = c * (1 / (4 * c)) := by field_simp [hc.ne']
        _ < c * ((L - 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left hinv_lt hc
    linarith [hvar, hupper, hprod_gt]
  exact ⟨hcontra (fun L _ m ↦ torusFreeChainLaw 1 L lam m)
      (fun L _ hL m hm ↦ (torusBoxVariance_pred_oneDim_le_quarter L hL hlam hm).2.2.2),
    hcontra (fun L _ m ↦ wakeStationaryLaw 1 L lam m)
      (fun L _ hL m hm ↦ (torusBoxVariance_pred_oneDim_le_quarter L hL hlam hm).2.2.1)⟩
/-- **Joint intended-domain non-vacuity witness** on `d = 2, lam = 1`: verifies critical-density
bounds, wired Følner exhaustion and exact sampling, strictly positive i.i.d. cube variance (`4` at
`L = 4, p = 1 / 2`), strict subbox `torusBox 2 2 ![1, 2]` geometry, nontriviality of
`FixedCountConfig`, strictly positive subbox variance on both wake and free chains at `m = 2`, and
zero variance on the full torus and at `m = 0` (under standard Lean axioms). -/
theorem exists_d2_hyperuniformity_witness :
    let B := torusBox 2 2 ![1, 2]
    (0 ≤ arwCriticalDensity 2 1 ∧ arwCriticalDensity 2 1 ≤ 1) ∧
      IsFolnerExhaustion 2 (latticeBox 2) ∧
      IsProbabilityMeasure (wiredExactSampleLaw (latticeBox 2 2) (latticeNeighbors 2) 1) ∧
      cubeCountVariance 2 4 (iidBernoulliLatticeLaw 2 (1 / 2)) = 4 ∧
      (B.card = 2 ∧ 2 * (∏ i : Fin 2, ![1, 2] i) ≤ 2 ^ 2 ∧ ![(0 : ZMod 2), 1] ∈ B ∧
        ![(1 : ZMod 2), 0] ∉ B ∧ torusBox 2 2 (fun _ ↦ 2) = Finset.univ) ∧
      Nontrivial (FixedCountConfig (Fin 2 → ZMod 2) 2) ∧
      IsProbabilityMeasure (wakeStationaryLaw 2 2 1 2) ∧
      IsProbabilityMeasure (torusFreeChainLaw 2 2 1 2) ∧
      (0 < torusBoxVariance B (wakeStationaryLaw 2 2 1 2) ∧
        0 < torusBoxVariance B (torusFreeChainLaw 2 2 1 2)) ∧
      (torusBoxVariance Finset.univ (wakeStationaryLaw 2 2 1 2) = 0 ∧
        torusBoxVariance Finset.univ (torusFreeChainLaw 2 2 1 2) = 0) ∧
      (torusBoxVariance B (wakeStationaryLaw 2 2 1 0) = 0 ∧
        torusBoxVariance B (torusFreeChainLaw 2 2 1 0) = 0) := by
  let B := torusBox 2 2 ![1, 2]
  have hB_card : B.card = 2 := by
    rw [card_torusBox 2 2 (fun i ↦ by fin_cases i <;> decide)]; simp [Fin.prod_univ_two]
  have hB_mem_iff : ∀ x : Fin 2 → ZMod 2, x ∈ B ↔ x 0 = 0 := fun x ↦ by
    rw [mem_torusBox_iff_val (fun i ↦ by fin_cases i <;> decide), Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ZMod.val_lt, and_true, Nat.lt_one_iff,
      ZMod.val_eq_zero]
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by simp [ZMod.card]
  have hrow_cnt (a : ZMod 2) :
      freeConfigCount (fun x : Fin 2 → ZMod 2 ↦ decide (x 0 = a)) = 2 := by
    have hset : (Finset.univ.filter fun x : Fin 2 → ZMod 2 ↦ decide (x 0 = a) = true) =
        {![a, 0], ![a, 1]} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h0 ↦ ?_, by rintro (rfl | rfl) <;> rfl⟩
      rcases zmod2_eq_zero_or_one (x 1) with h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; ext i; fin_cases i <;> simp [h0, h1]
    rw [freeConfigCount_def, hset, Finset.card_pair fun h ↦ zero_ne_one (congrFun h 1)]
  let c₁ : FixedCountConfig (Fin 2 → ZMod 2) 2 := ⟨fun x ↦ decide (x 0 = 0), hrow_cnt 0⟩
  let c₂ : FixedCountConfig (Fin 2 → ZMod 2) 2 := ⟨fun x ↦ decide (x 0 = 1), hrow_cnt 1⟩
  have hB_c₁ : torusBoxCount B c₁.1 = 2 := by
    rw [torusBoxCount_def, Finset.filter_eq_self.mpr fun x hx ↦ by
      simp [c₁, (hB_mem_iff x).mp hx], hB_card]
  have hB_c₂ : torusBoxCount B c₂.1 = 0 := by
    rw [torusBoxCount_def, Finset.filter_eq_empty_iff.mpr fun x hx ↦ by
      simp [c₂, (hB_mem_iff x).mp hx], Finset.card_empty]
  have hprob_w : IsProbabilityMeasure (wakeStationaryLaw 2 2 1 2) :=
    isProbabilityMeasure_wakeStationaryLaw 2 2 one_pos (by norm_num)
  have hprob_f : IsProbabilityMeasure (torusFreeChainLaw 2 2 1 2) :=
    isProbabilityMeasure_torusFreeChainLaw 2 2 1 2
  have hw_pos : ∀ c : FixedCountConfig (Fin 2 → ZMod 2) 2, wakeStationaryLaw 2 2 1 2 {c.1} ≠ 0 :=
    fun c ↦ (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (wakeStationaryVec_pos
      (torusNeighbors_nonempty 2 2) (isAdjConnected_torusNeighbors 2 2) one_pos
      (by rw [hcard]; norm_num) c)) (by
      rw [wakeStationaryLaw_def, measure_finset_sum_apply]
      calc ENNReal.ofReal (wakeStationaryVec (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2 c)
          = (ENNReal.ofReal (wakeStationaryVec (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2 c) •
              Measure.dirac c.1) {c.1} := by simp
        _ ≤ ∑ χ : FixedCountConfig (Fin 2 → ZMod 2) 2, (ENNReal.ofReal (wakeStationaryVec
              (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2 χ) • Measure.dirac χ.1) {c.1} :=
            Finset.single_le_sum (f := fun χ : FixedCountConfig (Fin 2 → ZMod 2) 2 ↦
              (ENNReal.ofReal (wakeStationaryVec (Fin 2 → ZMod 2) (torusNeighbors 2 2) 1 2 χ) •
                Measure.dirac χ.1) {c.1}) (fun _ _ ↦ by simp) (Finset.mem_univ c))).ne'
  have hf_pos : ∀ c : FixedCountConfig (Fin 2 → ZMod 2) 2, torusFreeChainLaw 2 2 1 2 {c.1} ≠ 0 :=
    fun c ↦ by
    let v : Fin 2 → Fin 2 → ZMod 2 := fun _ ↦ 0
    let η : (Fin 2 → ZMod 2) → ℕ := fun x ↦ (Finset.univ.filter fun j : Fin 2 ↦ v j = x).card
    have hη_sum : ∑ x : Fin 2 → ZMod 2, η x = 2 := by
      simp_rw [η, Finset.card_filter]; rw [Finset.sum_comm]; simp
    have hsleep_pos : 0 < torusSleepLaw 2 2 1 η {c.1} := by
      have hm_dec : Measurable (fun (ω : ARWStack (Fin 2 → ZMod 2)) (x : Fin 2 → ZMod 2) ↦
          decide (sleepField Finset.univ η ω x = 1)) := Measurable.of_eval fun x ↦
        (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp
          (measurable_sleepField Finset.univ η x)
      refine lt_of_lt_of_le (measure_sleepField_univ_eq_pos (torusNeighbors_nonempty 2 2)
        (isAdjConnected_torusNeighbors 2 2) one_pos η (Finset.univ.filter fun x ↦ c.1 x = true)
        (hη_sum.trans c.2.symm)) ?_
      rw [torusSleepLaw_def, Measure.map_apply hm_dec (measurableSet_singleton c.1)]
      refine measure_mono fun ω hω ↦ ?_; ext x; cases hcx : c.1 x
      · rw [decide_eq_false_iff_not]; intro h1
        have hm := Finset.mem_filter.mp ((hω.2 x).mp h1); simp [hcx] at hm
      · rw [decide_eq_true_eq]
        exact (hω.2 x).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩)
    have hterm : ((2 ^ 2 : ℝ≥0∞) ^ 2)⁻¹ * torusSleepLaw 2 2 1 η {c.1} ≤
        torusFreeChainLaw 2 2 1 2 {c.1} := by
      rw [torusFreeChainLaw_eq_average_torusSleepLaw 2 2 one_pos (by norm_num),
        measure_finset_sum_apply]
      exact Finset.single_le_sum (f := fun w : Fin 2 → Fin 2 → ZMod 2 ↦
          (((2 ^ 2 : ℝ≥0∞) ^ 2)⁻¹ • torusSleepLaw 2 2 1
            (fun x ↦ (Finset.univ.filter fun j ↦ w j = x).card)) {c.1})
        (fun _ _ ↦ by simp) (Finset.mem_univ v)
    exact (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr
      (ENNReal.pow_ne_top (by norm_num))) hsleep_pos.ne') hterm).ne'
  have hne_val : (torusBoxCount B c₁.1 : ℝ) ≠ (torusBoxCount B c₂.1 : ℝ) := by simp [hB_c₁, hB_c₂]
  refine ⟨arwCriticalDensity_dim_le_two_bounds le_rfl 1, isFolnerExhaustion_latticeBox 2,
    isProbabilityMeasure_wiredExactSampleLaw (latticeBox 2 2) (latticeNeighbors_nonempty 2) 1, ?_,
    ⟨hB_card, by simp [Fin.prod_univ_two], (hB_mem_iff _).mpr rfl,
      fun h ↦ one_ne_zero ((hB_mem_iff _).mp h), torusBox_full 2 2⟩,
    nontrivial_fixedCountConfig (by norm_num) (by rw [hcard]; norm_num), hprob_w, hprob_f,
    ⟨variance_pos_of_two_points (memLp_torusBoxCount B _) (hw_pos c₁) (hw_pos c₂) hne_val,
      variance_pos_of_two_points (memLp_torusBoxCount B _) (hf_pos c₁) (hf_pos c₂) hne_val⟩,
    torusBoxVariance_univ_eq_zero 2 2 one_pos (by norm_num),
    torusBoxVariance_zero_eq_zero 2 2 one_pos B⟩
  rw [cubeCountVariance_iidBernoulliLatticeLaw _ _ (by norm_num) (by norm_num)]; norm_num

end Section8_3

end Papers.arxiv_2306_01698
