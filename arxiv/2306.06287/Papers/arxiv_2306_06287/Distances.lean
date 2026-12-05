module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.BallGaussGreen
public import PaperLib.Analysis.Convex.MobilityPerspective
public import Papers.arxiv_2306_06287.GradientFlows

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reaction-Diffusion Metric Distances, Joint Convexity, and Energy Balances (§2.1, Tables 1–2)

Formalization of §2.1 velocity-form and momentum-form reaction-diffusion optimal-transport metric
distances (`scalarDistSq`, `scalarDistMomentumSq`, `scalarDistSq_eq_momentum`, `systemDistSq`),
joint convexity of momentum integrands, Table 1–2 energy densities (`convexOn_powerDensity`,
`strictConvexOn_powerDensity`, `convexOn_tablePowerDensity`, `convexOn_entropyDensity`,
`strictConvexOn_entropyDensity`), mobility–Hessian balances (`mobilityBalance_entropy`,
`mobilityBalance_power`), concave mobility averages (`concaveOn_rpow_mobility`,
`concaveOn_arithMean`, `concaveOn_geomMean`, `concaveOn_harmonicHalfMean`,
`concaveOn_logarithmicMean_pairwise`, `concaveOn_logarithmicMean_one`), and the Gauss–Green
unit-ball witness (`exists_ball_gradientFlow_and_distance_witness`) from `arXiv:2306.06287`,
under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric PaperLib.MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih => simp [Finset.sum_insert hat, EReal.coe_add, ih]

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ S (f i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hS
  | @insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 4. Scalar & System Metric Distances (`\eqref{DisZ}` ↔ `\eqref{DisM}`, `\eqref{DisS}`) -/

section MetricDistances

section
variable {d : ℕ} (V₁ V₂ : ℝ → ℝ) (ρ : ℝ) (v₁ : EuclideanSpace ℝ (Fin d)) (v₂ : ℝ)

/-- Pointwise kinetic cost $\|v_1\|^2 V_1(\rho) + |v_2|^2 V_2(\rho)$. -/
def scalarKineticCost : ℝ := ‖v₁‖ ^ 2 * V₁ ρ + |v₂| ^ 2 * V₂ ρ

/-- Definitional unfolding of `scalarKineticCost`. -/
theorem scalarKineticCost_def : scalarKineticCost V₁ V₂ ρ v₁ v₂ =
    ‖v₁‖ ^ 2 * V₁ ρ + |v₂| ^ 2 * V₂ ρ := rfl

/-- Pointwise evaluation of `scalarKineticCost`. -/
@[simp, grind =] theorem scalarKineticCost_apply : scalarKineticCost V₁ V₂ ρ v₁ v₂ =
    ‖v₁‖ ^ 2 * V₁ ρ + |v₂| ^ 2 * V₂ ρ := rfl
end

/-- Nonnegativity of `scalarKineticCost` when `0 ≤ V₁ ρ` and `0 ≤ V₂ ρ`. -/
theorem scalarKineticCost_nonneg {d : ℕ} {V₁ V₂ : ℝ → ℝ} {ρ : ℝ}
    (h₁ : 0 ≤ V₁ ρ) (h₂ : 0 ≤ V₂ ρ) (v₁ : EuclideanSpace ℝ (Fin d)) (v₂ : ℝ) :
    0 ≤ scalarKineticCost V₁ V₂ ρ v₁ v₂ :=
  add_nonneg (mul_nonneg (sq_nonneg _) h₁) (mul_nonneg (sq_nonneg _) h₂)

section
variable {d : ℕ} (V₁ V₂ : ℝ → ℝ) (ρ : ℝ) (m : EuclideanSpace ℝ (Fin d)) (s : ℝ)

/-- Extended scalar momentum integrand via `Convex.mobilityPerspective`. -/
def scalarMomentumIntegrand : EReal :=
  Convex.mobilityPerspective (Ici 0) V₁ m ρ + Convex.mobilityPerspective (Ici 0) V₂ s ρ

/-- Definitional unfolding of `scalarMomentumIntegrand`. -/
theorem scalarMomentumIntegrand_def : scalarMomentumIntegrand V₁ V₂ ρ m s =
    Convex.mobilityPerspective (Ici 0) V₁ m ρ + Convex.mobilityPerspective (Ici 0) V₂ s ρ := rfl

/-- Pointwise evaluation of `scalarMomentumIntegrand`. -/
@[simp, grind =] theorem scalarMomentumIntegrand_apply : scalarMomentumIntegrand V₁ V₂ ρ m s =
    Convex.mobilityPerspective (Ici 0) V₁ m ρ + Convex.mobilityPerspective (Ici 0) V₂ s ρ := rfl

/-- `scalarMomentumIntegrand` never takes the value `⊥`. -/
theorem scalarMomentumIntegrand_ne_bot : scalarMomentumIntegrand V₁ V₂ ρ m s ≠ ⊥ :=
  EReal.add_ne_bot_iff.2
    ⟨Convex.mobilityPerspective_ne_bot _ _ _ _, Convex.mobilityPerspective_ne_bot _ _ _ _⟩
end

/-- Bridge between velocity kinetic cost and momentum integrand under `m = V₁(ρ) • v₁`,
`s = V₂(ρ) * v₂`. -/
theorem scalarMomentumIntegrand_of_velocity {d : ℕ} {V₁ V₂ : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h₁ : 0 ≤ V₁ ρ) (h₂ : 0 ≤ V₂ ρ) (v₁ : EuclideanSpace ℝ (Fin d)) (v₂ : ℝ) :
    scalarMomentumIntegrand V₁ V₂ ρ (V₁ ρ • v₁) (V₂ ρ * v₂) =
      ((scalarKineticCost V₁ V₂ ρ v₁ v₂ : ℝ) : EReal) := by
  rw [scalarMomentumIntegrand_apply, Convex.mobilityPerspective_of_mem _ _ (mem_Ici.mpr hρ),
    Convex.mobilityPerspective_of_mem _ _ (mem_Ici.mpr hρ), scalarKineticCost_apply, EReal.coe_add]
  congr 1
  · rcases eq_or_lt_of_le h₁ with h10 | h1p
    · rw [← h10]; simp
    · rw [Convex.vectorPerspective_of_pos _ h1p, EReal.coe_eq_coe_iff, norm_smul,
        Real.norm_of_nonneg h₁, mul_pow]; field_simp [h1p.ne']
  · rcases eq_or_lt_of_le h₂ with h20 | h2p
    · rw [← h20]; simp
    · rw [Convex.vectorPerspective_of_pos _ h2p, EReal.coe_eq_coe_iff, Real.norm_eq_abs,
        sq_abs, mul_pow, sq_abs]; field_simp [h2p.ne']

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact EReal.add_ne_bot_iff.2 ⟨hbot a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_le_coe {ι : Type*} (s : Finset ι) {f : ι → EReal} {z : ℝ}
    (hbot : ∀ i ∈ s, f i ≠ ⊥) (hle : ∑ i ∈ s, f i ≤ (z : EReal)) :
    (∀ i ∈ s, f i ≠ ⊤) ∧ ∑ i ∈ s, (f i).toReal ≤ z := by
  classical
  have htop : ∀ i ∈ s, f i ≠ ⊤ := fun i hi hti ↦ by
    have hnb := finset_sum_ne_bot (s.erase i) fun j hj ↦ hbot j (Finset.mem_of_mem_erase hj)
    rw [← Finset.add_sum_erase s f hi, hti, EReal.top_add_of_ne_bot hnb] at hle
    exact (lt_of_le_of_lt hle (EReal.coe_lt_top z)).ne rfl
  refine ⟨htop, ?_⟩
  rw [← EReal.coe_le_coe_iff, ereal_coe_finset_sum]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i hi ↦
    EReal.coe_toReal (htop i hi) (hbot i hi))) hle

private lemma ereal_add_le_coe_unpack {a b : EReal} {z : ℝ} (ha : a ≠ ⊥) (hb : b ≠ ⊥)
    (hle : a + b ≤ (z : EReal)) : a ≠ ⊤ ∧ b ≠ ⊤ ∧ a.toReal + b.toReal ≤ z := by
  have hta : a ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot hb] at hle
    exact (lt_of_le_of_lt hle (EReal.coe_lt_top z)).ne rfl
  have htb : b ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot ha] at hle
    exact (lt_of_le_of_lt hle (EReal.coe_lt_top z)).ne rfl
  refine ⟨hta, htb, ?_⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hta ha, EReal.coe_toReal htb hb]
  exact hle

/-- Joint convexity of the epigraph of `scalarMomentumIntegrand` when `V₁, V₂` are concave on
`[0, ∞)`. -/
theorem convex_epigraph_scalarMomentumIntegrand {d : ℕ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici 0) V₁) (hV₂ : ConcaveOn ℝ (Ici 0) V₂) :
    Convex ℝ {q : ((EuclideanSpace ℝ (Fin d) × ℝ) × ℝ) × ℝ |
      scalarMomentumIntegrand V₁ V₂ q.1.2 q.1.1.1 q.1.1.2 ≤ q.2} := by
  rintro ⟨⟨⟨m₁, s₁⟩, ρ₁⟩, z₁⟩ hz₁ ⟨⟨⟨m₂, s₂⟩, ρ₂⟩, z₂⟩ hz₂ a b ha hb hab
  simp only [mem_ofPred_eq, scalarMomentumIntegrand_apply] at hz₁ hz₂ ⊢
  obtain ⟨ht11, ht12, hr1⟩ := ereal_add_le_coe_unpack
    (Convex.mobilityPerspective_ne_bot _ _ _ _) (Convex.mobilityPerspective_ne_bot _ _ _ _) hz₁
  obtain ⟨ht21, ht22, hr2⟩ := ereal_add_le_coe_unpack
    (Convex.mobilityPerspective_ne_bot _ _ _ _) (Convex.mobilityPerspective_ne_bot _ _ _ _) hz₂
  have hepi1 := Convex.convex_epigraph_mobilityPerspective hV₁
    (x := ((m₁, ρ₁), (Convex.mobilityPerspective (Ici 0) V₁ m₁ ρ₁).toReal))
    (EReal.coe_toReal ht11 (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le
    (y := ((m₂, ρ₂), (Convex.mobilityPerspective (Ici 0) V₁ m₂ ρ₂).toReal))
    (EReal.coe_toReal ht21 (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le ha hb hab
  have hepi2 := Convex.convex_epigraph_mobilityPerspective hV₂
    (x := ((s₁, ρ₁), (Convex.mobilityPerspective (Ici 0) V₂ s₁ ρ₁).toReal))
    (EReal.coe_toReal ht12 (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le
    (y := ((s₂, ρ₂), (Convex.mobilityPerspective (Ici 0) V₂ s₂ ρ₂).toReal))
    (EReal.coe_toReal ht22 (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hepi1 hepi2 ⊢
  refine (add_le_add hepi1 hepi2).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith

/-- Pointwise joint convexity of the real-valued momentum cost on `ℝ^d × ℝ × [0, ∞)` when
`0 < V₁, V₂` on `[0, ∞)`. -/
theorem convexOn_scalarMomentumIntegrand_pos {d : ℕ} {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ConcaveOn ℝ (Ici 0) V₁) (hV₁_pos : ∀ r ∈ Ici 0, 0 < V₁ r)
    (hV₂ : ConcaveOn ℝ (Ici 0) V₂) (hV₂_pos : ∀ r ∈ Ici 0, 0 < V₂ r) :
    ConvexOn ℝ (univ ×ˢ (univ ×ˢ Ici (0 : ℝ)))
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦
        ‖q.1‖ ^ 2 / V₁ q.2.2 + |q.2.1| ^ 2 / V₂ q.2.2) := by
  let L₁ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    ⟨⟨fun q ↦ (q.1, q.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let L₂ : EuclideanSpace ℝ (Fin d) × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    ⟨⟨fun q ↦ (q.2.1, q.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hS : Convex ℝ (univ ×ˢ (univ ×ˢ Ici (0 : ℝ))) :=
    (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))).prod
      ((convex_univ (𝕜 := ℝ) (E := ℝ)).prod (convex_Ici 0))
  have hc₁ := ((Convex.convexOn_norm_sq_div hV₁ hV₁_pos).comp_linearMap L₁).subset
    (s := univ ×ˢ (univ ×ˢ Ici (0 : ℝ))) (t := L₁ ⁻¹' (univ ×ˢ Ici 0))
    (fun q hq ↦ ⟨mem_univ _, hq.2.2⟩) hS
  have hc₂ : ConvexOn ℝ (univ ×ˢ (univ ×ˢ Ici (0 : ℝ)))
      (fun q : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦ |q.2.1| ^ 2 / V₂ q.2.2) :=
    (((Convex.convexOn_norm_sq_div hV₂ hV₂_pos).comp_linearMap L₂).subset
      (s := univ ×ˢ (univ ×ˢ Ici (0 : ℝ))) (t := L₂ ⁻¹' (univ ×ˢ Ici 0))
      (fun q hq ↦ ⟨mem_univ _, hq.2.2⟩) hS).congr fun _ _ ↦ by simp [L₂, Real.norm_eq_abs]
  exact hc₁.add hc₂

section
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (V₁ V₂ : ℝ → ℝ) (T : ℝ) (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (v₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Admissibility predicate for velocity-form scalar optimal transport paths in `\eqref{DisZ}`. -/
def IsScalarVelocityAdmissible : Prop :=
  0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧
    ContDiff ℝ 1 (Function.uncurry ρ) ∧ ContDiff ℝ 1 (Function.uncurry v₁) ∧
    ContDiff ℝ 1 (Function.uncurry v₂) ∧ (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun s ↦ ρ s x) t +
      fderivDivergence (fun y ↦ V₁ (ρ t y) • v₁ t y) x = V₂ (ρ t x) * v₂ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪V₁ (ρ t x) • v₁ t x, D.outwardNormal x⟫_ℝ = 0) ∧
    (∀ x ∈ Ω, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x)

/-- Definitional unfolding of `IsScalarVelocityAdmissible`. -/
theorem isScalarVelocityAdmissible_def : IsScalarVelocityAdmissible Ω D V₁ V₂ T ρ₀ ρ₁ ρ v₁ v₂ =
    (0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 1 (Function.uncurry ρ) ∧
      ContDiff ℝ 1 (Function.uncurry v₁) ∧ ContDiff ℝ 1 (Function.uncurry v₂) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun s ↦ ρ s x) t +
        fderivDivergence (fun y ↦ V₁ (ρ t y) • v₁ t y) x = V₂ (ρ t x) * v₂ t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪V₁ (ρ t x) • v₁ t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ x ∈ Ω, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x)) := rfl
end

/-- Characterization of `IsScalarVelocityAdmissible`. -/
@[simp, grind =] theorem isScalarVelocityAdmissible_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d} {V₁ V₂ : ℝ → ℝ} {T : ℝ}
    {ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsScalarVelocityAdmissible Ω D V₁ V₂ T ρ₀ ρ₁ ρ v₁ v₂ ↔
      0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 1 (Function.uncurry ρ) ∧
        ContDiff ℝ 1 (Function.uncurry v₁) ∧ ContDiff ℝ 1 (Function.uncurry v₂) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun s ↦ ρ s x) t +
          fderivDivergence (fun y ↦ V₁ (ρ t y) • v₁ t y) x = V₂ (ρ t x) * v₂ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪V₁ (ρ t x) • v₁ t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x) := Iff.rfl

section
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d) (T : ℝ)
  (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Admissibility predicate for momentum-form scalar optimal transport paths in `\eqref{DisM}`. -/
def IsScalarMomentumAdmissible : Prop :=
  0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 1 (Function.uncurry ρ) ∧
    ContDiff ℝ 1 (Function.uncurry m) ∧ ContDiff ℝ 1 (Function.uncurry s) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x = s t x) ∧
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
    (∀ x ∈ Ω, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x)

/-- Definitional unfolding of `IsScalarMomentumAdmissible`. -/
theorem isScalarMomentumAdmissible_def : IsScalarMomentumAdmissible Ω D T ρ₀ ρ₁ ρ m s =
    (0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 1 (Function.uncurry ρ) ∧
      ContDiff ℝ 1 (Function.uncurry m) ∧ ContDiff ℝ 1 (Function.uncurry s) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x = s t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ x ∈ Ω, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x)) := rfl
end

/-- Characterization of `IsScalarMomentumAdmissible`. -/
@[simp, grind =] theorem isScalarMomentumAdmissible_iff {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d} {T : ℝ}
    {ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsScalarMomentumAdmissible Ω D T ρ₀ ρ₁ ρ m s ↔
      0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧ ContDiff ℝ 1 (Function.uncurry ρ) ∧
        ContDiff ℝ 1 (Function.uncurry m) ∧ ContDiff ℝ 1 (Function.uncurry s) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x = s t x) ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ x ∈ Ω, ρ 0 x = ρ₀ x ∧ ρ T x = ρ₁ x) := Iff.rfl

section
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (V₁ V₂ : ℝ → ℝ) (T : ℝ) (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Squared scalar reaction-diffusion metric distance in velocity form `\eqref{DisZ}`. -/
def scalarDistSq : EReal := by
  classical
  exact ⨅ ρ, ⨅ v₁, ⨅ v₂, if IsScalarVelocityAdmissible Ω D V₁ V₂ T ρ₀ ρ₁ ρ v₁ v₂ then
    ((∫ t in (0 : ℝ)..T, ∫ x in Ω, scalarKineticCost V₁ V₂ (ρ t x) (v₁ t x) (v₂ t x) : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `scalarDistSq`. -/
theorem scalarDistSq_def : scalarDistSq Ω D V₁ V₂ T ρ₀ ρ₁ = by
    classical exact ⨅ ρ, ⨅ v₁, ⨅ v₂,
      if IsScalarVelocityAdmissible Ω D V₁ V₂ T ρ₀ ρ₁ ρ v₁ v₂ then ((∫ t in (0 : ℝ)..T,
        ∫ x in Ω, scalarKineticCost V₁ V₂ (ρ t x) (v₁ t x) (v₂ t x) : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation formula for `scalarDistSq`. -/
@[simp, grind =] theorem scalarDistSq_apply : scalarDistSq Ω D V₁ V₂ T ρ₀ ρ₁ = by
    classical exact ⨅ ρ, ⨅ v₁, ⨅ v₂,
      if IsScalarVelocityAdmissible Ω D V₁ V₂ T ρ₀ ρ₁ ρ v₁ v₂ then ((∫ t in (0 : ℝ)..T,
        ∫ x in Ω, scalarKineticCost V₁ V₂ (ρ t x) (v₁ t x) (v₂ t x) : ℝ) : EReal) else ⊤ := rfl

/-- Squared scalar reaction-diffusion metric distance in convex momentum form `\eqref{DisM}`. -/
def scalarDistMomentumSq : EReal := by
  classical
  exact ⨅ ρ, ⨅ m, ⨅ s, if IsScalarMomentumAdmissible Ω D T ρ₀ ρ₁ ρ m s ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x) ≠ ⊤) then
    ((∫ t in (0 : ℝ)..T,
      ∫ x in Ω, (scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x)).toReal : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `scalarDistMomentumSq`. -/
theorem scalarDistMomentumSq_def : scalarDistMomentumSq Ω D V₁ V₂ T ρ₀ ρ₁ = by
    classical exact ⨅ ρ, ⨅ m, ⨅ s, if IsScalarMomentumAdmissible Ω D T ρ₀ ρ₁ ρ m s ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x) ≠ ⊤) then
      ((∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x)).toReal : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation formula for `scalarDistMomentumSq`. -/
@[simp, grind =] theorem scalarDistMomentumSq_apply : scalarDistMomentumSq Ω D V₁ V₂ T ρ₀ ρ₁ = by
    classical exact ⨅ ρ, ⨅ m, ⨅ s, if IsScalarMomentumAdmissible Ω D T ρ₀ ρ₁ ρ m s ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x) ≠ ⊤) then
      ((∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x)).toReal : ℝ) : EReal) else ⊤ := rfl
end

/-- Equivalence of `\eqref{DisZ}` and `\eqref{DisM}` for positive $C^1$ mobilities on
`[0, \infty)`. -/
theorem scalarDistSq_eq_momentum {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    {V₁ V₂ : ℝ → ℝ} (hV₁_cd : ContDiff ℝ 1 V₁) (hV₂_cd : ContDiff ℝ 1 V₂)
    (hV₁_pos : ∀ r ∈ Ici 0, 0 < V₁ r) (hV₂_pos : ∀ r ∈ Ici 0, 0 < V₂ r)
    (T : ℝ) (ρ₀ ρ₁ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarDistSq Ω D V₁ V₂ T ρ₀ ρ₁ = scalarDistMomentumSq Ω D V₁ V₂ T ρ₀ ρ₁ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [scalarDistMomentumSq_apply]
    refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ ?_
    by_cases hadm : IsScalarMomentumAdmissible Ω D T ρ₀ ρ₁ ρ m s ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x) ≠ ⊤)
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm)]
      rcases hadm with ⟨⟨hT, hD, hρ_cd, hm_cd, hs_cd, hρ_nn, hpde, hbc, hend⟩, _⟩
      let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
      let W : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
        {p | 0 < V₁ (Function.uncurry ρ p) ∧ 0 < V₂ (Function.uncurry ρ p)}
      have hKW : K ⊆ W := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
        have hcl : closure Ω ⊆ {y | 0 ≤ ρ t y} := (isClosed_Ici.preimage
          (hρ_cd.continuous.comp (continuous_const.prodMk continuous_id))).closure_subset_iff.mpr
            (hρ_nn t ht)
        exact ⟨hV₁_pos _ (hcl hx), hV₂_pos _ (hcl hx)⟩
      have hW_op : IsOpen W :=
        (isOpen_lt continuous_const (hV₁_cd.continuous.comp hρ_cd.continuous)).inter
          (isOpen_lt continuous_const (hV₂_cd.continuous.comp hρ_cd.continuous))
      obtain ⟨v₁_raw, hv₁_cd, _, _, U₁, hU₁_op, hKU₁, hU₁W, hv₁_eq⟩ :=
        exists_contDiff_eqOn_nhds_of_isCompact (isCompact_Icc.prod hΩb.isCompact_closure) hW_op hKW
          (((hV₁_cd.comp hρ_cd).contDiffOn.inv fun p (hp : p ∈ W) ↦ hp.1.ne').smul
            hm_cd.contDiffOn)
      obtain ⟨v₂_raw, hv₂_cd, _, _, U₂, _, hKU₂, hU₂W, hv₂_eq⟩ :=
        exists_contDiff_eqOn_nhds_of_isCompact (isCompact_Icc.prod hΩb.isCompact_closure) hW_op hKW
          (((hV₂_cd.comp hρ_cd).contDiffOn.inv fun p (hp : p ∈ W) ↦ hp.2.ne').mul
            hs_cd.contDiffOn)
      let v₁ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t x ↦ v₁_raw (t, x)
      let v₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ v₂_raw (t, x)
      have hm_eq : ∀ p ∈ U₁, V₁ (Function.uncurry ρ p) • v₁_raw p = Function.uncurry m p :=
        fun p hp ↦ by rw [hv₁_eq hp]; exact smul_inv_smul₀ (hU₁W hp).1.ne' _
      have hs_eq : ∀ p ∈ U₂, V₂ (Function.uncurry ρ p) * v₂_raw p = Function.uncurry s p :=
        fun p hp ↦ by
          rw [hv₂_eq hp]; simp only [Pi.inv_apply, Function.comp_apply]
          rw [← mul_assoc, mul_inv_cancel₀ (hU₂W hp).2.ne', one_mul]
      have hv_adm : IsScalarVelocityAdmissible Ω D V₁ V₂ T ρ₀ ρ₁ ρ v₁ v₂ := by
        refine ⟨hT, hD, hρ_cd, hv₁_cd, hv₂_cd, hρ_nn, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_, hend⟩
        · have hev : (fun y ↦ V₁ (ρ t y) • v₁ t y) =ᶠ[𝓝 x] m t := eventually_of_mem
            ((hU₁_op.preimage (continuous_const.prodMk continuous_id)).mem_nhds
              (hKU₁ ⟨ht, subset_closure hx⟩)) fun y hy ↦ hm_eq (t, y) hy
          have hdiv_eq : fderivDivergence (fun y ↦ V₁ (ρ t y) • v₁ t y) x =
              fderivDivergence (m t) x := by
            rw [fderivDivergence_apply, fderivDivergence_apply]
            exact Finset.sum_congr rfl fun j _ ↦ congrArg
              (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
              (Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy ↦ congrArg (fun z ↦ z j) hy))
          have hst : V₂ (ρ t x) * v₂ t x = s t x := hs_eq (t, x) (hKU₂ ⟨ht, subset_closure hx⟩)
          rw [hdiv_eq, hst, hpde t ht x hx]
        · have hmt : V₁ (ρ t x) • v₁ t x = m t x :=
            hm_eq (t, x) (hKU₁ ⟨ht, frontier_subset_closure hx⟩)
          rw [hmt, hbc t ht x hx]
      have hint_eq : (∫ t in (0 : ℝ)..T,
            ∫ x in Ω, scalarKineticCost V₁ V₂ (ρ t x) (v₁ t x) (v₂ t x)) =
          ∫ t in (0 : ℝ)..T, ∫ x in Ω,
            (scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x)).toReal :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hT.le] at ht
          refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
          have hmt : m t x = V₁ (ρ t x) • v₁ t x :=
            (hm_eq (t, x) (hKU₁ ⟨ht, subset_closure hx⟩)).symm
          have hst : s t x = V₂ (ρ t x) * v₂ t x :=
            (hs_eq (t, x) (hKU₂ ⟨ht, subset_closure hx⟩)).symm
          rw [hmt, hst, scalarMomentumIntegrand_of_velocity (hρ_nn t ht x hx)
            (hV₁_pos _ (hρ_nn t ht x hx)).le (hV₂_pos _ (hρ_nn t ht x hx)).le, EReal.toReal_coe]
      rw [scalarDistSq_apply]
      refine le_trans (iInf_le_of_le ρ (iInf_le_of_le v₁ (iInf_le _ v₂))) ?_
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hv_adm), hint_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm h)]; exact le_top
  · rw [scalarDistSq_apply]
    refine le_iInf fun ρ ↦ le_iInf fun v₁ ↦ le_iInf fun v₂ ↦ ?_
    by_cases hadm : IsScalarVelocityAdmissible Ω D V₁ V₂ T ρ₀ ρ₁ ρ v₁ v₂
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadm)]
      rcases hadm with ⟨hT, hD, hρ_cd, hv₁_cd, hv₂_cd, hρ_nn, hpde, hbc, hend⟩
      let m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun t x ↦ V₁ (ρ t x) • v₁ t x
      let s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ V₂ (ρ t x) * v₂ t x
      have hm_adm : IsScalarMomentumAdmissible Ω D T ρ₀ ρ₁ ρ m s :=
        ⟨hT, hD, hρ_cd, (hV₁_cd.comp hρ_cd).smul hv₁_cd, (hV₂_cd.comp hρ_cd).mul hv₂_cd,
          hρ_nn, hpde, hbc, hend⟩
      have hne_top : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
          scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x) ≠ ⊤ := fun t ht x hx ↦ by
        rw [scalarMomentumIntegrand_of_velocity (hρ_nn t ht x hx)
          (hV₁_pos _ (hρ_nn t ht x hx)).le (hV₂_pos _ (hρ_nn t ht x hx)).le]
        exact EReal.coe_ne_top _
      have hint_eq : (∫ t in (0 : ℝ)..T, ∫ x in Ω,
            (scalarMomentumIntegrand V₁ V₂ (ρ t x) (m t x) (s t x)).toReal) =
          ∫ t in (0 : ℝ)..T, ∫ x in Ω, scalarKineticCost V₁ V₂ (ρ t x) (v₁ t x) (v₂ t x) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hT.le] at ht
          refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
          rw [scalarMomentumIntegrand_of_velocity (hρ_nn t ht x hx)
            (hV₁_pos _ (hρ_nn t ht x hx)).le (hV₂_pos _ (hρ_nn t ht x hx)).le, EReal.toReal_coe]
      rw [scalarDistMomentumSq_apply]
      refine le_trans (iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ s))) ?_
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hm_adm, hne_top⟩), hint_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hadm h)]; exact le_top

section
variable {d M R : ℕ} (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (ρ : Fin M → ℝ) (m : Fin M → EuclideanSpace ℝ (Fin d)) (s : Fin R → ℝ)

/-- Extended system momentum integrand. -/
def systemMomentumIntegrand : EReal :=
  (∑ i : Fin M, Convex.mobilityPerspective (Ici 0) (V₁ i) (m i) (ρ i)) +
    ∑ p : Fin R, Convex.mobilityPerspective (Set.pi univ fun _ : Fin M ↦ Ici 0) (V₂ p) (s p) ρ

/-- Definitional unfolding of `systemMomentumIntegrand`. -/
theorem systemMomentumIntegrand_def : systemMomentumIntegrand V₁ V₂ ρ m s =
    (∑ i : Fin M, Convex.mobilityPerspective (Ici 0) (V₁ i) (m i) (ρ i)) +
      ∑ p : Fin R, Convex.mobilityPerspective (Set.pi univ fun _ : Fin M ↦ Ici 0)
        (V₂ p) (s p) ρ := rfl

/-- Pointwise evaluation of `systemMomentumIntegrand`. -/
@[simp, grind =] theorem systemMomentumIntegrand_apply : systemMomentumIntegrand V₁ V₂ ρ m s =
    (∑ i : Fin M, Convex.mobilityPerspective (Ici 0) (V₁ i) (m i) (ρ i)) +
      ∑ p : Fin R, Convex.mobilityPerspective (Set.pi univ fun _ : Fin M ↦ Ici 0)
        (V₂ p) (s p) ρ := rfl

/-- `systemMomentumIntegrand` never takes the value `⊥`. -/
theorem systemMomentumIntegrand_ne_bot : systemMomentumIntegrand V₁ V₂ ρ m s ≠ ⊥ :=
  EReal.add_ne_bot_iff.2
    ⟨finset_sum_ne_bot Finset.univ fun _ _ ↦ Convex.mobilityPerspective_ne_bot _ _ _ _,
     finset_sum_ne_bot Finset.univ fun _ _ ↦ Convex.mobilityPerspective_ne_bot _ _ _ _⟩
end

/-- Joint convexity of the epigraph of `systemMomentumIntegrand` when `V₁, V₂` are concave. -/
theorem convex_epigraph_systemMomentumIntegrand {d M R : ℕ} {V₁ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici 0) (V₁ i))
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici 0) (V₂ p)) :
    Convex ℝ {q : ((Fin M → EuclideanSpace ℝ (Fin d)) × (Fin R → ℝ) × (Fin M → ℝ)) × ℝ |
      systemMomentumIntegrand V₁ V₂ q.1.2.2 q.1.1 q.1.2.1 ≤ q.2} := by
  rintro ⟨⟨m₁, s₁, ρ₁⟩, z₁⟩ hz₁ ⟨⟨m₂, s₂, ρ₂⟩, z₂⟩ hz₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hz₁ hz₂ ⊢
  let C₂ : Set (Fin M → ℝ) := Set.pi univ fun _ : Fin M ↦ Ici 0
  let F₁ : (Fin M → EuclideanSpace ℝ (Fin d)) → (Fin M → ℝ) → Fin M → EReal :=
    fun m ρ i ↦ Convex.mobilityPerspective (Ici 0) (V₁ i) (m i) (ρ i)
  let F₂ : (Fin R → ℝ) → (Fin M → ℝ) → Fin R → EReal :=
    fun s ρ p ↦ Convex.mobilityPerspective C₂ (V₂ p) (s p) ρ
  have hfin : ∀ {m s ρ} {z : ℝ}, systemMomentumIntegrand V₁ V₂ ρ m s ≤ (z : EReal) →
      (∀ i : Fin M, F₁ m ρ i ≠ ⊤) ∧ (∀ p : Fin R, F₂ s ρ p ≠ ⊤) ∧
        (∑ i : Fin M, (F₁ m ρ i).toReal) + (∑ p : Fin R, (F₂ s ρ p).toReal) ≤ z := by
    intro m s ρ z hle
    have hb₁ : ∀ i ∈ (Finset.univ : Finset (Fin M)), F₁ m ρ i ≠ ⊥ := fun _ _ ↦
      Convex.mobilityPerspective_ne_bot _ _ _ _
    have hb₂ : ∀ p ∈ (Finset.univ : Finset (Fin R)), F₂ s ρ p ≠ ⊥ := fun _ _ ↦
      Convex.mobilityPerspective_ne_bot _ _ _ _
    have hs₁_bot := finset_sum_ne_bot Finset.univ hb₁
    have hs₂_bot := finset_sum_ne_bot Finset.univ hb₂
    have hle' : (∑ i : Fin M, F₁ m ρ i) + (∑ p : Fin R, F₂ s ρ p) ≤ (z : EReal) := by
      simpa only [systemMomentumIntegrand_apply, F₁, F₂, C₂] using hle
    obtain ⟨hs₁_top, hs₂_top, hadd⟩ := ereal_add_le_coe_unpack hs₁_bot hs₂_bot hle'
    obtain ⟨ht₁, hr₁⟩ := ereal_sum_le_coe Finset.univ hb₁
      (EReal.coe_toReal hs₁_top hs₁_bot).symm.le
    obtain ⟨ht₂, hr₂⟩ := ereal_sum_le_coe Finset.univ hb₂
      (EReal.coe_toReal hs₂_top hs₂_bot).symm.le
    exact ⟨fun i ↦ ht₁ i (Finset.mem_univ _), fun p ↦ ht₂ p (Finset.mem_univ _), by linarith⟩
  obtain ⟨ht1₁, ht1₂, hr₁⟩ := hfin hz₁
  obtain ⟨ht2₁, ht2₂, hr₂⟩ := hfin hz₂
  have hterm₁ : ∀ i : Fin M, F₁ (a • m₁ + b • m₂) (a • ρ₁ + b • ρ₂) i ≤
      ((a * (F₁ m₁ ρ₁ i).toReal + b * (F₁ m₂ ρ₂ i).toReal : ℝ) : EReal) := fun i ↦ by
    have hc := Convex.convex_epigraph_mobilityPerspective (hV₁ i)
      (x := ((m₁ i, ρ₁ i), (F₁ m₁ ρ₁ i).toReal))
      (EReal.coe_toReal (ht1₁ i) (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le
      (y := ((m₂ i, ρ₂ i), (F₁ m₂ ρ₂ i).toReal))
      (EReal.coe_toReal (ht2₁ i) (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le ha hb hab
    simpa only [F₁, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
  have hterm₂ : ∀ p : Fin R, F₂ (a • s₁ + b • s₂) (a • ρ₁ + b • ρ₂) p ≤
      ((a * (F₂ s₁ ρ₁ p).toReal + b * (F₂ s₂ ρ₂ p).toReal : ℝ) : EReal) := fun p ↦ by
    have hc := Convex.convex_epigraph_mobilityPerspective (hV₂ p)
      (x := ((s₁ p, ρ₁), (F₂ s₁ ρ₁ p).toReal))
      (EReal.coe_toReal (ht1₂ p) (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le
      (y := ((s₂ p, ρ₂), (F₂ s₂ ρ₂ p).toReal))
      (EReal.coe_toReal (ht2₂ p) (Convex.mobilityPerspective_ne_bot _ _ _ _)).symm.le ha hb hab
    simpa only [F₂, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
  rw [systemMomentumIntegrand_apply]
  refine (add_le_add (Finset.sum_le_sum fun i _ ↦ hterm₁ i)
    (Finset.sum_le_sum fun p _ ↦ hterm₂ p)).trans ?_
  rw [← ereal_coe_finset_sum, ← ereal_coe_finset_sum, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  nlinarith

/-- Pointwise joint convexity of the real-valued system momentum integrand on the nonnegative
orthant when all species and reaction mobilities are strictly positive and concave. -/
theorem convexOn_systemMomentumIntegrand_pos {d M R : ℕ} {V₁ : Fin M → ℝ → ℝ}
    {V₂ : Fin R → (Fin M → ℝ) → ℝ} (hV₁ : ∀ i : Fin M, ConcaveOn ℝ (Ici 0) (V₁ i))
    (hV₁_pos : ∀ i : Fin M, ∀ r ∈ Ici 0, 0 < V₁ i r)
    (hV₂ : ∀ p : Fin R, ConcaveOn ℝ (Set.pi univ fun _ : Fin M ↦ Ici 0) (V₂ p))
    (hV₂_pos : ∀ p : Fin R, ∀ ρ ∈ Set.pi univ fun _ : Fin M ↦ Ici 0, 0 < V₂ p ρ) :
    ConvexOn ℝ (univ ×ˢ (univ ×ˢ Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ)))
      (fun q : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin R → ℝ) × (Fin M → ℝ) ↦
        (∑ i : Fin M, ‖q.1 i‖ ^ 2 / V₁ i (q.2.2 i)) +
          ∑ p : Fin R, |q.2.1 p| ^ 2 / V₂ p q.2.2) := by
  let S : Set ((Fin M → EuclideanSpace ℝ (Fin d)) × (Fin R → ℝ) × (Fin M → ℝ)) :=
    univ ×ˢ (univ ×ˢ Set.pi univ fun _ : Fin M ↦ Ici (0 : ℝ))
  have hS : Convex ℝ S :=
    (convex_univ (𝕜 := ℝ) (E := Fin M → EuclideanSpace ℝ (Fin d))).prod
      ((convex_univ (𝕜 := ℝ) (E := Fin R → ℝ)).prod (convex_pi fun _ _ ↦ convex_Ici 0))
  have hc₁ : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      ConvexOn ℝ S (fun q : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin R → ℝ) × (Fin M → ℝ) ↦
        ‖q.1 i‖ ^ 2 / V₁ i (q.2.2 i)) := fun i _ ↦ by
    let Li : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin R → ℝ) × (Fin M → ℝ) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin d) × ℝ :=
      ⟨⟨fun q ↦ (q.1 i, q.2.2 i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact ((Convex.convexOn_norm_sq_div (hV₁ i) (hV₁_pos i)).comp_linearMap Li).subset
      (s := S) (t := Li ⁻¹' (univ ×ˢ Ici 0)) (fun q hq ↦ ⟨mem_univ _, hq.2.2 i (mem_univ _)⟩) hS
  have hc₂ : ∀ p ∈ (Finset.univ : Finset (Fin R)),
      ConvexOn ℝ S (fun q : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin R → ℝ) × (Fin M → ℝ) ↦
        |q.2.1 p| ^ 2 / V₂ p q.2.2) := fun p _ ↦ by
    let Lp : (Fin M → EuclideanSpace ℝ (Fin d)) × (Fin R → ℝ) × (Fin M → ℝ) →ₗ[ℝ]
        ℝ × (Fin M → ℝ) :=
      ⟨⟨fun q ↦ (q.2.1 p, q.2.2), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact (((Convex.convexOn_norm_sq_div (hV₂ p) (hV₂_pos p)).comp_linearMap Lp).subset
      (s := S) (t := Lp ⁻¹' (univ ×ˢ Set.pi univ fun _ : Fin M ↦ Ici 0))
      (fun q hq ↦ ⟨mem_univ _, hq.2.2⟩) hS).congr fun _ _ ↦ by
      simp [Lp, Real.norm_eq_abs]
  exact (convexOn_finset_sum hS _ hc₁).add (convexOn_finset_sum hS _ hc₂)

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (Γ : Matrix (Fin M) (Fin R) ℝ) (T : ℝ)
  (ρ₀ ρ₁ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Admissibility predicate for system momentum-form optimal transport paths in `\eqref{DisS}`. -/
def IsSystemMomentumAdmissible : Prop :=
  0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧ (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
    (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
    (∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry (s p))) ∧
    (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ i t x) ∧
    (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      deriv (fun u ↦ ρ i u x) t + fderivDivergence (m i t) x = ∑ p : Fin R, Γ i p * s p t x) ∧
    (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
    (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ρ₁ i x)

/-- Definitional unfolding of `IsSystemMomentumAdmissible`. -/
theorem isSystemMomentumAdmissible_def : IsSystemMomentumAdmissible Ω D Γ T ρ₀ ρ₁ ρ m s =
    (0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧
      (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
      (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
      (∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry (s p))) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ i t x) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ i u x) t +
        fderivDivergence (m i t) x = ∑ p : Fin R, Γ i p * s p t x) ∧
      (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ρ₁ i x)) := rfl
end

/-- Characterization of `IsSystemMomentumAdmissible`. -/
@[simp, grind =] theorem isSystemMomentumAdmissible_iff {d M R : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : GaussGreenBundle d}
    {Γ : Matrix (Fin M) (Fin R) ℝ} {T : ℝ} {ρ₀ ρ₁ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : Fin R → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSystemMomentumAdmissible Ω D Γ T ρ₀ ρ₁ ρ m s ↔
      0 < T ∧ IsGaussGreenBoundaryDomain Ω D ∧
        (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (ρ i))) ∧
        (∀ i : Fin M, ContDiff ℝ 1 (Function.uncurry (m i))) ∧
        (∀ p : Fin R, ContDiff ℝ 1 (Function.uncurry (s p))) ∧
        (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, 0 ≤ ρ i t x) ∧
        (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, deriv (fun u ↦ ρ i u x) t +
          fderivDivergence (m i t) x = ∑ p : Fin R, Γ i p * s p t x) ∧
        (∀ i : Fin M, ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m i t x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ i : Fin M, ∀ x ∈ Ω, ρ i 0 x = ρ₀ i x ∧ ρ i T x = ρ₁ i x) := Iff.rfl

section
variable {d M R : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (Γ : Matrix (Fin M) (Fin R) ℝ) (V₁ : Fin M → ℝ → ℝ) (V₂ : Fin R → (Fin M → ℝ) → ℝ)
  (T : ℝ) (ρ₀ ρ₁ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Squared system reaction-diffusion metric distance in convex momentum form `\eqref{DisS}`. -/
def systemDistSq : EReal := by
  classical
  exact ⨅ ρ, ⨅ m, ⨅ s, if IsSystemMomentumAdmissible Ω D Γ T ρ₀ ρ₁ ρ m s ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        systemMomentumIntegrand V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ m i t x)
          (fun p ↦ s p t x) ≠ ⊤) then
    ((∫ t in (0 : ℝ)..T, ∫ x in Ω,
      (systemMomentumIntegrand V₁ V₂ (fun i ↦ ρ i t x) (fun i ↦ m i t x)
        (fun p ↦ s p t x)).toReal : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `systemDistSq`. -/
theorem systemDistSq_def : systemDistSq Ω D Γ V₁ V₂ T ρ₀ ρ₁ = by
    classical exact ⨅ ρ, ⨅ m, ⨅ s, if IsSystemMomentumAdmissible Ω D Γ T ρ₀ ρ₁ ρ m s ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, systemMomentumIntegrand V₁ V₂ (fun i ↦ ρ i t x)
          (fun i ↦ m i t x) (fun p ↦ s p t x) ≠ ⊤) then
      ((∫ t in (0 : ℝ)..T, ∫ x in Ω, (systemMomentumIntegrand V₁ V₂ (fun i ↦ ρ i t x)
        (fun i ↦ m i t x) (fun p ↦ s p t x)).toReal : ℝ) : EReal) else ⊤ := rfl

/-- Evaluation formula for `systemDistSq`. -/
@[simp, grind =] theorem systemDistSq_apply : systemDistSq Ω D Γ V₁ V₂ T ρ₀ ρ₁ = by
    classical exact ⨅ ρ, ⨅ m, ⨅ s, if IsSystemMomentumAdmissible Ω D Γ T ρ₀ ρ₁ ρ m s ∧
        (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, systemMomentumIntegrand V₁ V₂ (fun i ↦ ρ i t x)
          (fun i ↦ m i t x) (fun p ↦ s p t x) ≠ ⊤) then
      ((∫ t in (0 : ℝ)..T, ∫ x in Ω, (systemMomentumIntegrand V₁ V₂ (fun i ↦ ρ i t x)
        (fun i ↦ m i t x) (fun p ↦ s p t x)).toReal : ℝ) : EReal) else ⊤ := rfl
end

end MetricDistances

/-! ### 5. Energy Densities, Mobility–Hessian Balances & Table 1–2 Means -/

section EnergyDensitiesAndMeans

/-- For `s ≤ 1`, `r ↦ r ^ (2 - s)` is convex on `[0, ∞)`. -/
theorem convexOn_powerDensity {s : ℝ} (hs : s ≤ 1) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ (2 - s)) := convexOn_rpow (by linarith)

/-- For `s < 1`, `r ↦ r ^ (2 - s)` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_powerDensity {s : ℝ} (hs : s < 1) :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ (2 - s)) := strictConvexOn_rpow (by linarith)

/-- Convexity of the scaled Table 1/2 power energy density on `[0, ∞)`. -/
theorem convexOn_tablePowerDensity {α₁ α₃ γ₁ γ₃ : ℝ} (hα₁ : 0 < α₁) (hα₃ : 0 < α₃)
    (h2 : γ₁ + γ₃ < 2) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun ρ : ℝ ↦
      4 * ρ ^ (2 - (γ₁ + γ₃) / 2) / ((2 - γ₁ - γ₃) * (4 - γ₁ - γ₃) * √(α₁ * α₃))) := by
  have h2' : 0 < 2 - γ₁ - γ₃ := by linarith
  have h4' : 0 < 4 - γ₁ - γ₃ := by linarith
  have hc : 0 ≤ 4 / ((2 - γ₁ - γ₃) * (4 - γ₁ - γ₃) * √(α₁ * α₃)) := by positivity
  refine ((convexOn_powerDensity (by linarith : (γ₁ + γ₃) / 2 ≤ 1)).smul hc).congr fun ρ _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- For `0 ≤ c`, `ρ ↦ c * (ρ * Real.log ρ)` is convex on `[0, ∞)`. -/
theorem convexOn_entropyDensity {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun ρ : ℝ ↦ c * (ρ * Real.log ρ)) := Real.convexOn_mul_log.smul hc

/-- For `0 < c`, `ρ ↦ c * (ρ * Real.log ρ)` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_entropyDensity {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ (Ici (0 : ℝ)) (fun ρ : ℝ ↦ c * (ρ * Real.log ρ)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := Real.strictConvexOn_mul_log.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢; nlinarith

/-- First derivative of the Table 1/2 entropy density on `(0, ∞)`. -/
theorem hasDerivAt_entropyDensity_fst (α₁ α₃ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun x : ℝ ↦ (√(α₁ * α₃))⁻¹ * (x * Real.log x))
      ((√(α₁ * α₃))⁻¹ * (Real.log ρ + 1)) ρ := (Real.hasDerivAt_mul_log hρ.ne').const_mul _

/-- Second derivative of the Table 1/2 entropy density on `(0, ∞)`. -/
theorem hasDerivAt_entropyDensity_snd (α₁ α₃ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun x : ℝ ↦ (√(α₁ * α₃))⁻¹ * (Real.log x + 1))
      ((√(α₁ * α₃))⁻¹ * ρ⁻¹) ρ := ((Real.hasDerivAt_log hρ.ne').add_const 1).const_mul _

/-- Mobility–Hessian balance `V₃(ρ) = 1 / (V₁(ρ) * (e'' ρ)^2)` for `γ₁ = γ₃ = 1`. -/
theorem mobilityBalance_entropy {α₁ α₃ ρ : ℝ} (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hρ : 0 < ρ) :
    1 / ((α₁ * ρ) * ((√(α₁ * α₃))⁻¹ * ρ⁻¹) ^ 2) = α₃ * ρ := by
  have hsq : √(α₁ * α₃) ^ 2 = α₁ * α₃ := Real.sq_sqrt (mul_pos hα₁ hα₃).le
  rw [mul_pow, inv_pow, hsq]; field_simp [hα₁.ne', hα₃.ne', hρ.ne']

/-- First derivative of the Table 1/2 power density on `(0, ∞)`. -/
theorem hasDerivAt_powerDensity_fst (α₁ α₃ γ₁ γ₃ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h4 : 4 - γ₁ - γ₃ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦
        4 * x ^ (2 - (γ₁ + γ₃) / 2) / ((2 - γ₁ - γ₃) * (4 - γ₁ - γ₃) * √(α₁ * α₃)))
      (2 * ρ ^ (1 - (γ₁ + γ₃) / 2) / ((2 - γ₁ - γ₃) * √(α₁ * α₃))) ρ := by
  have hd := Real.hasDerivAt_rpow_const (Or.inl hρ.ne') (p := 2 - (γ₁ + γ₃) / 2)
  rw [show (fun x : ℝ ↦ 4 * x ^ (2 - (γ₁ + γ₃) / 2) / ((2 - γ₁ - γ₃) * (4 - γ₁ - γ₃) *
      √(α₁ * α₃))) = fun x : ℝ ↦ (4 / ((2 - γ₁ - γ₃) * (4 - γ₁ - γ₃) * √(α₁ * α₃))) *
        x ^ (2 - (γ₁ + γ₃) / 2) by ext x; ring]
  refine (hd.const_mul _).congr_deriv ?_
  rw [show (2 - (γ₁ + γ₃) / 2) - 1 = 1 - (γ₁ + γ₃) / 2 by ring,
    show 2 - (γ₁ + γ₃) / 2 = (4 - γ₁ - γ₃) / 2 by ring]
  by_cases h2 : 2 - γ₁ - γ₃ = 0
  · simp [h2]
  · by_cases hrt : √(α₁ * α₃) = 0 <;> [simp [hrt]; (field_simp [h2, h4, hrt]; ring)]

/-- Second derivative of the Table 1/2 power density on `(0, ∞)`. -/
theorem hasDerivAt_powerDensity_snd (α₁ α₃ γ₁ γ₃ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h2 : 2 - γ₁ - γ₃ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 2 * x ^ (1 - (γ₁ + γ₃) / 2) / ((2 - γ₁ - γ₃) * √(α₁ * α₃)))
      (ρ ^ (-((γ₁ + γ₃) / 2)) / √(α₁ * α₃)) ρ := by
  have hd := Real.hasDerivAt_rpow_const (Or.inl hρ.ne') (p := 1 - (γ₁ + γ₃) / 2)
  rw [show (fun x : ℝ ↦ 2 * x ^ (1 - (γ₁ + γ₃) / 2) / ((2 - γ₁ - γ₃) * √(α₁ * α₃))) =
      fun x : ℝ ↦ (2 / ((2 - γ₁ - γ₃) * √(α₁ * α₃))) * x ^ (1 - (γ₁ + γ₃) / 2) by ext x; ring]
  refine (hd.const_mul _).congr_deriv ?_
  rw [show (1 - (γ₁ + γ₃) / 2) - 1 = -((γ₁ + γ₃) / 2) by ring,
    show 1 - (γ₁ + γ₃) / 2 = (2 - γ₁ - γ₃) / 2 by ring]
  by_cases hrt : √(α₁ * α₃) = 0 <;> [simp [hrt]; field_simp [h2, hrt]]

/-- Mobility–Hessian balance `V₃(ρ) = 1 / (V₁(ρ) * (e'' ρ)^2)` for the Table 1/2 power density. -/
theorem mobilityBalance_power {α₁ α₃ γ₁ γ₃ ρ : ℝ} (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hρ : 0 < ρ) :
    1 / ((α₁ * ρ ^ γ₁) * (ρ ^ (-((γ₁ + γ₃) / 2)) / √(α₁ * α₃)) ^ 2) = α₃ * ρ ^ γ₃ := by
  have hsq : √(α₁ * α₃) ^ 2 = α₁ * α₃ := Real.sq_sqrt (mul_pos hα₁ hα₃).le
  have hrpow_sq : (ρ ^ (-((γ₁ + γ₃) / 2))) ^ 2 = ρ ^ (-(γ₁ + γ₃)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; congr 1; push_cast; ring
  have hprod : ρ ^ γ₁ * ρ ^ (-(γ₁ + γ₃)) = ρ ^ (-γ₃) := by rw [← Real.rpow_add hρ]; congr 1; ring
  rw [div_pow, hsq, hrpow_sq]
  have hden : α₁ * ρ ^ γ₁ * (ρ ^ (-(γ₁ + γ₃)) / (α₁ * α₃)) = ρ ^ (-γ₃) / α₃ := by
    calc α₁ * ρ ^ γ₁ * (ρ ^ (-(γ₁ + γ₃)) / (α₁ * α₃))
          = (α₁ / (α₁ * α₃)) * (ρ ^ γ₁ * ρ ^ (-(γ₁ + γ₃))) := by ring
      _ = α₃⁻¹ * ρ ^ (-γ₃) := by rw [hprod]; congr 1; field_simp [hα₁.ne', hα₃.ne']
      _ = ρ ^ (-γ₃) / α₃ := by ring
  rw [hden, one_div_div, Real.rpow_neg hρ.le, div_inv_eq_mul]

/-- Concavity of Table 1/2 power mobilities `ρ ↦ α * ρ ^ γ` on `[0, ∞)`. -/
theorem concaveOn_rpow_mobility {α γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 ≤ α) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun ρ : ℝ ↦ α * ρ ^ γ) :=
  ((Real.concaveOn_rpow hγ₀ hγ₁).smul hα).congr fun _ _ ↦ by simp [smul_eq_mul]

/-- Concavity of the Table 2 scaled arithmetic mean mobility on `[0, ∞) × [0, ∞)`. -/
theorem concaveOn_arithMean {α : ℝ} :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (fun p : ℝ × ℝ ↦ α * ((p.1 + p.2) / 2)) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun p _ q _ a b _ _ _ ↦ le_of_eq ?_⟩
  simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd]; ring

/-- Concavity of the Table 2 scaled geometric mean mobility `α * √(p.1 * p.2)` on `[0, ∞)^2`. -/
theorem concaveOn_geomMean {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (fun p : ℝ × ℝ ↦ α * √(p.1 * p.2)) :=
  (Convex.concaveOn_geomMean.smul hα).congr fun _ hp ↦ by
    simp [smul_eq_mul, VectorLattice.geomMean_real hp.1 hp.2]

/-- Concavity of the Table 2 scaled half-harmonic mean mobility on `[0, ∞) × [0, ∞)`. -/
theorem concaveOn_harmonicHalfMean {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
      (fun p : ℝ × ℝ ↦ α * Convex.harmonicHalfMean p.1 p.2) :=
  (Convex.concaveOn_harmonicHalfMean.smul hα).congr fun _ _ ↦ by simp [smul_eq_mul]

/-- Concavity of the Table 2 scaled pairwise logarithmic mean mobility on `[0, ∞) × [0, ∞)`. -/
theorem concaveOn_logarithmicMean_pairwise {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (fun p : ℝ × ℝ ↦ α * Real.logarithmicMean p.1 p.2) :=
  (Real.concaveOn_logarithmicMean.smul hα).congr fun _ _ ↦ rfl

/-- Concavity of the Table 1 scaled logarithmic mobility `ρ ↦ α * Real.logarithmicMean ρ 1`. -/
theorem concaveOn_logarithmicMean_one {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun ρ : ℝ ↦ α * Real.logarithmicMean ρ 1) :=
  (Convex.concaveOn_logarithmicMean_one.smul hα).congr fun _ _ ↦ by simp [smul_eq_mul]

end EnergyDensitiesAndMeans

/-! ### 6. Genuine Gauss–Green Ball Witness (`MeasureTheory.ballGaussGreenBundle`) -/

section BallWitness

/-- Joint non-vacuity witness on $B(0, 1) \subset \mathbb{R}^d$ ($d \ge 1$) inhabiting
`densitySet`, `IsScalarGradientFlow`, `IsSystemGradientFlow`, `scalarDistSq`, `systemDistSq`, and
`mobilityBalance_entropy` with strictly positive mobilities `V₁, V₂ > 0`. -/
theorem exists_ball_gradientFlow_and_distance_witness {d : ℕ} (hd : 1 ≤ d) :
    let Ω_open : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := (Ω_open : Set _)
    let D : GaussGreenBundle d := ballGaussGreenBundle d 0 1
    ∃ (ρ_w1p : TauCeti.W1p volume Ω_open 2) (V₁ V₂ : ℝ → ℝ)
      (ρ_t δE ρ_fn : EuclideanSpace ℝ (Fin d) → ℝ)
      (Γ : Matrix (Fin 2) (Fin 1) ℝ) (V₁s : Fin 2 → ℝ → ℝ) (V₂s : Fin 1 → (Fin 2 → ℝ) → ℝ)
      (ρ_ts δEs ρs : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ),
      IsGaussGreenBoundaryDomain Ω D ∧ ρ_w1p ∈ densitySet Ω_open ∧ ρ_w1p ≠ 0 ∧
      (∀ r ∈ Ici 0, 0 < V₁ r) ∧ (∀ r ∈ Ici 0, 0 < V₂ r) ∧
      IsScalarGradientFlow Ω D V₁ V₂ ρ_t δE ρ_fn ∧
      0 < scalarFisherInfo Ω V₁ V₂ ρ_fn (gradient δE) δE ∧
      IsMassConservingMatrix Γ ∧ IsSystemGradientFlow Ω D Γ V₁s V₂s ρ_ts δEs ρs ∧
      0 < systemFisherInfo Ω V₁s V₂s Γ ρs (fun i ↦ gradient (δEs i)) δEs ∧
      (∑ i : Fin 2, ∫ x in Ω, ρ_ts i x = 0) ∧
      scalarDistSq Ω D V₁ V₂ 1 (fun _ ↦ 1) (fun _ ↦ 2) < ⊤ ∧
      0 ≤ scalarDistSq Ω D V₁ V₂ 1 (fun _ ↦ 1) (fun _ ↦ 2) ∧
      systemDistSq Ω D Γ V₁s V₂s 1 ![fun _ ↦ 1, fun _ ↦ 2] ![fun _ ↦ 2, fun _ ↦ 1] < ⊤ ∧
      0 ≤ systemDistSq Ω D Γ V₁s V₂s 1 ![fun _ ↦ 1, fun _ ↦ 2] ![fun _ ↦ 2, fun _ ↦ 1] ∧
      1 / ((1 * 1) * ((√(1 * 1))⁻¹ * 1⁻¹) ^ 2) = 1 * 1 := by
  classical
  let Ω_open : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball 0 1, isOpen_ball⟩
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := (Ω_open : Set _)
  let D : GaussGreenBundle d := ballGaussGreenBundle d 0 1
  have hΩ_eq : Ω = ball (0 : EuclideanSpace ℝ (Fin d)) 1 := rfl
  have hD : IsGaussGreenBoundaryDomain Ω D := isGaussGreenBoundaryDomain_ball hd 0 zero_lt_one
  have hvol_pos : 0 < volume Ω := Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt : volume Ω < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ 1).measure_lt_top
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
  have hvol_real_pos := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  let ρ_w1p : TauCeti.W1p volume Ω_open 2 := TauCeti.W1p.const 1
  have hρ_mem : ρ_w1p ∈ densitySet Ω_open := by
    rw [mem_densitySet_iff]
    filter_upwards [Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)] with x hx
    change 0 ≤ (TauCeti.W1p.value ρ_w1p : EuclideanSpace ℝ (Fin d) → ℝ) x
    rw [TauCeti.W1p.value_const, hx]; exact zero_le_one
  have hρ_ne : ρ_w1p ≠ 0 := fun hzero ↦ by
    have hval0 : Lp.const 2 (volume.restrict Ω) (1 : ℝ) = 0 := by
      have hv := congrArg TauCeti.W1p.value hzero
      have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω_open 2) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      rw [h0] at hv
      simpa only [ρ_w1p, TauCeti.W1p.value_const] using hv
    have hae : ∀ᵐ x ∂volume.restrict Ω, (1 : ℝ) = 0 := by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ),
        Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x h1 h0
      have h1' : (Lp.const 2 (volume.restrict Ω) (1 : ℝ) : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 :=
        h1
      rw [← h1', hval0, h0, Pi.zero_apply]
    have hnull : volume.restrict Ω univ = 0 := by rw [ae_iff] at hae; simpa using hae
    rw [Measure.restrict_apply_univ] at hnull; exact hvol_pos.ne' hnull
  let V₁ : ℝ → ℝ := fun r ↦ r + 1
  let V₂ : ℝ → ℝ := fun r ↦ r + 1
  let ρ_t : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ -2
  let δE : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let ρ_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  let Γ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let V₁s : Fin 2 → ℝ → ℝ := fun _ r ↦ r + 1
  let V₂s : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ ρ ↦ ρ 0 + ρ 1 + 1
  let ρ_ts : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ -3, fun _ ↦ 3]
  let δEs : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := ![fun _ ↦ 1, fun _ ↦ 0]
  let ρs : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
  have hgrad0 : gradient δE = 0 := by ext x; simp [δE]
  have hgrads0 : ∀ i : Fin 2, gradient (δEs i) = 0 := fun i ↦ by
    fin_cases i <;> [ext x; ext x] <;> simp [δEs]
  refine ⟨ρ_w1p, V₁, V₂, ρ_t, δE, ρ_fn, Γ, V₁s, V₂s, ρ_ts, δEs, ρs, hD, hρ_mem, hρ_ne,
    fun r hr ↦ by dsimp [V₁]; linarith [mem_Ici.mp hr],
    fun r hr ↦ by dsimp [V₂]; linarith [mem_Ici.mp hr],
    ⟨fun x _ ↦ by simp [hgrad0, fderivDivergence_apply]; norm_num [ρ_t, V₂, ρ_fn, δE],
      fun x _ ↦ by simp [hgrad0]⟩,
    ?_, fun p ↦ by fin_cases p; simp [Fin.sum_univ_two, Γ],
    ⟨fun i x _ ↦ by fin_cases i <;> simp [fderivDivergence_apply, ρ_ts, V₂s, ρs, Γ, δEs]
      <;> norm_num, fun i x _ ↦ by simp [hgrads0 i]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, mobilityBalance_entropy zero_lt_one zero_lt_one zero_lt_one⟩
  · have heq : (fun x ↦ ‖gradient δE x‖ ^ 2 * V₁ (ρ_fn x) + (δE x) ^ 2 * V₂ (ρ_fn x)) =
        fun _ : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) := by
      ext x; simp [hgrad0, V₂, ρ_fn, δE]; norm_num
    rw [scalarFisherInfo_apply, heq, setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_pos hvol_real_pos two_pos
  · have heq : (fun x ↦ (∑ i : Fin 2, ‖gradient (δEs i) x‖ ^ 2 * V₁s i (ρs i x)) +
          ∑ p : Fin 1, (∑ j : Fin 2, Γ j p * δEs j x) ^ 2 * V₂s p (fun i ↦ ρs i x)) =
        fun _ : EuclideanSpace ℝ (Fin d) ↦ (3 : ℝ) := by
      ext x; simp [Fin.sum_univ_two, Γ, δEs, V₂s, ρs]; norm_num
    rw [systemFisherInfo_apply, heq, setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_pos hvol_real_pos (by norm_num)
  · simp [Fin.sum_univ_two, ρ_ts, smul_eq_mul]
  · change scalarDistSq Ω D V₁ V₂ 1 (fun _ ↦ 1) (fun _ ↦ 2) < ⊤
    have hV₁_cd : ContDiff ℝ 1 V₁ := contDiff_id.add contDiff_const
    have hV₂_cd : ContDiff ℝ 1 V₂ := contDiff_id.add contDiff_const
    rw [scalarDistSq_eq_momentum (hΩ_eq ▸ measurableSet_ball) (hΩ_eq ▸ isBounded_ball)
      hV₁_cd hV₂_cd
      (fun r hr ↦ by dsimp [V₁]; linarith [mem_Ici.mp hr])
      (fun r hr ↦ by dsimp [V₂]; linarith [mem_Ici.mp hr]), scalarDistMomentumSq_apply]
    let ρp : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ ↦ 1 + t
    let mp : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦ 0
    let sp : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 1
    have hadm : IsScalarMomentumAdmissible Ω D 1 (fun _ ↦ 1) (fun _ ↦ 2) ρp mp sp :=
      ⟨zero_lt_one, hD, contDiff_const.add contDiff_fst, contDiff_const, contDiff_const,
        fun t ht _ _ ↦ by dsimp [ρp]; linarith [ht.1], fun t _ x _ ↦ by
          have hd1 : deriv (fun u : ℝ ↦ 1 + u) t = 1 := by simp
          simp [ρp, sp, mp, fderivDivergence_apply, hd1],
        fun _ _ _ _ ↦ by simp [mp], fun _ _ ↦ ⟨by simp [ρp], by norm_num [ρp]⟩⟩
    have hnt : ∀ t ∈ Icc 0 1, ∀ x ∈ Ω,
        scalarMomentumIntegrand V₁ V₂ (ρp t x) (mp t x) (sp t x) ≠ ⊤ := fun t ht x _ ↦ by
      have hρ_nn : 0 ≤ ρp t x := by dsimp [ρp]; linarith [ht.1]
      have hV₁_nn : 0 ≤ V₁ (ρp t x) := by dsimp [V₁, ρp]; linarith [ht.1]
      have hV₂_pos : 0 < V₂ (ρp t x) := by dsimp [V₂, ρp]; linarith [ht.1]
      rw [scalarMomentumIntegrand_apply, Convex.mobilityPerspective_of_mem _ _ (mem_Ici.mpr hρ_nn),
        Convex.mobilityPerspective_of_mem _ _ (mem_Ici.mpr hρ_nn)]
      dsimp only [mp]
      rw [Convex.vectorPerspective_zero_of_nonneg hV₁_nn, Convex.vectorPerspective_of_pos _ hV₂_pos,
        zero_add]
      exact EReal.coe_ne_top _
    refine lt_of_le_of_lt (iInf_le_of_le ρp (iInf_le_of_le mp (iInf_le _ sp))) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hadm, hnt⟩)]; exact EReal.coe_lt_top _
  · change 0 ≤ scalarDistSq Ω D V₁ V₂ 1 (fun _ ↦ 1) (fun _ ↦ 2)
    rw [scalarDistSq_apply]
    refine le_iInf fun ρ ↦ le_iInf fun v₁ ↦ le_iInf fun v₂ ↦ ?_
    split_ifs with h
    · rw [EReal.coe_nonneg]
      exact intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
        setIntegral_nonneg (hΩ_eq ▸ measurableSet_ball) fun x hx ↦ scalarKineticCost_nonneg
          (by dsimp [V₁]; linarith [h.2.2.2.2.2.1 t ht x hx])
          (by dsimp [V₂]; linarith [h.2.2.2.2.2.1 t ht x hx]) _ _
    · exact le_top
  · change systemDistSq Ω D Γ V₁s V₂s 1 ![fun _ ↦ 1, fun _ ↦ 2] ![fun _ ↦ 2, fun _ ↦ 1] < ⊤
    rw [systemDistSq_apply]
    let ρp : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := ![fun t _ ↦ 1 + t, fun t _ ↦ 2 - t]
    let mp : Fin 2 → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ _ ↦ 0
    let sp : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ _ ↦ 1
    have hadm : IsSystemMomentumAdmissible Ω D Γ 1 ![fun _ ↦ 1, fun _ ↦ 2]
        ![fun _ ↦ 2, fun _ ↦ 1] ρp mp sp := by
      have hcd : ∀ i : Fin 2, ContDiff ℝ 1 (Function.uncurry (ρp i)) := fun i ↦ by
        fin_cases i
        · exact contDiff_const.add contDiff_fst
        · exact contDiff_const.sub contDiff_fst
      have hnn : ∀ i : Fin 2, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, 0 ≤ ρp i t x := fun i t ht _ _ ↦ by
        fin_cases i
        · dsimp [ρp]; linarith [ht.1]
        · dsimp [ρp]; linarith [ht.2]
      refine ⟨zero_lt_one, hD, hcd, fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, hnn,
        fun i t _ x _ ↦ ?_, fun _ _ _ _ ↦ by simp [mp],
        fun i _ _ ↦ by fin_cases i <;> simp [ρp] <;> norm_num⟩
      fin_cases i
      · have hd1 : deriv (fun u : ℝ ↦ 1 + u) t = 1 := by simp
        simp [ρp, sp, mp, Γ, fderivDivergence_apply, hd1]
      · have hd2 : deriv (fun u : ℝ ↦ 2 - u) t = -1 := by simp
        simp [ρp, sp, mp, Γ, fderivDivergence_apply, hd2]
    have hnt : ∀ t ∈ Icc 0 1, ∀ x ∈ Ω,
        systemMomentumIntegrand V₁s V₂s (fun i ↦ ρp i t x) (fun i ↦ mp i t x)
          (fun p ↦ sp p t x) ≠ ⊤ := fun t ht x _ ↦ by
      have hpi : (fun i ↦ ρp i t x) ∈ Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ) := fun i _ ↦ by
        rw [mem_Ici]; fin_cases i
        · dsimp [ρp]; linarith [ht.1]
        · dsimp [ρp]; linarith [ht.2]
      have hsum1 : ∑ i : Fin 2, Convex.mobilityPerspective (Ici 0) (V₁s i) (mp i t x)
          (ρp i t x) = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hi : 0 ≤ ρp i t x := mem_Ici.mp (hpi i (mem_univ i))
        have hV₁_nn : 0 ≤ V₁s i (ρp i t x) := by dsimp [V₁s]; linarith
        rw [Convex.mobilityPerspective_of_mem _ _ (mem_Ici.mpr hi)]
        dsimp only [mp]
        exact Convex.vectorPerspective_zero_of_nonneg hV₁_nn
      have hV₂_pos : 0 < V₂s 0 (fun i ↦ ρp i t x) := by dsimp [V₂s, ρp]; linarith [ht.1, ht.2]
      rw [systemMomentumIntegrand_apply, hsum1, zero_add, Fintype.sum_unique,
        Convex.mobilityPerspective_of_mem _ _ hpi, Convex.vectorPerspective_of_pos _ hV₂_pos]
      exact EReal.coe_ne_top _
    refine lt_of_le_of_lt (iInf_le_of_le ρp (iInf_le_of_le mp (iInf_le _ sp))) ?_
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hadm, hnt⟩)]; exact EReal.coe_lt_top _
  · change 0 ≤ systemDistSq Ω D Γ V₁s V₂s 1 ![fun _ ↦ 1, fun _ ↦ 2] ![fun _ ↦ 2, fun _ ↦ 1]
    rw [systemDistSq_apply]
    refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun s ↦ ?_
    split_ifs
    · rw [EReal.coe_nonneg]
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
        setIntegral_nonneg (hΩ_eq ▸ measurableSet_ball) fun x _ ↦ EReal.toReal_nonneg ?_
      rw [systemMomentumIntegrand_apply]
      refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Finset.sum_nonneg fun p _ ↦ ?_)
      · by_cases hi : ρ i t x ∈ Ici (0 : ℝ)
        · rw [Convex.mobilityPerspective_of_mem _ _ hi]; exact Convex.vectorPerspective_nonneg _ _
        · rw [Convex.mobilityPerspective_of_notMem _ _ hi]; exact le_top
      · by_cases hp : (fun i ↦ ρ i t x) ∈ Set.pi univ fun _ : Fin 2 ↦ Ici (0 : ℝ)
        · rw [Convex.mobilityPerspective_of_mem _ _ hp]; exact Convex.vectorPerspective_nonneg _ _
        · rw [Convex.mobilityPerspective_of_notMem _ _ hp]; exact le_top
    · exact le_top

end BallWitness

end Papers.arxiv_2306_06287

end

end
