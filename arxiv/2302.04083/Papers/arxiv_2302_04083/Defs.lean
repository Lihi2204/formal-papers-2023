module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Shi, Li Shen, Kang Wei, Yan Sun, Bo
   Yuan, Xueqian Wang, Dacheng Tao, "Improving the Model Consistency of Decentralized Federated
   Learning", arXiv:2302.04083 (v1), https://arxiv.org/abs/2302.04083. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Problem Setting and DFedSAM / DFedSAM-MGS Algorithmic Updates

Finite-sum stochastic optimization problem, sharpness-aware local perturbation, inner local SAM
iterates, single and multiple gossip averaging steps, and full decentralized federated rollouts for
`arXiv:2302.04083v1` (*Improving the Model Consistency of Decentralized Federated Learning*).

## Main declarations

* `Papers.arxiv_2302_04083.avgFun`, `Papers.arxiv_2302_04083.localObj`,
  `Papers.arxiv_2302_04083.globalObj`, `Papers.arxiv_2302_04083.IsLowerBoundedBy`,
  `Papers.arxiv_2302_04083.samLocalObj`: client and global empirical-risk objectives and
  sharpness-aware local loss.
* `Papers.arxiv_2302_04083.sampleGrad`, `Papers.arxiv_2302_04083.samPerturbation`,
  `Papers.arxiv_2302_04083.perturbedSampleGrad`, `Papers.arxiv_2302_04083.localSAMStep`,
  `Papers.arxiv_2302_04083.localSAMIter`, `Papers.arxiv_2302_04083.localSAMOut`: normalized
  SAM gradient perturbation and multi-step local client updates.
* `Papers.arxiv_2302_04083.gossipStep`, `Papers.arxiv_2302_04083.multiGossipIter`,
  `Papers.arxiv_2302_04083.dfedSAMMGSTraj`, `Papers.arxiv_2302_04083.dfedSAMTraj`,
  `Papers.arxiv_2302_04083.dfedSAMMGSRun`, `Papers.arxiv_2302_04083.dfedSAMRun`,
  `Papers.arxiv_2302_04083.avgModel`, `Papers.arxiv_2302_04083.IsConsensusInit`: single and
  multiple gossip steps, decentralized federated trajectories, and client-averaged consensus model.

## Source correspondence

From `main.tex` (`arXiv:2302.04083v1`):

* Equation `\label{dec}` (`main.tex:239-245`): `avgFun`, `localObj`, `globalObj`,
  `IsLowerBoundedBy`, `isLowerBoundedBy_of_isMinOn`.
* Algorithm `\label{alg:DFedSAM}` (`main.tex:255-295`), Equation `\label{Eq:sam}`
  (`main.tex:303-318`), and `main.tex:321-329`: `samLocalObj`, `sampleGrad`, `samPerturbation`,
  `inner_le_inner_samPerturbation`, `perturbedSampleGrad`, `localSAMStep`, `localSAMIter`,
  `localSAMOut`, `gossipStep`, `multiGossipIter`, `multiGossipIter_eq_pow_sum`, `dfedSAMMGSTraj`,
  `dfedSAMTraj`, `dfedSAMMGSRun`, `dfedSAMRun`, `avgModel`, `IsConsensusInit`.

## Formalization notes

None in this module; see `Papers/arxiv_2302_04083/README.md` (`## Formalization Notes`) for
statement discrepancies in the convergence section and appendix.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_04083

open MeasureTheory Metric
open scoped Matrix RealInnerProductSpace

/-! ### 1. Finite-sum stochastic optimization problem and SAM perturbation -/

section DeterministicObjectives

variable {m d : ℕ} {Ξ : Type*}

/-- Average `(m : ℝ)⁻¹ * ∑ i, f i x` of a finite family of real-valued client objectives. -/
def avgFun (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, f i x

/-- Defining equation for `avgFun`. -/
theorem avgFun_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    avgFun f x = (m : ℝ)⁻¹ * ∑ i : Fin m, f i x := by rfl

@[simp, grind =]
theorem avgFun_apply (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    avgFun f x = (m : ℝ)⁻¹ * ∑ i : Fin m, f i x := by rfl

/-- Global lower-bound condition `∀ x, fStar ≤ f x`. -/
def IsLowerBoundedBy (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ f x

/-- Defining equation for `IsLowerBoundedBy`. -/
theorem isLowerBoundedBy_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) :
    IsLowerBoundedBy f fStar = ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ f x := by rfl

@[simp, grind =]
theorem isLowerBoundedBy_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} :
    IsLowerBoundedBy f fStar ↔ ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ f x := by rfl

/-- Any global minimizer `xStar` of `f` furnishes a global lower bound
`IsLowerBoundedBy f (f xStar)`. -/
theorem isLowerBoundedBy_of_isMinOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f Set.univ xStar) :
    IsLowerBoundedBy f (f xStar) :=
  fun x ↦ hmin (Set.mem_univ x)

/-- Stochastic gradient `∇_x F_i(x; z)` of the local sample objective with respect to `x`. -/
def sampleGrad (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) (z : Ξ) : EuclideanSpace ℝ (Fin d) :=
  gradient (fun y ↦ F i y z) x

/-- Defining equation for `sampleGrad`. -/
theorem sampleGrad_def (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    sampleGrad F i x z = gradient (fun y ↦ F i y z) x := by rfl

/-- Normalized sharpness-aware perturbation `δ(g) = (ρ / ‖g‖) • g`, vanishing when `g = 0`. -/
def samPerturbation (ρ : ℝ) (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (ρ / ‖g‖) • g

/-- Defining equation for `samPerturbation`. -/
theorem samPerturbation_def (ρ : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    samPerturbation ρ g = (ρ / ‖g‖) • g := by rfl

@[simp]
theorem samPerturbation_zero (ρ : ℝ) :
    samPerturbation ρ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [samPerturbation]

@[simp]
theorem samPerturbation_zero_radius (g : EuclideanSpace ℝ (Fin d)) :
    samPerturbation 0 g = 0 := by
  simp [samPerturbation]

/-- When `g ≠ 0` and `0 ≤ ρ`, the SAM perturbation has exact Euclidean norm `ρ`. -/
theorem norm_samPerturbation_of_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    ‖samPerturbation ρ g‖ = ρ := by
  have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [samPerturbation, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hρ, abs_norm,
    div_mul_cancel₀ _ hnorm]

/-- For every `0 ≤ ρ` and every vector `g`, the SAM perturbation satisfies `‖δ(g)‖ ≤ ρ`. -/
theorem norm_samPerturbation_le {ρ : ℝ} (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin d)) :
    ‖samPerturbation ρ g‖ ≤ ρ := by
  by_cases hg : g = 0
  · subst hg; simp [hρ]
  · exact (norm_samPerturbation_of_ne_zero hρ hg).le

/-- First-order alignment `⟪g, samPerturbation ρ g⟫ = ρ * ‖g‖` when `g ≠ 0`. -/
theorem inner_samPerturbation_of_ne_zero (ρ : ℝ)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    ⟪g, samPerturbation ρ g⟫ = ρ * ‖g‖ := by
  have hnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [samPerturbation, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hnorm]

/-- `samPerturbation ρ g` maximizes the first-order Taylor increment `δ ↦ ⟪g, δ⟫` over the
Euclidean ball `closedBall 0 ρ`. -/
theorem inner_le_inner_samPerturbation
    (ρ : ℝ) (g δ : EuclideanSpace ℝ (Fin d))
    (hδ : δ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) :
    ⟪g, δ⟫ ≤ ⟪g, samPerturbation ρ g⟫ := by
  rw [mem_closedBall_zero_iff] at hδ
  by_cases hg : g = 0
  · subst hg; simp
  · rw [inner_samPerturbation_of_ne_zero ρ hg]
    calc ⟪g, δ⟫ ≤ ‖g‖ * ‖δ‖ := real_inner_le_norm g δ
      _ ≤ ‖g‖ * ρ := mul_le_mul_of_nonneg_left hδ (norm_nonneg g)
      _ = ρ * ‖g‖ := mul_comm _ _

end DeterministicObjectives

section StochasticObjectives

variable {m d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]

/-- Expected local objective `f_i(x) = E_{ξ ~ D_i}[F_i(x; ξ)]` at client `i`. -/
def localObj (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, F i x z ∂(𝒟 i)

/-- Defining equation for `localObj`. -/
theorem localObj_def (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    localObj 𝒟 F i x = ∫ z, F i x z ∂(𝒟 i) := by rfl

@[simp, grind =]
theorem localObj_apply (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    localObj 𝒟 F i x = ∫ z, F i x z ∂(𝒟 i) := by rfl

/-- Global empirical-risk objective `f(x) = (1 / m) ∑_{i=1}^m f_i(x)`. -/
def globalObj (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  avgFun (localObj 𝒟 F) x

/-- Defining equation for `globalObj`. -/
theorem globalObj_def (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) :
    globalObj 𝒟 F = avgFun (localObj 𝒟 F) := by rfl

@[simp, grind =]
theorem globalObj_apply (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    globalObj 𝒟 F x = (m : ℝ)⁻¹ * ∑ i : Fin m, localObj 𝒟 F i x := by rfl

/-- Sharpness-aware local loss `E_{ξ ~ D_i}[sup_{‖δ‖ ≤ ρ} F_i(x + δ; ξ)]`. -/
def samLocalObj (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (ρ : ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, sSup ((fun δ ↦ F i (x + δ) z) '' closedBall 0 ρ) ∂(𝒟 i)

/-- Defining equation for `samLocalObj`. -/
theorem samLocalObj_def (𝒟 : Fin m → Measure Ξ) (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (ρ : ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    samLocalObj 𝒟 F ρ i x = ∫ z, sSup ((fun δ ↦ F i (x + δ) z) '' closedBall 0 ρ) ∂(𝒟 i) := by
  rfl

end StochasticObjectives

/-! ### 2. DFedSAM and DFedSAM-MGS algorithmic updates -/

section Algorithms

variable {m d : ℕ} {Ξ Ω : Type*}

/-- Perturbed stochastic gradient `g̃ = ∇_x F_i(y + δ(∇_x F_i(y; z)); z)` used by SAM. -/
def perturbedSampleGrad (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (ρ : ℝ) (i : Fin m) (y : EuclideanSpace ℝ (Fin d)) (z : Ξ) : EuclideanSpace ℝ (Fin d) :=
  sampleGrad F i (y + samPerturbation ρ (sampleGrad F i y z)) z

/-- Defining equation for `perturbedSampleGrad`. -/
theorem perturbedSampleGrad_def (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (ρ : ℝ) (i : Fin m) (y : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    perturbedSampleGrad F ρ i y z =
      sampleGrad F i (y + samPerturbation ρ (sampleGrad F i y z)) z := by rfl

@[simp]
theorem perturbedSampleGrad_zero_radius (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (i : Fin m) (y : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    perturbedSampleGrad F 0 i y z = sampleGrad F i y z := by
  simp [perturbedSampleGrad]

/-- Single inner local SAM update `y' = y - η • g̃`. -/
def localSAMStep (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (i : Fin m) (y : EuclideanSpace ℝ (Fin d)) (z : Ξ) : EuclideanSpace ℝ (Fin d) :=
  y - η • perturbedSampleGrad F ρ i y z

/-- Defining equation for `localSAMStep`. -/
theorem localSAMStep_def (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (i : Fin m) (y : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    localSAMStep F η ρ i y z = y - η • perturbedSampleGrad F ρ i y z := by rfl

/-- Local inner-loop iterate `y^{t,k}(i)` at communication round `t` and inner step `k` along a
sample realization `s : ℕ → ℕ → Fin m → Ξ`. -/
def localSAMIter (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (s : ℕ → ℕ → Fin m → Ξ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x i
  | k + 1 => localSAMStep F η ρ i (localSAMIter F η ρ s x t i k) (s t k i)

@[simp, grind =]
theorem localSAMIter_zero (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (s : ℕ → ℕ → Fin m → Ξ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) :
    localSAMIter F η ρ s x t i 0 = x i := by rfl

@[simp, grind =]
theorem localSAMIter_succ (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (s : ℕ → ℕ → Fin m → Ξ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) (k : ℕ) :
    localSAMIter F η ρ s x t i (k + 1) =
      localSAMStep F η ρ i (localSAMIter F η ρ s x t i k) (s t k i) := by rfl

/-- `localSAMIter` at step `k` depends only on samples `s t τ i` for `τ < k`. -/
theorem localSAMIter_congr (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) {s₁ s₂ : ℕ → ℕ → Fin m → Ξ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) {k : ℕ} (hs : ∀ τ < k, s₁ t τ i = s₂ t τ i) :
    localSAMIter F η ρ s₁ x t i k = localSAMIter F η ρ s₂ x t i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [localSAMIter_succ, localSAMIter_succ, ih (fun τ hτ ↦ hs τ (Nat.lt_succ_of_lt hτ)),
      hs k (Nat.lt_succ_self k)]

/-- Pre-communication client output `z^t(i) = y^{t,K}(i)` after `K` local SAM steps. -/
def localSAMOut (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K : ℕ) (s : ℕ → ℕ → Fin m → Ξ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  localSAMIter F η ρ s x t i K

/-- Defining equation for `localSAMOut`. -/
theorem localSAMOut_def (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K : ℕ) (s : ℕ → ℕ → Fin m → Ξ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) :
    localSAMOut F η ρ K s x t i = localSAMIter F η ρ s x t i K := by rfl

@[simp, grind =]
theorem localSAMOut_apply (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (K : ℕ) (s : ℕ → ℕ → Fin m → Ξ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) :
    localSAMOut F η ρ K s x t i = localSAMIter F η ρ s x t i K := by rfl

/-- Telescoped difference `y^{t,k}(i) - x^t(i) = -η • ∑_{τ < k} g̃^{t,τ}(i)`. -/
theorem localSAMIter_sub_init (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ)
    (η ρ : ℝ) (s : ℕ → ℕ → Fin m → Ξ) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin m) (k : ℕ) :
    localSAMIter F η ρ s x t i k - x i =
      -(η • ∑ τ ∈ Finset.range k,
        perturbedSampleGrad F ρ i (localSAMIter F η ρ s x t i τ) (s t τ i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [localSAMIter_succ, localSAMStep_def, Finset.sum_range_succ, smul_add, sub_right_comm, ih]
    abel

/-- Single gossip averaging step `x'(i) = ∑_l W_{i,l} z(l)`. -/
def gossipStep (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin m, W i l • z l

/-- Defining equation for `gossipStep`. -/
theorem gossipStep_def (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    gossipStep W z i = ∑ l : Fin m, W i l • z l := by rfl

@[simp, grind =]
theorem gossipStep_apply (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    gossipStep W z i = ∑ l : Fin m, W i l • z l := by rfl

/-- `Q`-step multiple-gossip iteration `z^{t,q}` initialized at `z^{t,0} = z`. -/
def multiGossipIter (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) : ℕ → Fin m → EuclideanSpace ℝ (Fin d)
  | 0 => z
  | q + 1 => gossipStep W (multiGossipIter W z q)

@[simp, grind =]
theorem multiGossipIter_zero (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) :
    multiGossipIter W z 0 = z := by rfl

@[simp, grind =]
theorem multiGossipIter_succ (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (q : ℕ) :
    multiGossipIter W z (q + 1) = gossipStep W (multiGossipIter W z q) := by rfl

/-- One gossip step of `multiGossipIter` coincides with `gossipStep`. -/
theorem multiGossipIter_one (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) :
    multiGossipIter W z 1 = gossipStep W z := by rfl

/-- `Q` gossip steps apply the matrix power `W ^ Q` across client vectors. -/
theorem multiGossipIter_eq_pow_sum (W : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (Q : ℕ) (i : Fin m) :
    multiGossipIter W z Q i = ∑ l : Fin m, (W ^ Q) i l • z l := by
  induction Q generalizing i with
  | zero =>
    simp [Matrix.one_apply]
  | succ Q ih =>
    rw [multiGossipIter_succ, gossipStep_apply, pow_succ']
    simp_rw [ih, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm

/-- Communication-round trajectory `x^t` of `DFedSAM-MGS` with `Q` gossip steps along a sample
realization `s`. -/
def dfedSAMMGSTraj (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin m → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 => multiGossipIter W (localSAMOut F η ρ K s (dfedSAMMGSTraj W F η ρ K Q s x₀ t) t) Q

@[simp, grind =]
theorem dfedSAMMGSTraj_zero (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    dfedSAMMGSTraj W F η ρ K Q s x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem dfedSAMMGSTraj_succ (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dfedSAMMGSTraj W F η ρ K Q s x₀ (t + 1) =
      multiGossipIter W (localSAMOut F η ρ K s (dfedSAMMGSTraj W F η ρ K Q s x₀ t) t) Q := by rfl

/-- `dfedSAMMGSTraj` at communication round `t` depends only on samples `s r k i` with `r < t`
and `k < K`. -/
theorem dfedSAMMGSTraj_congr (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    {s₁ s₂ : ℕ → ℕ → Fin m → Ξ} (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (hs : ∀ r < t, ∀ k < K, ∀ i : Fin m, s₁ r k i = s₂ r k i) :
    dfedSAMMGSTraj W F η ρ K Q s₁ x₀ t = dfedSAMMGSTraj W F η ρ K Q s₂ x₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [dfedSAMMGSTraj_succ, dfedSAMMGSTraj_succ,
      ih (fun r hr k hk i ↦ hs r (Nat.lt_succ_of_lt hr) k hk i)]
    congr 1
    ext i : 1
    exact localSAMIter_congr F η ρ _ t i fun k hk ↦ hs t (Nat.lt_succ_self t) k hk i

/-- Communication-round trajectory `x^t` of single-gossip `DFedSAM` (`Q = 1`). -/
def dfedSAMTraj (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ℕ → Fin m → EuclideanSpace ℝ (Fin d) :=
  dfedSAMMGSTraj W F η ρ K 1 s x₀

/-- Defining equation for `dfedSAMTraj`. -/
theorem dfedSAMTraj_def (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    dfedSAMTraj W F η ρ K s x₀ = dfedSAMMGSTraj W F η ρ K 1 s x₀ := by rfl

@[simp]
theorem dfedSAMTraj_zero (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    dfedSAMTraj W F η ρ K s x₀ 0 = x₀ := by rfl

@[simp]
theorem dfedSAMTraj_succ (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K : ℕ)
    (s : ℕ → ℕ → Fin m → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dfedSAMTraj W F η ρ K s x₀ (t + 1) =
      gossipStep W (localSAMOut F η ρ K s (dfedSAMTraj W F η ρ K s x₀ t) t) := by rfl

/-- Stochastic rollout `ω ↦ x^t(ω)` of `DFedSAM-MGS` driven by random mini-batch samples `ξ`. -/
def dfedSAMMGSRun (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : Fin m → EuclideanSpace ℝ (Fin d) :=
  dfedSAMMGSTraj W F η ρ K Q (fun r k i ↦ ξ r k i ω) x₀ t

/-- Defining equation for `dfedSAMMGSRun`. -/
theorem dfedSAMMGSRun_def (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω =
      dfedSAMMGSTraj W F η ρ K Q (fun r k i ↦ ξ r k i ω) x₀ t := by rfl

@[simp, grind =]
theorem dfedSAMMGSRun_apply (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K Q : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    dfedSAMMGSRun W F η ρ K Q ξ x₀ t ω =
      dfedSAMMGSTraj W F η ρ K Q (fun r k i ↦ ξ r k i ω) x₀ t := by rfl

/-- Stochastic rollout `ω ↦ x^t(ω)` of single-gossip `DFedSAM` (`Q = 1`). -/
def dfedSAMRun (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) : Fin m → EuclideanSpace ℝ (Fin d) :=
  dfedSAMMGSRun W F η ρ K 1 ξ x₀ t ω

/-- Defining equation for `dfedSAMRun`. -/
theorem dfedSAMRun_def (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    dfedSAMRun W F η ρ K ξ x₀ = dfedSAMMGSRun W F η ρ K 1 ξ x₀ := by rfl

@[simp, grind =]
theorem dfedSAMRun_apply (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Fin m → EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (η ρ : ℝ) (K : ℕ)
    (ξ : ℕ → ℕ → Fin m → Ω → Ξ) (x₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : Ω) :
    dfedSAMRun W F η ρ K ξ x₀ t ω =
      dfedSAMMGSTraj W F η ρ K 1 (fun r k i ↦ ξ r k i ω) x₀ t := by rfl

/-- Client-averaged model vector `x̄ = (1 / m) • ∑_{i=1}^m x(i)`. -/
def avgModel (x : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, x i

/-- Defining equation for `avgModel`. -/
theorem avgModel_def (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    avgModel x = (m : ℝ)⁻¹ • ∑ i : Fin m, x i := by rfl

/-- Pointwise formula for `avgModel`. -/
theorem avgModel_apply (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    avgModel x = (m : ℝ)⁻¹ • ∑ i : Fin m, x i := by rfl

/-- Averaging a constant client assignment returns that vector when `0 < m`. -/
@[simp]
theorem avgModel_const {m : ℕ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin d)) :
    avgModel (fun _ : Fin m ↦ v) = v := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [avgModel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ m v, inv_smul_smul₀ hm0]

/-- Consensus initialization predicate `∀ i, x₀ i = avgModel x₀`. -/
def IsConsensusInit (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin m, x₀ i = avgModel x₀

/-- Defining equation for `IsConsensusInit`. -/
theorem isConsensusInit_def (x₀ : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsConsensusInit x₀ = ∀ i : Fin m, x₀ i = avgModel x₀ := by rfl

@[simp, grind =]
theorem isConsensusInit_iff {x₀ : Fin m → EuclideanSpace ℝ (Fin d)} :
    IsConsensusInit x₀ ↔ ∀ i : Fin m, x₀ i = avgModel x₀ := by rfl

/-- Constant client initializations satisfy `IsConsensusInit`. -/
theorem isConsensusInit_const {m : ℕ} (hm : 0 < m) (v : EuclideanSpace ℝ (Fin d)) :
    IsConsensusInit (fun _ : Fin m ↦ v) := by
  intro _
  exact (avgModel_const hm v).symm

/-- Zero client initialization satisfies `IsConsensusInit`. -/
theorem isConsensusInit_zero :
    IsConsensusInit (0 : Fin m → EuclideanSpace ℝ (Fin d)) := by
  intro _
  simp [avgModel]

end Algorithms

end Papers.arxiv_2302_04083
