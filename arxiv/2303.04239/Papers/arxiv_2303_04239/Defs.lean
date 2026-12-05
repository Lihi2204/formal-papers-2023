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

public import PaperLib.Probability.MarkovChain.KendallErgodicity
public import PaperLib.Probability.MarkovChain.NummelinSplitting
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Renewal.Countdown.Invariant
public import TauCeti.Probability.Renewal.Countdown.Mass

/-!
# Core Definitions for `Yet Another Quantitative Harris Theorem` (`arXiv:2303.04239`)

Core mathematical definitions from Section 2 and Appendices A–C of Christopher DuPre,
*Yet Another Quantitative Harris Theorem* (`arXiv:2303.04239`), built on canonical `Mathlib`,
`TauCeti`, and `PaperLib` Markov-chain carriers:

* `weightedNorm`, `IsWeightedBounded`: `V`-weighted supremum norm `‖ϕ‖_V = sup_x |ϕ(x)| / V(x)`.
* `IsFosterDrift`, `IsQuantSmallSet`, `IsQuantPetite`: drift, minorized small-set, and
  quantitative petiteness conditions, with projection and integrability APIs.
* `IsAtom`, `tabooMeasure`: Markov kernel atom and taboo transition measures `{}_B P^n(x, ·)`.
* `IsIncrementDist`, `renewalSeq`, `seqConv`, `delayedRenewalSeq`, `stationaryDelay`,
  `stationaryLimit`, `forwardRecurrenceKernel`, `coupledForwardKernel`, `couplingTime`,
  `splicedCoord`: discrete renewal theory and forward-recurrence product coupling.
* `splitMeasure`, `splitSmallSet`, `splitAtom`, `splitKernel`, `splitV`:
  Nummelin `δ / 2` splitting bridge to `ProbabilityTheory.nummelinSplitKernel`.
-/

noncomputable section

namespace Papers.arxiv_2303_04239

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

public section

/-! ### 1. Weighted Supremum Norm and Pure Split Sets -/

section PureWeighted

variable {S : Type*}

/-- `V`-weighted supremum norm `‖ϕ‖_V := sup_{x ∈ S} |ϕ x| / V x`. -/
def weightedNorm (V ϕ : S → ℝ) : ℝ :=
  sSup (Set.range fun x : S ↦ |ϕ x| / V x)

/-- Definitional unfolding of `weightedNorm`. -/
theorem weightedNorm_def (V ϕ : S → ℝ) :
    weightedNorm V ϕ = sSup (Set.range fun x : S ↦ |ϕ x| / V x) := by rfl

/-- Predicate asserting that `ϕ` has finite `V`-weighted norm (`‖ϕ‖_V < ∞`). -/
def IsWeightedBounded (V ϕ : S → ℝ) : Prop :=
  BddAbove (Set.range fun x : S ↦ |ϕ x| / V x)

/-- Definitional unfolding of `IsWeightedBounded`. -/
theorem isWeightedBounded_def (V ϕ : S → ℝ) :
    IsWeightedBounded V ϕ = BddAbove (Set.range fun x : S ↦ |ϕ x| / V x) := by rfl

/-- Characterization of `IsWeightedBounded` when `V` is strictly positive. -/
theorem isWeightedBounded_iff_exists {V ϕ : S → ℝ} (hVpos : ∀ x, 0 < V x) :
    IsWeightedBounded V ϕ ↔ ∃ K : ℝ, ∀ x : S, |ϕ x| ≤ K * V x := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun x ↦ ?_⟩
    exact (div_le_iff₀ (hVpos x)).mp (hK ⟨x, rfl⟩)
  · rintro ⟨K, hK⟩
    refine ⟨K, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (div_le_iff₀ (hVpos x)).mpr (hK x)

/-- For `1 ≤ V` on a state space, `weightedNorm V ϕ ≥ 0`. -/
theorem weightedNorm_nonneg {V ϕ : S → ℝ} (hV1 : ∀ x, 1 ≤ V x) :
    0 ≤ weightedNorm V ϕ := by
  rw [weightedNorm_def]
  exact Real.sSup_nonneg (by
    rintro _ ⟨x, rfl⟩
    exact div_nonneg (abs_nonneg _) (zero_le_one.trans (hV1 x)))

/-- Pointwise domination `|ϕ x| ≤ weightedNorm V ϕ * V x` under `IsWeightedBounded V ϕ`. -/
theorem abs_le_weightedNorm_mul {V ϕ : S → ℝ} (hVpos : ∀ x, 0 < V x)
    (hbdd : IsWeightedBounded V ϕ) (x : S) :
    |ϕ x| ≤ weightedNorm V ϕ * V x := by
  rw [weightedNorm_def]
  exact (div_le_iff₀ (hVpos x)).mp (le_csSup hbdd ⟨x, rfl⟩)

/-- If `∀ x, |ϕ x| ≤ C * V x` on a nonempty space with `0 < V`, then `weightedNorm V ϕ ≤ C`. -/
theorem weightedNorm_le_of_forall_le [Nonempty S] {V ϕ : S → ℝ} (hVpos : ∀ x, 0 < V x)
    {C : ℝ} (hle : ∀ x, |ϕ x| ≤ C * V x) :
    weightedNorm V ϕ ≤ C := by
  rw [weightedNorm_def]
  exact csSup_le (Set.range_nonempty _) (by
    rintro _ ⟨x, rfl⟩
    exact (div_le_iff₀ (hVpos x)).mpr (hle x))

/-- **Split Lyapunov function** `V̂(x, i) = V(x)` on `S × Bool` (Appendix C, L236). -/
def splitV (V : S → ℝ) (p : S × Bool) : ℝ := V p.1

/-- Definitional unfolding of `splitV`. -/
@[simp]
theorem splitV_apply (V : S → ℝ) (p : S × Bool) : splitV V p = V p.1 := by rfl

/-- **Split atom** `α = U₁ = U × {true}` on `S × Bool` (Appendix C, L245). -/
def splitAtom (U : Set S) : Set (S × Bool) := U ×ˢ ({true} : Set Bool)

/-- Characterization of membership in `splitAtom U`. -/
@[simp]
theorem mem_splitAtom_iff {U : Set S} {p : S × Bool} :
    p ∈ splitAtom U ↔ p.1 ∈ U ∧ p.2 = true := by
  simp [splitAtom]

/-- **Split small set** `U₀ ∪ U₁ = U × Bool` on `S × Bool` (Appendix C, L254). -/
def splitSmallSet (U : Set S) : Set (S × Bool) := U ×ˢ (Set.univ : Set Bool)

/-- Characterization of membership in `splitSmallSet U`. -/
@[simp]
theorem mem_splitSmallSet_iff {U : Set S} {p : S × Bool} :
    p ∈ splitSmallSet U ↔ p.1 ∈ U := by
  simp [splitSmallSet]

end PureWeighted

/-! ### 2. Kernel Powers, Drift, Small Sets, Petiteness, Atoms, and Taboo Measures -/

section CoreSetting

variable {S : Type*} [MeasurableSpace S]

/-- `n`-step kernel action on an observable `f : S → ℝ`: `(P^n f)(x) = ∫ y, f y ∂((κ ^ n) x)`. -/
def kernelPowFun (κ : Kernel S S) (n : ℕ) (f : S → ℝ) (x : S) : ℝ :=
  ∫ y, f y ∂((κ ^ n) x)

/-- Definitional unfolding of `kernelPowFun`. -/
theorem kernelPowFun_def (κ : Kernel S S) (n : ℕ) (f : S → ℝ) (x : S) :
    kernelPowFun κ n f x = ∫ y, f y ∂((κ ^ n) x) := by rfl

/-- Evaluation of `kernelPowFun` at a state `x`. -/
@[simp]
theorem kernelPowFun_apply (κ : Kernel S S) (n : ℕ) (f : S → ℝ) (x : S) :
    kernelPowFun κ n f x = ∫ y, f y ∂((κ ^ n) x) := by rfl

/-- One-step kernel action on `f`: `(P f)(x) = ∫ y, f y ∂(κ x)`. -/
theorem kernelPowFun_one (κ : Kernel S S) (f : S → ℝ) (x : S) :
    kernelPowFun κ 1 f x = ∫ y, f y ∂(κ x) := by
  rw [kernelPowFun_apply, pow_one]

/-- **Quantitative small-set condition** from Theorem 2.1(a): `U` is measurable, `δ > 0`, `μ` is a
probability measure supported on `U` (`μ U = 1`), and `κ x B ≥ δ μ B` for all `x ∈ U` and
measurable `B`. -/
def IsQuantSmallSet (κ : Kernel S S) (U : Set S) (δ : ℝ) (μ : Measure S) : Prop :=
  MeasurableSet U ∧ 0 < δ ∧ μ U = 1 ∧ IsSmallSetDoeblinMinorized κ U δ μ

/-- Definitional unfolding of `IsQuantSmallSet`. -/
theorem isQuantSmallSet_def (κ : Kernel S S) (U : Set S) (δ : ℝ) (μ : Measure S) :
    IsQuantSmallSet κ U δ μ =
      (MeasurableSet U ∧ 0 < δ ∧ μ U = 1 ∧ IsSmallSetDoeblinMinorized κ U δ μ) := by rfl

/-- Characterization of `IsQuantSmallSet`. -/
@[simp]
theorem isQuantSmallSet_iff {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S} :
    IsQuantSmallSet κ U δ μ ↔
      MeasurableSet U ∧ 0 < δ ∧ μ U = 1 ∧ IsSmallSetDoeblinMinorized κ U δ μ := by rfl

/-- Measurability of the small set `U`. -/
theorem IsQuantSmallSet.measurableSet {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S}
    (h : IsQuantSmallSet κ U δ μ) : MeasurableSet U := h.1

/-- Positivity of the minorization constant `δ`. -/
theorem IsQuantSmallSet.delta_pos {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S}
    (h : IsQuantSmallSet κ U δ μ) : 0 < δ := h.2.1

/-- The minorizing measure assigns mass `1` to `U`. -/
theorem IsQuantSmallSet.measure_eq_one {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S}
    (h : IsQuantSmallSet κ U δ μ) : μ U = 1 := h.2.2.1

/-- Underlying `IsSmallSetDoeblinMinorized` predicate. -/
theorem IsQuantSmallSet.smallSetDoeblin {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S}
    (h : IsQuantSmallSet κ U δ μ) : IsSmallSetDoeblinMinorized κ U δ μ := h.2.2.2

/-- The minorizing measure `μ` is a probability measure. -/
theorem IsQuantSmallSet.isProbabilityMeasure {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S}
    (h : IsQuantSmallSet κ U δ μ) : IsProbabilityMeasure μ :=
  h.smallSetDoeblin.isProbabilityMeasure

/-- The small set `U` is nonempty under `IsQuantSmallSet`. -/
theorem IsQuantSmallSet.nonempty {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S}
    (h : IsQuantSmallSet κ U δ μ) : U.Nonempty := by
  by_contra hne
  have hem : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
  have hu := h.measure_eq_one
  rw [hem, measure_empty] at hu
  exact zero_ne_one hu

/-- Under `IsQuantSmallSet` for a Markov kernel `κ`, `δ ≤ 1`. -/
theorem IsQuantSmallSet.delta_le_one {κ : Kernel S S} [IsMarkovKernel κ] {U : Set S}
    {δ : ℝ} {μ : Measure S} (h : IsQuantSmallSet κ U δ μ) : δ ≤ 1 :=
  h.smallSetDoeblin.eps_le_one h.nonempty

/-- **Lyapunov–Foster drift condition** from Theorem 2.1(b) and Theorem A.1: measurable `V ≥ 1`,
`0 < lam < 1`, `0 ≤ b`, measurable `C`, `V` integrable under every transition `κ x`, and
`∫ V ∂(κ x) ≤ lam * V x + b * 1_C(x)`. -/
def IsFosterDrift (κ : Kernel S S) (V : S → ℝ) (lam b : ℝ) (C : Set S) : Prop :=
  Measurable V ∧ (∀ x, 1 ≤ V x) ∧ 0 < lam ∧ lam < 1 ∧ 0 ≤ b ∧ MeasurableSet C ∧
    (∀ x, Integrable V (κ x)) ∧
    ∀ x, ∫ y, V y ∂(κ x) ≤ lam * V x + C.indicator (fun _ ↦ b) x

/-- Definitional unfolding of `IsFosterDrift`. -/
theorem isFosterDrift_def (κ : Kernel S S) (V : S → ℝ) (lam b : ℝ) (C : Set S) :
    IsFosterDrift κ V lam b C =
      (Measurable V ∧ (∀ x, 1 ≤ V x) ∧ 0 < lam ∧ lam < 1 ∧ 0 ≤ b ∧ MeasurableSet C ∧
        (∀ x, Integrable V (κ x)) ∧
        ∀ x, ∫ y, V y ∂(κ x) ≤ lam * V x + C.indicator (fun _ ↦ b) x) := by rfl

/-- Characterization of `IsFosterDrift`. -/
@[simp]
theorem isFosterDrift_iff {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S} :
    IsFosterDrift κ V lam b C ↔
      Measurable V ∧ (∀ x, 1 ≤ V x) ∧ 0 < lam ∧ lam < 1 ∧ 0 ≤ b ∧ MeasurableSet C ∧
        (∀ x, Integrable V (κ x)) ∧
        ∀ x, ∫ y, V y ∂(κ x) ≤ lam * V x + C.indicator (fun _ ↦ b) x := by rfl

/-- Measurability of the Lyapunov function `V`. -/
theorem IsFosterDrift.measurable {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) : Measurable V := h.1

/-- Pointwise lower bound `1 ≤ V x`. -/
theorem IsFosterDrift.one_le {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) (x : S) : 1 ≤ V x := h.2.1 x

/-- Positivity of the drift contraction rate `lam`. -/
theorem IsFosterDrift.lam_pos {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) : 0 < lam := h.2.2.1

/-- Strict upper bound `lam < 1`. -/
theorem IsFosterDrift.lam_lt_one {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) : lam < 1 := h.2.2.2.1

/-- Nonnegativity of `b`. -/
theorem IsFosterDrift.b_nonneg {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) : 0 ≤ b := h.2.2.2.2.1

/-- Measurability of the drift set `C`. -/
theorem IsFosterDrift.measurableSet {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) : MeasurableSet C := h.2.2.2.2.2.1

/-- Integrability of `V` against every transition `κ x`. -/
theorem IsFosterDrift.integrable {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) (x : S) : Integrable V (κ x) := h.2.2.2.2.2.2.1 x

/-- Pointwise drift inequality `∫ V ∂(κ x) ≤ lam * V x + C.indicator (fun _ ↦ b) x`. -/
theorem IsFosterDrift.drift_le {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) (x : S) :
    ∫ y, V y ∂(κ x) ≤ lam * V x + C.indicator (fun _ ↦ b) x := h.2.2.2.2.2.2.2 x

/-- Extended-real drift inequality `∫⁻ y, ENNReal.ofReal (V y) ∂(κ x) ≤ ...`. -/
theorem IsFosterDrift.lintegral_drift_le {κ : Kernel S S} {V : S → ℝ} {lam b : ℝ} {C : Set S}
    (h : IsFosterDrift κ V lam b C) (x : S) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂(κ x) ≤
      ENNReal.ofReal (lam * V x) + C.indicator (fun _ ↦ ENNReal.ofReal b) x := by
  have hVnn : ∀ y, 0 ≤ V y := fun y ↦ zero_le_one.trans (h.one_le y)
  have hl1 : 0 ≤ lam * V x := mul_nonneg h.lam_pos.le (hVnn x)
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable x) (ae_of_all _ hVnn)]
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx, ← ENNReal.ofReal_add hl1 h.b_nonneg]
    exact ENNReal.ofReal_le_ofReal (by simpa [hx] using h.drift_le x)
  · rw [indicator_of_notMem hx, add_zero]
    exact ENNReal.ofReal_le_ofReal (by simpa [hx] using h.drift_le x)

/-- **Quantitative petiteness condition** from Theorem 2.1(c) and Corollary A.2:
`1 ≤ N₀`, `0 < c`, and `inf_{x ∈ C} ℙ_x(τ_B ≤ N₀) ≥ c`. -/
def IsQuantPetite (κ : Kernel S S) [IsMarkovKernel κ] (C B : Set S) (N₀ : ℕ) (c : ℝ) : Prop :=
  1 ≤ N₀ ∧ 0 < c ∧
    ∀ x ∈ C, ENNReal.ofReal c ≤
      markovChainLaw (Measure.dirac x) κ {ω | firstReturnTime B ω ≤ (N₀ : WithTop ℕ)}

/-- Definitional unfolding of `IsQuantPetite`. -/
theorem isQuantPetite_def (κ : Kernel S S) [IsMarkovKernel κ] (C B : Set S) (N₀ : ℕ) (c : ℝ) :
    IsQuantPetite κ C B N₀ c =
      (1 ≤ N₀ ∧ 0 < c ∧ ∀ x ∈ C, ENNReal.ofReal c ≤
        markovChainLaw (Measure.dirac x) κ {ω | firstReturnTime B ω ≤ (N₀ : WithTop ℕ)}) := by
  rfl

/-- Characterization of `IsQuantPetite`. -/
@[simp]
theorem isQuantPetite_iff {κ : Kernel S S} [IsMarkovKernel κ] {C B : Set S} {N₀ : ℕ} {c : ℝ} :
    IsQuantPetite κ C B N₀ c ↔
      1 ≤ N₀ ∧ 0 < c ∧ ∀ x ∈ C, ENNReal.ofReal c ≤
        markovChainLaw (Measure.dirac x) κ {ω | firstReturnTime B ω ≤ (N₀ : WithTop ℕ)} := by
  rfl

/-- Positivity of `N₀` under `IsQuantPetite`. -/
theorem IsQuantPetite.one_le {κ : Kernel S S} [IsMarkovKernel κ] {C B : Set S} {N₀ : ℕ}
    {c : ℝ} (h : IsQuantPetite κ C B N₀ c) : 1 ≤ N₀ := h.1

/-- Positivity of `c` under `IsQuantPetite`. -/
theorem IsQuantPetite.c_pos {κ : Kernel S S} [IsMarkovKernel κ] {C B : Set S} {N₀ : ℕ}
    {c : ℝ} (h : IsQuantPetite κ C B N₀ c) : 0 < c := h.2.1

/-- Hitting probability lower bound on `C` under `IsQuantPetite`. -/
theorem IsQuantPetite.le_prob {κ : Kernel S S} [IsMarkovKernel κ] {C B : Set S} {N₀ : ℕ}
    {c : ℝ} (h : IsQuantPetite κ C B N₀ c) {x : S} (hx : x ∈ C) :
    ENNReal.ofReal c ≤
      markovChainLaw (Measure.dirac x) κ {ω | firstReturnTime B ω ≤ (N₀ : WithTop ℕ)} :=
  h.2.2 x hx

/-- **Atom** of a transition kernel `κ` (Appendix C, Definition L226–229): a measurable set `α`
on which the transition measure `κ x` is constant (`κ x = ν` for all `x ∈ α`) for some
probability measure `ν`. -/
def IsAtom (κ : Kernel S S) (α : Set S) : Prop :=
  MeasurableSet α ∧ ∃ ν : Measure S, IsProbabilityMeasure ν ∧ ∀ x ∈ α, κ x = ν

/-- Definitional unfolding of `IsAtom`. -/
theorem isAtom_def (κ : Kernel S S) (α : Set S) :
    IsAtom κ α =
      (MeasurableSet α ∧ ∃ ν : Measure S, IsProbabilityMeasure ν ∧ ∀ x ∈ α, κ x = ν) := by rfl

/-- Characterization of `IsAtom`. -/
@[simp]
theorem isAtom_iff {κ : Kernel S S} {α : Set S} :
    IsAtom κ α ↔
      MeasurableSet α ∧ ∃ ν : Measure S, IsProbabilityMeasure ν ∧ ∀ x ∈ α, κ x = ν := by rfl

/-- **Taboo measure** `{}_B P^n(x, A) := ℙ_x(Φ^n ∈ A, τ_B ≥ n)` (Appendix C, Definition L256–258)
defined as the `n`-step path law restricted to `{τ_B ≥ n}` and pushed forward to time `n`.
(For `n = 0`, `{ω | 0 ≤ τ_B ω} = univ` so `tabooMeasure κ B 0 x = Measure.dirac x` for Markov `κ`;
for `n ≥ 1` it matches the paper's `{}_B P^n(x, ·)`). -/
def tabooMeasure (κ : Kernel S S) [IsMarkovKernel κ] (B : Set S) (n : ℕ) (x : S) : Measure S :=
  ((markovChainLaw (Measure.dirac x) κ).restrict
    {ω : ℕ → S | (n : WithTop ℕ) ≤ firstReturnTime B ω}).map (fun ω ↦ ω n)

/-- Definitional unfolding of `tabooMeasure`. -/
theorem tabooMeasure_def (κ : Kernel S S) [IsMarkovKernel κ] (B : Set S) (n : ℕ) (x : S) :
    tabooMeasure κ B n x =
      ((markovChainLaw (Measure.dirac x) κ).restrict
        {ω : ℕ → S | (n : WithTop ℕ) ≤ firstReturnTime B ω}).map (fun ω ↦ ω n) := by rfl

/-- Eventwise evaluation of `tabooMeasure` on a measurable set `A`. -/
@[simp]
theorem tabooMeasure_apply (κ : Kernel S S) [IsMarkovKernel κ] (B : Set S) (n : ℕ) (x : S)
    {A : Set S} (hA : MeasurableSet A) :
    tabooMeasure κ B n x A =
      markovChainLaw (Measure.dirac x) κ
        {ω : ℕ → S | ω n ∈ A ∧ (n : WithTop ℕ) ≤ firstReturnTime B ω} := by
  rw [tabooMeasure_def, Measure.map_apply (measurable_pi_apply n) hA,
    Measure.restrict_apply (hA.preimage (measurable_pi_apply n))]
  rfl

/-- At `n = 1`, `tabooMeasure κ B 1 x = κ x` since `1 ≤ firstReturnTime B ω` always holds. -/
@[simp]
theorem tabooMeasure_one (κ : Kernel S S) [IsMarkovKernel κ] (B : Set S) (x : S) :
    tabooMeasure κ B 1 x = κ x := by
  have huniv : {ω : ℕ → S | ((1 : ℕ) : WithTop ℕ) ≤ firstReturnTime B ω} = Set.univ := by
    ext ω
    simpa [Nat.cast_withTop] using one_le_firstReturnTime B ω
  rw [tabooMeasure_def, huniv, Measure.restrict_univ, Measure.markovChainLaw_map_eval, pow_one,
    Measure.dirac_bind κ.measurable]

/-- `tabooMeasure κ B n x` is a finite measure bounded above by `(κ ^ n) x`. -/
theorem tabooMeasure_le_pow (κ : Kernel S S) [IsMarkovKernel κ] (B : Set S) (n : ℕ) (x : S) :
    tabooMeasure κ B n x ≤ (κ ^ n) x := by
  rw [tabooMeasure_def]
  refine (Measure.map_mono Measure.restrict_le_self (measurable_pi_apply n)).trans_eq ?_
  rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ n).measurable]

end CoreSetting

/-! ### 3. Renewal Sequences, Forward-Recurrence Chain, and Coupling Time (Appendix B) -/

section RenewalDefs

/-- An **increment distribution** `p : ℕ → ℝ` supported on `ℕ_{\ge 1}` (`p 0 = 0`, `p n ≥ 0`,
`∑_{n ≥ 1} p(n) = 1`). -/
def IsIncrementDist (p : ℕ → ℝ) : Prop :=
  p 0 = 0 ∧ (∀ n, 0 ≤ p n) ∧ HasSum (fun n ↦ p (n + 1)) 1

/-- Definitional unfolding of `IsIncrementDist`. -/
theorem isIncrementDist_def (p : ℕ → ℝ) :
    IsIncrementDist p = (p 0 = 0 ∧ (∀ n, 0 ≤ p n) ∧ HasSum (fun n ↦ p (n + 1)) 1) := by rfl

/-- Characterization of `IsIncrementDist`. -/
@[simp]
theorem isIncrementDist_iff {p : ℕ → ℝ} :
    IsIncrementDist p ↔ p 0 = 0 ∧ (∀ n, 0 ≤ p n) ∧ HasSum (fun n ↦ p (n + 1)) 1 := by rfl

/-- An increment distribution has `p 0 = 0`. -/
theorem IsIncrementDist.zero {p : ℕ → ℝ} (h : IsIncrementDist p) : p 0 = 0 := h.1

/-- An increment distribution is pointwise nonnegative. -/
theorem IsIncrementDist.nonneg {p : ℕ → ℝ} (h : IsIncrementDist p) (n : ℕ) : 0 ≤ p n := h.2.1 n

/-- An increment distribution has `HasSum p 1` over all `n : ℕ`. -/
theorem IsIncrementDist.hasSum {p : ℕ → ℝ} (h : IsIncrementDist p) : HasSum p 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [h.zero] using h.2.2

/-- An increment distribution is summable over `ℕ`. -/
theorem IsIncrementDist.summable {p : ℕ → ℝ} (h : IsIncrementDist p) : Summable p :=
  h.hasSum.summable

/-- Total sum `∑' n, p n = 1` for an increment distribution. -/
theorem IsIncrementDist.tsum_eq_one {p : ℕ → ℝ} (h : IsIncrementDist p) : ∑' n, p n = 1 :=
  h.hasSum.tsum_eq

/-- Total positive-index sum `∑' n, p (n + 1) = 1` for an increment distribution. -/
theorem IsIncrementDist.tsum_succ_eq_one {p : ℕ → ℝ} (h : IsIncrementDist p) :
    ∑' n, p (n + 1) = 1 :=
  h.2.2.tsum_eq

/-- Every value `p n` of an increment distribution satisfies `p n ≤ 1`. -/
theorem IsIncrementDist.le_one {p : ℕ → ℝ} (h : IsIncrementDist p) (n : ℕ) : p n ≤ 1 :=
  (h.summable.le_tsum n fun m _ ↦ h.nonneg m).trans_eq h.tsum_eq_one

/-- The probability measure on `ℕ` associated with an increment distribution `p : ℕ → ℝ`. -/
def incrementMeasure (p : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (p n) • Measure.dirac n

/-- Evaluation of `incrementMeasure p` on a singleton `{n}`. -/
@[simp]
theorem incrementMeasure_singleton (p : ℕ → ℝ) (n : ℕ) :
    incrementMeasure p {n} = ENNReal.ofReal (p n) := by
  rw [incrementMeasure, Measure.sum_apply_of_countable, tsum_eq_single n]
  · simp
  · intro m hm
    simp [hm]

/-- `incrementMeasure p {0} = 0` when `IsIncrementDist p`. -/
theorem IsIncrementDist.incrementMeasure_zero {p : ℕ → ℝ} (h : IsIncrementDist p) :
    incrementMeasure p {0} = 0 := by
  simp [h.zero]

/-- `incrementMeasure p` is a probability measure whenever `IsIncrementDist p`. -/
theorem IsIncrementDist.isProbabilityMeasure_incrementMeasure {p : ℕ → ℝ}
    (h : IsIncrementDist p) : IsProbabilityMeasure (incrementMeasure p) := by
  refine ⟨?_⟩
  rw [incrementMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg h.nonneg h.summable, h.tsum_eq_one, ENNReal.ofReal_one]

/-- **Zero-delay renewal sequence** `u(n)` defined recursively by `u(0) = 1` and
`u(n + 1) = ∑_{k=1}^{n+1} p(k) u(n + 1 - k)`. -/
def renewalSeq (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ k ∈ Finset.range (n + 1), p (k + 1) * renewalSeq p (n - k)

/-- `renewalSeq p 0 = 1`. -/
@[simp]
theorem renewalSeq_zero (p : ℕ → ℝ) : renewalSeq p 0 = 1 := by rw [renewalSeq]

/-- Recursive identity for `renewalSeq p (n + 1)`. -/
theorem renewalSeq_succ (p : ℕ → ℝ) (n : ℕ) :
    renewalSeq p (n + 1) = ∑ k ∈ Finset.range (n + 1), p (k + 1) * renewalSeq p (n - k) := by
  rw [renewalSeq]

/-- **Discrete convolution** `(a * b)(n) = ∑_{k=0}^n a(k) b(n - k)` of sequences on `ℕ`. -/
def seqConv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- Definitional unfolding of `seqConv`. -/
theorem seqConv_def (a b : ℕ → ℝ) (n : ℕ) :
    seqConv a b n = ∑ k ∈ Finset.range (n + 1), a k * b (n - k) := by rfl

/-- **Delayed renewal sequence** `v_d(n) = (d * u)(n)` (Appendix B, L139). -/
def delayedRenewalSeq (p d : ℕ → ℝ) (n : ℕ) : ℝ :=
  seqConv d (renewalSeq p) n

/-- Definitional unfolding of `delayedRenewalSeq`. -/
theorem delayedRenewalSeq_def (p d : ℕ → ℝ) (n : ℕ) :
    delayedRenewalSeq p d n = seqConv d (renewalSeq p) n := by rfl

/-- **Stationary forward-recurrence delay distribution** `e(n) = (∑_{j ≥ n+1} p(j)) / ∑ k p(k)`
(Appendix B, eq. L141). -/
def stationaryDelay (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑' j : ℕ, p (n + 1 + j)) / (∑' k : ℕ, (k : ℝ) * p k)

/-- Definitional unfolding of `stationaryDelay`. -/
theorem stationaryDelay_def (p : ℕ → ℝ) (n : ℕ) :
    stationaryDelay p n = (∑' j : ℕ, p (n + 1 + j)) / (∑' k : ℕ, (k : ℝ) * p k) := by rfl

/-- **Stationary renewal limit** `π(1) = (∑_{k ≥ 1} k p(k))⁻¹` (Appendix B, L144). -/
def stationaryLimit (p : ℕ → ℝ) : ℝ :=
  (∑' k : ℕ, (k : ℝ) * p k)⁻¹

/-- Definitional unfolding of `stationaryLimit`. -/
theorem stationaryLimit_def (p : ℕ → ℝ) :
    stationaryLimit p = (∑' k : ℕ, (k : ℝ) * p k)⁻¹ := by rfl

/-- **Forward recurrence time chain** on `ℕ` (shifted to `0`-indexed residual life, so state `0`
represents paper's state `1`): literally TauCeti's `countdownKernel` for the `pred`-shifted gap law
`(incrementMeasure p).map Nat.pred`. -/
def forwardRecurrenceKernel (p : ℕ → ℝ) : Kernel ℕ ℕ :=
  ((incrementMeasure p).map Nat.pred).countdownKernel

/-- Definitional unfolding of `forwardRecurrenceKernel`. -/
theorem forwardRecurrenceKernel_def (p : ℕ → ℝ) :
    forwardRecurrenceKernel p = ((incrementMeasure p).map Nat.pred).countdownKernel := by rfl

/-- `forwardRecurrenceKernel p` is a Markov kernel whenever `IsIncrementDist p`. -/
theorem IsIncrementDist.isMarkovKernel_forwardRecurrenceKernel {p : ℕ → ℝ}
    (h : IsIncrementDist p) : IsMarkovKernel (forwardRecurrenceKernel p) := by
  have : IsProbabilityMeasure (incrementMeasure p) := h.isProbabilityMeasure_incrementMeasure
  have : IsProbabilityMeasure ((incrementMeasure p).map Nat.pred) :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) .univ, Set.preimage_univ, measure_univ]⟩
  rw [forwardRecurrenceKernel_def]
  infer_instance

/-- **Independent product coupling chain** on `ℕ × ℕ` (Appendix B, L176–181). -/
def coupledForwardKernel (p : ℕ → ℝ) : Kernel (ℕ × ℕ) (ℕ × ℕ) :=
  forwardRecurrenceKernel p ∥ₖ forwardRecurrenceKernel p

/-- Definitional unfolding of `coupledForwardKernel`. -/
theorem coupledForwardKernel_def (p : ℕ → ℝ) :
    coupledForwardKernel p = forwardRecurrenceKernel p ∥ₖ forwardRecurrenceKernel p := by rfl

/-- `coupledForwardKernel p` is a Markov kernel whenever `IsIncrementDist p`. -/
theorem IsIncrementDist.isMarkovKernel_coupledForwardKernel {p : ℕ → ℝ}
    (h : IsIncrementDist p) : IsMarkovKernel (coupledForwardKernel p) := by
  have : IsMarkovKernel (forwardRecurrenceKernel p) := h.isMarkovKernel_forwardRecurrenceKernel
  rw [coupledForwardKernel_def]
  infer_instance

/-- **Coupling time** `T_{0,e} = inf {n ≥ 0 | X_n = 0 ∧ Y_n = 0}` on the coupled forward-recurrence
path space `ℕ → ℕ × ℕ` (Appendix B, Definition L148–151, in 0-indexed residual-life coordinates
where simultaneous renewal corresponds to reaching `(0, 0)`). -/
def couplingTime (ω : ℕ → ℕ × ℕ) : WithTop ℕ :=
  firstEntryTime ({(0, 0)} : Set (ℕ × ℕ)) ω

/-- Definitional unfolding of `couplingTime`. -/
theorem couplingTime_def (ω : ℕ → ℕ × ℕ) :
    couplingTime ω = firstEntryTime ({(0, 0)} : Set (ℕ × ℕ)) ω := by rfl

/-- **Spliced path** `V^{0,e}` following the first coordinate until `couplingTime` and the second
coordinate from `couplingTime` onward (Appendix B, L153–157). -/
def splicedCoord (ω : ℕ → ℕ × ℕ) (n : ℕ) : ℕ :=
  if (n : WithTop ℕ) < couplingTime ω then (ω n).1 else (ω n).2

/-- Definitional unfolding of `splicedCoord`. -/
theorem splicedCoord_def (ω : ℕ → ℕ × ℕ) (n : ℕ) :
    splicedCoord ω n = if (n : WithTop ℕ) < couplingTime ω then (ω n).1 else (ω n).2 := by rfl

end RenewalDefs

/-! ### 4. Nummelin `δ/2`-Splitting Bridge (Appendix C, L231–244) -/

section SplitDefs

variable {S : Type*} [MeasurableSpace S]

/-- Half-minorization weight `δ / 2` used in DuPre's Nummelin splitting
(`IsSmallSetDoeblinMinorized` at `δ / 2`). -/
theorem isSmallSetDoeblinMinorized_half {κ : Kernel S S} {U : Set S} {δ : ℝ} {μ : Measure S}
    (h : IsSmallSetDoeblinMinorized κ U δ μ) :
    IsSmallSetDoeblinMinorized κ U (δ / 2) μ :=
  h.mono_eps (by linarith [h.eps_nonneg]) (by linarith [h.eps_nonneg])

/-- **Nummelin `δ/2`-split lifted measure** `λ^*` on `S × Bool` (Appendix C, L232–235), where
`false` denotes `0` and `true` denotes `1`. -/
def splitMeasure {U : Set S} (hU : MeasurableSet U) (δ : ℝ) (ξ : Measure S) :
    Measure (S × Bool) :=
  nummelinLiftMeasure ξ hU (δ / 2)

/-- Definitional unfolding of `splitMeasure`. -/
theorem splitMeasure_def {U : Set S} (hU : MeasurableSet U) (δ : ℝ) (ξ : Measure S) :
    splitMeasure hU δ ξ = nummelinLiftMeasure ξ hU (δ / 2) := by rfl

/-- **Nummelin `δ/2`-split transition kernel** `P̂` on `S × Bool` (Appendix C, L237–244). -/
def splitKernel (κ : Kernel S S) {U : Set S} (hU : MeasurableSet U) (δ : ℝ) (μ : Measure S)
    (hmin : IsSmallSetDoeblinMinorized κ U δ μ) : Kernel (S × Bool) (S × Bool) :=
  nummelinSplitKernel κ hU (δ / 2) μ (isSmallSetDoeblinMinorized_half hmin)

/-- Definitional unfolding of `splitKernel`. -/
theorem splitKernel_def (κ : Kernel S S) {U : Set S} (hU : MeasurableSet U) (δ : ℝ)
    (μ : Measure S) (hmin : IsSmallSetDoeblinMinorized κ U δ μ) :
    splitKernel κ hU δ μ hmin =
      nummelinSplitKernel κ hU (δ / 2) μ (isSmallSetDoeblinMinorized_half hmin) := by rfl

/-- `splitKernel` is a Markov kernel whenever `κ` is Markov and `δ ≤ 2`. -/
theorem isMarkovKernel_splitKernel (κ : Kernel S S) [IsMarkovKernel κ] {U : Set S}
    (hU : MeasurableSet U) {δ : ℝ} {μ : Measure S} (hmin : IsSmallSetDoeblinMinorized κ U δ μ)
    (hδ2 : δ ≤ 2) :
    IsMarkovKernel (splitKernel κ hU δ μ hmin) := by
  rw [splitKernel_def]
  exact isMarkovKernel_nummelinSplitKernel κ hU (isSmallSetDoeblinMinorized_half hmin) (by linarith)

end SplitDefs

end

end Papers.arxiv_2303_04239
