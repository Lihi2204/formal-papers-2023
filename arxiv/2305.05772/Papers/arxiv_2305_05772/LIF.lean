module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard A. Moser, Michael Lunglmayr,
   "Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error
   Bounds", arXiv:2305.05772 (v1), https://arxiv.org/abs/2305.05772v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Leaky Integrate-and-Fire Neuron Models and Feedforward Spiking Neural Networks

Formalizes the continuous-time leaky integrate-and-fire (LIF) operator and layered feedforward
spiking neural networks from Section 2 of Moser & Lunglmayr
(`arXiv:2305.05772v1`), including *reset-to-zero*, *reset-by-subtraction*, and *reset-to-mod*
re-initialization modes, equivariance properties, and sub-threshold characterization. (The
discrete-time LIF models of Section 2 (Algorithm 1, Eq. (8)) are formalized in
`Papers/arxiv_2305_05772/DiscreteLIF.lean`.)

## Main declarations

* `Papers.arxiv_2305_05772.ResetMode`: the three membrane re-initialization modes
  (`resetToZero`, `resetBySubtraction`, `resetToMod`).
* `Papers.arxiv_2305_05772.fireSpike`: instantaneous threshold comparison and discharge rule
  returning `(spikeAmplitude, postResetPotential)`.
* `Papers.arxiv_2305_05772.lif`: continuous-time LIF endomorphism `ℝ →₀ ℝ → ℝ →₀ ℝ`, with
  `lif_zero`, `lif_support_subset`, `lif_single`, `lif_resetToMod_single`, `lif_neg`, `lif_scale`,
  `lif_mapDomain_add`, `lif_mapDomain_mul`, and `lif_eq_zero_iff`.
* `Papers.arxiv_2305_05772.FeedforwardSNN`, `Papers.arxiv_2305_05772.FeedforwardSNN.eval`:
  layered feedforward spiking neural network parameterized by weight matrices.

## Source correspondence

* `AlexSNN.tex` (Section 2, lines 161–260, 327–350):
  - Eq. (1)–(6): `ResetMode`, `fireSpike`, `lifTrace`, `lif`, `lif_single`,
    `lif_resetToMod_single`, `lif_eq_zero_iff`.
  - Eq. (9): `FeedforwardSNN`, `FeedforwardSNN.eval`.

## Formalization notes

None.
-/

public section

open Finset Function Set Filter Topology MeasureTheory PaperLib PaperLib.MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_05772

/-- Re-initialization mode applied after a leaky integrate-and-fire neuron reaches threshold. -/
inductive ResetMode : Type
  | resetToZero
  | resetBySubtraction
  | resetToMod
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore]
  instDecidableEqResetMode instReprResetMode instReprResetMode.repr

/-- Instantaneous threshold test and discharge rule for threshold `ϑ` and pre-reset potential `u`,
returning `(emittedSpikeAmplitude, postResetResidualPotential)`. -/
@[nolint defsWithUnderscore]
noncomputable def fireSpike (mode : ResetMode) (ϑ u : ℝ) : ℝ × ℝ :=
  if |u| < ϑ then (0, u)
  else
    let s : ℝ := if 0 ≤ u then ϑ else -ϑ
    match mode with
    | .resetToZero => (s, 0)
    | .resetBySubtraction => (s, u - s)
    | .resetToMod => (Real.truncZero (u / ϑ) * ϑ, u - Real.truncZero (u / ϑ) * ϑ)

theorem fireSpike_def (mode : ResetMode) (ϑ u : ℝ) :
    fireSpike mode ϑ u =
      if |u| < ϑ then (0, u)
      else
        let s : ℝ := if 0 ≤ u then ϑ else -ϑ
        match mode with
        | .resetToZero => (s, 0)
        | .resetBySubtraction => (s, u - s)
        | .resetToMod => (Real.truncZero (u / ϑ) * ϑ, u - Real.truncZero (u / ϑ) * ϑ) := by
  rfl

/-- Under `resetToMod` with `ϑ > 0`, `fireSpike` simplifies uniformly to integer-truncated
threshold quantization without a threshold branch split. -/
theorem fireSpike_resetToMod_eq {ϑ : ℝ} (hϑ : 0 < ϑ) (u : ℝ) :
    fireSpike .resetToMod ϑ u =
      (Real.truncZero (u / ϑ) * ϑ, u - Real.truncZero (u / ϑ) * ϑ) := by
  rw [fireSpike_def]
  split_ifs with hlt
  · have hdiv : |u / ϑ| < 1 := by
      rw [abs_div, abs_of_pos hϑ, div_lt_one hϑ]
      exact hlt
    have htr : Real.truncZero (u / ϑ) = 0 := by
      simp [Real.truncZero_eq_sign_mul_floor_abs, Int.floor_eq_zero_iff.mpr ⟨abs_nonneg _, hdiv⟩]
    simp [htr]
  · simp
  · simp

/-- Post-reset residual potential under `resetToMod` is strictly bounded in magnitude by `ϑ`. -/
theorem abs_fireSpike_resetToMod_snd_lt {ϑ : ℝ} (hϑ : 0 < ϑ) (u : ℝ) :
    |(fireSpike .resetToMod ϑ u).2| < ϑ := by
  rw [fireSpike_resetToMod_eq hϑ]
  exact Real.abs_sub_truncZero_div_mul_lt hϑ

@[simp]
theorem fireSpike_zero_potential (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    fireSpike mode ϑ 0 = (0, 0) := by
  simp [fireSpike_def, hϑ]

/-- An output spike is emitted (`(fireSpike mode ϑ u).1 ≠ 0`) if and only if `ϑ ≤ |u|`. -/
theorem fireSpike_fst_eq_zero_iff (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) (u : ℝ) :
    (fireSpike mode ϑ u).1 = 0 ↔ |u| < ϑ := by
  rw [fireSpike_def]
  rcases lt_or_ge |u| ϑ with hlt | hle
  · simp [hlt]
  · have hnlt : ¬|u| < ϑ := not_lt.mpr hle
    simp only [hnlt, ↓reduceIte]
    cases mode
    · split_ifs <;> simp [hϑ.ne', neg_ne_zero.mpr hϑ.ne']
    · split_ifs <;> simp [hϑ.ne', neg_ne_zero.mpr hϑ.ne']
    · constructor
      · intro h0
        have htr0 : ((Real.truncZero (u / ϑ) : ℤ) : ℝ) = 0 :=
          (mul_eq_zero.mp h0).resolve_right hϑ.ne'
        have htr : Real.truncZero (u / ϑ) = 0 := Int.cast_eq_zero.mp htr0
        have hdiv : |u / ϑ| < 1 := by
          have hrem := Real.abs_sub_truncZero_lt_one (u / ϑ)
          rwa [htr, Int.cast_zero, sub_zero] at hrem
        rw [abs_div, abs_of_pos hϑ, div_lt_one hϑ] at hdiv
        exact hnlt hdiv
      · intro hlt'; exact False.elim hlt'

/-- Symmetry of `fireSpike` under sign inversion of the membrane potential. -/
theorem fireSpike_neg (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) (u : ℝ) :
    fireSpike mode ϑ (-u) = (-(fireSpike mode ϑ u).1, -(fireSpike mode ϑ u).2) := by
  rw [fireSpike_def, fireSpike_def, abs_neg]
  rcases lt_or_ge |u| ϑ with hlt | hle
  · simp [hlt]
  · have hnlt : ¬|u| < ϑ := not_lt.mpr hle
    simp only [hnlt, ↓reduceIte]
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · have h1 : 0 ≤ -u := by linarith
      have h2 : ¬0 ≤ u := not_le.mpr hneg
      simp only [h1, h2, ↓reduceIte]
      cases mode <;> simp [Real.truncZero_neg, neg_div] <;> ring
    · exfalso; rw [abs_zero] at hle; linarith
    · have h1 : ¬0 ≤ -u := by linarith
      have h2 : 0 ≤ u := hpos.le
      simp only [h1, h2, ↓reduceIte]
      cases mode <;> simp [Real.truncZero_neg, neg_div] <;> ring

/-- Positive homogeneity of `fireSpike` under joint scaling of threshold and potential. -/
theorem fireSpike_scale (mode : ResetMode) {c ϑ : ℝ} (hc : 0 < c) (_hϑ : 0 < ϑ) (u : ℝ) :
    fireSpike mode (c * ϑ) (c * u) = (c * (fireSpike mode ϑ u).1, c * (fireSpike mode ϑ u).2) := by
  simp only [fireSpike_def, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc,
    mul_nonneg_iff_of_pos_left hc]
  split_ifs with hlt hu
  · simp
  · cases mode
    · simp
    · simp; ring
    · simp [mul_div_mul_left _ _ hc.ne']; constructor <;> ring
  · cases mode
    · simp
    · simp; ring
    · simp [mul_div_mul_left _ _ hc.ne']; constructor <;> ring

/-- Recursive `(spikeAmplitude, postResetResidual)` trace along the sorted support of `η`. -/
@[nolint defsWithUnderscore]
noncomputable def lifTrace (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    Fin η.support.card → ℝ × ℝ
  | ⟨0, hk⟩ => fireSpike mode ϑ (η (η.support.orderEmbOfFin rfl ⟨0, hk⟩))
  | ⟨k + 1, hk⟩ =>
    let t := η.support.orderEmbOfFin rfl
    let prev := (lifTrace mode ϑ α η ⟨k, by omega⟩).2
    fireSpike mode ϑ (prev * dampedKernel α (t ⟨k + 1, hk⟩ - t ⟨k, by omega⟩) + η (t ⟨k + 1, hk⟩))

@[simp]
theorem lifTrace_zero (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ)
    (h0 : 0 < η.support.card) :
    lifTrace mode ϑ α η ⟨0, h0⟩ = fireSpike mode ϑ (η (η.support.orderEmbOfFin rfl ⟨0, h0⟩)) := by
  simp [lifTrace]

@[simp]
theorem lifTrace_succ (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (k : ℕ)
    (hk : k + 1 < η.support.card) :
    lifTrace mode ϑ α η ⟨k + 1, hk⟩ =
      let t := η.support.orderEmbOfFin rfl
      fireSpike mode ϑ
        ((lifTrace mode ϑ α η ⟨k, by omega⟩).2 *
          dampedKernel α (t ⟨k + 1, hk⟩ - t ⟨k, by omega⟩) + η (t ⟨k + 1, hk⟩)) := by
  simp [lifTrace]

/-- Continuous-time leaky integrate-and-fire neuron operator `LIF_{ϑ, α} : (ℝ →₀ ℝ) → (ℝ →₀ ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def lif (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) : ℝ →₀ ℝ :=
  ∑ k : Fin η.support.card,
    Finsupp.single (η.support.orderEmbOfFin rfl k) ((lifTrace mode ϑ α η k).1)

theorem lif_def (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    lif mode ϑ α η =
      ∑ k : Fin η.support.card,
        Finsupp.single (η.support.orderEmbOfFin rfl k) ((lifTrace mode ϑ α η k).1) := by
  rfl

@[simp]
theorem lif_zero (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) : lif mode ϑ α 0 = 0 := by
  rw [lif_def]
  have hcard : (0 : ℝ →₀ ℝ).support.card = 0 := by simp
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := k.2; omega

private lemma finsupp_finset_sum_apply {ι β M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (β →₀ M)) (a : β) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.add_apply, ih]

private lemma finsupp_mapDomain_finset_sum {ι α β M : Type*} [AddCommMonoid M]
    (f : α → β) (s : Finset ι) (g : ι → (α →₀ M)) :
    (∑ i ∈ s, g i).mapDomain f = ∑ i ∈ s, (g i).mapDomain f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.mapDomain_add, ih]

/-- Output spikes of `lif mode ϑ α η` occur only at support timestamps of `η`. -/
theorem lif_support_subset (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    (lif mode ϑ α η).support ⊆ η.support := by
  intro u hu
  rw [lif_def, Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hu
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  by_cases hku : η.support.orderEmbOfFin rfl k = u
  · rw [← hku]; exact Finset.orderEmbOfFin_mem η.support rfl k
  · exact False.elim (hk (Finsupp.single_eq_of_ne fun h ↦ hku h.symm))

/-- Evaluation of `lif mode ϑ α η` at the `k`-th sorted support timestamp of `η`. -/
@[simp]
theorem lif_apply_orderEmbOfFin (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ)
    (k : Fin η.support.card) :
    lif mode ϑ α η (η.support.orderEmbOfFin rfl k) = (lifTrace mode ϑ α η k).1 := by
  rw [lif_def, finsupp_finset_sum_apply]
  refine (Finset.sum_eq_single k ?_ ?_).trans (Finsupp.single_eq_same)
  · intro j _ hjk
    exact Finsupp.single_eq_of_ne fun h ↦ hjk ((η.support.orderEmbOfFin rfl).injective h.symm)
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Evaluation of `lif mode ϑ α η` at a point outside `η.support`. -/
theorem lif_apply_of_notMem_support (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ)
    {u : ℝ} (hu : u ∉ η.support) : lif mode ϑ α η u = 0 :=
  Finsupp.notMem_support_iff.mp fun hm ↦ hu (lif_support_subset mode ϑ α η hm)

/-- Single-spike response: for `a ≠ 0` and `0 < ϑ`,
`LIF_{ϑ, α}(a δ_t) = (fireSpike mode ϑ a).1 δ_t`. -/
theorem lif_single (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (t a : ℝ) :
    lif mode ϑ α (Finsupp.single t a) = Finsupp.single t (fireSpike mode ϑ a).1 := by
  by_cases ha : a = 0
  · subst ha; simp [fireSpike_zero_potential mode hϑ]
  · ext u
    have hsupp : (Finsupp.single t a).support = {t} := by simp [ha]
    have hcard : (Finsupp.single t a).support.card = 1 := by rw [hsupp, Finset.card_singleton]
    have hemb : (Finsupp.single t a).support.orderEmbOfFin rfl ⟨0, by omega⟩ = t := by
      have hmem : ((Finsupp.single t a).support.orderEmbOfFin rfl ⟨0, by omega⟩) ∈
          ({t} : Finset ℝ) := hsupp ▸ Finset.orderEmbOfFin_mem _ rfl _
      exact Finset.mem_singleton.mp hmem
    by_cases hut : u = t
    · have h1 := lif_apply_orderEmbOfFin mode ϑ α (Finsupp.single t a) ⟨0, by omega⟩
      rw [hemb, lifTrace_zero, hemb, Finsupp.single_eq_same] at h1
      rw [hut, h1, Finsupp.single_eq_same]
    · rw [lif_apply_of_notMem_support mode ϑ α _ (by rw [hsupp]; simp [hut])]
      exact (Finsupp.single_eq_of_ne hut).symm

/-- Single-spike response under `resetToMod`: for `0 < ϑ`,
`LIF_{ϑ, α}(a δ_t) = (Real.truncZero (a / ϑ) * ϑ) δ_t`. -/
theorem lif_resetToMod_single {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (t a : ℝ) :
    lif .resetToMod ϑ α (Finsupp.single t a) =
      Finsupp.single t (Real.truncZero (a / ϑ) * ϑ) := by
  rw [lif_single .resetToMod hϑ α t a, fireSpike_resetToMod_eq hϑ]

/-- Oddness of `lif` under input sign inversion for `0 < ϑ`. -/
theorem lif_neg (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    lif mode ϑ α (-η) = -lif mode ϑ α η := by
  have hsupp : (-η).support = η.support := Finsupp.support_neg η
  have hcard : (-η).support.card = η.support.card := congrArg Finset.card hsupp
  have hemb : ∀ k : Fin (-η).support.card,
      (-η).support.orderEmbOfFin rfl k = η.support.orderEmbOfFin rfl ⟨k.1, hcard ▸ k.2⟩ := by
    intro k
    let f : Fin (-η).support.card ↪o ℝ :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ η.support.orderEmbOfFin rfl ⟨i.1, hcard ▸ i.2⟩)
        (fun i j hij ↦ (η.support.orderEmbOfFin rfl).strictMono hij)
    have h1 : f = (-η).support.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique' rfl fun i ↦ by
        have hm : f i ∈ η.support := Finset.orderEmbOfFin_mem η.support rfl ⟨i.1, hcard ▸ i.2⟩
        exact (Finset.ext_iff.mp hsupp (f i)).mpr hm
    exact (congrFun (congrArg DFunLike.coe h1) k).symm
  have htrace : ∀ (k : ℕ) (hk : k < (-η).support.card),
      lifTrace mode ϑ α (-η) ⟨k, hk⟩ =
        (-(lifTrace mode ϑ α η ⟨k, hcard ▸ hk⟩).1,
         -(lifTrace mode ϑ α η ⟨k, hcard ▸ hk⟩).2) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [lifTrace_zero, lifTrace_zero, hemb, Finsupp.neg_apply, fireSpike_neg mode hϑ]
    | succ k ih =>
      intro hk
      rw [lifTrace_succ, lifTrace_succ]
      dsimp only
      rw [ih (by omega), hemb ⟨k + 1, hk⟩, hemb ⟨k, by omega⟩,
        Finsupp.neg_apply, neg_mul, ← neg_add, fireSpike_neg mode hϑ]
  ext u
  rw [Finsupp.neg_apply]
  by_cases hu : u ∈ η.support
  · have hmem : u ∈ Set.range (η.support.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, rfl⟩ := hmem
    let k' : Fin (-η).support.card := ⟨k.1, hcard.symm ▸ k.2⟩
    have hu' : (-η).support.orderEmbOfFin rfl k' = η.support.orderEmbOfFin rfl k := hemb k'
    rw [← hu', lif_apply_orderEmbOfFin, hu', lif_apply_orderEmbOfFin, htrace k'.1 k'.2]
  · rw [lif_apply_of_notMem_support mode ϑ α (-η) (hsupp ▸ hu),
      lif_apply_of_notMem_support mode ϑ α η hu, neg_zero]

/-- Joint threshold-input positive homogeneity of `lif` for `0 < c` and `0 < ϑ`. -/
theorem lif_scale (mode : ResetMode) {c ϑ : ℝ} (hc : 0 < c) (hϑ : 0 < ϑ) (α : ℝ≥0∞)
    (η : ℝ →₀ ℝ) : lif mode (c * ϑ) α (c • η) = c • lif mode ϑ α η := by
  have hsupp : (c • η).support = η.support := Finsupp.support_smul_eq hc.ne'
  have hcard : (c • η).support.card = η.support.card := congrArg Finset.card hsupp
  have hemb : ∀ k : Fin (c • η).support.card,
      (c • η).support.orderEmbOfFin rfl k = η.support.orderEmbOfFin rfl ⟨k.1, hcard ▸ k.2⟩ := by
    intro k
    let f : Fin (c • η).support.card ↪o ℝ :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ η.support.orderEmbOfFin rfl ⟨i.1, hcard ▸ i.2⟩)
        (fun i j hij ↦ (η.support.orderEmbOfFin rfl).strictMono hij)
    have h1 : f = (c • η).support.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique' rfl fun i ↦ by
        have hm : f i ∈ η.support := Finset.orderEmbOfFin_mem η.support rfl ⟨i.1, hcard ▸ i.2⟩
        exact (Finset.ext_iff.mp hsupp (f i)).mpr hm
    exact (congrFun (congrArg DFunLike.coe h1) k).symm
  have htrace : ∀ (k : ℕ) (hk : k < (c • η).support.card),
      lifTrace mode (c * ϑ) α (c • η) ⟨k, hk⟩ =
        (c * (lifTrace mode ϑ α η ⟨k, hcard ▸ hk⟩).1,
         c * (lifTrace mode ϑ α η ⟨k, hcard ▸ hk⟩).2) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [lifTrace_zero, lifTrace_zero, hemb, Finsupp.smul_apply, smul_eq_mul,
        fireSpike_scale mode hc hϑ]
    | succ k ih =>
      intro hk
      rw [lifTrace_succ, lifTrace_succ]
      dsimp only
      rw [ih (by omega), hemb ⟨k + 1, hk⟩, hemb ⟨k, by omega⟩,
        Finsupp.smul_apply, smul_eq_mul, mul_assoc, ← mul_add, fireSpike_scale mode hc hϑ]
  ext u
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases hu : u ∈ η.support
  · have hmem : u ∈ Set.range (η.support.orderEmbOfFin rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨k, rfl⟩ := hmem
    let k' : Fin (c • η).support.card := ⟨k.1, hcard.symm ▸ k.2⟩
    have hu' : (c • η).support.orderEmbOfFin rfl k' = η.support.orderEmbOfFin rfl k := hemb k'
    rw [← hu', lif_apply_orderEmbOfFin, hu', lif_apply_orderEmbOfFin, htrace k'.1 k'.2]
  · rw [lif_apply_of_notMem_support mode (c * ϑ) α (c • η) (hsupp ▸ hu),
      lif_apply_of_notMem_support mode ϑ α η hu, mul_zero]

/-- Translation equivariance of `lif`: shifting input timestamps by `Δt` shifts output
timestamps by `Δt`. -/
theorem lif_mapDomain_add (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (Δt : ℝ) :
    lif mode ϑ α (η.mapDomain (· + Δt)) = (lif mode ϑ α η).mapDomain (· + Δt) := by
  have hinj : Function.Injective (· + Δt : ℝ → ℝ) := add_left_injective Δt
  have hsupp : (η.mapDomain (· + Δt)).support = η.support.image (· + Δt) :=
    Finsupp.mapDomain_support_of_injective hinj η
  have hcard : (η.mapDomain (· + Δt)).support.card = η.support.card := by
    rw [hsupp, Finset.card_image_of_injective _ hinj]
  have hemb : ∀ k : Fin (η.mapDomain (· + Δt)).support.card,
      (η.mapDomain (· + Δt)).support.orderEmbOfFin rfl k =
        η.support.orderEmbOfFin rfl ⟨k.1, hcard ▸ k.2⟩ + Δt := by
    intro k
    let f : Fin (η.mapDomain (· + Δt)).support.card ↪o ℝ :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ η.support.orderEmbOfFin rfl ⟨i.1, hcard ▸ i.2⟩ + Δt)
        (fun i j hij ↦ add_lt_add_left ((η.support.orderEmbOfFin rfl).strictMono hij) Δt)
    have h1 : f = (η.mapDomain (· + Δt)).support.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique' rfl fun i ↦ by
        have hm : f i ∈ η.support.image (· + Δt) :=
          Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem η.support rfl ⟨i.1, hcard ▸ i.2⟩)
        exact (Finset.ext_iff.mp hsupp (f i)).mpr hm
    exact (congrFun (congrArg DFunLike.coe h1) k).symm
  have htrace : ∀ (k : ℕ) (hk : k < (η.mapDomain (· + Δt)).support.card),
      lifTrace mode ϑ α (η.mapDomain (· + Δt)) ⟨k, hk⟩ =
        lifTrace mode ϑ α η ⟨k, hcard ▸ hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [lifTrace_zero, lifTrace_zero, hemb, Finsupp.mapDomain_apply_of_injective hinj]
    | succ k ih =>
      intro hk
      rw [lifTrace_succ, lifTrace_succ]
      dsimp only
      rw [ih (by omega), hemb ⟨k + 1, hk⟩, hemb ⟨k, by omega⟩,
        add_sub_add_right_eq_sub, Finsupp.mapDomain_apply_of_injective hinj]
  rw [lif_def, lif_def, finsupp_mapDomain_finset_sum]
  refine Finset.sum_bij (fun k _ ↦ ⟨k.1, hcard ▸ k.2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b _ ↦ ⟨⟨b.1, hcard.symm ▸ b.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ ?_)
  rw [Finsupp.mapDomain_single, hemb k, htrace k.1 k.2]

/-- Time-dilation equivariance of `lif` under positive rescaling `t ↦ c * t`. -/
theorem lif_mapDomain_mul (mode : ResetMode) (ϑ : ℝ) {α β : ℝ≥0∞} {c : ℝ}
    (hc : 0 < c) (htop : α = ⊤ ↔ β = ⊤) (hαβ : β.toReal * c = α.toReal) (η : ℝ →₀ ℝ) :
    lif mode ϑ β (η.mapDomain (c * ·)) = (lif mode ϑ α η).mapDomain (c * ·) := by
  have hinj : Function.Injective (c * · : ℝ → ℝ) := mul_right_injective₀ hc.ne'
  have hsupp : (η.mapDomain (c * ·)).support = η.support.image (c * ·) :=
    Finsupp.mapDomain_support_of_injective hinj η
  have hcard : (η.mapDomain (c * ·)).support.card = η.support.card := by
    rw [hsupp, Finset.card_image_of_injective _ hinj]
  have hemb : ∀ k : Fin (η.mapDomain (c * ·)).support.card,
      (η.mapDomain (c * ·)).support.orderEmbOfFin rfl k =
        c * η.support.orderEmbOfFin rfl ⟨k.1, hcard ▸ k.2⟩ := by
    intro k
    let f : Fin (η.mapDomain (c * ·)).support.card ↪o ℝ :=
      OrderEmbedding.ofStrictMono
        (fun i ↦ c * η.support.orderEmbOfFin rfl ⟨i.1, hcard ▸ i.2⟩)
        (fun i j hij ↦ mul_lt_mul_of_pos_left ((η.support.orderEmbOfFin rfl).strictMono hij) hc)
    have h1 : f = (η.mapDomain (c * ·)).support.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique' rfl fun i ↦ by
        have hm : f i ∈ η.support.image (c * ·) :=
          Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem η.support rfl ⟨i.1, hcard ▸ i.2⟩)
        exact (Finset.ext_iff.mp hsupp (f i)).mpr hm
    exact (congrFun (congrArg DFunLike.coe h1) k).symm
  have htrace : ∀ (k : ℕ) (hk : k < (η.mapDomain (c * ·)).support.card),
      lifTrace mode ϑ β (η.mapDomain (c * ·)) ⟨k, hk⟩ =
        lifTrace mode ϑ α η ⟨k, hcard ▸ hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [lifTrace_zero, lifTrace_zero, hemb, Finsupp.mapDomain_apply_of_injective hinj]
    | succ k ih =>
      intro hk
      rw [lifTrace_succ, lifTrace_succ]
      dsimp only
      rw [ih (by omega), hemb ⟨k + 1, hk⟩, hemb ⟨k, by omega⟩,
        ← mul_sub, dampedKernel_mul_pos hc htop hαβ, Finsupp.mapDomain_apply_of_injective hinj]
  rw [lif_def, lif_def, finsupp_mapDomain_finset_sum]
  refine Finset.sum_bij (fun k _ ↦ ⟨k.1, hcard ▸ k.2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun b _ ↦ ⟨⟨b.1, hcard.symm ▸ b.2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ ?_)
  rw [Finsupp.mapDomain_single, hemb k, htrace k.1 k.2]

private lemma dampedPartialSum_orderEmbOfFin_zero (α : ℝ≥0∞) (η : ℝ →₀ ℝ)
    (hk : 0 < η.support.card) :
    dampedPartialSum α η (η.support.orderEmbOfFin rfl ⟨0, hk⟩) =
      η (η.support.orderEmbOfFin rfl ⟨0, hk⟩) := by
  let t := η.support.orderEmbOfFin rfl
  have hfilt : η.support.filter (· ≤ t ⟨0, hk⟩) = {t ⟨0, hk⟩} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hs, hle⟩ ↦ ?_, fun h ↦ ⟨h ▸ Finset.orderEmbOfFin_mem _ rfl _, h.le⟩⟩
    have hmem : s ∈ Set.range t := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hmem
    have hj : j.1 ≤ 0 := by
      by_contra hgt
      have hpos : (0 : ℕ) < j.1 := Nat.pos_of_ne_zero (by omega)
      have hlt : t ⟨0, hk⟩ < t j := t.strictMono hpos
      linarith
    have hj0 : j = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hj)
    rw [hj0]
  rw [dampedPartialSum_def, hfilt, Finset.sum_singleton, sub_self, dampedKernel_zero, mul_one]

/-- Sub-threshold characterization: for `0 < ϑ` and any reset mode, `LIF_{ϑ, α}(η) = 0` if and
only if `‖η‖_{A, α} < ϑ`. -/
theorem lif_eq_zero_iff (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    lif mode ϑ α η = 0 ↔ alexiewiczNorm α η < ϑ := by
  let t := η.support.orderEmbOfFin rfl
  have hiff_trace : ∀ (k : ℕ) (hk : k < η.support.card),
      (∀ (j : ℕ) (hj : j ≤ k), (lifTrace mode ϑ α η ⟨j, hj.trans_lt hk⟩).1 = 0 ∧
        (lifTrace mode ϑ α η ⟨j, hj.trans_lt hk⟩).2 =
          dampedPartialSum α η (t ⟨j, hj.trans_lt hk⟩)) ↔
      (∀ (j : ℕ) (hj : j ≤ k), |dampedPartialSum α η (t ⟨j, hj.trans_lt hk⟩)| < ϑ) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hps0 : dampedPartialSum α η (t ⟨0, hk⟩) = η (t ⟨0, hk⟩) :=
        dampedPartialSum_orderEmbOfFin_zero α η hk
      constructor
      · intro h j hj
        obtain rfl := Nat.le_zero.mp hj
        have h0 := (h 0 le_rfl).1
        rw [lifTrace_zero, ← hps0, fireSpike_fst_eq_zero_iff mode hϑ] at h0
        exact h0
      · intro h j hj
        obtain rfl := Nat.le_zero.mp hj
        have hlt := h 0 le_rfl
        refine ⟨?_, ?_⟩
        · rw [lifTrace_zero, ← hps0, fireSpike_fst_eq_zero_iff mode hϑ]; exact hlt
        · rw [lifTrace_zero, ← hps0, fireSpike_def]; simp [hlt]
    | succ k ih =>
      intro hk
      constructor
      · intro h j hj
        rcases Nat.of_le_succ hj with hjk | rfl
        · exact ((ih (by omega)).mp (fun i hi ↦ h i (Nat.le_succ_of_le hi))) j hjk
        · have hprev := (h k (Nat.le_succ k)).2
          have hstep : dampedPartialSum α η (t ⟨k + 1, hk⟩) =
              dampedPartialSum α η (t ⟨k, by omega⟩) *
                dampedKernel α (t ⟨k + 1, hk⟩ - t ⟨k, by omega⟩) + η (t ⟨k + 1, hk⟩) := by
            rw [dampedPartialSum_orderEmbOfFin_succ α Finset.Subset.rfl rfl hk, mul_comm]
          have h0 := (h (k + 1) le_rfl).1
          rw [lifTrace_succ] at h0
          dsimp only at h0
          rw [hprev, ← hstep, fireSpike_fst_eq_zero_iff mode hϑ] at h0
          exact h0
      · intro h
        have ih_mp := (ih (by omega)).mpr (fun i hi ↦ h i (Nat.le_succ_of_le hi))
        intro j hj
        rcases Nat.of_le_succ hj with hjk | rfl
        · exact ih_mp j hjk
        · have hprev := (ih_mp k le_rfl).2
          have hstep : dampedPartialSum α η (t ⟨k + 1, hk⟩) =
              dampedPartialSum α η (t ⟨k, by omega⟩) *
                dampedKernel α (t ⟨k + 1, hk⟩ - t ⟨k, by omega⟩) + η (t ⟨k + 1, hk⟩) := by
            rw [dampedPartialSum_orderEmbOfFin_succ α Finset.Subset.rfl rfl hk, mul_comm]
          have hlt := h (k + 1) le_rfl
          rw [lifTrace_succ]
          dsimp only
          rw [hprev, ← hstep, fireSpike_fst_eq_zero_iff mode hϑ]
          refine ⟨hlt, ?_⟩
          simp [fireSpike_def, hlt]
  constructor
  · intro hlif
    rw [alexiewiczNorm_lt_iff]
    by_cases hne : η.support.Nonempty
    · have hcard : 0 < η.support.card := Finset.card_pos.mpr hne
      have hall0 : ∀ j : Fin η.support.card, (lifTrace mode ϑ α η j).1 = 0 := fun j ↦ by
        rw [← lif_apply_orderEmbOfFin mode ϑ α η j, hlif, Finsupp.zero_apply]
      have hgrid : ∀ (j : ℕ) (hj : j ≤ η.support.card - 1),
          |dampedPartialSum α η (t ⟨j, by omega⟩)| < ϑ := by
        have hrec : ∀ (k : ℕ) (hk : k < η.support.card),
            ∀ (j : ℕ) (hj : j ≤ k), (lifTrace mode ϑ α η ⟨j, hj.trans_lt hk⟩).1 = 0 ∧
              (lifTrace mode ϑ α η ⟨j, hj.trans_lt hk⟩).2 =
                dampedPartialSum α η (t ⟨j, hj.trans_lt hk⟩) := by
          intro k
          induction k with
          | zero =>
            intro hk j hj
            obtain rfl := Nat.le_zero.mp hj
            have h0 := hall0 ⟨0, hk⟩
            have hps0 : dampedPartialSum α η (t ⟨0, hk⟩) = η (t ⟨0, hk⟩) :=
              dampedPartialSum_orderEmbOfFin_zero α η hk
            rw [lifTrace_zero, ← hps0, fireSpike_fst_eq_zero_iff mode hϑ] at h0
            refine ⟨hall0 ⟨0, hk⟩, ?_⟩
            rw [lifTrace_zero, ← hps0, fireSpike_def]; simp [h0]
          | succ k ihk =>
            intro hk
            have prev_all := ihk (by omega)
            intro j hj
            rcases Nat.of_le_succ hj with hjk | rfl
            · exact prev_all j hjk
            · have hprev := (prev_all k le_rfl).2
              have hstep : dampedPartialSum α η (t ⟨k + 1, hk⟩) =
                  dampedPartialSum α η (t ⟨k, by omega⟩) *
                    dampedKernel α (t ⟨k + 1, hk⟩ - t ⟨k, by omega⟩) + η (t ⟨k + 1, hk⟩) := by
                rw [dampedPartialSum_orderEmbOfFin_succ α Finset.Subset.rfl rfl hk, mul_comm]
              have h0 := hall0 ⟨k + 1, hk⟩
              rw [lifTrace_succ] at h0
              dsimp only at h0
              rw [hprev, ← hstep, fireSpike_fst_eq_zero_iff mode hϑ] at h0
              refine ⟨hall0 ⟨k + 1, hk⟩, ?_⟩
              rw [lifTrace_succ]
              dsimp only
              rw [hprev, ← hstep]
              simp [fireSpike_def, h0]
        exact (hiff_trace (η.support.card - 1) (by omega)).mp (hrec _ (by omega))
      intro u
      calc
        |dampedPartialSum α η u| ≤ alexiewiczNorm α η :=
          abs_dampedPartialSum_le_alexiewiczNorm α η u
        _ = (η.support.image fun s ↦ |dampedPartialSum α η s|).max' (hne.image _) := by
            simp [alexiewiczNorm_def, hne]
        _ < ϑ := by
            rw [Finset.max'_lt_iff]
            rintro y hy
            rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
            have hmem : s ∈ Set.range t := by rwa [Finset.range_orderEmbOfFin]
            obtain ⟨idx, rfl⟩ := hmem
            exact hgrid idx.1 (by omega)
    · have hη0 : η = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
      intro u; rw [hη0, dampedPartialSum_zero, abs_zero]; exact hϑ
  · intro hlt
    ext u
    by_cases hu : u ∈ η.support
    · have hmem : u ∈ Set.range t := by rwa [Finset.range_orderEmbOfFin]
      obtain ⟨k, rfl⟩ := hmem
      rw [lif_apply_orderEmbOfFin, Finsupp.zero_apply]
      have hgrid : ∀ (j : ℕ) (hj : j ≤ k.1),
          |dampedPartialSum α η (t ⟨j, hj.trans_lt k.2⟩)| < ϑ := fun j hj ↦
        (abs_dampedPartialSum_le_alexiewiczNorm α η _).trans_lt hlt
      exact ((hiff_trace k.1 k.2).mpr hgrid k.1 le_rfl).1
    · rw [lif_apply_of_notMem_support mode ϑ α η hu, Finsupp.zero_apply]

/-! ### Layered Feedforward Spiking Neural Networks -/

/-- A layered feedforward spiking neural network of depth `L`, specified by
layer widths `width : Fin (L + 1) → ℕ` and synaptic weight matrices `weights k` from layer `k`
to layer `k + 1`. -/
structure FeedforwardSNN (L : ℕ) : Type where
  /-- Number of neurons in each layer `0, 1, ..., L`. -/
  width : Fin (L + 1) → ℕ
  /-- Synaptic weight matrix `W^{(k+1)}` from layer `k` to layer `k + 1`. -/
  weights : ∀ k : Fin L, Matrix (Fin (width k.succ)) (Fin (width k.castSucc)) ℝ

attribute [nolint defsWithUnderscore] FeedforwardSNN.width FeedforwardSNN.weights

/-- Forward propagation through layer `k` of a `FeedforwardSNN`: each postsynaptic neuron sums
the weighted presynaptic spike trains and applies `lif mode ϑ α`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.evalLayer {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode)
    (ϑ : ℝ) (α : ℝ≥0∞) (k : Fin L) (x : Fin (snn.width k.castSucc) → (ℝ →₀ ℝ)) :
    Fin (snn.width k.succ) → (ℝ →₀ ℝ) :=
  fun i ↦ lif mode ϑ α (∑ j : Fin (snn.width k.castSucc), snn.weights k i j • x j)

theorem FeedforwardSNN.evalLayer_def {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode)
    (ϑ : ℝ) (α : ℝ≥0∞) (k : Fin L) (x : Fin (snn.width k.castSucc) → (ℝ →₀ ℝ)) :
    snn.evalLayer mode ϑ α k x =
      fun i ↦ lif mode ϑ α (∑ j : Fin (snn.width k.castSucc), snn.weights k i j • x j) := by rfl

@[simp]
theorem FeedforwardSNN.evalLayer_apply {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode)
    (ϑ : ℝ) (α : ℝ≥0∞) (k : Fin L) (x : Fin (snn.width k.castSucc) → (ℝ →₀ ℝ))
    (i : Fin (snn.width k.succ)) :
    snn.evalLayer mode ϑ α k x i =
      lif mode ϑ α (∑ j : Fin (snn.width k.castSucc), snn.weights k i j • x j) := by rfl

/-- Prefix evaluation up to layer `m ≤ L` of a `FeedforwardSNN`. -/
@[nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.evalUpTo {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode)
    (ϑ : ℝ) (α : ℝ≥0∞) (x₀ : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    ∀ (m : ℕ) (hm : m ≤ L), Fin (snn.width ⟨m, Nat.lt_succ_of_le hm⟩) → (ℝ →₀ ℝ)
  | 0, _ => x₀
  | m + 1, hm =>
    snn.evalLayer mode ϑ α ⟨m, Nat.lt_of_succ_le hm⟩
      (snn.evalUpTo mode ϑ α x₀ m (Nat.le_of_succ_le hm))

/-- Full input-output mapping `SNN : (ℝ →₀ ℝ)^{N_0} → (ℝ →₀ ℝ)^{N_L}` of a `FeedforwardSNN`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def FeedforwardSNN.eval {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode)
    (ϑ : ℝ) (α : ℝ≥0∞) (x₀ : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    Fin (snn.width (Fin.last L)) → (ℝ →₀ ℝ) :=
  snn.evalUpTo mode ϑ α x₀ L le_rfl

theorem FeedforwardSNN.eval_def {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode)
    (ϑ : ℝ) (α : ℝ≥0∞) (x₀ : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    snn.eval mode ϑ α x₀ = snn.evalUpTo mode ϑ α x₀ L le_rfl := by rfl

@[simp]
theorem FeedforwardSNN.eval_zero {snn : FeedforwardSNN 0} (mode : ResetMode) (ϑ : ℝ) (α : ℝ≥0∞)
    (x₀ : Fin (snn.width 0) → (ℝ →₀ ℝ)) : snn.eval mode ϑ α x₀ = x₀ := by rfl

@[simp]
theorem FeedforwardSNN.evalUpTo_zero {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode) (ϑ : ℝ)
    (α : ℝ≥0∞) (x₀ : Fin (snn.width 0) → (ℝ →₀ ℝ)) :
    snn.evalUpTo mode ϑ α x₀ 0 (Nat.zero_le L) = x₀ := by rfl

@[simp]
theorem FeedforwardSNN.evalUpTo_succ {L : ℕ} (snn : FeedforwardSNN L) (mode : ResetMode) (ϑ : ℝ)
    (α : ℝ≥0∞) (x₀ : Fin (snn.width 0) → (ℝ →₀ ℝ)) (m : ℕ) (hm : m + 1 ≤ L) :
    snn.evalUpTo mode ϑ α x₀ (m + 1) hm =
      snn.evalLayer mode ϑ α ⟨m, Nat.lt_of_succ_le hm⟩
        (snn.evalUpTo mode ϑ α x₀ m (Nat.le_of_succ_le hm)) := by rfl

end Papers.arxiv_2305_05772
