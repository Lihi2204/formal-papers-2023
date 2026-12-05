module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.Basic
public import PaperLib.Probability.StochasticCalculus.MultiGirsanov.Basic
public import Papers.arxiv_2311_03279.LyonsNiPDE

import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped Planar Brownian Stratonovich Signature and Lyons–Ni Expectation Identity

Constructs the genuine iterated Stratonovich signature $S(A[B^z])_{0, \tau_{\mathbb{D}}}$ and its
coordinatewise expectation $\mathbb{E}[S(A[B^z])_{0, \tau_{\mathbb{D}}}]$ for planar Brownian
motion stopped at the first exit time $\tau_{\mathbb{D}}$ of the unit disc $\mathbb{D}$ on
canonical `PaperLib` Wiener and `IsIndepBrownian` carriers under standard Lean axioms, proves
pathwise linear equivariance for arbitrary linear maps $A : \mathbb{R}^2 \to \mathbb{R}^2$, and
establishes uniform $L^2(\mathrm{d}t \otimes \mathrm{d}P)$ energy bounds up to exit.

## Main declarations

- `Papers.arxiv_2311_03279.wienerStratIterated`, `Papers.arxiv_2311_03279.wienerStratDrift`,
  `Papers.arxiv_2311_03279.wienerStratDiff`, `Papers.arxiv_2311_03279.planarWienerMap`,
  `Papers.arxiv_2311_03279.isMultiLocalItoProcess_wienerStratIterated`,
  `Papers.arxiv_2311_03279.wienerStratIterated_linear_indist`,
  `Papers.arxiv_2311_03279.map_multiWienerOfContinuous_eq_multiWienerMeasure`,
  `Papers.arxiv_2311_03279.aemeasurable_and_map_planarWienerMap`,
  `Papers.arxiv_2311_03279.ae_planarWienerMap_displaced_and_exit`,
  `Papers.arxiv_2311_03279.planarLinMatrix`.
- `Papers.arxiv_2311_03279.stoppedLinearBrownianSig`,
  `Papers.arxiv_2311_03279.stoppedBrownianSig`,
  `Papers.arxiv_2311_03279.expectedStoppedLinearBrownianSig`,
  `Papers.arxiv_2311_03279.expectedStoppedBrownianSig`,
  `Papers.arxiv_2311_03279.ae_stoppedLinearBrownianSig_eq`,
  `Papers.arxiv_2311_03279.isMultiLocalItoProcess_sq`,
  `Papers.arxiv_2311_03279.isMultiLocalItoProcess_mul`,
  `Papers.arxiv_2311_03279.isMultiLocalItoProcess_finsetSum`,
  `Papers.arxiv_2311_03279.exists_lintegral_stopped_sq_le`.

## Source correspondence

- `main.tex` (`arXiv:2311.03279v1`, Section 2):
  - Stopped Brownian Stratonovich signature $S(B^z)_{0,\tau_{\mathbb{D}}}$ and pathwise linear
    equivariance (Lemma 2.1): `wienerStratIterated`,
    `stoppedLinearBrownianSig`, `stoppedBrownianSig`, `expectedStoppedLinearBrownianSig`,
    `expectedStoppedBrownianSig`, `ae_stoppedLinearBrownianSig_eq`,
    `exists_lintegral_stopped_sq_le`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2311_03279

/-! ### 1. Iterated Stratonovich Signature on `MultiWienerSpace (Fin 2)` -/

/-- Reversed-word iterated Stratonovich integral on `MultiWienerSpace (Fin 2)` driven by the
linearly transformed planar Brownian motion with matrix `M : Matrix (Fin 2) (Fin 2) ℝ`. -/
def wienerStratIterated (M : Matrix (Fin 2) (Fin 2) ℝ) :
    List (Fin 2) → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ
  | [] => fun _ _ ↦ 1
  | i :: rest => fun t ω ↦
      multiWienerLocalItoIntegral
        (fun k s ω' ↦ M i k * wienerStratIterated M rest s ω') t ω +
      match rest with
      | [] => 0
      | j :: rest₂ =>
        (1 / 2 : ℝ) * (∑ k : Fin 2, M i k * M j k) *
          ∫ s in Set.Ioc 0 t, wienerStratIterated M rest₂ s ω ∂nnvolume

@[simp] theorem wienerStratIterated_nil (M : Matrix (Fin 2) (Fin 2) ℝ) :
    wienerStratIterated M [] = fun _ _ ↦ 1 := by rfl
@[simp] theorem wienerStratIterated_singleton (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    wienerStratIterated M [i] t ω =
      multiWienerLocalItoIntegral
        (fun k s ω' ↦ M i k * wienerStratIterated M [] s ω') t ω := by
  simp [wienerStratIterated]
@[simp] theorem wienerStratIterated_cons_cons (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (rest₂ : List (Fin 2)) (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    wienerStratIterated M (i :: j :: rest₂) t ω =
      multiWienerLocalItoIntegral
        (fun k s ω' ↦ M i k * wienerStratIterated M (j :: rest₂) s ω') t ω +
      (1 / 2 : ℝ) * (∑ k : Fin 2, M i k * M j k) *
        ∫ s in Set.Ioc 0 t, wienerStratIterated M rest₂ s ω ∂nnvolume := by rfl

/-- Drift of `wienerStratIterated M l` in its localized multi-Brownian Itô decomposition. -/
def wienerStratDrift (M : Matrix (Fin 2) (Fin 2) ℝ) :
    List (Fin 2) → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ
  | i :: j :: rest₂ => fun s ω ↦
      (1 / 2 : ℝ) * (∑ k : Fin 2, M i k * M j k) * wienerStratIterated M rest₂ s ω
  | _ => fun _ _ ↦ 0

@[simp] theorem wienerStratDrift_nil (M : Matrix (Fin 2) (Fin 2) ℝ) :
    wienerStratDrift M [] = fun _ _ ↦ 0 := by rfl
@[simp] theorem wienerStratDrift_singleton (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    wienerStratDrift M [i] = fun _ _ ↦ 0 := by rfl
@[simp] theorem wienerStratDrift_cons_cons (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (rest₂ : List (Fin 2)) (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    wienerStratDrift M (i :: j :: rest₂) s ω =
      (1 / 2 : ℝ) * (∑ k : Fin 2, M i k * M j k) * wienerStratIterated M rest₂ s ω := by rfl

/-- Coordinate diffusion of `wienerStratIterated M l` in its localized Itô decomposition. -/
def wienerStratDiff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    List (Fin 2) → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ
  | [] => fun _ _ _ ↦ 0
  | i :: rest => fun k s ω ↦ M i k * wienerStratIterated M rest s ω

@[simp] theorem wienerStratDiff_nil (M : Matrix (Fin 2) (Fin 2) ℝ) :
    wienerStratDiff M [] = fun _ _ _ ↦ 0 := by rfl
@[simp] theorem wienerStratDiff_cons (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2)
    (rest : List (Fin 2)) (k : Fin 2) (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) :
    wienerStratDiff M (i :: rest) k s ω = M i k * wienerStratIterated M rest s ω := by rfl

private lemma locallyBrownianIntegrable_of_isMultiLocalItoProcess {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    LocallyBrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) X := by
  refine locallyBrownianIntegrable_iff_nat.mpr ⟨hX.isStronglyPredictable_X, fun n ↦ ?_⟩
  filter_upwards [hX.ae_continuous_X] with ω hc
  rw [← NNReal.coe_natCast n, NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 (n : ℝ≥0))) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ≥0 ↦ X t ω) hc.continuousOn (s := Icc 0 (n : ℝ≥0))
  exact MemLp.of_bound hc.measurable.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hC t ⟨zero_le, ht.2⟩)

/-- Every `wienerStratIterated M l` is a localized multi-Brownian Itô process on
`MultiWienerSpace (Fin 2)` with initial value `if l = [] then 1 else 0`, drift
`wienerStratDrift M l`, and diffusion `wienerStratDiff M l`. -/
theorem isMultiLocalItoProcess_wienerStratIterated (M : Matrix (Fin 2) (Fin 2) ℝ)
    (l : List (Fin 2)) :
    IsMultiLocalItoProcess (wienerStratIterated M l)
      (fun _ ↦ by classical exact if l = [] then 1 else 0)
      (wienerStratDrift M l) (wienerStratDiff M l) := by
  suffices ∀ n : ℕ, ∀ m : List (Fin 2), m.length ≤ n →
      IsMultiLocalItoProcess (wienerStratIterated M m)
        (fun _ ↦ by classical exact if m = [] then 1 else 0)
        (wienerStratDrift M m) (wienerStratDiff M m) from this l.length l le_rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro m hm; cases m with
  | nil =>
    simpa [wienerStratIterated, wienerStratDrift, wienerStratDiff] using
      (IsMultiLocalItoProcess.const (κ := Fin 2) (ξ := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const)
  | cons i rest =>
    have hrest := ih rest.length (by simp at hm; omega) rest le_rfl
    have hloc_rest := locallyBrownianIntegrable_of_isMultiLocalItoProcess hrest
    have hb_loc : ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
        (multiWienerMeasure (Fin 2)) (wienerStratDiff M (i :: rest) k) :=
      fun k ↦ hloc_rest.const_mul (M i k)
    cases rest with
    | nil =>
      have heq_fn : wienerStratIterated M [i] =
          multiWienerLocalItoIntegral (wienerStratDiff M [i]) := by
        ext t ω; simp [wienerStratIterated, wienerStratDiff]
      rw [heq_fn]
      refine ⟨isStronglyPredictable_multiWienerLocalItoIntegral _,
        ae_continuous_multiWienerLocalItoIntegral hb_loc,
        stronglyMeasurable_const, .of_forall fun _ _ ↦ integrableOn_zero, hb_loc, ?_⟩
      exact .of_forall fun ω t ↦ by simp
    | cons j rest₂ =>
      have hrest₂ := ih rest₂.length (by simp at hm; omega) rest₂ le_rfl
      have hloc₂ := locallyBrownianIntegrable_of_isMultiLocalItoProcess hrest₂
      let c : ℝ := (1 / 2 : ℝ) * ∑ k : Fin 2, M i k * M j k
      have ha_int : ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ T : ℝ≥0,
          IntegrableOn (fun s ↦ wienerStratDrift M (i :: j :: rest₂) s ω) (Ioc 0 T) nnvolume :=
        hloc₂.ae_integrableOn.mono fun ω hi T ↦ (hi T).const_mul c
      have hX_pred : IsStronglyPredictable (multiWienerFiltration (Fin 2))
          (wienerStratIterated M (i :: j :: rest₂)) := by
        have hpI := isStronglyPredictable_multiWienerLocalItoIntegral
          (wienerStratDiff M (i :: j :: rest₂))
        have hpA := (isStronglyPredictable_integral_Ioc hrest₂.isStronglyPredictable_X).const_mul c
        simpa [wienerStratIterated, wienerStratDiff, c, Pi.add_def] using hpI.add hpA
      have hX_cont : ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
          Continuous (fun t ↦ wienerStratIterated M (i :: j :: rest₂) t ω) := by
        filter_upwards [ae_continuous_multiWienerLocalItoIntegral hb_loc,
          hloc₂.ae_integrableOn] with ω hcI hi
        exact hcI.add (continuous_const.mul (continuous_integral_Ioc_of_forall_integrable hi))
      refine ⟨hX_pred, hX_cont, hrest₂.isStronglyPredictable_X.const_mul c, ha_int, hb_loc, ?_⟩
      exact .of_forall fun ω t ↦ by
        simp [wienerStratIterated, wienerStratDrift, wienerStratDiff, integral_const_mul,
          add_comm]

private lemma locallyBrownianIntegrable_finsetSum {α : Type*} (s : Finset α)
    (f : α → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (hf : ∀ x ∈ s, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (f x)) :
    LocallyBrownianIntegrable (multiWienerFiltration (Fin 2)) (multiWienerMeasure (Fin 2))
      (fun t ω ↦ ∑ x ∈ s, f x t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (locallyBrownianIntegrable_const_iff
      (ℱ := multiWienerFiltration (Fin 2)) (P := multiWienerMeasure (Fin 2))).mpr
      stronglyMeasurable_const
  | insert a s' ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s')
    have hfs' := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    simpa [Finset.sum_insert ha] using hfa.add hfs'

private lemma multiWienerLocalItoIntegral_finsetSum_indist {α : Type*} (s : Finset α)
    (c : α → ℝ) (g : α → Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
    (hg : ∀ x ∈ s, ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (g x k)) :
    multiWienerLocalItoIntegral (fun k t ω ↦ ∑ x ∈ s, c x * g x k t ω)
      ≡ᵐ[multiWienerMeasure (Fin 2)]
        fun t ω ↦ ∑ x ∈ s, c x * multiWienerLocalItoIntegral (g x) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [ae_all_iff.mpr fun k : Fin 2 ↦
      (isFilteredPreBrownianReal_multiWienerCoord k).localItoIntegral_zero_indist
        (.of_forall (continuous_multiWienerCoord k))] with ω hω t
    simp only [Finset.sum_empty, multiWienerLocalItoIntegral_apply]
    exact Finset.sum_eq_zero fun k _ ↦ hω k t
  | insert a s' ha ih =>
    have hga : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
        (multiWienerMeasure (Fin 2)) (fun t ω ↦ c a * g a k t ω) :=
      fun k ↦ (hg a (Finset.mem_insert_self a s') k).const_mul (c a)
    have hgs' : ∀ k, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
        (multiWienerMeasure (Fin 2)) (fun t ω ↦ ∑ x ∈ s', c x * g x k t ω) :=
      fun k ↦ locallyBrownianIntegrable_finsetSum s' (fun x t ω ↦ c x * g x k t ω)
        fun x hx ↦ (hg x (Finset.mem_insert_of_mem hx) k).const_mul (c x)
    have heq_in : (fun (k : Fin 2) t ω ↦ ∑ x ∈ insert a s', c x * g x k t ω) =
        fun k t ω ↦ c a * g a k t ω + ∑ x ∈ s', c x * g x k t ω := by
      ext k t ω; simp [Finset.sum_insert ha]
    rw [heq_in]
    filter_upwards [multiWienerLocalItoIntegral_add_indist hga hgs',
      multiWienerLocalItoIntegral_const_mul_indist (c a) (hg a (Finset.mem_insert_self a s')),
      ih (fun x hx k ↦ hg x (Finset.mem_insert_of_mem hx) k)] with ω hadd hmul hih t
    simp only [Pi.add_apply] at hadd
    rw [hadd t, hmul t, hih t, Finset.sum_insert ha]

/-- **Pathwise/indistinguishable multilinear equivariance** of `wienerStratIterated`: for every
matrix `M : Matrix (Fin 2) (Fin 2) ℝ` and word `l : List (Fin 2)`, `wienerStratIterated M l` is
`multiWienerMeasure (Fin 2)`-indistinguishable from the `M`-multilinear combination of standard
(`M = 1`) iterated Stratonovich integrals. -/
theorem wienerStratIterated_linear_indist (M : Matrix (Fin 2) (Fin 2) ℝ) (l : List (Fin 2)) :
    wienerStratIterated M l ≡ᵐ[multiWienerMeasure (Fin 2)] fun t ω ↦
      ∑ f : Fin l.length → Fin 2,
        (∏ r : Fin l.length, M (l[r]) (f r)) * wienerStratIterated 1 (List.ofFn f) t ω := by
  suffices ∀ n : ℕ, ∀ m : List (Fin 2), m.length ≤ n →
      wienerStratIterated M m ≡ᵐ[multiWienerMeasure (Fin 2)] fun t ω ↦
        ∑ f : Fin m.length → Fin 2,
          (∏ r : Fin m.length, M (m[r]) (f r)) * wienerStratIterated 1 (List.ofFn f) t ω from
    this l.length l le_rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro m hm; cases m with
  | nil =>
    exact .of_forall fun ω t ↦ by simp
  | cons i rest =>
    have hloc1 : ∀ q : List (Fin 2), LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
        (multiWienerMeasure (Fin 2)) (wienerStratIterated 1 q) :=
      fun q ↦ locallyBrownianIntegrable_of_isMultiLocalItoProcess
        (isMultiLocalItoProcess_wienerStratIterated 1 q)
    have hlocM : LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
        (multiWienerMeasure (Fin 2)) (wienerStratIterated M rest) :=
      locallyBrownianIntegrable_of_isMultiLocalItoProcess
        (isMultiLocalItoProcess_wienerStratIterated M rest)
    have ih_rest := ih rest.length (by simp at hm; omega) rest le_rfl
    let termCoeff (p : Fin 2 × (Fin rest.length → Fin 2)) : ℝ :=
      M i p.1 * ∏ r : Fin rest.length, M (rest[r]) (p.2 r)
    let termDiff (p : Fin 2 × (Fin rest.length → Fin 2)) :
        Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
      fun k s ω' ↦ (if p.1 = k then (1 : ℝ) else 0) *
        wienerStratIterated 1 (List.ofFn p.2) s ω'
    have hterm_loc : ∀ p ∈ (Finset.univ : Finset (Fin 2 × (Fin rest.length → Fin 2))),
        ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
          (multiWienerMeasure (Fin 2)) (termDiff p k) :=
      fun p _ k ↦ (hloc1 (List.ofFn p.2)).const_mul _
    have hsum_pred : ∀ k : Fin 2, IsStronglyPredictable (multiWienerFiltration (Fin 2))
        (fun s ω' ↦ ∑ p : Fin 2 × (Fin rest.length → Fin 2), termCoeff p * termDiff p k s ω') :=
      fun k ↦ by
        change StronglyMeasurable[(multiWienerFiltration (Fin 2)).predictable] _
        rw [show Function.uncurry (fun s ω' ↦ ∑ p : Fin 2 × (Fin rest.length → Fin 2),
              termCoeff p * termDiff p k s ω') =
            ∑ p : Fin 2 × (Fin rest.length → Fin 2),
              Function.uncurry (fun s ω' ↦ termCoeff p * termDiff p k s ω') by ext ⟨s, ω'⟩; simp]
        exact Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦
          ((hterm_loc p (Finset.mem_univ p) k).const_mul (termCoeff p)).isStronglyPredictable
    have hcongr_diff : ∀ k : Fin 2, ∀ T : ℝ≥0, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
        ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 T)),
          M i k * wienerStratIterated M rest s ω =
            ∑ p : Fin 2 × (Fin rest.length → Fin 2), termCoeff p * termDiff p k s ω :=
      fun k _ ↦ ih_rest.mono fun ω hω ↦ .of_forall fun s ↦ by
        rw [hω s, Fintype.sum_prod_type]
        have hMk : M i k = ∑ a : Fin 2, M i a * (if a = k then (1 : ℝ) else 0) := by
          rw [Finset.sum_eq_single k]; · simp
          · intro a _ ha; simp [ha]
          · simp
        conv_lhs => rw [hMk, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by dsimp [termCoeff, termDiff]; ring
    have hIto_eq : multiWienerLocalItoIntegral
        (fun k s ω' ↦ M i k * wienerStratIterated M rest s ω') ≡ᵐ[multiWienerMeasure (Fin 2)]
          fun t ω ↦ ∑ p : Fin 2 × (Fin rest.length → Fin 2),
            termCoeff p * multiWienerLocalItoIntegral (termDiff p) t ω := by
      filter_upwards [multiWienerLocalItoIntegral_congr_indist
          (fun k ↦ hlocM.const_mul (M i k)) hsum_pred hcongr_diff,
        multiWienerLocalItoIntegral_finsetSum_indist Finset.univ termCoeff termDiff hterm_loc]
        with ω h1 h2 t
      exact (h1 t).trans (h2 t)
    let e : (Fin 2 × (Fin rest.length → Fin 2)) ≃ (Fin (rest.length + 1) → Fin 2) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin 2) p.1 p.2
        invFun := fun f ↦ (f 0, f ∘ Fin.succ)
        left_inv := fun p ↦ Prod.ext (by simp) (by ext k; simp)
        right_inv := fun f ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp }
    have he_prod : ∀ p : Fin 2 × (Fin rest.length → Fin 2),
        termCoeff p = ∏ r : Fin (rest.length + 1), M ((i :: rest)[r]) (e p r) := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [e, termCoeff]
    have he_list : ∀ p : Fin 2 × (Fin rest.length → Fin 2),
        p.1 :: List.ofFn p.2 = List.ofFn (e p) := fun p ↦
      List.ext_getElem (by simp) fun idx _ _ ↦ by cases idx <;> simp [e]
    cases rest with
    | nil =>
      filter_upwards [hIto_eq] with ω hI t
      refine (wienerStratIterated_singleton M i t ω).trans ((hI t).trans ?_)
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      have hp2 : List.ofFn p.2 = [] := by simp
      have hval : multiWienerLocalItoIntegral (termDiff p) t ω =
          wienerStratIterated 1 (List.ofFn (e p)) t ω := by
        rw [← he_list p, hp2, wienerStratIterated_singleton]
        simp [termDiff, Matrix.one_apply]
      exact congrArg₂ (· * ·) (he_prod p) hval
    | cons j rest₂ =>
      have ih_rest₂ := ih rest₂.length (by simp at hm; omega) rest₂ le_rfl
      have hint_1 : ∀ h : Fin rest₂.length → Fin 2, ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)),
          ∀ T : ℝ≥0, IntegrableOn (fun s ↦ wienerStratIterated 1 (List.ofFn h) s ω)
            (Ioc 0 T) nnvolume :=
        fun h ↦ (hloc1 (List.ofFn h)).ae_integrableOn
      filter_upwards [hIto_eq, ih_rest₂, ae_all_iff.mpr hint_1] with ω hI h2 hintω t
      have h12 : ∀ a b : Fin 2,
          (∑ k : Fin 2, (if a = k then (1 : ℝ) else 0) * (if b = k then (1 : ℝ) else 0)) =
            if a = b then 1 else 0 := by
        intro a b; fin_cases a <;> fin_cases b <;> simp
      have hMij : (∑ k : Fin 2, M i k * M j k) =
          ∑ a : Fin 2, ∑ b : Fin 2, M i a * M j b * (if a = b then (1 : ℝ) else 0) := by
        simp [Fin.sum_univ_two]
      have hdrift : (1 / 2 : ℝ) * (∑ k : Fin 2, M i k * M j k) *
            (∫ s in Ioc 0 t, wienerStratIterated M rest₂ s ω ∂nnvolume) =
          ∑ p : Fin 2 × (Fin (j :: rest₂).length → Fin 2), termCoeff p *
            ((1 / 2 : ℝ) * (∑ k : Fin 2, (if p.1 = k then (1 : ℝ) else 0) *
              (if p.2 0 = k then (1 : ℝ) else 0)) *
              ∫ s in Ioc 0 t,
                wienerStratIterated 1 (List.ofFn (p.2 ∘ Fin.succ)) s ω ∂nnvolume) := by
        let Ir (h : Fin rest₂.length → Fin 2) : ℝ :=
          (∏ r : Fin rest₂.length, M (rest₂[r]) (h r)) *
            ∫ s in Ioc 0 t, wienerStratIterated 1 (List.ofFn h) s ω ∂nnvolume
        have hint_eq : (∫ s in Ioc 0 t, wienerStratIterated M rest₂ s ω ∂nnvolume) =
            ∑ h : Fin rest₂.length → Fin 2, Ir h := by
          rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ h2 s,
            integral_finsetSum Finset.univ fun h _ ↦ (hintω h t).const_mul _]
          exact Finset.sum_congr rfl fun h _ ↦ integral_const_mul _ _
        let e₂ : (Fin 2 × (Fin 2 × (Fin rest₂.length → Fin 2))) ≃
            (Fin 2 × (Fin (j :: rest₂).length → Fin 2)) :=
          Equiv.prodCongr (Equiv.refl (Fin 2))
            { toFun := fun q ↦ Fin.cons (α := fun _ ↦ Fin 2) q.1 q.2
              invFun := fun g ↦ (g 0, g ∘ Fin.succ)
              left_inv := fun q ↦ Prod.ext (by simp) (by ext k; simp)
              right_inv := fun g ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp }
        rw [hint_eq, hMij, mul_assoc, Finset.sum_mul, Finset.mul_sum,
          (Fintype.sum_equiv e₂ _ _ fun _ ↦ rfl).symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hp_coeff : termCoeff (e₂ (a, b, h)) =
            M i a * (M j b * ∏ r : Fin rest₂.length, M (rest₂[r]) (h r)) := by
          dsimp [termCoeff, e₂]; rw [Fin.prod_univ_succ]; simp
        have hp_succ : (e₂ (a, b, h)).2 ∘ Fin.succ = h := by ext r; simp [e₂]
        have hp_fst : (e₂ (a, b, h)).1 = a := rfl
        have hp_z : (e₂ (a, b, h)).2 0 = b := rfl
        rw [hp_coeff, hp_succ, hp_fst, hp_z, h12 a b]; dsimp [Ir]; ring
      refine (wienerStratIterated_cons_cons M i j rest₂ t ω).trans ?_
      refine (congrArg₂ (· + ·) (hI t) hdrift).trans ?_
      refine (Finset.sum_add_distrib.symm).trans ?_
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      have hlist_p2 : List.ofFn p.2 = p.2 0 :: List.ofFn (p.2 ∘ Fin.succ) :=
        List.ext_getElem (by simp) fun idx _ _ ↦ by cases idx <;> simp
      have hval : multiWienerLocalItoIntegral (termDiff p) t ω +
          (1 / 2 : ℝ) * (∑ k : Fin 2, (if p.1 = k then (1 : ℝ) else 0) *
            (if p.2 0 = k then (1 : ℝ) else 0)) *
            (∫ s in Ioc 0 t, wienerStratIterated 1 (List.ofFn (p.2 ∘ Fin.succ)) s ω ∂nnvolume) =
          wienerStratIterated 1 (List.ofFn (e p)) t ω := by
        rw [← he_list p, hlist_p2, wienerStratIterated_cons_cons]
        congr 1; congr 1; ext k s ω'
        simp [termDiff, Matrix.one_apply, Function.comp_def]
      exact (mul_add _ _ _).symm.trans (congrArg₂ (· * ·) (he_prod p) hval)

/-! ### 2. Canonical Wiener Pushforward and Stopped Exit Signatures -/

/-- For any finite index type `κ` and everywhere-continuous, marginal-measurable `IsIndepBrownian`
family `W'` on `(Ω, P)`, pushing forward `P` along `multiWienerOfContinuous W' hcont` recovers the
canonical product Wiener measure `multiWienerMeasure κ`. -/
theorem map_multiWienerOfContinuous_eq_multiWienerMeasure {κ Ω : Type*} [Fintype κ]
    [MeasurableSpace Ω] {P : Measure Ω} {W' : κ → ℝ≥0 → Ω → ℝ}
    (hW' : IsIndepBrownian W' P) (hcont : ∀ k ω, Continuous (W' k · ω))
    (hmeas : ∀ k t, Measurable (W' k t)) :
    P.map (multiWienerOfContinuous W' hcont) = multiWienerMeasure κ := by
  have := hW'.toIsIndepPreBrownian.isProbabilityMeasure
  let Φ := multiWienerOfContinuous W' hcont
  have hΦ_m : Measurable Φ := measurable_multiWienerOfContinuous hcont hmeas
  let Z (p : κ × ℕ) (ω : Ω) : C(unitInterval, ℝ) := Φ ω p.1 p.2
  have hZ_m (p : κ × ℕ) : Measurable (Z p) :=
    (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp hΦ_m)
  let X (p : κ × ℕ) (u : unitInterval) (ω : Ω) : ℝ :=
    W' p.1 ((p.2 : ℝ≥0) + unitInterval.toNNReal u) ω - W' p.1 (p.2 : ℝ≥0) ω
  have hZX (p : κ × ℕ) (u : unitInterval) (ω : Ω) : Z p ω u = X p u ω := by
    simp [Z, Φ, multiWienerOfContinuous_apply, singleWienerOfContinuous_apply, X]
  have hgp_X : IsGaussianProcess
      (fun (q : (p : κ × ℕ) × unitInterval) ω ↦ X q.1 q.2 ω) P := by
    refine hW'.toIsIndepPreBrownian.isGaussianProcess_uncurry.of_isGaussianProcess fun q ↦ ?_
    classical
    let t₁ : ℝ≥0 := (q.1.2 : ℝ≥0) + unitInterval.toNNReal q.2
    let t₀ : ℝ≥0 := (q.1.2 : ℝ≥0)
    exact ⟨{(q.1.1, t₁), (q.1.1, t₀)},
      { toFun f := f ⟨(q.1.1, t₁), by simp⟩ - f ⟨(q.1.1, t₀), by simp⟩
        map_add' _ _ := by simp; abel
        map_smul' _ _ := by simp; ring }, fun _ ↦ by simp [X, t₁, t₀]⟩
  have hX_aem (p : κ × ℕ) (u : unitInterval) : AEMeasurable (X p u) P :=
    ((hmeas p.1 _).sub (hmeas p.1 _)).aemeasurable
  have hcov_zero : ∀ p₁ p₂ : κ × ℕ, p₁ ≠ p₂ → ∀ u₁ u₂ : unitInterval,
      cov[X p₁ u₁, X p₂ u₂; P] = 0 := by
    have hcov_lt : ∀ (k : κ) {n₁ n₂ : ℕ}, n₁ < n₂ → ∀ u₁ u₂ : unitInterval,
        cov[X (k, n₁) u₁, X (k, n₂) u₂; P] = 0 := fun k {n₁ n₂} hlt u₁ u₂ ↦ by
      let a : ℝ≥0 := (n₁ : ℝ≥0)
      let b : ℝ≥0 := (n₁ : ℝ≥0) + unitInterval.toNNReal u₁
      let c : ℝ≥0 := (n₂ : ℝ≥0)
      let d : ℝ≥0 := (n₂ : ℝ≥0) + unitInterval.toNNReal u₂
      have hab : a ≤ b := le_add_of_nonneg_right zero_le
      have hbc : b ≤ c := by
        have hu1 : (u₁ : ℝ) ≤ 1 := u₁.2.2
        have hn12 : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        exact NNReal.coe_le_coe.mp (by
          change (n₁ : ℝ) + ((unitInterval.toNNReal u₁ : ℝ≥0) : ℝ) ≤ (n₂ : ℝ)
          have hcoe : ((unitInterval.toNNReal u₁ : ℝ≥0) : ℝ) = (u₁ : ℝ) := rfl
          linarith)
      have hcd : c ≤ d := le_add_of_nonneg_right zero_le
      have hpre := hW'.toIsIndepPreBrownian.coord k
      change cov[fun ω ↦ W' k b ω - W' k a ω, W' k d - W' k c; P] = 0
      rw [covariance_fun_sub_left (hpre.memLp_eval b (by simp)) (hpre.memLp_eval a (by simp))
        ((hpre.memLp_eval d (by simp)).sub (hpre.memLp_eval c (by simp)))]
      change cov[W' k b, fun ω ↦ W' k d ω - W' k c ω; P] -
        cov[W' k a, fun ω ↦ W' k d ω - W' k c ω; P] = 0
      rw [covariance_fun_sub_right (hpre.memLp_eval b (by simp)) (hpre.memLp_eval d (by simp))
          (hpre.memLp_eval c (by simp)), covariance_fun_sub_right (hpre.memLp_eval a (by simp))
          (hpre.memLp_eval d (by simp)) (hpre.memLp_eval c (by simp)), hpre.covariance_eval,
        hpre.covariance_eval, hpre.covariance_eval, hpre.covariance_eval, min_eq_left
        (hbc.trans hcd), min_eq_left hbc, min_eq_left ((hab.trans hbc).trans hcd), min_eq_left
        (hab.trans hbc)]
      ring
    intro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ hne u₁ u₂
    by_cases hk : k₁ = k₂
    · subst hk; rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
      · exact hcov_lt k₁ hlt u₁ u₂
      · exact absurd rfl hne
      · rw [covariance_comm]; exact hcov_lt k₁ hgt u₂ u₁
    · have hp1 := hW'.toIsIndepPreBrownian.coord k₁
      have hp2 := hW'.toIsIndepPreBrownian.coord k₂
      let a₁ : ℝ≥0 := (n₁ : ℝ≥0); let b₁ : ℝ≥0 := (n₁ : ℝ≥0) + unitInterval.toNNReal u₁
      let a₂ : ℝ≥0 := (n₂ : ℝ≥0); let b₂ : ℝ≥0 := (n₂ : ℝ≥0) + unitInterval.toNNReal u₂
      change cov[fun ω ↦ W' k₁ b₁ ω - W' k₁ a₁ ω, W' k₂ b₂ - W' k₂ a₂; P] = 0
      rw [covariance_fun_sub_left (hp1.memLp_eval b₁ (by simp)) (hp1.memLp_eval a₁ (by simp))
        ((hp2.memLp_eval b₂ (by simp)).sub (hp2.memLp_eval a₂ (by simp)))]
      change cov[W' k₁ b₁, fun ω ↦ W' k₂ b₂ ω - W' k₂ a₂ ω; P] -
        cov[W' k₁ a₁, fun ω ↦ W' k₂ b₂ ω - W' k₂ a₂ ω; P] = 0
      rw [covariance_fun_sub_right (hp1.memLp_eval b₁ (by simp)) (hp2.memLp_eval b₂ (by simp))
          (hp2.memLp_eval a₂ (by simp)), covariance_fun_sub_right (hp1.memLp_eval a₁ (by simp))
          (hp2.memLp_eval b₂ (by simp)) (hp2.memLp_eval a₂ (by simp)),
        hW'.toIsIndepPreBrownian.covariance_eval_of_ne hk,
        hW'.toIsIndepPreBrownian.covariance_eval_of_ne hk,
        hW'.toIsIndepPreBrownian.covariance_eval_of_ne hk,
        hW'.toIsIndepPreBrownian.covariance_eval_of_ne hk]
      ring
  have hX_ind : iIndepFun (fun p ω (u : unitInterval) ↦ X p u ω) P :=
    hgp_X.iIndepFun_of_covariance_eq_zero hX_aem hcov_zero
  have hZ_ind : iIndepFun Z P := by
    rw [iIndepFun_iff_iIndep] at hX_ind ⊢
    convert hX_ind using 1; funext p
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense dense_univ,
      MeasurableSpace.comap_iSup]
    change (⨆ a : ↑(univ : Set unitInterval), _) =
      MeasurableSpace.comap (fun ω u ↦ X p u ω) (⨆ u : unitInterval, _)
    rw [MeasurableSpace.comap_iSup]
    refine le_antisymm
      (iSup_le fun a ↦ le_iSup_of_le a.1 <| by
        rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
        exact le_of_eq (congrArg (MeasurableSpace.comap · inferInstance)
          (funext fun ω ↦ hZX p a.1 ω)))
      (iSup_le fun u ↦ le_iSup_of_le ⟨u, mem_univ u⟩ <| by
        rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
        exact le_of_eq (congrArg (MeasurableSpace.comap · inferInstance)
          (funext fun ω ↦ (hZX p u ω).symm)))
  have hZ_law (p : κ × ℕ) : P.map (Z p) = stdWienerMeasure := by
    have hshift : IsPreBrownianReal
        (fun t ω ↦ W' p.1 ((p.2 : ℝ≥0) + t) ω - W' p.1 (p.2 : ℝ≥0) ω) P :=
      (hW'.toIsIndepPreBrownian.coord p.1).shift (p.2 : ℝ≥0)
    exact (hasLaw_unitIntervalRestrict_stdWienerMeasure hshift
      (fun ω ↦ ((hcont p.1 ω).comp (continuous_const.add continuous_id)).sub
        continuous_const)).map_eq
  have hcomp : Φ = (MeasurableEquiv.curry κ ℕ C(unitInterval, ℝ)) ∘ (fun ω p ↦ Z p ω) := rfl
  change P.map Φ = multiWienerMeasure κ
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry κ ℕ C(unitInterval, ℝ)).measurable
      (measurable_pi_iff.mpr hZ_m),
    hZ_ind.map_fun_eq_infinitePi_map hZ_m]
  simp_rw [hZ_law]
  rw [Measure.infinitePi_map_curry (fun _ _ ↦ (stdWienerMeasure : Measure C(unitInterval, ℝ))),
    ← stdWienerInfinitePi_def, Measure.infinitePi_eq_pi, multiWienerMeasure_def]

private def cleanPlanarCoord {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ)
    (i : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if Continuous (fun s ↦ W i s ω) then W i t ω - W i 0 ω else 0

private lemma continuous_cleanPlanarCoord {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ)
    (i : Fin 2) (ω : Ω) : Continuous (fun t ↦ cleanPlanarCoord W i t ω) := by
  classical
  dsimp [cleanPlanarCoord]
  split_ifs with hc
  · exact hc.sub continuous_const
  · exact continuous_const

/-- Canonical path-space map sending a planar process `W : Fin 2 → ℝ≥0 → Ω → ℝ` into
`MultiWienerSpace (Fin 2)` via its centered continuous sample paths. -/
def planarWienerMap {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    MultiWienerSpace (Fin 2) :=
  multiWienerOfContinuous (cleanPlanarCoord W) (continuous_cleanPlanarCoord W) ω

private lemma ae_planarWienerMap_eq_clean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W W' : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hcont : ∀ i ω, Continuous (W' i · ω)) (hzero : ∀ i ω, W' i 0 ω = 0)
    (hae : ∀ᵐ ω ∂P, ∀ i t, W i t ω = W' i t ω) :
    planarWienerMap W =ᵐ[P] multiWienerOfContinuous W' hcont := by
  filter_upwards [hae] with ω hω
  ext i n u
  have hci : Continuous (fun s ↦ W i s ω) := (hcont i ω).congr fun s ↦ (hω i s).symm
  simp only [planarWienerMap, multiWienerOfContinuous_apply, singleWienerOfContinuous_apply,
    cleanPlanarCoord, ite_eq_left hci, hω i, hzero i ω, sub_zero]

/-- `planarWienerMap W` is `P`-almost everywhere measurable and pushes `P` forward to
`multiWienerMeasure (Fin 2)` for every `IsIndepBrownian W P`. -/
theorem aemeasurable_and_map_planarWienerMap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P) :
    AEMeasurable (planarWienerMap W) P ∧
      P.map (planarWienerMap W) = multiWienerMeasure (Fin 2) := by
  obtain ⟨W', -, hW'_ind, -, hcont, hzero, hmeas, hae⟩ := hW.exists_clean_filtered_version
  have hpeq := ae_planarWienerMap_eq_clean hcont hzero hae
  have hm' := measurable_multiWienerOfContinuous hcont hmeas
  exact ⟨hm'.aemeasurable.congr hpeq.symm,
    (Measure.map_congr hpeq).trans (map_multiWienerOfContinuous_eq_multiWienerMeasure
      hW'_ind hcont hmeas)⟩

/-- `planarWienerMap W` preserves the displaced trajectories and first exit time from `unitDisc`
`P`-almost surely. -/
theorem ae_planarWienerMap_displaced_and_exit {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0,
        euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2)) t (planarWienerMap W ω) =
          euclideanDisplacedProcess z W t ω) ∧
      firstExitTime (euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2))) unitDisc
          (planarWienerMap W ω) =
        firstExitTime (euclideanDisplacedProcess z W) unitDisc ω := by
  obtain ⟨W', -, -, -, hcont, hzero, -, hae⟩ := hW.exists_clean_filtered_version
  filter_upwards [hae, ae_planarWienerMap_eq_clean hcont hzero hae] with ω hω hmap
  have hdisp : ∀ t : ℝ≥0,
      euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2)) t (planarWienerMap W ω) =
        euclideanDisplacedProcess z W t ω := fun t ↦ by
    rw [hmap]; ext i
    simp [multiWienerCoord_multiWienerOfContinuous, hzero i ω, hω i t]
  refine ⟨hdisp, ?_⟩
  simp only [firstExitTime_apply, hdisp]

/-- Standard $2 \times 2$ matrix of a planar linear map with respect to
`(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis`. -/
def planarLinMatrix (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A

theorem planarLinMatrix_def (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    planarLinMatrix A =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis A := by rfl

@[simp] theorem planarLinMatrix_id : planarLinMatrix LinearMap.id = 1 := by
  rw [planarLinMatrix_def, LinearMap.toMatrix_id]

/-- Stopped Stratonovich signature $S(A[B^z])_{0, \tau_{\mathbb{D}}} \in T((\mathbb{R}^2))$ of a
linearly transformed planar Brownian motion $A[B^z]$ stopped at the first exit time
$\tau_{\mathbb{D}}$ from `unitDisc`. -/
def stoppedLinearBrownianSig
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    RealTensorSeries :=
  WordSeries.mk fun w ↦
    wienerStratIterated (planarLinMatrix A) w.toList.reverse
      ((firstExitTime (euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2))) unitDisc
        (planarWienerMap W ω)).untopD 0)
      (planarWienerMap W ω)

/-- Stopped Stratonovich signature $S(B^z)_{0, \tau_{\mathbb{D}}} \in T((\mathbb{R}^2))$ of planar
Brownian motion starting at `z` stopped at the first exit time $\tau_{\mathbb{D}}$ from
`unitDisc`. -/
def stoppedBrownianSig (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*}
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) : RealTensorSeries :=
  stoppedLinearBrownianSig LinearMap.id z W ω

theorem stoppedBrownianSig_def (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*}
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stoppedBrownianSig z W ω = stoppedLinearBrownianSig LinearMap.id z W ω := by rfl

@[simp] theorem stoppedLinearBrownianSig_id (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*}
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    stoppedLinearBrownianSig LinearMap.id z W ω = stoppedBrownianSig z W ω := by rfl

@[simp] theorem coeff_stoppedLinearBrownianSig
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*} (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (stoppedLinearBrownianSig A z W ω) =
      wienerStratIterated (planarLinMatrix A) w.toList.reverse
        ((firstExitTime (euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2))) unitDisc
          (planarWienerMap W ω)).untopD 0)
        (planarWienerMap W ω) := by
  rw [stoppedLinearBrownianSig, WordSeries.coeff_mk]

@[simp] theorem coeff_stoppedBrownianSig (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*}
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (ω : Ω) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (stoppedBrownianSig z W ω) =
      wienerStratIterated 1 w.toList.reverse
        ((firstExitTime (euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2))) unitDisc
          (planarWienerMap W ω)).untopD 0)
        (planarWienerMap W ω) := by
  rw [stoppedBrownianSig_def, coeff_stoppedLinearBrownianSig, planarLinMatrix_id]

/-- Coordinatewise expected stopped Stratonovich signature
$\mathbb{E}[S(A[B^z])_{0, \tau_{\mathbb{D}}}] \in T((\mathbb{R}^2))$. -/
def expectedStoppedLinearBrownianSig
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*} [MeasurableSpace Ω]
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : RealTensorSeries :=
  WordSeries.mk fun w ↦ ∫ ω, WordSeries.coeff w (stoppedLinearBrownianSig A z W ω) ∂P

/-- Coordinatewise expected stopped Stratonovich signature
$\mathbb{E}[S(B^z)_{0, \tau_{\mathbb{D}}}] \in T((\mathbb{R}^2))$ of planar Brownian motion up to
the first exit time of the unit disc. -/
def expectedStoppedBrownianSig (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*} [MeasurableSpace Ω]
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : RealTensorSeries :=
  expectedStoppedLinearBrownianSig LinearMap.id z W P

theorem expectedStoppedBrownianSig_def (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*}
    [MeasurableSpace Ω] (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    expectedStoppedBrownianSig z W P = expectedStoppedLinearBrownianSig LinearMap.id z W P := by
  rfl

@[simp] theorem expectedStoppedLinearBrownianSig_id (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*}
    [MeasurableSpace Ω] (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    expectedStoppedLinearBrownianSig LinearMap.id z W P = expectedStoppedBrownianSig z W P := by
  rfl

@[simp] theorem coeff_expectedStoppedLinearBrownianSig
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*} [MeasurableSpace Ω]
    (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (expectedStoppedLinearBrownianSig A z W P) =
      ∫ ω, WordSeries.coeff w (stoppedLinearBrownianSig A z W ω) ∂P := by
  rw [expectedStoppedLinearBrownianSig, WordSeries.coeff_mk]

@[simp] theorem coeff_expectedStoppedBrownianSig (z : EuclideanSpace ℝ (Fin 2)) {Ω : Type*}
    [MeasurableSpace Ω] (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (expectedStoppedBrownianSig z W P) =
      ∫ ω, WordSeries.coeff w (stoppedBrownianSig z W ω) ∂P := by
  rw [expectedStoppedBrownianSig_def, coeff_expectedStoppedLinearBrownianSig]
  simp_rw [stoppedLinearBrownianSig_id]

/-- **Pathwise almost-sure linear equivariance of stopped Brownian signatures**: for every
linear map `A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)`,
`z : EuclideanSpace ℝ (Fin 2)`, and `IsIndepBrownian W P`, almost surely
$S(A[B^z])_{0, \tau_{\mathbb{D}}} = \mathbf{A}[S(B^z)_{0, \tau_{\mathbb{D}}}]$. -/
theorem ae_stoppedLinearBrownianSig_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ} (hW : IsIndepBrownian W P)
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂P, stoppedLinearBrownianSig A z W ω =
      tensorExtend (planarLinMatrix A) (stoppedBrownianSig z W ω) := by
  let M := planarLinMatrix A
  obtain ⟨haem, hmap⟩ := aemeasurable_and_map_planarWienerMap hW
  have hcount : Countable (FreeMonoid (Fin 2)) :=
    Function.Injective.countable (f := FreeMonoid.toList) fun _ _ ↦ FreeMonoid.ext
  have hcan : ∀ᵐ ξ ∂(multiWienerMeasure (Fin 2)), ∀ w : FreeMonoid (Fin 2),
      ∀ t : ℝ≥0, wienerStratIterated M w.toList.reverse t ξ =
        ∑ f : Fin w.toList.reverse.length → Fin 2,
          (∏ r : Fin w.toList.reverse.length, M (w.toList.reverse[r]) (f r)) *
            wienerStratIterated 1 (List.ofFn f) t ξ :=
    ae_all_iff.mpr fun w ↦ wienerStratIterated_linear_indist M w.toList.reverse
  have hpull : ∀ᵐ ω ∂P, ∀ w : FreeMonoid (Fin 2), ∀ t : ℝ≥0,
      wienerStratIterated M w.toList.reverse t (planarWienerMap W ω) =
        ∑ f : Fin w.toList.reverse.length → Fin 2,
          (∏ r : Fin w.toList.reverse.length, M (w.toList.reverse[r]) (f r)) *
            wienerStratIterated 1 (List.ofFn f) t (planarWienerMap W ω) := by
    rw [← hmap] at hcan
    exact ae_of_ae_map haem hcan
  filter_upwards [hpull] with ω hω
  ext w
  rw [coeff_stoppedLinearBrownianSig, coeff_tensorExtend]
  change wienerStratIterated M w.toList.reverse _ _ =
    ∑ f : Fin w.toList.length → Fin 2,
      (∏ k : Fin w.toList.length, M (w.toList[k]) (f k)) *
        WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (stoppedBrownianSig z W ω)
  rw [hω w _]
  let eIdx : Fin w.toList.reverse.length ≃ Fin w.toList.length :=
    (finCongr List.length_reverse).trans Fin.revPerm
  refine Fintype.sum_equiv (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2))) _ _ fun f ↦ ?_
  have hprod : ∏ r : Fin w.toList.reverse.length, M (w.toList.reverse[r]) (f r) =
      ∏ k : Fin w.toList.length, M (w.toList[k])
        (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2)) f k) :=
    Fintype.prod_equiv eIdx _ _ fun r ↦ by
      have hr : w.toList.reverse[r] = w.toList[eIdx r] := by
        simp [eIdx, List.getElem_reverse, Fin.rev, show w.toList.length - 1 - r.1 =
          w.toList.length - (r.1 + 1) by omega]
      rw [hr]; simp
  have hrev : List.ofFn f = (FreeMonoid.ofList
      (List.ofFn (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2)) f))).toList.reverse :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp only [List.length_ofFn] at hj
      have hidx : eIdx.symm ⟨w.toList.length - 1 - j, by simp at hj; omega⟩ = ⟨j, hj⟩ := by
        ext; simp only [eIdx, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
          Fin.val_rev, finCongr_symm, finCongr_apply, Fin.val_cast]
        simp only [List.length_reverse] at hj; omega
      simp [List.getElem_reverse, hidx]
  rw [hprod, coeff_stoppedBrownianSig, hrev]

/-! ### 3. Polynomial Itô Formula, Damped Energy, and the Lyons–Ni Expectation Theorem -/

/-- Squaring a localized multi-Brownian Itô process via Itô's formula. -/
theorem isMultiLocalItoProcess_sq {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ 2 := by rw [hd1]; ext x; simp
  have hcomp := hX.comp_contDiff (F := fun x : ℝ ↦ x ^ 2) (contDiff_id.pow 2)
  rw [hd2, hd1] at hcomp
  convert hcomp using 1; ext t ω; ring

/-- Itô product rule for two localized multi-Brownian Itô processes. -/
theorem isMultiLocalItoProcess_mul {κ : Type*} [Fintype κ]
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ} {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (hY : IsMultiLocalItoProcess Y Y₀ c d) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + Y t ω * a t ω + ∑ k : κ, b k t ω * d k t ω)
      (fun k t ω ↦ X t ω * d k t ω + Y t ω * b k t ω) := by
  have hpol := (((isMultiLocalItoProcess_sq (hX.add hY)).sub
    (isMultiLocalItoProcess_sq hX)).sub (isMultiLocalItoProcess_sq hY)).smul (1 / 2 : ℝ)
  convert hpol using 1
  · ext t ω; simp only [Pi.sub_apply, Pi.add_apply]; ring
  · ext ω; simp only [Pi.sub_apply, Pi.add_apply]; ring
  · ext t ω; simp only [Pi.sub_apply, Pi.add_apply]
    have hsum : (∑ k : κ, (b k t ω + d k t ω) ^ 2) - (∑ k : κ, b k t ω ^ 2) -
        (∑ k : κ, d k t ω ^ 2) = 2 * ∑ k : κ, b k t ω * d k t ω := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  · ext k t ω; simp only [Pi.add_apply]; ring

/-- Finite-sum closure for localized multi-Brownian Itô processes. -/
theorem isMultiLocalItoProcess_finsetSum {κ α : Type*} [Fintype κ] (s : Finset α)
    {X : α → ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : α → MultiWienerSpace κ → ℝ}
    {a : α → ℝ≥0 → MultiWienerSpace κ → ℝ} {b : α → κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : ∀ x ∈ s, IsMultiLocalItoProcess (X x) (X₀ x) (a x) (b x)) :
    IsMultiLocalItoProcess (fun t ω ↦ ∑ x ∈ s, X x t ω) (fun ω ↦ ∑ x ∈ s, X₀ x ω)
      (fun t ω ↦ ∑ x ∈ s, a x t ω) (fun k t ω ↦ ∑ x ∈ s, b x k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (IsMultiLocalItoProcess.const (κ := κ) (ξ := fun _ ↦ (0 : ℝ))
      stronglyMeasurable_const)
  | insert x s' hx ih =>
    have hadd := (hX x (Finset.mem_insert_self x s')).add
      (ih fun y hy ↦ hX y (Finset.mem_insert_of_mem hy))
    convert hadd using 1 <;> [ext t ω; ext ω; ext t ω; ext k t ω] <;>
      simp [Finset.sum_insert hx]

private def canDisp (z : EuclideanSpace ℝ (Fin 2)) :
    ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2))

private def canExit (z : EuclideanSpace ℝ (Fin 2)) :
    MultiWienerSpace (Fin 2) → WithTop ℝ≥0 :=
  firstExitTime (canDisp z) unitDisc

private lemma isIndepBrownian_multiWienerCoord (κ : Type*) [Fintype κ] :
    IsIndepBrownian (multiWienerCoord (κ := κ)) (multiWienerMeasure κ) := by
  have heqW : (multiWienerCoord (κ := κ)) = piGluedWienerProcess κ := by ext k t ω; rfl
  have heqP : multiWienerMeasure κ = piGluedWienerMeasure κ := rfl
  rw [heqW, heqP]; exact isIndepBrownian_piGluedWienerProcess κ

private lemma isStoppingTime_canExit (z : EuclideanSpace ℝ (Fin 2)) :
    IsStoppingTime (multiWienerFiltration (Fin 2)) (canExit z) :=
  (adapted_euclideanDisplacedProcess z adapted_multiWienerCoord).isStoppingTime_firstExitTime
    (fun ω ↦ continuous_euclideanDisplacedProcess z fun i ↦ continuous_multiWienerCoord i ω)
    Metric.isOpen_ball

private lemma ae_canExit_lt_top (z : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), canExit z ω < ⊤ :=
  (isIndepBrownian_multiWienerCoord (Fin 2)).ae_firstExitTime_lt_top_of_isBounded z
    Metric.isBounded_ball

private lemma canDisp_mem_closedUnitDisc_of_le {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) {s : ℝ≥0} {ω : MultiWienerSpace (Fin 2)}
    (hs : (s : WithTop ℝ≥0) ≤ canExit z ω) :
    canDisp z s ω ∈ closedUnitDisc := by
  have h0 : canDisp z 0 ω ∈ closure unitDisc := by
    rw [unitDisc_def, closure_ball 0 one_ne_zero, ← closedUnitDisc_def]
    have hz0 := euclideanDisplacedProcess_zero_of_eq_zero z
      (W := multiWienerCoord (κ := Fin 2)) (ω := ω) fun i ↦ multiWienerCoord_zero i ω
    simpa [canDisp, hz0] using hz
  have hcont := continuous_euclideanDisplacedProcess z fun i ↦ continuous_multiWienerCoord i ω
  have hc := mem_closure_of_le_firstExitTime hcont h0 hs
  rwa [unitDisc_def, closure_ball 0 one_ne_zero, ← closedUnitDisc_def] at hc

private lemma coord_abs_le_one_of_mem_closedUnitDisc {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ closedUnitDisc) (i : Fin 2) : |y i| ≤ 1 := by
  have hsq : (y i) ^ 2 ≤ 1 := by
    have hn : ‖y‖ ^ 2 ≤ 1 := by
      have h1 := mem_closedUnitDisc_iff.mp hy
      nlinarith [norm_nonneg y]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hn
    fin_cases i <;> (dsimp at hn ⊢; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma isMultiLocalItoProcess_canDisp_coord (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    IsMultiLocalItoProcess (fun t ω ↦ canDisp z t ω i) (fun _ ↦ z i) (fun _ _ ↦ 0)
      (fun k _ _ ↦ if k = i then 1 else 0) := by
  have hadd := (IsMultiLocalItoProcess.const (κ := Fin 2) (ξ := fun _ ↦ z i)
    stronglyMeasurable_const).add (IsMultiLocalItoProcess.of_multiWienerCoord (κ := Fin 2) i)
  convert hadd using 1 <;> [ext t ω; ext ω; ext t ω; ext k t ω] <;> simp [canDisp]

private lemma isMultiLocalItoProcess_mvPolynomial_eval (z : EuclideanSpace ℝ (Fin 2))
    (p : MvPolynomial (Fin 2) ℝ) :
    IsMultiLocalItoProcess (fun t ω ↦ MvPolynomial.eval (canDisp z t ω) p)
      (fun _ ↦ MvPolynomial.eval z p)
      (fun t ω ↦ (1 / 2 : ℝ) * MvPolynomial.eval (canDisp z t ω) (MvPolynomial.laplacian p))
      (fun k t ω ↦ MvPolynomial.eval (canDisp z t ω) (MvPolynomial.pderiv k p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa [MvPolynomial.laplacian_C] using
      (IsMultiLocalItoProcess.const (κ := Fin 2) (ξ := fun _ ↦ c) stronglyMeasurable_const)
  | add p q hp hq =>
    convert hp.add hq using 1 <;> [ext t ω; ext ω; ext t ω; ext k t ω] <;>
      simp [Pi.add_apply, mul_add]
  | mul_X p i hp =>
    have hmul := isMultiLocalItoProcess_mul hp (isMultiLocalItoProcess_canDisp_coord z i)
    convert hmul using 1
    · ext t ω; simp
    · ext ω; simp
    · ext t ω
      rw [MvPolynomial.laplacian_mul, MvPolynomial.laplacian_X]
      simp only [mul_zero, add_zero, map_add, map_mul, map_ofNat, map_sum, MvPolynomial.eval_X,
        MvPolynomial.pderiv_X, Pi.single_apply]
      have hsum1 : (∑ x : Fin 2, MvPolynomial.eval (canDisp z t ω) ((MvPolynomial.pderiv x) p) *
          MvPolynomial.eval (canDisp z t ω) (if i = x then 1 else 0)) =
          MvPolynomial.eval (canDisp z t ω) ((MvPolynomial.pderiv i) p) := by
        rw [Finset.sum_eq_single i]; · simp
        · intro k _ hk; simp [Ne.symm hk]
        · simp
      have hsum2 : (∑ k : Fin 2, MvPolynomial.eval (canDisp z t ω) ((MvPolynomial.pderiv k) p) *
          (if k = i then (1 : ℝ) else 0)) =
          MvPolynomial.eval (canDisp z t ω) ((MvPolynomial.pderiv i) p) := by
        rw [Finset.sum_eq_single i]; · simp
        · intro k _ hk; simp [hk]
        · simp
      rw [hsum1, hsum2]; ring
    · ext k t ω
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      fin_cases i <;> fin_cases k <;> simp [mul_comm]

private def truncQuad (K x : ℝ) : ℝ := K * x ^ 2 / (K + x ^ 2)

private lemma truncQuad_props {K : ℝ} (hK : 0 < K) :
    ContDiff ℝ 2 (truncQuad K) ∧
    truncQuad K 0 = 0 ∧
    (∀ x : ℝ, 0 ≤ truncQuad K x ∧ truncQuad K x ≤ K ∧ truncQuad K x ≤ x ^ 2) ∧
    (∀ x : ℝ, (deriv (truncQuad K) x) ^ 2 ≤ 4 * truncQuad K x ∧
      |deriv (truncQuad K) x| ≤ K + 1 ∧ |deriv (deriv (truncQuad K)) x| ≤ 2) := by
  have hden : ∀ x : ℝ, 0 < K + x ^ 2 := fun x ↦ by positivity
  have hcd : ContDiff ℝ 2 (truncQuad K) :=
    ((contDiff_const.mul (contDiff_id.pow 2)).div
      (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ (hden x).ne')
  have hd1_at : ∀ x : ℝ, HasDerivAt (truncQuad K)
      (2 * K ^ 2 * x / (K + x ^ 2) ^ 2) x := fun x ↦ by
    have hq : HasDerivAt (truncQuad K) _ x :=
      ((hasDerivAt_pow 2 x).const_mul K).div ((hasDerivAt_pow 2 x).const_add K) (hden x).ne'
    refine hq.congr_deriv ?_
    field_simp [(hden x).ne']; ring
  have hd1 : deriv (truncQuad K) = fun x : ℝ ↦ 2 * K ^ 2 * x / (K + x ^ 2) ^ 2 := by
    ext x; exact (hd1_at x).deriv
  have hd2 : ∀ x : ℝ, deriv (deriv (truncQuad K)) x =
      2 * K ^ 2 * (K - 3 * x ^ 2) / (K + x ^ 2) ^ 3 := fun x ↦ by
    rw [hd1]
    have hdn : HasDerivAt (fun y : ℝ ↦ (K + y ^ 2) ^ 2) _ x :=
      ((hasDerivAt_pow 2 x).const_add K).pow 2
    have hq : HasDerivAt (fun y : ℝ ↦ 2 * K ^ 2 * y / (K + y ^ 2) ^ 2) _ x :=
      ((hasDerivAt_id x).const_mul (2 * K ^ 2)).div hdn (pow_pos (hden x) 2).ne'
    rw [hq.deriv]; simp only [id_eq]; field_simp [(hden x).ne']; ring
  refine ⟨hcd, by simp [truncQuad], fun x ↦ ?_, fun x ↦ ?_⟩
  · refine ⟨by unfold truncQuad; positivity, ?_, ?_⟩ <;>
      · rw [truncQuad, div_le_iff₀ (hden x)]; nlinarith [sq_nonneg x]
  · refine ⟨?_, ?_, ?_⟩
    · rw [hd1, truncQuad, div_pow, mul_div_assoc',
        div_le_div_iff₀ (pow_pos (pow_pos (hden x) 2) 2) (hden x)]
      have hdiff : 4 * (K * x ^ 2) * ((K + x ^ 2) ^ 2) ^ 2 -
          (2 * K ^ 2 * x) ^ 2 * (K + x ^ 2) =
          4 * K * x ^ 4 * (K + x ^ 2) * (3 * K ^ 2 + 3 * K * x ^ 2 + x ^ 4) := by ring
      linarith [show 0 ≤ 4 * K * x ^ 4 * (K + x ^ 2) *
        (3 * K ^ 2 + 3 * K * x ^ 2 + x ^ 4) by positivity]
    · have hsq : (deriv (truncQuad K) x) ^ 2 ≤ (K + 1) ^ 2 := by
        have h1 : (deriv (truncQuad K) x) ^ 2 ≤ 4 * K := by
          rw [hd1, div_pow, div_le_iff₀ (pow_pos (pow_pos (hden x) 2) 2)]
          have hdiff : 4 * K * ((K + x ^ 2) ^ 2) ^ 2 - (2 * K ^ 2 * x) ^ 2 = 4 * K *
              ((K ^ 2 - K * x ^ 2) ^ 2 + 5 * K ^ 3 * x ^ 2 + 5 * K ^ 2 * x ^ 4 +
                4 * K * x ^ 6 + x ^ 8) := by ring
          linarith [show 0 ≤ 4 * K * ((K ^ 2 - K * x ^ 2) ^ 2 + 5 * K ^ 3 * x ^ 2 +
            5 * K ^ 2 * x ^ 4 + 4 * K * x ^ 6 + x ^ 8) by positivity]
        nlinarith [sq_nonneg (K - 1)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · rw [hd2 x, abs_div, abs_of_pos (pow_pos (hden x) 3), div_le_iff₀ (pow_pos (hden x) 3),
        abs_le]
      exact ⟨by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), pow_pos hK 3],
        by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), pow_pos hK 3]⟩

private lemma tendsto_truncQuad_nat (x : ℝ) :
    Tendsto (fun m : ℕ ↦ truncQuad ((m : ℝ) + 1) x) atTop (𝓝 (x ^ 2)) := by
  have heq : (fun m : ℕ ↦ truncQuad ((m : ℝ) + 1) x) =
      (fun _ : ℕ ↦ x ^ 2) / (fun m : ℕ ↦ (1 : ℝ) + x ^ 2 * ((m : ℝ) + 1)⁻¹) := by
    ext m; have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [Pi.div_apply, truncQuad]
    field_simp [hm.ne', (show (0 : ℝ) < (m : ℝ) + 1 + x ^ 2 by positivity).ne']
  rw [heq]
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hden_lim : Tendsto (fun m : ℕ ↦ (1 : ℝ) + x ^ 2 * ((m : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  simpa using tendsto_const_nhds.div hden_lim one_ne_zero

private lemma isStronglyPredictable_sq_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ (fun s ω ↦ (f s ω) ^ 2) := hf.pow 2

private lemma isStronglyPredictable_abs_process {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ (fun s ω ↦ |f s ω|) := hf.norm

private lemma integrable_setIntegral_of_lintegral_le
    {g : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ}
    (hg_pred : IsStronglyPredictable (multiWienerFiltration (Fin 2)) g)
    (hg_nn : ∀ s ω, 0 ≤ g s ω) {C : ℝ}
    (hC : ∀ T : ℝ≥0, ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (g s ω) ∂nnvolume
      ∂(multiWienerMeasure (Fin 2)) ≤ ENNReal.ofReal C) (T : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Ioc 0 T, g s ω ∂nnvolume) (multiWienerMeasure (Fin 2)) ∧
      (∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), IntegrableOn (fun s ↦ g s ω) (Ioc 0 T) nnvolume) ∧
      ∫ ω, (∫ s in Ioc 0 T, g s ω ∂nnvolume) ∂(multiWienerMeasure (Fin 2)) ≤ max 0 C := by
  let P := multiWienerMeasure (Fin 2); let μT := nnvolume.restrict (Ioc 0 T)
  have hsm : StronglyMeasurable (Function.uncurry g) :=
    hg_pred.mono (multiWienerFiltration (Fin 2)).predictable_le_prod
  have hprod_lt : ∫⁻ p : ℝ≥0 × MultiWienerSpace (Fin 2),
      ‖Function.uncurry g p‖ₑ ∂(μT.prod P) < ⊤ := by
    rw [lintegral_prod_symm _ hsm.measurable.eNorm.aemeasurable]
    have heq : ∀ ω, (∫⁻ s, ‖g s ω‖ₑ ∂μT) = ∫⁻ s in Ioc 0 T, ENNReal.ofReal (g s ω) ∂nnvolume :=
      fun ω ↦ lintegral_congr fun s ↦ Real.eNorm_eq_ofReal (hg_nn s ω)
    dsimp only [Function.uncurry]; rw [lintegral_congr heq]
    exact (hC T).trans_lt ENNReal.ofReal_lt_top
  have hint_prod : Integrable (Function.uncurry g) (μT.prod P) :=
    ⟨hsm.aestronglyMeasurable, hprod_lt⟩
  have hint_int := hint_prod.integral_prod_right
  have hint_ae := hint_prod.prod_left_ae
  refine ⟨hint_int, hint_ae, ?_⟩
  have hle_ofReal : ENNReal.ofReal (∫ ω, (∫ s in Ioc 0 T, g s ω ∂nnvolume) ∂P) ≤
      ENNReal.ofReal (max 0 C) := by
    have hint_int' : Integrable (fun ω ↦ ∫ s in Ioc 0 T, g s ω ∂nnvolume) P := hint_int
    rw [ofReal_integral_eq_lintegral_ofReal hint_int'
      (.of_forall fun ω ↦ integral_nonneg fun s ↦ hg_nn s ω)]
    have hcongr : (∫⁻ ω, ENNReal.ofReal (∫ s in Ioc 0 T, g s ω ∂nnvolume) ∂P) =
        ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (g s ω) ∂nnvolume ∂P :=
      lintegral_congr_ae (hint_ae.mono fun ω hω ↦
        ofReal_integral_eq_lintegral_ofReal hω (.of_forall fun s ↦ hg_nn s ω))
    rw [hcongr]; exact (hC T).trans (ENNReal.ofReal_le_ofReal (le_max_right 0 C))
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 C)).mp hle_ofReal

private lemma integrableOn_ite_le_const {Ω : Type*} {τ : Ω → WithTop ℝ≥0} (c : ℝ)
    (T : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then c else 0)
      (Ioc 0 T) nnvolume := by
  have hfin : nnvolume (Ioc 0 T) ≠ ⊤ := by rw [nnvolume_Ioc]; simp
  have hc_int : IntegrableOn (fun _ : ℝ≥0 ↦ c) (Ioc 0 T) nnvolume :=
    integrableOn_const (hs := hfin)
  cases hτ : τ ω with
  | top => simpa only [le_top, ↓reduceIte] using hc_int
  | coe u =>
    have heq : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then c else 0) =
        (Iic u).indicator (fun _ ↦ c) := by
      ext s; simp only [indicator_apply, mem_Iic]; exact if_congr WithTop.coe_le_coe rfl rfl
    rw [heq]; exact hc_int.indicator measurableSet_Iic

/-- Uniform global $L^2(\mathrm{d}t \otimes \mathrm{d}P)$ energy bound up to first exit time from
`unitDisc` for every iterated Stratonovich integral `wienerStratIterated 1 l`. -/
theorem exists_lintegral_stopped_sq_le {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ closedUnitDisc) (l : List (Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0,
      ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal
        (if (s : WithTop ℝ≥0) ≤
            firstExitTime (euclideanDisplacedProcess z (multiWienerCoord (κ := Fin 2))) unitDisc ω
          then (wienerStratIterated 1 l s ω) ^ 2 else 0)
        ∂nnvolume ∂(multiWienerMeasure (Fin 2)) ≤ ENNReal.ofReal C := by
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  have hτ := isStoppingTime_canExit z
  let pDisc : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
  let V : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ :=
    fun t ω ↦ MvPolynomial.eval (canDisp z t ω) pDisc
  have hV_ito : IsMultiLocalItoProcess V (fun _ ↦ 1 - z 0 ^ 2 - z 1 ^ 2)
      (fun _ _ ↦ -2) (fun k t ω ↦ -2 * canDisp z t ω k) := by
    have hp := isMultiLocalItoProcess_mvPolynomial_eval z pDisc
    convert hp using 1
    · ext ω; simp [pDisc]
    · ext t ω
      have hlap : MvPolynomial.laplacian pDisc = -4 := by
        rw [show pDisc = 1 - MvPolynomial.normSq (Fin 2) ℝ by
          simp [pDisc, MvPolynomial.normSq_def, Fin.sum_univ_two]; ring]
        rw [map_sub, show (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 1 from rfl,
          MvPolynomial.laplacian_C, MvPolynomial.laplacian_normSq]
        simp; norm_num
      rw [hlap]; simp; norm_num
    · ext k t ω
      fin_cases k <;> simp [pDisc, pow_two, Derivation.leibniz, MvPolynomial.pderiv_X] <;> ring
  have hV_le : ∀ (s : ℝ≥0) ω, (s : WithTop ℝ≥0) ≤ canExit z ω → 0 ≤ V s ω ∧ V s ω ≤ 1 :=
    fun s ω hs ↦ by
      let y := canDisp z s ω
      have hy := mem_closedUnitDisc_iff.mp (canDisp_mem_closedUnitDisc_of_le hz hs)
      have hyn : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
        have hsq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
      simp only [V, pDisc, map_sub, map_one, map_pow, MvPolynomial.eval_X]
      exact ⟨by linarith, by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]⟩
  have hV_stop_bounds : ∀ t ω, 0 ≤ stoppedProcess V (canExit z) t ω ∧
      stoppedProcess V (canExit z) t ω ≤ 1 := fun t ω ↦ by
    by_cases hle : (t : WithTop ℝ≥0) ≤ canExit z ω
    · rw [stoppedProcess_eq_of_le hle]; exact hV_le t ω hle
    · cases hτw : canExit z ω with
      | top => exact absurd (hτw ▸ le_top) hle
      | coe u =>
        rw [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le,
          show (canExit z ω).untopA = u by rw [hτw]; rfl]
        exact hV_le u ω (hτw ▸ le_rfl)
  suffices ∀ n : ℕ, ∀ m : List (Fin 2), m.length ≤ n →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0,
        ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal
          (if (s : WithTop ℝ≥0) ≤ canExit z ω then (wienerStratIterated 1 m s ω) ^ 2 else 0)
          ∂nnvolume ∂P ≤ ENNReal.ofReal C from this l.length l le_rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro m hm; cases m with
  | nil =>
    refine ⟨1, zero_le_one, fun T ↦ ?_⟩
    have hV_stop := hV_ito.stoppedProcess hτ
    have hV_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, |stoppedProcess V (canExit z) s ω| ≤ 1 :=
      .of_forall fun ω s _ ↦ abs_le.mpr
        ⟨by linarith [(hV_stop_bounds s ω).1], (hV_stop_bounds s ω).2⟩
    let ind1 (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
      if (s : WithTop ℝ≥0) ≤ canExit z ω then 1 else 0
    have hind_pred : IsStronglyPredictable ℱ ind1 :=
      (IsMultiLocalItoProcess.const (κ := Fin 2) (ξ := fun _ ↦ (1 : ℝ))
        stronglyMeasurable_const).isStronglyPredictable_X.ite_le hτ
    have hind_int : Integrable (fun ω ↦ ∫ s in Ioc 0 T, ind1 s ω ∂nnvolume) P := by
      refine (integrable_const (T : ℝ)).mono' ?_ (.of_forall fun ω ↦ ?_)
      · exact ((isStronglyPredictable_integral_Ioc hind_pred).stronglyAdapted T).mono
          (ℱ.le T) |>.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg
          (integral_nonneg fun s ↦ by dsimp only [ind1]; split_ifs <;> norm_num)]
        have hfin : nnvolume (Ioc 0 T) ≠ ⊤ := by rw [nnvolume_Ioc]; simp
        calc (∫ s in Ioc 0 T, ind1 s ω ∂nnvolume)
            ≤ ∫ _ in Ioc 0 T, (1 : ℝ) ∂nnvolume := setIntegral_mono_on
              (integrableOn_ite_le_const 1 T ω) (integrableOn_const (hs := hfin))
              measurableSet_Ioc fun s _ ↦ by dsimp only [ind1]; split_ifs <;> norm_num
          _ = (T : ℝ) := by simp [Measure.real, nnvolume_Ioc]
    have ha_eq : (fun ω ↦ ∫ s in Ioc 0 T,
        |if (s : WithTop ℝ≥0) ≤ canExit z ω then (-2 : ℝ) else 0| ∂nnvolume) =
        fun ω ↦ 2 * ∫ s in Ioc 0 T, ind1 s ω ∂nnvolume := by
      ext ω; rw [← integral_const_mul]; congr 1 with s; dsimp only [ind1]; split_ifs <;> norm_num
    have ha_int : Integrable (fun ω ↦ ∫ s in Ioc 0 T,
        |if (s : WithTop ℝ≥0) ≤ canExit z ω then (-2 : ℝ) else 0| ∂nnvolume) P := by
      rw [ha_eq]; exact hind_int.const_mul 2
    have hexp := hV_stop.expectation_eq_of_bdd T hV_bdd ha_int
    have h0_nn : 0 ≤ ∫ ω, stoppedProcess V (canExit z) T ω ∂P :=
      integral_nonneg fun ω ↦ (hV_stop_bounds T ω).1
    have hinit_le : (∫ ω, (1 - z 0 ^ 2 - z 1 ^ 2) ∂P) ≤ 1 := by
      simp only [integral_const, probReal_univ, one_smul]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hdr_eq : (∫ ω, (∫ s in Ioc 0 T,
        (if (s : WithTop ℝ≥0) ≤ canExit z ω then (-2 : ℝ) else 0) ∂nnvolume) ∂P) =
        -2 * ∫ ω, (∫ s in Ioc 0 T, ind1 s ω ∂nnvolume) ∂P := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      change (∫ s in Ioc 0 T, (if (s : WithTop ℝ≥0) ≤ canExit z ω then (-2 : ℝ) else 0)
        ∂nnvolume) = -2 * ∫ s in Ioc 0 T, ind1 s ω ∂nnvolume
      rw [← integral_const_mul]; congr 1 with s; dsimp only [ind1]; split_ifs <;> ring
    rw [hdr_eq] at hexp
    have hbd1 : ∫ ω, (∫ s in Ioc 0 T, ind1 s ω ∂nnvolume) ∂P ≤ 1 := by linarith
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ofReal_integral_eq_lintegral_ofReal hind_int
      (.of_forall fun ω ↦ integral_nonneg fun s ↦ by dsimp only [ind1]; split_ifs <;> norm_num)]
      at hbd1
    have hl_eq : (∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal
        (if (s : WithTop ℝ≥0) ≤ canExit z ω then wienerStratIterated 1 [] s ω ^ 2 else 0)
        ∂nnvolume ∂P) = ∫⁻ ω, ENNReal.ofReal (∫ s in Ioc 0 T, ind1 s ω ∂nnvolume) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_ite_le_const 1 T ω)
        (.of_forall fun s ↦ by dsimp only [ind1]; split_ifs <;> norm_num)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        simp only [wienerStratIterated_nil, one_pow]
    rwa [hl_eq]
  | cons i rest =>
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := ih 0 (by simp at hm; omega) [] le_rfl
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := ih rest.length (by simp at hm; omega) rest le_rfl
    obtain ⟨C₂, hC₂_nn, hC₂⟩ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ T : ℝ≥0,
        ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (if (s : WithTop ℝ≥0) ≤ canExit z ω then
            (wienerStratDrift 1 (i :: rest) s ω) ^ 2 else 0) ∂nnvolume ∂P ≤ ENNReal.ofReal C₂ := by
      cases rest with
      | nil =>
        refine ⟨0, le_rfl, fun T ↦ le_of_eq ?_⟩
        simp only [wienerStratDrift_singleton, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, ite_self, ENNReal.ofReal_zero, lintegral_zero]
      | cons j rest₂ =>
        obtain ⟨Cr, hCr_nn, hCr⟩ := ih rest₂.length (by simp at hm; omega) rest₂ le_rfl
        refine ⟨Cr, hCr_nn, fun T ↦ (lintegral_mono fun ω ↦ setLIntegral_mono' measurableSet_Ioc
          fun s _ ↦ ENNReal.ofReal_le_ofReal ?_).trans (hCr T)⟩
        split_ifs
        · rw [wienerStratDrift_cons_cons]
          have hc_le : |(1 / 2 : ℝ) * ∑ k : Fin 2,
              (1 : Matrix (Fin 2) (Fin 2) ℝ) i k * (1 : Matrix (Fin 2) (Fin 2) ℝ) j k| ≤ 1 := by
            fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> norm_num
          have hc_sq : ((1 / 2 : ℝ) * ∑ k : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i k *
              (1 : Matrix (Fin 2) (Fin 2) ℝ) j k) ^ 2 ≤ 1 := by
            have := abs_le.mp hc_le; nlinarith
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hc_sq
        · rfl
    let C_tot : ℝ := 10 * C₁ + 4 * C₂; have hC_tot_nn : 0 ≤ C_tot := by positivity
    refine ⟨C_tot, hC_tot_nn, fun T ↦ ?_⟩
    have hK_bound : ∀ K : ℝ, 0 < K →
        ∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (if (s : WithTop ℝ≥0) ≤ canExit z ω then
            truncQuad K (wienerStratIterated 1 (i :: rest) s ω) else 0)
          ∂nnvolume ∂P ≤ ENNReal.ofReal C_tot := by
      intro K hK; obtain ⟨hGK_cd, hGK_0, hGK_val, hGK_der⟩ := truncQuad_props hK
      let X := wienerStratIterated 1 (i :: rest)
      have hX_ito := isMultiLocalItoProcess_wienerStratIterated 1 (i :: rest)
      have hU_ito := hX_ito.comp_contDiff hGK_cd
      have hUV_ito := (isMultiLocalItoProcess_mul hU_ito hV_ito).stoppedProcess hτ
      have hUV_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T,
          |stoppedProcess (fun t ω' ↦ truncQuad K (X t ω') * V t ω') (canExit z) s ω| ≤ K := by
        refine .of_forall fun ω s _ ↦ ?_
        have hst : stoppedProcess (fun t ω' ↦ truncQuad K (X t ω') * V t ω') (canExit z) s ω =
            truncQuad K (stoppedProcess X (canExit z) s ω) *
              stoppedProcess V (canExit z) s ω := by
          by_cases hle : (s : WithTop ℝ≥0) ≤ canExit z ω
          · simp [stoppedProcess_eq_of_le hle]
          · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        rw [hst, abs_mul, abs_of_nonneg (hGK_val _).1, abs_of_nonneg (hV_stop_bounds s ω).1]
        exact mul_le_of_le_one_right hK.le (hV_stop_bounds s ω).2 |>.trans'
          (mul_le_mul_of_nonneg_right (hGK_val _).2.1 (hV_stop_bounds s ω).1)
      let g₀ (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
        if (s : WithTop ℝ≥0) ≤ canExit z ω then (wienerStratIterated 1 [] s ω) ^ 2 else 0
      let g₁ (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
        if (s : WithTop ℝ≥0) ≤ canExit z ω then (wienerStratIterated 1 rest s ω) ^ 2 else 0
      let g₂ (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
        if (s : WithTop ℝ≥0) ≤ canExit z ω then (wienerStratDrift 1 (i :: rest) s ω) ^ 2 else 0
      have mk_g_int : ∀ {q : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ} {Cq : ℝ},
          IsStronglyPredictable ℱ q →
          (∀ T' : ℝ≥0, ∫⁻ ω, ∫⁻ s in Ioc 0 T', ENNReal.ofReal
            (if (s : WithTop ℝ≥0) ≤ canExit z ω then q s ω ^ 2 else 0) ∂nnvolume ∂P ≤
            ENNReal.ofReal Cq) →
          Integrable (fun ω ↦ ∫ s : ℝ≥0 in Ioc 0 T,
            (if (s : WithTop ℝ≥0) ≤ canExit z ω then q s ω ^ 2 else 0) ∂nnvolume) P ∧
          (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ canExit z ω then
            q s ω ^ 2 else 0) (Ioc 0 T) nnvolume) ∧
          ∫ ω, (∫ s : ℝ≥0 in Ioc 0 T, (if (s : WithTop ℝ≥0) ≤ canExit z ω then q s ω ^ 2 else 0)
            ∂nnvolume) ∂P ≤ max 0 Cq := fun hq hCq ↦
        integrable_setIntegral_of_lintegral_le ((isStronglyPredictable_sq_process hq).ite_le hτ)
          (fun s ω ↦ by split_ifs <;> positivity) hCq T
      obtain ⟨hg₀_int, hg₀_on, _⟩ := mk_g_int
        (isMultiLocalItoProcess_wienerStratIterated 1 []).isStronglyPredictable_X hC₀
      obtain ⟨hg₁_int, hg₁_on, hg₁_le⟩ := mk_g_int
        (isMultiLocalItoProcess_wienerStratIterated 1 rest).isStronglyPredictable_X hC₁
      obtain ⟨hg₂_int, hg₂_on, hg₂_le⟩ := mk_g_int hX_ito.isStronglyPredictable_drift hC₂
      let aUV (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
        if (s : WithTop ℝ≥0) ≤ canExit z ω then
          truncQuad K (X s ω) * (-2) +
            V s ω * (deriv (truncQuad K) (X s ω) * wienerStratDrift 1 (i :: rest) s ω +
              (1 / 2 : ℝ) * deriv (deriv (truncQuad K)) (X s ω) *
                ∑ k : Fin 2, (wienerStratDiff 1 (i :: rest) k s ω) ^ 2) +
            ∑ k : Fin 2, (deriv (truncQuad K) (X s ω) * wienerStratDiff 1 (i :: rest) k s ω) *
              (-2 * canDisp z s ω k)
        else 0
      have hdiff_sq : ∀ (s : ℝ≥0) ω, (∑ k : Fin 2, (wienerStratDiff 1 (i :: rest) k s ω) ^ 2) =
          (wienerStratIterated 1 rest s ω) ^ 2 := fun s ω ↦ by
        fin_cases i <;> simp [Matrix.one_apply]
      have hdiff_cross : ∀ (s : ℝ≥0) ω,
          (∑ k : Fin 2, (deriv (truncQuad K) (X s ω) * wienerStratDiff 1 (i :: rest) k s ω) *
            (-2 * canDisp z s ω k)) =
          -2 * canDisp z s ω i * deriv (truncQuad K) (X s ω) *
            wienerStratIterated 1 rest s ω := fun s ω ↦ by
        fin_cases i <;> simp [Matrix.one_apply] <;> ring
      have haUV_abs : ∀ (s : ℝ≥0) ω, |aUV s ω| ≤
          (2 * K + 2 * (K + 1) ^ 2) * g₀ s ω + 2 * g₁ s ω + g₂ s ω := fun s ω ↦ by
        by_cases hle : (s : WithTop ℝ≥0) ≤ canExit z ω
        · simp only [aUV, g₀, g₁, g₂, hle, ↓reduceIte, wienerStratIterated_nil, one_pow,
            mul_one, hdiff_sq, hdiff_cross]
          have hVs := hV_le s ω hle
          have hBi := coord_abs_le_one_of_mem_closedUnitDisc
            (canDisp_mem_closedUnitDisc_of_le hz hle) i
          have hGK := hGK_val (X s ω)
          have hdGK := hGK_der (X s ω)
          have h1 : |truncQuad K (X s ω) * (-2)| ≤ 2 * K := by
            rw [abs_mul, abs_of_nonneg hGK.1]; norm_num; linarith [hGK.2.1]
          have h2 : |V s ω * (deriv (truncQuad K) (X s ω) * wienerStratDrift 1 (i :: rest) s ω +
              (1 / 2 : ℝ) * deriv (deriv (truncQuad K)) (X s ω) *
                (wienerStratIterated 1 rest s ω) ^ 2)| ≤
              (K + 1) ^ 2 + (wienerStratDrift 1 (i :: rest) s ω) ^ 2 / 2 +
                (wienerStratIterated 1 rest s ω) ^ 2 := by
            have habsV : |V s ω| ≤ 1 := abs_le.mpr ⟨by linarith [hVs.1], hVs.2⟩
            rw [abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) habsV).trans ((abs_add_le _ _).trans ?_)
            have hp1 : |deriv (truncQuad K) (X s ω) * wienerStratDrift 1 (i :: rest) s ω| ≤
                (K + 1) ^ 2 + (wienerStratDrift 1 (i :: rest) s ω) ^ 2 / 2 := by
              rw [abs_mul]
              have := mul_le_mul_of_nonneg_right hdGK.2.1
                (abs_nonneg (wienerStratDrift 1 (i :: rest) s ω))
              nlinarith [sq_abs (wienerStratDrift 1 (i :: rest) s ω),
                sq_nonneg ((K + 1) - |wienerStratDrift 1 (i :: rest) s ω|)]
            have hp2 : |(1 / 2 : ℝ) * deriv (deriv (truncQuad K)) (X s ω) *
                (wienerStratIterated 1 rest s ω) ^ 2| ≤ (wienerStratIterated 1 rest s ω) ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (wienerStratIterated 1 rest s ω))]
              have : |(1 / 2 : ℝ)| * |deriv (deriv (truncQuad K)) (X s ω)| ≤ 1 := by
                norm_num; linarith [hdGK.2.2]
              exact mul_le_of_le_one_left (sq_nonneg _) this
            linarith
          have h3 : |-2 * canDisp z s ω i * deriv (truncQuad K) (X s ω) *
              wienerStratIterated 1 rest s ω| ≤
              (K + 1) ^ 2 + (wienerStratIterated 1 rest s ω) ^ 2 := by
            have habs1 : |-2 * canDisp z s ω i * deriv (truncQuad K) (X s ω) *
                wienerStratIterated 1 rest s ω| = 2 * |canDisp z s ω i| *
                |deriv (truncQuad K) (X s ω)| * |wienerStratIterated 1 rest s ω| := by
              rw [abs_mul, abs_mul, abs_mul]; norm_num
            rw [habs1]
            have hle2 : |canDisp z s ω i| * |deriv (truncQuad K) (X s ω)| ≤ K + 1 :=
              (mul_le_of_le_one_left (abs_nonneg _) hBi).trans hdGK.2.1
            have hle_prod : 2 * |canDisp z s ω i| * |deriv (truncQuad K) (X s ω)| *
                |wienerStratIterated 1 rest s ω| ≤
                2 * (K + 1) * |wienerStratIterated 1 rest s ω| := by
              nlinarith [abs_nonneg (wienerStratIterated 1 rest s ω)]
            nlinarith [sq_abs (wienerStratIterated 1 rest s ω),
              sq_nonneg ((K + 1) - |wienerStratIterated 1 rest s ω|)]
          have htri := abs_add_three (truncQuad K (X s ω) * (-2)) (V s ω * (deriv (truncQuad K)
            (X s ω) * wienerStratDrift 1 (i :: rest) s ω + (1 / 2 : ℝ) * deriv (deriv (truncQuad K))
            (X s ω) * (wienerStratIterated 1 rest s ω) ^ 2)) (-2 * canDisp z s ω i *
            deriv (truncQuad K) (X s ω) * wienerStratIterated 1 rest s ω)
          linarith [sq_nonneg (wienerStratDrift 1 (i :: rest) s ω)]
        · simp only [aUV, g₀, g₁, g₂, hle, ↓reduceIte, abs_zero, mul_zero, add_zero, le_rfl]
      have haUV_upper : ∀ (s : ℝ≥0) ω,
          (if (s : WithTop ℝ≥0) ≤ canExit z ω then truncQuad K (X s ω) else 0) ≤
            -2 * aUV s ω + 10 * g₁ s ω + 4 * g₂ s ω := fun s ω ↦ by
        by_cases hle : (s : WithTop ℝ≥0) ≤ canExit z ω
        · simp only [aUV, g₁, g₂, hle, ↓reduceIte, hdiff_sq, hdiff_cross]
          have hVs := hV_le s ω hle
          have hBi := coord_abs_le_one_of_mem_closedUnitDisc
            (canDisp_mem_closedUnitDisc_of_le hz hle) i
          have hdGK := hGK_der (X s ω)
          have hbA : V s ω * (deriv (truncQuad K) (X s ω) * wienerStratDrift 1 (i :: rest) s ω) ≤
              (1 / 2 : ℝ) * truncQuad K (X s ω) +
                2 * (wienerStratDrift 1 (i :: rest) s ω) ^ 2 := by
            have hprod_le : V s ω * (deriv (truncQuad K) (X s ω) *
                wienerStratDrift 1 (i :: rest) s ω) ≤
                |deriv (truncQuad K) (X s ω)| * |wienerStratDrift 1 (i :: rest) s ω| := by
              calc V s ω * (deriv (truncQuad K) (X s ω) * wienerStratDrift 1 (i :: rest) s ω)
                  ≤ |V s ω * (deriv (truncQuad K) (X s ω) * wienerStratDrift 1 (i :: rest) s ω)| :=
                    le_abs_self _
                _ = |V s ω| * (|deriv (truncQuad K) (X s ω)| *
                      |wienerStratDrift 1 (i :: rest) s ω|) := by rw [abs_mul, abs_mul]
                _ ≤ |deriv (truncQuad K) (X s ω)| * |wienerStratDrift 1 (i :: rest) s ω| :=
                    mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨by linarith [hVs.1], hVs.2⟩)
            nlinarith [hdGK.1, sq_abs (deriv (truncQuad K) (X s ω)),
              sq_abs (wienerStratDrift 1 (i :: rest) s ω),
              sq_nonneg (|deriv (truncQuad K) (X s ω)| - 4 * |wienerStratDrift 1 (i :: rest) s ω|)]
          have hbB : V s ω * ((1 / 2 : ℝ) * deriv (deriv (truncQuad K)) (X s ω) *
              (wienerStratIterated 1 rest s ω) ^ 2) ≤ (wienerStratIterated 1 rest s ω) ^ 2 := by
            have hd2_le : (1 / 2 : ℝ) * deriv (deriv (truncQuad K)) (X s ω) ≤ 1 := by
              linarith [(abs_le.mp hdGK.2.2).2]
            have h1 : (1 / 2 : ℝ) * deriv (deriv (truncQuad K)) (X s ω) *
                (wienerStratIterated 1 rest s ω) ^ 2 ≤ (wienerStratIterated 1 rest s ω) ^ 2 :=
              mul_le_of_le_one_left (sq_nonneg _) hd2_le
            exact (mul_le_mul_of_nonneg_left h1 hVs.1).trans
              (mul_le_of_le_one_left (sq_nonneg _) hVs.2)
          have hbC : -2 * canDisp z s ω i * deriv (truncQuad K) (X s ω) *
              wienerStratIterated 1 rest s ω ≤
              truncQuad K (X s ω) + 4 * (wienerStratIterated 1 rest s ω) ^ 2 := by
            have hprod_le : -2 * canDisp z s ω i * deriv (truncQuad K) (X s ω) *
                wienerStratIterated 1 rest s ω ≤
                2 * |deriv (truncQuad K) (X s ω)| * |wienerStratIterated 1 rest s ω| := by
              calc -2 * canDisp z s ω i * deriv (truncQuad K) (X s ω) *
                    wienerStratIterated 1 rest s ω
                  ≤ |-2 * canDisp z s ω i * deriv (truncQuad K) (X s ω) *
                      wienerStratIterated 1 rest s ω| := le_abs_self _
                _ = 2 * |canDisp z s ω i| * (|deriv (truncQuad K) (X s ω)| *
                      |wienerStratIterated 1 rest s ω|) := by
                    rw [abs_mul, abs_mul, abs_mul]; norm_num; ring
                _ ≤ 2 * 1 * (|deriv (truncQuad K) (X s ω)| *
                      |wienerStratIterated 1 rest s ω|) := by gcongr
                _ = 2 * |deriv (truncQuad K) (X s ω)| * |wienerStratIterated 1 rest s ω| := by ring
            nlinarith [hdGK.1, sq_abs (deriv (truncQuad K) (X s ω)),
              sq_abs (wienerStratIterated 1 rest s ω),
              sq_nonneg (|deriv (truncQuad K) (X s ω)| - 4 * |wienerStratIterated 1 rest s ω|)]
          linarith
        · simp only [aUV, g₁, g₂, hle, ↓reduceIte, mul_zero, add_zero, le_rfl]
      have haUV_abs_int : Integrable (fun ω ↦ ∫ s in Ioc 0 T, |aUV s ω| ∂nnvolume) P := by
        let domFn (ω : MultiWienerSpace (Fin 2)) : ℝ :=
          (2 * K + 2 * (K + 1) ^ 2) * (∫ s in Ioc 0 T, g₀ s ω ∂nnvolume) +
            2 * (∫ s in Ioc 0 T, g₁ s ω ∂nnvolume) + ∫ s in Ioc 0 T, g₂ s ω ∂nnvolume
        have hdom_int : Integrable domFn P :=
          ((hg₀_int.const_mul _).add (hg₁_int.const_mul 2)).add hg₂_int
        refine hdom_int.mono' (((isStronglyPredictable_integral_Ioc
            (isStronglyPredictable_abs_process hUV_ito.isStronglyPredictable_drift)
              ).stronglyAdapted T).mono (ℱ.le T) |>.aestronglyMeasurable) ?_
        filter_upwards [hUV_ito.ae_integrableOn_drift, hg₀_on, hg₁_on, hg₂_on]
          with ω hiUV hi0 hi1 hi2
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        have hi01_on : IntegrableOn (fun s ↦ (2 * K + 2 * (K + 1) ^ 2) * g₀ s ω + 2 * g₁ s ω)
            (Ioc 0 T) nnvolume := (hi0.const_mul (2 * K + 2 * (K + 1) ^ 2)).add (hi1.const_mul 2)
        have hdom_on : IntegrableOn (fun s ↦ ((2 * K + 2 * (K + 1) ^ 2) * g₀ s ω + 2 * g₁ s ω) +
            g₂ s ω) (Ioc 0 T) nnvolume := hi01_on.add hi2
        calc (∫ s in Ioc 0 T, |aUV s ω| ∂nnvolume)
            ≤ ∫ s in Ioc 0 T, (((2 * K + 2 * (K + 1) ^ 2) * g₀ s ω + 2 * g₁ s ω) + g₂ s ω)
              ∂nnvolume := setIntegral_mono_on (hiUV T).norm hdom_on measurableSet_Ioc
                fun s _ ↦ haUV_abs s ω
          _ = domFn ω := by
              rw [integral_add hi01_on hi2, integral_add (hi0.const_mul _) (hi1.const_mul 2),
                integral_const_mul, integral_const_mul]
      have haUV_int : Integrable (fun ω ↦ ∫ s in Ioc 0 T, aUV s ω ∂nnvolume) P :=
        haUV_abs_int.mono' (((isStronglyPredictable_integral_Ioc
          hUV_ito.isStronglyPredictable_drift).stronglyAdapted T).mono
            (ℱ.le T) |>.aestronglyMeasurable) (.of_forall fun ω ↦ norm_integral_le_integral_norm _)
      have hexp := hUV_ito.expectation_eq_of_bdd T hUV_bdd haUV_abs_int
      have hinit_zero : (∫ ω, truncQuad K (if i :: rest = [] then 1 else 0) *
          (1 - z 0 ^ 2 - z 1 ^ 2) ∂P) = 0 := by simp [hGK_0]
      have hUV_nn : 0 ≤ ∫ ω,
          stoppedProcess (fun t ω' ↦ truncQuad K (X t ω') * V t ω') (canExit z) T ω ∂P := by
        refine integral_nonneg fun ω ↦ ?_
        have hst : stoppedProcess (fun t ω' ↦ truncQuad K (X t ω') * V t ω') (canExit z) T ω =
            truncQuad K (stoppedProcess X (canExit z) T ω) *
              stoppedProcess V (canExit z) T ω := by
          by_cases hle : (T : WithTop ℝ≥0) ≤ canExit z ω
          · simp [stoppedProcess_eq_of_le hle]
          · simp [stoppedProcess_eq_of_ge (lt_of_not_ge hle).le]
        rw [hst]; exact mul_nonneg (hGK_val _).1 (hV_stop_bounds T ω).1
      have hdr_nonneg : 0 ≤ ∫ ω, (∫ s in Ioc 0 T, aUV s ω ∂nnvolume) ∂P := by
        change 0 ≤ ∫ ω, (∫ s in Ioc 0 T, aUV s ω ∂nnvolume) ∂(multiWienerMeasure (Fin 2))
        linarith [hexp, hinit_zero, hUV_nn]
      let gGK (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
        if (s : WithTop ℝ≥0) ≤ canExit z ω then truncQuad K (X s ω) else 0
      obtain ⟨hgGK_int, hgGK_on, _⟩ := integrable_setIntegral_of_lintegral_le
        (hU_ito.isStronglyPredictable_X.ite_le hτ)
        (fun s ω ↦ by split_ifs; exacts [(hGK_val _).1, le_rfl])
        (C := K * C₀) (fun S ↦ by
          have hmono : ∀ (s : ℝ≥0) ω, ENNReal.ofReal (gGK s ω) ≤
              ENNReal.ofReal K * ENNReal.ofReal (g₀ s ω) := fun s ω ↦ by
            rw [← ENNReal.ofReal_mul hK.le]; refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [gGK, g₀]; split_ifs
            · rw [wienerStratIterated_nil, one_pow, mul_one]; exact (hGK_val _).2.1
            · rw [mul_zero]
          calc (∫⁻ ω, ∫⁻ s in Ioc 0 S, ENNReal.ofReal (gGK s ω) ∂nnvolume ∂P)
              ≤ ∫⁻ ω, ∫⁻ s in Ioc 0 S, ENNReal.ofReal K * ENNReal.ofReal (g₀ s ω) ∂nnvolume ∂P :=
                lintegral_mono fun ω ↦ setLIntegral_mono' measurableSet_Ioc fun s _ ↦ hmono s ω
            _ = ENNReal.ofReal K * ∫⁻ ω, ∫⁻ s in Ioc 0 S, ENNReal.ofReal (g₀ s ω) ∂nnvolume ∂P := by
                simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            _ ≤ ENNReal.ofReal K * ENNReal.ofReal C₀ := by gcongr; exact hC₀ S
            _ = ENNReal.ofReal (K * C₀) := (ENNReal.ofReal_mul hK.le).symm) T
      have hpt_int : ∫ ω, (∫ s in Ioc 0 T, gGK s ω ∂nnvolume) ∂P ≤ C_tot := by
        have hmono_ae : (fun ω ↦ ∫ s in Ioc 0 T, gGK s ω ∂nnvolume) ≤ᵐ[P]
            fun ω ↦ -2 * (∫ s in Ioc 0 T, aUV s ω ∂nnvolume) +
              10 * (∫ s in Ioc 0 T, g₁ s ω ∂nnvolume) + 4 * (∫ s in Ioc 0 T, g₂ s ω ∂nnvolume) := by
          filter_upwards [hgGK_on, hUV_ito.ae_integrableOn_drift, hg₁_on, hg₂_on]
            with ω hiG hiA hi1 hi2
          have hi12_on : IntegrableOn (fun s ↦ -2 * aUV s ω + 10 * g₁ s ω) (Ioc 0 T) nnvolume :=
            ((hiA T).const_mul (-2)).add (hi1.const_mul 10)
          have hrhs_on : IntegrableOn (fun s ↦ (-2 * aUV s ω + 10 * g₁ s ω) + 4 * g₂ s ω)
              (Ioc 0 T) nnvolume := hi12_on.add (hi2.const_mul 4)
          calc (∫ s in Ioc 0 T, gGK s ω ∂nnvolume)
              ≤ ∫ s in Ioc 0 T, ((-2 * aUV s ω + 10 * g₁ s ω) + 4 * g₂ s ω) ∂nnvolume :=
                setIntegral_mono_on hiG hrhs_on measurableSet_Ioc fun s _ ↦ haUV_upper s ω
            _ = -2 * (∫ s in Ioc 0 T, aUV s ω ∂nnvolume) +
                  10 * (∫ s in Ioc 0 T, g₁ s ω ∂nnvolume) +
                  4 * (∫ s in Ioc 0 T, g₂ s ω ∂nnvolume) := by
                rw [integral_add hi12_on (hi2.const_mul 4),
                  integral_add ((hiA T).const_mul (-2)) (hi1.const_mul 10),
                  integral_const_mul, integral_const_mul, integral_const_mul]
        have h12_int : Integrable (fun ω ↦ -2 * (∫ s in Ioc 0 T, aUV s ω ∂nnvolume) +
            10 * (∫ s in Ioc 0 T, g₁ s ω ∂nnvolume)) P :=
          (haUV_int.const_mul (-2)).add (hg₁_int.const_mul 10)
        have h123_int : Integrable (fun ω ↦ (-2 * (∫ s in Ioc 0 T, aUV s ω ∂nnvolume) +
            10 * (∫ s in Ioc 0 T, g₁ s ω ∂nnvolume)) + 4 * (∫ s in Ioc 0 T, g₂ s ω ∂nnvolume)) P :=
          h12_int.add (hg₂_int.const_mul 4)
        have hint_le := integral_mono_ae hgGK_int h123_int hmono_ae
        rw [integral_add h12_int (hg₂_int.const_mul 4), integral_add (haUV_int.const_mul (-2))
          (hg₁_int.const_mul 10), integral_const_mul, integral_const_mul, integral_const_mul]
          at hint_le
        change _ ≤ max 0 C₁ at hg₁_le; change _ ≤ max 0 C₂ at hg₂_le
        rw [max_eq_right hC₁_nn] at hg₁_le; rw [max_eq_right hC₂_nn] at hg₂_le
        dsimp only [C_tot]; linarith
      rw [← ENNReal.ofReal_le_ofReal_iff hC_tot_nn, ofReal_integral_eq_lintegral_ofReal hgGK_int
        (.of_forall fun ω ↦ integral_nonneg fun s ↦ by
          dsimp only [gGK]; split_ifs; exacts [(hGK_val _).1, le_rfl])] at hpt_int
      have hl_eq : (∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal (gGK s ω) ∂nnvolume ∂P) =
          ∫⁻ ω, ENNReal.ofReal (∫ s in Ioc 0 T, gGK s ω ∂nnvolume) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hgGK_on] with ω hiG
        exact (ofReal_integral_eq_lintegral_ofReal hiG
          (.of_forall fun s ↦ by dsimp only [gGK]; split_ifs; exacts [(hGK_val _).1, le_rfl])).symm
      rwa [hl_eq]
    let fk (k : ℕ) (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ≥0∞ :=
      ENNReal.ofReal (if (s : WithTop ℝ≥0) ≤ canExit z ω then
        truncQuad ((k : ℝ) + 1) (wienerStratIterated 1 (i :: rest) s ω) else 0)
    have hfk_meas : ∀ k : ℕ, Measurable (Function.uncurry (fk k)) := fun k ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      obtain ⟨hcd, _, _, _⟩ := truncQuad_props hk_pos
      have hp := ((isMultiLocalItoProcess_wienerStratIterated 1 (i :: rest)).comp_contDiff
        hcd).isStronglyPredictable_X.ite_le hτ
      exact ENNReal.measurable_ofReal.comp (hp.mono ℱ.predictable_le_prod).measurable
    have hfk_lim : ∀ (s : ℝ≥0) ω, ENNReal.ofReal (if (s : WithTop ℝ≥0) ≤ canExit z ω then
        (wienerStratIterated 1 (i :: rest) s ω) ^ 2 else 0) ≤
        Filter.liminf (fun k : ℕ ↦ fk k s ω) atTop := fun s ω ↦ by
      refine le_of_eq (Tendsto.liminf_eq ?_).symm
      by_cases hle : (s : WithTop ℝ≥0) ≤ canExit z ω
      · simp only [fk, hle, ↓reduceIte]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_truncQuad_nat (wienerStratIterated 1 (i :: rest) s ω))
      · simp only [fk, hle, ↓reduceIte]; exact tendsto_const_nhds
    calc (∫⁻ ω, ∫⁻ s in Ioc 0 T, ENNReal.ofReal
            (if (s : WithTop ℝ≥0) ≤ canExit z ω then
              (wienerStratIterated 1 (i :: rest) s ω) ^ 2 else 0) ∂nnvolume ∂P)
        ≤ ∫⁻ ω, ∫⁻ s in Ioc 0 T, Filter.liminf (fun k : ℕ ↦ fk k s ω) atTop ∂nnvolume ∂P :=
          lintegral_mono fun ω ↦ setLIntegral_mono' measurableSet_Ioc fun s _ ↦ hfk_lim s ω
      _ ≤ ∫⁻ ω, Filter.liminf (fun k : ℕ ↦ ∫⁻ s in Ioc 0 T, fk k s ω ∂nnvolume) atTop ∂P :=
          lintegral_mono fun ω ↦ lintegral_liminf_le fun k ↦
            (hfk_meas k).comp (measurable_id.prodMk measurable_const)
      _ ≤ Filter.liminf (fun k : ℕ ↦ ∫⁻ ω, ∫⁻ s in Ioc 0 T, fk k s ω ∂nnvolume ∂P) atTop :=
          lintegral_liminf_le fun k ↦ Measurable.lintegral_prod_left (hfk_meas k)
      _ ≤ ENNReal.ofReal C_tot := liminf_le_of_frequently_le'
            (Eventually.frequently (.of_forall fun k ↦ hK_bound ((k : ℝ) + 1) (by positivity)))

end Papers.arxiv_2311_03279
