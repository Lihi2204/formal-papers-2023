module

public import PaperLib.Statistics.Nonparametric.BracketedMLE
public import Papers.arxiv_2305_14816.Defs
public import Papers.arxiv_2305_14816.KnownTransition

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# System-Dynamics MLE for Unknown-Transition Preference-Based RL

Formalizes `IsTransitionConsistent`, `stepL1SqErr`, dataset pushforwards for initial-state and
transition MLEs, disproof of the literal `lem:system` log offset (`lem_system_init_literal_false`),
and repaired `lem:system` bounds (`lem_system_of_zeta_ge`, `lem_system_repaired`,
`lem_system_of_le_half`) for `arXiv:2305.14816v2` (*Provable Offline Preference-Based Reinforcement
Learning*, `CC0-1.0`). All theorems use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_14816.IsTransitionConsistent`: trajectory consistency with `PStar`.
- `Papers.arxiv_2305_14816.fhTrajPMF_isTransitionConsistent`: every MDP trajectory law is
  transition-consistent.
- `Papers.arxiv_2305_14816.stepL1SqErr`: stagewise `μ₀ + μ₁`-weighted squared `ℓ₁` transition
  error.
- `Papers.arxiv_2305_14816.trajDatasetMeasure_map_init`, `trajDatasetMeasure_map_step`:
  pushforwards of `trajDatasetMeasure` onto initial states and stagewise transitions.
- `Papers.arxiv_2305_14816.lem_system_init_literal_false`: Case 1 disproof of literal `lem:system`
  log offset at `H = 1, N = 1, δ = 1`.
- `Papers.arxiv_2305_14816.lem_system_of_zeta_ge`, `lem_system_repaired`, `lem_system_of_le_half`:
  repaired `lem:system` confidence-set membership and squared `ℓ₁` bounds.

## Source correspondence

Corresponds to `unknown.tex` and
`proof_unknown.tex` (`\label{lem:system}`, lines 6–16) of
`arXiv:2305.14816v2`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2305_14816

universe u v

/-! ### 1. Transition Consistency and Weighted Step Error -/

/-- A trajectory distribution `μ : PMF (Traj S A H)` is transition-consistent with `PStar` if
its initial state marginal is `PStar.init` (when `0 < H`) and each transition pair
`((s_k, a_k), s_{k+1})` is distributed as `(s_k, a_k) ~ μ_k` followed by
`s_{k+1} ~ PStar.step`. -/
def IsTransitionConsistent {S : Type u} {A : Type v} (H : ℕ) (PStar : FhTransition S A)
    (μ : PMF (Traj S A H)) : Prop :=
  (∀ hH : 0 < H, μ.map (fun τ ↦ (τ ⟨0, hH⟩).1) = PStar.init) ∧
  ∀ k : Fin (H - 1),
    μ.map (fun τ ↦ (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)) =
      (μ.map fun τ ↦ τ ⟨k.1, by omega⟩).bind fun sa ↦
        (PStar.step k.1 sa.1 sa.2).map fun s' ↦ (sa, s')

/-- Definitional unfolding of `IsTransitionConsistent`. -/
theorem isTransitionConsistent_def {S : Type u} {A : Type v} (H : ℕ) (PStar : FhTransition S A)
    (μ : PMF (Traj S A H)) :
    IsTransitionConsistent H PStar μ =
      ((∀ hH : 0 < H, μ.map (fun τ ↦ (τ ⟨0, hH⟩).1) = PStar.init) ∧
        ∀ k : Fin (H - 1),
          μ.map (fun τ ↦ (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)) =
            (μ.map fun τ ↦ τ ⟨k.1, by omega⟩).bind fun sa ↦
              (PStar.step k.1 sa.1 sa.2).map fun s' ↦ (sa, s')) := by rw [IsTransitionConsistent]

/-- Characterization of `IsTransitionConsistent`. -/
@[simp] theorem isTransitionConsistent_iff {S : Type u} {A : Type v} (H : ℕ)
    (PStar : FhTransition S A) (μ : PMF (Traj S A H)) :
    IsTransitionConsistent H PStar μ ↔
      (∀ hH : 0 < H, μ.map (fun τ ↦ (τ ⟨0, hH⟩).1) = PStar.init) ∧
      ∀ k : Fin (H - 1),
        μ.map (fun τ ↦ (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)) =
          (μ.map fun τ ↦ τ ⟨k.1, by omega⟩).bind fun sa ↦
            (PStar.step k.1 sa.1 sa.2).map fun s' ↦ (sa, s') := Iff.rfl

/-- Expected squared `ℓ₁` transition error between `Ph` and `PStar.step k.1` summed over
stage-`k` state-action marginals of `μ₀` and `μ₁`. -/
def stepL1SqErr {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A) (k : Fin (H - 1))
    (Ph : S → A → PMF S) : ℝ :=
  ∑ sa : S × A, (((μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal +
      ((μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal) *
    (∑ s' : S, |(Ph sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) ^ 2

/-- Definitional unfolding of `stepL1SqErr`. -/
lemma stepL1SqErr_def {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A) (k : Fin (H - 1))
    (Ph : S → A → PMF S) :
    stepL1SqErr μ₀ μ₁ PStar k Ph =
      ∑ sa : S × A, (((μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal +
          ((μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal) *
        (∑ s' : S, |(Ph sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) ^ 2 := by
  rw [stepL1SqErr]

/-- Characterization of `stepL1SqErr`. -/
@[simp] lemma stepL1SqErr_apply {S : Type u} {A : Type v} {H : ℕ} [Fintype S] [Fintype A]
    (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A) (k : Fin (H - 1))
    (Ph : S → A → PMF S) :
    stepL1SqErr μ₀ μ₁ PStar k Ph =
      ∑ sa : S × A, (((μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal +
          ((μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩) sa).toReal) *
        (∑ s' : S, |(Ph sa.1 sa.2 s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) ^ 2 := by
  rw [stepL1SqErr]

private lemma fhPrefixPMF_succ_map_of_snoc {S : Type u} {A : Type v} {α : Type*}
    (P : FhTransition S A) (π : FhHistoryPolicy S A) (n : ℕ)
    (f : FhHistory S A (n + 1) → α) (g : FhHistory S A n → α)
    (hfg : ∀ h a s', f (Fin.snoc h.1 (h.2, a), s') = g h) :
    (fhPrefixPMF P π (n + 1)).map f = (fhPrefixPMF P π n).map g := by
  rw [fhPrefixPMF_succ, PMF.map_bind]
  refine congrArg (PMF.bind (fhPrefixPMF P π n)) (funext fun h ↦ ?_)
  rw [PMF.map_bind]
  have h1 : ∀ a : A, ((P.step n h.2 a).map fun s' ↦ (Fin.snoc h.1 (h.2, a), s')).map f =
      PMF.pure (g h) := fun a ↦ by
    rw [PMF.map_comp, show f ∘ (fun s' ↦ (Fin.snoc h.1 (h.2, a), s')) = Function.const S (g h)
      from funext fun s' ↦ hfg h a s', PMF.map_const]
  simp_rw [h1, PMF.bind_const]; rfl

private lemma fhPrefixPMF_map_stepPair {S : Type u} {A : Type v} (P : FhTransition S A)
    (π : FhHistoryPolicy S A) (k m : ℕ) (hm : k + 2 ≤ m) : (fhPrefixPMF P π m).map
      (fun h : FhHistory S A m ↦ (h.1 ⟨k, by omega⟩, (h.1 ⟨k + 1, by omega⟩).1)) =
      (fhPrefixPMF P π (k + 1)).map (fun h : FhHistory S A (k + 1) ↦ (h.1 ⟨k, by omega⟩, h.2)) := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = k + 1
    · subst hn; exact fhPrefixPMF_succ_map_of_snoc P π (k + 1) _ _ fun h a _ ↦ by
        dsimp only; rw [show (⟨k, by omega⟩ : Fin (k + 2)) = Fin.castSucc ⟨k, by omega⟩ from rfl,
          show (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl,
          Fin.snoc_castSucc, Fin.snoc_last]
    · refine (fhPrefixPMF_succ_map_of_snoc P π n _ _ fun h a _ ↦ ?_).trans (ih (by omega))
      dsimp only; rw [show (⟨k, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨k, by omega⟩ from rfl,
        show (⟨k + 1, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨k + 1, by omega⟩ from rfl,
        Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Every MDP trajectory distribution `fhTrajPMF H PStar π` satisfies `IsTransitionConsistent`. -/
theorem fhTrajPMF_isTransitionConsistent {S : Type u} {A : Type v} (H : ℕ)
    (PStar : FhTransition S A) (π : FhHistoryPolicy S A) :
    IsTransitionConsistent H PStar (fhTrajPMF H PStar π) := by
  refine (isTransitionConsistent_iff H PStar _).mpr ⟨fun hH ↦
    (fhStateVisitationPMF_def H PStar π ⟨0, hH⟩).symm.trans (fhStateVisitationPMF_zero PStar π
      hH), fun k ↦ ?_⟩
  have hH2 : k.1 + 2 ≤ H := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, H = m + 1 := ⟨H - 1, by omega⟩
  have hfst : (fhPrefixPMF PStar π (m + 1)).map Prod.fst = fhTrajPMF (m + 1) PStar π := by
    rw [fhPrefixPMF_succ, fhTrajPMF_succ, PMF.map_bind]
    refine congrArg (PMF.bind (fhPrefixPMF PStar π m)) (funext fun h ↦ ?_)
    rw [PMF.map_bind]; exact congrArg (PMF.bind (π m h))
      (funext fun a ↦ by rw [PMF.map_comp]; exact PMF.map_const _ _)
  have hmap : (fhTrajPMF (m + 1) PStar π).map
      (fun τ ↦ (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)) =
      (fhPrefixPMF PStar π (m + 1)).map
        (fun h ↦ (h.1 ⟨k.1, by omega⟩, (h.1 ⟨k.1 + 1, by omega⟩).1)) := by
    rw [← hfst, PMF.map_comp]; rfl
  rw [hmap, fhPrefixPMF_map_stepPair PStar π k.1 (m + 1) hH2, fhPrefixPMF_succ, PMF.map_bind]
  have hlhs : ∀ h : FhHistory S A k.1, ((π k.1 h).bind fun a ↦ (PStar.step k.1 h.2 a).map fun s' ↦
      (Fin.snoc h.1 (h.2, a), s')).map (fun h' : FhHistory S A (k.1 + 1) ↦
        (h'.1 ⟨k.1, by omega⟩, h'.2)) =
      (π k.1 h).bind fun a ↦ (PStar.step k.1 h.2 a).map fun s' ↦ ((h.2, a), s') := fun h ↦ by
    rw [PMF.map_bind]; refine congrArg (PMF.bind (π k.1 h)) (funext fun a ↦ ?_)
    rw [PMF.map_comp]; refine congrArg (fun f ↦ (PStar.step k.1 h.2 a).map f) (funext fun _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [show (⟨k.1, by omega⟩ : Fin (k.1 + 1)) = Fin.last k.1 from rfl, Fin.snoc_last]
  simp_rw [hlhs]; conv_rhs =>
    rw [← fhVisitationPMF_def (m + 1) PStar π ⟨k.1, by omega⟩,
      fhVisitationPMF_eq_bind_prefix, PMF.bind_bind]
  exact congrArg (PMF.bind (fhPrefixPMF PStar π k.1)) (funext fun h ↦ by rw [PMF.bind_map]; rfl)

/-! ### 2. Dataset Pushforward Bridges for `trajDatasetMeasure` -/

private lemma trajSamplePMF_map_pair {S : Type u} {A : Type v} {H : ℕ} {X : Type*}
    (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (rStar : Traj S A H → ℝ) (g₀ g₁ : Traj S A H → X) :
    (trajSamplePMF μ₀ μ₁ Φ hΦ rStar).map (fun z ↦ (g₀ z.1.1, g₁ z.1.2)) =
      (μ₀.map g₀).bind fun x₀ ↦ (μ₁.map g₁).map fun x₁ ↦ (x₀, x₁) := by
  rw [trajSamplePMF_def, PMF.map_bind]
  have h1 : ∀ p : Traj S A H × Traj S A H, ((prefPMF Φ hΦ rStar p.1 p.2).map fun o ↦
      (p, o)).map (fun z ↦ (g₀ z.1.1, g₁ z.1.2)) = PMF.pure (g₀ p.1, g₁ p.2) := fun p ↦ by
    rw [PMF.map_comp]
    change PMF.map (Function.const Bool (g₀ p.1, g₁ p.2)) (prefPMF Φ hΦ rStar p.1 p.2) = _
    exact PMF.map_const _ _
  simp_rw [h1, PMF.bind_bind, PMF.bind_map]
  refine congrArg (PMF.bind μ₀) (funext fun τ₀ ↦ ?_)
  change μ₁.map (fun τ₁ ↦ (g₀ τ₀, g₁ τ₁)) = (μ₁.map g₁).map (fun x₁ ↦ (g₀ τ₀, x₁))
  rw [PMF.map_comp]; rfl

private lemma pmf_bind_map_prod_apply {X : Type*} [MeasurableSpace X] (q₀ q₁ : PMF X)
    {A₀ A₁ : Set X} (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁) :
    ((q₀.bind fun x₀ ↦ q₁.map fun x₁ ↦ (x₀, x₁)).toMeasure (A₀ ×ˢ A₁)) =
      q₀.toMeasure A₀ * q₁.toMeasure A₁ := by
  rw [PMF.toMeasure_bind_apply q₀ _ _ (hA₀.prod hA₁)]
  have hterm : ∀ x₀ : X, q₀ x₀ * (q₁.map (Prod.mk x₀)).toMeasure (A₀ ×ˢ A₁) =
      A₀.indicator (fun x ↦ q₀ x) x₀ * q₁.toMeasure A₁ := fun x₀ ↦ by
    rw [PMF.toMeasure_map_apply _ q₁ _ measurable_prodMk_left (hA₀.prod hA₁)]
    by_cases hx₀ : x₀ ∈ A₀
    · rw [show Prod.mk x₀ ⁻¹' (A₀ ×ˢ A₁) = A₁ from by ext; simp [hx₀], Set.indicator_of_mem hx₀]
    · rw [show Prod.mk x₀ ⁻¹' (A₀ ×ˢ A₁) = ∅ from by ext; simp [hx₀], measure_empty,
        Set.indicator_of_notMem hx₀, mul_zero, zero_mul]
  simp_rw [hterm, ENNReal.tsum_mul_right, ← PMF.toMeasure_apply _ hA₀]

private lemma measurable_traj_pair {S : Type u} {A : Type v} {H N : ℕ} {X : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace X] {g : Traj S A H → X}
    (hg : Measurable g) : Measurable (fun (D : TrajDataset S A H N) (p : Fin N × Fin 2) ↦
      if p.2 = 0 then g (D p.1).1.1 else g (D p.1).1.2) :=
  Measurable.of_eval fun p ↦ by
    by_cases hp : p.2 = 0 <;> simp only [hp, ↓reduceIte]
    · exact hg.comp (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply p.1)))
    · exact hg.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply p.1)))

private lemma trajDatasetMeasure_map_pair_pi {S : Type u} {A : Type v} {H N : ℕ} {X : Type*}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace X] (μ₀ μ₁ : PMF (Traj S A H))
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ)
    (g : Traj S A H → X) (hg : Measurable g) (ν : Fin N × Fin 2 → Measure X)
    [∀ p, SigmaFinite (ν p)] (hν₀ : ∀ n : Fin N, ν (n, 0) = (μ₀.map g).toMeasure)
    (hν₁ : ∀ n : Fin N, ν (n, 1) = (μ₁.map g).toMeasure) :
    (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).map (fun (D : TrajDataset S A H N)
      (p : Fin N × Fin 2) ↦ if p.2 = 0 then g (D p.1).1.1 else g (D p.1).1.2) = Measure.pi ν := by
  let data : TrajDataset S A H N → (Fin N × Fin 2) → X :=
    fun D p ↦ if p.2 = 0 then g (D p.1).1.1 else g (D p.1).1.2
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_traj_pair hg) (MeasurableSet.univ_pi hs)]
  let T : Fin N → Set ((Traj S A H × Traj S A H) × Bool) :=
    fun n ↦ (fun z ↦ (g z.1.1, g z.1.2)) ⁻¹' (s (n, 0) ×ˢ s (n, 1))
  have hpre : data ⁻¹' (Set.univ.pi s) = Set.univ.pi T := by
    ext D; simp only [Set.mem_preimage, Set.mem_univ_pi, T, Set.mem_prod, data]
    refine ⟨fun h n ↦ ?_, fun h ⟨n, i⟩ ↦ by fin_cases i <;> [exact (h n).1; exact (h n).2]⟩
    have h0 := h (n, 0); have h1 := h (n, 1)
    simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff] at h0 h1; exact ⟨h0, h1⟩
  have hproj : Measurable (fun z : (Traj S A H × Traj S A H) × Bool ↦ (g z.1.1, g z.1.2)) :=
    (hg.comp (measurable_fst.comp measurable_fst)).prodMk
      (hg.comp (measurable_snd.comp measurable_fst))
  rw [hpre, trajDatasetMeasure_def, Measure.pi_pi]
  have hfac : ∀ n : Fin N, (trajSamplePMF μ₀ μ₁ Φ hΦ rStar).toMeasure (T n) =
      ν (n, 0) (s (n, 0)) * ν (n, 1) (s (n, 1)) := fun n ↦ by
    rw [← PMF.toMeasure_map_apply _ _ _ hproj ((hs (n, 0)).prod (hs (n, 1))),
      trajSamplePMF_map_pair, pmf_bind_map_prod_apply _ _ (hs (n, 0)) (hs (n, 1)), hν₀ n, hν₁ n]
  simp_rw [hfac, Fintype.prod_prod_type, Fin.prod_univ_two]

/-- Pushforward of `trajDatasetMeasure` onto initial states `((), s_0^{n,i})` indexed by
`Fin N × Fin 2`. -/
theorem trajDatasetMeasure_map_init {S : Type u} {A : Type v} {H N : ℕ}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    (hH : 0 < H) (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁) :
    (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).map
        (fun (D : TrajDataset S A H N) (p : Fin N × Fin 2) ↦
          ((), (if p.2 = 0 then (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1)) =
      Measure.pi (fun _ : Fin N × Fin 2 ↦ condSampleMeasure (Measure.dirac ())
        (fun _ : Unit ↦ PStar.init) (fun _ ↦ measurable_of_countable _)) := by
  let g : Traj S A H → Unit × S := fun τ ↦ ((), (τ ⟨0, hH⟩).1)
  have hm : ∀ μ, IsTransitionConsistent H PStar μ → (μ.map g).toMeasure = condSampleMeasure
      (Measure.dirac ()) (fun _ : Unit ↦ PStar.init) (fun _ ↦ measurable_of_countable _) :=
    fun μ hμ ↦ by rw [← PMF.toMeasure_pure, condSampleMeasure_eq_pmf_bind, PMF.pure_bind,
      show g = Prod.mk () ∘ (fun τ : Traj S A H ↦ (τ ⟨0, hH⟩).1) from rfl, ← PMF.map_comp,
      ((isTransitionConsistent_iff H PStar μ).mp hμ).1 hH]
  rw [show (fun (D : TrajDataset S A H N) (p : Fin N × Fin 2) ↦ ((), (if p.2 = 0 then
        (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1)) = fun D p ↦
      if p.2 = 0 then g (D p.1).1.1 else g (D p.1).1.2 from
    funext fun _ ↦ funext fun _ ↦ by dsimp [g]; split_ifs <;> rfl]
  exact trajDatasetMeasure_map_pair_pi μ₀ μ₁ Φ hΦ rStar g (measurable_const.prodMk
    (measurable_fst.comp (measurable_pi_apply (⟨0, hH⟩ : Fin H)))) _
    (fun _ ↦ (hm μ₀ hμ₀).symm) (fun _ ↦ (hm μ₁ hμ₁).symm)

/-- Pushforward of `trajDatasetMeasure` onto stage-`k` transitions
`((s_k^{n,i}, a_k^{n,i}), s_{k+1}^{n,i})` indexed by `Fin N × Fin 2`. -/
theorem trajDatasetMeasure_map_step {S : Type u} {A : Type v} {H N : ℕ}
    [Fintype S] [Finite A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (k : Fin (H - 1)) (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ)
    (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁) :
    (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).map
        (fun (D : TrajDataset S A H N) (p : Fin N × Fin 2) ↦
          let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
          (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)) =
      Measure.pi (fun p : Fin N × Fin 2 ↦
        condSampleMeasure
          (if p.2 = 0 then (μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩).toMeasure
            else (μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩).toMeasure)
          (fun sa : S × A ↦ PStar.step k.1 sa.1 sa.2) (fun _ ↦ measurable_of_countable _)) := by
  let g : Traj S A H → (S × A) × S := fun τ ↦ (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)
  have hm : ∀ μ, IsTransitionConsistent H PStar μ → (μ.map g).toMeasure =
      condSampleMeasure (μ.map fun τ : Traj S A H ↦ τ ⟨k.1, by omega⟩).toMeasure
        (fun sa : S × A ↦ PStar.step k.1 sa.1 sa.2) (fun _ ↦ measurable_of_countable _) :=
    fun μ hμ ↦ by
      rw [condSampleMeasure_eq_pmf_bind, ((isTransitionConsistent_iff H PStar μ).mp hμ).2 k]
  rw [show (fun (D : TrajDataset S A H N) (p : Fin N × Fin 2) ↦
        let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
        (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)) =
      fun D p ↦ if p.2 = 0 then g (D p.1).1.1 else g (D p.1).1.2 from
    funext fun _ ↦ funext fun _ ↦ by dsimp [g]; split_ifs <;> rfl]
  exact trajDatasetMeasure_map_pair_pi μ₀ μ₁ Φ hΦ rStar g ((measurable_pi_apply
    (⟨k.1, by omega⟩ : Fin H)).prodMk (measurable_fst.comp (measurable_pi_apply
    (⟨k.1 + 1, by omega⟩ : Fin H)))) _
    (fun n ↦ by simp only [↓reduceIte, (hm μ₀ hμ₀).symm])
    (fun n ↦ by dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hm μ₁ hμ₁])

/-! ### 3. System-Dynamics MLE Lemma: Literal Disproof and Repaired Bounds -/

private def ceInitP0 : PMF (Fin 3) :=
  PMF.ofFintype (fun _ : Fin 3 ↦ ENNReal.ofReal (1 / 3)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by norm_num), Fin.sum_univ_three]; norm_num)

private def ceInitRho (k : Fin 3) : PMF (Fin 3) :=
  PMF.ofFintype (fun s : Fin 3 ↦ ENNReal.ofReal (if s = k then 1 / 4 else 3 / 8)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
    fin_cases k <;> simp only [Fin.sum_univ_three] <;> norm_num)

private lemma ceInitP0_toReal (s : Fin 3) : (ceInitP0 s).toReal = 1 / 3 := by
  rw [ceInitP0, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]

private lemma ceInitRho_toReal (k s : Fin 3) :
    (ceInitRho k s).toReal = if s = k then 1 / 4 else 3 / 8 := by
  rw [ceInitRho, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private def ceInitClass : Set (PMF (Fin 3)) := {ceInitP0, ceInitRho 2, ceInitRho 1, ceInitRho 0}

private lemma ceInit_bracketing_one :
    condBracketingNumber (initClass ceInitClass) (1 / (1 : ℝ)) = 1 := by
  let b : (Unit → Fin 3 → ℝ) × (Unit → Fin 3 → ℝ) := (fun _ _ ↦ 1 / 4, fun _ _ ↦ 7 / 12)
  have hcov : IsCondBracketingCover (initClass ceInitClass) (1 / (1 : ℝ)) {b} := by
    rw [isCondBracketingCover_iff]
    refine ⟨fun b' hb' ↦ ?_, fun p hp ↦ ⟨b, Finset.mem_singleton_self b, fun _ s ↦ ?_⟩⟩
    · rw [Finset.mem_singleton.mp hb', isL1CondBracket_iff]
      exact ⟨fun _ _ ↦ by dsimp [b]; norm_num,
        fun _ ↦ by simp only [b, Fin.sum_univ_three]; norm_num⟩
    · rcases (mem_initClass_iff _ _).mp hp with ⟨ρ, hρ, rfl⟩
      rcases hρ with rfl | rfl | rfl | rfl
      · simp [ceInitP0_toReal, b]; norm_num
      all_goals simp [ceInitRho_toReal, b]; split_ifs <;> norm_num
  exact le_antisymm (by simpa using condBracketingNumber_le_card hcov)
    (one_le_condBracketingNumber_of_nonempty (ε := 1 / (1 : ℝ))
      ⟨fun _ ↦ ceInitP0, (mem_initClass_iff _ _).mpr ⟨ceInitP0, Or.inl rfl, rfl⟩⟩)

private lemma ceInit_no_confSet (D : TrajDataset (Fin 3) (Fin 1) 1 1) {ζ : ℝ}
    (hζ : ζ < Real.log (81 / 64)) :
    ¬ ∃ ρHat : PMF (Fin 3), IsInitMLE (by decide : 0 < 1) ceInitClass D ρHat ∧
      ceInitP0 ∈ initConfSet (by decide : 0 < 1) ceInitClass D ρHat ζ := by
  rintro ⟨ρHat, hmle, hmem⟩
  let s₀ := ((D 0).1.1 ⟨0, by decide⟩).1; let s₁ := ((D 0).1.2 ⟨0, by decide⟩).1
  obtain ⟨ρ, hρ, hs₀, hs₁⟩ : ∃ ρ ∈ ceInitClass,
      (ρ s₀).toReal = 3 / 8 ∧ (ρ s₁).toReal = 3 / 8 := by
    by_cases h2 : s₀ ≠ 2 ∧ s₁ ≠ 2
    · exact ⟨ceInitRho 2, Or.inr (Or.inl rfl), by simp [ceInitRho_toReal, h2.1, h2.2]⟩
    · by_cases h1 : s₀ ≠ 1 ∧ s₁ ≠ 1
      · exact ⟨ceInitRho 1, Or.inr (Or.inr (Or.inl rfl)), by simp [ceInitRho_toReal, h1.1, h1.2]⟩
      · have h0 : s₀ ≠ 0 ∧ s₁ ≠ 0 := by omega
        exact ⟨ceInitRho 0, Or.inr (Or.inr (Or.inr rfl)), by simp [ceInitRho_toReal, h0.1, h0.2]⟩
  have hposρ : ∀ p : Fin 1 × Fin 2, 0 < (ρ (if p.2 = 0 then (D p.1).1.1 ⟨0, by decide⟩
      else (D p.1).1.2 ⟨0, by decide⟩).1).toReal := fun ⟨n, i⟩ ↦ by
    fin_cases n; fin_cases i <;>
      [change 0 < (ρ s₀).toReal; change 0 < (ρ s₁).toReal] <;> [rw [hs₀]; rw [hs₁]] <;> norm_num
  have hlik_ρ : initLogLik (by decide : 0 < 1) ρ D = ↑(2 * Real.log (3 / 8)) := by
    rw [initLogLik_eq_coe hposρ, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    dsimp only; simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    change (↑(Real.log (ρ s₀).toReal + Real.log (ρ s₁).toReal) : WithBot ℝ) = _
    rw [hs₀, hs₁]; congr 1; ring
  have hlik_0 : initLogLik (by decide : 0 < 1) ceInitP0 D = ↑(2 * Real.log (1 / 3)) := by
    rw [initLogLik_eq_coe (fun _ ↦ by rw [ceInitP0_toReal]; norm_num), Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two]; simp only [ceInitP0_toReal]; congr 1; ring
  have hle := ((isInitMLE_iff _ _ _ _).mp hmle).2 ρ hρ |>.trans (mem_initConfSet_iff.mp hmem).2
  rw [hlik_ρ, hlik_0, ← WithBot.coe_add, WithBot.coe_le_coe] at hle
  have hgap : Real.log (81 / 64) = 2 * Real.log (3 / 8) - 2 * Real.log (1 / 3) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_pow,
      ← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  linarith

/-- **Disproof of the literal system-dynamics bracketing lemma (`proof_unknown.tex`,
`lem:system`)**: on `S = Fin 3, A = Fin 1, H = 1, N = 1` with `PStar.init` uniform and
`𝒢P₀ = {unif, ρ₀₁, ρ₀₂, ρ₁₂}` having `condBracketingNumber (initClass 𝒢P₀) 1 = 1`, for
every `c_P > 0` at `δ = 1` (and for `c_P ∈ (0, 1]` on `δ ∈ (64 / 81, 1]`), the literal
`c_P * log (H * N_{G_ρ}(1/N) / δ)` good event is empty and has measure `0 < 1 - δ / 2`. -/
theorem lem_system_init_literal_false :
    ∃ (PStar : FhTransition (Fin 3) (Fin 1)) (μ₀ μ₁ : PMF (Traj (Fin 3) (Fin 1) 1))
      (𝒢P₀ : Set (PMF (Fin 3))) (rStar : Traj (Fin 3) (Fin 1) 1 → ℝ),
      let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
        fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
      IsTransitionConsistent 1 PStar μ₀ ∧ IsTransitionConsistent 1 PStar μ₁ ∧
      PStar.init ∈ 𝒢P₀ ∧ condBracketingNumber (initClass 𝒢P₀) (1 / (1 : ℝ)) = 1 ∧
      (∀ cP : ℝ, 0 < cP →
        let ζ₀ := cP * Real.log (((1 : ℕ) : ℝ) *
          ((condBracketingNumber (initClass 𝒢P₀) (1 / (1 : ℝ))).toNat : ℝ) / 1)
        let E₀ : Set (TrajDataset (Fin 3) (Fin 1) 1 1) := {D |
          ∃ ρHat : PMF (Fin 3), IsInitMLE (by decide : 0 < 1) 𝒢P₀ D ρHat ∧
            PStar.init ∈ initConfSet (by decide : 0 < 1) 𝒢P₀ D ρHat ζ₀ ∧
            ∀ ρ ∈ initConfSet (by decide : 0 < 1) 𝒢P₀ D ρHat ζ₀,
              2 * (∑ s : Fin 3, |(ρ s).toReal - (PStar.init s).toReal|) ^ 2 ≤ (cP / 1) * ζ₀}
        (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E₀ = 0 ∧ (0 : ℝ) < 1 - 1 / 2 ∧
        ¬ ∃ E : Set (TrajDataset (Fin 3) (Fin 1) 1 1), MeasurableSet E ∧
          1 - (1 : ℝ) / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E ∧ E ⊆ E₀) ∧
      (∀ cP ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc ((64 : ℝ) / 81) 1,
        let ζ₀ := cP * Real.log (((1 : ℕ) : ℝ) *
          ((condBracketingNumber (initClass 𝒢P₀) (1 / (1 : ℝ))).toNat : ℝ) / δ)
        let E₀ : Set (TrajDataset (Fin 3) (Fin 1) 1 1) := {D |
          ∃ ρHat : PMF (Fin 3), IsInitMLE (by decide : 0 < 1) 𝒢P₀ D ρHat ∧
            PStar.init ∈ initConfSet (by decide : 0 < 1) 𝒢P₀ D ρHat ζ₀ ∧
            ∀ ρ ∈ initConfSet (by decide : 0 < 1) 𝒢P₀ D ρHat ζ₀,
              2 * (∑ s : Fin 3, |(ρ s).toReal - (PStar.init s).toReal|) ^ 2 ≤ (cP / 1) * ζ₀}
        (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E₀ = 0 ∧ 0 < 1 - δ / 2 ∧
        ¬ ∃ E : Set (TrajDataset (Fin 3) (Fin 1) 1 1), MeasurableSet E ∧
          1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Real.sigmoid hΦ rStar 1).real E ∧ E ⊆ E₀) := by
  let PStar : FhTransition (Fin 3) (Fin 1) := ⟨ceInitP0, fun _ _ _ ↦ ceInitP0⟩
  let μ := fhTrajPMF 1 PStar (fun _ _ ↦ PMF.pure 0)
  have hcon := fhTrajPMF_isTransitionConsistent 1 PStar (fun _ _ ↦ PMF.pure 0)
  let hΦ : ∀ x : ℝ, Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩
  have hzero : ∀ (δ ζ₀ : ℝ) (E₀ : Set (TrajDataset (Fin 3) (Fin 1) 1 1)),
      δ ≤ 1 → ζ₀ < Real.log (81 / 64) →
      (∀ D ∈ E₀, ∃ ρHat, IsInitMLE (by decide : 0 < 1) ceInitClass D ρHat ∧
        ceInitP0 ∈ initConfSet (by decide : 0 < 1) ceInitClass D ρHat ζ₀) →
      (trajDatasetMeasure μ μ Real.sigmoid hΦ (fun _ ↦ 0) 1).real E₀ = 0 ∧ 0 < 1 - δ / 2 ∧
      ¬ ∃ E : Set (TrajDataset (Fin 3) (Fin 1) 1 1), MeasurableSet E ∧
        1 - δ / 2 ≤ (trajDatasetMeasure μ μ Real.sigmoid hΦ (fun _ ↦ 0) 1).real E ∧
        E ⊆ E₀ := fun δ _ E₀ _ hlt hsub ↦ by
    rw [Set.eq_empty_iff_forall_notMem.mpr fun D hD ↦ ceInit_no_confSet D hlt (hsub D hD),
      measureReal_empty]
    exact ⟨rfl, by linarith, fun ⟨E, _, hP, hs⟩ ↦ by
      rw [Set.subset_empty_iff.mp hs, measureReal_empty] at hP; linarith⟩
  refine ⟨PStar, μ, μ, ceInitClass, fun _ ↦ 0, hcon, hcon, Or.inl rfl,
    ceInit_bracketing_one, ?_, ?_⟩
  · intro cP _ ζ₀ E₀
    refine hzero 1 ζ₀ E₀ le_rfl ?_ (fun D ⟨ρHat, hmle, hmem, _⟩ ↦ ⟨ρHat, hmle, hmem⟩)
    dsimp only [ζ₀]; rw [ceInit_bracketing_one, ENat.toNat_one, Nat.cast_one, one_mul, div_one,
      Real.log_one, mul_zero]; exact Real.log_pos (by norm_num : (1 : ℝ) < 81 / 64)
  · intro cP hcP δ hδ ζ₀ E₀
    have hδp : 0 < δ := lt_trans (by norm_num) hδ.1
    refine hzero δ ζ₀ E₀ hδ.2 ?_ (fun D ⟨ρHat, hmle, hmem, _⟩ ↦ ⟨ρHat, hmle, hmem⟩)
    dsimp only [ζ₀]; rw [ceInit_bracketing_one, ENat.toNat_one, Nat.cast_one, one_mul, one_div]
    exact (mul_le_of_le_one_left (Real.log_nonneg ((one_le_inv₀ hδp).mpr hδ.2)) hcP.2).trans_lt
      (Real.log_lt_log (inv_pos.mpr hδp) ((inv_lt_comm₀ hδp
        (by norm_num : (0 : ℝ) < 81 / 64)).mpr (by norm_num; exact hδ.1)))

private lemma one_sub_compl_le_sys {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ)
    (hc : P Eᶜ ≤ ENNReal.ofReal δ) : 1 - δ ≤ P.real E ∧ 1 - ENNReal.ofReal δ ≤ P E := by
  have hPE : 1 - ENNReal.ofReal δ ≤ P E := tsub_le_iff_left.mpr (tsub_le_iff_right.mp
    (by rwa [measure_compl hE (measure_ne_top P E), measure_univ] at hc))
  have hrc :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hrs : P.real E + (P Eᶜ).toReal = 1 := by
    rw [Measure.real, ← ENNReal.toReal_add (measure_ne_top P E) (measure_ne_top P Eᶜ),
      measure_add_measure_compl hE, measure_univ, ENNReal.toReal_one]
  exact ⟨by linarith, hPE⟩

private lemma compl_le_of_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {ε : ℝ}
    (hP : 1 - ENNReal.ofReal ε ≤ P E) : P Eᶜ ≤ ENNReal.ofReal ε := by
  rw [measure_compl hE (measure_ne_top P E), measure_univ]
  exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp hP)

private lemma log_four_exp_two_mul_eq {H N M : ℕ} (hH : 0 < H) (hN : 0 < N) (hM : 0 < M)
    {δ : ℝ} (hδ : 0 < δ) : (N : ℝ) * 2 * (1 / (N : ℝ)) +
      Real.log ((M : ℝ) / (δ / (4 * (H : ℝ)))) =
      Real.log (4 * Real.exp 2 * (H : ℝ) * (M : ℝ) / δ) := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  conv_lhs =>
    rw [mul_comm (N : ℝ) 2, mul_assoc, mul_one_div_cancel hNp.ne', mul_one, ← Real.log_exp 2,
      ← Real.log_mul (Real.exp_pos 2).ne' (div_pos hMp (div_pos hδ (by positivity))).ne']
  congr 1; field_simp [hδ.ne', hHp.ne']

private lemma toNat_cbn_pos {X Y : Type*} [Fintype Y] {𝒢 : Set (X → PMF Y)} {ε : ℝ}
    (hfin : condBracketingNumber 𝒢 ε ≠ ⊤) (hne : 𝒢.Nonempty) :
    0 < (condBracketingNumber 𝒢 ε).toNat :=
  ENat.toNat_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (one_le_condBracketingNumber_of_nonempty hne))) hfin

private lemma lem_system_mle_core {S : Type u} {A : Type v} {H N : ℕ} [MeasurableSpace S]
    [MeasurableSpace A] {X Y : Type*} [Finite X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure (TrajDataset S A H N)} [IsProbabilityMeasure P] (ν : Fin N × Fin 2 → Measure X)
    [∀ p, IsProbabilityMeasure (ν p)] (pStar : X → PMF Y)
    (data : TrajDataset S A H N → Fin N × Fin 2 → X × Y) (hdata : Measurable data)
    (hlaw : P.map data = Measure.pi fun p ↦
      condSampleMeasure (ν p) pStar (fun _ ↦ measurable_of_countable _))
    {M : Type*} (toK : M → X → PMF Y) (𝒢M : Set M) (mStar : M) (hmStar : mStar ∈ 𝒢M)
    (hpStar_eq : toK mStar = pStar) (lik : M → TrajDataset S A H N → WithBot ℝ)
    (hcoe : ∀ m D, (∀ p : Fin N × Fin 2, 0 < (toK m (data D p).1 (data D p).2).toReal) →
      lik m D = ↑(∑ p : Fin N × Fin 2, Real.log (toK m (data D p).1 (data D p).2).toReal))
    (hbot : ∀ m D, (¬ ∀ p : Fin N × Fin 2, 0 < (toK m (data D p).1 (data D p).2).toReal) →
      lik m D = ⊥)
    (hH : 0 < H) (hN : 0 < N) {δ ζ : ℝ} (hδ : 0 < δ)
    (hfin : condBracketingNumber (toK '' 𝒢M) (1 / (N : ℝ)) ≠ ⊤)
    (hζ : Real.log (4 * Real.exp 2 * (H : ℝ) *
      ((condBracketingNumber (toK '' 𝒢M) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ) :
    ∃ E : Set (TrajDataset S A H N), MeasurableSet E ∧
      P Eᶜ ≤ ENNReal.ofReal (2 * (δ / (4 * (H : ℝ)))) ∧ ∀ D ∈ E, ∀ mHat ∈ 𝒢M,
        (∀ m ∈ 𝒢M, lik m D ≤ lik mHat D) → lik mHat D ≤ lik mStar D + (ζ : WithBot ℝ) ∧
        ∀ m ∈ 𝒢M, lik mHat D ≤ lik m D + (ζ : WithBot ℝ) →
          (∑ p : Fin N × Fin 2, ∫ x : X,
            (∑ y : Y, |(toK m x y).toReal - (pStar x y).toReal|) ^ 2 ∂(ν p)) / (N : ℝ) ≤
            (24 / (N : ℝ)) * ζ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ' : 0 < δ / (4 * (H : ℝ)) := div_pos hδ (by positivity)
  set K := (condBracketingNumber (toK '' 𝒢M) (1 / (N : ℝ))).toNat
  have hK_pos : 0 < K := toNat_cbn_pos hfin ⟨pStar, mStar, hmStar, hpStar_eq⟩
  obtain ⟨E₁, hE₁, _, hPE₁, hω₁⟩ := bracketedMLE_logLik_le (P := P) ν pStar hdata hlaw
    (div_nonneg zero_le_one hNp.le) hfin hδ'
  obtain ⟨E₂, hE₂, _, hPE₂, hω₂⟩ := bracketedMLE_hellinger_tv_le (P := P) ν pStar hdata hlaw
    (div_nonneg zero_le_one hNp.le) hfin hδ'
  refine ⟨E₁ ∩ E₂, hE₁.inter hE₂, ?_, fun D hD mHat hmHat hmle ↦ ?_⟩
  · rw [Set.compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add (compl_le_of_one_sub hE₁ hPE₁)
      (compl_le_of_one_sub hE₂ hPE₂)).trans_eq
      (by rw [← ENNReal.ofReal_add hδ'.le hδ'.le, two_mul]))
  · obtain ⟨hpS, hlog⟩ := hω₁ D hD.1; obtain ⟨_, htv⟩ := hω₂ D hD.2
    have hpStar : ∀ p, 0 < (toK mStar (data D p).1 (data D p).2).toReal := by
      simpa [hpStar_eq] using hpS
    have hposHat : ∀ p, 0 < (toK mHat (data D p).1 (data D p).2).toReal := by
      by_contra hn; have hle := hmle mStar hmStar
      rw [hbot mHat D hn, hcoe mStar D hpStar] at hle
      exact not_le_of_gt (WithBot.bot_lt_coe _) hle
    have hmem : lik mHat D ≤ lik mStar D + (ζ : WithBot ℝ) := by
      have hraw := hlog (toK mHat) ⟨mHat, hmHat, rfl⟩ hposHat
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hraw
      rw [log_four_exp_two_mul_eq hH hN hK_pos hδ, ← hpStar_eq] at hraw
      rw [hcoe mHat D hposHat, hcoe mStar D hpStar, ← WithBot.coe_add, WithBot.coe_le_coe]
      simp_rw [Real.log_div (hposHat _).ne' (hpStar _).ne', Finset.sum_sub_distrib] at hraw
      linarith [hraw.trans hζ]
    refine ⟨hmem, fun m hm hle ↦ ?_⟩
    have hle' := (hmle mStar hmStar).trans hle
    have hposm : ∀ p, 0 < (toK m (data D p).1 (data D p).2).toReal := by
      by_contra hn; rw [hcoe mStar D hpStar, hbot m D hn, WithBot.bot_add] at hle'
      exact not_le_of_gt (WithBot.bot_lt_coe _) hle'
    rw [hcoe mStar D hpStar, hcoe m D hposm, ← WithBot.coe_add, WithBot.coe_le_coe] at hle'
    have hlik : ∑ p : Fin N × Fin 2, Real.log ((pStar (data D p).1 (data D p).2).toReal /
        (toK m (data D p).1 (data D p).2).toReal) ≤ ζ := by
      simp_rw [← hpStar_eq, Real.log_div (hpStar _).ne' (hposm _).ne', Finset.sum_sub_distrib]
      linarith
    have hraw := (htv (toK m) ⟨m, hm, rfl⟩ hposm).2
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hraw
    have h16 : 16 * ((N : ℝ) * 2) * (1 / (N : ℝ)) +
        16 * Real.log ((K : ℝ) / (δ / (4 * (H : ℝ)))) ≤ 16 * ζ := by
      rw [show 16 * ((N : ℝ) * 2) * (1 / (N : ℝ)) +
          16 * Real.log ((K : ℝ) / (δ / (4 * (H : ℝ)))) = 16 * ((N : ℝ) * 2 * (1 / (N : ℝ)) +
          Real.log ((K : ℝ) / (δ / (4 * (H : ℝ))))) by ring,
        log_four_exp_two_mul_eq hH hN hK_pos hδ]
      exact mul_le_mul_of_nonneg_left hζ (by norm_num)
    exact (div_le_div_of_nonneg_right
      (show _ ≤ 24 * ζ by dsimp only [K] at h16 ⊢; linarith) hNp.le).trans_eq (by ring)

/-- Generalized system-dynamics MLE lemma for arbitrary slack parameters
`ζ₀ ≥ log (4 * exp 2 * H * N_{P₀} / δ)` and `ζ_step k ≥ log (4 * exp 2 * H * N_{P_{k+1}} / δ)`.
-/
theorem lem_system_of_zeta_ge {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ)
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) (hP₀ : PStar.init ∈ 𝒢P₀)
    (hPh : ∀ k : Fin (H - 1), PStar.step k.1 ∈ 𝒢Ph k) (hH : 0 < H) (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤)
    {ζ₀ : ℝ} {ζ_step : Fin (H - 1) → ℝ}
    (hζ₀ : Real.log (4 * Real.exp 2 * (H : ℝ) *
      ((condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ₀)
    (hζ_step : ∀ k : Fin (H - 1), Real.log (4 * Real.exp 2 * (H : ℝ) *
      ((condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat : ℝ) / δ) ≤ ζ_step k) :
    ∃ E₃ : Set (TrajDataset S A H N), MeasurableSet E₃ ∧
      1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E₃ ∧
      1 - ENNReal.ofReal (δ / 2) ≤ trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N E₃ ∧ ∀ D ∈ E₃,
        (∀ ρHat : PMF S, IsInitMLE hH 𝒢P₀ D ρHat → PStar.init ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀ ∧
          ∀ ρ ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀,
            2 * (∑ s : S, |(ρ s).toReal - (PStar.init s).toReal|) ^ 2 ≤ (24 / (N : ℝ)) * ζ₀) ∧
        (∀ k : Fin (H - 1), ∀ PhHat : S → A → PMF S, IsStepMLE k (𝒢Ph k) D PhHat →
          PStar.step k.1 ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k) ∧
          ∀ Ph ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k),
            stepL1SqErr μ₀ μ₁ PStar k Ph ≤ (24 / (N : ℝ)) * ζ_step k) := by
  rw [initClass_def] at hfin₀ hζ₀; simp_rw [transClass_def] at hfin_step hζ_step
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g₀ : Traj S A H → Unit × S := fun τ ↦ ((), (τ ⟨0, hH⟩).1)
  let data₀ : TrajDataset S A H N → (Fin N × Fin 2) → Unit × S := fun D p ↦
    ((), (if p.2 = 0 then (D p.1).1.1 ⟨0, hH⟩ else (D p.1).1.2 ⟨0, hH⟩).1)
  have hdata₀ : Measurable data₀ := by
    rw [show data₀ = fun D p ↦ if p.2 = 0 then g₀ (D p.1).1.1 else g₀ (D p.1).1.2 from
      funext fun _ ↦ funext fun _ ↦ by dsimp [data₀, g₀]; split_ifs <;> rfl]
    exact measurable_traj_pair
      (measurable_const.prodMk (measurable_fst.comp (measurable_pi_apply (⟨0, hH⟩ : Fin H))))
  obtain ⟨E₀, hE₀_meas, hE₀_compl, hω₀⟩ := lem_system_mle_core
    (P := trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N) (fun _ ↦ Measure.dirac ())
    (fun _ : Unit ↦ PStar.init) data₀ hdata₀
    (trajDatasetMeasure_map_init hH μ₀ μ₁ Φ hΦ rStar PStar hμ₀ hμ₁)
    (fun ρ _ ↦ ρ) 𝒢P₀ PStar.init hP₀ rfl (fun ρ D ↦ initLogLik hH ρ D)
    (fun _ _ ↦ initLogLik_eq_coe) (fun _ _ ↦ initLogLik_eq_bot) hH hN hδ hfin₀ hζ₀
  have hstep : ∀ k : Fin (H - 1), ∃ Ek : Set (TrajDataset S A H N), MeasurableSet Ek ∧
      trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N Ekᶜ ≤ ENNReal.ofReal (2 * (δ / (4 * (H : ℝ)))) ∧
      ∀ D ∈ Ek, ∀ PhHat : S → A → PMF S, IsStepMLE k (𝒢Ph k) D PhHat →
        PStar.step k.1 ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k) ∧
        ∀ Ph ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k),
          stepL1SqErr μ₀ μ₁ PStar k Ph ≤ (24 / (N : ℝ)) * ζ_step k := fun k ↦ by
    let ν : Fin N × Fin 2 → Measure (S × A) := fun p ↦ if p.2 = 0
      then (μ₀.map fun τ ↦ τ ⟨k.1, by omega⟩).toMeasure
      else (μ₁.map fun τ ↦ τ ⟨k.1, by omega⟩).toMeasure
    have : ∀ p, IsProbabilityMeasure (ν p) := fun p ↦ by
      dsimp only [ν]; split_ifs <;> infer_instance
    let g : Traj S A H → (S × A) × S := fun τ ↦ (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)
    let data : TrajDataset S A H N → (Fin N × Fin 2) → (S × A) × S := fun D p ↦
      let τ := if p.2 = 0 then (D p.1).1.1 else (D p.1).1.2
      (τ ⟨k.1, by omega⟩, (τ ⟨k.1 + 1, by omega⟩).1)
    have hdata : Measurable data := by
      rw [show data = fun D p ↦ if p.2 = 0 then g (D p.1).1.1 else g (D p.1).1.2 from
        funext fun _ ↦ funext fun _ ↦ by dsimp [data, g]; split_ifs <;> rfl]
      exact measurable_traj_pair ((measurable_pi_apply (⟨k.1, by omega⟩ : Fin H)).prodMk
        (measurable_fst.comp (measurable_pi_apply (⟨k.1 + 1, by omega⟩ : Fin H))))
    obtain ⟨Ek, hEk, hcompl, hωk⟩ := lem_system_mle_core
      (P := trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N) ν
      (fun sa : S × A ↦ PStar.step k.1 sa.1 sa.2) data hdata
      (trajDatasetMeasure_map_step k μ₀ μ₁ Φ hΦ rStar PStar hμ₀ hμ₁)
      Function.uncurry (𝒢Ph k) (PStar.step k.1) (hPh k) rfl (fun Ph D ↦ stepLogLik k Ph D)
      (fun _ _ ↦ stepLogLik_eq_coe) (fun _ _ ↦ stepLogLik_eq_bot)
      hH hN hδ (hfin_step k) (hζ_step k)
    refine ⟨Ek, hEk, hcompl, fun D hD PhHat hmle ↦ ?_⟩
    obtain ⟨hm1, hm2⟩ := (isStepMLE_iff _ _ _ _).mp hmle
    obtain ⟨hmem, hconf⟩ := hωk D hD PhHat hm1 hm2
    refine ⟨mem_stepConfSet_iff.mpr ⟨hPh k, hmem⟩, fun Ph hPh' ↦ ?_⟩
    have hbd := hconf Ph (mem_stepConfSet_iff.mp hPh').1 (mem_stepConfSet_iff.mp hPh').2
    have hint_eq : ∑ p : Fin N × Fin 2, ∫ sa : S × A, (∑ s' : S,
        |(Function.uncurry Ph sa s').toReal - (PStar.step k.1 sa.1 sa.2 s').toReal|) ^ 2
        ∂(ν p) = (N : ℝ) * stepL1SqErr μ₀ μ₁ PStar k Ph := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, integral_fintype Integrable.of_finite]
      simp only [ν, Fin.isValue, ↓reduceIte, Fin.reduceEq, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul,
        ← Finset.sum_add_distrib, ← add_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        stepL1SqErr_apply]
      rfl
    rwa [hint_eq, mul_div_cancel_left₀ _ hNp.ne'] at hbd
  choose Ek hEk_meas hEk_compl hEk_ω using hstep
  let E₃ : Set (TrajDataset S A H N) := E₀ ∩ ⋂ k : Fin (H - 1), Ek k
  have hE₃_meas : MeasurableSet E₃ := hE₀_meas.inter (MeasurableSet.iInter hEk_meas)
  have hE₃_compl : trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N E₃ᶜ ≤ ENNReal.ofReal (δ / 2) := by
    rw [show E₃ᶜ = E₀ᶜ ∪ ⋃ k : Fin (H - 1), (Ek k)ᶜ by simp [E₃, Set.compl_iInter]]
    refine (measure_union_le _ _).trans ((add_le_add hE₀_compl ((measure_iUnion_le _).trans
      (by rw [tsum_fintype]; exact (Finset.sum_le_sum fun k _ ↦ hEk_compl k).trans_eq (by simp) :
        _ ≤ ((H - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * (δ / (4 * (H : ℝ))))))).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hH_eq : (1 : ℝ) + ((H - 1 : ℕ) : ℝ) = (H : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hH]
    rw [show 2 * (δ / (4 * (H : ℝ))) + ((H - 1 : ℕ) : ℝ) * (2 * (δ / (4 * (H : ℝ)))) =
        (1 + ((H - 1 : ℕ) : ℝ)) * (2 * (δ / (4 * (H : ℝ)))) by ring, hH_eq]
    field_simp [(Nat.cast_pos.mpr hH).ne']; norm_num
  obtain ⟨hPr, hPE⟩ := one_sub_compl_le_sys hE₃_meas (half_pos hδ) hE₃_compl
  refine ⟨E₃, hE₃_meas, hPr, hPE, fun D hD ↦ ⟨fun ρHat hmle ↦ ?_,
    fun k PhHat hmle ↦ hEk_ω k D (Set.mem_iInter.mp hD.2 k) PhHat hmle⟩⟩
  obtain ⟨hm1, hm2⟩ := (isInitMLE_iff _ _ _ _).mp hmle
  obtain ⟨hmem, hconf⟩ := hω₀ D hD.1 ρHat hm1 hm2
  refine ⟨mem_initConfSet_iff.mpr ⟨hP₀, hmem⟩, fun ρ hρ ↦ ?_⟩
  have hbd := hconf ρ (mem_initConfSet_iff.mp hρ).1 (mem_initConfSet_iff.mp hρ).2
  simp only [integral_dirac, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hbd
  rwa [mul_assoc, mul_div_cancel_left₀ _ hNp.ne'] at hbd

/-- **Repaired system-dynamics MLE lemma (`proof_unknown.tex`, `lem:system`)**:
under `IsTransitionConsistent` and realizability, with probability at least `1 - δ / 2` over the
offline dataset, both `PStar.init` and every stage `PStar.step k.1` lie in their respective MLE
confidence sets with slacks `ζ₀ = Real.log (4 * Real.exp 2 * H * N_{P₀} / δ)` and
`ζ_step k = Real.log (4 * Real.exp 2 * H * N_{P_{k+1}} / δ)`, and every kernel in those
confidence sets satisfies the `(24 / N) * ζ` squared `ℓ₁` error bound. -/
theorem lem_system_repaired {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ)
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) (hP₀ : PStar.init ∈ 𝒢P₀)
    (hPh : ∀ k : Fin (H - 1), PStar.step k.1 ∈ 𝒢Ph k) (hH : 0 < H) (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤) :
    let N_P₀ := (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat
    let ζ₀ := Real.log (4 * Real.exp 2 * (H : ℝ) * (N_P₀ : ℝ) / δ)
    let N_step := fun k : Fin (H - 1) ↦
      (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat
    let ζ_step := fun k : Fin (H - 1) ↦
      Real.log (4 * Real.exp 2 * (H : ℝ) * (N_step k : ℝ) / δ)
    ∃ E₃ : Set (TrajDataset S A H N), MeasurableSet E₃ ∧
      1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E₃ ∧
      1 - ENNReal.ofReal (δ / 2) ≤ trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N E₃ ∧ ∀ D ∈ E₃,
        (∀ ρHat : PMF S, IsInitMLE hH 𝒢P₀ D ρHat → PStar.init ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀ ∧
          ∀ ρ ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀,
            2 * (∑ s : S, |(ρ s).toReal - (PStar.init s).toReal|) ^ 2 ≤ (24 / (N : ℝ)) * ζ₀) ∧
        (∀ k : Fin (H - 1), ∀ PhHat : S → A → PMF S, IsStepMLE k (𝒢Ph k) D PhHat →
          PStar.step k.1 ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k) ∧
          ∀ Ph ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k),
            stepL1SqErr μ₀ μ₁ PStar k Ph ≤ (24 / (N : ℝ)) * ζ_step k) :=
  lem_system_of_zeta_ge μ₀ μ₁ PStar hμ₀ hμ₁ Φ hΦ rStar 𝒢P₀ 𝒢Ph hP₀ hPh hH hN hδ hfin₀ hfin_step
    le_rfl (fun _ ↦ le_rfl)

private lemma log_const_mul_le_mul_log (c : ℝ) (k : ℕ) (hc0 : 0 < c) (hc : c < (2 : ℝ) ^ k)
    {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    Real.log (c * (M : ℝ) / δ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((M : ℝ) / δ) := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hl2 : Real.log 2 ≤ Real.log ((M : ℝ) / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; nlinarith)
  have hlt : Real.log c < k * Real.log 2 := by
    have h := Real.log_lt_log hc0 hc; rwa [Real.log_pow] at h
  have hk := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg k)
  rw [show c * (M : ℝ) / δ = c * ((M : ℝ) / δ) by ring, Real.log_mul hc0.ne' (by positivity),
    Nat.cast_add, Nat.cast_one]; linarith

private lemma log_four_exp_two_le_six_log {H M : ℕ} (hH : 0 < H) (hM : 0 < M)
    {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    Real.log (4 * Real.exp 2 * (H : ℝ) * (M : ℝ) / δ) ≤
      6 * Real.log ((H : ℝ) * (M : ℝ) / δ) := by
  have he2 : 4 * Real.exp 2 < (2 : ℝ) ^ (5 : ℕ) := by
    have he := Real.exp_one_lt_d9
    have : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos 1]
  simpa [Nat.cast_mul, mul_assoc] using log_const_mul_le_mul_log (4 * Real.exp 2) 5
    (by positivity) he2 (Nat.mul_pos hH hM) hδ hδ_half

/-- **Specialization of `lem:system` for `δ ∈ (0, 1 / 2]`**: recovers pure logarithmic slacks
`6 * Real.log (H * N_{P_h} / δ)` and squared `ℓ₁` bounds `(144 / N) * Real.log (H * N_{P_h} / δ)`.
-/
theorem lem_system_of_le_half {S : Type u} {A : Type v} {H N : ℕ} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ₀ μ₁ : PMF (Traj S A H)) (PStar : FhTransition S A)
    (hμ₀ : IsTransitionConsistent H PStar μ₀) (hμ₁ : IsTransitionConsistent H PStar μ₁)
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) (rStar : Traj S A H → ℝ)
    (𝒢P₀ : Set (PMF S)) (𝒢Ph : Fin (H - 1) → Set (S → A → PMF S)) (hP₀ : PStar.init ∈ 𝒢P₀)
    (hPh : ∀ k : Fin (H - 1), PStar.step k.1 ∈ 𝒢Ph k) (hH : 0 < H) (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hfin₀ : condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ)) ≠ ⊤)
    (hfin_step : ∀ k : Fin (H - 1), condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ)) ≠ ⊤) :
    let N_P₀ := (condBracketingNumber (initClass 𝒢P₀) (1 / (N : ℝ))).toNat
    let ζ₀ := 6 * Real.log ((H : ℝ) * (N_P₀ : ℝ) / δ)
    let N_step := fun k : Fin (H - 1) ↦
      (condBracketingNumber (transClass (𝒢Ph k)) (1 / (N : ℝ))).toNat
    let ζ_step := fun k : Fin (H - 1) ↦ 6 * Real.log ((H : ℝ) * (N_step k : ℝ) / δ)
    ∃ E₃ : Set (TrajDataset S A H N), MeasurableSet E₃ ∧
      1 - δ / 2 ≤ (trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N).real E₃ ∧
      1 - ENNReal.ofReal (δ / 2) ≤ trajDatasetMeasure μ₀ μ₁ Φ hΦ rStar N E₃ ∧ ∀ D ∈ E₃,
        (∀ ρHat : PMF S, IsInitMLE hH 𝒢P₀ D ρHat → PStar.init ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀ ∧
          ∀ ρ ∈ initConfSet hH 𝒢P₀ D ρHat ζ₀,
            2 * (∑ s : S, |(ρ s).toReal - (PStar.init s).toReal|) ^ 2 ≤
              (144 / (N : ℝ)) * Real.log ((H : ℝ) * (N_P₀ : ℝ) / δ)) ∧
        (∀ k : Fin (H - 1), ∀ PhHat : S → A → PMF S, IsStepMLE k (𝒢Ph k) D PhHat →
          PStar.step k.1 ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k) ∧
          ∀ Ph ∈ stepConfSet k (𝒢Ph k) D PhHat (ζ_step k),
            stepL1SqErr μ₀ μ₁ PStar k Ph ≤
              (144 / (N : ℝ)) * Real.log ((H : ℝ) * (N_step k : ℝ) / δ)) := by
  intro N_P₀ ζ₀ N_step ζ_step
  have hP₀' : (initClass 𝒢P₀).Nonempty :=
    ⟨fun _ ↦ PStar.init, (mem_initClass_iff _ _).mpr ⟨_, hP₀, rfl⟩⟩
  have hPh' : ∀ k, (transClass (𝒢Ph k)).Nonempty :=
    fun k ↦ ⟨Function.uncurry (PStar.step k.1), (mem_transClass_iff _ _).mpr ⟨_, hPh k, rfl⟩⟩
  obtain ⟨E₃, hE₃, hPr, hPE, hω⟩ := lem_system_of_zeta_ge μ₀ μ₁ PStar hμ₀ hμ₁ Φ hΦ rStar 𝒢P₀ 𝒢Ph
    hP₀ hPh hH hN hδ hfin₀ hfin_step
    (log_four_exp_two_le_six_log hH (toNat_cbn_pos hfin₀ hP₀') hδ hδ_half)
    (fun k ↦ log_four_exp_two_le_six_log hH (toNat_cbn_pos (hfin_step k) (hPh' k)) hδ hδ_half)
  exact ⟨E₃, hE₃, hPr, hPE, fun D hD ↦
    ⟨fun ρHat hmle ↦ ⟨((hω D hD).1 ρHat hmle).1,
      fun ρ hρ ↦ (((hω D hD).1 ρHat hmle).2 ρ hρ).trans_eq (by ring)⟩,
    fun k PhHat hmle ↦ ⟨((hω D hD).2 k PhHat hmle).1,
      fun Ph hPh ↦ (((hω D hD).2 k PhHat hmle).2 Ph hPh).trans_eq (by ring)⟩⟩⟩

end Papers.arxiv_2305_14816

end
end
