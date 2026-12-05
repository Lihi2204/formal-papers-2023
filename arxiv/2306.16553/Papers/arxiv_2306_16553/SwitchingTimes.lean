module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2306_16553.LinearSetup

/-!
# Influencer Switching Times, Piecewise Linear Trajectories, and Cyclical Fads

This module formalizes the Section 4.0 switching-time decomposition, asymptotic herd-behavior
limits on constant-influencer events, and the Example 4.1 early/late-adopter cyclical-fad analysis
of `arXiv:2306.16553v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.16553».influencerSwitchTime`: recursive sequence of switching times
  $\sigma^0_0 = 0$, $\sigma^0_{k+1} = \inf \{t > \sigma^0_k \mid P^0(t) \neq P^0(\sigma^0_k)\}$
  valued in `ℕ∞` (with $\inf \emptyset = \top$).
* `Papers.«arxiv-2306.16553».influencerNatFiltration`,
  `Papers.«arxiv-2306.16553».adapted_weightedInfluencerProcess`,
  `Papers.«arxiv-2306.16553».isStoppingTime_influencerSwitchTime_weighted`: natural influencer
  filtration $(\mathcal{F}^0_t)_{t \in \mathbb{N}}$, adaptedness of $\mathbf{P}^0$, and stopping
  time property of $\sigma^0_k$.
* `Papers.«arxiv-2306.16553».linearMkvProcess_eq_of_influencerSwitchTime`,
  `Papers.«arxiv-2306.16553».mkvPublicOpinion_ae_eq_of_influencerSwitchTime`: piecewise closed
  trajectory formula `\eqref{eq-PconstX0}` on $\llbracket \sigma^0_k, \sigma^0_{k+1} \rrbracket$.
* `Papers.«arxiv-2306.16553».tendsto_linearMkvProcess_of_influencerSwitchTime_succ_eq_top`,
  `Papers.«arxiv-2306.16553».ae_tendsto_mkvPublicOpinion_indicator_of_switch_eq_top`,
  `Papers.«arxiv-2306.16553».scalar_herd_amplification_lt`: asymptotic limit
  $(I_K - \mathbf{C})^{-1}\mathbf{P}^0(\sigma^0_k)$ on $\{\sigma^0_{k+1} = +\infty\}$ and
  single-class herd-behavior amplification.
* `Papers.«arxiv-2306.16553».linearPeerMatrix_fads`,
  `Papers.«arxiv-2306.16553».linearPeerMatrix_fads_pow`,
  `Papers.«arxiv-2306.16553».influencerSwitchTime_fads_weighted`,
  `Papers.«arxiv-2306.16553».fads_linearMkvProcess_early_eq`,
  `Papers.«arxiv-2306.16553».fads_linearMkvProcess_late_eq`: matrices $\mathbf{C}, \mathbf{C}^0$,
  exact switching times $\sigma^0_k = kT$, matrix powers $\mathbf{C}^t$, and piecewise early- and
  late-adopter trajectories for Example 4.1.
* `Papers.«arxiv-2306.16553».fads_peerMatrix_pow_one_erratum`,
  `Papers.«arxiv-2306.16553».fads_linearMkvProcess_step_two_erratum`: concrete counterexamples on
  `fadsFeatureMeasure` witnessing the two index/cross-term discrepancies in Example 4.1.

## Source correspondence

* Section 4.0 (`\eqref{eq-sigma0}`--`\eqref{eq-PconstX0}`, lines 944--977): switching stopping
  times, piecewise barycentric trajectory formula, asymptotic convergence on
  $\{\sigma^0_{k+1} = +\infty\}$, and herd-behavior amplification.
* Section 4.0, Example 4.1 (`\label{ex:cycles}` analysis, lines 980--1005): two-community
  early/late-adopter matrices, matrix powers, switching times, and piecewise dynamics.

## Formalization notes

In Example 4.1 of `arXiv:2306.16553v1`:
1. On line 995, the `(2, 1)` entry of $\mathbf{C}^t$ for $\mathbf{C} = \bigl(\begin{smallmatrix}
   a & 0 \\ b & b \end{smallmatrix}\bigr)$ is written as $\sum_{k=1}^t a^k b^{t-k}$; the exact
   entry for $t \ge 1$ is $\sum_{s=0}^{t-1} a^s b^{t-s}$ (at $t = 1$, the entry is $b$, whereas
   $\sum_{k=1}^1 a^k b^{1-k} = a$; see `fads_peerMatrix_pow_one_erratum`).
2. On line 1002, the late-adopter trajectory $P_2(\sigma + t)$ omits the indirect early-to-late
   cascade contribution $a b X^0(\sigma) \sum_{s=0}^{t-1} \sum_{r=0}^{s-1} a^r b^{s-1-r}$ coming
   from the `(2, 1)` entry of $(I_2 - \mathbf{C}^t)(I_2 - \mathbf{C})^{-1}\mathbf{C}^0$ (and uses
   the shifted index in the $P_1(\sigma)$ coefficient); starting from $P(0) = 0$ at $p_1 = 1/2$,
   $T = 3$, $\sigma = 0$, $t = 2$, the actual value is $P_2(2) = 17/72$, whereas line 1002
   evaluates to $7/36 = 14/72$ (see `fads_linearMkvProcess_step_two_erratum`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### Switching times and stopping-time structure -/

section SwitchingTimes

/-- Sequence of switching times $\sigma^0_0 = 0$ and
$\sigma^0_{k+1} = \inf \{t > \sigma^0_k \mid P^0(t) \neq P^0(\sigma^0_k)\}$ valued in `ℕ∞`
(with $\inf \emptyset = \top$) for a discrete-time trajectory `P0 : ℕ → α`. -/
def influencerSwitchTime {α : Type*} (P0 : ℕ → α) : ℕ → ℕ∞
  | 0 => 0
  | k + 1 =>
      match influencerSwitchTime P0 k with
      | ⊤ => ⊤
      | (s : ℕ) => ⨅ t ∈ {t : ℕ | s < t ∧ P0 t ≠ P0 s}, (t : ℕ∞)

@[simp, grind =] lemma influencerSwitchTime_zero {α : Type*} (P0 : ℕ → α) :
    influencerSwitchTime P0 0 = 0 := rfl

lemma influencerSwitchTime_succ {α : Type*} (P0 : ℕ → α) (k : ℕ) :
    influencerSwitchTime P0 (k + 1) =
      match influencerSwitchTime P0 k with
      | ⊤ => ⊤
      | (s : ℕ) => ⨅ t ∈ {t : ℕ | s < t ∧ P0 t ≠ P0 s}, (t : ℕ∞) := rfl

@[simp] lemma influencerSwitchTime_succ_top {α : Type*} {P0 : ℕ → α} {k : ℕ}
    (hk : influencerSwitchTime P0 k = ⊤) :
    influencerSwitchTime P0 (k + 1) = ⊤ := by
  rw [influencerSwitchTime_succ, hk]; rfl

lemma influencerSwitchTime_succ_coe {α : Type*} {P0 : ℕ → α} {k s : ℕ}
    (hk : influencerSwitchTime P0 k = (s : ℕ∞)) :
    influencerSwitchTime P0 (k + 1) =
      ⨅ t ∈ {t : ℕ | s < t ∧ P0 t ≠ P0 s}, (t : ℕ∞) := by
  rw [influencerSwitchTime_succ, hk]

private lemma biInf_natCast_eq_ite (S : Set ℕ) [Decidable S.Nonempty] :
    (⨅ t ∈ S, (t : ℕ∞)) = if S.Nonempty then ((sInf S : ℕ) : ℕ∞) else ⊤ := by
  split_ifs with hne
  · exact le_antisymm (iInf₂_le _ (Nat.sInf_mem hne))
      (le_iInf₂ fun t ht ↦ Nat.cast_le.mpr (Nat.sInf_le ht))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Composing a trajectory with an injective map preserves all switching times. -/
theorem influencerSwitchTime_comp_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (P0 : ℕ → α) (k : ℕ) :
    influencerSwitchTime (fun t ↦ f (P0 t)) k = influencerSwitchTime P0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [influencerSwitchTime_succ, influencerSwitchTime_succ, ih]
      cases influencerSwitchTime P0 k with
      | top => rfl
      | coe s => simp only [hf.ne_iff]

/-- Each switching time is strictly larger than the preceding one whenever the preceding switching
time is finite. -/
theorem influencerSwitchTime_lt_succ {α : Type*} {P0 : ℕ → α} {k : ℕ}
    (hk : influencerSwitchTime P0 k ≠ ⊤) :
    influencerSwitchTime P0 k < influencerSwitchTime P0 (k + 1) := by
  classical
  lift influencerSwitchTime P0 k to ℕ using hk with s hs
  rw [influencerSwitchTime_succ_coe hs.symm, biInf_natCast_eq_ite]
  split_ifs with hne
  · exact Nat.cast_lt.mpr (Nat.sInf_mem hne).1
  · exact ENat.natCast_lt_top s

/-- The sequence `influencerSwitchTime P0` is monotone nondecreasing. -/
theorem monotone_influencerSwitchTime {α : Type*} (P0 : ℕ → α) :
    Monotone (influencerSwitchTime P0) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : influencerSwitchTime P0 k = ⊤
  · rw [hk, influencerSwitchTime_succ_top hk]
  · exact (influencerSwitchTime_lt_succ hk).le

/-- A trajectory `P0` remains constant on every half-open switching interval
`[σ_k, σ_{k+1})`. -/
theorem eq_of_influencerSwitchTime_le_of_lt_succ {α : Type*} {P0 : ℕ → α} {k s t : ℕ}
    (hk : influencerSwitchTime P0 k = (s : ℕ∞)) (hst : s ≤ t)
    (ht : (t : ℕ∞) < influencerSwitchTime P0 (k + 1)) :
    P0 t = P0 s := by
  rcases eq_or_lt_of_le hst with rfl | hslt
  · rfl
  · by_contra hne
    rw [influencerSwitchTime_succ_coe hk] at ht
    exact not_le_of_gt ht (iInf₂_le t ⟨hslt, hne⟩)

/-- Characterization of `influencerSwitchTime P0 (k + 1) = ⊤` when `influencerSwitchTime P0 k`
equals a finite time `s`. -/
theorem influencerSwitchTime_succ_eq_top_iff {α : Type*} {P0 : ℕ → α} {k s : ℕ}
    (hk : influencerSwitchTime P0 k = (s : ℕ∞)) :
    influencerSwitchTime P0 (k + 1) = ⊤ ↔ ∀ t : ℕ, s < t → P0 t = P0 s := by
  classical
  rw [influencerSwitchTime_succ_coe hk, biInf_natCast_eq_ite]
  refine ⟨fun htop t hst ↦ ?_, fun hall ↦ ?_⟩
  · split_ifs at htop with hne
    · exact absurd htop (ENat.natCast_ne_top _)
    · by_contra hne_val; exact hne ⟨t, hst, hne_val⟩
  · have hnot : ¬{t : ℕ | s < t ∧ P0 t ≠ P0 s}.Nonempty := fun ⟨t, hst, hne⟩ ↦ hne (hall t hst)
    simp [hnot]

/-- Characterization of `influencerSwitchTime P0 (k + 1) = (s' : ℕ∞)` when
`influencerSwitchTime P0 k = (s : ℕ∞)`. -/
theorem influencerSwitchTime_succ_eq_coe_iff {α : Type*} {P0 : ℕ → α} {k s s' : ℕ}
    (hk : influencerSwitchTime P0 k = (s : ℕ∞)) :
    influencerSwitchTime P0 (k + 1) = (s' : ℕ∞) ↔
      s < s' ∧ P0 s' ≠ P0 s ∧ ∀ t : ℕ, s < t → t < s' → P0 t = P0 s := by
  classical
  let S : Set ℕ := {t : ℕ | s < t ∧ P0 t ≠ P0 s}
  rw [influencerSwitchTime_succ_coe hk, biInf_natCast_eq_ite]
  constructor
  · intro hs'
    split_ifs at hs' with hne
    · have heq : sInf S = s' := ENat.natCast_inj.mp hs'
      have hmem : s' ∈ S := heq ▸ Nat.sInf_mem hne
      refine ⟨hmem.1, hmem.2, fun t hst htt' ↦ ?_⟩
      by_contra hne_val
      exact not_le_of_gt (heq ▸ htt') (Nat.sInf_le (show t ∈ S from ⟨hst, hne_val⟩))
    · exact absurd hs' (by simp)
  · rintro ⟨hss', hne_s', hall⟩
    have hmem : s' ∈ S := ⟨hss', hne_s'⟩
    split_ifs with hne
    · rw [ENat.natCast_inj]
      refine le_antisymm (Nat.sInf_le hmem) (le_csInf hne fun t ht ↦ ?_)
      by_contra hlt; exact ht.2 (hall t ht.1 (Nat.lt_of_not_ge hlt))
    · exact absurd ⟨s', hmem⟩ hne

/-- The natural exogenous-influencer filtration $(\mathcal{F}^0_t)_{t \in \mathbb{N}}$ bundled as a
`MeasureTheory.Filtration`. -/
def influencerNatFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {M₀ : ℕ}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} (hX0 : ∀ s, Measurable (X0 s)) : Filtration ℕ mΩ where
  seq := influencerFiltration X0
  mono' _ _ h := influencerFiltration_mono X0 h
  le' := influencerFiltration_le hX0

@[simp, grind =] lemma influencerNatFiltration_apply {Ω : Type*} [MeasurableSpace Ω] {M₀ : ℕ}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} (hX0 : ∀ s, Measurable (X0 s)) (t : ℕ) :
    influencerNatFiltration hX0 t = influencerFiltration X0 t := rfl

/-- The weighted major-influencer process `weightedInfluencerProcess P c0 f₀ X0` is adapted to
`influencerNatFiltration hX0`. -/
theorem adapted_weightedInfluencerProcess {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c0 : Matrix (Fin K) (Fin M₀) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    (hX0 : ∀ s, Measurable (X0 s)) :
    Adapted (influencerNatFiltration hX0) (weightedInfluencerProcess P c0 f₀ X0) := fun _ ↦
  (Measurable.of_discrete (f := fun x0 : Fin M₀ → Fin 2 ↦
    (linearInfluencerMatrix P c0 f₀).mulVec fun m ↦ opinionVal (x0 m))).comp
    (measurable_influencer_of_le X0 le_rfl)

/-- Order isomorphism identifying `ℕ∞` (`ENat`) with `WithTop ℕ` for stopping-time predicates. -/
def enatToWithTop : ℕ∞ ≃o WithTop ℕ := OrderIso.refl ℕ∞

@[simp, grind =] lemma enatToWithTop_zero : enatToWithTop 0 = 0 := rfl
@[simp, grind =] lemma enatToWithTop_top : enatToWithTop ⊤ = ⊤ := rfl
@[simp, grind =] lemma enatToWithTop_natCast (n : ℕ) :
    enatToWithTop (n : ℕ∞) = (n : WithTop ℕ) := rfl

private lemma enatToWithTop_le_some {a : ℕ∞} {n : ℕ} :
    enatToWithTop a ≤ WithTop.some n ↔ a ≤ (n : ℕ∞) := Iff.rfl

private lemma enatToWithTop_eq_some {a : ℕ∞} {n : ℕ} :
    enatToWithTop a = WithTop.some n ↔ a = (n : ℕ∞) := Iff.rfl

/-- For any process `Y : ℕ → Ω → α` adapted to a discrete-time filtration `ℱ` into a measurable
space with measurable diagonal, every switching time `ω ↦ influencerSwitchTime (Y · ω) k` is a
stopping time with respect to `ℱ`. -/
theorem isStoppingTime_influencerSwitchTime {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableEq α] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → α}
    (hY : Adapted ℱ Y) (k : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ enatToWithTop (influencerSwitchTime (fun t ↦ Y t ω) k)) := by
  induction k with
  | zero =>
      intro n; convert @MeasurableSet.univ Ω (ℱ n); simp
  | succ k ih =>
      intro n
      have hdecomp :
          {ω : Ω | enatToWithTop (influencerSwitchTime (fun t ↦ Y t ω) (k + 1)) ≤
              WithTop.some n} =
            ⋃ s ∈ Finset.range (n + 1),
              ({ω : Ω | enatToWithTop (influencerSwitchTime (fun t ↦ Y t ω) k) =
                  WithTop.some s} ∩
                ⋃ t ∈ Finset.Ioc s n, {ω : Ω | Y t ω ≠ Y s ω}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff,
          Finset.mem_Ioc, enatToWithTop_le_some, enatToWithTop_eq_some]
        refine ⟨fun hle ↦ ?_, ?_⟩
        · cases hs : influencerSwitchTime (fun t ↦ Y t ω) k with
          | top =>
              rw [influencerSwitchTime_succ_top hs] at hle
              exact absurd hle (not_le_of_gt (ENat.natCast_lt_top n))
          | coe s =>
              have hs_eq : influencerSwitchTime (fun t ↦ Y t ω) k = (s : ℕ∞) := hs
              have hlt := (hs_eq ▸ influencerSwitchTime_lt_succ (by simp [hs_eq])).trans_le hle
              refine ⟨s, Nat.lt_succ_of_lt (Nat.cast_lt.mp hlt), rfl, ?_⟩
              rw [influencerSwitchTime_succ_coe hs_eq] at hle
              by_contra! hall
              have hge : ((n + 1 : ℕ) : ℕ∞) ≤
                  ⨅ t ∈ {t : ℕ | s < t ∧ Y t ω ≠ Y s ω}, (t : ℕ∞) :=
                le_iInf₂ fun t ht ↦ Nat.cast_le.mpr <| by
                  by_contra htn; exact ht.2 (hall t ⟨ht.1, Nat.le_of_not_gt htn⟩)
              exact not_lt_of_ge (hge.trans hle) (Nat.cast_lt.mpr (Nat.lt_succ_self n))
        · rintro ⟨s, _, hs, t, ⟨hst, htn⟩, hne⟩
          rw [influencerSwitchTime_succ_coe hs]
          exact (iInf₂_le t ⟨hst, hne⟩).trans (Nat.cast_le.mpr htn)
      change MeasurableSet[ℱ n]
        {ω : Ω | enatToWithTop (influencerSwitchTime (fun t ↦ Y t ω) (k + 1)) ≤ WithTop.some n}
      rw [hdecomp]
      refine Finset.measurableSet_biUnion _ fun s hs ↦ ?_
      have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      refine (ℱ.mono hsn _ (ih.measurableSet_eq_of_countable s)).inter
        (Finset.measurableSet_biUnion _ fun t ht ↦ ?_)
      exact (measurableSet_eq_fun (hY.measurable_le (Finset.mem_Ioc.mp ht).2)
        (hY.measurable_le hsn)).compl

/-- Every switching time $\sigma^0_k$ of `weightedInfluencerProcess P c0 f₀ X0` is a stopping time
with respect to `influencerNatFiltration hX0`. -/
theorem isStoppingTime_influencerSwitchTime_weighted {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c0 : Matrix (Fin K) (Fin M₀) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    (hX0 : ∀ s, Measurable (X0 s)) (k : ℕ) :
    IsStoppingTime (influencerNatFiltration hX0)
      (fun ω ↦ enatToWithTop
        (influencerSwitchTime (fun t ↦ weightedInfluencerProcess P c0 f₀ X0 t ω) k)) :=
  isStoppingTime_influencerSwitchTime (adapted_weightedInfluencerProcess P c0 f₀ hX0) k

end SwitchingTimes

/-! ### Piecewise linear trajectories, asymptotic convergence, and herd behavior -/

section PiecewiseLinearDynamics

/-- Piecewise closed-form geometric expression for `linearMkvProcess` across any switching interval
$\llbracket \sigma^0_k, \sigma^0_{k+1} \rrbracket$. -/
theorem linearMkvProcess_eq_of_influencerSwitchTime {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) {k σ t : ℕ}
    (hk : influencerSwitchTime P0 k = (σ : ℕ∞)) (hσt : σ ≤ t)
    (ht : (t : ℕ∞) ≤ influencerSwitchTime P0 (k + 1)) :
    linearMkvProcess (linearPeerMatrix P c f₀) p0 P0 t =
      (linearPeerMatrix P c f₀ ^ (t - σ)).mulVec
          (linearMkvProcess (linearPeerMatrix P c f₀) p0 P0 σ) +
        ((1 - linearPeerMatrix P c f₀ ^ (t - σ)) *
          (1 - linearPeerMatrix P c f₀)⁻¹).mulVec (P0 σ) := by
  let C := linearPeerMatrix P c f₀
  conv_lhs => rw [(Nat.add_sub_of_le hσt).symm]
  rw [linearMkvProcess_add]
  congr 1
  have hconst : (∑ s ∈ Finset.range (t - σ), (C ^ s).mulVec (P0 (σ + (t - σ) - 1 - s))) =
      ∑ s ∈ Finset.range (t - σ), (C ^ s).mulVec (P0 σ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < t - σ := Finset.mem_range.mp hs
    rw [eq_of_influencerSwitchTime_le_of_lt_succ hk (by omega)
      ((Nat.cast_lt.mpr (by omega : σ + (t - σ) - 1 - s < t)).trans_le ht)]
  rw [hconst, ← Matrix.sum_mulVec, geom_sum_linearPeerMatrix_eq hlin (t - σ)]

/-- Matrix barycentric combination form of `linearMkvProcess` between $\sigma^0_k$ and
$\sigma^0_{k+1}$. -/
theorem linearMkvProcess_barycentric_of_influencerSwitchTime
    {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) {k σ t : ℕ}
    (hk : influencerSwitchTime P0 k = (σ : ℕ∞)) (hσt : σ ≤ t)
    (ht : (t : ℕ∞) ≤ influencerSwitchTime P0 (k + 1)) :
    linearMkvProcess (linearPeerMatrix P c f₀) p0 P0 t =
      (linearPeerMatrix P c f₀ ^ (t - σ)).mulVec
          (linearMkvProcess (linearPeerMatrix P c f₀) p0 P0 σ) +
        (1 - linearPeerMatrix P c f₀ ^ (t - σ)).mulVec
          ((1 - linearPeerMatrix P c f₀)⁻¹.mulVec (P0 σ)) := by
  rw [linearMkvProcess_eq_of_influencerSwitchTime hlin p0 P0 hk hσt ht, Matrix.mulVec_mulVec]

/-- Almost sure simultaneous identification of `mkvPublicOpinion` with `linearMkvProcess` at all
discrete times `t : ℕ` under `IsLinearMeanFieldSetup` and synchronized updates `h = 1`. -/
theorem ae_forall_mkvPublicOpinion_eq_linearMkvProcess {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P c c0 (χ 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℕ, mkvPublicOpinion P c χ X0 B t ω =
      linearMkvProcess (linearPeerMatrix P c (χ 0))
        (fun k ↦ P.real {ω' | (χ 0 ω').initOpinion = 1 ∧ (χ 0 ω').community = k})
        (fun s ↦ weightedInfluencerProcess P c0 (χ 0) X0 s ω) t :=
  ae_all_iff.mpr (mkvPublicOpinion_ae_eq_linearMkvProcess hiid hclocks hlin)

/-- Almost sure piecewise closed-form trajectory for `mkvPublicOpinion` across every switching
interval $\llbracket \sigma^0_k, \sigma^0_{k+1} \rrbracket$. -/
theorem mkvPublicOpinion_ae_eq_of_influencerSwitchTime {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P c c0 (χ 0)) :
    ∀ᵐ ω ∂P, ∀ (k σ t : ℕ),
      influencerSwitchTime (fun s ↦ weightedInfluencerProcess P c0 (χ 0) X0 s ω) k = (σ : ℕ∞) →
      σ ≤ t →
      (t : ℕ∞) ≤
        influencerSwitchTime (fun s ↦ weightedInfluencerProcess P c0 (χ 0) X0 s ω) (k + 1) →
      mkvPublicOpinion P c χ X0 B t ω =
        (linearPeerMatrix P c (χ 0) ^ (t - σ)).mulVec (mkvPublicOpinion P c χ X0 B σ ω) +
          ((1 - linearPeerMatrix P c (χ 0) ^ (t - σ)) *
            (1 - linearPeerMatrix P c (χ 0))⁻¹).mulVec
              (weightedInfluencerProcess P c0 (χ 0) X0 σ ω) := by
  filter_upwards [ae_forall_mkvPublicOpinion_eq_linearMkvProcess hiid hclocks hlin] with ω hω
  intro k σ t hk hσt ht
  rw [hω t, hω σ]
  exact linearMkvProcess_eq_of_influencerSwitchTime hlin _ _ hk hσt ht

private lemma continuous_mulVec_left {K : ℕ} (v : Fin K → ℝ) :
    Continuous (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M.mulVec v) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun M : Matrix (Fin K) (Fin K) ℝ ↦ ∑ j : Fin K, M i j * v j
  exact continuous_finsetSum _ fun j _ ↦ (continuous_apply_apply i j).mul continuous_const

/-- Pathwise asymptotic convergence of `linearMkvProcess` to
$(I_K - \mathbf{C})^{-1}\mathbf{P}^0(\sigma)$ whenever $\sigma^0_k = \sigma < \infty$ and
$\sigma^0_{k+1} = +\infty$. -/
theorem tendsto_linearMkvProcess_of_influencerSwitchTime_succ_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {f₀ : Ω → AgentFeatures K M₀} (hlin : IsLinearMeanFieldSetup P c c0 f₀)
    (p0 : Fin K → ℝ) (P0 : ℕ → Fin K → ℝ) {k σ : ℕ}
    (hk : influencerSwitchTime P0 k = (σ : ℕ∞))
    (hk1 : influencerSwitchTime P0 (k + 1) = ⊤) :
    Tendsto (fun t : ℕ ↦ linearMkvProcess (linearPeerMatrix P c f₀) p0 P0 t)
      atTop (𝓝 ((1 - linearPeerMatrix P c f₀)⁻¹.mulVec (P0 σ))) := by
  let C := linearPeerMatrix P c f₀
  change Tendsto (fun t : ℕ ↦ linearMkvProcess C p0 P0 t) atTop (𝓝 ((1 - C)⁻¹.mulVec (P0 σ)))
  rw [← tendsto_add_atTop_iff_nat σ]
  have hformula (d : ℕ) : linearMkvProcess C p0 P0 (d + σ) =
      (C ^ d).mulVec (linearMkvProcess C p0 P0 σ) +
        (1 - C ^ d).mulVec ((1 - C)⁻¹.mulVec (P0 σ)) := by
    simpa only [Nat.add_sub_cancel_right] using
      linearMkvProcess_barycentric_of_influencerSwitchTime hlin p0 P0 hk
        (Nat.le_add_left σ d) (hk1 ▸ le_top)
  simp_rw [hformula]
  have hpow0 : Tendsto (fun d : ℕ ↦ C ^ d) atTop (𝓝 0) :=
    tendsto_linearPeerMatrix_pow_atTop_zero hlin
  have hterm1 : Tendsto (fun d : ℕ ↦ (C ^ d).mulVec (linearMkvProcess C p0 P0 σ))
      atTop (𝓝 0) := by
    have h := (continuous_mulVec_left (linearMkvProcess C p0 P0 σ)).continuousAt.tendsto.comp hpow0
    rwa [Matrix.zero_mulVec] at h
  have hterm2 : Tendsto (fun d : ℕ ↦ (1 - C ^ d).mulVec ((1 - C)⁻¹.mulVec (P0 σ)))
      atTop (𝓝 ((1 - C)⁻¹.mulVec (P0 σ))) := by
    have hsub := (tendsto_const_nhds (x := (1 : Matrix (Fin K) (Fin K) ℝ))).sub hpow0
    rw [sub_zero] at hsub
    have h := (continuous_mulVec_left ((1 - C)⁻¹.mulVec (P0 σ))).continuousAt.tendsto.comp hsub
    rwa [Matrix.one_mulVec] at h
  simpa only [zero_add] using hterm1.add hterm2

/-- Almost sure indicator convergence of `mkvPublicOpinion` on the event
$\{\sigma^0_k < +\infty,\, \sigma^0_{k+1} = +\infty\}$ to
$(I_K - \mathbf{C})^{-1}\mathbf{P}^0(\sigma^0_k)\mathbf{1}_{\{\sigma^0_k < +\infty,\,
\sigma^0_{k+1} = +\infty\}}$. -/
theorem ae_tendsto_mkvPublicOpinion_indicator_of_switch_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Matrix (Fin K) (Fin K) ℝ} {c0 : Matrix (Fin K) (Fin M₀) ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P 1 χ X0 B)
    (hlin : IsLinearMeanFieldSetup P c c0 (χ 0)) (k : ℕ) :
    let τ := fun j ω ↦
      influencerSwitchTime (fun s ↦ weightedInfluencerProcess P c0 (χ 0) X0 s ω) j
    let E : Set Ω := {ω | τ k ω ≠ ⊤ ∧ τ (k + 1) ω = ⊤}
    ∀ᵐ ω ∂P, Tendsto
      (fun t : ℕ ↦ E.indicator (fun ω' ↦ mkvPublicOpinion P c χ X0 B t ω') ω) atTop
      (𝓝 (E.indicator (fun ω' ↦ (1 - linearPeerMatrix P c (χ 0))⁻¹.mulVec
        (weightedInfluencerProcess P c0 (χ 0) X0 (ENat.toNat (τ k ω')) ω')) ω)) := by
  intro τ E
  filter_upwards [ae_forall_mkvPublicOpinion_eq_linearMkvProcess hiid hclocks hlin] with ω hω
  by_cases hE : ω ∈ E
  · simp only [Set.indicator_of_mem hE]
    obtain ⟨hk_ne, hk1_top⟩ := hE
    lift τ k ω to ℕ using hk_ne with σ hσ
    rw [ENat.toNat_natCast]; simp_rw [hω]
    exact tendsto_linearMkvProcess_of_influencerSwitchTime_succ_eq_top hlin _ _ hσ.symm hk1_top
  · simp only [Set.indicator_of_notMem hE]; exact tendsto_const_nhds

/-- Single-community herd-behavior amplification: with zero peer influence (`c = 0`), the
asymptotic multiplier `(1 - c)⁻¹ * p0` equals `p0`, whereas for `0 < c < 1` and `0 < p0` it
strictly exceeds `p0` and increases monotonically with `c`. -/
theorem scalar_herd_amplification_lt {c₁ c₂ p0 : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < 1) (hp0 : 0 < p0) :
    p0 < (1 - c₁)⁻¹ * p0 ∧ (1 - c₁)⁻¹ * p0 ≤ (1 - c₂)⁻¹ * p0 := by
  have h1 : 0 < 1 - c₁ := sub_pos.mpr (hc₁₂.trans_lt hc₂)
  have h2 : 0 < 1 - c₂ := sub_pos.mpr hc₂
  exact ⟨by simpa using mul_lt_mul_of_pos_right (one_lt_inv₀ h1 |>.mpr (by linarith)) hp0,
    mul_le_mul_of_nonneg_right (inv_anti₀ h2 (by linarith)) hp0.le⟩

theorem scalar_herd_amplification_zero (p0 : ℝ) :
    (1 - (0 : ℝ))⁻¹ * p0 = p0 := by norm_num

end PiecewiseLinearDynamics

/-! ### Cyclical fads with early and late adopters -/

section CyclicalFads

/-- Class-level influencer weight matrix
$\bigl(\begin{smallmatrix} 1/2 \\ 1/3 \end{smallmatrix}\bigr)$ for the early/late-adopter fads
model. -/
def fadsInfluencerMatrix : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun k _ ↦ if k = 0 then (1 / 2 : ℝ) else 1 / 3

@[simp, grind =] lemma fadsInfluencerMatrix_apply (k : Fin 2) (m : Fin 1) :
    fadsInfluencerMatrix k m = if k = 0 then 1 / 2 else 1 / 3 := rfl

lemma fadsInfluencerTrajectory_apply (T t : ℕ) (m : Fin 1) :
    fadsInfluencerTrajectory T t m = if (t / T) % 2 = 0 then 1 else 0 := rfl

private lemma measurePreserving_fadsEmb (p₁ : unitInterval) :
    MeasurePreserving (fun q : Fin 2 × ℝ ↦
        (⟨0, q.1, fadsInfluencerWeight q.1, q.2⟩ : AgentFeatures 2 1))
      ((bernoulliMeasure (0 : Fin 2) 1 p₁).prod (TauCeti.Probability.uniformMeasure 0 1))
      (fadsFeatureMeasure p₁) :=
  ⟨AgentFeatures.measurable_mk measurable_const measurable_fst
    ((Measurable.of_discrete (f := fadsInfluencerWeight)).comp measurable_fst) measurable_snd, rfl⟩

/-- Community probabilities under `fadsFeatureMeasure p₁`: early adopters (`0`) have mass `p₁` and
late adopters (`1`) have mass `1 - p₁`. -/
theorem fadsFeatureMeasure_community_probReal (p₁ : unitInterval) (k : Fin 2) :
    (fadsFeatureMeasure p₁).real {ω | ω.community = k} =
      if k = 0 then (p₁ : ℝ) else 1 - (p₁ : ℝ) := by
  have hmp := measurePreserving_fadsEmb p₁
  have hmap : (fadsFeatureMeasure p₁).map AgentFeatures.community =
      bernoulliMeasure (0 : Fin 2) 1 p₁ := by
    rw [← hmp.map_eq, Measure.map_map AgentFeatures.measurable_community hmp.measurable]
    exact measurePreserving_fst.map_eq
  change (fadsFeatureMeasure p₁).real (AgentFeatures.community ⁻¹' {k}) = _
  rw [← map_measureReal_apply AgentFeatures.measurable_community (measurableSet_singleton k), hmap]
  fin_cases k <;> simp

/-- Initial opinion probability under `fadsFeatureMeasure p₁` vanishes for both communities. -/
theorem fadsFeatureMeasure_initOpinion_probReal (p₁ : unitInterval) (k : Fin 2) :
    (fadsFeatureMeasure p₁).real {ω | ω.initOpinion = 1 ∧ ω.community = k} = 0 := by
  have hmp := measurePreserving_fadsEmb p₁
  have hm : MeasurableSet {ω : AgentFeatures 2 1 | ω.initOpinion = 1 ∧ ω.community = k} :=
    (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
      (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
  rw [← hmp.map_eq, map_measureReal_apply hmp.measurable hm]
  have hempty : (fun q : Fin 2 × ℝ ↦
      (⟨0, q.1, fadsInfluencerWeight q.1, q.2⟩ : AgentFeatures 2 1)) ⁻¹'
        {ω | ω.initOpinion = 1 ∧ ω.community = k} = ∅ := by ext q; simp
  rw [hempty, measureReal_empty]

/-- Rescaled peer matrix
$\mathbf{C} = \bigl(\begin{smallmatrix} a & 0 \\ b & b \end{smallmatrix}\bigr)$ with
$a = p_1 / 2$ and $b = (1 - p_1) / 3$ for `fadsFeatureMeasure p₁` and `fadsMatrix`. -/
theorem linearPeerMatrix_fads (p₁ : unitInterval) :
    linearPeerMatrix (fadsFeatureMeasure p₁) fadsMatrix id =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (p₁ : ℝ) / 2 | 0, 1 => 0
        | 1, 0 => (1 - (p₁ : ℝ)) / 3 | 1, 1 => (1 - (p₁ : ℝ)) / 3 := by
  ext i j; rw [linearPeerMatrix_apply]; dsimp only [id]
  rw [fadsFeatureMeasure_community_probReal]; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Rescaled major-influencer matrix
$\mathbf{C}^0 = \bigl(\begin{smallmatrix} a \\ b \end{smallmatrix}\bigr)$ with $a = p_1 / 2$ and
$b = (1 - p_1) / 3$ for `fadsFeatureMeasure p₁`. -/
theorem linearInfluencerMatrix_fads (p₁ : unitInterval) :
    linearInfluencerMatrix (fadsFeatureMeasure p₁) fadsInfluencerMatrix id =
      Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (p₁ : ℝ) / 2 else (1 - (p₁ : ℝ)) / 3 := by
  ext i m; rw [linearInfluencerMatrix_apply]; dsimp only [id]
  rw [fadsFeatureMeasure_community_probReal]; fin_cases i <;> fin_cases m <;> simp <;> ring

private lemma nat_div_eq_of_bounds {T k t : ℕ} (hk : k * T ≤ t) (ht : t < (k + 1) * T) :
    t / T = k := by
  have hT : 0 < T := by nlinarith
  have hdiv := Nat.div_add_mod t T; rw [Nat.mul_comm] at hdiv
  have hmod := Nat.mod_lt t hT
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hmul; omega
  · have hmul := Nat.mul_le_mul_right T (Nat.succ_le_of_lt hgt)
    change (k + 1) * T ≤ (t / T) * T at hmul; omega

/-- For every period `T ≥ 1`, the switching times of `fadsInfluencerTrajectory T` are the exact
multiples `k * T`. -/
theorem influencerSwitchTime_fadsInfluencerTrajectory {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    influencerSwitchTime (fadsInfluencerTrajectory T) k = ((k * T : ℕ) : ℕ∞) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [influencerSwitchTime_succ_eq_coe_iff ih]
      refine ⟨by nlinarith, fun heq ↦ ?_, fun t hkt ht_lt ↦ ?_⟩
      · have hval := congrFun heq 0
        rw [fadsInfluencerTrajectory_apply, fadsInfluencerTrajectory_apply,
          Nat.mul_div_cancel _ hT, Nat.mul_div_cancel _ hT] at hval
        have hmod : (k + 1) % 2 = 0 ↔ ¬k % 2 = 0 := by omega
        by_cases hk2 : k % 2 = 0 <;> simp [hk2, hmod] at hval
      · ext m; rw [fadsInfluencerTrajectory_apply, fadsInfluencerTrajectory_apply,
          nat_div_eq_of_bounds hkt.le ht_lt, Nat.mul_div_cancel _ hT]

/-- For every `p₁ ∈ [0, 1]` and period `T ≥ 1`, the weighted influencer process in the cyclical
fads model switches at the exact multiples `k * T`. -/
theorem influencerSwitchTime_fads_weighted (p₁ : unitInterval) {T : ℕ} (hT : 1 ≤ T)
    (ω : AgentFeatures 2 1) (k : ℕ) :
    influencerSwitchTime
        (fun t ↦ weightedInfluencerProcess (fadsFeatureMeasure p₁) fadsInfluencerMatrix
          id (fun s _ ↦ fadsInfluencerTrajectory T s) t ω) k = ((k * T : ℕ) : ℕ∞) := by
  let g : (Fin 1 → Fin 2) → (Fin 2 → ℝ) := fun x0 ↦
    (linearInfluencerMatrix (fadsFeatureMeasure p₁) fadsInfluencerMatrix id).mulVec
      fun m ↦ opinionVal (x0 m)
  have hg_inj : Function.Injective g := by
    intro x y hxy; ext m; rw [Subsingleton.elim m 0]; by_contra hne
    have hop : opinionVal (x 0) ≠ opinionVal (y 0) := fun heq ↦ hne (Nat.cast_inj.mp heq)
    have h0 : ((p₁ : ℝ) / 2) * opinionVal (x 0) = ((p₁ : ℝ) / 2) * opinionVal (y 0) := by
      simpa [g, linearInfluencerMatrix_fads, Matrix.mulVec, dotProduct] using congrFun hxy 0
    have h1 : ((1 - (p₁ : ℝ)) / 3) * opinionVal (x 0) =
        ((1 - (p₁ : ℝ)) / 3) * opinionVal (y 0) := by
      simpa [g, linearInfluencerMatrix_fads, Matrix.mulVec, dotProduct] using congrFun hxy 1
    have hsum : ((p₁ : ℝ) / 2 + (1 - (p₁ : ℝ)) / 3) * (opinionVal (x 0) - opinionVal (y 0)) = 0 :=
      by linarith
    have hpos : 0 < (p₁ : ℝ) / 2 + (1 - (p₁ : ℝ)) / 3 := by linarith [p₁.2.1, p₁.2.2]
    exact hop (sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hpos.ne'))
  change influencerSwitchTime (fun t ↦ g (fadsInfluencerTrajectory T t)) k = _
  rw [influencerSwitchTime_comp_injective hg_inj, influencerSwitchTime_fadsInfluencerTrajectory hT]

/-- Exact powers of a lower-triangular $2 \times 2$ fads matrix
$\bigl(\begin{smallmatrix} a & 0 \\ b & b \end{smallmatrix}\bigr)$: for every $t \in \mathbb{N}$,
the `(1, 0)` entry is $\sum_{s=0}^{t-1} a^s b^{t-s}$. -/
theorem lowerTriangularFads_pow (a b : ℝ) (t : ℕ) :
    (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a | 0, 1 => 0 | 1, 0 => b | 1, 1 => b) ^ t =
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => a ^ t | 0, 1 => 0
      | 1, 0 => ∑ s ∈ Finset.range t, a ^ s * b ^ (t - s) | 1, 1 => b ^ t := by
  induction t with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ t ih =>
      rw [pow_succ', ih]; ext i j; fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, mul_comm b (a ^ t),
          Finset.mul_sum]
        have hsum : (∑ x ∈ Finset.range t, b * (a ^ x * b ^ (t - x))) =
            ∑ x ∈ Finset.range t, a ^ x * b ^ (t + 1 - x) := Finset.sum_congr rfl fun x hx ↦ by
          have := Finset.mem_range.mp hx; rw [show t + 1 - x = (t - x) + 1 by omega, pow_succ]; ring
        rw [hsum, add_comm]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ']

/-- Exact matrix powers $\mathbf{C}^t$ for the cyclical fads peer matrix
`linearPeerMatrix (fadsFeatureMeasure p₁) fadsMatrix id`. -/
theorem linearPeerMatrix_fads_pow (p₁ : unitInterval) (t : ℕ) :
    linearPeerMatrix (fadsFeatureMeasure p₁) fadsMatrix id ^ t =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => ((p₁ : ℝ) / 2) ^ t | 0, 1 => 0
        | 1, 0 => ∑ s ∈ Finset.range t, ((p₁ : ℝ) / 2) ^ s * ((1 - (p₁ : ℝ)) / 3) ^ (t - s)
        | 1, 1 => ((1 - (p₁ : ℝ)) / 3) ^ t := by
  rw [linearPeerMatrix_fads, lowerTriangularFads_pow]

private lemma fads_weighted_const_on_step (p₁ : unitInterval) {T : ℕ} (hT : 1 ≤ T)
    (ω : AgentFeatures 2 1) (k : ℕ) {t s : ℕ} (ht : t ≤ T) (hs : s ∈ Finset.range t) :
    weightedInfluencerProcess (fadsFeatureMeasure p₁) fadsInfluencerMatrix
        id (fun u _ ↦ fadsInfluencerTrajectory T u) (k * T + t - 1 - s) ω =
      weightedInfluencerProcess (fadsFeatureMeasure p₁) fadsInfluencerMatrix
        id (fun u _ ↦ fadsInfluencerTrajectory T u) (k * T) ω := by
  have hslt : s < t := Finset.mem_range.mp hs
  have hidx_lt : k * T + t - 1 - s < (k + 1) * T := by rw [Nat.add_mul, one_mul]; omega
  exact eq_of_influencerSwitchTime_le_of_lt_succ
    (influencerSwitchTime_fads_weighted p₁ hT ω k) (by omega)
    (influencerSwitchTime_fads_weighted p₁ hT ω (k + 1) ▸ Nat.cast_lt.mpr hidx_lt)

/-- Early-adopter (`0`) piecewise trajectory formula on `σ = k * T`, `t ≤ T` in the cyclical fads
model. -/
theorem fads_linearMkvProcess_early_eq (p₁ : unitInterval) {T : ℕ} (hT : 1 ≤ T)
    (p0 : Fin 2 → ℝ) (ω : AgentFeatures 2 1) (k : ℕ) {t : ℕ} (ht : t ≤ T) :
    let a : ℝ := (p₁ : ℝ) / 2
    let C := linearPeerMatrix (fadsFeatureMeasure p₁) fadsMatrix id
    let P0 := fun s ↦ weightedInfluencerProcess (fadsFeatureMeasure p₁) fadsInfluencerMatrix
      id (fun u _ ↦ fadsInfluencerTrajectory T u) s ω
    linearMkvProcess C p0 P0 (k * T + t) 0 =
      a ^ t * linearMkvProcess C p0 P0 (k * T) 0 +
        ((1 - a ^ t) / (1 - a)) * a * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
  intro a C P0
  have ha_ne : a ≠ 1 := by dsimp only [a]; linarith [p₁.2.2]
  rw [linearMkvProcess_add]
  have hP0_val : P0 (k * T) 0 = a * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
    simp [P0, weightedInfluencerProcess_def, linearInfluencerMatrix_fads, Matrix.mulVec,
      dotProduct, a]
  have hfirst : ((C ^ t).mulVec (linearMkvProcess C p0 P0 (k * T))) 0 =
      a ^ t * linearMkvProcess C p0 P0 (k * T) 0 := by
    simp [C, linearPeerMatrix_fads_pow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a]
  have hsecond : (∑ s ∈ Finset.range t, (C ^ s).mulVec (P0 (k * T + t - 1 - s))) 0 =
      ((1 - a ^ t) / (1 - a)) * a * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
    rw [Finset.sum_apply]
    have hcongr : (∑ s ∈ Finset.range t, ((C ^ s).mulVec (P0 (k * T + t - 1 - s))) 0) =
        (∑ s ∈ Finset.range t, a ^ s) *
          (a * opinionVal (fadsInfluencerTrajectory T (k * T) 0)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [show P0 (k * T + t - 1 - s) = P0 (k * T) from fads_weighted_const_on_step p₁ hT ω k ht hs]
      simp [C, linearPeerMatrix_fads_pow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP0_val, a]
    rw [hcongr, geom_sum_eq ha_ne, ← neg_sub 1 a, ← neg_sub 1 (a ^ t), neg_div_neg_eq, mul_assoc]
  simp only [Pi.add_apply, hfirst, hsecond]

/-- Late-adopter (`1`) piecewise trajectory formula on `σ = k * T`, `t ≤ T` in the cyclical fads
model, including the cross-community early-to-late cascade sum. -/
theorem fads_linearMkvProcess_late_eq (p₁ : unitInterval) {T : ℕ} (hT : 1 ≤ T)
    (p0 : Fin 2 → ℝ) (ω : AgentFeatures 2 1) (k : ℕ) {t : ℕ} (ht : t ≤ T) :
    let a : ℝ := (p₁ : ℝ) / 2
    let b : ℝ := (1 - (p₁ : ℝ)) / 3
    let C := linearPeerMatrix (fadsFeatureMeasure p₁) fadsMatrix id
    let P0 := fun s ↦ weightedInfluencerProcess (fadsFeatureMeasure p₁) fadsInfluencerMatrix
      id (fun u _ ↦ fadsInfluencerTrajectory T u) s ω
    linearMkvProcess C p0 P0 (k * T + t) 1 =
      (∑ s ∈ Finset.range t, a ^ s * b ^ (t - s)) * linearMkvProcess C p0 P0 (k * T) 0 +
        b ^ t * linearMkvProcess C p0 P0 (k * T) 1 +
        ((1 - b ^ t) / (1 - b) +
          a * ∑ s ∈ Finset.range t, ∑ r ∈ Finset.range s, a ^ r * b ^ (s - 1 - r)) *
          b * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
  intro a b C P0
  have hb_ne : b ≠ 1 := by dsimp only [b]; linarith [p₁.2.1]
  rw [linearMkvProcess_add]
  have hP0_0 : P0 (k * T) 0 = a * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
    simp [P0, weightedInfluencerProcess_def, linearInfluencerMatrix_fads, Matrix.mulVec,
      dotProduct, a]
  have hP0_1 : P0 (k * T) 1 = b * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
    simp [P0, weightedInfluencerProcess_def, linearInfluencerMatrix_fads, Matrix.mulVec,
      dotProduct, b]
  have hfirst : ((C ^ t).mulVec (linearMkvProcess C p0 P0 (k * T))) 1 =
      (∑ s ∈ Finset.range t, a ^ s * b ^ (t - s)) * linearMkvProcess C p0 P0 (k * T) 0 +
        b ^ t * linearMkvProcess C p0 P0 (k * T) 1 := by
    simp [C, linearPeerMatrix_fads_pow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]
  have hsecond : (∑ s ∈ Finset.range t, (C ^ s).mulVec (P0 (k * T + t - 1 - s))) 1 =
      ((1 - b ^ t) / (1 - b) +
        a * ∑ s ∈ Finset.range t, ∑ r ∈ Finset.range s, a ^ r * b ^ (s - 1 - r)) *
        b * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
    rw [Finset.sum_apply]
    have hterm (s : ℕ) (hs : s ∈ Finset.range t) :
        ((C ^ s).mulVec (P0 (k * T + t - 1 - s))) 1 =
          (b ^ s + a * ∑ r ∈ Finset.range s, a ^ r * b ^ (s - 1 - r)) *
            b * opinionVal (fadsInfluencerTrajectory T (k * T) 0) := by
      rw [show P0 (k * T + t - 1 - s) = P0 (k * T) from fads_weighted_const_on_step p₁ hT ω k ht hs]
      simp only [C, linearPeerMatrix_fads_pow, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, hP0_0, hP0_1]
      have hfac : (∑ r ∈ Finset.range s, a ^ r * b ^ (s - r)) =
          (∑ r ∈ Finset.range s, a ^ r * b ^ (s - 1 - r)) * b := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have := Finset.mem_range.mp hr; rw [show s - r = (s - 1 - r) + 1 by omega, pow_succ]; ring
      change (∑ r ∈ Finset.range s, a ^ r * b ^ (s - r)) *
          (a * opinionVal (fadsInfluencerTrajectory T (k * T) 0)) +
          b ^ s * (b * opinionVal (fadsInfluencerTrajectory T (k * T) 0)) = _
      rw [hfac]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, geom_sum_eq hb_ne,
      ← neg_sub 1 b, ← neg_sub 1 (b ^ t), neg_div_neg_eq]
  rw [Pi.add_apply, hfirst, hsecond, add_assoc]

/-- Concrete counterexample on `fadsFeatureMeasure (1/2)` and `fadsMatrix` at `t = 1`: the `(1, 0)`
entry of $\mathbf{C}^1$ equals $1/6$, whereas the shifted sum $\sum_{k=1}^1 a^k b^{1-k}$ equals
$1/4$. -/
theorem fads_peerMatrix_pow_one_erratum :
    let p₁ : unitInterval := ⟨1 / 2, by norm_num⟩
    let a : ℝ := (p₁ : ℝ) / 2
    let b : ℝ := (1 - (p₁ : ℝ)) / 3
    let C := linearPeerMatrix (fadsFeatureMeasure p₁) fadsMatrix id
    (C ^ 1) 1 0 = 1 / 6 ∧ (∑ k ∈ Finset.Icc 1 1, a ^ k * b ^ (1 - k)) = 1 / 4 ∧
      (C ^ 1) 1 0 ≠ ∑ k ∈ Finset.Icc 1 1, a ^ k * b ^ (1 - k) := by
  intro p₁ a b C
  have hC : (C ^ 1) 1 0 = 1 / 6 := by rw [linearPeerMatrix_fads_pow]; norm_num [p₁]
  have hsum : (∑ k ∈ Finset.Icc 1 1, a ^ k * b ^ (1 - k)) = 1 / 4 := by norm_num [a, b, p₁]
  exact ⟨hC, hsum, by rw [hC, hsum]; norm_num⟩

/-- Concrete counterexample on `fadsFeatureMeasure (1/2)` and `fadsInfluencerTrajectory 3` starting
from the standing zero initial opinion `p0 = 0` at `σ = 0`, `t = 2 < T = 3`: the actual
late-adopter proportion is $P_2(2) = 17/72$, whereas omitting the cross-community early-to-late
cascade term yields $7/36 = 14/72 \neq 17/72$. -/
theorem fads_linearMkvProcess_step_two_erratum :
    let p₁ : unitInterval := ⟨1 / 2, by norm_num⟩
    let a : ℝ := (p₁ : ℝ) / 2
    let b : ℝ := (1 - (p₁ : ℝ)) / 3
    let C := linearPeerMatrix (fadsFeatureMeasure p₁) fadsMatrix id
    let ω₀ : AgentFeatures 2 1 := ⟨0, 0, fadsInfluencerWeight 0, 0⟩
    let P0 := fun s ↦ weightedInfluencerProcess (fadsFeatureMeasure p₁) fadsInfluencerMatrix
      id (fun u _ ↦ fadsInfluencerTrajectory 3 u) s ω₀
    let p0 : Fin 2 → ℝ := fun k ↦
      (fadsFeatureMeasure p₁).real {ω | ω.initOpinion = 1 ∧ ω.community = k}
    let omittedFormula : ℝ :=
      (∑ s ∈ Finset.Icc 1 2, a ^ s * b ^ (2 - s)) * linearMkvProcess C p0 P0 0 0 +
        b ^ 2 * linearMkvProcess C p0 P0 0 1 +
        ((1 - b ^ 2) / (1 - b)) * b * opinionVal (fadsInfluencerTrajectory 3 0 0)
    linearMkvProcess C p0 P0 2 1 = 17 / 72 ∧ omittedFormula = 7 / 36 ∧
      linearMkvProcess C p0 P0 2 1 ≠ omittedFormula := by
  intro p₁ a b C ω₀ P0 p0 omittedFormula
  have hp0 : p0 = 0 := by ext k; exact fadsFeatureMeasure_initOpinion_probReal p₁ k
  have hact : linearMkvProcess C p0 P0 2 1 = 17 / 72 := by
    have h := fads_linearMkvProcess_late_eq p₁ (T := 3) (by omega) p0 ω₀ 0 (t := 2) (by omega)
    simp only [zero_mul, zero_add] at h
    rw [h, hp0, fadsInfluencerTrajectory_apply]; norm_num [Finset.sum_range_succ, p₁]
  have homit : omittedFormula = 7 / 36 := by
    dsimp only [omittedFormula]
    rw [hp0, fadsInfluencerTrajectory_apply, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    norm_num [a, b, p₁]
  exact ⟨hact, homit, by rw [hact, homit]; norm_num⟩

end CyclicalFads

end Papers.arxiv_2306_16553
