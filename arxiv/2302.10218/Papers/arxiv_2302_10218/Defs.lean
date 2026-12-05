module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: María del Pilar Romero de la Rosa,
"On lacunary statistical convergence and lacunary strong Cesàro convergence by moduli",
arXiv:2302.10218 (v1), https://arxiv.org/abs/2302.10218v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.SequenceSpace.Summability.LacunaryCesaro
public import PaperLib.Analysis.SequenceSpace.Summability.ModulusFunction

import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Lacunary Modulus Density, Convergence Spaces, and $\theta$-Compatible Moduli

This module formalizes the foundational definitions, asymptotic dilation quantities, and benchmark
examples from Section 2 of María del Pilar Romero de la Rosa, *"On lacunary statistical convergence
and lacunary strong Cesàro convergence by moduli"* (`arXiv:2302.10218v1`).

Given a lacunary index sequence $\theta = (k_r)_{r \ge 0}$ with step lengths
$h_r = k_{r+1} - k_r \to \infty$ and blocks $I_r = (k_r, k_{r+1}] \cap \mathbb{N}$, together with a
Nakano–Maddox modulus function $f : \mathbb{R} \to \mathbb{R}$, we formalize (inside
`namespace Papers.arxiv_2302_10218`):
- finite block-counting `Papers.arxiv_2302_10218.natBlockCount` via `Set.indicator` (avoiding
  decidability binders on subset predicates) and the natural-subset density predicates $d_\theta(A)$
  (`Papers.arxiv_2302_10218.HasLacunaryDensity`), $d_f(A)$
  (`Papers.arxiv_2302_10218.HasModulusDensity`), and $d_{f,\theta}(A)$
  (`Papers.arxiv_2302_10218.HasLacunaryModulusDensity`);
- lacunary $f$-statistical convergence (`Papers.arxiv_2302_10218.TendstoLacunaryModulusStat`) and
  its sequence space $S_\theta^f(X)$ (`Papers.arxiv_2302_10218.lacunaryModulusStatSpace`),
  alongside lacunary $f$-strong Cesàro convergence
  (`Papers.arxiv_2302_10218.TendstoLacunaryModulusCesaro`) and its sequence space $N_\theta^f(X)$
  (`Papers.arxiv_2302_10218.lacunaryModulusCesaroSpace`);
- the lacunary upper asymptotic dilation ratio
  $\varphi_\theta(\varepsilon) := \limsup_{t \to \infty} f(h_t \varepsilon) / f(h_t)$
  (`Papers.arxiv_2302_10218.lacunaryModulusRatioLimsup`), its boundedness and monotonicity
  properties, and $\theta$-compatibility
  $\lim_{\varepsilon \to 0^+} \varphi_\theta(\varepsilon) = 0$
  (`Papers.arxiv_2302_10218.IsThetaCompatibleModulus`);
- eventual and negation characterizations of $\theta$-compatibility, automatic unboundedness of
  $\theta$-compatible moduli, the implication from compatibility to $\theta$-compatibility, and
  the $\theta$-compatibility / $\theta$-non-compatibility of the five benchmark modulus families.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2302_10218`:

* **Block counting and natural-subset densities**:
  `natBlockCount`, `natBlockCount_eq_card_filter`, `HasLacunaryDensity`, `HasModulusDensity`,
  `HasLacunaryModulusDensity`, `hasLacunaryModulusDensity_id_iff`.
* **Lacunary $f$-statistical and $f$-strong Cesàro convergence**:
  `TendstoLacunaryModulusStat`, `tendstoLacunaryModulusStat_iff_hasLacunaryModulusDensity`,
  `lacunaryModulusStatSpace`, `lacunaryModulusStatSpace_id`,
  `TendstoLacunaryModulusCesaro`, `lacunaryModulusCesaroSpace`, `lacunaryModulusCesaroSpace_id`.
* **Compatible moduli and benchmark examples**:
  `modulusRatioLimsup_eq_limsup`, `isCompatibleModulus_iff_ratioLimsup`,
  `isModulus_rpow_add_rpow`, `isCompatible_rpow_add_rpow`,
  `isModulus_rpow_add_log_add_one`, `isCompatible_rpow_add_log_add_one`,
  `isModulus_add_log_add_one`, `isCompatible_add_log_add_one`,
  `isModulus_add_div_add_one`, `isCompatible_add_div_add_one`,
  `isModulus_log_add_one`, `not_isCompatible_log_add_one`,
  `isModulus_lambertW`, `not_isCompatible_lambertW`,
  `tendsto_x_add_log_ratio`, `tendsto_log_add_one_ratio`.
* **Lacunary dilation ratio $\varphi_\theta$ and $\theta$-compatible moduli**:
  `lacunaryModulusRatioLimsup`, `lacunaryModulusRatioLimsup_le_modulusRatioLimsup`,
  `IsThetaCompatibleModulus`, `isThetaCompatibleModulus_iff_eventually`,
  `exists_pos_lt_lacunaryModulusRatioLimsup_of_not_thetaCompatible`,
  `isUnboundedModulus_of_isThetaCompatibleModulus`,
  `isThetaCompatibleModulus_of_isCompatibleModulus`.
* **Benchmark $\theta$-compatible and non-$\theta$-compatible moduli**:
  `isThetaCompatibleModulus_id`, `isThetaCompatibleModulus_rpow`,
  `isThetaCompatibleModulus_rpow_add_rpow`, `isThetaCompatibleModulus_rpow_add_log_add_one`,
  `isThetaCompatibleModulus_add_div_add_one`, `lacunaryModulusRatioLimsup_log_add_one`,
  `not_isThetaCompatibleModulus_log_add_one`, `lacunaryModulusRatioLimsup_lambertW`,
  `not_isThetaCompatibleModulus_lambertW`.

## Source correspondence

* `main.tex` (`arXiv:2302.10218v1`, Section 2 `\label{main}`):
  - Preliminaries on densities $d_\theta$, $d_f$, and $d_{f,\theta}$ (`main.tex` lines 112–116,
    132–136, 143–147): `natBlockCount`, `HasLacunaryDensity`, `HasModulusDensity`,
    `HasLacunaryModulusDensity`, `TendstoLacunaryModulusStat`, `lacunaryModulusStatSpace`,
    `tendstoLacunaryModulusStat_iff_hasLacunaryModulusDensity`,
    `tendstoLacunaryStat_iff_hasLacunaryDensity`, `tendstoStat_iff_hasModulusDensity_id`.
  - Definition 2.1 (`main.tex` lines 151–156): `TendstoLacunaryModulusCesaro`,
    `lacunaryModulusCesaroSpace`.
  - Definition 2.2 (`\label{compatible}`, `main.tex` lines 160–164): imported from
    `PaperLib.Analysis.Summability.ModulusFunction` (`SequenceSpace.modulusRatioLimsup`,
    `SequenceSpace.IsCompatibleModulus`) and recalled via `modulusRatioLimsup_eq_limsup` and
    `isCompatibleModulus_iff_ratioLimsup`.
  - Remark 2.3 (`main.tex` lines 173–182): recalled via `isModulus_rpow_add_rpow`,
    `isCompatible_rpow_add_rpow`, `isModulus_rpow_add_log_add_one`,
    `isCompatible_rpow_add_log_add_one`, `isModulus_add_log_add_one`,
    `isCompatible_add_log_add_one`, `isModulus_add_div_add_one`,
    `isCompatible_add_div_add_one`, `isModulus_log_add_one`, `not_isCompatible_log_add_one`,
    `isModulus_lambertW`, `not_isCompatible_lambertW`, `tendsto_x_add_log_ratio`,
    `tendsto_log_add_one_ratio` (together with their $\theta$-compatibility counterparts
    `isThetaCompatibleModulus_rpow_add_rpow`, `isThetaCompatibleModulus_rpow_add_log_add_one`,
    `isThetaCompatibleModulus_add_div_add_one`, `lacunaryModulusRatioLimsup_log_add_one`,
    `not_isThetaCompatibleModulus_log_add_one`, `lacunaryModulusRatioLimsup_lambertW`,
    `not_isThetaCompatibleModulus_lambertW`).
  - Definition 2.4 (`\label{thetacompatible}`, `main.tex` lines 186–190) and uniform positive
    lower bound under non-$\theta$-compatibility (`\label{reciproco}` proof, line 300):
    `lacunaryModulusRatioLimsup`, `IsThetaCompatibleModulus`,
    `isThetaCompatibleModulus_iff_eventually`,
    `exists_pos_lt_lacunaryModulusRatioLimsup_of_not_thetaCompatible`,
    `isUnboundedModulus_of_isThetaCompatibleModulus`,
    `isThetaCompatibleModulus_of_isCompatibleModulus`.
-/

public section

open Filter Finset Set PaperLib.SequenceSpace
open scoped Topology

namespace Papers.arxiv_2302_10218

/-! ### Finite block counting and modulated subset densities -/

/-- Number of elements of a subset $A \subseteq \mathbb{N}$ lying inside a finite set
$s : \mathrm{Finset}\ \mathbb{N}$, defined via `Set.indicator` so no `DecidablePred` instance on
$A$ is required. -/
noncomputable def natBlockCount (s : Finset ℕ) (A : Set ℕ) : ℕ :=
  ∑ k ∈ s, A.indicator (1 : ℕ → ℕ) k

/-- Definitional unfolding of `Papers.arxiv_2302_10218.natBlockCount`. -/
theorem natBlockCount_def (s : Finset ℕ) (A : Set ℕ) :
    natBlockCount s A = ∑ k ∈ s, A.indicator (1 : ℕ → ℕ) k := by
  rw [natBlockCount]

@[simp, grind =]
theorem natBlockCount_empty (A : Set ℕ) : natBlockCount ∅ A = 0 := by
  simp [natBlockCount_def]

/-- The block count of any subset $A \subseteq \mathbb{N}$ inside $s$ is at most `#s`. -/
theorem natBlockCount_le_card (s : Finset ℕ) (A : Set ℕ) :
    natBlockCount s A ≤ s.card := by
  rw [natBlockCount_def, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k ∈ A <;> simp [hk]

/-- Monotonicity of `Papers.arxiv_2302_10218.natBlockCount` in both the finite window and the
subset. -/
theorem natBlockCount_mono {s₁ s₂ : Finset ℕ} {A₁ A₂ : Set ℕ}
    (hs : s₁ ⊆ s₂) (hA : A₁ ⊆ A₂) :
    natBlockCount s₁ A₁ ≤ natBlockCount s₂ A₂ := by
  rw [natBlockCount_def, natBlockCount_def]
  calc ∑ k ∈ s₁, A₁.indicator (1 : ℕ → ℕ) k
      ≤ ∑ k ∈ s₁, A₂.indicator (1 : ℕ → ℕ) k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k ∈ A₁
        · simp [hk, hA hk]
        · simp [hk]
    _ ≤ ∑ k ∈ s₂, A₂.indicator (1 : ℕ → ℕ) k :=
        Finset.sum_le_sum_of_subset hs

/-- Bridge from `Papers.arxiv_2302_10218.natBlockCount` to `(s.filter (· ∈ A)).card` when
membership in $A$ is decidable. -/
@[simp]
theorem natBlockCount_eq_card_filter (s : Finset ℕ) (A : Set ℕ) [DecidablePred (· ∈ A)] :
    natBlockCount s A = (s.filter (· ∈ A)).card := by
  rw [natBlockCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ A <;> simp [hk]

/-- Lacunary density $d_\theta(A) = d$: the block proportions
$\#(I_r \cap A) / h_r$ converge to $d \in \mathbb{R}$ as $r \to \infty$. -/
def HasLacunaryDensity (θ : ℕ → ℕ) (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun r : ℕ ↦ (natBlockCount (lacunaryInterval θ r) A : ℝ) / (lacunaryStep θ r : ℝ))
    atTop (𝓝 d)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.HasLacunaryDensity`. -/
theorem hasLacunaryDensity_def (θ : ℕ → ℕ) (A : Set ℕ) (d : ℝ) :
    HasLacunaryDensity θ A d ↔
      Tendsto (fun r : ℕ ↦ (natBlockCount (lacunaryInterval θ r) A : ℝ) / (lacunaryStep θ r : ℝ))
        atTop (𝓝 d) :=
  Iff.rfl

@[grind =]
theorem hasLacunaryDensity_iff {θ : ℕ → ℕ} {A : Set ℕ} {d : ℝ} :
    HasLacunaryDensity θ A d ↔
      Tendsto (fun r : ℕ ↦ (natBlockCount (lacunaryInterval θ r) A : ℝ) / (lacunaryStep θ r : ℝ))
        atTop (𝓝 d) :=
  Iff.rfl

/-- Modulated natural density $d_f(A) = d$ (Aizpuru–Listán-García–Rambla-Barreno): the modulated
proportions $f(\#\{1 \le k \le n : k \in A\}) / f(n)$ converge to $d \in \mathbb{R}$ as
$n \to \infty$. -/
def HasModulusDensity (f : ℝ → ℝ) (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ f (natBlockCount (Finset.Icc 1 n) A : ℝ) / f (n : ℝ)) atTop (𝓝 d)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.HasModulusDensity`. -/
theorem hasModulusDensity_def (f : ℝ → ℝ) (A : Set ℕ) (d : ℝ) :
    HasModulusDensity f A d ↔
      Tendsto (fun n : ℕ ↦ f (natBlockCount (Finset.Icc 1 n) A : ℝ) / f (n : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

@[grind =]
theorem hasModulusDensity_iff {f : ℝ → ℝ} {A : Set ℕ} {d : ℝ} :
    HasModulusDensity f A d ↔
      Tendsto (fun n : ℕ ↦ f (natBlockCount (Finset.Icc 1 n) A : ℝ) / f (n : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

/-- Lacunary $f$-density $d_{f,\theta}(A) = d$ (Bhardwaj–Dhawan): the modulated block proportions
$f(\#(I_t \cap A)) / f(h_t)$ converge to $d \in \mathbb{R}$ as $t \to \infty$. -/
def HasLacunaryModulusDensity (f : ℝ → ℝ) (θ : ℕ → ℕ) (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun t : ℕ ↦
    f (natBlockCount (lacunaryInterval θ t) A : ℝ) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 d)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.HasLacunaryModulusDensity`. -/
theorem hasLacunaryModulusDensity_def (f : ℝ → ℝ) (θ : ℕ → ℕ) (A : Set ℕ) (d : ℝ) :
    HasLacunaryModulusDensity f θ A d ↔
      Tendsto (fun t : ℕ ↦
        f (natBlockCount (lacunaryInterval θ t) A : ℝ) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

@[grind =]
theorem hasLacunaryModulusDensity_iff {f : ℝ → ℝ} {θ : ℕ → ℕ} {A : Set ℕ} {d : ℝ} :
    HasLacunaryModulusDensity f θ A d ↔
      Tendsto (fun t : ℕ ↦
        f (natBlockCount (lacunaryInterval θ t) A : ℝ) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

/-- For the identity modulus $u \mapsto u$, lacunary $f$-density coincides with ordinary lacunary
density $d_\theta$. -/
@[simp]
theorem hasLacunaryModulusDensity_id_iff {θ : ℕ → ℕ} {A : Set ℕ} {d : ℝ} :
    HasLacunaryModulusDensity (fun u : ℝ ↦ u) θ A d ↔ HasLacunaryDensity θ A d :=
  Iff.rfl

/-! ### Lacunary $f$-statistical and lacunary $f$-strong Cesàro convergence -/

section ConvergenceSpaces

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Classical statistical convergence to $L$ is equivalent to every $\varepsilon$-deviation set
having identity-modulus density zero. -/
theorem tendstoStat_iff_hasModulusDensity_id {x : ℕ → X} {L : X} :
    TendstoStat x L ↔ ∀ ε > 0, HasModulusDensity (fun u : ℝ ↦ u) {k : ℕ | ε < ‖x k - L‖} 0 := by
  simp only [tendstoStat_iff, hasModulusDensity_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcard : ∀ n : ℕ, natBlockCount (Finset.Icc 1 n) {k : ℕ | ε < ‖x k - L‖} =
      ((Finset.Icc 1 n).filter (fun k ↦ ε < ‖x k - L‖)).card := fun n ↦ by
    simpa only [Set.mem_ofPred_eq] using
      natBlockCount_eq_card_filter (Finset.Icc 1 n) {k : ℕ | ε < ‖x k - L‖}
  simp only [hcard]

/-- Lacunary statistical convergence to $L$ along $\theta$ is equivalent to every
$\varepsilon$-deviation set having lacunary $\theta$-density zero. -/
theorem tendstoLacunaryStat_iff_hasLacunaryDensity {θ : ℕ → ℕ} {x : ℕ → X} {L : X} :
    TendstoLacunaryStat θ x L ↔ ∀ ε > 0, HasLacunaryDensity θ {k : ℕ | ε < ‖x k - L‖} 0 := by
  simp only [tendstoLacunaryStat_iff, hasLacunaryDensity_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcard : ∀ r : ℕ, natBlockCount (lacunaryInterval θ r) {k : ℕ | ε < ‖x k - L‖} =
      ((lacunaryInterval θ r).filter (fun k ↦ ε < ‖x k - L‖)).card := fun r ↦ by
    simpa only [Set.mem_ofPred_eq] using
      natBlockCount_eq_card_filter (lacunaryInterval θ r) {k : ℕ | ε < ‖x k - L‖}
  simp only [hcard]

/-- A sequence $x : \mathbb{N} \to X$ is lacunary $f$-statistically convergent to $L \in X$ along
$\theta$ if for every $\varepsilon > 0$,
$\lim_{t \to \infty} f(\#\{k \in I_t : \|x_k - L\| > \varepsilon\}) / f(h_t) = 0$. -/
def TendstoLacunaryModulusStat (f : ℝ → ℝ) (θ : ℕ → ℕ) (x : ℕ → X) (L : X) : Prop :=
  ∀ ε > 0, Tendsto (fun t : ℕ ↦
    f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) /
      f (lacunaryStep θ t : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.TendstoLacunaryModulusStat`. -/
theorem tendstoLacunaryModulusStat_def (f : ℝ → ℝ) (θ : ℕ → ℕ) (x : ℕ → X) (L : X) :
    TendstoLacunaryModulusStat f θ x L ↔
      ∀ ε > 0, Tendsto (fun t : ℕ ↦
        f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) /
          f (lacunaryStep θ t : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

@[grind =]
theorem tendstoLacunaryModulusStat_iff {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X} :
    TendstoLacunaryModulusStat f θ x L ↔
      ∀ ε > 0, Tendsto (fun t : ℕ ↦
        f (((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L‖)).card : ℝ) /
          f (lacunaryStep θ t : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- Lacunary $f$-statistical convergence to $L$ is equivalent to every $\varepsilon$-deviation set
$\{k \in \mathbb{N} : \|x_k - L\| > \varepsilon\}$ having lacunary $f$-density zero. -/
theorem tendstoLacunaryModulusStat_iff_hasLacunaryModulusDensity
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X} :
    TendstoLacunaryModulusStat f θ x L ↔
      ∀ ε > 0, HasLacunaryModulusDensity f θ {k : ℕ | ε < ‖x k - L‖} 0 := by
  simp only [tendstoLacunaryModulusStat_iff, hasLacunaryModulusDensity_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hcard : ∀ t : ℕ, natBlockCount (lacunaryInterval θ t) {k : ℕ | ε < ‖x k - L‖} =
      ((lacunaryInterval θ t).filter (fun k ↦ ε < ‖x k - L‖)).card := fun t ↦ by
    simpa only [Set.mem_ofPred_eq] using
      natBlockCount_eq_card_filter (lacunaryInterval θ t) {k : ℕ | ε < ‖x k - L‖}
  simp only [hcard]

/-- For the identity modulus $u \mapsto u$, lacunary $f$-statistical convergence coincides with
lacunary statistical convergence. -/
@[simp]
theorem tendstoLacunaryModulusStat_id_iff {θ : ℕ → ℕ} {x : ℕ → X} {L : X} :
    TendstoLacunaryModulusStat (fun u : ℝ ↦ u) θ x L ↔ TendstoLacunaryStat θ x L := by
  rw [tendstoLacunaryModulusStat_iff, tendstoLacunaryStat_iff]

/-- A constant sequence $k \mapsto L$ is lacunary $f$-statistically convergent to $L$ for every
modulus function $f$. -/
theorem tendstoLacunaryModulusStat_const {f : ℝ → ℝ} (hf : IsModulusFunction f)
    (θ : ℕ → ℕ) (L : X) :
    TendstoLacunaryModulusStat f θ (fun _ ↦ L) L := by
  intro ε hε
  have hzero : ∀ t : ℕ,
      f (((lacunaryInterval θ t).filter (fun _ ↦ ε < ‖L - L‖)).card : ℝ) /
        f (lacunaryStep θ t : ℝ) = 0 := fun t ↦ by
    have hempty : (lacunaryInterval θ t).filter (fun _ ↦ ε < ‖L - L‖) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro _ _
      simp [hε.le]
    rw [hempty, Finset.card_empty, Nat.cast_zero, hf.map_zero, zero_div]
  simpa only [hzero] using (tendsto_const_nhds (x := (0 : ℝ)))

/-- A sequence $x : \mathbb{N} \to X$ is lacunary $f$-strong Cesàro convergent to $L \in X$ along
$\theta$ if $\lim_{t \to \infty} f(\sum_{k \in I_t} \|x_k - L\|) / f(h_t) = 0$. -/
def TendstoLacunaryModulusCesaro (f : ℝ → ℝ) (θ : ℕ → ℕ) (x : ℕ → X) (L : X) : Prop :=
  Tendsto (fun t : ℕ ↦
    f (∑ k ∈ lacunaryInterval θ t, ‖x k - L‖) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.TendstoLacunaryModulusCesaro`. -/
theorem tendstoLacunaryModulusCesaro_def (f : ℝ → ℝ) (θ : ℕ → ℕ) (x : ℕ → X) (L : X) :
    TendstoLacunaryModulusCesaro f θ x L ↔
      Tendsto (fun t : ℕ ↦
        f (∑ k ∈ lacunaryInterval θ t, ‖x k - L‖) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

@[grind =]
theorem tendstoLacunaryModulusCesaro_iff {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} {L : X} :
    TendstoLacunaryModulusCesaro f θ x L ↔
      Tendsto (fun t : ℕ ↦
        f (∑ k ∈ lacunaryInterval θ t, ‖x k - L‖) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 0) :=
  Iff.rfl

/-- For the identity modulus $u \mapsto u$, lacunary $f$-strong Cesàro convergence coincides with
strong lacunary Cesàro convergence. -/
@[simp]
theorem tendstoLacunaryModulusCesaro_id_iff {θ : ℕ → ℕ} {x : ℕ → X} {L : X} :
    TendstoLacunaryModulusCesaro (fun u : ℝ ↦ u) θ x L ↔ TendstoLacunaryCesaro θ x L := by
  rw [tendstoLacunaryModulusCesaro_iff, tendstoLacunaryCesaro_iff]

/-- A constant sequence $k \mapsto L$ is lacunary $f$-strong Cesàro convergent to $L$ for every
modulus function $f$. -/
theorem tendstoLacunaryModulusCesaro_const {f : ℝ → ℝ} (hf : IsModulusFunction f)
    (θ : ℕ → ℕ) (L : X) :
    TendstoLacunaryModulusCesaro f θ (fun _ ↦ L) L := by
  rw [tendstoLacunaryModulusCesaro_def]
  have hzero : ∀ t : ℕ,
      f (∑ _k ∈ lacunaryInterval θ t, ‖L - L‖) / f (lacunaryStep θ t : ℝ) = 0 := fun t ↦ by
    simp [hf.map_zero]
  simpa only [hzero] using (tendsto_const_nhds (x := (0 : ℝ)))

end ConvergenceSpaces

/-- The sequence space $S_\theta^f(X)$ of lacunary $f$-statistically convergent sequences in a
seminormed abelian group $X$. -/
def lacunaryModulusStatSpace (f : ℝ → ℝ) (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    Set (ℕ → X) :=
  {x | ∃ L, TendstoLacunaryModulusStat f θ x L}

/-- Definitional unfolding of `Papers.arxiv_2302_10218.lacunaryModulusStatSpace`. -/
theorem lacunaryModulusStatSpace_def (f : ℝ → ℝ) (θ : ℕ → ℕ) (X : Type*)
    [SeminormedAddCommGroup X] :
    lacunaryModulusStatSpace f θ X = {x | ∃ L, TendstoLacunaryModulusStat f θ x L} := by
  rw [lacunaryModulusStatSpace]

@[simp, grind =]
theorem mem_lacunaryModulusStatSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} :
    x ∈ lacunaryModulusStatSpace f θ X ↔ ∃ L, TendstoLacunaryModulusStat f θ x L :=
  Iff.rfl

/-- For the identity modulus $u \mapsto u$, $S_\theta^f(X) = S_\theta(X)$. -/
@[simp]
theorem lacunaryModulusStatSpace_id (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    lacunaryModulusStatSpace (fun u : ℝ ↦ u) θ X = lacunaryStatSpace θ X := by
  ext x
  simp [lacunaryStatSpace_def]

/-- The sequence space $N_\theta^f(X)$ of lacunary $f$-strong Cesàro convergent sequences in a
seminormed abelian group $X$. -/
def lacunaryModulusCesaroSpace (f : ℝ → ℝ) (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    Set (ℕ → X) :=
  {x | ∃ L, TendstoLacunaryModulusCesaro f θ x L}

/-- Definitional unfolding of `Papers.arxiv_2302_10218.lacunaryModulusCesaroSpace`. -/
theorem lacunaryModulusCesaroSpace_def (f : ℝ → ℝ) (θ : ℕ → ℕ) (X : Type*)
    [SeminormedAddCommGroup X] :
    lacunaryModulusCesaroSpace f θ X = {x | ∃ L, TendstoLacunaryModulusCesaro f θ x L} := by
  rw [lacunaryModulusCesaroSpace]

@[simp, grind =]
theorem mem_lacunaryModulusCesaroSpace_iff {X : Type*} [SeminormedAddCommGroup X]
    {f : ℝ → ℝ} {θ : ℕ → ℕ} {x : ℕ → X} :
    x ∈ lacunaryModulusCesaroSpace f θ X ↔ ∃ L, TendstoLacunaryModulusCesaro f θ x L :=
  Iff.rfl

/-- For the identity modulus $u \mapsto u$, $N_\theta^f(X) = N_\theta(X)$. -/
@[simp]
theorem lacunaryModulusCesaroSpace_id (θ : ℕ → ℕ) (X : Type*) [SeminormedAddCommGroup X] :
    lacunaryModulusCesaroSpace (fun u : ℝ ↦ u) θ X = lacunaryCesaroSpace θ X := by
  ext x
  simp [lacunaryCesaroSpace_def]

/-! ### Compatible moduli and benchmark examples -/

/-- Asymptotic dilation ratio $\varphi(\varepsilon) = \limsup_n f(n \varepsilon) / f(n)$. -/
theorem modulusRatioLimsup_eq_limsup (f : ℝ → ℝ) (ε : ℝ) :
    modulusRatioLimsup f ε =
      Filter.limsup (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) atTop :=
  modulusRatioLimsup_def f ε

/-- Compatibility of a modulus function $f$: $\lim_{\varepsilon \to 0^+} \varphi(\varepsilon) = 0$.
-/
theorem isCompatibleModulus_iff_ratioLimsup (f : ℝ → ℝ) :
    IsCompatibleModulus f ↔ Tendsto (modulusRatioLimsup f) (𝓝[>] 0) (𝓝 0) :=
  isCompatibleModulus_def f

/-- For $0 < p, q \le 1$, $x \mapsto x^p + x^q$ is a modulus function. -/
theorem isModulus_rpow_add_rpow {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsModulusFunction (fun x : ℝ ↦ x ^ p + x ^ q) :=
  isModulusFunction_rpow_add_rpow hp0 hp1 hq0 hq1

/-- For $0 < p, q \le 1$, $x \mapsto x^p + x^q$ is a compatible modulus function. -/
theorem isCompatible_rpow_add_rpow {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsCompatibleModulus (fun x : ℝ ↦ x ^ p + x ^ q) :=
  isCompatibleModulus_rpow_add_rpow hp0 hp1 hq0 hq1

/-- For $0 < p \le 1$, $x \mapsto x^p + \ln(x + 1)$ is a modulus function. -/
theorem isModulus_rpow_add_log_add_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsModulusFunction (fun x : ℝ ↦ x ^ p + Real.log (x + 1)) :=
  isModulusFunction_rpow_add_log_add_one hp0 hp1

/-- For $0 < p \le 1$, $x \mapsto x^p + \ln(x + 1)$ is a compatible modulus function. -/
theorem isCompatible_rpow_add_log_add_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsCompatibleModulus (fun x : ℝ ↦ x ^ p + Real.log (x + 1)) :=
  isCompatibleModulus_rpow_add_log_add_one hp0 hp1

/-- The function $x \mapsto x + \ln(x + 1)$ is a modulus function. -/
theorem isModulus_add_log_add_one : IsModulusFunction (fun x : ℝ ↦ x + Real.log (x + 1)) := by
  simpa only [Real.rpow_one] using isModulus_rpow_add_log_add_one zero_lt_one le_rfl

/-- The function $x \mapsto x + \ln(x + 1)$ is a compatible modulus function. -/
theorem isCompatible_add_log_add_one : IsCompatibleModulus (fun x : ℝ ↦ x + Real.log (x + 1)) := by
  simpa only [Real.rpow_one] using isCompatible_rpow_add_log_add_one zero_lt_one le_rfl

/-- The function $x \mapsto x + x / (x + 1)$ is a modulus function. -/
theorem isModulus_add_div_add_one : IsModulusFunction (fun x : ℝ ↦ x + x / (x + 1)) :=
  isModulusFunction_add_div_add_one

/-- The function $x \mapsto x + x / (x + 1)$ is a compatible modulus function. -/
theorem isCompatible_add_div_add_one : IsCompatibleModulus (fun x : ℝ ↦ x + x / (x + 1)) :=
  isCompatibleModulus_add_div_add_one

/-- The logarithmic function $x \mapsto \ln(x + 1)$ is a modulus function. -/
theorem isModulus_log_add_one : IsModulusFunction (fun x : ℝ ↦ Real.log (x + 1)) :=
  isModulusFunction_log_add_one

/-- The logarithmic modulus $x \mapsto \ln(x + 1)$ is not compatible. -/
theorem not_isCompatible_log_add_one : ¬ IsCompatibleModulus (fun x : ℝ ↦ Real.log (x + 1)) :=
  not_isCompatibleModulus_log_add_one

/-- The principal Lambert $W$ branch `Real.lambertW` is a modulus function. -/
theorem isModulus_lambertW : IsModulusFunction Real.lambertW :=
  isModulusFunction_lambertW

/-- The principal Lambert $W$ branch `Real.lambertW` is not a compatible modulus function. -/
theorem not_isCompatible_lambertW : ¬ IsCompatibleModulus Real.lambertW :=
  not_isCompatibleModulus_lambertW

/-- Limit $(n \varepsilon + \ln(1 + n \varepsilon)) / (n + \ln(n + 1)) \to \varepsilon$ for
$\varepsilon > 0$. -/
theorem tendsto_x_add_log_ratio {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) * ε + Real.log (1 + (n : ℝ) * ε)) / ((n : ℝ) + Real.log ((n : ℝ) + 1)))
      atTop (𝓝 ε) :=
  tendsto_add_log_div_add_log hε

/-- Limit $\ln(1 + n \varepsilon) / \ln(1 + n) \to 1$ for $\varepsilon > 0$. -/
theorem tendsto_log_add_one_ratio {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ) * ε) / Real.log (1 + (n : ℝ))) atTop (𝓝 1) :=
  tendsto_log_one_add_mul_div_log_one_add hε

/-! ### Lacunary asymptotic dilation ratio $\varphi_\theta$ and $\theta$-compatible moduli -/

/-- The lacunary upper asymptotic dilation ratio
$\varphi_\theta(\varepsilon) := \limsup_{t \to \infty} f(h_t \varepsilon) / f(h_t)$ of a function
$f : \mathbb{R} \to \mathbb{R}$ along the step lengths $h_t = \theta(t + 1) - \theta(t)$. -/
noncomputable def lacunaryModulusRatioLimsup (f : ℝ → ℝ) (θ : ℕ → ℕ) (ε : ℝ) : ℝ :=
  Filter.limsup (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ)) atTop

/-- Definitional unfolding of `Papers.arxiv_2302_10218.lacunaryModulusRatioLimsup`. -/
theorem lacunaryModulusRatioLimsup_def (f : ℝ → ℝ) (θ : ℕ → ℕ) (ε : ℝ) :
    lacunaryModulusRatioLimsup f θ ε =
      Filter.limsup (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ))
        atTop := by
  rw [lacunaryModulusRatioLimsup]

/-- Eventual upper boundedness of $t \mapsto f(h_t \varepsilon) / f(h_t)$ for a modulus function
$f$, a lacunary index sequence $\theta$, and $\varepsilon \ge 0$. -/
theorem isBoundedUnder_le_lacunaryRatio {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ)) :=
  isBoundedUnder_of_eventually_le <|
    Eventually.of_forall fun t ↦ hf.ratio_le_floor_succ (hθ.lacunaryStep_cast_pos t) hε

/-- Eventual lower boundedness of $t \mapsto f(h_t \varepsilon) / f(h_t)$ for a modulus function
$f$, a lacunary index sequence $\theta$, and $\varepsilon \ge 0$. -/
theorem isBoundedUnder_ge_lacunaryRatio {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ)) :=
  isBoundedUnder_of_eventually_ge <|
    Eventually.of_forall fun t ↦ hf.ratio_nonneg (hθ.lacunaryStep_cast_pos t).le hε

/-- Coboundedness from below of $t \mapsto f(h_t \varepsilon) / f(h_t)$ for $\varepsilon \ge 0$,
guarding `Filter.limsup` in `ℝ`. -/
theorem isCoboundedUnder_le_lacunaryRatio {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ)) :=
  (isBoundedUnder_ge_lacunaryRatio hf hθ hε).isCoboundedUnder_le

/-- Coboundedness from above of $t \mapsto f(h_t \varepsilon) / f(h_t)$ for $\varepsilon \ge 0$. -/
theorem isCoboundedUnder_ge_lacunaryRatio {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ)) :=
  (isBoundedUnder_le_lacunaryRatio hf hθ hε).isCoboundedUnder_ge

/-- At $\varepsilon = 0$, the lacunary dilation ratio $\varphi_\theta(0)$ of any modulus function
vanishes. -/
theorem lacunaryModulusRatioLimsup_zero {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {θ : ℕ → ℕ} :
    lacunaryModulusRatioLimsup f θ 0 = 0 := by
  simp [lacunaryModulusRatioLimsup_def, hf.map_zero]

/-- Non-negativity $\varphi_\theta(\varepsilon) \ge 0$ for every $\varepsilon \ge 0$. -/
theorem lacunaryModulusRatioLimsup_nonneg {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ lacunaryModulusRatioLimsup f θ ε :=
  le_limsup_of_frequently_le
    (Eventually.frequently
      (Eventually.of_forall fun t ↦ hf.ratio_nonneg (hθ.lacunaryStep_cast_pos t).le hε))
    (isBoundedUnder_le_lacunaryRatio hf hθ hε)

/-- Finite upper bound $\varphi_\theta(\varepsilon) \le \lfloor \varepsilon \rfloor + 1$ for every
$\varepsilon \ge 0$. -/
theorem lacunaryModulusRatioLimsup_le_floor_succ {f : ℝ → ℝ}
    (hf : IsModulusFunction f) {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε : ℝ} (hε : 0 ≤ ε) :
    lacunaryModulusRatioLimsup f θ ε ≤ (⌊ε⌋₊ + 1 : ℝ) :=
  limsup_le_of_le (isCoboundedUnder_le_lacunaryRatio hf hθ hε) <|
    Eventually.of_forall fun t ↦ hf.ratio_le_floor_succ (hθ.lacunaryStep_cast_pos t) hε

/-- Monotonicity of $\varphi_\theta$ on $[0, \infty)$: if $0 \le \varepsilon_1 \le \varepsilon_2$,
then $\varphi_\theta(\varepsilon_1) \le \varphi_\theta(\varepsilon_2)$. -/
theorem lacunaryModulusRatioLimsup_mono {f : ℝ → ℝ} (hf : IsModulusFunction f)
    {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε₁ ε₂ : ℝ} (h₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    lacunaryModulusRatioLimsup f θ ε₁ ≤ lacunaryModulusRatioLimsup f θ ε₂ := by
  refine limsup_le_limsup (Eventually.of_forall fun t ↦ ?_)
    (isCoboundedUnder_le_lacunaryRatio hf hθ h₁)
    (isBoundedUnder_le_lacunaryRatio hf hθ (h₁.trans h₁₂))
  have ht : 0 ≤ (lacunaryStep θ t : ℝ) := (hθ.lacunaryStep_cast_pos t).le
  exact div_le_div_of_nonneg_right
    (hf.mono (mul_nonneg ht h₁) (mul_le_mul_of_nonneg_left h₁₂ ht))
    (hf.nonneg ht)

/-- Subsequence comparison $\varphi_\theta(\varepsilon) \le \varphi_f(\varepsilon)$: because
$h_t \to \infty$ for a lacunary sequence $\theta$, the lacunary dilation limsup is bounded above by
the full natural dilation limsup. -/
theorem lacunaryModulusRatioLimsup_le_modulusRatioLimsup {f : ℝ → ℝ}
    (hf : IsModulusFunction f) {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) {ε : ℝ} (hε : 0 ≤ ε) :
    lacunaryModulusRatioLimsup f θ ε ≤ modulusRatioLimsup f ε := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt : Filter.limsup (fun n : ℕ ↦ f ((n : ℝ) * ε) / f (n : ℝ)) atTop <
      modulusRatioLimsup f ε + δ := by
    rw [← modulusRatioLimsup_def]
    exact lt_add_of_pos_right _ hδ
  have hev : ∀ᶠ n : ℕ in atTop,
      f ((n : ℝ) * ε) / f (n : ℝ) < modulusRatioLimsup f ε + δ :=
    eventually_lt_of_limsup_lt hlt (hf.isBoundedUnder_le_ratio hε)
  have hevθ := hθ.tendsto_lacunaryStep_atTop.eventually hev
  rw [lacunaryModulusRatioLimsup_def]
  exact limsup_le_of_le (isCoboundedUnder_le_lacunaryRatio hf hθ hε)
    (hevθ.mono fun _ ht ↦ ht.le)

/-- $\theta$-compatibility of a modulus function $f$ along a sequence $\theta$: the lacunary upper
asymptotic dilation ratio $\varphi_\theta(\varepsilon)$ tends to $0$ as $\varepsilon \to 0^+$. -/
def IsThetaCompatibleModulus (f : ℝ → ℝ) (θ : ℕ → ℕ) : Prop :=
  Tendsto (lacunaryModulusRatioLimsup f θ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `Papers.arxiv_2302_10218.IsThetaCompatibleModulus`. -/
theorem isThetaCompatibleModulus_def (f : ℝ → ℝ) (θ : ℕ → ℕ) :
    IsThetaCompatibleModulus f θ ↔ Tendsto (lacunaryModulusRatioLimsup f θ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

@[grind =]
theorem isThetaCompatibleModulus_iff {f : ℝ → ℝ} {θ : ℕ → ℕ} :
    IsThetaCompatibleModulus f θ ↔ Tendsto (lacunaryModulusRatioLimsup f θ) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Eventual $\varepsilon$–$\delta$ characterization of $\theta$-compatibility: for a modulus
function $f$ and lacunary sequence $\theta$, $f$ is $\theta$-compatible if and only if for every
$\delta > 0$ there exists $\varepsilon > 0$ such that $f(h_t \varepsilon) / f(h_t) < \delta$ for
all sufficiently large $t$. -/
theorem isThetaCompatibleModulus_iff_eventually {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) :
    IsThetaCompatibleModulus f θ ↔
      ∀ δ > 0, ∃ ε > 0, ∀ᶠ t : ℕ in atTop,
        f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ) < δ := by
  rw [isThetaCompatibleModulus_def]
  constructor
  · intro hcomp δ hδ
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ lacunaryModulusRatioLimsup f θ ε < δ :=
      eventually_mem_nhdsWithin.and (hcomp.eventually (Iio_mem_nhds hδ))
    obtain ⟨ε, hε, hlt⟩ := hev.exists
    rw [lacunaryModulusRatioLimsup_def] at hlt
    exact ⟨ε, hε, eventually_lt_of_limsup_lt hlt (isBoundedUnder_le_lacunaryRatio hf hθ hε.le)⟩
  · intro h
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun δ hδ ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ha.trans_le (lacunaryModulusRatioLimsup_nonneg hf hθ (mem_Ioi.mp hε).le)
    · obtain ⟨ε₀, hε₀, hev⟩ := h (δ / 2) (half_pos hδ)
      have hle₀ : lacunaryModulusRatioLimsup f θ ε₀ ≤ δ / 2 :=
        limsup_le_of_le (isCoboundedUnder_le_lacunaryRatio hf hθ hε₀.le) (hev.mono fun _ ↦ le_of_lt)
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact (lacunaryModulusRatioLimsup_mono hf hθ hε.1.le hε.2.le).trans_lt
        (hle₀.trans_lt (half_lt_self hδ))

/-- Because $\varphi_\theta$ is monotone on $(0, \infty)$, if a modulus function $f$ is not
$\theta$-compatible for a lacunary sequence $\theta$, there exists $c > 0$ such that
$\varphi_\theta(\varepsilon) > c$ for every $\varepsilon > 0$. -/
theorem exists_pos_lt_lacunaryModulusRatioLimsup_of_not_thetaCompatible
    {f : ℝ → ℝ} {θ : ℕ → ℕ} (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hnot : ¬ IsThetaCompatibleModulus f θ) :
    ∃ c > 0, ∀ ε > 0, c < lacunaryModulusRatioLimsup f θ ε := by
  by_contra h
  push Not at h
  apply hnot
  rw [isThetaCompatibleModulus_def, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ha.trans_le (lacunaryModulusRatioLimsup_nonneg hf hθ (mem_Ioi.mp hε).le)
  · obtain ⟨ε₀, hε₀, hle⟩ := h (b / 2) (half_pos hb)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (lacunaryModulusRatioLimsup_mono hf hθ hε.1.le hε.2.le).trans_lt
      (hle.trans_lt (half_lt_self hb))

/-- Every $\theta$-compatible modulus function along a lacunary sequence $\theta$ is unbounded. -/
theorem isUnboundedModulus_of_isThetaCompatibleModulus
    {f : ℝ → ℝ} {θ : ℕ → ℕ} (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ)
    (hcomp : IsThetaCompatibleModulus f θ) :
    IsUnboundedModulus f := by
  rw [isUnboundedModulus_def]
  refine ⟨hf, ?_⟩
  let g : ℝ → ℝ := fun x ↦ f (max 0 x)
  have hg_mono : Monotone g := fun x y hxy ↦
    hf.mono (le_max_left 0 x) (max_le_max_left 0 hxy)
  have hgf : g =ᶠ[atTop] f :=
    (eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ congrArg f (max_eq_right hx)
  rcases tendsto_atTop_of_monotone hg_mono with htop | ⟨L, hL⟩
  · exact htop.congr' hgf
  · exfalso
    have hfL : Tendsto f atTop (𝓝 L) := hL.congr' hgf
    have hf1_le : f 1 ≤ L :=
      ge_of_tendsto hfL ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx ↦ hf.mono zero_le_one hx)
    have hL_pos : 0 < L := (hf.pos zero_lt_one).trans_le hf1_le
    obtain ⟨ε, hε, hev⟩ :=
      (isThetaCompatibleModulus_iff_eventually hf hθ).mp hcomp (1 / 2) (by norm_num)
    have hlim : Tendsto
        (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ)) atTop (𝓝 1) := by
      have hnum : Tendsto (fun t : ℕ ↦ f ((lacunaryStep θ t : ℝ) * ε)) atTop (𝓝 L) :=
        hfL.comp (hθ.tendsto_lacunaryStep_cast_atTop.atTop_mul_const hε)
      have hden : Tendsto (fun t : ℕ ↦ f (lacunaryStep θ t : ℝ)) atTop (𝓝 L) :=
        hfL.comp hθ.tendsto_lacunaryStep_cast_atTop
      have hdiv := Filter.Tendsto.div hnum hden hL_pos.ne'
      rwa [div_self hL_pos.ne'] at hdiv
    have hgt : ∀ᶠ t : ℕ in atTop,
        (3 / 4 : ℝ) < f ((lacunaryStep θ t : ℝ) * ε) / f (lacunaryStep θ t : ℝ) :=
      hlim.eventually (Ioi_mem_nhds (by norm_num))
    obtain ⟨t, ht1, ht2⟩ := (hev.and hgt).exists
    linarith

/-- Every compatible modulus function is $\theta$-compatible for any lacunary sequence $\theta$. -/
theorem isThetaCompatibleModulus_of_isCompatibleModulus {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (hf : IsModulusFunction f) (hθ : IsLacunaryNatSeq θ) (hcomp : IsCompatibleModulus f) :
    IsThetaCompatibleModulus f θ := by
  rw [isThetaCompatibleModulus_def]
  rw [isCompatibleModulus_def] at hcomp
  refine squeeze_zero' ?_ ?_ hcomp
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lacunaryModulusRatioLimsup_nonneg hf hθ (mem_Ioi.mp hε).le
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lacunaryModulusRatioLimsup_le_modulusRatioLimsup hf hθ (mem_Ioi.mp hε).le

/-! ### Benchmark $\theta$-compatible and non-$\theta$-compatible modulus families -/

private lemma not_isThetaCompatibleModulus_of_forall_pos {f : ℝ → ℝ} {θ : ℕ → ℕ}
    (h : ∀ ε > 0, lacunaryModulusRatioLimsup f θ ε = 1) :
    ¬ IsThetaCompatibleModulus f θ := by
  intro hcomp
  rw [isThetaCompatibleModulus_def] at hcomp
  have h1 : Tendsto (lacunaryModulusRatioLimsup f θ) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (h ε hε).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 hcomp)

/-- The identity modulus $x \mapsto x$ is $\theta$-compatible for every lacunary sequence
$\theta$. -/
theorem isThetaCompatibleModulus_id {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    IsThetaCompatibleModulus (fun x : ℝ ↦ x) θ :=
  isThetaCompatibleModulus_of_isCompatibleModulus isModulusFunction_id hθ isCompatibleModulus_id

/-- For $0 < p \le 1$, the power modulus $x \mapsto x^p$ is $\theta$-compatible for every lacunary
sequence $\theta$. -/
theorem isThetaCompatibleModulus_rpow {p : ℝ} {θ : ℕ → ℕ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hθ : IsLacunaryNatSeq θ) :
    IsThetaCompatibleModulus (fun x : ℝ ↦ x ^ p) θ :=
  isThetaCompatibleModulus_of_isCompatibleModulus
    (isModulusFunction_rpow hp0 hp1) hθ (isCompatibleModulus_rpow hp0)

/-- For $0 < p \le 1$ and $0 < q \le 1$, the sum of powers $x \mapsto x^p + x^q$ is
$\theta$-compatible for every lacunary sequence $\theta$. -/
theorem isThetaCompatibleModulus_rpow_add_rpow {p q : ℝ} {θ : ℕ → ℕ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hθ : IsLacunaryNatSeq θ) :
    IsThetaCompatibleModulus (fun x : ℝ ↦ x ^ p + x ^ q) θ :=
  isThetaCompatibleModulus_of_isCompatibleModulus
    (isModulusFunction_rpow_add_rpow hp0 hp1 hq0 hq1) hθ
    (isCompatibleModulus_rpow_add_rpow hp0 hp1 hq0 hq1)

/-- For $0 < p \le 1$, $x \mapsto x^p + \ln(x + 1)$ is $\theta$-compatible for every lacunary
sequence $\theta$. -/
theorem isThetaCompatibleModulus_rpow_add_log_add_one {p : ℝ} {θ : ℕ → ℕ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hθ : IsLacunaryNatSeq θ) :
    IsThetaCompatibleModulus (fun x : ℝ ↦ x ^ p + Real.log (x + 1)) θ :=
  isThetaCompatibleModulus_of_isCompatibleModulus
    (isModulusFunction_rpow_add_log_add_one hp0 hp1) hθ
    (isCompatibleModulus_rpow_add_log_add_one hp0 hp1)

/-- The perturbed linear modulus $x \mapsto x + x / (x + 1)$ is $\theta$-compatible for every
lacunary sequence $\theta$. -/
theorem isThetaCompatibleModulus_add_div_add_one {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    IsThetaCompatibleModulus (fun x : ℝ ↦ x + x / (x + 1)) θ :=
  isThetaCompatibleModulus_of_isCompatibleModulus
    isModulusFunction_add_div_add_one hθ isCompatibleModulus_add_div_add_one

/-- Along any lacunary sequence $\theta$ and for every $\varepsilon > 0$,
$\varphi_\theta(\varepsilon) = 1$ for $x \mapsto \ln(x + 1)$. -/
theorem lacunaryModulusRatioLimsup_log_add_one {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ)
    {ε : ℝ} (hε : 0 < ε) :
    lacunaryModulusRatioLimsup (fun x : ℝ ↦ Real.log (x + 1)) θ ε = 1 := by
  rw [lacunaryModulusRatioLimsup_def]
  have h : Tendsto (fun t : ℕ ↦
      Real.log ((lacunaryStep θ t : ℝ) * ε + 1) / Real.log ((lacunaryStep θ t : ℝ) + 1))
      atTop (𝓝 1) :=
    ((tendsto_log_one_add_mul_div_log_one_add hε).comp
      hθ.tendsto_lacunaryStep_atTop).congr fun t ↦ by
        dsimp only [Function.comp_apply]
        rw [add_comm 1 ((lacunaryStep θ t : ℝ) * ε), add_comm 1 (lacunaryStep θ t : ℝ)]
  exact h.limsup_eq

/-- The logarithmic modulus $x \mapsto \ln(x + 1)$ is not $\theta$-compatible for any lacunary
sequence $\theta$. -/
theorem not_isThetaCompatibleModulus_log_add_one {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    ¬ IsThetaCompatibleModulus (fun x : ℝ ↦ Real.log (x + 1)) θ :=
  not_isThetaCompatibleModulus_of_forall_pos fun _ hε ↦
    lacunaryModulusRatioLimsup_log_add_one hθ hε

/-- Along any lacunary sequence $\theta$ and for every $\varepsilon > 0$,
$\varphi_\theta(\varepsilon) = 1$ for `Real.lambertW`. -/
theorem lacunaryModulusRatioLimsup_lambertW {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ)
    {ε : ℝ} (hε : 0 < ε) :
    lacunaryModulusRatioLimsup Real.lambertW θ ε = 1 := by
  rw [lacunaryModulusRatioLimsup_def]
  exact ((tendsto_lambertW_mul_div_lambertW hε).comp hθ.tendsto_lacunaryStep_atTop).limsup_eq

/-- The principal Lambert $W$ branch `Real.lambertW` is not $\theta$-compatible for any lacunary
sequence $\theta$. -/
theorem not_isThetaCompatibleModulus_lambertW {θ : ℕ → ℕ} (hθ : IsLacunaryNatSeq θ) :
    ¬ IsThetaCompatibleModulus Real.lambertW θ :=
  not_isThetaCompatibleModulus_of_forall_pos fun _ hε ↦
    lacunaryModulusRatioLimsup_lambertW hθ hε

end Papers.arxiv_2302_10218
