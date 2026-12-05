module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v2, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.YauEntropy
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2302_09866.DiscreteRates
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Schelling–Glauber–Kawasaki Particle System, Generators, Assumptions, and Phase Diagram

This module formalizes the microscopic interacting particle system, Markov jump generators, carré
du champ operators, Feller semigroup and time-evolved law, scaling assumptions, empirical measure,
and macroscopic free-energy phase diagram for the Schelling segregation model with spontaneous
Glauber spin flips and accelerated Kawasaki nearest-neighbor exchanges on the discrete torus
$(\mathbb{Z}/N\mathbb{Z})^d$ (`arXiv:2302.09866v2`).
All results are proved under standard Lean axioms.

## Main declarations

- **Single-site spin flips and stability predicates**: `flipAt`,
  `IsUnstableSite`, `IsStableSite`,
  `IsPotentiallyStableSite`, `isStableSite_iff_not_isUnstableSite`,
  and `isPotentiallyStableSite_iff_cFlipConfig_eq_one`.
- **Jump rates, infinitesimal generators, carré du champ, and Feller process**:
  `glauberRate`, `kawasakiRate`, `schellingRate`,
  `jumpGenerator_glauberRate`, `jumpGenerator_kawasakiRate`,
  `jumpGenerator_kawasakiRate_symm`, `jumpGenerator_schellingRate`,
  `rateCarreDuChamp`, `rateCarreDuChamp_kawasakiRate`,
  `rateCarreDuChamp_schellingRate`,
  `le_rateCarreDuChamp_schellingRate`, `schellingSemigroup`,
  `schellingLaw`, `isJumpReachable_schellingRate`, and
  `jumpLawDensity_schellingRate_pos`.
- **Torus radius, scaling assumptions, and empirical measure**:
  `torusBoxRadius`, `IsNegHalfLine`,
  `discreteGradSup`, `IsLogBoundedRadius`,
  `HasUniformDensityMargin`, `HasUniformDiscreteGradBound`,
  `HasSubvolumeInitEntropy`, `discreteProfileMeasure`,
  `schellingEmpMeasure`, `integral_discreteProfileMeasure`, and
  `integral_schellingEmpMeasure`.
- **Phase diagram thresholds and effective potential**:
  `schellingPhaseLeft` ($p^\ell$), `schellingPhaseCrit` ($p^c$),
  `schellingPhaseRight` ($p^r$), `schellingPhaseMid` ($p^m$),
  `schellingPhase_strict_order`, `schellingGammaInf`
  ($\gamma_{\infty, \beta}$), `schellingGammaInf_eq_zero_iff_of_lt_mid`,
  `schellingGammaInf_eq_zero_iff_of_eq_mid`,
  `schellingGammaInf_min_iff_of_mid_lt`, `schellingGammaInfDeriv`,
  `schellingGammaInfDeriv_eq_zero_iff_of_lt_left`, and
  `schellingGammaInfDeriv_eq_zero_iff_of_left_lt`.

## Source correspondence

Corresponds to `schelling_fin1_arxiv_fev2023_v2.tex`:
- Section 2.1 (`\label{def:1}`): `flipAt`, `IsUnstableSite`,
  `IsStableSite`, `IsPotentiallyStableSite`,
  `isPotentiallyStableSite_iff_cFlipConfig_eq_one`.
- Section 2.2 (`\label{eq:defLtorus}`, `\label{prop:feller}`): `glauberRate`,
  `kawasakiRate`, `schellingRate`,
  `jumpGenerator_schellingRate_eq_sum`, `schellingSemigroup`,
  `schellingLaw`, `isProbabilityMeasure_schellingLaw`,
  `isJumpReachable_schellingRate`,
  `jumpLawDensity_schellingRate_pos`.
- Section 3 (`\label{ass1}`, `\label{ass2}`, `\label{def:empmeas}`):
  `torusBoxRadius`, `IsNegHalfLine`,
  `discreteGradSup`, `IsLogBoundedRadius`,
  `HasUniformDensityMargin`, `HasUniformDiscreteGradBound`,
  `HasSubvolumeInitEntropy`, `discreteProfileMeasure`,
  `schellingEmpMeasure`, `integral_schellingEmpMeasure`.
- Section 3.2 (`\label{sec:conj}`): `schellingPhaseLeft`,
  `schellingPhaseCrit`, `schellingPhaseRight`,
  `schellingPhaseMid`, `schellingGammaInf`,
  `schellingGammaInfDeriv`.
- Section 4 (`\label{def:glauberGen}`, `\label{def:kawasakiGen}`, `\label{eq:decCdC}`,
  `\label{def:cdcK}`): `jumpGenerator_glauberRate`,
  `jumpGenerator_kawasakiRate`, `jumpGenerator_kawasakiRate_symm`,
  `rateCarreDuChamp`, `rateCarreDuChamp_kawasakiRate`,
  `rateCarreDuChamp_schellingRate`,
  `le_rateCarreDuChamp_schellingRate`.

## Formalization notes

1. **Origin-centered $\ell^\infty$-radius vs diameter (`\label{ass1}`, `\label{lem:avg}`,
   `\label{rem:remove-hyp-chiante}`)**: Assumption 1 calls $\ell_{\mathcal{V}}$ the diameter of
   $\mathcal{V}_N$, whereas the block-independence partition at spacing $\ell_{\mathcal{V}} + 2\ell$
   in `\label{lem:avg}` and the local cutoff $|j| \le 2\ell_{\mathcal{V}}$ in
   `\label{rem:remove-hyp-chiante}` require every offset $s \in \mathcal{V}_N$ to lie within box
   distance $\ell_{\mathcal{V}}$ of $0 \in (\mathbb{Z}/N\mathbb{Z})^d$ (a translated small cluster
   far from $0$ has small diameter but violates block independence); `torusBoxRadius` formalizes the
   origin-centered $\ell^\infty$-radius $\max_{s \in V} \max_k |s_k|_{\mathbb{Z}/N\mathbb{Z}}$.
-/

@[expose] public section

namespace Papers.arxiv_2302_09866

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Single-site spin flips and site stability predicates -/

section StabilityPredicates

/-- Single-site spin flip $\eta^i$ inverting coordinate $i$ of $\eta$. -/
noncomputable def flipAt {Λ : Type*} (i : Λ) (η : Λ → Bool) : Λ → Bool := setCoord η i (!η i)
theorem flipAt_def {Λ : Type*} (i : Λ) (η : Λ → Bool) : flipAt i η = setCoord η i (!η i) := rfl
@[simp, grind =] theorem flipAt_same {Λ : Type*} (i : Λ) (η : Λ → Bool) : flipAt i η i = !η i :=
  setCoord_same η i (!η i)
@[grind =] theorem flipAt_of_ne {Λ : Type*} {i j : Λ} (η : Λ → Bool) (h : j ≠ i) :
    flipAt i η j = η j := setCoord_of_ne η (!η i) h
@[simp, grind =] theorem flipAt_flipAt {Λ : Type*} (i : Λ) (η : Λ → Bool) :
    flipAt i (flipAt i η) = η := by
  ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [flipAt_of_ne, *]
/-- Flipping a single site always changes the configuration. -/
theorem flipAt_ne_self {Λ : Type*} (i : Λ) (η : Λ → Bool) : flipAt i η ≠ η := fun h ↦ by
  have hi := congrFun h i; rw [flipAt_same] at hi; cases η i <;> simp at hi
/-- Two single-site flips of the same configuration coincide only at the same site. -/
theorem flipAt_injective_site {Λ : Type*} {η : Λ → Bool} {i j : Λ}
    (h : flipAt i η = flipAt j η) : i = j := by
  by_contra hij
  have hi := congrFun h i; rw [flipAt_same, flipAt_of_ne η hij] at hi; cases η i <;> simp at hi
/-- Measurability of the single-site spin flip `flipAt i`. -/
@[fun_prop] theorem measurable_flipAt {Λ : Type*} (i : Λ) : Measurable (flipAt (Λ := Λ) i) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    simpa only [flipAt_same, Function.comp_def] using
      (measurable_of_countable Bool.not).comp (measurable_pi_apply j)
  · simpa only [flipAt_of_ne _ hji] using measurable_pi_apply j

variable {d N : ℕ}

/-- Flipping coordinate $i$ reflects `sameFrac V i` to $1 - \mathrm{sameFrac}\,V\,i\,\eta$ whenever
$0 \notin V$ and $V$ is nonempty. -/
theorem sameFrac_flipAt' {V : Finset (Fin d → ZMod N)} (h0 : (0 : Fin d → ZMod N) ∉ V)
    (hV : V.Nonempty) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    sameFrac V i (flipAt i η) = 1 - sameFrac V i η := sameFrac_flipAt h0 hV i η
/-- Nonnegativity $0 \le c_i(\eta)$ of the Schelling flipping rate. -/
theorem cFlipConfig_nonneg (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : 0 ≤ cFlipConfig V T i η := by
  rw [cFlipConfig_def]; split_ifs <;> norm_num

/-- Site $i$ is **unstable** in configuration $\eta$ at tolerance $T$ if $r_i(\eta) < T$. -/
def IsUnstableSite (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : Prop := sameFrac V i η < T
theorem isUnstableSite_def (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : IsUnstableSite V T i η = (sameFrac V i η < T) := rfl
@[simp, grind =] theorem isUnstableSite_iff {V : Finset (Fin d → ZMod N)} {T : ℝ}
    {i : Fin d → ZMod N} {η : (Fin d → ZMod N) → Bool} :
    IsUnstableSite V T i η ↔ sameFrac V i η < T := Iff.rfl

/-- Site $i$ is **stable** in configuration $\eta$ at tolerance $T$ if $T \le r_i(\eta)$. -/
def IsStableSite (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : Prop := T ≤ sameFrac V i η
theorem isStableSite_def (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : IsStableSite V T i η = (T ≤ sameFrac V i η) := rfl
@[simp, grind =] theorem isStableSite_iff {V : Finset (Fin d → ZMod N)} {T : ℝ}
    {i : Fin d → ZMod N} {η : (Fin d → ZMod N) → Bool} :
    IsStableSite V T i η ↔ T ≤ sameFrac V i η := Iff.rfl
/-- A site is stable if and only if it is not unstable. -/
theorem isStableSite_iff_not_isUnstableSite {V : Finset (Fin d → ZMod N)} {T : ℝ}
    {i : Fin d → ZMod N} {η : (Fin d → ZMod N) → Bool} :
    IsStableSite V T i η ↔ ¬ IsUnstableSite V T i η := by simp [not_lt]

/-- Site $i$ is **potentially stable** in configuration $\eta$ at tolerance $T$ if it is unstable in
$\eta$ and stable in the single-site flipped configuration $\eta^i$. -/
def IsPotentiallyStableSite (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) : Prop :=
  IsUnstableSite V T i η ∧ IsStableSite V T i (flipAt i η)
theorem isPotentiallyStableSite_def (V : Finset (Fin d → ZMod N)) (T : ℝ) (i : Fin d → ZMod N)
    (η : (Fin d → ZMod N) → Bool) :
    IsPotentiallyStableSite V T i η =
      (IsUnstableSite V T i η ∧ IsStableSite V T i (flipAt i η)) := rfl
@[simp, grind =] theorem isPotentiallyStableSite_iff {V : Finset (Fin d → ZMod N)} {T : ℝ}
    {i : Fin d → ZMod N} {η : (Fin d → ZMod N) → Bool} :
    IsPotentiallyStableSite V T i η ↔
      IsUnstableSite V T i η ∧ IsStableSite V T i (flipAt i η) := Iff.rfl

/-- For nonempty $V$ with $0 \notin V$, site $i$ is potentially stable if and only if
$r_i(\eta) < T$ and $r_i(\eta) \le 1 - T$. -/
theorem isPotentiallyStableSite_iff_sameFrac {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    IsPotentiallyStableSite V T i η ↔ sameFrac V i η < T ∧ sameFrac V i η ≤ 1 - T := by
  rw [isPotentiallyStableSite_iff, isUnstableSite_iff, isStableSite_iff, sameFrac_flipAt' h0 hV]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
/-- For nonempty $V$ with $0 \notin V$, site $i$ is potentially stable if and only if the Schelling
flipping rate $c_i(\eta)$ equals $1$. -/
theorem isPotentiallyStableSite_iff_cFlipConfig_eq_one {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) (T : ℝ)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    IsPotentiallyStableSite V T i η ↔ cFlipConfig V T i η = 1 := by
  rw [isPotentiallyStableSite_iff_sameFrac h0 hV, cFlipConfig_def]; split_ifs with h <;> simp [h]
/-- When $T \le 1/2$, $0 \notin V$, and $V$ is nonempty, every unstable site is automatically
potentially stable. -/
theorem isPotentiallyStableSite_iff_isUnstableSite_of_le_half {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) {T : ℝ} (hT : T ≤ 1 / 2)
    (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    IsPotentiallyStableSite V T i η ↔ IsUnstableSite V T i η := by
  rw [isPotentiallyStableSite_iff_sameFrac h0 hV, isUnstableSite_iff]
  exact ⟨And.left, fun h ↦ ⟨h, by linarith⟩⟩
/-- When $1 - T < r_i(\eta) < T$ with $0 \notin V$ and $V$ nonempty, site $i$ is unstable in both
$\eta$ and $\eta^i$, hence not potentially stable. -/
theorem isUnstableSite_flipAt_of_between {V : Finset (Fin d → ZMod N)}
    (h0 : (0 : Fin d → ZMod N) ∉ V) (hV : V.Nonempty) {T : ℝ}
    {i : Fin d → ZMod N} {η : (Fin d → ZMod N) → Bool}
    (hlo : 1 - T < sameFrac V i η) (hhi : sameFrac V i η < T) :
    IsUnstableSite V T i η ∧ IsUnstableSite V T i (flipAt i η) ∧
      ¬ IsPotentiallyStableSite V T i η := by
  rw [isPotentiallyStableSite_iff_sameFrac h0 hV, isUnstableSite_iff, isUnstableSite_iff,
    sameFrac_flipAt' h0 hV]
  exact ⟨hhi, by linarith, fun ⟨_, hle⟩ ↦ by linarith⟩
/-- Positive and negative witnesses on any nontrivial discrete torus: at $T = 1/2$, an isolated
minority spin at $0$ is potentially stable while consensus is not potentially stable. -/
theorem exists_isPotentiallyStableSite_and_not [Nontrivial (Fin d → ZMod N)] :
    ∃ (V : Finset (Fin d → ZMod N)) (η₁ η₂ : (Fin d → ZMod N) → Bool),
      (0 : Fin d → ZMod N) ∉ V ∧ V.Nonempty ∧
      IsPotentiallyStableSite V (1 / 2) 0 η₁ ∧ ¬ IsPotentiallyStableSite V (1 / 2) 0 η₂ := by
  obtain ⟨j, hj⟩ := exists_ne (0 : Fin d → ZMod N)
  refine ⟨{j}, flipAt 0 (fun _ ↦ true), fun _ ↦ true, by simp [hj.symm],
    Finset.singleton_nonempty j, ?_, ?_⟩
  · rw [isPotentiallyStableSite_iff_sameFrac (by simp [hj.symm]) (Finset.singleton_nonempty j),
      sameFrac_def, Finset.sum_singleton, Finset.card_singleton]
    simp [flipAt_of_ne _ hj]; norm_num
  · rw [isPotentiallyStableSite_iff_sameFrac (by simp [hj.symm]) (Finset.singleton_nonempty j),
      sameFrac_def, Finset.sum_singleton, Finset.card_singleton]; simp
/-- Witness on $(\mathbb{Z}/3\mathbb{Z})^1$ at $T = 3/4 > 1/2$ where site $0$ is unstable yet not
potentially stable. -/
theorem exists_isUnstableSite_not_isPotentiallyStableSite :
    ∃ (V : Finset (Fin 1 → ZMod 3)) (η : (Fin 1 → ZMod 3) → Bool),
      (0 : Fin 1 → ZMod 3) ∉ V ∧ V.Nonempty ∧
      IsUnstableSite V (3 / 4) 0 η ∧ ¬ IsPotentiallyStableSite V (3 / 4) 0 η := by
  let e₁ : Fin 1 → ZMod 3 := fun _ ↦ 1; let e₂ : Fin 1 → ZMod 3 := fun _ ↦ 2
  have h10 : e₁ ≠ 0 := fun h ↦ absurd (congrFun h 0) (by decide)
  have h20 : e₂ ≠ 0 := fun h ↦ absurd (congrFun h 0) (by decide)
  have h12 : e₁ ≠ e₂ := fun h ↦ absurd (congrFun h 0) (by decide)
  let V : Finset (Fin 1 → ZMod 3) := {e₁, e₂}
  let η : (Fin 1 → ZMod 3) → Bool := setCoord (fun _ ↦ false) e₁ true
  have h0V : (0 : Fin 1 → ZMod 3) ∉ V := by simp [V, h10.symm, h20.symm]
  have hVne : V.Nonempty := ⟨e₁, by simp [V]⟩
  have hsf : sameFrac V 0 η = 1 / 2 := by
    rw [sameFrac_def, Finset.card_pair h12, Finset.sum_pair h12]
    simp [η, setCoord_of_ne _ true h10.symm, setCoord_of_ne _ true h12.symm]
  refine ⟨V, η, h0V, hVne, by rw [isUnstableSite_iff, hsf]; norm_num, ?_⟩
  exact (isUnstableSite_flipAt_of_between h0V hVne (by rw [hsf]; norm_num)
    (by rw [hsf]; norm_num)).2.2

end StabilityPredicates

/-! ### 2. Glauber, Kawasaki, and Schelling jump generators, carré du champ, and Feller process -/

section GeneratorsAndFeller

/-- Unhalved Markov jump carré du champ
$\Gamma_q(h)(x) = (L_q h^2)(x) - 2 h(x)(L_q h)(x) = 2 \Gamma_{L_q}(h, h)(x)$. -/
noncomputable def rateCarreDuChamp {S : Type*} [Fintype S] (q : S → S → ℝ)
    (h : S → ℝ) (x : S) : ℝ := 2 * bilinearCarreDuChamp (jumpGenerator q) h h x
theorem rateCarreDuChamp_def {S : Type*} [Fintype S] (q : S → S → ℝ) (h : S → ℝ) (x : S) :
    rateCarreDuChamp q h x = 2 * bilinearCarreDuChamp (jumpGenerator q) h h x := rfl
/-- Algebraic operator identity $\Gamma_q(h)(x) = (L_q h^2)(x) - 2 h(x)(L_q h)(x)$. -/
theorem rateCarreDuChamp_eq_sub {S : Type*} [Fintype S] (q : S → S → ℝ) (h : S → ℝ) (x : S) :
    rateCarreDuChamp q h x =
      jumpGenerator q (fun y ↦ h y ^ 2) x - 2 * h x * jumpGenerator q h x := by
  rw [rateCarreDuChamp_def, bilinearCarreDuChamp_self_eq]
  have hsq : h ^ 2 = fun y ↦ h y ^ 2 := rfl; rw [hsq]; ring
/-- Squared-difference sum formula $\Gamma_q(h)(x) = \sum_{y} q(x, y)(h(y) - h(x))^2$. -/
theorem rateCarreDuChamp_eq_sum {S : Type*} [Fintype S] (q : S → S → ℝ) (h : S → ℝ) (x : S) :
    rateCarreDuChamp q h x = ∑ y : S, q x y * (h y - h x) ^ 2 := by
  rw [rateCarreDuChamp_def, bilinearCarreDuChamp_jumpGenerator_eq]; ring
/-- Nonnegativity of `rateCarreDuChamp q` under `HasNonnegOffDiag q`. -/
theorem rateCarreDuChamp_nonneg {S : Type*} [Fintype S] {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (h : S → ℝ) (x : S) : 0 ≤ rateCarreDuChamp q h x := by
  rw [rateCarreDuChamp_eq_sum]; refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hxy : x = y <;> [subst hxy; skip]
  · simp
  · exact mul_nonneg (hq hxy) (sq_nonneg _)
/-- Additivity of `rateCarreDuChamp` in the rate kernel. -/
theorem rateCarreDuChamp_add_left {S : Type*} [Fintype S] (q₁ q₂ : S → S → ℝ)
    (h : S → ℝ) (x : S) :
    rateCarreDuChamp (q₁ + q₂) h x = rateCarreDuChamp q₁ h x + rateCarreDuChamp q₂ h x := by
  simp only [rateCarreDuChamp_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
/-- Scalar homogeneity of `rateCarreDuChamp` in the rate kernel. -/
theorem rateCarreDuChamp_smul_left {S : Type*} [Fintype S] (c : ℝ) (q : S → S → ℝ)
    (h : S → ℝ) (x : S) :
    rateCarreDuChamp (c • q) h x = c * rateCarreDuChamp q h x := by
  simp only [rateCarreDuChamp_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

variable {d N : ℕ} [NeZero N]

/-- Off-diagonal Glauber–Schelling spin-flip rate kernel on $(\mathbb{Z}/N\mathbb{Z})^d \to
\mathrm{Bool}$ with spontaneous flip rate $\beta$. -/
noncomputable def glauberRate (V : Finset (Fin d → ZMod N)) (T β : ℝ)
    (η η' : (Fin d → ZMod N) → Bool) : ℝ :=
  ∑ i : Fin d → ZMod N, if η ≠ η' ∧ η' = flipAt i η then cFlipConfig V T i η + β else 0
theorem glauberRate_def (V : Finset (Fin d → ZMod N)) (T β : ℝ) (η η' : (Fin d → ZMod N) → Bool) :
    glauberRate V T β η η' =
      ∑ i : Fin d → ZMod N, if η ≠ η' ∧ η' = flipAt i η then cFlipConfig V T i η + β else 0 := rfl
@[simp, grind =] theorem glauberRate_diag (V : Finset (Fin d → ZMod N)) (T β : ℝ)
    (η : (Fin d → ZMod N) → Bool) : glauberRate V T β η η = 0 := by simp [glauberRate_def]
/-- Off-diagonal Kawasaki nearest-neighbor bond-swap rate kernel on
$(\mathbb{Z}/N\mathbb{Z})^d \to \mathrm{Bool}$. -/
noncomputable def kawasakiRate (η η' : (Fin d → ZMod N) → Bool) : ℝ :=
  ∑ i : Fin d → ZMod N, ∑ k : Fin d,
    if η ≠ η' ∧ η' = swapCoord i (i + Pi.single k 1) η then 1 else 0
theorem kawasakiRate_def (η η' : (Fin d → ZMod N) → Bool) :
    kawasakiRate η η' = ∑ i : Fin d → ZMod N, ∑ k : Fin d,
      if η ≠ η' ∧ η' = swapCoord i (i + Pi.single k 1) η then 1 else 0 := rfl
@[simp, grind =] theorem kawasakiRate_diag (η : (Fin d → ZMod N) → Bool) :
    kawasakiRate η η = 0 := by simp [kawasakiRate_def]
/-- Combined Schelling–Glauber–Kawasaki jump rate kernel
$q_{N} = q^{\mathcal{G}}_{V, T, \beta} + 2 \alpha N^2 q^{\mathcal{K}}$. -/
noncomputable def schellingRate (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (η η' : (Fin d → ZMod N) → Bool) : ℝ :=
  glauberRate V T β η η' + 2 * α * (N : ℝ) ^ 2 * kawasakiRate η η'
theorem schellingRate_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (η η' : (Fin d → ZMod N) → Bool) :
    schellingRate V T α β η η' =
      glauberRate V T β η η' + 2 * α * (N : ℝ) ^ 2 * kawasakiRate η η' := rfl
@[simp, grind =] theorem schellingRate_diag (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (η : (Fin d → ZMod N) → Bool) : schellingRate V T α β η η = 0 := by simp [schellingRate_def]
/-- Kernel decomposition `schellingRate = glauberRate + (2 * α * N^2) • kawasakiRate`. -/
theorem schellingRate_eq_add_smul (V : Finset (Fin d → ZMod N)) (T α β : ℝ) :
    schellingRate V T α β = glauberRate V T β + (2 * α * (N : ℝ) ^ 2) • kawasakiRate := by
  ext η η'; simp [schellingRate_def]
/-- Off-diagonal nonnegativity of `glauberRate V T β` for $0 \le \beta$. -/
theorem hasNonnegOffDiag_glauberRate (V : Finset (Fin d → ZMod N)) (T : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) : HasNonnegOffDiag (glauberRate V T β) :=
  hasNonnegOffDiag_of_nonneg fun η _ ↦ Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact add_nonneg (cFlipConfig_nonneg V T i η) hβ; exact le_rfl]
/-- Off-diagonal nonnegativity of `kawasakiRate`. -/
theorem hasNonnegOffDiag_kawasakiRate : HasNonnegOffDiag (kawasakiRate (d := d) (N := N)) :=
  hasNonnegOffDiag_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
/-- Off-diagonal nonnegativity of `schellingRate V T α β` for $0 \le \alpha$ and $0 \le \beta$. -/
theorem hasNonnegOffDiag_schellingRate (V : Finset (Fin d → ZMod N)) (T : ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : HasNonnegOffDiag (schellingRate V T α β) := by
  rw [schellingRate_eq_add_smul]
  exact (hasNonnegOffDiag_glauberRate V T hβ).add
    (hasNonnegOffDiag_kawasakiRate.smul (by positivity))

/-- Exact Glauber–Schelling generator formula
$(\mathcal{G}_N f)(\eta) = \sum_{i} (c_i(\eta) + \beta)(f(\eta^i) - f(\eta))$. -/
theorem jumpGenerator_glauberRate (V : Finset (Fin d → ZMod N)) (T β : ℝ)
    (f : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    jumpGenerator (glauberRate V T β) f η =
      ∑ i : Fin d → ZMod N, (cFlipConfig V T i η + β) * (f (flipAt i η) - f η) := by
  rw [jumpGenerator_apply]; simp_rw [glauberRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (flipAt i η)]
  · simp [(flipAt_ne_self i η).symm]
  · intro η' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact forward-bond Kawasaki generator formula
$(\mathcal{K}_N f)(\eta) = \sum_{i} \sum_{k} (f(\eta^{i, i + e_k}) - f(\eta))$. -/
theorem jumpGenerator_kawasakiRate (f : ((Fin d → ZMod N) → Bool) → ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    jumpGenerator (kawasakiRate (d := d) (N := N)) f η =
      ∑ i : Fin d → ZMod N, ∑ k : Fin d, (f (swapCoord i (i + Pi.single k 1) η) - f η) := by
  rw [jumpGenerator_apply]; simp_rw [kawasakiRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (swapCoord i (i + Pi.single k 1) η)]
  · by_cases hsw : η = swapCoord i (i + Pi.single k 1) η <;> [simp [← hsw]; simp [hsw]]
  · intro η' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_swapCoord_symm (g : ((Fin d → ZMod N) → Bool) → ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    ∑ i : Fin d → ZMod N, ∑ k : Fin d,
        (g (swapCoord i (i + Pi.single k 1) η) + g (swapCoord i (i - Pi.single k 1) η)) =
      2 * ∑ i : Fin d → ZMod N, ∑ k : Fin d, g (swapCoord i (i + Pi.single k 1) η) := by
  have hshift (k : Fin d) :
      ∑ i : Fin d → ZMod N, g (swapCoord i (i - Pi.single k 1) η) =
        ∑ i : Fin d → ZMod N, g (swapCoord i (i + Pi.single k 1) η) :=
    (Fintype.sum_equiv (Equiv.addRight (Pi.single k (1 : ZMod N))) _ _ fun i ↦ by
      simp only [Equiv.coe_addRight, add_sub_cancel_right,
        swapCoord_comm (i + Pi.single k 1) i]).symm
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_add_distrib, hshift k]; ring

/-- Symmetrized signed-neighbor Kawasaki generator formula
$(\mathcal{K}_N f)(\eta) = \frac{1}{2} \sum_{i, k} ((f(\eta^{i, i + e_k}) - f(\eta)) +
(f(\eta^{i, i - e_k}) - f(\eta)))$. -/
theorem jumpGenerator_kawasakiRate_symm (f : ((Fin d → ZMod N) → Bool) → ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    jumpGenerator (kawasakiRate (d := d) (N := N)) f η =
      (1 / 2 : ℝ) * ∑ i : Fin d → ZMod N, ∑ k : Fin d,
        ((f (swapCoord i (i + Pi.single k 1) η) - f η) +
          (f (swapCoord i (i - Pi.single k 1) η) - f η)) := by
  rw [jumpGenerator_kawasakiRate, sum_swapCoord_symm (fun ξ ↦ f ξ - f η) η]; ring
/-- Decomposition $\mathcal{L}_N = \mathcal{G}_N + 2 \alpha N^2 \mathcal{K}_N$ of the Schelling
generator. -/
theorem jumpGenerator_schellingRate (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (f : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    jumpGenerator (schellingRate V T α β) f η =
      jumpGenerator (glauberRate V T β) f η +
        2 * α * (N : ℝ) ^ 2 * jumpGenerator kawasakiRate f η := by
  rw [schellingRate_eq_add_smul, jumpGenerator_add_left, jumpGenerator_smul_left]; rfl
/-- Explicit torus sum formula for the full Schelling–Glauber–Kawasaki generator $\mathcal{L}_N$. -/
theorem jumpGenerator_schellingRate_eq_sum (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (f : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    jumpGenerator (schellingRate V T α β) f η =
      (∑ i : Fin d → ZMod N, (cFlipConfig V T i η + β) * (f (flipAt i η) - f η)) +
        2 * α * (N : ℝ) ^ 2 *
          ∑ i : Fin d → ZMod N, ∑ k : Fin d,
            (f (swapCoord i (i + Pi.single k 1) η) - f η) := by
  rw [jumpGenerator_schellingRate, jumpGenerator_glauberRate, jumpGenerator_kawasakiRate]
/-- Exact Glauber carré du champ formula
$\Gamma^{\mathcal{G}}_N(h)(\eta) = \sum_i (c_i(\eta) + \beta)(h(\eta^i) - h(\eta))^2$. -/
theorem rateCarreDuChamp_glauberRate (V : Finset (Fin d → ZMod N)) (T β : ℝ)
    (h : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    rateCarreDuChamp (glauberRate V T β) h η =
      ∑ i : Fin d → ZMod N, (cFlipConfig V T i η + β) * (h (flipAt i η) - h η) ^ 2 := by
  rw [rateCarreDuChamp_eq_sum]; simp_rw [glauberRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (flipAt i η)]
  · simp [(flipAt_ne_self i η).symm]
  · intro η' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Exact Kawasaki carré du champ formula
$\Gamma^{\mathcal{K}}_N(h)(\eta) = \sum_i \sum_k (h(\eta^{i, i + e_k}) - h(\eta))^2$. -/
theorem rateCarreDuChamp_kawasakiRate (h : ((Fin d → ZMod N) → Bool) → ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    rateCarreDuChamp (kawasakiRate (d := d) (N := N)) h η =
      ∑ i : Fin d → ZMod N, ∑ k : Fin d,
        (h (swapCoord i (i + Pi.single k 1) η) - h η) ^ 2 := by
  rw [rateCarreDuChamp_eq_sum]; simp_rw [kawasakiRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single (swapCoord i (i + Pi.single k 1) η)]
  · by_cases hsw : η = swapCoord i (i + Pi.single k 1) η <;> [simp [← hsw]; simp [hsw]]
  · intro η' _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm
/-- Symmetrized Kawasaki carré du champ formula. -/
theorem rateCarreDuChamp_kawasakiRate_symm (h : ((Fin d → ZMod N) → Bool) → ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    rateCarreDuChamp (kawasakiRate (d := d) (N := N)) h η =
      (1 / 2 : ℝ) * ∑ i : Fin d → ZMod N, ∑ k : Fin d,
        ((h (swapCoord i (i + Pi.single k 1) η) - h η) ^ 2 +
          (h (swapCoord i (i - Pi.single k 1) η) - h η) ^ 2) := by
  rw [rateCarreDuChamp_kawasakiRate, sum_swapCoord_symm (fun ξ ↦ (h ξ - h η) ^ 2) η]; ring
/-- Decomposition $\Gamma_N(h) = \Gamma^{\mathcal{G}}_N(h) + 2 \alpha N^2 \Gamma^{\mathcal{K}}_N(h)$
of the Schelling carré du champ. -/
theorem rateCarreDuChamp_schellingRate (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (h : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    rateCarreDuChamp (schellingRate V T α β) h η =
      rateCarreDuChamp (glauberRate V T β) h η +
        2 * α * (N : ℝ) ^ 2 * rateCarreDuChamp kawasakiRate h η := by
  rw [schellingRate_eq_add_smul, rateCarreDuChamp_add_left, rateCarreDuChamp_smul_left]
/-- Lower bound $2 \alpha N^2 \Gamma^{\mathcal{K}}_N(h) \le \Gamma_N(h)$ whenever $0 \le \beta$. -/
theorem le_rateCarreDuChamp_schellingRate (V : Finset (Fin d → ZMod N)) (T α : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (h : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    2 * α * (N : ℝ) ^ 2 * rateCarreDuChamp kawasakiRate h η ≤
      rateCarreDuChamp (schellingRate V T α β) h η := by
  rw [rateCarreDuChamp_schellingRate]
  linarith [rateCarreDuChamp_nonneg (hasNonnegOffDiag_glauberRate V T hβ) h η]
/-- Halved `bilinearCarreDuChamp` bridge for `kawasakiRate`. -/
theorem bilinearCarreDuChamp_kawasakiRate (h : ((Fin d → ZMod N) → Bool) → ℝ)
    (η : (Fin d → ZMod N) → Bool) :
    bilinearCarreDuChamp (jumpGenerator (kawasakiRate (d := d) (N := N))) h h η =
      (1 / 2 : ℝ) * ∑ i : Fin d → ZMod N, ∑ k : Fin d,
        (h (swapCoord i (i + Pi.single k 1) η) - h η) ^ 2 := by
  have hr := rateCarreDuChamp_kawasakiRate h η; rw [rateCarreDuChamp_def] at hr; linarith
/-- Halved `bilinearCarreDuChamp` decomposition for `schellingRate`. -/
theorem bilinearCarreDuChamp_schellingRate (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (h : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) :
    bilinearCarreDuChamp (jumpGenerator (schellingRate V T α β)) h h η =
      bilinearCarreDuChamp (jumpGenerator (glauberRate V T β)) h h η +
        2 * α * (N : ℝ) ^ 2 * bilinearCarreDuChamp (jumpGenerator kawasakiRate) h h η := by
  have hr := rateCarreDuChamp_schellingRate V T α β h η
  simp only [rateCarreDuChamp_def] at hr; linarith

/-- Feller Markov semigroup $P_t^N = \exp(t \mathcal{L}_N)$ of the Schelling–Glauber–Kawasaki
process. -/
noncomputable def schellingSemigroup (V : Finset (Fin d → ZMod N)) (T α β t : ℝ) :
    (((Fin d → ZMod N) → Bool) → ℝ) →L[ℝ] (((Fin d → ZMod N) → Bool) → ℝ) :=
  jumpSemigroup (schellingRate V T α β) t
theorem schellingSemigroup_def (V : Finset (Fin d → ZMod N)) (T α β t : ℝ) :
    schellingSemigroup V T α β t = jumpSemigroup (schellingRate V T α β) t := rfl
@[simp] theorem schellingSemigroup_zero (V : Finset (Fin d → ZMod N)) (T α β : ℝ) :
    schellingSemigroup V T α β 0 = ContinuousLinearMap.id ℝ (((Fin d → ZMod N) → Bool) → ℝ) :=
  jumpSemigroup_zero (schellingRate V T α β)
/-- Semigroup composition law $P_{s + t}^N = P_s^N \circ P_t^N$. -/
theorem schellingSemigroup_add (V : Finset (Fin d → ZMod N)) (T α β s t : ℝ) :
    schellingSemigroup V T α β (s + t) =
      (schellingSemigroup V T α β s).comp (schellingSemigroup V T α β t) :=
  jumpSemigroup_add (schellingRate V T α β) s t
/-- Kolmogorov ODE $\frac{\mathrm{d}}{\mathrm{d}t} (P_t^N f)(\eta) = (\mathcal{L}_N P_t^N f)(\eta)$
for `schellingSemigroup`. -/
theorem hasDerivAt_schellingSemigroup (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (f : ((Fin d → ZMod N) → Bool) → ℝ) (η : (Fin d → ZMod N) → Bool) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ schellingSemigroup V T α β t f η)
      (jumpGenerator (schellingRate V T α β) (schellingSemigroup V T α β t₀ f) η) t₀ :=
  hasDerivAt_jumpSemigroup (schellingRate V T α β) f η t₀
/-- Time-evolved law $\mu_t^N$ of the Schelling–Glauber–Kawasaki Markov process starting from
initial distribution $\mu_0$. -/
noncomputable def schellingLaw (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) (t : ℝ) : Measure ((Fin d → ZMod N) → Bool) :=
  jumpLaw (schellingRate V T α β) μ₀ t
theorem schellingLaw_def (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) (t : ℝ) :
    schellingLaw V T α β μ₀ t = jumpLaw (schellingRate V T α β) μ₀ t := rfl
@[simp] theorem schellingLaw_zero (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsFiniteMeasure μ₀] :
    schellingLaw V T α β μ₀ 0 = μ₀ := jumpLaw_zero (schellingRate V T α β) μ₀
/-- For $0 \le \alpha$, $0 \le \beta$, $0 \le t$, and `[IsProbabilityMeasure μ₀]`,
`schellingLaw V T α β μ₀ t` is a probability measure. -/
theorem isProbabilityMeasure_schellingLaw (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {μ₀ : Measure ((Fin d → ZMod N) → Bool)} [IsProbabilityMeasure μ₀] {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (schellingLaw V T α β μ₀ t) :=
  isProbabilityMeasure_jumpLaw (hasNonnegOffDiag_schellingRate V T hα hβ) ht
/-- Semigroup expectation identity $\int f\,\mathrm{d}\mu_t^N = \int (P_t^N f)\,\mathrm{d}\mu_0$ for
$0 \le t$. -/
theorem integral_schellingLaw_eq_integral_schellingSemigroup (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {μ₀ : Measure ((Fin d → ZMod N) → Bool)} [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 ≤ t) (f : ((Fin d → ZMod N) → Bool) → ℝ) :
    ∫ η, f η ∂schellingLaw V T α β μ₀ t = ∫ η, schellingSemigroup V T α β t f η ∂μ₀ :=
  integral_jumpLaw_eq_integral_jumpSemigroup (hasNonnegOffDiag_schellingRate V T hα hβ) ht f
/-- Forward Kolmogorov ODE for the atomic density `jumpLawDensity (schellingRate V T α β) μ₀`. -/
theorem hasDerivAt_jumpLawDensity_schellingRate (V : Finset (Fin d → ZMod N)) (T α β : ℝ)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) (t : ℝ) (η : (Fin d → ZMod N) → Bool) :
    HasDerivAt (fun s ↦ jumpLawDensity (schellingRate V T α β) μ₀ s η)
      (∑ ξ : (Fin d → ZMod N) → Bool,
        jumpLawDensity (schellingRate V T α β) μ₀ t ξ *
          jumpRateMatrix (schellingRate V T α β) ξ η) t :=
  hasDerivAt_jumpLawDensity (schellingRate V T α β) μ₀ t η

private lemma schellingRate_flipAt_pos (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (i : Fin d → ZMod N) (η : (Fin d → ZMod N) → Bool) :
    0 < schellingRate V T α β η (flipAt i η) := by
  have hne : η ≠ flipAt i η := (flipAt_ne_self i η).symm
  have hk_nn : 0 ≤ 2 * α * (N : ℝ) ^ 2 * kawasakiRate η (flipAt i η) :=
    mul_nonneg (by positivity) (hasNonnegOffDiag_kawasakiRate hne)
  have hg_pos : β ≤ glauberRate V T β η (flipAt i η) := by
    rw [glauberRate_def]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ i))
    · simp [hne, cFlipConfig_nonneg V T i η]
    · split_ifs <;> [exact add_nonneg (cFlipConfig_nonneg V T j η) hβ.le; exact le_rfl]
  rw [schellingRate_def]; linarith

/-- Irreducibility of the Schelling–Glauber–Kawasaki jump kernel when $\beta > 0$ and
$\alpha \ge 0$: every configuration $\eta$ is reachable from every $\eta_0$ by single-site flips. -/
theorem isJumpReachable_schellingRate (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (η₀ η : (Fin d → ZMod N) → Bool) :
    IsJumpReachable (schellingRate V T α β) η₀ η := by
  have hgen : ∀ (S : Finset (Fin d → ZMod N)) (ξ : (Fin d → ZMod N) → Bool),
      (∀ i : Fin d → ZMod N, ξ i ≠ η i → i ∈ S) →
      IsJumpReachable (schellingRate V T α β) ξ η := by
    intro S; induction S using Finset.induction with
    | empty =>
      intro ξ hS
      have heq : ξ = η := funext fun i ↦ by by_contra hne; exact Finset.notMem_empty i (hS i hne)
      rw [heq]; exact IsJumpReachable.refl _ _
    | @insert a S ha ih =>
      intro ξ hS
      by_cases hξa : ξ a = η a
      · refine ih ξ fun i hi ↦ ?_
        rcases Finset.mem_insert.mp (hS i hi) with rfl | hiS
        · exact absurd hξa hi
        · exact hiS
      · refine (IsJumpReachable.single (flipAt_ne_self a ξ).symm
          (schellingRate_flipAt_pos V T hα hβ a ξ)).trans (ih (flipAt a ξ) fun i hi ↦ ?_)
        by_cases hia : i = a
        · subst hia; rw [flipAt_same] at hi; cases h1 : ξ i <;> cases h2 : η i <;> simp_all
        · rw [flipAt_of_ne ξ hia] at hi; exact (Finset.mem_insert.mp (hS i hi)).resolve_left hia
  exact hgen Finset.univ η₀ fun i _ ↦ Finset.mem_univ i

/-- Strict positivity of `jumpLawDensity (schellingRate V T α β) μ₀ t η` for $t > 0$,
$\alpha \ge 0$, $\beta > 0$, and `[IsProbabilityMeasure μ₀]`. -/
theorem jumpLawDensity_schellingRate_pos (V : Finset (Fin d → ZMod N)) (T : ℝ)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (μ₀ : Measure ((Fin d → ZMod N) → Bool)) [IsProbabilityMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (η : (Fin d → ZMod N) → Bool) :
    0 < jumpLawDensity (schellingRate V T α β) μ₀ t η :=
  jumpLawDensity_pos_of_reachable (hasNonnegOffDiag_schellingRate V T hα hβ.le) ht
    (isJumpReachable_schellingRate V T hα hβ) η

/-- Sharpness witness for `0 < β`: at $\alpha = 0$, $\beta = 0$, and $T = 0$, distinct
configurations `(fun _ ↦ false)` and `(fun _ ↦ true)` are not jump-reachable. -/
theorem not_isJumpReachable_schellingRate_zero (V : Finset (Fin d → ZMod N)) :
    ¬ IsJumpReachable (schellingRate V 0 0 0) (fun _ ↦ false) (fun _ ↦ true) := by
  have hne : (fun _ : Fin d → ZMod N ↦ false) ≠ (fun _ ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun h 0)
  have hzero : schellingRate V 0 0 0 = 0 := by
    ext ξ₁ ξ₂
    simp only [schellingRate_def, glauberRate_def, cFlipConfig_def, add_zero, mul_zero, zero_mul,
      Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnn : 0 ≤ sameFrac V i ξ₁ := by
      rw [sameFrac_def]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _)
    simp [not_lt.mpr hnn]
  rw [hzero]; intro hreach
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨_, ⟨_, hpos⟩, _⟩
  · exact hne heq
  · exact lt_irrefl 0 hpos

end GeneratorsAndFeller

/-! ### 3. Torus radius, scaling assumptions, and empirical measure -/

section AssumptionsAndEmpiricalMeasure

/-- Origin-centered discrete torus $\ell^\infty$-radius
$\ell_V = \max_{s \in V} \max_{k} |s_k|_{\mathbb{Z}/N\mathbb{Z}}$. -/
def torusBoxRadius {d N : ℕ} (V : Finset (Fin d → ZMod N)) : ℕ :=
  V.sup fun s ↦ Finset.univ.sup fun k ↦ (s k).valMinAbs.natAbs
theorem torusBoxRadius_def {d N : ℕ} (V : Finset (Fin d → ZMod N)) :
    torusBoxRadius V = V.sup fun s ↦ Finset.univ.sup fun k ↦ (s k).valMinAbs.natAbs := rfl
@[simp, grind =] theorem torusBoxRadius_empty {d N : ℕ} :
    torusBoxRadius (∅ : Finset (Fin d → ZMod N)) = 0 := rfl
@[simp, grind =] theorem torusBoxRadius_singleton {d N : ℕ} (s : Fin d → ZMod N) :
    torusBoxRadius ({s} : Finset (Fin d → ZMod N)) =
      Finset.univ.sup fun k ↦ (s k).valMinAbs.natAbs := Finset.sup_singleton
/-- Every coordinate of every element $s \in V$ has minimal residue magnitude at most
`torusBoxRadius V`. -/
theorem natAbs_valMinAbs_le_torusBoxRadius {d N : ℕ} {V : Finset (Fin d → ZMod N)}
    {s : Fin d → ZMod N} (hs : s ∈ V) (k : Fin d) :
    (s k).valMinAbs.natAbs ≤ torusBoxRadius V :=
  (Finset.le_sup (f := fun k : Fin d ↦ (s k).valMinAbs.natAbs) (Finset.mem_univ k)).trans
    (Finset.le_sup
      (f := fun s : Fin d → ZMod N ↦ Finset.univ.sup fun k ↦ (s k).valMinAbs.natAbs) hs)
/-- On $(\mathbb{Z}/N\mathbb{Z})^d$ with $N \ge 1$, `torusBoxRadius V ≤ N / 2`. -/
theorem torusBoxRadius_le_half {d N : ℕ} [NeZero N] (V : Finset (Fin d → ZMod N)) :
    torusBoxRadius V ≤ N / 2 :=
  Finset.sup_le fun s _ ↦ Finset.sup_le fun k _ ↦ ZMod.natAbs_valMinAbs_le (s k)

/-- One-dimensional negative half-line neighborhood condition: every $s \in V$ has strictly
negative minimal signed residue in $\mathbb{Z}/N\mathbb{Z}$. -/
def IsNegHalfLine {N : ℕ} (V : Finset (Fin 1 → ZMod N)) : Prop := ∀ s ∈ V, (s 0).valMinAbs < 0
theorem isNegHalfLine_def {N : ℕ} (V : Finset (Fin 1 → ZMod N)) :
    IsNegHalfLine V = (∀ s ∈ V, (s 0).valMinAbs < 0) := rfl
@[simp, grind =] theorem isNegHalfLine_iff {N : ℕ} {V : Finset (Fin 1 → ZMod N)} :
    IsNegHalfLine V ↔ ∀ s ∈ V, (s 0).valMinAbs < 0 := Iff.rfl
/-- Any `IsNegHalfLine` subset automatically excludes the origin $0$. -/
theorem zero_notMem_of_isNegHalfLine {N : ℕ} {V : Finset (Fin 1 → ZMod N)}
    (hV : IsNegHalfLine V) : (0 : Fin 1 → ZMod N) ∉ V := fun h0 ↦ by
  have hlt := hV 0 h0; simp [ZMod.valMinAbs_zero] at hlt
/-- Positive and negative witnesses for `IsNegHalfLine` on `Fin 1 → ZMod 3`. -/
theorem exists_isNegHalfLine_and_not :
    ∃ V₁ V₂ : Finset (Fin 1 → ZMod 3),
      V₁.Nonempty ∧ V₂.Nonempty ∧ IsNegHalfLine V₁ ∧ ¬ IsNegHalfLine V₂ := by
  refine ⟨{fun _ ↦ 2}, {fun _ ↦ 1}, Finset.singleton_nonempty _, Finset.singleton_nonempty _,
    ?_, ?_⟩
  · rw [isNegHalfLine_iff]; intro s hs; rw [Finset.mem_singleton.mp hs]; decide
  · rw [isNegHalfLine_iff]; push Not; exact ⟨fun _ ↦ 1, Finset.mem_singleton_self _, by decide⟩

/-- Discrete supremum gradient norm
$\|\nabla u\|_\infty = \max_{i \in (\mathbb{Z}/N\mathbb{Z})^d,\, k \in \mathrm{Fin}\,d}
|u(i + e_k) - u(i)|$. -/
noncomputable def discreteGradSup {d N : ℕ} [NeZero N] (u : (Fin d → ZMod N) → ℝ) : ℝ :=
  NNReal.toReal <|
    (Finset.univ : Finset ((Fin d → ZMod N) × Fin d)).sup
      fun p ↦ ‖u (p.1 + Pi.single p.2 1) - u p.1‖₊
theorem discreteGradSup_def {d N : ℕ} [NeZero N] (u : (Fin d → ZMod N) → ℝ) :
    discreteGradSup u = NNReal.toReal
      ((Finset.univ : Finset ((Fin d → ZMod N) × Fin d)).sup
        fun p ↦ ‖u (p.1 + Pi.single p.2 1) - u p.1‖₊) := rfl
/-- Nonnegativity of `discreteGradSup u`. -/
theorem discreteGradSup_nonneg {d N : ℕ} [NeZero N] (u : (Fin d → ZMod N) → ℝ) :
    0 ≤ discreteGradSup u := by rw [discreteGradSup_def]; exact NNReal.coe_nonneg _
/-- Pointwise bound $|u(i + e_k) - u(i)| \le \|\nabla u\|_\infty$. -/
theorem abs_sub_le_discreteGradSup {d N : ℕ} [NeZero N] (u : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) (k : Fin d) :
    |u (i + Pi.single k 1) - u i| ≤ discreteGradSup u := by
  rw [discreteGradSup_def, ← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun p : (Fin d → ZMod N) × Fin d ↦
    ‖u (p.1 + Pi.single p.2 1) - u p.1‖₊) (Finset.mem_univ (i, k))
/-- Characterization of upper bounds on `discreteGradSup u` for $0 \le C$. -/
theorem discreteGradSup_le_iff {d N : ℕ} [NeZero N] {u : (Fin d → ZMod N) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) :
    discreteGradSup u ≤ C ↔
      ∀ (i : Fin d → ZMod N) (k : Fin d), |u (i + Pi.single k 1) - u i| ≤ C := by
  refine ⟨fun h i k ↦ (abs_sub_le_discreteGradSup u i k).trans h, fun h ↦ ?_⟩
  rw [discreteGradSup_def, ← Real.coe_toNNReal C hC, NNReal.coe_le_coe]
  refine Finset.sup_le fun ⟨i, k⟩ _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal C hC]; exact h i k
@[simp] theorem discreteGradSup_const {d N : ℕ} [NeZero N] (c : ℝ) :
    discreteGradSup (fun _ : Fin d → ZMod N ↦ c) = 0 := by
  apply le_antisymm
  · rw [discreteGradSup_le_iff le_rfl]; intro _ _; simp
  · exact discreteGradSup_nonneg _

/-- Logarithmic neighborhood radius growth condition:
$\ell_{V_N} \le \delta (\log N)^{1/d}$ for all $N \in \mathbb{N}_+$. -/
def IsLogBoundedRadius {d : ℕ} (δ : ℝ) (V : ∀ N : ℕ+, Finset (Fin d → ZMod N)) : Prop :=
  0 < δ ∧ ∀ N : ℕ+, (torusBoxRadius (V N) : ℝ) ≤ δ * Real.log (N : ℝ) ^ (1 / (d : ℝ))
theorem isLogBoundedRadius_def {d : ℕ} (δ : ℝ) (V : ∀ N : ℕ+, Finset (Fin d → ZMod N)) :
    IsLogBoundedRadius δ V =
      (0 < δ ∧ ∀ N : ℕ+, (torusBoxRadius (V N) : ℝ) ≤ δ * Real.log (N : ℝ) ^ (1 / (d : ℝ))) := rfl
/-- Uniform strict interior density margin:
$u_0^N(i) \in [\varepsilon, 1 - \varepsilon]$ for all $N$ and $i$. -/
def HasUniformDensityMargin {d : ℕ} (ε : ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) : Prop :=
  0 < ε ∧ ∀ (N : ℕ+) (i : Fin d → ZMod N), u₀ N i ∈ Set.Icc ε (1 - ε)
theorem hasUniformDensityMargin_def {d : ℕ} (ε : ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) :
    HasUniformDensityMargin ε u₀ =
      (0 < ε ∧ ∀ (N : ℕ+) (i : Fin d → ZMod N), u₀ N i ∈ Set.Icc ε (1 - ε)) := rfl
@[simp, grind =] theorem hasUniformDensityMargin_iff {d : ℕ} {ε : ℝ}
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} :
    HasUniformDensityMargin ε u₀ ↔
      0 < ε ∧ ∀ (N : ℕ+) (i : Fin d → ZMod N), u₀ N i ∈ Set.Icc ε (1 - ε) := Iff.rfl
/-- Uniform $O(1/N)$ discrete gradient bound:
$\|\nabla u_0^N\|_\infty \le C_0 / N$ for all $N \in \mathbb{N}_+$. -/
def HasUniformDiscreteGradBound {d : ℕ} (C₀ : ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) : Prop :=
  0 < C₀ ∧ ∀ N : ℕ+, discreteGradSup (u₀ N) ≤ C₀ / (N : ℝ)
theorem hasUniformDiscreteGradBound_def {d : ℕ} (C₀ : ℝ) (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) :
    HasUniformDiscreteGradBound C₀ u₀ =
      (0 < C₀ ∧ ∀ N : ℕ+, discreteGradSup (u₀ N) ≤ C₀ / (N : ℝ)) := rfl
@[simp, grind =] theorem hasUniformDiscreteGradBound_iff {d : ℕ} {C₀ : ℝ}
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} :
    HasUniformDiscreteGradBound C₀ u₀ ↔
      0 < C₀ ∧ ∀ N : ℕ+, discreteGradSup (u₀ N) ≤ C₀ / (N : ℝ) := Iff.rfl
/-- Sub-volume initial relative entropy condition:
$D_{\mathrm{KL}}(\mu_0^N \| \nu_{u_0^N}) \le \mathrm{ofReal}(C N^{d - \varepsilon_0})$ in
$\mathbb{R}_{\ge 0}^\infty$ (automatically ruling out infinite relative entropy). -/
def HasSubvolumeInitEntropy {d : ℕ}
    (μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool))
    (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ C ≥ 0, ∀ N : ℕ+,
    InformationTheory.klDiv (μ₀ N) (bernoulliProdProfile (u₀ N)) ≤
      ENNReal.ofReal (C * (N : ℝ) ^ ((d : ℝ) - ε₀))
theorem hasSubvolumeInitEntropy_def {d : ℕ}
    (μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool))
    (u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ) :
    HasSubvolumeInitEntropy μ₀ u₀ =
      (∃ ε₀ > 0, ∃ C ≥ 0, ∀ N : ℕ+,
        InformationTheory.klDiv (μ₀ N) (bernoulliProdProfile (u₀ N)) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ ((d : ℝ) - ε₀))) := rfl
@[simp, grind =] theorem hasSubvolumeInitEntropy_iff {d : ℕ}
    {μ₀ : ∀ N : ℕ+, Measure ((Fin d → ZMod N) → Bool)}
    {u₀ : ∀ N : ℕ+, (Fin d → ZMod N) → ℝ} :
    HasSubvolumeInitEntropy μ₀ u₀ ↔
      ∃ ε₀ > 0, ∃ C ≥ 0, ∀ N : ℕ+,
        InformationTheory.klDiv (μ₀ N) (bernoulliProdProfile (u₀ N)) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ ((d : ℝ) - ε₀)) := Iff.rfl

/-- Positive and negative witnesses for `IsLogBoundedRadius`, `HasUniformDensityMargin`,
`HasUniformDiscreteGradBound`, and `HasSubvolumeInitEntropy` in dimension $d = 1$. -/
theorem exists_assumptions_witnesses_and_negations :
    (∃ (V₁ V₂ : ∀ N : ℕ+, Finset (Fin 1 → ZMod N)),
      IsLogBoundedRadius 2 V₁ ∧ ¬ IsLogBoundedRadius (-1) V₂) ∧
    (∃ (u₁ u₂ : ∀ N : ℕ+, (Fin 1 → ZMod N) → ℝ),
      HasUniformDensityMargin (1 / 4) u₁ ∧ ¬ HasUniformDensityMargin (1 / 4) u₂ ∧
      HasUniformDiscreteGradBound 1 u₁ ∧ ¬ HasUniformDiscreteGradBound 1 u₂) ∧
    (∃ (μ₁ μ₂ : ∀ N : ℕ+, Measure ((Fin 1 → ZMod N) → Bool))
        (u : ∀ N : ℕ+, (Fin 1 → ZMod N) → ℝ),
      HasSubvolumeInitEntropy μ₁ u ∧ ¬ HasSubvolumeInitEntropy μ₂ u) := by
  let u₂ : ∀ N : ℕ+, (Fin 1 → ZMod N) → ℝ := fun _ i ↦ if i 0 = 0 then 0 else 1
  refine ⟨⟨fun _ ↦ ∅, fun _ ↦ ∅, ⟨by norm_num, fun N ↦ ?_⟩, fun h ↦ by linarith [h.1]⟩,
    ⟨fun _ _ ↦ 1 / 2, u₂, ?_, ?_, ?_, ?_⟩,
    ⟨fun _ ↦ bernoulliProdProfile (fun _ ↦ (0 : ℝ)),
     fun _ ↦ Measure.dirac (fun _ ↦ true), fun _ _ ↦ 0, ?_, ?_⟩⟩
  · simp only [torusBoxRadius_empty, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr N.2)) _)
  · exact ⟨by norm_num, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  · rw [hasUniformDensityMargin_iff]; rintro ⟨_, h⟩
    have h1 := (h 1 0).1; dsimp only [u₂] at h1
    split_ifs at h1 with hc <;> [linarith; exact hc rfl]
  · refine ⟨zero_lt_one, fun N ↦ ?_⟩; rw [discreteGradSup_const]; positivity
  · rw [hasUniformDiscreteGradBound_iff]; rintro ⟨_, h⟩
    let N₂ : ℕ+ := ⟨2, by decide⟩
    have hgrad := (abs_sub_le_discreteGradSup (u₂ N₂) 0 0).trans (h N₂)
    have hne1 : ((0 + Pi.single 0 1 : Fin 1 → ZMod 2) 0) ≠ 0 := by decide
    have hu1 : u₂ N₂ (0 + Pi.single 0 1) = 1 := by
      dsimp only [u₂, N₂]; split_ifs with hc <;> [exact absurd hc hne1; rfl]
    have hu0 : u₂ N₂ 0 = 0 := by
      dsimp only [u₂]; split_ifs with hc <;> [rfl; exact absurd rfl hc]
    rw [hu1, hu0] at hgrad; norm_num [N₂] at hgrad
  · refine ⟨1 / 2, by norm_num, 0, le_rfl, fun _ ↦ ?_⟩; simp
  · rw [hasSubvolumeInitEntropy_iff]
    rintro ⟨ε₀, _, C, _, h⟩
    have h1 : InformationTheory.klDiv (Measure.dirac (fun _ : Fin 1 → ZMod 1 ↦ true))
        (bernoulliProdProfile (fun _ : Fin 1 → ZMod 1 ↦ (0 : ℝ))) ≤
        ENNReal.ofReal (C * ((1 : ℕ) : ℝ) ^ (((1 : ℕ) : ℝ) - ε₀)) := h 1
    have h0 : bernoulliProdProfile (fun _ : Fin 1 → ZMod 1 ↦ (0 : ℝ)) =
        Measure.dirac (fun _ ↦ false) := by
      rw [bernoulliProdProfile_def]
      have hp : (fun _ : Fin 1 → ZMod 1 ↦ Set.projIcc 0 1 zero_le_one (0 : ℝ)) = 0 := by ext; simp
      rw [hp, bernoulliProdMeasure_zero]
    rw [h0] at h1
    have hne : (fun _ : Fin 1 → ZMod 1 ↦ true) ≠ (fun _ ↦ false) := fun hc ↦
      Bool.false_ne_true (congrFun hc 0).symm
    have hnotac : ¬ (Measure.dirac (fun _ : Fin 1 → ZMod 1 ↦ true) ≪
        Measure.dirac (fun _ ↦ false)) := fun hac ↦ by
      have hm := hac (show Measure.dirac (fun _ : Fin 1 → ZMod 1 ↦ false)
        {fun _ ↦ true} = 0 by simp [hne.symm])
      simp at hm
    rw [InformationTheory.klDiv_of_not_ac hnotac] at h1
    exact absurd (h1.trans_lt ENNReal.ofReal_lt_top) (lt_irrefl _)

/-- Rescaled discrete profile measure
$\frac{1}{N^d} \sum_{i \in (\mathbb{Z}/N\mathbb{Z})^d} \mathrm{ofReal}(u_i)\,\delta_{i/N}$ on
$\mathbb{T}^d$ packaged as a `MeasureTheory.FiniteMeasure`. -/
noncomputable def discreteProfileMeasure {d N : ℕ} [NeZero N]
    (u : (Fin d → ZMod N) → ℝ) : MeasureTheory.FiniteMeasure (UnitAddTorus (Fin d)) :=
  ⟨Measure.sum fun i : Fin d → ZMod N ↦
      ENNReal.ofReal (((N : ℝ) ^ d)⁻¹ * u i) • Measure.dirac (torusEmbed i),
   ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩⟩
/-- Underlying `Measure` of `discreteProfileMeasure u`. -/
theorem discreteProfileMeasure_toMeasure {d N : ℕ} [NeZero N]
    (u : (Fin d → ZMod N) → ℝ) :
    (discreteProfileMeasure u : Measure (UnitAddTorus (Fin d))) =
      Measure.sum fun i : Fin d → ZMod N ↦
        ENNReal.ofReal (((N : ℝ) ^ d)⁻¹ * u i) • Measure.dirac (torusEmbed i) := rfl
/-- Empirical measure $\pi^N(\eta) = \frac{1}{N^d} \sum_{i \in (\mathbb{Z}/N\mathbb{Z})^d}
\mathbf{1}_{\eta_i}\,\delta_{i/N}$ on $\mathbb{T}^d$ associated to a configuration $\eta$. -/
noncomputable def schellingEmpMeasure {d N : ℕ} [NeZero N]
    (η : (Fin d → ZMod N) → Bool) : MeasureTheory.FiniteMeasure (UnitAddTorus (Fin d)) :=
  discreteProfileMeasure (fun i ↦ if η i then (1 : ℝ) else 0)
theorem schellingEmpMeasure_def {d N : ℕ} [NeZero N]
    (η : (Fin d → ZMod N) → Bool) :
    schellingEmpMeasure η = discreteProfileMeasure (fun i ↦ if η i then (1 : ℝ) else 0) := rfl
/-- Exact pairing of a continuous test function $\phi : \mathbb{T}^d \to \mathbb{R}$ against
`discreteProfileMeasure u` for nonnegative $u$. -/
theorem integral_discreteProfileMeasure {d N : ℕ} [NeZero N]
    {u : (Fin d → ZMod N) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) :
    ∫ x, ϕ x ∂(discreteProfileMeasure u : Measure (UnitAddTorus (Fin d))) =
      ((N : ℝ) ^ d)⁻¹ * ∑ i : Fin d → ZMod N, u i * ϕ (torusEmbed i) := by
  rw [discreteProfileMeasure_toMeasure]
  have hint : Integrable ϕ (Measure.sum fun i : Fin d → ZMod N ↦
      ENNReal.ofReal (((N : ℝ) ^ d)⁻¹ * u i) • Measure.dirac (torusEmbed i)) :=
    integrable_sum_measure
      (fun i ↦ (integrable_dirac' hϕ.measurable.stronglyMeasurable (by simp)).smul_measure
        ENNReal.ofReal_ne_top)
      Summable.of_finite
  rw [integral_sum_measure hint, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : 0 ≤ ((N : ℝ) ^ d)⁻¹ * u i :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg N) d)) (hu i)
  rw [integral_smul_measure, integral_dirac' ϕ (torusEmbed i) hϕ.measurable.stronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_ofReal hc, mul_assoc]
/-- Exact pairing of a continuous test function $\phi : \mathbb{T}^d \to \mathbb{R}$ against the
empirical measure `schellingEmpMeasure η`. -/
@[simp] theorem integral_schellingEmpMeasure {d N : ℕ} [NeZero N]
    (η : (Fin d → ZMod N) → Bool) {ϕ : UnitAddTorus (Fin d) → ℝ} (hϕ : Continuous ϕ) :
    ∫ x, ϕ x ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))) =
      ((N : ℝ) ^ d)⁻¹ *
        ∑ i : Fin d → ZMod N, (if η i then (1 : ℝ) else 0) * ϕ (torusEmbed i) :=
  integral_discreteProfileMeasure (fun i ↦ by split_ifs <;> norm_num) hϕ
/-- Total mass bound `(schellingEmpMeasure η).mass ≤ 1` for every spin configuration $\eta$. -/
theorem schellingEmpMeasure_mass_le_one {d N : ℕ} [NeZero N]
    (η : (Fin d → ZMod N) → Bool) : (schellingEmpMeasure η).mass ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  have hmass : ((schellingEmpMeasure η).mass : ℝ) =
      ∫ _x, (1 : ℝ) ∂(schellingEmpMeasure η : Measure (UnitAddTorus (Fin d))) := by
    rw [integral_const, smul_eq_mul, mul_one, MeasureTheory.FiniteMeasure.measureReal_eq_coe_coeFn]
    rfl
  rw [← NNReal.coe_le_coe, NNReal.coe_one, hmass, integral_schellingEmpMeasure η continuous_const]
  simp only [mul_one]; rw [inv_mul_le_iff₀ hNpos, mul_one]
  calc ∑ i : Fin d → ZMod N, (if η i then (1 : ℝ) else 0)
      ≤ ∑ _i : Fin d → ZMod N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
    _ = (N : ℝ) ^ d := by simp [ZMod.card]

end AssumptionsAndEmpiricalMeasure

/-! ### 4. Macroscopic phase diagram thresholds and effective potential -/

section PhaseDiagram

/-- Lower segregated stationary density $p^\ell(\beta) = \frac{\beta}{1 + 2\beta}$. -/
noncomputable def schellingPhaseLeft (β : ℝ) : ℝ := β / (1 + 2 * β)
theorem schellingPhaseLeft_def (β : ℝ) : schellingPhaseLeft β = β / (1 + 2 * β) := rfl
/-- Symmetric mixed-phase stationary density $p^c = 1/2$. -/
noncomputable def schellingPhaseCrit : ℝ := 1 / 2
theorem schellingPhaseCrit_def : schellingPhaseCrit = (1 / 2 : ℝ) := rfl
/-- Upper segregated stationary density
$p^r(\beta) = 1 - p^\ell(\beta) = \frac{1 + \beta}{1 + 2\beta}$. -/
noncomputable def schellingPhaseRight (β : ℝ) : ℝ := 1 - schellingPhaseLeft β
theorem schellingPhaseRight_def (β : ℝ) : schellingPhaseRight β = 1 - schellingPhaseLeft β := rfl
/-- Metastable-to-segregated critical threshold
$p^m(\beta) = \sqrt{\frac{\beta}{2(1 + 2\beta)}}$ for $p_0(T)$. -/
noncomputable def schellingPhaseMid (β : ℝ) : ℝ := Real.sqrt (β / (2 * (1 + 2 * β)))
theorem schellingPhaseMid_def (β : ℝ) :
    schellingPhaseMid β = Real.sqrt (β / (2 * (1 + 2 * β))) := rfl
/-- For $0 \le \beta$, $(p^m(\beta))^2 = \frac{\beta}{2(1 + 2\beta)}$. -/
theorem schellingPhaseMid_sq {β : ℝ} (hβ : 0 ≤ β) :
    schellingPhaseMid β ^ 2 = β / (2 * (1 + 2 * β)) :=
  Real.sq_sqrt (div_nonneg hβ (by linarith))

/-- Strict phase-diagram ordering
$0 < p^\ell(\beta) < p^m(\beta) < \frac{1}{2} < p^r(\beta) < 1$ for every $\beta > 0$. -/
theorem schellingPhase_strict_order {β : ℝ} (hβ : 0 < β) :
    0 < schellingPhaseLeft β ∧
      schellingPhaseLeft β < schellingPhaseMid β ∧
      schellingPhaseMid β < 1 / 2 ∧
      (1 / 2 : ℝ) < schellingPhaseRight β ∧
      schellingPhaseRight β < 1 := by
  have hd : 0 < 1 + 2 * β := by linarith
  have hl_pos : 0 < schellingPhaseLeft β := div_pos hβ hd
  have hm_pos : 0 < schellingPhaseMid β := Real.sqrt_pos.mpr (div_pos hβ (by positivity))
  have hlm_sq : schellingPhaseLeft β ^ 2 < schellingPhaseMid β ^ 2 := by
    rw [schellingPhaseLeft_def, schellingPhaseMid_sq hβ.le, div_pow,
      div_lt_div_iff₀ (pow_pos hd 2) (by positivity)]
    nlinarith
  have hlm : schellingPhaseLeft β < schellingPhaseMid β := by
    nlinarith [sq_nonneg (schellingPhaseMid β - schellingPhaseLeft β)]
  have hm_half_sq : schellingPhaseMid β ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    rw [schellingPhaseMid_sq hβ.le, div_lt_iff₀ (by positivity)]; linarith
  have hm_half : schellingPhaseMid β < 1 / 2 := by nlinarith
  refine ⟨hl_pos, hlm, hm_half, ?_, ?_⟩ <;> (rw [schellingPhaseRight_def]; linarith)

/-- Effective macroscopic free-energy density $\gamma_{\infty, \beta}(p)$ governing the $L^2$
gradient-flow structure of the hydrodynamic limit PDE. -/
noncomputable def schellingGammaInf (T β p : ℝ) : ℝ :=
  if p < thresholdMin T then β * (p - 1 / 2) ^ 2 + (p ^ 2 - thresholdMin T ^ 2) / 2
  else if p < 1 - thresholdMin T then β * (p - 1 / 2) ^ 2
  else β * (p - 1 / 2) ^ 2 + ((1 - p) ^ 2 - thresholdMin T ^ 2) / 2
theorem schellingGammaInf_def (T β p : ℝ) :
    schellingGammaInf T β p =
      if p < thresholdMin T then β * (p - 1 / 2) ^ 2 + (p ^ 2 - thresholdMin T ^ 2) / 2
      else if p < 1 - thresholdMin T then β * (p - 1 / 2) ^ 2
      else β * (p - 1 / 2) ^ 2 + ((1 - p) ^ 2 - thresholdMin T ^ 2) / 2 := rfl
private lemma schellingGammaInf_of_le {T β p : ℝ} (hp : p ≤ thresholdMin T) :
    schellingGammaInf T β p = β * (p - 1 / 2) ^ 2 + (p ^ 2 - thresholdMin T ^ 2) / 2 := by
  have hp0 := thresholdMin_le_half T; rw [schellingGammaInf_def]; split_ifs with h1 h2
  · rfl
  · rw [le_antisymm hp (not_lt.mp h1)]; ring
  · have heq1 : p = thresholdMin T := le_antisymm hp (not_lt.mp h1)
    have heq2 : thresholdMin T = 1 / 2 := by linarith
    rw [heq1, heq2]; ring
private lemma schellingGammaInf_of_mem_Icc {T β p : ℝ}
    (hp : p ∈ Set.Icc (thresholdMin T) (1 - thresholdMin T)) :
    schellingGammaInf T β p = β * (p - 1 / 2) ^ 2 := by
  rw [schellingGammaInf_def]; split_ifs with h1 h2
  · exfalso; linarith [hp.1]
  · rfl
  · rw [le_antisymm hp.2 (not_lt.mp h2)]; ring
private lemma schellingGammaInf_of_ge {T β p : ℝ} (hp : 1 - thresholdMin T ≤ p) :
    schellingGammaInf T β p = β * (p - 1 / 2) ^ 2 + ((1 - p) ^ 2 - thresholdMin T ^ 2) / 2 := by
  have hp0 := thresholdMin_le_half T
  rw [schellingGammaInf_def]; split_ifs <;> [linarith; linarith; rfl]
/-- Reflection symmetry $\gamma_{\infty, \beta}(1 - p) = \gamma_{\infty, \beta}(p)$ for all
$T, \beta, p \in \mathbb{R}$. -/
@[simp, grind =] theorem schellingGammaInf_one_sub (T β p : ℝ) :
    schellingGammaInf T β (1 - p) = schellingGammaInf T β p := by
  rcases le_total p (thresholdMin T) with h1 | h1
  · rw [schellingGammaInf_of_le h1, schellingGammaInf_of_ge (by linarith)]; ring
  · rcases le_total p (1 - thresholdMin T) with h2 | h2
    · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩,
        schellingGammaInf_of_mem_Icc ⟨by linarith, by linarith⟩]; ring
    · rw [schellingGammaInf_of_ge h2, schellingGammaInf_of_le (by linarith)]; ring
/-- Continuity of $p \mapsto \gamma_{\infty, \beta}(p)$ on $\mathbb{R}$. -/
theorem continuous_schellingGammaInf (T β : ℝ) : Continuous (schellingGammaInf T β) := by
  have hp0 := thresholdMin_le_half T
  have heq : schellingGammaInf T β = fun p ↦
      β * (p - 1 / 2) ^ 2 + (min p (thresholdMin T) ^ 2 - thresholdMin T ^ 2) / 2 +
        (min (1 - p) (thresholdMin T) ^ 2 - thresholdMin T ^ 2) / 2 := by
    ext p
    rcases le_total p (thresholdMin T) with h1 | h1
    · rw [schellingGammaInf_of_le h1, min_eq_left h1, min_eq_right (by linarith)]; ring
    · rcases le_total p (1 - thresholdMin T) with h2 | h2
      · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩, min_eq_right h1,
          min_eq_right (by linarith)]; ring
      · rw [schellingGammaInf_of_ge h2, min_eq_right h1, min_eq_left (by linarith)]; ring
  rw [heq]; fun_prop
/-- At $p^c = 1/2$, $\gamma_{\infty, \beta}(1/2) = 0$ for all $T, \beta \in \mathbb{R}$. -/
@[simp] theorem schellingGammaInf_crit (T β : ℝ) :
    schellingGammaInf T β schellingPhaseCrit = 0 := by
  have hp0 := thresholdMin_le_half T
  rw [schellingPhaseCrit_def, schellingGammaInf_of_mem_Icc ⟨hp0, by linarith⟩]; ring
private lemma left_branch_complete_sq {β : ℝ} (hβ : 0 < β) (T p : ℝ) :
    β * (p - 1 / 2) ^ 2 + (p ^ 2 - thresholdMin T ^ 2) / 2 =
      ((1 + 2 * β) / 2) * (p - schellingPhaseLeft β) ^ 2 +
        (schellingPhaseMid β ^ 2 - thresholdMin T ^ 2) / 2 := by
  have hd : 1 + 2 * β ≠ 0 := by linarith
  rw [schellingPhaseLeft_def, schellingPhaseMid_sq hβ.le]; field_simp [hd]; ring
/-- Value of $\gamma_{\infty, \beta}$ at $p^\ell(\beta)$ and $p^r(\beta)$ when
$p^\ell(\beta) \le p_0(T)$:
$\gamma_{\infty, \beta}(p^\ell) = \gamma_{\infty, \beta}(p^r) =
\frac{\beta}{4(1 + 2\beta)} - \frac{p_0(T)^2}{2}$. -/
theorem schellingGammaInf_phaseLeft_and_phaseRight {T β : ℝ} (hβ : 0 < β)
    (hle : schellingPhaseLeft β ≤ thresholdMin T) :
    schellingGammaInf T β (schellingPhaseLeft β) =
        β / (4 * (1 + 2 * β)) - thresholdMin T ^ 2 / 2 ∧
      schellingGammaInf T β (schellingPhaseRight β) =
        β / (4 * (1 + 2 * β)) - thresholdMin T ^ 2 / 2 := by
  have hval : schellingGammaInf T β (schellingPhaseLeft β) =
      β / (4 * (1 + 2 * β)) - thresholdMin T ^ 2 / 2 := by
    rw [schellingGammaInf_of_le hle, left_branch_complete_sq hβ T (schellingPhaseLeft β),
      schellingPhaseMid_sq hβ.le]
    field_simp [show 1 + 2 * β ≠ 0 by linarith]; ring
  exact ⟨hval, by rw [schellingPhaseRight_def, schellingGammaInf_one_sub, hval]⟩

/-- **Subcritical & metastable regimes ($p_0(T) < p^m(\beta)$)**: for $\beta > 0$ and
$T \in [0, 1]$ with $p_0(T) < p^m(\beta)$, $\gamma_{\infty, \beta}(p) \ge 0$ everywhere and
$\gamma_{\infty, \beta}(p) = 0$ if and only if $p = 1/2$. -/
theorem schellingGammaInf_eq_zero_iff_of_lt_mid {T β : ℝ} (hT : T ∈ Set.Icc 0 1) (hβ : 0 < β)
    (hpm : thresholdMin T < schellingPhaseMid β) :
    (∀ p : ℝ, 0 ≤ schellingGammaInf T β p) ∧
      ∀ p : ℝ, schellingGammaInf T β p = 0 ↔ p = schellingPhaseCrit := by
  have hp0_nn : 0 ≤ thresholdMin T := (thresholdMin_mem_Icc hT).1
  have hm0 : 0 < schellingPhaseMid β :=
    (schellingPhase_strict_order hβ).1.trans (schellingPhase_strict_order hβ).2.1
  have hm_pos : 0 < schellingPhaseMid β ^ 2 - thresholdMin T ^ 2 := by nlinarith
  have hleft_pos : ∀ p ≤ thresholdMin T, 0 < schellingGammaInf T β p := fun p hp ↦ by
    rw [schellingGammaInf_of_le hp, left_branch_complete_sq hβ T p]
    have hsq : 0 ≤ ((1 + 2 * β) / 2) * (p - schellingPhaseLeft β) ^ 2 := by positivity
    linarith
  refine ⟨fun p ↦ ?_, fun p ↦ ⟨fun hz ↦ ?_, fun hp ↦ hp ▸ schellingGammaInf_crit T β⟩⟩
  · rcases le_total p (thresholdMin T) with h1 | h1
    · exact (hleft_pos p h1).le
    · rcases le_total p (1 - thresholdMin T) with h2 | h2
      · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩]; positivity
      · rw [← schellingGammaInf_one_sub]; exact (hleft_pos (1 - p) (by linarith)).le
  · rcases le_total p (thresholdMin T) with h1 | h1
    · linarith [hleft_pos p h1]
    · rcases le_total p (1 - thresholdMin T) with h2 | h2
      · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩] at hz
        have hsq : (p - 1 / 2) ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left hβ.ne'
        rw [schellingPhaseCrit_def]; nlinarith
      · rw [← schellingGammaInf_one_sub] at hz; linarith [hleft_pos (1 - p) (by linarith)]

/-- **Critical transition ($p_0(T) = p^m(\beta)$)**: for $\beta > 0$ and $p_0(T) = p^m(\beta)$,
$\gamma_{\infty, \beta}(p) \ge 0$ everywhere and $\gamma_{\infty, \beta}(p) = 0$ if and only if
$p \in \{p^\ell(\beta), 1/2, p^r(\beta)\}$. -/
theorem schellingGammaInf_eq_zero_iff_of_eq_mid {T β : ℝ} (hβ : 0 < β)
    (hpm : thresholdMin T = schellingPhaseMid β) :
    (∀ p : ℝ, 0 ≤ schellingGammaInf T β p) ∧
      ∀ p : ℝ, schellingGammaInf T β p = 0 ↔
        p = schellingPhaseLeft β ∨ p = schellingPhaseCrit ∨ p = schellingPhaseRight β := by
  have hord := schellingPhase_strict_order hβ
  have hlp0 : schellingPhaseLeft β ≤ thresholdMin T := (hpm ▸ hord.2.1).le
  have hleft_eq : ∀ p ≤ thresholdMin T,
      schellingGammaInf T β p = ((1 + 2 * β) / 2) * (p - schellingPhaseLeft β) ^ 2 := fun p hp ↦ by
    rw [schellingGammaInf_of_le hp, left_branch_complete_sq hβ T p, hpm]; ring
  refine ⟨fun p ↦ ?_, fun p ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · rcases le_total p (thresholdMin T) with h1 | h1
    · rw [hleft_eq p h1]; positivity
    · rcases le_total p (1 - thresholdMin T) with h2 | h2
      · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩]; positivity
      · rw [← schellingGammaInf_one_sub, hleft_eq (1 - p) (by linarith)]; positivity
  · rcases le_total p (thresholdMin T) with h1 | h1
    · rw [hleft_eq p h1] at hz
      have hsq := (mul_eq_zero.mp hz).resolve_left (show (1 + 2 * β) / 2 ≠ 0 by positivity)
      exact Or.inl (by nlinarith)
    · rcases le_total p (1 - thresholdMin T) with h2 | h2
      · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩] at hz
        have hsq := (mul_eq_zero.mp hz).resolve_left hβ.ne'
        exact Or.inr (Or.inl (by rw [schellingPhaseCrit_def]; nlinarith))
      · rw [← schellingGammaInf_one_sub, hleft_eq (1 - p) (by linarith)] at hz
        have hsq := (mul_eq_zero.mp hz).resolve_left (show (1 + 2 * β) / 2 ≠ 0 by positivity)
        exact Or.inr (Or.inr (by rw [schellingPhaseRight_def]; nlinarith))
  · rintro (rfl | rfl | rfl)
    · rw [hleft_eq _ hlp0]; ring
    · exact schellingGammaInf_crit T β
    · rw [schellingPhaseRight_def, schellingGammaInf_one_sub, hleft_eq _ hlp0]; ring

/-- **Segregated regime ($p^m(\beta) < p_0(T)$)**: for $\beta > 0$ and $p^m(\beta) < p_0(T)$,
$\gamma_{\infty, \beta}(p^\ell) < 0$ is the strict global minimum of $\gamma_{\infty, \beta}$,
attained precisely at $p^\ell(\beta)$ and $p^r(\beta)$. -/
theorem schellingGammaInf_min_iff_of_mid_lt {T β : ℝ} (hβ : 0 < β)
    (hpm : schellingPhaseMid β < thresholdMin T) :
    schellingGammaInf T β (schellingPhaseLeft β) < 0 ∧
      (∀ p : ℝ, schellingGammaInf T β (schellingPhaseLeft β) ≤ schellingGammaInf T β p) ∧
      ∀ p : ℝ, schellingGammaInf T β p = schellingGammaInf T β (schellingPhaseLeft β) ↔
        p = schellingPhaseLeft β ∨ p = schellingPhaseRight β := by
  have hord := schellingPhase_strict_order hβ
  have hlp0 : schellingPhaseLeft β ≤ thresholdMin T := (hord.2.1.trans hpm).le
  have hm_pos : 0 < schellingPhaseMid β := hord.1.trans hord.2.1
  have hmin_val : schellingGammaInf T β (schellingPhaseLeft β) =
      (schellingPhaseMid β ^ 2 - thresholdMin T ^ 2) / 2 := by
    rw [schellingGammaInf_of_le hlp0, left_branch_complete_sq hβ T (schellingPhaseLeft β)]; ring
  have hneg : schellingGammaInf T β (schellingPhaseLeft β) < 0 := by rw [hmin_val]; nlinarith
  have hleft_diff : ∀ p ≤ thresholdMin T,
      schellingGammaInf T β p - schellingGammaInf T β (schellingPhaseLeft β) =
        ((1 + 2 * β) / 2) * (p - schellingPhaseLeft β) ^ 2 := fun p hp ↦ by
    rw [schellingGammaInf_of_le hp, left_branch_complete_sq hβ T p, hmin_val]; ring
  refine ⟨hneg, fun p ↦ ?_, fun p ↦ ⟨fun heq ↦ ?_, ?_⟩⟩
  · rcases le_total p (thresholdMin T) with h1 | h1
    · nlinarith [hleft_diff p h1, sq_nonneg (p - schellingPhaseLeft β)]
    · rcases le_total p (1 - thresholdMin T) with h2 | h2
      · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩]
        linarith [(by positivity : 0 ≤ β * (p - 1 / 2) ^ 2)]
      · nth_rw 2 [← schellingGammaInf_one_sub]
        nlinarith [hleft_diff (1 - p) (by linarith), sq_nonneg (1 - p - schellingPhaseLeft β)]
  · rcases le_total p (thresholdMin T) with h1 | h1
    · have hd := hleft_diff p h1; rw [heq, sub_self] at hd
      have hsq := (mul_eq_zero.mp hd.symm).resolve_left (show (1 + 2 * β) / 2 ≠ 0 by positivity)
      exact Or.inl (by nlinarith)
    · rcases le_total p (1 - thresholdMin T) with h2 | h2
      · rw [schellingGammaInf_of_mem_Icc ⟨h1, h2⟩] at heq
        exfalso; linarith [(by positivity : 0 ≤ β * (p - 1 / 2) ^ 2)]
      · nth_rw 1 [← schellingGammaInf_one_sub] at heq
        have hd := hleft_diff (1 - p) (by linarith); rw [heq, sub_self] at hd
        have hsq := (mul_eq_zero.mp hd.symm).resolve_left (show (1 + 2 * β) / 2 ≠ 0 by positivity)
        exact Or.inr (by rw [schellingPhaseRight_def]; nlinarith)
  · rintro (rfl | rfl)
    · rfl
    · rw [schellingPhaseRight_def, schellingGammaInf_one_sub]

/-- Piecewise-linear derivative $\gamma'_{\infty, \beta}(p)$ of `schellingGammaInf` (equal to
$-\beta(1 - 2p) - g_\infty(p)$ away from the jump points $\{p_0(T), 1 - p_0(T)\}$). -/
noncomputable def schellingGammaInfDeriv (T β p : ℝ) : ℝ :=
  if p ≤ thresholdMin T then 2 * β * (p - 1 / 2) + p
  else if p ≤ 1 - thresholdMin T then 2 * β * (p - 1 / 2)
  else 2 * β * (p - 1 / 2) - (1 - p)
theorem schellingGammaInfDeriv_def (T β p : ℝ) :
    schellingGammaInfDeriv T β p =
      if p ≤ thresholdMin T then 2 * β * (p - 1 / 2) + p
      else if p ≤ 1 - thresholdMin T then 2 * β * (p - 1 / 2)
      else 2 * β * (p - 1 / 2) - (1 - p) := rfl
/-- Away from $\{p_0(T), 1 - p_0(T)\}$, `schellingGammaInf T β` has derivative
`schellingGammaInfDeriv T β p`. -/
theorem hasDerivAt_schellingGammaInf {T β p : ℝ}
    (hne₁ : p ≠ thresholdMin T) (hne₂ : p ≠ 1 - thresholdMin T) :
    HasDerivAt (schellingGammaInf T β) (schellingGammaInfDeriv T β p) p := by
  have hp0 := thresholdMin_le_half T
  have hd_mid : HasDerivAt (fun x : ℝ ↦ β * (x - 1 / 2) ^ 2) (2 * β * (p - 1 / 2)) p := by
    refine ((((hasDerivAt_id' p).sub_const (1 / 2)).fun_pow 2).const_mul β).congr_deriv ?_
    norm_num; ring
  rcases lt_or_gt_of_ne hne₁ with hlt1 | hgt1
  · have hval : schellingGammaInfDeriv T β p = 2 * β * (p - 1 / 2) + p := by
      rw [schellingGammaInfDeriv_def]; split_ifs <;> linarith
    rw [hval]
    refine HasDerivAt.congr_of_eventuallyEq (hd_mid.add ?_)
      (Filter.eventually_of_mem (gt_mem_nhds hlt1) fun x hx ↦ schellingGammaInf_of_le hx.le)
    refine (((hasDerivAt_pow 2 p).sub_const (thresholdMin T ^ 2)).div_const 2).congr_deriv ?_
    ring
  · rcases lt_or_gt_of_ne hne₂ with hlt2 | hgt2
    · have hval : schellingGammaInfDeriv T β p = 2 * β * (p - 1 / 2) := by
        rw [schellingGammaInfDeriv_def]; split_ifs <;> linarith
      rw [hval]
      exact HasDerivAt.congr_of_eventuallyEq hd_mid
        (Filter.eventually_of_mem (Filter.inter_mem (lt_mem_nhds hgt1) (gt_mem_nhds hlt2))
          fun x ⟨hx1, hx2⟩ ↦ schellingGammaInf_of_mem_Icc ⟨hx1.le, hx2.le⟩)
    · have hval : schellingGammaInfDeriv T β p = 2 * β * (p - 1 / 2) - (1 - p) := by
        rw [schellingGammaInfDeriv_def]; split_ifs <;> linarith
      rw [hval]
      refine HasDerivAt.congr_of_eventuallyEq (hd_mid.add ?_)
        (Filter.eventually_of_mem (lt_mem_nhds hgt2) fun x hx ↦ schellingGammaInf_of_ge hx.le)
      refine (((((hasDerivAt_id' p).const_sub 1).fun_pow 2).sub_const
        (thresholdMin T ^ 2)).div_const 2).congr_deriv ?_
      norm_num; ring

private lemma gammaInfDeriv_left_eq {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    2 * β * (x - 1 / 2) + x = (1 + 2 * β) * (x - schellingPhaseLeft β) := by
  rw [schellingPhaseLeft_def]; field_simp [show 1 + 2 * β ≠ 0 by linarith]; ring
private lemma gammaInfDeriv_right_eq {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    2 * β * (x - 1 / 2) - (1 - x) = (1 + 2 * β) * (x - schellingPhaseRight β) := by
  rw [schellingPhaseRight_def, schellingPhaseLeft_def]
  field_simp [show 1 + 2 * β ≠ 0 by linarith]; ring

/-- **Mixing-regime stationary characterization ($p_0(T) < p^\ell(\beta)$)**: for $\beta > 0$, the
unique zero of $\gamma'_{\infty, \beta}(p)$ is $p^c = 1/2$. -/
theorem schellingGammaInfDeriv_eq_zero_iff_of_lt_left {T β : ℝ} (hβ : 0 < β)
    (hpl : thresholdMin T < schellingPhaseLeft β) (p : ℝ) :
    schellingGammaInfDeriv T β p = 0 ↔ p = schellingPhaseCrit := by
  have hord := schellingPhase_strict_order hβ
  have hp0_half : thresholdMin T < 1 / 2 := hpl.trans (hord.2.1.trans hord.2.2.1)
  have hpr : 1 - thresholdMin T > schellingPhaseRight β := by
    rw [schellingPhaseRight_def]; linarith
  rw [schellingGammaInfDeriv_def, schellingPhaseCrit_def]; split_ifs with h1 h2
  · rw [gammaInfDeriv_left_eq hβ]
    exact ⟨fun hz ↦ absurd ((mul_eq_zero.mp hz).resolve_left (by positivity)) (by linarith),
      fun hp ↦ absurd hp (by linarith)⟩
  · exact ⟨fun hz ↦ by linarith [(mul_eq_zero.mp hz).resolve_left (by positivity)],
      fun hp ↦ by rw [hp]; ring⟩
  · rw [gammaInfDeriv_right_eq hβ]
    exact ⟨fun hz ↦ absurd ((mul_eq_zero.mp hz).resolve_left (by positivity)) (by linarith),
      fun hp ↦ absurd hp (by linarith)⟩
/-- **Three-equilibrium stationary characterization ($p^\ell(\beta) < p_0(T) < 1/2$)**: for
$\beta > 0$, $\gamma'_{\infty, \beta}(p) = 0$ if and only if
$p \in \{p^\ell(\beta), 1/2, p^r(\beta)\}$. -/
theorem schellingGammaInfDeriv_eq_zero_iff_of_left_lt {T β : ℝ} (hβ : 0 < β)
    (hpl : schellingPhaseLeft β < thresholdMin T) (hhalf : thresholdMin T < 1 / 2) (p : ℝ) :
    schellingGammaInfDeriv T β p = 0 ↔
      p = schellingPhaseLeft β ∨ p = schellingPhaseCrit ∨ p = schellingPhaseRight β := by
  have hpr : 1 - thresholdMin T < schellingPhaseRight β := by
    rw [schellingPhaseRight_def]; linarith
  rw [schellingGammaInfDeriv_def, schellingPhaseCrit_def]; split_ifs with h1 h2
  · rw [gammaInfDeriv_left_eq hβ]
    refine ⟨fun hz ↦ Or.inl (by linarith [(mul_eq_zero.mp hz).resolve_left (by positivity)]), ?_⟩
    rintro (rfl | rfl | hp) <;> [ring; linarith; (rw [schellingPhaseRight_def] at hp; linarith)]
  · refine ⟨fun hz ↦ Or.inr (Or.inl
      (by linarith [(mul_eq_zero.mp hz).resolve_left (by positivity)])), ?_⟩
    rintro (rfl | rfl | hp) <;> [linarith; ring; linarith]
  · rw [gammaInfDeriv_right_eq hβ]
    refine ⟨fun hz ↦ Or.inr (Or.inr
      (by linarith [(mul_eq_zero.mp hz).resolve_left (by positivity)])), ?_⟩
    rintro (rfl | rfl | rfl) <;> [linarith; linarith; ring]

end PhaseDiagram

end Papers.arxiv_2302_09866
