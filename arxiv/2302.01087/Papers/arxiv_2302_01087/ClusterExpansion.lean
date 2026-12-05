module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Cluster Expansion Proof
   That The Stochastic Exponential Of A Brownian Motion Is A Martingale", arXiv:2302.01087 (v1),
   https://arxiv.org/abs/2302.01087v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.MeasureTheory.Measure.NNReal
public import PaperLib.Probability.Moments.Cumulant
public import PaperLib.Probability.CentralLimitTheorem.JointCumulant

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Time-Ordered Simplex Symmetry and the Gaussian Cluster Expansion

This module formalizes under standard Lean axioms the combinatorial and analytic cluster
expansion machinery for the Doléans–Dade stochastic exponential:

1. **Time-ordering operator and cube–simplex symmetry**: `timeOrderTuple`, `timeOrderProd`, the
   ordered `m`-simplex `timeSimplex m t` inside `timeCube m t = (0, t]^m`, nullity of the
   non-injective coordinate diagonal under product half-line Lebesgue measure, and the `m!`-to-`1`
   symmetry theorem relating hypercube integrals to simplex integrals.
2. **Moment–cumulant partition formulas and Gaussian cumulant truncation**: logarithmic and
   exponential MGF–CGF identities, partition expansion of raw moments into classical cumulants,
   agreement of `ProbabilityTheory.diagCumulant` with `ProbabilityTheory.cumulant`, vanishing of
   Gaussian cumulants in orders `m ≥ 3`, and second-order non-factorization when `v ≠ 0`.
3. **Global Gaussian MGF–CGF power-series cluster expansion**: global `HasSum` convergence of
   `mgfSeriesTerm` and truncation of `cgfSeriesTerm` for `HasLaw X (gaussianReal μ v) P` at every
   `β : ℝ`, proving `∑' m, mgfSeriesTerm X P β m = exp (∑' m, cgfSeriesTerm X P β m)`.
4. **Simplex prefactor counterexamples**: deterministic and Gaussian witnesses showing that
   multiplying the ordered `m`-simplex integral by an extra `1 / m!` double-counts `1 / m!`.

## Main declarations
- `Papers.arxiv_2302_01087.timeOrderTuple`, `Papers.arxiv_2302_01087.timeOrderProd`,
  `Papers.arxiv_2302_01087.timeOrderTuple_three_swap`,
  `Papers.arxiv_2302_01087.timeOrderProd_three_swap`.
- `Papers.arxiv_2302_01087.timeSimplex`, `Papers.arxiv_2302_01087.timeCube`,
  `Papers.arxiv_2302_01087.measure_pi_not_injective_eq_zero`,
  `Papers.arxiv_2302_01087.setIntegral_timeCube_eq_factorial_mul_timeSimplex`,
  `Papers.arxiv_2302_01087.volume_timeSimplex`,
  `Papers.arxiv_2302_01087.setIntegral_timeSimplex_prod_eq_pow_div_factorial`,
  `Papers.arxiv_2302_01087.hasSum_setIntegral_timeSimplex_prod`.
- `Papers.arxiv_2302_01087.log_mgf_eq_cgf`, `Papers.arxiv_2302_01087.exp_cgf_eq_mgf`,
  `Papers.arxiv_2302_01087.cumulant_of_hasLaw_gaussianReal_of_three_le`,
  `Papers.arxiv_2302_01087.diagCumulant_eq_zero_of_three_le_of_gaussian`,
  `Papers.arxiv_2302_01087.moment_eq_sum_finpartition_cumulant_of_gaussian`.
- `Papers.arxiv_2302_01087.mgfSeriesTerm`, `Papers.arxiv_2302_01087.cgfSeriesTerm`,
  `Papers.arxiv_2302_01087.hasSum_cgfSeriesTerm_of_gaussian`,
  `Papers.arxiv_2302_01087.hasSum_mgfSeriesTerm_of_gaussian`,
  `Papers.arxiv_2302_01087.gaussian_cluster_expansion_mgf_eq_exp_cgf`,
  `Papers.arxiv_2302_01087.centered_gaussian_cluster_expansion`.
- `Papers.arxiv_2302_01087.errata_eq_2_7_simplex_extra_factorial_deterministic`,
  `Papers.arxiv_2302_01087.errata_eq_2_7_gaussian_extra_factorial_ne_mgf`.

## Source correspondence
- Definition 2.2 (Eqs. (2.4)–(2.6)): `timeOrderTuple`, `timeOrderProd`,
  `timeOrderTuple_three_swap`, `timeOrderProd_three_swap`,
  `cumulant_of_hasLaw_gaussianReal_of_three_le`, `diagCumulant_eq_zero_of_three_le_of_gaussian`,
  `cumulant_two_eq_moment_two_of_centered_gaussian`.
- Definition 2.3 (Eqs. (2.7)–(2.14)): `timeSimplex`, `timeCube`,
  `setIntegral_timeCube_eq_factorial_mul_timeSimplex`,
  `setIntegral_timeSimplex_prod_eq_pow_div_factorial`, `hasSum_setIntegral_timeSimplex_prod`,
  `moment_two_ne_sq_moment_one_of_gaussian`, `cumulant_two_ne_sq_cumulant_one_of_gaussian`,
  `mgfSeriesTerm`, `cgfSeriesTerm`, `hasSum_mgfSeriesTerm_of_gaussian`,
  `hasSum_cgfSeriesTerm_of_gaussian`.
- Lemma 2.4 (Eqs. (2.15)–(2.18)) and Theorem 2.8 cluster-expansion engine (Eqs. (2.26)–(2.32)):
  `log_mgf_eq_cgf`, `mgf_pos_of_mem_integrableExpSet`, `exp_cgf_eq_mgf`,
  `moment_eq_sum_finpartition_cumulant_of_gaussian`,
  `gaussian_cluster_expansion_mgf_eq_exp_cgf`, `centered_gaussian_cluster_expansion`.

## Formalization Notes
In `arXiv:2302.01087v1`, Definition 2.3 (Eq. (2.7), line 168) and the proof of Theorem 2.8
(Eq. (2.26), line 262) combine an explicit `1 / m!` prefactor with an iterated integral over the
ordered `m`-simplex. Since `timeSimplex m t` already has volume `t^m / m!`, retaining `1 / m!`
divides the `m`-th term by `(m!)^2`; see `hasSum_setIntegral_timeSimplex_prod`,
`errata_eq_2_7_simplex_extra_factorial_deterministic`, and
`errata_eq_2_7_gaussian_extra_factorial_ne_mgf`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2302_01087

/-! ### 1. Time-Ordering Operator, Ordered Simplex, and Cube–Simplex Symmetry -/

/-- The time-ordered rearrangement of an `m`-tuple of nonnegative times `u : Fin m → ℝ≥0` into
nondecreasing order via `Tuple.sort u`. -/
def timeOrderTuple {m : ℕ} (u : Fin m → ℝ≥0) : Fin m → ℝ≥0 := u ∘ Tuple.sort u
/-- Definitional unfolding of `timeOrderTuple` as `u ∘ Tuple.sort u`. -/
theorem timeOrderTuple_def {m : ℕ} (u : Fin m → ℝ≥0) : timeOrderTuple u = u ∘ Tuple.sort u := by rfl
/-- Coordinatewise evaluation of `timeOrderTuple`. -/
@[simp, grind =] theorem timeOrderTuple_apply {m : ℕ} (u : Fin m → ℝ≥0) (q : Fin m) :
    timeOrderTuple u q = u (Tuple.sort u q) := by rfl
/-- The time-ordered tuple `timeOrderTuple u` is monotone nondecreasing. -/
theorem monotone_timeOrderTuple {m : ℕ} (u : Fin m → ℝ≥0) : Monotone (timeOrderTuple u) :=
  Tuple.monotone_sort u
/-- If `u : Fin m → ℝ≥0` is injective, `timeOrderTuple u` is strictly increasing. -/
theorem strictMono_timeOrderTuple_of_injective {m : ℕ} {u : Fin m → ℝ≥0}
    (hu : Function.Injective u) : StrictMono (timeOrderTuple u) :=
  (monotone_timeOrderTuple u).strictMono_of_injective (hu.comp (Tuple.sort u).injective)
/-- Any already monotone time tuple is fixed by `timeOrderTuple`. -/
theorem timeOrderTuple_eq_self_of_monotone {m : ℕ} {u : Fin m → ℝ≥0} (hu : Monotone u) :
    timeOrderTuple u = u := by
  rw [timeOrderTuple_def, Tuple.sort_eq_refl_iff_monotone.mpr hu, Equiv.coe_refl, Function.comp_id]
/-- Permuting the coordinates of `u` leaves `timeOrderTuple` invariant. -/
theorem timeOrderTuple_comp_perm {m : ℕ} (u : Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) :
    timeOrderTuple (u ∘ σ) = timeOrderTuple u := Tuple.comp_perm_comp_sort_eq_comp_sort

/-- The time-ordered product `∏ q, f (timeOrderTuple u q)` of a real-valued observable `f`. -/
def timeOrderProd {m : ℕ} (f : ℝ≥0 → ℝ) (u : Fin m → ℝ≥0) : ℝ :=
  ∏ q : Fin m, f (timeOrderTuple u q)
/-- Definitional unfolding of `timeOrderProd`. -/
theorem timeOrderProd_def {m : ℕ} (f : ℝ≥0 → ℝ) (u : Fin m → ℝ≥0) :
    timeOrderProd f u = ∏ q : Fin m, f (timeOrderTuple u q) := by rfl
/-- Over `0` time coordinates, `timeOrderProd f u = 1`. -/
@[simp, grind =] theorem timeOrderProd_zero (f : ℝ≥0 → ℝ) (u : Fin 0 → ℝ≥0) :
    timeOrderProd f u = 1 := by simp [timeOrderProd]
/-- For a real-valued observable `f`, `timeOrderProd f u` equals the unordered product. -/
theorem timeOrderProd_eq_prod {m : ℕ} (f : ℝ≥0 → ℝ) (u : Fin m → ℝ≥0) :
    timeOrderProd f u = ∏ q : Fin m, f (u q) := Equiv.prod_comp (Tuple.sort u) fun q ↦ f (u q)
/-- Coordinate permutation invariance of `timeOrderProd`. -/
theorem timeOrderProd_perm {m : ℕ} (f : ℝ≥0 → ℝ) (u : Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) :
    timeOrderProd f (u ∘ σ) = timeOrderProd f u := by
  rw [timeOrderProd_def, timeOrderTuple_comp_perm, ← timeOrderProd_def]

/-- Explicit three-time rearrangement: for `t₁ < t₂ < t₃`, `timeOrderTuple ![t₂, t₁, t₃]` sorts
into `![t₁, t₂, t₃]`. -/
theorem timeOrderTuple_three_swap {t₁ t₂ t₃ : ℝ≥0} (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃) :
    timeOrderTuple ![t₂, t₁, t₃] = ![t₁, t₂, t₃] := by
  let u : Fin 3 → ℝ≥0 := ![t₂, t₁, t₃]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hcomp : u ∘ σ = ![t₁, t₂, t₃] := by
    ext i; fin_cases i
    · simp [u, σ]
    · simp [u, σ]
    · have h2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp [u, h2]
  have hmono : Monotone (u ∘ σ) := by
    rw [hcomp]; intro i j hij
    fin_cases i <;> fin_cases j
    exacts [le_rfl, h₁₂.le, (h₁₂.trans h₂₃).le, absurd hij (by decide), le_rfl, h₂₃.le,
      absurd hij (by decide), absurd hij (by decide), le_rfl]
  rw [timeOrderTuple_def, ← Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono, hcomp]

/-- Explicit three-time product: for `t₁ < t₂ < t₃`, `timeOrderProd f ![t₂, t₁, t₃]` evaluates to
`f t₁ * f t₂ * f t₃`. -/
theorem timeOrderProd_three_swap (f : ℝ≥0 → ℝ) {t₁ t₂ t₃ : ℝ≥0} (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃) :
    timeOrderProd f ![t₂, t₁, t₃] = f t₁ * f t₂ * f t₃ := by
  rw [timeOrderProd_def, timeOrderTuple_three_swap h₁₂ h₂₃, Fin.prod_univ_three]; simp

/-- The strictly ordered `m`-simplex of times `0 < u₀ < u₁ < ⋯ < u_{m-1} ≤ t` in `(0, t]^m`. -/
def timeSimplex (m : ℕ) (t : ℝ≥0) : Set (Fin m → ℝ≥0) :=
  {u | (∀ q : Fin m, u q ∈ Set.Ioc 0 t) ∧ StrictMono u}
/-- Definitional unfolding of `timeSimplex`. -/
theorem timeSimplex_def (m : ℕ) (t : ℝ≥0) :
    timeSimplex m t = {u | (∀ q : Fin m, u q ∈ Set.Ioc 0 t) ∧ StrictMono u} := by rfl
/-- Membership characterization for `timeSimplex`. -/
@[simp, grind =] theorem mem_timeSimplex {m : ℕ} {t : ℝ≥0} {u : Fin m → ℝ≥0} :
    u ∈ timeSimplex m t ↔ (∀ q : Fin m, u q ∈ Set.Ioc 0 t) ∧ StrictMono u := by rfl

/-- The `m`-dimensional half-open time hypercube `(0, t]^m`. -/
def timeCube (m : ℕ) (t : ℝ≥0) : Set (Fin m → ℝ≥0) := Set.pi Set.univ fun _ : Fin m ↦ Set.Ioc 0 t
/-- Definitional unfolding of `timeCube`. -/
theorem timeCube_def (m : ℕ) (t : ℝ≥0) :
    timeCube m t = Set.pi Set.univ fun _ : Fin m ↦ Set.Ioc 0 t := by rfl
/-- Membership characterization for `timeCube`. -/
@[simp, grind =] theorem mem_timeCube {m : ℕ} {t : ℝ≥0} {u : Fin m → ℝ≥0} :
    u ∈ timeCube m t ↔ ∀ q : Fin m, u q ∈ Set.Ioc 0 t := by simp [timeCube]
/-- Every strictly ordered tuple in `timeSimplex m t` belongs to `timeCube m t`. -/
theorem timeSimplex_subset_timeCube (m : ℕ) (t : ℝ≥0) : timeSimplex m t ⊆ timeCube m t :=
  fun _ hu ↦ mem_timeCube.mpr hu.1
/-- Measurability of the half-open hypercube `timeCube m t`. -/
theorem measurableSet_timeCube (m : ℕ) (t : ℝ≥0) : MeasurableSet (timeCube m t) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Measurability of the strictly ordered simplex `timeSimplex m t`. -/
theorem measurableSet_timeSimplex (m : ℕ) (t : ℝ≥0) : MeasurableSet (timeSimplex m t) := by
  have hstrict : {u : Fin m → ℝ≥0 | StrictMono u} =
      ⋂ (i : Fin m) (j : Fin m) (_ : i < j), {u : Fin m → ℝ≥0 | u i < u j} := by
    ext u; simp [StrictMono]
  have heq : timeSimplex m t = timeCube m t ∩ {u : Fin m → ℝ≥0 | StrictMono u} := by
    ext u; simp [timeSimplex]
  rw [heq, hstrict]
  exact (measurableSet_timeCube m t).inter <|
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet

private instance instSigmaFiniteNNVolume : SigmaFinite nnvolume :=
  ⟨⟨{ set := fun n : ℕ ↦ Set.Iic (n : ℝ≥0)
      set_mem := fun _ ↦ trivial
      finite := fun _ ↦ by simp
      spanning := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        exact exists_nat_ge x }⟩⟩
private lemma measure_pi_eq_coord_eq_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin m ↦ nnvolume) {u : Fin m → ℝ≥0 | u i = u j} = 0 := by
  let μ : Fin m → Measure ℝ≥0 := fun _ ↦ nnvolume
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ≥0) (· = i)
  have hmp := measurePreserving_piEquivPiSubtypeProd μ (· = i)
  let i₀ : {k : Fin m // k = i} := ⟨i, rfl⟩
  let j₀ : {k : Fin m // k ≠ i} := ⟨j, hij.symm⟩
  let S : Set (({k : Fin m // k = i} → ℝ≥0) × ({k : Fin m // k ≠ i} → ℝ≥0)) :=
    {p | p.1 i₀ = p.2 j₀}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq ((continuous_apply i₀).comp continuous_fst)
      ((continuous_apply j₀).comp continuous_snd)).measurableSet
  have hpre : {u : Fin m → ℝ≥0 | u i = u j} = e ⁻¹' S := by
    ext u; simp [e, S, i₀, j₀, MeasurableEquiv.piEquivPiSubtypeProd]
  change (Measure.pi μ) {u : Fin m → ℝ≥0 | u i = u j} = 0
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply_symm hS_meas]
  refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
  refine measure_mono_null (t := {fun _ : {k : Fin m // k = i} ↦ y j₀})
    (fun x hx ↦ funext fun ⟨k, hk⟩ ↦ by subst hk; exact hx) ?_
  have : Nonempty {k : Fin m // k = i} := ⟨i₀⟩
  exact measure_singleton _

/-- Under the `m`-fold product of half-line Lebesgue measure `nnvolume`, the diagonal locus of
non-injective time tuples `{u : Fin m → ℝ≥0 | ¬ Function.Injective u}` has measure zero. -/
theorem measure_pi_not_injective_eq_zero (m : ℕ) :
    (Measure.pi fun _ : Fin m ↦ nnvolume) {u : Fin m → ℝ≥0 | ¬ Function.Injective u} = 0 := by
  have hunion : {u : Fin m → ℝ≥0 | ¬ Function.Injective u} =
      ⋃ (i : Fin m) (j : Fin m) (_ : i ≠ j), {u : Fin m → ℝ≥0 | u i = u j} := by
    ext u; simp only [Set.mem_ofPred_eq, Function.Injective, Set.mem_iUnion, exists_prop]
    push Not; tauto
  rw [hunion]
  exact measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦
    measure_iUnion_null fun hij ↦ measure_pi_eq_coord_eq_zero hij
private lemma strictMono_comp_perm_iff {m : ℕ} {u : Fin m → ℝ≥0} {σ : Equiv.Perm (Fin m)} :
    StrictMono (u ∘ σ) ↔ Function.Injective u ∧ σ = Tuple.sort u := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hσ⟩ ↦ hσ ▸ strictMono_timeOrderTuple_of_injective hu⟩
  have hinj : Function.Injective u := fun a b hab ↦
    σ.symm.injective (h.injective (by simp [hab] : (u ∘ σ) (σ.symm a) = (u ∘ σ) (σ.symm b)))
  exact ⟨hinj, Tuple.eq_sort_iff.mpr ⟨h.monotone, fun i j _ hij ↦ by rw [h.injective hij]⟩⟩
/-- Every injective time tuple `u : Fin m → ℝ≥0` admits a unique permutation
`σ : Equiv.Perm (Fin m)` (namely `Tuple.sort u`) such that `u ∘ σ` is strictly increasing. -/
theorem existsUnique_perm_strictMono_of_injective {m : ℕ} {u : Fin m → ℝ≥0}
    (hu : Function.Injective u) : ∃! σ : Equiv.Perm (Fin m), StrictMono (u ∘ σ) :=
  ⟨Tuple.sort u, strictMono_timeOrderTuple_of_injective hu,
    fun _ hσ ↦ (strictMono_comp_perm_iff.mp hσ).2⟩

/-- **Cube–simplex symmetry theorem**: for any permutation-invariant function
`F : (Fin m → ℝ≥0) → ℝ` integrable on `timeCube m t = (0, t]^m` with respect to the product
half-line Lebesgue measure, its integral over `timeCube m t` equals `m!` times its integral over
the strictly ordered simplex `timeSimplex m t`. -/
theorem setIntegral_timeCube_eq_factorial_mul_timeSimplex {m : ℕ} {t : ℝ≥0}
    {F : (Fin m → ℝ≥0) → ℝ}
    (hperm : ∀ (σ : Equiv.Perm (Fin m)) (u : Fin m → ℝ≥0), F (u ∘ σ) = F u)
    (hF : IntegrableOn F (timeCube m t) (Measure.pi fun _ : Fin m ↦ nnvolume)) :
    ∫ u in timeCube m t, F u ∂(Measure.pi fun _ : Fin m ↦ nnvolume) =
      (m.factorial : ℝ) * ∫ u in timeSimplex m t, F u ∂(Measure.pi fun _ : Fin m ↦ nnvolume) := by
  let μ : Measure (Fin m → ℝ≥0) := Measure.pi fun _ : Fin m ↦ nnvolume
  let U : Finset (Equiv.Perm (Fin m)) := Finset.univ
  let Φ (σ : Equiv.Perm (Fin m)) : (Fin m → ℝ≥0) ≃ᵐ (Fin m → ℝ≥0) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ≥0) σ).symm
  have hΦ_apply (σ : Equiv.Perm (Fin m)) (u : Fin m → ℝ≥0) : Φ σ u = u ∘ σ := by
    refine funext fun q ↦ ?_
    have hq := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m ↦ ℝ≥0) σ (Φ σ u) q
    rw [MeasurableEquiv.apply_symm_apply] at hq
    exact hq.symm
  have hΦ_mp (σ : Equiv.Perm (Fin m)) : MeasurePreserving (Φ σ) μ μ :=
    (measurePreserving_piCongrLeft (fun _ : Fin m ↦ nnvolume) σ).symm
  let chamber (σ : Equiv.Perm (Fin m)) : Set (Fin m → ℝ≥0) := (Φ σ) ⁻¹' timeSimplex m t
  have hchamber_mem (σ : Equiv.Perm (Fin m)) (u : Fin m → ℝ≥0) :
      u ∈ chamber σ ↔ u ∈ timeCube m t ∧ StrictMono (u ∘ σ) := by
    simp only [chamber, Set.mem_preimage, mem_timeSimplex, hΦ_apply, mem_timeCube,
      Function.comp_apply]
    exact and_congr_left' ⟨fun h q ↦ by simpa using h (σ.symm q), fun h q ↦ h (σ q)⟩
  have hchamber_sub (σ : Equiv.Perm (Fin m)) : chamber σ ⊆ timeCube m t :=
    fun u hu ↦ ((hchamber_mem σ u).mp hu).1
  have hchamber_meas (σ : Equiv.Perm (Fin m)) : MeasurableSet (chamber σ) :=
    (Φ σ).measurable (measurableSet_timeSimplex m t)
  have hdisj : (U : Set (Equiv.Perm (Fin m))).PairwiseDisjoint chamber := fun σ₁ _ σ₂ _ hne ↦
    Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne <|
      (strictMono_comp_perm_iff.mp ((hchamber_mem σ₁ u).mp hu₁).2).2.trans
        (strictMono_comp_perm_iff.mp ((hchamber_mem σ₂ u).mp hu₂).2).2.symm
  have hae : (⋃ σ ∈ U, chamber σ) =ᵐ[μ] timeCube m t := by
    have h1 : μ ((⋃ σ ∈ U, chamber σ) \ timeCube m t) = 0 :=
      measure_mono_null (fun u hu ↦ by
        obtain ⟨σ, _, hσ⟩ := Set.mem_iUnion₂.mp hu.1
        exact (hu.2 (hchamber_sub σ hσ)).elim) measure_empty
    have h2 : μ (timeCube m t \ ⋃ σ ∈ U, chamber σ) = 0 :=
      measure_mono_null (t := {u : Fin m → ℝ≥0 | ¬ Function.Injective u})
        (fun u hu hinj ↦ hu.2 <| Set.mem_iUnion₂.mpr
          ⟨Tuple.sort u, Finset.mem_univ _, (hchamber_mem (Tuple.sort u) u).mpr
            ⟨hu.1, strictMono_timeOrderTuple_of_injective hinj⟩⟩)
        (measure_pi_not_injective_eq_zero m)
    exact ae_eq_set.mpr ⟨h1, h2⟩
  calc
    ∫ u in timeCube m t, F u ∂μ
        = ∫ u in (⋃ σ ∈ U, chamber σ), F u ∂μ := setIntegral_congr_set hae.symm
    _ = ∑ σ ∈ U, ∫ u in chamber σ, F u ∂μ :=
          integral_biUnion_finset U (fun σ _ ↦ hchamber_meas σ) hdisj
            fun σ _ ↦ hF.mono_set (hchamber_sub σ)
    _ = ∑ _σ ∈ U, ∫ v in timeSimplex m t, F v ∂μ := Finset.sum_congr rfl fun σ _ ↦ by
          have hpre := (hΦ_mp σ).setIntegral_preimage_emb (Φ σ).measurableEmbedding F
            (timeSimplex m t)
          have hcongr : ∫ u in chamber σ, F u ∂μ = ∫ u in chamber σ, F (Φ σ u) ∂μ :=
            setIntegral_congr_fun (hchamber_meas σ) fun u _ ↦ by rw [hΦ_apply, hperm]
          rw [hcongr, hpre]
    _ = (m.factorial : ℝ) * ∫ v in timeSimplex m t, F v ∂μ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The real product-Lebesgue measure of `timeCube m t = (0, t]^m` is `t^m`. -/
theorem volume_timeCube (m : ℕ) (t : ℝ≥0) :
    (Measure.pi fun _ : Fin m ↦ (nnvolume : Measure ℝ≥0)).real (timeCube m t) = (t : ℝ) ^ m := by
  rw [measureReal_def, timeCube_def, Measure.pi_pi]; simp [ENNReal.toReal_pow]

/-- The real product-Lebesgue measure of the strictly ordered `m`-simplex `timeSimplex m t` is
`t^m / m!`. -/
theorem volume_timeSimplex (m : ℕ) (t : ℝ≥0) :
    (Measure.pi fun _ : Fin m ↦ (nnvolume : Measure ℝ≥0)).real (timeSimplex m t) =
      (t : ℝ) ^ m / (m.factorial : ℝ) := by
  let μ : Measure (Fin m → ℝ≥0) := Measure.pi fun _ : Fin m ↦ nnvolume
  have hμt : μ (timeCube m t) < ⊤ := by rw [timeCube_def, Measure.pi_pi]; simp
  have hsym := setIntegral_timeCube_eq_factorial_mul_timeSimplex (fun _ _ ↦ rfl)
    (integrableOn_const (C := (1 : ℝ)) hμt.ne)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hsym
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [eq_div_iff hfac, mul_comm, ← hsym, volume_timeCube]

/-- Over `timeCube m t = (0, t]^m`, the integral of `∏ q, f (u q)` equals
`(∫ s in Ioc 0 t, f s ∂nnvolume)^m`. -/
theorem setIntegral_timeCube_prod_eq_pow {m : ℕ} {t : ℝ≥0} {f : ℝ≥0 → ℝ} :
    ∫ u in timeCube m t, (∏ q : Fin m, f (u q)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume) =
      (∫ s in Set.Ioc 0 t, f s ∂nnvolume) ^ m := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  rw [timeCube_def, Measure.restrict_pi_pi]
  simpa using integral_fintype_prod_eq_pow (ι := Fin m) f (μ := nnvolume.restrict (Set.Ioc 0 t))

/-- **Simplex factorization identity**: for `IntegrableOn f (Set.Ioc 0 t) nnvolume`, integrating
`∏ q, f (u q)` over `timeSimplex m t` yields `(∫ s in Ioc 0 t, f s ∂nnvolume)^m / m!`. -/
theorem setIntegral_timeSimplex_prod_eq_pow_div_factorial {m : ℕ} {t : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) :
    ∫ u in timeSimplex m t, (∏ q : Fin m, f (u q)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume) =
      (∫ s in Set.Ioc 0 t, f s ∂nnvolume) ^ m / (m.factorial : ℝ) := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hint_cube : IntegrableOn (fun u : Fin m → ℝ≥0 ↦ ∏ q : Fin m, f (u q)) (timeCube m t)
      (Measure.pi fun _ : Fin m ↦ nnvolume) := by
    rw [IntegrableOn, timeCube_def, Measure.restrict_pi_pi]
    exact Integrable.fintype_prod fun _ : Fin m ↦ hf
  have hsym := setIntegral_timeCube_eq_factorial_mul_timeSimplex
    (fun σ u ↦ Equiv.prod_comp σ fun q ↦ f (u q)) hint_cube
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [eq_div_iff hfac, mul_comm, ← hsym, setIntegral_timeCube_prod_eq_pow]

/-- Time-ordered-product form of `setIntegral_timeSimplex_prod_eq_pow_div_factorial`. -/
theorem setIntegral_timeSimplex_timeOrderProd_eq_pow_div_factorial {m : ℕ} {t : ℝ≥0}
    {f : ℝ≥0 → ℝ} (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) :
    ∫ u in timeSimplex m t, timeOrderProd f u ∂(Measure.pi fun _ : Fin m ↦ nnvolume) =
      (∫ s in Set.Ioc 0 t, f s ∂nnvolume) ^ m / (m.factorial : ℝ) := by
  simp_rw [timeOrderProd_eq_prod]
  exact setIntegral_timeSimplex_prod_eq_pow_div_factorial hf

private lemma hasSum_pow_div_factorial_real (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) :=
  Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x

/-- **Time-ordered simplex exponential series**: for `IntegrableOn f (Set.Ioc 0 t) nnvolume` and
`β : ℝ`, summing `β^m` times the `m`-simplex integral of `∏ q, f (u q)` converges to
`exp(β * ∫ s in Ioc 0 t, f s ∂nnvolume)`. -/
theorem hasSum_setIntegral_timeSimplex_prod {t : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) nnvolume) (β : ℝ) :
    HasSum (fun m : ℕ ↦ β ^ m *
        ∫ u in timeSimplex m t, (∏ q : Fin m, f (u q)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume))
      (Real.exp (β * ∫ s in Set.Ioc 0 t, f s ∂nnvolume)) := by
  have hterm : (fun m : ℕ ↦ β ^ m *
        ∫ u in timeSimplex m t, (∏ q : Fin m, f (u q)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume)) =
      fun m : ℕ ↦ (β * ∫ s in Set.Ioc 0 t, f s ∂nnvolume) ^ m / (m.factorial : ℝ) := by
    ext m; rw [setIntegral_timeSimplex_prod_eq_pow_div_factorial hf, mul_pow, mul_div_assoc']
  exact hterm ▸ hasSum_pow_div_factorial_real (β * ∫ s in Set.Ioc 0 t, f s ∂nnvolume)

/-- **Hypercube exponential series**: over `timeCube m t = (0, t]^m`, the exponential series
carries the explicit prefactor `β^m / m!`. -/
theorem hasSum_setIntegral_timeCube_prod {t : ℝ≥0} {f : ℝ≥0 → ℝ} (β : ℝ) :
    HasSum (fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) *
        ∫ u in timeCube m t, (∏ q : Fin m, f (u q)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume))
      (Real.exp (β * ∫ s in Set.Ioc 0 t, f s ∂nnvolume)) := by
  have hterm : (fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) *
        ∫ u in timeCube m t, (∏ q : Fin m, f (u q)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume)) =
      fun m : ℕ ↦ (β * ∫ s in Set.Ioc 0 t, f s ∂nnvolume) ^ m / (m.factorial : ℝ) := by
    ext m; rw [setIntegral_timeCube_prod_eq_pow, mul_pow, div_mul_eq_mul_div]
  exact hterm ▸ hasSum_pow_div_factorial_real (β * ∫ s in Set.Ioc 0 t, f s ∂nnvolume)

/-! ### 2. MGF–CGF Exponential Relation, Gaussian Cumulants, and Partition Cluster Formula -/

section CumulantsAndPartitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- For any real random variable `X` and measure `P`, `log (mgf X P β) = cgf X P β`. -/
theorem log_mgf_eq_cgf (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) :
    Real.log (mgf X P β) = cgf X P β := by rfl

/-- On a probability space, `0 < mgf X P β` whenever `β ∈ integrableExpSet X P`. -/
theorem mgf_pos_of_mem_integrableExpSet {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {β : ℝ} (hβ : β ∈ integrableExpSet X P) : 0 < mgf X P β :=
  mgf_pos (integrable_of_mem_integrableExpSet hβ)

/-- On a probability space, `exp (cgf X P β) = mgf X P β` whenever `β ∈ integrableExpSet X P`. -/
theorem exp_cgf_eq_mgf {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    {β : ℝ} (hβ : β ∈ integrableExpSet X P) : Real.exp (cgf X P β) = mgf X P β := by
  rw [← log_mgf_eq_cgf, Real.exp_log (mgf_pos_of_mem_integrableExpSet hβ)]

private lemma isProbabilityMeasure_of_hasLaw_gaussianReal {P : Measure Ω} {X : Ω → ℝ}
    {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) : IsProbabilityMeasure P :=
  ⟨calc P Set.univ = P (X ⁻¹' Set.univ) := by rw [Set.preimage_univ]
    _ = (P.map X) Set.univ :=
        (Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ).symm
    _ = (gaussianReal μ v) Set.univ := by rw [hX.map_eq]
    _ = 1 := measure_univ⟩

private lemma integrableExpSet_eq_univ_of_hasLaw_gaussianReal {P : Measure Ω} {X : Ω → ℝ}
    {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) : integrableExpSet X P = Set.univ := by
  ext β; simp only [Set.mem_univ, iff_true]
  have hint : Integrable (fun x : ℝ ↦ Real.exp (β * x)) (P.map X) :=
    hX.map_eq ▸ integrable_exp_mul_gaussianReal β
  exact (integrable_map_measure hint.aestronglyMeasurable hX.aemeasurable).mp hint

private lemma zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal {P : Measure Ω} {X : Ω → ℝ}
    {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    (0 : ℝ) ∈ interior (integrableExpSet X P) := by
  rw [integrableExpSet_eq_univ_of_hasLaw_gaussianReal hX]; simp

/-- First classical cumulant of `X` when `HasLaw X (gaussianReal μ v) P`. -/
theorem cumulant_of_hasLaw_gaussianReal_one {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : cumulant X 1 P = μ := cumulant_gaussianReal_one hX
/-- Second classical cumulant of `X` when `HasLaw X (gaussianReal μ v) P`. -/
theorem cumulant_of_hasLaw_gaussianReal_two {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : cumulant X 2 P = v := cumulant_gaussianReal_two hX
/-- Every classical cumulant of order `m ≥ 3` vanishes when `HasLaw X (gaussianReal μ v) P`. -/
theorem cumulant_of_hasLaw_gaussianReal_of_three_le {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) {m : ℕ} (hm : 3 ≤ m) : cumulant X m P = 0 :=
  cumulant_gaussianReal_of_three_le hX hm

private lemma moment_eq_integral_gaussianReal {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (m : ℕ) :
    moment X m P = ∫ x : ℝ, x ^ m ∂gaussianReal μ v := by
  rw [moment_def]; change ∫ ω, X ω ^ m ∂P = ∫ x : ℝ, x ^ m ∂gaussianReal μ v
  rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]

/-- First raw moment of `X` when `HasLaw X (gaussianReal μ v) P`. -/
theorem moment_one_of_hasLaw_gaussianReal {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : moment X 1 P = μ := by
  have := isProbabilityMeasure_of_hasLaw_gaussianReal hX
  rw [← cumulant_one_eq_moment (zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal hX),
    cumulant_gaussianReal_one hX]
/-- Second raw moment of `X` when `HasLaw X (gaussianReal μ v) P`. -/
theorem moment_two_of_hasLaw_gaussianReal {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : moment X 2 P = (v : ℝ) + μ ^ 2 := by
  have := isProbabilityMeasure_of_hasLaw_gaussianReal hX
  have h2 := cumulant_two_eq_moment (zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal hX)
  rw [cumulant_gaussianReal_two hX, moment_one_of_hasLaw_gaussianReal hX] at h2
  linarith
/-- For a centered Gaussian random variable `HasLaw X (gaussianReal 0 v) P`, the second cumulant
equals `moment X 2 P - (moment X 1 P)^2 = moment X 2 P = v`. -/
theorem cumulant_two_eq_moment_two_of_centered_gaussian {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    cumulant X 2 P = moment X 2 P - (moment X 1 P) ^ 2 ∧
      moment X 2 P - (moment X 1 P) ^ 2 = moment X 2 P ∧ moment X 2 P = v := by
  rw [moment_one_of_hasLaw_gaussianReal hX, moment_two_of_hasLaw_gaussianReal hX,
    cumulant_of_hasLaw_gaussianReal_two hX]
  exact ⟨by ring, by ring, by ring⟩
/-- Second-order moment non-factorization: for `HasLaw X (gaussianReal 0 v) P` with `v ≠ 0`,
`moment X 2 P ≠ (moment X 1 P)^2`. -/
theorem moment_two_ne_sq_moment_one_of_gaussian {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) : moment X 2 P ≠ (moment X 1 P) ^ 2 := by
  rw [moment_two_of_hasLaw_gaussianReal hX, moment_one_of_hasLaw_gaussianReal hX]
  simpa using NNReal.coe_ne_zero.mpr hv
/-- Second-order cumulant non-factorization: for `HasLaw X (gaussianReal 0 v) P` with `v ≠ 0`,
`cumulant X 2 P ≠ (cumulant X 1 P)^2`. -/
theorem cumulant_two_ne_sq_cumulant_one_of_gaussian {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) : cumulant X 2 P ≠ (cumulant X 1 P) ^ 2 := by
  rw [cumulant_of_hasLaw_gaussianReal_two hX, cumulant_of_hasLaw_gaussianReal_one hX]
  simpa using NNReal.coe_ne_zero.mpr hv

private lemma moment_and_diagCumulant_aux {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X P)) (m : ℕ) :
    (moment X m P =
      ∑ π : Finpartition (Finset.univ : Finset (Fin m)), ∏ B ∈ π.parts, cumulant X B.card P) ∧
      (1 ≤ m → diagCumulant m X P = cumulant X m P) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨?_, fun hm ↦ absurd hm (by omega)⟩
      let π₀ : Finpartition (Finset.univ : Finset (Fin 0)) := Finpartition.empty _
      have hempty :
          (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 0)))) = {π₀} := by
        ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        have hu : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.univ_eq_empty
        exact Finpartition.ext (by ext B; simp [π₀, Finpartition.parts_eq_empty_iff.mpr hu])
      rw [hempty, Finset.sum_singleton]; simp [π₀, moment_def]
    | succ n =>
      let S₀ : Finset (Fin (n + 1)) := Finset.univ
      have ha : (0 : Fin (n + 1)) ∈ S₀ := Finset.mem_univ _
      let T := S₀.erase 0
      have hTcard : T.card = n := by
        rw [Finset.card_erase_of_mem ha, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      have hsub_diag {U : Finset (Fin (n + 1))} (hU_pos : 1 ≤ U.card) (hU_lt : U.card < n + 1) :
          setCumulant U (fun I : Finset (Fin (n + 1)) ↦ moment X I.card P) =
            cumulant X U.card P := by
        rw [← (ih U.card hU_lt).2 hU_pos, ← jointCumulant_const_eq_diagCumulant U X P,
          jointCumulant_def]
        exact setCumulant_congr fun I _ _ ↦ by simp [jointMomentSetFun_def, moment_def]
      have hmob_sub {U : Finset (Fin (n + 1))} (hU_lt : U.card < n + 1) :
          moment X U.card P = ∑ Q : Finpartition U, ∏ B ∈ Q.parts, cumulant X B.card P := by
        by_cases hU0 : U.card = 0
        · obtain rfl : U = ∅ := Finset.card_eq_zero.mp hU0
          let Q₀ : Finpartition (∅ : Finset (Fin (n + 1))) := Finpartition.empty _
          have he : (Finset.univ : Finset (Finpartition (∅ : Finset (Fin (n + 1))))) = {Q₀} := by
            ext Q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Finpartition.ext (by ext B; simp [Q₀, Finpartition.parts_eq_empty_iff.mpr rfl])
          rw [he, Finset.sum_singleton]; simp [Q₀, moment_def]
        · rw [eq_sum_finpartition_prod_setCumulant
            (Finset.card_pos.mp (Nat.pos_of_ne_zero hU0))
            (fun I : Finset (Fin (n + 1)) ↦ moment X I.card P)]
          exact Finset.sum_congr rfl fun Q _ ↦ Finset.prod_congr rfl fun B hB ↦
            hsub_diag (Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hB))
              ((Finset.card_le_card (Q.le hB)).trans_lt hU_lt)
      have hdisj (K : T.powerset) : Disjoint (T \ K.1) (insert 0 K.1) :=
        Finset.disjoint_left.mpr fun _ hz hzi ↦ (Finset.mem_insert.mp hzi).elim
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2
      have hunion (K : T.powerset) : (T \ K.1) ∪ insert 0 K.1 = S₀ := by
        ext z; simp only [S₀, T, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_univ, iff_true]
        by_cases hz0 : z = 0 <;> by_cases hzK : z ∈ K.1 <;> tauto
      let eqv : Finpartition S₀ ≃ (K : T.powerset) × Finpartition (T \ K.1) :=
        { toFun := fun P ↦
            ⟨⟨(P.part 0).erase 0, Finset.mem_powerset.mpr
                (Finset.erase_subset_erase 0 (P.le (P.part_mem.mpr ha)))⟩,
             P.ofSubset (Finset.erase_subset (P.part 0) P.parts) (by
               ext x; simp only [T, Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
               exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦
                   ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
                     (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le hIP hxI⟩,
                    fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
                 fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦
                   ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩,
                     P.part_mem.mpr hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
          invFun := fun x ↦ x.2.extend (Finset.insert_ne_empty 0 x.1.1) (hdisj x.1) (hunion x.1)
          left_inv := fun P ↦ by
            ext I; simp [Finset.insert_erase (P.mem_part_self.mpr ha),
              Finset.insert_erase (P.part_mem.mpr ha)]
          right_inv := fun x ↦ by
            let P₀ : Finpartition S₀ :=
              x.2.extend (Finset.insert_ne_empty 0 x.1.1) (hdisj x.1) (hunion x.1)
            have haK : (0 : Fin (n + 1)) ∉ x.1.1 :=
              fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.2 h)).1 rfl
            have hPa : P₀.part 0 = insert 0 x.1.1 :=
              P₀.eq_of_mem_parts (P₀.part_mem.mpr ha) (Finset.mem_insert_self _ _)
                (P₀.mem_part_self.mpr ha) (Finset.mem_insert_self 0 x.1.1)
            have hKval : (P₀.part 0).erase 0 = x.1.1 := by rw [hPa, Finset.erase_insert haK]
            have hnot : insert 0 x.1.1 ∉ x.2.parts := fun h ↦ (Finset.mem_erase.mp
              (Finset.mem_sdiff.mp (x.2.le h (Finset.mem_insert_self 0 x.1.1))).1).1 rfl
            have hheq : ∀ {U V : Finset (Fin (n + 1))} {Q₁ : Finpartition U} {Q₂ : Finpartition V},
                U = V → Q₁.parts = Q₂.parts → HEq Q₁ Q₂ := by
              rintro U _ Q₁ Q₂ rfl hp; exact heq_of_eq (Finpartition.ext hp)
            exact Sigma.ext (Subtype.ext hKval)
              (hheq (by change T \ (P₀.part 0).erase 0 = T \ x.1.1; rw [hKval])
                (by change P₀.parts.erase (P₀.part 0) = x.2.parts; rw [hPa]
                    exact Finset.erase_insert hnot)) }
      have hbell : (∑ π : Finpartition S₀, ∏ B ∈ π.parts, cumulant X B.card P) =
          moment X (n + 1) P := by
        rw [← Equiv.sum_comp eqv.symm, Fintype.sum_sigma]
        have hinner (K : T.powerset) :
            (∑ Q : Finpartition (T \ K.1), ∏ B ∈ (eqv.symm ⟨K, Q⟩).parts, cumulant X B.card P) =
              moment X (n - K.1.card) P * cumulant X (K.1.card + 1) P := by
          have haK : (0 : Fin (n + 1)) ∉ K.1 :=
            fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp K.2 h)).1 rfl
          have hcard_diff : (T \ K.1).card = n - K.1.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp K.2), hTcard]
          have hlt_diff : (T \ K.1).card < n + 1 := by omega
          rw [show (∑ Q : Finpartition (T \ K.1),
                ∏ B ∈ (eqv.symm ⟨K, Q⟩).parts, cumulant X B.card P) =
              (∑ Q : Finpartition (T \ K.1), ∏ B ∈ Q.parts, cumulant X B.card P) *
                cumulant X (K.1.card + 1) P by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
            have hnot : insert (0 : Fin (n + 1)) K.1 ∉ Q.parts := fun h ↦
              (Finset.mem_erase.mp (Finset.mem_sdiff.mp
                (Q.le h (Finset.mem_insert_self 0 K.1))).1).1 rfl
            change ∏ B ∈ insert (insert (0 : Fin (n + 1)) K.1) Q.parts, cumulant X B.card P = _
            rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem haK, mul_comm]]
          rw [← hmob_sub hlt_diff, hcard_diff]
        rw [Finset.sum_congr rfl fun K _ ↦ hinner K,
          Finset.sum_coe_sort T.powerset
            (fun K ↦ moment X (n - K.card) P * cumulant X (K.card + 1) P),
          ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
            fun K hK ↦ Finset.mem_range.mpr
              (by have := Finset.card_le_card (Finset.mem_powerset.mp hK); omega),
          moment_succ_eq_sum_moment_mul_cumulant hX n]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.powersetCard_eq_filter,
          Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.mp hK).2],
          Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hTcard, mul_assoc]
      refine ⟨hbell.symm, fun _ ↦ ?_⟩
      have hne : S₀ ≠ ⊥ := (Finset.univ_nonempty_iff.mpr ⟨0⟩).ne_empty
      let π₀ : Finpartition S₀ := Finpartition.indiscrete hne
      have hmom_diag := integral_pow_eq_sum_finpartition_diagCumulant (Nat.succ_pos n) X P
      have heq : (∑ π : Finpartition S₀, ∏ B ∈ π.parts, diagCumulant B.card X P) =
          ∑ π : Finpartition S₀, ∏ B ∈ π.parts, cumulant X B.card P := by
        rw [← hmom_diag, hbell, moment_def]; rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ π₀)] at heq
      have hrest : (∑ π ∈ Finset.univ.erase π₀, ∏ B ∈ π.parts, diagCumulant B.card X P) =
          ∑ π ∈ Finset.univ.erase π₀, ∏ B ∈ π.parts, cumulant X B.card P := by
        refine Finset.sum_congr rfl fun π hπ ↦ Finset.prod_congr rfl fun B hB ↦ ?_
        have hπ_ne : π ≠ π₀ := (Finset.mem_erase.mp hπ).1
        have hB_pos : 1 ≤ B.card := Finset.one_le_card.mpr (π.nonempty_of_mem_parts hB)
        have hB_lt : B.card < n + 1 := by
          have hBle : B.card ≤ n + 1 := by simpa [S₀] using Finset.card_le_card (π.le hB)
          refine lt_of_le_of_ne hBle fun hcard ↦ hπ_ne ?_
          have hBuniv : B = S₀ := Finset.eq_univ_of_card B (by simpa using hcard)
          have hu_mem : S₀ ∈ π.parts := (congrArg (· ∈ π.parts) hBuniv).mp hB
          refine Finpartition.ext (Finset.ext fun J ↦ ?_)
          simp only [π₀, Finpartition.indiscrete_parts, Finset.mem_singleton]
          refine ⟨fun hJ ↦ by_contra fun hJne ↦ ?_, fun hJ ↦ by rw [hJ]; exact hu_mem⟩
          exact (π.nonempty_of_mem_parts hJ).ne_empty
            (disjoint_self.mp ((π.disjoint hJ hu_mem hJne).mono_right (π.le hJ)))
        exact (ih B.card hB_lt).2 hB_pos
      rw [hrest, show (∏ B ∈ π₀.parts, diagCumulant B.card X P) = diagCumulant (n + 1) X P by
          simp [π₀, S₀],
        show (∏ B ∈ π₀.parts, cumulant X B.card P) = cumulant X (n + 1) P by simp [π₀, S₀]] at heq
      linarith

/-- **Moment–cumulant partition formula**: on a probability space, whenever `0` lies in the open
interior of `integrableExpSet X P`, the `m`-th raw moment equals the sum over all set partitions
`π` of `Fin m` of the product of classical cumulants `cumulant X B.card P` over blocks `B ∈ π`. -/
theorem moment_eq_sum_finpartition_cumulant {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X P)) (m : ℕ) :
    moment X m P =
      ∑ π : Finpartition (Finset.univ : Finset (Fin m)), ∏ B ∈ π.parts, cumulant X B.card P :=
  (moment_and_diagCumulant_aux hX m).1
/-- On a probability space, whenever `0 ∈ interior (integrableExpSet X P)` and `1 ≤ m`, the
combinatorial diagonal cumulant `diagCumulant m X P` coincides with `cumulant X m P`. -/
theorem diagCumulant_eq_cumulant {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X P)) {m : ℕ} (hm : 1 ≤ m) :
    diagCumulant m X P = cumulant X m P := (moment_and_diagCumulant_aux hX m).2 hm

/-- First combinatorial diagonal cumulant of `X` when `HasLaw X (gaussianReal μ v) P`. -/
theorem diagCumulant_one_of_gaussian {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : diagCumulant 1 X P = μ := by
  have := isProbabilityMeasure_of_hasLaw_gaussianReal hX
  rw [diagCumulant_eq_cumulant (zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal hX)
    le_rfl, cumulant_gaussianReal_one hX]
/-- Second combinatorial diagonal cumulant of `X` when `HasLaw X (gaussianReal μ v) P`. -/
theorem diagCumulant_two_of_gaussian {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : diagCumulant 2 X P = v := by
  have := isProbabilityMeasure_of_hasLaw_gaussianReal hX
  rw [diagCumulant_eq_cumulant (zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal hX)
    (by omega), cumulant_gaussianReal_two hX]
/-- Every combinatorial diagonal cumulant `diagCumulant m X P` of order `m ≥ 3` vanishes when
`HasLaw X (gaussianReal μ v) P`. -/
theorem diagCumulant_eq_zero_of_three_le_of_gaussian {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) {m : ℕ} (hm : 3 ≤ m) : diagCumulant m X P = 0 := by
  have := isProbabilityMeasure_of_hasLaw_gaussianReal hX
  rw [diagCumulant_eq_cumulant (zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal hX)
    (by omega), cumulant_gaussianReal_of_three_le hX hm]
/-- **Gaussian partition cluster expansion**: for `HasLaw X (gaussianReal μ v) P`, every raw moment
expands over partitions of `Fin m` into products of `cumulant X B.card P`. -/
theorem moment_eq_sum_finpartition_cumulant_of_gaussian {P : Measure Ω} {X : Ω → ℝ}
    {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) (m : ℕ) :
    moment X m P =
      ∑ π : Finpartition (Finset.univ : Finset (Fin m)), ∏ B ∈ π.parts, cumulant X B.card P := by
  have := isProbabilityMeasure_of_hasLaw_gaussianReal hX
  exact moment_eq_sum_finpartition_cumulant
    (zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal hX) m

end CumulantsAndPartitions

/-! ### 3. Global Power-Series MGF & CGF Cluster Expansion for Gaussian Variables -/

section GaussianPowerSeries

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The `m`-th power-series term `(β^m / m!) * moment X m P` of the moment-generating function. -/
def mgfSeriesTerm (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) (m : ℕ) : ℝ :=
  β ^ m / (m.factorial : ℝ) * moment X m P
/-- Definitional unfolding of `mgfSeriesTerm`. -/
theorem mgfSeriesTerm_def (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) (m : ℕ) :
    mgfSeriesTerm X P β m = β ^ m / (m.factorial : ℝ) * moment X m P := by rfl
/-- On a probability space, `mgfSeriesTerm X P β 0 = 1`. -/
@[simp, grind =] theorem mgfSeriesTerm_zero (X : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (β : ℝ) : mgfSeriesTerm X P β 0 = 1 := by simp [mgfSeriesTerm, moment_def]
/-- First-order moment-series term `β * moment X 1 P`. -/
@[simp, grind =] theorem mgfSeriesTerm_one (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) :
    mgfSeriesTerm X P β 1 = β * moment X 1 P := by simp [mgfSeriesTerm]
/-- Second-order moment-series term `(β^2 / 2) * moment X 2 P`. -/
@[simp, grind =] theorem mgfSeriesTerm_two (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) :
    mgfSeriesTerm X P β 2 = β ^ 2 / 2 * moment X 2 P := by simp [mgfSeriesTerm, Nat.factorial]

/-- The `m`-th power-series term of the cumulant-generating function: `0` at `m = 0` and
`(β^m / m!) * cumulant X m P` for `m ≥ 1`. -/
def cgfSeriesTerm (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else β ^ m / (m.factorial : ℝ) * cumulant X m P
/-- Definitional unfolding of `cgfSeriesTerm`. -/
theorem cgfSeriesTerm_def (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) (m : ℕ) :
    cgfSeriesTerm X P β m = if m = 0 then 0 else β ^ m / (m.factorial : ℝ) * cumulant X m P := by
  rfl
/-- At `m = 0`, `cgfSeriesTerm X P β 0 = 0`. -/
@[simp, grind =] theorem cgfSeriesTerm_zero (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) :
    cgfSeriesTerm X P β 0 = 0 := by rfl
/-- First-order cumulant-series term `β * cumulant X 1 P`. -/
@[simp, grind =] theorem cgfSeriesTerm_one (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) :
    cgfSeriesTerm X P β 1 = β * cumulant X 1 P := by simp [cgfSeriesTerm]
/-- Second-order cumulant-series term `(β^2 / 2) * cumulant X 2 P`. -/
@[simp, grind =] theorem cgfSeriesTerm_two (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) :
    cgfSeriesTerm X P β 2 = β ^ 2 / 2 * cumulant X 2 P := by simp [cgfSeriesTerm, Nat.factorial]
/-- For `m ≠ 0`, `cgfSeriesTerm X P β m = (β^m / m!) * cumulant X m P`. -/
theorem cgfSeriesTerm_of_ne_zero (X : Ω → ℝ) (P : Measure Ω) (β : ℝ) {m : ℕ} (hm : m ≠ 0) :
    cgfSeriesTerm X P β m = β ^ m / (m.factorial : ℝ) * cumulant X m P := ite_eq_right hm

/-- **Gaussian cumulant-series truncation**: for `HasLaw X (gaussianReal μ v) P` and `β : ℝ`,
`cgfSeriesTerm X P β` vanishes outside `{1, 2}` and sums to `β * μ + β^2 * v / 2 = cgf X P β`. -/
theorem hasSum_cgfSeriesTerm_of_gaussian {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (β : ℝ) :
    HasSum (cgfSeriesTerm X P β) (β * μ + β ^ 2 * (v : ℝ) / 2) ∧
      cgf X P β = β * μ + β ^ 2 * (v : ℝ) / 2 := by
  refine ⟨?_, by rw [cgf_gaussianReal hX β]; ring⟩
  have hvanish : ∀ m ∉ ({1, 2} : Finset ℕ), cgfSeriesTerm X P β m = 0 := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [cgfSeriesTerm_of_ne_zero X P β hm0,
        cumulant_gaussianReal_of_three_le hX (by omega), mul_zero]
  have hsum : ∑ m ∈ ({1, 2} : Finset ℕ), cgfSeriesTerm X P β m =
      β * μ + β ^ 2 * (v : ℝ) / 2 := by
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), cgfSeriesTerm_one, cgfSeriesTerm_two,
      cumulant_gaussianReal_one hX, cumulant_gaussianReal_two hX]; ring
  exact hsum ▸ hasSum_sum_of_ne_finset_zero hvanish

private lemma doubleFactorial_div_factorial_two_mul (k : ℕ) :
    ((2 * k - 1 : ℕ)‼ : ℝ) / ((2 * k).factorial : ℝ) = 1 / (2 ^ k * (k.factorial : ℝ)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hdf : (2 * (k + 1) - 1 : ℕ)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      cases k with | zero => rfl | succ j => exact Nat.doubleFactorial_add_two (2 * j + 1)
    have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      change (2 * k + 2).factorial = _
      rw [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), mul_assoc]
    rw [hdf, hfac]; push_cast
    have hodd : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h2kfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
    have hdiv : ((2 * (k : ℝ) + 1) * ((2 * k - 1 : ℕ)‼ : ℝ)) /
          ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ)) =
        (1 / (2 * ((k : ℝ) + 1))) * (((2 * k - 1 : ℕ)‼ : ℝ) / ((2 * k).factorial : ℝ)) := by
      field_simp
    rw [hdiv, ih, Nat.factorial_succ, pow_succ]; push_cast; field_simp

private lemma moment_two_mul_of_centered_gaussian {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (k : ℕ) :
    moment Y (2 * k) P = (v : ℝ) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) := by
  rw [moment_eq_integral_gaussianReal hY (2 * k)]
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k
private lemma moment_two_mul_add_one_of_centered_gaussian {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (k : ℕ) : moment Y (2 * k + 1) P = 0 := by
  rw [moment_eq_integral_gaussianReal hY (2 * k + 1)]
  simpa [centralMoment] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v k
private lemma moment_nonneg_of_centered_gaussian {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (m : ℕ) : 0 ≤ moment Y m P := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [moment_two_mul_of_centered_gaussian hY k]; positivity
  · rw [moment_two_mul_add_one_of_centered_gaussian hY k]

private lemma hasSum_mgfSeriesTerm_of_centered_gaussian {P : Measure Ω} {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) (β : ℝ) :
    HasSum (mgfSeriesTerm Y P β) (Real.exp (β ^ 2 * (v : ℝ) / 2)) := by
  have heven : HasSum (fun k : ℕ ↦ mgfSeriesTerm Y P β (2 * k))
      (Real.exp (β ^ 2 * (v : ℝ) / 2)) := by
    have hterm : (fun k : ℕ ↦ mgfSeriesTerm Y P β (2 * k)) =
        fun k : ℕ ↦ (β ^ 2 * (v : ℝ) / 2) ^ k / (k.factorial : ℝ) := by
      ext k; rw [mgfSeriesTerm_def, moment_two_mul_of_centered_gaussian hY k]
      have h1 : β ^ (2 * k) / ((2 * k).factorial : ℝ) * ((v : ℝ) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ)) =
          (β ^ 2) ^ k * (v : ℝ) ^ k * (((2 * k - 1 : ℕ)‼ : ℝ) / ((2 * k).factorial : ℝ)) := by
        rw [pow_mul]; ring
      rw [h1, doubleFactorial_div_factorial_two_mul k, div_pow, ← mul_pow]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp
    exact hterm ▸ hasSum_pow_div_factorial_real (β ^ 2 * (v : ℝ) / 2)
  have hodd : HasSum (fun k : ℕ ↦ mgfSeriesTerm Y P β (2 * k + 1)) 0 := by
    have h0 : (fun k : ℕ ↦ mgfSeriesTerm Y P β (2 * k + 1)) = 0 := by
      ext k; simp [mgfSeriesTerm_def, moment_two_mul_add_one_of_centered_gaussian hY k]
    exact h0 ▸ hasSum_zero
  simpa using heven.even_add_odd hodd

/-- **Global Gaussian MGF power-series expansion**: for `HasLaw X (gaussianReal μ v) P` and every
`β : ℝ`, `mgfSeriesTerm X P β` sums to `mgf X P β = exp(β * μ + β^2 * v / 2)`. -/
theorem hasSum_mgfSeriesTerm_of_gaussian {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (β : ℝ) :
    HasSum (mgfSeriesTerm X P β) (mgf X P β) ∧
      mgf X P β = Real.exp (β * μ + β ^ 2 * (v : ℝ) / 2) := by
  have hmgf : mgf X P β = Real.exp (β * μ + β ^ 2 * (v : ℝ) / 2) := by
    rw [mgf_gaussianReal hX β]; congr 1; ring
  refine ⟨?_, hmgf⟩; rw [hmgf]
  let Y : Ω → ℝ := fun ω ↦ X ω - μ
  have hY : HasLaw Y (gaussianReal 0 v) P := by simpa [Y] using gaussianReal_sub_const hX μ
  have hY0 : 0 ∈ interior (integrableExpSet Y P) :=
    zero_mem_interior_integrableExpSet_of_hasLaw_gaussianReal hY
  have hsumY := hasSum_mgfSeriesTerm_of_centered_gaussian hY β
  let g : ℕ → ℝ := fun l ↦ (β * μ) ^ l / (l.factorial : ℝ)
  have hsum_g : HasSum g (Real.exp (β * μ)) := hasSum_pow_div_factorial_real (β * μ)
  have hnormY : Summable fun j : ℕ ↦ ‖mgfSeriesTerm Y P β j‖ := by
    have hnonneg : ∀ j : ℕ, 0 ≤ mgfSeriesTerm Y P β j := fun j ↦ by
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · rw [mgfSeriesTerm_def, pow_mul, moment_two_mul_of_centered_gaussian hY k]; positivity
      · simp [mgfSeriesTerm_def, moment_two_mul_add_one_of_centered_gaussian hY k]
    simpa [Real.norm_of_nonneg (hnonneg _)] using hsumY.summable
  have hnorm_g : Summable fun l : ℕ ↦ ‖g l‖ := by
    have hbar : (fun l : ℕ ↦ ‖g l‖) = fun l : ℕ ↦ |β * μ| ^ l / (l.factorial : ℝ) := by
      ext l; simp [g]
    exact hbar ▸ (hasSum_pow_div_factorial_real |β * μ|).summable
  have hprod_sum : Summable fun p : ℕ × ℕ ↦ mgfSeriesTerm Y P β p.1 * g p.2 :=
    (hnormY.mul_of_nonneg hnorm_g (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).of_norm_bounded
      fun p ↦ by rw [norm_mul]
  have hcauchy_sum := summable_sum_mul_range_of_summable_mul hprod_sum
  have hcauchy_eq : ∑' m : ℕ, (∑ j ∈ Finset.range (m + 1), mgfSeriesTerm Y P β j * g (m - j)) =
      Real.exp (β * μ + β ^ 2 * (v : ℝ) / 2) := by
    rw [← hsumY.summable.tsum_mul_tsum_eq_tsum_sum_range hsum_g.summable hprod_sum,
      hsumY.tsum_eq, hsum_g.tsum_eq, ← Real.exp_add]; congr 1; ring
  have hterm_eq : mgfSeriesTerm X P β =
      fun m : ℕ ↦ ∑ j ∈ Finset.range (m + 1), mgfSeriesTerm Y P β j * g (m - j) := by
    ext m
    have hX_pow : (fun ω ↦ X ω ^ m) =
        fun ω ↦ ∑ j ∈ Finset.range (m + 1), Y ω ^ j * μ ^ (m - j) * (m.choose j : ℝ) := by
      ext ω; rw [show X ω = Y ω + μ by simp [Y], add_pow]
    have hmom : moment X m P =
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * moment Y j P * μ ^ (m - j) := by
      rw [moment_def]; change ∫ ω, X ω ^ m ∂P = _
      rw [hX_pow, integral_finsetSum (Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfn : (fun ω ↦ Y ω ^ j * μ ^ (m - j) * (m.choose j : ℝ)) =
            fun ω ↦ ((m.choose j : ℝ) * μ ^ (m - j)) * Y ω ^ j := by ext ω; ring
        have hij : (∫ ω, Y ω ^ j ∂P) = moment Y j P := by rw [moment_def]; rfl
        rw [hfn, integral_const_mul, hij]; ring
      · intro j _
        exact ((integrable_pow_of_zero_mem_interior_integrableExpSet hY0 j).mul_const _).mul_const _
    rw [mgfSeriesTerm_def, hmom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hmchoose : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hmjfac : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    have hβpow : β ^ m = β ^ j * β ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
    rw [mgfSeriesTerm_def]; dsimp only [g]
    rw [hβpow, mul_pow, ← hchoose]; field_simp
  exact hterm_eq.symm ▸ hcauchy_eq ▸ hcauchy_sum.hasSum

/-- **Gaussian cluster-expansion MGF = exp(CGF) theorem**: for `HasLaw X (gaussianReal μ v) P` and
every `β : ℝ`, `∑' m, mgfSeriesTerm X P β m = exp (∑' m, cgfSeriesTerm X P β m)` and both equal
`∫ ω, exp(β * X ω) ∂P = exp(β * μ + (1/2) * β^2 * v)`. -/
theorem gaussian_cluster_expansion_mgf_eq_exp_cgf {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (β : ℝ) :
    (∑' m : ℕ, mgfSeriesTerm X P β m) = Real.exp (∑' m : ℕ, cgfSeriesTerm X P β m) ∧
      (∫ ω, Real.exp (β * X ω) ∂P) = (∑' m : ℕ, mgfSeriesTerm X P β m) ∧
      (∫ ω, Real.exp (β * X ω) ∂P) = Real.exp (β * μ + (1 / 2) * β ^ 2 * (v : ℝ)) := by
  obtain ⟨hsumM, hmgf⟩ := hasSum_mgfSeriesTerm_of_gaussian hX β
  obtain ⟨hsumC, _⟩ := hasSum_cgfSeriesTerm_of_gaussian hX β
  have htsumM : (∑' m : ℕ, mgfSeriesTerm X P β m) = Real.exp (β * μ + β ^ 2 * (v : ℝ) / 2) := by
    rw [hsumM.tsum_eq, hmgf]
  have hint : (∫ ω, Real.exp (β * X ω) ∂P) = mgf X P β := rfl
  refine ⟨by rw [htsumM, hsumC.tsum_eq], by rw [hint, hsumM.tsum_eq], ?_⟩
  rw [hint, hmgf]; congr 1; ring

/-- **Centered Gaussian `β = 1` cluster expansion**: for `HasLaw X (gaussianReal 0 v) P`,
`∫ ω, exp(X ω) ∂P = ∑' m, (1 / m!) * moment X m P`, which equals
`exp(∑' m, cgfSeriesTerm X P 1 m) = exp((1/2) * v)`. -/
theorem centered_gaussian_cluster_expansion {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    (∫ ω, Real.exp (X ω) ∂P) = (∑' m : ℕ, (1 / (m.factorial : ℝ)) * moment X m P) ∧
      (∑' m : ℕ, (1 / (m.factorial : ℝ)) * moment X m P) =
        Real.exp (∑' m : ℕ, cgfSeriesTerm X P 1 m) ∧
      Real.exp (∑' m : ℕ, cgfSeriesTerm X P 1 m) = Real.exp ((1 / 2) * (v : ℝ)) := by
  obtain ⟨hMC, hIM, hIE⟩ := gaussian_cluster_expansion_mgf_eq_exp_cgf hX 1
  have hterm : (fun m : ℕ ↦ mgfSeriesTerm X P 1 m) =
      fun m : ℕ ↦ (1 / (m.factorial : ℝ)) * moment X m P := by ext m; simp [mgfSeriesTerm_def]
  have hexp : (∫ ω, Real.exp (1 * X ω) ∂P) = ∫ ω, Real.exp (X ω) ∂P := by simp
  rw [hterm] at hMC hIM; rw [hexp] at hIM hIE
  exact ⟨hIM, hMC, by rw [← hMC, ← hIM, hIE]; congr 1; ring⟩

end GaussianPowerSeries

/-! ### 4. Simplex `1 / m!` Double-Counting Counterexamples -/

private lemma one_div_sq_factorial_le_one_div_factorial (m : ℕ) :
    1 / ((m.factorial : ℝ) ^ 2) ≤ 1 / (m.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := mod_cast Nat.succ_le_of_lt m.factorial_pos
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **Deterministic simplex double-counting counterexample**: for the constant observable `1` on
`(0, 1]` at `β = 1`, multiplying the `m`-simplex integral by an additional `1 / m!` factor yields
the summable series `∑' m, 1 / (m!)^2`, which is strictly smaller than `exp 1`. -/
theorem errata_eq_2_7_simplex_extra_factorial_deterministic :
    Summable (fun m : ℕ ↦ (1 / (m.factorial : ℝ)) *
        ∫ _u in timeSimplex m 1, (∏ _q : Fin m, (1 : ℝ)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume)) ∧
      (∑' m : ℕ, (1 / (m.factorial : ℝ)) *
          ∫ _u in timeSimplex m 1, (∏ _q : Fin m, (1 : ℝ))
            ∂(Measure.pi fun _ : Fin m ↦ nnvolume)) =
        (∑' m : ℕ, 1 / ((m.factorial : ℝ) ^ 2)) ∧
      (∑' m : ℕ, 1 / ((m.factorial : ℝ) ^ 2)) < Real.exp 1 ∧
      (∑' m : ℕ, (1 / (m.factorial : ℝ)) *
          ∫ _u in timeSimplex m 1, (∏ _q : Fin m, (1 : ℝ))
            ∂(Measure.pi fun _ : Fin m ↦ nnvolume)) ≠
        Real.exp (∫ _s in Set.Ioc 0 1, (1 : ℝ) ∂nnvolume) := by
  have hμ1 : nnvolume (Set.Ioc 0 1) < ⊤ := by simp
  have hf1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Ioc 0 1) nnvolume :=
    integrableOn_const hμ1.ne
  have hint1 : (∫ _s in Set.Ioc 0 1, (1 : ℝ) ∂nnvolume) = 1 := by simp [measureReal_def]
  have hterm : (fun m : ℕ ↦ (1 / (m.factorial : ℝ)) *
        ∫ _u in timeSimplex m 1, (∏ _q : Fin m, (1 : ℝ)) ∂(Measure.pi fun _ : Fin m ↦ nnvolume)) =
      fun m : ℕ ↦ 1 / ((m.factorial : ℝ) ^ 2) := by
    ext m; rw [setIntegral_timeSimplex_prod_eq_pow_div_factorial hf1, hint1, one_pow]; ring
  have hexp : HasSum (fun m : ℕ ↦ 1 / (m.factorial : ℝ)) (Real.exp 1) := by
    simpa using hasSum_pow_div_factorial_real 1
  have hnonneg : ∀ m : ℕ, (0 : ℝ) ≤ 1 / ((m.factorial : ℝ) ^ 2) := fun _ ↦ by positivity
  have hle := one_div_sq_factorial_le_one_div_factorial
  have hsum_sq : Summable (fun m : ℕ ↦ 1 / ((m.factorial : ℝ) ^ 2)) :=
    .of_nonneg_of_le hnonneg hle hexp.summable
  have hlt2 : 1 / (((2 : ℕ).factorial : ℝ) ^ 2) < 1 / ((2 : ℕ).factorial : ℝ) := by
    norm_num [Nat.factorial]
  have htsum_lt : (∑' m : ℕ, 1 / ((m.factorial : ℝ) ^ 2)) < Real.exp 1 :=
    hexp.tsum_eq ▸ hexp.summable.tsum_lt_tsum_of_nonneg hnonneg hle hlt2
  exact ⟨hterm ▸ hsum_sq, by rw [hterm], htsum_lt, by rw [hterm, hint1]; exact htsum_lt.ne⟩

/-- **Gaussian simplex double-counting counterexample**: for any centered Gaussian random variable
`HasLaw X (gaussianReal 0 v) P` with `v ≠ 0`, dividing `moment X m P` by `(m!)^2` yields a
summable series strictly less than `mgf X P 1 = exp((1/2) * v)`. -/
theorem errata_eq_2_7_gaussian_extra_factorial_ne_mgf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : v ≠ 0) :
    Summable (fun m : ℕ ↦ (1 / ((m.factorial : ℝ) ^ 2)) * moment X m P) ∧
      (∑' m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m P) < mgf X P 1 ∧
      (∑' m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m P) ≠ mgf X P 1 ∧
      mgf X P 1 = Real.exp ((1 / 2) * (v : ℝ)) := by
  obtain ⟨hsumM, hmgf⟩ := hasSum_mgfSeriesTerm_of_gaussian hX 1
  have hmgf1 : mgf X P 1 = Real.exp ((1 / 2) * (v : ℝ)) := by rw [hmgf]; congr 1; ring
  have hnonneg : ∀ m : ℕ, 0 ≤ (1 / ((m.factorial : ℝ) ^ 2)) * moment X m P := fun m ↦
    mul_nonneg (by positivity) (moment_nonneg_of_centered_gaussian hX m)
  have hle : ∀ m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m P ≤ mgfSeriesTerm X P 1 m := by
    intro m; rw [mgfSeriesTerm_def, one_pow]
    exact mul_le_mul_of_nonneg_right (one_div_sq_factorial_le_one_div_factorial m)
      (moment_nonneg_of_centered_gaussian hX m)
  have hsum_sq : Summable (fun m : ℕ ↦ (1 / ((m.factorial : ℝ) ^ 2)) * moment X m P) :=
    .of_nonneg_of_le hnonneg hle hsumM.summable
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hm2 : moment X 2 P = (v : ℝ) := by simpa using moment_two_of_hasLaw_gaussianReal hX
  have hlt2 : (1 / (((2 : ℕ).factorial : ℝ) ^ 2)) * moment X 2 P < mgfSeriesTerm X P 1 2 := by
    rw [mgfSeriesTerm_two, hm2]; norm_num [Nat.factorial]; linarith
  have htsum_lt : (∑' m : ℕ, (1 / ((m.factorial : ℝ) ^ 2)) * moment X m P) < mgf X P 1 :=
    hsumM.tsum_eq ▸ hsumM.summable.tsum_lt_tsum_of_nonneg hnonneg hle hlt2
  exact ⟨hsum_sq, htsum_lt, htsum_lt.ne, hmgf1⟩

end Papers.arxiv_2302_01087
