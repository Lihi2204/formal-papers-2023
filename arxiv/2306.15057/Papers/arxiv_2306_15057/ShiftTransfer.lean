module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Yaofeng Su,
   "Estimates of constants in the limit theorems for chaotic dynamical systems",
   arXiv:2306.15057 (v1), https://arxiv.org/abs/2306.15057. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.PiNat
/-!
# One-Sided Shift Space, Ruelle Transfer Operator, and Correlation Decay Bound

Formalizes under standard Lean axioms the symbolic shift space, Ruelle transfer operator,
equilibrium measure existence/uniqueness/duality, and explicit exponential correlation decay bound
from Leonid A. Bunimovich and Yaofeng Su, *Estimates of constants in the limit theorems for chaotic
dynamical systems*, `arXiv:2306.15057v1`.

## Main declarations
- `ShiftSpace`, `leftShift`, `prepend`, `prependWord`, `shiftDist`, `supNorm`,
  `IsShiftLipschitzWith`, `IsShiftLipschitz`, `shiftLipSeminorm`, `shiftLipNorm`.
- `IsNormalizedPotential`, `transferOp`, `couplingGamma`, `couplingChainDist`,
  `couplingReturnProb`, `firstReturnProb`, `mixingParamA`, `mixingExponentU`, `mixingUpperBoundZ0`.
- `IsEquilibriumState`, `dualMeasure`, `existsUnique_equilibriumState`, `equilibriumMeasure`,
  `correlation_decay_error_le`, `correlation_decay_error_shiftLipNorm_le`,
  `bernoulliEquilibriumBool` (all under `Papers.arxiv_2306_15057`).
## Source correspondence
Corresponds to `template.tex` (`arXiv:2306_15057v1`), Section 2
Definition `\label{shift}` (lines 215–232), Theorem `\label{correlation}` (lines 243–249), and
Section 3 proof (lines 279–302).
## Formalization Notes
None.
-/
@[expose] public section
open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported
namespace MeasureTheory
/-- An $L^1$–$L^\infty$ transfer operator `P` for `(T, μ)`. -/
def IsTransferOperator {α : Type*} [MeasurableSpace α] (T : α → α) (μ : Measure α)
    (P : (α → ℝ) → (α → ℝ)) : Prop :=
  ∀ φ : α → ℝ, Integrable φ μ → Integrable (P φ) μ ∧
    ∀ g : α → ℝ, MemLp g ∞ μ → ∫ y, g (T y) * φ y ∂μ = ∫ x, g x * P φ x ∂μ
namespace IsTransferOperator
variable {α : Type*} [MeasurableSpace α] {T : α → α} {μ : Measure α} {P : (α → ℝ) → (α → ℝ)}
lemma integrable (hP : IsTransferOperator T μ P) {φ : α → ℝ} (hφ : Integrable φ μ) :
    Integrable (P φ) μ := (hP φ hφ).1
lemma integral_mul (hP : IsTransferOperator T μ P) {φ g : α → ℝ} (hφ : Integrable φ μ)
    (hg : MemLp g ∞ μ) : ∫ x, g x * P φ x ∂μ = ∫ y, g (T y) * φ y ∂μ := ((hP φ hφ).2 g hg).symm
lemma integral_eq (hP : IsTransferOperator T μ P) {φ : α → ℝ} (hφ : Integrable φ μ) :
    ∫ x, P φ x ∂μ = ∫ x, φ x ∂μ := by simpa using hP.integral_mul hφ (memLp_top_const (1 : ℝ))
lemma integral_set (hP : IsTransferOperator T μ P) (hT : Measurable T)
    {φ : α → ℝ} (hφ : Integrable φ μ) {s : Set α} (hs : MeasurableSet s) :
    ∫ x in s, P φ x ∂μ = ∫ y in T ⁻¹' s, φ y ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator (hT hs),
    show s.indicator (P φ) = fun x ↦ s.indicator (1 : α → ℝ) x * P φ x from
      funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx],
    show (T ⁻¹' s).indicator φ = fun y ↦ s.indicator (1 : α → ℝ) (T y) * φ y from
      funext fun y ↦ by by_cases hy : T y ∈ s <;> simp [hy]]
  exact hP.integral_mul hφ (memLp_top_of_bound (measurable_const.indicator hs).aestronglyMeasurable
    1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]))
lemma iterate (hP : IsTransferOperator T μ P) (hT : MeasurePreserving T μ μ) :
    ∀ n : ℕ, IsTransferOperator (T^[n]) μ (P^[n])
  | 0 => fun _ hφ ↦ ⟨hφ, fun _ _ ↦ rfl⟩
  | n + 1 => fun φ hφ ↦ by
    have hn := hP.iterate hT n; have hPφ := hP.integrable hφ
    refine ⟨by simpa [Function.iterate_succ_apply] using hn.integrable hPφ, fun g hg ↦ ?_⟩
    simp only [Function.iterate_succ_apply]
    rw [(hP φ hφ).2 (fun x ↦ g (T^[n] x)) (hg.comp_measurePreserving (hT.iterate n)),
      (hn (P φ) hPφ).2 g hg]
lemma iterate_comp_ae_eq_condExp [IsFiniteMeasure μ] (hP : IsTransferOperator T μ P)
    (hT : MeasurePreserving T μ μ) {φ : α → ℝ} (hφ : Integrable φ μ) (n : ℕ) :
    (fun x ↦ P^[n] φ (T^[n] x)) =ᵐ[μ] μ[φ | MeasurableSpace.comap (T^[n]) inferInstance] := by
  have hTn := hT.iterate n; have hPn := hP.iterate hT n; have hPnφ := hPn.integrable hφ
  refine ae_eq_condExp_of_forall_setIntegral_eq (hT.measurable.iterate n).comap_le hφ
    (fun _ _ _ ↦ (hTn.integrable_comp_of_integrable hPnφ).integrableOn) (fun s hs _ ↦ ?_)
    ⟨fun x ↦ hPnφ.aestronglyMeasurable.mk (P^[n] φ) (T^[n] x),
      (hPnφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
        (comap_measurable (T^[n]))).stronglyMeasurable,
      hTn.quasiMeasurePreserving.ae_eq_comp hPnφ.aestronglyMeasurable.ae_eq_mk⟩
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨s', hs', rfl⟩
  rw [← setIntegral_map hs' (by rw [hTn.map_eq]; exact hPnφ.aestronglyMeasurable) hTn.aemeasurable,
    hTn.map_eq]; exact hPn.integral_set (hT.measurable.iterate n) hφ hs'
lemma iterate_comp_ae_eq [IsFiniteMeasure μ] (hP : IsTransferOperator T μ P)
    (hT : MeasurePreserving T μ μ) {φ : α → ℝ} (hφ : Integrable φ μ) {k m : ℕ} (hkm : k ≤ m) :
    P^[m] (fun y ↦ φ (T^[k] y)) =ᵐ[μ] P^[m - k] φ := by
  have hTk := hT.iterate k; have hPm := hP.iterate hT m; have hPd := hP.iterate hT (m - k)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ)
    (fun _ _ _ ↦ (hPm.integrable (hTk.integrable_comp_of_integrable hφ)).integrableOn)
    (fun _ _ _ ↦ (hPd.integrable hφ).integrableOn) fun s hs _ ↦ ?_
  change ∫ x in s, P^[m] (φ ∘ T^[k]) x ∂μ = _
  rw [hPm.integral_set (hT.measurable.iterate m) (hTk.integrable_comp_of_integrable hφ) hs,
    hPd.integral_set (hT.measurable.iterate (m - k)) hφ hs,
    show T^[m] ⁻¹' s = T^[k] ⁻¹' (T^[m - k] ⁻¹' s) by
      rw [← Set.preimage_comp, ← Function.iterate_add, Nat.sub_add_cancel hkm]]
  simp only [Function.comp_apply]; rw [← setIntegral_map ((hT.measurable.iterate (m - k)) hs)
    (by rw [hTk.map_eq]; exact hφ.aestronglyMeasurable) hTk.aemeasurable, hTk.map_eq]
end IsTransferOperator
end MeasureTheory
namespace Papers.arxiv_2306_15057
/-! ### 1. One-sided shift space, cylinder topology, and Borel measurable structure -/
/-- One-sided full shift space $\mathbb{A} = S^{\mathbb{N}}$ of infinite sequences over $S$. -/
structure ShiftSpace (S : Type*) where
  /-- Underlying coordinate sequence $\mathbb{N} \to S$. -/
  seq : ℕ → S
/-- Coordinate evaluation coercion `x n` for `x : ShiftSpace S`. -/
instance instCoeFunShiftSpace (S : Type*) : CoeFun (ShiftSpace S) (fun _ ↦ ℕ → S) :=
  ⟨ShiftSpace.seq⟩
@[simp] lemma ShiftSpace.mk_apply {S : Type*} (s : ℕ → S) (n : ℕ) : (ShiftSpace.mk s) n = s n := rfl
@[simp] lemma ShiftSpace.coe_mk {S : Type*} (s : ℕ → S) : ⇑(ShiftSpace.mk s) = s := rfl
@[simp] lemma ShiftSpace.mk_coe {S : Type*} (x : ShiftSpace S) : ShiftSpace.mk (⇑x) = x := rfl
@[ext] lemma ShiftSpace.ext {S : Type*} {x y : ShiftSpace S} (h : ∀ n, x n = y n) : x = y := by
  cases x; cases y; congr; exact funext h
/-- Nonemptiness of `ShiftSpace S` from nonemptiness of the alphabet $S$. -/
instance instNonemptyShiftSpace (S : Type*) [Nonempty S] : Nonempty (ShiftSpace S) :=
  ⟨⟨fun _ ↦ Classical.arbitrary S⟩⟩
/-- Inhabited instance on `ShiftSpace S` from an inhabited alphabet $S$. -/
instance instInhabitedShiftSpace (S : Type*) [Inhabited S] : Inhabited (ShiftSpace S) :=
  ⟨⟨fun _ ↦ default⟩⟩
/-- Subsingleton instance on `ShiftSpace S` when $S$ is a subsingleton. -/
instance instSubsingletonShiftSpace (S : Type*) [Subsingleton S] : Subsingleton (ShiftSpace S) :=
  ⟨fun _ _ ↦ ShiftSpace.ext fun _ ↦ Subsingleton.elim _ _⟩
/-- Product-discrete cylinder topology on `ShiftSpace S`. -/
instance instTopologicalSpaceShiftSpace (S : Type*) : TopologicalSpace (ShiftSpace S) :=
  TopologicalSpace.induced ShiftSpace.seq (@Pi.topologicalSpace ℕ (fun _ ↦ S) (fun _ ↦ ⊥))
/-- Borel $\sigma$-algebra on `ShiftSpace S` generated by the cylinder topology. -/
instance instMeasurableSpaceShiftSpace (S : Type*) : MeasurableSpace (ShiftSpace S) :=
  borel (ShiftSpace S)
/-- `ShiftSpace S` carries its canonical Borel measurable structure. -/
instance instBorelSpaceShiftSpace (S : Type*) : BorelSpace (ShiftSpace S) := ⟨rfl⟩
/-- Open sets in `ShiftSpace S` are measurable. -/
instance instOpensMeasurableSpaceShiftSpace (S : Type*) : OpensMeasurableSpace (ShiftSpace S) :=
  inferInstance
private def shiftHomeomorphPiDiscrete (S : Type*) :
    let _ : TopologicalSpace S := ⊥; ShiftSpace S ≃ₜ (ℕ → S) :=
  let _ : TopologicalSpace S := ⊥
  { toFun := ShiftSpace.seq, invFun := ShiftSpace.mk, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, continuous_toFun := continuous_induced_dom,
    continuous_invFun := continuous_induced_rng.mpr continuous_id }
/-- Tychonoff compactness of `ShiftSpace S` when the alphabet $S$ is finite. -/
instance instCompactSpaceShiftSpace (S : Type*) [Finite S] : CompactSpace (ShiftSpace S) := by
  let _ : TopologicalSpace S := ⊥; have _ : DiscreteTopology S := ⟨rfl⟩
  exact (shiftHomeomorphPiDiscrete S).symm.compactSpace
/-- Metrizability of the cylinder topology on `ShiftSpace S` via the symbolic Cantor metric. -/
instance instMetrizableSpaceShiftSpace (S : Type*) :
    TopologicalSpace.MetrizableSpace (ShiftSpace S) := by
  let _ : TopologicalSpace S := ⊥; have _ : DiscreteTopology S := ⟨rfl⟩
  let _ : MetricSpace (ℕ → S) := PiNat.metricSpace
  have _ : TopologicalSpace.MetrizableSpace (ℕ → S) := inferInstance
  exact (shiftHomeomorphPiDiscrete S).isEmbedding.metrizableSpace
/-- Pseudo-metrizability of `ShiftSpace S`. -/
instance instPseudoMetrizableSpaceShiftSpace (S : Type*) :
    TopologicalSpace.PseudoMetrizableSpace (ShiftSpace S) := inferInstance
/-- Hausdorff separation on `ShiftSpace S`. -/
instance instT2SpaceShiftSpace (S : Type*) : T2Space (ShiftSpace S) := inferInstance
/-- Local compactness of `ShiftSpace S` for finite alphabets $S$. -/
instance instLocallyCompactSpaceShiftSpace (S : Type*) [Finite S] :
    LocallyCompactSpace (ShiftSpace S) := inferInstance
/-- Second countability of `ShiftSpace S` when the alphabet $S$ is countable. -/
instance instSecondCountableTopologyShiftSpace (S : Type*) [Countable S] :
    SecondCountableTopology (ShiftSpace S) := by
  let _ : TopologicalSpace S := ⊥; have _ : DiscreteTopology S := ⟨rfl⟩
  exact (shiftHomeomorphPiDiscrete S).secondCountableTopology
section
variable {S : Type*}
lemma nonempty_of_isProbabilityMeasure (μ : Measure (ShiftSpace S)) [IsProbabilityMeasure μ] :
    Nonempty S := ⟨(_root_.MeasureTheory.nonempty_of_isProbabilityMeasure μ).some 0⟩
/-- One-sided left shift $\sigma : \mathbb{A} \to \mathbb{A}$ defined by $\sigma(x)_n = x_{n+1}$. -/
def leftShift (x : ShiftSpace S) : ShiftSpace S := ⟨fun n ↦ x (n + 1)⟩
lemma leftShift_def (x : ShiftSpace S) : leftShift x = ⟨fun n ↦ x (n + 1)⟩ := rfl
@[simp, grind =] lemma leftShift_apply (x : ShiftSpace S) (n : ℕ) : leftShift x n = x (n + 1) := rfl
@[simp, grind =] lemma leftShift_iterate_apply (k : ℕ) (x : ShiftSpace S) (n : ℕ) :
    (leftShift^[k] x) n = x (n + k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; simp [Nat.add_assoc]
/-- Symbol prepending map $(a, x) \mapsto ax$ placing $a \in S$ at coordinate $0$. -/
def prepend (a : S) (x : ShiftSpace S) : ShiftSpace S :=
  ⟨fun n ↦ match n with | 0 => a | n + 1 => x n⟩
lemma prepend_def (a : S) (x : ShiftSpace S) :
    prepend a x = ⟨fun n ↦ match n with | 0 => a | n + 1 => x n⟩ := rfl
@[simp, grind =] lemma prepend_zero (a : S) (x : ShiftSpace S) : prepend a x 0 = a := rfl
@[simp, grind =] lemma prepend_succ (a : S) (x : ShiftSpace S) (n : ℕ) :
    prepend a x (n + 1) = x n := rfl
@[simp, grind =] lemma leftShift_prepend (a : S) (x : ShiftSpace S) :
    leftShift (prepend a x) = x := by ext n; rfl
@[simp, grind =] lemma prepend_zero_leftShift (x : ShiftSpace S) :
    prepend (x 0) (leftShift x) = x := by ext (_ | n) <;> rfl
lemma prepend_injective (a : S) : Function.Injective (prepend a) := fun _ _ h ↦ by
  simpa using congrArg leftShift h
/-- Word prepending map placing $w \in S^n$ in the first $n$ coordinates followed by $x$. -/
def prependWord {n : ℕ} (w : Fin n → S) (x : ShiftSpace S) : ShiftSpace S :=
  ⟨fun k ↦ if h : k < n then w ⟨k, h⟩ else x (k - n)⟩
lemma prependWord_def {n : ℕ} (w : Fin n → S) (x : ShiftSpace S) :
    prependWord w x = ⟨fun k ↦ if h : k < n then w ⟨k, h⟩ else x (k - n)⟩ := rfl
@[simp] lemma prependWord_apply_lt {n : ℕ} (w : Fin n → S) (x : ShiftSpace S) {k : ℕ}
    (hk : k < n) : prependWord w x k = w ⟨k, hk⟩ := by simp [prependWord, hk]
@[simp] lemma prependWord_apply_ge {n : ℕ} (w : Fin n → S) (x : ShiftSpace S) {k : ℕ}
    (hk : n ≤ k) : prependWord w x k = x (k - n) := by simp [prependWord, not_lt.mpr hk]
@[simp] lemma prependWord_zero (w : Fin 0 → S) (x : ShiftSpace S) : prependWord w x = x := by
  ext k; simp [prependWord]
@[simp] lemma prependWord_cons {n : ℕ} (a : S) (w : Fin n → S) (x : ShiftSpace S) :
    prependWord (Fin.cons a w) x = prepend a (prependWord w x) := by
  ext (_ | k)
  · simp [prependWord]
  · by_cases hk : k < n
    · rw [prependWord_apply_lt _ _ (Nat.succ_lt_succ hk), prepend_succ, prependWord_apply_lt _ _ hk]
      exact @Fin.cons_succ n (fun _ ↦ S) a w ⟨k, hk⟩
    · rw [prependWord_apply_ge _ _ (Nat.succ_le_succ (not_lt.mp hk)), prepend_succ,
        prependWord_apply_ge _ _ (not_lt.mp hk), Nat.succ_sub_succ_eq_sub]
@[simp] lemma leftShift_iterate_prependWord {n : ℕ} (w : Fin n → S) (x : ShiftSpace S) :
    leftShift^[n] (prependWord w x) = x := by ext k; simp [leftShift_iterate_apply, prependWord]
lemma isOpen_cylinder_coord (n : ℕ) (a : S) : IsOpen {x : ShiftSpace S | x n = a} := by
  let _ : TopologicalSpace S := ⊥; have _ : DiscreteTopology S := ⟨rfl⟩
  exact (isOpen_discrete ({a} : Set S)).preimage
    ((continuous_apply n).comp (shiftHomeomorphPiDiscrete S).continuous)
lemma isClosed_cylinder_coord (n : ℕ) (a : S) : IsClosed {x : ShiftSpace S | x n = a} := by
  let _ : TopologicalSpace S := ⊥; have _ : DiscreteTopology S := ⟨rfl⟩
  exact (isClosed_discrete ({a} : Set S)).preimage
    ((continuous_apply n).comp (shiftHomeomorphPiDiscrete S).continuous)
lemma isClopen_cylinder_coord (n : ℕ) (a : S) : IsClopen {x : ShiftSpace S | x n = a} :=
  ⟨isClosed_cylinder_coord n a, isOpen_cylinder_coord n a⟩
lemma measurableSet_cylinder_coord (n : ℕ) (a : S) : MeasurableSet {x : ShiftSpace S | x n = a} :=
  (isOpen_cylinder_coord n a).measurableSet
@[fun_prop] lemma continuous_leftShift : Continuous (leftShift (S := S)) := by
  let _ : TopologicalSpace S := ⊥; rw [continuous_induced_rng]
  exact continuous_pi fun n ↦ (continuous_apply (n + 1)).comp continuous_induced_dom
@[fun_prop] lemma measurable_leftShift : Measurable (leftShift (S := S)) :=
  continuous_leftShift.measurable
@[fun_prop] lemma continuous_prepend (a : S) : Continuous (prepend a) := by
  let _ : TopologicalSpace S := ⊥; rw [continuous_induced_rng]; refine continuous_pi fun n ↦ ?_
  cases n with
  | zero => exact continuous_const
  | succ n => exact (continuous_apply n).comp continuous_induced_dom
@[fun_prop] lemma measurable_prepend (a : S) : Measurable (prepend a) :=
  (continuous_prepend a).measurable
@[simp] lemma range_prepend (a : S) : Set.range (prepend a) = {y : ShiftSpace S | y 0 = a} := by
  ext y; refine ⟨fun ⟨_, hx⟩ ↦ hx ▸ rfl, fun hy ↦ ⟨leftShift y, ?_⟩⟩
  have h := prepend_zero_leftShift y; rwa [hy] at h
lemma measurableEmbedding_prepend (a : S) : MeasurableEmbedding (prepend a) where
  injective := prepend_injective a
  measurable := measurable_prepend a
  measurableSet_image' := fun s hs ↦ by
    have himg : prepend a '' s = {y : ShiftSpace S | y 0 = a} ∩ leftShift ⁻¹' s := by
      ext y; refine ⟨?_, fun ⟨hy0, hys⟩ ↦ ⟨leftShift y, hys, ?_⟩⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨rfl, by simpa using hx⟩
      · have h := prepend_zero_leftShift y; have hy : y 0 = a := hy0; rwa [hy] at h
    rw [himg]; exact (measurableSet_cylinder_coord 0 a).inter (measurable_leftShift hs)
/-! ### 2. Symbolic metric `shiftDist` and continuity bridge -/
/-- Symbolic distance $d_\theta(x, y) = \theta^{\inf\{n \in \mathbb{N} : x_n \neq y_n\}}$ for
$x \neq y$ and $0$ for $x = y$. -/
noncomputable def shiftDist (θ : ℝ) (x y : ShiftSpace S) : ℝ := by
  classical exact if x = y then 0 else θ ^ sInf {n : ℕ | x n ≠ y n}
lemma shiftDist_def (θ : ℝ) (x y : ShiftSpace S) :
    shiftDist θ x y = (let _ := Classical.propDecidable (x = y)
      if x = y then 0 else θ ^ sInf {n : ℕ | x n ≠ y n}) := by classical simp [shiftDist]
@[simp, grind =] lemma shiftDist_self (θ : ℝ) (x : ShiftSpace S) : shiftDist θ x x = 0 := by
  classical simp [shiftDist]
lemma shiftDist_of_ne (θ : ℝ) {x y : ShiftSpace S} (h : x ≠ y) :
    shiftDist θ x y = θ ^ sInf {n : ℕ | x n ≠ y n} := by classical simp [shiftDist, h]
lemma shiftDist_comm (θ : ℝ) (x y : ShiftSpace S) : shiftDist θ x y = shiftDist θ y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [shiftDist_of_ne θ h, shiftDist_of_ne θ (Ne.symm h),
      show {n : ℕ | x n ≠ y n} = {n : ℕ | y n ≠ x n} from Set.ext fun _ ↦ ne_comm]
private lemma nonempty_ne_set_of_ne {x y : ShiftSpace S} (h : x ≠ y) :
    {n : ℕ | x n ≠ y n}.Nonempty := by
  by_contra hnot; exact h (ShiftSpace.ext fun n ↦ by_contra fun hne ↦ hnot ⟨n, hne⟩)
lemma shiftDist_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x y : ShiftSpace S) : 0 ≤ shiftDist θ x y := by
  by_cases h : x = y; · subst h; simp
  · rw [shiftDist_of_ne θ h]; exact pow_nonneg hθ _
lemma shiftDist_pos_iff {θ : ℝ} (hθ : 0 < θ) {x y : ShiftSpace S} :
    0 < shiftDist θ x y ↔ x ≠ y := by
  by_cases h : x = y; · subst h; simp
  · rw [shiftDist_of_ne θ h]; exact ⟨fun _ ↦ h, fun _ ↦ pow_pos hθ _⟩
@[simp] lemma shiftDist_eq_zero_iff {θ : ℝ} (hθ : 0 < θ) {x y : ShiftSpace S} :
    shiftDist θ x y = 0 ↔ x = y := by
  by_cases h : x = y; · subst h; simp
  · rw [shiftDist_of_ne θ h]; exact ⟨fun hz ↦ (pow_ne_zero _ hθ.ne' hz).elim, fun e ↦ (h e).elim⟩
lemma shiftDist_le_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (x y : ShiftSpace S) :
    shiftDist θ x y ≤ 1 := by
  by_cases h : x = y; · subst h; norm_num
  · rw [shiftDist_of_ne θ h]; exact pow_le_one₀ hθ.1.le hθ.2.le
lemma shiftDist_le_pow_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) {x y : ShiftSpace S} {m : ℕ} :
    shiftDist θ x y ≤ θ ^ m ↔ ∀ k < m, x k = y k := by
  by_cases h : x = y; · subst h; simp [pow_nonneg hθ.1.le]
  · rw [shiftDist_of_ne θ h, pow_le_pow_iff_right_of_lt_one₀ hθ.1 hθ.2]
    refine ⟨fun hm k hk ↦ ?_, fun hall ↦ le_csInf (nonempty_ne_set_of_ne h) fun n hn ↦ ?_⟩
    · by_contra hne_k; exact (lt_of_lt_of_le hk hm).not_ge (Nat.sInf_le hne_k)
    · by_contra hlt; exact hn (hall n (not_le.mp hlt))
lemma shiftDist_le_max {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (x y z : ShiftSpace S) :
    shiftDist θ x z ≤ max (shiftDist θ x y) (shiftDist θ y z) := by
  by_cases hxy : x = y
  · subst hxy; simp [shiftDist_nonneg hθ.1.le]
  by_cases hyz : y = z
  · subst hyz; simp [shiftDist_nonneg hθ.1.le]
  let d₁ := sInf {n : ℕ | x n ≠ y n}; let d₂ := sInf {n : ℕ | y n ≠ z n}
  have hxz_le : shiftDist θ x z ≤ θ ^ min d₁ d₂ := (shiftDist_le_pow_iff hθ).mpr fun k hk ↦
    ((shiftDist_le_pow_iff hθ).mp (le_of_eq (shiftDist_of_ne θ hxy)) k
      (lt_of_lt_of_le hk (min_le_left _ _))).trans
      ((shiftDist_le_pow_iff hθ).mp (le_of_eq (shiftDist_of_ne θ hyz)) k
        (lt_of_lt_of_le hk (min_le_right _ _)))
  rw [shiftDist_of_ne θ hxy, shiftDist_of_ne θ hyz]
  rcases min_cases d₁ d₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin] at hxz_le; exact hxz_le.trans (le_max_left _ _)
  · rw [hmin] at hxz_le; exact hxz_le.trans (le_max_right _ _)
lemma shiftDist_triangle {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (x y z : ShiftSpace S) :
    shiftDist θ x z ≤ shiftDist θ x y + shiftDist θ y z :=
  (shiftDist_le_max hθ x y z).trans
    (max_le_add_of_nonneg (shiftDist_nonneg hθ.1.le x y) (shiftDist_nonneg hθ.1.le y z))
@[simp, grind =] lemma shiftDist_prepend_same (θ : ℝ) (a : S) (x y : ShiftSpace S) :
    shiftDist θ (prepend a x) (prepend a y) = θ * shiftDist θ x y := by
  by_cases h : x = y
  · subst h; simp
  · have hp : prepend a x ≠ prepend a y := fun hp ↦ h (prepend_injective a hp)
    rw [shiftDist_of_ne θ hp, shiftDist_of_ne θ h]
    have hsInf : sInf {n : ℕ | prepend a x n ≠ prepend a y n} = sInf {n : ℕ | x n ≠ y n} + 1 := by
      refine le_antisymm (Nat.sInf_le (by simpa using Nat.sInf_mem (nonempty_ne_set_of_ne h))) ?_
      refine le_csInf (nonempty_ne_set_of_ne hp) fun k hk ↦ ?_
      cases k with
      | zero => exact False.elim (hk rfl)
      | succ k => exact Nat.succ_le_succ (Nat.sInf_le (by simpa using hk))
    rw [hsInf, pow_succ']
@[simp, grind =] lemma shiftDist_prependWord (θ : ℝ) {n : ℕ} (w : Fin n → S)
    (x y : ShiftSpace S) : shiftDist θ (prependWord w x) (prependWord w y) =
      θ ^ n * shiftDist θ x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw, prependWord_cons, prependWord_cons, shiftDist_prepend_same, ih, pow_succ', mul_assoc]
lemma continuous_of_shiftDist_lipschitz {θ C : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {f : ShiftSpace S → ℝ} (hf : ∀ x y, |f x - f y| ≤ C * shiftDist θ x y) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := max C 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, θ ^ m < ε / M := exists_pow_lt_of_lt_one (div_pos hε hM_pos) hθ.2
  have hU_open : IsOpen (⋂ k ∈ Finset.range m, {y : ShiftSpace S | y k = x k}) :=
    isOpen_biInter_finset fun k _ ↦ isOpen_cylinder_coord k (x k)
  refine Filter.mem_of_superset (hU_open.mem_nhds (Set.mem_iInter₂.mpr fun _ _ ↦ rfl)) fun y hy ↦ ?_
  have hdist : shiftDist θ y x ≤ θ ^ m :=
    (shiftDist_le_pow_iff hθ).mpr fun k hk ↦ (Set.mem_iInter₂.mp hy) k (Finset.mem_range.mpr hk)
  change dist (f y) (f x) < ε; rw [Real.dist_eq]
  exact (hf y x).trans_lt (((mul_le_mul_of_nonneg_right (le_max_left C 1)
    (shiftDist_nonneg hθ.1.le y x)).trans (mul_le_mul_of_nonneg_left hdist hM_pos.le)).trans_lt
      ((mul_lt_mul_of_pos_left hm hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne')))
/-! ### 3. Supremum norm and clamped symbolic Lipschitz norm -/
/-- Supremum norm $\|\phi\|_\infty = \sup_{x \in \mathbb{A}} |\phi(x)|$ on `ShiftSpace S`. -/
noncomputable def supNorm (ϕ : ShiftSpace S → ℝ) : ℝ := sSup (Set.range fun x ↦ |ϕ x|)
lemma supNorm_def (ϕ : ShiftSpace S → ℝ) : supNorm ϕ = sSup (Set.range fun x ↦ |ϕ x|) := rfl
lemma supNorm_nonneg (ϕ : ShiftSpace S → ℝ) : 0 ≤ supNorm ϕ :=
  Real.sSup_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ abs_nonneg (ϕ x)
lemma abs_le_supNorm_of_bddAbove {ϕ : ShiftSpace S → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |ϕ x|)) (x : ShiftSpace S) : |ϕ x| ≤ supNorm ϕ :=
  le_csSup hbdd ⟨x, rfl⟩
lemma abs_le_supNorm [Finite S] {ϕ : ShiftSpace S → ℝ} (hϕ : Continuous ϕ) (x : ShiftSpace S) :
    |ϕ x| ≤ supNorm ϕ := abs_le_supNorm_of_bddAbove (isCompact_range hϕ.abs).bddAbove x
lemma supNorm_le_of_forall_abs_le {ϕ : ShiftSpace S → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, |ϕ x| ≤ M) : supNorm ϕ ≤ M := Real.sSup_le (fun _ ⟨x, hx⟩ ↦ hx ▸ h x) hM
@[simp] lemma supNorm_const [Nonempty S] (c : ℝ) : supNorm (fun _ : ShiftSpace S ↦ c) = |c| := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (ShiftSpace S))
  exact le_antisymm (supNorm_le_of_forall_abs_le (abs_nonneg c) fun _ ↦ le_rfl)
    (abs_le_supNorm_of_bddAbove ⟨|c|, fun _ ⟨_, hr⟩ ↦ hr ▸ le_rfl⟩ x₀)
/-- Predicate that $\phi : \mathbb{A} \to \mathbb{R}$ has clamped symbolic Lipschitz constant
$C \ge 1$. -/
def IsShiftLipschitzWith (θ : ℝ) (ϕ : ShiftSpace S → ℝ) (C : ℝ) : Prop :=
  1 ≤ C ∧ (∀ x, |ϕ x| ≤ C) ∧ (∀ x y, |ϕ x - ϕ y| ≤ C * shiftDist θ x y)
lemma isShiftLipschitzWith_def (θ : ℝ) (ϕ : ShiftSpace S → ℝ) (C : ℝ) :
    IsShiftLipschitzWith θ ϕ C ↔
      1 ≤ C ∧ (∀ x, |ϕ x| ≤ C) ∧ (∀ x y, |ϕ x - ϕ y| ≤ C * shiftDist θ x y) := Iff.rfl
/-- Predicate that $\phi : \mathbb{A} \to \mathbb{R}$ is symbolic Lipschitz for parameter
$\theta$. -/
def IsShiftLipschitz (θ : ℝ) (ϕ : ShiftSpace S → ℝ) : Prop := ∃ C, IsShiftLipschitzWith θ ϕ C
lemma isShiftLipschitz_def (θ : ℝ) (ϕ : ShiftSpace S → ℝ) :
    IsShiftLipschitz θ ϕ ↔ ∃ C, IsShiftLipschitzWith θ ϕ C := Iff.rfl
/-- Symbolic Lipschitz seminorm $\sup_{x \neq y} |\phi(x) - \phi(y)| / d_\theta(x, y)$. -/
noncomputable def shiftLipSeminorm (θ : ℝ) (ϕ : ShiftSpace S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x y : ShiftSpace S, x ≠ y ∧ r = |ϕ x - ϕ y| / shiftDist θ x y}
lemma shiftLipSeminorm_def (θ : ℝ) (ϕ : ShiftSpace S → ℝ) : shiftLipSeminorm θ ϕ =
    sSup {r : ℝ | ∃ x y : ShiftSpace S, x ≠ y ∧ r = |ϕ x - ϕ y| / shiftDist θ x y} := rfl
/-- Canonical clamped symbolic Lipschitz norm
$\|\phi\| = \max(1, \max(\|\phi\|_\infty, |\phi|_{\mathrm{Lip},\theta}))$. -/
noncomputable def shiftLipNorm (θ : ℝ) (ϕ : ShiftSpace S → ℝ) : ℝ :=
  max 1 (max (supNorm ϕ) (shiftLipSeminorm θ ϕ))
lemma shiftLipNorm_def (θ : ℝ) (ϕ : ShiftSpace S → ℝ) :
    shiftLipNorm θ ϕ = max 1 (max (supNorm ϕ) (shiftLipSeminorm θ ϕ)) := rfl
lemma one_le_shiftLipNorm (θ : ℝ) (ϕ : ShiftSpace S → ℝ) : 1 ≤ shiftLipNorm θ ϕ := le_max_left _ _
lemma supNorm_le_shiftLipNorm (θ : ℝ) (ϕ : ShiftSpace S → ℝ) : supNorm ϕ ≤ shiftLipNorm θ ϕ :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma shiftLipSeminorm_le_shiftLipNorm (θ : ℝ) (ϕ : ShiftSpace S → ℝ) :
    shiftLipSeminorm θ ϕ ≤ shiftLipNorm θ ϕ := (le_max_right _ _).trans (le_max_right _ _)
lemma IsShiftLipschitzWith.continuous {θ C : ℝ} {ϕ : ShiftSpace S → ℝ}
    (h : IsShiftLipschitzWith θ ϕ C) (hθ : θ ∈ Set.Ioo 0 1) : Continuous ϕ :=
  continuous_of_shiftDist_lipschitz hθ h.2.2
lemma IsShiftLipschitzWith.measurable {θ C : ℝ} {ϕ : ShiftSpace S → ℝ}
    (h : IsShiftLipschitzWith θ ϕ C) (hθ : θ ∈ Set.Ioo 0 1) : Measurable ϕ :=
  (h.continuous hθ).measurable
lemma IsShiftLipschitz.continuous {θ : ℝ} {ϕ : ShiftSpace S → ℝ} (h : IsShiftLipschitz θ ϕ)
    (hθ : θ ∈ Set.Ioo 0 1) : Continuous ϕ := let ⟨_, hC⟩ := h; hC.continuous hθ
lemma IsShiftLipschitz.measurable {θ : ℝ} {ϕ : ShiftSpace S → ℝ} (h : IsShiftLipschitz θ ϕ)
    (hθ : θ ∈ Set.Ioo 0 1) : Measurable ϕ := (h.continuous hθ).measurable
lemma shiftLipNorm_le_of_isShiftLipschitzWith {θ C : ℝ} {ϕ : ShiftSpace S → ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (h : IsShiftLipschitzWith θ ϕ C) : shiftLipNorm θ ϕ ≤ C := by
  have hC0 : 0 ≤ C := zero_le_one.trans h.1
  refine max_le h.1 (max_le (supNorm_le_of_forall_abs_le hC0 h.2.1) (Real.sSup_le ?_ hC0))
  rintro r ⟨x, y, hxy, rfl⟩
  exact (div_le_iff₀ ((shiftDist_pos_iff hθ.1).mpr hxy)).mpr (h.2.2 x y)
lemma IsShiftLipschitz.isShiftLipschitzWith_shiftLipNorm {θ : ℝ} {ϕ : ShiftSpace S → ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) (h : IsShiftLipschitz θ ϕ) :
    IsShiftLipschitzWith θ ϕ (shiftLipNorm θ ϕ) := by
  rcases h with ⟨C, hC⟩
  refine ⟨one_le_shiftLipNorm θ ϕ, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact (abs_le_supNorm_of_bddAbove ⟨C, fun _ ⟨z, hz⟩ ↦ hz ▸ hC.2.1 z⟩ x).trans
      (supNorm_le_shiftLipNorm θ ϕ)
  · by_cases hxy : x = y
    · subst hxy; simp
    · have hbdd : BddAbove {r : ℝ | ∃ u v : ShiftSpace S, u ≠ v ∧
          r = |ϕ u - ϕ v| / shiftDist θ u v} := ⟨C, fun _ ⟨u, v, huv, hr⟩ ↦
        hr ▸ (div_le_iff₀ ((shiftDist_pos_iff hθ.1).mpr huv)).mpr (hC.2.2 u v)⟩
      exact (div_le_iff₀ ((shiftDist_pos_iff hθ.1).mpr hxy)).mp
        ((le_csSup hbdd ⟨x, y, hxy, rfl⟩).trans (shiftLipSeminorm_le_shiftLipNorm θ ϕ))
lemma isShiftLipschitzWith_const {θ : ℝ} (hθ : 0 ≤ θ) (c : ℝ) :
    IsShiftLipschitzWith θ (fun _ : ShiftSpace S ↦ c) (max 1 |c|) :=
  ⟨le_max_left _ _, fun _ ↦ le_max_right _ _, fun x y ↦ by
    simp only [sub_self, abs_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left 1 |c|)) (shiftDist_nonneg hθ x y)⟩
lemma isShiftLipschitz_const {θ : ℝ} (hθ : 0 ≤ θ) (c : ℝ) :
    IsShiftLipschitz θ (fun _ : ShiftSpace S ↦ c) := ⟨max 1 |c|, isShiftLipschitzWith_const hθ c⟩
@[simp] lemma shiftLipNorm_const [Nonempty S] {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (c : ℝ) :
    shiftLipNorm θ (fun _ : ShiftSpace S ↦ c) = max 1 |c| := by
  refine le_antisymm (shiftLipNorm_le_of_isShiftLipschitzWith hθ
    (isShiftLipschitzWith_const hθ.1.le c)) (max_le (one_le_shiftLipNorm _ _) ?_)
  simpa [supNorm_const] using supNorm_le_shiftLipNorm θ (fun _ : ShiftSpace S ↦ c)
/-! ### 4. Normalized potential and Ruelle transfer operator -/
/-- Normalized potential condition $\sum_{a \in S} \exp(\phi_p(ax)) = 1$ for all $x \in
\mathbb{A}$. -/
def IsNormalizedPotential [Fintype S] (ϕ_p : ShiftSpace S → ℝ) : Prop :=
  ∀ x : ShiftSpace S, ∑ a : S, Real.exp (ϕ_p (prepend a x)) = 1
lemma isNormalizedPotential_def [Fintype S] (ϕ_p : ShiftSpace S → ℝ) : IsNormalizedPotential ϕ_p ↔
    ∀ x : ShiftSpace S, ∑ a : S, Real.exp (ϕ_p (prepend a x)) = 1 := Iff.rfl
/-- Ruelle transfer operator $P(\phi)(x) = \sum_{a \in S} \exp(\phi_p(ax))\,\phi(ax)$. -/
noncomputable def transferOp [Fintype S] (ϕ_p ϕ : ShiftSpace S → ℝ) (x : ShiftSpace S) : ℝ :=
  ∑ a : S, Real.exp (ϕ_p (prepend a x)) * ϕ (prepend a x)
lemma transferOp_def [Fintype S] (ϕ_p ϕ : ShiftSpace S → ℝ) :
    transferOp ϕ_p ϕ = fun x ↦ ∑ a : S, Real.exp (ϕ_p (prepend a x)) * ϕ (prepend a x) := rfl
@[simp, grind =] lemma transferOp_apply [Fintype S] (ϕ_p ϕ : ShiftSpace S → ℝ) (x : ShiftSpace S) :
    transferOp ϕ_p ϕ x = ∑ a : S, Real.exp (ϕ_p (prepend a x)) * ϕ (prepend a x) := rfl
@[simp] lemma transferOp_zero [Fintype S] (ϕ_p : ShiftSpace S → ℝ) :
    transferOp ϕ_p (fun _ ↦ 0) = fun _ ↦ 0 := by ext x; simp
lemma transferOp_add [Fintype S] (ϕ_p f g : ShiftSpace S → ℝ) :
    transferOp ϕ_p (fun x ↦ f x + g x) = fun x ↦ transferOp ϕ_p f x + transferOp ϕ_p g x := by
  ext x; simp [transferOp_apply, mul_add, Finset.sum_add_distrib]
lemma transferOp_sub [Fintype S] (ϕ_p f g : ShiftSpace S → ℝ) :
    transferOp ϕ_p (fun x ↦ f x - g x) = fun x ↦ transferOp ϕ_p f x - transferOp ϕ_p g x := by
  ext x; simp [transferOp_apply, mul_sub, Finset.sum_sub_distrib]
lemma transferOp_smul [Fintype S] (ϕ_p : ShiftSpace S → ℝ) (c : ℝ) (f : ShiftSpace S → ℝ) :
    transferOp ϕ_p (fun x ↦ c * f x) = fun x ↦ c * transferOp ϕ_p f x := by
  ext x; simp only [transferOp_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma transferOp_iterate_add [Fintype S] (ϕ_p f g : ShiftSpace S → ℝ) (n : ℕ) :
    (transferOp ϕ_p)^[n] (fun x ↦ f x + g x) =
      fun x ↦ (transferOp ϕ_p)^[n] f x + (transferOp ϕ_p)^[n] g x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, transferOp_add]; ext x; simp [iterate_succ_apply']
lemma transferOp_iterate_sub [Fintype S] (ϕ_p f g : ShiftSpace S → ℝ) (n : ℕ) :
    (transferOp ϕ_p)^[n] (fun x ↦ f x - g x) =
      fun x ↦ (transferOp ϕ_p)^[n] f x - (transferOp ϕ_p)^[n] g x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, transferOp_sub]; ext x; simp [iterate_succ_apply']
lemma transferOp_iterate_smul [Fintype S] (ϕ_p : ShiftSpace S → ℝ) (c : ℝ) (f : ShiftSpace S → ℝ)
    (n : ℕ) : (transferOp ϕ_p)^[n] (fun x ↦ c * f x) = fun x ↦ c * (transferOp ϕ_p)^[n] f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, transferOp_smul]; ext x; simp [iterate_succ_apply']
@[simp] lemma transferOp_const [Fintype S] {ϕ_p : ShiftSpace S → ℝ}
    (hnorm : IsNormalizedPotential ϕ_p) (c : ℝ) : transferOp ϕ_p (fun _ ↦ c) = fun _ ↦ c := by
  ext x; simp [transferOp_apply, ← Finset.sum_mul, hnorm x]
@[simp] lemma transferOp_iterate_const [Fintype S] {ϕ_p : ShiftSpace S → ℝ}
    (hnorm : IsNormalizedPotential ϕ_p) (n : ℕ) (c : ℝ) :
    (transferOp ϕ_p)^[n] (fun _ ↦ c) = fun _ ↦ c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, transferOp_const hnorm]
lemma transferOp_nonneg [Fintype S] (ϕ_p : ShiftSpace S → ℝ) {f : ShiftSpace S → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : ShiftSpace S) : 0 ≤ transferOp ϕ_p f x :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (Real.exp_pos _).le (hf (prepend a x))
lemma transferOp_mono [Fintype S] (ϕ_p : ShiftSpace S → ℝ) {f g : ShiftSpace S → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : ShiftSpace S) : transferOp ϕ_p f x ≤ transferOp ϕ_p g x :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hfg (prepend a x)) (Real.exp_pos _).le
lemma transferOp_iterate_mono [Fintype S] (ϕ_p : ShiftSpace S → ℝ) (n : ℕ) {f g : ShiftSpace S → ℝ}
    (hfg : ∀ x, f x ≤ g x) (x : ShiftSpace S) :
    (transferOp ϕ_p)^[n] f x ≤ (transferOp ϕ_p)^[n] g x := by
  induction n generalizing x with
  | zero => exact hfg x
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']; exact transferOp_mono ϕ_p (fun y ↦ ih y) x
lemma abs_transferOp_iterate_le [Fintype S] {ϕ_p ϕ : ShiftSpace S → ℝ}
    (hnorm : IsNormalizedPotential ϕ_p) (n : ℕ) {B : ℝ} (hB : ∀ y, |ϕ y| ≤ B) (x : ShiftSpace S) :
    |(transferOp ϕ_p)^[n] ϕ x| ≤ B :=
  abs_le.mpr ⟨by simpa [transferOp_iterate_const hnorm n (-B)] using
      transferOp_iterate_mono ϕ_p n (fun y ↦ (abs_le.mp (hB y)).1) x,
    by simpa [transferOp_iterate_const hnorm n B] using
      transferOp_iterate_mono ϕ_p n (fun y ↦ (abs_le.mp (hB y)).2) x⟩
lemma continuous_transferOp [Fintype S] {ϕ_p ϕ : ShiftSpace S → ℝ} (hϕ_p : Continuous ϕ_p)
    (hϕ : Continuous ϕ) : Continuous (transferOp ϕ_p ϕ) := by rw [transferOp_def]; fun_prop
lemma continuous_transferOp_iterate [Fintype S] {ϕ_p ϕ : ShiftSpace S → ℝ} (hϕ_p : Continuous ϕ_p)
    (hϕ : Continuous ϕ) (n : ℕ) : Continuous ((transferOp ϕ_p)^[n] ϕ) := by
  induction n with
  | zero => exact hϕ
  | succ n ih => rw [Function.iterate_succ_apply']; exact continuous_transferOp hϕ_p ih
lemma transferOp_mul_comp_leftShift [Fintype S] (ϕ_p g f : ShiftSpace S → ℝ)
    (x : ShiftSpace S) :
    transferOp ϕ_p (fun y ↦ g (leftShift y) * f y) x = g x * transferOp ϕ_p f x := by
  simp only [transferOp_apply, leftShift_prepend, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma transferOp_comp_leftShift [Fintype S] {ϕ_p : ShiftSpace S → ℝ}
    (hnorm : IsNormalizedPotential ϕ_p) (g : ShiftSpace S → ℝ) (x : ShiftSpace S) :
    transferOp ϕ_p (fun y ↦ g (leftShift y)) x = g x := by
  simpa only [mul_one, transferOp_const hnorm] using
    transferOp_mul_comp_leftShift ϕ_p g (fun _ ↦ 1) x
@[simp] lemma transferOp_iterate_mul_comp_leftShift [Fintype S] (ϕ_p g f : ShiftSpace S → ℝ)
    (n : ℕ) (x : ShiftSpace S) :
    (transferOp ϕ_p)^[n] (fun y ↦ g (leftShift^[n] y) * f y) x =
      g x * (transferOp ϕ_p)^[n] f x := by
  induction n generalizing g f x with
  | zero => simp
  | succ n ih =>
    have hstep : (fun y ↦ g (leftShift^[n + 1] y) * f y) =
        fun y ↦ (fun z ↦ g (leftShift z)) (leftShift^[n] y) * f y := by
      ext y; rw [Function.iterate_succ_apply']
    rw [hstep, Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (transferOp ϕ_p)^[n] (fun y ↦ g (leftShift (leftShift^[n] y)) * f y) =
        fun z ↦ g (leftShift z) * (transferOp ϕ_p)^[n] f z from
          funext (ih (fun z ↦ g (leftShift z)) f), transferOp_mul_comp_leftShift]
/-- Explicit $n$-cylinder word-sum formula for `(transferOp ϕ_p)^[n]`:
$(P^n \phi)(x) = \sum_{w \in S^n} \exp\!\left(\sum_{i=0}^{n-1} \phi_p(\sigma^i(wx))\right)
\phi(wx)$. -/
theorem transferOp_iterate_eq_sum_prependWord [Fintype S] (ϕ_p ϕ : ShiftSpace S → ℝ) (n : ℕ)
    (x : ShiftSpace S) : (transferOp ϕ_p)^[n] ϕ x = ∑ w : Fin n → S,
      Real.exp (∑ i : Fin n, ϕ_p (leftShift^[i.val] (prependWord w x))) * ϕ (prependWord w x) := by
  induction n generalizing ϕ x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]; simp only [transferOp_apply, Finset.mul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ S) _ _ fun ⟨a, w⟩ ↦ ?_
    simp only [Fin.consEquiv_apply]
    have hsum : ∑ i : Fin (n + 1), ϕ_p (leftShift^[i.val] (prependWord (Fin.cons a w) x)) =
        ϕ_p (prepend a (prependWord w x)) +
          ∑ j : Fin n, ϕ_p (leftShift^[j.val] (prependWord w x)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Function.iterate_zero, id_eq, prependWord_cons, Fin.val_succ]
      congr 1
    rw [hsum, Real.exp_add, prependWord_cons]; ring
lemma sum_exp_prependWord_eq_one [Fintype S] {ϕ_p : ShiftSpace S → ℝ}
    (hnorm : IsNormalizedPotential ϕ_p) (n : ℕ) (x : ShiftSpace S) :
    ∑ w : Fin n → S, Real.exp (∑ i : Fin n, ϕ_p (leftShift^[i.val] (prependWord w x))) = 1 := by
  simpa [transferOp_iterate_const hnorm n 1] using
    (transferOp_iterate_eq_sum_prependWord ϕ_p (fun _ ↦ 1) n x).symm
end
/-! ### 5. Maximal-coupling Markov chain, renewal estimate, and oscillation contraction -/
/-- State-$k$ reset probability $\gamma_k = 1 - \exp(-C_p \theta^k)$ of the maximal-coupling
Markov chain. -/
noncomputable def couplingGamma (θ C_p : ℝ) (k : ℕ) : ℝ := 1 - Real.exp (-C_p * θ ^ k)
lemma couplingGamma_def (θ C_p : ℝ) (k : ℕ) :
    couplingGamma θ C_p k = 1 - Real.exp (-C_p * θ ^ k) := rfl
private lemma couplingGamma_mem_Ioo {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) (k : ℕ) :
    couplingGamma θ C_p k ∈ Set.Ioo 0 1 := by
  have hneg : -C_p * θ ^ k < 0 := by linarith [mul_pos (zero_lt_one.trans_le hCp) (pow_pos hθ.1 k)]
  exact ⟨by linarith [Real.exp_lt_one_iff.mpr hneg, couplingGamma_def θ C_p k],
    by linarith [Real.exp_pos (-C_p * θ ^ k), couplingGamma_def θ C_p k]⟩
private lemma couplingGamma_le_mul_pow (θ C_p : ℝ) (k : ℕ) :
    couplingGamma θ C_p k ≤ C_p * θ ^ k := by
  linarith [Real.add_one_le_exp (-C_p * θ ^ k), couplingGamma_def θ C_p k]
private lemma prod_one_sub_couplingGamma_le_one {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (m : ℕ) : ∏ i ∈ Finset.range m, (1 - couplingGamma θ C_p i) ≤ 1 := by
  simp only [couplingGamma_def, sub_sub_cancel, ← Real.exp_sum]
  exact Real.exp_le_one_iff.mpr (Finset.sum_nonpos fun i _ ↦ by
    nlinarith [zero_le_one.trans hCp, pow_nonneg hθ.1.le i])
/-- Forward distribution $\mathbb{P}(S_n = j)$ of the maximal-coupling Markov chain starting at
$S_0 = 0$ with transitions $p_{j, j+1} = 1 - \gamma_j$ and $p_{j, 0} = \gamma_j$. -/
noncomputable def couplingChainDist (θ C_p : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ∑ j ∈ Finset.range (n + 1), couplingChainDist θ C_p n j * couplingGamma θ C_p j
  | n + 1, j + 1 => couplingChainDist θ C_p n j * (1 - couplingGamma θ C_p j)
@[simp, grind =] lemma couplingChainDist_zero_zero (θ C_p : ℝ) :
    couplingChainDist θ C_p 0 0 = 1 := rfl
@[simp, grind =] lemma couplingChainDist_zero_succ (θ C_p : ℝ) (j : ℕ) :
    couplingChainDist θ C_p 0 (j + 1) = 0 := rfl
@[simp, grind =] lemma couplingChainDist_succ_zero (θ C_p : ℝ) (n : ℕ) :
    couplingChainDist θ C_p (n + 1) 0 =
      ∑ j ∈ Finset.range (n + 1), couplingChainDist θ C_p n j * couplingGamma θ C_p j := rfl
@[simp, grind =] lemma couplingChainDist_succ_succ (θ C_p : ℝ) (n j : ℕ) :
    couplingChainDist θ C_p (n + 1) (j + 1) =
      couplingChainDist θ C_p n j * (1 - couplingGamma θ C_p j) := rfl
/-- Return probability $\gamma_k^* = \mathbb{P}(S_k = 0)$ of the maximal-coupling Markov chain. -/
noncomputable def couplingReturnProb (θ C_p : ℝ) (k : ℕ) : ℝ := couplingChainDist θ C_p k 0
lemma couplingReturnProb_def (θ C_p : ℝ) (k : ℕ) :
    couplingReturnProb θ C_p k = couplingChainDist θ C_p k 0 := rfl
@[simp, grind =] lemma couplingReturnProb_zero (θ C_p : ℝ) : couplingReturnProb θ C_p 0 = 1 := rfl
/-- First-return probability $\mathbb{P}(\tau = k) = \left(\prod_{i=0}^{k-2} (1 - \gamma_i)\right)
\gamma_{k-1}$ for $k \ge 1$. -/
noncomputable def firstReturnProb (θ C_p : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range (k - 1), (1 - couplingGamma θ C_p i)) * couplingGamma θ C_p (k - 1)
lemma firstReturnProb_def (θ C_p : ℝ) (k : ℕ) :
    firstReturnProb θ C_p k = (∏ i ∈ Finset.range (k - 1), (1 - couplingGamma θ C_p i)) *
      couplingGamma θ C_p (k - 1) := rfl
private lemma couplingChainDist_nonneg {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) :
    ∀ n j : ℕ, 0 ≤ couplingChainDist θ C_p n j
  | 0, 0 => zero_le_one
  | 0, _ + 1 => le_rfl
  | n + 1, 0 => Finset.sum_nonneg fun j _ ↦
      mul_nonneg (couplingChainDist_nonneg hθ hCp n j) (couplingGamma_mem_Ioo hθ hCp j).1.le
  | n + 1, j + 1 => mul_nonneg (couplingChainDist_nonneg hθ hCp n j)
      (sub_nonneg.mpr (couplingGamma_mem_Ioo hθ hCp j).2.le)
private lemma couplingReturnProb_nonneg {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (k : ℕ) : 0 ≤ couplingReturnProb θ C_p k := couplingChainDist_nonneg hθ hCp k 0
private lemma couplingChainDist_add_eq (θ C_p : ℝ) (r k : ℕ) :
    couplingChainDist θ C_p (r + k) k =
      couplingReturnProb θ C_p r * ∏ i ∈ Finset.range k, (1 - couplingGamma θ C_p i) := by
  induction k with
  | zero => simp [couplingReturnProb]
  | succ k ih =>
    rw [Nat.add_succ, couplingChainDist_succ_succ, ih, Finset.prod_range_succ, mul_assoc]
private lemma sum_Icc_one (F : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, F k = ∑ j ∈ Finset.range n, F (j + 1) := by
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext k; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm]
lemma couplingReturnProb_eq_sum_firstReturnProb (θ C_p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    couplingReturnProb θ C_p n =
      ∑ k ∈ Finset.Icc 1 n, couplingReturnProb θ C_p (n - k) * firstReturnProb θ C_p k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [couplingReturnProb_def, couplingChainDist_succ_zero, sum_Icc_one]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj; rw [show m + 1 - (j + 1) = m - j by omega]
  conv_lhs => rw [← show m - j + j = m by omega]
  rw [couplingChainDist_add_eq, firstReturnProb_def, Nat.add_sub_cancel, mul_assoc]
private lemma couplingChainDist_le_returnProb {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    {n k : ℕ} (hk : k ≤ n) : couplingChainDist θ C_p n k ≤ couplingReturnProb θ C_p (n - k) := by
  conv_lhs => rw [← Nat.sub_add_cancel hk]; rw [couplingChainDist_add_eq]
  exact mul_le_of_le_one_right (couplingReturnProb_nonneg hθ hCp (n - k))
    (prod_one_sub_couplingGamma_le_one hθ hCp k)
private noncomputable def oscBound (θ C_p : ℝ) : ℕ → ℕ → ℝ
  | 0, m => θ ^ m
  | n + 1, m => (1 - couplingGamma θ C_p m) * oscBound θ C_p n (m + 1) +
      couplingGamma θ C_p m * oscBound θ C_p n 0
private lemma transferOp_step_oscillation_le {S : Type*} [Fintype S] {θ C_p : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) {ϕ_p F : ShiftSpace S → ℝ} (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) {m : ℕ} {x y : ShiftSpace S}
    (hxy : shiftDist θ x y ≤ θ ^ m) {B₁ B₂ : ℝ}
    (hnear : ∀ a : S, |F (prepend a x) - F (prepend a y)| ≤ B₁)
    (hfar : ∀ a b : S, |F (prepend a x) - F (prepend b y)| ≤ B₂) :
    |transferOp ϕ_p F x - transferOp ϕ_p F y| ≤
      (1 - couplingGamma θ C_p m) * B₁ + couplingGamma θ C_p m * B₂ := by
  let g : S → ℝ := fun a ↦ Real.exp (ϕ_p (prepend a x))
  let h : S → ℝ := fun a ↦ Real.exp (ϕ_p (prepend a y))
  let γ : ℝ := couplingGamma θ C_p m
  have hγ := couplingGamma_mem_Ioo hθ hϕ_p.1 m; have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hg_sum : ∑ a : S, g a = 1 := hnorm x; have hh_sum : ∑ a : S, h a = 1 := hnorm y
  have hmin_ge : ∀ a : S, (1 - γ) * h a ≤ min (g a) (h a) := fun a ↦ by
    refine le_min ?_ (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [hγ.1]))
    have hd : shiftDist θ (prepend a x) (prepend a y) ≤ θ ^ m :=
      (shiftDist_prepend_same θ a x y).le.trans (((mul_le_mul_of_nonneg_left hxy hθ.1.le).trans_eq
        (pow_succ' θ m).symm).trans (pow_le_pow_of_le_one hθ.1.le hθ.2.le (Nat.le_succ m)))
    have habs := (hϕ_p.2.2 _ _).trans (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hϕ_p.1))
    have hexp : Real.exp (-C_p * θ ^ m) * h a ≤ g a := by
      dsimp only [g, h]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1])
    simpa [γ, couplingGamma_def] using hexp
  let α : ℝ := ∑ a : S, min (g a) (h a)
  have hα_ge : 1 - γ ≤ α := (by rw [← Finset.mul_sum, hh_sum, mul_one] :
    1 - γ = ∑ a : S, (1 - γ) * h a).le.trans (Finset.sum_le_sum fun a _ ↦ hmin_ge a)
  have hα_pos : 0 < α := h1γ_pos.trans_le hα_ge
  let w : S → ℝ := fun a ↦ ((1 - γ) / α) * min (g a) (h a)
  have hw_nonneg : ∀ a, 0 ≤ w a := fun a ↦
    mul_nonneg (div_nonneg h1γ_pos.le hα_pos.le) (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
  have hw_le_min : ∀ a, w a ≤ min (g a) (h a) := fun a ↦
    mul_le_of_le_one_left (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
      ((div_le_one hα_pos).mpr hα_ge)
  have hw_sum : ∑ a : S, w a = 1 - γ := by
    dsimp only [w]; rw [← Finset.mul_sum]; exact div_mul_cancel₀ (1 - γ) hα_pos.ne'
  let r₁ : S → ℝ := fun a ↦ g a - w a; let r₂ : S → ℝ := fun b ↦ h b - w b
  have hr₁_nonneg : ∀ a, 0 ≤ r₁ a := fun a ↦ sub_nonneg.mpr ((hw_le_min a).trans (min_le_left _ _))
  have hr₂_nonneg : ∀ b, 0 ≤ r₂ b := fun b ↦ sub_nonneg.mpr ((hw_le_min b).trans (min_le_right _ _))
  have hr₁_sum : ∑ a, r₁ a = γ := by simp only [r₁, Finset.sum_sub_distrib, hg_sum, hw_sum]; ring
  have hr₂_sum : ∑ b, r₂ b = γ := by simp only [r₂, Finset.sum_sub_distrib, hh_sum, hw_sum]; ring
  have hsplit : transferOp ϕ_p F x - transferOp ϕ_p F y =
      (∑ a : S, w a * (F (prepend a x) - F (prepend a y))) +
        ∑ a : S, ∑ b : S, (r₁ a * r₂ b / γ) * (F (prepend a x) - F (prepend b y)) := by
    have h1 : ∑ a, ∑ b, (r₁ a * r₂ b / γ) * F (prepend a x) = ∑ a, r₁ a * F (prepend a x) :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [show ∑ b, (r₁ a * r₂ b / γ) * F (prepend a x) =
          (r₁ a * F (prepend a x) / γ) * ∑ b, r₂ b by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hr₂_sum, div_mul_cancel₀ _ hγ.1.ne']
    have h2 : ∑ a, ∑ b, (r₁ a * r₂ b / γ) * F (prepend b y) = ∑ b, r₂ b * F (prepend b y) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show ∑ a, (r₁ a * r₂ b / γ) * F (prepend b y) =
          (r₂ b * F (prepend b y) / γ) * ∑ a, r₁ a by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hr₁_sum, div_mul_cancel₀ _ hγ.1.ne']
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [h1, h2]
    simp only [transferOp_apply, g, h, r₁, r₂]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  rw [hsplit]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg a)])).trans
      ((Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hnear a) (hw_nonneg a)).trans_eq
        (by rw [← Finset.sum_mul, hw_sum]))
  · have hsum : ∑ a : S, ∑ b : S, (r₁ a * r₂ b / γ) * B₂ =
        (∑ a : S, r₁ a) * (∑ b : S, r₂ b) * (γ⁻¹ * B₂) := by
      simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans_eq
      (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        rw [abs_mul, abs_of_nonneg
          (div_nonneg (mul_nonneg (hr₁_nonneg a) (hr₂_nonneg b)) hγ.1.le)])).trans
      ((Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_left (hfar a b)
          (div_nonneg (mul_nonneg (hr₁_nonneg a) (hr₂_nonneg b)) hγ.1.le)).trans_eq
        (by rw [hsum, hr₁_sum, hr₂_sum]; field_simp [hγ.1.ne']; ring))
private lemma transferOp_iterate_sub_le_oscBound {S : Type*} [Fintype S] {θ C_p L : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) {ϕ_p ϕ : ShiftSpace S → ℝ} (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hL : 0 ≤ L)
    (hϕ : ∀ u v, |ϕ u - ϕ v| ≤ L * shiftDist θ u v) (n : ℕ) :
    ∀ m : ℕ, ∀ x y : ShiftSpace S, shiftDist θ x y ≤ θ ^ m →
      |(transferOp ϕ_p)^[n] ϕ x - (transferOp ϕ_p)^[n] ϕ y| ≤ L * oscBound θ C_p n m := by
  induction n with
  | zero => intro m x y hxy; exact (hϕ x y).trans (mul_le_mul_of_nonneg_left hxy hL)
  | succ n ih =>
    intro m x y hxy; rw [Function.iterate_succ_apply']
    exact (transferOp_step_oscillation_le hθ hnorm hϕ_p hxy
      (B₁ := L * oscBound θ C_p n (m + 1)) (B₂ := L * oscBound θ C_p n 0)
      (fun a ↦ ih (m + 1) (prepend a x) (prepend a y) (by
        rw [shiftDist_prepend_same, pow_succ']; exact mul_le_mul_of_nonneg_left hxy hθ.1.le))
      (fun a b ↦ ih 0 (prepend a x) (prepend b y)
        (by simpa using shiftDist_le_one hθ _ _))).trans_eq (by dsimp [oscBound]; ring)
private lemma oscBound_zero_eq_sum_chainDist (θ C_p : ℝ) (N : ℕ) :
    oscBound θ C_p N 0 = ∑ j ∈ Finset.range (N + 1), couplingChainDist θ C_p N j * θ ^ j := by
  have hinv : ∀ k ≤ N,
      ∑ j ∈ Finset.range (k + 1), couplingChainDist θ C_p k j * oscBound θ C_p (N - k) j =
        oscBound θ C_p N 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih (Nat.le_of_succ_le hk), Finset.sum_range_succ']
      simp only [couplingChainDist_succ_zero, couplingChainDist_succ_succ, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show N - k = N - (k + 1) + 1 by omega]; dsimp only [oscBound]; ring
  simpa [oscBound] using (hinv N le_rfl).symm
/-- Maximal-coupling oscillation contraction for `(transferOp ϕ_p)^[n]`:
$|(P^n \phi)(x) - (P^n \phi)(y)| \le L \sum_{k=0}^n \theta^k \gamma_{n-k}^*$. -/
theorem transferOp_iterate_sub_le_sum_couplingReturnProb {S : Type*} [Fintype S] {θ C_p L : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) {ϕ_p ϕ : ShiftSpace S → ℝ} (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hL : 0 ≤ L)
    (hϕ : ∀ u v, |ϕ u - ϕ v| ≤ L * shiftDist θ u v) (n : ℕ) (x y : ShiftSpace S) :
    |(transferOp ϕ_p)^[n] ϕ x - (transferOp ϕ_p)^[n] ϕ y| ≤
      L * ∑ k ∈ Finset.range (n + 1), θ ^ k * couplingReturnProb θ C_p (n - k) := by
  have h0 := transferOp_iterate_sub_le_oscBound hθ hnorm hϕ_p hL hϕ n 0 x y
    (by simpa using shiftDist_le_one hθ x y)
  rw [oscBound_zero_eq_sum_chainDist] at h0
  refine h0.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hL)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left
    (couplingChainDist_le_returnProb hθ hϕ_p.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    (pow_nonneg hθ.1.le k)
/-- Mixing parameter $a = 1 - \exp(-C_p (1 - \theta)^{-1})$. -/
noncomputable def mixingParamA (θ C_p : ℝ) : ℝ := 1 - Real.exp (-C_p * (1 - θ)⁻¹)
lemma mixingParamA_def (θ C_p : ℝ) : mixingParamA θ C_p = 1 - Real.exp (-C_p * (1 - θ)⁻¹) := rfl
/-- Generating-function truncation exponent
$U = \frac{\log(1 - \varepsilon)}{\log(\theta \varepsilon (1 - \varepsilon - \theta)) -
\log(2 C_p)}$. -/
noncomputable def mixingExponentU (θ C_p ε : ℝ) : ℝ :=
  Real.log (1 - ε) / (Real.log (θ * ε * (1 - ε - θ)) - Real.log (2 * C_p))
lemma mixingExponentU_def (θ C_p ε : ℝ) :
    mixingExponentU θ C_p ε =
      Real.log (1 - ε) / (Real.log (θ * ε * (1 - ε - θ)) - Real.log (2 * C_p)) := rfl
/-- Upper endpoint for the generating-function radius $z_0$. -/
noncomputable def mixingUpperBoundZ0 (θ C_p ε : ℝ) : ℝ :=
  min (((mixingParamA θ C_p + ε / 2) / mixingParamA θ C_p) ^ mixingExponentU θ C_p ε)
    (min ((θ + ε) / θ) (min ((1 - ε) / θ) (Real.exp 2)))
lemma mixingUpperBoundZ0_def (θ C_p ε : ℝ) :
    mixingUpperBoundZ0 θ C_p ε =
      min (((mixingParamA θ C_p + ε / 2) / mixingParamA θ C_p) ^ mixingExponentU θ C_p ε)
        (min ((θ + ε) / θ) (min ((1 - ε) / θ) (Real.exp 2))) := rfl
lemma mixingParamA_mem_Ioo {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) :
    mixingParamA θ C_p ∈ Set.Ioo 0 1 := by
  have hneg : -C_p * (1 - θ)⁻¹ < 0 := by
    linarith [mul_pos (zero_lt_one.trans_le hCp) (inv_pos.mpr (sub_pos.mpr hθ.2))]
  exact ⟨by linarith [Real.exp_lt_one_iff.mpr hneg, mixingParamA_def θ C_p],
    by linarith [Real.exp_pos (-C_p * (1 - θ)⁻¹), mixingParamA_def θ C_p]⟩
lemma pos_min_sub_mixingParamA {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) :
    0 < min (1 - mixingParamA θ C_p) (1 - θ) :=
  lt_min (sub_pos.mpr (mixingParamA_mem_Ioo hθ hCp).2) (sub_pos.mpr hθ.2)
lemma mixingExponentU_pos {θ C_p ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ))) :
    0 < mixingExponentU θ C_p ε := by
  have hε_lt1θ : ε < 1 - θ := hε.2.trans_le (min_le_right _ _)
  have hnum : Real.log (1 - ε) < 0 := Real.log_neg (by linarith [hθ.1]) (by linarith [hε.1])
  have harg_pos : 0 < θ * ε * (1 - ε - θ) := mul_pos (mul_pos hθ.1 hε.1) (by linarith)
  have harg_lt1 : θ * ε * (1 - ε - θ) < 1 := by
    have : θ * ε < 1 := by nlinarith [hθ.1, hθ.2, hε.1, hε_lt1θ]
    nlinarith [hθ.1, hε.1, hε_lt1θ]
  have hlog2 : 0 < Real.log (2 * C_p) := Real.log_pos (by linarith)
  exact div_pos_of_neg_of_neg hnum (by linarith [Real.log_neg harg_pos harg_lt1])
lemma one_lt_mixingUpperBoundZ0 {θ C_p ε : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ))) :
    1 < mixingUpperBoundZ0 θ C_p ε := by
  have ha := mixingParamA_mem_Ioo hθ hCp
  have hε_lt1θ : ε < 1 - θ := hε.2.trans_le (min_le_right _ _)
  rw [mixingUpperBoundZ0_def]
  exact lt_min (Real.one_lt_rpow ((one_lt_div ha.1).mpr (by linarith [hε.1]))
      (mixingExponentU_pos hθ hCp hε))
    (lt_min ((one_lt_div hθ.1).mpr (by linarith [hε.1]))
      (lt_min ((one_lt_div hθ.1).mpr (by linarith)) (Real.one_lt_exp_iff.mpr (by norm_num))))
lemma firstReturnProb_nonneg {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) (k : ℕ) :
    0 ≤ firstReturnProb θ C_p k :=
  mul_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (couplingGamma_mem_Ioo hθ hCp i).2.le)
    (couplingGamma_mem_Ioo hθ hCp (k - 1)).1.le
lemma firstReturnProb_le {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) (k : ℕ) :
    firstReturnProb θ C_p k ≤ C_p * θ ^ (k - 1) := by
  rw [firstReturnProb_def]
  exact (mul_le_of_le_one_left (couplingGamma_mem_Ioo hθ hCp (k - 1)).1.le
    (prod_one_sub_couplingGamma_le_one hθ hCp (k - 1))).trans
    (couplingGamma_le_mul_pow θ C_p (k - 1))
lemma hasSum_firstReturnProb_succ {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) :
    HasSum (fun k : ℕ ↦ firstReturnProb θ C_p (k + 1)) (mixingParamA θ C_p) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · let Q : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.range m, (1 - couplingGamma θ C_p i)
    have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, firstReturnProb θ C_p (k + 1) = 1 - Q n := fun n ↦ by
      have hterm : ∀ k : ℕ, firstReturnProb θ C_p (k + 1) = Q k - Q (k + 1) := fun k ↦ by
        simp only [firstReturnProb_def, Nat.add_sub_cancel, Q, Finset.prod_range_succ]; ring
      simp_rw [hterm]; rw [Finset.sum_range_sub' Q n]; simp [Q]
    have hQ : ∀ n : ℕ, Q n = Real.exp (-C_p * ∑ i ∈ Finset.range n, θ ^ i) := fun n ↦ by
      simp only [Q, couplingGamma_def, sub_sub_cancel, ← Real.exp_sum, Finset.mul_sum]
    simp_rw [hsum, hQ]
    exact tendsto_const_nhds.sub (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hasSum_geometric_of_lt_one hθ.1.le hθ.2).tendsto_sum_nat))
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hθ.1.le hθ.2).mul_left C_p)
    rw [Real.norm_of_nonneg (firstReturnProb_nonneg hθ hCp (k + 1))]
    simpa using firstReturnProb_le hθ hCp (k + 1)
lemma tsum_firstReturnProb_succ {θ C_p : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p) :
    (∑' k : ℕ, firstReturnProb θ C_p (k + 1)) = mixingParamA θ C_p :=
  (hasSum_firstReturnProb_succ hθ hCp).tsum_eq
private lemma z0_lt_bounds {θ C_p ε z₀ : ℝ} (hz : z₀ < mixingUpperBoundZ0 θ C_p ε) :
    z₀ < ((mixingParamA θ C_p + ε / 2) / mixingParamA θ C_p) ^ mixingExponentU θ C_p ε ∧
      z₀ < (θ + ε) / θ ∧ z₀ < (1 - ε) / θ ∧ z₀ < Real.exp 2 := by
  rw [mixingUpperBoundZ0_def] at hz
  have h2 := hz.trans_le (min_le_right _ _); have h3 := h2.trans_le (min_le_right _ _)
  exact ⟨hz.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _),
    h3.trans_le (min_le_left _ _), h3.trans_le (min_le_right _ _)⟩
private lemma summable_firstReturnProb_pow {θ C_p ε z₀ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (hε : 0 < ε) (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) :
    Summable fun k : ℕ ↦ firstReturnProb θ C_p (k + 1) * z₀ ^ (k + 1) := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have hq_lt1 : z₀ * θ < 1 := by linarith [(lt_div_iff₀ hθ.1).mp (z0_lt_bounds hz₀.2).2.2.1, hε]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (firstReturnProb_nonneg hθ hCp (k + 1)) (pow_nonneg hz₀_pos.le _))
    (fun k ↦ (mul_le_mul_of_nonneg_right (by simpa using firstReturnProb_le hθ hCp (k + 1))
      (pow_nonneg hz₀_pos.le _)).trans_eq (by rw [pow_succ', mul_pow]; ring))
    ((summable_geometric_of_lt_one (mul_pos hz₀_pos hθ.1).le hq_lt1).mul_left (C_p * z₀))
lemma tsum_firstReturnProb_mul_pow_le {θ C_p ε z₀ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) :
    (∑' k : ℕ, firstReturnProb θ C_p (k + 1) * z₀ ^ (k + 1)) ≤ mixingParamA θ C_p + ε := by
  set a := mixingParamA θ C_p; set U := mixingExponentU θ C_p ε; set N := U⁻¹
  have ha := mixingParamA_mem_Ioo hθ hCp; have hU := mixingExponentU_pos hθ hCp hε
  have hN : 0 < N := inv_pos.mpr hU; have hε_lt1θ : ε < 1 - θ := hε.2.trans_le (min_le_right _ _)
  rcases z0_lt_bounds hz₀.2 with ⟨hz1, hz2, hz3, _⟩
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1; set q := z₀ * θ
  have hq_pos : 0 < q := mul_pos hz₀_pos hθ.1; have hq_lt1ε : q < 1 - ε := (lt_div_iff₀ hθ.1).mp hz3
  have hq_lt1 : q < 1 := by linarith [hε.1]
  have hq_lt_θε : q < θ + ε := (lt_div_iff₀ hθ.1).mp hz2
  let g : ℕ → ℝ := fun k ↦ firstReturnProb θ C_p (k + 1) * z₀ ^ (k + 1)
  have hg_le : ∀ k, g k ≤ (C_p * z₀) * q ^ k := fun k ↦
    (mul_le_mul_of_nonneg_right (by simpa using firstReturnProb_le hθ hCp (k + 1))
      (pow_nonneg hz₀_pos.le _)).trans_eq (by dsimp [q]; rw [pow_succ', mul_pow]; ring)
  have hg_sum : Summable g := summable_firstReturnProb_pow hθ hCp hε.1 hz₀
  let m : ℕ := ⌈N⌉₊; have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hN
  let m₀ : ℕ := m - 1; have hm₀_succ : m₀ + 1 = m := Nat.sub_add_cancel hm_pos
  rw [← hg_sum.sum_add_tsum_nat_add m₀]
  have hhead : ∑ k ∈ Finset.range m₀, g k ≤ a + ε / 2 := by
    have hm₀_lt : (m₀ : ℝ) < N := by
      have hcast : (m₀ : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm₀_succ
      linarith [Nat.ceil_lt_add_one hN.le]
    have hzN : z₀ ^ N ≤ (a + ε / 2) / a := by
      have hbase : 0 ≤ (a + ε / 2) / a := (div_pos (by linarith [ha.1, hε.1]) ha.1).le
      exact (Real.rpow_le_rpow hz₀_pos.le hz1.le hN.le).trans_eq
        ((Real.rpow_mul hbase U U⁻¹).symm.trans (by rw [mul_inv_cancel₀ hU.ne', Real.rpow_one]))
    have hsum_fp : ∑ k ∈ Finset.range m₀, firstReturnProb θ C_p (k + 1) ≤ a :=
      ((hasSum_firstReturnProb_succ hθ hCp).summable.sum_le_tsum (Finset.range m₀) fun k _ ↦
        firstReturnProb_nonneg hθ hCp (k + 1)).trans_eq (tsum_firstReturnProb_succ hθ hCp)
    refine ((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
      (firstReturnProb_nonneg hθ hCp (k + 1))).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul hsum_fp hzN (Real.rpow_nonneg hz₀_pos.le N) ha.1.le).trans_eq
        (mul_div_cancel₀ _ ha.1.ne'))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz₀.1.le
      ((Nat.cast_le.mpr (Finset.mem_range.mp hk)).trans hm₀_lt.le)
  have htail : (∑' j : ℕ, g (j + m₀)) ≤ ε / 2 := by
    have hdom_j : ∀ j : ℕ, g (j + m₀) ≤ (C_p / θ * q ^ m) * q ^ j := fun j ↦
      (hg_le (j + m₀)).trans_eq (by rw [← hm₀_succ]; dsimp [q]; field_simp [hθ.1.ne']; ring)
    have htsum_j : (∑' j : ℕ, g (j + m₀)) ≤ (C_p / θ * q ^ m) * (1 - q)⁻¹ :=
      (((summable_nat_add_iff m₀).mpr hg_sum).tsum_le_tsum hdom_j
        ((summable_geometric_of_lt_one hq_pos.le hq_lt1).mul_left _)).trans_eq
          (by rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1])
    have hqm_le : q ^ m ≤ (1 - ε) ^ N := (Real.rpow_natCast q m).symm.le.trans
      ((Real.rpow_le_rpow_of_exponent_ge hq_pos hq_lt1.le (Nat.le_ceil N)).trans
        (Real.rpow_le_rpow hq_pos.le hq_lt1ε.le hN.le))
    have h1εN : (1 - ε) ^ N = θ * ε * (1 - ε - θ) / (2 * C_p) := by
      have h1ε_pos : 0 < 1 - ε := by linarith
      have hlog_ne : Real.log (1 - ε) ≠ 0 := (Real.log_neg h1ε_pos (by linarith [hε.1])).ne
      have harg_pos : 0 < θ * ε * (1 - ε - θ) := mul_pos (mul_pos hθ.1 hε.1) (by linarith)
      have h2Cp_pos : 0 < 2 * C_p := by linarith
      rw [Real.rpow_def_of_pos h1ε_pos, show Real.log (1 - ε) * N =
          Real.log (θ * ε * (1 - ε - θ) / (2 * C_p)) by
        dsimp [N, U]; rw [mixingExponentU_def, Real.log_div harg_pos.ne' h2Cp_pos.ne']
        field_simp [hlog_ne], Real.exp_log (div_pos harg_pos h2Cp_pos)]
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    exact (htsum_j.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hqm_le (div_nonneg (zero_le_one.trans hCp) hθ.1.le))
      (inv_nonneg.mpr h1q_pos.le))).trans ((by
        rw [h1εN]; field_simp [hθ.1.ne', (zero_lt_one.trans_le hCp).ne', h1q_pos.ne'] :
          (C_p / θ * (1 - ε) ^ N) * (1 - q)⁻¹ = (ε / 2) * ((1 - ε - θ) / (1 - q))).le.trans
        (mul_le_of_le_one_right (by linarith [hε.1]) ((div_le_one h1q_pos).mpr (by linarith))))
  linarith
lemma couplingReturnProb_mul_pow_le {θ C_p ε z₀ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hCp : 1 ≤ C_p)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (k : ℕ) :
    couplingReturnProb θ C_p k * z₀ ^ k ≤ 1 / (1 - mixingParamA θ C_p - ε) := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  have h1aε_pos : 0 < 1 - mixingParamA θ C_p - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  let u : ℕ → ℝ := fun n ↦ couplingReturnProb θ C_p n * z₀ ^ n
  let v : ℕ → ℝ := fun j ↦ firstReturnProb θ C_p j * z₀ ^ j
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦
    mul_nonneg (couplingReturnProb_nonneg hθ hCp n) (pow_nonneg hz₀_pos.le n)
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j ↦
    mul_nonneg (firstReturnProb_nonneg hθ hCp j) (pow_nonneg hz₀_pos.le j)
  let S : ℝ := ∑ n ∈ Finset.range (k + 1), u n
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ hu_nonneg n
  have hS_split : S = 1 + ∑ n ∈ Finset.Icc 1 k, u n := by
    dsimp [S]; rw [show Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]; simp [u]
  have hconv : ∑ n ∈ Finset.Icc 1 k, u n ≤ S * ∑ j ∈ Finset.Icc 1 k, v j := by
    have hstep : ∀ n ∈ Finset.Icc 1 k,
        u n = ∑ j ∈ Finset.Icc 1 k, if j ≤ n then u (n - j) * v j else 0 := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; dsimp [u, v]
      rw [couplingReturnProb_eq_sum_firstReturnProb θ C_p hn.1, Finset.sum_mul,
        ← Finset.sum_filter, show (Finset.Icc 1 k).filter (· ≤ n) = Finset.Icc 1 n by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
      rw [show z₀ ^ n = z₀ ^ (n - j) * z₀ ^ j by rw [← pow_add, Nat.sub_add_cancel hj.2]]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; simp_rw [← Finset.sum_filter]
    have hinj : Set.InjOn (· - j) ((Finset.Icc 1 k).filter (j ≤ ·) : Set ℕ) := fun n₁ h₁ n₂ h₂ h ↦
      by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega
    have hinner : ∑ n ∈ (Finset.Icc 1 k).filter (j ≤ ·), u (n - j) ≤ S := by
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hu_nonneg m
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hinner (hv_nonneg j)
  have hv_sum : ∑ j ∈ Finset.Icc 1 k, v j ≤ mixingParamA θ C_p + ε := by
    rw [sum_Icc_one]
    exact ((summable_firstReturnProb_pow hθ hCp hε.1 hz₀).sum_le_tsum (Finset.range k)
      fun i _ ↦ hv_nonneg (i + 1)).trans (tsum_firstReturnProb_mul_pow_le hθ hCp hε hz₀)
  have hS_le : S ≤ 1 / (1 - mixingParamA θ C_p - ε) := (le_div_iff₀ h1aε_pos).mpr
    (by linarith [hS_split, hconv, mul_le_mul_of_nonneg_left hv_sum hS_nonneg])
  exact (Finset.single_le_sum (fun n _ ↦ hu_nonneg n)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hS_le
/-- Uniform exponential oscillation contraction for `(transferOp ϕ_p)^[n]`:
$|(P^n \phi)(x) - (P^n \phi)(y)| \le \frac{(\sqrt{z_0})^{-n}}{(\log \sqrt{z_0})(1 - a -
\varepsilon)} L$. -/
theorem transferOp_iterate_oscillation_le {S : Type*} [Fintype S] {θ C_p ε z₀ L : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (hL : 0 ≤ L)
    (hϕ : ∀ u v, |ϕ u - ϕ v| ≤ L * shiftDist θ u v) (n : ℕ) (x y : ShiftSpace S) :
    |(transferOp ϕ_p)^[n] ϕ x - (transferOp ϕ_p)^[n] ϕ y| ≤
      (Real.sqrt z₀) ^ (-(n : ℝ)) /
        (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) * L := by
  have hz₀_pos : 0 < z₀ := zero_lt_one.trans hz₀.1
  rcases (z0_lt_bounds hz₀.2).2.2 with ⟨hz3, hz4⟩
  have hθz₀_le1 : θ * z₀ ≤ 1 := by linarith [(lt_div_iff₀ hθ.1).mp hz3, hε.1]
  have h1aε_pos : 0 < 1 - mixingParamA θ C_p - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
  set s := Real.sqrt z₀; have hs_pos : 0 < s := Real.sqrt_pos.mpr hz₀_pos
  have hs_gt1 : 1 < s := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1
  have hs_lt_e : s < Real.exp 1 := (Real.sqrt_lt_sqrt hz₀_pos.le hz4).trans_eq
    (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos 1).le])
  set u := Real.log s; have hu_pos : 0 < u := Real.log_pos hs_gt1
  have hu_lt1 : u < 1 := (Real.log_lt_log hs_pos hs_lt_e).trans_eq (Real.log_exp 1)
  have hnu_le : (n + 1 : ℝ) * u ≤ s ^ n := (show (n + 1 : ℝ) * u ≤ n * u + 1 by linarith).trans
    ((Real.add_one_le_exp (n * u)).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log hs_pos]))
  have hterm_le : ∀ k ∈ Finset.range (n + 1), θ ^ k * couplingReturnProb θ C_p (n - k) ≤
      (z₀ ^ n)⁻¹ / (1 - mixingParamA θ C_p - ε) := fun k hk ↦ by
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmul : (θ ^ k * couplingReturnProb θ C_p (n - k)) * z₀ ^ n ≤
        1 / (1 - mixingParamA θ C_p - ε) := by
      rw [show z₀ ^ n = z₀ ^ k * z₀ ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hk_le],
        show (θ ^ k * couplingReturnProb θ C_p (n - k)) * (z₀ ^ k * z₀ ^ (n - k)) =
          (θ * z₀) ^ k * (couplingReturnProb θ C_p (n - k) * z₀ ^ (n - k)) by rw [mul_pow]; ring]
      exact (mul_le_mul (pow_le_one₀ (mul_pos hθ.1 hz₀_pos).le hθz₀_le1)
        (couplingReturnProb_mul_pow_le hθ hϕ_p.1 hε hz₀ (n - k))
        (mul_nonneg (couplingReturnProb_nonneg hθ hϕ_p.1 _) (pow_nonneg hz₀_pos.le _))
        zero_le_one).trans_eq (one_mul _)
    exact ((le_div_iff₀ (pow_pos hz₀_pos n)).mpr hmul).trans_eq (by ring)
  have hsum_le : ∑ k ∈ Finset.range (n + 1), θ ^ k * couplingReturnProb θ C_p (n - k) ≤
      s ^ (-(n : ℝ)) / (u * (1 - mixingParamA θ C_p - ε)) := by
    have hz₀_eq_s2 : z₀ ^ n = s ^ n * s ^ n := by rw [← Real.sq_sqrt hz₀_pos.le, sq, mul_pow]
    have hsn_pos : 0 < s ^ n := pow_pos hs_pos n
    have hkey : (n + 1 : ℝ) * (z₀ ^ n)⁻¹ ≤ s ^ (-(n : ℝ)) / u := by
      rw [Real.rpow_neg hs_pos.le, Real.rpow_natCast, hz₀_eq_s2, le_div_iff₀ hu_pos]
      calc (n + 1 : ℝ) * (s ^ n * s ^ n)⁻¹ * u
          = ((n + 1 : ℝ) * u) * (s ^ n)⁻¹ * (s ^ n)⁻¹ := by ring
        _ ≤ (s ^ n) * (s ^ n)⁻¹ * (s ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnu_le (inv_nonneg.mpr hsn_pos.le))
              (inv_nonneg.mpr hsn_pos.le)
        _ = (s ^ n)⁻¹ := by rw [mul_inv_cancel₀ hsn_pos.ne', one_mul]
    exact ((Finset.sum_le_sum hterm_le).trans_eq
      (by simp [Finset.card_range, mul_div_assoc])).trans
        ((div_le_div_of_nonneg_right hkey h1aε_pos.le).trans_eq (div_div _ _ _))
  exact (transferOp_iterate_sub_le_sum_couplingReturnProb hθ hnorm hϕ_p hL hϕ n x y).trans
    ((mul_le_mul_of_nonneg_left hsum_le hL).trans_eq (mul_comm _ _))
/-! ### 6. Ruelle equilibrium state, duality, existence/uniqueness, and correlation decay -/
section
variable {S : Type*}
/-- Ruelle equilibrium state predicate: $\mu$ is a shift-invariant Borel probability measure on
`ShiftSpace S` preserving integrals under `transferOp ϕ_p` on all continuous observables. -/
def IsEquilibriumState [Fintype S] (ϕ_p : ShiftSpace S → ℝ) (μ : Measure (ShiftSpace S)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving leftShift μ μ ∧
    ∀ f : ShiftSpace S → ℝ, Continuous f → ∫ x, transferOp ϕ_p f x ∂μ = ∫ x, f x ∂μ
lemma isEquilibriumState_def [Fintype S] (ϕ_p : ShiftSpace S → ℝ) (μ : Measure (ShiftSpace S)) :
    IsEquilibriumState ϕ_p μ ↔ IsProbabilityMeasure μ ∧ MeasurePreserving leftShift μ μ ∧
      ∀ f : ShiftSpace S → ℝ, Continuous f → ∫ x, transferOp ϕ_p f x ∂μ = ∫ x, f x ∂μ := Iff.rfl
/-- Dual Ruelle measure $P^* \mu = \sum_{a \in S} (\mathrm{prepend}\,a)_*(e^{\phi_p(a \cdot)}
\mu)$. -/
noncomputable def dualMeasure [Fintype S] (ϕ_p : ShiftSpace S → ℝ)
    (μ : Measure (ShiftSpace S)) : Measure (ShiftSpace S) :=
  ∑ a : S, (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (ϕ_p (prepend a x)))).map (prepend a)
lemma dualMeasure_def [Fintype S] (ϕ_p : ShiftSpace S → ℝ) (μ : Measure (ShiftSpace S)) :
    dualMeasure ϕ_p μ = ∑ a : S,
      (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (ϕ_p (prepend a x)))).map (prepend a) := rfl
private noncomputable def branchWeight (ϕ_p : ShiftSpace S → ℝ) (a : S) (x : ShiftSpace S) : ℝ≥0 :=
  ⟨Real.exp (ϕ_p (prepend a x)), (Real.exp_pos _).le⟩
private noncomputable def branchMeasure (ϕ_p : ShiftSpace S → ℝ) (μ : Measure (ShiftSpace S))
    (a : S) : Measure (ShiftSpace S) :=
  (μ.withDensity fun x ↦ ENNReal.ofNNReal (branchWeight ϕ_p a x)).map (prepend a)
private lemma dualMeasure_eq_sum_branchMeasure [Fintype S] (ϕ_p : ShiftSpace S → ℝ)
    (μ : Measure (ShiftSpace S)) : dualMeasure ϕ_p μ = ∑ a : S, branchMeasure ϕ_p μ a := by
  rw [dualMeasure_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp [branchMeasure, branchWeight]; congr 2
  exact funext fun _ ↦ ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le
private lemma integral_branchMeasure {ϕ_p : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hcont : Continuous ϕ_p) (a : S) (ψ : ShiftSpace S → ℝ) :
    ∫ y, ψ y ∂(branchMeasure ϕ_p μ a) = ∫ x, Real.exp (ϕ_p (prepend a x)) * ψ (prepend a x) ∂μ := by
  have hw : Measurable (branchWeight ϕ_p a) :=
    (Real.continuous_exp.comp (hcont.comp (continuous_prepend a))).measurable.subtype_mk
  dsimp [branchMeasure]; rw [(measurableEmbedding_prepend a).integral_map,
    integral_withDensity_eq_integral_smul hw]; rfl
private lemma isProbabilityMeasure_dualMeasure [Fintype S] {ϕ_p : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} [IsProbabilityMeasure μ] (hcont : Continuous ϕ_p)
    (hnorm : IsNormalizedPotential ϕ_p) : IsProbabilityMeasure (dualMeasure ϕ_p μ) := by
  refine ⟨?_⟩; rw [dualMeasure_def, ← lintegral_one, lintegral_finsetSum_measure]
  have hmeas : ∀ a : S, Measurable fun x ↦ ENNReal.ofReal (Real.exp (ϕ_p (prepend a x))) :=
    fun a ↦ (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hcont.comp (continuous_prepend a)))).measurable
  have h1 : ∀ a : S, ∫⁻ _x, (1 : ℝ≥0∞) ∂
      (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (ϕ_p (prepend a x)))).map (prepend a) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (ϕ_p (prepend a x))) ∂μ := fun a ↦ by
    rw [lintegral_one, Measure.map_apply (measurable_prepend a) MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [h1]; rw [← lintegral_finsetSum _ fun a _ ↦ hmeas a]
  have hsum1 : (fun x ↦ ∑ a : S, ENNReal.ofReal (Real.exp (ϕ_p (prepend a x)))) = fun _ ↦ 1 :=
    funext fun x ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ (Real.exp_pos _).le, hnorm x, ENNReal.ofReal_one]
  rw [hsum1, lintegral_one, measure_univ]
/-- Fixed-point measure identity $P^* \mu = \mu$ for any equilibrium state $\mu$. -/
theorem IsEquilibriumState.dualMeasure_eq [Fintype S] {ϕ_p : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) : dualMeasure ϕ_p μ = μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have : IsProbabilityMeasure (dualMeasure ϕ_p μ) := isProbabilityMeasure_dualMeasure hcont hnorm
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f : ShiftSpace S →ᵇ ℝ ↦ ?_
  have hf_sum : Integrable f (dualMeasure ϕ_p μ) :=
    BoundedContinuousFunction.integrable (μ := dualMeasure ϕ_p μ) f
  rw [dualMeasure_eq_sum_branchMeasure] at hf_sum
  rw [dualMeasure_eq_sum_branchMeasure,
    integral_finsetSum_measure (integrable_finsetSum_measure.mp hf_sum)]
  simp_rw [integral_branchMeasure hcont _ f]; rw [← integral_finsetSum Finset.univ
    (f := fun a x ↦ Real.exp (ϕ_p (prepend a x)) * f (prepend a x)) fun a _ ↦
    ((Real.continuous_exp.comp (hcont.comp (continuous_prepend a))).mul
      (f.continuous.comp (continuous_prepend a))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]; exact hμ.2.2 f f.continuous
/-- `transferOp ϕ_p` is a genuine $L^1$–$L^\infty$ transfer operator for `(leftShift, μ)` whenever
$\mu$ is an equilibrium state of a continuous normalized potential $\phi_p$. -/
theorem IsEquilibriumState.isTransferOperator [Fintype S] {ϕ_p : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) :
    MeasureTheory.IsTransferOperator leftShift μ (transferOp ϕ_p) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hw_meas : ∀ a : S, Measurable (branchWeight ϕ_p a) := fun a ↦
    (Real.continuous_exp.comp (hcont.comp (continuous_prepend a))).measurable.subtype_mk
  have hμ_eq : μ = ∑ a : S, branchMeasure ϕ_p μ a :=
    (hμ.dualMeasure_eq hcont hnorm).symm.trans (dualMeasure_eq_sum_branchMeasure ϕ_p μ)
  have hdecomp : ∀ ψ : ShiftSpace S → ℝ, Integrable ψ μ →
      (∀ a : S, Integrable (fun x ↦ Real.exp (ϕ_p (prepend a x)) * ψ (prepend a x)) μ) ∧
        ∫ y, ψ y ∂μ = ∫ x, transferOp ϕ_p ψ x ∂μ := fun ψ hψ ↦ by
    have hψ_ν : ∀ a : S, Integrable ψ (branchMeasure ϕ_p μ a) := fun a ↦ hψ.mono_measure
      ((Finset.single_le_sum (f := branchMeasure ϕ_p μ) (fun _ _ ↦ bot_le)
        (Finset.mem_univ a)).trans_eq hμ_eq.symm)
    have hψ_pull : ∀ a : S,
        Integrable (fun x ↦ Real.exp (ϕ_p (prepend a x)) * ψ (prepend a x)) μ := fun a ↦
      (integrable_withDensity_iff_integrable_smul (hw_meas a)).mp
        (((measurableEmbedding_prepend a).integrable_map_iff (g := ψ)).mp (hψ_ν a))
    refine ⟨hψ_pull, ?_⟩; conv_lhs => rw [hμ_eq]
    rw [integral_finsetSum_measure fun a _ ↦ hψ_ν a]; simp_rw [integral_branchMeasure hcont _ ψ]
    exact (integral_finsetSum Finset.univ
      (f := fun a x ↦ Real.exp (ϕ_p (prepend a x)) * ψ (prepend a x)) fun a _ ↦ hψ_pull a).symm
  refine fun φ hφ ↦ ⟨(transferOp_def ϕ_p φ).symm ▸
    integrable_finsetSum Finset.univ fun a _ ↦ (hdecomp φ hφ).1 a, fun g hg ↦ ?_⟩
  have hprod_int : Integrable (fun y ↦ g (leftShift y) * φ y) μ := memLp_one_iff_integrable.mp
    ((hg.comp_measurePreserving hμ.2.1).mul (memLp_one_iff_integrable.mpr hφ))
  rw [(hdecomp _ hprod_int).2]; simp only [transferOp_mul_comp_leftShift]
lemma IsEquilibriumState.integrable_transferOp [Fintype S] {ϕ_p f : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hf : Integrable f μ) : Integrable (transferOp ϕ_p f) μ :=
  (hμ.isTransferOperator hcont hnorm).integrable hf
lemma IsEquilibriumState.integral_transferOp [Fintype S] {ϕ_p f : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hf : Integrable f μ) :
    ∫ x, transferOp ϕ_p f x ∂μ = ∫ x, f x ∂μ := (hμ.isTransferOperator hcont hnorm).integral_eq hf
lemma IsEquilibriumState.integral_transferOp_iterate [Fintype S] {ϕ_p f : ShiftSpace S → ℝ}
    {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p) (hnorm : IsNormalizedPotential ϕ_p)
    (hμ : IsEquilibriumState ϕ_p μ) (hf : Integrable f μ) (n : ℕ) :
    ∫ x, (transferOp ϕ_p)^[n] f x ∂μ = ∫ x, f x ∂μ :=
  ((hμ.isTransferOperator hcont hnorm).iterate hμ.2.1 n).integral_eq hf
/-- Iterated conditional-expectation identity $(P^n f) \circ \sigma^n = \mu[f \mid
\sigma^{-n}\mathcal{B}]$ almost everywhere for any equilibrium state $\mu$ and $f \in L^1(\mu)$. -/
theorem IsEquilibriumState.transferOp_iterate_comp_ae_eq_condExp [Fintype S]
    {ϕ_p f : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)} (hcont : Continuous ϕ_p)
    (hnorm : IsNormalizedPotential ϕ_p) (hμ : IsEquilibriumState ϕ_p μ) (hf : Integrable f μ)
    (n : ℕ) : (fun x ↦ (transferOp ϕ_p)^[n] f (leftShift^[n] x)) =ᵐ[μ]
      μ[f | MeasurableSpace.comap (leftShift^[n]) inferInstance] := by
  have : IsProbabilityMeasure μ := hμ.1
  exact (hμ.isTransferOperator hcont hnorm).iterate_comp_ae_eq_condExp hμ.2.1 hf n
private def lipSubalgebra [Fintype S] (θ : ℝ) : Subalgebra ℝ C(ShiftSpace S, ℝ) where
  carrier := {f : C(ShiftSpace S, ℝ) | ∃ L ≥ 0, ∀ x y, |f x - f y| ≤ L * shiftDist θ x y}
  mul_mem' {f g} hf hg := by
    rcases hf with ⟨L₁, hL₁, hf⟩; rcases hg with ⟨L₂, hL₂, hg⟩
    refine ⟨‖f‖ * L₂ + ‖g‖ * L₁, by positivity, fun x y ↦ ?_⟩
    calc |f x * g x - f y * g y| = |f x * (g x - g y) + g y * (f x - f y)| := by ring_nf
      _ ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
          simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) (g y * (f x - f y))
      _ ≤ (‖f‖ * L₂ + ‖g‖ * L₁) * shiftDist θ x y := (add_le_add
          (mul_le_mul (f.norm_coe_le_norm x) (hg x y) (abs_nonneg _) (norm_nonneg f))
          (mul_le_mul (g.norm_coe_le_norm y) (hf x y) (abs_nonneg _) (norm_nonneg g))).trans_eq
            (by ring)
  one_mem' := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    rcases hf with ⟨L₁, hL₁, hf⟩; rcases hg with ⟨L₂, hL₂, hg⟩
    exact ⟨L₁ + L₂, add_nonneg hL₁ hL₂, fun x y ↦
      (show |(f x + g x) - (f y + g y)| = |(f x - f y) + (g x - g y)| by ring_nf).trans_le
        ((abs_add_le _ _).trans (by linarith [hf x y, hg x y]))⟩
  zero_mem' := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  algebraMap_mem' c := ⟨0, le_rfl, fun x y ↦ by change |c - c| ≤ 0 * shiftDist θ x y; simp⟩
private lemma separatesPoints_lipSubalgebra [Fintype S] {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    (lipSubalgebra (S := S) θ).SeparatesPoints := by
  intro x y hxy; obtain ⟨n, hn⟩ := nonempty_ne_set_of_ne hxy
  let A : Set (ShiftSpace S) := {z : ShiftSpace S | z n = x n}
  let ind : C(ShiftSpace S, ℝ) :=
    ⟨A.indicator 1, (isClopen_cylinder_coord n (x n)).continuous_indicator continuous_const⟩
  refine ⟨ind, ⟨ind, ⟨(θ ^ n)⁻¹, inv_nonneg.mpr (pow_nonneg hθ.1.le n), fun u v ↦ ?_⟩, rfl⟩, ?_⟩
  · by_cases huv : u n = v n
    · have heq : ind u = ind v := by
        dsimp [ind, A]; by_cases hu : u n = x n
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (huv.symm.trans hu)]; rfl
        · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun hv ↦ hu (huv.trans hv))]
      simp [heq, mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ.1.le n)) (shiftDist_nonneg hθ.1.le u v)]
    · have hge : θ ^ n ≤ shiftDist θ u v := by
        rw [shiftDist_of_ne θ (fun h : u = v ↦ huv (congrArg (fun z ↦ z n) h))]
        exact pow_le_pow_of_le_one hθ.1.le hθ.2.le (Nat.sInf_le huv)
      have h1 : |ind u - ind v| ≤ 1 := by
        dsimp [ind]; classical simp only [Set.indicator]; split_ifs <;> norm_num
      exact h1.trans (((inv_mul_cancel₀ (pow_ne_zero n hθ.1.ne')).symm).le.trans
        (mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (pow_nonneg hθ.1.le n))))
  · dsimp [ind, A]; rw [Set.indicator_of_mem rfl, Set.indicator_of_notMem (Ne.symm hn)]; norm_num
private lemma exists_tendsto_transferOp_iterate_const [Fintype S] [Nonempty S] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) {ϕ_p : ShiftSpace S → ℝ} (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitz θ ϕ_p) (f : ShiftSpace S → ℝ) (hf : Continuous f) :
    ∃ c : ℝ, ∀ x : ShiftSpace S, Tendsto (fun n : ℕ ↦ (transferOp ϕ_p)^[n] f x) atTop (𝓝 c) := by
  rcases hϕ_p with ⟨C_p, hCp⟩; let ε₀ : ℝ := min (1 - mixingParamA θ C_p) (1 - θ) / 2
  have hmin_pos := pos_min_sub_mixingParamA hθ hCp.1
  have hε₀ : ε₀ ∈ Set.Ioo 0 _ := ⟨half_pos hmin_pos, half_lt_self hmin_pos⟩
  let z₀ : ℝ := (1 + mixingUpperBoundZ0 θ C_p ε₀) / 2
  have hz_gt1 := one_lt_mixingUpperBoundZ0 hθ hCp.1 hε₀
  have hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε₀) := by dsimp [z₀]; constructor <;> linarith
  have hosc_zero : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : ShiftSpace S,
      |(transferOp ϕ_p)^[n] f x - (transferOp ϕ_p)^[n] f y| < δ := fun δ hδ ↦ by
    obtain ⟨⟨g, ⟨L, hL, hgL⟩⟩, hfg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
        (lipSubalgebra θ) (separatesPoints_lipSubalgebra hθ) f hf (δ / 3) (by linarith)
    have hs_gt1 : 1 < Real.sqrt z₀ := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1
    have hpow : Tendsto (fun n : ℕ ↦ (Real.sqrt z₀) ^ (-(n : ℝ))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.sqrt_nonneg z₀))
        (inv_lt_one_of_one_lt₀ hs_gt1)).congr fun n ↦ by
          rw [inv_pow, Real.rpow_neg (Real.sqrt_nonneg z₀), Real.rpow_natCast]
    have htend : Tendsto (fun n : ℕ ↦ (Real.sqrt z₀) ^ (-(n : ℝ)) /
        (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε₀)) * L) atTop (𝓝 0) := by
      simpa using (hpow.div_const _).mul_const L
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (δ / 3) (by linarith)
    refine ⟨N, fun n hn x y ↦ ?_⟩
    have hdiff : ∀ z, |f z - g z| ≤ δ / 3 := fun z ↦ by
      rw [abs_sub_comm]; exact (Real.norm_eq_abs _ ▸ hfg z).le
    have hPx := abs_transferOp_iterate_le hnorm n hdiff x
    have hPy := abs_transferOp_iterate_le hnorm n hdiff y
    have hPg : |(transferOp ϕ_p)^[n] g x - (transferOp ϕ_p)^[n] g y| < δ / 3 :=
      (transferOp_iterate_oscillation_le hθ hnorm hCp hε₀ hz₀ hL hgL n x y).trans_lt <| by
        have hN' := hN n hn; rw [Real.dist_eq, sub_zero] at hN'; exact (le_abs_self _).trans_lt hN'
    have hlin : (transferOp ϕ_p)^[n] f x - (transferOp ϕ_p)^[n] f y =
        ((transferOp ϕ_p)^[n] (fun z ↦ f z - g z) x - (transferOp ϕ_p)^[n] (fun z ↦ f z - g z) y) +
          ((transferOp ϕ_p)^[n] g x - (transferOp ϕ_p)^[n] g y) := by
      have hsub := congrFun (transferOp_iterate_sub ϕ_p f g n); linarith [hsub x, hsub y]
    exact hlin ▸ ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans_lt (by linarith)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (ShiftSpace S))
  have hcauchy : CauchySeq (fun n : ℕ ↦ (transferOp ϕ_p)^[n] f x₀) := Metric.cauchySeq_iff.mpr
    fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hosc_zero (ε / 3) (by linarith)
      have hstep : ∀ k : ℕ, |(transferOp ϕ_p)^[N + k] f x₀ - (transferOp ϕ_p)^[N] f x₀| ≤ ε / 3 :=
        fun k ↦ by
          rw [show (transferOp ϕ_p)^[N + k] f x₀ - (transferOp ϕ_p)^[N] f x₀ =
            (transferOp ϕ_p)^[k] (fun y ↦ (transferOp ϕ_p)^[N] f y - (transferOp ϕ_p)^[N] f x₀) x₀
              by rw [transferOp_iterate_sub, transferOp_iterate_const hnorm k, add_comm N k,
                Function.iterate_add_apply]]
          exact abs_transferOp_iterate_le hnorm k (fun y ↦ (hN N le_rfl y x₀).le) x₀
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
      have hm' := hstep (m - N); rw [Nat.add_sub_cancel' hm] at hm'
      have hn' := hstep (n - N); rw [Nat.add_sub_cancel' hn] at hn'
      exact ((show |(transferOp ϕ_p)^[m] f x₀ - (transferOp ϕ_p)^[n] f x₀| =
        |((transferOp ϕ_p)^[m] f x₀ - (transferOp ϕ_p)^[N] f x₀) -
          ((transferOp ϕ_p)^[n] f x₀ - (transferOp ϕ_p)^[N] f x₀)| by ring_nf).trans_le
            ((abs_sub _ _).trans (add_le_add hm' hn'))).trans_lt (by linarith)
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcauchy; refine ⟨c, fun x ↦ ?_⟩
  have hdiff0 : Tendsto (fun n : ℕ ↦ (transferOp ϕ_p)^[n] f x - (transferOp ϕ_p)^[n] f x₀)
      atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hosc_zero ε hε
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq, sub_zero]; exact hN n hn x x₀⟩
  simpa using hdiff0.add hc
/-- Existence and uniqueness of the Ruelle equilibrium state $\mu_{\phi_p}$ on `ShiftSpace S` for
any normalized symbolic-Lipschitz potential $\phi_p$ on a finite nonempty alphabet. -/
theorem existsUnique_equilibriumState [Fintype S] [Nonempty S] {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1)
    {ϕ_p : ShiftSpace S → ℝ} (hnorm : IsNormalizedPotential ϕ_p) (hϕ_p : IsShiftLipschitz θ ϕ_p) :
    ∃! μ : Measure (ShiftSpace S), IsEquilibriumState ϕ_p μ := by
  have hcont_p : Continuous ϕ_p := hϕ_p.continuous hθ
  let limVal : ∀ f : ShiftSpace S → ℝ, Continuous f → ℝ := fun f hf ↦
    (exists_tendsto_transferOp_iterate_const hθ hnorm hϕ_p f hf).choose
  have hlim : ∀ (f : ShiftSpace S → ℝ) (hf : Continuous f) (x : ShiftSpace S),
      Tendsto (fun n : ℕ ↦ (transferOp ϕ_p)^[n] f x) atTop (𝓝 (limVal f hf)) := fun f hf ↦
    (exists_tendsto_transferOp_iterate_const hθ hnorm hϕ_p f hf).choose_spec
  let x₀ : ShiftSpace S := Classical.arbitrary (ShiftSpace S)
  have hlim_eq : ∀ (f : ShiftSpace S → ℝ) (hf : Continuous f) (r : ℝ),
      Tendsto (fun n : ℕ ↦ (transferOp ϕ_p)^[n] f x₀) atTop (𝓝 r) → limVal f hf = r :=
    fun f hf _ hr ↦ tendsto_nhds_unique (hlim f hf x₀) hr
  let Λ : C_c(ShiftSpace S, ℝ) →ₚ[ℝ] ℝ :=
    { toFun g := limVal g g.continuous
      map_add' g₁ g₂ := hlim_eq _ (g₁ + g₂).continuous _ <|
        ((hlim g₁ g₁.continuous x₀).add (hlim g₂ g₂.continuous x₀)).congr'
          (Eventually.of_forall fun n ↦ (congrFun (transferOp_iterate_add ϕ_p g₁ g₂ n) x₀).symm)
      map_smul' c g := hlim_eq _ (c • g).continuous _ <|
        ((hlim g g.continuous x₀).const_mul c).congr'
          (Eventually.of_forall fun n ↦ (congrFun (transferOp_iterate_smul ϕ_p c g n) x₀).symm)
      monotone' g₁ g₂ hle := le_of_tendsto_of_tendsto (hlim g₁ g₁.continuous x₀)
        (hlim g₂ g₂.continuous x₀)
        (Eventually.of_forall fun n ↦ transferOp_iterate_mono ϕ_p n hle x₀) }
  let μ : Measure (ShiftSpace S) := RealRMK.rieszMeasure Λ
  have hint_μ : ∀ (f : ShiftSpace S → ℝ) (hf : Continuous f), ∫ x, f x ∂μ = limVal f hf :=
    fun f hf ↦ RealRMK.integral_rieszMeasure Λ ⟨⟨f, hf⟩, HasCompactSupport.of_compactSpace _⟩
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    have h1 : ∫ _x : ShiftSpace S, (1 : ℝ) ∂μ = 1 := (hint_μ _ continuous_const).trans
      (hlim_eq _ continuous_const 1 (by simp [transferOp_iterate_const hnorm]))
    rw [integral_const, smul_eq_mul, mul_one, Measure.real_def] at h1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), h1, ENNReal.ofReal_one]⟩
  have hinv_P : ∀ f : ShiftSpace S → ℝ, Continuous f →
      ∫ x, transferOp ϕ_p f x ∂μ = ∫ x, f x ∂μ := fun f hf ↦ by
    rw [hint_μ _ (continuous_transferOp hcont_p hf), hint_μ f hf]
    refine hlim_eq _ (continuous_transferOp hcont_p hf) _ ?_
    rw [show (fun n : ℕ ↦ (transferOp ϕ_p)^[n] (transferOp ϕ_p f) x₀) =
        fun n : ℕ ↦ (transferOp ϕ_p)^[n + 1] f x₀ by ext n; rw [Function.iterate_succ_apply]]
    exact (tendsto_add_atTop_iff_nat 1).mpr (hlim f hf x₀)
  have hmp_μ : MeasurePreserving leftShift μ μ :=
    ⟨measurable_leftShift,
      ext_of_forall_integral_eq_of_IsFiniteMeasure fun g : ShiftSpace S →ᵇ ℝ ↦ by
        rw [integral_map measurable_leftShift.aemeasurable g.continuous.aestronglyMeasurable,
          ← hinv_P (fun y ↦ g (leftShift y)) (g.continuous.comp continuous_leftShift)]
        simp only [transferOp_comp_leftShift hnorm]⟩
  refine ⟨μ, ⟨hprob_μ, hmp_μ, hinv_P⟩, fun ν hν ↦ ?_⟩; have : IsProbabilityMeasure ν := hν.1
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g : ShiftSpace S →ᵇ ℝ ↦ ?_
  have hiter_ν : ∀ n : ℕ, ∫ x, (transferOp ϕ_p)^[n] g x ∂ν = ∫ x, g x ∂ν := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', hν.2.2 _ (continuous_transferOp_iterate hcont_p g.continuous n), ih]
  have hdom : Tendsto (fun n : ℕ ↦ ∫ x, (transferOp ϕ_p)^[n] g x ∂ν) atTop
      (𝓝 (∫ _x, limVal g g.continuous ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
      (fun n ↦ (continuous_transferOp_iterate hcont_p g.continuous n).aestronglyMeasurable)
      (integrable_const ‖g‖)
      (fun n ↦ Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸
        abs_transferOp_iterate_le hnorm n (fun y ↦ g.norm_coe_le_norm y) x)
      (Eventually.of_forall fun x ↦ hlim g g.continuous x)
  simp only [hiter_ν, integral_const, probReal_univ, one_smul] at hdom
  exact (tendsto_nhds_unique tendsto_const_nhds hdom).trans (hint_μ g g.continuous).symm
/-- Canonical Ruelle equilibrium measure $\mu_{\phi_p}$ associated to a normalized symbolic
Lipschitz potential $\phi_p$ on a finite nonempty alphabet (and $0$ outside that domain). -/
noncomputable def equilibriumMeasure [Fintype S] (ϕ_p : ShiftSpace S → ℝ) :
    Measure (ShiftSpace S) := by
  classical
  exact if h : Nonempty S ∧ IsNormalizedPotential ϕ_p ∧
      ∃ θ ∈ Set.Ioo 0 1, IsShiftLipschitz θ ϕ_p then
    have : Nonempty S := h.1
    (existsUnique_equilibriumState h.2.2.choose_spec.1 h.2.1 h.2.2.choose_spec.2).choose
  else 0
/-- `equilibriumMeasure ϕ_p` is an equilibrium state whenever $S$ is nonempty and $\phi_p$ is a
normalized symbolic-Lipschitz potential. -/
theorem isEquilibriumState_equilibriumMeasure [Fintype S] [Nonempty S] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) {ϕ_p : ShiftSpace S → ℝ} (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitz θ ϕ_p) : IsEquilibriumState ϕ_p (equilibriumMeasure ϕ_p) := by
  classical
  have hex : Nonempty S ∧ IsNormalizedPotential ϕ_p ∧
      ∃ θ' ∈ Set.Ioo 0 1, IsShiftLipschitz θ' ϕ_p := ⟨inferInstance, hnorm, ⟨θ, hθ, hϕ_p⟩⟩
  rw [equilibriumMeasure, dite_eq_left_of_eq_true (eq_true hex)]
  exact (existsUnique_equilibriumState hex.2.2.choose_spec.1 hex.2.1
    hex.2.2.choose_spec.2).choose_spec.1
/-- Any equilibrium state $\mu$ of a normalized symbolic-Lipschitz potential $\phi_p$ coincides
with `equilibriumMeasure ϕ_p`. -/
theorem eq_equilibriumMeasure_of_isEquilibriumState [Fintype S] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 1) {ϕ_p : ShiftSpace S → ℝ} (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitz θ ϕ_p) {μ : Measure (ShiftSpace S)}
    (hμ : IsEquilibriumState ϕ_p μ) : μ = equilibriumMeasure ϕ_p := by
  have : IsProbabilityMeasure μ := hμ.1; have : Nonempty S := nonempty_of_isProbabilityMeasure μ
  exact (existsUnique_equilibriumState hθ hnorm hϕ_p).unique hμ
    (isEquilibriumState_equilibriumMeasure hθ hnorm hϕ_p)
/-- Explicit uniform exponential bound on the rate of correlations decay
$\|P^n(\phi - \mathbb{E}\phi)\|_\infty \le \frac{(\sqrt{z_0})^{-n}}{(\log \sqrt{z_0})(1 - a -
\varepsilon)} C_\phi$. -/
theorem correlation_decay_error_le [Fintype S] {θ C_p C_ϕ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitzWith θ ϕ_p C_p) (hμ : IsEquilibriumState ϕ_p μ)
    (hϕ : IsShiftLipschitzWith θ ϕ C_ϕ)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ C_p) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ C_p ε)) (n : ℕ) :
    supNorm (fun x ↦ (transferOp ϕ_p)^[n] (fun y ↦ ϕ y - ∫ z, ϕ z ∂μ) x) ≤
      (Real.sqrt z₀) ^ (-(n : ℝ)) /
        (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) * C_ϕ := by
  have : IsProbabilityMeasure μ := hμ.1; have hCϕ_nonneg : 0 ≤ C_ϕ := zero_le_one.trans hϕ.1
  set B := (Real.sqrt z₀) ^ (-(n : ℝ)) /
    (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ C_p - ε)) * C_ϕ
  have hB_nonneg : 0 ≤ B := mul_nonneg (div_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg z₀) _)
    (mul_pos (Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hz₀.1))
      (by linarith [hε.2.trans_le (min_le_left _ _)])).le) hCϕ_nonneg
  let ψ : ShiftSpace S → ℝ := fun y ↦ ϕ y - ∫ z, ϕ z ∂μ
  have hϕ_int : Integrable ϕ μ :=
    (hϕ.continuous hθ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψ_int : Integrable ψ μ := hϕ_int.sub (integrable_const _)
  have hPnψ_int : Integrable ((transferOp ϕ_p)^[n] ψ) μ :=
    (continuous_transferOp_iterate (hϕ_p.continuous hθ) ((hϕ.continuous hθ).sub continuous_const)
      n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_zero : ∫ y, (transferOp ϕ_p)^[n] ψ y ∂μ = 0 := by
    rw [hμ.integral_transferOp_iterate (hϕ_p.continuous hθ) hnorm hψ_int n]
    simp [ψ, integral_sub hϕ_int (integrable_const _)]
  refine supNorm_le_of_forall_abs_le hB_nonneg fun x ↦ ?_
  rw [show (transferOp ϕ_p)^[n] ψ x = ∫ y, ((transferOp ϕ_p)^[n] ψ x - (transferOp ϕ_p)^[n] ψ y) ∂μ
    by rw [integral_sub (integrable_const _) hPnψ_int, hint_zero, sub_zero,
      integral_const, probReal_univ, one_smul], ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono ((integrable_const _).sub hPnψ_int).norm (integrable_const B) fun y ↦
      Real.norm_eq_abs _ ▸ transferOp_iterate_oscillation_le hθ hnorm hϕ_p hε hz₀ hCϕ_nonneg
        (fun u v ↦ by simpa [ψ] using hϕ.2.2 u v) n x y).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
/-- Canonical-norm specialization of the correlation decay bound using `shiftLipNorm θ ϕ_p` and
`shiftLipNorm θ ϕ`. -/
theorem correlation_decay_error_shiftLipNorm_le [Fintype S] {θ ε z₀ : ℝ}
    {ϕ_p ϕ : ShiftSpace S → ℝ} {μ : Measure (ShiftSpace S)}
    (hθ : θ ∈ Set.Ioo 0 1) (hnorm : IsNormalizedPotential ϕ_p)
    (hϕ_p : IsShiftLipschitz θ ϕ_p) (hμ : IsEquilibriumState ϕ_p μ) (hϕ : IsShiftLipschitz θ ϕ)
    (hε : ε ∈ Set.Ioo 0 (min (1 - mixingParamA θ (shiftLipNorm θ ϕ_p)) (1 - θ)))
    (hz₀ : z₀ ∈ Set.Ioo 1 (mixingUpperBoundZ0 θ (shiftLipNorm θ ϕ_p) ε)) (n : ℕ) :
    supNorm (fun x ↦ (transferOp ϕ_p)^[n] (fun y ↦ ϕ y - ∫ z, ϕ z ∂μ) x) ≤
      (Real.sqrt z₀) ^ (-(n : ℝ)) /
        (Real.log (Real.sqrt z₀) * (1 - mixingParamA θ (shiftLipNorm θ ϕ_p) - ε)) *
          shiftLipNorm θ ϕ :=
  correlation_decay_error_le hθ hnorm (hϕ_p.isShiftLipschitzWith_shiftLipNorm hθ) hμ
    (hϕ.isShiftLipschitzWith_shiftLipNorm hθ) hε hz₀ n
end
/-! ### 7. Fair Bernoulli shift benchmark and shift-invariant Dirac non-equilibrium witness -/
lemma isNormalizedPotential_neg_log_two_bool :
    IsNormalizedPotential (fun _ : ShiftSpace Bool ↦ -Real.log 2) := fun _ ↦ by
  rw [Fintype.sum_bool, Real.exp_neg, Real.exp_log zero_lt_two]; norm_num
@[simp] lemma shiftLipNorm_neg_log_two_bool :
    shiftLipNorm 2⁻¹ (fun _ : ShiftSpace Bool ↦ -Real.log 2) = 1 := by
  rw [shiftLipNorm_const ⟨by norm_num, by norm_num⟩, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
  exact max_eq_left ((Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    |>.trans_eq (Real.log_exp 1))
/-- Canonical fair Bernoulli equilibrium measure on `ShiftSpace Bool` for the potential
$-\log 2$. -/
noncomputable def bernoulliEquilibriumBool : Measure (ShiftSpace Bool) :=
  equilibriumMeasure (fun _ : ShiftSpace Bool ↦ -Real.log 2)
lemma bernoulliEquilibriumBool_def :
    bernoulliEquilibriumBool = equilibriumMeasure (fun _ : ShiftSpace Bool ↦ -Real.log 2) := rfl
/-- `bernoulliEquilibriumBool` is the unique Ruelle equilibrium state of $-\log 2$ on
`ShiftSpace Bool`. -/
theorem isEquilibriumState_bernoulliEquilibriumBool :
    IsEquilibriumState (fun _ : ShiftSpace Bool ↦ -Real.log 2) bernoulliEquilibriumBool :=
  isEquilibriumState_equilibriumMeasure (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
    isNormalizedPotential_neg_log_two_bool (isShiftLipschitz_const (by norm_num) (-Real.log 2))
/-- Explicit fair-coin cylinder law: `bernoulliEquilibriumBool` assigns probability $2^{-n}$ to
every length-$n$ cylinder word $w \in \mathrm{Bool}^n$. -/
theorem bernoulliEquilibriumBool_cylinder {n : ℕ} (w : Fin n → Bool) :
    bernoulliEquilibriumBool {x : ShiftSpace Bool | ∀ i : Fin n, x i.val = w i} =
      (2⁻¹ : ℝ≥0∞) ^ n := by
  classical
  have hμ := isEquilibriumState_bernoulliEquilibriumBool
  have : IsProbabilityMeasure bernoulliEquilibriumBool := hμ.1
  let C : Set (ShiftSpace Bool) := {x : ShiftSpace Bool | ∀ i : Fin n, x i.val = w i}
  have hC_clopen : IsClopen C := by
    rw [show C = ⋂ i : Fin n, {x : ShiftSpace Bool | x i.val = w i} by ext x; simp [C]]
    exact ⟨isClosed_iInter fun i ↦ isClosed_cylinder_coord i.val (w i),
      isOpen_iInter_of_finite fun i ↦ isOpen_cylinder_coord i.val (w i)⟩
  let ind : ShiftSpace Bool → ℝ := C.indicator 1
  have hind_int : Integrable ind bernoulliEquilibriumBool :=
    (hC_clopen.continuous_indicator continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPn : ∀ x : ShiftSpace Bool,
      (transferOp (fun _ : ShiftSpace Bool ↦ -Real.log 2))^[n] ind x = (2⁻¹ : ℝ) ^ n := fun x ↦ by
    rw [transferOp_iterate_eq_sum_prependWord]
    have hexp : Real.exp (∑ _i : Fin n, (-Real.log 2)) = (2⁻¹ : ℝ) ^ n := by
      simp [Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two, inv_pow]
    have hterm : ∀ v : Fin n → Bool,
        Real.exp (∑ _i : Fin n, (-Real.log 2)) * ind (prependWord v x) =
          if v = w then (2⁻¹ : ℝ) ^ n else 0 := fun v ↦ by
      have hmem : prependWord v x ∈ C ↔ v = w := by
        simp only [C, Set.mem_ofPred_eq, funext_iff]
        exact ⟨fun h i ↦ by simpa [prependWord_apply_lt v x i.isLt] using h i,
          fun h i ↦ by simpa [prependWord_apply_lt v x i.isLt] using h i⟩
      rw [hexp]; split_ifs with hvw
      · simp [ind, Set.indicator_of_mem (hmem.mpr hvw)]
      · simp [ind, Set.indicator_of_notMem (mt hmem.mp hvw)]
    simp_rw [hterm]; simp
  have hint := hμ.integral_transferOp_iterate continuous_const
    isNormalizedPotential_neg_log_two_bool hind_int n
  simp only [hPn, integral_const, probReal_univ, one_smul, ind,
    integral_indicator_one hC_clopen.isOpen.measurableSet] at hint
  rw [Measure.real_def] at hint; rw [← ENNReal.ofReal_toReal (measure_ne_top _ C), ← hint,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
/-- Constant `false` fixed-point sequence in `ShiftSpace Bool`. -/
def constFalseBool : ShiftSpace Bool := ⟨fun _ ↦ false⟩
lemma constFalseBool_def : constFalseBool = ⟨fun _ ↦ false⟩ := rfl
@[simp, grind =] lemma constFalseBool_apply (n : ℕ) : constFalseBool n = false := rfl
@[simp, grind =] lemma leftShift_constFalseBool : leftShift constFalseBool = constFalseBool := by
  ext n; rfl
/-- Dirac mass at `constFalseBool` is shift-invariant. -/
theorem measurePreserving_dirac_constFalseBool :
    MeasurePreserving leftShift (Measure.dirac constFalseBool) (Measure.dirac constFalseBool) :=
  ⟨measurable_leftShift, by simp [Measure.map_dirac' measurable_leftShift]⟩
/-- Dirac mass at `constFalseBool` is shift-invariant yet NOT an equilibrium state of $-\log 2$. -/
theorem not_isEquilibriumState_dirac_constFalseBool :
    ¬ IsEquilibriumState (fun _ : ShiftSpace Bool ↦ -Real.log 2)
        (Measure.dirac constFalseBool) := by
  intro hμ; let A : Set (ShiftSpace Bool) := {x : ShiftSpace Bool | x 0 = false}
  let f : ShiftSpace Bool → ℝ := A.indicator 1
  have heq := hμ.2.2 f ((isClopen_cylinder_coord 0 false).continuous_indicator continuous_const)
  rw [integral_dirac, integral_dirac] at heq
  simp only [transferOp_apply, Fintype.sum_bool, Real.exp_neg, Real.exp_log zero_lt_two,
    show f constFalseBool = 1 from Set.indicator_of_mem (by simp [A]) _,
    show f (prepend false constFalseBool) = 1 from Set.indicator_of_mem (by simp [A]) _,
    show f (prepend true constFalseBool) = 0 from Set.indicator_of_notMem (by simp [A]) _] at heq
  norm_num at heq
end Papers.arxiv_2306_15057
