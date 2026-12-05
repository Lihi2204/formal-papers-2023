module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliot Glazer, "A Topological Tennenbaum
   Theorem", arXiv:2311.13699, https://arxiv.org/abs/2311.13699v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.AtomlessTransport
public import PaperLib.ModelTheory.Arithmetic.WeakTheories
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.ZeroOne
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Instances.CantorSpace

/-!
# Subtraction-Free Semiring Operations and Fair-Coin Measure on Cantor Space

This module develops the subtraction-free arithmetic operations (`arithAbsDiff`, `arithFloorDiv`),
the fair-coin measure symmetry and cylinder-restriction measure bounds, the Kolmogorov zero-one
tail contradiction (`not_tailInvariant_half`), and shared metric-tail / finite-set decomposition
lemmas used in the additive and multiplicative Cantor-series arguments of Elliot Glazer's
*A Topological Tennenbaum Theorem* (`arXiv:2311.13699v1`).

## Main declarations

- `Papers.arxiv_2311_13699.arithAbsDiff`, `Papers.arxiv_2311_13699.arithFloorDiv`:
  subtraction-free absolute difference $|a - b|$ in canonically ordered linear monoids and
  Euclidean floor quotient $\lfloor a / b \rfloor$ in models of
  `FirstOrder.Arithmetic.qIOpenTheory`.
- `Papers.arxiv_2311_13699.bitFlip`, `Papers.arxiv_2311_13699.measurePreserving_bitFlip`,
  `Papers.arxiv_2311_13699.fairCoinMeasure_eq_half_of_compl_eq_preimage`,
  `Papers.arxiv_2311_13699.fairCoinMeasure_le_pow_inv_of_injOn_compl`,
  `Papers.arxiv_2311_13699.tailReset`, `Papers.arxiv_2311_13699.not_tailInvariant_half`:
  complement symmetry, fiber-injectivity measure bounds, and Kolmogorov zero-one contradiction on
  Cantor space `ℕ → Bool` under `MeasureTheory.fairCoinMeasure`.
- `Papers.arxiv_2311_13699.dist_tail_le_quarter_of_geom`,
  `Papers.arxiv_2311_13699.fairCoinMeasure_eq_half_of_sub_iUnion_null`,
  `Papers.arxiv_2311_13699.fairCoinMeasure_lt_pow_inv_of_Icc`:
  geometric tail estimates and probability assembly helpers shared by both Cantor-series engines.

## Source correspondence

- `main.tex` (`arXiv:2311.13699v1`), lines 66--97, 220--243, and
  300--326: bitwise complement symmetry $P(z_{r'} < z_r) = 1/2$, injectivity of restriction away
  from $\{n + 1, \dots, n + k\}$, $\sigma$-additivity, and the Kolmogorov zero-one law tail-event
  contradiction.

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13699

open Filter Function MeasureTheory ProbabilityTheory Set FirstOrder FirstOrder.Arithmetic
open scoped ENNReal Topology

/-! ### 1. Subtraction-Free Semiring Arithmetic Helpers -/

section ArithHelpers

/-- Subtraction-free absolute difference $|a - b|$ in a canonically ordered linear monoid. -/
noncomputable def arithAbsDiff {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] (a b : M) : M :=
  if h : a ≤ b then (exists_add_of_le h).choose
  else (exists_add_of_le (le_of_not_ge h)).choose

theorem arithAbsDiff_def {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] (a b : M) :
    arithAbsDiff a b =
      if h : a ≤ b then (exists_add_of_le h).choose
      else (exists_add_of_le (le_of_not_ge h)).choose := by rfl

/-- When `a ≤ b`, `a + arithAbsDiff a b = b`. -/
theorem arithAbsDiff_eq_of_le {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] {a b : M} (h : a ≤ b) : a + arithAbsDiff a b = b := by
  simp only [arithAbsDiff, dite_eq_left h]
  exact (exists_add_of_le h).choose_spec.symm

/-- When `b ≤ a`, `b + arithAbsDiff a b = a`. -/
theorem arithAbsDiff_eq_of_ge {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] {a b : M} (h : b ≤ a) : b + arithAbsDiff a b = a := by
  by_cases hab : a ≤ b
  · obtain rfl : a = b := le_antisymm hab h
    exact arithAbsDiff_eq_of_le hab
  · simp only [arithAbsDiff, dite_eq_right hab]
    exact (exists_add_of_le (le_of_not_ge hab)).choose_spec.symm

@[simp, grind =]
theorem arithAbsDiff_self {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] [IsOrderedCancelAddMonoid M] (a : M) :
    arithAbsDiff a a = 0 :=
  add_left_cancel ((arithAbsDiff_eq_of_le le_rfl).trans (add_zero a).symm)

/-- Symmetry of `arithAbsDiff` in a cancellative canonically ordered linear monoid. -/
theorem arithAbsDiff_symm {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] [IsOrderedCancelAddMonoid M] (a b : M) :
    arithAbsDiff a b = arithAbsDiff b a := by
  rcases le_total a b with hab | hba
  · exact add_left_cancel ((arithAbsDiff_eq_of_le hab).trans (arithAbsDiff_eq_of_ge hab).symm)
  · exact add_left_cancel ((arithAbsDiff_eq_of_ge hba).trans (arithAbsDiff_eq_of_le hba).symm)

/-- When `b < a`, `arithAbsDiff a b < y ↔ a < b + y`. -/
theorem arithAbsDiff_lt_iff_of_lt {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] [IsOrderedCancelAddMonoid M] {a b y : M} (h : b < a) :
    arithAbsDiff a b < y ↔ a < b + y := by
  have heq : b + arithAbsDiff a b = a := arithAbsDiff_eq_of_ge h.le
  rw [← add_lt_add_iff_left b, heq]

/-- Distinct elements have positive `arithAbsDiff`. -/
theorem arithAbsDiff_pos_of_ne {M : Type*} [AddCommMonoid M] [LinearOrder M]
    [CanonicallyOrderedAdd M] {a b : M} (hne : a ≠ b) : 0 < arithAbsDiff a b := by
  refine lt_of_le_of_ne zero_le fun h0 ↦ hne ?_
  rcases le_total a b with hab | hba
  · have h := arithAbsDiff_eq_of_le hab
    rwa [← h0, add_zero] at h
  · have h := arithAbsDiff_eq_of_ge hba
    rw [← h0, add_zero] at h
    exact h.symm

/-- Subtraction-free Euclidean floor quotient `⌊a / b⌋` in any model of `qIOpenTheory`, returning
`0` when `b ≤ 0`. -/
noncomputable def arithFloorDiv {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (a b : M) : M :=
  if hb : 0 < b then (existsUnique_divMod_of_models_qIOpenTheory a b hb).exists.choose.1
  else 0

theorem arithFloorDiv_def {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (a b : M) :
    arithFloorDiv a b =
      if hb : 0 < b then (existsUnique_divMod_of_models_qIOpenTheory a b hb).exists.choose.1
      else 0 := by rfl

@[simp, grind =]
theorem arithFloorDiv_zero_right {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (a : M) :
    arithFloorDiv a 0 = 0 := by
  simp only [arithFloorDiv, dite_eq_right (lt_irrefl (0 : M))]

/-- For `0 < b`, `arithFloorDiv a b * b ≤ a`. -/
theorem arithFloorDiv_mul_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (a b : M) (hb : 0 < b) :
    arithFloorDiv a b * b ≤ a := by
  obtain ⟨h1, h2, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  let qr := (existsUnique_divMod_of_models_qIOpenTheory a b hb).exists.choose
  have hspec : qr.2 < b ∧ a = qr.1 * b + qr.2 :=
    (existsUnique_divMod_of_models_qIOpenTheory a b hb).exists.choose_spec
  have h0 : (0 : M) ≤ qr.2 := by have := h2; exact zero_le
  simp only [arithFloorDiv, dite_eq_left hb]
  change qr.1 * b ≤ a
  rw [hspec.2]
  exact le_add_of_nonneg_right h0

/-- For `0 < b`, `a < (arithFloorDiv a b + 1) * b`. -/
theorem lt_arithFloorDiv_add_one_mul {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (a b : M) (hb : 0 < b) :
    a < (arithFloorDiv a b + 1) * b := by
  obtain ⟨h1, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  let qr := (existsUnique_divMod_of_models_qIOpenTheory a b hb).exists.choose
  have hspec : qr.2 < b ∧ a = qr.1 * b + qr.2 :=
    (existsUnique_divMod_of_models_qIOpenTheory a b hb).exists.choose_spec
  simp only [arithFloorDiv, dite_eq_left hb]
  change a < (qr.1 + 1) * b
  rw [add_mul, one_mul, hspec.2]
  exact (add_lt_add_iff_left (qr.1 * b)).mpr hspec.1

/-- For `0 < b`, `arithFloorDiv a b < y ↔ a < y * b`. -/
theorem arithFloorDiv_lt_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] (a b y : M) (hb : 0 < b) :
    arithFloorDiv a b < y ↔ a < y * b := by
  obtain ⟨h1, h2, ⟨h3⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := h1
  have : CanonicallyOrderedAdd M := h2
  have : SuccAddOrder M := h3
  constructor
  · intro hlt
    have h1 : arithFloorDiv a b + 1 ≤ y := Order.add_one_le_iff.mpr hlt
    exact (lt_arithFloorDiv_add_one_mul a b hb).trans_le
      (mul_le_mul_of_nonneg_right h1 hb.le)
  · intro hlt
    by_contra hge
    have hy : y ≤ arithFloorDiv a b := le_of_not_gt hge
    have hmul : y * b ≤ a :=
      (mul_le_mul_of_nonneg_right hy hb.le).trans (arithFloorDiv_mul_le a b hb)
    exact not_lt_of_ge hmul hlt

/-- For `0 < b` and `b ≤ a`, `1 ≤ arithFloorDiv a b`. -/
theorem one_le_arithFloorDiv_of_le {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] {a b : M} (hb : 0 < b) (hba : b ≤ a) :
    1 ≤ arithFloorDiv a b := by
  by_contra hlt
  have h1 : arithFloorDiv a b < 1 := lt_of_not_ge hlt
  have h2 : a < 1 * b := (arithFloorDiv_lt_iff a b 1 hb).mp h1
  rw [one_mul] at h2
  exact not_lt_of_ge hba h2

end ArithHelpers

/-! ### 2. Fair Coin Measure and Kolmogorov 0-1 Tail Engine -/

section FairCoinTail

/-- Bitwise complement homeomorphism on Cantor space `ℕ → Bool`. -/
def bitFlip : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun r n := !r n
  invFun r n := !r n
  left_inv r := funext fun n ↦ Bool.not_not (r n)
  right_inv r := funext fun n ↦ Bool.not_not (r n)
  continuous_toFun :=
    continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)
  continuous_invFun :=
    continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

theorem bitFlip_def : (bitFlip : (ℕ → Bool) → (ℕ → Bool)) = fun r n ↦ !r n := by rfl

@[simp, grind =]
theorem bitFlip_apply (r : ℕ → Bool) (n : ℕ) : bitFlip r n = !r n := by rfl

@[simp, grind =]
theorem bitFlip_bitFlip (r : ℕ → Bool) : bitFlip (bitFlip r) = r :=
  bitFlip.left_inv r

/-- `bitFlip` has no fixed points on `ℕ → Bool`. -/
theorem bitFlip_ne_self (r : ℕ → Bool) : bitFlip r ≠ r := by
  intro h
  have h0 : (!r 0) = r 0 := congrArg (fun f ↦ f 0) h
  cases hr0 : r 0 <;> simp [hr0] at h0

private lemma fairCoinBit_preimage_not (u : Set Bool) :
    fairCoinBit (Bool.not ⁻¹' u) = fairCoinBit u := by
  classical
  have hsub : ∀ s : Set Bool,
      fairCoinBit s = (if false ∈ s then (2 : ℝ≥0∞)⁻¹ else 0) +
        (if true ∈ s then (2 : ℝ≥0∞)⁻¹ else 0) := fun s ↦ by
    rw [fairCoinBit_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.of_discrete),
      Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
    simp only [Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [hsub (Bool.not ⁻¹' u), hsub u]
  simp only [mem_preimage, Bool.not_false, Bool.not_true]
  exact add_comm _ _

/-- Bitwise complement preserves `fairCoinMeasure`. -/
theorem measurePreserving_bitFlip : MeasurePreserving bitFlip fairCoinMeasure fairCoinMeasure := by
  refine ⟨bitFlip.continuous.measurable, ?_⟩
  rw [fairCoinMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpi : bitFlip ⁻¹' ((s : Set ℕ).pi t) = (s : Set ℕ).pi (fun i ↦ Bool.not ⁻¹' t i) := by
    ext r
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, bitFlip_apply]
  rw [Measure.map_apply bitFlip.continuous.measurable
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i), hpi, ← fairCoinMeasure_def,
    fairCoinMeasure_pi]
  exact Finset.prod_congr rfl fun i _ ↦ fairCoinBit_preimage_not (t i)

/-- Any measurable set `A` whose complement is `bitFlip ⁻¹' A` has `fairCoinMeasure` equal to
`2⁻¹`. -/
theorem fairCoinMeasure_eq_half_of_compl_eq_preimage {A : Set (ℕ → Bool)}
    (hAm : MeasurableSet A) (hcompl : Aᶜ = bitFlip ⁻¹' A) :
    fairCoinMeasure A = (2 : ℝ≥0∞)⁻¹ := by
  have hAc : fairCoinMeasure Aᶜ = fairCoinMeasure A := by
    rw [hcompl]
    exact measurePreserving_bitFlip.measure_preimage hAm.nullMeasurableSet
  have hsum : fairCoinMeasure A + fairCoinMeasure A = 1 := by
    calc fairCoinMeasure A + fairCoinMeasure A
        = fairCoinMeasure A + fairCoinMeasure Aᶜ := by rw [hAc]
      _ = fairCoinMeasure Set.univ := measure_add_measure_compl hAm
      _ = 1 := measure_univ
  have h2x : (2 : ℝ≥0∞) * fairCoinMeasure A = 1 := by
    simpa [two_mul] using hsum
  calc fairCoinMeasure A
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * fairCoinMeasure A) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ := by rw [h2x, mul_one]

/-- If coordinate restriction to `sᶜ` is injective on a measurable set `E`, then
`fairCoinMeasure E ≤ 2⁻¹ ^ s.card`. -/
theorem fairCoinMeasure_le_pow_inv_of_injOn_compl {E : Set (ℕ → Bool)} (hEm : MeasurableSet E)
    (s : Finset ℕ) (hinj : Set.InjOn (fun r ↦ (s : Set ℕ)ᶜ.domRestrict r) E) :
    fairCoinMeasure E ≤ (2 : ℝ≥0∞)⁻¹ ^ s.card := by
  classical
  let S : Set ℕ := (s : Set ℕ)
  let T : Set ℕ := Sᶜ
  let Φ : (ℕ → Bool) → (S → Bool) × (T → Bool) := fun r ↦ (S.domRestrict r, T.domRestrict r)
  let ψ : (S → Bool) × (T → Bool) → (ℕ → Bool) := fun uv n ↦
    if hn : n ∈ S then uv.1 ⟨n, hn⟩ else uv.2 ⟨n, hn⟩
  have hΦ_meas : Measurable Φ :=
    (Set.measurable_restrict S).prodMk (Set.measurable_restrict T)
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    by_cases hn : n ∈ S
    · simp only [ψ, dite_eq_left hn]; exact (measurable_pi_apply _).comp measurable_fst
    · simp only [ψ, dite_eq_right hn]; exact (measurable_pi_apply _).comp measurable_snd
  have hψΦ : ∀ r, ψ (Φ r) = r := fun r ↦ by
    ext n
    by_cases hn : n ∈ S <;> simp [ψ, Φ, hn]
  have hE_eq : E = Φ ⁻¹' (ψ ⁻¹' E) := by ext r; simp [hψΦ r]
  let E' : Set ((S → Bool) × (T → Bool)) := ψ ⁻¹' E
  have hE'm : MeasurableSet E' := hψ_meas hEm
  let μS : Measure (S → Bool) := Measure.infinitePi fun _ : S ↦ fairCoinBit
  let μT : Measure (T → Bool) := Measure.infinitePi fun _ : T ↦ fairCoinBit
  have hmap : fairCoinMeasure.map Φ = μS.prod μT := by
    rw [fairCoinMeasure_def]
    exact TauCeti.Probability.infinitePi_map_pair_domRestrict (fun _ : ℕ ↦ fairCoinBit)
      disjoint_compl_right
  have hΦ_val : fairCoinMeasure E = (μS.prod μT) E' := by
    conv_lhs => rw [hE_eq, ← Measure.map_apply hΦ_meas hE'm, hmap]
  rw [hΦ_val, Measure.prod_apply_symm hE'm]
  have hslice_le : ∀ v : T → Bool, μS {u : S → Bool | (u, v) ∈ E'} ≤ (2 : ℝ≥0∞)⁻¹ ^ s.card := by
    intro v
    let A : Set (S → Bool) := {u : S → Bool | (u, v) ∈ E'}
    have hsub : A.Subsingleton := by
      intro u₁ hu₁ u₂ hu₂
      have hT_eq : T.domRestrict (ψ (u₁, v)) = T.domRestrict (ψ (u₂, v)) := by
        ext ⟨n, hn⟩
        have hnS : n ∉ S := hn
        simp [ψ, hnS]
      have hr_eq : ψ (u₁, v) = ψ (u₂, v) := hinj hu₁ hu₂ hT_eq
      ext ⟨n, hn⟩
      have h1 : ψ (u₁, v) n = u₁ ⟨n, hn⟩ := by simp [ψ, hn]
      have h2 : ψ (u₂, v) n = u₂ ⟨n, hn⟩ := by simp [ψ, hn]
      rw [← h1, ← h2, hr_eq]
    rcases hsub.eq_empty_or_singleton with h_empty | ⟨u₀, h_single⟩
    · change μS A ≤ _
      rw [h_empty, measure_empty]
      exact zero_le
    · change μS A ≤ _
      rw [h_single]
      have hpi_single : ({u₀} : Set (S → Bool)) =
          ((Finset.univ : Finset S) : Set S).pi (fun i ↦ ({u₀ i} : Set Bool)) := by
        ext u; simp [funext_iff]
      rw [hpi_single]
      have hpi_meas := Measure.infinitePi_pi (fun _ : S ↦ fairCoinBit)
        (s := (Finset.univ : Finset S)) (t := fun i ↦ ({u₀ i} : Set Bool))
        (fun _ _ ↦ MeasurableSet.of_discrete)
      change μS _ = _ at hpi_meas
      rw [hpi_meas]
      simp [fairCoinBit_singleton, Finset.prod_const, S]
  calc ∫⁻ v, μS {u : S → Bool | (u, v) ∈ E'} ∂μT
      ≤ ∫⁻ _v, (2 : ℝ≥0∞)⁻¹ ^ s.card ∂μT := lintegral_mono hslice_le
    _ = (2 : ℝ≥0∞)⁻¹ ^ s.card * μT Set.univ := lintegral_const _
    _ = (2 : ℝ≥0∞)⁻¹ ^ s.card := by rw [measure_univ, mul_one]

/-- Reset the first `N` coordinates of `r : ℕ → Bool` to `false`. -/
def tailReset (N : ℕ) (r : ℕ → Bool) : ℕ → Bool :=
  fun i ↦ if i < N then false else r i

theorem tailReset_def (N : ℕ) :
    tailReset N = fun (r : ℕ → Bool) (i : ℕ) ↦ if i < N then false else r i := by rfl

@[simp, grind =]
theorem tailReset_apply (N : ℕ) (r : ℕ → Bool) (i : ℕ) :
    tailReset N r i = if i < N then false else r i := by rfl

/-- `tailReset N` is measurable on `ℕ → Bool`. -/
theorem measurable_tailReset (N : ℕ) : Measurable (tailReset N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i < N
  · simp [tailReset, hi, measurable_const]
  · simp [tailReset, hi, measurable_pi_apply]

/-- No measurable tail-invariant event can have `fairCoinMeasure` equal to `2⁻¹` (Kolmogorov
zero-one law). -/
theorem not_tailInvariant_half {T : Set (ℕ → Bool)} (hTm : MeasurableSet T)
    (hT : fairCoinMeasure T = (2 : ℝ≥0∞)⁻¹) (htail : ∀ N : ℕ, T = tailReset N ⁻¹' T) :
    False := by
  classical
  let X : ℕ → (ℕ → Bool) → Bool := fun i r ↦ r i
  let s : ℕ → MeasurableSpace (ℕ → Bool) := fun i ↦ MeasurableSpace.comap (X i) inferInstance
  have hs_le : ∀ n, s n ≤ MeasurableSpace.pi := fun n ↦ (measurable_pi_apply n).comap_le
  have hs_indep : iIndep s fairCoinMeasure := by
    rw [fairCoinMeasure_def]
    exact (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ fairCoinBit)).iIndep
  have hT_tail : MeasurableSet[Filter.limsup s Filter.atTop] T := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro n
    rw [htail n]
    have htr_meas : Measurable[⨆ i ≥ n, s i, MeasurableSpace.pi] (tailReset n) := by
      refine (@measurable_pi_iff (ℕ → Bool) ℕ (fun _ ↦ Bool) (⨆ i ≥ n, s i) _
        (tailReset n)).mpr fun k ↦ ?_
      by_cases hk : k < n
      · intro u _
        have hpre : (fun r ↦ tailReset n r k) ⁻¹' u = if false ∈ u then Set.univ else ∅ := by
          ext r; by_cases hf : false ∈ u <;> simp [hk, hf]
        rw [hpre]
        split_ifs
        · exact @MeasurableSet.univ _ (⨆ i ≥ n, s i)
        · exact @MeasurableSet.empty _ (⨆ i ≥ n, s i)
      · intro u hu
        have hge : n ≤ k := Nat.le_of_not_lt hk
        have hid : (fun r ↦ tailReset n r k) = X k := funext fun r ↦ by simp [hk, X]
        rw [hid]
        exact le_iSup₂ (f := fun i (_ : i ≥ n) ↦ s i) k hge _ ⟨u, hu, rfl⟩
    exact htr_meas hTm
  rcases ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hs_indep hT_tail
      with h0 | h1
  · rw [hT] at h0; norm_num at h0
  · rw [hT] at h1; norm_num at h1

end FairCoinTail

/-! ### 3. Shared Cantor-Space Metric and Decomposition Helpers -/

section SharedHelpers

/-- Geometric tail bound: if consecutive steps from `m₀ + 1` onward decay by `5⁻¹ ^ m * δ`, the
distance from `f (m₀ + 1)` to its limit `z` is at most `δ / 4`. -/
theorem dist_tail_le_quarter_of_geom {M : Type*} [MetricSpace M] {f : ℕ → M} {z : M}
    {δ : ℝ} {m₀ : ℕ} (htend : Filter.Tendsto f Filter.atTop (𝓝 z))
    (hstep : ∀ m ≥ m₀ + 1, dist (f m) (f (m + 1)) ≤ (5 : ℝ)⁻¹ ^ m * δ) :
    dist (f (m₀ + 1)) z ≤ δ / 4 := by
  let g : ℕ → M := fun k ↦ f (k + (m₀ + 1))
  have hgtend : Filter.Tendsto g Filter.atTop (𝓝 z) :=
    htend.comp (Filter.tendsto_add_atTop_nat (m₀ + 1))
  have hgstep : ∀ k, dist (g k) (g (k + 1)) ≤ (δ / 5) * (5 : ℝ)⁻¹ ^ k := fun k ↦ by
    have hk := hstep (k + (m₀ + 1)) (by omega)
    have hpow : (5 : ℝ)⁻¹ ^ (k + (m₀ + 1)) ≤ (5 : ℝ)⁻¹ ^ (1 + k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hδ : 0 ≤ δ := by
      have h0 := dist_nonneg.trans (hstep (m₀ + 1) (by omega))
      exact nonneg_of_mul_nonneg_right h0 (pow_pos (by norm_num) _)
    have hidx : k + 1 + (m₀ + 1) = k + (m₀ + 1) + 1 := by omega
    calc dist (g k) (g (k + 1))
        = dist (f (k + (m₀ + 1))) (f (k + (m₀ + 1) + 1)) := by simp [g, hidx]
      _ ≤ (5 : ℝ)⁻¹ ^ (k + (m₀ + 1)) * δ := hk
      _ ≤ (5 : ℝ)⁻¹ ^ (1 + k) * δ := mul_le_mul_of_nonneg_right hpow hδ
      _ = (δ / 5) * (5 : ℝ)⁻¹ ^ k := by rw [pow_add, pow_one]; ring
  have hle := dist_le_of_le_geometric_of_tendsto₀ (r := (5 : ℝ)⁻¹) (C := δ / 5)
    (by norm_num) hgstep hgtend
  simpa [g, show (1 - (5 : ℝ)⁻¹) = 4 / 5 by norm_num, div_div] using hle.trans_eq (by ring)

/-- First coordinate of disagreement between two distinct sequences in `ℕ → Bool`. -/
theorem first_diff_of_ne {r₁ r₂ : ℕ → Bool} (hne : r₁ ≠ r₂) :
    ∃ m₀ : ℕ, r₁ m₀ ≠ r₂ m₀ ∧ ∀ i < m₀, r₁ i = r₂ i := by
  classical
  have hex : ∃ n, r₁ n ≠ r₂ n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ ?_⟩
  by_contra hne'
  exact Nat.find_min hex hi hne'

/-- Distinctness at coordinate `m₀` distinguishes the filtered `true`-sets on
`Finset.range (m₀ + 1)`. -/
theorem filter_diff_ne {m₀ : ℕ} {r₁ r₂ : ℕ → Bool} (hm₀ : r₁ m₀ ≠ r₂ m₀) :
    (Finset.range (m₀ + 1)).filter (fun i ↦ r₁ i = true) ≠
      (Finset.range (m₀ + 1)).filter (fun i ↦ r₂ i = true) := by
  intro h
  have hm₀_mem : m₀ ∈ Finset.range (m₀ + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m₀)
  have hiff : m₀ ∈ (Finset.range (m₀ + 1)).filter (fun i ↦ r₁ i = true) ↔
      m₀ ∈ (Finset.range (m₀ + 1)).filter (fun i ↦ r₂ i = true) := by rw [h]
  simp only [Finset.mem_filter, hm₀_mem, true_and] at hiff
  cases h1 : r₁ m₀ <;> cases h2 : r₂ m₀ <;> simp [h1, h2] at hiff hm₀

/-- Finite symmetric-difference decomposition for two sequences agreeing outside `s : Finset ℕ`. -/
theorem injOn_compl_decomp (s : Finset ℕ) {u₁ u₂ : ℕ → Bool}
    (huagree : ∀ i, i ∉ s → u₁ i = u₂ i) :
    let D₁ := s.filter fun i ↦ u₁ i = true ∧ u₂ i = false
    let D₂ := s.filter fun i ↦ u₂ i = true ∧ u₁ i = false
    let rAnd : ℕ → Bool := fun i ↦ u₁ i && u₂ i
    (u₁ = fun i ↦ if i ∈ D₁ then true else rAnd i) ∧
    (u₂ = fun i ↦ if i ∈ D₂ then true else rAnd i) ∧
    (bitFlip rAnd = fun i ↦ if i ∈ D₁ then true else bitFlip u₁ i) ∧
    (bitFlip rAnd = fun i ↦ if i ∈ D₂ then true else bitFlip u₂ i) ∧
    (∀ i ∈ D₁, rAnd i = false) ∧
    (∀ i ∈ D₂, rAnd i = false) ∧
    (∀ i ∈ D₁, bitFlip u₁ i = false) ∧
    (∀ i ∈ D₂, bitFlip u₂ i = false) ∧
    Disjoint D₁ D₂ ∧
    (u₁ ≠ u₂ → D₁ = ∅ → D₂.Nonempty) := by
  intro D₁ D₂ rAnd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; by_cases his : i ∈ s
    · cases hi1 : u₁ i <;> cases hi2 : u₂ i <;> simp [D₁, rAnd, his, hi1, hi2]
    · simp [D₁, rAnd, his, huagree i his]
  · ext i; by_cases his : i ∈ s
    · cases hi1 : u₁ i <;> cases hi2 : u₂ i <;> simp [D₂, rAnd, his, hi1, hi2]
    · simp [D₂, rAnd, his, huagree i his]
  · ext i; by_cases his : i ∈ s
    · cases hi1 : u₁ i <;> cases hi2 : u₂ i <;> simp [D₁, rAnd, his, hi1, hi2]
    · simp [D₁, rAnd, his, huagree i his]
  · ext i; by_cases his : i ∈ s
    · cases hi1 : u₁ i <;> cases hi2 : u₂ i <;> simp [D₂, rAnd, his, hi1, hi2]
    · simp [D₂, rAnd, his, huagree i his]
  · intro i hi; simp only [D₁, Finset.mem_filter] at hi; simp [rAnd, hi.2.2]
  · intro i hi; simp only [D₂, Finset.mem_filter] at hi; simp [rAnd, hi.2.2]
  · intro i hi; simp only [D₁, Finset.mem_filter] at hi; simp [hi.2.1]
  · intro i hi; simp only [D₂, Finset.mem_filter] at hi; simp [hi.2.1]
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [D₁, D₂, Finset.mem_filter] at hi1 hi2
    rw [hi1.2.1] at hi2
    exact Bool.false_ne_true hi2.2.2.symm
  · intro hune hD1e
    by_contra hD2e
    rw [Finset.not_nonempty_iff_eq_empty] at hD2e
    apply hune
    ext i
    by_cases his : i ∈ s
    · have hi1 : i ∉ D₁ := by simp [hD1e]
      have hi2 : i ∉ D₂ := by simp [hD2e]
      simp only [D₁, D₂, Finset.mem_filter, his, true_and, not_and] at hi1 hi2
      cases h1 : u₁ i <;> cases h2 : u₂ i
      · rfl
      · exact (hi2 h2 h1).elim
      · exact (hi1 h1 h2).elim
      · rfl
    · exact huagree i his

/-- Finite initial-segment decomposition of `r` and `bitFlip (tailReset N r)` over `range N`. -/
theorem tailReset_decomp (N : ℕ) (r : ℕ → Bool) :
    let B := (Finset.range N).filter fun i ↦ r i = true
    (r = fun i ↦ if i ∈ B then true else tailReset N r i) ∧
    (bitFlip (tailReset N r) = fun i ↦ if i ∈ B then true else bitFlip r i) ∧
    (∀ i ∈ B, tailReset N r i = false) ∧
    (∀ i ∈ B, bitFlip r i = false) := by
  intro B
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; by_cases hi : i < N
    · cases hri : r i <;> simp [B, hi, hri]
    · have hi' : i ∉ B := fun hmem ↦ hi (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
      simp [hi, hi']
  · ext i; by_cases hi : i < N
    · cases hri : r i <;> simp [B, hi, hri]
    · have hi' : i ∉ B := fun hmem ↦ hi (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
      simp [hi, hi']
  · intro i hi; simp [(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)]
  · intro i hi; simp [(Finset.mem_filter.mp hi).2]

/-- If `T ⊆ A`, `Aᶜ = bitFlip ⁻¹' A`, and `A \ T ⊆ ⋃ n, E n` with `fairCoinMeasure (E n) < 2⁻¹ ^ k`
for all `n, k`, then `fairCoinMeasure T = 2⁻¹`. -/
theorem fairCoinMeasure_eq_half_of_sub_iUnion_null {A T : Set (ℕ → Bool)}
    {E : ℕ → Set (ℕ → Bool)} (hAm : MeasurableSet A) (hA_compl : Aᶜ = bitFlip ⁻¹' A)
    (hTA : T ⊆ A) (hdiff_sub : A \ T ⊆ ⋃ n : ℕ, E n)
    (hclaim : ∀ n k : ℕ, fairCoinMeasure (E n) < (2 : ℝ≥0∞)⁻¹ ^ k) :
    fairCoinMeasure T = (2 : ℝ≥0∞)⁻¹ := by
  have hEnull : ∀ n : ℕ, fairCoinMeasure (E n) = 0 := fun n ↦ by
    refine le_antisymm ?_ bot_le
    have hle : ∀ k : ℕ, fairCoinMeasure (E n) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := fun k ↦ (hclaim n k).le
    exact ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
      (Filter.Eventually.of_forall hle)
  have hdiff_null : fairCoinMeasure (A \ T) = 0 :=
    measure_mono_null hdiff_sub (measure_iUnion_null hEnull)
  have h1 : fairCoinMeasure A ≤ fairCoinMeasure T + fairCoinMeasure (A \ T) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hTA]
    exact measure_union_le _ _
  rw [hdiff_null, add_zero] at h1
  exact (le_antisymm (measure_mono hTA) h1).trans
    (fairCoinMeasure_eq_half_of_compl_eq_preimage hAm hA_compl)

/-- Strict `< 2⁻¹ ^ k` measure bound from injectivity of restriction away from
`Finset.Icc (n + 1) (n + k + 1)`. -/
theorem fairCoinMeasure_lt_pow_inv_of_Icc {E : Set (ℕ → Bool)} (hEm : MeasurableSet E)
    (n k : ℕ)
    (hinj : Set.InjOn (fun r ↦ (Finset.Icc (n + 1) (n + k + 1) : Set ℕ)ᶜ.domRestrict r) E) :
    fairCoinMeasure E < (2 : ℝ≥0∞)⁻¹ ^ k := by
  have hle := fairCoinMeasure_le_pow_inv_of_injOn_compl hEm (Finset.Icc (n + 1) (n + k + 1)) hinj
  have hcard : (Finset.Icc (n + 1) (n + k + 1)).card = k + 1 := by
    simp only [Nat.card_Icc]; omega
  rw [hcard] at hle
  have hpow : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) < (2 : ℝ≥0∞)⁻¹ ^ k := by
    have h2 : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : NNReal) : ℝ≥0∞) := by norm_num
    rw [h2, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ENNReal.coe_lt_coe, _root_.pow_succ]
    simpa using mul_lt_mul_of_pos_left (by norm_num : (2⁻¹ : NNReal) < 1)
      (pow_pos (by norm_num : (0 : NNReal) < 2⁻¹) k)
  exact hle.trans_lt hpow

end SharedHelpers

/-! ### 4. Sanity and Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `arithAbsDiff` on `ℕ`. -/
theorem arithAbsDiff_nat_witness :
    arithAbsDiff (3 : ℕ) 8 = 5 ∧ arithAbsDiff (8 : ℕ) 3 = 5 := by
  have h1 := arithAbsDiff_eq_of_le (by norm_num : (3 : ℕ) ≤ 8)
  have h2 := arithAbsDiff_eq_of_ge (by norm_num : (3 : ℕ) ≤ 8)
  omega

/-- Non-vacuity witness for `arithFloorDiv` on `ℕ`. -/
theorem arithFloorDiv_nat_witness :
    arithFloorDiv (17 : ℕ) 5 = 3 ∧ arithFloorDiv (17 : ℕ) 0 = 0 := by
  have h1 := arithFloorDiv_mul_le (17 : ℕ) 5 (by norm_num)
  have h2 := lt_arithFloorDiv_add_one_mul (17 : ℕ) 5 (by norm_num)
  exact ⟨by omega, arithFloorDiv_zero_right 17⟩

/-- Non-vacuity witness for `fairCoinMeasure` on the cylinder `{r | r 0 = true}`. -/
theorem fairCoinMeasure_coord_zero_true :
    fairCoinMeasure {r : ℕ → Bool | r 0 = true} = (2 : ℝ≥0∞)⁻¹ := by
  have hpi : {r : ℕ → Bool | r 0 = true} =
      (({0} : Finset ℕ) : Set ℕ).pi (fun _ ↦ ({true} : Set Bool)) := by
    ext r; simp
  rw [hpi, fairCoinMeasure_pi, Finset.prod_singleton, fairCoinBit_singleton]

end Witnesses

end Papers.arxiv_2311_13699
