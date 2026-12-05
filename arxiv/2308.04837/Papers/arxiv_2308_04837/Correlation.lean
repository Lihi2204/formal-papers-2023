module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Dan Zhang and Staal A. Vinterbo, "A New Family of Perfect Polyphase Sequences with Low
   Cross-Correlation", arXiv:2308.04837 (v1), https://arxiv.org/abs/2308.04837v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.Cazac.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Periodic Sequence Correlation and Polyphase Sequences

Foundational definitions and correlation identities for complex sequences of period $N \ge 1$ on
$\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`), bridging to `PaperLib.InformationTheory.Cazac.Basic`:

1. **Periodic cross-correlation and auto-correlation**:
   `Papers.arxiv_2308_04837.periodicCrossCorr` ($R_{\mathbf{u}, \mathbf{v}}(\tau) =
   \sum_{t \in \mathbb{Z}/N\mathbb{Z}} u(t + \tau)\,\overline{v(t)}$) and
   `Papers.arxiv_2308_04837.periodicAutoCorr` ($R_{\mathbf{u}}(\tau) =
   R_{\mathbf{u}, \mathbf{u}}(\tau)$), with equivalences to `ZMod.periodicCrossCorr` and
   `ZMod.periodicAutoCorr`, zero-lag energy, and unit-amplitude triangle-inequality bounds.
2. **Perfect sequences and polyphase sequences**:
   `Papers.arxiv_2308_04837.IsPerfectSequence` ($R_{\mathbf{u}}(\tau) = 0$ for all $\tau \neq 0$),
   equivalence with `ZMod.IsZeroAutoCorr`, `Papers.arxiv_2308_04837.IsPolyphaseValue`
   ($\exp(2\pi i x)$ for $x \in \mathbb{Q}$, equivalent to being a complex root of unity), and
   `Papers.arxiv_2308_04837.IsPolyphaseSequence`.
3. **Family correlation maxima ($R_a$, $R_c$, $R_{\max}$)**:
   `Papers.arxiv_2308_04837.maxAutoCorr` ($R_a$), `Papers.arxiv_2308_04837.maxCrossCorr`
   ($R_c$), and `Papers.arxiv_2308_04837.maxCorr` ($R_{\max} = \max(R_a, R_c)$) for both
   indexed sequence families and finite sets of sequences (`maxAutoCorrOfFinset`,
   `maxCrossCorrOfFinset`, `maxCorrOfFinset`).

## Main declarations

* `Papers.arxiv_2308_04837.periodicCrossCorr`, `Papers.arxiv_2308_04837.periodicCrossCorr_def`,
  `Papers.arxiv_2308_04837.periodicCrossCorr_apply`,
  `Papers.arxiv_2308_04837.periodicAutoCorr`, `Papers.arxiv_2308_04837.periodicAutoCorr_def`,
  `Papers.arxiv_2308_04837.periodicAutoCorr_apply`: periodic cross-correlation and
  auto-correlation on `ZMod N → ℂ`.
* `Papers.arxiv_2308_04837.IsPerfectSequence`, `Papers.arxiv_2308_04837.isPerfectSequence_def`,
  `Papers.arxiv_2308_04837.isPerfectSequence_iff`,
  `Papers.arxiv_2308_04837.isPerfectSequence_iff_isZeroAutoCorr`: perfect sequence predicate and
  bridge to `ZMod.IsZeroAutoCorr`.
* `Papers.arxiv_2308_04837.IsPolyphaseValue`, `Papers.arxiv_2308_04837.isPolyphaseValue_def`,
  `Papers.arxiv_2308_04837.isPolyphaseValue_iff_exists_pow_eq_one`,
  `Papers.arxiv_2308_04837.IsPolyphaseSequence`,
  `Papers.arxiv_2308_04837.isPolyphaseSequence_def`,
  `Papers.arxiv_2308_04837.isPolyphaseSequence_iff`: rational-phase root-of-unity predicates.
* `Papers.arxiv_2308_04837.maxAutoCorr`, `Papers.arxiv_2308_04837.maxCrossCorr`,
  `Papers.arxiv_2308_04837.maxCorr`, `Papers.arxiv_2308_04837.maxAutoCorrOfFinset`,
  `Papers.arxiv_2308_04837.maxCrossCorrOfFinset`, `Papers.arxiv_2308_04837.maxCorrOfFinset`:
  maximum out-of-phase auto-correlation $R_a$, maximum cross-correlation $R_c$, and $R_{\max}$.

## Source correspondence

* Section 1 (`main-final.tex`, lines 109--129) and Section 2.2
  (line 298): all declarations in this module.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2308_04837

/-! ### Periodic Cross-Correlation and Auto-Correlation -/

section PeriodicCorrelation

variable {N : ℕ} [NeZero N]

/-- Periodic cross-correlation
$R_{\mathbf{u}, \mathbf{v}}(\tau) =
  \sum_{t \in \mathbb{Z}/N\mathbb{Z}} u(t + \tau)\,\overline{v(t)}$
of two complex sequences `u v : ZMod N → ℂ` at cyclic shift `τ : ZMod N`. -/
def periodicCrossCorr (u v : ZMod N → ℂ) (τ : ZMod N) : ℂ :=
  ∑ t : ZMod N, u (t + τ) * star (v t)

/-- Definitional formula for `periodicCrossCorr`. -/
theorem periodicCrossCorr_def (u v : ZMod N → ℂ) :
    periodicCrossCorr u v = fun τ : ZMod N ↦ ∑ t : ZMod N, u (t + τ) * star (v t) := by
  rfl

/-- Pointwise evaluation formula for `periodicCrossCorr`. -/
@[simp, grind =]
theorem periodicCrossCorr_apply (u v : ZMod N → ℂ) (τ : ZMod N) :
    periodicCrossCorr u v τ = ∑ t : ZMod N, u (t + τ) * star (v t) := by
  rfl

/-- Periodic auto-correlation $R_{\mathbf{u}}(\tau) = R_{\mathbf{u}, \mathbf{u}}(\tau)$ of a
complex sequence `u : ZMod N → ℂ` at cyclic shift `τ : ZMod N`. -/
def periodicAutoCorr (u : ZMod N → ℂ) (τ : ZMod N) : ℂ :=
  periodicCrossCorr u u τ

/-- Definitional formula for `periodicAutoCorr`. -/
theorem periodicAutoCorr_def (u : ZMod N → ℂ) :
    periodicAutoCorr u = periodicCrossCorr u u := by
  rfl

/-- Pointwise evaluation formula for `periodicAutoCorr`. -/
@[simp, grind =]
theorem periodicAutoCorr_apply (u : ZMod N → ℂ) (τ : ZMod N) :
    periodicAutoCorr u τ = ∑ t : ZMod N, u (t + τ) * star (u t) := by
  rfl

/-- Reindexing relation between `periodicCrossCorr` and `ZMod.periodicCrossCorr` from
`PaperLib.InformationTheory.Cazac.Basic`. -/
theorem periodicCrossCorr_eq_cazac (u v : ZMod N → ℂ) (τ : ZMod N) :
    periodicCrossCorr u v τ = ZMod.periodicCrossCorr u v (-τ) := by
  rw [periodicCrossCorr_apply, ZMod.periodicCrossCorr_apply]
  refine Fintype.sum_equiv (Equiv.addRight τ) _ _ fun t ↦ ?_
  simp

/-- Conjugate-symmetry norm identity
`‖periodicCrossCorr u v τ‖ = ‖ZMod.periodicCrossCorr v u τ‖`. -/
theorem norm_periodicCrossCorr_eq_cazac (u v : ZMod N → ℂ) (τ : ZMod N) :
    ‖periodicCrossCorr u v τ‖ = ‖ZMod.periodicCrossCorr v u τ‖ := by
  rw [periodicCrossCorr_eq_cazac, ZMod.periodicCrossCorr_neg, norm_star]

/-- Reindexing relation between `periodicAutoCorr` and `ZMod.periodicAutoCorr`. -/
theorem periodicAutoCorr_eq_cazac (u : ZMod N → ℂ) (τ : ZMod N) :
    periodicAutoCorr u τ = ZMod.periodicAutoCorr u (-τ) := by
  rw [periodicAutoCorr_def, ZMod.periodicAutoCorr_apply, periodicCrossCorr_eq_cazac,
    ZMod.periodicCrossCorr_apply]

/-- Range-indexed sum formula for `periodicCrossCorr` over `0 ≤ t < N`. -/
theorem periodicCrossCorr_eq_sum_range (u v : ZMod N → ℂ) (τ : ZMod N) :
    periodicCrossCorr u v τ =
      ∑ t ∈ Finset.range N, u ((t : ZMod N) + τ) * star (v (t : ZMod N)) := by
  rw [periodicCrossCorr_apply,
    ← Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ u ((t : ZMod N) + τ) * star (v (t : ZMod N)))]
  let e : Fin N ≃ ZMod N :=
    { toFun := fun t ↦ (t.val : ZMod N)
      invFun := fun t ↦ ⟨t.val, ZMod.val_lt t⟩
      left_inv := fun t ↦ Fin.ext (ZMod.val_cast_of_lt t.isLt)
      right_inv := fun t ↦ ZMod.natCast_zmod_val t }
  exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm

/-- Triangle-inequality bound `‖periodicCrossCorr u v τ‖ ≤ N` for unit-modulus sequences. -/
theorem norm_periodicCrossCorr_le {u v : ZMod N → ℂ}
    (hu : ∀ t : ZMod N, ‖u t‖ = 1) (hv : ∀ t : ZMod N, ‖v t‖ = 1) (τ : ZMod N) :
    ‖periodicCrossCorr u v τ‖ ≤ N := by
  rw [norm_periodicCrossCorr_eq_cazac]
  exact ZMod.IsConstantAmplitude.norm_periodicCrossCorr_le
    (ZMod.isConstantAmplitude_iff.mpr hv) (ZMod.isConstantAmplitude_iff.mpr hu) τ

/-- Zero-lag periodic auto-correlation equals `N` for any unit-modulus sequence. -/
theorem periodicAutoCorr_zero_of_norm_eq_one {u : ZMod N → ℂ}
    (hu : ∀ t : ZMod N, ‖u t‖ = 1) :
    periodicAutoCorr u 0 = (N : ℂ) := by
  rw [periodicAutoCorr_eq_cazac, neg_zero]
  exact ZMod.IsConstantAmplitude.periodicAutoCorr_zero (ZMod.isConstantAmplitude_iff.mpr hu)

end PeriodicCorrelation

/-! ### Perfect Sequences and Polyphase Sequences -/

section PerfectAndPolyphase

/-- A sequence `u : ZMod N → ℂ` is *perfect* if all out-of-phase periodic auto-correlation
coefficients vanish (`periodicAutoCorr u τ = 0` for all `τ ≠ 0`). -/
def IsPerfectSequence {N : ℕ} [NeZero N] (u : ZMod N → ℂ) : Prop :=
  ∀ τ : ZMod N, τ ≠ 0 → periodicAutoCorr u τ = 0

/-- Definitional unfolding lemma for `IsPerfectSequence`. -/
theorem isPerfectSequence_def {N : ℕ} [NeZero N] (u : ZMod N → ℂ) :
    IsPerfectSequence u = ∀ τ : ZMod N, τ ≠ 0 → periodicAutoCorr u τ = 0 := by
  rfl

/-- Logical equivalence characterizing `IsPerfectSequence`. -/
@[grind =]
theorem isPerfectSequence_iff {N : ℕ} [NeZero N] {u : ZMod N → ℂ} :
    IsPerfectSequence u ↔ ∀ τ : ZMod N, τ ≠ 0 → periodicAutoCorr u τ = 0 := by
  rfl

/-- Equivalence between `IsPerfectSequence` and `ZMod.IsZeroAutoCorr`. -/
theorem isPerfectSequence_iff_isZeroAutoCorr {N : ℕ} [NeZero N] {u : ZMod N → ℂ} :
    IsPerfectSequence u ↔ ZMod.IsZeroAutoCorr u := by
  rw [isPerfectSequence_iff, ZMod.isZeroAutoCorr_iff]
  refine ⟨fun h d hd ↦ ?_, fun h τ hτ ↦ ?_⟩
  · have hneg : -d ≠ 0 := neg_ne_zero.mpr hd
    have h1 := h (-d) hneg
    rw [periodicAutoCorr_eq_cazac, neg_neg] at h1
    exact h1
  · rw [periodicAutoCorr_eq_cazac]
    exact h (-τ) (neg_ne_zero.mpr hτ)

/-- Representative-indexed characterization of `IsPerfectSequence` over `0 < τ < N`. -/
theorem isPerfectSequence_iff_forall_lt {N : ℕ} [NeZero N] {u : ZMod N → ℂ} :
    IsPerfectSequence u ↔ ∀ τ : ℕ, 0 < τ → τ < N → periodicAutoCorr u (τ : ZMod N) = 0 := by
  rw [isPerfectSequence_iff]
  constructor
  · intro h τ hτ0 hτN
    apply h (τ : ZMod N)
    intro hz
    have hdvd : N ∣ τ := (ZMod.natCast_eq_zero_iff τ N).mp hz
    have hle : N ≤ τ := Nat.le_of_dvd hτ0 hdvd
    omega
  · intro h τ hτ
    have hpos : 0 < τ.val := by
      by_contra hle
      have hv0 : τ.val = 0 := by omega
      exact hτ (ZMod.val_injective N (by simpa using hv0))
    have hcast : ((τ.val : ℕ) : ZMod N) = τ := ZMod.natCast_zmod_val τ
    rw [← hcast]
    exact h τ.val hpos (ZMod.val_lt τ)

/-- A complex number `z : ℂ` is a *polyphase value* (rational root of unity) if
`z = Complex.exp (2 * Real.pi * Complex.I * x)` for some `x : ℚ`. -/
def IsPolyphaseValue (z : ℂ) : Prop :=
  ∃ x : ℚ, z = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Definitional unfolding lemma for `IsPolyphaseValue`. -/
theorem isPolyphaseValue_def (z : ℂ) :
    IsPolyphaseValue z = ∃ x : ℚ, z = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  rfl

/-- Logical equivalence characterizing `IsPolyphaseValue`. -/
@[grind =]
theorem isPolyphaseValue_iff {z : ℂ} :
    IsPolyphaseValue z ↔ ∃ x : ℚ, z = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
  rfl

/-- Every polyphase value lies on the complex unit circle (`‖z‖ = 1`). -/
theorem IsPolyphaseValue.norm_eq_one {z : ℂ} (hz : IsPolyphaseValue z) : ‖z‖ = 1 := by
  rcases hz with ⟨x, rfl⟩
  have hmul : (2 : ℂ) * ↑Real.pi * Complex.I * (x : ℂ) =
      (((2 * Real.pi * (x : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

/-- Every `M`-th root of unity (`0 < M`, `z ^ M = 1`) is a polyphase value. -/
theorem isPolyphaseValue_of_pow_eq_one {z : ℂ} {M : ℕ} (hM : 0 < M) (hz : z ^ M = 1) :
    IsPolyphaseValue z := by
  have : NeZero M := ⟨hM.ne'⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hω : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M hM.ne'
  obtain ⟨k, _, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
  refine ⟨(k : ℚ) / (M : ℚ), ?_⟩
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Every integer power of a primitive `M`-th root of unity (`0 < M`) is a polyphase value. -/
theorem isPolyphaseValue_of_isPrimitiveRoot {ζ : ℂ} {M : ℕ} (hζ : IsPrimitiveRoot ζ M)
    (hM : 0 < M) (k : ℕ) : IsPolyphaseValue (ζ ^ k) := by
  refine isPolyphaseValue_of_pow_eq_one hM ?_
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- A complex number is a polyphase value if and only if it is a root of unity of some positive
order `M : ℕ`. -/
theorem isPolyphaseValue_iff_exists_pow_eq_one {z : ℂ} :
    IsPolyphaseValue z ↔ ∃ M : ℕ, 0 < M ∧ z ^ M = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.den, x.pos, ?_⟩
    rw [← Complex.exp_nat_mul]
    have hmul : ((x.den : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (x : ℂ)) =
        ((x.num : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hden : ((x.den : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
      have hrat : (x : ℂ) = ((x.num : ℤ) : ℂ) / ((x.den : ℕ) : ℂ) := by
        exact_mod_cast (Rat.num_div_den x).symm
      rw [hrat]
      field_simp
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  · rintro ⟨M, hM, hz⟩
    exact isPolyphaseValue_of_pow_eq_one hM hz

/-- A sequence `u : ZMod N → ℂ` is a *polyphase sequence* if every entry `u t` is a rational root
of unity (`IsPolyphaseValue (u t)`). -/
def IsPolyphaseSequence {N : ℕ} (u : ZMod N → ℂ) : Prop :=
  ∀ t : ZMod N, IsPolyphaseValue (u t)

/-- Definitional unfolding lemma for `IsPolyphaseSequence`. -/
theorem isPolyphaseSequence_def {N : ℕ} (u : ZMod N → ℂ) :
    IsPolyphaseSequence u = ∀ t : ZMod N, IsPolyphaseValue (u t) := by
  rfl

/-- Logical equivalence characterizing `IsPolyphaseSequence`. -/
@[grind =]
theorem isPolyphaseSequence_iff {N : ℕ} {u : ZMod N → ℂ} :
    IsPolyphaseSequence u ↔ ∀ t : ZMod N, IsPolyphaseValue (u t) := by
  rfl

/-- Every entry of a polyphase sequence has unit complex norm. -/
theorem IsPolyphaseSequence.norm_eq_one {N : ℕ} {u : ZMod N → ℂ}
    (hu : IsPolyphaseSequence u) (t : ZMod N) : ‖u t‖ = 1 :=
  (hu t).norm_eq_one

/-- Every polyphase sequence has constant unit amplitude. -/
theorem IsPolyphaseSequence.isConstantAmplitude {N : ℕ} {u : ZMod N → ℂ}
    (hu : IsPolyphaseSequence u) : ZMod.IsConstantAmplitude u :=
  ZMod.isConstantAmplitude_iff.mpr hu.norm_eq_one

/-- A polyphase sequence is perfect if and only if it is CAZAC (`ZMod.IsCazac`). -/
theorem isPolyphaseSequence_and_isPerfect_iff_cazac {N : ℕ} [NeZero N] {u : ZMod N → ℂ} :
    (IsPolyphaseSequence u ∧ IsPerfectSequence u) ↔ (IsPolyphaseSequence u ∧ ZMod.IsCazac u) := by
  rw [ZMod.isCazac_iff, isPerfectSequence_iff_isZeroAutoCorr]
  exact ⟨fun ⟨hp, hperf⟩ ↦ ⟨hp, hp.isConstantAmplitude, hperf⟩, fun ⟨hp, _, hzac⟩ ↦ ⟨hp, hzac⟩⟩

end PerfectAndPolyphase

/-! ### Family Correlation Maxima ($R_a$, $R_c$, $R_{\max}$) -/

section FamilyCorrelation

/-- Set of out-of-phase periodic auto-correlation magnitudes of an indexed sequence family
`S : ι → ZMod N → ℂ`. -/
def autoCorrMagSet {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) : Set ℝ :=
  {r : ℝ | ∃ i : ι, ∃ τ : ZMod N, τ ≠ 0 ∧ ‖periodicAutoCorr (S i) τ‖ = r}

/-- Definitional unfolding lemma for `autoCorrMagSet`. -/
theorem autoCorrMagSet_def {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) :
    autoCorrMagSet S =
      {r : ℝ | ∃ i : ι, ∃ τ : ZMod N, τ ≠ 0 ∧ ‖periodicAutoCorr (S i) τ‖ = r} := by
  rfl

/-- Membership characterization for `autoCorrMagSet`. -/
@[simp]
theorem mem_autoCorrMagSet {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) (r : ℝ) :
    r ∈ autoCorrMagSet S ↔ ∃ i : ι, ∃ τ : ZMod N, τ ≠ 0 ∧ ‖periodicAutoCorr (S i) τ‖ = r := by
  rfl

/-- Maximum out-of-phase periodic auto-correlation magnitude $R_a$ of an indexed sequence family
`S : ι → ZMod N → ℂ` (returning `0` when the out-of-phase index set is empty, e.g. `N = 1`). -/
noncomputable def maxAutoCorr {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) : ℝ :=
  sSup (autoCorrMagSet S)

/-- Definitional unfolding lemma for `maxAutoCorr`. -/
theorem maxAutoCorr_def {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) :
    maxAutoCorr S = sSup (autoCorrMagSet S) := by
  rfl

/-- Set of periodic cross-correlation magnitudes between distinct sequences in an indexed family
`S : ι → ZMod N → ℂ`. -/
def crossCorrMagSet {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) : Set ℝ :=
  {r : ℝ | ∃ i j : ι, i ≠ j ∧ ∃ τ : ZMod N, ‖periodicCrossCorr (S i) (S j) τ‖ = r}

/-- Definitional unfolding lemma for `crossCorrMagSet`. -/
theorem crossCorrMagSet_def {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) :
    crossCorrMagSet S =
      {r : ℝ | ∃ i j : ι, i ≠ j ∧ ∃ τ : ZMod N, ‖periodicCrossCorr (S i) (S j) τ‖ = r} := by
  rfl

/-- Membership characterization for `crossCorrMagSet`. -/
@[simp]
theorem mem_crossCorrMagSet {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) (r : ℝ) :
    r ∈ crossCorrMagSet S ↔
      ∃ i j : ι, i ≠ j ∧ ∃ τ : ZMod N, ‖periodicCrossCorr (S i) (S j) τ‖ = r := by
  rfl

/-- Maximum periodic cross-correlation magnitude $R_c$ of an indexed sequence family
`S : ι → ZMod N → ℂ` (returning `0` when there are no distinct pairs `i ≠ j`). -/
noncomputable def maxCrossCorr {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) : ℝ :=
  sSup (crossCorrMagSet S)

/-- Definitional unfolding lemma for `maxCrossCorr`. -/
theorem maxCrossCorr_def {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) :
    maxCrossCorr S = sSup (crossCorrMagSet S) := by
  rfl

/-- Maximum correlation magnitude $R_{\max} = \max(R_a, R_c)$ of an indexed sequence family
`S : ι → ZMod N → ℂ`. -/
noncomputable def maxCorr {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) : ℝ :=
  max (maxAutoCorr S) (maxCrossCorr S)

/-- Definitional unfolding lemma for `maxCorr`. -/
theorem maxCorr_def {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) :
    maxCorr S = max (maxAutoCorr S) (maxCrossCorr S) := by
  rfl

/-- Set of out-of-phase periodic auto-correlation magnitudes of a finite set of sequences
`ℱ : Finset (ZMod N → ℂ)`. -/
def autoCorrMagSetOfFinset {N : ℕ} [NeZero N] (ℱ : Finset (ZMod N → ℂ)) : Set ℝ :=
  {r : ℝ | ∃ u ∈ ℱ, ∃ τ : ZMod N, τ ≠ 0 ∧ ‖periodicAutoCorr u τ‖ = r}

/-- Maximum out-of-phase periodic auto-correlation magnitude $R_a$ of a finite set of sequences
`ℱ : Finset (ZMod N → ℂ)`. -/
noncomputable def maxAutoCorrOfFinset {N : ℕ} [NeZero N] (ℱ : Finset (ZMod N → ℂ)) : ℝ :=
  sSup (autoCorrMagSetOfFinset ℱ)

/-- Set of periodic cross-correlation magnitudes between distinct sequences in a finite set
`ℱ : Finset (ZMod N → ℂ)`. -/
def crossCorrMagSetOfFinset {N : ℕ} [NeZero N] (ℱ : Finset (ZMod N → ℂ)) : Set ℝ :=
  {r : ℝ | ∃ u ∈ ℱ, ∃ v ∈ ℱ, u ≠ v ∧ ∃ τ : ZMod N, ‖periodicCrossCorr u v τ‖ = r}

/-- Maximum periodic cross-correlation magnitude $R_c$ of a finite set of sequences
`ℱ : Finset (ZMod N → ℂ)`. -/
noncomputable def maxCrossCorrOfFinset {N : ℕ} [NeZero N] (ℱ : Finset (ZMod N → ℂ)) : ℝ :=
  sSup (crossCorrMagSetOfFinset ℱ)

/-- Maximum correlation magnitude $R_{\max} = \max(R_a, R_c)$ of a finite set of sequences
`ℱ : Finset (ZMod N → ℂ)`. -/
noncomputable def maxCorrOfFinset {N : ℕ} [NeZero N] (ℱ : Finset (ZMod N → ℂ)) : ℝ :=
  max (maxAutoCorrOfFinset ℱ) (maxCrossCorrOfFinset ℱ)

/-- For a finite index type `ι` and `NeZero N`, `autoCorrMagSet S` is bounded above. -/
theorem bddAbove_autoCorrMagSet {N : ℕ} [NeZero N] {ι : Type*} [Finite ι]
    (S : ι → ZMod N → ℂ) : BddAbove (autoCorrMagSet S) := by
  have hsub : autoCorrMagSet S ⊆
      Set.range (fun p : ι × ZMod N ↦ ‖periodicAutoCorr (S p.1) p.2‖) := by
    rintro r ⟨i, τ, _, rfl⟩
    exact ⟨(i, τ), rfl⟩
  exact (Set.finite_range _).bddAbove.mono hsub

/-- For a finite index type `ι` and `NeZero N`, `crossCorrMagSet S` is bounded above. -/
theorem bddAbove_crossCorrMagSet {N : ℕ} [NeZero N] {ι : Type*} [Finite ι]
    (S : ι → ZMod N → ℂ) : BddAbove (crossCorrMagSet S) := by
  have hsub : crossCorrMagSet S ⊆
      Set.range (fun p : (ι × ι) × ZMod N ↦ ‖periodicCrossCorr (S p.1.1) (S p.1.2) p.2‖) := by
    rintro r ⟨i, j, _, τ, rfl⟩
    exact ⟨((i, j), τ), rfl⟩
  exact (Set.finite_range _).bddAbove.mono hsub

/-- `maxAutoCorr S` is always non-negative. -/
theorem maxAutoCorr_nonneg {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) :
    0 ≤ maxAutoCorr S := by
  rw [maxAutoCorr_def]
  rcases Set.eq_empty_or_nonempty (autoCorrMagSet S) with hemp | _
  · rw [hemp, Real.sSup_empty]
  · exact Real.sSup_nonneg (fun x ⟨_, _, _, hx⟩ ↦ hx ▸ norm_nonneg _)

/-- `maxCrossCorr S` is always non-negative. -/
theorem maxCrossCorr_nonneg {N : ℕ} [NeZero N] {ι : Type*} (S : ι → ZMod N → ℂ) :
    0 ≤ maxCrossCorr S := by
  rw [maxCrossCorr_def]
  rcases Set.eq_empty_or_nonempty (crossCorrMagSet S) with hemp | _
  · rw [hemp, Real.sSup_empty]
  · exact Real.sSup_nonneg (fun x ⟨_, _, _, _, hx⟩ ↦ hx ▸ norm_nonneg _)

/-- Every family of perfect sequences has zero maximum out-of-phase auto-correlation (`R_a = 0`). -/
theorem maxAutoCorr_eq_zero_of_forall_isPerfect {N : ℕ} [NeZero N] {ι : Type*}
    {S : ι → ZMod N → ℂ} (hS : ∀ i : ι, IsPerfectSequence (S i)) : maxAutoCorr S = 0 := by
  rw [maxAutoCorr_def]
  have hsub : autoCorrMagSet S ⊆ {0} := by
    rintro r ⟨i, τ, hτ, rfl⟩
    rw [hS i τ hτ, norm_zero]
    exact Set.mem_singleton 0
  rcases Set.eq_empty_or_nonempty (autoCorrMagSet S) with hemp | _
  · rw [hemp, Real.sSup_empty]
  · refine le_antisymm (Real.sSup_le (fun r hr ↦ ?_) le_rfl)
      (Real.sSup_nonneg (fun x ⟨_, _, _, hx⟩ ↦ hx ▸ norm_nonneg _))
    rcases hsub hr with rfl
    exact le_rfl

/-- Pointwise upper bound on cross-correlation magnitudes by `maxCrossCorr S`. -/
theorem norm_periodicCrossCorr_le_maxCrossCorr {N : ℕ} [NeZero N] {ι : Type*} [Finite ι]
    (S : ι → ZMod N → ℂ) {i j : ι} (hij : i ≠ j) (τ : ZMod N) :
    ‖periodicCrossCorr (S i) (S j) τ‖ ≤ maxCrossCorr S :=
  le_csSup (bddAbove_crossCorrMagSet S) ⟨i, j, hij, τ, rfl⟩

/-- Upper-bound criterion for `maxCrossCorr S`. -/
theorem maxCrossCorr_le {N : ℕ} [NeZero N] {ι : Type*} {S : ι → ZMod N → ℂ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ i j : ι, i ≠ j → ∀ τ : ZMod N, ‖periodicCrossCorr (S i) (S j) τ‖ ≤ B) :
    maxCrossCorr S ≤ B :=
  Real.sSup_le (fun _ ⟨i, j, hij, τ, hr⟩ ↦ hr ▸ hB i j hij τ) hB0

/-- Exact evaluation of `maxCrossCorr S` when an upper bound `B` is attained. -/
theorem maxCrossCorr_eq_of_le_of_exists {N : ℕ} [NeZero N] {ι : Type*} [Finite ι]
    {S : ι → ZMod N → ℂ} {B : ℝ}
    (hB : ∀ i j : ι, i ≠ j → ∀ τ : ZMod N, ‖periodicCrossCorr (S i) (S j) τ‖ ≤ B)
    (hatt : ∃ i j : ι, i ≠ j ∧ ∃ τ : ZMod N, ‖periodicCrossCorr (S i) (S j) τ‖ = B) :
    maxCrossCorr S = B := by
  obtain ⟨i, j, hij, τ, hτ⟩ := hatt
  have hB0 : 0 ≤ B := hτ ▸ norm_nonneg _
  refine le_antisymm (maxCrossCorr_le hB0 hB) ?_
  rw [← hτ]
  exact norm_periodicCrossCorr_le_maxCrossCorr S hij τ

/-- When every distinct pair and shift attains the same cross-correlation magnitude `c` and at
least one distinct pair exists, `maxCrossCorr S = c`. -/
theorem maxCrossCorr_eq_const {N : ℕ} [NeZero N] {ι : Type*} [Finite ι]
    {S : ι → ZMod N → ℂ} {c : ℝ}
    (hc : ∀ i j : ι, i ≠ j → ∀ τ : ZMod N, ‖periodicCrossCorr (S i) (S j) τ‖ = c)
    (hpair : ∃ i j : ι, i ≠ j) :
    maxCrossCorr S = c := by
  obtain ⟨i, j, hij⟩ := hpair
  exact maxCrossCorr_eq_of_le_of_exists (fun a b hab τ ↦ (hc a b hab τ).le)
    ⟨i, j, hij, 0, hc i j hij 0⟩

/-- When the index type `ι` is a `Subsingleton` (e.g. `Fin 1`), `maxCrossCorr S = 0`. -/
theorem maxCrossCorr_eq_zero_of_subsingleton {N : ℕ} [NeZero N] {ι : Type*} [Subsingleton ι]
    (S : ι → ZMod N → ℂ) : maxCrossCorr S = 0 := by
  have hemp : crossCorrMagSet S = ∅ := by
    ext r
    simp only [mem_crossCorrMagSet, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro i j hij _ _
    exact hij (Subsingleton.elim i j)
  rw [maxCrossCorr_def, hemp, Real.sSup_empty]

/-- For an indexed family `S : ι → ZMod N → ℂ` (`[Fintype ι]`), `maxAutoCorrOfFinset` on the image
equals `maxAutoCorr S`. -/
theorem maxAutoCorrOfFinset_image {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    [DecidableEq (ZMod N → ℂ)] (S : ι → ZMod N → ℂ) :
    maxAutoCorrOfFinset (Finset.univ.image S) = maxAutoCorr S := by
  have hset : autoCorrMagSetOfFinset (Finset.univ.image S) = autoCorrMagSet S := by
    ext r
    simp only [autoCorrMagSetOfFinset, autoCorrMagSet, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨i, rfl⟩, τ, hτ, hr⟩
      exact ⟨i, τ, hτ, hr⟩
    · rintro ⟨i, τ, hτ, hr⟩
      exact ⟨S i, ⟨i, rfl⟩, τ, hτ, hr⟩
  rw [maxAutoCorrOfFinset, maxAutoCorr, hset]

/-- For an injective indexed family `S : ι → ZMod N → ℂ` (`[Fintype ι]`), `maxCrossCorrOfFinset`
on the image equals `maxCrossCorr S`. -/
theorem maxCrossCorrOfFinset_image {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    [DecidableEq (ZMod N → ℂ)] {S : ι → ZMod N → ℂ} (hS : Function.Injective S) :
    maxCrossCorrOfFinset (Finset.univ.image S) = maxCrossCorr S := by
  have hset : crossCorrMagSetOfFinset (Finset.univ.image S) = crossCorrMagSet S := by
    ext r
    simp only [crossCorrMagSetOfFinset, crossCorrMagSet, Finset.mem_image, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, ⟨i, rfl⟩, v, ⟨j, rfl⟩, huv, τ, hr⟩
      exact ⟨i, j, fun hij ↦ huv (congrArg S hij), τ, hr⟩
    · rintro ⟨i, j, hij, τ, hr⟩
      exact ⟨S i, ⟨i, rfl⟩, S j, ⟨j, rfl⟩, fun huv ↦ hij (hS huv), τ, hr⟩
  rw [maxCrossCorrOfFinset, maxCrossCorr, hset]

/-- For an injective indexed family `S : ι → ZMod N → ℂ` (`[Fintype ι]`), `maxCorrOfFinset` on the
image equals `maxCorr S`. -/
theorem maxCorrOfFinset_image {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    [DecidableEq (ZMod N → ℂ)] {S : ι → ZMod N → ℂ} (hS : Function.Injective S) :
    maxCorrOfFinset (Finset.univ.image S) = maxCorr S := by
  rw [maxCorrOfFinset, maxCorr, maxAutoCorrOfFinset_image, maxCrossCorrOfFinset_image hS]

end FamilyCorrelation

end Papers.arxiv_2308_04837
