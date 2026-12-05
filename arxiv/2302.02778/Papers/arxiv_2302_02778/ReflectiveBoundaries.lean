module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Løvbak, Frédéric Blondeel, Adam Lee,
   Lander Vanroye, Andreas Van Barel, Giovanni Samaey, "Reversible random number generation for
   adjoint Monte Carlo simulation of the heat equation", arXiv:2302.02778,
   https://arxiv.org/abs/2302.02778, DOI: https://doi.org/10.1007/978-3-031-59762-6_22. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflective Boundary Conditions and Periodic Unfolding

This module formalizes Section 5 and Figure 5 (`LoBlLe:fig:reflections`) of Emil Løvbak, Frédéric
Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, and Giovanni Samaey, *Reversible random
number generation for adjoint Monte Carlo simulation of the heat equation* (`arXiv:2302.02778`):

* `reflectRight`: single-reflection boundary update on `[0, L]` at the right boundary `x = L`.
* `reflectRight_not_injective` and `reflectRight_fig5_witness`: two distinct initial particle
  positions `X_p, X_{p'} ∈ [0, L]` can collide at the same post-reflection position under the same
  rightward displacement (including the Figure 5 configuration `L = 12`, `X_p = 0`, `X_{p'} = 4`,
  `\Delta x = 10` landing at `10`).
* `ReflectedState` and `IsCanonicalState`: augmented particle state pairing position `pos ∈ [0, L]`
  with a discrete reflection orientation `dir ∈ {1, -1} : ℤˣ`.
* `reflectedStateEquivAddCircle`: exact bijection between canonical augmented states on `[0, L]`
  and the canonical periodic circle `AddCircle (2 * L)` of circumference `2 * L`.
* `reflectedStep`, `reflectedStep_conjugacy`, `reflectedStep_single_bounce_right`,
  `reflectedStep_single_bounce_left`, `reflectedStepEquiv`, and `reflectedStep_reverse`:
  conjugacy of reflected 1D dynamics with translation on `AddCircle (2 * L)`, exact single-bounce
  formulas at `x = L` and `x = 0`, and global reversibility of augmented particle trajectories.

## Source correspondence

- Reflective boundary non-injectivity and Figure 5 collision: Section 5, Figure 5
  (`reflections.tex`) and prose (`Loevbak.tex`, lines 557--565).
- Reflection-vector state augmentation and unfolding onto a periodic domain of length `2 * L`:
  Section 5, prose (`Loevbak.tex`, lines 565--566).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_02778

/-! ### Unaugmented Reflective Collision on `[0, L]` -/

/-- Single-reflection boundary update on `[0, L]` at the right wall `x = L`: a particle starting
at `x` with rightward displacement `dx` moves to `x + dx` if `x + dx ≤ L`, and otherwise reflects
across `L` to `2 * L - (x + dx)`. -/
noncomputable def reflectRight (L x dx : ℝ) : ℝ :=
  if x + dx ≤ L then x + dx else 2 * L - (x + dx)

/-- Unfolding identity for `reflectRight`. -/
theorem reflectRight_def (L x dx : ℝ) :
    reflectRight L x dx = if x + dx ≤ L then x + dx else 2 * L - (x + dx) := rfl

/-- When `x ∈ [0, L]` and `dx ∈ [0, L]`, `reflectRight L x dx` remains inside `[0, L]`. -/
theorem reflectRight_mem_Icc {L x dx : ℝ}
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hdx0 : 0 ≤ dx) (hdxL : dx ≤ L) :
    reflectRight L x dx ∈ Set.Icc 0 L := by
  rw [reflectRight_def]
  split_ifs with h
  · exact ⟨by linarith, h⟩
  · exact ⟨by linarith, by linarith⟩

/-- General non-injectivity of unaugmented reflective collisions on `[0, L]`: for any `L > 0` and
any target `y ∈ (L / 2, L)`, two distinct initial positions `x_p = 0` and `x_{p'} = 2 * L - 2 * y`
in `[0, L]` reach the same position `y` after moving by `dx = y`. -/
theorem reflectRight_not_injective {L y : ℝ} (hL2 : L / 2 < y) (hyL : y < L) :
    ∃ x₁ x₂ dx : ℝ,
      x₁ ∈ Set.Icc 0 L ∧ x₂ ∈ Set.Icc 0 L ∧ x₁ ≠ x₂ ∧
      reflectRight L x₁ dx = y ∧ reflectRight L x₂ dx = y := by
  refine ⟨0, 2 * L - 2 * y, y, ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩,
    fun h ↦ by linarith, ?_, ?_⟩
  · rw [reflectRight_def, zero_add, ite_eq_left hyL.le]
  · have hgt : ¬ ((2 * L - 2 * y) + y ≤ L) := by linarith
    rw [reflectRight_def, ite_eq_right hgt]
    ring

/-- Concrete Figure 5 collision (`L = 12`, `X_{p,\tau} = 0`, `X_{p',\tau} = 4`, `\Delta x = 10`):
both particles land at `10` despite distinct initial positions `0 ≠ 4`. -/
theorem reflectRight_fig5_witness :
    reflectRight 12 0 10 = 10 ∧ reflectRight 12 4 10 = 10 ∧ (0 : ℝ) ≠ 4 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [reflectRight_def, ite_eq_left (by norm_num)]
    norm_num
  · rw [reflectRight_def, ite_eq_right (by norm_num)]
    norm_num

/-! ### Reflection-Vector Augmented State Space and `AddCircle (2 * L)` Unfolding -/

/-- Augmented 1D reflected particle state on `[0, L]`: physical position `pos : ℝ` together with
a discrete reflection orientation `dir : ℤˣ` (`1` for the forward sheet `[0, L)`, `-1` for the
reflected sheet `(0, L]`). -/
@[ext]
structure ReflectedState where
  /-- Physical position in `[0, L]`. -/
  pos : ℝ
  /-- Discrete reflection sign (`1` or `-1`). -/
  dir : ℤˣ

/-- Canonical fundamental-domain condition on `[0, L]`: forward orientation `dir = 1` covers
`[0, L)` while reflected orientation `dir = -1` covers `(0, L]`. -/
def IsCanonicalState (L : ℝ) (s : ReflectedState) : Prop :=
  (s.dir = 1 ∧ 0 ≤ s.pos ∧ s.pos < L) ∨ (s.dir = -1 ∧ 0 < s.pos ∧ s.pos ≤ L)

/-- Unfolding identity for `IsCanonicalState`. -/
theorem isCanonicalState_def (L : ℝ) (s : ReflectedState) :
    IsCanonicalState L s =
      ((s.dir = 1 ∧ 0 ≤ s.pos ∧ s.pos < L) ∨ (s.dir = -1 ∧ 0 < s.pos ∧ s.pos ≤ L)) := rfl

/-- Physical position of any canonical state on `[0, L]` lies in `[0, L]`. -/
theorem IsCanonicalState.pos_mem_Icc {L : ℝ} {s : ReflectedState} (hs : IsCanonicalState L s) :
    s.pos ∈ Set.Icc 0 L := by
  rcases hs with ⟨_, h0, hL⟩ | ⟨_, h0, hL⟩
  · exact ⟨h0, hL.le⟩
  · exact ⟨h0.le, hL⟩

/-- Unfold an augmented state `s` onto the periodic circle `AddCircle (2 * L)` of circumference
`2 * L`. -/
noncomputable def unfoldToCircle (L : ℝ) (s : ReflectedState) : AddCircle (2 * L) :=
  if s.dir = 1 then (s.pos : AddCircle (2 * L))
  else ((2 * L - s.pos : ℝ) : AddCircle (2 * L))

/-- Unfolding identity for `unfoldToCircle`. -/
theorem unfoldToCircle_def (L : ℝ) (s : ReflectedState) :
    unfoldToCircle L s =
      if s.dir = 1 then (s.pos : AddCircle (2 * L))
      else ((2 * L - s.pos : ℝ) : AddCircle (2 * L)) :=
  rfl

/-- Canonical representative in `[0, 2 * L)` of `y : ℝ` modulo `2 * L`. -/
noncomputable def periodRem (L y : ℝ) : ℝ :=
  y - (⌊y / (2 * L)⌋ : ℝ) * (2 * L)

private lemma periodRem_nonneg {L : ℝ} (hL : 0 < L) (y : ℝ) : 0 ≤ periodRem L y := by
  have h2L : 0 < 2 * L := by positivity
  have hfl : (⌊y / (2 * L)⌋ : ℝ) ≤ y / (2 * L) := Int.floor_le (y / (2 * L))
  have hmul : (⌊y / (2 * L)⌋ : ℝ) * (2 * L) ≤ y := (le_div_iff₀ h2L).mp hfl
  dsimp [periodRem]
  linarith

private lemma periodRem_lt {L : ℝ} (hL : 0 < L) (y : ℝ) : periodRem L y < 2 * L := by
  have h2L : 0 < 2 * L := by positivity
  have hfl : y / (2 * L) < (⌊y / (2 * L)⌋ : ℝ) + 1 := Int.lt_floor_add_one (y / (2 * L))
  have hmul : y < ((⌊y / (2 * L)⌋ : ℝ) + 1) * (2 * L) := (div_lt_iff₀ h2L).mp hfl
  dsimp [periodRem]
  linarith

private lemma periodRem_add_zsmul {L : ℝ} (hL : 0 < L) (y : ℝ) (k : ℤ) :
    periodRem L (y + k • (2 * L)) = periodRem L y := by
  have h2L : (2 * L : ℝ) ≠ 0 := by positivity
  have hdiv : (y + k • (2 * L)) / (2 * L) = y / (2 * L) + (k : ℝ) := by
    rw [zsmul_eq_mul, add_div, mul_div_cancel_right₀ _ h2L]
  dsimp [periodRem]
  rw [hdiv, Int.floor_add_intCast, Int.cast_add, zsmul_eq_mul]
  ring

private lemma periodRem_eq_of_mem_Ico {L : ℝ} (hL : 0 < L) {y : ℝ}
    (hy0 : 0 ≤ y) (hy2L : y < 2 * L) : periodRem L y = y := by
  have h2L : 0 < 2 * L := by positivity
  have hq0 : 0 ≤ y / (2 * L) := div_nonneg hy0 h2L.le
  have hq1 : y / (2 * L) < 1 := (div_lt_one h2L).mpr hy2L
  have hfl : ⌊y / (2 * L)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hq0, hq1⟩
  simp [periodRem, hfl]

private lemma coe_periodRem {L : ℝ} (y : ℝ) :
    (periodRem L y : AddCircle (2 * L)) = (y : AddCircle (2 * L)) := by
  symm
  rw [QuotientAddGroup.eq]
  refine ⟨-⌊y / (2 * L)⌋, ?_⟩
  simp only [periodRem, zsmul_eq_mul, Int.cast_neg]
  ring

/-- Fold an unfolded coordinate `y : ℝ` into a canonical `ReflectedState` on `[0, L]`. -/
noncomputable def foldReal (L y : ℝ) : ReflectedState :=
  let r := periodRem L y
  if r < L then ⟨r, 1⟩ else ⟨2 * L - r, -1⟩

private lemma foldReal_add_zsmul {L : ℝ} (hL : 0 < L) (y : ℝ) (k : ℤ) :
    foldReal L (y + k • (2 * L)) = foldReal L y := by
  simp only [foldReal, periodRem_add_zsmul hL y k]

/-- Fold a point `u : AddCircle (2 * L)` into its canonical `ReflectedState` on `[0, L]`. -/
noncomputable def foldFromCircle (L : ℝ) (hL : 0 < L) (u : AddCircle (2 * L)) : ReflectedState :=
  Quotient.lift (foldReal L) (fun a b hab ↦ by
    have hab' : (a : AddCircle (2 * L)) = (b : AddCircle (2 * L)) := Quotient.sound hab
    rw [QuotientAddGroup.eq] at hab'
    rcases hab' with ⟨k, hk⟩
    have hb : b = a + k • (2 * L) := by
      have hk' : k • (2 * L) = -a + b := hk
      linarith
    rw [hb, foldReal_add_zsmul hL a k]) u

/-- Evaluation of `foldFromCircle` on a real representative `(y : AddCircle (2 * L))`. -/
@[simp]
theorem foldFromCircle_coe (L : ℝ) (hL : 0 < L) (y : ℝ) :
    foldFromCircle L hL (y : AddCircle (2 * L)) = foldReal L y := rfl

/-- Folding any point of `AddCircle (2 * L)` produces a canonical reflected state on `[0, L]`. -/
theorem foldFromCircle_isCanonical (L : ℝ) (hL : 0 < L) (u : AddCircle (2 * L)) :
    IsCanonicalState L (foldFromCircle L hL u) := by
  induction u using QuotientAddGroup.induction_on with
  | H y =>
    rw [foldFromCircle_coe, foldReal]
    set r := periodRem L y
    have hr0 : 0 ≤ r := periodRem_nonneg hL y
    have hr2L : r < 2 * L := periodRem_lt hL y
    split_ifs with hrL
    · exact Or.inl ⟨rfl, hr0, hrL⟩
    · exact Or.inr ⟨rfl, by linarith, by linarith⟩

/-- Exact isomorphism between canonical reflection-augmented states `{s // IsCanonicalState L s}`
on `[0, L]` and the periodic circle `AddCircle (2 * L)` of circumference `2 * L`. -/
noncomputable def reflectedStateEquivAddCircle (L : ℝ) (hL : 0 < L) :
    {s : ReflectedState // IsCanonicalState L s} ≃ AddCircle (2 * L) where
  toFun s := unfoldToCircle L s.1
  invFun u := ⟨foldFromCircle L hL u, foldFromCircle_isCanonical L hL u⟩
  left_inv s := by
    ext : 1
    rcases s with ⟨⟨x, d⟩, hs⟩
    rcases hs with ⟨hd, hx0, hxL⟩ | ⟨hd, hx0, hxL⟩
    · dsimp at hd hx0 hxL
      simp only [unfoldToCircle, hd, ↓reduceIte, foldFromCircle_coe, foldReal]
      rw [periodRem_eq_of_mem_Ico hL hx0 (by linarith), ite_eq_left hxL]
    · dsimp at hd hx0 hxL
      have hne : d ≠ 1 := by rw [hd]; decide
      simp only [unfoldToCircle, hne, ↓reduceIte, foldFromCircle_coe, foldReal]
      rw [periodRem_eq_of_mem_Ico hL (by linarith) (by linarith)]
      have hnlt : ¬ (2 * L - x < L) := by linarith
      rw [ite_eq_right hnlt]
      ext <;> simp [hd]
  right_inv u := by
    induction u using QuotientAddGroup.induction_on with
    | H y =>
      simp only [foldFromCircle_coe, foldReal]
      set r := periodRem L y
      split_ifs with hrL
      · simp only [unfoldToCircle, ↓reduceIte]
        exact coe_periodRem y
      · have hne : ((-1 : ℤˣ) = 1) = False := propext (by decide)
        simp only [unfoldToCircle, hne, ↓reduceIte, sub_sub_cancel]
        exact coe_periodRem y

/-- Forward evaluation of `reflectedStateEquivAddCircle`. -/
@[simp]
theorem reflectedStateEquivAddCircle_apply (L : ℝ) (hL : 0 < L)
    (s : {s : ReflectedState // IsCanonicalState L s}) :
    reflectedStateEquivAddCircle L hL s = unfoldToCircle L s.1 := rfl

/-- Inverse evaluation of `reflectedStateEquivAddCircle`. -/
@[simp]
theorem reflectedStateEquivAddCircle_symm_apply (L : ℝ) (hL : 0 < L) (u : AddCircle (2 * L)) :
    (reflectedStateEquivAddCircle L hL).symm u =
      ⟨foldFromCircle L hL u, foldFromCircle_isCanonical L hL u⟩ := rfl

/-! ### Reflected Particle Trajectory Step, Conjugacy, and Exact Reversibility -/

/-- Exact reflection-augmented trajectory update over `[0, L]` with positional increment `dx`,
defined by unfolding onto `AddCircle (2 * L)`, translating by `dx`, and folding back. -/
noncomputable def reflectedStep (L : ℝ) (hL : 0 < L)
    (s : {s : ReflectedState // IsCanonicalState L s}) (dx : ℝ) :
    {s : ReflectedState // IsCanonicalState L s} :=
  (reflectedStateEquivAddCircle L hL).symm
    (reflectedStateEquivAddCircle L hL s + (dx : AddCircle (2 * L)))

/-- Conjugacy theorem: under `reflectedStateEquivAddCircle L hL`, `reflectedStep` is strictly
conjugate to translation by `(dx : AddCircle (2 * L))` on the periodic domain of length
`2 * L`. -/
theorem reflectedStep_conjugacy (L : ℝ) (hL : 0 < L)
    (s : {s : ReflectedState // IsCanonicalState L s}) (dx : ℝ) :
    reflectedStateEquivAddCircle L hL (reflectedStep L hL s dx) =
      reflectedStateEquivAddCircle L hL s + (dx : AddCircle (2 * L)) :=
  (reflectedStateEquivAddCircle L hL).apply_symm_apply _

/-- Single right-wall reflection formula: starting from a forward canonical state `(x, 1)` with
`0 ≤ x < L`, if `L ≤ x + dx < 2 * L`, then `reflectedStep` reflects position across `L` to
`2 * L - (x + dx)` and flips the reflection orientation from `1` to `-1`. -/
theorem reflectedStep_single_bounce_right (L : ℝ) (hL : 0 < L) (x dx : ℝ)
    (hx0 : 0 ≤ x) (hxL : x < L) (hbounce_lo : L ≤ x + dx) (hbounce_hi : x + dx < 2 * L) :
    (reflectedStep L hL ⟨⟨x, 1⟩, Or.inl ⟨rfl, hx0, hxL⟩⟩ dx).1 =
      ⟨2 * L - (x + dx), -1⟩ := by
  simp only [reflectedStep, reflectedStateEquivAddCircle_symm_apply,
    reflectedStateEquivAddCircle_apply, unfoldToCircle, ↓reduceIte,
    ← QuotientAddGroup.mk_add, foldFromCircle_coe, foldReal]
  rw [periodRem_eq_of_mem_Ico hL (by linarith) hbounce_hi, ite_eq_right (not_lt.mpr hbounce_lo)]

/-- Single left-wall reflection formula: starting from a forward canonical state `(x, 1)` with
`0 ≤ x < L`, if `-L < x + dx < 0`, then `reflectedStep` reflects position across `0` to
`-(x + dx)` and flips the reflection orientation from `1` to `-1`. -/
theorem reflectedStep_single_bounce_left (L : ℝ) (hL : 0 < L) (x dx : ℝ)
    (hx0 : 0 ≤ x) (hxL : x < L) (hbounce_lo : -L < x + dx) (hbounce_hi : x + dx < 0) :
    (reflectedStep L hL ⟨⟨x, 1⟩, Or.inl ⟨rfl, hx0, hxL⟩⟩ dx).1 =
      ⟨-(x + dx), -1⟩ := by
  simp only [reflectedStep, reflectedStateEquivAddCircle_symm_apply,
    reflectedStateEquivAddCircle_apply, unfoldToCircle, ↓reduceIte,
    ← QuotientAddGroup.mk_add]
  have heq_circle : ((x + dx : ℝ) : AddCircle (2 * L)) =
      ((x + dx + 2 * L : ℝ) : AddCircle (2 * L)) := by
    symm
    rw [QuotientAddGroup.eq]
    refine ⟨-1, ?_⟩
    simp only [neg_smul, one_smul]
    ring
  rw [heq_circle, foldFromCircle_coe, foldReal,
    periodRem_eq_of_mem_Ico hL (by linarith) (by linarith)]
  have hnlt : ¬ (x + dx + 2 * L < L) := by linarith
  rw [ite_eq_right hnlt]
  ext <;> simp

/-- Bundled equivalence `reflectedStepEquiv` showing that for every displacement `dx : ℝ`,
`reflectedStep L hL · dx` is a global bijection on canonical reflection-augmented states whose
inverse is `reflectedStep L hL · (-dx)`. -/
noncomputable def reflectedStepEquiv (L : ℝ) (hL : 0 < L) (dx : ℝ) :
    {s : ReflectedState // IsCanonicalState L s} ≃
      {s : ReflectedState // IsCanonicalState L s} where
  toFun s := reflectedStep L hL s dx
  invFun s := reflectedStep L hL s (-dx)
  left_inv s := by
    apply (reflectedStateEquivAddCircle L hL).injective
    simp only [reflectedStep_conjugacy, QuotientAddGroup.mk_neg, add_neg_cancel_right]
  right_inv s := by
    apply (reflectedStateEquivAddCircle L hL).injective
    simp only [reflectedStep_conjugacy, QuotientAddGroup.mk_neg, neg_add_cancel_right]

/-- Exact single-step reversal identity for reflection-augmented particle dynamics: advancing by
`dx` and then by `-dx` recovers the exact initial position and reflection orientation. -/
@[simp]
theorem reflectedStep_reverse (L : ℝ) (hL : 0 < L)
    (s : {s : ReflectedState // IsCanonicalState L s}) (dx : ℝ) :
    reflectedStep L hL (reflectedStep L hL s dx) (-dx) = s :=
  (reflectedStateEquivAddCircle L hL).injective (by
    simp only [reflectedStep_conjugacy, QuotientAddGroup.mk_neg, add_neg_cancel_right])

/-- Resolution of the Figure 5 collision (`L = 12`, `X_p = 0`, `X_{p'} = 4`, `\Delta x = 10`) in
the reflection-augmented state space: both particles arrive at physical position `10` with distinct
reflection signs (`1` vs `-1`), and stepping backward with `-10` uniquely recovers `(0, 1)` and
`(4, 1)`. -/
theorem reflectedStep_fig5_resolved :
    let hL : (0 : ℝ) < 12 := by norm_num
    let sp : {s : ReflectedState // IsCanonicalState 12 s} :=
      ⟨⟨0, 1⟩, Or.inl ⟨rfl, le_rfl, by norm_num⟩⟩
    let sp' : {s : ReflectedState // IsCanonicalState 12 s} :=
      ⟨⟨4, 1⟩, Or.inl ⟨rfl, by norm_num, by norm_num⟩⟩
    (reflectedStep 12 hL sp 10).1 = ⟨10, 1⟩ ∧
      (reflectedStep 12 hL sp' 10).1 = ⟨10, -1⟩ ∧
      reflectedStep 12 hL sp 10 ≠ reflectedStep 12 hL sp' 10 ∧
      reflectedStep 12 hL (reflectedStep 12 hL sp 10) (-10) = sp ∧
      reflectedStep 12 hL (reflectedStep 12 hL sp' 10) (-10) = sp' := by
  intro hL sp sp'
  refine ⟨?_, ?_, ?_, reflectedStep_reverse 12 hL sp 10, reflectedStep_reverse 12 hL sp' 10⟩
  · simp only [reflectedStep, reflectedStateEquivAddCircle_symm_apply,
      reflectedStateEquivAddCircle_apply, unfoldToCircle, ↓reduceIte,
      ← QuotientAddGroup.mk_add, foldFromCircle_coe, foldReal, sp]
    rw [zero_add, periodRem_eq_of_mem_Ico hL (by norm_num) (by norm_num),
      ite_eq_left (by norm_num)]
  · have hbounce := reflectedStep_single_bounce_right 12 hL 4 10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa [sp'] using hbounce.trans (by ext <;> norm_num)
  · intro h
    have h1 : (reflectedStep 12 hL sp 10).1.dir = 1 := by
      have hp : (reflectedStep 12 hL sp 10).1 = ⟨10, 1⟩ := by
        simp only [reflectedStep, reflectedStateEquivAddCircle_symm_apply,
          reflectedStateEquivAddCircle_apply, unfoldToCircle, ↓reduceIte,
          ← QuotientAddGroup.mk_add, foldFromCircle_coe, foldReal, sp]
        rw [zero_add, periodRem_eq_of_mem_Ico hL (by norm_num) (by norm_num),
          ite_eq_left (by norm_num)]
      rw [hp]
    have h2 : (reflectedStep 12 hL sp' 10).1.dir = -1 := by
      have hp' := reflectedStep_single_bounce_right 12 hL 4 10
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hp'' : (reflectedStep 12 hL sp' 10).1 = ⟨10, -1⟩ := by
        simpa [sp'] using hp'.trans (by ext <;> norm_num)
      rw [hp'']
    have hdir := congrArg (fun s : {s : ReflectedState // IsCanonicalState 12 s} ↦ s.1.dir) h
    rw [h1, h2] at hdir
    exact absurd hdir (by decide)

end Papers.arxiv_2302_02778
