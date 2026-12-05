module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Fechner, Aleksandra Świątczak,
   "Delta-Sincov mappings in Banach algebras", arXiv:2303.03783 (v1),
   https://arxiv.org/abs/2303.03783v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

/-!
# Scalar Delta-Sincov Mappings

This module formalizes the introductory theory of the multiplicative Sincov functional equation and
the scalar delta-Sincov functional inequality under standard Lean axioms.

Given a set `X`, a mapping `S : X → X → M` into a multiplicative type `M` satisfies the
multiplicative Sincov equation if `S f h = S f g * S g h` for all `f g h : X`. When `T : X → X → E`
takes values in a seminormed ring `E` and `F : X → X → ℝ` is a real control function, the pair
`(T, F)` satisfies the delta-Sincov inequality if
`‖T f h - T f g * T g h‖ ≤ F f g * F g h - F f h` for all `f g h : X`. For complex-valued `S` and
strictly positive `F`, existence of a single pair `(f₀, g₀)` for which `k ↦ S g₀ k / F f₀ k` is
unbounded forces every ratio `k ↦ S g k / F f k` to be unbounded and forces `S` to be an exact
solution of the multiplicative Sincov equation (so `S` exhibits hyperstability under unbounded
growth relative to `F`).

## Main declarations

* `Papers.arxiv_2303_03783.IsSincov`: the multiplicative Sincov equation
  `∀ f g h, S f h = S f g * S g h`, together with unfold-free API (`isSincov_def`, `isSincov_iff`,
  `IsSincov.eq_mul`, `IsSincov.comp_hom`, `isSincov_zero`, `IsSincov.eq_zero_of_exists_eq_zero`).
* `Papers.arxiv_2303_03783.IsSincov.exists_ratio_repr` and
  `Papers.arxiv_2303_03783.isSincov_of_ratio_repr`: characterization of nonvanishing solutions
  in a group with zero (in particular any division ring or field) as ratios `φ f / φ g`.
* `Papers.arxiv_2303_03783.isSincov_div_iff_map_mul`: equivalence between multiplicativity of
  `F : X → A` on a group `X` and the Sincov equation for `(f, g) ↦ F (f * g⁻¹)`.
* `Papers.arxiv_2303_03783.IsDeltaSincov`: the delta-Sincov functional inequality
  `∀ f g h, ‖T f h - T f g * T g h‖ ≤ F f g * F g h - F f h`, with constant-control reduction
  `isDeltaSincov_const_iff_norm_sub_le`, control submultiplicativity
  `IsDeltaSincov.control_le_mul`, and zero-control rigidity
  `IsDeltaSincov.eq_zero_and_isSincov_of_control_eq_zero`.
* `Papers.arxiv_2303_03783.add_le_mul_of_isDeltaSincov`: submultiplicativity of `S + F` for
  nonnegative real-valued delta-Sincov pairs.
* `Papers.arxiv_2303_03783.iSup_nnnorm_eq_top_iff_not_isBounded_range`: equivalence between
  `(⨆ k, (‖z k‖₊ : ENNReal)) = ⊤` and `¬ Bornology.IsBounded (Set.range z)`.
* `Papers.arxiv_2303_03783.unbounded_ratio_forall_of_exists` and
  `Papers.arxiv_2303_03783.iSup_ratio_eq_top_forall_of_exists`: propagation of unboundedness of
  `k ↦ S g k / F f k` from one pair `(f₀, g₀)` to all pairs `(f, g)`.
* `Papers.arxiv_2303_03783.exists_ne_zero_of_unbounded` and
  `Papers.arxiv_2303_03783.eq_zero_of_forall_eq_zero`: nonvanishing of rows under the
  unboundedness hypothesis and the corresponding vanishing corollary.
* `Papers.arxiv_2303_03783.isSincov_of_isDeltaSincov_of_unbounded` and
  `Papers.arxiv_2303_03783.isSincov_of_isDeltaSincov_of_iSup_eq_top`: complex-valued delta-Sincov
  mappings with an unbounded `S / F` ratio satisfy the exact Sincov equation, accompanied by the
  non-constant infinite-domain witness `exp_sub_isDeltaSincov_unbounded_witness` on `ℝ`.

## Source correspondence

All results correspond to Sections 1 and 2 of Włodzimierz Fechner and Aleksandra Świątczak,
*Delta-Sincov mappings in Banach algebras*, `arXiv:2303.03783v1`:

* Equation `\eqref{pams}` — `isDeltaSincov_const_iff_norm_sub_le`.
* Equation `\eqref{S}` — `IsSincov`.
* Equation `\eqref{phi}` (Gronau's representation) — `IsSincov.exists_ratio_repr`,
  `isSincov_of_ratio_repr`.
* Section 1, Proposition (unlabelled, lines 118–124) — `isSincov_div_iff_map_mul`.
* Equation `\eqref{main}` — `IsDeltaSincov`, `isDeltaSincov_iff_abs`.
* Section 2, Proposition  — `add_le_mul_of_isDeltaSincov`.
* Section 2, zero-control observation (line 164) —
  `IsDeltaSincov.eq_zero_and_isSincov_of_control_eq_zero`.
* Section 2, Lemma  — `unbounded_ratio_forall_of_exists`,
  `iSup_ratio_eq_top_forall_of_exists`.
* Section 2, Corollary  — `exists_ne_zero_of_unbounded`, `eq_zero_of_forall_eq_zero`.
* Section 2, Theorem  — `isSincov_of_isDeltaSincov_of_unbounded`,
  `isSincov_of_isDeltaSincov_of_iSup_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03783

/-! ### Multiplicative Sincov equation -/

/-- A two-variable mapping `S : X → X → M` into a multiplicative type `M` satisfies the
multiplicative Sincov equation if `S f h = S f g * S g h` for all `f g h : X`. -/
def IsSincov {X M : Type*} [Mul M] (S : X → X → M) : Prop :=
  ∀ f g h : X, S f h = S f g * S g h

/-- Definitional unfolding of `IsSincov`. -/
lemma isSincov_def {X M : Type*} [Mul M] (S : X → X → M) :
    IsSincov S = (∀ f g h : X, S f h = S f g * S g h) := by
  rfl

/-- Logical characterization of `IsSincov`. -/
@[simp, grind =]
lemma isSincov_iff {X M : Type*} [Mul M] {S : X → X → M} :
    IsSincov S ↔ ∀ f g h : X, S f h = S f g * S g h :=
  Iff.rfl

/-- Elimination rule applying the multiplicative Sincov identity to `f`, `g`, `h`. -/
lemma IsSincov.eq_mul {X M : Type*} [Mul M] {S : X → X → M} (hS : IsSincov S) (f g h : X) :
    S f h = S f g * S g h :=
  hS f g h

/-- Post-composing a solution of the multiplicative Sincov equation with a multiplicative
homomorphism yields another solution. -/
lemma IsSincov.comp_hom {X M N H : Type*} [Mul M] [Mul N] [FunLike H M N] [MulHomClass H M N]
    {T : X → X → M} (hT : IsSincov T) (φ : H) :
    IsSincov (fun f g ↦ φ (T f g)) := by
  intro f g h
  dsimp only
  rw [hT.eq_mul f g h, map_mul]

/-- The identically zero two-variable mapping satisfies the multiplicative Sincov equation in any
type with a multiplicative zero. -/
lemma isSincov_zero {X M : Type*} [MulZeroClass M] : IsSincov (0 : X → X → M) := by
  intro f g h
  simp

/-- If a solution of the multiplicative Sincov equation in a `MulZeroClass` vanishes at a single
pair `(f₀, g₀)`, then it vanishes identically on `X × X`. -/
theorem IsSincov.eq_zero_of_exists_eq_zero {X M : Type*} [MulZeroClass M] {S : X → X → M}
    (hS : IsSincov S) (h0 : ∃ f₀ g₀ : X, S f₀ g₀ = 0) (f g : X) :
    S f g = 0 := by
  rcases h0 with ⟨f₀, g₀, hf₀g₀⟩
  have hfg₀ : S f g₀ = 0 := by
    rw [hS.eq_mul f f₀ g₀, hf₀g₀, mul_zero]
  rw [hS.eq_mul f g₀ g, hfg₀, zero_mul]

/-- Any solution of the multiplicative Sincov equation taking values in a group with zero (in
particular, any division ring or field) that does not vanish identically admits a ratio
representation `S f g = φ f / φ g` by a nowhere-vanishing map `φ : X → K`. -/
theorem IsSincov.exists_ratio_repr {X K : Type*} [GroupWithZero K] {S : X → X → K}
    (hS : IsSincov S) (hne : ∃ f₀ g₀ : X, S f₀ g₀ ≠ 0) :
    ∃ φ : X → K, (∀ f : X, φ f ≠ 0) ∧ ∀ f g : X, S f g = φ f / φ g := by
  rcases hne with ⟨f₀, g₀, hf₀g₀⟩
  have hne_all : ∀ f g : X, S f g ≠ 0 := by
    intro f g hzero
    exact hf₀g₀ (hS.eq_zero_of_exists_eq_zero ⟨f, g, hzero⟩ f₀ g₀)
  refine ⟨fun f ↦ S f g₀, fun f ↦ hne_all f g₀, fun f g ↦ ?_⟩
  dsimp only
  rw [hS.eq_mul f g g₀, mul_div_cancel_right₀ _ (hne_all g g₀)]

/-- Every ratio `(f, g) ↦ φ f / φ g` associated to a nowhere-vanishing map `φ : X → K` into a
group with zero satisfies the multiplicative Sincov equation. -/
theorem isSincov_of_ratio_repr {X K : Type*} [GroupWithZero K] (φ : X → K)
    (hφ : ∀ f : X, φ f ≠ 0) :
    IsSincov (fun f g ↦ φ f / φ g) := by
  intro f g h
  simp only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ (hφ g)]

/-- On a group `X`, a map `F : X → A` into a commutative ring is multiplicative if and only if
`S f g = F (f * g⁻¹)` satisfies the multiplicative Sincov equation. -/
theorem isSincov_div_iff_map_mul {X A : Type*} [Group X] [CommRing A] (F : X → A) :
    (∀ f g : X, F (f * g) = F f * F g) ↔ IsSincov (fun f g ↦ F (f * g⁻¹)) := by
  constructor
  · intro hF f g h
    rw [← hF (f * g⁻¹) (g * h⁻¹), mul_assoc, inv_mul_cancel_left]
  · intro hS f g
    have key := hS.eq_mul f 1 g⁻¹
    simpa [inv_inv] using key

/-! ### Delta-Sincov functional inequality and basic properties -/

/-- A mapping `T : X → X → E` into a non-unital seminormed ring `E` is a delta-Sincov mapping with
control function `F : X → X → ℝ` if `‖T f h - T f g * T g h‖ ≤ F f g * F g h - F f h` holds for
all `f g h : X`. -/
def IsDeltaSincov {X E : Type*} [NonUnitalSeminormedRing E] (T : X → X → E)
    (F : X → X → ℝ) : Prop :=
  ∀ f g h : X, ‖T f h - T f g * T g h‖ ≤ F f g * F g h - F f h

/-- Definitional unfolding of `IsDeltaSincov`. -/
lemma isDeltaSincov_def {X E : Type*} [NonUnitalSeminormedRing E] (T : X → X → E)
    (F : X → X → ℝ) :
    IsDeltaSincov T F = (∀ f g h : X, ‖T f h - T f g * T g h‖ ≤ F f g * F g h - F f h) := by
  rfl

/-- Logical characterization of `IsDeltaSincov`. -/
@[simp, grind =]
lemma isDeltaSincov_iff {X E : Type*} [NonUnitalSeminormedRing E] {T : X → X → E}
    {F : X → X → ℝ} :
    IsDeltaSincov T F ↔ ∀ f g h : X, ‖T f h - T f g * T g h‖ ≤ F f g * F g h - F f h :=
  Iff.rfl

/-- Pointwise norm bound extracted from `IsDeltaSincov`. -/
lemma IsDeltaSincov.norm_sub_le {X E : Type*} [NonUnitalSeminormedRing E] {T : X → X → E}
    {F : X → X → ℝ} (hTF : IsDeltaSincov T F) (f g h : X) :
    ‖T f h - T f g * T g h‖ ≤ F f g * F g h - F f h :=
  hTF f g h

/-- Absolute-value formulation of `IsDeltaSincov` for real-valued two-variable mappings. -/
lemma isDeltaSincov_iff_abs {X : Type*} {S F : X → X → ℝ} :
    IsDeltaSincov S F ↔ ∀ f g h : X, |S f h - S f g * S g h| ≤ F f g * F g h - F f h := by
  simp [Real.norm_eq_abs]

/-- Post-composing a delta-Sincov mapping with a norm-nonincreasing non-unital ring homomorphism
preserves the delta-Sincov inequality with the same control function. -/
lemma IsDeltaSincov.comp_nonUnitalRingHom {X E E' H : Type*} [NonUnitalSeminormedRing E]
    [NonUnitalSeminormedRing E'] [FunLike H E E'] [NonUnitalRingHomClass H E E']
    {T : X → X → E} {F : X → X → ℝ} (hTF : IsDeltaSincov T F) (φ : H)
    (hφ : ∀ x : E, ‖φ x‖ ≤ ‖x‖) :
    IsDeltaSincov (fun f g ↦ φ (T f g)) F := by
  intro f g h
  calc
    ‖φ (T f h) - φ (T f g) * φ (T g h)‖ = ‖φ (T f h - T f g * T g h)‖ := by
      rw [← map_mul, ← map_sub]
    _ ≤ ‖T f h - T f g * T g h‖ := hφ _
    _ ≤ F f g * F g h - F f h := hTF.norm_sub_le f g h

/-- For `0 ≤ c`, the constant `(1 + √(1 + 4c)) / 2` is strictly positive. -/
lemma half_one_add_sqrt_pos {c : ℝ} (hc : 0 ≤ c) :
    0 < (1 + Real.sqrt (1 + 4 * c)) / 2 := by
  have hrad : 0 ≤ 1 + 4 * c := by linarith
  have hsqrt : 0 ≤ Real.sqrt (1 + 4 * c) := Real.sqrt_nonneg _
  linarith

/-- For `0 ≤ c`, the constant `d = (1 + √(1 + 4c)) / 2` satisfies the quadratic relation
`d * d - d = c`. -/
lemma half_one_add_sqrt_mul_sub {c : ℝ} (hc : 0 ≤ c) :
    (1 + Real.sqrt (1 + 4 * c)) / 2 * ((1 + Real.sqrt (1 + 4 * c)) / 2) -
      (1 + Real.sqrt (1 + 4 * c)) / 2 = c := by
  have hrad : 0 ≤ 1 + 4 * c := by linarith
  have hsq : Real.sqrt (1 + 4 * c) * Real.sqrt (1 + 4 * c) = 1 + 4 * c :=
    Real.mul_self_sqrt hrad
  linarith

/-- With the constant control function `F _ _ = (1 + √(1 + 4c)) / 2` for `c ≥ 0`, the delta-Sincov
inequality is equivalent to the uniform approximate Sincov bound
`‖T f h - T f g * T g h‖ ≤ c`. -/
theorem isDeltaSincov_const_iff_norm_sub_le {X E : Type*} [NonUnitalSeminormedRing E]
    (T : X → X → E) {c : ℝ} (hc : 0 ≤ c) :
    IsDeltaSincov T (fun _ _ ↦ (1 + Real.sqrt (1 + 4 * c)) / 2) ↔
      ∀ f g h : X, ‖T f h - T f g * T g h‖ ≤ c := by
  simp only [isDeltaSincov_iff, half_one_add_sqrt_mul_sub hc]

/-- Any control function `F` for a delta-Sincov mapping is submultiplicative:
`F f h ≤ F f g * F g h` for all `f g h : X`. -/
theorem IsDeltaSincov.control_le_mul {X E : Type*} [NonUnitalSeminormedRing E]
    {T : X → X → E} {F : X → X → ℝ} (hTF : IsDeltaSincov T F) (f g h : X) :
    F f h ≤ F f g * F g h := by
  have hnorm : 0 ≤ F f g * F g h - F f h :=
    (norm_nonneg _).trans (hTF.norm_sub_le f g h)
  linarith

/-- If a nonnegative control function `F` of a delta-Sincov mapping `T` into a non-unital normed
ring vanishes at one pair `(f₀, g₀)`, then `F` vanishes identically and `T` solves the
multiplicative Sincov equation. -/
theorem IsDeltaSincov.eq_zero_and_isSincov_of_control_eq_zero {X E : Type*}
    [NonUnitalNormedRing E] {T : X → X → E} {F : X → X → ℝ} (hTF : IsDeltaSincov T F)
    (hF : ∀ f g : X, 0 ≤ F f g) (h0 : ∃ f₀ g₀ : X, F f₀ g₀ = 0) :
    (∀ f g : X, F f g = 0) ∧ IsSincov T := by
  rcases h0 with ⟨f₀, g₀, hf₀g₀⟩
  have hF_zero : ∀ f g : X, F f g = 0 := by
    intro f g
    have hfg₀ : F f g₀ = 0 := by
      have hle := hTF.control_le_mul f f₀ g₀
      rw [hf₀g₀, mul_zero] at hle
      exact le_antisymm hle (hF f g₀)
    have hle := hTF.control_le_mul f g₀ g
    rw [hfg₀, zero_mul] at hle
    exact le_antisymm hle (hF f g)
  refine ⟨hF_zero, fun f g h ↦ ?_⟩
  have hnorm := hTF.norm_sub_le f g h
  rw [hF_zero f g, hF_zero g h, hF_zero f h, mul_zero, sub_zero, norm_le_zero_iff,
    sub_eq_zero] at hnorm
  exact hnorm

/-- If `S, F : X → X → ℝ` are nonnegative and satisfy `IsDeltaSincov S F`, then their sum
`H = S + F` is submultiplicative: `(S + F) f h ≤ (S + F) f g * (S + F) g h`. -/
theorem add_le_mul_of_isDeltaSincov {X : Type*} {S F : X → X → ℝ}
    (hS : ∀ f g : X, 0 ≤ S f g) (hF : ∀ f g : X, 0 ≤ F f g) (hSF : IsDeltaSincov S F)
    (f g h : X) :
    (S + F) f h ≤ (S + F) f g * (S + F) g h := by
  have habs := isDeltaSincov_iff_abs.mp hSF f g h
  have hle : S f h - S f g * S g h ≤ F f g * F g h - F f h :=
    (le_abs_self _).trans habs
  simp only [Pi.add_apply]
  nlinarith [hS f g, hS g h, hF f g, hF g h]

/-! ### Unbounded ratios and hyperstability of complex delta-Sincov mappings -/

/-- The supremum of extended-nonnegative-real norms `(⨆ k, (‖z k‖₊ : ENNReal))` equals `⊤` if and
only if the range of `z` is unbounded in the bornological sense. -/
lemma iSup_nnnorm_eq_top_iff_not_isBounded_range {X E : Type*} [SeminormedAddCommGroup E]
    (z : X → E) :
    (⨆ k : X, (‖z k‖₊ : ENNReal)) = ⊤ ↔ ¬ Bornology.IsBounded (Set.range z) := by
  rw [← not_iff_not, Classical.not_not, isBounded_iff_forall_norm_le]
  constructor
  · intro htop
    refine ⟨((⨆ k : X, (‖z k‖₊ : ENNReal)).toNNReal : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact NNReal.coe_le_coe.mpr (ENNReal.toNNReal_mono htop (le_iSup _ k))
  · rintro ⟨C, hC⟩
    let Cnn : NNReal := ⟨max C 0, le_max_right C 0⟩
    have hle : (⨆ k : X, (‖z k‖₊ : ENNReal)) ≤ (Cnn : ENNReal) := by
      refine iSup_le fun k ↦ ENNReal.coe_le_coe.mpr ?_
      exact (hC (z k) ⟨k, rfl⟩).trans (le_max_left C 0)
    exact (hle.trans_lt ENNReal.coe_lt_top).ne

private lemma norm_div_ofReal_pos (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖z / (r : ℂ)‖ = ‖z‖ / r := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

private lemma unbounded_ratio_change_denom {X : Type*} {S : X → X → ℂ} {F : X → X → ℝ}
    (hF : ∀ f g : X, 0 < F f g) (hSF : IsDeltaSincov S F) {f₀ g₀ : X}
    (hunb : ¬ Bornology.IsBounded (Set.range fun k ↦ S g₀ k / (F f₀ k : ℂ))) (h : X) :
    ¬ Bornology.IsBounded (Set.range fun k ↦ S g₀ k / (F h k : ℂ)) := by
  intro hb
  apply hunb
  rw [isBounded_iff_forall_norm_le] at hb ⊢
  rcases hb with ⟨C, hC⟩
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  refine ⟨M * F h f₀, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk : ‖S g₀ k‖ / F h k ≤ M := by
    have := (hC _ ⟨k, rfl⟩).trans (le_max_left C 0)
    rwa [norm_div_ofReal_pos _ (hF h k)] at this
  have hS_le : ‖S g₀ k‖ ≤ M * F h k := (div_le_iff₀ (hF h k)).mp hk
  have hF_le : F h k ≤ F h f₀ * F f₀ k := hSF.control_le_mul h f₀ k
  have hS_le' : ‖S g₀ k‖ ≤ M * F h f₀ * F f₀ k := by
    calc
      ‖S g₀ k‖ ≤ M * F h k := hS_le
      _ ≤ M * (F h f₀ * F f₀ k) := mul_le_mul_of_nonneg_left hF_le hM_nonneg
      _ = M * F h f₀ * F f₀ k := (mul_assoc _ _ _).symm
  rw [norm_div_ofReal_pos _ (hF f₀ k)]
  exact (div_le_iff₀ (hF f₀ k)).mpr hS_le'

/-- If `S : X → X → ℂ` and `F : X → X → ℝ` with `F > 0` satisfy `IsDeltaSincov S F`, and there
exist `f₀, g₀ : X` such that `k ↦ S g₀ k / F f₀ k` is unbounded, then `k ↦ S g k / F f k` is
unbounded for all `f, g : X`. -/
theorem unbounded_ratio_forall_of_exists {X : Type*} {S : X → X → ℂ}
    {F : X → X → ℝ} (hF : ∀ f g : X, 0 < F f g) (hSF : IsDeltaSincov S F)
    (hunb : ∃ f₀ g₀ : X, ¬ Bornology.IsBounded (Set.range fun k ↦ S g₀ k / (F f₀ k : ℂ)))
    (f g : X) :
    ¬ Bornology.IsBounded (Set.range fun k ↦ S g k / (F f k : ℂ)) := by
  rcases hunb with ⟨f₀, g₀, hunb₀⟩
  have step1 : ¬ Bornology.IsBounded (Set.range fun k ↦ S g₀ k / (F g k : ℂ)) :=
    unbounded_ratio_change_denom hF hSF hunb₀ g
  have step2 : ¬ Bornology.IsBounded (Set.range fun k ↦ S g k / (F g k : ℂ)) := by
    intro hb
    apply step1
    rw [isBounded_iff_forall_norm_le] at hb ⊢
    rcases hb with ⟨C, hC⟩
    let M : ℝ := max C 0
    have hM_nonneg : 0 ≤ M := le_max_right C 0
    refine ⟨F g₀ g + ‖S g₀ g‖ * M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : ‖S g k‖ ≤ M * F g k := by
      have := (hC _ ⟨k, rfl⟩).trans (le_max_left C 0)
      rw [norm_div_ofReal_pos _ (hF g k)] at this
      exact (div_le_iff₀ (hF g k)).mp this
    have hdiff : ‖S g₀ k - S g₀ g * S g k‖ ≤ F g₀ g * F g k := by
      have := hSF.norm_sub_le g₀ g k
      linarith [hF g₀ k]
    have htri : ‖S g₀ k‖ ≤ (F g₀ g + ‖S g₀ g‖ * M) * F g k := by
      calc
        ‖S g₀ k‖ = ‖S g₀ k - S g₀ g * S g k + S g₀ g * S g k‖ := by ring_nf
        _ ≤ ‖S g₀ k - S g₀ g * S g k‖ + ‖S g₀ g * S g k‖ := norm_add_le _ _
        _ = ‖S g₀ k - S g₀ g * S g k‖ + ‖S g₀ g‖ * ‖S g k‖ := by rw [norm_mul]
        _ ≤ F g₀ g * F g k + ‖S g₀ g‖ * (M * F g k) :=
          add_le_add hdiff (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
        _ = (F g₀ g + ‖S g₀ g‖ * M) * F g k := by ring
    rw [norm_div_ofReal_pos _ (hF g k)]
    exact (div_le_iff₀ (hF g k)).mpr htri
  exact unbounded_ratio_change_denom hF hSF step2 f

/-- Extended-supremum formulation of `unbounded_ratio_forall_of_exists`: if
`⨆ k, (‖S g₀ k / F f₀ k‖₊ : ENNReal) = ⊤` for some `f₀, g₀ : X`, then
`⨆ k, (‖S g k / F f k‖₊ : ENNReal) = ⊤` for all `f, g : X`. -/
theorem iSup_ratio_eq_top_forall_of_exists {X : Type*} {S : X → X → ℂ}
    {F : X → X → ℝ} (hF : ∀ f g : X, 0 < F f g) (hSF : IsDeltaSincov S F)
    (hunb : ∃ f₀ g₀ : X, (⨆ k : X, (‖S g₀ k / (F f₀ k : ℂ)‖₊ : ENNReal)) = ⊤)
    (f g : X) :
    (⨆ k : X, (‖S g k / (F f k : ℂ)‖₊ : ENNReal)) = ⊤ := by
  simp_rw [iSup_nnnorm_eq_top_iff_not_isBounded_range] at hunb ⊢
  exact unbounded_ratio_forall_of_exists hF hSF hunb f g

/-- Under the hypotheses of `unbounded_ratio_forall_of_exists`, for every `g : X` there exists
`k : X` such that `S g k ≠ 0`. -/
theorem exists_ne_zero_of_unbounded {X : Type*} {S : X → X → ℂ} {F : X → X → ℝ}
    (hF : ∀ f g : X, 0 < F f g) (hSF : IsDeltaSincov S F)
    (hunb : ∃ f₀ g₀ : X, ¬ Bornology.IsBounded (Set.range fun k ↦ S g₀ k / (F f₀ k : ℂ)))
    (g : X) :
    ∃ k : X, S g k ≠ 0 := by
  by_contra! hzero
  apply unbounded_ratio_forall_of_exists hF hSF hunb g g
  rw [isBounded_iff_forall_norm_le]
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  simp [hzero k]

/-- If `S : X → X → ℂ` and `F : X → X → ℝ` with `F > 0` satisfy `IsDeltaSincov S F` with some
ratio `k ↦ S g₀ k / F f₀ k` unbounded, and if `S g k = 0` for some `g : X` and all `k : X`, then
`S` vanishes identically on `X × X`. -/
theorem eq_zero_of_forall_eq_zero {X : Type*} {S : X → X → ℂ} {F : X → X → ℝ}
    (hF : ∀ f g : X, 0 < F f g) (hSF : IsDeltaSincov S F)
    (hunb : ∃ f₀ g₀ : X, ¬ Bornology.IsBounded (Set.range fun k ↦ S g₀ k / (F f₀ k : ℂ)))
    (h0 : ∃ g : X, ∀ k : X, S g k = 0) (f h : X) :
    S f h = 0 := by
  rcases h0 with ⟨g, hg⟩
  rcases exists_ne_zero_of_unbounded hF hSF hunb g with ⟨k, hk⟩
  exact absurd (hg k) hk

/-- Every complex-valued delta-Sincov mapping `S : X → X → ℂ` with strictly positive control
function `F : X → X → ℝ` for which at least one ratio `k ↦ S g₀ k / F f₀ k` is unbounded solves
the exact multiplicative Sincov equation on `X`. -/
theorem isSincov_of_isDeltaSincov_of_unbounded {X : Type*} {S : X → X → ℂ}
    {F : X → X → ℝ} (hF : ∀ f g : X, 0 < F f g) (hSF : IsDeltaSincov S F)
    (hunb : ∃ f₀ g₀ : X, ¬ Bornology.IsBounded (Set.range fun k ↦ S g₀ k / (F f₀ k : ℂ))) :
    IsSincov S := by
  let Γ : X → X → ℝ := fun x y ↦ F x y * F y x - 1
  have hΓ_nonneg : ∀ x y : X, 0 ≤ Γ x y := by
    intro x y
    have hxx : F x x ≤ F x x * F x x := hSF.control_le_mul x x x
    have hone : 1 ≤ F x x := (le_mul_iff_one_le_left (hF x x)).mp hxx
    have hxyx : F x x ≤ F x y * F y x := hSF.control_le_mul x y x
    dsimp [Γ]
    linarith
  have hΓ_bound : ∀ x y z : X, F x y * F y z - F x z ≤ Γ x y * F x z := by
    intro x y z
    have hyz : F y z ≤ F y x * F x z := hSF.control_le_mul y x z
    have hmul : F x y * F y z ≤ F x y * (F y x * F x z) :=
      mul_le_mul_of_nonneg_left hyz (hF x y).le
    dsimp [Γ]
    linarith
  intro f g h
  by_contra hne
  have hδ_pos : 0 < ‖S f h - S f g * S g h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let C : ℝ := Γ f g + Γ f h + ‖S f g‖ * Γ g h * F g f
  apply unbounded_ratio_forall_of_exists hF hSF hunb f h
  rw [isBounded_iff_forall_norm_le]
  refine ⟨C / ‖S f h - S f g * S g h‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 : ‖S f k - S f h * S h k‖ ≤ Γ f h * F f k :=
    (hSF.norm_sub_le f h k).trans (hΓ_bound f h k)
  have h2 : ‖S f k - S f g * S g k‖ ≤ Γ f g * F f k :=
    (hSF.norm_sub_le f g k).trans (hΓ_bound f g k)
  have hdiff : ‖S f h * S h k - S f g * S g k‖ ≤ (Γ f g + Γ f h) * F f k := by
    calc
      ‖S f h * S h k - S f g * S g k‖
          = ‖(S f k - S f g * S g k) - (S f k - S f h * S h k)‖ := by ring_nf
      _ ≤ ‖S f k - S f g * S g k‖ + ‖S f k - S f h * S h k‖ := norm_sub_le _ _
      _ ≤ Γ f g * F f k + Γ f h * F f k := add_le_add h2 h1
      _ = (Γ f g + Γ f h) * F f k := by ring
  have h3 : ‖S g k - S g h * S h k‖ ≤ Γ g h * F g k :=
    (hSF.norm_sub_le g h k).trans (hΓ_bound g h k)
  have hF_gf : F g k ≤ F g f * F f k := hSF.control_le_mul g f k
  have hprod : ‖S f h - S f g * S g h‖ * ‖S h k‖ ≤ C * F f k := by
    calc
      ‖S f h - S f g * S g h‖ * ‖S h k‖
          = ‖(S f h - S f g * S g h) * S h k‖ := (norm_mul _ _).symm
      _ = ‖(S f h * S h k - S f g * S g k) + S f g * (S g k - S g h * S h k)‖ := by ring_nf
      _ ≤ ‖S f h * S h k - S f g * S g k‖ + ‖S f g * (S g k - S g h * S h k)‖ := norm_add_le _ _
      _ = ‖S f h * S h k - S f g * S g k‖ + ‖S f g‖ * ‖S g k - S g h * S h k‖ := by rw [norm_mul]
      _ ≤ (Γ f g + Γ f h) * F f k + ‖S f g‖ * (Γ g h * F g k) :=
        add_le_add hdiff (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      _ ≤ (Γ f g + Γ f h) * F f k + ‖S f g‖ * (Γ g h * (F g f * F f k)) := by
        gcongr
        exact hΓ_nonneg g h
      _ = C * F f k := by dsimp [C]; ring
  rw [norm_div_ofReal_pos _ (hF f k), div_le_div_iff₀ (hF f k) hδ_pos]
  linarith

/-- Extended-supremum formulation of `isSincov_of_isDeltaSincov_of_unbounded`: if
`⨆ k, (‖S g₀ k / F f₀ k‖₊ : ENNReal) = ⊤` for some `f₀, g₀ : X`, then `S` solves the exact
multiplicative Sincov equation. -/
theorem isSincov_of_isDeltaSincov_of_iSup_eq_top {X : Type*} {S : X → X → ℂ}
    {F : X → X → ℝ} (hF : ∀ f g : X, 0 < F f g) (hSF : IsDeltaSincov S F)
    (hunb : ∃ f₀ g₀ : X, (⨆ k : X, (‖S g₀ k / (F f₀ k : ℂ)‖₊ : ENNReal)) = ⊤) :
    IsSincov S := by
  simp_rw [iSup_nnnorm_eq_top_iff_not_isBounded_range] at hunb
  exact isSincov_of_isDeltaSincov_of_unbounded hF hSF hunb

/-- Non-degenerate infinite-domain witness on `X = ℝ`: the non-constant complex mapping
`S f g = Complex.exp (f - g)` and positive constant control `F _ _ = 2` jointly satisfy all
hypotheses of `isSincov_of_isDeltaSincov_of_unbounded`. -/
theorem exp_sub_isDeltaSincov_unbounded_witness :
    let S : ℝ → ℝ → ℂ := fun f g ↦ Complex.exp ((f - g : ℝ) : ℂ)
    let F : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    (∀ f g : ℝ, 0 < F f g) ∧
      IsDeltaSincov S F ∧
      (∃ f₀ g₀ : ℝ, ¬ Bornology.IsBounded (Set.range fun k : ℝ ↦ S g₀ k / (F f₀ k : ℂ))) ∧
      (∃ f g : ℝ, S f g ≠ S 0 0) ∧
      IsSincov S := by
  intro S F
  have hF : ∀ f g : ℝ, 0 < F f g := fun _ _ ↦ by norm_num [F]
  have hSF : IsDeltaSincov S F := by
    intro f g h
    have hmul : S f h = S f g * S g h := by
      dsimp [S]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hmul, sub_self, norm_zero]
    norm_num [F]
  have hunb : ∃ f₀ g₀ : ℝ,
      ¬ Bornology.IsBounded (Set.range fun k : ℝ ↦ S g₀ k / (F f₀ k : ℂ)) := by
    refine ⟨0, 0, ?_⟩
    rw [isBounded_iff_forall_norm_le]
    rintro ⟨C, hC⟩
    let k : ℝ := -(2 * max C 0 + 2)
    have hk : ‖S 0 k / (F 0 k : ℂ)‖ ≤ C := hC _ ⟨k, rfl⟩
    have hnorm : ‖S 0 k / (F 0 k : ℂ)‖ = Real.exp (-k) / 2 := by
      rw [norm_div_ofReal_pos _ (hF 0 k)]
      dsimp [S, F]
      rw [zero_sub, Complex.norm_exp_ofReal]
    rw [hnorm] at hk
    have hexp : -k + 1 ≤ Real.exp (-k) := Real.add_one_le_exp (-k)
    have hmax : C ≤ max C 0 := le_max_left C 0
    dsimp [k] at hexp
    linarith
  have hnonconst : ∃ f g : ℝ, S f g ≠ S 0 0 := by
    refine ⟨1, 0, fun heq ↦ ?_⟩
    have hnorm := congrArg norm heq
    dsimp [S] at hnorm
    rw [sub_zero, sub_self, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal, Real.exp_zero]
      at hnorm
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
    linarith
  exact ⟨hF, hSF, hunb, hnonconst, isSincov_of_isDeltaSincov_of_unbounded hF hSF hunb⟩

end Papers.arxiv_2303_03783
