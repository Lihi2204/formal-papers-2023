module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Han, Sanjeev Saxena, "Storage in
   Computational Geometry", arXiv:2302.11821, https://arxiv.org/abs/2302.11821. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11821.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Theorem 1 Refutation: Real RAM Packing Impossibility (`arXiv:2302.11821`)

This module proves a refutation of Theorem 1 (`main.tex:409-412`) of Yijie Han and
Sanjeev Saxena, *Storage in Computational Geometry* (`arXiv:2302.11821`), which claims that
`n` real numbers can be packed into a constant number of real numbers with `O(log n)` access
time per original real number.

We prove a strictly stronger impossibility result in both the upstream algebraic Real RAM
`Cslib.GenericRAM.Algebraic.real` and the extended geometric-analytic-plus-floor Real RAM
`realGeomFloorModel` (which allows exact real arithmetic, unit-cost integer floor `⌊·⌋`,
unbounded `ℕ` words with arbitrary arithmetic and bitwise operations, comparisons, `sqrt`,
`abs`, trigonometric/inverse-trigonometric functions, `exp`, and `log`, with arbitrary finite
running time and even distinct decoding programs per coordinate `i : Fin n`):

For any `c < n`, the set of `n`-tuples `x : Fin n → ℝ` decodable from a memory containing at
most `c` distinct real numbers (plus arbitrary `ℕ` words in all remaining cells) has
`n`-dimensional Lebesgue measure zero (`MeasureTheory.volume = 0`), and therefore cannot cover
`Fin n → ℝ` or even the unit open hypercube `(0, 1)^n`.

## Main results

* `SymExpr`: countable syntax of elementary real expressions on `c` stored real inputs,
  together with `SymExpr.differentiableAt_eval` on their regular domains.
* `volume_image_eq_zero_of_differentiable_lt`: any map `f : (Fin c → ℝ) → (Fin n → ℝ)` with
  `c < n` differentiable at every point of `s` has `volume (f '' s) = 0`.
* `volume_decodable_eq_zero_realGeomFloor`: decodable `n`-tuples in `realGeomFloorModel` from
  `c < n` stored reals form a Lebesgue null set.
* `theorem1_refuted_realGeomFloor` and `theorem1_refuted_algebraicRealRAM`: refutations of
  Theorem 1 (`main.tex:409-412`) in `realGeomFloorModel` and `Cslib.GenericRAM.Algebraic.real`.
* `realRAM_identity_packing_nonvacuous`: standing-hypothesis non-vacuity witness showing that
  when `c = n`, a concrete `Cslib.GenericRAM.Algebraic.real` program stores and decodes every
  `x : Fin n → ℝ` in 2 instructions.
-/

public section

namespace Papers.arxiv_2302_11821

open Cslib.GenericRAM MeasureTheory

/-! ### Countable symbolic elementary expressions and differentiability -/

/-- Finite symbolic elementary expressions over `c` stored real variables, closed under all
real operations of `realGeomFloorModel` plus exact singular-point constants. -/
inductive SymExpr (c : ℕ) : Type where
  /-- One of the `c` stored real inputs. -/
  | var (i : Fin c)
  /-- Rational literal. -/
  | constRat (q : ℚ)
  /-- Integer literal (including outputs of `floorReal` and `toReal`). -/
  | constInt (m : ℤ)
  /-- Constant `π` (singular value of `arccos (-1)`). -/
  | constPi
  /-- Constant `π / 2` (singular value of `arcsin 1`). -/
  | constHalfPi
  /-- Addition. -/
  | add (e₁ e₂ : SymExpr c)
  /-- Subtraction. -/
  | sub (e₁ e₂ : SymExpr c)
  /-- Multiplication. -/
  | mul (e₁ e₂ : SymExpr c)
  /-- Division. -/
  | div (e₁ e₂ : SymExpr c)
  /-- Negation. -/
  | neg (e : SymExpr c)
  /-- Square root. -/
  | sqrt (e : SymExpr c)
  /-- Absolute value. -/
  | abs (e : SymExpr c)
  /-- Sine. -/
  | sin (e : SymExpr c)
  /-- Cosine. -/
  | cos (e : SymExpr c)
  /-- Tangent. -/
  | tan (e : SymExpr c)
  /-- Arcsine. -/
  | arcsin (e : SymExpr c)
  /-- Arccosine. -/
  | arccos (e : SymExpr c)
  /-- Arctangent. -/
  | arctan (e : SymExpr c)
  /-- Exponential. -/
  | exp (e : SymExpr c)
  /-- Natural logarithm. -/
  | log (e : SymExpr c)

/-- Evaluate a symbolic expression at `z : Fin c → ℝ`. -/
noncomputable def SymExpr.eval {c : ℕ} : SymExpr c → (Fin c → ℝ) → ℝ
  | .var i, z => z i
  | .constRat q, _ => (q : ℝ)
  | .constInt m, _ => (m : ℝ)
  | .constPi, _ => Real.pi
  | .constHalfPi, _ => Real.pi / 2
  | .add e₁ e₂, z => e₁.eval z + e₂.eval z
  | .sub e₁ e₂, z => e₁.eval z - e₂.eval z
  | .mul e₁ e₂, z => e₁.eval z * e₂.eval z
  | .div e₁ e₂, z => e₁.eval z / e₂.eval z
  | .neg e, z => -(e.eval z)
  | .sqrt e, z => Real.sqrt (e.eval z)
  | .abs e, z => |e.eval z|
  | .sin e, z => Real.sin (e.eval z)
  | .cos e, z => Real.cos (e.eval z)
  | .tan e, z => Real.tan (e.eval z)
  | .arcsin e, z => Real.arcsin (e.eval z)
  | .arccos e, z => Real.arccos (e.eval z)
  | .arctan e, z => Real.arctan (e.eval z)
  | .exp e, z => Real.exp (e.eval z)
  | .log e, z => Real.log (e.eval z)

/-- The regular differentiability domain of a symbolic expression `e : SymExpr c`. -/
def SymExpr.regDomain {c : ℕ} : SymExpr c → Set (Fin c → ℝ)
  | .var _ => Set.univ
  | .constRat _ => Set.univ
  | .constInt _ => Set.univ
  | .constPi => Set.univ
  | .constHalfPi => Set.univ
  | .add e₁ e₂ => e₁.regDomain ∩ e₂.regDomain
  | .sub e₁ e₂ => e₁.regDomain ∩ e₂.regDomain
  | .mul e₁ e₂ => e₁.regDomain ∩ e₂.regDomain
  | .div e₁ e₂ => e₁.regDomain ∩ e₂.regDomain ∩ {z | e₂.eval z ≠ 0}
  | .neg e => e.regDomain
  | .sqrt e => e.regDomain ∩ {z | e.eval z ≠ 0}
  | .abs e => e.regDomain ∩ {z | e.eval z ≠ 0}
  | .sin e => e.regDomain
  | .cos e => e.regDomain
  | .tan e => e.regDomain ∩ {z | Real.cos (e.eval z) ≠ 0}
  | .arcsin e => e.regDomain ∩ {z | e.eval z ≠ -1 ∧ e.eval z ≠ 1}
  | .arccos e => e.regDomain ∩ {z | e.eval z ≠ -1 ∧ e.eval z ≠ 1}
  | .arctan e => e.regDomain
  | .exp e => e.regDomain
  | .log e => e.regDomain ∩ {z | e.eval z ≠ 0}

private def SymExpr.encodeNat {c : ℕ} : SymExpr c → ℕ
  | .var i => Nat.pair 0 i.1
  | .constRat q => Nat.pair 1 (Encodable.encode q)
  | .constInt m => Nat.pair 2 (Encodable.encode m)
  | .constPi => Nat.pair 3 0
  | .constHalfPi => Nat.pair 4 0
  | .add e₁ e₂ => Nat.pair 5 (Nat.pair e₁.encodeNat e₂.encodeNat)
  | .sub e₁ e₂ => Nat.pair 6 (Nat.pair e₁.encodeNat e₂.encodeNat)
  | .mul e₁ e₂ => Nat.pair 7 (Nat.pair e₁.encodeNat e₂.encodeNat)
  | .div e₁ e₂ => Nat.pair 8 (Nat.pair e₁.encodeNat e₂.encodeNat)
  | .neg e => Nat.pair 9 e.encodeNat
  | .sqrt e => Nat.pair 10 e.encodeNat
  | .abs e => Nat.pair 11 e.encodeNat
  | .sin e => Nat.pair 12 e.encodeNat
  | .cos e => Nat.pair 13 e.encodeNat
  | .tan e => Nat.pair 14 e.encodeNat
  | .arcsin e => Nat.pair 15 e.encodeNat
  | .arccos e => Nat.pair 16 e.encodeNat
  | .arctan e => Nat.pair 17 e.encodeNat
  | .exp e => Nat.pair 18 e.encodeNat
  | .log e => Nat.pair 19 e.encodeNat

private theorem SymExpr.encodeNat_injective {c : ℕ} :
    Function.Injective (SymExpr.encodeNat (c := c)) := by
  intro e₁
  induction e₁ with
  | var i =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.var (Fin.ext h.2)
  | constRat q =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.constRat (Encodable.encode_injective h.2)
  | constInt m =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.constInt (Encodable.encode_injective h.2)
  | constPi =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    rfl
  | constHalfPi =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    rfl
  | add a b iha ihb =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg₂ SymExpr.add (iha h.2.1) (ihb h.2.2)
  | sub a b iha ihb =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg₂ SymExpr.sub (iha h.2.1) (ihb h.2.2)
  | mul a b iha ihb =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg₂ SymExpr.mul (iha h.2.1) (ihb h.2.2)
  | div a b iha ihb =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg₂ SymExpr.div (iha h.2.1) (ihb h.2.2)
  | neg a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.neg (iha h.2)
  | sqrt a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.sqrt (iha h.2)
  | abs a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.abs (iha h.2)
  | sin a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.sin (iha h.2)
  | cos a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.cos (iha h.2)
  | tan a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.tan (iha h.2)
  | arcsin a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.arcsin (iha h.2)
  | arccos a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.arccos (iha h.2)
  | arctan a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.arctan (iha h.2)
  | exp a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.exp (iha h.2)
  | log a iha =>
    intro e₂ h
    cases e₂ <;> simp only [SymExpr.encodeNat, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg SymExpr.log (iha h.2)

/-- `SymExpr c` is countable. -/
instance instCountableSymExpr (c : ℕ) : Countable (SymExpr c) :=
  Function.Injective.countable SymExpr.encodeNat_injective

private theorem differentiableAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (abs : ℝ → ℝ) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : (abs : ℝ → ℝ) =ᶠ[nhds x] fun y ↦ -y :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ abs_of_neg hy
    exact hev.differentiableAt_iff.mpr differentiableAt_id.neg
  · have hev : (abs : ℝ → ℝ) =ᶠ[nhds x] fun y ↦ y :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ abs_of_pos hy
    exact hev.differentiableAt_iff.mpr differentiableAt_id

/-- Every `SymExpr c` is Fréchet differentiable at every point `z` of its regular domain. -/
theorem SymExpr.differentiableAt_eval {c : ℕ} (e : SymExpr c) {z : Fin c → ℝ}
    (hz : z ∈ e.regDomain) : DifferentiableAt ℝ e.eval z := by
  induction e with
  | var i =>
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i).differentiableAt
  | constRat q => exact differentiableAt_const (q : ℝ)
  | constInt m => exact differentiableAt_const (m : ℝ)
  | constPi => exact differentiableAt_const Real.pi
  | constHalfPi => exact differentiableAt_const (Real.pi / 2)
  | add e₁ e₂ ih₁ ih₂ => exact (ih₁ hz.1).add (ih₂ hz.2)
  | sub e₁ e₂ ih₁ ih₂ => exact (ih₁ hz.1).sub (ih₂ hz.2)
  | mul e₁ e₂ ih₁ ih₂ => exact (ih₁ hz.1).mul (ih₂ hz.2)
  | div e₁ e₂ ih₁ ih₂ =>
    have hfun : (SymExpr.div e₁ e₂).eval = fun z ↦ e₁.eval z * (e₂.eval z)⁻¹ := by
      funext z; exact div_eq_mul_inv (e₁.eval z) (e₂.eval z)
    rw [hfun]
    exact (ih₁ hz.1.1).mul ((differentiableAt_inv hz.2).comp z (ih₂ hz.1.2))
  | neg e ih => exact (ih hz).neg
  | sqrt e ih => exact (Real.hasDerivAt_sqrt hz.2).differentiableAt.comp z (ih hz.1)
  | abs e ih => exact (differentiableAt_abs_of_ne_zero hz.2).comp z (ih hz.1)
  | sin e ih => exact (Real.hasDerivAt_sin (e.eval z)).differentiableAt.comp z (ih hz)
  | cos e ih => exact (Real.hasDerivAt_cos (e.eval z)).differentiableAt.comp z (ih hz)
  | tan e ih => exact (Real.hasDerivAt_tan hz.2).differentiableAt.comp z (ih hz.1)
  | arcsin e ih =>
    exact (Real.hasDerivAt_arcsin hz.2.1 hz.2.2).differentiableAt.comp z (ih hz.1)
  | arccos e ih =>
    exact (Real.hasDerivAt_arccos hz.2.1 hz.2.2).differentiableAt.comp z (ih hz.1)
  | arctan e ih => exact (Real.hasDerivAt_arctan (e.eval z)).differentiableAt.comp z (ih hz)
  | exp e ih => exact (Real.hasDerivAt_exp (e.eval z)).differentiableAt.comp z (ih hz)
  | log e ih => exact (Real.hasDerivAt_log hz.2).differentiableAt.comp z (ih hz.1)

/-! ### Measure-zero image of differentiable maps from `ℝ^c` to `ℝ^n` (`c < n`) -/

/-- Any map `f : (Fin c → ℝ) → (Fin n → ℝ)` with `c < n` that is Fréchet differentiable at every
point of `s` has `n`-dimensional Lebesgue measure zero image `volume (f '' s) = 0`. -/
theorem volume_image_eq_zero_of_differentiable_lt {c n : ℕ} (hcn : c < n)
    (f : (Fin c → ℝ) → (Fin n → ℝ)) (s : Set (Fin c → ℝ))
    (hf : ∀ z ∈ s, DifferentiableAt ℝ f z) :
    volume (f '' s) = 0 := by
  let proj : (Fin n → ℝ) →L[ℝ] (Fin c → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin c ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨i.1, lt_trans i.isLt hcn⟩
  let embed : (Fin c → ℝ) → (Fin n → ℝ) :=
    fun z j ↦ if hj : j.1 < c then z ⟨j.1, hj⟩ else 0
  have hproj_embed : ∀ z : Fin c → ℝ, proj (embed z) = z := by
    intro z
    funext i
    simp [proj, embed, i.isLt]
  have himage : f '' s = (f ∘ proj) '' (proj ⁻¹' s) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨embed z, ?_, ?_⟩
      · simpa [Set.mem_preimage, hproj_embed] using hz
      · simp [hproj_embed]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨proj x, hx, rfl⟩
  rw [himage]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (μ := volume) (f := f ∘ proj) (s := proj ⁻¹' s)
    (f' := fun x ↦ (fderiv ℝ f (proj x)).comp proj) ?_ ?_
  · intro x hx
    exact ((hf (proj x) hx).hasFDerivAt.comp x proj.hasFDerivAt).hasFDerivWithinAt
  · intro x _
    by_contra hdet
    let e := ((fderiv ℝ f (proj x)).comp proj).toContinuousLinearEquivOfDetNeZero hdet
    let v : Fin n → ℝ := Pi.single ⟨c, hcn⟩ (1 : ℝ)
    have hproj_v : proj v = 0 := by
      funext i
      have hne : (⟨i.1, lt_trans i.isLt hcn⟩ : Fin n) ≠ ⟨c, hcn⟩ := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      simp [proj, v, Pi.single_eq_of_ne hne]
    have hev : e v = e 0 := by
      rw [ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply,
        ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply,
        ContinuousLinearMap.comp_apply, hproj_v, map_zero, map_zero]
    have hv0 : v = 0 := e.injective hev
    have h1 : v ⟨c, hcn⟩ = 0 := congrFun hv0 ⟨c, hcn⟩
    simp [v] at h1

/-! ### Reachability invariant for `realGeomFloorModel` and `Cslib.GenericRAM.Algebraic.real` -/

/-- Value predicate: every real value equals `e.eval z` for some `e : SymExpr c` with
`z ∈ e.regDomain`. Natural-word values are unrestricted. -/
def ValInSymExpr {c : ℕ} (z : Fin c → ℝ) : ℕ ⊕ ℝ → Prop
  | .inl _ => True
  | .inr v => ∃ e : SymExpr c, z ∈ e.regDomain ∧ e.eval z = v

private theorem evalAlgFloorOp_preserves_symExpr {c : ℕ} {z : Fin c → ℝ}
    (op : AlgFloorOp) (xs : Fin op.arity → ℕ ⊕ ℝ) (v : ℕ ⊕ ℝ)
    (hxs : ∀ i, ValInSymExpr z (xs i)) (heval : evalAlgFloorOp op xs = some v) :
    ValInSymExpr z v := by
  cases op with
  | wordAdd =>
    rw [evalAlgFloorOp_wordAdd] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | wordSub =>
    rw [evalAlgFloorOp_wordSub] at heval
    split at heval
    · split_ifs at heval; cases heval; trivial
    · cases heval
  | wordMul =>
    rw [evalAlgFloorOp_wordMul] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | wordDiv =>
    rw [evalAlgFloorOp_wordDiv] at heval
    split at heval
    · split_ifs at heval; cases heval; trivial
    · cases heval
  | wordMod =>
    rw [evalAlgFloorOp_wordMod] at heval
    split at heval
    · split_ifs at heval; cases heval; trivial
    · cases heval
  | wordAnd =>
    rw [evalAlgFloorOp_wordAnd] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | wordOr =>
    rw [evalAlgFloorOp_wordOr] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | wordXor =>
    rw [evalAlgFloorOp_wordXor] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | wordShl =>
    rw [evalAlgFloorOp_wordShl] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | wordShr =>
    rw [evalAlgFloorOp_wordShr] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | add =>
    rw [evalAlgFloorOp_add] at heval
    split at heval
    · rename_i a b ha hb
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.add e₁ e₂, ⟨hd₁, hd₂⟩, by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | sub =>
    rw [evalAlgFloorOp_sub] at heval
    split at heval
    · rename_i a b ha hb
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.sub e₁ e₂, ⟨hd₁, hd₂⟩, by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | mul =>
    rw [evalAlgFloorOp_mul] at heval
    split at heval
    · rename_i a b ha hb
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.mul e₁ e₂, ⟨hd₁, hd₂⟩, by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | div =>
    rw [evalAlgFloorOp_div] at heval
    split at heval
    · rename_i a b ha hb
      split_ifs at heval with hb0
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.div e₁ e₂, ⟨⟨hd₁, hd₂⟩, by change e₂.eval z ≠ 0; rwa [he₂]⟩,
        by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | neg =>
    rw [evalAlgFloorOp_neg] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      exact ⟨.neg e, hd, by simp [SymExpr.eval, he]⟩
    · cases heval
  | toReal =>
    rw [evalAlgFloorOp_toReal] at heval
    split at heval
    · rename_i a _
      cases heval
      exact ⟨.constInt (a : ℤ), trivial, by simp [SymExpr.eval]⟩
    · cases heval
  | floorReal =>
    rw [evalAlgFloorOp_floorReal] at heval
    split at heval
    · rename_i a _
      cases heval
      exact ⟨.constInt (Int.floor a), trivial, by simp [SymExpr.eval]⟩
    · cases heval
  | natFloor =>
    rw [evalAlgFloorOp_natFloor] at heval
    split at heval
    · cases heval; trivial
    · cases heval

private theorem evalGeomFloorOp_preserves_symExpr {c : ℕ} {z : Fin c → ℝ}
    (op : GeomFloorOp) (xs : Fin op.arity → ℕ ⊕ ℝ) (v : ℕ ⊕ ℝ)
    (hxs : ∀ i, ValInSymExpr z (xs i)) (heval : evalGeomFloorOp op xs = some v) :
    ValInSymExpr z v := by
  cases op with
  | base bop =>
    rw [evalGeomFloorOp_base] at heval
    exact evalAlgFloorOp_preserves_symExpr bop xs v hxs heval
  | sqrt =>
    rw [evalGeomFloorOp_sqrt] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      by_cases ha0 : a = 0
      · exact ⟨.constInt 0, trivial, by simp [SymExpr.eval, ha0]⟩
      · exact ⟨.sqrt e, ⟨hd, by change e.eval z ≠ 0; rwa [he]⟩, by simp [SymExpr.eval, he]⟩
    · cases heval
  | abs =>
    rw [evalGeomFloorOp_abs] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      by_cases ha0 : a = 0
      · exact ⟨.constInt 0, trivial, by simp [SymExpr.eval, ha0]⟩
      · exact ⟨.abs e, ⟨hd, by change e.eval z ≠ 0; rwa [he]⟩, by simp [SymExpr.eval, he]⟩
    · cases heval
  | sin =>
    rw [evalGeomFloorOp_sin] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      exact ⟨.sin e, hd, by simp [SymExpr.eval, he]⟩
    · cases heval
  | cos =>
    rw [evalGeomFloorOp_cos] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      exact ⟨.cos e, hd, by simp [SymExpr.eval, he]⟩
    · cases heval
  | tan =>
    rw [evalGeomFloorOp_tan] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      by_cases hcos : Real.cos a = 0
      · exact ⟨.constInt 0, trivial, by simp [SymExpr.eval, Real.tan_eq_sin_div_cos, hcos]⟩
      · exact ⟨.tan e, ⟨hd, by change Real.cos (e.eval z) ≠ 0; rwa [he]⟩,
          by simp [SymExpr.eval, he]⟩
    · cases heval
  | arcsin =>
    rw [evalGeomFloorOp_arcsin] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      by_cases hm1 : a = -1
      · exact ⟨.neg .constHalfPi, trivial, by simp [SymExpr.eval, hm1]⟩
      · by_cases hp1 : a = 1
        · exact ⟨.constHalfPi, trivial, by simp [SymExpr.eval, hp1, Real.arcsin_one]⟩
        · exact ⟨.arcsin e, ⟨hd, ⟨by rwa [he], by rwa [he]⟩⟩, by simp [SymExpr.eval, he]⟩
    · cases heval
  | arccos =>
    rw [evalGeomFloorOp_arccos] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      by_cases hm1 : a = -1
      · exact ⟨.constPi, trivial, by simp [SymExpr.eval, hm1, Real.arccos_neg_one]⟩
      · by_cases hp1 : a = 1
        · exact ⟨.constInt 0, trivial, by simp [SymExpr.eval, hp1, Real.arccos_one]⟩
        · exact ⟨.arccos e, ⟨hd, ⟨by rwa [he], by rwa [he]⟩⟩, by simp [SymExpr.eval, he]⟩
    · cases heval
  | arctan =>
    rw [evalGeomFloorOp_arctan] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      exact ⟨.arctan e, hd, by simp [SymExpr.eval, he]⟩
    · cases heval
  | exp =>
    rw [evalGeomFloorOp_exp] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      exact ⟨.exp e, hd, by simp [SymExpr.eval, he]⟩
    · cases heval
  | log =>
    rw [evalGeomFloorOp_log] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      by_cases ha0 : a = 0
      · exact ⟨.constInt 0, trivial, by simp [SymExpr.eval, ha0]⟩
      · exact ⟨.log e, ⟨hd, by change e.eval z ≠ 0; rwa [he]⟩, by simp [SymExpr.eval, he]⟩
    · cases heval

private theorem algebraic_constant_preserves_symExpr {c : ℕ} {z : Fin c → ℝ}
    (k : Cslib.GenericRAM.Algebraic.Const) (v : ℕ ⊕ ℝ)
    (h : Cslib.GenericRAM.Algebraic.constant (K := ℝ) k = some v) :
    ValInSymExpr z v := by
  cases k with
  | word n =>
    simp only [Cslib.GenericRAM.Algebraic.constant, Option.some.injEq] at h
    subst h
    trivial
  | rational q =>
    simp only [Cslib.GenericRAM.Algebraic.constant] at h
    split_ifs at h with hden
    cases h
    refine ⟨.constRat q, trivial, ?_⟩
    simp [SymExpr.eval, Rat.cast_def]

private theorem op_eval_realGeomFloor_preserves {c r : ℕ} {z : Fin c → ℝ}
    (o : Op realGeomFloorModel r) (x x' : Data realGeomFloorModel r)
    (hregs : ∀ i, ValInSymExpr z (x.regs i)) (hmem : ∀ a, ValInSymExpr z (x.mem a))
    (h : o.eval () x = some x') :
    (∀ i, ValInSymExpr z (x'.regs i)) ∧ (∀ a, ValInSymExpr z (x'.mem a)) := by
  cases o with
  | const d k =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hput⟩ := h
    simp only [Data.put, ↓reduceIte, Option.some.injEq] at hput
    subst hput
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi; simpa using algebraic_constant_preserves_symExpr k v hv
    · simpa [Function.update_of_ne hi] using hregs i
  | copy d s =>
    simp only [Op.eval, Data.move, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi; simpa using hregs s
    · simpa [Function.update_of_ne hi] using hregs i
  | alu f d args =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hput⟩ := h
    simp only [Data.put, ↓reduceIte, Option.some.injEq] at hput
    subst hput
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi
      simpa using evalGeomFloorOp_preserves_symExpr f (x.regs ∘ args) v (fun k ↦ hregs (args k)) hv
    · simpa [Function.update_of_ne hi] using hregs i
  | load d a =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, hmove⟩ := h
    simp only [Data.move, ↓reduceIte, Option.some.injEq] at hmove
    subst hmove
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi; simpa using hmem p
    · simpa [Function.update_of_ne hi] using hregs i
  | store a s =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, hwr⟩ := h
    simp only [↓reduceIte, Option.some.injEq] at hwr
    subst hwr
    refine ⟨hregs, fun q ↦ ?_⟩
    dsimp [Data.write]
    by_cases hq : q = p
    · subst hq; simpa using hregs s
    · simpa [Function.update_of_ne hq] using hmem q

/-- Any halting output of a `realGeomFloorModel` program starting from a state whose real values
all lie in `Set.range z` is realized by some `e : SymExpr c` with `z ∈ e.regDomain`. -/
theorem executes_realGeomFloor_valInSymExpr {c r : ℕ} {z : Fin c → ℝ}
    {p : Program realGeomFloorModel r} {s : State realGeomFloorModel r}
    {v : ℕ ⊕ ℝ} {steps : ℕ}
    (hregs : ∀ i, ValInSymExpr z (s.data.regs i))
    (hmem : ∀ a, ValInSymExpr z (s.data.mem a))
    (hexec : Executes () p s v steps) :
    ValInSymExpr z v := by
  obtain ⟨t, m, hruns, hhalt, _⟩ := hexec
  have hpres : ∀ s₁ s₂ m', Runs () p s₁ s₂ m' →
      (∀ i, ValInSymExpr z (s₁.data.regs i)) →
      (∀ a, ValInSymExpr z (s₁.data.mem a)) →
      (∀ i, ValInSymExpr z (s₂.data.regs i)) ∧ (∀ a, ValInSymExpr z (s₂.data.mem a)) := by
    intro s₁ s₂ m' hr
    induction hr using Relation.RelatesInSteps.head_induction_on with
    | hrefl => intro hr1 hm1; exact ⟨hr1, hm1⟩
    | hhead hstep _ ih =>
      intro hr1 hm1
      dsimp [Next, step] at hstep
      split at hstep
      · cases hstep
      · rename_i o _
        split at hstep
        · rename_i x' hopt
          simp only [Outcome.continue, ↓reduceIte, Outcome.next.injEq] at hstep
          subst hstep
          obtain ⟨hr2, hm2⟩ := op_eval_realGeomFloor_preserves o _ x' hr1 hm1 hopt
          exact ih hr2 hm2
        · cases hstep
      · simp only [Outcome.continue, ↓reduceIte, Outcome.next.injEq] at hstep
        subst hstep
        exact ih hr1 hm1
      · rename_i cond target _
        split at hstep
        · simp only [Outcome.continue, ↓reduceIte, Outcome.next.injEq] at hstep
          subst hstep
          exact ih hr1 hm1
        · cases hstep
      · cases hstep
  obtain ⟨ht_regs, _⟩ := hpres s t m hruns hregs hmem
  dsimp [step] at hhalt
  split at hhalt
  · cases hhalt
  · split at hhalt <;> simp [Outcome.continue] at hhalt
  · simp [Outcome.continue] at hhalt
  · split at hhalt <;> simp [Outcome.continue] at hhalt
  · rename_i i _
    simp only [Outcome.halt.injEq] at hhalt
    rw [← hhalt]
    exact ht_regs i

private theorem evalAlgebraicOp_preserves_symExpr {c : ℕ} {z : Fin c → ℝ}
    (op : Cslib.GenericRAM.Algebraic.Operation) (xs : Fin op.arity → ℕ ⊕ ℝ) (v : ℕ ⊕ ℝ)
    (hxs : ∀ i, ValInSymExpr z (xs i))
    (heval : Cslib.GenericRAM.Algebraic.evalOp (K := ℝ) op xs = some v) :
    ValInSymExpr z v := by
  cases op with
  | wordAdd | wordMul =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · cases heval; trivial
    · cases heval
  | wordSub | wordDiv | wordMod =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · split_ifs at heval; cases heval; trivial
    · cases heval
  | add =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · rename_i a b ha hb
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.add e₁ e₂, ⟨hd₁, hd₂⟩, by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | sub =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · rename_i a b ha hb
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.sub e₁ e₂, ⟨hd₁, hd₂⟩, by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | mul =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · rename_i a b ha hb
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.mul e₁ e₂, ⟨hd₁, hd₂⟩, by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | div =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · rename_i a b ha hb
      split_ifs at heval with hb0
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      have h1 := hxs 1; rw [hb] at h1
      obtain ⟨e₁, hd₁, he₁⟩ := h0
      obtain ⟨e₂, hd₂, he₂⟩ := h1
      exact ⟨.div e₁ e₂, ⟨⟨hd₁, hd₂⟩, by change e₂.eval z ≠ 0; rwa [he₂]⟩,
        by simp [SymExpr.eval, he₁, he₂]⟩
    · cases heval
  | neg =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · rename_i a ha
      cases heval
      have h0 := hxs 0; rw [ha] at h0
      obtain ⟨e, hd, he⟩ := h0
      exact ⟨.neg e, hd, by simp [SymExpr.eval, he]⟩
    · cases heval
  | toField =>
    dsimp [Cslib.GenericRAM.Algebraic.evalOp] at heval
    split at heval
    · rename_i a _
      cases heval
      exact ⟨.constInt (a : ℤ), trivial, by simp [SymExpr.eval]⟩
    · cases heval

private theorem op_eval_algebraicReal_preserves {c r w : ℕ} {z : Fin c → ℝ}
    (o : Op Cslib.GenericRAM.Algebraic.real r) (x x' : Data Cslib.GenericRAM.Algebraic.real r)
    (hregs : ∀ i, ValInSymExpr z (x.regs i)) (hmem : ∀ a, ValInSymExpr z (x.mem a))
    (h : o.eval w x = some x') :
    (∀ i, ValInSymExpr z (x'.regs i)) ∧ (∀ a, ValInSymExpr z (x'.mem a)) := by
  cases o with
  | const d k =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hput⟩ := h
    simp only [Data.put] at hput
    split_ifs at hput
    cases hput
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi; simpa using algebraic_constant_preserves_symExpr k v hv
    · simpa [Function.update_of_ne hi] using hregs i
  | copy d s =>
    simp only [Op.eval, Data.move] at h
    split_ifs at h
    cases h
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi; simpa using hregs s
    · simpa [Function.update_of_ne hi] using hregs i
  | alu f d args =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hput⟩ := h
    simp only [Data.put] at hput
    split_ifs at hput
    cases hput
    dsimp [Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model] at hv
    split_ifs at hv
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi
      simpa using evalAlgebraicOp_preserves_symExpr f (x.regs ∘ args) v (fun k ↦ hregs (args k)) hv
    · simpa [Function.update_of_ne hi] using hregs i
  | load d a =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, hmove⟩ := h
    simp only [Data.move] at hmove
    split_ifs at hmove
    cases hmove
    refine ⟨fun i ↦ ?_, hmem⟩
    dsimp [Data.set]
    by_cases hi : i = d
    · subst hi; simpa using hmem p
    · simpa [Function.update_of_ne hi] using hregs i
  | store a s =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, hwr⟩ := h
    split_ifs at hwr
    cases hwr
    refine ⟨hregs, fun q ↦ ?_⟩
    dsimp [Data.write]
    by_cases hq : q = p
    · subst hq; simpa using hregs s
    · simpa [Function.update_of_ne hq] using hmem q

/-- Any halting output of `Cslib.GenericRAM.Algebraic.real` starting from a state whose real
values lie in `Set.range z` is realized by some `e : SymExpr c` with `z ∈ e.regDomain`. -/
theorem executes_algebraicReal_valInSymExpr {c r w : ℕ} {z : Fin c → ℝ}
    {p : Program Cslib.GenericRAM.Algebraic.real r}
    {s : State Cslib.GenericRAM.Algebraic.real r}
    {v : ℕ ⊕ ℝ} {steps : ℕ}
    (hregs : ∀ i, ValInSymExpr z (s.data.regs i))
    (hmem : ∀ a, ValInSymExpr z (s.data.mem a))
    (hexec : Executes w p s v steps) :
    ValInSymExpr z v := by
  obtain ⟨t, m, hruns, hhalt, _⟩ := hexec
  have hpres : ∀ s₁ s₂ m', Runs w p s₁ s₂ m' →
      (∀ i, ValInSymExpr z (s₁.data.regs i)) →
      (∀ a, ValInSymExpr z (s₁.data.mem a)) →
      (∀ i, ValInSymExpr z (s₂.data.regs i)) ∧ (∀ a, ValInSymExpr z (s₂.data.mem a)) := by
    intro s₁ s₂ m' hr
    induction hr using Relation.RelatesInSteps.head_induction_on with
    | hrefl => intro hr1 hm1; exact ⟨hr1, hm1⟩
    | hhead hstep _ ih =>
      intro hr1 hm1
      dsimp [Next, step] at hstep
      split_ifs at hstep
      split at hstep
      · cases hstep
      · rename_i o _
        split at hstep
        · rename_i x' hopt
          simp only [Outcome.continue] at hstep
          split_ifs at hstep
          cases hstep
          obtain ⟨hr2, hm2⟩ := op_eval_algebraicReal_preserves o _ x' hr1 hm1 hopt
          exact ih hr2 hm2
        · cases hstep
      · simp only [Outcome.continue] at hstep
        split_ifs at hstep
        cases hstep
        exact ih hr1 hm1
      · rename_i cond target _
        split at hstep
        · simp only [Outcome.continue] at hstep
          split_ifs at hstep <;> (cases hstep; exact ih hr1 hm1)
        · cases hstep
      · split_ifs at hstep
  obtain ⟨ht_regs, _⟩ := hpres s t m hruns hregs hmem
  dsimp [step] at hhalt
  split_ifs at hhalt
  split at hhalt
  · cases hhalt
  · split at hhalt
    · simp only [Outcome.continue] at hhalt
      split_ifs at hhalt
    · cases hhalt
  · simp only [Outcome.continue] at hhalt
    split_ifs at hhalt
  · split at hhalt
    · simp only [Outcome.continue] at hhalt
      split_ifs at hhalt
    · cases hhalt
  · rename_i i _
    split_ifs at hhalt
    cases hhalt
    exact ht_regs i

/-! ### Measure-zero decodable sets and refutations of Theorem 1 (`main.tex:409-412`) -/

private theorem volume_symExpr_union_eq_zero {c n : ℕ} (hcn : c < n) :
    volume (⋃ E : Fin n → SymExpr c,
      (fun z i ↦ (E i).eval z) '' (⋂ i : Fin n, (E i).regDomain)) = 0 := by
  refine measure_iUnion_null fun E ↦ ?_
  refine volume_image_eq_zero_of_differentiable_lt hcn (fun z i ↦ (E i).eval z)
    (⋂ i : Fin n, (E i).regDomain) ?_
  intro z hz
  refine differentiableAt_pi.mpr fun i ↦ ?_
  exact (E i).differentiableAt_eval (Set.mem_iInter.mp hz i)

/-- The set of `n`-tuples `x : Fin n → ℝ` decodable by a `realGeomFloorModel` decoder from at
most `c` stored real numbers (with arbitrary `ℕ` words in memory and arbitrary initial word
registers). -/
def DecodableRealGeomFloor (c n r : ℕ) (dec : Fin n → Program realGeomFloorModel r) :
    Set (Fin n → ℝ) :=
  {x | ∃ (mem : ℕ → ℕ ⊕ ℝ) (regs₀ : Fin n → Fin r → ℕ),
    HasRealStorageBound c mem ∧
    ∀ i : Fin n, ∃ steps,
      Executes () (dec i) ⟨0, ⟨fun j ↦ .inl (regs₀ i j), mem⟩⟩ (.inr (x i)) steps}

/-- The set of `n`-tuples `x : Fin n → ℝ` decodable by an upstream
`Cslib.GenericRAM.Algebraic.real` decoder from at most `c` stored real numbers (with arbitrary
word width `w`, arbitrary `ℕ` words in memory, and arbitrary initial word registers). -/
def DecodableAlgebraicReal (c n r : ℕ)
    (dec : Fin n → Program Cslib.GenericRAM.Algebraic.real r) :
    Set (Fin n → ℝ) :=
  {x | ∃ (w : ℕ) (mem : ℕ → ℕ ⊕ ℝ) (regs₀ : Fin n → Fin r → ℕ),
    HasRealStorageBound c mem ∧
    ∀ i : Fin n, ∃ steps,
      Executes w (dec i) ⟨0, ⟨fun j ↦ .inl (regs₀ i j), mem⟩⟩ (.inr (x i)) steps}

/-- **Lebesgue-null obstruction (Theorem 1, `main.tex:409-412`)**: for any `c < n` and any
`realGeomFloorModel` decoder (arbitrary finite runtime, arbitrary `ℕ` words in memory), the
decodable `n`-tuples have `n`-dimensional Lebesgue measure zero. -/
theorem volume_decodable_eq_zero_realGeomFloor {c n r : ℕ} (hcn : c < n)
    (dec : Fin n → Program realGeomFloorModel r) :
    volume (DecodableRealGeomFloor c n r dec) = 0 := by
  refine measure_mono_null ?_ (volume_symExpr_union_eq_zero hcn)
  rintro x ⟨mem, regs₀, hbound, hdec⟩
  obtain ⟨z, hz⟩ := (hasRealStorageBound_iff c mem).mp hbound
  have hmem_sym : ∀ a, ValInSymExpr z (mem a) := by
    intro a
    cases hma : mem a with
    | inl _ => trivial
    | inr v =>
      obtain ⟨j, rfl⟩ := hz a v hma
      exact ⟨.var j, trivial, rfl⟩
  have hcoords : ∀ i : Fin n, ∃ e : SymExpr c, z ∈ e.regDomain ∧ e.eval z = x i := by
    intro i
    obtain ⟨steps, hexec⟩ := hdec i
    exact executes_realGeomFloor_valInSymExpr
      (s := ⟨0, ⟨fun j ↦ .inl (regs₀ i j), mem⟩⟩) (z := z) (fun _ ↦ trivial) hmem_sym hexec
  choose E hE_dom hE_eval using hcoords
  refine Set.mem_iUnion.mpr ⟨E, z, Set.mem_iInter.mpr hE_dom, ?_⟩
  funext i
  exact hE_eval i

/-- **Refutation of Theorem 1 (`main.tex:409-412`) in `realGeomFloorModel`**: for any
`c < n` and any decoder in the geometric-analytic-plus-floor Real RAM model (regardless of
access time bound), there exists an `n`-tuple in `(0, 1)^n` that cannot be packed into `c`
real numbers (plus arbitrary `ℕ` words) and decoded back. -/
theorem theorem1_refuted_realGeomFloor {c n r : ℕ} (hcn : c < n)
    (dec : Fin n → Program realGeomFloorModel r) :
    ¬ (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ⊆
        DecodableRealGeomFloor c n r dec) := by
  intro hsub
  have hvol_cube : volume (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  have hzero : volume (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) = 0 :=
    measure_mono_null hsub (volume_decodable_eq_zero_realGeomFloor hcn dec)
  rw [hvol_cube] at hzero
  exact one_ne_zero hzero

/-- **Refutation of Theorem 1 (`main.tex:409-412`) in upstream
`Cslib.GenericRAM.Algebraic.real`**: for any `c < n` and any algebraic Real RAM decoder,
the decodable `n`-tuples have Lebesgue measure zero and cannot cover `(0, 1)^n`. -/
theorem theorem1_refuted_algebraicRealRAM {c n r : ℕ} (hcn : c < n)
    (dec : Fin n → Program Cslib.GenericRAM.Algebraic.real r) :
    ¬ (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ⊆
        DecodableAlgebraicReal c n r dec) := by
  have hnull : volume (DecodableAlgebraicReal c n r dec) = 0 := by
    refine measure_mono_null ?_ (volume_symExpr_union_eq_zero hcn)
    rintro x ⟨w, mem, regs₀, hbound, hdec⟩
    obtain ⟨z, hz⟩ := (hasRealStorageBound_iff c mem).mp hbound
    have hmem_sym : ∀ a, ValInSymExpr z (mem a) := by
      intro a
      cases hma : mem a with
      | inl _ => trivial
      | inr v =>
        obtain ⟨j, rfl⟩ := hz a v hma
        exact ⟨.var j, trivial, rfl⟩
    have hcoords : ∀ i : Fin n, ∃ e : SymExpr c, z ∈ e.regDomain ∧ e.eval z = x i := by
      intro i
      obtain ⟨steps, hexec⟩ := hdec i
      exact executes_algebraicReal_valInSymExpr
        (s := ⟨0, ⟨fun j ↦ .inl (regs₀ i j), mem⟩⟩) (z := z) (fun _ ↦ trivial) hmem_sym hexec
    choose E hE_dom hE_eval using hcoords
    refine Set.mem_iUnion.mpr ⟨E, z, Set.mem_iInter.mpr hE_dom, ?_⟩
    funext i
    exact hE_eval i
  intro hsub
  have hvol_cube : volume (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) = 1 := by
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  have hzero : volume (Set.univ.pi (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) = 0 :=
    measure_mono_null hsub hnull
  rw [hvol_cube] at hzero
  exact one_ne_zero hzero

/-! ### Standing-hypothesis non-vacuity witness (`c = n` succeeds in 2 instructions) -/

/-- Non-vacuity witness for `DecodableAlgebraicReal`: when `c = n`, a concrete 2-instruction
`Cslib.GenericRAM.Algebraic.real` program (load `mem[reg 0]`, halt) decodes every
`x : Fin n → ℝ` from a memory satisfying `HasRealStorageBound n mem` in 2 steps. -/
theorem realRAM_identity_packing_nonvacuous (n : ℕ) :
    let prog : Program Cslib.GenericRAM.Algebraic.real 1 :=
      [.op (.load 0 0), .halt 0]
    ∀ x : Fin n → ℝ, x ∈ DecodableAlgebraicReal n n 1 (fun _ ↦ prog) := by
  intro prog x
  let mem : ℕ → ℕ ⊕ ℝ := fun a ↦ if ha : a < n then .inr (x ⟨a, ha⟩) else .inl 0
  let w : ℕ := n + 2
  have hw2 : 2 < 2 ^ w := by
    have : w < 2 ^ w := Nat.lt_two_pow_self
    omega
  refine ⟨w, mem, fun i _ ↦ i.1, ?_, ?_⟩
  · rw [hasRealStorageBound_iff]
    refine ⟨x, fun a r hr ↦ ?_⟩
    dsimp [mem] at hr
    split_ifs at hr with ha
    cases hr
    exact ⟨⟨a, ha⟩, rfl⟩
  · intro i
    have hiw : i.1 < 2 ^ w := by
      have : w < 2 ^ w := Nat.lt_two_pow_self
      omega
    refine ⟨2, ?_⟩
    have hstep1 :
        Next w prog ⟨0, ⟨fun _ ↦ .inl i.1, mem⟩⟩
          ⟨1, ⟨fun _ ↦ .inr (x i), mem⟩⟩ := by
      have hget0 : prog[0]? = some (.op (.load 0 0)) := rfl
      dsimp [Next, step]
      have h0w : 0 < 2 ^ w := by omega
      have h1w : 1 < 2 ^ w := by omega
      simp only [Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
        decide_eq_true_eq, h0w, ↓reduceIte, hget0]
      dsimp [Op.eval, Cslib.GenericRAM.Algebraic.address, Data.move,
        Cslib.GenericRAM.Algebraic.admissible, Data.set]
      simp only [hiw, ↓reduceIte, Option.bind_some]
      dsimp only [mem]
      simp only [i.isLt, ↓reduceDIte, Outcome.continue, h1w, decide_true, ↓reduceIte]
      congr 3
      funext j
      fin_cases j
      simp
    have hstep2 :
        step w prog ⟨1, ⟨fun _ ↦ .inr (x i), mem⟩⟩ = .halt (.inr (x i)) := by
      have hget1 : prog[1]? = some (.halt 0) := rfl
      dsimp [step]
      have h1w : 1 < 2 ^ w := by omega
      rw [hget1]
      simp [Cslib.GenericRAM.Algebraic.real, Cslib.GenericRAM.Algebraic.model,
        Cslib.GenericRAM.Algebraic.admissible, h1w]
    exact (Executes.halt hstep2).head hstep1

end Papers.arxiv_2302_11821
