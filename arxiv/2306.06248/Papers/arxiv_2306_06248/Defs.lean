module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup

/-!
# Cones, Sup-Completions, Invertible Part, and Isomorphisms

Foundational definitions for Section 1 of Polavarapu–Troitsky (*A representation of
sup-completion*, `arXiv:2306.06248`):

1. **Cones and the invertible part $C_0$**: equivalence of Donner's 5 cone scalar axioms with
   `Module ℝ≥0 C` (`smul_zero_of_cone_axioms`), and the real vector space `InvertiblePart C` of
   additively invertible elements of a cone `C`.
2. **Donner's sup-completion axioms (`IsSupCompletion`)**: order completeness, order density of
   `InvertiblePart C`, ideal property, distributivity of addition over `x ⊓ b` for invertible `x`,
   and stability of suprema under infima with invertible elements.
3. **Order-complete Archimedean vector lattice structure on `InvertiblePart C`**: `Lattice`,
   `IsOrderedAddMonoid`, `IsOrderedModule ℝ`, `ConditionallyCompleteLattice`, and
   `IsArchimedeanLatticeGroup` instances on `InvertiblePart C`, plus the negative part
   `IsSupCompletion.negPart` and decomposition `(v ⊔ 0) + (v ⊓ 0) = v` for arbitrary `v : C`.
4. **Isomorphisms**: bundled vector-lattice isomorphisms `RieszEquiv` and ordered cone isomorphisms
   `ConeOrderIso`.
5. **Motivating example $(-\infty, +\infty]$**: `RealSupCompletion` with its sup-completion
   structure and Riesz equivalence `ℝ ≃ InvertiblePart RealSupCompletion`.

## Main declarations

- `Papers.«arxiv-2306.06248».smul_zero_of_cone_axioms`,
  `Papers.«arxiv-2306.06248».InvertiblePart`
- `Papers.«arxiv-2306.06248».IsSupCompletion`,
  `Papers.«arxiv-2306.06248».isSupCompletion_iff`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.smulPosMono`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.invertible_le_nonempty`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.supC`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.infC`,
  `Papers.«arxiv-2306.06248».InvertiblePart.instConditionallyCompleteLattice`,
  `Papers.«arxiv-2306.06248».InvertiblePart.instIsArchimedeanLatticeGroup`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.isAddUnit_inf_zero`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.sup_zero_add_inf_zero`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.negPart`
- `Papers.«arxiv-2306.06248».RieszEquiv`, `Papers.«arxiv-2306.06248».ConeOrderIso`
- `Papers.«arxiv-2306.06248».RealSupCompletion`,
  `Papers.«arxiv-2306.06248».RealSupCompletion.invertiblePartEquiv`

## Source correspondence

- Section 1 (`main.tex`, lines 160–204): cones, invertible part
  $C_0$, Donner's sup-completion axioms (i)–(viii), and the motivating example
  `RealSupCompletion` $= (-\infty, +\infty]$.
-/

@[expose] public section

namespace Papers.arxiv_2306_06248

open Set
open scoped NNReal

/-! ### Cones and the Invertible Part $C_0$ -/

section Cones

/-- From Donner's five cone scalar axioms (`λ • (a + b) = λ • a + λ • b`,
`(λ + μ) • a = λ • a + μ • a`, `λ • (μ • a) = (λ * μ) • a`, `1 • a = a`, and `0 • a = 0` for
`λ, μ : ℝ≥0`), scaling the zero element always yields zero (`λ • 0 = 0`), justifying
`Module ℝ≥0 C`. -/
theorem smul_zero_of_cone_axioms {C : Type*} [AddCommMonoid C] [SMul ℝ≥0 C]
    (h_mul : ∀ (r s : ℝ≥0) (a : C), r • (s • a) = (r * s) • a)
    (h_zero : ∀ a : C, (0 : ℝ≥0) • a = 0)
    (r : ℝ≥0) : r • (0 : C) = 0 := by
  calc
    r • (0 : C) = r • ((0 : ℝ≥0) • (0 : C)) := by rw [h_zero]
    _ = (r * 0 : ℝ≥0) • (0 : C) := h_mul r 0 0
    _ = (0 : ℝ≥0) • (0 : C) := by rw [mul_zero]
    _ = 0 := h_zero 0

end Cones

/-- The invertible part $C_0 = \{x \in C \mid \exists y \in C,\, x + y = 0\}$ of an additive
commutative monoid `C`. -/
@[ext]
structure InvertiblePart (C : Type*) [AddCommMonoid C] where
  /-- The underlying element of `C`. -/
  val : C
  /-- Proof that `val` admits an additive inverse in `C`. -/
  isAddUnit : IsAddUnit val

namespace InvertiblePart

section AddCommMonoid

variable {C : Type*} [AddCommMonoid C]

/-- Coercion from `InvertiblePart C` to the ambient cone `C`. -/
instance instCoeOut : CoeOut (InvertiblePart C) C where
  coe := InvertiblePart.val

/-- Constructing an element of `InvertiblePart C` and coercing to `C` recovers the value. -/
@[simp]
lemma val_mk (x : C) (hx : IsAddUnit x) : ((⟨x, hx⟩ : InvertiblePart C) : C) = x := rfl

/-- Updating the witness in `InvertiblePart.mk` gives the same term. -/
@[simp]
lemma mk_val (x : InvertiblePart C) (hx : IsAddUnit x.val) :
    (⟨x.val, hx⟩ : InvertiblePart C) = x := rfl

/-- Coercion from `InvertiblePart C` to `C` is injective. -/
lemma val_injective : Function.Injective (InvertiblePart.val : InvertiblePart C → C) :=
  fun _ _ h ↦ InvertiblePart.ext h

/-- Equality in `InvertiblePart C` is equality of underlying elements in `C`. -/
@[simp]
lemma val_inj {x y : InvertiblePart C} : (x : C) = (y : C) ↔ x = y :=
  val_injective.eq_iff

/-- Zero element of `InvertiblePart C`. -/
instance instZero : Zero (InvertiblePart C) where
  zero := ⟨0, isAddUnit_zero⟩

/-- Default inhabited instance on `InvertiblePart C`. -/
instance instInhabited : Inhabited (InvertiblePart C) := ⟨0⟩

/-- Addition on `InvertiblePart C`. -/
instance instAdd : Add (InvertiblePart C) where
  add x y := ⟨x.val + y.val, x.isAddUnit.add y.isAddUnit⟩

/-- Additive negation on `InvertiblePart C`. -/
noncomputable instance instNeg : Neg (InvertiblePart C) where
  neg x := ⟨x.isAddUnit.addUnit.neg, (-(x.isAddUnit.addUnit)).isAddUnit⟩

/-- Additive commutative group structure on the invertible part `InvertiblePart C`. -/
noncomputable instance instAddCommGroup : AddCommGroup (InvertiblePart C) where
  add_assoc a b c := InvertiblePart.ext (add_assoc a.val b.val c.val)
  zero_add a := InvertiblePart.ext (zero_add a.val)
  add_zero a := InvertiblePart.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    apply InvertiblePart.ext
    change a.isAddUnit.addUnit.neg + a.val = 0
    have h : (a.isAddUnit.addUnit : C) = a.val := a.isAddUnit.addUnit_spec
    calc
      a.isAddUnit.addUnit.neg + a.val =
          a.isAddUnit.addUnit.neg + (a.isAddUnit.addUnit : C) := by rw [h]
      _ = 0 := a.isAddUnit.addUnit.neg_val
  add_comm a b := InvertiblePart.ext (add_comm a.val b.val)

/-- The zero of `InvertiblePart C` coerces to `0 : C`. -/
@[simp, grind =]
lemma val_zero : ((0 : InvertiblePart C) : C) = 0 := rfl

/-- Addition in `InvertiblePart C` agrees with addition in `C`. -/
@[simp, grind =]
lemma val_add (x y : InvertiblePart C) : ((x + y : InvertiblePart C) : C) = x.val + y.val := rfl

/-- In `C`, `x.val + (-x).val = 0`. -/
@[simp, grind =]
lemma val_add_neg (x : InvertiblePart C) : x.val + (-x).val = 0 := by
  change (x + -x : InvertiblePart C).val = 0
  rw [add_neg_cancel, val_zero]

/-- In `C`, `(-x).val + x.val = 0`. -/
@[simp, grind =]
lemma val_neg_add (x : InvertiblePart C) : (-x).val + x.val = 0 := by
  rw [add_comm, val_add_neg]

/-- In `C`, `(x - y).val + y.val = x.val`. -/
@[simp, grind =]
lemma val_sub_add (x y : InvertiblePart C) : (x - y).val + y.val = x.val := by
  change (x - y + y : InvertiblePart C).val = x.val
  rw [sub_add_cancel]

/-- Natural scalar multiplication in `InvertiblePart C` agrees with `C`. -/
@[simp]
lemma val_nsmul (n : ℕ) (x : InvertiblePart C) : ((n • x : InvertiblePart C) : C) = n • x.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, val_add, ih]

/-- Coercion `InvertiblePart C →+ C` as an additive monoid homomorphism. -/
def valAddMonoidHom : InvertiblePart C →+ C where
  toFun := InvertiblePart.val
  map_zero' := val_zero
  map_add' := val_add

@[simp, grind =]
lemma valAddMonoidHom_apply (x : InvertiblePart C) : valAddMonoidHom x = x.val := rfl

end AddCommMonoid

section ConeModule

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C]

/-- `ℝ≥0`-scalar multiplication on `InvertiblePart C`, inherited from `C`. -/
instance instSMulNNReal : SMul ℝ≥0 (InvertiblePart C) where
  smul r x := ⟨r • x.val, x.isAddUnit.map (DistribSMul.toAddMonoidHom C r)⟩

/-- `ℝ≥0`-scalar multiplication in `InvertiblePart C` agrees with `C`. -/
@[simp, grind =]
lemma val_smul_nnreal (r : ℝ≥0) (x : InvertiblePart C) :
    ((r • x : InvertiblePart C) : C) = r • x.val := rfl

/-- `Module ℝ≥0 (InvertiblePart C)` inherited from `C`. -/
instance instModuleNNReal : Module ℝ≥0 (InvertiblePart C) where
  one_smul x := InvertiblePart.ext (one_smul ℝ≥0 x.val)
  mul_smul r s x := InvertiblePart.ext (mul_smul r s x.val)
  smul_zero r := InvertiblePart.ext (smul_zero r)
  smul_add r x y := InvertiblePart.ext (smul_add r x.val y.val)
  add_smul r s x := InvertiblePart.ext (add_smul r s x.val)
  zero_smul x := InvertiblePart.ext (zero_smul ℝ≥0 x.val)

/-- Real scalar multiplication on `InvertiblePart C`, extending `ℝ≥0` scaling via
`(-r) • x = -(r • x)` for `r > 0`. -/
noncomputable instance instSMulReal : SMul ℝ (InvertiblePart C) where
  smul r x := by
    classical
    exact if 0 ≤ r then r.toNNReal • x else -((-r).toNNReal • x)

/-- Real scalar multiplication by `r ≥ 0` on `InvertiblePart C` agrees with `r.toNNReal` scaling. -/
lemma smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (x : InvertiblePart C) :
    r • x = r.toNNReal • x := by
  classical
  change (if 0 ≤ r then r.toNNReal • x else -((-r).toNNReal • x)) = r.toNNReal • x
  exact ite_eq_left hr

/-- Real scalar multiplication by `r ≥ 0` agrees with `ℝ≥0` scaling in `C`. -/
lemma val_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (x : InvertiblePart C) :
    (r • x).val = (NNReal.mk r hr) • x.val := by
  rw [smul_of_nonneg hr, val_smul_nnreal, Real.toNNReal_of_nonneg hr]

/-- Real scalar multiplication satisfies `(-r) • x = -(r • x)`. -/
lemma neg_smul_eq_neg_smul (r : ℝ) (x : InvertiblePart C) : (-r) • x = -(r • x) := by
  classical
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hnr : 0 ≤ -r := neg_nonneg.mpr hr.le
    have hsm : r • x = -((-r).toNNReal • x) := by
      change (if 0 ≤ r then r.toNNReal • x else -((-r).toNNReal • x)) = _
      exact ite_eq_right hr.not_ge
    rw [smul_of_nonneg hnr, hsm, neg_neg]
  · rw [neg_zero, smul_of_nonneg le_rfl, Real.toNNReal_zero, zero_smul, neg_zero]
  · have hnr_lt : -r < 0 := neg_lt_zero.mpr hr
    have hsm : (-r) • x = -(r.toNNReal • x) := by
      change (if 0 ≤ -r then (-r).toNNReal • x else -((-(-r)).toNNReal • x)) = _
      rw [ite_eq_right hnr_lt.not_ge, neg_neg]
    rw [hsm, smul_of_nonneg hr.le]

private lemma real_add_smul_nonneg {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (x : InvertiblePart C) :
    (r + s) • x = r • x + s • x := by
  rw [smul_of_nonneg (add_nonneg hr hs), smul_of_nonneg hr, smul_of_nonneg hs,
    Real.toNNReal_add hr hs, add_smul]

private lemma real_add_smul_of_nonneg_of_neg {r s : ℝ} (hr : 0 ≤ r) (hs : s < 0)
    (x : InvertiblePart C) : (r + s) • x = r • x + s • x := by
  have hns : 0 ≤ -s := neg_nonneg.mpr hs.le
  have hneg_s : s • x = -((-s) • x) := by
    have h := neg_smul_eq_neg_smul (-s) x
    simpa [neg_neg] using h
  rw [hneg_s]
  rcases le_total (-s) r with hle | hle
  · have hrs : 0 ≤ r + s := by linarith
    have heq : r = (r + s) + (-s) := by ring
    have hstep := real_add_smul_nonneg hrs hns x
    rw [← heq] at hstep
    exact eq_add_neg_of_add_eq hstep.symm
  · have hrs_neg : 0 ≤ -(r + s) := by linarith
    have heq : -s = -(r + s) + r := by ring
    have hstep := real_add_smul_nonneg hrs_neg hr x
    rw [← heq] at hstep
    have hneg_rs : (r + s) • x = -((-(r + s)) • x) := by
      have h := neg_smul_eq_neg_smul (-(r + s)) x
      simpa [neg_neg] using h
    rw [hneg_rs]
    apply neg_eq_iff_add_eq_zero.mpr
    calc
      (-(r + s)) • x + (r • x + -((-s) • x)) =
          ((-(r + s)) • x + r • x) - (-s) • x := by abel
      _ = (-s) • x - (-s) • x := by rw [← hstep]
      _ = 0 := sub_self _

/-- Real vector space structure on `InvertiblePart C`, extending `Module ℝ≥0 (InvertiblePart C)`. -/
noncomputable instance instModuleReal : Module ℝ (InvertiblePart C) where
  one_smul x := by
    rw [smul_of_nonneg zero_le_one, Real.toNNReal_one, one_smul]
  mul_smul r s x := by
    rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs
    · rw [smul_of_nonneg (mul_nonneg hr hs), smul_of_nonneg hr, smul_of_nonneg hs,
        Real.toNNReal_mul hr, mul_smul]
    · have hns : 0 ≤ -s := neg_nonneg.mpr hs
      have hmul : 0 ≤ r * (-s) := mul_nonneg hr hns
      calc
        (r * s) • x = (-(r * (-s))) • x := by ring_nf
        _ = -((r * (-s)) • x) := neg_smul_eq_neg_smul _ x
        _ = -(r.toNNReal • ((-s).toNNReal • x)) := by
          rw [smul_of_nonneg hmul, Real.toNNReal_mul hr, mul_smul]
        _ = r.toNNReal • -((-s).toNNReal • x) := (smul_neg _ _).symm
        _ = r • (s • x) := by
          have h := neg_smul_eq_neg_smul (-s) x
          rw [neg_neg, smul_of_nonneg hns] at h
          rw [← h, smul_of_nonneg hr]
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hmul : 0 ≤ (-r) * s := mul_nonneg hnr hs
      calc
        (r * s) • x = (-((-r) * s)) • x := by ring_nf
        _ = -(((-r) * s) • x) := neg_smul_eq_neg_smul _ x
        _ = -((-r).toNNReal • (s.toNNReal • x)) := by
          rw [smul_of_nonneg hmul, Real.toNNReal_mul hnr, mul_smul]
        _ = -((-r) • (s • x)) := by rw [smul_of_nonneg hnr, smul_of_nonneg hs]
        _ = r • (s • x) := by
          have h := neg_smul_eq_neg_smul (-r) (s • x)
          simpa [neg_neg] using h.symm
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hns : 0 ≤ -s := neg_nonneg.mpr hs
      have hmul : 0 ≤ (-r) * (-s) := mul_nonneg hnr hns
      calc
        (r * s) • x = ((-r) * (-s)) • x := by ring_nf
        _ = (-r).toNNReal • ((-s).toNNReal • x) := by
          rw [smul_of_nonneg hmul, Real.toNNReal_mul hnr, mul_smul]
        _ = -((-r).toNNReal • -((-s).toNNReal • x)) := by rw [smul_neg, neg_neg]
        _ = r • (s • x) := by
          have hs' := neg_smul_eq_neg_smul (-s) x
          rw [neg_neg, smul_of_nonneg hns] at hs'
          have hr' := neg_smul_eq_neg_smul (-r) (s • x)
          rw [neg_neg, smul_of_nonneg hnr] at hr'
          rw [← hs', ← hr']
  smul_zero r := by
    rcases le_total 0 r with hr | hr
    · rw [smul_of_nonneg hr, smul_zero]
    · have h := neg_smul_eq_neg_smul (-r) (0 : InvertiblePart C)
      rw [neg_neg] at h
      rw [h, smul_of_nonneg (neg_nonneg.mpr hr), smul_zero, neg_zero]
  smul_add r x y := by
    rcases le_total 0 r with hr | hr
    · rw [smul_of_nonneg hr, smul_of_nonneg hr, smul_of_nonneg hr, smul_add]
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hx : r • x = -((-r) • x) := by simpa [neg_neg] using neg_smul_eq_neg_smul (-r) x
      have hy : r • y = -((-r) • y) := by simpa [neg_neg] using neg_smul_eq_neg_smul (-r) y
      have hxy : r • (x + y) = -((-r) • (x + y)) := by
        simpa [neg_neg] using neg_smul_eq_neg_smul (-r) (x + y)
      rw [hxy, hx, hy, smul_of_nonneg hnr, smul_of_nonneg hnr, smul_of_nonneg hnr, smul_add,
        neg_add]
  add_smul r s x := by
    rcases le_total 0 r with hr | hr <;> rcases lt_or_ge s 0 with hs | hs
    · exact real_add_smul_of_nonneg_of_neg hr hs x
    · exact real_add_smul_nonneg hr hs x
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hns : 0 ≤ -s := neg_nonneg.mpr hs.le
      have hsum : (-(r + s)) • x = (-r + -s) • x := by ring_nf
      have h1 : (r + s) • x = -((-(r + s)) • x) := by
        simpa [neg_neg] using neg_smul_eq_neg_smul (-(r + s)) x
      have h2 : r • x = -((-r) • x) := by simpa [neg_neg] using neg_smul_eq_neg_smul (-r) x
      have h3 : s • x = -((-s) • x) := by simpa [neg_neg] using neg_smul_eq_neg_smul (-s) x
      rw [h1, hsum, real_add_smul_nonneg hnr hns x, neg_add, h2, h3]
    · rcases hr.eq_or_lt with rfl | hr_lt
      · rw [zero_add, smul_of_nonneg le_rfl, Real.toNNReal_zero, zero_smul, zero_add]
      · rw [add_comm, real_add_smul_of_nonneg_of_neg hs hr_lt x, add_comm]
  zero_smul x := by
    rw [smul_of_nonneg le_rfl, Real.toNNReal_zero, zero_smul]

/-- `ℝ`-scalar multiplication by a nonnegative real `(r : ℝ≥0)` agrees with `ℝ≥0` scaling. -/
@[simp]
lemma coe_nnreal_smul (r : ℝ≥0) (x : InvertiblePart C) :
    ((r : ℝ) • x) = r • x := by
  have h1 : (r : ℝ) • x = (r : ℝ).toNNReal • x := smul_of_nonneg r.coe_nonneg x
  have h2 : (r : ℝ).toNNReal = r := Real.toNNReal_coe
  exact h1.trans (congrArg (· • x) h2)

/-- The `ℝ≥0` module action on `InvertiblePart C` agrees with restriction of the `ℝ` module
action. -/
instance instIsScalarTowerNNRealReal : IsScalarTower ℝ≥0 ℝ (InvertiblePart C) where
  smul_assoc r s x := by
    have hr : (r : ℝ) • (s • x) = r • (s • x) := coe_nnreal_smul r (s • x)
    rw [← hr, ← mul_smul]
    rfl

end ConeModule

end InvertiblePart

/-! ### Donner's Sup-Completion Axioms -/

/-- Donner's axioms for a cone `C` to be a **sup-completion** of its invertible part
`InvertiblePart C`:
1. `isAddUnit_of_le`: `InvertiblePart C` is closed downward in `C` (ideal property).
2. `exists_isLUB_nonempty`: every nonempty subset of `C` has a supremum in `C`.
3. `exists_isGLB_bddBelow`: every subset of `C` bounded below has an infimum in `C`.
4. `isLUB_invertible_le`: `InvertiblePart C` is order dense in `C` from below.
5. `add_inf_of_isAddUnit`: addition distributes over `x ⊓ b` whenever `x` is invertible.
6. `isLUB_inf_of_isLUB_eq`: if two nonempty sets have the same supremum `s`, then intersecting
   each with `· ⊓ x` (`x` invertible) yields sets with the same supremum. -/
class IsSupCompletion (C : Type*) [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
    [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] : Prop where
  /-- Ideal property: any element bounded above by an invertible element is invertible. -/
  isAddUnit_of_le : ∀ ⦃x a : C⦄, IsAddUnit x → a ≤ x → IsAddUnit a
  /-- Every nonempty subset of `C` admits a least upper bound. -/
  exists_isLUB_nonempty : ∀ A : Set C, A.Nonempty → ∃ s : C, IsLUB A s
  /-- Every subset of `C` bounded below admits a greatest lower bound. -/
  exists_isGLB_bddBelow : ∀ A : Set C, BddBelow A → ∃ i : C, IsGLB A i
  /-- Every `a : C` is the least upper bound of invertible elements below `a`. -/
  isLUB_invertible_le : ∀ a : C, IsLUB {x : C | IsAddUnit x ∧ x ≤ a} a
  /-- Translation distributes over binary infima with an invertible element. -/
  add_inf_of_isAddUnit : ∀ ⦃a b x : C⦄, IsAddUnit x → a + (x ⊓ b) = (a + x) ⊓ (a + b)
  /-- Suprema are preserved under meeting with any invertible element. -/
  isLUB_inf_of_isLUB_eq :
    ∀ ⦃A B : Set C⦄ ⦃s x : C⦄, A.Nonempty → B.Nonempty →
      IsLUB A s → IsLUB B s → IsAddUnit x →
      ∀ ⦃t : C⦄, IsLUB ((· ⊓ x) '' A) t → IsLUB ((· ⊓ x) '' B) t

/-- Unfolding characterization of `IsSupCompletion`. -/
theorem isSupCompletion_iff (C : Type*) [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
    [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] :
    IsSupCompletion C ↔
      (∀ ⦃x a : C⦄, IsAddUnit x → a ≤ x → IsAddUnit a) ∧
      (∀ A : Set C, A.Nonempty → ∃ s : C, IsLUB A s) ∧
      (∀ A : Set C, BddBelow A → ∃ i : C, IsGLB A i) ∧
      (∀ a : C, IsLUB {x : C | IsAddUnit x ∧ x ≤ a} a) ∧
      (∀ ⦃a b x : C⦄, IsAddUnit x → a + (x ⊓ b) = (a + x) ⊓ (a + b)) ∧
      (∀ ⦃A B : Set C⦄ ⦃s x : C⦄, A.Nonempty → B.Nonempty →
        IsLUB A s → IsLUB B s → IsAddUnit x →
        ∀ ⦃t : C⦄, IsLUB ((· ⊓ x) '' A) t → IsLUB ((· ⊓ x) '' B) t) :=
  ⟨fun h ↦ ⟨h.isAddUnit_of_le, h.exists_isLUB_nonempty, h.exists_isGLB_bddBelow,
    h.isLUB_invertible_le, h.add_inf_of_isAddUnit, h.isLUB_inf_of_isLUB_eq⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

namespace IsSupCompletion

/-- In any ordered cone (`[IsOrderedAddMonoid C]` and `[PosSMulMono ℝ≥0 C]`), `SMulPosMono ℝ≥0 C`
holds automatically: `r ≤ s` and `0 ≤ a` imply `r • a ≤ s • a`. -/
lemma smulPosMono (C : Type*) [AddCommMonoid C] [Module ℝ≥0 C] [PartialOrder C]
    [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] : SMulPosMono ℝ≥0 C where
  smul_le_smul_of_nonneg_right a ha r s hrs := by
    obtain ⟨t, ht⟩ := exists_add_of_le hrs
    have h1 : r • a ≤ r • a + t • a := le_add_of_nonneg_right (smul_nonneg t.2 ha)
    rwa [← add_smul, ← ht] at h1

section SupCompletionAPI

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
  [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

/-- For every `a : C`, the set `{x : C | IsAddUnit x ∧ x ≤ a}` is nonempty.
In particular, `0 ⊓ a` is invertible and below `a`. -/
theorem invertible_le_nonempty (a : C) : {x : C | IsAddUnit x ∧ x ≤ a}.Nonempty :=
  ⟨0 ⊓ a, IsSupCompletion.isAddUnit_of_le isAddUnit_zero inf_le_left, inf_le_right⟩

/-- Suprema in a sup-completion `C`, returning `⊤` on the empty set and the unique LUB on
nonempty sets. -/
noncomputable def supC (A : Set C) : C := by
  classical
  exact if hA : A.Nonempty then (IsSupCompletion.exists_isLUB_nonempty A hA).choose else ⊤

/-- Definitional unfolding of `IsSupCompletion.supC`. -/
lemma supC_def (A : Set C) :
    supC A = @dite C A.Nonempty (Classical.propDecidable _)
      (fun hA ↦ (IsSupCompletion.exists_isLUB_nonempty A hA).choose) (fun _ ↦ ⊤) := by
  classical simp [supC]

/-- On any nonempty subset `A` of a sup-completion `C`, `supC A` is the least upper bound of `A`. -/
theorem isLUB_supC {A : Set C} (hA : A.Nonempty) : IsLUB A (supC A) := by
  classical
  simpa [supC, hA] using (IsSupCompletion.exists_isLUB_nonempty A hA).choose_spec

/-- If `s` is a least upper bound of a nonempty set `A ⊆ C`, then `supC A = s`. -/
theorem supC_eq_of_isLUB {A : Set C} (hA : A.Nonempty) {s : C} (hs : IsLUB A s) :
    supC A = s :=
  (isLUB_supC hA).unique hs

/-- Every element of a nonempty set `A ⊆ C` satisfies `a ≤ supC A`. -/
theorem le_supC {A : Set C} {a : C} (ha : a ∈ A) : a ≤ supC A :=
  (isLUB_supC ⟨a, ha⟩).1 ha

/-- If `A ⊆ C` is nonempty and every element of `A` is below `b`, then `supC A ≤ b`. -/
theorem supC_le {A : Set C} (hA : A.Nonempty) {b : C} (hb : ∀ a ∈ A, a ≤ b) :
    supC A ≤ b :=
  (isLUB_supC hA).2 hb

/-- Infima in a sup-completion `C`, returning `⊤` when `A` is not bounded below and the unique
GLB when `A` is bounded below. -/
noncomputable def infC (A : Set C) : C := by
  classical
  exact if hA : BddBelow A then (IsSupCompletion.exists_isGLB_bddBelow A hA).choose else ⊤

/-- Definitional unfolding of `IsSupCompletion.infC`. -/
lemma infC_def (A : Set C) :
    infC A = @dite C (BddBelow A) (Classical.propDecidable _)
      (fun hA ↦ (IsSupCompletion.exists_isGLB_bddBelow A hA).choose) (fun _ ↦ ⊤) := by
  classical simp [infC]

/-- On any subset `A ⊆ C` bounded below, `infC A` is the greatest lower bound of `A`. -/
theorem isGLB_infC {A : Set C} (hA : BddBelow A) : IsGLB A (infC A) := by
  classical
  simpa [infC, hA] using (IsSupCompletion.exists_isGLB_bddBelow A hA).choose_spec

/-- If `i` is a greatest lower bound of `A ⊆ C`, then `infC A = i`. -/
theorem infC_eq_of_isGLB {A : Set C} (hA : BddBelow A) {i : C} (hi : IsGLB A i) :
    infC A = i :=
  (isGLB_infC hA).unique hi

/-- If `A ⊆ C` is bounded below, then `infC A ≤ a` for all `a ∈ A`. -/
theorem infC_le {A : Set C} (hA : BddBelow A) {a : C} (ha : a ∈ A) : infC A ≤ a :=
  (isGLB_infC hA).1 ha

/-- If `A ⊆ C` is bounded below by `b`, then `b ≤ infC A`. -/
theorem le_infC {A : Set C} {b : C} (hb : ∀ a ∈ A, b ≤ a) : b ≤ infC A :=
  (isGLB_infC ⟨b, hb⟩).2 hb

end SupCompletionAPI

end IsSupCompletion

/-! ### Order-Complete Archimedean Vector Lattice on `InvertiblePart C` -/

namespace InvertiblePart

section OrderInstances

variable {C : Type*} [AddCommMonoid C] [PartialOrder C]

/-- Partial order on `InvertiblePart C` inherited from `C`. -/
instance instPartialOrder : PartialOrder (InvertiblePart C) :=
  PartialOrder.lift InvertiblePart.val val_injective

/-- Order comparison on `InvertiblePart C` agrees with `C`. -/
@[simp, grind =]
lemma val_le_val {x y : InvertiblePart C} : (x : C) ≤ (y : C) ↔ x ≤ y := Iff.rfl

/-- Strict order comparison on `InvertiblePart C` agrees with `C`. -/
@[simp, grind =]
lemma val_lt_val {x y : InvertiblePart C} : (x : C) < (y : C) ↔ x < y := Iff.rfl

/-- Monotonicity of addition on `InvertiblePart C`. -/
instance instIsOrderedAddMonoid [IsOrderedAddMonoid C] :
    IsOrderedAddMonoid (InvertiblePart C) where
  add_le_add_left _ _ hab c := by
    rw [← val_le_val, val_add, val_add]
    exact add_le_add_left (val_le_val.mpr hab) c.val

end OrderInstances

section OrderedModuleReal

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [PartialOrder C]
  [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C]

/-- `InvertiblePart C` is an ordered `ℝ`-vector space (`IsOrderedModule ℝ`). -/
noncomputable instance instIsOrderedModuleReal : IsOrderedModule ℝ (InvertiblePart C) := by
  have hpos : PosSMulMono ℝ (InvertiblePart C) :=
    PosSMulMono.of_smul_nonneg fun r hr x hx ↦ by
      rw [← val_le_val, val_zero, val_smul_of_nonneg hr]
      exact smul_nonneg (NNReal.mk r hr).2 hx
  exact ⟨⟩

end OrderedModuleReal

section SupCompletionLattice

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
  [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

/-- Lattice structure on `InvertiblePart C` inherited from a sup-completion `C`. -/
noncomputable instance instLattice : Lattice (InvertiblePart C) where
  inf x y := ⟨x.val ⊓ y.val, IsSupCompletion.isAddUnit_of_le x.isAddUnit inf_le_left⟩
  sup x y := ⟨x.val ⊔ y.val, by
    let w : InvertiblePart C := ⟨(-x).val ⊓ (-y).val,
      IsSupCompletion.isAddUnit_of_le (-x).isAddUnit inf_le_left⟩
    have h1 : x.val ≤ (-w).val := val_le_val.mpr (le_neg.mp (inf_le_left : w.val ≤ (-x).val))
    have h2 : y.val ≤ (-w).val := val_le_val.mpr (le_neg.mp (inf_le_right : w.val ≤ (-y).val))
    exact IsSupCompletion.isAddUnit_of_le (-w).isAddUnit (sup_le h1 h2)⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2

end SupCompletionLattice

section LatticeSimp

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
  [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

/-- Binary suprema in `InvertiblePart C` agree with `C`. -/
@[simp, grind =]
lemma val_sup (x y : InvertiblePart C) : ((x ⊔ y : InvertiblePart C) : C) = x.val ⊔ y.val := rfl

/-- Binary infima in `InvertiblePart C` agree with `C`. -/
@[simp, grind =]
lemma val_inf (x y : InvertiblePart C) : ((x ⊓ y : InvertiblePart C) : C) = x.val ⊓ y.val := rfl

end LatticeSimp

section SupCompletionComplete

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
  [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

private lemma isLUB_coe_of_bddAbove_aux {S : Set (InvertiblePart C)}
    (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ s : InvertiblePart C, IsLUB (InvertiblePart.val '' S) s.val := by
  let A : Set C := InvertiblePart.val '' S
  have hAne : A.Nonempty := hne.image _
  let sC : C := IsSupCompletion.supC A
  have hsC : IsLUB A sC := IsSupCompletion.isLUB_supC hAne
  obtain ⟨u, hu⟩ := hbdd
  have hs_le_u : sC ≤ u.val := hsC.2 (by rintro _ ⟨x, hx, rfl⟩; exact hu hx)
  exact ⟨⟨sC, IsSupCompletion.isAddUnit_of_le u.isAddUnit hs_le_u⟩, hsC⟩

/-- Least upper bound in `InvertiblePart C` of a nonempty bounded-above subset, constructed from
the ambient sup-completion `C`. -/
noncomputable def supOfBdd {S : Set (InvertiblePart C)}
    (hne : S.Nonempty) (hbdd : BddAbove S) : InvertiblePart C :=
  ⟨IsSupCompletion.supC (InvertiblePart.val '' S), by
    obtain ⟨u, hu⟩ := hbdd
    have hsC : IsLUB (InvertiblePart.val '' S) (IsSupCompletion.supC (InvertiblePart.val '' S)) :=
      IsSupCompletion.isLUB_supC (hne.image _)
    have hs_le_u : IsSupCompletion.supC (InvertiblePart.val '' S) ≤ u.val :=
      hsC.2 (by rintro _ ⟨x, hx, rfl⟩; exact hu hx)
    exact IsSupCompletion.isAddUnit_of_le u.isAddUnit hs_le_u⟩

private lemma isLUB_supOfBdd {S : Set (InvertiblePart C)} (hne : S.Nonempty) (hbdd : BddAbove S) :
    IsLUB (InvertiblePart.val '' S) (supOfBdd hne hbdd).val :=
  IsSupCompletion.isLUB_supC (hne.image _)

/-- Conditionally complete `SupSet` on `InvertiblePart C`. -/
noncomputable instance instSupSet : SupSet (InvertiblePart C) where
  sSup S := by
    classical
    exact if h : S.Nonempty ∧ BddAbove S then supOfBdd h.1 h.2 else 0

/-- Conditionally complete `InfSet` on `InvertiblePart C`. -/
noncomputable instance instInfSet : InfSet (InvertiblePart C) where
  sInf S := -sSup (Neg.neg '' S)

/-- `InvertiblePart C` is a Dedekind complete (`ConditionallyCompleteLattice`) vector lattice
for any sup-completion `C`. -/
noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (InvertiblePart C) where
  isLUB_csSup S hne hbdd := by
    classical
    have h : sSup S = supOfBdd hne hbdd := by
      change (if h : S.Nonempty ∧ BddAbove S then supOfBdd h.1 h.2 else 0) = supOfBdd hne hbdd
      exact dite_eq_left_of_eq_true (eq_true ⟨hne, hbdd⟩)
    rw [h]
    exact IsLUB.of_image val_le_val (isLUB_supOfBdd hne hbdd)
  isGLB_csInf S hne hbdd := by
    classical
    obtain ⟨l, hl⟩ := hbdd
    have hneg_ne : (Neg.neg '' S).Nonempty := hne.image Neg.neg
    have hneg_bdd : BddAbove (Neg.neg '' S) :=
      ⟨-l, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hl hx)⟩
    have hLUB : IsLUB (Neg.neg '' S) (sSup (Neg.neg '' S)) := by
      have h : sSup (Neg.neg '' S) = supOfBdd hneg_ne hneg_bdd := by
        change (if h : (Neg.neg '' S).Nonempty ∧ BddAbove (Neg.neg '' S) then
          supOfBdd h.1 h.2 else 0) = supOfBdd hneg_ne hneg_bdd
        exact dite_eq_left_of_eq_true (eq_true ⟨hneg_ne, hneg_bdd⟩)
      rw [h]
      exact IsLUB.of_image val_le_val (isLUB_supOfBdd hneg_ne hneg_bdd)
    refine ⟨fun x hx ↦ neg_le.mp (hLUB.1 ⟨x, hx, rfl⟩), fun b hb ↦ ?_⟩
    change b ≤ -sSup (Neg.neg '' S)
    rw [le_neg]
    refine hLUB.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le_neg (hb hx)

/-- `sSup S` in `InvertiblePart C` is characterized via `IsLUB (val '' S) (sSup S).val`. -/
theorem isLUB_val_iff {S : Set (InvertiblePart C)} (hne : S.Nonempty) (hbdd : BddAbove S)
    {s : InvertiblePart C} : IsLUB (InvertiblePart.val '' S) s.val ↔ IsLUB S s := by
  refine ⟨fun h ↦ IsLUB.of_image val_le_val h, fun h ↦ ?_⟩
  obtain ⟨s', hs'⟩ := isLUB_coe_of_bddAbove_aux hne hbdd
  have hS_s' : IsLUB S s' := IsLUB.of_image val_le_val hs'
  rw [h.unique hS_s']
  exact hs'

/-- `sInf S` in `InvertiblePart C` is characterized via `IsGLB (val '' S) (sInf S).val`. -/
theorem isGLB_val_iff {S : Set (InvertiblePart C)} (hne : S.Nonempty) (hbdd : BddBelow S)
    {i : InvertiblePart C} : IsGLB (InvertiblePart.val '' S) i.val ↔ IsGLB S i := by
  refine ⟨fun h ↦ IsGLB.of_image val_le_val h, fun h ↦ ?_⟩
  let A : Set C := InvertiblePart.val '' S
  obtain ⟨l, hl⟩ := hbdd
  have hAbdd : BddBelow A := ⟨l.val, by rintro _ ⟨x, hx, rfl⟩; exact hl hx⟩
  let iC : C := IsSupCompletion.infC A
  have hiC : IsGLB A iC := IsSupCompletion.isGLB_infC hAbdd
  obtain ⟨x₀, hx₀⟩ := hne
  have hi_le : iC ≤ x₀.val := hiC.1 ⟨x₀, hx₀, rfl⟩
  let i' : InvertiblePart C := ⟨iC, IsSupCompletion.isAddUnit_of_le x₀.isAddUnit hi_le⟩
  have hS_i' : IsGLB S i' := IsGLB.of_image val_le_val hiC
  rw [h.unique hS_i']
  exact hiC

/-- Every Dedekind complete vector lattice `InvertiblePart C` is Archimedean
(`IsArchimedeanLatticeGroup`). -/
noncomputable instance instIsArchimedeanLatticeGroup :
    IsArchimedeanLatticeGroup (InvertiblePart C) where
  eq_zero_of_forall_nsmul_le {x y} hx hy hbound := by
    have hSne : (Set.range (fun n : ℕ ↦ n • x)).Nonempty := Set.range_nonempty _
    have hSbdd : BddAbove (Set.range (fun n : ℕ ↦ n • x)) :=
      ⟨y, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
    set s := sSup (Set.range (fun n : ℕ ↦ n • x))
    have hs_lub : IsLUB (Set.range (fun n : ℕ ↦ n • x)) s :=
      ConditionallyCompleteLattice.isLUB_csSup _ hSne hSbdd
    have hs_add : s + x ≤ s := by
      have h_le : ∀ n : ℕ, n • x ≤ s - x := fun n ↦
        le_sub_iff_add_le.mpr (by
          rw [← succ_nsmul]
          exact hs_lub.1 ⟨n + 1, rfl⟩)
      exact add_le_of_le_sub_right (hs_lub.2 (by rintro _ ⟨n, rfl⟩; exact h_le n))
    have hx_le : x ≤ 0 := by simpa using add_le_add_right hs_add (-s)
    exact le_antisymm hx_le hx

end SupCompletionComplete

end InvertiblePart

/-! ### Negative Part and Positive/Negative Decomposition in a Sup-Completion -/

namespace IsSupCompletion

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
  [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

/-- In any sup-completion `C`, `v ⊓ 0` is always invertible (`IsAddUnit`). -/
theorem isAddUnit_inf_zero (v : C) : IsAddUnit (v ⊓ 0) :=
  IsSupCompletion.isAddUnit_of_le isAddUnit_zero inf_le_right

/-- Every element `v : C` decomposes as `(v ⊔ 0) + (v ⊓ 0) = v`. -/
theorem sup_zero_add_inf_zero (v : C) : (v ⊔ 0) + (v ⊓ 0) = v := by
  let x₀ : InvertiblePart C := ⟨v ⊓ 0, isAddUnit_inf_zero v⟩
  have hneg_nonneg : 0 ≤ (-x₀).val := by
    have hle := add_le_add_left (inf_le_right : v ⊓ 0 ≤ 0) (-x₀).val
    change x₀.val + (-x₀).val ≤ 0 + (-x₀).val at hle
    rw [InvertiblePart.val_add_neg x₀, zero_add] at hle
    exact hle
  have hv_le : v ⊔ 0 ≤ v + (-x₀).val := by
    refine sup_le (le_add_of_nonneg_right hneg_nonneg) ?_
    have hle := add_le_add_left (inf_le_left : v ⊓ 0 ≤ v) (-x₀).val
    change x₀.val + (-x₀).val ≤ v + (-x₀).val at hle
    rw [InvertiblePart.val_add_neg x₀] at hle
    exact hle
  have h1 : (v ⊔ 0) + (v ⊓ 0) ≤ v := by
    have hadd := add_le_add_left hv_le x₀.val
    change (v ⊔ 0) + x₀.val ≤ (v + (-x₀).val) + x₀.val at hadd
    rw [add_assoc, InvertiblePart.val_neg_add x₀, add_zero] at hadd
    exact hadd
  have h2 : v ≤ (v ⊔ 0) + (v ⊓ 0) := by
    have hdist0 : (v ⊔ 0) + (0 ⊓ v) = ((v ⊔ 0) + 0) ⊓ ((v ⊔ 0) + v) :=
      IsSupCompletion.add_inf_of_isAddUnit isAddUnit_zero
    rw [inf_comm 0 v, add_zero] at hdist0
    rw [hdist0]
    exact le_inf le_sup_left (le_add_of_nonneg_left (le_sup_right : 0 ≤ v ⊔ 0))
  exact le_antisymm h1 h2

/-- The negative part $v^- = -(v \wedge 0) \in C_0$ of an element `v` in a sup-completion `C`. -/
noncomputable def negPart (v : C) : InvertiblePart C :=
  -(⟨v ⊓ 0, isAddUnit_inf_zero v⟩ : InvertiblePart C)

/-- The negative part `negPart v` is always nonnegative (`0 ≤ negPart v`). -/
theorem negPart_nonneg (v : C) : 0 ≤ negPart v := by
  rw [← InvertiblePart.val_le_val, InvertiblePart.val_zero]
  have hle := add_le_add_left (inf_le_right : v ⊓ 0 ≤ 0) (negPart v).val
  have hsum : v ⊓ 0 + (negPart v).val = 0 :=
    InvertiblePart.val_add_neg ⟨v ⊓ 0, isAddUnit_inf_zero v⟩
  rw [hsum, zero_add] at hle
  exact hle

/-- Adding `negPart v` to `v` yields `v ⊔ 0`: `v + (negPart v).val = v ⊔ 0`. -/
theorem add_negPart_eq_sup_zero (v : C) : v + (negPart v).val = v ⊔ 0 := by
  have h := congrArg (· + (negPart v).val) (sup_zero_add_inf_zero v).symm
  have hsum : v ⊓ 0 + (negPart v).val = 0 :=
    InvertiblePart.val_add_neg ⟨v ⊓ 0, isAddUnit_inf_zero v⟩
  simpa [add_assoc, hsum] using h

end IsSupCompletion

/-! ### Bundled Vector Lattice and Cone Isomorphisms -/

/-- A Riesz isomorphism (vector lattice isomorphism) between real vector lattices `X` and `Y`. -/
structure RieszEquiv (X Y : Type*) [AddCommGroup X] [Module ℝ X] [Lattice X]
    [AddCommGroup Y] [Module ℝ Y] [Lattice Y] extends X ≃ₗ[ℝ] Y where
  /-- Order preservation and reflection. -/
  map_rel_iff' : ∀ {a b : X}, toFun a ≤ toFun b ↔ a ≤ b

namespace RieszEquiv

section Basic

variable {X Y Z : Type*}
  [AddCommGroup X] [Module ℝ X] [Lattice X]
  [AddCommGroup Y] [Module ℝ Y] [Lattice Y]
  [AddCommGroup Z] [Module ℝ Z] [Lattice Z]

/-- `EquivLike` instance for `RieszEquiv`. -/
instance instEquivLike : EquivLike (RieszEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `LinearEquivClass` instance for `RieszEquiv`. -/
instance instLinearEquivClass : LinearEquivClass (RieszEquiv X Y) ℝ X Y where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- `OrderIsoClass` instance for `RieszEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (RieszEquiv X Y) X Y where
  map_le_map_iff e := e.map_rel_iff'

/-- Extensionality for `RieszEquiv`. -/
@[ext]
lemma ext {e₁ e₂ : RieszEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluating `e.toLinearEquiv` agrees with evaluating `e`. -/
@[simp, grind =]
lemma toLinearEquiv_apply (e : RieszEquiv X Y) (x : X) : e.toLinearEquiv x = e x := rfl

/-- Evaluating a `RieszEquiv` built via `RieszEquiv.mk`. -/
@[simp, grind =]
lemma mk_apply (e : X ≃ₗ[ℝ] Y) (h : ∀ {a b : X}, e a ≤ e b ↔ a ≤ b) (x : X) :
    (RieszEquiv.mk e h) x = e x := rfl

/-- The underlying `OrderIso` of a `RieszEquiv`. -/
def toOrderIso (e : RieszEquiv X Y) : X ≃o Y where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_rel_iff'

/-- Evaluating `e.toOrderIso` agrees with evaluating `e`. -/
@[simp, grind =]
lemma toOrderIso_apply (e : RieszEquiv X Y) (x : X) : e.toOrderIso x = e x := rfl

/-- The identity `RieszEquiv`. -/
def refl : RieszEquiv X X where
  toLinearEquiv := LinearEquiv.refl ℝ X
  map_rel_iff' := Iff.rfl

/-- Evaluating `RieszEquiv.refl` yields the input. -/
@[simp, grind =]
lemma refl_apply (x : X) : RieszEquiv.refl (X := X) x = x := rfl

/-- The inverse of a `RieszEquiv`. -/
def symm (e : RieszEquiv X Y) : RieszEquiv Y X where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rel_iff' {a b} := by
    have h := e.map_rel_iff' (a := e.toLinearEquiv.symm a) (b := e.toLinearEquiv.symm b)
    exact (by simpa only [LinearEquiv.toFun_eq_coe, e.toLinearEquiv.apply_symm_apply] using h.symm)

/-- Left inverse cancellation for `RieszEquiv`. -/
@[simp, grind =]
lemma symm_apply_apply (e : RieszEquiv X Y) (x : X) : e.symm (e x) = x := e.left_inv x

/-- Right inverse cancellation for `RieszEquiv`. -/
@[simp, grind =]
lemma apply_symm_apply (e : RieszEquiv X Y) (y : Y) : e (e.symm y) = y := e.right_inv y

/-- Double inversion on `RieszEquiv` is the identity. -/
@[simp]
lemma symm_symm (e : RieszEquiv X Y) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Evaluating `e.toOrderIso.symm` agrees with `e.symm`. -/
@[simp, grind =]
lemma toOrderIso_symm_apply (e : RieszEquiv X Y) (y : Y) : e.toOrderIso.symm y = e.symm y := rfl

/-- Composition of `RieszEquiv`s. -/
def trans (e₁ : RieszEquiv X Y) (e₂ : RieszEquiv Y Z) : RieszEquiv X Z where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_rel_iff' := (e₂.map_rel_iff').trans e₁.map_rel_iff'

/-- Evaluating `e₁.trans e₂` applies `e₁` then `e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : RieszEquiv X Y) (e₂ : RieszEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- A `RieszEquiv` preserves binary suprema. -/
lemma map_sup (e : RieszEquiv X Y) (a b : X) : e (a ⊔ b) = e a ⊔ e b :=
  SupHomClass.map_sup e a b

/-- A `RieszEquiv` preserves binary infima. -/
lemma map_inf (e : RieszEquiv X Y) (a b : X) : e (a ⊓ b) = e a ⊓ e b :=
  InfHomClass.map_inf e a b

/-- A `RieszEquiv` preserves positive parts. -/
@[grind =]
lemma map_posPart (e : RieszEquiv X Y) (a : X) : e a⁺ = (e a)⁺ := by
  rw [posPart_def, posPart_def, map_sup, map_zero]

/-- A `RieszEquiv` preserves negative parts. -/
@[grind =]
lemma map_negPart (e : RieszEquiv X Y) (a : X) : e a⁻ = (e a)⁻ := by
  rw [negPart_def, negPart_def, map_sup, map_neg, map_zero]

/-- A `RieszEquiv` preserves lattice moduli. -/
@[simp, grind =]
lemma map_abs (e : RieszEquiv X Y) (a : X) : e |a| = |e a| := by
  rw [abs, abs, map_sup, map_neg]

/-- A `RieszEquiv` preserves least upper bounds. -/
theorem isLUB_image (e : RieszEquiv X Y) {s : Set X} {a : X} :
    IsLUB (e '' s) (e a) ↔ IsLUB s a :=
  e.toOrderIso.isLUB_image'

/-- A `RieszEquiv` preserves greatest lower bounds. -/
theorem isGLB_image (e : RieszEquiv X Y) {s : Set X} {a : X} :
    IsGLB (e '' s) (e a) ↔ IsGLB s a :=
  e.toOrderIso.isGLB_image'

end Basic

section ConditionallyComplete

variable {X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [ConditionallyCompleteLattice X]
  [AddCommGroup Y] [Module ℝ Y] [ConditionallyCompleteLattice Y]

/-- A `RieszEquiv` between Dedekind complete vector lattices preserves conditional `sSup`. -/
theorem map_sSup (e : RieszEquiv X Y) {s : Set X} (hne : s.Nonempty) (hbdd : BddAbove s) :
    e (sSup s) = sSup (e '' s) :=
  e.toOrderIso.map_csSup' hne hbdd

/-- A `RieszEquiv` between Dedekind complete vector lattices preserves conditional `sInf`. -/
theorem map_sInf (e : RieszEquiv X Y) {s : Set X} (hne : s.Nonempty) (hbdd : BddBelow s) :
    e (sInf s) = sInf (e '' s) :=
  e.toOrderIso.map_csInf' hne hbdd

end ConditionallyComplete

end RieszEquiv

/-- An order isomorphism of ordered cones (`ℝ≥0`-linear order isomorphism). -/
structure ConeOrderIso (D C : Type*) [AddCommMonoid D] [Module ℝ≥0 D] [PartialOrder D]
    [AddCommMonoid C] [Module ℝ≥0 C] [PartialOrder C] extends D ≃ₗ[ℝ≥0] C where
  /-- Order preservation and reflection. -/
  map_rel_iff' : ∀ {a b : D}, toFun a ≤ toFun b ↔ a ≤ b

namespace ConeOrderIso

section Basic

variable {D C E : Type*}
  [AddCommMonoid D] [Module ℝ≥0 D] [PartialOrder D]
  [AddCommMonoid C] [Module ℝ≥0 C] [PartialOrder C]
  [AddCommMonoid E] [Module ℝ≥0 E] [PartialOrder E]

/-- `EquivLike` instance for `ConeOrderIso`. -/
instance instEquivLike : EquivLike (ConeOrderIso D C) D C where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `LinearEquivClass` instance for `ConeOrderIso`. -/
instance instLinearEquivClass : LinearEquivClass (ConeOrderIso D C) ℝ≥0 D C where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- `OrderIsoClass` instance for `ConeOrderIso`. -/
instance instOrderIsoClass : OrderIsoClass (ConeOrderIso D C) D C where
  map_le_map_iff e := e.map_rel_iff'

/-- Extensionality for `ConeOrderIso`. -/
@[ext]
lemma ext {e₁ e₂ : ConeOrderIso D C} (h : ∀ x : D, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluating `e.toLinearEquiv` agrees with evaluating `e`. -/
@[simp, grind =]
lemma toLinearEquiv_apply (e : ConeOrderIso D C) (x : D) : e.toLinearEquiv x = e x := rfl

/-- Evaluating a `ConeOrderIso` built via `ConeOrderIso.mk`. -/
@[simp, grind =]
lemma mk_apply (e : D ≃ₗ[ℝ≥0] C) (h : ∀ {a b : D}, e a ≤ e b ↔ a ≤ b) (x : D) :
    (ConeOrderIso.mk e h) x = e x := rfl

/-- The underlying `OrderIso` of a `ConeOrderIso`. -/
def toOrderIso (e : ConeOrderIso D C) : D ≃o C where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_rel_iff'

/-- Evaluating `e.toOrderIso` agrees with evaluating `e`. -/
@[simp, grind =]
lemma toOrderIso_apply (e : ConeOrderIso D C) (x : D) : e.toOrderIso x = e x := rfl

/-- The identity `ConeOrderIso`. -/
def refl : ConeOrderIso D D where
  toLinearEquiv := LinearEquiv.refl ℝ≥0 D
  map_rel_iff' := Iff.rfl

/-- Evaluating `ConeOrderIso.refl` yields the input. -/
@[simp, grind =]
lemma refl_apply (x : D) : ConeOrderIso.refl (D := D) x = x := rfl

/-- The inverse of a `ConeOrderIso`. -/
def symm (e : ConeOrderIso D C) : ConeOrderIso C D where
  toLinearEquiv := e.toLinearEquiv.symm
  map_rel_iff' {a b} := by
    have h := e.map_rel_iff' (a := e.toLinearEquiv.symm a) (b := e.toLinearEquiv.symm b)
    exact (by simpa only [LinearEquiv.toFun_eq_coe, e.toLinearEquiv.apply_symm_apply] using h.symm)

/-- Left inverse cancellation for `ConeOrderIso`. -/
@[simp, grind =]
lemma symm_apply_apply (e : ConeOrderIso D C) (x : D) : e.symm (e x) = x := e.left_inv x

/-- Right inverse cancellation for `ConeOrderIso`. -/
@[simp, grind =]
lemma apply_symm_apply (e : ConeOrderIso D C) (y : C) : e (e.symm y) = y := e.right_inv y

/-- Double inversion on `ConeOrderIso` is the identity. -/
@[simp]
lemma symm_symm (e : ConeOrderIso D C) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Evaluating `e.toOrderIso.symm` agrees with `e.symm`. -/
@[simp, grind =]
lemma toOrderIso_symm_apply (e : ConeOrderIso D C) (y : C) : e.toOrderIso.symm y = e.symm y := rfl

/-- Composition of `ConeOrderIso`s. -/
def trans (e₁ : ConeOrderIso D C) (e₂ : ConeOrderIso C E) : ConeOrderIso D E where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_rel_iff' := (e₂.map_rel_iff').trans e₁.map_rel_iff'

/-- Evaluating `e₁.trans e₂` applies `e₁` then `e₂`. -/
@[simp, grind =]
lemma trans_apply (e₁ : ConeOrderIso D C) (e₂ : ConeOrderIso C E) (x : D) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- A `ConeOrderIso` preserves addition. -/
lemma map_add (e : ConeOrderIso D C) (a b : D) : e (a + b) = e a + e b :=
  _root_.map_add e a b

/-- A `ConeOrderIso` preserves `ℝ≥0`-scalar multiplication. -/
lemma map_smul (e : ConeOrderIso D C) (r : ℝ≥0) (a : D) : e (r • a) = r • e a :=
  _root_.map_smul e r a

/-- A `ConeOrderIso` preserves zero. -/
lemma map_zero (e : ConeOrderIso D C) : e 0 = 0 :=
  _root_.map_zero e

/-- A `ConeOrderIso` preserves and reflects `≤`. -/
lemma map_le_iff (e : ConeOrderIso D C) {a b : D} : e a ≤ e b ↔ a ≤ b :=
  OrderIsoClass.map_le_map_iff e

/-- A `ConeOrderIso` preserves least upper bounds. -/
theorem isLUB_image (e : ConeOrderIso D C) {s : Set D} {a : D} :
    IsLUB (e '' s) (e a) ↔ IsLUB s a :=
  e.toOrderIso.isLUB_image'

/-- A `ConeOrderIso` preserves greatest lower bounds. -/
theorem isGLB_image (e : ConeOrderIso D C) {s : Set D} {a : D} :
    IsGLB (e '' s) (e a) ↔ IsGLB s a :=
  e.toOrderIso.isGLB_image'

end Basic

section Lattice

variable {D C : Type*}
  [AddCommMonoid D] [Module ℝ≥0 D] [Lattice D]
  [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]

/-- A `ConeOrderIso` between lattice cones preserves binary suprema. -/
lemma map_sup (e : ConeOrderIso D C) (a b : D) : e (a ⊔ b) = e a ⊔ e b :=
  SupHomClass.map_sup e a b

/-- A `ConeOrderIso` between lattice cones preserves binary infima. -/
lemma map_inf (e : ConeOrderIso D C) (a b : D) : e (a ⊓ b) = e a ⊓ e b :=
  InfHomClass.map_inf e a b

end Lattice

end ConeOrderIso

/-! ### Motivating Example: $(-\infty, +\infty]$ (`RealSupCompletion`) -/

/-- The sup-completion $(-\infty, +\infty]$ of $\mathbb{R}$, modeled as the subtype of `EReal`
strictly above `⊥`. -/
@[ext]
structure RealSupCompletion where
  /-- Underlying extended real number. -/
  val : EReal
  /-- Exclusion of `-∞`. -/
  bot_lt : (⊥ : EReal) < val

namespace RealSupCompletion

/-- Coercion from `RealSupCompletion` to `EReal`. -/
instance instCoeOut : CoeOut RealSupCompletion EReal where
  coe := RealSupCompletion.val

/-- Constructing a `RealSupCompletion` from `x : EReal` and coercing back yields `x`. -/
@[simp]
lemma val_mk (x : EReal) (hx : ⊥ < x) : ((⟨x, hx⟩ : RealSupCompletion) : EReal) = x := rfl

/-- Coercion from `RealSupCompletion` to `EReal` is injective. -/
lemma val_injective : Function.Injective RealSupCompletion.val :=
  fun _ _ h ↦ RealSupCompletion.ext h

/-- Equality in `RealSupCompletion` is equality of underlying `EReal` values. -/
@[simp]
lemma val_inj {x y : RealSupCompletion} : x.val = y.val ↔ x = y :=
  val_injective.eq_iff

/-- Linear order on `RealSupCompletion` induced from `EReal`. -/
noncomputable instance instLinearOrder : LinearOrder RealSupCompletion :=
  LinearOrder.lift' RealSupCompletion.val val_injective

/-- Order comparison in `RealSupCompletion` agrees with `EReal`. -/
@[simp, grind =]
lemma val_le_val {x y : RealSupCompletion} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

/-- Strict order comparison in `RealSupCompletion` agrees with `EReal`. -/
@[simp, grind =]
lemma val_lt_val {x y : RealSupCompletion} : x.val < y.val ↔ x < y := Iff.rfl

/-- Binary suprema in `RealSupCompletion` agree with `EReal`. -/
@[simp, grind =]
lemma val_sup (x y : RealSupCompletion) : (x ⊔ y).val = x.val ⊔ y.val := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (val_le_val.mpr h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (val_le_val.mpr h)]

/-- Binary infima in `RealSupCompletion` agree with `EReal`. -/
@[simp, grind =]
lemma val_inf (x y : RealSupCompletion) : (x ⊓ y).val = x.val ⊓ y.val := by
  rcases le_total x y with h | h
  · rw [inf_eq_left.mpr h, inf_eq_left.mpr (val_le_val.mpr h)]
  · rw [inf_eq_right.mpr h, inf_eq_right.mpr (val_le_val.mpr h)]

/-- Top element `+∞` of `RealSupCompletion`. -/
noncomputable instance instOrderTop : OrderTop RealSupCompletion where
  top := ⟨⊤, bot_lt_top⟩
  le_top x := show x.val ≤ (⊤ : EReal) from le_top

/-- Top element of `RealSupCompletion` coerces to `⊤ : EReal`. -/
@[simp, grind =]
lemma val_top : (⊤ : RealSupCompletion).val = ⊤ := rfl

/-- Zero element of `RealSupCompletion`. -/
noncomputable instance instZero : Zero RealSupCompletion where
  zero := ⟨0, EReal.bot_lt_coe 0⟩

/-- Default inhabited instance on `RealSupCompletion`. -/
noncomputable instance instInhabited : Inhabited RealSupCompletion := ⟨0⟩

/-- Zero element of `RealSupCompletion` coerces to `0 : EReal`. -/
@[simp, grind =]
lemma val_zero : (0 : RealSupCompletion).val = 0 := rfl

/-- Addition on `RealSupCompletion`. -/
noncomputable instance instAdd : Add RealSupCompletion where
  add x y := ⟨x.val + y.val, EReal.bot_lt_add_iff.mpr ⟨x.bot_lt, y.bot_lt⟩⟩

/-- Addition in `RealSupCompletion` agrees with `EReal`. -/
@[simp, grind =]
lemma val_add (x y : RealSupCompletion) : (x + y).val = x.val + y.val := rfl

/-- Commutative monoid structure on `RealSupCompletion`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid RealSupCompletion where
  add_assoc a b c := RealSupCompletion.ext (add_assoc a.val b.val c.val)
  zero_add a := RealSupCompletion.ext (zero_add a.val)
  add_zero a := RealSupCompletion.ext (add_zero a.val)
  nsmul := nsmulRec
  add_comm a b := RealSupCompletion.ext (add_comm a.val b.val)

/-- Translation monotonicity on `RealSupCompletion`. -/
noncomputable instance instIsOrderedAddMonoid : IsOrderedAddMonoid RealSupCompletion where
  add_le_add_left _ _ hab c := by
    rw [← val_le_val, val_add, val_add]
    exact add_le_add_left (val_le_val.mpr hab) c.val

/-- Nonnegative scalar multiplication on `RealSupCompletion` with $0 \cdot \infty = 0$. -/
noncomputable instance instSMulNNReal : SMul ℝ≥0 RealSupCompletion where
  smul r x := ⟨((r : ℝ) : EReal) * x.val, by
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hr0 : (0 : EReal) < ((r : ℝ) : EReal) :=
        EReal.coe_pos.mpr (NNReal.coe_pos.mpr hr.bot_lt)
      rcases eq_or_ne x.val ⊤ with hx_top | hx_ne_top
      · simp [hx_top, EReal.mul_top_of_pos hr0]
      · lift x.val to ℝ using ⟨hx_ne_top, x.bot_lt.ne'⟩ with rx
        rw [← EReal.coe_mul]
        exact EReal.bot_lt_coe ((r : ℝ) * rx)⟩

/-- Nonnegative scalar multiplication on `RealSupCompletion` agrees with `EReal` multiplication. -/
@[simp, grind =]
lemma val_smul (r : ℝ≥0) (x : RealSupCompletion) :
    (r • x).val = ((r : ℝ) : EReal) * x.val := rfl

/-- `Module ℝ≥0 RealSupCompletion` cone structure. -/
noncomputable instance instModuleNNReal : Module ℝ≥0 RealSupCompletion where
  one_smul x := RealSupCompletion.ext (by simp)
  mul_smul r s x := RealSupCompletion.ext (by
    rw [val_smul, val_smul, val_smul]
    have hmul : (((r * s : ℝ≥0) : ℝ) : EReal) = ((r : ℝ) : EReal) * ((s : ℝ) : EReal) := by
      rw [NNReal.coe_mul, EReal.coe_mul]
    rw [hmul, mul_assoc])
  smul_zero r := RealSupCompletion.ext (by simp)
  smul_add r x y := RealSupCompletion.ext (by
    rw [val_smul, val_add, val_add, val_smul, val_smul]
    exact EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr r.2) (EReal.coe_ne_top _)
      x.val y.val)
  add_smul r s x := RealSupCompletion.ext (by
    rw [val_smul, val_add, val_smul, val_smul]
    have hadd : (((r + s : ℝ≥0) : ℝ) : EReal) = ((r : ℝ) : EReal) + ((s : ℝ) : EReal) := by
      rw [NNReal.coe_add, EReal.coe_add]
    rw [hadd]
    exact EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr r.2) (EReal.coe_nonneg.mpr s.2))
  zero_smul x := RealSupCompletion.ext (by simp)

/-- Scalar multiplication by `r : ℝ≥0` is monotone on `RealSupCompletion`. -/
noncomputable instance instPosSMulMonoNNReal : PosSMulMono ℝ≥0 RealSupCompletion where
  smul_le_smul_of_nonneg_left r _ _ _ h := by
    rw [← val_le_val, val_smul, val_smul]
    exact mul_le_mul_of_nonneg_left (val_le_val.mpr h) (EReal.coe_nonneg.mpr r.2)

private lemma isAddUnit_iff_ne_top_aux (x : RealSupCompletion) : IsAddUnit x ↔ x.val ≠ ⊤ := by
  refine ⟨fun ⟨u, hu⟩ htop ↦ ?_, fun hne ↦ ?_⟩
  · have hsum : x.val + (u.neg : RealSupCompletion).val = 0 := by
      rw [← hu, ← val_add, AddUnits.val_neg, val_zero]
    rw [htop, EReal.top_add_of_ne_bot u.neg.bot_lt.ne'] at hsum
    exact EReal.top_ne_zero hsum
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, x.val = r := by
      lift x.val to ℝ using ⟨hne, x.bot_lt.ne'⟩ with r
      exact ⟨r, rfl⟩
    let y : RealSupCompletion := ⟨((-r : ℝ) : EReal), EReal.bot_lt_coe (-r)⟩
    refine isAddUnit_iff_exists.mpr ⟨y, RealSupCompletion.ext ?_, RealSupCompletion.ext ?_⟩
    · rw [val_add, val_zero, hr, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    · rw [val_add, val_zero, hr, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]

private lemma ereal_sSup_gt_bot {A : Set RealSupCompletion} (hA : A.Nonempty) :
    (⊥ : EReal) < sSup (RealSupCompletion.val '' A) := by
  obtain ⟨x, hx⟩ := hA
  exact x.bot_lt.trans_le (le_sSup ⟨x, hx, rfl⟩)

private lemma ereal_sInf_gt_bot {A : Set RealSupCompletion} (hA : BddBelow A) :
    (⊥ : EReal) < sInf (RealSupCompletion.val '' A) := by
  obtain ⟨l, hl⟩ := hA
  exact l.bot_lt.trans_le (le_sInf fun y ⟨x, hx, hy⟩ ↦ hy ▸ hl hx)

/-- `RealSupCompletion` $(-\infty, +\infty]$ is a sup-completion of $\mathbb{R}$. -/
noncomputable instance instIsSupCompletion : IsSupCompletion RealSupCompletion where
  isAddUnit_of_le {x a} hx hax := by
    rw [isAddUnit_iff_ne_top_aux] at hx ⊢
    intro htop
    exact hx (top_le_iff.mp (htop ▸ val_le_val.mpr hax))
  exists_isLUB_nonempty A hA := by
    refine ⟨⟨sSup (RealSupCompletion.val '' A), ereal_sSup_gt_bot hA⟩, ?_⟩
    exact IsLUB.of_image val_le_val (isLUB_sSup _)
  exists_isGLB_bddBelow A hA := by
    refine ⟨⟨sInf (RealSupCompletion.val '' A), ereal_sInf_gt_bot hA⟩, ?_⟩
    exact IsGLB.of_image val_le_val (isGLB_sInf _)
  isLUB_invertible_le a := by
    refine ⟨fun x hx ↦ hx.2, fun b hb ↦ ?_⟩
    by_cases ha : a.val = ⊤
    · rw [← val_le_val, ha]
      by_contra hlt
      have hb_ne : b.val ≠ ⊤ := fun h ↦ hlt (le_of_eq h.symm)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, b.val = r := by
        lift b.val to ℝ using ⟨hb_ne, b.bot_lt.ne'⟩ with r
        exact ⟨r, rfl⟩
      let c : RealSupCompletion := ⟨((r + 1 : ℝ) : EReal), EReal.bot_lt_coe _⟩
      have hc : IsAddUnit c := (isAddUnit_iff_ne_top_aux c).mpr (EReal.coe_ne_top _)
      have hca : c ≤ a := by
        rw [← val_le_val, ha]
        exact le_top
      have hcb : c ≤ b := hb ⟨hc, hca⟩
      rw [← val_le_val, hr] at hcb
      have hcr : r + 1 ≤ r := EReal.coe_le_coe_iff.mp hcb
      linarith
    · exact hb ⟨(isAddUnit_iff_ne_top_aux a).mpr ha, le_rfl⟩
  add_inf_of_isAddUnit {a b x} hx := by
    apply RealSupCompletion.ext
    rw [val_add, val_inf, val_inf, val_add, val_add]
    have hx_top : x.val ≠ ⊤ := (isAddUnit_iff_ne_top_aux x).mp hx
    lift x.val to ℝ using ⟨hx_top, x.bot_lt.ne'⟩ with rx
    rcases eq_or_ne a.val ⊤ with ha | ha <;> rcases eq_or_ne b.val ⊤ with hb | hb
    · simp [ha, hb]
    · lift b.val to ℝ using ⟨hb, b.bot_lt.ne'⟩ with rb
      simp [ha, EReal.top_add_of_ne_bot (EReal.coe_ne_bot rx),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot rb)]
    · lift a.val to ℝ using ⟨ha, a.bot_lt.ne'⟩ with ra
      simp [hb, ← EReal.coe_add]
    · lift a.val to ℝ using ⟨ha, a.bot_lt.ne'⟩ with ra
      lift b.val to ℝ using ⟨hb, b.bot_lt.ne'⟩ with rb
      change ((ra + min rx rb : ℝ) : EReal) = min ((ra + rx : ℝ) : EReal) ((ra + rb : ℝ) : EReal)
      rw [add_min ra rx rb]
      rcases le_total (ra + rx) (ra + rb) with h | h
      · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
      · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]
  isLUB_inf_of_isLUB_eq {A B s x} hA hB hsA hsB _ t ht := by
    have isLUB_inf_eq : ∀ {S : Set RealSupCompletion}, S.Nonempty → IsLUB S s →
        IsLUB ((· ⊓ x) '' S) (s ⊓ x) := by
      intro S hS hsS
      refine ⟨?_, fun u hu ↦ ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact inf_le_inf_right x (hsS.1 ha)
      · rcases le_total u (s ⊓ x) with h | h
        · rcases lt_or_ge x s with hxs | hsx
          · have hex : ∃ a ∈ S, x < a := by
              by_contra! hall
              exact hxs.not_ge (hsS.2 hall)
            obtain ⟨a, ha, hxa⟩ := hex
            have hax : a ⊓ x = x := inf_eq_right.mpr hxa.le
            have hxu : x ≤ u := hax ▸ hu ⟨a, ha, rfl⟩
            exact inf_le_right.trans hxu
          · have hs_le_u : s ≤ u := hsS.2 fun a ha ↦ by
              have hax : a ≤ s := hsS.1 ha
              have hax_le : a ≤ x := hax.trans hsx
              simpa [inf_eq_left.mpr hax_le] using hu ⟨a, ha, rfl⟩
            exact inf_le_left.trans hs_le_u
        · exact h
    have h1 := isLUB_inf_eq hA hsA
    rw [ht.unique h1]
    exact isLUB_inf_eq hB hsB

/-- Characterization of additive units in `RealSupCompletion`: `IsAddUnit x ↔ x.val ≠ ⊤`. -/
lemma isAddUnit_iff_ne_top (x : RealSupCompletion) : IsAddUnit x ↔ x.val ≠ ⊤ :=
  isAddUnit_iff_ne_top_aux x

/-- Canonical Riesz equivalence `ℝ ≃ InvertiblePart RealSupCompletion`. -/
noncomputable def invertiblePartEquiv : RieszEquiv ℝ (InvertiblePart RealSupCompletion) where
  toFun r := ⟨⟨(r : EReal), EReal.bot_lt_coe r⟩,
    (isAddUnit_iff_ne_top ⟨(r : EReal), EReal.bot_lt_coe r⟩).mpr (EReal.coe_ne_top r)⟩
  invFun x := x.val.val.toReal
  left_inv r := by simp
  right_inv x := by
    apply InvertiblePart.ext
    apply RealSupCompletion.ext
    have hne : x.val.val ≠ ⊤ := (isAddUnit_iff_ne_top x.val).mp x.isAddUnit
    exact EReal.coe_toReal hne x.val.bot_lt.ne'
  map_add' r₁ r₂ := by
    apply InvertiblePart.ext
    apply RealSupCompletion.ext
    simp [EReal.coe_add]
  map_smul' r x := by
    apply InvertiblePart.ext
    apply RealSupCompletion.ext
    let x₀ : InvertiblePart RealSupCompletion :=
      ⟨⟨(x : EReal), EReal.bot_lt_coe x⟩,
        (isAddUnit_iff_ne_top ⟨(x : EReal), EReal.bot_lt_coe x⟩).mpr (EReal.coe_ne_top x)⟩
    change ((r * x : ℝ) : EReal) = (r • x₀).val.val
    symm
    rcases le_total 0 r with hr | hr
    · rw [InvertiblePart.val_smul_of_nonneg hr, val_smul]
      change ((NNReal.mk r hr : ℝ) : EReal) * (x : EReal) = ((r * x : ℝ) : EReal)
      rw [NNReal.coe_mk, ← EReal.coe_mul]
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      have hneg := InvertiblePart.neg_smul_eq_neg_smul (-r) x₀
      rw [neg_neg] at hneg
      have hval : (-((-r) • x₀)).val.val = ((r * x : ℝ) : EReal) := by
        have hsum := InvertiblePart.val_add_neg ((-r) • x₀)
        have hsum_val := congrArg RealSupCompletion.val hsum
        rw [val_add, val_zero, InvertiblePart.val_smul_of_nonneg hnr, val_smul] at hsum_val
        change ((NNReal.mk (-r) hnr : ℝ) : EReal) * (x : EReal) +
            (-((-r) • x₀)).val.val = 0 at hsum_val
        rw [NNReal.coe_mk, ← EReal.coe_mul] at hsum_val
        have hne_top : (-((-r) • x₀)).val.val ≠ ⊤ :=
          (isAddUnit_iff_ne_top (-((-r) • x₀)).val).mp (-((-r) • x₀)).isAddUnit
        have hne_bot : (-((-r) • x₀)).val.val ≠ ⊥ := (-((-r) • x₀)).val.bot_lt.ne'
        lift (-((-r) • x₀)).val.val to ℝ using ⟨hne_top, hne_bot⟩ with y
        rw [← EReal.coe_add, EReal.coe_eq_zero] at hsum_val
        rw [EReal.coe_eq_coe_iff]
        linarith
      simpa [← hneg] using hval
  map_rel_iff' {a b} := by
    let ha : IsAddUnit (⟨(a : EReal), EReal.bot_lt_coe a⟩ : RealSupCompletion) :=
      (isAddUnit_iff_ne_top ⟨(a : EReal), EReal.bot_lt_coe a⟩).mpr (EReal.coe_ne_top a)
    let hb : IsAddUnit (⟨(b : EReal), EReal.bot_lt_coe b⟩ : RealSupCompletion) :=
      (isAddUnit_iff_ne_top ⟨(b : EReal), EReal.bot_lt_coe b⟩).mpr (EReal.coe_ne_top b)
    change (⟨⟨(a : EReal), EReal.bot_lt_coe a⟩, ha⟩ : InvertiblePart RealSupCompletion) ≤
      ⟨⟨(b : EReal), EReal.bot_lt_coe b⟩, hb⟩ ↔ a ≤ b
    rw [← InvertiblePart.val_le_val, ← val_le_val]
    exact EReal.coe_le_coe_iff

end RealSupCompletion

end Papers.arxiv_2306_06248
