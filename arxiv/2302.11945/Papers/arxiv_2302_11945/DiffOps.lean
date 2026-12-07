module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Papers.arxiv_2302_11945.Commutator

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth 2D Differential Operators and Second-Order ODE Derivative Reduction

This module builds the genuine 2D smooth partial-differential-operator algebra on any open subset
`U ⊆ ℝ × ℝ` together with the Section 2 second-order linear ODE derivative-reduction calculus.

## Main declarations

* `smoothAlgebra`, `vanishingIdeal`, `SmoothSection`, `SmoothSection.mk`: smooth functions `C^∞` on
  an open set `U ⊆ ℝ × ℝ` modulo equality on `U`, forming an `ℝ`-algebra.
* `SmoothSection.partialX`, `SmoothSection.partialY`, `SmoothSection.mulOp`: the partial derivative
  operators `∂_x`, `∂_y` and multiplication operators `M_g` in `Module.End ℝ (SmoothSection U)`,
  together with Schwarz commutativity `commute_partialX_partialY` and the Leibniz commutator
  identities `comm_partialX_mulOp`, `comm_partialY_mulOp`.
* `odeRedP`, `odeRedQ`, `iteratedDeriv_eq_odeRed`: smooth second-order ODE reduction
  $X'' + \lambda a(x) X = 0 \implies X^{(n)} = P_n X + Q_n X'$.
* `polyOdeRedP`, `polyOdeRedQ`, `iteratedDeriv_eq_polyOdeRed`: polynomial-coefficient specialization
  `P_n, Q_n : Polynomial ℝ` for $X'' + \lambda a(x) X = 0$ with `a : Polynomial ℝ`.

## Source correspondence

* Section 2 (lines 166–190) and Sections 3–4 differential-operator realizations of
  Marquette–Zhang–Zhang, `arXiv:2302.11945v2`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2302_11945

section SmoothSections

/-- The `ℝ`-subalgebra of functions `(ℝ × ℝ) → ℝ` that are `C^∞`-smooth on `U`. -/
@[expose] noncomputable def smoothAlgebra (U : Set (ℝ × ℝ)) : Subalgebra ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f U}
  mul_mem' := ContDiffOn.mul
  one_mem' := contDiffOn_const
  add_mem' := ContDiffOn.add
  zero_mem' := contDiffOn_const
  algebraMap_mem' _ := contDiffOn_const

/-- Membership in `smoothAlgebra U`. -/
theorem mem_smoothAlgebra_iff {U : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} :
    f ∈ smoothAlgebra U ↔ ContDiffOn ℝ ∞ f U :=
  Iff.rfl

/-- The ideal of smooth functions on `U` vanishing identically on `U`. -/
@[expose] noncomputable def vanishingIdeal (U : Set (ℝ × ℝ)) : Ideal (smoothAlgebra U) where
  carrier := {f | ∀ p ∈ U, f.1 p = 0}
  add_mem' {a b} ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' _ _ := rfl
  smul_mem' _ {x} hx p hp := by simp [hx p hp]

/-- The `ℝ`-algebra of smooth sections on `U : Set (ℝ × ℝ)`, defined as `smoothAlgebra U`
quotiented by `vanishingIdeal U`. -/
abbrev SmoothSection (U : Set (ℝ × ℝ)) : Type :=
  smoothAlgebra U ⧸ vanishingIdeal U

namespace SmoothSection

/-- Construct a `SmoothSection U` from a function `f : (ℝ × ℝ) → ℝ` smooth on `U`. -/
@[expose] noncomputable def mk (U : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) :
    SmoothSection U :=
  Ideal.Quotient.mk (vanishingIdeal U) ⟨f, hf⟩

/-- Two sections `mk U f hf` and `mk U g hg` are equal iff `f` and `g` agree pointwise on `U`. -/
theorem mk_eq_mk_iff {U : Set (ℝ × ℝ)} {f g : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    mk U f hf = mk U g hg ↔ ∀ p ∈ U, f p = g p := by
  rw [mk, mk, Ideal.Quotient.eq]
  change (∀ p ∈ U, (f - g) p = 0) ↔ ∀ p ∈ U, f p = g p
  simp [sub_eq_zero]

/-- Extensionality for `SmoothSection U`: `mk U f hf = mk U g hg` if `∀ p ∈ U, f p = g p`. -/
theorem mk_eq_of_eqOn {U : Set (ℝ × ℝ)} {f g : (ℝ × ℝ) → ℝ}
    {hf : ContDiffOn ℝ ∞ f U} {hg : ContDiffOn ℝ ∞ g U} (h : ∀ p ∈ U, f p = g p) :
    mk U f hf = mk U g hg :=
  (mk_eq_mk_iff hf hg).mpr h

@[simp]
theorem mk_add {U : Set (ℝ × ℝ)} {f g : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    mk U f hf + mk U g hg = mk U (f + g) (ContDiffOn.add hf hg) :=
  rfl

@[simp]
theorem mk_sub {U : Set (ℝ × ℝ)} {f g : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    mk U f hf - mk U g hg = mk U (f - g) (ContDiffOn.sub hf hg) :=
  rfl

@[simp]
theorem mk_neg {U : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    -mk U f hf = mk U (-f) (ContDiffOn.neg hf) :=
  rfl

@[simp]
theorem mk_mul {U : Set (ℝ × ℝ)} {f g : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    mk U f hf * mk U g hg = mk U (f * g) (ContDiffOn.mul hf hg) :=
  rfl

@[simp]
theorem mk_smul {U : Set (ℝ × ℝ)} (c : ℝ) {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    c • mk U f hf = mk U (fun p ↦ c * f p) (ContDiffOn.mul contDiffOn_const hf) := by
  change Ideal.Quotient.mk (vanishingIdeal U) (c • ⟨f, hf⟩) = _
  rw [Algebra.smul_def]
  rfl

theorem mk_const {U : Set (ℝ × ℝ)} (c : ℝ) :
    algebraMap ℝ (SmoothSection U) c = mk U (fun _ ↦ c) contDiffOn_const :=
  rfl

/-- Zero section as a `SmoothSection.mk` section. -/
theorem zero_eq_mk (U : Set (ℝ × ℝ)) :
    (0 : SmoothSection U) = mk U (fun _ ↦ 0) contDiffOn_const :=
  rfl

/-- Unit section as a `SmoothSection.mk` section. -/
theorem one_eq_mk (U : Set (ℝ × ℝ)) :
    (1 : SmoothSection U) = mk U (fun _ ↦ 1) contDiffOn_const :=
  rfl

/-- Induction principle on `SmoothSection U`. -/
theorem induction_on {U : Set (ℝ × ℝ)} {motive : SmoothSection U → Prop}
    (a : SmoothSection U)
    (hmk : ∀ (f : (ℝ × ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U), motive (mk U f hf)) :
    motive a := by
  rcases Ideal.Quotient.mk_surjective a with ⟨⟨f, hf⟩, rfl⟩
  exact hmk f hf

/-- Smoothness of a directional derivative on an open set `U`. -/
lemma contDiffOn_dirDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : (ℝ × ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ f p v) U := by
  intro p hp
  have hfAt : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) p := hfAt.fderiv_right (by simp)
  exact (hfd.clm_apply contDiffAt_const).contDiffWithinAt

private lemma dirDeriv_eqOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f g : (ℝ × ℝ) → ℝ}
    (h : ∀ p ∈ U, f p = g p) (v : ℝ × ℝ) :
    ∀ p ∈ U, fderiv ℝ f p v = fderiv ℝ g p v := by
  intro p hp
  have hev : f =ᶠ[𝓝 p] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hp, h⟩
  rw [hev.fderiv_eq]

/-- Directional derivative endomorphism along `v : ℝ × ℝ` on `SmoothSection U` for open `U`. -/
@[expose] noncomputable def dirDeriv (U : Set (ℝ × ℝ)) (hU : IsOpen U) (v : ℝ × ℝ) :
    Module.End ℝ (SmoothSection U) :=
  (Submodule.restrictScalars ℝ (vanishingIdeal U)).liftQ
    { toFun := fun f : smoothAlgebra U ↦
        mk U (fun p ↦ fderiv ℝ f.1 p v) (contDiffOn_dirDeriv hU f.2 v)
      map_add' := fun a b ↦ by
        refine mk_eq_of_eqOn fun p hp ↦ ?_
        have hdf : DifferentiableAt ℝ a.1 p :=
          ((a.2 p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
        have hdg : DifferentiableAt ℝ b.1 p :=
          ((b.2 p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
        change fderiv ℝ (a.1 + b.1) p v = fderiv ℝ a.1 p v + fderiv ℝ b.1 p v
        rw [fderiv_add hdf hdg, add_apply]
      map_smul' := fun c a ↦ by
        refine mk_eq_of_eqOn fun p hp ↦ ?_
        have hdf : DifferentiableAt ℝ a.1 p :=
          ((a.2 p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
        change fderiv ℝ (fun q ↦ c * a.1 q) p v = c * fderiv ℝ a.1 p v
        rw [fderiv_const_mul hdf, smul_apply, smul_eq_mul] }
    (fun a ha ↦ by
      change ∀ p ∈ U, a.1 p = 0 at ha
      change mk U (fun p ↦ fderiv ℝ a.1 p v) (contDiffOn_dirDeriv hU a.2 v) =
        mk U (fun _ ↦ 0) contDiffOn_const
      refine mk_eq_of_eqOn (fun p hp ↦ ?_)
      have hz := dirDeriv_eqOn hU ha v p hp
      simpa using hz)

@[simp]
theorem dirDeriv_mk {U : Set (ℝ × ℝ)} (hU : IsOpen U) (v : ℝ × ℝ)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    dirDeriv U hU v (mk U f hf) =
      mk U (fun p ↦ fderiv ℝ f p v) (contDiffOn_dirDeriv hU hf v) :=
  rfl

/-- Partial derivative `∂_x` on `SmoothSection U`. -/
@[expose] noncomputable def partialX (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    Module.End ℝ (SmoothSection U) :=
  dirDeriv U hU (1, 0)

/-- Partial derivative `∂_y` on `SmoothSection U`. -/
@[expose] noncomputable def partialY (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    Module.End ℝ (SmoothSection U) :=
  dirDeriv U hU (0, 1)

/-- Multiplication operator `M_g : ψ ↦ g * ψ` on `SmoothSection U`. -/
@[expose] noncomputable def mulOp {U : Set (ℝ × ℝ)} (g : SmoothSection U) :
    Module.End ℝ (SmoothSection U) :=
  LinearMap.mulLeft ℝ g

/-- Unfolding lemma for `partialX`. -/
theorem partialX_def (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    partialX U hU = dirDeriv U hU (1, 0) :=
  rfl

/-- Unfolding lemma for `partialY`. -/
theorem partialY_def (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    partialY U hU = dirDeriv U hU (0, 1) :=
  rfl

/-- Unfolding lemma for `mulOp`. -/
@[simp]
theorem mulOp_apply {U : Set (ℝ × ℝ)} (g ψ : SmoothSection U) :
    mulOp g ψ = g * ψ :=
  rfl

@[simp]
theorem mulOp_add {U : Set (ℝ × ℝ)} (g₁ g₂ : SmoothSection U) :
    mulOp (g₁ + g₂) = mulOp g₁ + mulOp g₂ :=
  LinearMap.ext fun ψ ↦ add_mul g₁ g₂ ψ

@[simp]
theorem mulOp_sub {U : Set (ℝ × ℝ)} (g₁ g₂ : SmoothSection U) :
    mulOp (g₁ - g₂) = mulOp g₁ - mulOp g₂ :=
  LinearMap.ext fun ψ ↦ sub_mul g₁ g₂ ψ

@[simp]
theorem mulOp_neg {U : Set (ℝ × ℝ)} (g : SmoothSection U) :
    mulOp (-g) = -mulOp g :=
  LinearMap.ext fun ψ ↦ neg_mul g ψ

@[simp]
theorem mulOp_smul {U : Set (ℝ × ℝ)} (c : ℝ) (g : SmoothSection U) :
    mulOp (c • g) = c • mulOp g :=
  LinearMap.ext fun ψ ↦ smul_mul_assoc c g ψ

@[simp]
theorem mulOp_one {U : Set (ℝ × ℝ)} : mulOp (1 : SmoothSection U) = 1 :=
  LinearMap.ext fun ψ ↦ one_mul ψ

@[simp]
theorem mulOp_zero {U : Set (ℝ × ℝ)} : mulOp (0 : SmoothSection U) = 0 :=
  LinearMap.ext fun ψ ↦ zero_mul ψ

theorem mulOp_mul {U : Set (ℝ × ℝ)} (g₁ g₂ : SmoothSection U) :
    mulOp (g₁ * g₂) = mulOp g₁ * mulOp g₂ :=
  LinearMap.ext fun ψ ↦ mul_assoc g₁ g₂ ψ

@[simp]
theorem mulOp_const {U : Set (ℝ × ℝ)} (c : ℝ) :
    mulOp (algebraMap ℝ (SmoothSection U) c) = c • (1 : Module.End ℝ (SmoothSection U)) :=
  LinearMap.ext fun ψ ↦ (Algebra.smul_def c ψ).symm

theorem commute_mulOp {U : Set (ℝ × ℝ)} (g₁ g₂ : SmoothSection U) :
    Commute (mulOp g₁) (mulOp g₂) := by
  rw [Commute, SemiconjBy, ← mulOp_mul, ← mulOp_mul, mul_comm]

theorem dirDeriv_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) (v : ℝ × ℝ) (g ψ : SmoothSection U) :
    dirDeriv U hU v (g * ψ) = dirDeriv U hU v g * ψ + g * dirDeriv U hU v ψ := by
  induction g using induction_on with | hmk f₁ hf₁ =>
  induction ψ using induction_on with | hmk f₂ hf₂ =>
  simp only [mk_mul, dirDeriv_mk, mk_add]
  refine mk_eq_of_eqOn fun p hp ↦ ?_
  have hd1 : DifferentiableAt ℝ f₁ p :=
    ((hf₁ p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ f₂ p :=
    ((hf₂ p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  change fderiv ℝ (f₁ * f₂) p v = fderiv ℝ f₁ p v * f₂ p + f₁ p * fderiv ℝ f₂ p v
  rw [fderiv_mul hd1 hd2, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem partialX_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g ψ : SmoothSection U) :
    partialX U hU (g * ψ) = partialX U hU g * ψ + g * partialX U hU ψ :=
  dirDeriv_mul hU (1, 0) g ψ

theorem partialY_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g ψ : SmoothSection U) :
    partialY U hU (g * ψ) = partialY U hU g * ψ + g * partialY U hU ψ :=
  dirDeriv_mul hU (0, 1) g ψ

@[simp]
theorem dirDeriv_const {U : Set (ℝ × ℝ)} (hU : IsOpen U) (v : ℝ × ℝ) (c : ℝ) :
    dirDeriv U hU v (algebraMap ℝ (SmoothSection U) c) = 0 := by
  rw [mk_const, dirDeriv_mk]
  refine mk_eq_of_eqOn fun p _ ↦ ?_
  simp

@[simp]
theorem partialX_const {U : Set (ℝ × ℝ)} (hU : IsOpen U) (c : ℝ) :
    partialX U hU (algebraMap ℝ (SmoothSection U) c) = 0 :=
  dirDeriv_const hU (1, 0) c

@[simp]
theorem partialY_const {U : Set (ℝ × ℝ)} (hU : IsOpen U) (c : ℝ) :
    partialY U hU (algebraMap ℝ (SmoothSection U) c) = 0 :=
  dirDeriv_const hU (0, 1) c

/-- Schwarz symmetry of directional derivatives on `SmoothSection U`. -/
theorem commute_dirDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) (v w : ℝ × ℝ) :
    Commute (dirDeriv U hU v) (dirDeriv U hU w) := by
  rw [Commute, SemiconjBy]
  refine LinearMap.ext fun ψ ↦ ?_
  induction ψ using induction_on with | hmk f hf =>
  simp only [mul_apply_eq_comp, dirDeriv_mk]
  refine mk_eq_of_eqOn fun p hp ↦ ?_
  have hfAt : ContDiffAt ℝ ∞ f p := (hf p hp).contDiffAt (hU.mem_nhds hp)
  have hsym : IsSymmSndFDerivAt ℝ f p := hfAt.isSymmSndFDerivAt (by simp)
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) p := hfAt.fderiv_right (by simp)
  have hd_diff : DifferentiableAt ℝ (fderiv ℝ f) p := hdf.differentiableAt (by simp)
  have hclm1 : fderiv ℝ (fun q ↦ fderiv ℝ f q w) p v = (fderiv ℝ (fderiv ℝ f) p v) w := by
    have hcomp := (hd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
    have heq : (fun q ↦ fderiv ℝ f q w) = (fun q ↦ (fderiv ℝ f q) w) := rfl
    rw [heq, hcomp]
    simp
  have hclm2 : fderiv ℝ (fun q ↦ fderiv ℝ f q v) p w = (fderiv ℝ (fderiv ℝ f) p w) v := by
    have hcomp := (hd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
    have heq : (fun q ↦ fderiv ℝ f q v) = (fun q ↦ (fderiv ℝ f q) v) := rfl
    rw [heq, hcomp]
    simp
  rw [hclm1, hclm2, hsym v w]

/-- Schwarz symmetry `[∂_x, ∂_y] = 0` in `Module.End ℝ (SmoothSection U)`. -/
theorem commute_partialX_partialY (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    Commute (partialX U hU) (partialY U hU) :=
  commute_dirDeriv hU (1, 0) (0, 1)

/-- Operator commutator `[∂_x, M_g] = M_{∂_x g}` in `Module.End ℝ (SmoothSection U)`. -/
theorem comm_partialX_mulOp {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (partialX U hU) (mulOp g) = mulOp (partialX U hU g) := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [comm_def, LinearMap.sub_apply, mul_apply_eq_comp, mulOp_apply, partialX_mul]
  abel

/-- Operator commutator `[∂_y, M_g] = M_{∂_y g}` in `Module.End ℝ (SmoothSection U)`. -/
theorem comm_partialY_mulOp {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (partialY U hU) (mulOp g) = mulOp (partialY U hU g) := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [comm_def, LinearMap.sub_apply, mul_apply_eq_comp, mulOp_apply, partialY_mul]
  abel

theorem comm_mulOp_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (mulOp g) (partialX U hU) = -mulOp (partialX U hU g) := by
  rw [comm_antisymm, comm_partialX_mulOp]

theorem comm_mulOp_partialY {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (mulOp g) (partialY U hU) = -mulOp (partialY U hU g) := by
  rw [comm_antisymm, comm_partialY_mulOp]

theorem comm_partialX_sq_mulOp {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (partialX U hU ^ 2) (mulOp g) =
      (2 : ℝ) • (mulOp (partialX U hU g) * partialX U hU) +
        mulOp (partialX U hU (partialX U hU g)) := by
  rw [sq, comm_mul_left, comm_partialX_mulOp]
  have h1 : partialX U hU * mulOp (partialX U hU g) =
      mulOp (partialX U hU g) * partialX U hU + mulOp (partialX U hU (partialX U hU g)) := by
    rw [← comm_partialX_mulOp hU (partialX U hU g), comm_def]
    abel
  rw [h1, two_smul]
  abel

theorem comm_partialY_sq_mulOp {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (partialY U hU ^ 2) (mulOp g) =
      (2 : ℝ) • (mulOp (partialY U hU g) * partialY U hU) +
        mulOp (partialY U hU (partialY U hU g)) := by
  rw [sq, comm_mul_left, comm_partialY_mulOp]
  have h1 : partialY U hU * mulOp (partialY U hU g) =
      mulOp (partialY U hU g) * partialY U hU + mulOp (partialY U hU (partialY U hU g)) := by
    rw [← comm_partialY_mulOp hU (partialY U hU g), comm_def]
    abel
  rw [h1, two_smul]
  abel

theorem comm_partialX_mul_partialY_mulOp {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (partialX U hU * partialY U hU) (mulOp g) =
      mulOp (partialX U hU g) * partialY U hU + mulOp (partialY U hU g) * partialX U hU +
        mulOp (partialX U hU (partialY U hU g)) := by
  rw [comm_mul_left, comm_partialY_mulOp, comm_partialX_mulOp]
  have h1 : partialX U hU * mulOp (partialY U hU g) =
      mulOp (partialY U hU g) * partialX U hU + mulOp (partialX U hU (partialY U hU g)) := by
    rw [← comm_partialX_mulOp hU (partialY U hU g), comm_def]
    abel
  rw [h1]
  abel

/-- The 2D Euclidean Laplacian `∂_x^2 + ∂_y^2` on `SmoothSection U`. -/
@[expose] noncomputable def laplacian (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    Module.End ℝ (SmoothSection U) :=
  partialX U hU ^ 2 + partialY U hU ^ 2

/-- Unfolding lemma for `laplacian`. -/
theorem laplacian_def (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    laplacian U hU = partialX U hU ^ 2 + partialY U hU ^ 2 :=
  rfl

theorem commute_partialX_laplacian {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    Commute (partialX U hU) (laplacian U hU) :=
  ((Commute.refl (partialX U hU)).pow_right 2).add_right
    ((commute_partialX_partialY U hU).pow_right 2)

theorem commute_partialY_laplacian {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    Commute (partialY U hU) (laplacian U hU) :=
  ((commute_partialX_partialY U hU).symm.pow_right 2).add_right
    ((Commute.refl (partialY U hU)).pow_right 2)

theorem comm_laplacian_mulOp {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : SmoothSection U) :
    comm (laplacian U hU) (mulOp g) =
      (2 : ℝ) • (mulOp (partialX U hU g) * partialX U hU +
        mulOp (partialY U hU g) * partialY U hU) +
        mulOp (laplacian U hU g) := by
  rw [laplacian_def, comm_add_left, comm_partialX_sq_mulOp, comm_partialY_sq_mulOp,
    LinearMap.add_apply, sq, sq, mul_apply_eq_comp, mul_apply_eq_comp, mulOp_add, smul_add]
  abel

/-- Pointwise Schwarz symmetry `∂_y (∂_x ψ) = ∂_x (∂_y ψ)` on `SmoothSection U`. -/
theorem partialY_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U) (ψ : SmoothSection U) :
    partialY U hU (partialX U hU ψ) = partialX U hU (partialY U hU ψ) := by
  have h := (commute_partialX_partialY U hU).symm.eq
  exact congr_fun (congr_arg DFunLike.coe h) ψ

/-- Smoothness of `p ↦ φ p.1` on `U` when `φ` is `C^∞` at `p.1` for all `p ∈ U`. -/
lemma contDiffOn_comp_fst {U : Set (ℝ × ℝ)} {φ : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.1) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.1) U := fun p hp ↦
  ((hφ p hp).comp p contDiff_fst.contDiffAt).contDiffWithinAt

/-- Smoothness of `p ↦ φ p.2` on `U` when `φ` is `C^∞` at `p.2` for all `p ∈ U`. -/
lemma contDiffOn_comp_snd {U : Set (ℝ × ℝ)} {φ : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.2) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ φ p.2) U := fun p hp ↦
  ((hφ p hp).comp p contDiff_snd.contDiffAt).contDiffWithinAt

/-- Lift a 1D function `φ : ℝ → ℝ` (smooth at `p.1` for all `p ∈ U`) to `SmoothSection U`
via `p ↦ φ p.1`. -/
@[expose] noncomputable def liftX (U : Set (ℝ × ℝ)) (φ : ℝ → ℝ)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.1) : SmoothSection U :=
  mk U (fun p ↦ φ p.1) (contDiffOn_comp_fst hφ)

/-- Lift a 1D function `φ : ℝ → ℝ` (smooth at `p.2` for all `p ∈ U`) to `SmoothSection U`
via `p ↦ φ p.2`. -/
@[expose] noncomputable def liftY (U : Set (ℝ × ℝ)) (φ : ℝ → ℝ)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.2) : SmoothSection U :=
  mk U (fun p ↦ φ p.2) (contDiffOn_comp_snd hφ)

/-- Unfolding lemma for `liftX`. -/
theorem liftX_def (U : Set (ℝ × ℝ)) (φ : ℝ → ℝ)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.1) :
    liftX U φ hφ = mk U (fun p ↦ φ p.1) (contDiffOn_comp_fst hφ) :=
  rfl

/-- Unfolding lemma for `liftY`. -/
theorem liftY_def (U : Set (ℝ × ℝ)) (φ : ℝ → ℝ)
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.2) :
    liftY U φ hφ = mk U (fun p ↦ φ p.2) (contDiffOn_comp_snd hφ) :=
  rfl

theorem liftX_eq_of_eqOn {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    {h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.1} {h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.1}
    (h : ∀ p ∈ U, φ₁ p.1 = φ₂ p.1) : liftX U φ₁ h₁ = liftX U φ₂ h₂ :=
  mk_eq_of_eqOn h

theorem liftY_eq_of_eqOn {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    {h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.2} {h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.2}
    (h : ∀ p ∈ U, φ₁ p.2 = φ₂ p.2) : liftY U φ₁ h₁ = liftY U φ₂ h₂ :=
  mk_eq_of_eqOn h

theorem liftX_add {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.1) (h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.1) :
    liftX U φ₁ h₁ + liftX U φ₂ h₂ =
      liftX U (fun x ↦ φ₁ x + φ₂ x) (fun p hp ↦ (h₁ p hp).add (h₂ p hp)) :=
  rfl

theorem liftX_sub {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.1) (h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.1) :
    liftX U φ₁ h₁ - liftX U φ₂ h₂ =
      liftX U (fun x ↦ φ₁ x - φ₂ x) (fun p hp ↦ (h₁ p hp).sub (h₂ p hp)) :=
  rfl

theorem liftX_mul {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.1) (h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.1) :
    liftX U φ₁ h₁ * liftX U φ₂ h₂ =
      liftX U (fun x ↦ φ₁ x * φ₂ x) (fun p hp ↦ (h₁ p hp).mul (h₂ p hp)) :=
  rfl

theorem liftX_smul {U : Set (ℝ × ℝ)} (c : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.1) :
    c • liftX U φ hφ =
      liftX U (fun x ↦ c * φ x) (fun p hp ↦ contDiffAt_const.mul (hφ p hp)) :=
  mk_smul c (contDiffOn_comp_fst hφ)

theorem liftY_add {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.2) (h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.2) :
    liftY U φ₁ h₁ + liftY U φ₂ h₂ =
      liftY U (fun y ↦ φ₁ y + φ₂ y) (fun p hp ↦ (h₁ p hp).add (h₂ p hp)) :=
  rfl

theorem liftY_sub {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.2) (h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.2) :
    liftY U φ₁ h₁ - liftY U φ₂ h₂ =
      liftY U (fun y ↦ φ₁ y - φ₂ y) (fun p hp ↦ (h₁ p hp).sub (h₂ p hp)) :=
  rfl

theorem liftY_mul {U : Set (ℝ × ℝ)} {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₁ p.2) (h₂ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ₂ p.2) :
    liftY U φ₁ h₁ * liftY U φ₂ h₂ =
      liftY U (fun y ↦ φ₁ y * φ₂ y) (fun p hp ↦ (h₁ p hp).mul (h₂ p hp)) :=
  rfl

theorem liftY_smul {U : Set (ℝ × ℝ)} (c : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.2) :
    c • liftY U φ hφ =
      liftY U (fun y ↦ c * φ y) (fun p hp ↦ contDiffAt_const.mul (hφ p hp)) :=
  mk_smul c (contDiffOn_comp_snd hφ)

/-- Partial derivative `∂_x` of `liftX U φ hφ` given a smooth derivative `φ'`. -/
theorem partialX_liftX_of_hasDerivAt {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ φ' : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.1) (hφ' : ∀ p ∈ U, ContDiffAt ℝ ∞ φ' p.1)
    (hd : ∀ p ∈ U, HasDerivAt φ (φ' p.1) p.1) :
    partialX U hU (liftX U φ hφ) = liftX U φ' hφ' := by
  rw [partialX_def, liftX, liftX, dirDeriv_mk]
  refine mk_eq_of_eqOn fun p hp ↦ ?_
  have hcomp := (hd p hp).hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change fderiv ℝ (φ ∘ Prod.fst) p (1, 0) = φ' p.1
  rw [hcomp.fderiv]
  simp

/-- Partial derivative `∂_y` annihilates `liftX U φ hφ`. -/
@[simp]
theorem partialY_liftX {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.1) :
    partialY U hU (liftX U φ hφ) = 0 := by
  rw [partialY_def, liftX, dirDeriv_mk]
  refine mk_eq_of_eqOn fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ φ p.1 := (hφ p hp).differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change fderiv ℝ (φ ∘ Prod.fst) p (0, 1) = 0
  rw [hcomp.fderiv]
  simp

/-- Partial derivative `∂_x` annihilates `liftY U φ hφ`. -/
@[simp]
theorem partialX_liftY {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.2) :
    partialX U hU (liftY U φ hφ) = 0 := by
  rw [partialX_def, liftY, dirDeriv_mk]
  refine mk_eq_of_eqOn fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ φ p.2 := (hφ p hp).differentiableAt (by simp)
  have hcomp := hd.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change fderiv ℝ (φ ∘ Prod.snd) p (1, 0) = 0
  rw [hcomp.fderiv]
  simp

/-- Partial derivative `∂_y` of `liftY U φ hφ` given a smooth derivative `φ'`. -/
theorem partialY_liftY_of_hasDerivAt {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ φ' : ℝ → ℝ}
    (hφ : ∀ p ∈ U, ContDiffAt ℝ ∞ φ p.2) (hφ' : ∀ p ∈ U, ContDiffAt ℝ ∞ φ' p.2)
    (hd : ∀ p ∈ U, HasDerivAt φ (φ' p.2) p.2) :
    partialY U hU (liftY U φ hφ) = liftY U φ' hφ' := by
  rw [partialY_def, liftY, liftY, dirDeriv_mk]
  refine mk_eq_of_eqOn fun p hp ↦ ?_
  have hcomp := (hd p hp).hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change fderiv ℝ (φ ∘ Prod.snd) p (0, 1) = φ' p.2
  rw [hcomp.fderiv]
  simp

/-- First coordinate section `x : SmoothSection U`. -/
@[expose] noncomputable def coordX (U : Set (ℝ × ℝ)) : SmoothSection U :=
  liftX U id (fun _ _ ↦ contDiffAt_id)

/-- Second coordinate section `y : SmoothSection U`. -/
@[expose] noncomputable def coordY (U : Set (ℝ × ℝ)) : SmoothSection U :=
  liftY U id (fun _ _ ↦ contDiffAt_id)

/-- Unfolding lemma for `coordX`. -/
theorem coordX_def (U : Set (ℝ × ℝ)) :
    coordX U = liftX U id (fun _ _ ↦ contDiffAt_id) :=
  rfl

/-- Unfolding lemma for `coordY`. -/
theorem coordY_def (U : Set (ℝ × ℝ)) :
    coordY U = liftY U id (fun _ _ ↦ contDiffAt_id) :=
  rfl

/-- `coordX U` as a `SmoothSection.mk` section. -/
theorem coordX_eq_mk (U : Set (ℝ × ℝ)) :
    coordX U = mk U Prod.fst contDiff_fst.contDiffOn :=
  rfl

/-- `coordY U` as a `SmoothSection.mk` section. -/
theorem coordY_eq_mk (U : Set (ℝ × ℝ)) :
    coordY U = mk U Prod.snd contDiff_snd.contDiffOn :=
  rfl

@[simp]
theorem partialX_coordX {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    partialX U hU (coordX U) = 1 := by
  rw [coordX, partialX_liftX_of_hasDerivAt hU _ (fun _ _ ↦ contDiffAt_const)
    (fun p _ ↦ hasDerivAt_id p.1)]
  rfl

@[simp]
theorem partialY_coordX {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    partialY U hU (coordX U) = 0 :=
  partialY_liftX hU _

@[simp]
theorem partialX_coordY {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    partialX U hU (coordY U) = 0 :=
  partialX_liftY hU _

@[simp]
theorem partialY_coordY {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    partialY U hU (coordY U) = 1 := by
  rw [coordY, partialY_liftY_of_hasDerivAt hU _ (fun _ _ ↦ contDiffAt_const)
    (fun p _ ↦ hasDerivAt_id p.2)]
  rfl

end SmoothSection

end SmoothSections

/-! ### Section 2 second-order linear ODE derivative reduction -/

section ODEReduction

mutual
  /-- Coefficient function `P_n(x)` in the Section 2 reduction
  $X^{(n)} = P_n X + Q_n X'$ for $X'' + \lambda a(x) X = 0$. -/
  noncomputable def odeRedP (a : ℝ → ℝ) (lam : ℝ) : ℕ → ℝ → ℝ
    | 0, _ => 1
    | n + 1, x => deriv (odeRedP a lam n) x - lam * a x * odeRedQ a lam n x

  /-- Coefficient function `Q_n(x)` in the Section 2 reduction
  $X^{(n)} = P_n X + Q_n X'$ for $X'' + \lambda a(x) X = 0$. -/
  noncomputable def odeRedQ (a : ℝ → ℝ) (lam : ℝ) : ℕ → ℝ → ℝ
    | 0, _ => 0
    | n + 1, x => odeRedP a lam n x + deriv (odeRedQ a lam n) x
end

private lemma odeRedPQ_contDiff {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (lam : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (odeRedP a lam n) ∧ ContDiff ℝ ∞ (odeRedQ a lam n) := by
  induction n with
  | zero => exact ⟨contDiff_const, contDiff_const⟩
  | succ n ih =>
    have hdp : ContDiff ℝ ∞ (deriv (odeRedP a lam n)) := ih.1.deriv'
    have hdq : ContDiff ℝ ∞ (deriv (odeRedQ a lam n)) := ih.2.deriv'
    exact ⟨hdp.sub ((contDiff_const.mul ha).mul ih.2), ih.1.add hdq⟩

/-- Derivative reduction for smooth solutions of $X''(x) + \lambda a(x) X(x) = 0$: for every
`n : ℕ`, `iteratedDeriv n X x = odeRedP a lam n x * X x + odeRedQ a lam n x * deriv X x`. -/
theorem iteratedDeriv_eq_odeRed {a X : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hX : ContDiff ℝ ∞ X)
    (lam : ℝ) (hode : ∀ x : ℝ, deriv (deriv X) x + lam * a x * X x = 0) (n : ℕ) (x : ℝ) :
    iteratedDeriv n X x = odeRedP a lam n x * X x + odeRedQ a lam n x * deriv X x := by
  induction n generalizing x with
  | zero => simp [odeRedP, odeRedQ]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n X =
        fun y ↦ odeRedP a lam n y * X y + odeRedQ a lam n y * deriv X y :=
      funext ih
    rw [hfun]
    have hpDiff : DifferentiableAt ℝ (odeRedP a lam n) x :=
      (odeRedPQ_contDiff ha lam n).1.differentiable (by simp) x
    have hqDiff : DifferentiableAt ℝ (odeRedQ a lam n) x :=
      (odeRedPQ_contDiff ha lam n).2.differentiable (by simp) x
    have hXDiff : DifferentiableAt ℝ X x := hX.differentiable (by simp) x
    have hX'Diff : DifferentiableAt ℝ (deriv X) x :=
      ((hX.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).deriv' (n := 1)).differentiable (by simp) x
    have hd1 : HasDerivAt (fun y ↦ odeRedP a lam n y * X y)
        (deriv (odeRedP a lam n) x * X x + odeRedP a lam n x * deriv X x) x :=
      hpDiff.hasDerivAt.mul hXDiff.hasDerivAt
    have hd2 : HasDerivAt (fun y ↦ odeRedQ a lam n y * deriv X y)
        (deriv (odeRedQ a lam n) x * deriv X x + odeRedQ a lam n x * deriv (deriv X) x) x :=
      hqDiff.hasDerivAt.mul hX'Diff.hasDerivAt
    have hadd : HasDerivAt (fun y ↦ odeRedP a lam n y * X y + odeRedQ a lam n y * deriv X y)
        ((deriv (odeRedP a lam n) x * X x + odeRedP a lam n x * deriv X x) +
          (deriv (odeRedQ a lam n) x * deriv X x + odeRedQ a lam n x * deriv (deriv X) x)) x :=
      hd1.add hd2
    rw [hadd.deriv]
    have hX'' : deriv (deriv X) x = -(lam * a x * X x) := by linarith [hode x]
    rw [hX'', odeRedP, odeRedQ]
    ring

/-- Separable 2D higher-derivative reduction (Section 2, line 171):
$X^{(n)}(x) Y(y) = P_n(x) X(x) Y(y) + Q_n(x) X'(x) Y(y)$. -/
theorem iteratedDeriv_mul_eq_odeRed {a X Y : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hX : ContDiff ℝ ∞ X)
    (lam : ℝ) (hode : ∀ x : ℝ, deriv (deriv X) x + lam * a x * X x = 0) (n : ℕ) (x y : ℝ) :
    iteratedDeriv n X x * Y y =
      odeRedP a lam n x * (X x * Y y) + odeRedQ a lam n x * (deriv X x * Y y) := by
  rw [iteratedDeriv_eq_odeRed ha hX lam hode n x]
  ring

mutual
  /-- Polynomial coefficient `P_n : Polynomial ℝ` in the reduction of
  $X'' + \lambda a(x) X = 0$ when `a : Polynomial ℝ`. -/
  noncomputable def polyOdeRedP (a : Polynomial ℝ) (lam : ℝ) : ℕ → Polynomial ℝ
    | 0 => 1
    | n + 1 => Polynomial.derivative (polyOdeRedP a lam n) - lam • a * polyOdeRedQ a lam n

  /-- Polynomial coefficient `Q_n : Polynomial ℝ` in the reduction of
  $X'' + \lambda a(x) X = 0$ when `a : Polynomial ℝ`. -/
  noncomputable def polyOdeRedQ (a : Polynomial ℝ) (lam : ℝ) : ℕ → Polynomial ℝ
    | 0 => 0
    | n + 1 => polyOdeRedP a lam n + Polynomial.derivative (polyOdeRedQ a lam n)
end

private lemma polyOdeRed_eval_eq (a : Polynomial ℝ) (lam : ℝ) (n : ℕ) :
    (fun x ↦ (polyOdeRedP a lam n).eval x) = odeRedP (fun x ↦ a.eval x) lam n ∧
      (fun x ↦ (polyOdeRedQ a lam n).eval x) = odeRedQ (fun x ↦ a.eval x) lam n := by
  induction n with
  | zero =>
    constructor <;> ext x <;> simp [polyOdeRedP, polyOdeRedQ, odeRedP, odeRedQ]
  | succ n ih =>
    have hdp : deriv (odeRedP (fun x ↦ a.eval x) lam n) =
        fun x ↦ (Polynomial.derivative (polyOdeRedP a lam n)).eval x := by
      ext x
      rw [← ih.1]
      exact (Polynomial.hasDerivAt (polyOdeRedP a lam n) x).deriv
    have hdq : deriv (odeRedQ (fun x ↦ a.eval x) lam n) =
        fun x ↦ (Polynomial.derivative (polyOdeRedQ a lam n)).eval x := by
      ext x
      rw [← ih.2]
      exact (Polynomial.hasDerivAt (polyOdeRedQ a lam n) x).deriv
    constructor
    · ext x
      simp only [polyOdeRedP, odeRedP, Polynomial.eval_sub, Polynomial.eval_mul, hdp,
        Polynomial.smul_eq_C_mul, Polynomial.eval_C]
      rw [← ih.2]
    · ext x
      simp only [polyOdeRedQ, odeRedQ, Polynomial.eval_add, hdq]
      rw [← ih.1]

/-- Polynomial specialization of `iteratedDeriv_eq_odeRed`: when `a : Polynomial ℝ`, every higher
derivative `iteratedDeriv n X x` is a polynomial combination of `X x` and `deriv X x`. -/
theorem iteratedDeriv_eq_polyOdeRed {a : Polynomial ℝ} {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (lam : ℝ) (hode : ∀ x : ℝ, deriv (deriv X) x + lam * a.eval x * X x = 0) (n : ℕ) (x : ℝ) :
    iteratedDeriv n X x =
      (polyOdeRedP a lam n).eval x * X x + (polyOdeRedQ a lam n).eval x * deriv X x := by
  have ha : ContDiff ℝ ∞ (fun y ↦ a.eval y) := by
    simpa using (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) a ∞ :
      ContDiff ℝ ∞ (fun y : ℝ ↦ Polynomial.aeval y a))
  have hred := iteratedDeriv_eq_odeRed ha hX lam hode n x
  have hev := polyOdeRed_eval_eq a lam n
  rw [← congr_fun hev.1 x, ← congr_fun hev.2 x] at hred
  exact hred

end ODEReduction

end Papers.arxiv_2302_11945
