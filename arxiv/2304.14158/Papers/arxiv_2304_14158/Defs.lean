module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Dissipation and the
   information content of the deviation from hamiltonian dynamics", arXiv:2304.14158,
   https://arxiv.org/abs/2304.14158, DOI: https://doi.org/10.56082/annalsarscimath.2023.1-2.366.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.List.TFAE
public import PaperLib.Analysis.Convex.SymplecticBipotential

/-!
# Core Definitions for Dissipative Hamiltonian Dynamics and Bipotentials

Shared structures and definitions for Marius Buliga, *Dissipation and the information content of
the deviation from hamiltonian dynamics* (`arXiv:2304.14158v2`, Version: 27.04.2023).

## Main declarations

* `Papers.arxiv_2304_14158.IsTopDualPair`, `Papers.arxiv_2304_14158.dualitySymplecticForm`,
  `Papers.arxiv_2304_14158.partialT`, `Papers.arxiv_2304_14158.partialP`,
  `Papers.arxiv_2304_14158.partialQ`, `Papers.arxiv_2304_14158.symplecticGradient`,
  `Papers.arxiv_2304_14158.IsHamiltonianCurve`: Section 1 duality and Hamiltonian definitions.
* `Papers.arxiv_2304_14158.maxLikelihood`, `Papers.arxiv_2304_14158.infoContent3`,
  `Papers.arxiv_2304_14158.IsLikelihood`, `Papers.arxiv_2304_14158.IsTemperedLikelihood`,
  `Papers.arxiv_2304_14158.leftSubgradient`, `Papers.arxiv_2304_14158.leftPolar`,
  `Papers.arxiv_2304_14158.rightSubgradient`, `Papers.arxiv_2304_14158.rightPolar`,
  `Papers.arxiv_2304_14158.sepRightLikelihood`, `Papers.arxiv_2304_14158.sepLeftLikelihood`,
  `Papers.arxiv_2304_14158.separableBipotential`, `Papers.arxiv_2304_14158.bipotentialOf`,
  `Papers.arxiv_2304_14158.sympBipotential`, `Papers.arxiv_2304_14158.minSympBipotential`:
  Section 2 likelihood, polar, and bipotential definitions.
* `Papers.arxiv_2304_14158.IsDissipativeSolution`, `Papers.arxiv_2304_14158.gapSet`,
  `Papers.arxiv_2304_14158.dissipationFunctional`,
  `Papers.arxiv_2304_14158.realDissipationFunctional`,
  `Papers.arxiv_2304_14158.infoContentGap`: Section 3 dissipative dynamics and functionals.

## Source correspondence

* Section 1 (`main.tex:160–200`).
* Section 2 (`main.tex:212–334`).
* Section 3 (`main.tex:350–476`).

## Formalization notes

* `dissipationFunctional` (Definition 3.3, Eq. (14), `main.tex:433`) includes all three
  arguments `(c τ, dc τ, dc τ - XH(c τ, τ))` of `b_ω^π`, matching `main.tex:478`.
* `infoContentGap` (Eq. (17), `main.tex:474`) uses `dc τ - symplecticGradient B H (c τ) τ`,
  matching `main.tex:471, 478`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_14158

open MeasureTheory TauCeti

/-! ### Information content -/

section InfoContent

variable {E F : Type*}

/-- Information content `I(x, y) = -ln π(x, y) ∈ (-∞, +∞]` for `π : E → F → ℝ`. -/
abbrev infoContent : (E → F → ℝ) → E → F → EReal :=
  PaperLib.Bipotential.infoContent

/-- Defining formula for `infoContent`. -/
theorem infoContent_def (π : E → F → ℝ) (x : E) (y : F) :
    infoContent π x y = if π x y ≤ 0 then ⊤ else ((-Real.log (π x y) : ℝ) : EReal) :=
  PaperLib.Bipotential.infoContent_def π x y

/-- Evaluation of `infoContent` at a positive likelihood value. -/
theorem infoContent_of_pos {π : E → F → ℝ} {x : E} {y : F} (h : 0 < π x y) :
    infoContent π x y = ((-Real.log (π x y) : ℝ) : EReal) :=
  PaperLib.Bipotential.infoContent_of_pos h

/-- Evaluation of `infoContent` at a nonpositive likelihood value. -/
theorem infoContent_of_nonpos {π : E → F → ℝ} {x : E} {y : F} (h : π x y ≤ 0) :
    infoContent π x y = ⊤ :=
  PaperLib.Bipotential.infoContent_of_nonpos h

/-- `infoContent` never takes the value `⊥`. -/
theorem infoContent_ne_bot (π : E → F → ℝ) (x : E) (y : F) : infoContent π x y ≠ ⊥ :=
  PaperLib.Bipotential.infoContent_ne_bot π x y

/-- `infoContent` is nonnegative whenever `π x y ≤ 1`. -/
theorem infoContent_nonneg_of_le_one {π : E → F → ℝ} {x : E} {y : F} (h : π x y ≤ 1) :
    0 ≤ infoContent π x y :=
  PaperLib.Bipotential.infoContent_nonneg_of_le_one h

/-- `infoContent π x y = 0` if and only if `π x y = 1`. -/
theorem infoContent_eq_zero_iff {π : E → F → ℝ} {x : E} {y : F} :
    infoContent π x y = 0 ↔ π x y = 1 :=
  PaperLib.Bipotential.infoContent_eq_zero_iff

end InfoContent

/-! ### Weak bipotentials, bipotentials, and likelihood pairs -/

section Bipotentials

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Algebraic bipotential conditions with respect to a bilinear duality pairing `d`:
the Fenchel–Young bound `d(x, y) ≤ b(x, y)` and the left/right subdifferential equality
characterizations. -/
abbrev IsWeakBipotential (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop :=
  PaperLib.Bipotential.IsWeakBipotential d b

/-- Characterizing equivalence for `IsWeakBipotential`. -/
theorem isWeakBipotential_def (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsWeakBipotential d b ↔
      (∀ x y, (d x y : EReal) ≤ b x y) ∧
      (∀ x y, b x y = (d x y : EReal) ↔ y ∈ subdifferential d (fun w ↦ b w y) x) ∧
      (∀ x y, b x y = (d x y : EReal) ↔ x ∈ subdifferential d.flip (fun w ↦ b x w) y) :=
  PaperLib.Bipotential.isWeakBipotential_def d b

/-- A *bipotential* with respect to a duality pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`:
convex and lower semicontinuous in each variable separately, satisfying the Fenchel–Young bound
and subdifferential equality equivalences. -/
abbrev IsBipotential [TopologicalSpace E] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop :=
  PaperLib.Bipotential.IsBipotential d b

/-- Characterizing equivalence for `IsBipotential`. -/
theorem isBipotential_def [TopologicalSpace E] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsBipotential d b ↔
      (∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}) ∧
      (∀ y, LowerSemicontinuous fun x ↦ b x y) ∧
      (∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}) ∧
      (∀ x, LowerSemicontinuous fun y ↦ b x y) ∧
      IsWeakBipotential d b :=
  PaperLib.Bipotential.isBipotential_def d b

/-- A *likelihood pair* `π : E → F → [0, 1]` whose existing slice maxima equal `0` or `1` and
whose information content `I = -ln π` is convex and lower semicontinuous in each argument
separately. -/
abbrev IsLikelihoodPair [TopologicalSpace E] [TopologicalSpace F]
    (π : E → F → ℝ) : Prop :=
  PaperLib.Bipotential.IsLikelihoodPair π

/-- Characterizing equivalence for `IsLikelihoodPair`. -/
theorem isLikelihoodPair_def [TopologicalSpace E] [TopologicalSpace F] (π : E → F → ℝ) :
    IsLikelihoodPair π ↔
      (∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x y, IsMaxOn (fun w ↦ π w y) Set.univ x → π x y = 0 ∨ π x y = 1) ∧
      (∀ x y, IsMaxOn (π x) Set.univ y → π x y = 0 ∨ π x y = 1) ∧
      (∀ y, Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)}) ∧
      (∀ y, LowerSemicontinuous fun x ↦ infoContent π x y) ∧
      (∀ x, Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)}) ∧
      (∀ x, LowerSemicontinuous fun y ↦ infoContent π x y) :=
  PaperLib.Bipotential.isLikelihoodPair_def π

/-- Separable Fenchel bipotential `b_f(x, y) = f(x) + f⋆_d(y)`. -/
abbrev fenchelBipotential (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (f : E → EReal) (x : E) (y : F) : EReal :=
  PaperLib.Bipotential.fenchelBipotential d f x y

/-- Defining formula for `fenchelBipotential`. -/
theorem fenchelBipotential_def (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (f : E → EReal) (x : E) (y : F) :
    fenchelBipotential d f x y = f x + fenchelConjugate d f y :=
  PaperLib.Bipotential.fenchelBipotential_def d f x y

/-- Bipotential `b_d(x, y) = I(x, y) + d(x, y)` associated to a likelihood pair `π` and duality
pairing `d`. -/
abbrev likelihoodBipotential (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (π : E → F → ℝ) (x : E) (y : F) : EReal :=
  PaperLib.Bipotential.likelihoodBipotential d π x y

/-- Defining formula for `likelihoodBipotential`. -/
theorem likelihoodBipotential_def (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (π : E → F → ℝ) (x : E) (y : F) :
    likelihoodBipotential d π x y = infoContent π x y + (d x y : EReal) :=
  PaperLib.Bipotential.likelihoodBipotential_def d π x y

/-- Duality shift of a bipotential from pairing `d` to pairing `d'`. -/
abbrev bipotentialShift (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (b : E → F → EReal) (x : E) (y : F) : EReal :=
  PaperLib.Bipotential.bipotentialShift d d' b x y

/-- Defining formula for `bipotentialShift`. -/
theorem bipotentialShift_eq_add (d d' : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (b : E → F → EReal) (x : E) (y : F) :
    bipotentialShift d d' b x y = b x y + ((d' x y - d x y : ℝ) : EReal) :=
  PaperLib.Bipotential.bipotentialShift_eq_add d d' b x y

/-- A separable Fenchel bipotential `f(x) + f⋆_d(y)` is a bipotential whenever `f` is proper,
convex, and lower semicontinuous on a locally convex space whose continuous dual is represented
by `d`. -/
theorem isBipotential_fenchelBipotential [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hdR : ∀ x, Continuous (d x))
    (hdRep : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, d x y = ℓ x)
    {f : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥)
    (hf_top : ∃ x₀, f x₀ ≠ ⊤) :
    IsBipotential d (fenchelBipotential d f) :=
  PaperLib.Bipotential.isBipotential_fenchelBipotential hdR hdRep hf_conv hf_lsc hf_bot hf_top

/-- **Likelihood–bipotential equivalence**: for a function `π : E → F → [0, 1]` and a
bilinear pairing `d` with continuous slices, `π` is a likelihood pair if and only if
`likelihoodBipotential d π` is a bipotential with respect to `d`. -/
theorem isLikelihoodPair_iff_isBipotential [TopologicalSpace E] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hdL : ∀ y, Continuous (d.flip y)) (hdR : ∀ x, Continuous (d x))
    {π : E → F → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) :
    IsLikelihoodPair π ↔ IsBipotential d (likelihoodBipotential d π) :=
  PaperLib.Bipotential.isLikelihoodPair_iff_isBipotential hdL hdR hπ

end Bipotentials

/-! ### Symplectic maximal likelihood and minimal symplectic bipotential -/

namespace SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Maximal symplectic likelihood `π_max(z', z'') = exp(min 0 (ω(z', z'')))`. -/
abbrev maxSymplecticLikelihood (ω : TauCeti.SymplecticForm V) (x y : V) : ℝ :=
  PaperLib.Bipotential.maxSymplecticLikelihood ω x y

/-- Defining formula for `maxSymplecticLikelihood`. -/
theorem maxSymplecticLikelihood_def (ω : TauCeti.SymplecticForm V) (x y : V) :
    maxSymplecticLikelihood ω x y = Real.exp (min 0 (ω x y)) :=
  PaperLib.Bipotential.maxSymplecticLikelihood_def ω x y

/-- `maxSymplecticLikelihood` is strictly positive. -/
theorem maxSymplecticLikelihood_pos (ω : TauCeti.SymplecticForm V) (x y : V) :
    0 < maxSymplecticLikelihood ω x y :=
  PaperLib.Bipotential.maxSymplecticLikelihood_pos ω x y

/-- `maxSymplecticLikelihood` is bounded above by `1`. -/
theorem maxSymplecticLikelihood_le_one (ω : TauCeti.SymplecticForm V) (x y : V) :
    maxSymplecticLikelihood ω x y ≤ 1 :=
  PaperLib.Bipotential.maxSymplecticLikelihood_le_one ω x y

/-- `maxSymplecticLikelihood ω x y = 1` if and only if `0 ≤ ω x y`. -/
theorem maxSymplecticLikelihood_eq_one_iff (ω : TauCeti.SymplecticForm V) (x y : V) :
    maxSymplecticLikelihood ω x y = 1 ↔ 0 ≤ ω x y :=
  PaperLib.Bipotential.maxSymplecticLikelihood_eq_one_iff ω x y

/-- Collinear vectors `(x, c • x)` have maximal symplectic likelihood `1`. -/
theorem maxSymplecticLikelihood_smul_right (ω : TauCeti.SymplecticForm V) (x : V) (c : ℝ) :
    maxSymplecticLikelihood ω x (c • x) = 1 :=
  PaperLib.Bipotential.maxSymplecticLikelihood_smul_right ω x c

/-- Collinear vectors `(c • y, y)` have maximal symplectic likelihood `1`. -/
theorem maxSymplecticLikelihood_smul_left (ω : TauCeti.SymplecticForm V) (y : V) (c : ℝ) :
    maxSymplecticLikelihood ω (c • y) y = 1 :=
  PaperLib.Bipotential.maxSymplecticLikelihood_smul_left ω y c

/-- Minimal symplectic bipotential `b_ω^{min}(x, y) = max 0 (ω(x, y))`. -/
abbrev minimalSymplecticBipotential (ω : TauCeti.SymplecticForm V) (x y : V) : ℝ :=
  PaperLib.Bipotential.minimalSymplecticBipotential ω x y

/-- Defining formula for `minimalSymplecticBipotential`. -/
theorem minimalSymplecticBipotential_def (ω : TauCeti.SymplecticForm V) (x y : V) :
    minimalSymplecticBipotential ω x y = max 0 (ω x y) :=
  PaperLib.Bipotential.minimalSymplecticBipotential_def ω x y

/-- `maxSymplecticLikelihood ω` is a likelihood pair whenever `ω` has continuous right slices. -/
theorem isLikelihoodPair_maxSymplecticLikelihood [TopologicalSpace V]
    (ω : TauCeti.SymplecticForm V) (hωR : ∀ x, Continuous fun y ↦ ω x y) :
    IsLikelihoodPair (maxSymplecticLikelihood ω) :=
  PaperLib.Bipotential.isLikelihoodPair_maxSymplecticLikelihood ω hωR

/-- Equivalence of three characterizations of temperedness for a likelihood pair `π` with respect
to a symplectic form `ω`:
1. `∀ x y, π x y ≤ maxSymplecticLikelihood ω x y`
2. `∀ x y, 0 ≤ likelihoodBipotential ω.toBilinForm π x y`
3. `∀ x y, (minimalSymplecticBipotential ω x y : EReal) ≤
     likelihoodBipotential ω.toBilinForm π x y`
-/
theorem tempered_bipotential_tfae (ω : TauCeti.SymplecticForm V)
    {π : V → V → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE [
      ∀ x y, π x y ≤ maxSymplecticLikelihood ω x y,
      ∀ x y, 0 ≤ likelihoodBipotential ω.toBilinForm π x y,
      ∀ x y, (minimalSymplecticBipotential ω x y : EReal) ≤
        likelihoodBipotential ω.toBilinForm π x y
    ] :=
  PaperLib.Bipotential.tempered_bipotential_tfae ω hπ

end SymplecticForm

/-! ### Topological dual pairs, symplectic form, and symplectic gradients -/

section DualPairAndGrad

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- A bilinear pairing `B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ` between topological vector spaces `Q` and `P` is a
*topological dual pair* when its slices are continuous and every continuous linear functional on
`Q` (resp. `P`) is uniquely represented by an element of `P` (resp. `Q`). -/
structure IsTopDualPair [TopologicalSpace Q] [TopologicalSpace P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) : Prop where
  continuous_left : ∀ p : P, Continuous fun q : Q ↦ B q p
  continuous_right : ∀ q : Q, Continuous fun p : P ↦ B q p
  existsUnique_right : ∀ A : Q →L[ℝ] ℝ, ∃! p : P, ∀ q : Q, B q p = A q
  existsUnique_left : ∀ C : P →L[ℝ] ℝ, ∃! q : Q, ∀ p : P, B q p = C p

/-- The underlying bilinear form `((q', p'), (q'', p'')) ↦ B q'' p' - B q' p''` on `Q × P`. -/
@[expose] def dualitySymplecticBilin (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) :
    LinearMap.BilinForm ℝ (Q × P) :=
  B.flip.compl₁₂ (LinearMap.snd ℝ Q P) (LinearMap.fst ℝ Q P) -
    B.compl₁₂ (LinearMap.fst ℝ Q P) (LinearMap.snd ℝ Q P)

@[simp]
theorem dualitySymplecticBilin_apply (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (z' z'' : Q × P) :
    dualitySymplecticBilin B z' z'' = B z''.1 z'.2 - B z'.1 z''.2 :=
  rfl

/-- The canonical symplectic form `ω((q', p'), (q'', p'')) = B q'' p' - B q' p''` on `Q × P`. -/
@[expose] def dualitySymplecticForm {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate) :
    SymplecticForm (Q × P) where
  toBilinForm := dualitySymplecticBilin B
  isAlt z := by simp
  nondegenerate := by
    have halt : (dualitySymplecticBilin B).IsAlt := fun z ↦ by simp
    refine (LinearMap.IsAlt.isRefl halt).nondegenerate_iff_separatingLeft.mpr ?_
    rintro ⟨q', p'⟩ h
    have hq : q' = 0 := hB.1 q' fun p'' ↦ by simpa using h (0, p'')
    have hp : p' = 0 := hB.2 p' fun q'' ↦ by simpa using h (q'', 0)
    exact Prod.ext hq hp

@[simp, grind =]
theorem dualitySymplecticForm_apply {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) :
    dualitySymplecticForm hB z' z'' = B z''.1 z'.2 - B z'.1 z''.2 :=
  rfl

/-- `dt ∈ ℝ` is the partial time derivative `∂H/∂t (q, p, t)`. -/
@[expose] def HasPartialT {Q P : Type*} (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t dt : ℝ) :
    Prop :=
  HasDerivAt (fun τ : ℝ ↦ H (q, p) τ) dt t

theorem hasPartialT_def {Q P : Type*} (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t dt : ℝ) :
    HasPartialT H q p t dt ↔ HasDerivAt (fun τ : ℝ ↦ H (q, p) τ) dt t := Iff.rfl

/-- Partial time derivative `∂H/∂t (q, p, t) ∈ ℝ`. -/
@[expose] def partialT {Q P : Type*} (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ H (q, p) τ) t

/-- `dp ∈ Q` is the partial derivative `∂H/∂p (q, p, t)` with respect to `B`. -/
@[expose] def HasPartialP (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (q : Q) (p : P) (t : ℝ) (dp : Q) : Prop :=
  ∀ p' : P, HasDerivAt (fun ε : ℝ ↦ H (q, p + ε • p') t) (B dp p') 0

/-- `dq ∈ P` is the partial derivative `∂H/∂q (q, p, t)` with respect to `B`. -/
@[expose] def HasPartialQ (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (q : Q) (p : P) (t : ℝ) (dq : P) : Prop :=
  ∀ q' : Q, HasDerivAt (fun ε : ℝ ↦ H (q + ε • q', p) t) (B q' dq) 0

/-- Partial derivative `∂H/∂p (q, p, t) ∈ Q` with respect to `B`. -/
@[expose] def partialP (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    Q := by
  classical
  exact if h : ∃ dp : Q, HasPartialP B H q p t dp then Classical.choose h else 0

theorem partialP_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    partialP B H q p t =
      @dite Q (∃ dp : Q, HasPartialP B H q p t dp) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- Partial derivative `∂H/∂q (q, p, t) ∈ P` with respect to `B`. -/
@[expose] def partialQ (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    P := by
  classical
  exact if h : ∃ dq : P, HasPartialQ B H q p t dq then Classical.choose h else 0

theorem partialQ_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (q : Q) (p : P) (t : ℝ) :
    partialQ B H q p t =
      @dite P (∃ dq : P, HasPartialQ B H q p t dq) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) :=
  rfl

/-- Symplectic gradient `XH(q, p, t) = (∂H/∂p (q, p, t), -∂H/∂q (q, p, t)) ∈ Q × P`. -/
@[expose] def symplecticGradient (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (z : Q × P) (t : ℝ) : Q × P :=
  (partialP B H z.1 z.2 t, -partialQ B H z.1 z.2 t)

/-- Chain-rule regularity of `H` along `c` with velocity `dc` at time `t`. -/
@[expose] def HasHamiltonianChainRule (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : Prop :=
  HasDerivAt (fun τ : ℝ ↦ H (c τ) τ)
    (partialT H (c t).1 (c t).2 t +
      (B (partialP B H (c t).1 (c t).2 t) (dc t).2 +
        B (dc t).1 (partialQ B H (c t).1 (c t).2 t))) t

theorem hasHamiltonianChainRule_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    HasHamiltonianChainRule B H c dc t ↔
      HasDerivAt (fun τ : ℝ ↦ H (c τ) τ)
        (partialT H (c t).1 (c t).2 t +
          (B (partialP B H (c t).1 (c t).2 t) (dc t).2 +
            B (dc t).1 (partialQ B H (c t).1 (c t).2 t))) t := Iff.rfl

/-- Hamiltonian evolution curve `c'(t) = XH(c(t), t)` on `s ⊆ ℝ`. -/
@[expose] def IsHamiltonianCurve [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ) (c : ℝ → Q × P) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt c (symplecticGradient B H (c t) t) t

end DualPairAndGrad

/-! ### Likelihoods, polars, bipotentials, and dissipative dynamics -/

section LikelihoodsAndDynamics

variable {Q P : Type*} [AddCommGroup Q] [Module ℝ Q] [AddCommGroup P] [Module ℝ P]

/-- Maximal likelihood `π_max(z', z'') = exp(min 0 (ω(z', z'')))` on `Q × P`. -/
@[expose] def maxLikelihood {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) : ℝ :=
  SymplecticForm.maxSymplecticLikelihood (dualitySymplecticForm hB) z' z''

/-- Information content `I(z, z', z'') = -ln π(z, z', z'') ∈ [0, +∞]`. -/
@[expose] def infoContent3 {Q P : Type*}
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) : EReal :=
  infoContent (π z) z' z''

/-- Likelihood function `π : (Q × P)³ → [0, 1]`. -/
@[expose] def IsLikelihood [TopologicalSpace Q] [TopologicalSpace P]
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) : Prop :=
  ∀ z : Q × P, IsLikelihoodPair (π z)

/-- Tempered likelihood function `π(z, z', z'') ≤ π_max(z', z'')`. -/
@[expose] def IsTemperedLikelihood [TopologicalSpace Q] [TopologicalSpace P]
    {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) : Prop :=
  IsLikelihood π ∧ ∀ z z' z'' : Q × P, π z z' z'' ≤ maxLikelihood hB z' z''

/-- Left subgradient `∂_d^L f (q, p)` with respect to `d`. -/
@[expose] def leftSubgradient (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z : Q × P) : Set (Q × P) :=
  subdifferential d.flip f z

/-- Left polar `f^{*L}_d(z'') = sup_{z'} (d(z'', z') - f(z'))` with respect to `d`. -/
@[expose] def leftPolar (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z'' : Q × P) : EReal :=
  fenchelConjugate d.flip f z''

/-- Right subgradient `∂_d^R f (q, p)` with respect to `d`. -/
@[expose] def rightSubgradient (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z : Q × P) : Set (Q × P) :=
  subdifferential d f z

/-- Right polar `f^{*R}_d(z'') = sup_{z'} (d(z', z'') - f(z'))` with respect to `d`. -/
@[expose] def rightPolar (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z'' : Q × P) : EReal :=
  fenchelConjugate d f z''

/-- Helper converting `exp(d(z', z'') - a - b)` on `EReal` to `[0, 1]`. -/
@[expose] def expNegGap (r : ℝ) (a b : EReal) : ℝ :=
  if _ : a = ⊤ then 0 else if _ : b = ⊤ then 0 else Real.exp (r - a.toReal - b.toReal)

theorem expNegGap_def (r : ℝ) (a b : EReal) :
    expNegGap r a b =
      if _ : a = ⊤ then 0 else if _ : b = ⊤ then 0 else Real.exp (r - a.toReal - b.toReal) := rfl

/-- Right separable likelihood `π^R_f(z, z', z'') = exp(d(z', z'') - f(z') - f^{*R}_d(z''))`. -/
@[expose] def sepRightLikelihood (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (_ z' z'' : Q × P) : ℝ :=
  expNegGap (d z' z'') (f z') (rightPolar d f z'')

/-- Left separable likelihood `π^L_f(z, z', z'') = exp(d(z', z'') - f^{*L}_d(z') - f(z''))`. -/
@[expose] def sepLeftLikelihood (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (_ z' z'' : Q × P) : ℝ :=
  expNegGap (d z' z'') (leftPolar d f z') (f z'')

/-- Separable bipotential `b_f(z', z'') = f(z') + f^{*R}_d(z'')`. -/
@[expose] def separableBipotential (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (f : (Q × P) → EReal) (z' z'' : Q × P) : EReal :=
  fenchelBipotential d f z' z''

/-- Bipotential `b_d(z, z', z'') = I(z, z', z'') + d(z', z'')` associated to `π` and `d`. -/
@[expose] def bipotentialOf (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) : EReal :=
  likelihoodBipotential d (π z) z' z''

/-- Symplectic bipotential `b_ω^π(z, z', z'') = I(z, z', z'') + ω(z', z'')`. -/
@[expose] def sympBipotential {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z z' z'' : Q × P) : EReal :=
  bipotentialOf (dualitySymplecticForm hB).toBilinForm π z z' z''

/-- Minimal symplectic bipotential `b_ω^{min}(z', z'') = max 0 (ω(z', z''))`. -/
@[expose] def minSympBipotential {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (z' z'' : Q × P) : ℝ :=
  SymplecticForm.minimalSymplecticBipotential (dualitySymplecticForm hB) z' z''

/-- Solution `(c, η)` of the dissipative Hamiltonian system on `[0, T]` with `c(0) = z₀`. -/
@[expose] def IsDissipativeSolution [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace P] [ContinuousSMul ℝ P]
    (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (z₀ : Q × P) (T : ℝ) (c η : ℝ → Q × P) : Prop :=
  c 0 = z₀ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt c (symplecticGradient B H (c t) t + η t) t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, π (c t) (symplecticGradient B H (c t) t + η t) (η t) = 1)

/-- Gap set `Gap(z, t) = {z'' | z'' ∈ ∂_d^R b_d(z, ·, z'')(z'' + XH(z, t))}`. -/
@[expose] def gapSet (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ) (H : (Q × P) → ℝ → ℝ)
    (d : (Q × P) →ₗ[ℝ] (Q × P) →ₗ[ℝ] ℝ)
    (π : (Q × P) → (Q × P) → (Q × P) → ℝ) (z : Q × P) (t : ℝ) : Set (Q × P) :=
  {z'' : Q × P |
    z'' ∈ rightSubgradient d (fun w ↦ bipotentialOf d π z w z'')
      (z'' + symplecticGradient B H z t)}

/-- Extended-real dissipation functional `Diss^π(c, 0, t)` in `EReal`. -/
@[expose] def dissipationFunctional {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : EReal :=
  ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
      (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
    ENNReal) : EReal)

theorem dissipationFunctional_def {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    dissipationFunctional hB H π c dc t =
      ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
        (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
      ENNReal) : EReal) := rfl

/-- Real-valued Bochner integral form of the dissipation functional on `[0, t]`. -/
@[expose] def realDissipationFunctional {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t,
    (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toReal

theorem realDissipationFunctional_def {B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ} (hB : B.Nondegenerate)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    realDissipationFunctional hB H π c dc t =
      ∫ τ in (0 : ℝ)..t,
        (sympBipotential hB π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toReal := rfl

/-- Extended-real information content gap functional `G(c, 0, t)` in `EReal`. -/
@[expose] def infoContentGap (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) : EReal :=
  ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
      (infoContent3 π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
    ENNReal) : EReal)

theorem infoContentGap_def (B : Q →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (H : (Q × P) → ℝ → ℝ) (π : (Q × P) → (Q × P) → (Q × P) → ℝ)
    (c dc : ℝ → Q × P) (t : ℝ) :
    infoContentGap B H π c dc t =
      ((∫⁻ τ in Set.Ioc (0 : ℝ) t,
        (infoContent3 π (c τ) (dc τ) (dc τ - symplecticGradient B H (c τ) τ)).toENNReal :
      ENNReal) : EReal) := rfl

end LikelihoodsAndDynamics

end Papers.arxiv_2304_14158

end
