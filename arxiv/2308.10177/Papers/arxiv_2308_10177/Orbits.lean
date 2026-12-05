module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, "A partition formula from
   idempotents", arXiv:2308.10177v1, https://arxiv.org/abs/2308.10177v1. Original paper copyright
   (c) 2023 Charlotte Aten, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2308_10177.MonoidRepresentation

/-!
# Conjugation Orbits of Idempotent Transformations and Integer Partitions

This module formalizes the first part of Section 4 (`\label{sec:orbits_isotropy}`, lines 151–176) of
Charlotte Aten, *A partition formula from idempotents* (`arXiv:2308.10177v1`,
`idempotents2023.tex`) under standard Lean axioms.

For an arbitrary type $X$, every idempotent transformation $f \in I(X)$ decomposes $X$ into disjoint
nonempty fibers $f^{-1}(x)$ indexed by image elements $x \in \mathrm{Im}(f)$, with $x \in f^{-1}(x)$
serving as a canonical fixed representative. We prove that two idempotents $f, g \in I(X)$ lie in
the same conjugation orbit under the symmetric group $\mathbf{\Sigma}(X) = \mathrm{Perm}(X)$ if and
only if there exists a bijection $h : \mathrm{Im}(f) \xrightarrow{\sim} \mathrm{Im}(g)$ preserving
cardinalities of fibers $|f^{-1}(x)| = |g^{-1}(h(x))|$ for all $x \in \mathrm{Im}(f)$.

Specializing to a finite type $X$, we show that every image size $1 \le k \le |X|$ is realized by
some $f \in I(X)$, identify the quotient of $X$ by the kernel equivalence relation of $f$ with
$\mathrm{Im}(f)$, construct the integer partition `IdempotentEnd.toPartition f` of $|X|$ formed by
its fiber cardinalities, and establish the canonical bijections between conjugation orbits of
idempotent transformations (as well as representations of the free idempotent monoid on one
generator $\mathbf{B}$) and integer partitions of $|X|$.

## Main declarations

- `IdempotentEnd.fiber`, `IdempotentEnd.sigmaFiberEquiv`: preimage fibers $f^{-1}(x)$ of an
  idempotent transformation and the canonical sigma decomposition
  $\bigl(\sum_{x \in \mathrm{Im}(f)} f^{-1}(x)\bigr) \simeq X$.
- `IdempotentEnd.range_smul`, `IdempotentEnd.rangeEquivOfSMul`, `IdempotentEnd.fiberEquivOfSMul`:
  action of conjugation by $\sigma \in \mathrm{Perm}(X)$ on images and fibers of idempotents.
- `IdempotentEnd.exists_smul_eq_iff`, `IdempotentEnd.exists_eq_smul_iff`,
  `IdempotentEnd.orbitRel_iff`, `IdempotentEnd.exists_smul_eq_iff_natCard`: orbit characterization
  of idempotents under $\mathrm{Perm}(X)$-conjugation via fiber-cardinality-preserving bijections
  between their images, proved in full arbitrary-type generality and specialized to finite types.
- `IdempotentEnd.exists_natCard_range_eq`, `IdempotentEnd.exists_card_range_eq`,
  `IdempotentEnd.kernelSetoid`, `IdempotentEnd.quotientKernelSetoidEquivRange`: realization of all
  image sizes $k \in \{1, \dots, |X|\}$ and the induced set partition of $X$ into $|\mathrm{Im}(f)|$
  parts.
- `IdempotentEnd.toPartition`, `IdempotentEnd.card_parts_toPartition`,
  `IdempotentEnd.count_parts_toPartition`, `IdempotentEnd.toPartition_smul`,
  `IdempotentEnd.toPartition_eq_toPartition_iff`, `IdempotentEnd.toPartition_surjective`: the
  integer partition of $|X|$ induced by fiber sizes of $f \in I(X)$, its invariance and completeness
  as an orbit invariant, and its surjectivity onto `Nat.Partition (Fintype.card X)`.
- `IdempotentEnd.orbitsEquivPartition`, `IdempotentEnd.natCard_orbits_eq_card_partition`,
  `IdempotentEnd.card_orbits_eq_card_partition`, `IdempotentEnd.orbitRangeCard`,
  `IdempotentEnd.orbitsWithRangeCardEquivPartitionsWithPartsCard`: bijections between conjugation
  orbits of $I(X)$ and partitions of $|X|$ (both unrestricted and restricted to $k$ parts).
- `MonoidRepresentation.freeIdempotentOrbitsEquiv`,
  `MonoidRepresentation.freeIdempotentOrbitsEquivPartition`: induced orbit-space bijection
  identifying $\mathrm{Perm}(X)$-orbits of $R_{\mathbf{B}}(X)$ with partitions of $|X|$.

## Source correspondence

Corresponds to `idempotents2023.tex` (`arXiv:2308.10177v1`),
Section 4 (`\label{sec:orbits_isotropy}`, lines 151–176):
- Reduction from orbits of $R_{\mathbf{B}}(X)$ to orbits of $I(X)$ (lines 153–155):
  `MonoidRepresentation.freeIdempotentOrbitsEquiv`,
  `MonoidRepresentation.freeIdempotentOrbitsEquivPartition`
- Proposition 5 (lines 157–173): `IdempotentEnd.fiber`, `IdempotentEnd.sigmaFiberEquiv`,
  `IdempotentEnd.rangeEquivOfSMul`, `IdempotentEnd.fiberEquivOfSMul`,
  `IdempotentEnd.exists_smul_eq_iff`, `IdempotentEnd.exists_eq_smul_iff`,
  `IdempotentEnd.orbitRel_iff`, `IdempotentEnd.exists_smul_eq_iff_natCard`
- Realization of image cardinalities, induced partitions, and orbit–partition correspondence
  (lines 175–176): `IdempotentEnd.exists_natCard_range_eq`, `IdempotentEnd.exists_card_range_eq`,
  `IdempotentEnd.kernelSetoid`, `IdempotentEnd.quotientKernelSetoidEquivRange`,
  `IdempotentEnd.toPartition`, `IdempotentEnd.toPartition_eq_toPartition_iff`,
  `IdempotentEnd.toPartition_surjective`, `IdempotentEnd.orbitsEquivPartition`,
  `IdempotentEnd.natCard_orbits_eq_card_partition`, `IdempotentEnd.card_orbits_eq_card_partition`,
  `IdempotentEnd.orbitRangeCard`, `IdempotentEnd.orbitsWithRangeCardEquivPartitionsWithPartsCard`
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2308_10177

/-! ### Fibers, Sigma Decomposition, and Conjugation on Images and Fibers -/

namespace IdempotentEnd

section GeneralType

variable {X : Type u}

/-- The preimage fiber $f^{-1}(\{x\}) = \{y \in X \mid f(y) = x\}$ of an idempotent transformation
$f \in I(X)$ over a point $x \in X$. -/
def fiber (f : IdempotentEnd X) (x : X) : Set X :=
  f ⁻¹' {x}

/-- Definitional formula for `IdempotentEnd.fiber`. -/
theorem fiber_def (f : IdempotentEnd X) (x : X) :
    f.fiber x = f ⁻¹' {x} :=
  rfl

/-- An element $y \in X$ belongs to `f.fiber x` if and only if $f(y) = x$. -/
@[simp, grind =]
theorem mem_fiber_iff {f : IdempotentEnd X} {x y : X} :
    y ∈ f.fiber x ↔ f y = x :=
  Iff.rfl

/-- Every element $x \in \mathrm{Im}(f)$ belongs to its own fiber $f^{-1}(x)$. -/
theorem self_mem_fiber_of_mem_range {f : IdempotentEnd X} {x : X} (hx : x ∈ Set.range f) :
    x ∈ f.fiber x :=
  mem_fiber_iff.mpr (apply_eq_self_of_mem_range hx)

/-- The fiber `f.fiber x` of an idempotent transformation is nonempty if and only if
$x \in \mathrm{Im}(f)$. -/
@[simp, grind =]
theorem fiber_nonempty_iff_mem_range {f : IdempotentEnd X} {x : X} :
    (f.fiber x).Nonempty ↔ x ∈ Set.range f :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, mem_fiber_iff.mp hy⟩, fun hx ↦ ⟨x, self_mem_fiber_of_mem_range hx⟩⟩

/-- Distinct points of $X$ have disjoint preimage fibers under `f`. -/
theorem disjoint_fiber (f : IdempotentEnd X) {x₁ x₂ : X} (h : x₁ ≠ x₂) :
    Disjoint (f.fiber x₁) (f.fiber x₂) :=
  Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ h ((mem_fiber_iff.mp hy₁).symm.trans (mem_fiber_iff.mp hy₂))

/-- The fibers of `f` over elements of `Set.range f` cover all of $X$. -/
theorem iUnion_fiber_range (f : IdempotentEnd X) :
    (⋃ x : ↥(Set.range f), f.fiber x.1) = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.mpr ⟨⟨f y, Set.mem_range_self y⟩, rfl⟩

/-- Canonical bijection between the dependent disjoint union of fibers
$\sum_{x \in \mathrm{Im}(f)} f^{-1}(x)$ and $X$, sending $\langle x, y \rangle \mapsto y$ with
inverse $z \mapsto \langle f(z), z \rangle$. -/
def sigmaFiberEquiv (f : IdempotentEnd X) :
    (Σ x : ↥(Set.range f), ↥(f.fiber x.1)) ≃ X where
  toFun p := p.2.1
  invFun z := ⟨⟨f z, Set.mem_range_self z⟩, ⟨z, rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hy⟩⟩ ↦ by
    cases mem_fiber_iff.mp hy
    rfl
  right_inv _ := rfl

/-- Applying `f.sigmaFiberEquiv` projects to the underlying element of $X$. -/
@[simp, grind =]
theorem sigmaFiberEquiv_apply (f : IdempotentEnd X)
    (p : Σ x : ↥(Set.range f), ↥(f.fiber x.1)) :
    f.sigmaFiberEquiv p = p.2.1 :=
  rfl

/-- Applying `f.sigmaFiberEquiv.symm` sends $z \in X$ to its image point $f(z)$ paired with $z$ in
the fiber over $f(z)$. -/
@[simp, grind =]
theorem sigmaFiberEquiv_symm_apply (f : IdempotentEnd X) (z : X) :
    f.sigmaFiberEquiv.symm z = ⟨⟨f z, Set.mem_range_self z⟩, ⟨z, rfl⟩⟩ :=
  rfl

/-- Transport of idempotent transformations along an arbitrary equivalence $e : X \simeq Y$ by
conjugation $y \mapsto e(f(e^{-1}(y)))$. -/
def congrEquiv {Y : Type v} (e : X ≃ Y) : IdempotentEnd X ≃ IdempotentEnd Y where
  toFun f :=
    ⟨fun y ↦ e (f (e.symm y)), funext fun y ↦ by
      change e (f (e.symm (e (f (e.symm y))))) = e (f (e.symm y))
      simp⟩
  invFun g :=
    ⟨fun x ↦ e.symm (g (e x)), funext fun x ↦ by
      change e.symm (g (e (e.symm (g (e x))))) = e.symm (g (e x))
      simp⟩
  left_inv f := ext_apply fun x ↦ by
    change e.symm (e (f (e.symm (e x)))) = f x
    simp
  right_inv g := ext_apply fun y ↦ by
    change e (e.symm (g (e (e.symm y)))) = g y
    simp

/-- Pointwise evaluation of `IdempotentEnd.congrEquiv e f`. -/
@[simp, grind =]
theorem congrEquiv_apply {Y : Type v} (e : X ≃ Y) (f : IdempotentEnd X) (y : Y) :
    congrEquiv e f y = e (f (e.symm y)) :=
  rfl

/-- Pointwise evaluation of `(IdempotentEnd.congrEquiv e).symm g`. -/
@[simp, grind =]
theorem congrEquiv_symm_apply {Y : Type v} (e : X ≃ Y) (g : IdempotentEnd Y) (x : X) :
    (congrEquiv e).symm g x = e.symm (g (e x)) :=
  rfl

/-- For a permutation $\sigma \in \mathrm{Perm}(X)$, `congrEquiv σ f` coincides with the conjugation
action $\sigma \cdot f$. -/
theorem congrEquiv_perm_eq_smul (σ : Equiv.Perm X) (f : IdempotentEnd X) :
    congrEquiv σ f = σ • f :=
  rfl

/-- Equivalence $e : X \simeq Y$ restricts to a bijection between `Set.range f` and
`Set.range (congrEquiv e f)`. -/
def rangeEquivOfCongr {Y : Type v} (e : X ≃ Y) (f : IdempotentEnd X) :
    ↥(Set.range f) ≃ ↥(Set.range (congrEquiv e f)) where
  toFun x := ⟨e x.1, mem_range_iff.mpr (by simp [apply_eq_self_of_mem_range x.2])⟩
  invFun y := ⟨e.symm y.1, mem_range_iff.mpr <| e.injective <| by
    simpa using apply_eq_self_of_mem_range y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- Coerced forward evaluation of `IdempotentEnd.rangeEquivOfCongr`. -/
@[simp, grind =]
theorem coe_rangeEquivOfCongr_apply {Y : Type v} (e : X ≃ Y) (f : IdempotentEnd X)
    (x : ↥(Set.range f)) :
    (rangeEquivOfCongr e f x : Y) = e x.1 :=
  rfl

/-- Coerced inverse evaluation of `IdempotentEnd.rangeEquivOfCongr`. -/
@[simp, grind =]
theorem coe_rangeEquivOfCongr_symm_apply {Y : Type v} (e : X ≃ Y) (f : IdempotentEnd X)
    (y : ↥(Set.range (congrEquiv e f))) :
    ((rangeEquivOfCongr e f).symm y : X) = e.symm y.1 :=
  rfl

/-- Equivalence $e : X \simeq Y$ restricts to a bijection between `f.fiber x` and
`(congrEquiv e f).fiber (e x)`. -/
def fiberEquivOfCongr {Y : Type v} (e : X ≃ Y) (f : IdempotentEnd X) (x : X) :
    ↥(f.fiber x) ≃ ↥((congrEquiv e f).fiber (e x)) where
  toFun y := ⟨e y.1, by simp [mem_fiber_iff.mp y.2]⟩
  invFun z := ⟨e.symm z.1, mem_fiber_iff.mpr <| e.injective <| by
    simpa using mem_fiber_iff.mp z.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.1)
  right_inv z := Subtype.ext (e.apply_symm_apply z.1)

/-- Coerced forward evaluation of `IdempotentEnd.fiberEquivOfCongr`. -/
@[simp, grind =]
theorem coe_fiberEquivOfCongr_apply {Y : Type v} (e : X ≃ Y) (f : IdempotentEnd X) (x : X)
    (y : ↥(f.fiber x)) :
    (fiberEquivOfCongr e f x y : Y) = e y.1 :=
  rfl

/-- Coerced inverse evaluation of `IdempotentEnd.fiberEquivOfCongr`. -/
@[simp, grind =]
theorem coe_fiberEquivOfCongr_symm_apply {Y : Type v} (e : X ≃ Y) (f : IdempotentEnd X) (x : X)
    (z : ↥((congrEquiv e f).fiber (e x))) :
    ((fiberEquivOfCongr e f x).symm z : X) = e.symm z.1 :=
  rfl

/-- The range of a conjugate idempotent $\sigma \cdot f$ is the image $\sigma(\mathrm{Im}(f))$ of
the range of $f$ under $\sigma$. -/
@[simp, grind =]
theorem range_smul (σ : Equiv.Perm X) (f : IdempotentEnd X) :
    Set.range (σ • f) = σ '' Set.range f := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f (σ⁻¹ x), Set.mem_range_self _, rfl⟩
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨σ x, by simp⟩

/-- Restriction of a permutation $\sigma \in \mathrm{Perm}(X)$ to a bijection from $\mathrm{Im}(f)$
onto $\mathrm{Im}(\sigma \cdot f)$. -/
def rangeEquivOfSMul (σ : Equiv.Perm X) (f : IdempotentEnd X) :
    ↥(Set.range f) ≃ ↥(Set.range (σ • f)) :=
  rangeEquivOfCongr σ f

/-- Coerced forward evaluation of `IdempotentEnd.rangeEquivOfSMul`. -/
@[simp, grind =]
theorem coe_rangeEquivOfSMul_apply (σ : Equiv.Perm X) (f : IdempotentEnd X) (x : ↥(Set.range f)) :
    (rangeEquivOfSMul σ f x : X) = σ x.1 :=
  rfl

/-- Coerced inverse evaluation of `IdempotentEnd.rangeEquivOfSMul`. -/
@[simp, grind =]
theorem coe_rangeEquivOfSMul_symm_apply (σ : Equiv.Perm X) (f : IdempotentEnd X)
    (y : ↥(Set.range (σ • f))) :
    ((rangeEquivOfSMul σ f).symm y : X) = σ⁻¹ y.1 :=
  rfl

/-- Conjugating an idempotent transformation by $\sigma \in \mathrm{Perm}(X)$ preserves `Nat.card`
of its image. -/
@[grind =]
theorem natCard_range_smul (σ : Equiv.Perm X) (f : IdempotentEnd X) :
    Nat.card ↥(Set.range (σ • f)) = Nat.card ↥(Set.range f) :=
  Nat.card_congr (rangeEquivOfSMul σ f).symm

/-- Restriction of a permutation $\sigma \in \mathrm{Perm}(X)$ to a bijection between the fiber
$f^{-1}(x)$ and the fiber $(\sigma \cdot f)^{-1}(\sigma(x))$. -/
def fiberEquivOfSMul (σ : Equiv.Perm X) (f : IdempotentEnd X) (x : X) :
    ↥(f.fiber x) ≃ ↥((σ • f).fiber (σ x)) :=
  fiberEquivOfCongr σ f x

/-- Coerced forward evaluation of `IdempotentEnd.fiberEquivOfSMul`. -/
@[simp, grind =]
theorem coe_fiberEquivOfSMul_apply (σ : Equiv.Perm X) (f : IdempotentEnd X) (x : X)
    (y : ↥(f.fiber x)) :
    (fiberEquivOfSMul σ f x y : X) = σ y.1 :=
  rfl

/-- Coerced inverse evaluation of `IdempotentEnd.fiberEquivOfSMul`. -/
@[simp, grind =]
theorem coe_fiberEquivOfSMul_symm_apply (σ : Equiv.Perm X) (f : IdempotentEnd X) (x : X)
    (z : ↥((σ • f).fiber (σ x))) :
    ((fiberEquivOfSMul σ f x).symm z : X) = σ⁻¹ z.1 :=
  rfl

/-! ### Orbit Characterization Under Permutation Conjugation -/

/-- Two idempotent transformations $f, g \in I(X)$ on an arbitrary type $X$ satisfy
$\sigma \cdot f = g$ for some $\sigma \in \mathrm{Perm}(X)$ if and only if there exists a bijection
$h : \mathrm{Im}(f) \xrightarrow{\sim} \mathrm{Im}(g)$ such that the fibers $f^{-1}(x)$ and
$g^{-1}(h(x))$ have equal cardinalities for every $x \in \mathrm{Im}(f)$. -/
theorem exists_smul_eq_iff (f g : IdempotentEnd X) :
    (∃ σ : Equiv.Perm X, σ • f = g) ↔
      ∃ h : ↥(Set.range f) ≃ ↥(Set.range g),
        ∀ x : ↥(Set.range f), Cardinal.mk ↥(f.fiber x.1) = Cardinal.mk ↥(g.fiber (h x).1) := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨rangeEquivOfSMul σ f, fun x ↦ Cardinal.mk_congr (fiberEquivOfSMul σ f x.1)⟩
  · rintro ⟨h, hcard⟩
    classical
    let ψ : ∀ x : ↥(Set.range f), ↥(f.fiber x.1) ≃ ↥(g.fiber (h x).1) :=
      fun x ↦ Classical.choice (Cardinal.eq.mp (hcard x))
    let ϕ : ∀ x : ↥(Set.range f), ↥(f.fiber x.1) ≃ ↥(g.fiber (h x).1) :=
      fun x ↦ (ψ x).trans (Equiv.swap
        (ψ x ⟨x.1, self_mem_fiber_of_mem_range x.2⟩)
        ⟨(h x).1, self_mem_fiber_of_mem_range (h x).2⟩)
    let σ : Equiv.Perm X :=
      f.sigmaFiberEquiv.symm.trans ((Equiv.sigmaCongr h ϕ).trans g.sigmaFiberEquiv)
    refine ⟨σ, ext_apply ?_⟩
    rw [σ.symm.forall_congr_left]
    intro w
    have hinv : σ⁻¹ (σ w) = w := by simp
    change σ (f (σ⁻¹ (σ w))) = g (σ w)
    rw [hinv]
    let x : ↥(Set.range f) := ⟨f w, Set.mem_range_self w⟩
    have hσfw : σ (f w) = (h x).1 := by
      have hsymm : f.sigmaFiberEquiv.symm (f w) = ⟨x, ⟨x.1, self_mem_fiber_of_mem_range x.2⟩⟩ := by
        ext <;> simp [x]
      change g.sigmaFiberEquiv (Equiv.sigmaCongr h ϕ (f.sigmaFiberEquiv.symm (f w))) = (h x).1
      rw [hsymm]
      simp [ϕ, Equiv.sigmaCongr]
    have hgσw : g (σ w) = (h x).1 :=
      mem_fiber_iff.mp (ϕ x ⟨w, rfl⟩).2
    exact hσfw.trans hgσw.symm

/-- Symmetric form of `IdempotentEnd.exists_smul_eq_iff`: $g = \sigma \cdot f$ for some
$\sigma \in \mathrm{Perm}(X)$ if and only if there is a bijection
$h : \mathrm{Im}(f) \xrightarrow{\sim} \mathrm{Im}(g)$ preserving fiber cardinalities. -/
theorem exists_eq_smul_iff (f g : IdempotentEnd X) :
    (∃ σ : Equiv.Perm X, g = σ • f) ↔
      ∃ h : ↥(Set.range f) ≃ ↥(Set.range g),
        ∀ x : ↥(Set.range f), Cardinal.mk ↥(f.fiber x.1) = Cardinal.mk ↥(g.fiber (h x).1) := by
  simp_rw [@eq_comm _ g, exists_smul_eq_iff]

/-- Orbit-relation form of `IdempotentEnd.exists_smul_eq_iff`: two idempotents $f, g \in I(X)$ are
related by `MulAction.orbitRel (Equiv.Perm X) (IdempotentEnd X)` if and only if there is a bijection
$h : \mathrm{Im}(f) \xrightarrow{\sim} \mathrm{Im}(g)$ preserving fiber cardinalities. -/
theorem orbitRel_iff (f g : IdempotentEnd X) :
    MulAction.orbitRel (Equiv.Perm X) (IdempotentEnd X) f g ↔
      ∃ h : ↥(Set.range f) ≃ ↥(Set.range g),
        ∀ x : ↥(Set.range f), Cardinal.mk ↥(f.fiber x.1) = Cardinal.mk ↥(g.fiber (h x).1) := by
  rw [Setoid.comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, exists_smul_eq_iff]

/-! ### Induced Set Partition via the Kernel Equivalence Relation -/

/-- The equivalence relation $\ker(f) = \{(x, y) \in X \times X \mid f(x) = f(y)\}$ induced on $X$
by an idempotent transformation $f \in I(X)$, whose equivalence classes are the nonempty fibers of
$f$. -/
def kernelSetoid (f : IdempotentEnd X) : Setoid X :=
  Setoid.ker f

/-- Definitional formula for `IdempotentEnd.kernelSetoid`. -/
theorem kernelSetoid_def (f : IdempotentEnd X) :
    f.kernelSetoid = Setoid.ker f :=
  rfl

/-- Two elements $x, y \in X$ are equivalent under `f.kernelSetoid` if and only if $f(x) = f(y)$. -/
@[simp]
theorem kernelSetoid_rel_iff {f : IdempotentEnd X} {x y : X} :
    f.kernelSetoid x y ↔ f x = f y :=
  Iff.rfl

/-- Canonical computable bijection between the quotient $X \mathbin{/} \ker(f)$ of $X$ by the
kernel equivalence relation of $f \in I(X)$ and the image $\mathrm{Im}(f)$, using the fixed-point
inclusion $\mathrm{Im}(f) \hookrightarrow X$ as explicit section. -/
def quotientKernelSetoidEquivRange (f : IdempotentEnd X) :
    Quotient f.kernelSetoid ≃ ↥(Set.range f) where
  toFun := Quotient.lift (fun x ↦ ⟨f x, Set.mem_range_self x⟩) fun _ _ h ↦ Subtype.ext h
  invFun y := Quotient.mk f.kernelSetoid y.1
  left_inv q := Quotient.inductionOn q fun x ↦ Quotient.sound (apply_apply f x)
  right_inv y := Subtype.ext (apply_eq_self_of_mem_range y.2)

/-- Evaluating `f.quotientKernelSetoidEquivRange` on the class `⟦x⟧` returns $f(x)$ in $X$. -/
@[simp, grind =]
theorem coe_quotientKernelSetoidEquivRange_mk (f : IdempotentEnd X) (x : X) :
    (f.quotientKernelSetoidEquivRange ⟦x⟧ : X) = f x :=
  rfl

/-- Evaluating `f.quotientKernelSetoidEquivRange.symm` on $y \in \mathrm{Im}(f)$ returns the
equivalence class `⟦y.1⟧`. -/
@[simp, grind =]
theorem quotientKernelSetoidEquivRange_symm_apply (f : IdempotentEnd X) (y : ↥(Set.range f)) :
    f.quotientKernelSetoidEquivRange.symm y = ⟦y.1⟧ :=
  rfl

end GeneralType

/-! ### Finite Specializations and Image-Cardinality Realization -/

private noncomputable def equivOfNatCardEq {α : Type u} {β : Type v} [Finite α] [Finite β]
    (h : Nat.card α = Nat.card β) : α ≃ β :=
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hcard : Fintype.card α = Fintype.card β :=
    (Nat.card_eq_fintype_card (α := α)).symm.trans (h.trans (Nat.card_eq_fintype_card (α := β)))
  (Fintype.equivFin α).trans ((Equiv.cast (congrArg Fin hcard)).trans (Fintype.equivFin β).symm)

section FiniteType

variable {X : Type u} [Finite X]

/-- Finite-type specialization of `IdempotentEnd.exists_smul_eq_iff`: for a finite type $X$, two
idempotent transformations $f, g \in I(X)$ are conjugate under `Equiv.Perm X` if and only if there
exists a bijection $h : \mathrm{Im}(f) \xrightarrow{\sim} \mathrm{Im}(g)$ preserving `Nat.card` of
fibers. -/
theorem exists_smul_eq_iff_natCard (f g : IdempotentEnd X) :
    (∃ σ : Equiv.Perm X, σ • f = g) ↔
      ∃ h : ↥(Set.range f) ≃ ↥(Set.range g),
        ∀ x : ↥(Set.range f), Nat.card ↥(f.fiber x.1) = Nat.card ↥(g.fiber (h x).1) := by
  rw [exists_smul_eq_iff]
  refine exists_congr fun h ↦ forall_congr' fun x ↦ ⟨fun hc ↦ ?_, fun hn ↦ ?_⟩
  · exact Nat.card_congr (Classical.choice (Cardinal.eq.mp hc))
  · exact Cardinal.mk_congr (equivOfNatCardEq hn)

/-- Orbit-relation form of `IdempotentEnd.exists_smul_eq_iff_natCard` on a finite type $X$. -/
theorem orbitRel_iff_natCard (f g : IdempotentEnd X) :
    MulAction.orbitRel (Equiv.Perm X) (IdempotentEnd X) f g ↔
      ∃ h : ↥(Set.range f) ≃ ↥(Set.range g),
        ∀ x : ↥(Set.range f), Nat.card ↥(f.fiber x.1) = Nat.card ↥(g.fiber (h x).1) := by
  rw [Setoid.comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, exists_smul_eq_iff_natCard]

/-- On any finite type $X$, for every integer $k$ with $1 \le k \le |X|$, there exists an
idempotent transformation $f \in I(X)$ whose image has cardinality $k$. -/
theorem exists_natCard_range_eq {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.card X) :
    ∃ f : IdempotentEnd X, Nat.card ↥(Set.range f) = k := by
  let n := Nat.card X
  have hn : 0 < n := lt_of_lt_of_le hk1 hk2
  let z₀ : Fin n := ⟨0, hn⟩
  let f₀ : IdempotentEnd (Fin n) :=
    ⟨fun i ↦ if i.1 < k then i else z₀, funext fun i ↦ by
      change (if (if i.1 < k then i else z₀).1 < k then (if i.1 < k then i else z₀) else z₀) =
        if i.1 < k then i else z₀
      by_cases hi : i.1 < k
      · simp [hi]
      · simp [hi, z₀]⟩
  have hrange : ↥(Set.range f₀) ≃ Fin k :=
    { toFun := fun x ↦ ⟨x.1.1, by
        have hfix : f₀ x.1 = x.1 := apply_eq_self_of_mem_range x.2
        change (if x.1.1 < k then x.1 else z₀) = x.1 at hfix
        by_contra hnk
        simp only [hnk, ↓reduceIte] at hfix
        have hx0 : x.1.1 = 0 := congrArg Fin.val hfix.symm
        exact hnk (hx0 ▸ hk1)⟩
      invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk2⟩, mem_range_iff.mpr (by
        change (if j.1 < k then (⟨j.1, lt_of_lt_of_le j.2 hk2⟩ : Fin n) else z₀) = _
        simp [j.2])⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype X := Fintype.ofFinite X
  let e : X ≃ Fin n :=
    (Fintype.equivFin X).trans (Equiv.cast (congrArg Fin (Nat.card_eq_fintype_card (α := X)).symm))
  refine ⟨(congrEquiv e).symm f₀, ?_⟩
  have hcard₀ : Nat.card ↥(Set.range f₀) = k := Nat.card_eq_of_equiv_fin hrange
  have heq : congrEquiv e ((congrEquiv e).symm f₀) = f₀ := (congrEquiv e).apply_symm_apply f₀
  rw [Nat.card_congr (rangeEquivOfCongr e ((congrEquiv e).symm f₀)), heq, hcard₀]

end FiniteType

/-- Conjugation-invariant image-size functional descending $f \mapsto |\mathrm{Im}(f)|$ to the
orbit quotient `MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X)` for a finite type
$X$. -/
noncomputable def orbitRangeCard (X : Type u) [Finite X] :
    MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X) → ℕ :=
  Quotient.lift
    (fun f : IdempotentEnd X ↦ Nat.card ↥(Set.range f))
    fun _ g ⟨σ, hσ⟩ ↦ by
      subst hσ
      exact natCard_range_smul σ g

/-- Evaluating `IdempotentEnd.orbitRangeCard X` on the orbit `⟦f⟧` returns
`Nat.card ↥(Set.range f)`. -/
@[simp, grind =]
theorem orbitRangeCard_mk {X : Type u} [Finite X] (f : IdempotentEnd X) :
    orbitRangeCard X ⟦f⟧ = Nat.card ↥(Set.range f) :=
  rfl

/-! ### Induced Integer Partition and Orbit–Partition Bijections -/

section FintypeType

variable {X : Type u} [Fintype X]

/-- `Fintype` specialization of `IdempotentEnd.exists_natCard_range_eq`: for every $1 \le k \le |X|$
there exists $f \in I(X)$ with `Nat.card ↥(Set.range f) = k`. -/
theorem exists_card_range_eq {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card X) :
    ∃ f : IdempotentEnd X, Nat.card ↥(Set.range f) = k :=
  exists_natCard_range_eq hk1 (by rwa [Nat.card_eq_fintype_card])

/-- The integer partition of `Fintype.card X` induced by an idempotent transformation
$f \in I(X)$, whose parts are the fiber cardinalities $|f^{-1}(x)|$ over $x \in \mathrm{Im}(f)$. -/
noncomputable def toPartition (f : IdempotentEnd X) : Nat.Partition (Fintype.card X) :=
  let _ : Fintype ↥(Set.range f) := Fintype.ofFinite ↥(Set.range f)
  { parts := Finset.univ.val.map fun x : ↥(Set.range f) ↦ Nat.card ↥(f.fiber x.1)
    parts_pos := by
      intro i hi
      obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hi
      have _ : Nonempty ↥(f.fiber x.1) := ⟨⟨x.1, self_mem_fiber_of_mem_range x.2⟩⟩
      exact Nat.card_pos
    parts_sum := by
      let _ : ∀ x : ↥(Set.range f), Fintype ↥(f.fiber x.1) := fun _ ↦ Fintype.ofFinite _
      change ∑ x : ↥(Set.range f), Nat.card ↥(f.fiber x.1) = Fintype.card X
      simp_rw [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
      exact Fintype.card_congr f.sigmaFiberEquiv }

/-- Definitional formula for the multiset of parts of `f.toPartition`. -/
theorem parts_toPartition_def (f : IdempotentEnd X) :
    f.toPartition.parts =
      (let _ : Fintype ↥(Set.range f) := Fintype.ofFinite ↥(Set.range f)
       Finset.univ.val.map fun x : ↥(Set.range f) ↦ Nat.card ↥(f.fiber x.1)) :=
  rfl

/-- The number of parts of `f.toPartition` equals the image cardinality $|\mathrm{Im}(f)|$. -/
@[simp, grind =]
theorem card_parts_toPartition (f : IdempotentEnd X) :
    f.toPartition.parts.card = Nat.card ↥(Set.range f) := by
  let _ : Fintype ↥(Set.range f) := Fintype.ofFinite ↥(Set.range f)
  rw [parts_toPartition_def, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- A natural number $k$ is a part of `f.toPartition` if and only if $k = |f^{-1}(x)|$ for some
$x \in \mathrm{Im}(f)$. -/
theorem mem_parts_toPartition_iff {f : IdempotentEnd X} {k : ℕ} :
    k ∈ f.toPartition.parts ↔ ∃ x : ↥(Set.range f), Nat.card ↥(f.fiber x.1) = k := by
  let _ : Fintype ↥(Set.range f) := Fintype.ofFinite ↥(Set.range f)
  simp [parts_toPartition_def]

/-- The multiplicity of $k$ in `f.toPartition.parts` equals the number of image elements
$x \in \mathrm{Im}(f)$ whose fiber has cardinality $k$. -/
@[simp, grind =]
theorem count_parts_toPartition (f : IdempotentEnd X) (k : ℕ) :
    f.toPartition.parts.count k =
      Nat.card {x : ↥(Set.range f) // Nat.card ↥(f.fiber x.1) = k} := by
  classical
  let _ : Fintype ↥(Set.range f) := Fintype.ofFinite ↥(Set.range f)
  rw [parts_toPartition_def, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_def]
  congr 1
  simp_rw [eq_comm]
  rfl

/-- Transporting an idempotent transformation along an equivalence $e : X \simeq Y$ between finite
types preserves the multiset of parts of its induced integer partition. -/
theorem parts_toPartition_congrEquiv {Y : Type v} [Fintype Y] (e : X ≃ Y) (f : IdempotentEnd X) :
    (congrEquiv e f).toPartition.parts = f.toPartition.parts := by
  rw [Multiset.ext]
  intro k
  rw [count_parts_toPartition, count_parts_toPartition]
  refine Nat.card_congr (Equiv.subtypeEquiv (rangeEquivOfCongr e f).symm fun y ↦ ?_)
  have hfib : ↥(f.fiber ((rangeEquivOfCongr e f).symm y).1) ≃ ↥((congrEquiv e f).fiber y.1) :=
    (fiberEquivOfCongr e f (e.symm y.1)).trans
      (Equiv.subtypeEquivRight fun z ↦ by simp [e.apply_symm_apply])
  rw [Nat.card_congr hfib]

/-- Conjugating $f \in I(X)$ by $\sigma \in \mathrm{Perm}(X)$ preserves `f.toPartition`. -/
@[simp, grind =]
theorem toPartition_smul (σ : Equiv.Perm X) (f : IdempotentEnd X) :
    (σ • f).toPartition = f.toPartition :=
  Nat.Partition.ext (parts_toPartition_congrEquiv σ f)

/-- Two idempotent transformations $f, g \in I(X)$ on a finite type $X$ induce the same integer
partition of $|X|$ if and only if they lie in the same $\mathrm{Perm}(X)$-conjugation orbit. -/
theorem toPartition_eq_toPartition_iff (f g : IdempotentEnd X) :
    f.toPartition = g.toPartition ↔ ∃ σ : Equiv.Perm X, σ • f = g := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rw [exists_smul_eq_iff_natCard]
    have hcount : ∀ k : ℕ,
        Nat.card {x : ↥(Set.range f) // Nat.card ↥(f.fiber x.1) = k} =
          Nat.card {y : ↥(Set.range g) // Nat.card ↥(g.fiber y.1) = k} := fun k ↦ by
      rw [← count_parts_toPartition, ← count_parts_toPartition, hp]
    let ek : ∀ k : ℕ,
        {x : ↥(Set.range f) // Nat.card ↥(f.fiber x.1) = k} ≃
          {y : ↥(Set.range g) // Nat.card ↥(g.fiber y.1) = k} :=
      fun k ↦ equivOfNatCardEq (hcount k)
    let ef : (Σ k : ℕ, {x : ↥(Set.range f) // Nat.card ↥(f.fiber x.1) = k}) ≃ ↥(Set.range f) :=
      Equiv.sigmaFiberEquiv fun x : ↥(Set.range f) ↦ Nat.card ↥(f.fiber x.1)
    let eg : (Σ k : ℕ, {y : ↥(Set.range g) // Nat.card ↥(g.fiber y.1) = k}) ≃ ↥(Set.range g) :=
      Equiv.sigmaFiberEquiv fun y : ↥(Set.range g) ↦ Nat.card ↥(g.fiber y.1)
    let h : ↥(Set.range f) ≃ ↥(Set.range g) :=
      ef.symm.trans ((Equiv.sigmaCongrRight ek).trans eg)
    refine ⟨h, fun x ↦ ?_⟩
    exact (ek (Nat.card ↥(f.fiber x.1)) ⟨x, rfl⟩).2.symm
  · rintro ⟨σ, rfl⟩
    exact (toPartition_smul σ f).symm

private theorem exists_parts_toPartition_eq_fin {n : ℕ} (p : Nat.Partition n) :
    ∃ f : IdempotentEnd (Fin n), f.toPartition.parts = p.parts := by
  obtain ⟨c, rfl⟩ := Nat.Partition.ofComposition_surj p
  let rep : Fin c.length → Fin n := fun i ↦ c.embedding i ⟨0, c.one_le_blocksFun i⟩
  have hrep_idx : ∀ i : Fin c.length, c.index (rep i) = i :=
    fun i ↦ c.index_embedding i ⟨0, c.one_le_blocksFun i⟩
  have hrep_inj : Function.Injective rep :=
    fun i₁ i₂ h ↦ (hrep_idx i₁).symm.trans ((congrArg c.index h).trans (hrep_idx i₂))
  let f : IdempotentEnd (Fin n) :=
    ⟨fun j ↦ rep (c.index j), funext fun j ↦ by
      change rep (c.index (rep (c.index j))) = rep (c.index j)
      rw [hrep_idx]⟩
  let hrange : Fin c.length ≃ ↥(Set.range f) :=
    { toFun := fun i ↦ ⟨rep i, mem_range_iff.mpr (congrArg rep (hrep_idx i))⟩
      invFun := fun y ↦ c.index y.1
      left_inv := hrep_idx
      right_inv := fun y ↦ Subtype.ext (apply_eq_self_of_mem_range y.2) }
  have hfib_card : ∀ i : Fin c.length, Nat.card ↥(f.fiber (rep i)) = c.blocksFun i := by
    intro i
    have hset : f.fiber (rep i) = Set.range (c.embedding i) := by
      ext j
      rw [mem_fiber_iff, c.mem_range_embedding_iff']
      change rep (c.index j) = rep i ↔ i = c.index j
      exact ⟨fun h ↦ (hrep_inj h).symm, fun h ↦ congrArg rep h.symm⟩
    have embEquiv : Fin (c.blocksFun i) ≃ ↥(f.fiber (rep i)) :=
      (Equiv.ofInjective (c.embedding i) (c.embedding i).injective).trans (Set.equivOfEq hset.symm)
    exact Nat.card_eq_of_equiv_fin embEquiv.symm
  refine ⟨f, ?_⟩
  rw [parts_toPartition_def]
  let _ : Fintype ↥(Set.range f) := Fintype.ofFinite ↥(Set.range f)
  have huniv :
      (Finset.univ : Finset ↥(Set.range f)).val =
        (Finset.univ : Finset (Fin c.length)).val.map hrange := by
    have hmap : Finset.map hrange.toEmbedding Finset.univ = Finset.univ := by simp
    exact (congrArg Finset.val hmap).symm
  rw [huniv, Multiset.map_map]
  have hcomp :
      ((fun x : ↥(Set.range f) ↦ Nat.card ↥(f.fiber x.1)) ∘ hrange) = c.blocksFun :=
    funext fun i ↦ by
      change Nat.card ↥(f.fiber (rep i)) = c.blocksFun i
      exact hfib_card i
  rw [hcomp, Nat.Partition.ofComposition_parts, ← c.ofFn_blocksFun, List.ofFn_eq_map]
  rfl

variable (X) in
/-- Every integer partition of `Fintype.card X` is induced by some idempotent transformation
$f \in I(X)$ (including the empty partition when $X$ is empty). -/
theorem toPartition_surjective :
    Function.Surjective (IdempotentEnd.toPartition (X := X)) := by
  intro p
  obtain ⟨f₀, hf₀⟩ := exists_parts_toPartition_eq_fin p
  refine ⟨congrEquiv (Fintype.equivFin X).symm f₀, Nat.Partition.ext ?_⟩
  rw [parts_toPartition_congrEquiv (Fintype.equivFin X).symm f₀, hf₀]

/-- Computable decidability of the orbit relation of `Equiv.Perm X` on `IdempotentEnd X` for a
finite type `X` with decidable equality. -/
instance instDecidableRelOrbitRelPerm [DecidableEq X] :
    DecidableRel (MulAction.orbitRel (Equiv.Perm X) (IdempotentEnd X)).r :=
  fun f g ↦ decidable_of_iff (∃ σ : Equiv.Perm X, σ • g = f) Iff.rfl

/-- Computable `Fintype` structure on conjugation orbits of `IdempotentEnd X` under `Equiv.Perm X`
for a finite type `X` with decidable equality. -/
instance instFintypeOrbitsPerm [DecidableEq X] :
    Fintype (MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X)) :=
  @Quotient.fintype _ _ (MulAction.orbitRel (Equiv.Perm X) (IdempotentEnd X))
    instDecidableRelOrbitRelPerm

variable (X) in
/-- Canonical bijection between conjugation orbits of idempotent transformations $I(X)$ under
$\mathrm{Perm}(X)$ and integer partitions of $|X|$. -/
noncomputable def orbitsEquivPartition :
    MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X) ≃
      Nat.Partition (Fintype.card X) :=
  Equiv.ofBijective
    (Quotient.lift (IdempotentEnd.toPartition (X := X)) fun _ g ⟨σ, hσ⟩ ↦
      hσ ▸ toPartition_smul σ g)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun f g hfg ↦ by
        obtain ⟨σ, rfl⟩ := (toPartition_eq_toPartition_iff f g).mp hfg
        exact MulAction.orbitRel.Quotient.quotient_smul_eq.symm) h,
      fun p ↦ by
        obtain ⟨f, rfl⟩ := toPartition_surjective X p
        exact ⟨⟦f⟧, rfl⟩⟩

/-- `IdempotentEnd.orbitsEquivPartition X` maps the orbit `⟦f⟧` to `f.toPartition`. -/
@[simp, grind =]
theorem orbitsEquivPartition_mk (f : IdempotentEnd X) :
    orbitsEquivPartition X ⟦f⟧ = f.toPartition :=
  rfl

variable (X) in
/-- The number of conjugation orbits (`Nat.card`) of idempotent transformations on a finite type $X$
equals the number of integer partitions of $|X|$. -/
theorem natCard_orbits_eq_card_partition :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X)) =
      Fintype.card (Nat.Partition (Fintype.card X)) :=
  (Nat.card_congr (orbitsEquivPartition X)).trans Nat.card_eq_fintype_card

variable (X) in
/-- `Fintype.card` form of `IdempotentEnd.natCard_orbits_eq_card_partition` for a finite type $X$
with decidable equality. -/
theorem card_orbits_eq_card_partition [DecidableEq X] :
    Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X)) =
      Fintype.card (Nat.Partition (Fintype.card X)) :=
  Fintype.card_congr (orbitsEquivPartition X)

/-- For every conjugation orbit $\omega$ of $I(X)$, the number of parts of
`orbitsEquivPartition X ω` equals `orbitRangeCard X ω`. -/
@[simp, grind =]
theorem card_parts_orbitsEquivPartition
    (ω : MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X)) :
    (orbitsEquivPartition X ω).parts.card = orbitRangeCard X ω :=
  Quotient.inductionOn ω fun f ↦ (card_parts_toPartition f).trans (orbitRangeCard_mk f).symm

variable (X) in
/-- Bijection between conjugation orbits of idempotent transformations $f \in I(X)$ with
$|\mathrm{Im}(f)| = k$ under $\mathrm{Perm}(X)$ and integer partitions of $|X|$ into $k$ parts. -/
noncomputable def orbitsWithRangeCardEquivPartitionsWithPartsCard (k : ℕ) :
    {ω : MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X) //
        IdempotentEnd.orbitRangeCard X ω = k} ≃
      {p : Nat.Partition (Fintype.card X) // p.parts.card = k} :=
  Equiv.subtypeEquiv (orbitsEquivPartition X) fun ω ↦ by
    rw [card_parts_orbitsEquivPartition]

/-- Coerced forward evaluation of `orbitsWithRangeCardEquivPartitionsWithPartsCard`. -/
@[simp, grind =]
theorem coe_orbitsWithRangeCardEquivPartitionsWithPartsCard_apply (k : ℕ)
    (ω : {ω : MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X) //
      IdempotentEnd.orbitRangeCard X ω = k}) :
    (orbitsWithRangeCardEquivPartitionsWithPartsCard X k ω :
        Nat.Partition (Fintype.card X)) =
      orbitsEquivPartition X ω.1 :=
  rfl

/-- Coerced inverse evaluation of `orbitsWithRangeCardEquivPartitionsWithPartsCard`. -/
@[simp, grind =]
theorem coe_orbitsWithRangeCardEquivPartitionsWithPartsCard_symm_apply (k : ℕ)
    (p : {p : Nat.Partition (Fintype.card X) // p.parts.card = k}) :
    ((orbitsWithRangeCardEquivPartitionsWithPartsCard X k).symm p :
        MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X)) =
      (orbitsEquivPartition X).symm p.1 :=
  rfl

end FintypeType

end IdempotentEnd

/-! ### Orbit–Partition Correspondence for Representations of the Free Idempotent Monoid -/

namespace MonoidRepresentation

/-- Computable bijection between $\mathrm{Perm}(X)$-conjugation orbits of representations of
`FreeIdempotentMonoidOne` on $X$ and $\mathrm{Perm}(X)$-conjugation orbits of `IdempotentEnd X`,
induced by `MonoidRepresentation.freeIdempotentMulActionEquiv X`. -/
def freeIdempotentOrbitsEquiv (X : Type u) :
    MulAction.orbitRel.Quotient (Equiv.Perm X)
        (MonoidRepresentation FreeIdempotentMonoidOne X) ≃
      MulAction.orbitRel.Quotient (Equiv.Perm X) (IdempotentEnd X) :=
  Quotient.congr (freeIdempotentMulActionEquiv X).toEquiv fun ρ₁ ρ₂ ↦
    exists_congr fun σ ↦ by
      dsimp only
      rw [MulActionEquiv.apply_eq_toEquiv, MulActionEquiv.apply_eq_toEquiv,
        ← (freeIdempotentMulActionEquiv X).map_smul σ ρ₂]
      exact (EquivLike.apply_eq_iff_eq (freeIdempotentMulActionEquiv X)).symm

/-- `freeIdempotentOrbitsEquiv X` maps the orbit `⟦ρ⟧` to the orbit
`⟦freeIdempotentMulActionEquiv X ρ⟧`. -/
@[simp, grind =]
theorem freeIdempotentOrbitsEquiv_mk {X : Type u}
    (ρ : MonoidRepresentation FreeIdempotentMonoidOne X) :
    freeIdempotentOrbitsEquiv X ⟦ρ⟧ = ⟦freeIdempotentMulActionEquiv X ρ⟧ :=
  rfl

/-- `(freeIdempotentOrbitsEquiv X).symm` maps the orbit `⟦f⟧` to the orbit
`⟦(freeIdempotentMulActionEquiv X).symm f⟧`. -/
@[simp, grind =]
theorem freeIdempotentOrbitsEquiv_symm_mk {X : Type u} (f : IdempotentEnd X) :
    (freeIdempotentOrbitsEquiv X).symm ⟦f⟧ =
      ⟦MulActionEquiv.symm (freeIdempotentMulActionEquiv X) f⟧ := by
  change Quotient.mk'' ((freeIdempotentMulActionEquiv X).toEquiv.symm f) = _
  rw [← MulActionEquiv.toEquiv_symm, MulActionEquiv.apply_eq_toEquiv]

/-- Canonical bijection between $\mathrm{Perm}(X)$-conjugation orbits of set-theoretic
representations of `FreeIdempotentMonoidOne` on a finite type $X$ and integer partitions of
$|X|$. -/
noncomputable def freeIdempotentOrbitsEquivPartition (X : Type u) [Fintype X] :
    MulAction.orbitRel.Quotient (Equiv.Perm X)
        (MonoidRepresentation FreeIdempotentMonoidOne X) ≃
      Nat.Partition (Fintype.card X) :=
  (freeIdempotentOrbitsEquiv X).trans (IdempotentEnd.orbitsEquivPartition X)

/-- `freeIdempotentOrbitsEquivPartition X` maps `⟦ρ⟧` to the partition induced by
`freeIdempotentMulActionEquiv X ρ`. -/
@[simp, grind =]
theorem freeIdempotentOrbitsEquivPartition_mk {X : Type u} [Fintype X]
    (ρ : MonoidRepresentation FreeIdempotentMonoidOne X) :
    freeIdempotentOrbitsEquivPartition X ⟦ρ⟧ = (freeIdempotentMulActionEquiv X ρ).toPartition :=
  rfl

/-- The number of conjugation orbits (`Nat.card`) of representations of `FreeIdempotentMonoidOne` on
a finite type $X$ equals the number of integer partitions of $|X|$. -/
theorem natCard_freeIdempotentOrbits_eq_card_partition (X : Type u) [Fintype X] :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm X)
        (MonoidRepresentation FreeIdempotentMonoidOne X)) =
      Fintype.card (Nat.Partition (Fintype.card X)) :=
  (Nat.card_congr (freeIdempotentOrbitsEquivPartition X)).trans Nat.card_eq_fintype_card

end MonoidRepresentation

/-! ### Concrete Benchmark Witnesses on `Fin 3` and `Fin 0` -/

namespace IdempotentEnd

/-- The $10$ idempotent transformations on `Fin 3` decompose into exactly $3$ conjugation orbits
under `Equiv.Perm (Fin 3)`, corresponding to the $3$ partitions $3$, $2 + 1$, and $1 + 1 + 1$. -/
theorem card_orbits_fin_three :
    Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 3)) (IdempotentEnd (Fin 3))) =
      3 := by
  rw [card_orbits_eq_card_partition, Fintype.card_fin]
  let p₁ : Nat.Partition 3 := ⟨{3}, by simp, rfl⟩
  let p₂ : Nat.Partition 3 := ⟨{2, 1}, by simp, rfl⟩
  let p₃ : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, rfl⟩
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) = {p₁, p₂, p₃} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h3 : 3 ∈ p.parts
    · left
      let e3 := Nat.Partition.partitionWithPartEquiv (n := 3) (a := 3) (by decide) (by decide)
      have he3 : e3 ⟨p, h3⟩ = e3 ⟨p₁, by simp [p₁]⟩ :=
        @Subsingleton.elim (Nat.Partition 0) inferInstance _ _
      exact congrArg Subtype.val (e3.injective he3)
    · by_cases h2 : 2 ∈ p.parts
      · right; left
        let e2 := Nat.Partition.partitionWithPartEquiv (n := 3) (a := 2) (by decide) (by decide)
        have he2 : e2 ⟨p, h2⟩ = e2 ⟨p₂, by simp [p₂]⟩ :=
          @Subsingleton.elim (Nat.Partition 1) inferInstance _ _
        exact congrArg Subtype.val (e2.injective he2)
      · right; right
        have hall1 : ∀ x ∈ p.parts, x = 1 := fun x hx ↦ by
          have hxpos : 0 < x := p.parts_pos hx
          have hxle : x ≤ 3 := p.le_of_mem_parts hx
          have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ hx)
          have hx2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx)
          omega
        have hrep : p.parts = Multiset.replicate p.parts.card 1 :=
          Multiset.eq_replicate_card.mpr hall1
        have hcard : p.parts.card = 3 := by
          have hsum := congrArg Multiset.sum hrep
          rw [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
          exact hsum.symm
        exact Nat.Partition.ext (hrep.trans (by rw [hcard]; rfl))
  have h12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun q ↦ q.parts.card) h
    simp [p₁, p₂] at this
  have h13 : p₁ ≠ p₃ := fun h ↦ by
    have := congrArg (fun q ↦ q.parts.card) h
    simp [p₁, p₃] at this
  have h23 : p₂ ≠ p₃ := fun h ↦ by
    have := congrArg (fun q ↦ q.parts.card) h
    simp [p₂, p₃] at this
  rw [Fintype.card, huniv, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- On the empty type `Fin 0`, there is a unique conjugation orbit of idempotent transformations,
matching the unique empty partition of $0$. -/
theorem card_orbits_fin_zero :
    Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 0)) (IdempotentEnd (Fin 0))) =
      1 := by
  rw [card_orbits_eq_card_partition, Fintype.card_fin]
  exact Fintype.card_unique

end IdempotentEnd

end Papers.arxiv_2308_10177
