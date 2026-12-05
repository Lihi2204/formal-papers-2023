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

public import Papers.arxiv_2308_10177.Orbits
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Isotropy Subgroups of Idempotent Transformations Under Permutation Conjugation

This module formalizes the second part of Section 4 (`\label{sec:orbits_isotropy}`, lines 177–231)
of Charlotte Aten, *A partition formula from idempotents* (`arXiv:2308.10177v1`,
`idempotents2023.tex`) under standard Lean axioms.

Given an arbitrary type $X$ and an idempotent transformation $f \in I(X)$, the map
$\eta : \mathrm{Im}(f) \to \mathcal{P}(X)$ groups image points into equivalence classes of equal
fiber cardinality:
$$\eta(x) \coloneqq \{y \in \mathrm{Im}(f) \mid |f^{-1}(x)| = |f^{-1}(y)|\}.$$
For each class $U \in \mathrm{Im}(\eta)$ and representative $x_U \in U$, the paper constructs the
group $\mathbf{G}_U$ on $K_U \times H_U = A_U^U \times \Sigma(U)$, where
$A_U = \Sigma(f^{-1}(x_U) \setminus \{x_U\})$ permutes the punctured fiber over $x_U$ and
$\alpha(h)((a_u)_{u \in U}) \coloneqq (a_{h(u)})_{u \in U}$ shifts coordinates along
$h \in \Sigma(U)$. We establish the group structure on $\mathbf{G}_U$, prove independence of the
choice of representative $x_U \in U$, construct the explicit group isomorphism with
`TauCeti.WreathProduct`, deduce the finite cardinality formula
$|\mathbf{G}_U| = (|f^{-1}(x_U)| - 1)!^{|U|} |U|!$, and prove in full arbitrary-type generality
that the stabilizer subgroup of $f$ in $\mathrm{Perm}(X)$ decomposes as the direct product
$$\mathbf{Stab}(f) \cong \prod_{U \in \mathrm{Im}(\eta)} \mathbf{G}_U.$$

## Main declarations

- `IdempotentEnd.eta`, `IdempotentEnd.sigmaRangeEtaEquivRange`, `IdempotentEnd.repOfMemRangeEta`:
  equicardinal image classes $\eta(x)$, the computable disjoint-union decomposition
  $\bigl(\sum_{U \in \mathrm{Im}(\eta)} U\bigr) \simeq \mathrm{Im}(f)$, and chosen class
  representatives $x_U \in U$.
- `IdempotentEnd.puncturedFiber`, `IdempotentEnd.optionPuncturedFiberEquivFiber`,
  `IdempotentEnd.cardinalMk_puncturedFiber_eq_of_mem_range_eta`,
  `IdempotentEnd.natCard_puncturedFiber_of_mem_range`: punctured fibers
  $f^{-1}(x) \setminus \{x\}$, their `Option` decomposition inside $f^{-1}(x)$, equicardinality of
  punctured fibers across any class $U \in \mathrm{Im}(\eta)$ (valid for finite and infinite
  fibers), and the finite cardinality formula $|f^{-1}(x) \setminus \{x\}| = |f^{-1}(x)| - 1$.
- `IdempotentEnd.isotropyCoordShift`, `IdempotentEnd.isotropyCoordShift_mul`,
  `IdempotentEnd.isotropyCoordShiftOpHom`, `IdempotentEnd.isotropyCoordShift_inv_eq_mulAutArrow`:
  the coordinate-shift automorphism $\alpha(h)((a_u)_{u \in U}) = (a_{h(u)})_{u \in U}$, its
  anti-homomorphism composition law, and its relation to `mulAutArrow`.
- `IdempotentEnd.threeByThreeFinNine`, `IdempotentEnd.threeByThreeFinNineEtaClass`,
  `IdempotentEnd.exists_isotropyCoordShift_mul_ne_on_fin_nine`: concrete idempotent on `Fin 9`
  with three fibers of size $3$ witnessing non-multiplicativity of $\alpha$ as an unreversed
  homomorphism.
- `IdempotentEnd.IsotropyFactorWithRep`, `IdempotentEnd.instGroupIsotropyFactorWithRep`,
  `IdempotentEnd.IsotropyFactorWithRep.mulEquivOfRep`,
  `IdempotentEnd.IsotropyFactorWithRep.mulEquivWreathProduct`, `IdempotentEnd.IsotropyFactor`,
  `IdempotentEnd.natCard_isotropyFactorWithRep`, `IdempotentEnd.natCard_isotropyFactor`: the group
  $\mathbf{G}_U$, isomorphism invariance under changing the representative $x_U \in U$, bridge to
  `TauCeti.WreathProduct`, and finite cardinality formulas.
- `IdempotentEnd.stabilizerEtaPermHom`, `IdempotentEnd.puncturedFiberEquiv`,
  `IdempotentEnd.isotropyComponentHom`, `IdempotentEnd.isotropyComponentHom_surjective`,
  `IdempotentEnd.stabilizerMulEquivPi`: component homomorphisms
  $\gamma_U : \mathbf{Stab}(f) \to \mathbf{G}_U$, their surjectivity, and the full direct-product
  group isomorphism $\mathbf{Stab}(f) \simeq* \prod_{U \in \mathrm{Im}(\eta)} \mathbf{G}_U$.

## Source correspondence

Corresponds to `idempotents2023.tex` (`arXiv:2308.10177v1`),
Section 4 (`\label{sec:orbits_isotropy}`, lines 177–231):
- Definition 1 (`The group G_U`, lines 179–181): `IdempotentEnd.eta`,
  `IdempotentEnd.sigmaRangeEtaEquivRange`, `IdempotentEnd.puncturedFiber`,
  `IdempotentEnd.repOfMemRangeEta`, `IdempotentEnd.isotropyCoordShift`,
  `IdempotentEnd.IsotropyFactorWithRep`, `IdempotentEnd.IsotropyFactor`
- Group verification, anti-homomorphism law for $\alpha$, and independence of representative
  $x_U \in U$ (lines 183–193): `IdempotentEnd.isotropyCoordShift_one`,
  `IdempotentEnd.isotropyCoordShift_inv`, `IdempotentEnd.isotropyCoordShift_mul`,
  `IdempotentEnd.isotropyCoordShiftOpHom`,
  `IdempotentEnd.exists_isotropyCoordShift_mul_ne_on_fin_nine`,
  `IdempotentEnd.instGroupIsotropyFactorWithRep`,
  `IdempotentEnd.IsotropyFactorWithRep.mulEquivOfRep`,
  `IdempotentEnd.IsotropyFactorWithRep.mulEquivWreathProduct`,
  `IdempotentEnd.natCard_isotropyFactorWithRep`, `IdempotentEnd.natCard_isotropyFactor`
- Proposition 6 (lines 195–231): `IdempotentEnd.stabilizerEtaPermHom`,
  `IdempotentEnd.puncturedFiberEquiv`, `IdempotentEnd.isotropyComponentHom`,
  `IdempotentEnd.isotropyComponentHom_surjective`, `IdempotentEnd.stabilizerMulEquivPi`
-/

universe u v

@[expose] public section

namespace Papers.arxiv_2308_10177

namespace IdempotentEnd

/-! ### Equicardinal Image Classes `η` and Punctured Fibers -/

section EtaAndPuncturedFiber

variable {X : Type u}

/-- The equicardinal image class
$\eta(x) = \{y \in \mathrm{Im}(f) \mid |f^{-1}(x)| = |f^{-1}(y)|\} \subseteq X$ of an image
element $x \in \mathrm{Im}(f)$ of an idempotent transformation $f \in I(X)$. -/
def eta (f : IdempotentEnd X) (x : ↥(Set.range f)) : Set X :=
  {y : X | y ∈ Set.range f ∧ Cardinal.mk ↥(f.fiber x.1) = Cardinal.mk ↥(f.fiber y)}

/-- Definitional formula for `IdempotentEnd.eta`. -/
theorem eta_def (f : IdempotentEnd X) (x : ↥(Set.range f)) :
    f.eta x = {y : X | y ∈ Set.range f ∧ Cardinal.mk ↥(f.fiber x.1) = Cardinal.mk ↥(f.fiber y)} :=
  rfl

/-- Membership in `f.eta x` holds if and only if $y \in \mathrm{Im}(f)$ and the fibers $f^{-1}(x)$
and $f^{-1}(y)$ have the same cardinality. -/
@[simp, grind =]
theorem mem_eta_iff {f : IdempotentEnd X} {x : ↥(Set.range f)} {y : X} :
    y ∈ f.eta x ↔ y ∈ Set.range f ∧ Cardinal.mk ↥(f.fiber x.1) = Cardinal.mk ↥(f.fiber y) :=
  Iff.rfl

/-- Every image element $x \in \mathrm{Im}(f)$ belongs to its own equicardinal class `f.eta x`. -/
theorem self_mem_eta (f : IdempotentEnd X) (x : ↥(Set.range f)) : x.1 ∈ f.eta x := ⟨x.2, rfl⟩

/-- Every equicardinal image class `f.eta x` is nonempty. -/
theorem eta_nonempty (f : IdempotentEnd X) (x : ↥(Set.range f)) : (f.eta x).Nonempty :=
  ⟨x.1, f.self_mem_eta x⟩

/-- Every equicardinal image class `f.eta x` is contained in `Set.range f`. -/
theorem eta_subset_range (f : IdempotentEnd X) (x : ↥(Set.range f)) : f.eta x ⊆ Set.range f :=
  fun _ hy ↦ hy.1

/-- Every set $U \in \mathrm{Im}(\eta)$ is contained in `Set.range f`. -/
theorem subset_range_of_mem_range_eta {f : IdempotentEnd X} {U : Set X}
    (hU : U ∈ Set.range f.eta) : U ⊆ Set.range f := by
  obtain ⟨x, rfl⟩ := hU; exact f.eta_subset_range x

/-- Every set $U \in \mathrm{Im}(\eta)$ is nonempty. -/
theorem nonempty_of_mem_range_eta {f : IdempotentEnd X} {U : Set X}
    (hU : U ∈ Set.range f.eta) : U.Nonempty := by
  obtain ⟨x, rfl⟩ := hU; exact f.eta_nonempty x

/-- Two image elements $x_1, x_2 \in \mathrm{Im}(f)$ have equal `eta`-classes if and only if their
fibers have equal cardinality. -/
@[simp, grind =]
theorem eta_eq_eta_iff {f : IdempotentEnd X} {x₁ x₂ : ↥(Set.range f)} :
    f.eta x₁ = f.eta x₂ ↔ Cardinal.mk ↥(f.fiber x₁.1) = Cardinal.mk ↥(f.fiber x₂.1) := by
  refine ⟨fun h ↦ ?_, fun hc ↦ by ext y; simp [hc]⟩
  have hx₂ : x₂.1 ∈ f.eta x₁ := by rw [h]; exact f.self_mem_eta x₂
  exact (mem_eta_iff.mp hx₂).2

/-- For any class $U \in \mathrm{Im}(\eta)$ and any element $u \in U$, the class of $u$ equals
$U$. -/
theorem eta_eq_of_mem {f : IdempotentEnd X} {U : ↥(Set.range f.eta)} (u : ↥U.1) :
    f.eta ⟨u.1, subset_range_of_mem_range_eta U.2 u.2⟩ = U.1 := by
  obtain ⟨x, hx⟩ := U.2
  have hu : u.1 ∈ f.eta x := by rw [hx]; exact u.2
  exact (eta_eq_eta_iff.mpr hu.2.symm).trans hx

/-- Distinct classes in `Set.range f.eta` are pairwise disjoint. -/
theorem disjoint_of_mem_range_eta {f : IdempotentEnd X} {U₁ U₂ : Set X}
    (hU₁ : U₁ ∈ Set.range f.eta) (hU₂ : U₂ ∈ Set.range f.eta) (hne : U₁ ≠ U₂) :
    Disjoint U₁ U₂ := by
  obtain ⟨x₁, rfl⟩ := hU₁; obtain ⟨x₂, rfl⟩ := hU₂
  exact Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hne (eta_eq_eta_iff.mpr (hy₁.2.trans hy₂.2.symm))

/-- Computable bijection between the disjoint union $\sum_{U \in \mathrm{Im}(\eta)} U$ of
equicardinal image classes and $\mathrm{Im}(f)$. -/
def sigmaRangeEtaEquivRange (f : IdempotentEnd X) :
    (Σ U : ↥(Set.range f.eta), ↥U.1) ≃ ↥(Set.range f) where
  toFun p := ⟨p.2.1, subset_range_of_mem_range_eta p.1.2 p.2.2⟩
  invFun x := ⟨⟨f.eta x, ⟨x, rfl⟩⟩, ⟨x.1, f.self_mem_eta x⟩⟩
  left_inv := fun ⟨U, u, hu⟩ ↦ by
    obtain ⟨w, hw⟩ := subset_range_of_mem_range_eta U.2 hu
    let x : ↥(Set.range f) := ⟨u, ⟨w, hw⟩⟩
    have hU : U = ⟨f.eta x, ⟨x, rfl⟩⟩ := (Subtype.ext (f.eta_eq_of_mem ⟨u, hu⟩)).symm
    subst hU; rfl
  right_inv _ := rfl

/-- Coerced forward evaluation of `IdempotentEnd.sigmaRangeEtaEquivRange`. -/
@[simp, grind =]
theorem coe_sigmaRangeEtaEquivRange_apply (f : IdempotentEnd X)
    (p : Σ U : ↥(Set.range f.eta), ↥U.1) : (f.sigmaRangeEtaEquivRange p : X) = p.2.1 := rfl

/-- First projection of `IdempotentEnd.sigmaRangeEtaEquivRange.symm x`. -/
@[simp, grind =]
theorem sigmaRangeEtaEquivRange_symm_fst_coe (f : IdempotentEnd X) (x : ↥(Set.range f)) :
    ((f.sigmaRangeEtaEquivRange.symm x).1 : Set X) = f.eta x := rfl

/-- Second projection of `IdempotentEnd.sigmaRangeEtaEquivRange.symm x` in `X`. -/
@[simp, grind =]
theorem coe_sigmaRangeEtaEquivRange_symm_snd (f : IdempotentEnd X) (x : ↥(Set.range f)) :
    ((f.sigmaRangeEtaEquivRange.symm x).2 : X) = x.1 := rfl

/-- The punctured fiber $f^{-1}(x) \setminus \{x\} = \{y \in X \mid f(y) = x \wedge y \neq x\}$
of an idempotent transformation $f \in I(X)$ over a point $x \in X$. -/
def puncturedFiber (f : IdempotentEnd X) (x : X) : Set X := f.fiber x \ {x}

/-- Definitional formula for `IdempotentEnd.puncturedFiber`. -/
theorem puncturedFiber_def (f : IdempotentEnd X) (x : X) : f.puncturedFiber x = f.fiber x \ {x} :=
  rfl

/-- An element $y \in X$ belongs to `f.puncturedFiber x` if and only if $f(y) = x$ and
$y \neq x$. -/
@[simp, grind =]
theorem mem_puncturedFiber_iff {f : IdempotentEnd X} {x y : X} :
    y ∈ f.puncturedFiber x ↔ f y = x ∧ y ≠ x := by simp [puncturedFiber_def]

/-- Every punctured fiber is contained in the corresponding full fiber. -/
theorem puncturedFiber_subset_fiber (f : IdempotentEnd X) (x : X) :
    f.puncturedFiber x ⊆ f.fiber x := Set.sdiff_subset

/-- The basepoint $x$ does not belong to `f.puncturedFiber x`. -/
theorem self_notMem_puncturedFiber (f : IdempotentEnd X) (x : X) : x ∉ f.puncturedFiber x := by
  simp

/-- Decomposition of the fiber $f^{-1}(x)$ over an image point $x \in \mathrm{Im}(f)$ into `none`
(representing the fixed point $x$) and `some y` for $y \in f^{-1}(x) \setminus \{x\}$. -/
noncomputable def optionPuncturedFiberEquivFiber {f : IdempotentEnd X} {x : X}
    (hx : x ∈ Set.range f) : Option ↥(f.puncturedFiber x) ≃ ↥(f.fiber x) where
  toFun
    | none => ⟨x, self_mem_fiber_of_mem_range hx⟩
    | some y => ⟨y.1, y.2.1⟩
  invFun z :=
    @dite _ (z.1 = x) (Classical.decEq X z.1 x)
      (fun _ ↦ none)
      (fun hne ↦ some ⟨z.1, mem_puncturedFiber_iff.mpr ⟨mem_fiber_iff.mp z.2, hne⟩⟩)
  left_inv
    | none => by simp
    | some y => by simp [(mem_puncturedFiber_iff.mp y.2).2]
  right_inv z := by by_cases h : z.1 = x <;> simp [h, Subtype.ext_iff]

/-- `optionPuncturedFiberEquivFiber hx` sends `none` to the fixed point $x$. -/
@[simp, grind =]
theorem coe_optionPuncturedFiberEquivFiber_none {f : IdempotentEnd X} {x : X}
    (hx : x ∈ Set.range f) : (optionPuncturedFiberEquivFiber hx none : X) = x := rfl

/-- `optionPuncturedFiberEquivFiber hx` sends `some y` to $y$. -/
@[simp, grind =]
theorem coe_optionPuncturedFiberEquivFiber_some {f : IdempotentEnd X} {x : X}
    (hx : x ∈ Set.range f) (y : ↥(f.puncturedFiber x)) :
    (optionPuncturedFiberEquivFiber hx (some y) : X) = y.1 := rfl

/-- Any two points $x_1, x_2$ in the same class $U \in \mathrm{Im}(\eta)$ have fibers of equal
cardinality. -/
theorem cardinalMk_fiber_eq_of_mem_range_eta (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (x₁ x₂ : ↥U.1) : Cardinal.mk ↥(f.fiber x₁.1) = Cardinal.mk ↥(f.fiber x₂.1) := by
  obtain ⟨x, hx⟩ := U.2
  have hx₁ : x₁.1 ∈ f.eta x := by rw [hx]; exact x₁.2
  have hx₂ : x₂.1 ∈ f.eta x := by rw [hx]; exact x₂.2
  exact hx₁.2.symm.trans hx₂.2

/-- For image elements $x_1, x_2 \in \mathrm{Im}(f)$ on an arbitrary type $X$ (finite or infinite),
the punctured fibers $f^{-1}(x_1) \setminus \{x_1\}$ and $f^{-1}(x_2) \setminus \{x_2\}$ have equal
cardinalities if and only if the full fibers $f^{-1}(x_1)$ and $f^{-1}(x_2)$ have equal
cardinalities. -/
theorem cardinalMk_puncturedFiber_eq_iff_cardinalMk_fiber_eq {f : IdempotentEnd X} {x₁ x₂ : X}
    (hx₁ : x₁ ∈ Set.range f) (hx₂ : x₂ ∈ Set.range f) :
    Cardinal.mk ↥(f.puncturedFiber x₁) = Cardinal.mk ↥(f.puncturedFiber x₂) ↔
      Cardinal.mk ↥(f.fiber x₁) = Cardinal.mk ↥(f.fiber x₂) := by
  refine ⟨fun hp ↦ ?_, fun hf ↦ ?_⟩
  · classical
    obtain ⟨e⟩ := Cardinal.eq.mp hp
    exact Cardinal.mk_congr ((optionPuncturedFiberEquivFiber hx₁).symm.trans
      ((Equiv.optionCongr e).trans (optionPuncturedFiberEquivFiber hx₂)))
  · classical
    obtain ⟨ψ⟩ := Cardinal.eq.mp hf
    let b₁ : ↥(f.fiber x₁) := ⟨x₁, self_mem_fiber_of_mem_range hx₁⟩
    let b₂ : ↥(f.fiber x₂) := ⟨x₂, self_mem_fiber_of_mem_range hx₂⟩
    let ϕ : ↥(f.fiber x₁) ≃ ↥(f.fiber x₂) := ψ.trans (Equiv.swap (ψ b₁) b₂)
    have hϕ : ϕ b₁ = b₂ := by simp [ϕ]
    have hϕ_symm : ϕ.symm b₂ = b₁ := ϕ.symm_apply_eq.mpr hϕ.symm
    refine Cardinal.mk_congr
      { toFun := fun y ↦ ⟨(ϕ ⟨y.1, y.2.1⟩).1, mem_puncturedFiber_iff.mpr
          ⟨mem_fiber_iff.mp (ϕ ⟨y.1, y.2.1⟩).2, fun h ↦ (mem_puncturedFiber_iff.mp y.2).2 <|
            congrArg Subtype.val <| ϕ.injective ((Subtype.ext h).trans hϕ.symm)⟩⟩
        invFun := fun z ↦ ⟨(ϕ.symm ⟨z.1, z.2.1⟩).1, mem_puncturedFiber_iff.mpr
          ⟨mem_fiber_iff.mp (ϕ.symm ⟨z.1, z.2.1⟩).2, fun h ↦ (mem_puncturedFiber_iff.mp z.2).2 <|
            congrArg Subtype.val <| ϕ.symm.injective ((Subtype.ext h).trans hϕ_symm.symm)⟩⟩
        left_inv := fun _ ↦ by ext; simp
        right_inv := fun _ ↦ by ext; simp }

/-- Any two points $x_1, x_2$ in the same class $U \in \mathrm{Im}(\eta)$ have punctured fibers of
equal cardinality, whether $X$ is finite or infinite. -/
theorem cardinalMk_puncturedFiber_eq_of_mem_range_eta (f : IdempotentEnd X)
    (U : ↥(Set.range f.eta)) (x₁ x₂ : ↥U.1) :
    Cardinal.mk ↥(f.puncturedFiber x₁.1) = Cardinal.mk ↥(f.puncturedFiber x₂.1) :=
  (cardinalMk_puncturedFiber_eq_iff_cardinalMk_fiber_eq
    (subset_range_of_mem_range_eta U.2 x₁.2) (subset_range_of_mem_range_eta U.2 x₂.2)).mpr
    (f.cardinalMk_fiber_eq_of_mem_range_eta U x₁ x₂)

/-- Canonical chosen representative $x_U \in U$ of an equicardinal image class
$U \in \mathrm{Im}(\eta)$ of $f \in I(X)$. -/
noncomputable def repOfMemRangeEta (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) : ↥U.1 :=
  ⟨(nonempty_of_mem_range_eta U.2).some, (nonempty_of_mem_range_eta U.2).some_mem⟩

/-- The canonical representative `f.repOfMemRangeEta U` lies in `Set.range f`. -/
theorem repOfMemRangeEta_mem_range (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) :
    (f.repOfMemRangeEta U).1 ∈ Set.range f :=
  subset_range_of_mem_range_eta U.2 (f.repOfMemRangeEta U).2

/-- On a finite type $X$, for every image element $x \in \mathrm{Im}(f)$, adding $1$ to the
cardinality of `f.puncturedFiber x` gives the cardinality of `f.fiber x`. -/
theorem natCard_puncturedFiber_add_one_of_mem_range [Finite X] {f : IdempotentEnd X} {x : X}
    (hx : x ∈ Set.range f) : Nat.card ↥(f.puncturedFiber x) + 1 = Nat.card ↥(f.fiber x) := by
  let _ : Fintype ↥(f.puncturedFiber x) := Fintype.ofFinite _
  let _ : Fintype ↥(f.fiber x) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, ← Fintype.card_option]
  exact Fintype.card_congr (optionPuncturedFiberEquivFiber hx)

/-- On a finite type $X$, for every image element $x \in \mathrm{Im}(f)$, the cardinality of the
punctured fiber $f^{-1}(x) \setminus \{x\}$ equals $|f^{-1}(x)| - 1$. -/
theorem natCard_puncturedFiber_of_mem_range [Finite X] {f : IdempotentEnd X} {x : X}
    (hx : x ∈ Set.range f) : Nat.card ↥(f.puncturedFiber x) = Nat.card ↥(f.fiber x) - 1 := by
  rw [← natCard_puncturedFiber_add_one_of_mem_range hx]; omega

end EtaAndPuncturedFiber

/-! ### Coordinate Shift Automorphism `α`, Anti-Homomorphism Law, and `Fin 9` Counterexample -/

section CoordShift

/-- Coordinate-shift group automorphism $\alpha(h) \in \mathrm{Aut}(U \to A)$ sending a family
$(a_u)_{u \in U}$ to $(a_{h(u)})_{u \in U}$ for $h \in \mathrm{Perm}(U)$. -/
def isotropyCoordShift {U : Type u} {A : Type v} [Group A] (h : Equiv.Perm U) :
    MulAut (U → A) where
  toFun a u := a (h u)
  invFun a u := a (h⁻¹ u)
  left_inv a := funext fun u ↦ by simp
  right_inv a := funext fun u ↦ by simp
  map_mul' _ _ := rfl

/-- Definitional formula for the forward map of `IdempotentEnd.isotropyCoordShift`. -/
theorem isotropyCoordShift_def {U : Type u} {A : Type v} [Group A] (h : Equiv.Perm U)
    (a : U → A) : isotropyCoordShift h a = fun u ↦ a (h u) := rfl

/-- Pointwise evaluation of `IdempotentEnd.isotropyCoordShift h`. -/
@[simp, grind =]
theorem isotropyCoordShift_apply {U : Type u} {A : Type v} [Group A] (h : Equiv.Perm U)
    (a : U → A) (u : U) : isotropyCoordShift h a u = a (h u) := rfl

/-- Pointwise evaluation of `(IdempotentEnd.isotropyCoordShift h).symm`. -/
@[simp, grind =]
theorem isotropyCoordShift_symm_apply {U : Type u} {A : Type v} [Group A] (h : Equiv.Perm U)
    (a : U → A) (u : U) : (isotropyCoordShift h).symm a u = a (h⁻¹ u) := rfl

/-- `IdempotentEnd.isotropyCoordShift` sends the identity permutation to the identity automorphism
of `U → A`. -/
@[simp, grind =]
theorem isotropyCoordShift_one {U : Type u} {A : Type v} [Group A] :
    isotropyCoordShift (1 : Equiv.Perm U) = (1 : MulAut (U → A)) := by ext; rfl

/-- `IdempotentEnd.isotropyCoordShift` commutes with group inversion. -/
@[simp, grind =]
theorem isotropyCoordShift_inv {U : Type u} {A : Type v} [Group A] (h : Equiv.Perm U) :
    isotropyCoordShift h⁻¹ = (isotropyCoordShift h : MulAut (U → A))⁻¹ := by ext; rfl

/-- Anti-homomorphism composition law for `IdempotentEnd.isotropyCoordShift`: under left-to-right
composition $(h_1 * h_2)(u) = h_1(h_2(u))$ in `Equiv.Perm U`, shifting by $h_1 * h_2$ equals
shifting first by $h_1$ and then by $h_2$, i.e. $\alpha(h_1 h_2) = \alpha(h_2) \circ \alpha(h_1)$.
-/
@[simp, grind =]
theorem isotropyCoordShift_mul {U : Type u} {A : Type v} [Group A] (h₁ h₂ : Equiv.Perm U) :
    isotropyCoordShift (h₁ * h₂ : Equiv.Perm U) =
      (isotropyCoordShift h₂ : MulAut (U → A)) * isotropyCoordShift h₁ := by ext; rfl

/-- Bundled group homomorphism `(Equiv.Perm U)ᵐᵒᵖ →* MulAut (U → A)` packaging the
anti-homomorphism `IdempotentEnd.isotropyCoordShift`. -/
def isotropyCoordShiftOpHom (U : Type u) (A : Type v) [Group A] :
    (Equiv.Perm U)ᵐᵒᵖ →* MulAut (U → A) where
  toFun h := isotropyCoordShift h.unop
  map_one' := isotropyCoordShift_one
  map_mul' h₁ h₂ := by rw [MulOpposite.unop_mul, isotropyCoordShift_mul]

/-- Evaluating `IdempotentEnd.isotropyCoordShiftOpHom` unwraps `MulOpposite` and applies
`IdempotentEnd.isotropyCoordShift`. -/
@[simp, grind =]
theorem isotropyCoordShiftOpHom_apply {U : Type u} {A : Type v} [Group A]
    (h : (Equiv.Perm U)ᵐᵒᵖ) : isotropyCoordShiftOpHom U A h = isotropyCoordShift h.unop := rfl

/-- Precomposing `IdempotentEnd.isotropyCoordShift` with inversion recovers Mathlib's covariant
coordinate action `mulAutArrow : Equiv.Perm U →* MulAut (U → A)`. -/
theorem isotropyCoordShift_inv_eq_mulAutArrow {U : Type u} {A : Type v} [Group A]
    (h : Equiv.Perm U) : (isotropyCoordShift h⁻¹ : MulAut (U → A)) = mulAutArrow h := by
  ext a u; simp

/-- Explicit idempotent transformation on `Fin 9` sending $i \mapsto 3 \lfloor i / 3 \rfloor$,
partitioning `Fin 9` into three fibers $\{0, 1, 2\}$, $\{3, 4, 5\}$, and $\{6, 7, 8\}$ of
cardinality $3$ over the image $\{0, 3, 6\}$. -/
def threeByThreeFinNine : IdempotentEnd (Fin 9) where
  toEnd := fun i ↦ ⟨(i.1 / 3) * 3, by omega⟩
  isIdempotent' := by
    funext i; apply Fin.ext
    change (((i.1 / 3) * 3) / 3) * 3 = (i.1 / 3) * 3; omega

/-- Pointwise evaluation of `IdempotentEnd.threeByThreeFinNine` on underlying natural numbers. -/
@[simp, grind =]
theorem val_threeByThreeFinNine_apply (i : Fin 9) : (threeByThreeFinNine i).1 = (i.1 / 3) * 3 := rfl

/-- The image $\{0, 3, 6\}$ of `threeByThreeFinNine` forms a single equicardinal class in
`Set.range threeByThreeFinNine.eta`. -/
def threeByThreeFinNineEtaClass : ↥(Set.range threeByThreeFinNine.eta) :=
  let x₀ : ↥(Set.range threeByThreeFinNine) := ⟨0, mem_range_iff.mpr rfl⟩
  ⟨threeByThreeFinNine.eta x₀, ⟨x₀, rfl⟩⟩

private theorem mem_threeByThreeFinNineEtaClass_of_mod_eq_zero {i : Fin 9} (hi : i.1 % 3 = 0) :
    i ∈ threeByThreeFinNineEtaClass.1 := by
  have hrange : i ∈ Set.range threeByThreeFinNine := by
    rw [mem_range_iff, Fin.ext_iff, val_threeByThreeFinNine_apply]; omega
  refine mem_eta_iff.mpr ⟨hrange, Cardinal.mk_congr ?_⟩
  refine
    { toFun := fun z ↦ ⟨⟨i.1 + z.1.1, by
          have hz : (z.1.1 / 3) * 3 = 0 := congrArg Fin.val (mem_fiber_iff.mp z.2)
          omega⟩, mem_fiber_iff.mpr <| Fin.ext <| by
          have hz : (z.1.1 / 3) * 3 = 0 := congrArg Fin.val (mem_fiber_iff.mp z.2)
          rw [val_threeByThreeFinNine_apply]; dsimp only; omega⟩
      invFun := fun w ↦ ⟨⟨w.1.1 - i.1, by omega⟩, mem_fiber_iff.mpr <| Fin.ext <| by
          have hw : (w.1.1 / 3) * 3 = i.1 := congrArg Fin.val (mem_fiber_iff.mp w.2)
          rw [val_threeByThreeFinNine_apply]; dsimp only; omega⟩
      left_inv := fun _ ↦ Subtype.ext <| Fin.ext <| by dsimp only; omega
      right_inv := fun w ↦ Subtype.ext <| Fin.ext <| by
        have hw : (w.1.1 / 3) * 3 = i.1 := congrArg Fin.val (mem_fiber_iff.mp w.2)
        dsimp only; omega }

/-- The underlying set of `threeByThreeFinNineEtaClass` is `{0, 3, 6}`. -/
theorem threeByThreeFinNineEtaClass_val :
    threeByThreeFinNineEtaClass.1 = ({0, 3, 6} : Set (Fin 9)) := by
  ext i
  constructor
  · intro hi
    have hfix : (i.1 / 3) * 3 = i.1 :=
      congrArg Fin.val (mem_range_iff.mp (subset_range_of_mem_range_eta
        threeByThreeFinNineEtaClass.2 hi))
    have hi9 : i.1 < 9 := i.2
    have hcases : i = 0 ∨ i = 3 ∨ i = 6 := by
      rcases (by omega : i.1 = 0 ∨ i.1 = 3 ∨ i.1 = 6) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    simpa using hcases
  · rintro (rfl | rfl | rfl) <;> exact mem_threeByThreeFinNineEtaClass_of_mod_eq_zero rfl

/-- On `Fin 9` with the idempotent transformation `threeByThreeFinNine`, its equicardinal image
class $U = \{0, 3, 6\}$, and representative $x_U = 0$, there exist permutations
$h_1, h_2 \in \mathrm{Perm}(U)$ for which
$\alpha(h_1 h_2) \neq \alpha(h_1) \circ \alpha(h_2)$ in
$\mathrm{Aut}(U \to \mathrm{Perm}(f^{-1}(0) \setminus \{0\}))$. -/
theorem exists_isotropyCoordShift_mul_ne_on_fin_nine :
    ∃ h₁ h₂ : Equiv.Perm ↥threeByThreeFinNineEtaClass.1,
      isotropyCoordShift
          (A := Equiv.Perm ↥(threeByThreeFinNine.puncturedFiber (0 : Fin 9))) (h₁ * h₂) ≠
        isotropyCoordShift h₁ * isotropyCoordShift h₂ := by
  classical
  let u₀ : ↥threeByThreeFinNineEtaClass.1 := ⟨0, mem_threeByThreeFinNineEtaClass_of_mod_eq_zero rfl⟩
  let u₃ : ↥threeByThreeFinNineEtaClass.1 := ⟨3, mem_threeByThreeFinNineEtaClass_of_mod_eq_zero rfl⟩
  let u₆ : ↥threeByThreeFinNineEtaClass.1 := ⟨6, mem_threeByThreeFinNineEtaClass_of_mod_eq_zero rfl⟩
  let p₁ : ↥(threeByThreeFinNine.puncturedFiber (0 : Fin 9)) :=
    ⟨1, mem_puncturedFiber_iff.mpr ⟨rfl, by decide⟩⟩
  let p₂ : ↥(threeByThreeFinNine.puncturedFiber (0 : Fin 9)) :=
    ⟨2, mem_puncturedFiber_iff.mpr ⟨rfl, by decide⟩⟩
  let τ : Equiv.Perm ↥(threeByThreeFinNine.puncturedFiber (0 : Fin 9)) := Equiv.swap p₁ p₂
  let h₁ : Equiv.Perm ↥threeByThreeFinNineEtaClass.1 := Equiv.swap u₀ u₃
  let h₂ : Equiv.Perm ↥threeByThreeFinNineEtaClass.1 := Equiv.swap u₃ u₆
  refine ⟨h₁, h₂, fun heq ↦ ?_⟩
  let a : ↥threeByThreeFinNineEtaClass.1 →
      Equiv.Perm ↥(threeByThreeFinNine.puncturedFiber (0 : Fin 9)) :=
    fun u ↦ if u = u₃ then τ else 1
  have heval : isotropyCoordShift (h₁ * h₂) a u₀ p₁ =
      ((isotropyCoordShift h₁ * isotropyCoordShift h₂ :
        MulAut (↥threeByThreeFinNineEtaClass.1 →
          Equiv.Perm ↥(threeByThreeFinNine.puncturedFiber (0 : Fin 9)))) a u₀) p₁ :=
    congrArg (fun φ : MulAut _ ↦ φ a u₀ p₁) heq
  have hu₀₃ : u₀ ≠ u₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hu₀₆ : u₀ ≠ u₆ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hu₃₆ : u₃ ≠ u₆ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hlhs : isotropyCoordShift (h₁ * h₂) a u₀ p₁ = p₂ := by
    simp [h₁, h₂, a, τ, Equiv.swap_apply_of_ne_of_ne hu₀₃ hu₀₆]
  have hrhs :
      ((isotropyCoordShift h₁ * isotropyCoordShift h₂ :
        MulAut (↥threeByThreeFinNineEtaClass.1 →
          Equiv.Perm ↥(threeByThreeFinNine.puncturedFiber (0 : Fin 9)))) a u₀) p₁ = p₁ := by
    simp [MulAut.mul_apply, h₁, h₂, a, hu₃₆.symm]
  exact hp₁₂ (hrhs.symm.trans (heval.symm.trans hlhs))

end CoordShift

/-! ### The Isotropy Factor Group `G_U` and Bridge to `TauCeti.WreathProduct` -/

section IsotropyFactor

variable {X : Type u}

/-- The isotropy factor group $\mathbf{G}_U$ of an idempotent transformation $f \in I(X)$
associated to a subset $U \subseteq X$ and a chosen representative $x_U \in X$, with carrier
$(U \to \mathrm{Perm}(f^{-1}(x_U) \setminus \{x_U\})) \times \mathrm{Perm}(U)$. -/
@[ext]
structure IsotropyFactorWithRep (f : IdempotentEnd X) (U : Set X) (xU : X) where
  /-- Base family $(a_u)_{u \in U} \in K_U = A_U^U$ of permutations of the punctured fiber
  $f^{-1}(x_U) \setminus \{x_U\}$. -/
  base : ↥U → Equiv.Perm ↥(f.puncturedFiber xU)
  /-- Top permutation $\varphi \in H_U = \mathrm{Perm}(U)$. -/
  top : Equiv.Perm ↥U

namespace IsotropyFactorWithRep

/-- Canonical bijection between `IsotropyFactorWithRep f U xU` and the Cartesian product
$(U \to \mathrm{Perm}(f^{-1}(x_U) \setminus \{x_U\})) \times \mathrm{Perm}(U)$. -/
def equivProd (f : IdempotentEnd X) (U : Set X) (xU : X) :
    IsotropyFactorWithRep f U xU ≃
      (↥U → Equiv.Perm ↥(f.puncturedFiber xU)) × Equiv.Perm ↥U where
  toFun g := (g.base, g.top)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `IsotropyFactorWithRep.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (f : IdempotentEnd X) (U : Set X) (xU : X)
    (g : IsotropyFactorWithRep f U xU) : equivProd f U xU g = (g.base, g.top) := rfl

/-- Inverse evaluation of `IsotropyFactorWithRep.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply (f : IdempotentEnd X) (U : Set X) (xU : X)
    (p : (↥U → Equiv.Perm ↥(f.puncturedFiber xU)) × Equiv.Perm ↥U) :
    (equivProd f U xU).symm p = ⟨p.1, p.2⟩ := rfl

/-- Identity element $((e_U)_{u \in U}, \mathrm{id}_U)$ of `IsotropyFactorWithRep f U xU`. -/
instance instOne {f : IdempotentEnd X} {U : Set X} {xU : X} :
    One (IsotropyFactorWithRep f U xU) := ⟨⟨1, 1⟩⟩

/-- `IsotropyFactorWithRep f U xU` is inhabited by its identity element. -/
instance instInhabited {f : IdempotentEnd X} {U : Set X} {xU : X} :
    Inhabited (IsotropyFactorWithRep f U xU) := ⟨1⟩

/-- Group inversion $((a_u)_{u \in U}, \varphi)^{-1} = ((a_{\varphi^{-1}(u)}^{-1})_{u \in U},
\varphi^{-1})$ on `IsotropyFactorWithRep f U xU`. -/
instance instInv {f : IdempotentEnd X} {U : Set X} {xU : X} :
    Inv (IsotropyFactorWithRep f U xU) := ⟨fun g ↦ ⟨fun u ↦ (g.base (g.top⁻¹ u))⁻¹, g.top⁻¹⟩⟩

/-- Group multiplication
$((a_u)_{u \in U}, \varphi_1)((b_u)_{u \in U}, \varphi_2) =
(\alpha(\varphi_2)((a_u)_{u \in U})(b_u)_{u \in U}, \varphi_1 \varphi_2)$ on
`IsotropyFactorWithRep f U xU`. -/
instance instMul {f : IdempotentEnd X} {U : Set X} {xU : X} :
    Mul (IsotropyFactorWithRep f U xU) :=
  ⟨fun g₁ g₂ ↦ ⟨isotropyCoordShift g₂.top g₁.base * g₂.base, g₁.top * g₂.top⟩⟩

/-- Base coordinate of `1 : IsotropyFactorWithRep f U xU`. -/
@[simp, grind =]
theorem one_base {f : IdempotentEnd X} {U : Set X} {xU : X} :
    (1 : IsotropyFactorWithRep f U xU).base = 1 := rfl

/-- Top permutation of `1 : IsotropyFactorWithRep f U xU`. -/
@[simp, grind =]
theorem one_top {f : IdempotentEnd X} {U : Set X} {xU : X} :
    (1 : IsotropyFactorWithRep f U xU).top = 1 := rfl

/-- Pointwise base coordinate of `g⁻¹` in `IsotropyFactorWithRep f U xU`. -/
@[simp, grind =]
theorem inv_base_apply {f : IdempotentEnd X} {U : Set X} {xU : X}
    (g : IsotropyFactorWithRep f U xU) (u : ↥U) : g⁻¹.base u = (g.base (g.top⁻¹ u))⁻¹ := rfl

/-- Top permutation of `g⁻¹` in `IsotropyFactorWithRep f U xU`. -/
@[simp, grind =]
theorem inv_top {f : IdempotentEnd X} {U : Set X} {xU : X}
    (g : IsotropyFactorWithRep f U xU) : g⁻¹.top = g.top⁻¹ := rfl

/-- Base family of `g₁ * g₂` in `IsotropyFactorWithRep f U xU`, expressed via
`IdempotentEnd.isotropyCoordShift`. -/
@[grind =]
theorem mul_base {f : IdempotentEnd X} {U : Set X} {xU : X}
    (g₁ g₂ : IsotropyFactorWithRep f U xU) :
    (g₁ * g₂).base = isotropyCoordShift g₂.top g₁.base * g₂.base := rfl

/-- Pointwise base coordinate of `g₁ * g₂` in `IsotropyFactorWithRep f U xU`. -/
@[simp, grind =]
theorem mul_base_apply {f : IdempotentEnd X} {U : Set X} {xU : X}
    (g₁ g₂ : IsotropyFactorWithRep f U xU) (u : ↥U) :
    (g₁ * g₂).base u = g₁.base (g₂.top u) * g₂.base u := rfl

/-- Top permutation of `g₁ * g₂` in `IsotropyFactorWithRep f U xU`. -/
@[simp, grind =]
theorem mul_top {f : IdempotentEnd X} {U : Set X} {xU : X}
    (g₁ g₂ : IsotropyFactorWithRep f U xU) : (g₁ * g₂).top = g₁.top * g₂.top := rfl

end IsotropyFactorWithRep

/-- Group structure on `IsotropyFactorWithRep f U xU` under the coordinate-shift semidirect
multiplication. -/
instance instGroupIsotropyFactorWithRep {f : IdempotentEnd X} {U : Set X} {xU : X} :
    Group (IsotropyFactorWithRep f U xU) where
  mul_assoc g₁ g₂ g₃ := by ext u <;> simp [mul_assoc]
  one_mul g := by ext u <;> simp
  mul_one g := by ext u <;> simp
  inv_mul_cancel g := by ext u <;> simp

/-- `IsotropyFactorWithRep f U xU` is finite whenever $X$ is finite. -/
instance instFiniteIsotropyFactorWithRep [Finite X] {f : IdempotentEnd X} {U : Set X} {xU : X} :
    Finite (IsotropyFactorWithRep f U xU) :=
  Finite.of_equiv _ (IsotropyFactorWithRep.equivProd f U xU).symm

namespace IsotropyFactorWithRep

/-- Group isomorphism `IsotropyFactorWithRep f U x₁ ≃* IsotropyFactorWithRep f U x₂` induced by an
explicit bijection between the punctured fibers $f^{-1}(x_1) \setminus \{x_1\}$ and
$f^{-1}(x_2) \setminus \{x_2\}$. -/
def congrPuncturedFiber {f : IdempotentEnd X} {U : Set X} {x₁ x₂ : X}
    (e : ↥(f.puncturedFiber x₁) ≃ ↥(f.puncturedFiber x₂)) :
    IsotropyFactorWithRep f U x₁ ≃* IsotropyFactorWithRep f U x₂ where
  toFun g := ⟨fun u ↦ e.permCongr (g.base u), g.top⟩
  invFun g := ⟨fun u ↦ e.symm.permCongr (g.base u), g.top⟩
  left_inv g := by ext u <;> simp
  right_inv g := by ext u <;> simp
  map_mul' g₁ g₂ := by ext u <;> simp [Equiv.permCongr_mul]

/-- Base coordinate of `IsotropyFactorWithRep.congrPuncturedFiber e g`. -/
@[simp, grind =]
theorem congrPuncturedFiber_base_apply {f : IdempotentEnd X} {U : Set X} {x₁ x₂ : X}
    (e : ↥(f.puncturedFiber x₁) ≃ ↥(f.puncturedFiber x₂))
    (g : IsotropyFactorWithRep f U x₁) (u : ↥U) :
    (congrPuncturedFiber e g).base u = e.permCongr (g.base u) := rfl

/-- Top permutation of `IsotropyFactorWithRep.congrPuncturedFiber e g`. -/
@[simp, grind =]
theorem congrPuncturedFiber_top {f : IdempotentEnd X} {U : Set X} {x₁ x₂ : X}
    (e : ↥(f.puncturedFiber x₁) ≃ ↥(f.puncturedFiber x₂))
    (g : IsotropyFactorWithRep f U x₁) : (congrPuncturedFiber e g).top = g.top := rfl

/-- Independence of the representative $x_U \in U$: for any equicardinal image class
$U \in \mathrm{Im}(\eta)$ and any two representatives $x_1, x_2 \in U$, the groups
`IsotropyFactorWithRep f U.1 x₁.1` and `IsotropyFactorWithRep f U.1 x₂.1` are isomorphic. -/
noncomputable def mulEquivOfRep (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) (x₁ x₂ : ↥U.1) :
    IsotropyFactorWithRep f U.1 x₁.1 ≃* IsotropyFactorWithRep f U.1 x₂.1 :=
  congrPuncturedFiber
    (Classical.choice (Cardinal.eq.mp (f.cardinalMk_puncturedFiber_eq_of_mem_range_eta U x₁ x₂)))

/-- Explicit group isomorphism between `IsotropyFactorWithRep f U xU` and the permutation wreath
product `TauCeti.WreathProduct (Equiv.Perm ↥(f.puncturedFiber xU)) ↥U`, reindexing the base tuple
by $g \mapsto ((g.\mathrm{base}(g.\mathrm{top}^{-1}(u)))_{u \in U}, g.\mathrm{top})$. -/
def mulEquivWreathProduct (f : IdempotentEnd X) (U : Set X) (xU : X) :
    IsotropyFactorWithRep f U xU ≃*
      TauCeti.WreathProduct (Equiv.Perm ↥(f.puncturedFiber xU)) ↥U where
  toFun g := ⟨fun u ↦ g.base (g.top⁻¹ u), g.top⟩
  invFun w := ⟨fun u ↦ w.left (w.right u), w.right⟩
  left_inv g := by ext u <;> simp
  right_inv w := SemidirectProduct.ext (funext fun _ ↦ by simp) rfl
  map_mul' g₁ g₂ := SemidirectProduct.ext (funext fun _ ↦ by simp [Equiv.Perm.mul_apply]) rfl

/-- Base coordinate of `IsotropyFactorWithRep.mulEquivWreathProduct`. -/
@[simp, grind =]
theorem mulEquivWreathProduct_left (f : IdempotentEnd X) (U : Set X) (xU : X)
    (g : IsotropyFactorWithRep f U xU) (u : ↥U) :
    (mulEquivWreathProduct f U xU g).left u = g.base (g.top⁻¹ u) := rfl

/-- Top permutation of `IsotropyFactorWithRep.mulEquivWreathProduct`. -/
@[simp, grind =]
theorem mulEquivWreathProduct_right (f : IdempotentEnd X) (U : Set X) (xU : X)
    (g : IsotropyFactorWithRep f U xU) : (mulEquivWreathProduct f U xU g).right = g.top := rfl

/-- Base coordinate of `(IsotropyFactorWithRep.mulEquivWreathProduct f U xU).symm`. -/
@[simp, grind =]
theorem mulEquivWreathProduct_symm_base (f : IdempotentEnd X) (U : Set X) (xU : X)
    (w : TauCeti.WreathProduct (Equiv.Perm ↥(f.puncturedFiber xU)) ↥U) (u : ↥U) :
    ((mulEquivWreathProduct f U xU).symm w).base u = w.left (w.right u) := rfl

/-- Top permutation of `(IsotropyFactorWithRep.mulEquivWreathProduct f U xU).symm`. -/
@[simp, grind =]
theorem mulEquivWreathProduct_symm_top (f : IdempotentEnd X) (U : Set X) (xU : X)
    (w : TauCeti.WreathProduct (Equiv.Perm ↥(f.puncturedFiber xU)) ↥U) :
    ((mulEquivWreathProduct f U xU).symm w).top = w.right := rfl

end IsotropyFactorWithRep

/-- The isotropy factor group $\mathbf{G}_U$ of $f \in I(X)$ at an equicardinal image class
$U \in \mathrm{Im}(\eta)$, defined using the canonical representative `f.repOfMemRangeEta U`. -/
abbrev IsotropyFactor (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) : Type u :=
  IsotropyFactorWithRep f U.1 (f.repOfMemRangeEta U).1

/-- For a finite type $X$, any subset $U \subseteq X$, and any image element
$x_U \in \mathrm{Im}(f)$, the cardinality of `IsotropyFactorWithRep f U xU` equals
$(|f^{-1}(x_U)| - 1)!^{|U|} \cdot |U|!$. -/
theorem natCard_isotropyFactorWithRep [Finite X] {f : IdempotentEnd X} (U : Set X) {xU : X}
    (hxU : xU ∈ Set.range f) :
    Nat.card (IsotropyFactorWithRep f U xU) =
      (Nat.card ↥(f.fiber xU) - 1).factorial ^ Nat.card ↥U * (Nat.card ↥U).factorial := by
  rw [Nat.card_congr (IsotropyFactorWithRep.mulEquivWreathProduct f U xU).toEquiv,
    TauCeti.WreathProduct.card, Nat.card_perm, natCard_puncturedFiber_of_mem_range hxU]

/-- For a finite type $X$ and an equicardinal image class $U \in \mathrm{Im}(\eta)$ of $f \in I(X)$,
the cardinality of `IsotropyFactor f U` is
$(|f^{-1}(x_U)| - 1)!^{|U|} \cdot |U|!$, where $x_U$ is `f.repOfMemRangeEta U`. -/
theorem natCard_isotropyFactor [Finite X] (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) :
    Nat.card (IsotropyFactor f U) =
      (Nat.card ↥(f.fiber (f.repOfMemRangeEta U).1) - 1).factorial ^ Nat.card ↥U.1 *
        (Nat.card ↥U.1).factorial :=
  natCard_isotropyFactorWithRep U.1 (f.repOfMemRangeEta_mem_range U)

/-- For a finite type $X$, an equicardinal image class $U \in \mathrm{Im}(\eta)$, and any element
$u \in U$, the cardinality of `IsotropyFactor f U` equals
$(|f^{-1}(u)| - 1)!^{|U|} \cdot |U|!$. -/
theorem natCard_isotropyFactor_of_mem [Finite X] (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (u : ↥U.1) :
    Nat.card (IsotropyFactor f U) =
      (Nat.card ↥(f.fiber u.1) - 1).factorial ^ Nat.card ↥U.1 * (Nat.card ↥U.1).factorial := by
  have hfib : Nat.card ↥(f.fiber (f.repOfMemRangeEta U).1) = Nat.card ↥(f.fiber u.1) :=
    Nat.card_congr (Classical.choice
      (Cardinal.eq.mp (f.cardinalMk_fiber_eq_of_mem_range_eta U (f.repOfMemRangeEta U) u)))
  rw [natCard_isotropyFactor, hfib]

end IsotropyFactor

/-! ### Stabilizer Decomposition Into Isotropy Factor Groups -/

section StabilizerComponent

variable {X : Type u}

/-- Every permutation $\sigma$ in the stabilizer of $f \in I(X)$ commutes with $f$:
$f(\sigma(x)) = \sigma(f(x))$ for all $x \in X$. -/
theorem stabilizer_apply_comm (f : IdempotentEnd X)
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (x : X) : f (σ.1 x) = σ.1 (f x) := by
  have hfix : (σ.1 • f) (σ.1 x) = f (σ.1 x) :=
    congrArg (fun g : IdempotentEnd X ↦ g (σ.1 x)) (MulAction.mem_stabilizer_iff.mp σ.2)
  simpa using hfix.symm

/-- Every permutation $\sigma \in \mathbf{Stab}(f)$ maps `f.fiber x` bijectively onto
`f.fiber (σ.1 x)`. -/
def stabilizerFiberEquiv (f : IdempotentEnd X)
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (x : X) :
    ↥(f.fiber x) ≃ ↥(f.fiber (σ.1 x)) where
  toFun y := ⟨σ.1 y.1, mem_fiber_iff.mpr ((stabilizer_apply_comm f σ y.1).trans
    (congrArg σ.1 (mem_fiber_iff.mp y.2)))⟩
  invFun z := ⟨(σ⁻¹).1 z.1, mem_fiber_iff.mpr ((stabilizer_apply_comm f σ⁻¹ z.1).trans (by
    change σ.1⁻¹ (f z.1) = x; rw [mem_fiber_iff.mp z.2]; simp))⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- Coerced forward evaluation of `IdempotentEnd.stabilizerFiberEquiv`. -/
@[simp, grind =]
theorem coe_stabilizerFiberEquiv_apply (f : IdempotentEnd X)
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (x : X) (y : ↥(f.fiber x)) :
    (stabilizerFiberEquiv f σ x y : X) = σ.1 y.1 := rfl

/-- Every permutation $\sigma \in \mathbf{Stab}(f)$ maps the punctured fiber
$f^{-1}(x) \setminus \{x\}$ bijectively onto $f^{-1}(\sigma(x)) \setminus \{\sigma(x)\}$. -/
def stabilizerPuncturedFiberEquiv (f : IdempotentEnd X)
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (x : X) :
    ↥(f.puncturedFiber x) ≃ ↥(f.puncturedFiber (σ.1 x)) where
  toFun y := ⟨σ.1 y.1, mem_puncturedFiber_iff.mpr
    ⟨(stabilizer_apply_comm f σ y.1).trans (congrArg σ.1 (mem_puncturedFiber_iff.mp y.2).1),
      σ.1.injective.ne (mem_puncturedFiber_iff.mp y.2).2⟩⟩
  invFun z := ⟨(σ⁻¹).1 z.1, mem_puncturedFiber_iff.mpr
    ⟨(stabilizer_apply_comm f σ⁻¹ z.1).trans (by
        change σ.1⁻¹ (f z.1) = x; rw [(mem_puncturedFiber_iff.mp z.2).1]; simp),
      fun h ↦ (mem_puncturedFiber_iff.mp z.2).2 (by simpa using congrArg σ.1 h)⟩⟩
  left_inv _ := Subtype.ext (by simp)
  right_inv _ := Subtype.ext (by simp)

/-- Coerced forward evaluation of `IdempotentEnd.stabilizerPuncturedFiberEquiv`. -/
@[simp, grind =]
theorem coe_stabilizerPuncturedFiberEquiv_apply (f : IdempotentEnd X)
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (x : X) (y : ↥(f.puncturedFiber x)) :
    (stabilizerPuncturedFiberEquiv f σ x y : X) = σ.1 y.1 := rfl

/-- Every permutation $\sigma \in \mathbf{Stab}(f)$ preserves each equicardinal image class
$U \in \mathrm{Im}(\eta)$. -/
theorem stabilizer_mem_etaClass (f : IdempotentEnd X)
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (U : ↥(Set.range f.eta)) {u : X} (hu : u ∈ U.1) :
    σ.1 u ∈ U.1 := by
  obtain ⟨x, hx⟩ := U.2
  rw [← hx] at hu ⊢
  obtain ⟨hu_range, hu_card⟩ := mem_eta_iff.mp hu
  refine mem_eta_iff.mpr ⟨mem_range_iff.mpr ?_,
    hu_card.trans (Cardinal.mk_congr (stabilizerFiberEquiv f σ u))⟩
  rw [stabilizer_apply_comm, mem_range_iff.mp hu_range]

/-- Restriction homomorphism $\sigma \mapsto \varphi_\sigma = \sigma|_U$ from $\mathbf{Stab}(f)$
into $\mathrm{Perm}(U)$ for an equicardinal image class $U \in \mathrm{Im}(\eta)$. -/
def stabilizerEtaPermHom (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) :
    MulAction.stabilizer (Equiv.Perm X) f →* Equiv.Perm ↥U.1 where
  toFun σ :=
    { toFun := fun u ↦ ⟨σ.1 u.1, stabilizer_mem_etaClass f σ U u.2⟩
      invFun := fun u ↦ ⟨(σ⁻¹).1 u.1, stabilizer_mem_etaClass f σ⁻¹ U u.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  map_one' := Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := Equiv.ext fun _ ↦ rfl

/-- Coerced forward evaluation of `IdempotentEnd.stabilizerEtaPermHom`. -/
@[simp, grind =]
theorem coe_stabilizerEtaPermHom_apply (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (u : ↥U.1) :
    (stabilizerEtaPermHom f U σ u : X) = σ.1 u.1 := rfl

/-- Coerced inverse evaluation of `IdempotentEnd.stabilizerEtaPermHom`. -/
@[simp, grind =]
theorem coe_stabilizerEtaPermHom_symm_apply (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (u : ↥U.1) :
    ((stabilizerEtaPermHom f U σ).symm u : X) = σ.1⁻¹ u.1 := rfl

/-- Restriction of $\sigma \in \mathbf{Stab}(f)$ to a bijection from the punctured fiber over
$u \in U$ onto the punctured fiber over `stabilizerEtaPermHom f U σ u`. -/
def stabilizerEtaPuncturedFiberEquiv (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (u : ↥U.1) :
    ↥(f.puncturedFiber u.1) ≃ ↥(f.puncturedFiber (stabilizerEtaPermHom f U σ u).1) where
  toFun y := ⟨(stabilizerPuncturedFiberEquiv f σ u.1 y).1,
    (stabilizerPuncturedFiberEquiv f σ u.1 y).2⟩
  invFun z := (stabilizerPuncturedFiberEquiv f σ u.1).symm ⟨z.1, z.2⟩
  left_inv y := (stabilizerPuncturedFiberEquiv f σ u.1).symm_apply_apply y
  right_inv z := Subtype.ext <|
    congrArg Subtype.val ((stabilizerPuncturedFiberEquiv f σ u.1).apply_symm_apply ⟨z.1, z.2⟩)

/-- Coerced forward evaluation of `IdempotentEnd.stabilizerEtaPuncturedFiberEquiv`. -/
theorem coe_stabilizerEtaPuncturedFiberEquiv_apply (f : IdempotentEnd X)
    (U : ↥(Set.range f.eta)) (σ : MulAction.stabilizer (Equiv.Perm X) f) (u : ↥U.1)
    (y : ↥(f.puncturedFiber u.1)) :
    (stabilizerEtaPuncturedFiberEquiv f U σ u y : X) = σ.1 y.1 := rfl

/-- Chosen reference bijection
$r_u : f^{-1}(x_U) \setminus \{x_U\} \xrightarrow{\sim} f^{-1}(u) \setminus \{u\}$ between the
punctured fiber over the canonical representative $x_U$ of $U \in \mathrm{Im}(\eta)$ and the
punctured fiber over $u \in U$. -/
noncomputable def puncturedFiberEquiv (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) (u : ↥U.1) :
    ↥(f.puncturedFiber (f.repOfMemRangeEta U).1) ≃ ↥(f.puncturedFiber u.1) :=
  Classical.choice
    (Cardinal.eq.mp (f.cardinalMk_puncturedFiber_eq_of_mem_range_eta U (f.repOfMemRangeEta U) u))

private theorem puncturedFiberEquiv_symm_congr {f : IdempotentEnd X} {U : ↥(Set.range f.eta)}
    {v₁ v₂ : ↥U.1} (hv : v₁ = v₂)
    {z₁ : ↥(f.puncturedFiber v₁.1)} {z₂ : ↥(f.puncturedFiber v₂.1)} (hz : z₁.1 = z₂.1) :
    (f.puncturedFiberEquiv U v₁).symm z₁ = (f.puncturedFiberEquiv U v₂).symm z₂ := by
  rcases z₁ with ⟨y₁, _⟩; rcases z₂ with ⟨y₂, _⟩
  dsimp only at hz; subst hv hz; rfl

/-- Component group homomorphism $\gamma_U : \mathbf{Stab}(f) \to* \mathbf{G}_U$ sending
$\sigma \in \mathbf{Stab}(f)$ to $((r_{\sigma(u)}^{-1} \circ \sigma \circ r_u)_{u \in U},
\sigma|_U)$ in `IsotropyFactor f U`. -/
noncomputable def isotropyComponentHom (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) :
    MulAction.stabilizer (Equiv.Perm X) f →* IsotropyFactor f U where
  toFun σ :=
    { base := fun u ↦
        ((f.puncturedFiberEquiv U u).trans (stabilizerEtaPuncturedFiberEquiv f U σ u)).trans
          (f.puncturedFiberEquiv U (stabilizerEtaPermHom f U σ u)).symm
      top := stabilizerEtaPermHom f U σ }
  map_one' := by
    ext u w
    · dsimp only [IsotropyFactorWithRep.one_base, Equiv.Perm.coe_one, id_eq, Equiv.trans_apply]
      have hsymm :
          (f.puncturedFiberEquiv U (stabilizerEtaPermHom f U 1 u)).symm
              (stabilizerEtaPuncturedFiberEquiv f U 1 u (f.puncturedFiberEquiv U u w)) =
            (f.puncturedFiberEquiv U u).symm (f.puncturedFiberEquiv U u w) :=
        puncturedFiberEquiv_symm_congr (by simp) rfl
      exact congrArg Subtype.val (hsymm.trans ((f.puncturedFiberEquiv U u).symm_apply_apply w))
    · simp
  map_mul' τ σ := by
    ext u w
    · dsimp only [IsotropyFactorWithRep.mul_base_apply, Equiv.Perm.mul_apply, Equiv.trans_apply]
      rw [(f.puncturedFiberEquiv U (stabilizerEtaPermHom f U σ u)).apply_symm_apply]
      exact congrArg Subtype.val (puncturedFiberEquiv_symm_congr (by simp [map_mul]) rfl)
    · simp [map_mul]

/-- Base coordinate of `IdempotentEnd.isotropyComponentHom` at $u \in U$. -/
@[simp, grind =]
theorem isotropyComponentHom_base_apply (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (u : ↥U.1) :
    (f.isotropyComponentHom U σ).base u =
      ((f.puncturedFiberEquiv U u).trans (stabilizerEtaPuncturedFiberEquiv f U σ u)).trans
        (f.puncturedFiberEquiv U (stabilizerEtaPermHom f U σ u)).symm := rfl

/-- Top permutation of `IdempotentEnd.isotropyComponentHom` is `stabilizerEtaPermHom f U σ`. -/
@[simp, grind =]
theorem isotropyComponentHom_top (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (σ : MulAction.stabilizer (Equiv.Perm X) f) :
    (f.isotropyComponentHom U σ).top = stabilizerEtaPermHom f U σ := rfl

end StabilizerComponent

end IdempotentEnd

end Papers.arxiv_2308_10177

end

public section

namespace Papers.arxiv_2308_10177

namespace IdempotentEnd

section StabilizerEquivPi

variable {X : Type u}

private def sigmaEtaFiberEquiv (f : IdempotentEnd X) :
    (Σ U : ↥(Set.range f.eta), Σ u : ↥U.1, ↥(f.fiber u.1)) ≃ X where
  toFun p := p.2.2.1
  invFun x :=
    let fx : ↥(Set.range f) := ⟨f x, Set.mem_range_self x⟩
    ⟨⟨f.eta fx, ⟨fx, rfl⟩⟩, ⟨⟨f x, f.self_mem_eta fx⟩, ⟨x, rfl⟩⟩⟩
  left_inv := fun ⟨U, ⟨u, hu⟩, ⟨z, hz⟩⟩ ↦ by
    have hfz : f z = u := mem_fiber_iff.mp hz
    subst hfz
    let fx : ↥(Set.range f) := ⟨f z, Set.mem_range_self z⟩
    have hU : (⟨f.eta fx, ⟨fx, rfl⟩⟩ : ↥(Set.range f.eta)) = U :=
      Subtype.ext (f.eta_eq_of_mem ⟨f z, hu⟩)
    revert hu hz; rw [← hU]; intro _ _; rfl
  right_inv _ := rfl

private noncomputable def modelFiberEquiv (f : IdempotentEnd X) (U : ↥(Set.range f.eta))
    (u : ↥U.1) : Option ↥(f.puncturedFiber (f.repOfMemRangeEta U).1) ≃ ↥(f.fiber u.1) :=
  (Equiv.optionCongr (f.puncturedFiberEquiv U u)).trans
    (optionPuncturedFiberEquivFiber (subset_range_of_mem_range_eta U.2 u.2))

private noncomputable def prodOptionEquivSigmaFiber (f : IdempotentEnd X)
    (U : ↥(Set.range f.eta)) :
    (↥U.1 × Option ↥(f.puncturedFiber (f.repOfMemRangeEta U).1)) ≃
      (Σ u : ↥U.1, ↥(f.fiber u.1)) where
  toFun p := ⟨p.1, modelFiberEquiv f U p.1 p.2⟩
  invFun q := (q.1, (modelFiberEquiv f U q.1).symm q.2)
  left_inv p := Prod.ext rfl ((modelFiberEquiv f U p.1).symm_apply_apply p.2)
  right_inv := fun ⟨u, z⟩ ↦ congrArg (Sigma.mk u) ((modelFiberEquiv f U u).apply_symm_apply z)

private noncomputable def modelEquiv (f : IdempotentEnd X) :
    (Σ U : ↥(Set.range f.eta),
        ↥U.1 × Option ↥(f.puncturedFiber (f.repOfMemRangeEta U).1)) ≃ X :=
  (Equiv.sigmaCongrRight (prodOptionEquivSigmaFiber f)).trans (sigmaEtaFiberEquiv f)

private theorem apply_modelEquiv (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) (u : ↥U.1)
    (o : Option ↥(f.puncturedFiber (f.repOfMemRangeEta U).1)) :
    f (modelEquiv f ⟨U, (u, o)⟩) = modelEquiv f ⟨U, (u, none)⟩ := by
  cases o with
  | none => exact apply_eq_self_of_mem_range (subset_range_of_mem_range_eta U.2 u.2)
  | some w => exact (mem_puncturedFiber_iff.mp (f.puncturedFiberEquiv U u w).2).1

private def isotropyBlockPerm {f : IdempotentEnd X} {U : Set X} {xU : X}
    (g : IsotropyFactorWithRep f U xU) :
    Equiv.Perm (↥U × Option ↥(f.puncturedFiber xU)) where
  toFun
    | (u, none) => (g.top u, none)
    | (u, some w) => (g.top u, some (g.base u w))
  invFun
    | (v, none) => (g.top⁻¹ v, none)
    | (v, some w) => (g.top⁻¹ v, some ((g.base (g.top⁻¹ v))⁻¹ w))
  left_inv
    | (u, none) => by simp
    | (u, some w) => by simp
  right_inv
    | (v, none) => by simp
    | (v, some w) => by simp

private noncomputable def permOfPiIsotropyFactor (f : IdempotentEnd X)
    (g : ∀ U : ↥(Set.range f.eta), IsotropyFactor f U) :
    MulAction.stabilizer (Equiv.Perm X) f :=
  let σ : Equiv.Perm X :=
    (modelEquiv f).permCongr (Equiv.Perm.sigmaCongrRight fun U ↦ isotropyBlockPerm (g U))
  ⟨σ, MulAction.mem_stabilizer_iff.mpr <| ext_apply <| by
    rw [σ.symm.forall_congr_left]
    intro x
    have hinv : σ⁻¹ (σ x) = x := by simp
    change σ (f (σ⁻¹ (σ x))) = f (σ x)
    rw [hinv]
    obtain ⟨⟨U, u, o⟩, rfl⟩ := (modelEquiv f).surjective x
    have hσ_apply : ∀ p : ↥U.1 × Option ↥(f.puncturedFiber (f.repOfMemRangeEta U).1),
        σ (modelEquiv f ⟨U, p⟩) = modelEquiv f ⟨U, isotropyBlockPerm (g U) p⟩ := fun p ↦ by
      simp [σ, Equiv.permCongr_apply]
    rw [apply_modelEquiv, hσ_apply, hσ_apply, apply_modelEquiv]
    cases o <;> rfl⟩

private theorem permOfPiIsotropyFactor_apply_modelEquiv (f : IdempotentEnd X)
    (g : ∀ U : ↥(Set.range f.eta), IsotropyFactor f U) (U : ↥(Set.range f.eta))
    (p : ↥U.1 × Option ↥(f.puncturedFiber (f.repOfMemRangeEta U).1)) :
    (permOfPiIsotropyFactor f g).1 (modelEquiv f ⟨U, p⟩) =
      modelEquiv f ⟨U, isotropyBlockPerm (g U) p⟩ := by
  change (modelEquiv f).permCongr (Equiv.Perm.sigmaCongrRight fun V ↦ isotropyBlockPerm (g V))
      (modelEquiv f ⟨U, p⟩) = _
  rw [Equiv.permCongr_apply, (modelEquiv f).symm_apply_apply]; rfl

/-- Direct-product decomposition of the conjugation stabilizer of an idempotent transformation
$f \in I(X)$ on an arbitrary type $X$:
$$\mathbf{Stab}(f) \simeq* \prod_{U \in \mathrm{Im}(\eta)} \mathbf{G}_U.$$ -/
noncomputable def stabilizerMulEquivPi (f : IdempotentEnd X) :
    MulAction.stabilizer (Equiv.Perm X) f ≃*
      ∀ U : ↥(Set.range f.eta), IsotropyFactor f U :=
  MonoidHom.toMulEquiv
    (MonoidHom.pi f.isotropyComponentHom)
    { toFun := permOfPiIsotropyFactor f
      map_one' := Subtype.ext <| Equiv.ext fun x ↦ by
        obtain ⟨⟨U, u, o⟩, rfl⟩ := (modelEquiv f).surjective x
        change (permOfPiIsotropyFactor f 1).1 (modelEquiv f ⟨U, (u, o)⟩) = modelEquiv f ⟨U, (u, o)⟩
        rw [permOfPiIsotropyFactor_apply_modelEquiv]; cases o <;> rfl
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| Equiv.ext fun x ↦ by
        obtain ⟨⟨U, u, o⟩, rfl⟩ := (modelEquiv f).surjective x
        change (permOfPiIsotropyFactor f (g₁ * g₂)).1 (modelEquiv f ⟨U, (u, o)⟩) =
          (permOfPiIsotropyFactor f g₁).1 ((permOfPiIsotropyFactor f g₂).1
            (modelEquiv f ⟨U, (u, o)⟩))
        rw [permOfPiIsotropyFactor_apply_modelEquiv, permOfPiIsotropyFactor_apply_modelEquiv,
          permOfPiIsotropyFactor_apply_modelEquiv]
        cases o <;> rfl }
    (by
      ext σ x
      obtain ⟨⟨U, u, o⟩, rfl⟩ := (modelEquiv f).surjective x
      change (permOfPiIsotropyFactor f (MonoidHom.pi f.isotropyComponentHom σ)).1
          (modelEquiv f ⟨U, (u, o)⟩) = σ.1 (modelEquiv f ⟨U, (u, o)⟩)
      rw [permOfPiIsotropyFactor_apply_modelEquiv]
      cases o with
      | none => rfl
      | some w =>
          dsimp only [MonoidHom.pi_apply, isotropyBlockPerm, isotropyComponentHom_top,
            isotropyComponentHom_base_apply, Equiv.trans_apply]
          change (f.puncturedFiberEquiv U (stabilizerEtaPermHom f U σ u)
            ((f.puncturedFiberEquiv U (stabilizerEtaPermHom f U σ u)).symm
              (stabilizerEtaPuncturedFiberEquiv f U σ u (f.puncturedFiberEquiv U u w)))).1 =
            σ.1 (f.puncturedFiberEquiv U u w).1
          rw [(f.puncturedFiberEquiv U (stabilizerEtaPermHom f U σ u)).apply_symm_apply]; rfl)
    (by
      ext g U u w
      · have htop : ((stabilizerEtaPermHom f U (permOfPiIsotropyFactor f g) u) : X) =
            ((g U).top u : X) := by
          change (permOfPiIsotropyFactor f g).1 (modelEquiv f ⟨U, (u, none)⟩) = ((g U).top u).1
          rw [permOfPiIsotropyFactor_apply_modelEquiv]; rfl
        have hval : (permOfPiIsotropyFactor f g).1 (f.puncturedFiberEquiv U u w).1 =
            (f.puncturedFiberEquiv U ((g U).top u) ((g U).base u w)).1 := by
          change (permOfPiIsotropyFactor f g).1 (modelEquiv f ⟨U, (u, some w)⟩) = _
          rw [permOfPiIsotropyFactor_apply_modelEquiv]; rfl
        have hsymm :
            (f.puncturedFiberEquiv U (stabilizerEtaPermHom f U (permOfPiIsotropyFactor f g) u)).symm
                (stabilizerEtaPuncturedFiberEquiv f U (permOfPiIsotropyFactor f g) u
                  (f.puncturedFiberEquiv U u w)) =
              (f.puncturedFiberEquiv U ((g U).top u)).symm
                (f.puncturedFiberEquiv U ((g U).top u) ((g U).base u w)) :=
          puncturedFiberEquiv_symm_congr (Subtype.ext htop) hval
        exact congrArg Subtype.val
          (hsymm.trans ((f.puncturedFiberEquiv U ((g U).top u)).symm_apply_apply ((g U).base u w)))
      · change (permOfPiIsotropyFactor f g).1 (modelEquiv f ⟨U, (u, none)⟩) = ((g U).top u).1
        rw [permOfPiIsotropyFactor_apply_modelEquiv]; rfl)

/-- Evaluating `IdempotentEnd.stabilizerMulEquivPi` at a class $U \in \mathrm{Im}(\eta)$ applies
`IdempotentEnd.isotropyComponentHom f U`. -/
@[simp, grind =]
theorem stabilizerMulEquivPi_apply (f : IdempotentEnd X)
    (σ : MulAction.stabilizer (Equiv.Perm X) f) (U : ↥(Set.range f.eta)) :
    stabilizerMulEquivPi f σ U = f.isotropyComponentHom U σ := by rfl

/-- Every component homomorphism $\gamma_U : \mathbf{Stab}(f) \to* \mathbf{G}_U$ is surjective. -/
theorem isotropyComponentHom_surjective (f : IdempotentEnd X) (U : ↥(Set.range f.eta)) :
    Function.Surjective (f.isotropyComponentHom U) := by
  classical
  intro gU
  refine ⟨(stabilizerMulEquivPi f).symm (Function.update 1 U gU), ?_⟩
  simpa using congrFun ((stabilizerMulEquivPi f).apply_symm_apply (Function.update 1 U gU)) U

end StabilizerEquivPi

/-! ### Concrete Stabilizer Cardinality Sanity Check on `Fin 9` -/

/-- The stabilizer of `threeByThreeFinNine` in `Equiv.Perm (Fin 9)` has cardinality
$(3 - 1)!^3 \cdot 3! = 48$. -/
theorem natCard_stabilizer_threeByThreeFinNine :
    Nat.card (MulAction.stabilizer (Equiv.Perm (Fin 9)) threeByThreeFinNine) = 48 := by
  let _ : Unique ↥(Set.range threeByThreeFinNine.eta) :=
    { default := threeByThreeFinNineEtaClass
      uniq := fun V ↦ Subtype.ext <| by
        obtain ⟨x, hxV⟩ := V.2; rw [← hxV]
        have hx : x.1 ∈ threeByThreeFinNineEtaClass.1 := by
          have hfix : (x.1.1 / 3) * 3 = x.1.1 := congrArg Fin.val (mem_range_iff.mp x.2)
          exact mem_threeByThreeFinNineEtaClass_of_mod_eq_zero (by omega)
        exact threeByThreeFinNine.eta_eq_of_mem ⟨x.1, hx⟩ }
  let u₀ : ↥threeByThreeFinNineEtaClass.1 := ⟨0, mem_threeByThreeFinNineEtaClass_of_mod_eq_zero rfl⟩
  have hcardU : Nat.card ↥threeByThreeFinNineEtaClass.1 = 3 := by
    have hsetU : ({0, 3, 6} : Set (Fin 9)) = (({0, 3, 6} : Finset (Fin 9)) : Set (Fin 9)) := by simp
    rw [threeByThreeFinNineEtaClass_val, hsetU, Nat.card_eq_fintype_card]; decide
  have hcardFib : Nat.card ↥(threeByThreeFinNine.fiber (0 : Fin 9)) = 3 := by
    have hset :
        threeByThreeFinNine.fiber (0 : Fin 9) = (({0, 1, 2} : Finset (Fin 9)) : Set (Fin 9)) := by
      ext i
      rw [mem_fiber_iff, Fin.ext_iff, val_threeByThreeFinNine_apply]
      have hi : i.1 < 9 := i.2
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.ext_iff]
      omega
    rw [hset, Nat.card_eq_fintype_card]; decide
  rw [Nat.card_congr (stabilizerMulEquivPi threeByThreeFinNine).toEquiv,
    Nat.card_congr (Equiv.piUnique fun U ↦ IsotropyFactor threeByThreeFinNine U)]
  change Nat.card (IsotropyFactor threeByThreeFinNine threeByThreeFinNineEtaClass) = 48
  rw [natCard_isotropyFactor_of_mem threeByThreeFinNine threeByThreeFinNineEtaClass u₀,
    hcardU, hcardFib]
  decide

end IdempotentEnd

end Papers.arxiv_2308_10177
