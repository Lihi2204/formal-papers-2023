module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.RingTheory.Submodule.Primary

/-!
# Ideal Expansions, Submodule Reductions, and $\phi$-$\delta$-$S$-Primary Submodules

This module defines the fundamental operators and predicates for the formalization of
$\phi$-$\delta$-$S$-primary submodules (`arXiv:2307.16175v1`, Sections 1--2) strictly inside
`namespace Papers.arxiv_2307_16175`:

- `IdealExpansion R`: monotone, inflationary operators $\delta : \mathcal{L}(R) \to \mathcal{L}(R)$
  on the ideal lattice of a commutative semiring $R$, together with the five canonical examples
  ($\delta_{\mathrm{id}}$, $\delta_{\mathrm{rad}}$, $\delta_{\mathrm{res}}$,
  $\delta_{\mathrm{ann}}$, and $\delta_J$), pointwise ordering, and the intersection property.
- `SubmoduleExpansion R M`: monotone, inflationary operators on $\mathcal{L}(M)$.
- `SubmoduleReduction R M`: monotone, contractive operators
  $\phi : \mathcal{L}(M) \to \mathcal{L}(M) \cup \{\emptyset\}$ (represented canonically via
  `Option (Submodule R M)` and coerced to `Set M` via `SubmoduleReduction.evalSet`), together
  with the five canonical reductions ($\phi_\emptyset$, $\phi_0$, $\phi_{\mathrm{id}}$,
  $\phi_k$, and $\phi_M$), pointwise ordering, and the intersection property.
- `IsDeltaSPrimary`, `IsPhiDeltaSPrimary`, `IsDeltaSPrimaryIdeal`, `IsPhiDeltaSPrimaryIdeal`,
  `IsPhiPrime`, `IsDeltaPrimary`, `IsPhiDeltaPrimary`, `IsSPrime`, `IsSPrimary`:
  $\delta$-$S$-primary and $\phi$-$\delta$-$S$-primary submodules and ideals associated to
  $s \in S$, together with their specializations to prime, primary, $\phi$-prime,
  $\phi$-$\delta$-primary, $S$-prime, and $S$-primary submodules, and monotonicity in $\delta$
  and $\phi$.

## Main declarations

- `IdealExpansion`, `IdealExpansion.id`, `IdealExpansion.radical`, `IdealExpansion.colon`,
  `IdealExpansion.annAnn`, `IdealExpansion.sup`, `IdealExpansion.HasInterProp`.
- `SubmoduleExpansion`, `SubmoduleExpansion.id`, `SubmoduleReduction`, `SubmoduleReduction.empty`,
  `SubmoduleReduction.zero`, `SubmoduleReduction.id`, `SubmoduleReduction.powColon`,
  `SubmoduleReduction.colonTop`, `SubmoduleReduction.HasInterProp`.
- `IsDeltaSPrimary`, `IsPhiDeltaSPrimary`, `IsDeltaSPrimaryIdeal`, `IsPhiDeltaSPrimaryIdeal`,
  `IsPhiPrime`, `IsPhiDeltaPrimary`, `IsDeltaPrimary`, `IsSPrime`, `IsSPrimary`.
- `isPrime_iff_isPhiDeltaSPrimary`, `isPrimary_iff_isPhiDeltaSPrimary`,
  `isPhiPrime_iff_isPhiDeltaSPrimary`, `isPhiDeltaPrimary_iff_isPhiDeltaSPrimary`,
  `isSPrime_iff_isPhiDeltaSPrimary`, `isSPrimary_iff_isPhiDeltaSPrimary`:
  specialization equivalences.

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`):
  - Definition 2.1 (`main.tex:167-169`): `IdealExpansion`, `IdealExpansion.le_apply`,
    `IdealExpansion.mono`.
  - Example 2.2 (`main.tex:171-179`): `IdealExpansion.id`, `IdealExpansion.radical`,
    `IdealExpansion.colon`, `IdealExpansion.annAnn`, `IdealExpansion.sup`.
  - Definition 2.3 (`main.tex:182-184`): `SubmoduleReduction`, `SubmoduleReduction.evalSet_subset`,
    `SubmoduleReduction.evalSet_mono`.
  - Example 2.4 (`main.tex:186-194`): `SubmoduleReduction.empty`, `SubmoduleReduction.zero`,
    `SubmoduleReduction.id`, `SubmoduleReduction.powColon`, `SubmoduleReduction.colonTop`.
  - Definition 2.5 (`main.tex:199-203`) and ideal notion (`main.tex:146`):
    `IsDeltaSPrimary`, `IsPhiDeltaSPrimary`, `IsDeltaSPrimaryIdeal`, `IsPhiDeltaSPrimaryIdeal`.
  - Example 2.6 (`main.tex:205-209`): `isPrime_iff_isPhiDeltaSPrimary`,
    `isPrimary_iff_isPhiDeltaSPrimary`, `isPhiPrime_iff_isPhiDeltaSPrimary`,
    `isPhiDeltaPrimary_iff_isPhiDeltaSPrimary`, `isSPrime_iff_isPhiDeltaSPrimary`,
    `isSPrimary_iff_isPhiDeltaSPrimary`.
  - Monotonicity remarks (`main.tex:222-227`): `IsPhiDeltaSPrimary.mono_expansion`,
    `IsPhiDeltaSPrimary.of_isPhiSPrimary`, `IsPhiDeltaSPrimary.mono_reduction`,
    `IsDeltaSPrimary.isPhiDeltaSPrimary`, `IsPhiDeltaPrimary.isPhiDeltaSPrimary`.

## Formalization Notes

See `README.md#formalization-notes` for `Example 2.6(4)` (requiring
$\delta(N :_R M) \ne R$) and monotonicity in $\delta$ (requiring $\delta_2(N :_R M) \cap S =
\emptyset$).
-/

public section

namespace Papers.arxiv_2307_16175

open Submodule

/-! ### Ideal expansions on `Ideal R` -/

/-- An *ideal expansion* on the ideal lattice $\mathcal{L}(R)$ of a commutative semiring $R$ is a
monotone, inflationary map $\delta : \mathcal{L}(R) \to \mathcal{L}(R)$ satisfying
$I \le \delta(I)$ and $I \le J \implies \delta(I) \le \delta(J)$. -/
structure IdealExpansion (R : Type*) [CommSemiring R] where
  /-- The underlying map on ideals. -/
  toFun : Ideal R → Ideal R
  /-- Monotonicity under ideal inclusion. -/
  mono' : ∀ {I J : Ideal R}, I ≤ J → toFun I ≤ toFun J
  /-- Every ideal is contained in its expansion. -/
  le_apply' : ∀ I : Ideal R, I ≤ toFun I

namespace IdealExpansion

section Basic

variable {R : Type*} [CommSemiring R]

instance : CoeFun (IdealExpansion R) (fun _ ↦ Ideal R → Ideal R) :=
  ⟨IdealExpansion.toFun⟩

/-- Pointwise extensionality for `IdealExpansion`. -/
@[ext]
theorem ext {δ₁ δ₂ : IdealExpansion R} (h : ∀ I : Ideal R, δ₁ I = δ₂ I) : δ₁ = δ₂ := by
  cases δ₁; cases δ₂; congr 1; exact funext h

/-- Definitional evaluation of `IdealExpansion.mk`. -/
@[simp]
theorem coe_mk (f : Ideal R → Ideal R) (hmono : ∀ {I J}, I ≤ J → f I ≤ f J)
    (hle : ∀ I, I ≤ f I) :
    ((⟨f, hmono, hle⟩ : IdealExpansion R) : Ideal R → Ideal R) = f :=
  rfl

/-- An ideal expansion is monotone under ideal inclusion. -/
theorem mono (δ : IdealExpansion R) {I J : Ideal R} (h : I ≤ J) : δ I ≤ δ J :=
  δ.mono' h

/-- Every ideal is contained in its expansion. -/
theorem le_apply (δ : IdealExpansion R) (I : Ideal R) : I ≤ δ I :=
  δ.le_apply' I

/-- Any ideal expansion sends the unit ideal `⊤` to `⊤`. -/
@[simp]
theorem apply_top (δ : IdealExpansion R) : δ ⊤ = ⊤ :=
  top_unique (δ.le_apply ⊤)

instance : PartialOrder (IdealExpansion R) where
  le δ₁ δ₂ := ∀ I : Ideal R, δ₁ I ≤ δ₂ I
  le_refl δ I := le_rfl
  le_trans δ₁ δ₂ δ₃ h₁₂ h₂₃ I := (h₁₂ I).trans (h₂₃ I)
  le_antisymm δ₁ δ₂ h₁₂ h₂₁ := IdealExpansion.ext fun I ↦ le_antisymm (h₁₂ I) (h₂₁ I)

/-- Characterization of the pointwise order on `IdealExpansion R`. -/
theorem le_def {δ₁ δ₂ : IdealExpansion R} : δ₁ ≤ δ₂ ↔ ∀ I : Ideal R, δ₁ I ≤ δ₂ I :=
  Iff.rfl

/-- An ideal expansion `δ` has the *intersection property* if `δ(I ⊓ J) = δ I ⊓ δ J` for all
ideals `I, J`. -/
@[expose] def HasInterProp (δ : IdealExpansion R) : Prop :=
  ∀ I J : Ideal R, δ (I ⊓ J) = δ I ⊓ δ J

/-- Definitional unfolding of `IdealExpansion.HasInterProp`. -/
theorem hasInterProp_def {δ : IdealExpansion R} :
    δ.HasInterProp ↔ ∀ I J : Ideal R, δ (I ⊓ J) = δ I ⊓ δ J :=
  Iff.rfl

/-- Finite nonempty infima are preserved by an ideal expansion with the intersection property. -/
theorem HasInterProp.finset_inf {δ : IdealExpansion R} (hδ : δ.HasInterProp) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → Ideal R) :
    δ (s.inf f) = s.inf (fun i ↦ δ (f i)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons a s ha hne ih =>
    rw [Finset.inf_cons, hδ, ih, Finset.inf_cons]

end Basic

section Examples

variable (R : Type*) [CommSemiring R]

/-- The identity ideal expansion $\delta_{\mathrm{id}}(I) = I$. -/
@[expose] def id : IdealExpansion R where
  toFun I := I
  mono' h := h
  le_apply' _ := le_rfl

@[simp]
theorem id_apply (I : Ideal R) : IdealExpansion.id R I = I :=
  rfl

/-- The radical ideal expansion $\delta_{\mathrm{rad}}(I) = \sqrt{I}$. -/
@[expose] def radical : IdealExpansion R where
  toFun I := I.radical
  mono' h := Ideal.radical_mono h
  le_apply' _ := Ideal.le_radical

@[simp]
theorem radical_apply (I : Ideal R) : IdealExpansion.radical R I = I.radical :=
  rfl

/-- The residual ideal expansion $\delta_{\mathrm{res}}(I) = (I :_R J)$ for a fixed ideal $J$. -/
@[expose] def colon (J : Ideal R) : IdealExpansion R where
  toFun I := I.colon (J : Set R)
  mono' h := Submodule.colon_mono h Set.Subset.rfl
  le_apply' I _ hr := mem_colon.mpr fun j _ ↦ I.mul_mem_right j hr

@[simp]
theorem colon_apply (J I : Ideal R) :
    IdealExpansion.colon R J I = I.colon (J : Set R) :=
  rfl

/-- The double-annihilator ideal expansion
$\delta_{\mathrm{ann}}(I) = \mathrm{ann}(\mathrm{ann}(I))$. -/
@[expose] def annAnn : IdealExpansion R where
  toFun I :=
    (⊥ : Ideal R).colon (((⊥ : Ideal R).colon (I : Set R) : Ideal R) : Set R)
  mono' h := Submodule.colon_mono le_rfl (Submodule.colon_mono le_rfl h)
  le_apply' I x hx := by
    rw [mem_colon]
    intro y hy
    rw [SetLike.mem_coe, mem_colon] at hy
    simpa only [smul_eq_mul, mul_comm] using hy x hx

@[simp]
theorem annAnn_apply (I : Ideal R) :
    IdealExpansion.annAnn R I =
      (⊥ : Ideal R).colon (((⊥ : Ideal R).colon (I : Set R) : Ideal R) : Set R) :=
  rfl

/-- The translation ideal expansion $\delta_J(I) = I \sqcup J$ for a fixed ideal $J$. -/
@[expose] def sup (J : Ideal R) : IdealExpansion R where
  toFun I := I ⊔ J
  mono' h := sup_le_sup_right h J
  le_apply' _ := le_sup_left

@[simp]
theorem sup_apply (J I : Ideal R) : IdealExpansion.sup R J I = I ⊔ J :=
  rfl

end Examples

end IdealExpansion

/-! ### Submodule expansions on `Submodule R M` -/

/-- A *submodule expansion* on $\mathcal{L}(M)$ is a monotone, inflationary operator
$\delta : \mathcal{L}(M) \to \mathcal{L}(M)$ satisfying $N \le \delta(N)$. -/
structure SubmoduleExpansion (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] where
  /-- The underlying map on submodules. -/
  toFun : Submodule R M → Submodule R M
  /-- Monotonicity under submodule inclusion. -/
  mono' : ∀ {N K : Submodule R M}, N ≤ K → toFun N ≤ toFun K
  /-- Every submodule is contained in its expansion. -/
  le_apply' : ∀ N : Submodule R M, N ≤ toFun N

namespace SubmoduleExpansion

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

instance : CoeFun (SubmoduleExpansion R M) (fun _ ↦ Submodule R M → Submodule R M) :=
  ⟨SubmoduleExpansion.toFun⟩

/-- Pointwise extensionality for `SubmoduleExpansion`. -/
@[ext]
theorem ext {δ₁ δ₂ : SubmoduleExpansion R M} (h : ∀ N : Submodule R M, δ₁ N = δ₂ N) :
    δ₁ = δ₂ := by
  cases δ₁; cases δ₂; congr 1; exact funext h

/-- Definitional evaluation of `SubmoduleExpansion.mk`. -/
@[simp]
theorem coe_mk (f : Submodule R M → Submodule R M) (hmono : ∀ {N K}, N ≤ K → f N ≤ f K)
    (hle : ∀ N, N ≤ f N) :
    ((⟨f, hmono, hle⟩ : SubmoduleExpansion R M) : Submodule R M → Submodule R M) = f :=
  rfl

/-- A submodule expansion is monotone under submodule inclusion. -/
theorem mono (δ : SubmoduleExpansion R M) {N K : Submodule R M} (h : N ≤ K) : δ N ≤ δ K :=
  δ.mono' h

/-- Every submodule is contained in its expansion. -/
theorem le_apply (δ : SubmoduleExpansion R M) (N : Submodule R M) : N ≤ δ N :=
  δ.le_apply' N

end

/-- The identity submodule expansion $\delta(N) = N$. -/
@[expose] def id (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    SubmoduleExpansion R M where
  toFun N := N
  mono' h := h
  le_apply' _ := le_rfl

@[simp]
theorem id_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) : SubmoduleExpansion.id R M N = N :=
  rfl

end SubmoduleExpansion

/-! ### Submodule reductions on `Submodule R M` -/

namespace SubmoduleReduction

/-- Coercion of `Option (Submodule R M)` to `Set M`, sending `none` to `∅` and `some K` to
`(K : Set M)`. -/
@[expose] def optToSet {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (o : Option (Submodule R M)) : Set M :=
  o.elim ∅ SetLike.coe

/-- Definitional unfolding of `optToSet`. -/
theorem optToSet_def {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (o : Option (Submodule R M)) :
    optToSet o = o.elim ∅ SetLike.coe :=
  rfl

@[simp]
theorem optToSet_none {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] :
    optToSet (none : Option (Submodule R M)) = ∅ :=
  rfl

@[simp]
theorem optToSet_some {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (K : Submodule R M) :
    optToSet (some K) = (K : Set M) :=
  rfl

theorem mem_optToSet_none {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (x : M) :
    x ∉ optToSet (none : Option (Submodule R M)) :=
  id

theorem mem_optToSet_some {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (K : Submodule R M) (x : M) :
    x ∈ optToSet (some K) ↔ x ∈ K :=
  Iff.rfl

end SubmoduleReduction

/-- A *submodule reduction* of an $R$-module $M$ is a map
$\phi : \mathcal{L}(M) \to \mathcal{L}(M) \cup \{\emptyset\}$ such that $N \le K$ implies
$\phi(N) \subseteq \phi(K)$ and $\phi(N) \subseteq N$ for all $N, K \in \mathcal{L}(M)$. -/
structure SubmoduleReduction (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] where
  /-- The underlying map returning either `none` (`∅`) or `some K` for a submodule `K`. -/
  toFun : Submodule R M → Option (Submodule R M)
  /-- Monotonicity under submodule inclusion. -/
  mono' : ∀ {N K : Submodule R M}, N ≤ K →
    SubmoduleReduction.optToSet (toFun N) ⊆ SubmoduleReduction.optToSet (toFun K)
  /-- Every reduced set is contained in the submodule. -/
  le_apply' : ∀ N : Submodule R M, SubmoduleReduction.optToSet (toFun N) ⊆ (N : Set M)

namespace SubmoduleReduction

section Basic

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

instance : CoeFun (SubmoduleReduction R M) (fun _ ↦ Submodule R M → Option (Submodule R M)) :=
  ⟨SubmoduleReduction.toFun⟩

/-- Pointwise extensionality for `SubmoduleReduction`. -/
@[ext]
theorem ext {φ₁ φ₂ : SubmoduleReduction R M} (h : ∀ N : Submodule R M, φ₁ N = φ₂ N) :
    φ₁ = φ₂ := by
  cases φ₁; cases φ₂; congr 1; exact funext h

/-- Evaluates a submodule reduction at `N` as a `Set M`. -/
@[expose] def evalSet (φ : SubmoduleReduction R M) (N : Submodule R M) : Set M :=
  optToSet (φ N)

/-- Definitional unfolding of `SubmoduleReduction.evalSet`. -/
theorem evalSet_def (φ : SubmoduleReduction R M) (N : Submodule R M) :
    φ.evalSet N = optToSet (φ N) :=
  rfl

/-- Definitional evaluation of `SubmoduleReduction.mk`. -/
@[simp]
theorem coe_mk (f : Submodule R M → Option (Submodule R M))
    (hmono : ∀ {N K}, N ≤ K → optToSet (f N) ⊆ optToSet (f K))
    (hle : ∀ N, optToSet (f N) ⊆ (N : Set M)) :
    ((⟨f, hmono, hle⟩ : SubmoduleReduction R M) : Submodule R M → Option (Submodule R M)) = f :=
  rfl

/-- Monotonicity of a submodule reduction evaluated as a set. -/
theorem evalSet_mono (φ : SubmoduleReduction R M) {N K : Submodule R M} (h : N ≤ K) :
    φ.evalSet N ⊆ φ.evalSet K :=
  φ.mono' h

/-- Every submodule contains its reduction `φ.evalSet N`. -/
theorem evalSet_subset (φ : SubmoduleReduction R M) (N : Submodule R M) :
    φ.evalSet N ⊆ (N : Set M) :=
  φ.le_apply' N

/-- If `φ N = some K`, then `K ≤ N`. -/
theorem le_of_eq_some {φ : SubmoduleReduction R M} {N K : Submodule R M} (h : φ N = some K) :
    K ≤ N := by
  have hsub := φ.evalSet_subset N
  rw [evalSet_def, h, optToSet_some] at hsub
  exact hsub

instance : PartialOrder (SubmoduleReduction R M) where
  le φ₁ φ₂ := ∀ N : Submodule R M, φ₁.evalSet N ⊆ φ₂.evalSet N
  le_refl φ N := Set.Subset.rfl
  le_trans φ₁ φ₂ φ₃ h₁₂ h₂₃ N := (h₁₂ N).trans (h₂₃ N)
  le_antisymm φ₁ φ₂ h₁₂ h₂₁ := by
    refine SubmoduleReduction.ext fun N ↦ ?_
    have hset : optToSet (φ₁ N) = optToSet (φ₂ N) := Set.Subset.antisymm (h₁₂ N) (h₂₁ N)
    cases h₁ : φ₁ N with
    | none =>
      cases h₂ : φ₂ N with
      | none => rfl
      | some K₂ =>
        rw [h₁, h₂, optToSet_none, optToSet_some] at hset
        exact False.elim ((hset.symm.subset (SetLike.mem_coe.mpr K₂.zero_mem) : (0 : M) ∈ ∅))
    | some K₁ =>
      cases h₂ : φ₂ N with
      | none =>
        rw [h₁, h₂, optToSet_none, optToSet_some] at hset
        exact False.elim ((hset.subset (SetLike.mem_coe.mpr K₁.zero_mem) : (0 : M) ∈ ∅))
      | some K₂ =>
        rw [h₁, h₂, optToSet_some, optToSet_some] at hset
        exact congrArg some (SetLike.coe_injective hset)

/-- Characterization of the pointwise order on `SubmoduleReduction R M`. -/
theorem le_def {φ₁ φ₂ : SubmoduleReduction R M} :
    φ₁ ≤ φ₂ ↔ ∀ N : Submodule R M, φ₁.evalSet N ⊆ φ₂.evalSet N :=
  Iff.rfl

/-- A submodule reduction `φ` has the *intersection property* if
`φ(N ⊓ K) = φ(N) ∩ φ(K)` for all submodules `N, K`. -/
@[expose] def HasInterProp (φ : SubmoduleReduction R M) : Prop :=
  ∀ N K : Submodule R M, φ.evalSet (N ⊓ K) = φ.evalSet N ∩ φ.evalSet K

/-- Definitional unfolding of `SubmoduleReduction.HasInterProp`. -/
theorem hasInterProp_def {φ : SubmoduleReduction R M} :
    φ.HasInterProp ↔ ∀ N K : Submodule R M, φ.evalSet (N ⊓ K) = φ.evalSet N ∩ φ.evalSet K :=
  Iff.rfl

/-- Finite nonempty intersections are preserved by a reduction with the intersection property. -/
theorem HasInterProp.finset_inf {φ : SubmoduleReduction R M} (hφ : φ.HasInterProp) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (f : ι → Submodule R M) :
    φ.evalSet (s.inf f) = ⋂ i ∈ s, φ.evalSet (f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons a s ha hne ih =>
    rw [Finset.inf_cons, hφ, ih]
    ext x
    simp

end Basic

section Examples

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The empty submodule reduction $\phi_\emptyset(N) = \emptyset$. -/
@[expose] def empty : SubmoduleReduction R M where
  toFun _ := none
  mono' _ := Set.Subset.rfl
  le_apply' _ := Set.empty_subset _

@[simp]
theorem empty_apply (N : Submodule R M) : SubmoduleReduction.empty R M N = none :=
  rfl

@[simp]
theorem evalSet_empty (N : Submodule R M) :
    (SubmoduleReduction.empty R M).evalSet N = ∅ :=
  rfl

/-- The zero submodule reduction $\phi_0(N) = \{0\}$. -/
@[expose] def zero : SubmoduleReduction R M where
  toFun _ := some ⊥
  mono' _ := Set.Subset.rfl
  le_apply' _ := SetLike.coe_subset_coe.mpr bot_le

@[simp]
theorem zero_apply (N : Submodule R M) : SubmoduleReduction.zero R M N = some ⊥ :=
  rfl

@[simp]
theorem evalSet_zero (N : Submodule R M) :
    (SubmoduleReduction.zero R M).evalSet N = {(0 : M)} := by
  simp [evalSet]

/-- The identity submodule reduction $\phi_{\mathrm{id}}(N) = N$. -/
@[expose] def id : SubmoduleReduction R M where
  toFun N := some N
  mono' h := h
  le_apply' _ := Set.Subset.rfl

@[simp]
theorem id_apply (N : Submodule R M) : SubmoduleReduction.id R M N = some N :=
  rfl

@[simp]
theorem evalSet_id (N : Submodule R M) :
    (SubmoduleReduction.id R M).evalSet N = (N : Set M) :=
  rfl

/-- The colon-power submodule reduction $\phi_k(N) = (N :_R M)^{k - 1} N$ for $k \ge 1$ (totalized
at $k = 0$ via `0 - 1 = 0` to $(N :_R M)^0 N = N$). -/
@[expose] def powColon (k : ℕ) : SubmoduleReduction R M where
  toFun N := some (N.colon Set.univ ^ (k - 1) • N)
  mono' h :=
    Submodule.smul_mono (pow_le_pow_left' (Submodule.colon_mono h Set.Subset.rfl) _) h
  le_apply' _ := Submodule.smul_le_right

@[simp]
theorem powColon_apply (k : ℕ) (N : Submodule R M) :
    SubmoduleReduction.powColon R M k N = some (N.colon Set.univ ^ (k - 1) • N) :=
  rfl

@[simp]
theorem evalSet_powColon (k : ℕ) (N : Submodule R M) :
    (SubmoduleReduction.powColon R M k).evalSet N =
      ((N.colon Set.univ ^ (k - 1) • N : Submodule R M) : Set M) :=
  rfl

/-- The colon-top submodule reduction $\phi_M(N) = (N :_R M) M$. -/
@[expose] def colonTop : SubmoduleReduction R M where
  toFun N := some (N.colon Set.univ • (⊤ : Submodule R M))
  mono' h := Submodule.smul_mono (Submodule.colon_mono h Set.Subset.rfl) le_rfl
  le_apply' _ := smul_le.mpr fun _ hr m _ ↦ mem_colon_univ_iff.mp hr m

@[simp]
theorem colonTop_apply (N : Submodule R M) :
    SubmoduleReduction.colonTop R M N = some (N.colon Set.univ • (⊤ : Submodule R M)) :=
  rfl

@[simp]
theorem evalSet_colonTop (N : Submodule R M) :
    (SubmoduleReduction.colonTop R M).evalSet N =
      ((N.colon Set.univ • (⊤ : Submodule R M) : Submodule R M) : Set M) :=
  rfl

end Examples

end SubmoduleReduction

/-! ### $\delta$-$S$-primary and $\phi$-$\delta$-$S$-primary submodules and ideals -/

section PrimaryDefs

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A proper submodule $N \le M$ with $\delta(N :_R M) \cap S = \emptyset$ is
$\delta$-$S$-primary associated to $s \in S$ if whenever $a m \in N$ ($a \in R, m \in M$),
either $s a \in \delta(N :_R M)$ or $s m \in N$. -/
@[expose] def IsDeltaSPrimary (δ : IdealExpansion R) (S : Submonoid R)
    (N : Submodule R M) (s : S) : Prop :=
  N ≠ ⊤ ∧ Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R) ∧
    ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → (s : R) * a ∈ δ (N.colon Set.univ) ∨ (s : R) • m ∈ N

/-- Definitional unfolding of `IsDeltaSPrimary`. -/
theorem isDeltaSPrimary_def (δ : IdealExpansion R) (S : Submonoid R)
    (N : Submodule R M) (s : S) :
    IsDeltaSPrimary δ S N s ↔
      N ≠ ⊤ ∧ Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R) ∧
        ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → (s : R) * a ∈ δ (N.colon Set.univ) ∨ (s : R) • m ∈ N :=
  Iff.rfl

/-- A proper submodule $N \le M$ with $\delta(N :_R M) \cap S = \emptyset$ is
$\phi$-$\delta$-$S$-primary associated to $s \in S$ if whenever
$a m \in N \setminus \phi(N)$ ($a \in R, m \in M$), either $s a \in \delta(N :_R M)$ or
$s m \in N$. -/
@[expose] def IsPhiDeltaSPrimary (φ : SubmoduleReduction R M) (δ : IdealExpansion R)
    (S : Submonoid R) (N : Submodule R M) (s : S) : Prop :=
  N ≠ ⊤ ∧ Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R) ∧
    ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → a • m ∉ φ.evalSet N →
      (s : R) * a ∈ δ (N.colon Set.univ) ∨ (s : R) • m ∈ N

/-- Definitional unfolding of `IsPhiDeltaSPrimary`. -/
theorem isPhiDeltaSPrimary_def (φ : SubmoduleReduction R M) (δ : IdealExpansion R)
    (S : Submonoid R) (N : Submodule R M) (s : S) :
    IsPhiDeltaSPrimary φ δ S N s ↔
      N ≠ ⊤ ∧ Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R) ∧
        ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → a • m ∉ φ.evalSet N →
          (s : R) * a ∈ δ (N.colon Set.univ) ∨ (s : R) • m ∈ N :=
  Iff.rfl

/-- A proper submodule $N \le M$ is $\phi$-prime if whenever $a m \in N \setminus \phi(N)$,
either $m \in N$ or $a \in (N :_R M)$. -/
@[expose] def IsPhiPrime (φ : SubmoduleReduction R M) (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → a • m ∉ φ.evalSet N →
    m ∈ N ∨ a ∈ N.colon Set.univ

/-- Definitional unfolding of `IsPhiPrime`. -/
theorem isPhiPrime_def (φ : SubmoduleReduction R M) (N : Submodule R M) :
    IsPhiPrime φ N ↔
      N ≠ ⊤ ∧ ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → a • m ∉ φ.evalSet N →
        m ∈ N ∨ a ∈ N.colon Set.univ :=
  Iff.rfl

/-- A proper submodule $N \le M$ is $\delta$-primary if whenever $a m \in N$,
either $m \in N$ or $a \in \delta(N :_R M)$. -/
@[expose] def IsDeltaPrimary (δ : IdealExpansion R) (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → m ∈ N ∨ a ∈ δ (N.colon Set.univ)

/-- Definitional unfolding of `IsDeltaPrimary`. -/
theorem isDeltaPrimary_def (δ : IdealExpansion R) (N : Submodule R M) :
    IsDeltaPrimary δ N ↔
      N ≠ ⊤ ∧ ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → m ∈ N ∨ a ∈ δ (N.colon Set.univ) :=
  Iff.rfl

/-- A proper submodule $N \le M$ is $\phi$-$\delta$-primary if whenever
$a m \in N \setminus \phi(N)$, either $m \in N$ or $a \in \delta(N :_R M)$. -/
@[expose] def IsPhiDeltaPrimary (φ : SubmoduleReduction R M) (δ : IdealExpansion R)
    (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → a • m ∉ φ.evalSet N →
    m ∈ N ∨ a ∈ δ (N.colon Set.univ)

/-- Definitional unfolding of `IsPhiDeltaPrimary`. -/
theorem isPhiDeltaPrimary_def (φ : SubmoduleReduction R M) (δ : IdealExpansion R)
    (N : Submodule R M) :
    IsPhiDeltaPrimary φ δ N ↔
      N ≠ ⊤ ∧ ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → a • m ∉ φ.evalSet N →
        m ∈ N ∨ a ∈ δ (N.colon Set.univ) :=
  Iff.rfl

/-- A proper submodule $N \le M$ with $(N :_R M) \cap S = \emptyset$ is $S$-prime associated
to $s \in S$ if whenever $a m \in N$, either $s m \in N$ or $s a \in (N :_R M)$. -/
@[expose] def IsSPrime (S : Submonoid R) (N : Submodule R M) (s : S) : Prop :=
  N ≠ ⊤ ∧ Disjoint (N.colon Set.univ : Set R) (S : Set R) ∧
    ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → (s : R) * a ∈ N.colon Set.univ ∨ (s : R) • m ∈ N

/-- Definitional unfolding of `IsSPrime`. -/
theorem isSPrime_def (S : Submonoid R) (N : Submodule R M) (s : S) :
    IsSPrime S N s ↔
      N ≠ ⊤ ∧ Disjoint (N.colon Set.univ : Set R) (S : Set R) ∧
        ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N → (s : R) * a ∈ N.colon Set.univ ∨ (s : R) • m ∈ N :=
  Iff.rfl

/-- A proper submodule $N \le M$ with $\sqrt{(N :_R M)} \cap S = \emptyset$ is $S$-primary
associated to $s \in S$ if whenever $a m \in N$, either $s m \in N$ or
$s a \in \sqrt{(N :_R M)}$. -/
@[expose] def IsSPrimary (S : Submonoid R) (N : Submodule R M) (s : S) : Prop :=
  N ≠ ⊤ ∧ Disjoint ((N.colon Set.univ).radical : Set R) (S : Set R) ∧
    ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N →
      (s : R) * a ∈ (N.colon Set.univ).radical ∨ (s : R) • m ∈ N

/-- Definitional unfolding of `IsSPrimary`. -/
theorem isSPrimary_def (S : Submonoid R) (N : Submodule R M) (s : S) :
    IsSPrimary S N s ↔
      N ≠ ⊤ ∧ Disjoint ((N.colon Set.univ).radical : Set R) (S : Set R) ∧
        ∀ ⦃a : R⦄ ⦃m : M⦄, a • m ∈ N →
          (s : R) * a ∈ (N.colon Set.univ).radical ∨ (s : R) • m ∈ N :=
  Iff.rfl

end PrimaryDefs

section Specializations

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

private theorem disjoint_bot_submonoid_iff (I : Ideal R) :
    Disjoint (I : Set R) ((⊥ : Submonoid R) : Set R) ↔ I ≠ ⊤ := by
  rw [Set.disjoint_left, Submonoid.coe_bot]
  refine ⟨fun h htop ↦ h (htop ▸ Submodule.mem_top) rfl, fun hne r hr hr1 ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hr1
  exact hne ((Ideal.eq_top_iff_one I).mpr (hr1 ▸ hr))

private theorem colon_univ_disjoint_bot_of_ne_top {N : Submodule R M} (hN : N ≠ ⊤) :
    Disjoint (N.colon Set.univ : Set R) ((⊥ : Submonoid R) : Set R) :=
  (disjoint_bot_submonoid_iff (N.colon Set.univ)).mpr (colon_univ_ne_top_iff.mpr hN)

/-- Example 2.6 (1): $N$ is a prime submodule iff $N$ is
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem isPrime_iff_isPhiDeltaSPrimary {N : Submodule R M} :
    N.IsPrime ↔
      IsPhiDeltaSPrimary (SubmoduleReduction.empty R M) (IdealExpansion.id R) ⊥ N 1 := by
  rw [isPrime_iff, isPhiDeltaSPrimary_def]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, colon_univ_disjoint_bot_of_ne_top hne, fun {a m} ham _ ↦ ?_⟩,
    fun ⟨hne, _, h⟩ ↦ ⟨hne, fun {a m} ham ↦ ?_⟩⟩
  · simpa [or_comm] using h ham
  · have h' := h ham (SubmoduleReduction.mem_optToSet_none _)
    simpa [or_comm] using h'

/-- Example 2.6 (2): $N$ is a primary submodule iff $N$ is
$\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$\{1\}$-primary. -/
theorem isPrimary_iff_isPhiDeltaSPrimary {N : Submodule R M} :
    N.IsPrimary ↔
      IsPhiDeltaSPrimary (SubmoduleReduction.empty R M) (IdealExpansion.radical R) ⊥ N 1 := by
  rw [isPrimary_iff, isPhiDeltaSPrimary_def]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, ?_, fun {a m} ham _ ↦ ?_⟩,
    fun ⟨hne, _, h⟩ ↦ ⟨hne, fun {a m} ham ↦ ?_⟩⟩
  · rw [IdealExpansion.radical_apply, disjoint_bot_submonoid_iff]
    exact fun htop ↦ (colon_univ_ne_top_iff.mpr hne) (Ideal.radical_eq_top.mp htop)
  · simpa [or_comm] using h ham
  · have h' := h ham (SubmoduleReduction.mem_optToSet_none _)
    simpa [or_comm] using h'

/-- Example 2.6 (3): $N$ is a $\phi$-prime submodule iff $N$ is
$\phi$-$\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem isPhiPrime_iff_isPhiDeltaSPrimary {φ : SubmoduleReduction R M} {N : Submodule R M} :
    IsPhiPrime φ N ↔ IsPhiDeltaSPrimary φ (IdealExpansion.id R) ⊥ N 1 := by
  rw [isPhiPrime_def, isPhiDeltaSPrimary_def]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, colon_univ_disjoint_bot_of_ne_top hne, fun {a m} ham hn ↦ ?_⟩,
    fun ⟨hne, _, h⟩ ↦ ⟨hne, fun {a m} ham hn ↦ ?_⟩⟩
  · simpa [or_comm] using h ham hn
  · simpa [or_comm] using h ham hn

/-- Example 2.6 (4) (with properness guard $\delta(N :_R M) \ne R$): $N$ is a
$\phi$-$\delta$-primary submodule iff $N$ is $\phi$-$\delta$-$\{1\}$-primary. -/
theorem isPhiDeltaPrimary_iff_isPhiDeltaSPrimary {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {N : Submodule R M} (hδ : δ (N.colon Set.univ) ≠ ⊤) :
    IsPhiDeltaPrimary φ δ N ↔ IsPhiDeltaSPrimary φ δ ⊥ N 1 := by
  rw [isPhiDeltaPrimary_def, isPhiDeltaSPrimary_def, disjoint_bot_submonoid_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, hδ, fun {a m} ham hn ↦ ?_⟩,
    fun ⟨hne, _, h⟩ ↦ ⟨hne, fun {a m} ham hn ↦ ?_⟩⟩
  · simpa [or_comm] using h ham hn
  · simpa [or_comm] using h ham hn

/-- Example 2.6 (5): $N$ is $S$-prime associated to $s \in S$ iff $N$ is
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S$-primary associated to $s$. -/
theorem isSPrime_iff_isPhiDeltaSPrimary {S : Submonoid R} {N : Submodule R M} {s : S} :
    IsSPrime S N s ↔
      IsPhiDeltaSPrimary (SubmoduleReduction.empty R M) (IdealExpansion.id R) S N s := by
  rw [isSPrime_def, isPhiDeltaSPrimary_def]
  refine ⟨fun ⟨hne, hdisj, h⟩ ↦ ⟨hne, hdisj, fun {a m} ham _ ↦ h ham⟩,
    fun ⟨hne, hdisj, h⟩ ↦
      ⟨hne, hdisj, fun {a m} ham ↦ h ham (SubmoduleReduction.mem_optToSet_none _)⟩⟩

/-- Example 2.6 (6): $N$ is $S$-primary associated to $s \in S$ iff $N$ is
$\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$S$-primary associated to $s$. -/
theorem isSPrimary_iff_isPhiDeltaSPrimary {S : Submonoid R} {N : Submodule R M} {s : S} :
    IsSPrimary S N s ↔
      IsPhiDeltaSPrimary (SubmoduleReduction.empty R M) (IdealExpansion.radical R) S N s := by
  rw [isSPrimary_def, isPhiDeltaSPrimary_def]
  refine ⟨fun ⟨hne, hdisj, h⟩ ↦ ⟨hne, hdisj, fun {a m} ham _ ↦ h ham⟩,
    fun ⟨hne, hdisj, h⟩ ↦
      ⟨hne, hdisj, fun {a m} ham ↦ h ham (SubmoduleReduction.mem_optToSet_none _)⟩⟩

/-- Monotonicity in $\delta$: if $\delta_1 \le \delta_2$ and $\delta_2(N :_R M) \cap S = \emptyset$,
every $\phi$-$\delta_1$-$S$-primary submodule is $\phi$-$\delta_2$-$S$-primary. -/
theorem IsPhiDeltaSPrimary.mono_expansion {φ : SubmoduleReduction R M}
    {δ₁ δ₂ : IdealExpansion R} (hle : δ₁ ≤ δ₂) {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ δ₁ S N s)
    (hdisj : Disjoint (δ₂ (N.colon Set.univ) : Set R) (S : Set R)) :
    IsPhiDeltaSPrimary φ δ₂ S N s :=
  ⟨hN.1, hdisj, fun _ _ ham hn ↦ (hN.2.2 ham hn).imp (fun ha ↦ hle _ ha) id⟩

/-- Every $\phi$-$S$-primary submodule (i.e. $\phi$-$\delta_{\mathrm{id}}$-$S$-primary) with
$\delta(N :_R M) \cap S = \emptyset$ is $\phi$-$\delta$-$S$-primary. -/
theorem IsPhiDeltaSPrimary.of_isPhiSPrimary {φ : SubmoduleReduction R M}
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ (IdealExpansion.id R) S N s)
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R)) :
    IsPhiDeltaSPrimary φ δ S N s :=
  hN.mono_expansion (fun I ↦ δ.le_apply I) hdisj

/-- Monotonicity in $\phi$: if $\phi_1 \le \phi_2$, every $\phi_1$-$\delta$-$S$-primary
submodule is $\phi_2$-$\delta$-$S$-primary. -/
theorem IsPhiDeltaSPrimary.mono_reduction {φ₁ φ₂ : SubmoduleReduction R M} (hle : φ₁ ≤ φ₂)
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsPhiDeltaSPrimary φ₁ δ S N s) :
    IsPhiDeltaSPrimary φ₂ δ S N s :=
  ⟨hN.1, hN.2.1, fun _ _ ham hn ↦ hN.2.2 ham fun h1 ↦ hn (hle N h1)⟩

/-- Every $\delta$-$S$-primary submodule is $\phi$-$\delta$-$S$-primary for any reduction $\phi$. -/
theorem IsDeltaSPrimary.isPhiDeltaSPrimary (φ : SubmoduleReduction R M)
    {δ : IdealExpansion R} {S : Submonoid R} {N : Submodule R M} {s : S}
    (hN : IsDeltaSPrimary δ S N s) :
    IsPhiDeltaSPrimary φ δ S N s :=
  ⟨hN.1, hN.2.1, fun _ _ ham _ ↦ hN.2.2 ham⟩

/-- Characterization of $\delta$-$S$-primarity as $\phi_\emptyset$-$\delta$-$S$-primarity. -/
theorem isDeltaSPrimary_iff_isPhiDeltaSPrimary {δ : IdealExpansion R} {S : Submonoid R}
    {N : Submodule R M} {s : S} :
    IsDeltaSPrimary δ S N s ↔
      IsPhiDeltaSPrimary (SubmoduleReduction.empty R M) δ S N s :=
  ⟨fun h ↦ h.isPhiDeltaSPrimary _,
    fun h ↦ ⟨h.1, h.2.1, fun _ _ ham ↦ h.2.2 ham (SubmoduleReduction.mem_optToSet_none _)⟩⟩

/-- Every $\phi$-$\delta$-primary submodule $N$ with $\delta(N :_R M) \cap S = \emptyset$ is
$\phi$-$\delta$-$S$-primary associated to every $s \in S$. -/
theorem IsPhiDeltaPrimary.isPhiDeltaSPrimary {φ : SubmoduleReduction R M} {δ : IdealExpansion R}
    {S : Submonoid R} {N : Submodule R M} (hN : IsPhiDeltaPrimary φ δ N)
    (hdisj : Disjoint (δ (N.colon Set.univ) : Set R) (S : Set R)) (s : S) :
    IsPhiDeltaSPrimary φ δ S N s := by
  refine ⟨hN.1, hdisj, fun {a m} ham hn ↦ ?_⟩
  rcases hN.2 ham hn with hm | ha
  · exact Or.inr (N.smul_mem (s : R) hm)
  · exact Or.inl ((δ (N.colon Set.univ)).mul_mem_left (s : R) ha)

end Specializations

section IdealPrimaryDefs

variable {R : Type*} [CommSemiring R]

/-- A proper ideal $I$ of $R$ with $I \cap S = \emptyset$ is $\delta$-$S$-primary associated to
$s \in S$ if $a b \in I \implies s a \in I \vee s b \in \delta(I)$. -/
@[expose] def IsDeltaSPrimaryIdeal (δ : IdealExpansion R) (S : Submonoid R) (I : Ideal R)
    (s : S) : Prop :=
  I ≠ ⊤ ∧ Disjoint (I : Set R) (S : Set R) ∧
    ∀ ⦃a b : R⦄, a * b ∈ I → (s : R) * a ∈ I ∨ (s : R) * b ∈ δ I

/-- A proper ideal $I$ of $R$ with $I \cap S = \emptyset$ is $\phi$-$\delta$-$S$-primary associated
to $s \in S$ if $a b \in I \setminus \phi(I) \implies s a \in I \vee s b \in \delta(I)$. -/
@[expose] def IsPhiDeltaSPrimaryIdeal (φ : SubmoduleReduction R R) (δ : IdealExpansion R)
    (S : Submonoid R) (I : Ideal R) (s : S) : Prop :=
  I ≠ ⊤ ∧ Disjoint (I : Set R) (S : Set R) ∧
    ∀ ⦃a b : R⦄, a * b ∈ I → a * b ∉ φ.evalSet I → (s : R) * a ∈ I ∨ (s : R) * b ∈ δ I

/-- Definitional unfolding of `IsDeltaSPrimaryIdeal`. -/
theorem isDeltaSPrimaryIdeal_def (δ : IdealExpansion R) (S : Submonoid R) (I : Ideal R) (s : S) :
    IsDeltaSPrimaryIdeal δ S I s ↔
      I ≠ ⊤ ∧ Disjoint (I : Set R) (S : Set R) ∧
        ∀ ⦃a b : R⦄, a * b ∈ I → (s : R) * a ∈ I ∨ (s : R) * b ∈ δ I :=
  Iff.rfl

/-- Definitional unfolding of `IsPhiDeltaSPrimaryIdeal`. -/
theorem isPhiDeltaSPrimaryIdeal_def (φ : SubmoduleReduction R R) (δ : IdealExpansion R)
    (S : Submonoid R) (I : Ideal R) (s : S) :
    IsPhiDeltaSPrimaryIdeal φ δ S I s ↔
      I ≠ ⊤ ∧ Disjoint (I : Set R) (S : Set R) ∧
        ∀ ⦃a b : R⦄, a * b ∈ I → a * b ∉ φ.evalSet I → (s : R) * a ∈ I ∨ (s : R) * b ∈ δ I :=
  Iff.rfl

/-- Every $\phi$-$\delta$-$S$-primary submodule `(I : Submodule R R)` is a
$\phi$-$\delta$-$S$-primary ideal of $R$. -/
theorem IsPhiDeltaSPrimary.isPhiDeltaSPrimaryIdeal {φ : SubmoduleReduction R R}
    {δ : IdealExpansion R} {S : Submonoid R} {I : Ideal R} {s : S}
    (hI : IsPhiDeltaSPrimary φ δ S (I : Submodule R R) s) :
    IsPhiDeltaSPrimaryIdeal φ δ S I s := by
  rw [isPhiDeltaSPrimary_def, Submodule.colon_univ] at hI
  refine ⟨hI.1, hI.2.1.mono_left (δ.le_apply I), fun {a b} hab hn ↦ ?_⟩
  have hmem := hI.2.2
  simpa [smul_eq_mul, or_comm] using hmem (a := b) (m := a) (by simpa [mul_comm] using hab)
    (by simpa [mul_comm] using hn)

/-- Under $\delta(I) \cap S = \emptyset$, viewing an ideal $I$ as an $R$-submodule of $R$,
`IsPhiDeltaSPrimaryIdeal` coincides with `IsPhiDeltaSPrimary`. -/
theorem isPhiDeltaSPrimaryIdeal_iff_submodule_of_disjoint {φ : SubmoduleReduction R R}
    {δ : IdealExpansion R} {S : Submonoid R} {I : Ideal R} {s : S}
    (hdisj : Disjoint (δ I : Set R) (S : Set R)) :
    IsPhiDeltaSPrimaryIdeal φ δ S I s ↔ IsPhiDeltaSPrimary φ δ S (I : Submodule R R) s := by
  rw [isPhiDeltaSPrimaryIdeal_def, isPhiDeltaSPrimary_def, Submodule.colon_univ]
  refine ⟨fun ⟨hne, _, h⟩ ↦ ⟨hne, hdisj, fun {a m} ham hn ↦ ?_⟩,
    fun ⟨hne, _, h⟩ ↦ ⟨hne, hdisj.mono_left (δ.le_apply I), fun {a b} hab hn ↦ ?_⟩⟩
  · simpa [smul_eq_mul, or_comm] using h (b := a) (a := m) (by simpa [mul_comm] using ham)
      (by simpa [mul_comm] using hn)
  · simpa [smul_eq_mul, or_comm] using h (a := b) (m := a) (by simpa [mul_comm] using hab)
      (by simpa [mul_comm] using hn)

/-- Every $\delta$-$S$-primary submodule `(I : Submodule R R)` is a $\delta$-$S$-primary ideal
of $R$. -/
theorem IsDeltaSPrimary.isDeltaSPrimaryIdeal {δ : IdealExpansion R} {S : Submonoid R}
    {I : Ideal R} {s : S} (hI : IsDeltaSPrimary δ S (I : Submodule R R) s) :
    IsDeltaSPrimaryIdeal δ S I s := by
  rw [isDeltaSPrimary_def, Submodule.colon_univ] at hI
  refine ⟨hI.1, hI.2.1.mono_left (δ.le_apply I), fun {a b} hab ↦ ?_⟩
  have hmem := hI.2.2
  simpa [smul_eq_mul, or_comm] using hmem (a := b) (m := a) (by simpa [mul_comm] using hab)

/-- Under $\delta(I) \cap S = \emptyset$, viewing an ideal $I$ as an $R$-submodule of $R$,
`IsDeltaSPrimaryIdeal` coincides with `IsDeltaSPrimary`. -/
theorem isDeltaSPrimaryIdeal_iff_submodule_of_disjoint {δ : IdealExpansion R} {S : Submonoid R}
    {I : Ideal R} {s : S} (hdisj : Disjoint (δ I : Set R) (S : Set R)) :
    IsDeltaSPrimaryIdeal δ S I s ↔ IsDeltaSPrimary δ S (I : Submodule R R) s := by
  rw [isDeltaSPrimaryIdeal_def, isDeltaSPrimary_def, Submodule.colon_univ]
  refine ⟨fun ⟨hne, _, h⟩ ↦ ⟨hne, hdisj, fun {a m} ham ↦ ?_⟩,
    fun ⟨hne, _, h⟩ ↦ ⟨hne, hdisj.mono_left (δ.le_apply I), fun {a b} hab ↦ ?_⟩⟩
  · simpa [smul_eq_mul, or_comm] using h (b := a) (a := m) (by simpa [mul_comm] using ham)
  · simpa [smul_eq_mul, or_comm] using h (a := b) (m := a) (by simpa [mul_comm] using hab)

end IdealPrimaryDefs

end Papers.arxiv_2307_16175
