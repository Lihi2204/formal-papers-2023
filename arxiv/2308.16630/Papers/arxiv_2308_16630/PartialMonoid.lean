module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquin Diaz Boils, Orlando Galdames Bravo,
   "A lattice-ordered monoid on multilayer networks", arXiv:2308.16630,
   https://arxiv.org/abs/2308.16630. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16630.Lattice
public import Mathlib.Algebra.Group.Defs

import Mathlib.Tactic.FinCases

/-!
# Lattice-Ordered Partial Monoid, DRl-Monoids, and Deletion Property

This module formalizes Section 5 of Díaz-Boils and Galdames-Bravo,
*A lattice-ordered monoid on multilayer networks* (`arXiv:2308.16630`), together with an
explicit intended-domain witness combining all constructed operations on a non-degenerate
three-layer colored network.

## Main declarations

- `Papers.arxiv_2308_16630.MultilayerConcat.padd`: the partial minimum operation `+` on
  $\bigcirc G(k)$ defined on comparable pairs (`some y` if `y ≤ x`, `some x` if `x ≤ y`,
  `none` otherwise), together with `padd_eq_some_iff` and `padd_comm`.
- `Papers.arxiv_2308_16630.MultilayerConcat.padd_assoc_of_pairwise`: partial associativity on
  pairwise-comparable triples (`(x, y)`, `(y, z)`, `(x, z)`).
- `Papers.arxiv_2308_16630.MultilayerConcat.padd_topConcat`,
  `Papers.arxiv_2308_16630.MultilayerConcat.padd_mono`,
  `Papers.arxiv_2308_16630.MultilayerConcat.padd_sup_of_pairwise`,
  `Papers.arxiv_2308_16630.MultilayerConcat.padd_inf_of_pairwise`: Section 5 lattice-ordered
  partial monoid laws on comparable concatenations with identity `topConcat G` ($1_\odot$).
- `Papers.arxiv_2308_16630.MultilayerConcat.mergeAt_padd`,
  `Papers.arxiv_2308_16630.MultilayerConcat.mergeAt_top`: each merging operator $f_j$ is a
  lattice partial homomorphism on $\bigcirc G(k)$.
- `Papers.arxiv_2308_16630.tupleReplace_add_hom_iff`,
  `Papers.arxiv_2308_16630.tupleReplaceAddMonoidHom`,
  `Papers.arxiv_2308_16630.ex_tuple_replace_add_monoid_hom_witness`: repaired Section 5
  criterion for when $f_{\vec{a},\vec{b}}$ preserves addition and yields an `AddMonoidHom`
  on $(M, +)$, with an intended-domain witness on `(Fin 3, max, 0)`.
- `Papers.arxiv_2308_16630.DRlMonoid`: dually residuated lattice-ordered monoid structure,
  instantiated canonically on $(\bigcirc G(k), \sqcup, \le, \bot, \sqcap, \sqcup, \setminus)$
  (`MultilayerConcat.instDRlMonoid`).
- `Papers.arxiv_2308_16630.IsLeftRegularBand`: left-regular band property (`idempotent` and
  `x + y + x = x + y`), verified for the total meet operation `⊓`
  (`MultilayerConcat.inf_isLeftRegularBand`), `instDRlAddSemigroup`
  (`MultilayerConcat.isLeftRegularBand_sup`), and comparable `padd` triples
  (`MultilayerConcat.padd_deletion`).
- `Papers.arxiv_2308_16630.MultilayerConcat.le_iff_padd_eq_left`,
  `Papers.arxiv_2308_16630.MultilayerConcat.le_iff_sup_eq_right`: partial-minimum and total-join
  order characterizations.
- `Papers.arxiv_2308_16630.exThreeLayerNetwork`,
  `Papers.arxiv_2308_16630.ex_three_layer_pipeline`: concrete non-degenerate 3-layer 3-colored
  network on `Fin 4` witnessing injectivity of `eval`, level jumps of `mergeAt`, closure
  monotonicity, semi-orthocomplements, `padd`, and `DRlMonoid` laws simultaneously.

## Source correspondence

- Section 5 (`monoid`), Partial minimum and partial commutative monoid:
  `MultilayerConcat.padd`, `MultilayerConcat.padd_eq_some_iff`, `MultilayerConcat.padd_comm`,
  `MultilayerConcat.padd_assoc_of_pairwise`, `MultilayerConcat.padd_topConcat`,
  `MultilayerConcat.topConcat_padd`.
- Section 5, Lattice partial homomorphisms $f_j$: `MultilayerConcat.mergeAt_padd`,
  `MultilayerConcat.mergeAt_top`.
- Section 5, Tuple-replacement monoid homomorphism (repaired):
  `tupleReplace_add_hom_iff`, `tupleReplaceAddMonoidHom`,
  `ex_tuple_replace_add_monoid_hom_witness`.
- Section 5, Lattice-ordered partial monoid laws: `MultilayerConcat.padd_mono`,
  `MultilayerConcat.padd_sup_of_pairwise`, `MultilayerConcat.padd_inf_of_pairwise`.
- Section 5, DRl-monoid structure (repaired): `DRlMonoid`,
  `MultilayerConcat.instDRlMonoid`, `MultilayerConcat.sdiff_least_upper`.
- Section 5.1 (`The deletion property`), Left-regular band and order characterization:
  `IsLeftRegularBand`, `MultilayerConcat.inf_isLeftRegularBand`,
  `MultilayerConcat.padd_deletion`, `MultilayerConcat.le_iff_padd_eq_left`,
  `MultilayerConcat.le_iff_sup_eq_right`.
- End-to-end intended-domain witness: `exThreeLayerNetwork`, `ex_three_layer_pipeline`.

## Formalization Notes

In Section 5 of `arXiv:2308.16630`: (i) the tuple-replacement monoid homomorphism proposition
(lines 955–959) omits the identity-preservation condition needed when $0 \in \{\vec{a}\}$
and implies the false equivalence when $b$ is not strictly absorbing or when $x + y = a$;
(ii) the DRl-partial monoid proposition (lines 1027–1042) uses $x + y = \min(x, y)$ with
identity $0 = 1_\odot$, under which $x - x = \otimes \cdots \otimes$ fails $x - x \ge 0 = 1_\odot$
and $x + (y - x) \ge y$ fails whenever $x$ has a $\otimes$ where $y$ has $\odot$; we formalize
the canonical Boolean DRl-monoid structure under join (`⊔`), bottom (`⊥`), and relative
difference (`\`); (iii) line 1070 states `x ≤ y ↔ x + y = y` for partial minimum `+`, whereas
partial minimum gives `x ≤ y ↔ x + y = some x` (`x + y = y` holds for join `⊔`).
Counterexamples are in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16630

/-! ### Partial minimum operation and lattice-ordered partial monoid on $\bigcirc G(k)$ -/

namespace MultilayerConcat

section PartialMonoid

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

/-- Partial minimum operation `padd` ($+$) on $\bigcirc G(k)$: returns `some y` if `y ≤ x`,
`some x` if `x ≤ y`, and `none` when `x` and `y` are incomparable. -/
def padd (x y : MultilayerConcat G) : Option (MultilayerConcat G) :=
  if y ≤ x then some y else if x ≤ y then some x else none

/-- Characterization of when `padd x y = some z`. -/
theorem padd_eq_some_iff (x y z : MultilayerConcat G) :
    padd x y = some z ↔ (y ≤ x ∧ z = y) ∨ (x ≤ y ∧ z = x) := by
  dsimp only [padd]
  split_ifs with hyx hxy
  · constructor
    · intro h
      exact Or.inl ⟨hyx, (Option.some.inj h).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨hxy', rfl⟩)
      · rfl
      · exact congrArg some (le_antisymm hyx hxy')
  · constructor
    · intro h
      exact Or.inr ⟨hxy, (Option.some.inj h).symm⟩
    · rintro (⟨hyx', rfl⟩ | ⟨_, rfl⟩)
      · exact absurd hyx' hyx
      · rfl
  · constructor
    · intro h; cases h
    · rintro (⟨hyx', _⟩ | ⟨hxy', _⟩)
      · exact absurd hyx' hyx
      · exact absurd hxy' hxy

/-- `padd x y` is defined iff `x` and `y` are comparable. -/
theorem padd_isSome_iff (x y : MultilayerConcat G) :
    (padd x y).isSome ↔ y ≤ x ∨ x ≤ y := by
  dsimp only [padd]
  split_ifs with hyx hxy
  · simp [hyx]
  · simp [hxy]
  · simp [hyx, hxy]

/-- When `y ≤ x`, `padd x y = some y`. -/
@[simp]
theorem padd_of_ge {x y : MultilayerConcat G} (h : y ≤ x) : padd x y = some y := by
  simp [padd, h]

/-- When `x ≤ y`, `padd x y = some x`. -/
@[simp]
theorem padd_of_le {x y : MultilayerConcat G} (h : x ≤ y) : padd x y = some x := by
  dsimp only [padd]
  split_ifs with hyx
  · exact congrArg some (le_antisymm hyx h)
  · rfl

/-- `padd` is commutative on $\bigcirc G(k)$. -/
theorem padd_comm (x y : MultilayerConcat G) : padd x y = padd y x := by
  dsimp only [padd]
  split_ifs with hyx hxy
  · exact congrArg some (le_antisymm hyx hxy)
  · rfl
  · rfl
  · rfl

/-- `padd` is idempotent: `padd x x = some x`. -/
theorem padd_self (x : MultilayerConcat G) : padd x x = some x :=
  padd_of_le le_rfl

/-- `topConcat G` ($1_\odot$) is the right identity for `padd`. -/
theorem padd_topConcat (x : MultilayerConcat G) : padd x (topConcat G) = some x :=
  padd_of_le (le_topConcat x)

/-- `topConcat G` ($1_\odot$) is the left identity for `padd`. -/
theorem topConcat_padd (x : MultilayerConcat G) : padd (topConcat G) x = some x :=
  padd_of_ge (le_topConcat x)

/-- Whenever `x` and `y` are comparable, `padd x y = some (x ⊓ y)`. -/
theorem padd_eq_some_inf_of_comparable {x y : MultilayerConcat G} (h : y ≤ x ∨ x ≤ y) :
    padd x y = some (x ⊓ y) := by
  rcases h with hyx | hxy
  · rw [padd_of_ge hyx, inf_eq_right.mpr hyx]
  · rw [padd_of_le hxy, inf_eq_left.mpr hxy]

/-- Partial associativity of `padd` on pairwise-comparable triples: `(x + y) + z = x + (y + z)`,
both reducing to `some (x ⊓ y ⊓ z)`. -/
theorem padd_assoc_of_pairwise {x y z : MultilayerConcat G}
    (hxy : y ≤ x ∨ x ≤ y) (hyz : z ≤ y ∨ y ≤ z) (hxz : z ≤ x ∨ x ≤ z) :
    (padd x y).bind (fun xy ↦ padd xy z) = (padd y z).bind (fun yz ↦ padd x yz) := by
  have hL_comp : z ≤ x ⊓ y ∨ x ⊓ y ≤ z := by
    rcases hxy with hyx | hxy
    · rw [inf_eq_right.mpr hyx]; exact hyz
    · rw [inf_eq_left.mpr hxy]; exact hxz
  have hR_comp : y ⊓ z ≤ x ∨ x ≤ y ⊓ z := by
    rcases hyz with hzy | hyz
    · rw [inf_eq_right.mpr hzy]; exact hxz
    · rw [inf_eq_left.mpr hyz]; exact hxy
  rw [padd_eq_some_inf_of_comparable hxy, padd_eq_some_inf_of_comparable hyz,
    Option.bind_some, Option.bind_some,
    padd_eq_some_inf_of_comparable hL_comp, padd_eq_some_inf_of_comparable hR_comp, inf_assoc]

/-- Each merging operator $f_j$ preserves the partial minimum operation and the identity
$1_\odot$ (`mergeAt_padd` + `mergeAt_top`), making $f_j$ a lattice partial homomorphism. -/
theorem mergeAt_padd (j : Fin (k - 1)) (x y : MultilayerConcat G)
    (h : y ≤ x ∨ x ≤ y) :
    padd (mergeAt j x) (mergeAt j y) = (padd x y).map (mergeAt j) := by
  rcases h with hyx | hxy
  · rw [padd_of_ge hyx, padd_of_ge (mergeAt_monotone j hyx), Option.map_some]
  · rw [padd_of_le hxy, padd_of_le (mergeAt_monotone j hxy), Option.map_some]

/-- Each merging operator $f_j$ fixes the partial-monoid identity `topConcat G` ($1_\odot$). -/
@[simp]
theorem mergeAt_top (j : Fin (k - 1)) :
    mergeAt j (topConcat G) = topConcat G := by
  ext i
  simp

/-- Monotonicity of partial minimum `padd` when both pairs are comparable. -/
theorem padd_mono {a b c : MultilayerConcat G} (hab : a ≤ b)
    (hac : c ≤ a ∨ a ≤ c) (hbc : c ≤ b ∨ b ≤ c)
    {x y : MultilayerConcat G} (hx : padd a c = some x) (hy : padd b c = some y) :
    x ≤ y := by
  rw [padd_eq_some_inf_of_comparable hac] at hx
  rw [padd_eq_some_inf_of_comparable hbc] at hy
  have hxeq := (Option.some.inj hx).symm
  have hyeq := (Option.some.inj hy).symm
  rw [hxeq, hyeq]
  exact inf_le_inf_right c hab

/-- Distributivity of `padd` over binary joins `⊔` when `(a, b)`, `(a, c)`, and `(a, b ⊔ c)`
are comparable. -/
theorem padd_sup_of_pairwise {a b c : MultilayerConcat G}
    (hab : b ≤ a ∨ a ≤ b) (hac : c ≤ a ∨ a ≤ c) (habc : b ⊔ c ≤ a ∨ a ≤ b ⊔ c) :
    padd a (b ⊔ c) = Option.map₂ (· ⊔ ·) (padd a b) (padd a c) := by
  rw [padd_eq_some_inf_of_comparable habc, padd_eq_some_inf_of_comparable hab,
    padd_eq_some_inf_of_comparable hac]
  change some (a ⊓ (b ⊔ c)) = some (a ⊓ b ⊔ a ⊓ c)
  rw [inf_sup_left]

/-- Distributivity of `padd` over binary meets `⊓` when `(a, b)`, `(a, c)`, and `(a, b ⊓ c)`
are comparable. -/
theorem padd_inf_of_pairwise {a b c : MultilayerConcat G}
    (hab : b ≤ a ∨ a ≤ b) (hac : c ≤ a ∨ a ≤ c) (habc : b ⊓ c ≤ a ∨ a ≤ b ⊓ c) :
    padd a (b ⊓ c) = Option.map₂ (· ⊓ ·) (padd a b) (padd a c) := by
  rw [padd_eq_some_inf_of_comparable habc, padd_eq_some_inf_of_comparable hab,
    padd_eq_some_inf_of_comparable hac]
  change some (a ⊓ (b ⊓ c)) = some ((a ⊓ b) ⊓ (a ⊓ c))
  congr 1
  exact inf_inf_distrib_left a b c

end PartialMonoid

end MultilayerConcat

/-! ### Repaired Section 5 tuple-replacement monoid homomorphism proposition -/

section TupleReplaceMonoid

/-- Exact repaired Section 5 characterization of when replacing `Set.range a` by a fixed
element `b₀` preserves addition on a monoid `(M, +)`. -/
theorem tupleReplace_add_hom_iff {M : Type*} [AddMonoid M] {n : ℕ} (a : Fin n → M) (b₀ : M) :
    (∀ x y : M, tupleReplace a (fun _ ↦ b₀) (x + y) =
        tupleReplace a (fun _ ↦ b₀) x + tupleReplace a (fun _ ↦ b₀) y) ↔
      (∀ x y : M, x ∉ Set.range a → y ∉ Set.range a →
          (x + y ∈ Set.range a → b₀ = x + y)) ∧
        (∀ x ∈ Set.range a, ∀ y : M, y ∈ Set.range a →
          ((x + y ∈ Set.range a → b₀ = b₀ + b₀) ∧
           (x + y ∉ Set.range a → x + y = b₀ + b₀))) ∧
        (∀ x ∈ Set.range a, ∀ y : M, y ∉ Set.range a →
          ((x + y ∈ Set.range a → b₀ = b₀ + y) ∧
           (x + y ∉ Set.range a → x + y = b₀ + y))) ∧
        (∀ x : M, x ∉ Set.range a → ∀ y ∈ Set.range a,
          ((x + y ∈ Set.range a → b₀ = x + b₀) ∧
           (x + y ∉ Set.range a → x + y = x + b₀))) := by
  classical
  let f := tupleReplace a (fun _ ↦ b₀)
  have hf_eq : ∀ z : M, f z = if z ∈ Set.range a then b₀ else z := by
    intro z
    rcases tupleReplace_cases a (fun _ ↦ b₀) z with ⟨hz, hfz⟩ | ⟨i, hzi, hfz⟩
    · simp [f, hfz, hz]
    · have hzmem : z ∈ Set.range a := ⟨i, hzi.symm⟩
      simp [f, hfz, hzmem]
  constructor
  · intro h
    refine ⟨fun x y hx hy hxy ↦ ?_, fun x hx y hy ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
        fun x hx y hy ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
        fun x hx y hy ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
    · have h0 := h x y
      change f (x + y) = f x + f y at h0
      rw [hf_eq (x + y), hf_eq x, hf_eq y] at h0
      simp only [hx, hy, ↓reduceIte, hxy] at h0
      exact h0
    · have h0 := h x y
      change f (x + y) = f x + f y at h0
      rw [hf_eq (x + y), hf_eq x, hf_eq y] at h0
      simp only [hx, hy, ↓reduceIte, hxy] at h0
      exact h0
    · have h0 := h x y
      change f (x + y) = f x + f y at h0
      rw [hf_eq (x + y), hf_eq x, hf_eq y] at h0
      simp only [hx, hy, ↓reduceIte, hxy] at h0
      exact h0
    · have h0 := h x y
      change f (x + y) = f x + f y at h0
      rw [hf_eq (x + y), hf_eq x, hf_eq y] at h0
      simp only [hx, hy, ↓reduceIte, hxy] at h0
      exact h0
    · have h0 := h x y
      change f (x + y) = f x + f y at h0
      rw [hf_eq (x + y), hf_eq x, hf_eq y] at h0
      simp only [hx, hy, ↓reduceIte, hxy] at h0
      exact h0
    · have h0 := h x y
      change f (x + y) = f x + f y at h0
      rw [hf_eq (x + y), hf_eq x, hf_eq y] at h0
      simp only [hx, hy, ↓reduceIte, hxy] at h0
      exact h0
    · have h0 := h x y
      change f (x + y) = f x + f y at h0
      rw [hf_eq (x + y), hf_eq x, hf_eq y] at h0
      simp only [hx, hy, ↓reduceIte, hxy] at h0
      exact h0
  · rintro ⟨h1, h2, h3, h4⟩ x y
    change f (x + y) = f x + f y
    rw [hf_eq (x + y), hf_eq x, hf_eq y]
    by_cases hx : x ∈ Set.range a <;> by_cases hy : y ∈ Set.range a
    · by_cases hxy : x + y ∈ Set.range a
      · simp only [hx, hy, hxy, ↓reduceIte]
        exact (h2 x hx y hy).1 hxy
      · simp only [hx, hy, hxy, ↓reduceIte]
        exact (h2 x hx y hy).2 hxy
    · by_cases hxy : x + y ∈ Set.range a
      · simp only [hx, hy, hxy, ↓reduceIte]
        exact (h3 x hx y hy).1 hxy
      · simp only [hx, hy, hxy, ↓reduceIte]
        exact (h3 x hx y hy).2 hxy
    · by_cases hxy : x + y ∈ Set.range a
      · simp only [hx, hy, hxy, ↓reduceIte]
        exact (h4 x hx y hy).1 hxy
      · simp only [hx, hy, hxy, ↓reduceIte]
        exact (h4 x hx y hy).2 hxy
    · by_cases hxy : x + y ∈ Set.range a
      · simp only [hx, hy, hxy, ↓reduceIte]
        exact h1 x y hx hy hxy
      · simp only [hx, hy, hxy, ↓reduceIte]

/-- Exact repaired Section 5 proposition with absorbing `b₀`, the full strictly-not-absorbing
condition (`x + y ∉ Set.range a ↔ x ∉ Set.range a ∧ y ∉ Set.range a`), and identity
preservation (`0 ∉ Set.range a ∨ b₀ = 0`): `tupleReplace a (fun _ ↦ b₀)` is an `AddMonoidHom`. -/
noncomputable def tupleReplaceAddMonoidHom {M : Type*} [AddMonoid M] {n : ℕ}
    (a : Fin n → M) (b₀ : M)
    (habs : ∀ x : M, b₀ + x = b₀ ∧ x + b₀ = b₀)
    (hsna : ∀ x y : M, x + y ∉ Set.range a ↔ x ∉ Set.range a ∧ y ∉ Set.range a)
    (hzero : (0 : M) ∉ Set.range a ∨ b₀ = 0) : M →+ M where
  toFun := tupleReplace a (fun _ ↦ b₀)
  map_zero' := by
    rcases hzero with hz | rfl
    · exact tupleReplace_eq_self_of_notMem a (fun _ ↦ b₀) hz
    · rcases tupleReplace_cases a (fun _ : Fin n ↦ (0 : M)) 0 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> exact h
  map_add' := by
    classical
    rw [tupleReplace_add_hom_iff a b₀]
    refine ⟨fun x y hx hy hxy ↦ ?_, fun x hx y _ ↦ ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩,
        fun x hx y _ ↦ ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩,
        fun x _ y hy ↦ ⟨fun _ ↦ ?_, fun hn ↦ ?_⟩⟩
    · exact absurd ((hsna x y).mpr ⟨hx, hy⟩) (not_not.mpr hxy)
    · exact (habs b₀).1.symm
    · exact absurd hx ((hsna x y).mp hn).1
    · exact (habs y).1.symm
    · exact absurd hx ((hsna x y).mp hn).1
    · exact (habs x).2.symm
    · exact absurd hy ((hsna x y).mp hn).2

/-- Concrete intended-domain witness for `tupleReplaceAddMonoidHom` on the additive monoid
`(Fin 3, max, 0)`: collapsing `{1, 2}` onto the absorbing element `2` preserves `0` and `max`. -/
theorem ex_tuple_replace_add_monoid_hom_witness :
    let inst : AddMonoid (Fin 3) :=
      { add := max
        add_assoc := max_assoc
        zero := 0
        zero_add := fun x ↦ max_eq_right (Fin.zero_le x)
        add_zero := fun x ↦ max_eq_left (Fin.zero_le x)
        nsmul := fun n x ↦ if n = 0 then 0 else x
        nsmul_zero := fun _ ↦ rfl
        nsmul_succ := fun n x ↦ by
          change (if n + 1 = 0 then (0 : Fin 3) else x) =
            max (if n = 0 then (0 : Fin 3) else x) x
          by_cases hn : n = 0
          · subst hn; simp
          · simp [hn] }
    ∃ φ : @AddMonoidHom (Fin 3) (Fin 3) inst.toAddZeroClass.toAddZero
        inst.toAddZeroClass.toAddZero,
      φ 0 = 0 ∧ φ 1 = 2 ∧ φ 2 = 2 := by
  intro inst
  let a : Fin 2 → Fin 3 := fun i ↦ match i with | 0 => 1 | 1 => 2
  let φ : @AddMonoidHom (Fin 3) (Fin 3) inst.toAddZeroClass.toAddZero
      inst.toAddZeroClass.toAddZero :=
    @tupleReplaceAddMonoidHom (Fin 3) inst 2 a 2
      (fun x ↦ ⟨max_eq_left (Fin.le_last x), max_eq_right (Fin.le_last x)⟩)
      (fun x y ↦ by
        have hnot : ∀ z : Fin 3, z ∉ Set.range a ↔ z = 0 := by
          intro z
          constructor
          · intro hz
            fin_cases z
            · rfl
            · exact absurd ⟨0, rfl⟩ hz
            · exact absurd ⟨1, rfl⟩ hz
          · rintro rfl ⟨i, hi⟩
            fin_cases i <;> cases hi
        rw [hnot, hnot, hnot]
        change max x y = 0 ↔ x = 0 ∧ y = 0
        fin_cases x <;> fin_cases y <;> decide)
      (Or.inl fun ⟨i, hi⟩ ↦ by fin_cases i <;> cases hi)
  have ha_inj : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  refine ⟨φ, φ.map_zero, ?_, ?_⟩
  · exact @tupleReplace_apply_of_injective (Fin 3) 2 a (fun _ ↦ (2 : Fin 3)) ha_inj 0
  · exact @tupleReplace_apply_of_injective (Fin 3) 2 a (fun _ ↦ (2 : Fin 3)) ha_inj 1

end TupleReplaceMonoid

/-! ### Dually residuated lattice-ordered monoids (`DRlMonoid`) on $\bigcirc G(k)$ -/

section DRlSection

/-- A *dually residuated lattice-ordered monoid* (DRl-monoid) on a carrier `A`, following
Section 5 (`arXiv:2308.16630`): a lattice `(A, ≤, ⊓, ⊔)` with an additive monoid `(A, +, 0)`
and difference `-` satisfying monotonicity of `+`, distributivity of `+` over `⊓` and `⊔`,
dual residuation `b + ((a - b) ⊔ 0) ≤ a ⊔ b`, and non-negativity of self-difference `0 ≤ x - x`. -/
class DRlMonoid (A : Type*) extends Lattice A, AddMonoid A, Sub A where
  /-- Left translation preserves order. -/
  add_le_add_left : ∀ a b : A, a ≤ b → ∀ c : A, c + a ≤ c + b
  /-- Right translation preserves order. -/
  add_le_add_right : ∀ a b : A, a ≤ b → ∀ c : A, a + c ≤ b + c
  /-- Left addition distributes over binary joins. -/
  add_sup_left : ∀ a b c : A, a + (b ⊔ c) = (a + b) ⊔ (a + c)
  /-- Right addition distributes over binary joins. -/
  add_sup_right : ∀ a b c : A, (b ⊔ c) + a = (b + a) ⊔ (c + a)
  /-- Left addition distributes over binary meets. -/
  add_inf_left : ∀ a b c : A, a + (b ⊓ c) = (a + b) ⊓ (a + c)
  /-- Right addition distributes over binary meets. -/
  add_inf_right : ∀ a b c : A, (b ⊓ c) + a = (b + a) ⊓ (c + a)
  /-- Left DRl-residuation inequality: `b + ((a - b) ⊔ 0) ≤ a ⊔ b`. -/
  add_sub_sup_zero_le : ∀ a b : A, b + ((a - b) ⊔ 0) ≤ a ⊔ b
  /-- Right DRl-residuation inequality: `((a - b) ⊔ 0) + b ≤ a ⊔ b`. -/
  sub_sup_zero_add_le : ∀ a b : A, ((a - b) ⊔ 0) + b ≤ a ⊔ b
  /-- Non-negativity of self-difference: `0 ≤ x - x`. -/
  zero_le_sub_self : ∀ x : A, 0 ≤ x - x
  /-- Dual residuation characterizing `a - b` as the least `z` with `b + z ≥ a`. -/
  sub_le_iff_le_add : ∀ a b c : A, a - b ≤ c ↔ a ≤ b + c

namespace MultilayerConcat

section DRlInstance

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

/-- On $\bigcirc G(k)$, the Boolean difference `x \ y` ($\odot$ where `x` is $\odot$ and `y` is
$\otimes$) is the exact least element `z` satisfying `y ⊔ z ≥ x`. -/
theorem sdiff_least_upper (x y z : MultilayerConcat G) :
    x \ y ≤ z ↔ x ≤ y ⊔ z := by
  rw [sdiff_le_iff]

/-- Canonical DRl-monoid structure on $\bigcirc G(k)$ with additive operation `⊔` (`sup`),
identity `⊥` (`botConcat G`), and difference `\` (`sdiff`). Notice that on a Boolean algebra,
`(a \ b) ⊔ ⊥ = a \ b` and `b ⊔ (a \ b) = a ⊔ b`, while `⊥ ≤ x \ x`. -/
@[instance_reducible]
def instDRlMonoid (G : Fin k → ColoredLayer V C) : DRlMonoid (MultilayerConcat G) where
  add := (· ⊔ ·)
  zero := ⊥
  sub := (· \ ·)
  add_assoc := sup_assoc
  zero_add := bot_sup_eq
  add_zero := sup_bot_eq
  nsmul n x := match n with | 0 => ⊥ | _ + 1 => x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    cases n with
    | zero => exact (bot_sup_eq x).symm
    | succ m => exact (sup_idem x).symm
  add_le_add_left _ _ h c := sup_le_sup_left h c
  add_le_add_right _ _ h c := sup_le_sup_right h c
  add_sup_left _ _ _ := sup_sup_distrib_left _ _ _
  add_sup_right _ _ _ := sup_sup_distrib_right _ _ _
  add_inf_left _ _ _ := sup_inf_left _ _ _
  add_inf_right _ _ _ := sup_inf_right _ _ _
  add_sub_sup_zero_le a b := by
    change b ⊔ ((a \ b) ⊔ ⊥) ≤ a ⊔ b
    rw [sup_bot_eq, sup_sdiff_self_right, sup_comm]
  sub_sup_zero_add_le a b := by
    change ((a \ b) ⊔ ⊥) ⊔ b ≤ a ⊔ b
    rw [sup_bot_eq, sup_comm (a \ b) b, sup_sdiff_self_right, sup_comm]
  zero_le_sub_self _ := bot_le
  sub_le_iff_le_add _ _ _ := sdiff_le_iff

end DRlInstance

end MultilayerConcat

end DRlSection

/-! ### Subsection 5.1: Left-regular bands, deletion property, and order characterization -/

section DeletionProperty

/-- A *left-regular band* (additive notation) is a semigroup `(S, +)` in which every element
is idempotent (`x + x = x`) and satisfies the left deletion property (`x + y + x = x + y`). -/
class IsLeftRegularBand (S : Type*) [AddSemigroup S] : Prop where
  /-- Every element is idempotent under `+`. -/
  add_idem : ∀ x : S, x + x = x
  /-- Left deletion law: once `x` occurs earlier, trailing `x` can be removed. -/
  add_delete : ∀ x y : S, x + y + x = x + y

/-- Definitional characterization of `IsLeftRegularBand`. -/
theorem isLeftRegularBand_def (S : Type*) [AddSemigroup S] :
    IsLeftRegularBand S ↔ (∀ x : S, x + x = x) ∧ ∀ x y : S, x + y + x = x + y :=
  ⟨fun h ↦ ⟨h.add_idem, h.add_delete⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace MultilayerConcat

section Band

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

/-- On $\bigcirc G(k)$, the total meet operation `⊓` satisfies both left-regular band laws
(`x ⊓ x = x` and `(x ⊓ y) ⊓ x = x ⊓ y`). -/
theorem inf_isLeftRegularBand (x y : MultilayerConcat G) :
    x ⊓ x = x ∧ (x ⊓ y) ⊓ x = x ⊓ y :=
  ⟨inf_idem x, by rw [inf_right_comm, inf_idem]⟩

/-- Every join-based `DRlMonoid` addition on $\bigcirc G(k)$ gives a concrete
`IsLeftRegularBand` instance via `instDRlMonoid`. -/
@[instance_reducible]
def instDRlAddSemigroup (G : Fin k → ColoredLayer V C) :
    AddSemigroup (MultilayerConcat G) :=
  (instDRlMonoid G).toAddSemigroup

/-- Under `instDRlAddSemigroup`, $\bigcirc G(k)$ satisfies `IsLeftRegularBand`. -/
theorem isLeftRegularBand_sup (G : Fin k → ColoredLayer V C) :
    @IsLeftRegularBand (MultilayerConcat G) (instDRlAddSemigroup G) := by
  let _ : AddSemigroup (MultilayerConcat G) := instDRlAddSemigroup G
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact sup_idem x
  · change (x ⊔ y) ⊔ x = x ⊔ y
    rw [sup_right_comm, sup_idem]

/-- On comparable elements of $\bigcirc G(k)$, the partial minimum `padd` satisfies both
idempotence (`padd x x = some x`) and the deletion property `(padd x y) + x = x + y`. -/
theorem padd_deletion {x y : MultilayerConcat G} (h : y ≤ x ∨ x ≤ y) :
    (padd x y).bind (fun xy ↦ padd xy x) = padd x y := by
  rw [padd_eq_some_inf_of_comparable h, Option.bind_some, padd_of_le inf_le_left]

/-- Repaired partial-minimum order characterization on $\bigcirc G(k)$:
`x ≤ y ↔ padd x y = some x`. -/
theorem le_iff_padd_eq_left (x y : MultilayerConcat G) :
    x ≤ y ↔ padd x y = some x := by
  constructor
  · exact padd_of_le
  · intro h
    rcases (padd_eq_some_iff x y x).mp h with ⟨hyx, hxy⟩ | ⟨hxy, _⟩
    · rw [← hxy]
    · exact hxy

/-- Join order characterization on $\bigcirc G(k)$: `x ≤ y ↔ x ⊔ y = y`. -/
theorem le_iff_sup_eq_right (x y : MultilayerConcat G) :
    x ≤ y ↔ x ⊔ y = y :=
  sup_eq_right.symm

end Band

end MultilayerConcat

end DeletionProperty

/-! ### Concrete 3-layer 3-colored intended-domain witness -/

section Witness

/-- Concrete 3-layer 3-colored network on 4 nodes (`Fin 4`) and 3 colors (`Fin 3`), where layer
`i` uses only color `i`, so the three layers have nonempty, pairwise disjoint color sets. -/
def exThreeLayerNetwork : Fin 3 → ColoredLayer (Fin 4) (Fin 3)
  | 0 =>
    { verts := {0, 1}
      edges := {s(0, 1)}
      mult e := if e = s(0, 1) then 1 else 0
      col e := if e = s(0, 1) then {0} else ∅
      mem_edges_iff e := by simp only [Finset.mem_singleton]; split_ifs <;> simp_all
      ends_mem_verts e he v hv := by
        rw [Finset.mem_singleton] at he
        subst he
        revert v hv; decide
      col_eq_empty_of_not_mem e he := by
        rw [Finset.mem_singleton] at he
        simp [he] }
  | 1 =>
    { verts := {1, 2}
      edges := {s(1, 2)}
      mult e := if e = s(1, 2) then 2 else 0
      col e := if e = s(1, 2) then {1} else ∅
      mem_edges_iff e := by simp only [Finset.mem_singleton]; split_ifs <;> simp_all
      ends_mem_verts e he v hv := by
        rw [Finset.mem_singleton] at he
        subst he
        revert v hv; decide
      col_eq_empty_of_not_mem e he := by
        rw [Finset.mem_singleton] at he
        simp [he] }
  | 2 =>
    { verts := {2, 3}
      edges := {s(2, 3)}
      mult e := if e = s(2, 3) then 1 else 0
      col e := if e = s(2, 3) then {2} else ∅
      mem_edges_iff e := by simp only [Finset.mem_singleton]; split_ifs <;> simp_all
      ends_mem_verts e he v hv := by
        rw [Finset.mem_singleton] at he
        subst he
        revert v hv; decide
      col_eq_empty_of_not_mem e he := by
        rw [Finset.mem_singleton] at he
        simp [he] }

/-- End-to-end verification on the concrete 3-layer 3-colored network `exThreeLayerNetwork`:
`eval` is injective on $\bigcirc G(3)$, `mergeAt 0` increases the level of `G ⊗ H ⊗ K` from `0`
to `1`, the semi-orthocomplement `xᶜ` is a complement in `{botConcat}`, `padd` computes the
comparable minimum, and the `DRlMonoid` and `IsLeftRegularBand` structures hold on `x`, `y`. -/
theorem ex_three_layer_pipeline :
    Function.Injective (MultilayerConcat.eval : MultilayerConcat exThreeLayerNetwork →
      List (ColoredLayer (Fin 4) (Fin 3))) ∧
      (let x : MultilayerConcat exThreeLayerNetwork :=
        ⟨fun i ↦ match i with | 0 => .tensor | 1 => .odot⟩
      let y : MultilayerConcat exThreeLayerNetwork := MultilayerConcat.mergeAt 0 x
      y = ⊤ ∧ x.level = 1 ∧ y.level = 2 ∧
        MultilayerConcat.padd x y = some x ∧
        (x ⊔ xᶜ = ⊤ ∧ x ⊓ xᶜ = ⊥) ∧
        @IsLeftRegularBand (MultilayerConcat exThreeLayerNetwork)
          (MultilayerConcat.instDRlAddSemigroup exThreeLayerNetwork) ∧
        ((⊥ : MultilayerConcat exThreeLayerNetwork) ≤ x \ x ∧
          (y \ x ≤ x \ y ↔ y ≤ x ⊔ (x \ y)))) := by
  refine ⟨?_, ?_⟩
  · apply MultilayerConcat.eval_injective_of_disjoint_colors
    · intro i
      fin_cases i <;> decide
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | decide
  · refine ⟨?_, ?_, ?_, ?_, ⟨sup_compl_eq_top, inf_compl_eq_bot⟩,
        MultilayerConcat.isLeftRegularBand_sup exThreeLayerNetwork, ?_⟩
    · ext i; fin_cases i <;> rfl
    · decide
    · decide
    · apply MultilayerConcat.padd_of_le
      intro i
      fin_cases i <;> decide
    · refine ⟨bot_le, ?_⟩
      exact MultilayerConcat.sdiff_least_upper _ _ _

end Witness

end Papers.arxiv_2308_16630
