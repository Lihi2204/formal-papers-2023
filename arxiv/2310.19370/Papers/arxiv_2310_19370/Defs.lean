module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TensorPower

/-!
# Involutory Automorphisms, Square-Free Sets, and Coboundary Partitions

This module formalizes the group-automorphism foundations for generalized Cayley graphs and
Cayley sum graphs:

1. Involutory automorphisms `IsInvolutory α` (`α * α = 1 ∧ α ≠ 1`), product automorphisms
   `prodCongr α₁ α₂`, and the commutative-group inversion automorphism `invAut G`.
2. Square-free subsets `IsSquareFreeSet S` in monoids and groups.
3. The coboundary partition $\omega_\alpha(G) \sqcup \Omega_\alpha(G) \sqcup \mho_\alpha(G) = G$
   associated to an involutory automorphism $\alpha \in \mathrm{Aut}(G)$.

## Main declarations

* `Papers.«arxiv-2310.19370».IsInvolutory`,
  `Papers.«arxiv-2310.19370».isInvolutory_iff_orderOf_eq_two`,
  `Papers.«arxiv-2310.19370».IsInvolutory.three_le_natCard`,
  `Papers.«arxiv-2310.19370».IsInvolutory.prodCongr_left`,
  `Papers.«arxiv-2310.19370».IsInvolutory.prodCongr_right`.
* `Papers.«arxiv-2310.19370».invAut`,
  `Papers.«arxiv-2310.19370».isInvolutory_invAut_iff`.
* `Papers.«arxiv-2310.19370».isSquare_iff_exists_sq`,
  `Papers.«arxiv-2310.19370».IsSquareFreeSet`.
* `Papers.«arxiv-2310.19370».omegaElem`,
  `Papers.«arxiv-2310.19370».genCayleyOmega`,
  `Papers.«arxiv-2310.19370».genCayleyBigOmega`,
  `Papers.«arxiv-2310.19370».genCayleyMho`,
  `Papers.«arxiv-2310.19370».genCayleyOmega_union_bigOmega_union_mho`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 1:

* Section 1 (square-free subsets and inverse automorphism $\iota$): `isSquare_iff_exists_sq`,
  `IsSquareFreeSet`, `IsInvolutory`, `invAut`, `isInvolutory_invAut_iff`.
* Section 1, Definition 1.1 (`\label{def1.1}`) partition remarks: `omegaElem`, `genCayleyOmega`,
  `genCayleyBigOmega`, `genCayleyMho`, `disjoint_genCayleyOmega_genCayleyBigOmega`,
  `disjoint_genCayleyOmega_genCayleyMho`, `disjoint_genCayleyBigOmega_genCayleyMho`,
  `genCayleyOmega_union_bigOmega_union_mho`.
-/

public section

namespace Papers.arxiv_2310_19370

/-! ### 1. Involutory Automorphisms and Inverse Automorphisms -/

section InvolutoryAut

variable {G : Type*} [Group G]

/-- A group automorphism `α : MulAut G` is involutory if `α * α = 1` and `α ≠ 1`, i.e., `α` has
multiplicative order `2` in `MulAut G`. -/
@[expose] def IsInvolutory (α : MulAut G) : Prop :=
  α * α = 1 ∧ α ≠ 1

/-- Definitional equality for `IsInvolutory`. -/
theorem isInvolutory_def (α : MulAut G) : IsInvolutory α = (α * α = 1 ∧ α ≠ 1) := rfl

@[simp, grind =]
theorem isInvolutory_iff {α : MulAut G} : IsInvolutory α ↔ α * α = 1 ∧ α ≠ 1 := Iff.rfl

/-- An involutory automorphism squares to `1` in `MulAut G`. -/
theorem IsInvolutory.mul_self {α : MulAut G} (h : IsInvolutory α) : α * α = 1 := h.1

/-- An involutory automorphism is nontrivial. -/
theorem IsInvolutory.ne_one {α : MulAut G} (h : IsInvolutory α) : α ≠ 1 := h.2

/-- Applying an involutory automorphism twice recovers every group element. -/
theorem IsInvolutory.apply_apply {α : MulAut G} (h : IsInvolutory α) (g : G) : α (α g) = g := by
  simpa using DFunLike.congr_fun h.mul_self g

/-- An involutory automorphism equals its own inverse in `MulAut G`. -/
theorem IsInvolutory.inv_eq {α : MulAut G} (h : IsInvolutory α) : α⁻¹ = α :=
  inv_eq_of_mul_eq_one_right h.mul_self

/-- An automorphism `α : MulAut G` is involutory if and only if `orderOf α = 2`. -/
theorem isInvolutory_iff_orderOf_eq_two {α : MulAut G} : IsInvolutory α ↔ orderOf α = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isInvolutory_iff, orderOf_eq_prime_iff, sq]

/-- Conjugating an involutory automorphism `α` by any `β : MulAut G` yields an involutory
automorphism `β * α * β⁻¹`. -/
theorem IsInvolutory.conj {α : MulAut G} (h : IsInvolutory α) (β : MulAut G) :
    IsInvolutory (β * α * β⁻¹) := by
  refine isInvolutory_iff.mpr ⟨?_, ?_⟩
  · calc (β * α * β⁻¹) * (β * α * β⁻¹)
        = β * (α * (β⁻¹ * β) * α) * β⁻¹ := by group
      _ = β * (α * α) * β⁻¹ := by simp
      _ = 1 := by simp [h.mul_self]
  · intro hconj
    apply h.ne_one
    calc α = β⁻¹ * (β * α * β⁻¹) * β := by group
      _ = β⁻¹ * 1 * β := by rw [hconj]
      _ = 1 := by group

/-- Every finite group admitting an involutory automorphism has cardinality at least `3`, since
any nontrivial `α : MulAut G` moves some `g` and yields three distinct elements `1`, `g`, `α g`. -/
theorem IsInvolutory.three_le_natCard [Finite G] {α : MulAut G} (h : IsInvolutory α) :
    3 ≤ Nat.card G := by
  obtain ⟨g, hg⟩ : ∃ g : G, α g ≠ g := by
    simpa [DFunLike.ext_iff] using h.ne_one
  have hg1 : g ≠ 1 := fun h1 ↦ hg (by simp [h1])
  have hαg1 : α g ≠ 1 := fun h1 ↦ hg1 (α.injective (by simp [h1]))
  have hcard : ({1, g, α g} : Set G).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hg.symm]
    · simp [hg1.symm, hαg1.symm]
  calc 3 = ({1, g, α g} : Set G).ncard := hcard.symm
    _ ≤ (Set.univ : Set G).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card G := Set.ncard_univ G

end InvolutoryAut

section ProdAut

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Direct product of two group automorphisms `α₁ : MulAut G₁` and `α₂ : MulAut G₂` as an
automorphism of `G₁ × G₂`. -/
abbrev prodCongr (α₁ : MulAut G₁) (α₂ : MulAut G₂) : MulAut (G₁ × G₂) :=
  MulEquiv.prodCongr α₁ α₂

/-- If `α₁ * α₁ = 1` and `α₂ * α₂ = 1`, then `(prodCongr α₁ α₂) * (prodCongr α₁ α₂) = 1`. -/
theorem prodCongr_mul_self_eq_one {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (h₁ : α₁ * α₁ = 1) (h₂ : α₂ * α₂ = 1) :
    prodCongr α₁ α₂ * prodCongr α₁ α₂ = 1 := by
  ext ⟨g₁, g₂⟩
  · exact DFunLike.congr_fun h₁ g₁
  · exact DFunLike.congr_fun h₂ g₂

/-- If `α₁` is involutory and `α₂ * α₂ = 1`, then `prodCongr α₁ α₂` on `G₁ × G₂` is
involutory. -/
theorem IsInvolutory.prodCongr_left {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (h₁ : IsInvolutory α₁) (h₂ : α₂ * α₂ = 1) : IsInvolutory (prodCongr α₁ α₂) := by
  refine isInvolutory_iff.mpr ⟨prodCongr_mul_self_eq_one h₁.mul_self h₂, ?_⟩
  intro hprod
  apply h₁.ne_one
  ext g₁
  exact congrArg Prod.fst (DFunLike.congr_fun hprod (g₁, 1))

/-- If `α₁ * α₁ = 1` and `α₂` is involutory, then `prodCongr α₁ α₂` on `G₁ × G₂` is
involutory. -/
theorem IsInvolutory.prodCongr_right {α₁ : MulAut G₁} {α₂ : MulAut G₂}
    (h₁ : α₁ * α₁ = 1) (h₂ : IsInvolutory α₂) : IsInvolutory (prodCongr α₁ α₂) := by
  refine isInvolutory_iff.mpr ⟨prodCongr_mul_self_eq_one h₁ h₂.mul_self, ?_⟩
  intro hprod
  apply h₂.ne_one
  ext g₂
  exact congrArg Prod.snd (DFunLike.congr_fun hprod (1, g₂))

end ProdAut

section InvAut

/-- The inversion automorphism `g ↦ g⁻¹` on a commutative group `G`. -/
@[expose] def invAut (G : Type*) [CommGroup G] : MulAut G :=
  MulEquiv.inv G

/-- Definitional equality for `invAut`. -/
theorem invAut_def (G : Type*) [CommGroup G] : invAut G = MulEquiv.inv G := rfl

@[simp, grind =]
theorem invAut_apply {G : Type*} [CommGroup G] (g : G) : invAut G g = g⁻¹ := rfl

/-- The inversion automorphism on a commutative group squares to `1`. -/
@[simp]
theorem invAut_mul_self (G : Type*) [CommGroup G] : invAut G * invAut G = 1 := by
  ext g
  simp

/-- The inversion automorphism on a commutative group is self-inverse in `MulAut G`. -/
@[simp]
theorem invAut_inv (G : Type*) [CommGroup G] : (invAut G)⁻¹ = invAut G := by
  rw [MulAut.inv_def, invAut_def, MulEquiv.inv_symm]

/-- On a commutative group `G`, the inversion automorphism `invAut G` is involutory if and only if
`G` contains an element `g` with `g ^ 2 ≠ 1` (equivalently, `G` is not an elementary abelian
`2`-group). -/
theorem isInvolutory_invAut_iff {G : Type*} [CommGroup G] :
    IsInvolutory (invAut G) ↔ ∃ g : G, g ^ 2 ≠ 1 := by
  rw [isInvolutory_iff]
  simp only [invAut_mul_self, true_and, ne_eq, DFunLike.ext_iff, invAut_apply,
    MulAut.one_apply, not_forall]
  refine exists_congr fun g ↦ not_congr ?_
  rw [sq, inv_eq_iff_mul_eq_one]

end InvAut

/-! ### 2. Square-Free Subsets of Monoids and Groups -/

section SquareFree

variable {G : Type*} [Monoid G]

/-- An element `x` of a monoid `G` is a square (`IsSquare x`) if and only if `x = g ^ 2` for some
`g : G`. -/
theorem isSquare_iff_exists_sq {x : G} : IsSquare x ↔ ∃ g : G, x = g ^ 2 :=
  _root_.isSquare_iff_exists_sq x

/-- A subset `S` of a monoid `G` is square-free if no element of `S` is a square in `G`. -/
@[expose] def IsSquareFreeSet (S : Set G) : Prop :=
  ∀ x ∈ S, ¬ IsSquare x

/-- Definitional equality for `IsSquareFreeSet`. -/
theorem isSquareFreeSet_def (S : Set G) : IsSquareFreeSet S = (∀ x ∈ S, ¬ IsSquare x) := rfl

@[simp, grind =]
theorem isSquareFreeSet_iff {S : Set G} : IsSquareFreeSet S ↔ ∀ x ∈ S, ¬ IsSquare x := Iff.rfl

/-- Any subset of a square-free subset is square-free. -/
theorem IsSquareFreeSet.mono {S T : Set G} (hT : IsSquareFreeSet T) (hST : S ⊆ T) :
    IsSquareFreeSet S :=
  fun x hx ↦ hT x (hST hx)

/-- The empty subset is square-free in any monoid. -/
theorem isSquareFreeSet_empty : IsSquareFreeSet (∅ : Set G) := by
  simp

end SquareFree

/-! ### 3. The Partition $\omega_\alpha(G) \sqcup \Omega_\alpha(G) \sqcup \mho_\alpha(G) = G$ -/

section Partition

variable {G : Type*} [Group G]

/-- The twisted coboundary element `ω_α(g) = α(g⁻¹) * g` associated to `α : MulAut G` and
`g : G`. -/
@[expose] def omegaElem (α : MulAut G) (g : G) : G :=
  α g⁻¹ * g

/-- Definitional formula for `omegaElem`. -/
theorem omegaElem_def (α : MulAut G) (g : G) : omegaElem α g = α g⁻¹ * g := rfl

@[simp]
theorem omegaElem_one (α : MulAut G) : omegaElem α 1 = 1 := by
  simp [omegaElem_def]

/-- Whenever `α * α = 1`, `α` inverts every element of the form `omegaElem α g`. -/
theorem apply_omegaElem_eq_inv {α : MulAut G} (hα : α * α = 1) (g : G) :
    α (omegaElem α g) = (omegaElem α g)⁻¹ := by
  have hαg : α (α g⁻¹) = g⁻¹ := by simpa using DFunLike.congr_fun hα g⁻¹
  rw [omegaElem_def, map_mul, hαg, mul_inv_rev, map_inv, inv_inv]

/-- The subset `ω_α(G) = {α(g⁻¹) * g | g ∈ G}` of twisted coboundaries of `α : MulAut G`. -/
@[expose] def genCayleyOmega (α : MulAut G) : Set G :=
  Set.range (omegaElem α)

/-- Definitional equality for `genCayleyOmega`. -/
theorem genCayleyOmega_def (α : MulAut G) : genCayleyOmega α = Set.range (omegaElem α) := rfl

@[simp, grind =]
theorem mem_genCayleyOmega {α : MulAut G} {x : G} :
    x ∈ genCayleyOmega α ↔ ∃ g : G, α g⁻¹ * g = x := Iff.rfl

/-- The identity element `1` always lies in `genCayleyOmega α`. -/
theorem one_mem_genCayleyOmega (α : MulAut G) : (1 : G) ∈ genCayleyOmega α :=
  ⟨1, by simp⟩

/-- Every `omegaElem α g` lies in `genCayleyOmega α`. -/
theorem omegaElem_mem_genCayleyOmega (α : MulAut G) (g : G) :
    omegaElem α g ∈ genCayleyOmega α :=
  ⟨g, rfl⟩

/-- Whenever `α * α = 1`, every element `x ∈ genCayleyOmega α` satisfies `α x = x⁻¹`. -/
theorem apply_eq_inv_of_mem_genCayleyOmega {α : MulAut G} (hα : α * α = 1) {x : G}
    (hx : x ∈ genCayleyOmega α) : α x = x⁻¹ := by
  obtain ⟨g, rfl⟩ := hx
  exact apply_omegaElem_eq_inv hα g

/-- If `α s = s⁻¹`, then `s ^ 2 = α(s⁻¹) * s` belongs to `genCayleyOmega α`. -/
theorem sq_mem_genCayleyOmega_of_apply_eq_inv {α : MulAut G} {s : G} (hs : α s = s⁻¹) :
    s ^ 2 ∈ genCayleyOmega α := by
  refine ⟨s, ?_⟩
  rw [omegaElem_def, map_inv, hs, inv_inv, sq]

/-- If `α s = s⁻¹`, then every even integer power `s ^ (2 * k)` belongs to `genCayleyOmega α`. -/
theorem zpow_two_mul_mem_genCayleyOmega_of_apply_eq_inv {α : MulAut G} {s : G} (hs : α s = s⁻¹)
    (k : ℤ) : s ^ (2 * k) ∈ genCayleyOmega α := by
  refine ⟨s ^ k, ?_⟩
  rw [omegaElem_def, ← zpow_neg, map_zpow, hs, inv_zpow, zpow_neg, inv_inv, ← zpow_add, ← two_mul]

/-- The subset `Ω_α(G) = {g ∈ G | g ∉ ω_α(G) ∧ α(g) = g⁻¹}` of elements inverted by `α` outside
`ω_α(G)`. -/
@[expose] def genCayleyBigOmega (α : MulAut G) : Set G :=
  {g : G | g ∉ genCayleyOmega α ∧ α g = g⁻¹}

/-- Definitional equality for `genCayleyBigOmega`. -/
theorem genCayleyBigOmega_def (α : MulAut G) :
    genCayleyBigOmega α = {g : G | g ∉ genCayleyOmega α ∧ α g = g⁻¹} := rfl

@[simp, grind =]
theorem mem_genCayleyBigOmega {α : MulAut G} {g : G} :
    g ∈ genCayleyBigOmega α ↔ g ∉ genCayleyOmega α ∧ α g = g⁻¹ := Iff.rfl

/-- The subset `℧_α(G) = {g ∈ G | α(g) ≠ g⁻¹}` of elements not inverted by `α`. -/
@[expose] def genCayleyMho (α : MulAut G) : Set G :=
  {g : G | α g ≠ g⁻¹}

/-- Definitional equality for `genCayleyMho`. -/
theorem genCayleyMho_def (α : MulAut G) : genCayleyMho α = {g : G | α g ≠ g⁻¹} := rfl

@[simp, grind =]
theorem mem_genCayleyMho {α : MulAut G} {g : G} :
    g ∈ genCayleyMho α ↔ α g ≠ g⁻¹ := Iff.rfl

/-- `genCayleyOmega α` and `genCayleyBigOmega α` are disjoint for every `α : MulAut G`. -/
theorem disjoint_genCayleyOmega_genCayleyBigOmega (α : MulAut G) :
    Disjoint (genCayleyOmega α) (genCayleyBigOmega α) :=
  Set.disjoint_left.mpr fun _ hx hBig ↦ hBig.1 hx

/-- Whenever `α * α = 1`, `genCayleyOmega α` and `genCayleyMho α` are disjoint. -/
theorem disjoint_genCayleyOmega_genCayleyMho {α : MulAut G} (hα : α * α = 1) :
    Disjoint (genCayleyOmega α) (genCayleyMho α) :=
  Set.disjoint_left.mpr fun _ hx hMho ↦ hMho (apply_eq_inv_of_mem_genCayleyOmega hα hx)

/-- `genCayleyBigOmega α` and `genCayleyMho α` are disjoint for every `α : MulAut G`. -/
theorem disjoint_genCayleyBigOmega_genCayleyMho (α : MulAut G) :
    Disjoint (genCayleyBigOmega α) (genCayleyMho α) :=
  Set.disjoint_left.mpr fun _ hBig hMho ↦ hMho hBig.2

/-- For every `α : MulAut G`, `genCayleyOmega α`, `genCayleyBigOmega α`, and `genCayleyMho α`
cover `G`. Together with pairwise disjointness when `α * α = 1`, they partition `G`. -/
theorem genCayleyOmega_union_bigOmega_union_mho (α : MulAut G) :
    genCayleyOmega α ∪ genCayleyBigOmega α ∪ genCayleyMho α = Set.univ := by
  ext g
  simp only [Set.mem_union, mem_genCayleyBigOmega, mem_genCayleyMho, Set.mem_univ, iff_true]
  by_cases hinv : α g = g⁻¹
  · by_cases hom : g ∈ genCayleyOmega α
    · exact Or.inl (Or.inl hom)
    · exact Or.inl (Or.inr ⟨hom, hinv⟩)
  · exact Or.inr hinv

end Partition

end Papers.arxiv_2310_19370
