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

public import Papers.arxiv_2310_19370.GenCayleyGraph

/-!
# Coboundary Subgroups and Right-Translation Stabilizers of Generalized Cayley Graphs

This module formalizes two algebraic foundations for generalized Cayley graphs on commutative
groups:

1. Multiplicativity of the twisted coboundary map `omegaElem α` on commutative groups and the
   resulting subgroup structure `genCayleyOmegaSubgroup α` on `genCayleyOmega α`.
2. The right-translation stabilizer `genCayleyRightStab α S` ($G_\alpha(S)$), its subgroup
   structure `genCayleyRightStabSubgroup α S`, the induced graph automorphisms
   `genCayleyMulRightIso`, and the identity $R(G) \cap \mathrm{Aut}(\Gamma) = R(G_\alpha(S))$.

## Main declarations

* `Papers.«arxiv-2310.19370».omegaElem_mul`,
  `Papers.«arxiv-2310.19370».omegaElem_inv_eq_inv`,
  `Papers.«arxiv-2310.19370».genCayleyOmegaSubgroup`,
  `Papers.«arxiv-2310.19370».mul_mem_genCayleyOmega`,
  `Papers.«arxiv-2310.19370».mem_genCayleyOmega_of_mul_left`,
  `Papers.«arxiv-2310.19370».zpow_mul_zpow_mem_genCayleyOmega`.
* `Papers.«arxiv-2310.19370».genCayleyRightStab`,
  `Papers.«arxiv-2310.19370».mem_genCayleyRightStab_iff_omegaElem_inv`,
  `Papers.«arxiv-2310.19370».omegaElem_inv_mul_image_eq_iff`,
  `Papers.«arxiv-2310.19370».mem_genCayleyRightStab_iff_omegaElem`,
  `Papers.«arxiv-2310.19370».inv_mem_genCayleyRightStab_iff`,
  `Papers.«arxiv-2310.19370».genCayleyRightStabSubgroup`.
* `Papers.«arxiv-2310.19370».mulRight_isGenCayleyAut_iff`,
  `Papers.«arxiv-2310.19370».genCayleyMulRightIso`,
  `Papers.«arxiv-2310.19370».mulRight_image_inter_genCayleyGraph_aut_eq`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 2:

* Section 2, Lemma 2.2 (`\label{lem1.2}`): `omegaElem_mul`, `omegaElem_inv_eq_inv`,
  `genCayleyOmegaSubgroup`, `coe_genCayleyOmegaSubgroup`, `mem_genCayleyOmegaSubgroup`,
  `mul_mem_genCayleyOmega`, `mem_genCayleyOmega_of_mul_left`,
  `zpow_mul_zpow_mem_genCayleyOmega`.
* Section 2, $G_\alpha(S)$ and Proposition ($R(G) \cap \mathrm{Aut}(\Gamma) = R(G_\alpha(S))$):
  `genCayleyRightStab`, `genCayleyRightStab_def`, `mem_genCayleyRightStab`,
  `mem_genCayleyRightStab_iff_omegaElem_inv`, `omegaElem_inv_mul_image_eq_iff`,
  `mem_genCayleyRightStab_iff_omegaElem`, `inv_mem_genCayleyRightStab_iff`,
  `genCayleyRightStabSubgroup`, `coe_genCayleyRightStabSubgroup`,
  `mem_genCayleyRightStabSubgroup`, `mulRight_isGenCayleyAut_iff`, `genCayleyMulRightIso`,
  `genCayleyMulRightIso_def`, `genCayleyMulRightIso_apply`, `genCayleyMulRightIso_symm_apply`,
  `mulRight_image_inter_genCayleyGraph_aut_eq`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph

/-! ### 1. Multiplicativity and Subgroup Structure of $\omega_\alpha(G)$ on Commutative Groups -/

section CommGroupOmega

variable {G : Type*} [CommGroup G]

/-- On a commutative group `G`, `omegaElem α` is multiplicative:
`omegaElem α (g * h) = omegaElem α g * omegaElem α h`. -/
theorem omegaElem_mul (α : MulAut G) (g h : G) :
    omegaElem α (g * h) = omegaElem α g * omegaElem α h := by
  simp only [omegaElem_def, mul_inv, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- On a commutative group `G`, `omegaElem α g⁻¹ = (omegaElem α g)⁻¹` for every `g : G`. -/
theorem omegaElem_inv_eq_inv (α : MulAut G) (g : G) :
    omegaElem α g⁻¹ = (omegaElem α g)⁻¹ := by
  simp only [omegaElem_def, inv_inv, mul_inv, map_inv]

/-- On a commutative group `G`, the twisted coboundary set `genCayleyOmega α` forms a subgroup of
`G` for every `α : MulAut G`. -/
def genCayleyOmegaSubgroup (α : MulAut G) : Subgroup G where
  carrier := genCayleyOmega α
  one_mem' := one_mem_genCayleyOmega α
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, omegaElem_mul α a b⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, omegaElem_inv_eq_inv α a⟩

/-- Definitional carrier equality for `genCayleyOmegaSubgroup`. -/
@[simp]
theorem coe_genCayleyOmegaSubgroup (α : MulAut G) :
    (genCayleyOmegaSubgroup α : Set G) = genCayleyOmega α := by rfl

@[simp, grind =]
theorem mem_genCayleyOmegaSubgroup {α : MulAut G} {x : G} :
    x ∈ genCayleyOmegaSubgroup α ↔ x ∈ genCayleyOmega α := Iff.rfl

/-- On a commutative group `G`, `genCayleyOmega α` is closed under multiplication. -/
theorem mul_mem_genCayleyOmega {α : MulAut G} {a b : G}
    (ha : a ∈ genCayleyOmega α) (hb : b ∈ genCayleyOmega α) :
    a * b ∈ genCayleyOmega α :=
  (genCayleyOmegaSubgroup α).mul_mem ha hb

/-- On a commutative group `G`, if `g₁ * g₂ ∈ genCayleyOmega α` and `g₁ ∈ genCayleyOmega α`, then
`g₂ ∈ genCayleyOmega α`. -/
theorem mem_genCayleyOmega_of_mul_left {α : MulAut G} {g₁ g₂ : G}
    (h12 : g₁ * g₂ ∈ genCayleyOmega α) (h1 : g₁ ∈ genCayleyOmega α) :
    g₂ ∈ genCayleyOmega α := by
  have hmem : g₁⁻¹ * (g₁ * g₂) ∈ genCayleyOmegaSubgroup α :=
    (genCayleyOmegaSubgroup α).mul_mem ((genCayleyOmegaSubgroup α).inv_mem h1) h12
  simpa using hmem

/-- On a commutative group `G`, if `h₁, h₂ ∈ genCayleyOmega α`, then `h₁ ^ n * h₂ ^ m` belongs to
`genCayleyOmega α` for all integers `n, m : ℤ`. -/
theorem zpow_mul_zpow_mem_genCayleyOmega {α : MulAut G} {h₁ h₂ : G}
    (hh₁ : h₁ ∈ genCayleyOmega α) (hh₂ : h₂ ∈ genCayleyOmega α) (n m : ℤ) :
    h₁ ^ n * h₂ ^ m ∈ genCayleyOmega α :=
  (genCayleyOmegaSubgroup α).mul_mem
    ((genCayleyOmegaSubgroup α).zpow_mem hh₁ n)
    ((genCayleyOmegaSubgroup α).zpow_mem hh₂ m)

end CommGroupOmega

/-! ### 2. Right-Translation Stabilizer $G_\alpha(S)$ and Graph Automorphisms -/

section RightStab

variable {G : Type*} [CommGroup G]

private lemma inv_mul_image_eq_iff {u : G} {S : Set G} :
    (u⁻¹ * ·) '' S = S ↔ (u * ·) '' S = S := by
  constructor <;> intro h
  · calc (u * ·) '' S
        = (u * ·) '' ((u⁻¹ * ·) '' S) := by rw [h]
      _ = S := by ext x; simp
  · calc (u⁻¹ * ·) '' S
        = (u⁻¹ * ·) '' ((u * ·) '' S) := by rw [h]
      _ = S := by ext x; simp

private lemma mul_mem_iff_of_mul_image_eq {u : G} {S : Set G} (h : (u * ·) '' S = S) (x : G) :
    u * x ∈ S ↔ x ∈ S := by
  constructor
  · intro hux
    have hinv : (u⁻¹ * ·) '' S = S := inv_mul_image_eq_iff.mpr h
    have hmem : u⁻¹ * (u * x) ∈ (u⁻¹ * ·) '' S := ⟨u * x, hux, rfl⟩
    rw [hinv, inv_mul_cancel_left] at hmem
    exact hmem
  · intro hx
    exact h ▸ ⟨x, hx, rfl⟩

/-- The right-translation stabilizer `G_α(S) = {g ∈ G | α(g) S g⁻¹ = S}` of a subset `S` of a
commutative group `G` with respect to `α : MulAut G`. -/
def genCayleyRightStab (α : MulAut G) (S : Set G) : Set G :=
  {g : G | (fun s ↦ α g * s * g⁻¹) '' S = S}

/-- Definitional equality for `genCayleyRightStab`. -/
theorem genCayleyRightStab_def (α : MulAut G) (S : Set G) :
    genCayleyRightStab α S = {g : G | (fun s ↦ α g * s * g⁻¹) '' S = S} := by rfl

@[simp, grind =]
theorem mem_genCayleyRightStab {α : MulAut G} {S : Set G} {g : G} :
    g ∈ genCayleyRightStab α S ↔ (fun s ↦ α g * s * g⁻¹) '' S = S := Iff.rfl

/-- Characterization of `genCayleyRightStab α S` via left translation by `omegaElem α g⁻¹`:
`g ∈ G_α(S)` if and only if `ω_α(g⁻¹) · S = S`. -/
theorem mem_genCayleyRightStab_iff_omegaElem_inv {α : MulAut G} {S : Set G} {g : G} :
    g ∈ genCayleyRightStab α S ↔ (omegaElem α g⁻¹ * ·) '' S = S := by
  have hfun : (fun s ↦ α g * s * g⁻¹) = (omegaElem α g⁻¹ * ·) := by
    ext s
    simp [omegaElem_def, mul_right_comm]
  rw [mem_genCayleyRightStab, hfun]

/-- Equivalence of `ω_α(g⁻¹) · S = S` and `ω_α(g) · S = S` on a commutative group `G`. -/
theorem omegaElem_inv_mul_image_eq_iff (α : MulAut G) (S : Set G) (g : G) :
    (omegaElem α g⁻¹ * ·) '' S = S ↔ (omegaElem α g * ·) '' S = S := by
  rw [omegaElem_inv_eq_inv α g, inv_mul_image_eq_iff]

/-- Characterization of `genCayleyRightStab α S` via left translation by `omegaElem α g`:
`g ∈ G_α(S)` if and only if `ω_α(g) · S = S`. -/
theorem mem_genCayleyRightStab_iff_omegaElem {α : MulAut G} {S : Set G} {g : G} :
    g ∈ genCayleyRightStab α S ↔ (omegaElem α g * ·) '' S = S :=
  mem_genCayleyRightStab_iff_omegaElem_inv.trans (omegaElem_inv_mul_image_eq_iff α S g)

/-- Inversion symmetry of `genCayleyRightStab α S`: `g⁻¹ ∈ G_α(S) ↔ g ∈ G_α(S)`. -/
theorem inv_mem_genCayleyRightStab_iff {α : MulAut G} {S : Set G} {g : G} :
    g⁻¹ ∈ genCayleyRightStab α S ↔ g ∈ genCayleyRightStab α S := by
  rw [mem_genCayleyRightStab_iff_omegaElem_inv, inv_inv, ← mem_genCayleyRightStab_iff_omegaElem]

/-- Subgroup bundle for `genCayleyRightStab α S` on a commutative group `G`. -/
def genCayleyRightStabSubgroup (α : MulAut G) (S : Set G) : Subgroup G where
  carrier := genCayleyRightStab α S
  one_mem' := by
    rw [mem_genCayleyRightStab_iff_omegaElem]
    simp
  mul_mem' := by
    intro a b ha hb
    rw [mem_genCayleyRightStab_iff_omegaElem] at ha hb ⊢
    rw [omegaElem_mul]
    have himg :
        (omegaElem α a * omegaElem α b * ·) '' S =
          (omegaElem α a * ·) '' ((omegaElem α b * ·) '' S) := by
      ext x
      exact ⟨fun ⟨z, hz, hEq⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, (mul_assoc _ _ z).symm.trans hEq⟩,
        fun ⟨_, ⟨z, hz, rfl⟩, hEq⟩ ↦ ⟨z, hz, (mul_assoc _ _ z).trans hEq⟩⟩
    rw [himg, hb, ha]
  inv_mem' := fun ha ↦ inv_mem_genCayleyRightStab_iff.mpr ha

/-- Definitional carrier equality for `genCayleyRightStabSubgroup`. -/
@[simp]
theorem coe_genCayleyRightStabSubgroup (α : MulAut G) (S : Set G) :
    (genCayleyRightStabSubgroup α S : Set G) = genCayleyRightStab α S := by rfl

@[simp, grind =]
theorem mem_genCayleyRightStabSubgroup {α : MulAut G} {S : Set G} {g : G} :
    g ∈ genCayleyRightStabSubgroup α S ↔ g ∈ genCayleyRightStab α S := Iff.rfl

/-- Right translation `x ↦ x * g` preserves adjacency in `genCayleyGraph α S` (for a generalized
Cayley subset `S` of a commutative group `G`) if and only if `g ∈ genCayleyRightStab α S`. -/
theorem mulRight_isGenCayleyAut_iff {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S)
    {g : G} :
    (∀ x y : G, (genCayleyGraph α S).Adj (x * g) (y * g) ↔ (genCayleyGraph α S).Adj x y) ↔
      g ∈ genCayleyRightStab α S := by
  constructor
  · intro haut
    rw [mem_genCayleyRightStab]
    ext s
    simp only [Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hadj1 : (genCayleyGraph α S).Adj (g⁻¹ * g) (t * g⁻¹ * g) := by
        rw [inv_mul_cancel, inv_mul_cancel_right, hS.genCayleyGraph_adj]
        simpa using ht
      have hadj2 : (genCayleyGraph α S).Adj g⁻¹ (t * g⁻¹) := (haut g⁻¹ (t * g⁻¹)).mp hadj1
      rw [hS.genCayleyGraph_adj] at hadj2
      simpa [mul_assoc] using hadj2
    · intro hs
      have hadj1 : (genCayleyGraph α S).Adj 1 s := by
        rw [hS.genCayleyGraph_adj]
        simpa using hs
      have hadj2 : (genCayleyGraph α S).Adj (1 * g) (s * g) := (haut 1 s).mpr hadj1
      rw [one_mul, hS.genCayleyGraph_adj] at hadj2
      refine ⟨α g⁻¹ * (s * g), hadj2, ?_⟩
      calc α g * (α g⁻¹ * (s * g)) * g⁻¹
          = (α g * (α g)⁻¹) * s * (g * g⁻¹) := by
              rw [map_inv]
              group
        _ = s := by simp
  · intro hg x y
    rw [hS.genCayleyGraph_adj, hS.genCayleyGraph_adj]
    have hEq : α (x * g)⁻¹ * (y * g) = omegaElem α g * (α x⁻¹ * y) := by
      simp only [omegaElem_def, mul_inv, map_mul]
      rw [mul_comm (α x⁻¹) (α g⁻¹), mul_mul_mul_comm (α g⁻¹) (α x⁻¹) y g,
        mul_mul_mul_comm, mul_comm y g, mul_mul_mul_comm]
    rw [hEq]
    exact mul_mem_iff_of_mul_image_eq (mem_genCayleyRightStab_iff_omegaElem.mp hg) (α x⁻¹ * y)

/-- Graph automorphism of `genCayleyGraph α S` induced by right multiplication `x ↦ x * g` for
any `g ∈ genCayleyRightStab α S`. -/
def genCayleyMulRightIso {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) {g : G}
    (hg : g ∈ genCayleyRightStab α S) : genCayleyGraph α S ≃g genCayleyGraph α S where
  toEquiv := Equiv.mulRight g
  map_rel_iff' := fun {x y} ↦ (mulRight_isGenCayleyAut_iff hS).mpr hg x y

/-- Definitional formula for the forward map of `genCayleyMulRightIso`. -/
theorem genCayleyMulRightIso_def {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) {g : G}
    (hg : g ∈ genCayleyRightStab α S) :
    (genCayleyMulRightIso hS hg : G → G) = (· * g) := by rfl

@[simp, grind =]
theorem genCayleyMulRightIso_apply {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) {g : G}
    (hg : g ∈ genCayleyRightStab α S) (x : G) :
    genCayleyMulRightIso hS hg x = x * g := by rfl

@[simp, grind =]
theorem genCayleyMulRightIso_symm_apply {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S)
    {g : G} (hg : g ∈ genCayleyRightStab α S) (x : G) :
    (genCayleyMulRightIso hS hg).symm x = x * g⁻¹ := by rfl

/-- In `Equiv.Perm G`, the intersection `R(G) ∩ Aut(Γ)` of the right regular representation with
the automorphism group of `Γ = genCayleyGraph α S` equals `R(G_α(S))`. -/
theorem mulRight_image_inter_genCayleyGraph_aut_eq {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) :
    (Equiv.mulRight '' (Set.univ : Set G)) ∩
        ((fun e : genCayleyGraph α S ≃g genCayleyGraph α S ↦ (e.toEquiv : Equiv.Perm G)) ''
          Set.univ) =
      Equiv.mulRight '' genCayleyRightStab α S := by
  ext σ
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨⟨g, rfl⟩, ⟨e, he⟩⟩
    refine ⟨g, (mulRight_isGenCayleyAut_iff hS).mp fun x y ↦ ?_, rfl⟩
    have hx : e x = x * g := DFunLike.congr_fun he x
    have hy : e y = y * g := DFunLike.congr_fun he y
    rw [← hx, ← hy]
    exact e.map_rel_iff
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, rfl⟩, ⟨genCayleyMulRightIso hS hg, rfl⟩⟩

end RightStab

end Papers.arxiv_2310_19370
