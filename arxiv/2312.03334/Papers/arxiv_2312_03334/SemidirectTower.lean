module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hartnick, Merlin Incerti-Medici,
   "Automorphisms of self-similar trees", arXiv:2312.03334, https://arxiv.org/abs/2312.03334.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Profinite.InverseLimit
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Iterated Left-Coset Semidirect Products and Inverse Group Towers

Left-coset semidirect products `LeftSemidirect G N φ` representing decompositions $g \cdot n$
($g \in G$, $n \in N$), split group extension isomorphisms `SplitExtensionMulEquiv`, right-nested
iterated semidirect products `IteratedSemidirect G act compat m k` representing
$G_m \ltimes (G_{m+1} \ltimes \dots \ltimes G_{m+k})$, and their sequential inverse limits
`towerSeq G act compat m` via `ProfiniteGrp.InverseGroupSeq`.

## Main declarations

* `Papers.arxiv_2312_03334.LeftSemidirect`, `Papers.arxiv_2312_03334.LeftSemidirect.projFst`,
  `Papers.arxiv_2312_03334.LeftSemidirect.inl`, `Papers.arxiv_2312_03334.LeftSemidirect.inr`,
  `Papers.arxiv_2312_03334.LeftSemidirect.ker_projFst_eq_range_inr`,
  `Papers.arxiv_2312_03334.LeftSemidirect.lift`, `Papers.arxiv_2312_03334.LeftSemidirect.map`,
  `Papers.arxiv_2312_03334.LeftSemidirect.toSemidirectProduct`: left-coset semidirect product,
  universal property, functoriality, and isomorphism with `N ⋊[φ] G`.
* `Papers.arxiv_2312_03334.splitConjAction`,
  `Papers.arxiv_2312_03334.SplitExtensionMulEquiv`: canonical left-coset semidirect product
  decomposition of a split short exact sequence of groups.
* `Papers.arxiv_2312_03334.ActionCompat`, `Papers.arxiv_2312_03334.IteratedSemidirect`,
  `Papers.arxiv_2312_03334.windowAct`, `Papers.arxiv_2312_03334.bond`,
  `Papers.arxiv_2312_03334.surjective_bond`, `Papers.arxiv_2312_03334.towerSeq`,
  `Papers.arxiv_2312_03334.compactSpace_and_t2_towerSeq_limit_discrete`: right-nested iterated
  semidirect products and their profinite inverse limit towers.
* `Papers.arxiv_2312_03334.witness_leftSemidirect_permTwo`,
  `Papers.arxiv_2312_03334.witness_iteratedSemidirect_permTwo`,
  `Papers.arxiv_2312_03334.witness_towerSeq_permTwo_profinite`: concrete nontrivial witnesses.

## Source correspondence

* `Automorphisms_of_self-similar_trees.tex`:
  `\label{thmintro:automorphisms.as.selfsimilar.system}` (iterated semidirect product tower
  $\mathrm{Sym}^{\mathcal{A}}_{\le n}$ and inverse limit $\mathrm{Sym}(\mathcal{A})$),
  `\label{Semidirect1}` (split exact sequence decomposition of rigid level stabilizers), and
  `\label{Structure}` (inverse-limit presentation of the automorphism group).

## Formalization Notes

None.
-/

universe u v w

@[expose] public section

namespace Papers.arxiv_2312_03334

/-! ### 1. Left-Coset Semidirect Product -/

/-- Left-coset semidirect product $G \ltimes_{\varphi} N$, representing elements $g \cdot n$ with
$g \in G$ on the left and $n \in N$ on the right, and group multiplication
$\langle g_1, n_1 \rangle \cdot \langle g_2, n_2 \rangle =
\langle g_1 g_2, \varphi(g_2^{-1})(n_1) n_2 \rangle$. -/
@[ext]
structure LeftSemidirect (G : Type u) (N : Type v) [Group G] [Group N]
    (φ : G →* MulAut N) : Type (max u v) where
  /-- The left factor in `G`. -/
  fst : G
  /-- The right factor in `N`. -/
  snd : N

attribute [pp_using_anonymous_constructor] LeftSemidirect

namespace LeftSemidirect

section Algebra

variable {G : Type u} {N : Type v} [Group G] [Group N] {φ : G →* MulAut N}

instance instDecidableEq [DecidableEq G] [DecidableEq N] : DecidableEq (LeftSemidirect G N φ) :=
  fun a b ↦ decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd) LeftSemidirect.ext_iff.symm

instance instMul : Mul (LeftSemidirect G N φ) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, φ y.fst⁻¹ x.snd * y.snd⟩⟩

/-- Definitional unfolding of multiplication on `LeftSemidirect`. -/
lemma mul_def (x y : LeftSemidirect G N φ) :
    x * y = ⟨x.fst * y.fst, φ y.fst⁻¹ x.snd * y.snd⟩ := rfl
@[simp] lemma mul_fst (x y : LeftSemidirect G N φ) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma mul_snd (x y : LeftSemidirect G N φ) : (x * y).snd = φ y.fst⁻¹ x.snd * y.snd := rfl

instance instOne : One (LeftSemidirect G N φ) := ⟨⟨1, 1⟩⟩

/-- Definitional unfolding of the identity element of `LeftSemidirect`. -/
lemma one_def : (1 : LeftSemidirect G N φ) = ⟨1, 1⟩ := rfl
@[simp] lemma one_fst : (1 : LeftSemidirect G N φ).fst = 1 := rfl
@[simp] lemma one_snd : (1 : LeftSemidirect G N φ).snd = 1 := rfl

instance instInv : Inv (LeftSemidirect G N φ) := ⟨fun x ↦ ⟨x.fst⁻¹, φ x.fst x.snd⁻¹⟩⟩

/-- Definitional unfolding of inversion on `LeftSemidirect`. -/
lemma inv_def (x : LeftSemidirect G N φ) : x⁻¹ = ⟨x.fst⁻¹, φ x.fst x.snd⁻¹⟩ := rfl
@[simp] lemma inv_fst (x : LeftSemidirect G N φ) : x⁻¹.fst = x.fst⁻¹ := rfl
@[simp] lemma inv_snd (x : LeftSemidirect G N φ) : x⁻¹.snd = φ x.fst x.snd⁻¹ := rfl

instance instGroup : Group (LeftSemidirect G N φ) where
  mul_assoc a b c := by
    ext
    · exact mul_assoc a.fst b.fst c.fst
    · simp only [mul_fst, mul_snd, map_mul, mul_inv_rev]
      rw [← MulAut.mul_apply, ← map_mul, mul_assoc]
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  inv_mul_cancel a := by
    ext
    · exact inv_mul_cancel a.fst
    · simp only [mul_snd, inv_snd, one_snd]
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply, inv_mul_cancel]

instance instInhabited : Inhabited (LeftSemidirect G N φ) := ⟨1⟩

variable (G N φ) in
/-- The underlying set bijection between `LeftSemidirect G N φ` and `G × N`. -/
def equivProd : LeftSemidirect G N φ ≃ G × N :=
  ⟨fun x ↦ ⟨x.fst, x.snd⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] lemma equivProd_apply (x : LeftSemidirect G N φ) :
    equivProd G N φ x = (x.fst, x.snd) := rfl
@[simp] lemma equivProd_symm_apply (x : G × N) :
    (equivProd G N φ).symm x = ⟨x.1, x.2⟩ := rfl

instance instFintype [Fintype G] [Fintype N] : Fintype (LeftSemidirect G N φ) :=
  Fintype.ofEquiv (G × N) (equivProd G N φ).symm
@[simp] lemma card_eq [Fintype G] [Fintype N] :
    Fintype.card (LeftSemidirect G N φ) = Fintype.card G * Fintype.card N := by
  rw [Fintype.card_congr (equivProd G N φ), Fintype.card_prod]

/-- The canonical first-coordinate projection `LeftSemidirect G N φ →* G`. -/
def projFst : LeftSemidirect G N φ →* G :=
  { toFun := LeftSemidirect.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
/-- Definitional unfolding of `LeftSemidirect.projFst`. -/
lemma projFst_def : (projFst (G := G) (N := N) (φ := φ) : LeftSemidirect G N φ → G) = fst := rfl
@[simp, grind =] lemma projFst_apply (x : LeftSemidirect G N φ) :
    projFst (G := G) (N := N) (φ := φ) x = x.fst := rfl
/-- The first-coordinate projection `LeftSemidirect.projFst` is surjective. -/
theorem surjective_projFst : Function.Surjective (projFst (G := G) (N := N) (φ := φ)) :=
  fun g ↦ ⟨⟨g, 1⟩, rfl⟩

/-- The canonical embedding `G →* LeftSemidirect G N φ` sending `g` to `⟨g, 1⟩`. -/
def inl : G →* LeftSemidirect G N φ :=
  { toFun := fun g ↦ ⟨g, 1⟩, map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp }
/-- Definitional unfolding of `LeftSemidirect.inl`. -/
lemma inl_def :
    (inl (G := G) (N := N) (φ := φ) : G → LeftSemidirect G N φ) = fun g ↦ ⟨g, 1⟩ := rfl
@[simp] lemma inl_fst (g : G) : (inl (G := G) (N := N) (φ := φ) g).fst = g := rfl
@[simp] lemma inl_snd (g : G) : (inl (G := G) (N := N) (φ := φ) g).snd = 1 := rfl
/-- `LeftSemidirect.inl` is injective. -/
theorem inl_injective : Function.Injective (inl (G := G) (N := N) (φ := φ)) :=
  fun _ _ h ↦ congrArg fst h
@[simp] lemma inl_inj {g₁ g₂ : G} :
    inl (G := G) (N := N) (φ := φ) g₁ = inl g₂ ↔ g₁ = g₂ := inl_injective.eq_iff
@[simp] lemma projFst_comp_inl :
    (projFst (G := G) (N := N) (φ := φ)).comp inl = MonoidHom.id G := MonoidHom.ext fun _ ↦ rfl
@[simp] lemma projFst_inl (g : G) : projFst (inl (G := G) (N := N) (φ := φ) g) = g := rfl

/-- The canonical embedding `N →* LeftSemidirect G N φ` sending `n` to `⟨1, n⟩`. -/
def inr : N →* LeftSemidirect G N φ :=
  { toFun := fun n ↦ ⟨1, n⟩, map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp }
/-- Definitional unfolding of `LeftSemidirect.inr`. -/
lemma inr_def :
    (inr (G := G) (N := N) (φ := φ) : N → LeftSemidirect G N φ) = fun n ↦ ⟨1, n⟩ := rfl
@[simp] lemma inr_fst (n : N) : (inr (G := G) (N := N) (φ := φ) n).fst = 1 := rfl
@[simp] lemma inr_snd (n : N) : (inr (G := G) (N := N) (φ := φ) n).snd = n := rfl
/-- `LeftSemidirect.inr` is injective. -/
theorem inr_injective : Function.Injective (inr (G := G) (N := N) (φ := φ)) :=
  fun _ _ h ↦ congrArg snd h
@[simp] lemma inr_inj {n₁ n₂ : N} :
    inr (G := G) (N := N) (φ := φ) n₁ = inr n₂ ↔ n₁ = n₂ := inr_injective.eq_iff
@[simp] lemma projFst_comp_inr :
    (projFst (G := G) (N := N) (φ := φ)).comp inr = 1 := MonoidHom.ext fun _ ↦ rfl
@[simp] lemma projFst_inr (n : N) : projFst (inr (G := G) (N := N) (φ := φ) n) = 1 := rfl

/-- The kernel of `LeftSemidirect.projFst` equals the range of `LeftSemidirect.inr`. -/
theorem ker_projFst_eq_range_inr :
    (projFst (G := G) (N := N) (φ := φ)).ker = (inr (G := G) (N := N) (φ := φ)).range := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [MonoidHom.mem_ker, projFst_apply] at hx
    exact ⟨x.snd, LeftSemidirect.ext hx.symm rfl⟩
  · rintro _ ⟨n, rfl⟩; rw [MonoidHom.mem_ker, projFst_inr]

/-- Decomposition of `⟨g, n⟩` as `inl g * inr n`. -/
lemma mk_eq_inl_mul_inr (g : G) (n : N) :
    (⟨g, n⟩ : LeftSemidirect G N φ) = inl g * inr n := by ext <;> simp
@[simp] lemma inl_fst_mul_inr_snd (x : LeftSemidirect G N φ) :
    inl x.fst * inr x.snd = x := by ext <;> simp

/-- Conjugating `inr n` by `inl g` yields `inr (φ g n)`. -/
theorem conj_inl_inr (g : G) (n : N) :
    (inl g * inr n * (inl g)⁻¹ : LeftSemidirect G N φ) = inr (φ g n) := by ext <;> simp

/-- Universal property of `LeftSemidirect G N φ`: homomorphisms `fg : G →* H` and `fn : N →* H`
intertwining the conjugation action induce a group homomorphism `LeftSemidirect G N φ →* H`. -/
def lift {H : Type w} [Group H] (fg : G →* H) (fn : N →* H)
    (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹) : LeftSemidirect G N φ →* H where
  toFun x := fg x.fst * fn x.snd
  map_one' := by simp
  map_mul' x y := by
    have hconj : fn (φ y.fst⁻¹ x.snd) = (fg y.fst)⁻¹ * fn x.snd * fg y.fst := by
      simpa [map_inv] using h y.fst⁻¹ x.snd
    simp only [mul_fst, mul_snd, map_mul, hconj, mul_assoc, mul_inv_cancel_left]

/-- Definitional unfolding of `LeftSemidirect.lift`. -/
lemma lift_def {H : Type w} [Group H] (fg : G →* H) (fn : N →* H)
    (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹) :
    (lift fg fn h : LeftSemidirect G N φ → H) = fun x ↦ fg x.fst * fn x.snd := rfl
@[simp, grind =] lemma lift_apply {H : Type w} [Group H] (fg : G →* H) (fn : N →* H)
    (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹) (x : LeftSemidirect G N φ) :
    lift fg fn h x = fg x.fst * fn x.snd := rfl
/-- Evaluating `LeftSemidirect.lift fg fn h` on `inl g` yields `fg g`. -/
lemma lift_inl {H : Type w} [Group H] (fg : G →* H) (fn : N →* H)
    (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹) (g : G) :
    lift fg fn h (inl g) = fg g := by simp
/-- Evaluating `LeftSemidirect.lift fg fn h` on `inr n` yields `fn n`. -/
lemma lift_inr {H : Type w} [Group H] (fg : G →* H) (fn : N →* H)
    (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹) (n : N) :
    lift fg fn h (inr n) = fn n := by simp
@[simp] lemma lift_comp_inl {H : Type w} [Group H] (fg : G →* H) (fn : N →* H)
    (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹) :
    (lift fg fn h).comp inl = fg := MonoidHom.ext fun g ↦ lift_inl fg fn h g
@[simp] lemma lift_comp_inr {H : Type w} [Group H] (fg : G →* H) (fn : N →* H)
    (h : ∀ g n, fn (φ g n) = fg g * fn n * (fg g)⁻¹) :
    (lift fg fn h).comp inr = fn := MonoidHom.ext fun n ↦ lift_inr fg fn h n

/-- Every homomorphism out of `LeftSemidirect G N φ` is uniquely determined by its restrictions
along `inl` and `inr`. -/
theorem lift_unique {H : Type w} [Group H] (F : LeftSemidirect G N φ →* H) :
    F = lift (F.comp inl) (F.comp inr) fun g n ↦ by
      simp only [MonoidHom.comp_apply, ← conj_inl_inr, map_mul, map_inv] := by
  ext x
  calc F x = F (inl x.fst * inr x.snd) := by rw [inl_fst_mul_inr_snd]
    _ = F (inl x.fst) * F (inr x.snd) := F.map_mul _ _
    _ = lift (F.comp inl) (F.comp inr) _ x := rfl

/-- Two homomorphisms out of `LeftSemidirect G N φ` are equal if they agree after precomposition
with `inl` and `inr`. -/
theorem hom_ext {H : Type w} [Group H] {F₁ F₂ : LeftSemidirect G N φ →* H}
    (hl : F₁.comp inl = F₂.comp inl) (hr : F₁.comp inr = F₂.comp inr) : F₁ = F₂ := by
  rw [lift_unique F₁, lift_unique F₂]; simp only [hl, hr]

/-- Canonical group isomorphism `LeftSemidirect G N φ ≃* N ⋊[φ] G` sending `⟨g, n⟩` to
`⟨φ g n, g⟩`. -/
def toSemidirectProduct : LeftSemidirect G N φ ≃* N ⋊[φ] G where
  toFun x := ⟨φ x.fst x.snd, x.fst⟩
  invFun y := ⟨y.right, φ y.right⁻¹ y.left⟩
  left_inv x := by
    ext
    · rfl
    · simp only; rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  right_inv y := by
    ext
    · simp only; rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    · rfl
  map_mul' x₁ x₂ := by
    ext
    · simp only [mul_fst, mul_snd, SemidirectProduct.mul_left]
      rw [map_mul (φ (x₁.fst * x₂.fst)), ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_right,
        map_mul, MulAut.mul_apply]
    · rfl

/-- Definitional unfolding of `LeftSemidirect.toSemidirectProduct`. -/
lemma toSemidirectProduct_def :
    (toSemidirectProduct (G := G) (N := N) (φ := φ) :
      LeftSemidirect G N φ → N ⋊[φ] G) = fun x ↦ ⟨φ x.fst x.snd, x.fst⟩ := rfl
@[simp, grind =] lemma toSemidirectProduct_apply (x : LeftSemidirect G N φ) :
    toSemidirectProduct (G := G) (N := N) (φ := φ) x = ⟨φ x.fst x.snd, x.fst⟩ := rfl
@[simp, grind =] lemma toSemidirectProduct_symm_apply (y : N ⋊[φ] G) :
    (toSemidirectProduct (G := G) (N := N) (φ := φ)).symm y = ⟨y.right, φ y.right⁻¹ y.left⟩ := rfl

end Algebra

section MapAndAut

variable {G₁ : Type u} {N₁ : Type v} {G₂ : Type w} {N₂ : Type*}
  [Group G₁] [Group N₁] [Group G₂] [Group N₂]
  {φ₁ : G₁ →* MulAut N₁} {φ₂ : G₂ →* MulAut N₂}

/-- Functorial map `LeftSemidirect G₁ N₁ φ₁ →* LeftSemidirect G₂ N₂ φ₂` induced by equivariant
group homomorphisms `fg : G₁ →* G₂` and `fn : N₁ →* N₂`. -/
def map (fg : G₁ →* G₂) (fn : N₁ →* N₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) :
    LeftSemidirect G₁ N₁ φ₁ →* LeftSemidirect G₂ N₂ φ₂ where
  toFun x := ⟨fg x.fst, fn x.snd⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · exact map_mul fg x.fst y.fst
    · simp only [mul_snd, map_mul]; rw [← map_inv, h, map_inv, map_inv]

/-- Definitional unfolding of `LeftSemidirect.map`. -/
lemma map_def (fg : G₁ →* G₂) (fn : N₁ →* N₂) (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) :
    (map fg fn h : LeftSemidirect G₁ N₁ φ₁ → LeftSemidirect G₂ N₂ φ₂) =
      fun x ↦ ⟨fg x.fst, fn x.snd⟩ := rfl
@[simp] lemma map_fst (fg : G₁ →* G₂) (fn : N₁ →* N₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) (x : LeftSemidirect G₁ N₁ φ₁) :
    (map fg fn h x).fst = fg x.fst := rfl
@[simp] lemma map_snd (fg : G₁ →* G₂) (fn : N₁ →* N₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) (x : LeftSemidirect G₁ N₁ φ₁) :
    (map fg fn h x).snd = fn x.snd := rfl
@[simp] lemma projFst_comp_map (fg : G₁ →* G₂) (fn : N₁ →* N₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) :
    projFst.comp (map fg fn h) = fg.comp projFst := rfl
@[simp] lemma map_inl (fg : G₁ →* G₂) (fn : N₁ →* N₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) (g : G₁) :
    map fg fn h (inl g) = inl (fg g) := by ext <;> simp
@[simp] lemma map_inr (fg : G₁ →* G₂) (fn : N₁ →* N₂)
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n)) (n : N₁) :
    map fg fn h (inr n) = inr (fn n) := by ext <;> simp

/-- `LeftSemidirect.map fg fn h` is surjective whenever `fg` and `fn` are surjective. -/
theorem surjective_map {fg : G₁ →* G₂} {fn : N₁ →* N₂}
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n))
    (hfg : Function.Surjective fg) (hfn : Function.Surjective fn) :
    Function.Surjective (map fg fn h) := by
  rintro ⟨g₂, n₂⟩; obtain ⟨g₁, rfl⟩ := hfg g₂; obtain ⟨n₁, rfl⟩ := hfn n₂; exact ⟨⟨g₁, n₁⟩, rfl⟩

/-- `LeftSemidirect.map fg fn h` is injective whenever `fg` and `fn` are injective. -/
theorem injective_map {fg : G₁ →* G₂} {fn : N₁ →* N₂}
    (h : ∀ g n, fn (φ₁ g n) = φ₂ (fg g) (fn n))
    (hfg : Function.Injective fg) (hfn : Function.Injective fn) :
    Function.Injective (map fg fn h) :=
  fun _ _ hxy ↦ LeftSemidirect.ext (hfg (congrArg fst hxy)) (hfn (congrArg snd hxy))

/-- Action of a group `G₀` by group automorphisms on `LeftSemidirect G N φ` induced by compatible
automorphism actions on `G` and `N`. -/
def autMap {G₀ : Type w} {G : Type u} {N : Type v} [Group G₀] [Group G] [Group N]
    {φ : G →* MulAut N} (fG : G₀ →* MulAut G) (fN : G₀ →* MulAut N)
    (h : ∀ g₀ g n, fN g₀ (φ g n) = φ (fG g₀ g) (fN g₀ n)) :
    G₀ →* MulAut (LeftSemidirect G N φ) where
  toFun g₀ :=
    { toFun := fun x ↦ ⟨fG g₀ x.fst, fN g₀ x.snd⟩
      invFun := fun x ↦ ⟨(fG g₀).symm x.fst, (fN g₀).symm x.snd⟩
      left_inv := fun x ↦
        LeftSemidirect.ext ((fG g₀).symm_apply_apply x.fst) ((fN g₀).symm_apply_apply x.snd)
      right_inv := fun x ↦
        LeftSemidirect.ext ((fG g₀).apply_symm_apply x.fst) ((fN g₀).apply_symm_apply x.snd)
      map_mul' := fun x y ↦ by
        ext
        · exact map_mul (fG g₀) x.fst y.fst
        · simp only [mul_snd, map_mul]; rw [← map_inv, h, map_inv, map_inv] }
  map_one' := MulEquiv.ext fun x ↦ by ext <;> simp
  map_mul' g₁ g₂ := MulEquiv.ext fun x ↦ by ext <;> simp

@[simp] lemma autMap_apply_fst {G₀ : Type w} {G : Type u} {N : Type v}
    [Group G₀] [Group G] [Group N] {φ : G →* MulAut N} (fG : G₀ →* MulAut G) (fN : G₀ →* MulAut N)
    (h : ∀ g₀ g n, fN g₀ (φ g n) = φ (fG g₀ g) (fN g₀ n)) (g₀ : G₀) (x : LeftSemidirect G N φ) :
    (autMap fG fN h g₀ x).fst = fG g₀ x.fst := rfl
@[simp] lemma autMap_apply_snd {G₀ : Type w} {G : Type u} {N : Type v}
    [Group G₀] [Group G] [Group N] {φ : G →* MulAut N} (fG : G₀ →* MulAut G) (fN : G₀ →* MulAut N)
    (h : ∀ g₀ g n, fN g₀ (φ g n) = φ (fG g₀ g) (fN g₀ n)) (g₀ : G₀) (x : LeftSemidirect G N φ) :
    (autMap fG fN h g₀ x).snd = fN g₀ x.snd := rfl

end MapAndAut

section Topological

variable {G : Type u} {N : Type v} [Group G] [Group N] {φ : G →* MulAut N}
  [TopologicalSpace G] [TopologicalSpace N]

/-- Product topology on `LeftSemidirect G N φ` induced by `equivProd`. -/
instance instTopologicalSpace : TopologicalSpace (LeftSemidirect G N φ) :=
  TopologicalSpace.induced (equivProd G N φ) inferInstance
lemma isInducing_equivProd : Topology.IsInducing (equivProd G N φ) := ⟨rfl⟩

/-- Canonical homeomorphism `LeftSemidirect G N φ ≃ₜ G × N`. -/
def homeomorphProd : LeftSemidirect G N φ ≃ₜ G × N :=
  ⟨equivProd G N φ, isInducing_equivProd.continuous,
    isInducing_equivProd.continuous_iff.mpr continuous_id⟩
instance instT2Space [T2Space G] [T2Space N] : T2Space (LeftSemidirect G N φ) :=
  (homeomorphProd (G := G) (N := N) (φ := φ)).symm.t2Space
instance instCompactSpace [CompactSpace G] [CompactSpace N] : CompactSpace (LeftSemidirect G N φ) :=
  (homeomorphProd (G := G) (N := N) (φ := φ)).symm.compactSpace
instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace N] :
    TotallyDisconnectedSpace (LeftSemidirect G N φ) :=
  (homeomorphProd (G := G) (N := N) (φ := φ)).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
instance instDiscreteTopology [DiscreteTopology G] [DiscreteTopology N] :
    DiscreteTopology (LeftSemidirect G N φ) :=
  (homeomorphProd (G := G) (N := N) (φ := φ)).isEmbedding.discreteTopology

@[continuity, fun_prop]
lemma continuous_projFst : Continuous (projFst (G := G) (N := N) (φ := φ)) :=
  continuous_fst.comp (homeomorphProd (G := G) (N := N) (φ := φ)).continuous
@[continuity, fun_prop]
lemma continuous_map {G₂ : Type w} {N₂ : Type*} [Group G₂] [Group N₂]
    {φ₂ : G₂ →* MulAut N₂} [TopologicalSpace G₂] [TopologicalSpace N₂]
    {fg : G →* G₂} {fn : N →* N₂} (h : ∀ g n, fn (φ g n) = φ₂ (fg g) (fn n))
    (hfg : Continuous fg) (hfn : Continuous fn) : Continuous (map fg fn h) :=
  (isInducing_equivProd (G := G₂) (N := N₂) (φ := φ₂)).continuous_iff.mpr
    ((hfg.comp continuous_fst).prodMk (hfn.comp continuous_snd) |>.comp
      (homeomorphProd (G := G) (N := N) (φ := φ)).continuous)

end Topological

end LeftSemidirect

/-! ### 2. Split Group Extensions -/

/-- Conjugation action `Q →* MulAut N` induced by a section `s : Q →* E` into the ambient group
of a normal subgroup `N`. -/
def splitConjAction {E : Type u} {Q : Type v} [Group E] [Group Q]
    (N : Subgroup E) [N.Normal] (s : Q →* E) : Q →* MulAut N where
  toFun q :=
    { toEquiv := ⟨fun n ↦ ⟨s q * (n : E) * (s q)⁻¹, Subgroup.Normal.conj_mem n.1 n.2 (s q)⟩,
        fun n ↦ ⟨(s q)⁻¹ * (n : E) * s q, by
          simpa [inv_inv] using Subgroup.Normal.conj_mem n.1 n.2 (s q)⁻¹⟩,
        fun n ↦ Subtype.ext <| by simp [mul_assoc], fun n ↦ Subtype.ext <| by simp [mul_assoc]⟩
      map_mul' := fun n₁ n₂ ↦ Subtype.ext <| by simp [mul_assoc] }
  map_one' := MulEquiv.ext fun n ↦ Subtype.ext <| by simp
  map_mul' q₁ q₂ := MulEquiv.ext fun n ↦ Subtype.ext <| by simp [mul_assoc]

/-- Definitional unfolding of `splitConjAction`. -/
lemma splitConjAction_def {E : Type u} {Q : Type v} [Group E] [Group Q]
    (N : Subgroup E) [N.Normal] (s : Q →* E) (q : Q) (n : N) :
    ((splitConjAction N s q n : N) : E) = s q * (n : E) * (s q)⁻¹ := rfl
@[simp, grind =] lemma splitConjAction_apply {E : Type u} {Q : Type v} [Group E] [Group Q]
    (N : Subgroup E) [N.Normal] (s : Q →* E) (q : Q) (n : N) :
    ((splitConjAction N s q n : N) : E) = s q * (n : E) * (s q)⁻¹ := rfl

/-- Canonical group isomorphism `E ≃* LeftSemidirect Q N (splitConjAction N s)` for a split
extension with quotient homomorphism `π : E →* Q`, group section `s : Q →* E`, and set
retraction `r : E → N` satisfying `e = s (π e) * r e`. -/
def SplitExtensionMulEquiv {E : Type u} {Q : Type v} [Group E] [Group Q]
    (N : Subgroup E) [N.Normal] (π : E →* Q) (s : Q →* E) (r : E → N)
    (hs : ∀ q : Q, π (s q) = q) (hret : ∀ n : N, r n = n)
    (hsplit : ∀ e : E, e = s (π e) * (r e : E)) :
    E ≃* LeftSemidirect Q N (splitConjAction N s) where
  toFun e := ⟨π e, r e⟩
  invFun x := s x.fst * (x.snd : E)
  left_inv e := (hsplit e).symm
  right_inv x := by
    have hnker : π (x.snd : E) = 1 := by
      have h1 : (x.snd : E) = s (π (x.snd : E)) * (r x.snd : E) := hsplit x.snd
      rw [hret x.snd] at h1
      have h2 := congrArg π (mul_right_cancel (h1.symm.trans (one_mul (x.snd : E)).symm))
      rwa [hs, map_one] at h2
    have hπ : π (s x.fst * (x.snd : E)) = x.fst := by rw [map_mul, hs, hnker, mul_one]
    have hsp := hsplit (s x.fst * (x.snd : E))
    rw [hπ] at hsp
    exact LeftSemidirect.ext hπ (Subtype.ext (mul_left_cancel hsp).symm)
  map_mul' e₁ e₂ := by
    refine LeftSemidirect.ext (map_mul π e₁ e₂) (Subtype.ext ?_)
    simp only [LeftSemidirect.mul_snd, Subgroup.coe_mul]
    rw [← map_inv, splitConjAction_apply, map_inv, map_inv s (π e₂)]
    have h1 : (r e₁ : E) = (s (π e₁))⁻¹ * e₁ := eq_inv_mul_of_mul_eq (hsplit e₁).symm
    have h2 : s (π e₂) * (r e₂ : E) = e₂ := (hsplit e₂).symm
    have h12 : (r (e₁ * e₂) : E) = (s (π (e₁ * e₂)))⁻¹ * (e₁ * e₂) :=
      eq_inv_mul_of_mul_eq (hsplit (e₁ * e₂)).symm
    rw [h12, map_mul π e₁ e₂, map_mul s (π e₁) (π e₂), mul_inv_rev]
    calc (s (π e₂))⁻¹ * (s (π e₁))⁻¹ * (e₁ * e₂)
      _ = (s (π e₂))⁻¹ * ((s (π e₁))⁻¹ * e₁) * (s (π e₂) * (r e₂ : E)) := by
          rw [h2]; simp only [mul_assoc]
      _ = (s (π e₂))⁻¹ * (r e₁ : E) * ((s (π e₂))⁻¹)⁻¹ * (r e₂ : E) := by
          rw [← h1, inv_inv]; simp only [mul_assoc]

@[simp, grind =] lemma splitExtensionMulEquiv_apply {E : Type u} {Q : Type v} [Group E] [Group Q]
    (N : Subgroup E) [N.Normal] (π : E →* Q) (s : Q →* E) (r : E → N)
    (hs : ∀ q : Q, π (s q) = q) (hret : ∀ n : N, r n = n)
    (hsplit : ∀ e : E, e = s (π e) * (r e : E)) (e : E) :
    SplitExtensionMulEquiv N π s r hs hret hsplit e = ⟨π e, r e⟩ := rfl
@[simp, grind =] lemma splitExtensionMulEquiv_symm_apply {E : Type u} {Q : Type v}
    [Group E] [Group Q] (N : Subgroup E) [N.Normal] (π : E →* Q) (s : Q →* E) (r : E → N)
    (hs : ∀ q : Q, π (s q) = q) (hret : ∀ n : N, r n = n)
    (hsplit : ∀ e : E, e = s (π e) * (r e : E)) (x : LeftSemidirect Q N (splitConjAction N s)) :
    (SplitExtensionMulEquiv N π s r hs hret hsplit).symm x = s x.fst * (x.snd : E) := rfl

/-- Any homomorphism admitting a right inverse section is surjective. -/
theorem surjective_of_section {E : Type u} {Q : Type v} [Group E] [Group Q]
    (π : E →* Q) (s : Q →* E) (hs : ∀ q : Q, π (s q) = q) : Function.Surjective π :=
  fun q ↦ ⟨s q, hs q⟩

/-! ### 3. Right-Nested Iterated Semidirect Products -/

/-- Cocycle compatibility condition for a triangular family of group actions
`act i j : G i →* MulAut (G j)` (`i < j`). -/
abbrev ActionCompat (G : ℕ → Type u) [∀ n, Group (G n)]
    (act : ∀ i j, i < j → G i →* MulAut (G j)) : Prop :=
  ∀ i j k (hij : i < j) (hjk : j < k) (a : G i) (b : G j) (c : G k),
    act i k (hij.trans hjk) a (act j k hjk b c) =
      act j k hjk (act i j hij a b) (act i k (hij.trans hjk) a c)

/-- Inductive layer packaging level groups, higher-window actions, and compatibility laws for
`IteratedSemidirect`. -/
structure IteratedLayer (G : ℕ → Type u) [∀ n, Group (G n)]
    (act : ∀ i j, i < j → G i →* MulAut (G j)) : Type (u + 1) where
  /-- Level carrier family indexed by starting offset `m`. -/
  carrier : ℕ → Type u
  /-- Group structure on each carrier `carrier m`. -/
  grp : ∀ m, Group (carrier m)
  /-- Action of `G i` on `carrier m` for `i < m`. -/
  lAct : ∀ i m, i < m → G i →* @MulAut (carrier m) (grp m).toMul
  /-- Equivariance law for `lAct`. -/
  lCompat : ∀ i j m (hij : i < j) (hjm : j < m) (a : G i) (b : G j) (y : carrier m),
    lAct i m (hij.trans hjm) a (lAct j m hjm b y) =
      lAct j m hjm (act i j hij a b) (lAct i m (hij.trans hjm) a y)

section Iterated

variable (G : ℕ → Type u) [∀ n, Group (G n)]
  (act : ∀ i j, i < j → G i →* MulAut (G j)) (compat : ActionCompat G act)

include compat

/-- Inductive construction of the `k`-th layer `IteratedLayer G act`. -/
def iterLayer : ℕ → IteratedLayer G act
  | 0 => { carrier := G, grp := inferInstance, lAct := act, lCompat := compat }
  | k + 1 =>
    let L := iterLayer k
    { carrier := fun m ↦ @LeftSemidirect (G m) (L.carrier (m + 1)) _ (L.grp (m + 1))
        (L.lAct m (m + 1) (Nat.lt_succ_self m))
      grp := fun m ↦ @LeftSemidirect.instGroup (G m) (L.carrier (m + 1)) _ (L.grp (m + 1))
        (L.lAct m (m + 1) (Nat.lt_succ_self m))
      lAct := fun i m him ↦
        @LeftSemidirect.autMap (G i) (G m) (L.carrier (m + 1)) _ _ (L.grp (m + 1))
          (L.lAct m (m + 1) (Nat.lt_succ_self m)) (act i m him)
          (L.lAct i (m + 1) (him.trans (Nat.lt_succ_self m)))
          (L.lCompat i m (m + 1) him (Nat.lt_succ_self m))
      lCompat := fun i j m hij hjm a b y ↦ by
        let _ := L.grp (m + 1); ext
        · exact compat i j m hij hjm a b y.fst
        · exact L.lCompat i j (m + 1) hij (hjm.trans (Nat.lt_succ_self m)) a b y.snd }

/-- Right-nested iterated semidirect product `IteratedSemidirect G act compat m k` representing
$G_m \ltimes (G_{m+1} \ltimes \dots \ltimes G_{m+k})$. -/
abbrev IteratedSemidirect (m k : ℕ) : Type u := (iterLayer G act compat k).carrier m

instance instGroupIteratedSemidirect (m k : ℕ) : Group (IteratedSemidirect G act compat m k) :=
  (iterLayer G act compat k).grp m

/-- Action of `G i` (`i < m`) by automorphisms on `IteratedSemidirect G act compat m k`. -/
abbrev levelAct (i m k : ℕ) (him : i < m) : G i →* MulAut (IteratedSemidirect G act compat m k) :=
  (iterLayer G act compat k).lAct i m him

/-- The canonical action `G m →* MulAut (IteratedSemidirect G act compat (m + 1) k)` used to
form `IteratedSemidirect G act compat m (k + 1)`. -/
abbrev windowAct (m k : ℕ) : G m →* MulAut (IteratedSemidirect G act compat (m + 1) k) :=
  levelAct G act compat m (m + 1) k (Nat.lt_succ_self m)

/-- Base-case unfolding `IteratedSemidirect G act compat m 0 = G m`. -/
lemma iteratedSemidirect_zero (m : ℕ) : IteratedSemidirect G act compat m 0 = G m := rfl

/-- Inductive-step unfolding
`IteratedSemidirect G act compat m (k + 1) =
LeftSemidirect (G m) (IteratedSemidirect G act compat (m + 1) k) (windowAct G act compat m k)`. -/
lemma iteratedSemidirect_succ (m k : ℕ) :
    IteratedSemidirect G act compat m (k + 1) =
      LeftSemidirect (G m) (IteratedSemidirect G act compat (m + 1) k)
        (windowAct G act compat m k) := rfl

instance instInhabitedIteratedSemidirect (m k : ℕ) :
    Inhabited (IteratedSemidirect G act compat m k) := ⟨1⟩

instance instFintypeIteratedSemidirect [∀ n, Fintype (G n)] (m : ℕ) :
    ∀ k : ℕ, Fintype (IteratedSemidirect G act compat m k)
  | 0 => inferInstanceAs (Fintype (G m))
  | k + 1 => @LeftSemidirect.instFintype (G m) (IteratedSemidirect G act compat (m + 1) k)
      _ _ _ inferInstance (instFintypeIteratedSemidirect (m + 1) k)

instance instFiniteIteratedSemidirect [∀ n, Finite (G n)] (m : ℕ) :
    ∀ k : ℕ, Finite (IteratedSemidirect G act compat m k)
  | 0 => inferInstanceAs (Finite (G m))
  | k + 1 =>
    have := instFiniteIteratedSemidirect (m + 1) k
    Finite.of_equiv _ (LeftSemidirect.equivProd _ _ _).symm

@[simp] lemma card_iteratedSemidirect_zero [∀ n, Fintype (G n)] (m : ℕ) :
    Fintype.card (IteratedSemidirect G act compat m 0) = Fintype.card (G m) := rfl
@[simp] lemma card_iteratedSemidirect_succ [∀ n, Fintype (G n)] (m k : ℕ) :
    Fintype.card (IteratedSemidirect G act compat m (k + 1)) =
      Fintype.card (G m) * Fintype.card (IteratedSemidirect G act compat (m + 1) k) :=
  LeftSemidirect.card_eq

/-- Inductive bundle packaging the `k`-th bonding projection and its equivariance with respect
to `levelAct`. -/
structure BondStep (k : ℕ) : Type u where
  /-- Bonding homomorphism from depth `k + 1` to depth `k` at starting offset `m`. -/
  hom : ∀ m : ℕ, IteratedSemidirect G act compat m (k + 1) →* IteratedSemidirect G act compat m k
  /-- Compatibility of `hom` with `levelAct`. -/
  equivar : ∀ (i m : ℕ) (him : i < m) (a : G i) (x : IteratedSemidirect G act compat m (k + 1)),
    hom m (levelAct G act compat i m (k + 1) him a x) =
      levelAct G act compat i m k him a (hom m x)

/-- Inductive construction of the `k`-th bonding projection bundle `BondStep G act compat k`. -/
def buildBondStep : ∀ k : ℕ, BondStep G act compat k
  | 0 => { hom := fun _ ↦ LeftSemidirect.projFst, equivar := fun _ _ _ _ _ ↦ rfl }
  | k + 1 =>
    let B := buildBondStep k
    { hom := fun m ↦ LeftSemidirect.map (MonoidHom.id (G m)) (B.hom (m + 1))
        (fun a y ↦ B.equivar m (m + 1) (Nat.lt_succ_self m) a y)
      equivar := fun i m him a x ↦
        LeftSemidirect.ext rfl (B.equivar i (m + 1) (him.trans (Nat.lt_succ_self m)) a x.snd) }

/-- Canonical bonding projection
`IteratedSemidirect G act compat m (k + 1) →* IteratedSemidirect G act compat m k` forgetting the
innermost factor `G (m + k + 1)`. -/
def bond (m k : ℕ) :
    IteratedSemidirect G act compat m (k + 1) →* IteratedSemidirect G act compat m k :=
  (buildBondStep G act compat k).hom m

/-- Base-case unfolding of `bond` at `k = 0`. -/
lemma bond_zero (m : ℕ) : bond G act compat m 0 = LeftSemidirect.projFst := rfl

/-- Inductive-step unfolding of `bond` at `k + 1`. -/
lemma bond_succ (m k : ℕ) :
    bond G act compat m (k + 1) =
      LeftSemidirect.map (MonoidHom.id (G m)) (bond G act compat (m + 1) k)
        (fun a y ↦ (buildBondStep G act compat k).equivar m (m + 1) (Nat.lt_succ_self m) a y) := rfl

/-- Every single-step bonding homomorphism `bond G act compat m k` is surjective. -/
theorem surjective_bond (m k : ℕ) : Function.Surjective (bond G act compat m k) := by
  induction k generalizing m with
  | zero => exact LeftSemidirect.surjective_projFst
  | succ k ih =>
    rw [bond_succ]
    exact LeftSemidirect.surjective_map _ Function.surjective_id (ih (m + 1))

instance instTopologicalSpaceIteratedSemidirect [∀ n, TopologicalSpace (G n)] (m : ℕ) :
    ∀ k : ℕ, TopologicalSpace (IteratedSemidirect G act compat m k)
  | 0 => inferInstanceAs (TopologicalSpace (G m))
  | k + 1 => @LeftSemidirect.instTopologicalSpace (G m) (IteratedSemidirect G act compat (m + 1) k)
      _ _ _ inferInstance (instTopologicalSpaceIteratedSemidirect (m + 1) k)

instance instT2SpaceIteratedSemidirect [∀ n, TopologicalSpace (G n)] [∀ n, T2Space (G n)] (m : ℕ) :
    ∀ k : ℕ, T2Space (IteratedSemidirect G act compat m k)
  | 0 => inferInstanceAs (T2Space (G m))
  | k + 1 => @LeftSemidirect.instT2Space (G m) (IteratedSemidirect G act compat (m + 1) k)
      _ _ _ inferInstance (instTopologicalSpaceIteratedSemidirect G act compat (m + 1) k)
      inferInstance (instT2SpaceIteratedSemidirect (m + 1) k)

instance instCompactSpaceIteratedSemidirect [∀ n, TopologicalSpace (G n)]
    [∀ n, CompactSpace (G n)] (m : ℕ) : ∀ k : ℕ, CompactSpace (IteratedSemidirect G act compat m k)
  | 0 => inferInstanceAs (CompactSpace (G m))
  | k + 1 => @LeftSemidirect.instCompactSpace (G m) (IteratedSemidirect G act compat (m + 1) k)
      _ _ _ inferInstance (instTopologicalSpaceIteratedSemidirect G act compat (m + 1) k)
      inferInstance (instCompactSpaceIteratedSemidirect (m + 1) k)

instance instTotallyDisconnectedSpaceIteratedSemidirect [∀ n, TopologicalSpace (G n)]
    [∀ n, TotallyDisconnectedSpace (G n)] (m : ℕ) :
    ∀ k : ℕ, TotallyDisconnectedSpace (IteratedSemidirect G act compat m k)
  | 0 => inferInstanceAs (TotallyDisconnectedSpace (G m))
  | k + 1 => @LeftSemidirect.instTotallyDisconnectedSpace (G m)
      (IteratedSemidirect G act compat (m + 1) k) _ _ _ inferInstance
      (instTopologicalSpaceIteratedSemidirect G act compat (m + 1) k) inferInstance
      (instTotallyDisconnectedSpaceIteratedSemidirect (m + 1) k)

instance instDiscreteTopologyIteratedSemidirect [∀ n, TopologicalSpace (G n)]
    [∀ n, DiscreteTopology (G n)] (m : ℕ) :
    ∀ k : ℕ, DiscreteTopology (IteratedSemidirect G act compat m k)
  | 0 => inferInstanceAs (DiscreteTopology (G m))
  | k + 1 => @LeftSemidirect.instDiscreteTopology (G m) (IteratedSemidirect G act compat (m + 1) k)
      _ _ _ inferInstance (instTopologicalSpaceIteratedSemidirect G act compat (m + 1) k)
      inferInstance (instDiscreteTopologyIteratedSemidirect (m + 1) k)

/-- Every single-step bonding homomorphism `bond G act compat m k` is continuous. -/
@[continuity, fun_prop]
theorem continuous_bond [∀ n, TopologicalSpace (G n)] (m k : ℕ) :
    Continuous (bond G act compat m k) := by
  induction k generalizing m with
  | zero => rw [bond_zero]; exact LeftSemidirect.continuous_projFst
  | succ k ih => rw [bond_succ]; exact LeftSemidirect.continuous_map _ continuous_id (ih (m + 1))

end Iterated

/-! ### 4. Profinite Inverse Group Sequence Bridge -/

section TowerSeq

variable (G : ℕ → Type u) [∀ n, Group (G n)]
  (act : ∀ i j, i < j → G i →* MulAut (G j)) (compat : ActionCompat G act)

include compat

/-- The sequential inverse group tower `ProfiniteGrp.InverseGroupSeq` formed by the right-nested
iterated semidirect products `(IteratedSemidirect G act compat m k)_{k ∈ ℕ}` with bonding
homomorphisms `bond G act compat m k`. -/
noncomputable abbrev towerSeq (m : ℕ) : ProfiniteGrp.InverseGroupSeq.{u} where
  obj k := IteratedSemidirect G act compat m k
  bond k := bond G act compat m k

/-- Every coordinate projection from `(towerSeq G act compat m).Limit` to level `k` is
surjective. -/
theorem proj_surjective_towerSeq (m k : ℕ) :
    Function.Surjective ((towerSeq G act compat m).proj k) :=
  ProfiniteGrp.InverseGroupSeq.proj_surjective (surjective_bond G act compat m) k

/-- When all factor groups `G n` are compact Hausdorff, `(towerSeq G act compat m).Limit` is
compact (and Hausdorff via `ProfiniteGrp.InverseGroupSeq.instT2SpaceLimit`). -/
theorem compactSpace_towerSeq_limit [∀ n, TopologicalSpace (G n)]
    [∀ n, CompactSpace (G n)] [∀ n, T2Space (G n)] (m : ℕ) :
    CompactSpace (towerSeq G act compat m).Limit :=
  ProfiniteGrp.InverseGroupSeq.compactSpace_of_compact_t2
    (T := towerSeq G act compat m) (continuous_bond G act compat m)

/-- When all factor groups `G n` are finite discrete topological groups,
`(towerSeq G act compat m).Limit` is compact (and Hausdorff via
`ProfiniteGrp.InverseGroupSeq.instT2SpaceLimit`). -/
theorem compactSpace_towerSeq_limit_of_discrete_fintype [∀ n, TopologicalSpace (G n)]
    [∀ n, DiscreteTopology (G n)] [∀ n, Finite (G n)] (m : ℕ) :
    CompactSpace (towerSeq G act compat m).Limit :=
  compactSpace_towerSeq_limit G act compat m

/-- When all factor groups `G n` are finite and equipped with the discrete topology, the
inverse limit `(towerSeq G act compat m).Limit` is compact and Hausdorff. -/
theorem compactSpace_and_t2_towerSeq_limit_discrete [∀ n, Finite (G n)] (m : ℕ) :
    ∀ [∀ n, TopologicalSpace (G n)] [∀ n, DiscreteTopology (G n)],
      CompactSpace (towerSeq G act compat m).Limit ∧ T2Space (towerSeq G act compat m).Limit :=
  ⟨compactSpace_towerSeq_limit_of_discrete_fintype G act compat m,
    ProfiniteGrp.InverseGroupSeq.instT2SpaceLimit⟩

end TowerSeq

/-! ### 5. Concrete Nontrivial Witnesses -/

/-- Wreath-style coordinate-permutation action of `Equiv.Perm (Fin 2)` on
`Fin 2 → Equiv.Perm (Fin 2)`. -/
def permTwoWreathAct : Equiv.Perm (Fin 2) →* MulAut (Fin 2 → Equiv.Perm (Fin 2)) where
  toFun g :=
    { toEquiv := ⟨fun f i ↦ f (g⁻¹ i), fun f i ↦ f (g i),
        fun f ↦ funext fun i ↦ by simp, fun f ↦ funext fun i ↦ by simp⟩
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' g₁ g₂ := MulEquiv.ext fun f ↦ funext fun i ↦ by simp [mul_inv_rev]

/-- Concrete nontrivial witness for `LeftSemidirect`: the wreath product
`Equiv.Perm (Fin 2) ⋉ (Fin 2 → Equiv.Perm (Fin 2))` is nontrivial of cardinality `8`. -/
theorem witness_leftSemidirect_permTwo :
    Nontrivial
      (LeftSemidirect (Equiv.Perm (Fin 2)) (Fin 2 → Equiv.Perm (Fin 2)) permTwoWreathAct) ∧
    Fintype.card
      (LeftSemidirect (Equiv.Perm (Fin 2)) (Fin 2 → Equiv.Perm (Fin 2)) permTwoWreathAct) = 8 := by
  refine ⟨⟨⟨1, 1⟩, ⟨Equiv.swap 0 1, 1⟩, fun h ↦ ?_⟩, ?_⟩
  · exact (by decide : (0 : Fin 2) ≠ 1) (Equiv.ext_iff.mp (congrArg LeftSemidirect.fst h) 0)
  · rw [LeftSemidirect.card_eq, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]; decide

/-- Concrete nontrivial witness for `IteratedSemidirect`: iterating `Equiv.Perm (Fin 2)` yields
a nontrivial finite group of cardinality `2 ^ (k + 1)` at every window `(m, k)`. -/
theorem witness_iteratedSemidirect_permTwo (m k : ℕ) :
    Nontrivial (IteratedSemidirect (fun _ ↦ Equiv.Perm (Fin 2))
      (fun _ _ _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ rfl) m k) ∧
    Fintype.card (IteratedSemidirect (fun _ ↦ Equiv.Perm (Fin 2))
      (fun _ _ _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ rfl) m k) = 2 ^ (k + 1) := by
  induction k generalizing m with
  | zero =>
    refine ⟨⟨(1 : Equiv.Perm (Fin 2)), Equiv.swap (0 : Fin 2) 1, fun h ↦ ?_⟩, ?_⟩
    · exact (by decide : (0 : Fin 2) ≠ 1) (Equiv.ext_iff.mp h 0)
    · rw [card_iteratedSemidirect_zero, Fintype.card_perm, Fintype.card_fin]; decide
  | succ k ih =>
    obtain ⟨⟨x, y, hxy⟩, hcard⟩ := ih (m + 1)
    refine ⟨⟨⟨(1 : Equiv.Perm (Fin 2)), x⟩, ⟨(1 : Equiv.Perm (Fin 2)), y⟩, fun h ↦ ?_⟩, ?_⟩
    · exact hxy (congrArg (LeftSemidirect.snd (G := Equiv.Perm (Fin 2))) h)
    · rw [card_iteratedSemidirect_succ, hcard, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_two]
      ring

/-- Concrete profinite infinite witness for `towerSeq`: the inverse limit of iterated
`Equiv.Perm (Fin 2)` towers is a compact, Hausdorff, totally disconnected, infinite group. -/
theorem witness_towerSeq_permTwo_profinite (m : ℕ) :
    let G : ℕ → Type := fun _ ↦ ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin 2)))
    let T := towerSeq G (fun _ _ _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ rfl) m
    CompactSpace T.Limit ∧ T2Space T.Limit ∧ TotallyDisconnectedSpace T.Limit ∧
      Infinite T.Limit := by
  intro G T; dsimp only [T]
  have hker : ∀ k : ℕ, (bond G (fun _ _ _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ rfl) m k).ker ≠ ⊥ := by
    refine fun k ↦ Subgroup.ne_bot_iff_exists_ne_one.mpr ?_
    induction k generalizing m with
    | zero =>
      refine ⟨⟨⟨(1 : G 0), (Equiv.swap (0 : Fin 2) 1 : G 1)⟩, rfl⟩, fun h ↦ ?_⟩
      exact (by decide : (0 : Fin 2) ≠ 1)
        (Equiv.ext_iff.mp (congrArg (LeftSemidirect.snd (G := G 0) ∘ Subtype.val) h) 0).symm
    | succ k ih =>
      obtain ⟨⟨z, hz⟩, hzne⟩ := ih (m + 1)
      refine ⟨⟨LeftSemidirect.inr (φ := windowAct G _ _ m (k + 1)) z, ?_⟩,
        fun h ↦ hzne (Subtype.ext ?_)⟩
      · rw [MonoidHom.mem_ker] at hz
        change (bond G (fun _ _ _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ rfl) m (k + 1))
          (LeftSemidirect.inr (φ := windowAct G _ _ m (k + 1)) z) = 1
        rw [bond_succ]; exact LeftSemidirect.ext rfl hz
      · exact congrArg (LeftSemidirect.snd (φ := windowAct G _ _ m (k + 1)) ∘ Subtype.val) h
  exact ⟨compactSpace_towerSeq_limit G _ _ m, ProfiniteGrp.InverseGroupSeq.instT2SpaceLimit,
    ProfiniteGrp.InverseGroupSeq.instTotallyDisconnectedSpaceLimit,
    ProfiniteGrp.InverseGroupSeq.infinite_limit_of_surjective_of_ker_ne_bot
      (surjective_bond G _ _ m) hker⟩

end Papers.arxiv_2312_03334
