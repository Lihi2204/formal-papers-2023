module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley G. Lautenschlaeger, Thaísa
   Tamusiunas, "Partial groupoid representations and a relation with the Birget-Rhodes
   expansion", arXiv:2304.00191, https://arxiv.org/abs/2304.00191. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00191.PartialRep
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.ZMod.Basic

/-!
# The Partial Groupoid Algebra `K_{par}(𝒢)`

This module constructs the partial groupoid algebra `PartialGroupoidAlgebra K 𝒢` (`K_{par}(𝒢)`)
associated with a partial groupoid `𝒢` with finitely many identities over a commutative ring `K`
(`arXiv:2304.00191`, Section 2.2), establishes its universal property establishing a bijection
between partial groupoid representations of `𝒢` and unital `K`-algebra representations of
`K_{par}(𝒢)` (Theorem 2.6), and proves its direct-product decomposition over finite disjoint
unions of partial groupoids (Example 2.5).

## Main declarations

* `Papers.arxiv_2304_00191.PartialGroupoidRel`: defining relations for `K_{par}(𝒢)` on
  `FreeAlgebra K G`.
* `Papers.arxiv_2304_00191.PartialGroupoidAlgebra`: the universal unital `K`-algebra
  `K_{par}(𝒢)`.
* `Papers.arxiv_2304_00191.PartialGroupoidAlgebra.gen`: canonical generator `[g]` for `g : G`.
* `Papers.arxiv_2304_00191.PartialGroupoidAlgebra.isPartialRep_gen`: `g ↦ [g]` is a partial
  groupoid representation of `𝒢`.
* `Papers.arxiv_2304_00191.PartialGroupoidAlgebra.lift`,
  `Papers.arxiv_2304_00191.PartialGroupoidAlgebra.partialRepEquivAlgHom`: universal property of
  `K_{par}(𝒢)` and bijection `PartialRep 𝒢 A ≃ (PartialGroupoidAlgebra K 𝒢 →ₐ[K] A)`.
* `Papers.arxiv_2304_00191.PartialGroupoidAlgebra.sigmaAlgEquivPi`,
  `Papers.arxiv_2304_00191.PartialGroupoidAlgebra.sigmaAlgEquivProd`: direct-product
  decomposition of `K_{par}(∐ᵢ 𝒢ᵢ)` over finite disjoint unions.

## Source correspondence

* Definition 2.4 (`main.tex:154-165`) and unnumbered identity (`main.tex:167`):
  `PartialGroupoidRel`, `PartialGroupoidAlgebra`, `PartialGroupoidAlgebra.gen`,
  `PartialGroupoidAlgebra.sum_gen_identities`.
* Example 2.5 (`main.tex:169-171`): `PartialGroupoidAlgebra.sigmaAlgEquivPi`,
  `PartialGroupoidAlgebra.sigmaAlgEquivProd`.
* Theorem 2.6 (`\label{teo1}`, `main.tex:175-210`): `PartialGroupoidAlgebra.lift`,
  `PartialGroupoidAlgebra.algHom_ext`, `PartialGroupoidAlgebra.isPartialRep_comp_gen`,
  `PartialGroupoidAlgebra.partialRepEquivAlgHom`.

## Formalization Notes

* In Definition 2.4 (`main.tex:154-165`), the partition-of-unity relation `∑ e ∈ 𝒢₀, [e] = 1`
  is omitted from the list of generators and relations, though it is stated immediately afterward
  (`main.tex:167`) and required for Theorem 2.6 and Corollary 3.3. `PartialGroupoidRel` includes
  `sum_identities` explicitly; see `ErrataCounterexamples.lean` for a counterexample without it.
-/

public section

namespace Papers.arxiv_2304_00191

open CategoryTheory PartialGroupoid

universe u v w

/-- Defining relations on `FreeAlgebra K G` for the partial groupoid algebra `K_{par}(𝒢)`. -/
inductive PartialGroupoidRel (K : Type v) [CommRing K] {G : Type u}
    (𝒢 : PartialGroupoid G) [Fintype 𝒢.identities] :
    FreeAlgebra K G → FreeAlgebra K G → Prop
  /-- `(i)` `[g⁻¹][g][h] = [g⁻¹][gh]` for `(g, h) ∈ 𝒢₂`. -/
  | inv_mul_comp {g h : G} (hgh : 𝒢.Comp g h) :
      PartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K (𝒢.inv g) * FreeAlgebra.ι K g * FreeAlgebra.ι K h)
        (FreeAlgebra.ι K (𝒢.inv g) * FreeAlgebra.ι K (𝒢.mul g h hgh))
  /-- `(ii)` `[g][h][h⁻¹] = [gh][h⁻¹]` for `(g, h) ∈ 𝒢₂`. -/
  | mul_comp_inv {g h : G} (hgh : 𝒢.Comp g h) :
      PartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K g * FreeAlgebra.ι K h * FreeAlgebra.ι K (𝒢.inv h))
        (FreeAlgebra.ι K (𝒢.mul g h hgh) * FreeAlgebra.ι K (𝒢.inv h))
  /-- `(iii-left)` `[r(g)][g] = [g]` for `g ∈ G`. -/
  | ran_mul (g : G) :
      PartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K (𝒢.ran g) * FreeAlgebra.ι K g)
        (FreeAlgebra.ι K g)
  /-- `(iii-right)` `[g][d(g)] = [g]` for `g ∈ G`. -/
  | mul_dom (g : G) :
      PartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K g * FreeAlgebra.ι K (𝒢.dom g))
        (FreeAlgebra.ι K g)
  /-- `(iv)` `[g][h] = 0` for `(g, h) ∉ 𝒢₂`. -/
  | mul_not_comp {g h : G} (hgh : ¬ 𝒢.Comp g h) :
      PartialGroupoidRel K 𝒢
        (FreeAlgebra.ι K g * FreeAlgebra.ι K h)
        0
  /-- `(v)` `∑ e ∈ 𝒢₀, [e] = 1`. -/
  | sum_identities :
      PartialGroupoidRel K 𝒢
        (∑ e : 𝒢.identities, FreeAlgebra.ι K e.1)
        1

/-- The partial groupoid algebra `K_{par}(𝒢)`, realized as the universal unital `K`-algebra
generated by `{[g] : g ∈ G}` subject to `PartialGroupoidRel K 𝒢`. -/
def PartialGroupoidAlgebra (K : Type v) [CommRing K] {G : Type u}
    (𝒢 : PartialGroupoid G) [Fintype 𝒢.identities] : Type (max u v) :=
  RingQuot (PartialGroupoidRel K 𝒢)

namespace PartialGroupoidAlgebra

section Basic

variable (K : Type v) [CommRing K] {G : Type u} (𝒢 : PartialGroupoid G) [Fintype 𝒢.identities]

noncomputable instance instRing : Ring (PartialGroupoidAlgebra K 𝒢) :=
  inferInstanceAs (Ring (RingQuot (PartialGroupoidRel K 𝒢)))

noncomputable instance instAlgebra : Algebra K (PartialGroupoidAlgebra K 𝒢) :=
  inferInstanceAs (Algebra K (RingQuot (PartialGroupoidRel K 𝒢)))

private noncomputable abbrev mkHom :
    FreeAlgebra K G →ₐ[K] PartialGroupoidAlgebra K 𝒢 :=
  RingQuot.mkAlgHom K (PartialGroupoidRel K 𝒢)

/-- Canonical generator `[g]` in `PartialGroupoidAlgebra K 𝒢` corresponding to `g : G`. -/
noncomputable def gen (g : G) : PartialGroupoidAlgebra K 𝒢 :=
  mkHom K 𝒢 (FreeAlgebra.ι K g)

lemma gen_inv_mul_comp {g h : G} (hgh : 𝒢.Comp g h) :
    gen K 𝒢 (𝒢.inv g) * gen K 𝒢 g * gen K 𝒢 h =
      gen K 𝒢 (𝒢.inv g) * gen K 𝒢 (𝒢.mul g h hgh) := by
  simp only [gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel K (PartialGroupoidRel.inv_mul_comp hgh)

lemma gen_mul_comp_inv {g h : G} (hgh : 𝒢.Comp g h) :
    gen K 𝒢 g * gen K 𝒢 h * gen K 𝒢 (𝒢.inv h) =
      gen K 𝒢 (𝒢.mul g h hgh) * gen K 𝒢 (𝒢.inv h) := by
  simp only [gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel K (PartialGroupoidRel.mul_comp_inv hgh)

@[simp]
lemma gen_ran_mul (g : G) : gen K 𝒢 (𝒢.ran g) * gen K 𝒢 g = gen K 𝒢 g := by
  simp only [gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel K (PartialGroupoidRel.ran_mul g)

@[simp]
lemma gen_mul_dom (g : G) : gen K 𝒢 g * gen K 𝒢 (𝒢.dom g) = gen K 𝒢 g := by
  simp only [gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel K (PartialGroupoidRel.mul_dom g)

lemma gen_mul_of_not_comp {g h : G} (hgh : ¬ 𝒢.Comp g h) :
    gen K 𝒢 g * gen K 𝒢 h = 0 := by
  simp only [gen, ← map_mul, ← map_zero (mkHom K 𝒢)]
  exact RingQuot.mkAlgHom_rel K (PartialGroupoidRel.mul_not_comp hgh)

@[simp]
lemma sum_gen_identities : ∑ e : 𝒢.identities, gen K 𝒢 e.1 = 1 := by
  simp only [gen, ← map_sum, ← map_one (mkHom K 𝒢)]
  exact RingQuot.mkAlgHom_rel K PartialGroupoidRel.sum_identities

lemma gen_mul_inv_mul (g : G) :
    gen K 𝒢 g * gen K 𝒢 (𝒢.inv g) * gen K 𝒢 g = gen K 𝒢 g := by
  have h1 := gen_inv_mul_comp K 𝒢 (𝒢.comp_inv_self g)
  rw [𝒢.inv_inv, 𝒢.mul_inv_self] at h1
  exact h1.trans (gen_mul_dom K 𝒢 g)

lemma gen_isIdentity_mul_of_ne {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hne : e ≠ f) : gen K 𝒢 e * gen K 𝒢 f = 0 :=
  gen_mul_of_not_comp K 𝒢 fun hc ↦ hne (𝒢.eq_of_isIdentity_comp he hf hc)

/-- The canonical embedding `g ↦ [g]` is a partial groupoid representation of `𝒢` on
`PartialGroupoidAlgebra K 𝒢`. -/
theorem isPartialRep_gen : IsPartialRep 𝒢 (gen K 𝒢) where
  mul_comp_inv _ _ hgh := gen_mul_comp_inv K 𝒢 hgh
  inv_mul_comp _ _ hgh := gen_inv_mul_comp K 𝒢 hgh
  mul_inv_mul := gen_mul_inv_mul K 𝒢
  sum_identities := sum_gen_identities K 𝒢
  mul_of_isIdentity_ne _ _ he hf hne := gen_isIdentity_mul_of_ne K 𝒢 he hf hne

/-- Bundled canonical partial representation `g ↦ [g]` into `PartialGroupoidAlgebra K 𝒢`. -/
noncomputable def partialRepGen : PartialRep 𝒢 (PartialGroupoidAlgebra K 𝒢) :=
  ⟨gen K 𝒢, isPartialRep_gen K 𝒢⟩

end Basic

section UniversalProperty

variable (K : Type v) [CommRing K] {G : Type u} (𝒢 : PartialGroupoid G) [Fintype 𝒢.identities]

/-- Universal property of `PartialGroupoidAlgebra K 𝒢`: any partial representation `π : G → A`
extends uniquely to a unital `K`-algebra homomorphism `K_{par}(𝒢) →ₐ[K] A` sending `[g]` to
`π(g)`. -/
noncomputable def lift {A : Type w} [Ring A] [Algebra K A] (π : G → A)
    (hπ : IsPartialRep 𝒢 π) : PartialGroupoidAlgebra K 𝒢 →ₐ[K] A :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K π, by
      intro x y hrel
      cases hrel with
      | inv_mul_comp hgh =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        exact hπ.inv_mul_comp hgh
      | mul_comp_inv hgh =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        exact hπ.mul_comp_inv hgh
      | ran_mul g =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        exact hπ.ran_mul g
      | mul_dom g =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        exact hπ.mul_dom g
      | mul_not_comp hgh =>
        simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
        exact hπ.mul_eq_zero_of_not_comp hgh
      | sum_identities =>
        simp only [map_sum, map_one, FreeAlgebra.lift_ι_apply]
        exact hπ.sum_identities⟩

@[simp]
lemma lift_gen {A : Type w} [Ring A] [Algebra K A] (π : G → A) (hπ : IsPartialRep 𝒢 π) (g : G) :
    lift K 𝒢 π hπ (gen K 𝒢 g) = π g := by
  change (RingQuot.liftAlgHom K _) (RingQuot.mkAlgHom K (PartialGroupoidRel K 𝒢)
    (FreeAlgebra.ι K g)) = π g
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Two `K`-algebra homomorphisms out of `PartialGroupoidAlgebra K 𝒢` that agree on every
generator `[g]` are equal. -/
@[ext]
theorem algHom_ext {A : Type w} [Ring A] [Algebra K A]
    {φ ψ : PartialGroupoidAlgebra K 𝒢 →ₐ[K] A}
    (h : ∀ g : G, φ (gen K 𝒢 g) = ψ (gen K 𝒢 g)) : φ = ψ := by
  apply RingQuot.ringQuot_ext' (S := K)
  apply FreeAlgebra.hom_ext
  ext g
  exact h g

/-- Restricting a unital `K`-algebra homomorphism `φ : K_{par}(𝒢) →ₐ[K] A` along `g ↦ [g]`
produces a partial groupoid representation. -/
theorem isPartialRep_comp_gen {A : Type w} [Ring A] [Algebra K A]
    (φ : PartialGroupoidAlgebra K 𝒢 →ₐ[K] A) :
    IsPartialRep 𝒢 (fun g ↦ φ (gen K 𝒢 g)) :=
  (isPartialRep_gen K 𝒢).ringHom_comp φ.toRingHom

/-- Bijection between partial groupoid representations of `𝒢` on `A` and unital `K`-algebra
homomorphisms `K_{par}(𝒢) →ₐ[K] A`. -/
noncomputable def partialRepEquivAlgHom (A : Type w) [Ring A] [Algebra K A] :
    PartialRep 𝒢 A ≃ (PartialGroupoidAlgebra K 𝒢 →ₐ[K] A) where
  toFun π := lift K 𝒢 π π.isPartialRep
  invFun φ := ⟨fun g ↦ φ (gen K 𝒢 g), isPartialRep_comp_gen K 𝒢 φ⟩
  left_inv π := by
    ext g
    exact lift_gen K 𝒢 π π.isPartialRep g
  right_inv φ := by
    ext g
    exact lift_gen K 𝒢 (fun x ↦ φ (gen K 𝒢 x)) (isPartialRep_comp_gen K 𝒢 φ) g

end UniversalProperty

section DisjointUnion

private structure CentralIdemCorner {B : Type w} [Ring B] (e : B)
    (he_idem : e * e = e) (he_comm : ∀ b : B, e * b = b * e) where
  val : B
  left_absorb : e * val = val

namespace CentralIdemCorner

variable {B : Type w} [Ring B] {e : B}
  {he_idem : e * e = e} {he_comm : ∀ b : B, e * b = b * e}

@[ext]
private lemma ext {x y : CentralIdemCorner e he_idem he_comm} (h : x.val = y.val) : x = y := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩; cases h; rfl

private instance : Zero (CentralIdemCorner e he_idem he_comm) := ⟨⟨0, mul_zero e⟩⟩

private instance : One (CentralIdemCorner e he_idem he_comm) := ⟨⟨e, he_idem⟩⟩

private instance : Add (CentralIdemCorner e he_idem he_comm) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [mul_add, x.left_absorb, y.left_absorb]⟩⟩

private instance : Neg (CentralIdemCorner e he_idem he_comm) :=
  ⟨fun x ↦ ⟨-x.val, by rw [mul_neg, x.left_absorb]⟩⟩

private instance : Sub (CentralIdemCorner e he_idem he_comm) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [mul_sub, x.left_absorb, y.left_absorb]⟩⟩

private instance : Mul (CentralIdemCorner e he_idem he_comm) :=
  ⟨fun x y ↦ ⟨x.val * y.val, by rw [← _root_.mul_assoc, x.left_absorb]⟩⟩

private instance (K : Type v) [CommRing K] [Algebra K B] :
    SMul K (CentralIdemCorner e he_idem he_comm) :=
  ⟨fun r x ↦ ⟨r • x.val, by rw [mul_smul_comm, x.left_absorb]⟩⟩

private instance : Ring (CentralIdemCorner e he_idem he_comm) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  add_comm a b := by ext; exact add_comm _ _
  nsmul n a := ⟨n • a.val, by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, mul_add, ih, a.left_absorb]⟩
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul n a := ⟨n • a.val, by
    have hnat : ∀ m : ℕ, e * (m • a.val) = m • a.val := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [succ_nsmul, mul_add, ih, a.left_absorb]
    cases n with
    | ofNat m => simpa using hnat m
    | negSucc m =>
      rw [negSucc_zsmul, mul_neg]
      exact congrArg Neg.neg (hnat (m + 1))⟩
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  left_distrib a b c := by ext; exact left_distrib _ _ _
  right_distrib a b c := by ext; exact right_distrib _ _ _
  zero_mul a := by ext; exact zero_mul _
  mul_zero a := by ext; exact mul_zero _
  mul_assoc a b c := by ext; exact _root_.mul_assoc _ _ _
  one_mul a := by ext; exact a.left_absorb
  mul_one a := by
    ext
    change a.val * e = a.val
    rw [← he_comm, a.left_absorb]

private instance (K : Type v) [CommRing K] [Algebra K B] :
    Module K (CentralIdemCorner e he_idem he_comm) where
  one_smul a := by ext; exact one_smul _ _
  mul_smul r s a := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r a b := by ext; exact smul_add _ _ _
  add_smul r s a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

private instance (K : Type v) [CommRing K] [Algebra K B] :
    Algebra K (CentralIdemCorner e he_idem he_comm) where
  algebraMap :=
    { toFun := fun r ↦ ⟨r • e, by rw [mul_smul_comm, he_idem]⟩
      map_one' := by ext; exact one_smul _ _
      map_mul' := fun r s ↦ by
        ext
        change (r * s) • e = (r • e) * (s • e)
        rw [smul_mul_assoc, mul_smul_comm, he_idem, mul_smul]
      map_zero' := by ext; exact zero_smul _ _
      map_add' := fun r s ↦ by ext; exact add_smul _ _ _ }
  commutes' r a := by
    ext
    change (r • e) * a.val = a.val * (r • e)
    rw [smul_mul_assoc, mul_smul_comm, he_comm]
  smul_def' r a := by
    ext
    change r • a.val = (r • e) * a.val
    rw [smul_mul_assoc, a.left_absorb]

end CentralIdemCorner

variable (K : Type v) [CommRing K]

/-- Decomposition of the partial groupoid algebra over a finite disjoint union of partial
groupoids: `K_{par}(∐_{i : ι} 𝒢ᵢ) ≃ₐ[K] ∏_{i : ι} K_{par}(𝒢ᵢ)`. -/
noncomputable def sigmaAlgEquivPi {ι : Type w} [Fintype ι] [DecidableEq ι]
    {G : ι → Type u} (𝒢 : ∀ i, PartialGroupoid (G i))
    [∀ i, Fintype (𝒢 i).identities] [Fintype (PartialGroupoid.sigma 𝒢).identities] :
    PartialGroupoidAlgebra K (PartialGroupoid.sigma 𝒢) ≃ₐ[K]
      ∀ i, PartialGroupoidAlgebra K (𝒢 i) := by
  let 𝒢Sigma := PartialGroupoid.sigma 𝒢
  let B := PartialGroupoidAlgebra K 𝒢Sigma
  let hid_equiv : 𝒢Sigma.identities ≃ ((i : ι) × (𝒢 i).identities) :=
    { toFun := fun e ↦ ⟨e.1.1, ⟨e.1.2, (sigma_isIdentity_iff 𝒢).mp e.2⟩⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, (sigma_isIdentity_iff 𝒢).mpr p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let fwd : B →ₐ[K] ∀ i, PartialGroupoidAlgebra K (𝒢 i) :=
    lift K 𝒢Sigma (fun p ↦ Pi.single p.1 (gen K (𝒢 p.1) p.2))
      { mul_comp_inv := by
          rintro ⟨i, g⟩ ⟨j, h⟩ hgh
          obtain ⟨hij, hgh'⟩ := (sigma_comp_iff 𝒢).mp hgh
          cases hij
          ext k
          simp only [Pi.mul_apply]
          rw [sigma_inv 𝒢]
          by_cases hik : i = k
          · subst hik
            simp only [Pi.single_eq_same]
            have hm : (PartialGroupoid.sigma 𝒢).mul ⟨i, g⟩ ⟨i, h⟩ hgh =
                ⟨i, (𝒢 i).mul g h hgh'⟩ :=
              (PartialGroupoid.sigma 𝒢).mul_eq_of_mul?_eq_some
                (by simp [(𝒢 i).mul?_eq_some hgh']) _
            rw [hm, Pi.single_eq_same]
            exact gen_mul_comp_inv K (𝒢 i) hgh'
          · simp [Pi.single_eq_of_ne (Ne.symm hik)]
        inv_mul_comp := by
          rintro ⟨i, g⟩ ⟨j, h⟩ hgh
          obtain ⟨hij, hgh'⟩ := (sigma_comp_iff 𝒢).mp hgh
          cases hij
          ext k
          simp only [Pi.mul_apply]
          rw [sigma_inv 𝒢]
          by_cases hik : i = k
          · subst hik
            simp only [Pi.single_eq_same]
            have hm : (PartialGroupoid.sigma 𝒢).mul ⟨i, g⟩ ⟨i, h⟩ hgh =
                ⟨i, (𝒢 i).mul g h hgh'⟩ :=
              (PartialGroupoid.sigma 𝒢).mul_eq_of_mul?_eq_some
                (by simp [(𝒢 i).mul?_eq_some hgh']) _
            rw [hm, Pi.single_eq_same]
            exact gen_inv_mul_comp K (𝒢 i) hgh'
          · simp [Pi.single_eq_of_ne (Ne.symm hik)]
        mul_inv_mul := by
          rintro ⟨i, g⟩
          ext k
          simp only [Pi.mul_apply]
          rw [sigma_inv 𝒢]
          by_cases hik : i = k
          · subst hik
            simp only [Pi.single_eq_same]
            exact gen_mul_inv_mul K (𝒢 i) g
          · simp [Pi.single_eq_of_ne (Ne.symm hik)]
        sum_identities := by
          ext k
          rw [Finset.sum_apply, Pi.one_apply]
          have hsum_k :
              (∑ p : (i : ι) × (𝒢 i).identities,
                Pi.single (M := fun j ↦ PartialGroupoidAlgebra K (𝒢 j))
                  p.1 (gen K (𝒢 p.1) p.2.1) k) =
                ∑ c : 𝒢Sigma.identities,
                  Pi.single (M := fun j ↦ PartialGroupoidAlgebra K (𝒢 j))
                    c.1.1 (gen K (𝒢 c.1.1) c.1.2) k := by
            refine Fintype.sum_equiv hid_equiv.symm _ _ fun p ↦ ?_
            rfl
          rw [← hsum_k, Fintype.sum_sigma, Finset.sum_eq_single k]
          · simp only [Pi.single_eq_same]
            exact sum_gen_identities K (𝒢 k)
          · intro i _ hik
            simp [Pi.single_eq_of_ne (Ne.symm hik)]
          · intro hk
            exact False.elim (hk (Finset.mem_univ k))
        mul_of_isIdentity_ne := by
          rintro ⟨i, e⟩ ⟨j, f⟩ he hf hne
          ext k
          by_cases hij : i = j
          · subst hij
            have hef : e ≠ f := fun h ↦ hne (congrArg (Sigma.mk i) h)
            by_cases hik : i = k
            · subst hik
              simp only [Pi.mul_apply, Pi.single_eq_same]
              exact gen_isIdentity_mul_of_ne K (𝒢 i)
                ((sigma_isIdentity_iff 𝒢).mp he) ((sigma_isIdentity_iff 𝒢).mp hf) hef
            · simp [Pi.mul_apply, Pi.single_eq_of_ne (Ne.symm hik)]
          · by_cases hik : i = k
            · subst hik
              simp [Pi.mul_apply, Pi.single_eq_of_ne hij]
            · simp [Pi.mul_apply, Pi.single_eq_of_ne (Ne.symm hik)] }
  let compIdem (i : ι) : B := ∑ e : (𝒢 i).identities, gen K 𝒢Sigma ⟨i, e.1⟩
  have hcompIdem_mul_same (i : ι) (g : G i) :
      compIdem i * gen K 𝒢Sigma ⟨i, g⟩ = gen K 𝒢Sigma ⟨i, g⟩ := by
    dsimp [compIdem]
    rw [Finset.sum_mul, Finset.sum_eq_single ⟨(𝒢 i).ran g, (𝒢 i).isIdentity_ran g⟩]
    · have hran : (⟨i, (𝒢 i).ran g⟩ : Σ j, G j) = 𝒢Sigma.ran ⟨i, g⟩ := (sigma_ran 𝒢 ⟨i, g⟩).symm
      rw [hran]
      exact gen_ran_mul K 𝒢Sigma ⟨i, g⟩
    · intro e _ hne
      apply gen_mul_of_not_comp
      intro hc
      obtain ⟨_, hc'⟩ := (sigma_comp_iff 𝒢).mp hc
      exact hne (Subtype.ext ((𝒢 i).ran_unique e.2 hc'))
    · intro hnr
      exact False.elim (hnr (Finset.mem_univ _))
  have hmul_compIdem_same (i : ι) (g : G i) :
      gen K 𝒢Sigma ⟨i, g⟩ * compIdem i = gen K 𝒢Sigma ⟨i, g⟩ := by
    dsimp [compIdem]
    rw [Finset.mul_sum, Finset.sum_eq_single ⟨(𝒢 i).dom g, (𝒢 i).isIdentity_dom g⟩]
    · have hdom : (⟨i, (𝒢 i).dom g⟩ : Σ j, G j) = 𝒢Sigma.dom ⟨i, g⟩ := (sigma_dom 𝒢 ⟨i, g⟩).symm
      rw [hdom]
      exact gen_mul_dom K 𝒢Sigma ⟨i, g⟩
    · intro e _ hne
      apply gen_mul_of_not_comp
      intro hc
      obtain ⟨_, hc'⟩ := (sigma_comp_iff 𝒢).mp hc
      exact hne (Subtype.ext ((𝒢 i).dom_unique e.2 hc'))
    · intro hnd
      exact False.elim (hnd (Finset.mem_univ _))
  have hcompIdem_mul_ne {i j : ι} (hij : i ≠ j) (g : G j) :
      compIdem i * gen K 𝒢Sigma ⟨j, g⟩ = 0 := by
    dsimp [compIdem]
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro e _
    apply gen_mul_of_not_comp
    intro hc
    obtain ⟨hji, _⟩ := (sigma_comp_iff 𝒢).mp hc
    exact hij hji.symm
  have hmul_compIdem_ne {i j : ι} (hij : i ≠ j) (g : G j) :
      gen K 𝒢Sigma ⟨j, g⟩ * compIdem i = 0 := by
    dsimp [compIdem]
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro e _
    apply gen_mul_of_not_comp
    intro hc
    obtain ⟨hij', _⟩ := (sigma_comp_iff 𝒢).mp hc
    exact hij hij'
  have hcompIdem_idem (i : ι) : compIdem i * compIdem i = compIdem i := by
    conv_lhs => rhs; dsimp [compIdem]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ hcompIdem_mul_same i e.1
  have hcompIdem_comm (i : ι) (b : B) : compIdem i * b = b * compIdem i := by
    have hcomm_gen : ∀ p : Σ j, G j, compIdem i * gen K 𝒢Sigma p = gen K 𝒢Sigma p * compIdem i := by
      rintro ⟨j, g⟩
      by_cases hij : i = j
      · subst hij
        rw [hcompIdem_mul_same, hmul_compIdem_same]
      · rw [hcompIdem_mul_ne hij, hmul_compIdem_ne hij]
    let centralizerSubalg : Subalgebra K B :=
      { carrier := {z : B | compIdem i * z = z * compIdem i}
        mul_mem' := fun {a c} ha hc ↦ by
          change compIdem i * (a * c) = (a * c) * compIdem i
          rw [← _root_.mul_assoc, ha, _root_.mul_assoc, hc, _root_.mul_assoc]
        one_mem' := by
          change compIdem i * 1 = 1 * compIdem i
          rw [mul_one, one_mul]
        add_mem' := fun {a c} ha hc ↦ by
          change compIdem i * (a + c) = (a + c) * compIdem i
          rw [mul_add, add_mul, ha, hc]
        zero_mem' := by
          change compIdem i * 0 = 0 * compIdem i
          rw [mul_zero, zero_mul]
        algebraMap_mem' := fun r ↦ by
          change compIdem i * algebraMap K B r = algebraMap K B r * compIdem i
          rw [Algebra.commutes] }
    let liftCentral : FreeAlgebra K (Σ j, G j) →ₐ[K] centralizerSubalg :=
      FreeAlgebra.lift K fun p ↦ ⟨gen K 𝒢Sigma p, hcomm_gen p⟩
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (PartialGroupoidRel K 𝒢Sigma) b
    have hx : (liftCentral x).1 = RingQuot.mkAlgHom K (PartialGroupoidRel K 𝒢Sigma) x := by
      have hcomp_eq :
          (Subalgebra.val centralizerSubalg).comp liftCentral =
            RingQuot.mkAlgHom K (PartialGroupoidRel K 𝒢Sigma) := by
        apply FreeAlgebra.hom_ext
        ext p
        simp only [AlgHom.comp_apply, Function.comp_apply, Subalgebra.coe_val, liftCentral,
          FreeAlgebra.lift_ι_apply]
        rfl
      exact DFunLike.congr_fun hcomp_eq x
    rw [← hx]
    exact (liftCentral x).2
  have hcompIdem_orth {i j : ι} (hij : i ≠ j) : compIdem i * compIdem j = 0 := by
    conv_lhs => rhs; dsimp [compIdem]
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro e _
    exact hcompIdem_mul_ne hij e.1
  have hcompIdem_sum : ∑ i : ι, compIdem i = 1 := by
    dsimp [compIdem]
    rw [← Fintype.sum_sigma (f := fun p : (i : ι) × (𝒢 i).identities ↦ gen K 𝒢Sigma ⟨p.1, p.2.1⟩)]
    have hcomp_sum :
        (∑ p : (i : ι) × (𝒢 i).identities, gen K 𝒢Sigma ⟨p.1, p.2.1⟩) =
          ∑ e : 𝒢Sigma.identities, gen K 𝒢Sigma e.1 := by
      refine Fintype.sum_equiv hid_equiv.symm _ _ fun p ↦ ?_
      rfl
    rw [hcomp_sum]
    exact sum_gen_identities K 𝒢Sigma
  have hsum_corner_val : ∀ {α : Type u} (i : ι) (s : Finset α)
      (f : α → CentralIdemCorner (compIdem i) (hcompIdem_idem i) (hcompIdem_comm i)),
      (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := by
    classical
    intro α i s f
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (congrArg (fun z ↦ (f a).val + z) ih)
  have hinv_sigma : ∀ (j : ι) (x : G j), 𝒢Sigma.inv ⟨j, x⟩ = ⟨j, (𝒢 j).inv x⟩ := fun j x ↦
    sigma_inv 𝒢 ⟨j, x⟩
  let compHom (i : ι) : PartialGroupoidAlgebra K (𝒢 i) →ₐ[K]
      CentralIdemCorner (compIdem i) (hcompIdem_idem i) (hcompIdem_comm i) :=
    lift K (𝒢 i)
      (fun g ↦ ⟨gen K 𝒢Sigma ⟨i, g⟩, hcompIdem_mul_same i g⟩)
      { mul_comp_inv := by
          intro g h hgh
          ext
          have hgh' : 𝒢Sigma.Comp ⟨i, g⟩ ⟨i, h⟩ := (sigma_comp_iff 𝒢).mpr ⟨rfl, hgh⟩
          have hm : 𝒢Sigma.mul ⟨i, g⟩ ⟨i, h⟩ hgh' = ⟨i, (𝒢 i).mul g h hgh⟩ :=
            𝒢Sigma.mul_eq_of_mul?_eq_some (by simp [𝒢Sigma, (𝒢 i).mul?_eq_some hgh]) _
          change gen K 𝒢Sigma ⟨i, g⟩ * gen K 𝒢Sigma ⟨i, h⟩ * gen K 𝒢Sigma ⟨i, (𝒢 i).inv h⟩ =
            gen K 𝒢Sigma ⟨i, (𝒢 i).mul g h hgh⟩ * gen K 𝒢Sigma ⟨i, (𝒢 i).inv h⟩
          rw [← hinv_sigma, ← hm]
          exact gen_mul_comp_inv K 𝒢Sigma hgh'
        inv_mul_comp := by
          intro g h hgh
          ext
          have hgh' : 𝒢Sigma.Comp ⟨i, g⟩ ⟨i, h⟩ := (sigma_comp_iff 𝒢).mpr ⟨rfl, hgh⟩
          have hm : 𝒢Sigma.mul ⟨i, g⟩ ⟨i, h⟩ hgh' = ⟨i, (𝒢 i).mul g h hgh⟩ :=
            𝒢Sigma.mul_eq_of_mul?_eq_some (by simp [𝒢Sigma, (𝒢 i).mul?_eq_some hgh]) _
          change gen K 𝒢Sigma ⟨i, (𝒢 i).inv g⟩ * gen K 𝒢Sigma ⟨i, g⟩ * gen K 𝒢Sigma ⟨i, h⟩ =
            gen K 𝒢Sigma ⟨i, (𝒢 i).inv g⟩ * gen K 𝒢Sigma ⟨i, (𝒢 i).mul g h hgh⟩
          rw [← hinv_sigma, ← hm]
          exact gen_inv_mul_comp K 𝒢Sigma hgh'
        mul_inv_mul := by
          intro g
          ext
          change gen K 𝒢Sigma ⟨i, g⟩ * gen K 𝒢Sigma ⟨i, (𝒢 i).inv g⟩ * gen K 𝒢Sigma ⟨i, g⟩ =
            gen K 𝒢Sigma ⟨i, g⟩
          rw [← hinv_sigma]
          exact gen_mul_inv_mul K 𝒢Sigma ⟨i, g⟩
        sum_identities := by
          ext
          rw [hsum_corner_val i Finset.univ]
          rfl
        mul_of_isIdentity_ne := by
          intro e f he hf hne
          ext
          exact gen_isIdentity_mul_of_ne K 𝒢Sigma
            ((sigma_isIdentity_iff 𝒢).mpr he) ((sigma_isIdentity_iff 𝒢).mpr hf)
            (fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2)) }
  let rev : (∀ i, PartialGroupoidAlgebra K (𝒢 i)) →ₐ[K] B :=
    { toFun := fun f ↦ ∑ i : ι, (compHom i (f i)).val
      map_one' := by
        simp only [Pi.one_apply, map_one]
        exact hcompIdem_sum
      map_mul' := fun f₁ f₂ ↦ by
        simp only [Pi.mul_apply, map_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rfl
        · intro j _ hji
          have h1 := (compHom i (f₁ i)).left_absorb
          have h2 := (compHom j (f₂ j)).left_absorb
          calc (compHom i (f₁ i)).val * (compHom j (f₂ j)).val
              = (compIdem i * (compHom i (f₁ i)).val) *
                  (compIdem j * (compHom j (f₂ j)).val) := by rw [h1, h2]
            _ = (compHom i (f₁ i)).val * (compIdem i * compIdem j) *
                  (compHom j (f₂ j)).val := by
                rw [hcompIdem_comm i (compHom i (f₁ i)).val]
                simp only [_root_.mul_assoc]
            _ = 0 := by rw [hcompIdem_orth (Ne.symm hji), mul_zero, zero_mul]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      map_zero' := by
        have hz : ∀ i, (compHom i 0).val = 0 := fun i ↦
          congrArg CentralIdemCorner.val (map_zero (compHom i))
        simp only [Pi.zero_apply, hz, Finset.sum_const_zero]
      map_add' := fun f₁ f₂ ↦ by
        simp only [Pi.add_apply, map_add]
        exact Finset.sum_add_distrib
      commutes' := fun r ↦ by
        have h1 : ∀ i, (compHom i 1).val = compIdem i := fun i ↦
          congrArg CentralIdemCorner.val (map_one (compHom i))
        have hs : ∀ i, (compHom i (r • 1)).val = r • (compHom i 1).val := fun i ↦
          congrArg CentralIdemCorner.val (map_smul (compHom i) r 1)
        simp only [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, hs, h1, ← Finset.smul_sum,
          hcompIdem_sum] }
  have hfwd_gen (p : (j : ι) × G j) :
      fwd (gen K 𝒢Sigma p) = Pi.single p.1 (gen K (𝒢 p.1) p.2) :=
    lift_gen _ _ _ _ p
  have hcompHom_gen (i : ι) (g : G i) :
      (compHom i (gen K (𝒢 i) g)).val = gen K 𝒢Sigma ⟨i, g⟩ :=
    congrArg CentralIdemCorner.val (lift_gen _ _ _ _ g)
  have hfwd_compIdem (j : ι) :
      fwd (compIdem j) = Pi.single j (1 : PartialGroupoidAlgebra K (𝒢 j)) := by
    dsimp [compIdem]
    rw [map_sum]
    ext k
    rw [Finset.sum_apply]
    by_cases hjk : j = k
    · subst hjk
      simp only [Pi.single_eq_same, hfwd_gen]
      exact sum_gen_identities K (𝒢 j)
    · simp only [Pi.single_eq_of_ne (Ne.symm hjk), hfwd_gen]
      apply Finset.sum_eq_zero
      intro e _
      rfl
  refine AlgEquiv.ofAlgHom fwd rev ?_ ?_
  · ext f i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    have hrev_f : rev f = ∑ j : ι, (compHom j (f j)).val := rfl
    rw [hrev_f, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · let diagHom : PartialGroupoidAlgebra K (𝒢 i) →ₐ[K] PartialGroupoidAlgebra K (𝒢 i) :=
        { toFun := fun x ↦ fwd (compHom i x).val i
          map_one' := by
            have h1 : (compHom i 1).val = compIdem i :=
              congrArg CentralIdemCorner.val (map_one (compHom i))
            rw [h1, hfwd_compIdem, Pi.single_eq_same]
          map_mul' := fun x y ↦ by
            have hm : (compHom i (x * y)).val = (compHom i x).val * (compHom i y).val :=
              congrArg CentralIdemCorner.val (map_mul (compHom i) x y)
            rw [hm, map_mul, Pi.mul_apply]
          map_zero' := by
            have hz : (compHom i 0).val = 0 :=
              congrArg CentralIdemCorner.val (map_zero (compHom i))
            rw [hz, map_zero, Pi.zero_apply]
          map_add' := fun x y ↦ by
            have ha : (compHom i (x + y)).val = (compHom i x).val + (compHom i y).val :=
              congrArg CentralIdemCorner.val (map_add (compHom i) x y)
            rw [ha, map_add, Pi.add_apply]
          commutes' := fun r ↦ by
            rw [Algebra.algebraMap_eq_smul_one]
            have h1 : (compHom i 1).val = compIdem i :=
              congrArg CentralIdemCorner.val (map_one (compHom i))
            have hs : (compHom i (r • 1)).val = r • (compHom i 1).val :=
              congrArg CentralIdemCorner.val (map_smul (compHom i) r 1)
            rw [hs, h1, map_smul, Pi.smul_apply, hfwd_compIdem, Pi.single_eq_same,
              ← Algebra.algebraMap_eq_smul_one] }
      have hdiag : diagHom = AlgHom.id K (PartialGroupoidAlgebra K (𝒢 i)) := by
        apply algHom_ext
        intro g
        change fwd (compHom i (gen K (𝒢 i) g)).val i = gen K (𝒢 i) g
        rw [hcompHom_gen, hfwd_gen, Pi.single_eq_same]
      exact DFunLike.congr_fun hdiag (f i)
    · intro j _ hji
      have habs := congrArg (fun b : B ↦ fwd b i) (compHom j (f j)).left_absorb
      rw [map_mul, Pi.mul_apply, hfwd_compIdem, Pi.single_eq_of_ne (Ne.symm hji), zero_mul] at habs
      exact habs.symm
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · ext ⟨j, g⟩
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    change ∑ i : ι, (compHom i (fwd (gen K 𝒢Sigma ⟨j, g⟩) i)).val = gen K 𝒢Sigma ⟨j, g⟩
    rw [hfwd_gen, Finset.sum_eq_single j]
    · dsimp only
      rw [Pi.single_eq_same, hcompHom_gen]
    · intro i _ hij
      dsimp only
      rw [Pi.single_eq_of_ne hij]
      exact congrArg CentralIdemCorner.val (map_zero (compHom i))
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))

/-- Binary disjoint-union decomposition:
`K_{par}(𝒢₁ ⊔ 𝒢₂) ≃ₐ[K] K_{par}(𝒢₁) × K_{par}(𝒢₂)`. -/
noncomputable def sigmaAlgEquivProd {G₁ G₂ : Type u}
    (𝒢₁ : PartialGroupoid G₁) (𝒢₂ : PartialGroupoid G₂)
    [Fintype 𝒢₁.identities] [Fintype 𝒢₂.identities]
    [Fintype (PartialGroupoid.sigma
      (@Bool.rec (fun b ↦ PartialGroupoid (Bool.rec G₁ G₂ b)) 𝒢₁ 𝒢₂)).identities] :
    PartialGroupoidAlgebra K
        (PartialGroupoid.sigma
          (@Bool.rec (fun b ↦ PartialGroupoid (Bool.rec G₁ G₂ b)) 𝒢₁ 𝒢₂)) ≃ₐ[K]
      PartialGroupoidAlgebra K 𝒢₁ × PartialGroupoidAlgebra K 𝒢₂ :=
  let _ : ∀ b : Bool,
      Fintype (@Bool.rec (fun b ↦ PartialGroupoid (Bool.rec G₁ G₂ b)) 𝒢₁ 𝒢₂ b).identities :=
    fun b ↦ match b with | false => ‹Fintype 𝒢₁.identities› | true => ‹Fintype 𝒢₂.identities›
  (sigmaAlgEquivPi K (@Bool.rec (fun b ↦ PartialGroupoid (Bool.rec G₁ G₂ b)) 𝒢₁ 𝒢₂)).trans
    { toFun := fun f ↦ (f false, f true)
      invFun := fun p b ↦ match b with | false => p.1 | true => p.2
      left_inv := fun f ↦ by ext b; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

end DisjointUnion

end PartialGroupoidAlgebra

end Papers.arxiv_2304_00191
