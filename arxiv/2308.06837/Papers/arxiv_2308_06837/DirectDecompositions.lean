module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, Anton A. Klyachko, "The
   centre of a finitely generated strongly verbally closed group is almost always pure",
   arXiv:2308.06837 (v1), https://arxiv.org/abs/2308.06837v1, DOI:
   https://doi.org/10.1093/qmath/haae038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2308_06837.Basic
public import Papers.arxiv_2308_06837.MainTheorem

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group

/-!
# Direct Decompositions, Oger's Equivalence, and Corollary 1

Formalizes the direct-decomposition theory, Oger's equivalence between the maximality condition
for direct factors and finite indecomposable decompositions for groups with finitely generated
abelianization, and Corollary 1 from Section 1 of Denissov–Klyachko (`arXiv:2308.06837v1`).

## Main declarations

* `Papers.arxiv_2308_06837.IsIndecomposable`
* `Papers.arxiv_2308_06837.IsInternalDirectProduct`
* `Papers.arxiv_2308_06837.HasFiniteIndecomposableDecomp`
* `Papers.arxiv_2308_06837.SatisfiesMaxCondDirectFactors`
* `Papers.arxiv_2308_06837.IsInternalDirectProduct.mulEquivPi`
* `Papers.arxiv_2308_06837.IsInternalDirectProduct.proj`
* `Papers.arxiv_2308_06837.centralQuotient_decomp_of_isInfinitelyDecomposable`
* `Papers.arxiv_2308_06837.bounded_direct_factors_of_fg_commGroup`
* `Papers.arxiv_2308_06837.bounded_direct_factors_of_fg_abelianization`
* `Papers.arxiv_2308_06837.satisfiesMaxCondDirectFactors_iff_hasFiniteIndecomposableDecomp`
* `Papers.arxiv_2308_06837.satisfiesMaxCondDirectFactors_of_isSolvable_fg`
* `Papers.arxiv_2308_06837.corollary1_maxCond`
* `Papers.arxiv_2308_06837.corollary1_finiteIndecomposable`
* `Papers.arxiv_2308_06837.corollary1_solvable`

## Source correspondence

* `SVC-CE-E.TEX` (`arXiv:2308.06837v1`, Section 1):
  - Central quotient observation: `centralQuotient_decomp_of_isInfinitelyDecomposable`.
  - Oger's equivalence (finite indecomposable decomposition iff maximality condition for direct
    factors when the commutator quotient is finitely generated):
    `satisfiesMaxCondDirectFactors_iff_hasFiniteIndecomposableDecomp`.
  - Corollary 1: `corollary1_maxCond`, `corollary1_finiteIndecomposable`, and
    `corollary1_solvable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06837

universe u v

/-! ### 1. Definitions and Basic Direct-Product API -/

/-- A group `G` is *indecomposable* if it is nontrivial and its only direct factors are `⊥` and
`⊤`. -/
def IsIndecomposable (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ A : Subgroup G, IsDirectFactor A → A = ⊥ ∨ A = ⊤

theorem isIndecomposable_iff {G : Type*} [Group G] :
    IsIndecomposable G ↔
      Nontrivial G ∧ ∀ A : Subgroup G, IsDirectFactor A → A = ⊥ ∨ A = ⊤ :=
  Iff.rfl

/-- A family `K : Fin n → Subgroup G` gives an *internal direct product* decomposition of `G` if
the factors pairwise commute, generate `G`, and each factor meets the join of the remaining
factors trivially. -/
def IsInternalDirectProduct {G : Type*} [Group G] (n : ℕ) (K : Fin n → Subgroup G) : Prop :=
  IsCommutingSubgroupProduct n K ∧ ∀ i : Fin n, K i ⊓ (⨆ j : {j : Fin n // j ≠ i}, K j.1) = ⊥

theorem isInternalDirectProduct_iff {G : Type*} [Group G] {n : ℕ} {K : Fin n → Subgroup G} :
    IsInternalDirectProduct n K ↔
      IsCommutingSubgroupProduct n K ∧
        ∀ i : Fin n, K i ⊓ (⨆ j : {j : Fin n // j ≠ i}, K j.1) = ⊥ :=
  Iff.rfl

/-- A group `G` admits a *finite indecomposable decomposition* if it is an internal direct product
of finitely many indecomposable subgroups. -/
def HasFiniteIndecomposableDecomp (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (K : Fin n → Subgroup G),
    IsInternalDirectProduct n K ∧ ∀ i : Fin n, IsIndecomposable (K i)

theorem hasFiniteIndecomposableDecomp_iff {G : Type*} [Group G] :
    HasFiniteIndecomposableDecomp G ↔
      ∃ (n : ℕ) (K : Fin n → Subgroup G),
        IsInternalDirectProduct n K ∧ ∀ i : Fin n, IsIndecomposable (K i) :=
  Iff.rfl

/-- A group `G` satisfies the *maximality condition for direct factors* if every ascending chain
of direct factors of `G` stabilizes. -/
def SatisfiesMaxCondDirectFactors (G : Type*) [Group G] : Prop :=
  ∀ f : ℕ → Subgroup G, (∀ k, IsDirectFactor (f k)) → Monotone f →
    ∃ N, ∀ k ≥ N, f k = f N

theorem satisfiesMaxCondDirectFactors_iff {G : Type*} [Group G] :
    SatisfiesMaxCondDirectFactors G ↔
      ∀ f : ℕ → Subgroup G, (∀ k, IsDirectFactor (f k)) → Monotone f →
        ∃ N, ∀ k ≥ N, f k = f N :=
  Iff.rfl

private theorem exists_mul_of_mem_sup_of_commute {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) {x : G} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  have hcl : x ∈ Subgroup.closure ((A : Set G) ∪ (B : Set G)) := by
    rwa [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  clear hx
  induction hcl using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hyA | hyB
    · exact ⟨y, hyA, 1, B.one_mem, mul_one y⟩
    · exact ⟨1, A.one_mem, y, hyB, one_mul y⟩
  | one => exact ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := ihu
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := ihv
    refine ⟨a₁ * a₂, A.mul_mem ha₁ ha₂, b₁ * b₂, B.mul_mem hb₁ hb₂, ?_⟩
    have hc : Commute b₁ a₂ := (hcomm a₂ ha₂ b₁ hb₁).symm
    calc
      a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
      _ = a₁ * (b₁ * a₂) * b₂ := by rw [hc.eq]
      _ = (a₁ * b₁) * (a₂ * b₂) := by group
  | inv u _ ihu =>
    obtain ⟨a, ha, b, hb, rfl⟩ := ihu
    refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
    rw [(hcomm a ha b hb).inv_left.inv_right.eq, ← mul_inv_rev]

private theorem commute_of_mem_iSup {G : Type*} [Group G] {ι : Type*} {K : ι → Subgroup G}
    {x : G} (hcomm : ∀ j, ∀ y ∈ K j, Commute x y) {z : G} (hz : z ∈ ⨆ j, K j) :
    Commute x z := by
  have hz' : z ∈ Subgroup.closure (⋃ j, (K j : Set G)) := by
    rw [Subgroup.closure_iUnion]
    simpa only [Subgroup.closure_eq] using hz
  clear hz
  induction hz' using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact hcomm j y hj
  | one => exact Commute.one_right x
  | mul _ _ _ _ ihu ihv => exact ihu.mul_right ihv
  | inv _ _ ihu => exact ihu.inv_right

private theorem list_prod_commute {G : Type*} [Group G] {ι : Type*} {x : G} {f : ι → G} :
    ∀ {l : List ι}, (∀ j ∈ l, Commute x (f j)) → Commute x (l.map f).prod
  | [], _ => Commute.one_right x
  | a :: _, h =>
    (h a List.mem_cons_self).mul_right
      (list_prod_commute fun j hj ↦ h j (List.mem_cons_of_mem a hj))

private theorem list_prod_mul {G : Type*} [Group G] {ι : Type*} {a b : ι → G} :
    ∀ {l : List ι}, l.Nodup → (∀ i ∈ l, ∀ j ∈ l, i ≠ j → Commute (b i) (a j)) →
      (l.map fun i ↦ a i * b i).prod = (l.map a).prod * (l.map b).prod
  | [], _, _ => by simp
  | x :: t, hl, hc => by
    rw [List.nodup_cons] at hl
    have ih := list_prod_mul hl.2 fun i hi j hj hij ↦
      hc i (List.mem_cons_of_mem x hi) j (List.mem_cons_of_mem x hj) hij
    have hcx : Commute (b x) (t.map a).prod :=
      list_prod_commute fun j hj ↦
        hc x List.mem_cons_self j (List.mem_cons_of_mem x hj) (fun h ↦ hl.1 (h ▸ hj))
    simp only [List.map_cons, List.prod_cons, ih]
    calc
      a x * b x * ((t.map a).prod * (t.map b).prod)
        = a x * (b x * (t.map a).prod) * (t.map b).prod := by group
      _ = a x * ((t.map a).prod * b x) * (t.map b).prod := by rw [hcx.eq]
      _ = a x * (t.map a).prod * (b x * (t.map b).prod) := by group

private theorem list_prod_eq_one {G : Type*} [Group G] {ι : Type*} {f : ι → G} :
    ∀ {l : List ι}, (∀ j ∈ l, f j = 1) → (l.map f).prod = 1
  | [], _ => rfl
  | a :: _, h => by
    simp [h a List.mem_cons_self, list_prod_eq_one fun j hj ↦ h j (List.mem_cons_of_mem a hj)]

private theorem list_prod_mulSingle {G : Type*} [Group G] {ι : Type*} {f : ι → G} {i : ι} :
    ∀ {l : List ι}, l.Nodup → i ∈ l → (∀ j ∈ l, j ≠ i → f j = 1) → (l.map f).prod = f i
  | [], _, hi, _ => (List.not_mem_nil hi).elim
  | a :: t, hl, hi, h0 => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hit
    · rw [list_prod_eq_one fun j hj ↦ h0 j (List.mem_cons_of_mem i hj) (fun h ↦ hl.1 (h ▸ hj)),
        mul_one]
    · have hne : a ≠ i := fun h ↦ hl.1 (h ▸ hit)
      rw [h0 a List.mem_cons_self hne, one_mul]
      exact list_prod_mulSingle hl.2 hit fun j hj ↦ h0 j (List.mem_cons_of_mem a hj)

private theorem list_prod_extract {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
    {f : ι → G} {i : ι} :
    ∀ {l : List ι}, l.Nodup → i ∈ l → (∀ j ∈ l, j ≠ i → Commute (f j) (f i)) →
      (l.map f).prod = f i * ((l.erase i).map f).prod
  | [], _, hi, _ => (List.not_mem_nil hi).elim
  | a :: t, hl, hi, hc => by
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hi with rfl | hit
    · simp [List.erase_cons_head]
    · have hne : a ≠ i := fun h ↦ hl.1 (h ▸ hit)
      have ih := list_prod_extract hl.2 hit fun j hj ↦ hc j (List.mem_cons_of_mem a hj)
      have hca : Commute (f a) (f i) := hc a List.mem_cons_self hne
      have hbeq : ¬ ((a == i) = true) := by simp [hne]
      rw [List.erase_cons_tail (h := hbeq)]
      simp only [List.map_cons, List.prod_cons, ih]
      rw [← mul_assoc, hca.eq, mul_assoc]

/-- A complementary subgroup of a direct factor is itself a direct factor. -/
theorem isDirectFactor_of_complement {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b) (hinf : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) :
    IsDirectFactor B :=
  isDirectFactor_iff.mpr
    ⟨A, fun b hb a ha ↦ (hcomm a ha b hb).symm, by rwa [inf_comm], by rwa [sup_comm]⟩

/-- Transport of `IsDirectFactor` along a group isomorphism. -/
theorem IsDirectFactor.map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {A : Subgroup G} (hA : IsDirectFactor A) :
    IsDirectFactor (A.map e.toMonoidHom) := by
  obtain ⟨B, hcomm, hinf, hsup⟩ := isDirectFactor_iff.mp hA
  refine isDirectFactor_iff.mpr ⟨B.map e.toMonoidHom, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hcomm a ha b hb).map e.toMonoidHom
  · ext y
    simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_bot]
    refine ⟨?_, fun hy ↦ hy ▸ ⟨⟨1, A.one_mem, map_one e⟩, ⟨1, B.one_mem, map_one e⟩⟩⟩
    rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    obtain rfl : b = a := e.injective hab
    have hm : b ∈ A ⊓ B := ⟨ha, hb⟩
    rw [hinf, Subgroup.mem_bot] at hm
    simp [hm]
  · rw [eq_top_iff]
    intro y _
    obtain ⟨a, ha, b, hb, hab⟩ :=
      exists_mul_of_mem_sup_of_commute hcomm (hsup ▸ Subgroup.mem_top (e.symm y))
    have hy : y = e a * e b := by rw [← map_mul, hab, e.apply_symm_apply]
    rw [hy]
    exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem _ ha) (Subgroup.mem_map_of_mem _ hb)

/-- Transport of `IsIndecomposable` along a group isomorphism. -/
theorem IsIndecomposable.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsIndecomposable G) : IsIndecomposable H := by
  obtain ⟨hnt, hfac⟩ := isIndecomposable_iff.mp hG
  refine isIndecomposable_iff.mpr ⟨e.injective.nontrivial, fun A hA ↦ ?_⟩
  rcases hfac _ (hA.map_mulEquiv e.symm) with hbot | htop
  · left
    ext y
    simp only [Subgroup.mem_bot]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ A.one_mem⟩
    have hm : e.symm y ∈ A.map e.symm.toMonoidHom := Subgroup.mem_map_of_mem _ hy
    rw [hbot, Subgroup.mem_bot] at hm
    simpa using congrArg e hm
  · right
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp (htop ▸ Subgroup.mem_top (e.symm y))
    exact e.symm.injective hae ▸ ha

/-- An internal direct product `K : Fin n → Subgroup G` induces a group isomorphism
`G ≃* ∀ i : Fin n, K i`. -/
noncomputable def IsInternalDirectProduct.mulEquivPi {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) :
    G ≃* ∀ i : Fin n, K i := by
  have hcomm : ∀ i j : Fin n, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Commute x y :=
    (isCommutingSubgroupProduct_iff.mp (isInternalDirectProduct_iff.mp hK).1).1
  have htop : (⨆ i, K i) = ⊤ :=
    (isCommutingSubgroupProduct_iff.mp (isInternalDirectProduct_iff.mp hK).1).2
  have hdisj : ∀ i : Fin n, K i ⊓ (⨆ j : {j : Fin n // j ≠ i}, K j.1) = ⊥ :=
    (isInternalDirectProduct_iff.mp hK).2
  let mulHom : (∀ i : Fin n, K i) →* G :=
    { toFun := fun f ↦ ((List.finRange n).map fun i ↦ (f i : G)).prod
      map_one' := list_prod_eq_one fun _ _ ↦ rfl
      map_mul' := fun f g ↦
        list_prod_mul (List.nodup_finRange n) fun i _ j _ hij ↦
          hcomm i j hij _ (g i).2 _ (f j).2 }
  have hmulSingle : ∀ (i : Fin n) (x : K i), mulHom (Pi.mulSingle i x) = (x : G) := fun i x ↦ by
    have h := list_prod_mulSingle
      (f := fun j : Fin n ↦ ((Pi.mulSingle (M := fun l ↦ K l) i x j : K j) : G))
      (List.nodup_finRange n) (List.mem_finRange i) fun j _ hji ↦ by
        simp [Pi.mulSingle_eq_of_ne hji]
    simpa [mulHom] using h
  have hbij : Function.Bijective mulHom := by
    refine ⟨fun f g hfg ↦ ?_, fun x ↦ ?_⟩
    · have hker : mulHom (f⁻¹ * g) = 1 := by rw [map_mul, map_inv, hfg, inv_mul_cancel]
      funext i
      let h := f⁻¹ * g
      have hsplit :
          mulHom h = (h i : G) * (((List.finRange n).erase i).map fun j ↦ (h j : G)).prod :=
        list_prod_extract (List.nodup_finRange n) (List.mem_finRange i) fun j _ hji ↦
          hcomm j i hji _ (h j).2 _ (h i).2
      rw [hker] at hsplit
      have hrest : (((List.finRange n).erase i).map fun j ↦ (h j : G)).prod⁻¹ ∈
          ⨆ j : {j : Fin n // j ≠ i}, K j.1 := by
        apply Subgroup.inv_mem
        apply Subgroup.list_prod_mem
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        have hji : j ≠ i := ((List.nodup_finRange n).mem_erase_iff.mp hj).1
        exact Subgroup.mem_iSup_of_mem ⟨j, hji⟩ (h j).2
      have hm : (h i : G) ∈ K i ⊓ (⨆ j : {j : Fin n // j ≠ i}, K j.1) :=
        ⟨(h i).2, eq_inv_of_mul_eq_one_left hsplit.symm ▸ hrest⟩
      rw [hdisj i, Subgroup.mem_bot] at hm
      exact inv_mul_eq_one.mp (Subtype.ext hm)
    · have hle : (⊤ : Subgroup G) ≤ mulHom.range :=
        htop ▸ iSup_le fun i y hy ↦ ⟨Pi.mulSingle i ⟨y, hy⟩, hmulSingle i ⟨y, hy⟩⟩
      exact hle trivial
  exact (MulEquiv.ofBijective mulHom hbij).symm

theorem IsInternalDirectProduct.mulEquivPi_symm_apply {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (f : ∀ i : Fin n, K i) :
    hK.mulEquivPi.symm f = ((List.finRange n).map fun i ↦ (f i : G)).prod := by
  unfold mulEquivPi
  rfl

@[simp]
theorem IsInternalDirectProduct.mulEquivPi_symm_mulSingle {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n) (x : K i) :
    hK.mulEquivPi.symm (Pi.mulSingle i x) = (x : G) := by
  rw [hK.mulEquivPi_symm_apply]
  have h := list_prod_mulSingle
    (f := fun j : Fin n ↦ ((Pi.mulSingle (M := fun l ↦ K l) i x j : K j) : G))
    (List.nodup_finRange n) (List.mem_finRange i) fun j _ hji ↦ by
      simp [Pi.mulSingle_eq_of_ne hji]
  simpa using h

@[simp]
theorem IsInternalDirectProduct.mulEquivPi_apply_mem {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n) (x : K i) :
    hK.mulEquivPi (x : G) = Pi.mulSingle i x :=
  hK.mulEquivPi.symm.injective (by simp)

/-- The projection endomorphism of `G` onto the `i`-th factor `K i` of an internal direct product.
-/
noncomputable def IsInternalDirectProduct.proj {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n) : G →* G :=
  (K i).subtype.comp ((Pi.evalMonoidHom (fun j ↦ K j) i).comp hK.mulEquivPi.toMonoidHom)

theorem IsInternalDirectProduct.proj_mem {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n) (g : G) :
    hK.proj i g ∈ K i :=
  (hK.mulEquivPi g i).2

theorem IsInternalDirectProduct.proj_self {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n)
    {x : G} (hx : x ∈ K i) : hK.proj i x = x := by
  have h := congrFun (hK.mulEquivPi_apply_mem i ⟨x, hx⟩) i
  simpa [proj] using congrArg Subtype.val h

theorem IsInternalDirectProduct.proj_of_ne {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) {i j : Fin n} (hij : i ≠ j)
    {y : G} (hy : y ∈ K j) : hK.proj i y = 1 := by
  have h := congrFun (hK.mulEquivPi_apply_mem j ⟨y, hy⟩) i
  simpa [proj, Pi.mulSingle_eq_of_ne hij] using congrArg Subtype.val h

theorem IsInternalDirectProduct.prod_proj {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (g : G) :
    ((List.finRange n).map fun i ↦ hK.proj i g).prod = g := by
  have h := hK.mulEquivPi_symm_apply (hK.mulEquivPi g)
  rw [hK.mulEquivPi.symm_apply_apply] at h
  exact h.symm

/-- The complementary projection endomorphism of `G` onto `⨆ j ≠ i, K j`. -/
noncomputable def IsInternalDirectProduct.projCompl {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n) : G →* G :=
  let killI : (∀ j : Fin n, K j) →* (∀ j : Fin n, K j) :=
    { toFun := fun f j ↦ if j = i then 1 else f j
      map_one' := by funext j; split_ifs <;> rfl
      map_mul' := fun f g ↦ by funext j; by_cases h : j = i <;> simp [h] }
  hK.mulEquivPi.symm.toMonoidHom.comp (killI.comp hK.mulEquivPi.toMonoidHom)

theorem IsInternalDirectProduct.projCompl_mem {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n) (g : G) :
    hK.projCompl i g ∈ ⨆ j : {j : Fin n // j ≠ i}, K j.1 := by
  let f : ∀ j : Fin n, K j := fun j ↦ if j = i then 1 else hK.mulEquivPi g j
  change hK.mulEquivPi.symm f ∈ _
  rw [hK.mulEquivPi_symm_apply]
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  by_cases hji : j = i
  · simp [f, hji]
  · simp only [f, hji, ↓reduceIte]
    exact Subgroup.mem_iSup_of_mem ⟨j, hji⟩ (hK.mulEquivPi g j).2

theorem IsInternalDirectProduct.proj_mul_projCompl {G : Type*} [Group G] {n : ℕ}
    {K : Fin n → Subgroup G} (hK : IsInternalDirectProduct n K) (i : Fin n) (g : G) :
    hK.proj i g * hK.projCompl i g = g := by
  let f₁ : ∀ j : Fin n, K j := Pi.mulSingle i (hK.mulEquivPi g i)
  let f₂ : ∀ j : Fin n, K j := fun j ↦ if j = i then 1 else hK.mulEquivPi g j
  have hprod : f₁ * f₂ = hK.mulEquivPi g := by
    funext j
    by_cases hji : j = i
    · subst hji; simp [f₁, f₂]
    · simp [f₁, f₂, hji]
  have h1 : hK.proj i g = hK.mulEquivPi.symm f₁ := (hK.mulEquivPi_symm_mulSingle i _).symm
  have h2 : hK.projCompl i g = hK.mulEquivPi.symm f₂ := rfl
  rw [h1, h2, ← map_mul, hprod, hK.mulEquivPi.symm_apply_apply]

private theorem isInternalDirectProduct_of_mulEquivPi_equiv {G : Type*} [Group G] {n : ℕ}
    {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)]
    (σ : Fin n ≃ ι) (e : G ≃* ∀ i : ι, H i) :
    ∃ K : Fin n → Subgroup G,
      IsInternalDirectProduct n K ∧ ∀ m : Fin n, Nonempty (K m ≃* H (σ m)) := by
  classical
  let emb : ∀ i : ι, H i →* G := fun i ↦
    e.symm.toMonoidHom.comp
      { toFun := Pi.mulSingle i
        map_one' := Pi.mulSingle_one i
        map_mul' := fun x y ↦ Pi.mulSingle_mul i x y }
  let K : Fin n → Subgroup G := fun m ↦ (emb (σ m)).range
  refine ⟨K, isInternalDirectProduct_iff.mpr
      ⟨isCommutingSubgroupProduct_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro m₁ m₂ hne _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hc : Commute (Pi.mulSingle (σ m₁) a : ∀ i, H i) (Pi.mulSingle (σ m₂) b) := by
      rw [Commute, SemiconjBy]
      funext l
      by_cases h1 : l = σ m₁
      · subst h1; simp [Pi.mulSingle_eq_of_ne (σ.injective.ne hne)]
      · by_cases h2 : l = σ m₂
        · subst h2; simp [Pi.mulSingle_eq_of_ne h1]
        · simp [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]
    exact hc.map e.symm.toMonoidHom
  · rw [eq_top_iff]
    intro g _
    have hprod : ((List.finRange n).map fun m ↦ Pi.mulSingle (σ m) (e g (σ m))).prod = e g := by
      funext i
      have heval := map_list_prod (Pi.evalMonoidHom H i)
        ((List.finRange n).map fun m ↦ Pi.mulSingle (σ m) (e g (σ m)))
      rw [List.map_map] at heval
      change (Pi.evalMonoidHom H i)
        ((List.finRange n).map fun m ↦ Pi.mulSingle (σ m) (e g (σ m))).prod = e g i
      rw [heval]
      have h := list_prod_mulSingle (f := fun m : Fin n ↦ Pi.mulSingle (σ m) (e g (σ m)) i)
        (List.nodup_finRange n) (List.mem_finRange (σ.symm i)) fun m _ hm ↦
          Pi.mulSingle_eq_of_ne (fun heq ↦ hm (σ.injective (by simpa using heq.symm))) _
      have h' : Pi.mulSingle (σ (σ.symm i)) (e g (σ (σ.symm i))) i = e g i := by
        rw [σ.apply_symm_apply, Pi.mulSingle_eq_same]
      exact h.trans h'
    have hg : g = ((List.finRange n).map fun m ↦ emb (σ m) (e g (σ m))).prod := by
      have h1 := congrArg e.symm hprod
      rw [e.symm_apply_apply] at h1
      have h2 := map_list_prod e.symm.toMonoidHom
        ((List.finRange n).map fun m ↦ Pi.mulSingle (σ m) (e g (σ m)))
      rw [List.map_map] at h2
      exact h1.symm.trans h2
    rw [hg]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.mem_iSup_of_mem m ⟨e g (σ m), rfl⟩
  · intro m
    ext g
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨?_, fun hg ↦ hg ▸ ⟨(K m).one_mem, Subgroup.one_mem _⟩⟩
    rintro ⟨⟨a, rfl⟩, hrest⟩
    have hle : (⨆ j : {j : Fin n // j ≠ m}, K j.1) ≤
        ((Pi.evalMonoidHom H (σ m)).comp e.toMonoidHom).ker := by
      refine iSup_le fun ⟨j, hjm⟩ x hx ↦ ?_
      obtain ⟨b, rfl⟩ := hx
      change e (e.symm (Pi.mulSingle (σ j) b)) (σ m) = 1
      rw [e.apply_symm_apply]
      exact Pi.mulSingle_eq_of_ne (σ.injective.ne hjm.symm) b
    have ha : a = 1 := by simpa [emb] using hle hrest
    simp [emb, ha]
  · intro m
    have hinj : Function.Injective (emb (σ m)) := fun a b hab ↦ by
      simpa using congrFun (e.symm.injective hab) (σ m)
    exact ⟨(MulEquiv.ofBijective (emb (σ m)).rangeRestrict
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), (emb (σ m)).rangeRestrict_surjective⟩).symm⟩

/-- An isomorphism `G ≃* ∀ i : Fin n, H i` yields an internal direct product decomposition of `G`
whose factors are isomorphic to `H i`. -/
theorem isInternalDirectProduct_of_mulEquivPi {G : Type*} [Group G] {n : ℕ}
    {H : Fin n → Type*} [∀ i, Group (H i)] (e : G ≃* ∀ i : Fin n, H i) :
    ∃ K : Fin n → Subgroup G,
      IsInternalDirectProduct n K ∧ ∀ i : Fin n, Nonempty (K i ≃* H i) :=
  isInternalDirectProduct_of_mulEquivPi_equiv (Equiv.refl (Fin n)) e

/-- A group `G` admits an internal direct product of `n` subgroups if and only if it is isomorphic
to a finite product of `n` groups (up to identifying each factor with its image). -/
theorem isInternalDirectProduct_iff_exists_mulEquivPi {G : Type u} [Group G] {n : ℕ} :
    (∃ K : Fin n → Subgroup G, IsInternalDirectProduct n K) ↔
      ∃ (H : Fin n → Type u) (_ : ∀ i, Group (H i)), Nonempty (G ≃* ∀ i : Fin n, H i) := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨fun i ↦ K i, fun _ ↦ inferInstance, ⟨hK.mulEquivPi⟩⟩, ?_⟩
  rintro ⟨H, _, ⟨e⟩⟩
  obtain ⟨K, hK, _⟩ := isInternalDirectProduct_of_mulEquivPi e
  exact ⟨K, hK⟩

/-- Transport of `HasFiniteIndecomposableDecomp` along a group isomorphism. -/
theorem HasFiniteIndecomposableDecomp.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : HasFiniteIndecomposableDecomp G) : HasFiniteIndecomposableDecomp H := by
  obtain ⟨n, K, hK, hInd⟩ := hasFiniteIndecomposableDecomp_iff.mp hG
  obtain ⟨L, hL, heq⟩ := isInternalDirectProduct_of_mulEquivPi (e.symm.trans hK.mulEquivPi)
  refine hasFiniteIndecomposableDecomp_iff.mpr ⟨n, L, hL, fun i ↦ ?_⟩
  obtain ⟨ei⟩ := heq i
  exact (hInd i).of_mulEquiv ei.symm

/-- Every trivial (`Subsingleton`) group admits a finite indecomposable decomposition (the empty
direct product `n = 0`). -/
theorem hasFiniteIndecomposableDecomp_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    HasFiniteIndecomposableDecomp G := by
  refine hasFiniteIndecomposableDecomp_iff.mpr
    ⟨0, Fin.elim0, isInternalDirectProduct_iff.mpr
      ⟨isCommutingSubgroupProduct_iff.mpr ⟨fun i ↦ i.elim0, ?_⟩, fun i ↦ i.elim0⟩,
      fun i ↦ i.elim0⟩
  ext x
  simp [Subsingleton.elim x 1]

/-- Every indecomposable group admits a finite indecomposable decomposition (with a single factor
`⊤`). -/
theorem IsIndecomposable.hasFiniteIndecomposableDecomp {G : Type*} [Group G]
    (h : IsIndecomposable G) : HasFiniteIndecomposableDecomp G := by
  refine hasFiniteIndecomposableDecomp_iff.mpr
    ⟨1, fun _ ↦ ⊤, isInternalDirectProduct_iff.mpr
      ⟨isCommutingSubgroupProduct_iff.mpr ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩,
        fun i ↦ ?_⟩,
      fun _ ↦ h.of_mulEquiv Subgroup.topEquiv.symm⟩
  · exact eq_top_iff.mpr (le_iSup (fun _ : Fin 1 ↦ (⊤ : Subgroup G)) 0)
  · have : IsEmpty {j : Fin 1 // j ≠ i} := ⟨fun ⟨j, hj⟩ ↦ hj (Subsingleton.elim j i)⟩
    simp

private def sumGroupFamily {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {n₁ n₂ : ℕ} (K₁ : Fin n₁ → Subgroup G₁) (K₂ : Fin n₂ → Subgroup G₂) :
    Fin n₁ ⊕ Fin n₂ → Type (max u v)
  | Sum.inl i => ULift.{v} (K₁ i)
  | Sum.inr j => ULift.{u} (K₂ j)

private local instance instSumGroupFamilyGroup {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    {n₁ n₂ : ℕ} (K₁ : Fin n₁ → Subgroup G₁) (K₂ : Fin n₂ → Subgroup G₂) :
    ∀ s, Group (sumGroupFamily K₁ K₂ s)
  | Sum.inl _ => inferInstanceAs (Group (ULift.{v} _))
  | Sum.inr _ => inferInstanceAs (Group (ULift.{u} _))

/-- The direct product of two groups admitting finite indecomposable decompositions also admits
one. -/
theorem HasFiniteIndecomposableDecomp.prod {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (h₁ : HasFiniteIndecomposableDecomp G₁) (h₂ : HasFiniteIndecomposableDecomp G₂) :
    HasFiniteIndecomposableDecomp (G₁ × G₂) := by
  obtain ⟨n₁, K₁, hK₁, hInd₁⟩ := hasFiniteIndecomposableDecomp_iff.mp h₁
  obtain ⟨n₂, K₂, hK₂, hInd₂⟩ := hasFiniteIndecomposableDecomp_iff.mp h₂
  let e₁ := hK₁.mulEquivPi
  let e₂ := hK₂.mulEquivPi
  let eProd : G₁ × G₂ ≃* ∀ s : Fin n₁ ⊕ Fin n₂, sumGroupFamily K₁ K₂ s :=
    { toFun := fun p s ↦ match s with
        | Sum.inl i => ULift.up (e₁ p.1 i)
        | Sum.inr j => ULift.up (e₂ p.2 j)
      invFun := fun f ↦
        (e₁.symm fun i ↦ (f (Sum.inl i)).down, e₂.symm fun j ↦ (f (Sum.inr j)).down)
      left_inv := fun p ↦ Prod.ext (by simp) (by simp)
      right_inv := fun f ↦ by
        funext s
        cases s <;> simp [e₁, e₂] <;> rfl
      map_mul' := fun p q ↦ by
        funext s
        cases s with
        | inl i =>
          change ULift.up (e₁ (p.1 * q.1) i) = ULift.up (e₁ p.1 i) * ULift.up (e₁ q.1 i)
          rw [map_mul, Pi.mul_apply]; rfl
        | inr j =>
          change ULift.up (e₂ (p.2 * q.2) j) = ULift.up (e₂ p.2 j) * ULift.up (e₂ q.2 j)
          rw [map_mul, Pi.mul_apply]; rfl }
  obtain ⟨L, hL, heq⟩ :=
    isInternalDirectProduct_of_mulEquivPi_equiv finSumFinEquiv.symm eProd
  refine hasFiniteIndecomposableDecomp_iff.mpr ⟨n₁ + n₂, L, hL, fun k ↦ ?_⟩
  obtain ⟨ek⟩ := heq k
  generalize hs : finSumFinEquiv.symm k = s at ek
  cases s with
  | inl i => exact (hInd₁ i).of_mulEquiv (ek.trans MulEquiv.ulift).symm
  | inr j => exact (hInd₂ j).of_mulEquiv (ek.trans MulEquiv.ulift).symm

/-! ### 2. Central Quotient of an Infinitely Decomposable Group -/

/-- The central quotient of an infinitely decomposable group decomposes into an internal direct
product of `n` nontrivial subgroups for every `n ≥ 1` (Section 1 of `arXiv:2308.06837v1`). -/
theorem centralQuotient_decomp_of_isInfinitelyDecomposable {H : Type*} [Group H]
    (hInf : IsInfinitelyDecomposable H) :
    ∀ n : ℕ, 1 ≤ n → ∃ Q : Fin n → Subgroup (H ⧸ Subgroup.center H),
      IsInternalDirectProduct n Q ∧ ∀ i : Fin n, Nontrivial (Q i) := by
  intro n hn
  obtain ⟨K, hK, hnc⟩ := isInfinitelyDecomposable_iff.mp hInf n hn
  have hcomm := (isCommutingSubgroupProduct_iff.mp hK).1
  have htop := (isCommutingSubgroupProduct_iff.mp hK).2
  let q := QuotientGroup.mk' (Subgroup.center H)
  let Q : Fin n → Subgroup (H ⧸ Subgroup.center H) := fun i ↦ (K i).map q
  refine ⟨Q, isInternalDirectProduct_iff.mpr
      ⟨isCommutingSubgroupProduct_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rintro i j hij _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hcomm i j hij a ha b hb).map q
  · rw [eq_top_iff]
    intro z _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) z
    have hmap : (⨆ i, K i).map q ≤ ⨆ i, Q i := by
      rw [Subgroup.map_le_iff_le_comap]
      exact iSup_le fun i ↦ Subgroup.map_le_iff_le_comap.mp (le_iSup Q i)
    exact hmap (Subgroup.mem_map_of_mem q (htop ▸ trivial))
  · intro i
    ext z
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨?_, fun hz ↦ hz ▸ ⟨(Q i).one_mem, Subgroup.one_mem _⟩⟩
    rintro ⟨⟨x, hx, rfl⟩, hrest⟩
    have hle : (⨆ j : {j : Fin n // j ≠ i}, Q j.1) ≤ (⨆ j : {j : Fin n // j ≠ i}, K j.1).map q :=
      iSup_le fun j ↦ Subgroup.map_mono (le_iSup (fun s : {s : Fin n // s ≠ i} ↦ K s.1) j)
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hle hrest)
    have hker : y⁻¹ * x ∈ Subgroup.center H := by
      rw [← QuotientGroup.ker_mk' (Subgroup.center H), MonoidHom.mem_ker]
      change q (y⁻¹ * x) = 1
      rw [map_mul, map_inv, hyx, inv_mul_cancel]
    have hxZ : x ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hcg : Commute x g := by
        refine commute_of_mem_iSup (fun j u hu ↦ ?_) (htop ▸ Subgroup.mem_top g)
        by_cases hji : j = i
        · subst hji
          have hcy : Commute y u :=
            (commute_of_mem_iSup (fun ⟨l, hli⟩ v hv ↦ hcomm j l hli.symm u hu v hv) hy).symm
          have hcc : Commute (y⁻¹ * x) u := (Subgroup.mem_center_iff.mp hker u).symm
          simpa [mul_inv_cancel_left] using hcy.mul_left hcc
        · exact hcomm i j (Ne.symm hji) x hx u hu
      exact hcg.symm.eq
    change q x = 1
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hxZ
  · intro i
    have hne : ∃ x ∈ K i, x ∉ Subgroup.center H := by
      by_contra hall
      push Not at hall
      exact hnc i fun x hx ↦ hall x hx
    obtain ⟨x, hx, hxZ⟩ := hne
    refine ⟨⟨⟨q x, Subgroup.mem_map_of_mem q hx⟩, 1, fun heq ↦ hxZ ?_⟩⟩
    have hq1 : q x = 1 := congrArg Subtype.val heq
    rwa [← QuotientGroup.ker_mk' (Subgroup.center H), MonoidHom.mem_ker]

/-! ### 3. Bounded Number of Nontrivial Direct Factors and Oger's Equivalence -/

private theorem eq_one_of_isOfFinOrder_multiplicative_int {x : Multiplicative ℤ}
    (hx : IsOfFinOrder x) : x = 1 := by
  obtain ⟨d, hd, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hadd : (d : ℤ) * Multiplicative.toAdd x = 0 := by
    simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd hpow
  have h0 : Multiplicative.toAdd x = 0 := (mul_eq_zero.mp hadd).resolve_left (by omega)
  exact Multiplicative.toAdd.injective (by simpa using h0)

private theorem isOfFinOrder_of_zpow_eq_one {G : Type*} [Group G] {x : G} {k : ℤ}
    (hk : k ≠ 0) (hx : x ^ k = 1) : IsOfFinOrder x := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k.natAbs, Int.natAbs_pos.mpr hk, ?_⟩
  rcases Int.natAbs_eq k with hpos | hneg
  · rw [← zpow_natCast, ← hpos, hx]
  · have h1 : (k.natAbs : ℤ) = -k := by omega
    rw [← zpow_natCast, h1, zpow_neg, hx, inv_one]

private theorem card_filter_add_card_filter_not_fin {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter fun i ↦ ¬ P i).card = n := by
  rw [← Finset.card_union_of_disjoint]
  · have hun : Finset.univ.filter P ∪ Finset.univ.filter (fun i ↦ ¬ P i) = Finset.univ := by
      ext i; simp [em]
    rw [hun, Finset.card_fin]
  · rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    exact h2 h1

/-- A finitely generated abelian group admits a uniform upper bound on the number of nontrivial
factors in any internal direct product decomposition. -/
theorem bounded_direct_factors_of_fg_commGroup (M : Type*) [CommGroup M] [Group.FG M] :
    ∃ r : ℕ, ∀ (n : ℕ) (B : Fin n → Subgroup M),
      IsInternalDirectProduct n B → (∀ i : Fin n, Nontrivial (B i)) → n ≤ r := by
  classical
  obtain ⟨ι, j, _, _, p, hp, e, ⟨φ⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod M
  have hne : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  refine ⟨Fintype.card T + Fintype.card j, fun n B hB hnt ↦ ?_⟩
  let finIdx : Finset (Fin n) := Finset.univ.filter fun i ↦ Finite (B i)
  let infIdx : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬ Finite (B i)
  have hsum : finIdx.card + infIdx.card = n :=
    card_filter_add_card_filter_not_fin fun i ↦ Finite (B i)
  have hfin_bound : finIdx.card ≤ Fintype.card T := by
    have hFinB : ∀ i : finIdx, Finite (B i.1) := fun i ↦ (Finset.mem_filter.mp i.2).2
    let D := ∀ i : finIdx, B i.1
    let emb : D →* M :=
      hB.mulEquivPi.symm.toMonoidHom.comp
        { toFun := fun f k ↦ if hk : k ∈ finIdx then f ⟨k, hk⟩ else 1
          map_one' := by funext k; split_ifs <;> rfl
          map_mul' := fun f g ↦ by
            funext k
            by_cases hk : k ∈ finIdx <;> simp [hk]
            rfl }
    have hemb_inj : Function.Injective emb := fun f g hfg ↦ by
      have hpi := hB.mulEquivPi.symm.injective hfg
      funext ⟨k, hk⟩
      simpa [hk] using congrFun hpi k
    have hfst_one : ∀ f : D, (φ (emb f)).1 = 1 := fun f ↦ by
      funext a
      obtain ⟨d, hd, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite f)
      let hom : D →* Multiplicative ℤ :=
        (Pi.evalMonoidHom _ a).comp ((MonoidHom.fst _ _).comp (φ.toMonoidHom.comp emb))
      have hord : IsOfFinOrder (hom f) :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, by rw [← map_pow, hpow, map_one]⟩
      exact eq_one_of_isOfFinOrder_multiplicative_int hord
    have hψ_inj : Function.Injective (fun f : D ↦ (φ (emb f)).2) := fun f g hfg ↦
      hemb_inj (φ.injective (Prod.ext (by rw [hfst_one f, hfst_one g]) hfg))
    have hcard_le : Nat.card D ≤ Fintype.card T := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective _ hψ_inj
    have htwo_le : 2 ^ finIdx.card ≤ Nat.card D := by
      rw [Nat.card_pi]
      calc
        2 ^ finIdx.card = ∏ _ : finIdx, 2 := by simp
        _ ≤ ∏ i : finIdx, Nat.card (B i.1) :=
          Finset.prod_le_prod fun i _ ↦ by
            have := hFinB i; have := hnt i.1
            exact Finite.one_lt_card (α := B i.1)
    exact le_trans (le_of_lt Nat.lt_two_pow_self) (le_trans htwo_le hcard_le)
  have hinf_bound : infIdx.card ≤ Fintype.card j := by
    have hex : ∀ i : infIdx, ∃ x : B i.1, ¬ IsOfFinOrder (x : M) := fun i ↦ by
      have hnotFin : ¬ Finite (B i.1) := (Finset.mem_filter.mp i.2).2
      have hfg : Group.FG (B i.1) :=
        Group.fg_of_surjective (f := (Pi.evalMonoidHom (fun l ↦ B l) i.1).comp
          hB.mulEquivPi.toMonoidHom) fun y ↦ ⟨(y : M), by simp⟩
      have hnotTor : ¬ IsMulTorsion (B i.1) := fun htor ↦
        hnotFin (@CommGroup.finite_of_fg_isMulTorsion (B i.1) _ hfg htor)
      have hne : ∃ x : B i.1, ¬ IsOfFinOrder x := by
        by_contra hall; push Not at hall; exact hnotTor hall
      obtain ⟨x, hx⟩ := hne
      refine ⟨x, fun hord ↦ hx ?_⟩
      obtain ⟨d, hd, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, Subtype.ext (by simpa using hpow)⟩
    choose x hx using hex
    let v : infIdx → (j → ℚ) := fun i a ↦ ((Multiplicative.toAdd ((φ (x i : M)).1 a) : ℤ) : ℚ)
    have hli : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let D : ℕ := ∏ i : infIdx, (c i).den
      have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ (c i).pos
      let m : infIdx → ℤ := fun i ↦ (c i).num * ((D / (c i).den : ℕ) : ℤ)
      have hm_cast : ∀ i : infIdx, (m i : ℚ) = (D : ℚ) * c i := fun i ↦ by
        have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hden0 : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
        calc
          (m i : ℚ) = ((c i).num : ℚ) * ((D : ℚ) / ((c i).den : ℚ)) := by
            simp only [m, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden0]
          _ = (D : ℚ) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by ring
          _ = (D : ℚ) * c i := by rw [Rat.num_div_den]
      let g : M := ∏ i : infIdx, (x i : M) ^ (m i)
      have hφ1 : (φ g).1 = 1 := by
        funext a
        let ψa : M →* Multiplicative ℤ :=
          (Pi.evalMonoidHom _ a).comp ((MonoidHom.fst _ _).comp φ.toMonoidHom)
        have hsumZ : (Multiplicative.toAdd (ψa g) : ℤ) =
            ∑ i : infIdx, m i * (Multiplicative.toAdd (ψa (x i : M)) : ℤ) := by
          simp only [g, map_prod, map_zpow, toAdd_prod, toAdd_zpow, zsmul_eq_mul, Int.cast_id]
        have hzeroQ : ((Multiplicative.toAdd (ψa g) : ℤ) : ℚ) = 0 := by
          rw [hsumZ, Int.cast_sum]
          calc
            ∑ i : infIdx, ((m i * (Multiplicative.toAdd (ψa (x i : M)) : ℤ) : ℤ) : ℚ)
              = ∑ i : infIdx, ((D : ℚ) * c i) * v i a := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Int.cast_mul, hm_cast i]
                  rfl
            _ = (D : ℚ) * ((∑ i : infIdx, c i • v i) a) := by
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ by ring
            _ = 0 := by rw [hc]; simp
        have hzeroZ : (Multiplicative.toAdd (ψa g) : ℤ) = 0 := by exact_mod_cast hzeroQ
        have hψ1 : ψa g = 1 := Multiplicative.toAdd.injective (by simpa using hzeroZ)
        exact hψ1
      obtain ⟨d, hd, hpowT⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (φ g).2)
      have hgd : g ^ d = 1 :=
        φ.injective (by rw [map_pow, map_one]; exact Prod.ext (by simp [hφ1]) hpowT)
      intro i₀
      have hproj : hB.proj i₀.1 (g ^ d) = (x i₀ : M) ^ (m i₀ * (d : ℤ)) := by
        rw [map_pow]
        simp only [g, map_prod, map_zpow]
        rw [Finset.prod_eq_single i₀]
        · rw [hB.proj_self i₀.1 (x i₀).2, ← zpow_natCast, ← zpow_mul]
        · intro i _ hi
          rw [hB.proj_of_ne (fun heq ↦ hi (Subtype.ext heq.symm)) (x i).2, one_zpow]
        · exact fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim
      rw [hgd, map_one] at hproj
      have hmd : m i₀ * (d : ℤ) = 0 := by
        by_contra hne0
        exact hx i₀ (isOfFinOrder_of_zpow_eq_one hne0 hproj.symm)
      have hm0 : m i₀ = 0 := (mul_eq_zero.mp hmd).resolve_right (by omega)
      have hDc : (D : ℚ) * c i₀ = 0 := by rw [← hm_cast i₀, hm0, Int.cast_zero]
      exact (mul_eq_zero.mp hDc).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos))
    have hcard := hli.fintype_card_le_finrank
    rwa [Module.finrank_pi, Fintype.card_coe] at hcard
  omega

private theorem abelianization_eq_one_of_commutator_eq_top {G : Type*} [Group G]
    (h : commutator G = ⊤) (x : Group.Abelianization G) : x = 1 := by
  have hid : MonoidHom.id (Group.Abelianization G) = 1 := by
    apply Group.Abelianization.hom_ext
    ext g
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MonoidHom.one_apply]
    rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of, h]
    trivial
  exact DFunLike.congr_fun hid x

private theorem nontrivial_abelianization_of_commutator_ne_top {G : Type*} [Group G]
    (h : commutator G ≠ ⊤) : Nontrivial (Group.Abelianization G) := by
  have hex : ∃ g : G, g ∉ commutator G := by
    by_contra hall; push Not at hall; exact h (eq_top_iff.mpr fun g _ ↦ hall g)
  obtain ⟨g, hg⟩ := hex
  refine ⟨⟨Group.Abelianization.of g, 1, fun h1 ↦ hg ?_⟩⟩
  rwa [← Group.Abelianization.ker_of, MonoidHom.mem_ker]

private noncomputable def abelianizationPiEquiv {n : ℕ} {H : Fin n → Type*}
    [∀ i, Group (H i)] :
    Group.Abelianization (∀ i : Fin n, H i) ≃* ∀ i : Fin n, Group.Abelianization (H i) := by
  let toFun : Group.Abelianization (∀ i, H i) →* ∀ i, Group.Abelianization (H i) :=
    Group.Abelianization.lift
      (MonoidHom.pi fun i ↦ Group.Abelianization.of.comp (Pi.evalMonoidHom H i))
  let singleHom : ∀ i : Fin n, H i →* ∀ j, H j := fun i ↦
    { toFun := Pi.mulSingle i
      map_one' := Pi.mulSingle_one i
      map_mul' := fun x y ↦ Pi.mulSingle_mul i x y }
  let compHom : ∀ i : Fin n, Group.Abelianization (H i) →* Group.Abelianization (∀ j, H j) :=
    fun i ↦
    Group.Abelianization.map (singleHom i)
  let invFun : (∀ i, Group.Abelianization (H i)) →* Group.Abelianization (∀ j, H j) :=
    { toFun := fun f ↦ ∏ i : Fin n, compHom i (f i)
      map_one' := by simp
      map_mul' := fun f g ↦ by simp [Finset.prod_mul_distrib] }
  have hleft : invFun.comp toFun = MonoidHom.id _ := by
    apply Group.Abelianization.hom_ext
    ext x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toFun, invFun, compHom, singleHom,
      Group.Abelianization.lift_apply_of, MonoidHom.pi_apply, Pi.evalMonoidHom_apply,
      MonoidHom.coe_mk, OneHom.coe_mk, Group.Abelianization.map_of]
    have hprod : ((List.finRange n).map fun i ↦ Pi.mulSingle i (x i)).prod = x := by
      funext j
      have heval := map_list_prod (Pi.evalMonoidHom H j)
        ((List.finRange n).map fun i ↦ Pi.mulSingle i (x i))
      rw [List.map_map] at heval
      change (Pi.evalMonoidHom H j)
        ((List.finRange n).map fun i ↦ Pi.mulSingle i (x i)).prod = x j
      rw [heval]
      have h := list_prod_mulSingle (f := fun i : Fin n ↦ Pi.mulSingle i (x i) j)
        (List.nodup_finRange n) (List.mem_finRange j) fun i _ hij ↦
          Pi.mulSingle_eq_of_ne hij.symm _
      exact h.trans (Pi.mulSingle_eq_same j (x j))
    have hfin : (∏ i : Fin n, Group.Abelianization.of (Pi.mulSingle i (x i))) =
        ((List.finRange n).map fun i ↦ Group.Abelianization.of (Pi.mulSingle i (x i))).prod := by
      rw [← List.prod_toFinset _ (List.nodup_finRange n)]
      congr 1
      ext i
      simp
    have hmap := map_list_prod (Group.Abelianization.of (G := ∀ i : Fin n, H i))
      ((List.finRange n).map fun i ↦ Pi.mulSingle i (x i))
    rw [List.map_map] at hmap
    exact hfin.trans (hmap.symm.trans (congrArg Group.Abelianization.of hprod))
  have hright : ∀ f : ∀ i : Fin n, Group.Abelianization (H i), toFun (invFun f) = f := by
    intro f
    funext j
    simp only [invFun, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, Finset.prod_apply]
    have hcoord : ∀ i : Fin n, toFun (compHom i (f i)) j = if i = j then f j else 1 := fun i ↦ by
      let lhs : Group.Abelianization (H i) →* Group.Abelianization (H j) :=
        (Pi.evalMonoidHom _ j).comp (toFun.comp (compHom i))
      by_cases hij : i = j
      · subst hij
        have hid : lhs = MonoidHom.id (Group.Abelianization (H i)) := by
          apply Group.Abelianization.hom_ext; ext y; simp [lhs, toFun, compHom, singleHom]
        simpa [lhs] using DFunLike.congr_fun hid (f i)
      · have h1 : lhs = 1 := by
          apply Group.Abelianization.hom_ext; ext y
          simp [lhs, toFun, compHom, singleHom, Pi.mulSingle_eq_of_ne (Ne.symm hij)]
        simpa [lhs, hij] using DFunLike.congr_fun h1 (f i)
    simp [hcoord]
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ DFunLike.congr_fun hleft x
      right_inv := hright
      map_mul' := toFun.map_mul }

/-- A group with finitely generated abelianization that admits a finite indecomposable
decomposition has a uniform upper bound on the number of nontrivial factors in any internal direct
product decomposition. -/
theorem bounded_direct_factors_of_fg_abelianization {G : Type*} [Group G]
    [Group.FG (Group.Abelianization G)] {k : ℕ} {A : Fin k → Subgroup G}
    (hA : IsInternalDirectProduct k A) (hInd : ∀ j : Fin k, IsIndecomposable (A j)) :
    ∃ N : ℕ, ∀ (n : ℕ) (B : Fin n → Subgroup G),
      IsInternalDirectProduct n B → (∀ i : Fin n, Nontrivial (B i)) → n ≤ N := by
  classical
  obtain ⟨r, hr⟩ := bounded_direct_factors_of_fg_commGroup (Group.Abelianization G)
  refine ⟨k + r, fun n B hB hnt ↦ ?_⟩
  let perf : Finset (Fin n) := Finset.univ.filter fun i ↦ commutator (B i) = ⊤
  let nonPerf : Finset (Fin n) := Finset.univ.filter fun i ↦ commutator (B i) ≠ ⊤
  have hsum : perf.card + nonPerf.card = n :=
    card_filter_add_card_filter_not_fin fun i ↦ commutator (B i) = ⊤
  have hnonPerf_le : nonPerf.card ≤ r := by
    let σ : Fin nonPerf.card ≃ nonPerf :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe nonPerf)).symm
    let eAb : Group.Abelianization G ≃* ∀ i : Fin n, Group.Abelianization (B i) :=
      hB.mulEquivPi.abelianizationCongr.trans abelianizationPiEquiv
    let eDrop : (∀ i : Fin n, Group.Abelianization (B i)) ≃* ∀ i : nonPerf,
      Group.Abelianization (B i.1) :=
      { toFun := fun f i ↦ f i.1
        invFun := fun g i ↦ if hi : i ∈ nonPerf then g ⟨i, hi⟩ else 1
        left_inv := fun f ↦ by
          funext i
          by_cases hi : i ∈ nonPerf
          · simp [hi]
          · have hperf : commutator (B i) = ⊤ := by simpa [nonPerf] using hi
            simp only [hi, ↓reduceDIte]
            exact (abelianization_eq_one_of_commutator_eq_top hperf (f i)).symm
        right_inv := fun g ↦ by funext i; simp [i.2]
        map_mul' := fun _ _ ↦ rfl }
    obtain ⟨C, hC, hCeq⟩ := isInternalDirectProduct_of_mulEquivPi_equiv σ (eAb.trans eDrop)
    refine hr nonPerf.card C hC fun m ↦ ?_
    obtain ⟨em⟩ := hCeq m
    have hne : commutator (B (σ m).1) ≠ ⊤ := (Finset.mem_filter.mp (σ m).2).2
    have := nontrivial_abelianization_of_commutator_ne_top hne
    exact em.symm.injective.nontrivial
  have hperf_le : perf.card ≤ k := by
    have hcommA := (isCommutingSubgroupProduct_iff.mp (isInternalDirectProduct_iff.mp hA).1).1
    have hcommB := (isCommutingSubgroupProduct_iff.mp (isInternalDirectProduct_iff.mp hB).1).1
    have hex : ∀ i : perf, ∃ j : Fin k, A j ≤ B i.1 := fun i ↦ by
      have hiPerf : commutator (B i.1) = ⊤ := (Finset.mem_filter.mp i.2).2
      let M : Subgroup G := ⨆ l : {l : Fin n // l ≠ i.1}, B l.1
      have hcommBM : ∀ x ∈ B i.1, ∀ y ∈ M, Commute x y := fun x hx y hy ↦
        commute_of_mem_iSup (fun ⟨l, hli⟩ z hz ↦ hcommB i.1 l hli.symm x hx z hz) hy
      have hp_mem : ∀ (j : Fin k) {x : G}, x ∈ B i.1 → hA.proj j x ∈ B i.1 := fun j x hx ↦ by
        have hstep1 : ∀ u ∈ B i.1, ∀ y ∈ M, Commute (hA.proj j u) y := fun u hu y hy ↦ by
          have hc1 := (hcommBM u hu y hy).map (hA.proj j)
          have hc2 := commute_of_mem_iSup
            (fun ⟨l, hlj⟩ z hz ↦ hcommA j l hlj.symm _ (hA.proj_mem j u) z hz)
            (hA.projCompl_mem j y)
          rw [← hA.proj_mul_projCompl j y]
          exact hc1.mul_right hc2
        have hstep2 : ∀ u ∈ B i.1, hB.projCompl i.1 (hA.proj j u) ∈ Subgroup.center G :=
          fun u hu ↦ Subgroup.mem_center_iff.mpr fun g ↦ by
            let v := hB.projCompl i.1 (hA.proj j u)
            have hv_eq : v = (hB.proj i.1 (hA.proj j u))⁻¹ * hA.proj j u :=
              eq_inv_mul_of_mul_eq (hB.proj_mul_projCompl i.1 (hA.proj j u))
            have hcB : Commute v (hB.proj i.1 g) :=
              (hcommBM _ (hB.proj_mem i.1 g) v (hB.projCompl_mem i.1 _)).symm
            have hcM : Commute v (hB.projCompl i.1 g) := by
              rw [hv_eq]
              exact ((hcommBM _ (hB.proj_mem i.1 _) _ (hB.projCompl_mem i.1 g)).inv_left).mul_left
                (hstep1 u hu _ (hB.projCompl_mem i.1 g))
            rw [← hB.proj_mul_projCompl i.1 g]
            exact (hcB.mul_right hcM).symm.eq
        let ψ : B i.1 →* Subgroup.center G :=
          { toFun := fun u ↦ ⟨hB.projCompl i.1 (hA.proj j u), hstep2 u u.2⟩
            map_one' := by ext; simp
            map_mul' := fun u v ↦ by ext; simp }
        have hker : ψ.ker = ⊤ := eq_top_iff.mpr (hiPerf ▸ Group.Abelianization.commutator_le_ker ψ)
        have hq'1 : hB.projCompl i.1 (hA.proj j x) = 1 :=
          congrArg Subtype.val (show (⟨x, hx⟩ : B i.1) ∈ ψ.ker from hker ▸ trivial)
        have hmul := hB.proj_mul_projCompl i.1 (hA.proj j x)
        rw [hq'1, mul_one] at hmul
        exact hmul ▸ hB.proj_mem i.1 _
      have hdich : ∀ j : Fin k, B i.1 ⊓ A j = ⊥ ∨ A j ≤ B i.1 := fun j ↦ by
        let U : Subgroup (A j) := (B i.1).subgroupOf (A j)
        let π : A j →* A j :=
          { toFun := fun a ↦ ⟨hA.proj j (hB.proj i.1 a), hA.proj_mem j _⟩
            map_one' := by ext; simp
            map_mul' := fun a b ↦ by ext; simp }
        have hπ_mem : ∀ a : A j, π a ∈ U := fun a ↦ hp_mem j (hB.proj_mem i.1 a)
        have hπ_self : ∀ u ∈ U, π u = u := fun u hu ↦ by
          have huB : (u : G) ∈ B i.1 := hu
          apply Subtype.ext
          change hA.proj j (hB.proj i.1 u) = (u : G)
          rw [hB.proj_self i.1 huB, hA.proj_self j u.2]
        have hDF : IsDirectFactor U := by
          refine isDirectFactor_iff.mpr ⟨π.ker, ?_, ?_, ?_⟩
          · intro u hu v hv
            apply Subtype.ext
            have hv1 : hA.proj j (hB.proj i.1 v) = 1 := congrArg Subtype.val hv
            have hveq : (v : G) = hA.proj j (hB.projCompl i.1 v) := by
              have h1 := congrArg (hA.proj j) (hB.proj_mul_projCompl i.1 (v : G))
              rw [map_mul, hv1, one_mul, hA.proj_self j v.2] at h1
              exact h1.symm
            have hc1 := ((hcommBM u hu _ (hB.projCompl_mem i.1 v)).symm).map (hA.proj j)
            have hc2 : Commute (hA.proj j (hB.projCompl i.1 v)) (hA.projCompl j (u : G)) :=
              commute_of_mem_iSup
                (fun ⟨l, hlj⟩ z hz ↦ hcommA j l hlj.symm _ (hA.proj_mem j _) z hz)
                (hA.projCompl_mem j u)
            have hc : Commute (v : G) (u : G) := by
              rw [hveq, ← hA.proj_mul_projCompl j (u : G)]
              exact hc1.mul_right hc2
            exact hc.symm.eq
          · ext u
            simp only [Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_bot]
            refine ⟨fun ⟨huU, huK⟩ ↦ by rw [← hπ_self u huU, huK], ?_⟩
            rintro rfl
            exact ⟨U.one_mem, map_one π⟩
          · rw [eq_top_iff]
            intro a _
            rw [show a = π a * ((π a)⁻¹ * a) by group]
            refine Subgroup.mul_mem_sup (hπ_mem a) ?_
            rw [MonoidHom.mem_ker, map_mul, map_inv, hπ_self (π a) (hπ_mem a), inv_mul_cancel]
        rcases (isIndecomposable_iff.mp (hInd j)).2 U hDF with hbot | htop
        · left
          ext x
          simp only [Subgroup.mem_inf, Subgroup.mem_bot]
          refine ⟨fun ⟨hxB, hxA⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨(B i.1).one_mem, (A j).one_mem⟩⟩
          have hm : (⟨x, hxA⟩ : A j) ∈ U := hxB
          rw [hbot, Subgroup.mem_bot] at hm
          exact congrArg Subtype.val hm
        · right
          intro x hxA
          exact show (⟨x, hxA⟩ : A j) ∈ U from htop ▸ trivial
      have := hnt i.1
      obtain ⟨x, hx1⟩ := exists_ne (1 : B i.1)
      have hexj : ∃ j : Fin k, hA.proj j (x : G) ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hx1
        apply Subtype.ext
        rw [← hA.prod_proj (x : G)]
        exact list_prod_eq_one fun j _ ↦ hall j
      obtain ⟨j, hjne⟩ := hexj
      refine ⟨j, (hdich j).resolve_left fun hbot ↦ hjne ?_⟩
      have hm : hA.proj j (x : G) ∈ B i.1 ⊓ A j := ⟨hp_mem j x.2, hA.proj_mem j x⟩
      rwa [hbot, Subgroup.mem_bot] at hm
    choose f hf using hex
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne
      have hne1 : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
      have hle : A (f i₁) ≤ B i₁.1 ⊓ (⨆ l : {l : Fin n // l ≠ i₁.1}, B l.1) :=
        le_inf (hf i₁) ((heq ▸ hf i₂).trans
          (le_iSup (fun l : {l : Fin n // l ≠ i₁.1} ↦ B l.1) ⟨i₂.1, hne1.symm⟩))
      rw [(isInternalDirectProduct_iff.mp hB).2 i₁.1, le_bot_iff] at hle
      have := (isIndecomposable_iff.mp (hInd (f i₁))).1
      obtain ⟨a, ha1⟩ := exists_ne (1 : A (f i₁))
      exact ha1 (Subtype.ext (Subgroup.mem_bot.mp (hle ▸ a.2)))
    simpa using Fintype.card_le_of_injective f hfinj
  omega

private theorem modular_direct_factor {G : Type*} [Group G] {A A' C : Subgroup G}
    (hle : A ≤ A') (hcomm : ∀ a ∈ A, ∀ c ∈ C, Commute a c) (hsup : A ⊔ C = ⊤) :
    A ⊔ (A' ⊓ C) = A' := by
  refine le_antisymm (sup_le hle inf_le_left) fun x hx ↦ ?_
  obtain ⟨a, ha, c, hc, rfl⟩ :=
    exists_mul_of_mem_sup_of_commute hcomm (hsup ▸ Subgroup.mem_top x)
  have hcA' : c ∈ A' := by simpa using A'.mul_mem (A'.inv_mem (hle ha)) hx
  exact Subgroup.mul_mem_sup ha ⟨hcA', hc⟩

private theorem nested_direct_factor_complement {G : Type*} [Group G] {A A' C C' : Subgroup G}
    (hle : A ≤ A')
    (hcomm : ∀ a ∈ A, ∀ c ∈ C, Commute a c) (hinf : A ⊓ C = ⊥) (hsup : A ⊔ C = ⊤)
    (hcomm' : ∀ a' ∈ A', ∀ c' ∈ C', Commute a' c') (hinf' : A' ⊓ C' = ⊥) (hsup' : A' ⊔ C' = ⊤) :
    ∃ C'' : Subgroup G, C'' ≤ C ∧
      (∀ a' ∈ A', ∀ c'' ∈ C'', Commute a' c'') ∧ A' ⊓ C'' = ⊥ ∧ A' ⊔ C'' = ⊤ := by
  let C'' : Subgroup G := C ⊓ (A ⊔ C')
  have hcommAC' : ∀ a ∈ A, ∀ c' ∈ C', Commute a c' := fun a ha c' hc' ↦ hcomm' a (hle ha) c' hc'
  refine ⟨C'', inf_le_left, ?_, ?_, ?_⟩
  · intro a' ha' c'' hc''
    have hmod : A ⊔ (A' ⊓ C) = A' := modular_direct_factor hle hcomm hsup
    obtain ⟨a, ha, d, ⟨hdA', hdC⟩, rfl⟩ := exists_mul_of_mem_sup_of_commute
      (fun a ha d (hd : d ∈ A' ⊓ C) ↦ hcomm a ha d hd.2) (hmod.symm ▸ ha')
    obtain ⟨a₁, ha₁, c₁, hc₁, rfl⟩ := exists_mul_of_mem_sup_of_commute hcommAC' hc''.2
    exact (hcomm a ha _ hc''.1).mul_left
      ((hcomm a₁ ha₁ d hdC).symm.mul_right (hcomm' d hdA' c₁ hc₁))
  · ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨fun ⟨hxA', hxC, hxAC'⟩ ↦ ?_,
      fun hx ↦ by subst hx; exact ⟨A'.one_mem, C.one_mem, Subgroup.one_mem _⟩⟩
    obtain ⟨a, ha, c', hc', rfl⟩ := exists_mul_of_mem_sup_of_commute hcommAC' hxAC'
    have hc'A' : c' ∈ A' := by simpa using A'.mul_mem (A'.inv_mem (hle ha)) hxA'
    have hc'1 : c' = 1 := by
      have hm : c' ∈ A' ⊓ C' := ⟨hc'A', hc'⟩; rwa [hinf', Subgroup.mem_bot] at hm
    subst hc'1
    rw [mul_one] at hxC ⊢
    have hm : a ∈ A ⊓ C := ⟨ha, hxC⟩
    rwa [hinf, Subgroup.mem_bot] at hm
  · rw [eq_top_iff]
    intro g _
    obtain ⟨a', ha', c', hc', rfl⟩ :=
      exists_mul_of_mem_sup_of_commute hcomm' (hsup' ▸ Subgroup.mem_top g)
    obtain ⟨a, ha, c, hc, hac⟩ :=
      exists_mul_of_mem_sup_of_commute hcomm (hsup ▸ Subgroup.mem_top c')
    have hcAC' : c ∈ A ⊔ C' := by
      rw [show c = a⁻¹ * c' by rw [← hac, inv_mul_cancel_left]]
      exact Subgroup.mul_mem_sup (A.inv_mem ha) hc'
    rw [show a' * c' = (a' * a) * c by rw [← hac, mul_assoc]]
    exact Subgroup.mul_mem_sup (A'.mul_mem ha' (hle ha)) ⟨hc, hcAC'⟩

/-- If a group has a uniform upper bound on the number of nontrivial factors in any internal
direct product decomposition, then it satisfies the maximality condition for direct factors. -/
theorem satisfiesMaxCondDirectFactors_of_bounded_direct_factors {G : Type*} [Group G]
    (hBdd : ∃ N : ℕ, ∀ (n : ℕ) (B : Fin n → Subgroup G),
      IsInternalDirectProduct n B → (∀ i : Fin n, Nontrivial (B i)) → n ≤ N) :
    SatisfiesMaxCondDirectFactors G := by
  classical
  obtain ⟨N, hN⟩ := hBdd
  rw [satisfiesMaxCondDirectFactors_iff]
  intro f hDF hmono
  by_contra hno
  push Not at hno
  have hstep : ∀ m : ℕ, ∃ k, f m < f k := fun m ↦ by
    obtain ⟨k, hkm, hne⟩ := hno m
    exact ⟨k, lt_of_le_of_ne (hmono hkm) hne.symm⟩
  let a : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hstep prev)
  have ha_strict : ∀ m : ℕ, f (a m) < f (a (m + 1)) := fun m ↦ Classical.choose_spec (hstep (a m))
  have ha_mono : Monotone (fun m ↦ f (a m)) :=
    monotone_nat_of_le_succ fun m ↦ le_of_lt (ha_strict m)
  let complStep : ∀ (m : ℕ) (C : Subgroup G),
      (∀ x ∈ f (a m), ∀ c ∈ C, Commute x c) ∧ f (a m) ⊓ C = ⊥ ∧ f (a m) ⊔ C = ⊤ →
      {C' : Subgroup G // C' ≤ C ∧
        (∀ x ∈ f (a (m + 1)), ∀ c ∈ C', Commute x c) ∧
        f (a (m + 1)) ⊓ C' = ⊥ ∧ f (a (m + 1)) ⊔ C' = ⊤} := fun m C hC ↦ by
    have hDF' := isDirectFactor_iff.mp (hDF (a (m + 1)))
    have hex := nested_direct_factor_complement (le_of_lt (ha_strict m)) hC.1 hC.2.1 hC.2.2
      (Classical.choose_spec hDF').1 (Classical.choose_spec hDF').2.1
      (Classical.choose_spec hDF').2.2
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let C0 : {C : Subgroup G //
      (∀ x ∈ f (a 0), ∀ c ∈ C, Commute x c) ∧ f (a 0) ⊓ C = ⊥ ∧ f (a 0) ⊔ C = ⊤} :=
    ⟨Classical.choose (isDirectFactor_iff.mp (hDF (a 0))),
      Classical.choose_spec (isDirectFactor_iff.mp (hDF (a 0)))⟩
  let Cseq : ∀ m : ℕ, {C : Subgroup G //
      (∀ x ∈ f (a m), ∀ c ∈ C, Commute x c) ∧ f (a m) ⊓ C = ⊥ ∧ f (a m) ⊔ C = ⊤} :=
    Nat.rec C0 fun m prev ↦ let next := complStep m prev.1 prev.2; ⟨next.1, next.2.2⟩
  let C : ℕ → Subgroup G := fun m ↦ (Cseq m).1
  have hCcomm : ∀ m, ∀ x ∈ f (a m), ∀ c ∈ C m, Commute x c := fun m ↦ (Cseq m).2.1
  have hCinf : ∀ m, f (a m) ⊓ C m = ⊥ := fun m ↦ (Cseq m).2.2.1
  have hCsup : ∀ m, f (a m) ⊔ C m = ⊤ := fun m ↦ (Cseq m).2.2.2
  have hCanti : Antitone C :=
    antitone_nat_of_succ_le fun m ↦ (complStep m (Cseq m).1 (Cseq m).2).2.1
  let m : ℕ := N + 1
  let B : Fin (m + 1) → Subgroup G := fun i ↦
    if i.1 = 0 then f (a 1) else if i.1 < m then f (a (i.1 + 1)) ⊓ C i.1 else C m
  have hB_le_f : ∀ i : Fin (m + 1), i.1 < m → B i ≤ f (a (i.1 + 1)) := fun i hi ↦ by
    by_cases h0 : i.1 = 0
    · simp only [B, h0, ↓reduceIte]; exact le_rfl
    · simp only [B, h0, hi, ↓reduceIte]; exact inf_le_left
  have hB_le_C : ∀ i : Fin (m + 1), 0 < i.1 → B i ≤ C i.1 := fun i hi ↦ by
    have h0 : i.1 ≠ 0 := by omega
    by_cases hm : i.1 < m
    · simp only [B, h0, hm, ↓reduceIte]; exact inf_le_right
    · have him : i.1 = m := by have := i.2; omega
      have hBi : B i = C m := by simp only [B, h0, hm, ↓reduceIte]
      rw [hBi, him]
  have hB_prefix : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (⨆ i : {i : Fin (m + 1) // i.1 < k}, B i.1) = f (a k) := by
    intro k hk1 hkm
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine le_antisymm (iSup_le fun ⟨i, hi⟩ ↦ ?_) ?_
        · have hi0 : i.1 = 0 := by omega
          simp only [B, hi0, ↓reduceIte]; exact le_rfl
        · have hB0 : B ⟨0, by omega⟩ = f (a 1) := by simp only [B, ↓reduceIte]
          exact hB0 ▸ le_iSup (fun i : {i : Fin (m + 1) // i.1 < 1} ↦ B i.1)
            ⟨⟨0, by omega⟩, by simp⟩
      · have hprev := ih (by omega) (by omega)
        have hkm' : k < m := by omega
        have hBk : B ⟨k, by omega⟩ = f (a (k + 1)) ⊓ C k := by
          simp only [B, hk0, hkm', ↓reduceIte]
        have hsplit : (⨆ i : {i : Fin (m + 1) // i.1 < k + 1}, B i.1) =
            (⨆ i : {i : Fin (m + 1) // i.1 < k}, B i.1) ⊔ B ⟨k, by omega⟩ := by
          refine le_antisymm (iSup_le fun ⟨i, hi⟩ ↦ ?_) (sup_le ?_ ?_)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact (le_iSup (fun s : {s : Fin (m + 1) // s.1 < k} ↦ B s.1) ⟨i, hlt⟩).trans
                le_sup_left
            · have hi' : i = ⟨k, by omega⟩ := Fin.ext heq
              change B i ≤ _
              rw [hi']
              exact le_sup_right
          · exact iSup_le fun ⟨i, hi⟩ ↦
              le_iSup (fun s : {s : Fin (m + 1) // s.1 < k + 1} ↦ B s.1) ⟨i, Nat.lt_succ_of_lt hi⟩
          · exact le_iSup (fun s : {s : Fin (m + 1) // s.1 < k + 1} ↦ B s.1)
              ⟨⟨k, by omega⟩, Nat.lt_succ_self k⟩
        rw [hsplit, hprev, hBk]
        exact modular_direct_factor (le_of_lt (ha_strict k)) (hCcomm k) (hCsup k)
  have hIDP : IsInternalDirectProduct (m + 1) B := by
    refine isInternalDirectProduct_iff.mpr ⟨isCommutingSubgroupProduct_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i j hij x hx y hy
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact hCcomm j.1 x
          (ha_mono (Nat.succ_le_of_lt hlt) (hB_le_f i (by have := j.2; omega) hx))
          y (hB_le_C j (by omega) hy)
      · exact (hCcomm i.1 y
          (ha_mono (Nat.succ_le_of_lt hgt) (hB_le_f j (by have := i.2; omega) hy))
          x (hB_le_C i (by omega) hx)).symm
    · have htop : (⨆ i : Fin (m + 1), B i) =
          (⨆ i : {i : Fin (m + 1) // i.1 < m}, B i.1) ⊔ B ⟨m, by omega⟩ := by
        refine le_antisymm (iSup_le fun i ↦ ?_)
          (sup_le (iSup_le fun s ↦ le_iSup B s.1) (le_iSup B _))
        by_cases hi : i.1 < m
        · exact (le_iSup (fun s : {s : Fin (m + 1) // s.1 < m} ↦ B s.1) ⟨i, hi⟩).trans le_sup_left
        · have him : i.1 = m := by have := i.2; omega
          have hi' : i = ⟨m, by omega⟩ := Fin.ext him
          rw [hi']
          exact le_sup_right
      have hBm : B ⟨m, by omega⟩ = C m := by
        have hm0 : m ≠ 0 := by omega
        have hmlt : ¬ (m < m) := Nat.lt_irrefl m
        simp only [B, hm0, hmlt, ↓reduceIte]
      rw [htop, hB_prefix m (by omega) le_rfl, hBm, hCsup m]
    · intro i
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      refine ⟨fun ⟨hxB, hxRest⟩ ↦ ?_,
        fun hx ↦ by subst hx; exact ⟨(B i).one_mem, Subgroup.one_mem _⟩⟩
      by_cases hi0 : i.1 = 0
      · have hle : (⨆ j : {j : Fin (m + 1) // j ≠ i}, B j.1) ≤ C 1 := by
          refine iSup_le fun ⟨j, hji⟩ ↦ ?_
          have hj1 : 1 ≤ j.1 := by
            have : j.1 ≠ 0 := fun h0 ↦ hji (Fin.ext (by omega)); omega
          exact (hB_le_C j (by omega)).trans (hCanti hj1)
        have hxF : x ∈ f (a 1) := by simpa only [B, hi0, ↓reduceIte] using hxB
        have hm : x ∈ f (a 1) ⊓ C 1 := ⟨hxF, hle hxRest⟩
        rwa [hCinf 1, Subgroup.mem_bot] at hm
      · by_cases him : i.1 < m
        · have hle : (⨆ j : {j : Fin (m + 1) // j ≠ i}, B j.1) ≤ f (a i.1) ⊔ C (i.1 + 1) := by
            refine iSup_le fun ⟨j, hji⟩ ↦ ?_
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
            · exact ((hB_le_f j (by omega)).trans
                (ha_mono (Nat.succ_le_of_lt hlt))).trans le_sup_left
            · exact ((hB_le_C j (by omega)).trans
                (hCanti (Nat.succ_le_of_lt hgt))).trans le_sup_right
          obtain ⟨u, hu, v, hv, rfl⟩ := exists_mul_of_mem_sup_of_commute
            (fun u hu v hv ↦ hCcomm (i.1 + 1) u (le_of_lt (ha_strict i.1) hu) v hv) (hle hxRest)
          have hv_f : v ∈ f (a (i.1 + 1)) := by
            simpa using (f (a (i.1 + 1))).mul_mem
              ((f (a (i.1 + 1))).inv_mem (le_of_lt (ha_strict i.1) hu)) (hB_le_f i him hxB)
          have hv1 : v = 1 := by
            have hm : v ∈ f (a (i.1 + 1)) ⊓ C (i.1 + 1) := ⟨hv_f, hv⟩
            rwa [hCinf (i.1 + 1), Subgroup.mem_bot] at hm
          subst hv1
          rw [mul_one] at hxB ⊢
          have hm : u ∈ f (a i.1) ⊓ C i.1 := ⟨hu, hB_le_C i (by omega) hxB⟩
          rwa [hCinf i.1, Subgroup.mem_bot] at hm
        · have hle : (⨆ j : {j : Fin (m + 1) // j ≠ i}, B j.1) ≤ f (a m) := by
            refine iSup_le fun ⟨j, hji⟩ ↦ ?_
            have hjm : j.1 < m := by
              have := i.2; have := j.2
              have : j.1 ≠ m := fun h ↦ hji (Fin.ext (by omega)); omega
            exact (hB_le_f j hjm).trans (ha_mono (Nat.succ_le_of_lt hjm))
          have hxC : x ∈ C m := by simpa only [B, hi0, him, ↓reduceIte] using hxB
          have hm : x ∈ f (a m) ⊓ C m := ⟨hle hxRest, hxC⟩
          rwa [hCinf m, Subgroup.mem_bot] at hm
  have hBnt : ∀ i : Fin (m + 1), Nontrivial (B i) := fun i ↦ by
    suffices B i ≠ ⊥ by
      obtain ⟨x, hxB, hx1⟩ : ∃ x ∈ B i, x ≠ 1 := by
        by_contra hall; push Not at hall; exact this (eq_bot_iff.mpr fun x hx ↦ hall x hx)
      exact ⟨⟨⟨x, hxB⟩, 1, fun h ↦ hx1 (congrArg Subtype.val h)⟩⟩
    by_cases hi0 : i.1 = 0
    · simp only [B, hi0, ↓reduceIte]
      exact ne_of_gt (lt_of_le_of_lt bot_le (ha_strict 0))
    · by_cases him : i.1 < m
      · simp only [B, hi0, him, ↓reduceIte]
        intro hbot
        have hmod := modular_direct_factor (le_of_lt (ha_strict i.1)) (hCcomm i.1) (hCsup i.1)
        rw [hbot, sup_bot_eq] at hmod
        exact ne_of_lt (ha_strict i.1) hmod
      · simp only [B, hi0, him, ↓reduceIte]
        intro hbot
        have hsupm := hCsup m
        rw [hbot, sup_bot_eq] at hsupm
        exact ne_of_lt (ha_strict m) (le_antisymm (le_of_lt (ha_strict m)) (hsupm.symm ▸ le_top))
  have hle := hN (m + 1) B hIDP hBnt
  omega

/-- **Oger's equivalence** (Section 1 of `arXiv:2308.06837v1`): a group with finitely generated
abelianization satisfies the maximality condition for direct factors if and only if it decomposes
into a finite internal direct product of indecomposable subgroups. -/
theorem satisfiesMaxCondDirectFactors_iff_hasFiniteIndecomposableDecomp {G : Type*} [Group G]
    [Group.FG (Group.Abelianization G)] :
    SatisfiesMaxCondDirectFactors G ↔ HasFiniteIndecomposableDecomp G := by
  classical
  refine ⟨fun hMax ↦ ?_, fun hDecomp ↦ ?_⟩
  · by_contra hnot
    have hstep : ∀ (D C : Subgroup G),
        (∀ d ∈ D, ∀ c ∈ C, Commute d c) ∧ D ⊓ C = ⊥ ∧ D ⊔ C = ⊤ ∧
          ¬ HasFiniteIndecomposableDecomp C →
        ∃ D' C' : Subgroup G,
          D < D' ∧ (∀ d ∈ D', ∀ c ∈ C', Commute d c) ∧ D' ⊓ C' = ⊥ ∧ D' ⊔ C' = ⊤ ∧
            ¬ HasFiniteIndecomposableDecomp C' := by
      intro D C ⟨hcommDC, hinfDC, hsupDC, hnotC⟩
      have hntC : Nontrivial C := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        exact hnotC hasFiniteIndecomposableDecomp_of_subsingleton
      have hdecomp : ∃ A : Subgroup C, IsDirectFactor A ∧ A ≠ ⊥ ∧ A ≠ ⊤ := by
        by_contra hall
        push Not at hall
        have hInd : IsIndecomposable C := isIndecomposable_iff.mpr
          ⟨hntC, fun A hA ↦ if hbot : A = ⊥ then Or.inl hbot else Or.inr (hall A hA hbot)⟩
        exact hnotC hInd.hasFiniteIndecomposableDecomp
      obtain ⟨A, hA, hAbot, hAtop⟩ := hdecomp
      obtain ⟨B, hcommAB, hinfAB, hsupAB⟩ := isDirectFactor_iff.mp hA
      have hBbot : B ≠ ⊥ := fun h ↦ hAtop (by simpa [h] using hsupAB)
      have hnotBoth : ¬ HasFiniteIndecomposableDecomp A ∨ ¬ HasFiniteIndecomposableDecomp B := by
        by_contra hboth; push Not at hboth
        exact hnotC ((hboth.1.prod hboth.2).of_mulEquiv
          (mulEquivProdOfDirectFactor hcommAB hinfAB hsupAB).symm)
      have hgood : ∃ A₀ B₀ : Subgroup C,
          (∀ a ∈ A₀, ∀ b ∈ B₀, Commute a b) ∧ A₀ ⊓ B₀ = ⊥ ∧ A₀ ⊔ B₀ = ⊤ ∧
            A₀ ≠ ⊥ ∧ ¬ HasFiniteIndecomposableDecomp B₀ := by
        rcases hnotBoth with hnotA | hnotB
        · exact ⟨B, A, fun b hb a ha ↦ (hcommAB a ha b hb).symm, by rwa [inf_comm],
            by rwa [sup_comm], hBbot, hnotA⟩
        · exact ⟨A, B, hcommAB, hinfAB, hsupAB, hAbot, hnotB⟩
      obtain ⟨A₀, B₀, hcomm₀, hinf₀, hsup₀, hA₀bot, hnotB₀⟩ := hgood
      let A' : Subgroup G := A₀.map C.subtype
      let B' : Subgroup G := B₀.map C.subtype
      have hA'C : A' ≤ C := by rintro _ ⟨a, _, rfl⟩; exact a.2
      have hB'C : B' ≤ C := by rintro _ ⟨b, _, rfl⟩; exact b.2
      have hcommA'B' : ∀ a ∈ A', ∀ b ∈ B', Commute a b := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact (hcomm₀ a ha b hb).map C.subtype
      have hinfA'B' : A' ⊓ B' = ⊥ := by
        ext x
        simp only [Subgroup.mem_inf, Subgroup.mem_bot]
        refine ⟨?_, fun h ↦ by subst h; exact ⟨A'.one_mem, B'.one_mem⟩⟩
        rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        obtain rfl : b = a := Subtype.ext hba
        have hm : b ∈ A₀ ⊓ B₀ := ⟨ha, hb⟩
        rw [hinf₀, Subgroup.mem_bot] at hm
        exact congrArg Subtype.val hm
      have hsupA'B' : A' ⊔ B' = C := by
        refine le_antisymm (sup_le hA'C hB'C) fun x hx ↦ ?_
        obtain ⟨a, ha, b, hb, hab⟩ :=
          exists_mul_of_mem_sup_of_commute hcomm₀ (hsup₀ ▸ Subgroup.mem_top (⟨x, hx⟩ : C))
        have hx' : x = (a : G) * (b : G) := (congrArg Subtype.val hab).symm
        rw [hx']
        exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem C.subtype ha)
          (Subgroup.mem_map_of_mem C.subtype hb)
      refine ⟨D ⊔ A', B', ?_, ?_, ?_, ?_, ?_⟩
      · refine lt_of_le_of_ne le_sup_left fun heq ↦ hA₀bot ?_
        have hleD : A' ≤ D := heq ▸ le_sup_right
        ext a
        simp only [Subgroup.mem_bot]
        refine ⟨fun ha ↦ ?_, fun h ↦ by subst h; exact A₀.one_mem⟩
        have hm : (a : G) ∈ D ⊓ C := ⟨hleD (Subgroup.mem_map_of_mem C.subtype ha), a.2⟩
        rw [hinfDC, Subgroup.mem_bot] at hm
        exact Subtype.ext hm
      · intro x hx b hb
        obtain ⟨d, hd, a, ha, rfl⟩ :=
          exists_mul_of_mem_sup_of_commute (fun d hd a ha ↦ hcommDC d hd a (hA'C ha)) hx
        exact (hcommDC d hd b (hB'C hb)).mul_left (hcommA'B' a ha b hb)
      · ext x
        simp only [Subgroup.mem_inf, Subgroup.mem_bot]
        refine ⟨fun ⟨hxDA, hxB'⟩ ↦ ?_,
          fun h ↦ by subst h; exact ⟨Subgroup.one_mem _, B'.one_mem⟩⟩
        obtain ⟨d, hd, a, ha, rfl⟩ :=
          exists_mul_of_mem_sup_of_commute (fun d hd a ha ↦ hcommDC d hd a (hA'C ha)) hxDA
        have hdC : d ∈ C := by simpa using C.mul_mem (hB'C hxB') (C.inv_mem (hA'C ha))
        have hd1 : d = 1 := by
          have hm : d ∈ D ⊓ C := ⟨hd, hdC⟩; rwa [hinfDC, Subgroup.mem_bot] at hm
        subst hd1
        rw [one_mul] at hxB' ⊢
        have hm : a ∈ A' ⊓ B' := ⟨ha, hxB'⟩
        rwa [hinfA'B', Subgroup.mem_bot] at hm
      · rw [sup_assoc, hsupA'B', hsupDC]
      · intro hB'
        exact hnotB₀
          (hB'.of_mulEquiv (B₀.equivMapOfInjective C.subtype Subtype.val_injective).symm)
    let state := {p : Subgroup G × Subgroup G //
      (∀ d ∈ p.1, ∀ c ∈ p.2, Commute d c) ∧ p.1 ⊓ p.2 = ⊥ ∧ p.1 ⊔ p.2 = ⊤ ∧
        ¬ HasFiniteIndecomposableDecomp p.2}
    let s0 : state :=
      ⟨(⊥, ⊤), fun _ hd _ _ ↦ by rw [Subgroup.mem_bot.mp hd]; exact Commute.one_left _,
        by simp, by simp, fun h ↦ hnot (h.of_mulEquiv Subgroup.topEquiv)⟩
    let next : state → state := fun s ↦
      let hex := hstep s.1.1 s.1.2 s.2
      ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
        (Classical.choose_spec (Classical.choose_spec hex)).2⟩
    let seq : ℕ → state := Nat.rec s0 fun _ prev ↦ next prev
    have hstrict : ∀ m, (seq m).1.1 < (seq (m + 1)).1.1 := fun m ↦
      (Classical.choose_spec (Classical.choose_spec (hstep (seq m).1.1 (seq m).1.2 (seq m).2))).1
    have hDF : ∀ m, IsDirectFactor (seq m).1.1 := fun m ↦
      isDirectFactor_iff.mpr ⟨(seq m).1.2, (seq m).2.1, (seq m).2.2.1, (seq m).2.2.2.1⟩
    have hmono : Monotone (fun m ↦ (seq m).1.1) :=
      monotone_nat_of_le_succ fun m ↦ le_of_lt (hstrict m)
    obtain ⟨N, hN⟩ := satisfiesMaxCondDirectFactors_iff.mp hMax (fun m ↦ (seq m).1.1) hDF hmono
    exact ne_of_lt (hstrict N) (hN (N + 1) (Nat.le_succ N)).symm
  · obtain ⟨k, A, hA, hInd⟩ := hasFiniteIndecomposableDecomp_iff.mp hDecomp
    exact satisfiesMaxCondDirectFactors_of_bounded_direct_factors
      (bounded_direct_factors_of_fg_abelianization hA hInd)

/-! ### 4. Solvable Groups and Corollary 1 -/

private theorem abelianization_of_surjective (G : Type*) [Group G] :
    Function.Surjective (Group.Abelianization.of : G → Group.Abelianization G) := fun x ↦
  Quot.inductionOn x fun g ↦ ⟨g, Group.Abelianization.mk_eq_of g⟩

/-- Every solvable group with finitely generated abelianization satisfies the maximality condition
for direct factors. -/
theorem satisfiesMaxCondDirectFactors_of_isSolvable_fg {Q : Type*} [Group Q]
    [Group.IsSolvable Q] [Group.FG (Group.Abelianization Q)] :
    SatisfiesMaxCondDirectFactors Q := by
  obtain ⟨r, hr⟩ := bounded_direct_factors_of_fg_commGroup (Group.Abelianization Q)
  refine satisfiesMaxCondDirectFactors_of_bounded_direct_factors ⟨r, fun n B hB hnt ↦ ?_⟩
  let e : Group.Abelianization Q ≃* ∀ i : Fin n, Group.Abelianization (B i) :=
    hB.mulEquivPi.abelianizationCongr.trans abelianizationPiEquiv
  obtain ⟨C, hC, hCeq⟩ := isInternalDirectProduct_of_mulEquivPi e
  refine hr n C hC fun i ↦ ?_
  obtain ⟨ei⟩ := hCeq i
  have := hnt i
  have hne : commutator (B i) ≠ ⊤ :=
    ne_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial (B i))
  have := nontrivial_abelianization_of_commutator_ne_top hne
  exact ei.symm.injective.nontrivial

/-- **Corollary 1 (maximality condition form)** (Section 1 of `arXiv:2308.06837v1`): the centre of
a finitely generated strongly verbally closed group is pure if its central quotient satisfies the
maximality condition for direct factors. -/
theorem corollary1_maxCond {H : Type u} [Group H] [Group.FG H]
    (hSVC : IsStronglyVerballyClosed H)
    (hMax : SatisfiesMaxCondDirectFactors (H ⧸ Subgroup.center H)) :
    IsPure (Subgroup.center H) := by
  have : Group.FG (H ⧸ Subgroup.center H) := fg_quotient_center_of_fg
  have : Group.FG (Group.Abelianization (H ⧸ Subgroup.center H)) :=
    Group.fg_of_surjective (abelianization_of_surjective _)
  refine isPure_center_of_not_isInfinitelyDecomposable hSVC fun hInf ↦ ?_
  obtain ⟨k, A, hA, hInd⟩ := hasFiniteIndecomposableDecomp_iff.mp
    (satisfiesMaxCondDirectFactors_iff_hasFiniteIndecomposableDecomp.mp hMax)
  obtain ⟨N, hN⟩ := bounded_direct_factors_of_fg_abelianization hA hInd
  obtain ⟨Q, hQ, hQnt⟩ :=
    centralQuotient_decomp_of_isInfinitelyDecomposable hInf (N + 1) (Nat.succ_pos N)
  have hle := hN (N + 1) Q hQ hQnt
  omega

/-- **Corollary 1 (finite indecomposable decomposition form)** (Section 1 of
`arXiv:2308.06837v1`): the centre of a finitely generated strongly verbally closed group is pure
if its central quotient decomposes into a finite direct product of indecomposable groups. -/
theorem corollary1_finiteIndecomposable {H : Type u} [Group H] [Group.FG H]
    (hSVC : IsStronglyVerballyClosed H)
    (hDecomp : HasFiniteIndecomposableDecomp (H ⧸ Subgroup.center H)) :
    IsPure (Subgroup.center H) := by
  have : Group.FG (H ⧸ Subgroup.center H) := fg_quotient_center_of_fg
  have : Group.FG (Group.Abelianization (H ⧸ Subgroup.center H)) :=
    Group.fg_of_surjective (abelianization_of_surjective _)
  exact corollary1_maxCond hSVC
    (satisfiesMaxCondDirectFactors_iff_hasFiniteIndecomposableDecomp.mpr hDecomp)

/-- **Corollary 1 (solvable case)** (Section 1 of `arXiv:2308.06837v1`): the centre of any
finitely generated solvable strongly verbally closed group is pure. -/
theorem corollary1_solvable {H : Type u} [Group H] [Group.FG H] [Group.IsSolvable H]
    (hSVC : IsStronglyVerballyClosed H) :
    IsPure (Subgroup.center H) := by
  have : Group.FG (H ⧸ Subgroup.center H) := fg_quotient_center_of_fg
  have : Group.FG (Group.Abelianization (H ⧸ Subgroup.center H)) :=
    Group.fg_of_surjective (abelianization_of_surjective _)
  exact corollary1_maxCond hSVC satisfiesMaxCondDirectFactors_of_isSolvable_fg

end Papers.arxiv_2308_06837
