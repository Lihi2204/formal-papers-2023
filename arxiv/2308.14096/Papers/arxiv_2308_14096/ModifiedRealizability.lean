module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.Sierpinski
public import Papers.arxiv_2308_14096.Subtriposes
public import Papers.arxiv_2308_14096.PCAApplications
public import Mathlib.Computability.Partrec

/-!
# Modification of Arrow Algebras and Grayson's Modified Realizability (`arXiv:2308.14096v5`)

Formalizes the disjunctive nucleus `x ↦ x ∨ a`, the modification `A^m := (A^→)_j` of a binary
implicative arrow algebra, Grayson's modified realizability indexed preorder `M` over $K_1$, the
choice-aware pointwise fully faithful and essentially surjective natural transformation `M → P^j`,
and the resulting `SetTripos` equivalence for Benno van den Berg and Marcus Briet,
*"Arrow algebras"* (`arXiv:2308.14096v5`), verified under standard Lean axioms.

## Main declarations

- `ArrowAlgebra.isNucleus_join_const`: `x ↦ x ∨ a` is a nucleus on any arrow algebra (`{disjnucl}`).
- `ArrowAlgebra.modificationNucleus`, `ArrowAlgebra.isNucleus_modificationNucleus`,
  `ArrowAlgebra.modification`: the modification `A^m := (A^→)_j` (`{modificationarrowalg}`).
- `GraysonMRPred`, `graysonMRPreorderedSet`, `graysonMRIndexedPreorder`: Grayson's modified
  realizability indexed preorder `M` (`{graysonstopos}`).
- `graysonMRToSubtriposNatTrans`, `graysonMRToSubtriposNatTrans_isPointwiseFullyFaithful`,
  `graysonMRToSubtriposNatTrans_isPointwiseEssSurj`: natural transformation `M → P^j` and its
  pointwise equivalence properties (`{MRTequiv}`, `{equivvsequiv}`).
- `graysonMREquivSubtripos`, `graysonMREquivModification`, `graysonMRTripos`,
  `exists_graysonMRTripos_nontrivial`: tripos equivalence and non-vacuity (`{MRTequiv}`).

## Source correspondence

Corresponds to `arrow_algebra_revised.tex`
(`arXiv:2308.14096v5`), Sections 7.1–7.2 (lines 1188–1242): `{disjnucl}` (lines 1189–1191,
join `x ∨ a`), `{modificationarrowalg}` (lines 1193–1197, `j(x) = x ∨ (⊥, ⊤)`),
`{graysonstopos}` (lines 1201–1207), `{MRTequiv}` (lines 1211–1234, `D(K_1)`),
`{equivvsequiv}` (lines 1236–1238), and `{comparisontojvoostenbirkedal}` (lines 1240–1242).
Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

open PartialCombinatoryAlgebra (kleeneApp kleeneFirstPCA)
open PartialApplicativePoset (DiscretePoset)

universe u

/-! ### Section 7.1: Disjunctive Nucleus (`{disjnucl}`) and Modification (`{modificationarrowalg}`)
-/

section Modification

/-- For any element `a` of an arrow algebra `A`, `x ↦ x ∨ a` is a nucleus (`{disjnucl}`). -/
theorem ArrowAlgebra.isNucleus_join_const (A : ArrowAlgebra.{u}) (a : A.carrier) :
    A.IsNucleus (fun x ↦ A.join x a) where
  mono {_ _} hab := A.join_mono hab (A.le_refl a)
  id_le_sep := A.mem_sep_of_le A.iInf_join_inl_mem (A.iInf_mono fun x ↦ A.iInf_le _ a)
  map_himp_sep := by
    let P := A.carrier × A.carrier
    let H := A.piUniformPreHeyting P
    let X : H.carrier := fun p ↦ p.1
    let Y : H.carrier := fun p ↦ p.2
    let C : H.carrier := fun _ ↦ a
    have hX : H.le X (H.himp (H.himp X (H.sup Y C)) (H.sup Y C)) :=
      (H.le_himp_iff _ _ _).mpr
        (H.le_trans (H.le_inf (H.inf_le_right _ _) (H.inf_le_left _ _))
          (H.himp_inf_le X (H.sup Y C)))
    have hC : H.le C (H.himp (H.himp X (H.sup Y C)) (H.sup Y C)) :=
      (H.le_himp_iff _ _ _).mpr (H.le_trans (H.inf_le_left _ _) (H.le_sup_right Y C))
    have hXC : H.le (H.inf (H.himp X (H.sup Y C)) (H.sup X C)) (H.sup Y C) :=
      H.le_trans (H.le_inf (H.inf_le_right _ _) (H.inf_le_left _ _))
        ((H.le_himp_iff _ _ _).mp (H.sup_le hX hC))
    have hle : H.le (H.himp X (H.sup Y C)) (H.himp (H.sup X C) (H.sup Y C)) :=
      (H.le_himp_iff _ _ _).mpr hXC
    exact A.mem_sep_of_le ((A.piUniformPreHeyting_le_iff P).mp hle)
      (A.le_iInf fun x ↦ A.le_iInf fun y ↦ A.iInf_le _ (x, y))

/-- The modification nucleus `j(x) := x ∨ (⊥, ⊤)` on `A.sierpinski hbin`
(`{modificationarrowalg}`). -/
def ArrowAlgebra.modificationNucleus (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) :
    (A.sierpinski hbin).carrier → (A.sierpinski hbin).carrier :=
  fun x ↦ (A.sierpinski hbin).join x (botTopPair A.toArrowStructure)

/-- Definitional characterization of `ArrowAlgebra.modificationNucleus`. -/
theorem ArrowAlgebra.modificationNucleus_def (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) :
    A.modificationNucleus hbin =
      fun x ↦ (A.sierpinski hbin).join x (botTopPair A.toArrowStructure) := by rfl

/-- Pointwise evaluation of `ArrowAlgebra.modificationNucleus`. -/
@[simp, grind =] theorem ArrowAlgebra.modificationNucleus_apply (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) (x : (A.sierpinski hbin).carrier) :
    A.modificationNucleus hbin x =
      (A.sierpinski hbin).join x (botTopPair A.toArrowStructure) := by rfl

/-- `A.modificationNucleus hbin` is a nucleus on `A.sierpinski hbin`. -/
theorem ArrowAlgebra.isNucleus_modificationNucleus (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) :
    (A.sierpinski hbin).IsNucleus (A.modificationNucleus hbin) :=
  (A.sierpinski hbin).isNucleus_join_const (botTopPair A.toArrowStructure)

/-- The modification `A^m := (A^→)_j` of a binary implicative arrow algebra `A`
(`{modificationarrowalg}`). -/
@[expose] def ArrowAlgebra.modification (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) : ArrowAlgebra.{u} :=
  (A.sierpinski hbin).subalgebra (A.modificationNucleus hbin)
    (A.isNucleus_modificationNucleus hbin)

/-- Definitional characterization of `ArrowAlgebra.modification`. -/
theorem ArrowAlgebra.modification_def (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) :
    A.modification hbin =
      (A.sierpinski hbin).subalgebra (A.modificationNucleus hbin)
        (A.isNucleus_modificationNucleus hbin) := by rfl

section ModificationAPI

variable (A : ArrowAlgebra.{u}) (hbin : A.toArrowStructure.IsBinaryImplicative)

/-- Carrier of `A.modification hbin` is `SierpinskiPair A.toArrowStructure`. -/
@[simp, grind =] theorem ArrowAlgebra.modification_carrier :
    (A.modification hbin).carrier = SierpinskiPair A.toArrowStructure := by rfl

/-- Separator of `A.modification hbin` is the nucleus separator on `A.sierpinski hbin`. -/
@[simp, grind =] theorem ArrowAlgebra.modification_sep :
    (A.modification hbin).sep =
      (A.sierpinski hbin).nucleusSep (A.modificationNucleus hbin) := by rfl

/-- Underlying arrow structure of `A.modification hbin`. -/
@[grind =] theorem ArrowAlgebra.modification_toArrowStructure :
    (A.modification hbin).toArrowStructure =
      (A.sierpinski hbin).toArrowStructure.nucleusArrowStructure
        (A.modificationNucleus hbin) (A.isNucleus_modificationNucleus hbin).mono := by rfl

/-- Ordering on `A.modification hbin` is componentwise ordering on `SierpinskiPair`. -/
@[simp, grind =] theorem ArrowAlgebra.modification_le_iff
    {x y : (A.modification hbin).carrier} :
    (A.modification hbin).le x y ↔ A.le x.fst y.fst ∧ A.le x.snd y.snd := by
  rw [ArrowStructure.le_def (A.modification hbin).toArrowStructure]; rfl

/-- Implication in `A.modification hbin` shifts the consequent by `modificationNucleus`. -/
@[simp, grind =] theorem ArrowAlgebra.modification_himp
    (x y : (A.modification hbin).carrier) :
    (A.modification hbin).himp x y =
      (A.sierpinski hbin).himp x (A.modificationNucleus hbin y) := by rfl

end ModificationAPI

end Modification

/-! ### Section 7.2: Grayson's Modified Realizability Indexed Preorder (`{graysonstopos}`) -/

section GraysonMRDef

/-- Elements of Grayson's modified realizability universe
`Σ_M = { (A₀, A₁) | A₀ ⊆ A₁ ⊆ ℕ, 0 ∈ A₁ }` (`{graysonstopos}`). -/
@[ext] structure GraysonMRPred : Type where
  /-- First (realizer) component `A₀ ⊆ ℕ`. -/
  fst : Set ℕ
  /-- Second (potential realizer) component `A₁ ⊆ ℕ`. -/
  snd : Set ℕ
  /-- Inclusion `A₀ ⊆ A₁`. -/
  subset_snd : fst ⊆ snd
  /-- Basepoint membership `0 ∈ A₁`. -/
  zero_mem : 0 ∈ snd

/-- Application of the encoded identity recursive code in `K₁` yields the identity. -/
theorem kleeneApp_code_id (n : ℕ) :
    kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
      (DiscretePoset.of n) = Part.some (DiscretePoset.of n) := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_id, Part.map_some]

/-- Application of the encoded composition of recursive codes in `K₁` equals monadic bind. -/
theorem kleeneApp_code_comp (r₁ r₂ n : ℕ) :
    kleeneApp
        (DiscretePoset.of (Encodable.encode
          ((Denumerable.ofNat Nat.Partrec.Code r₂).comp
            (Denumerable.ofNat Nat.Partrec.Code r₁))))
        (DiscretePoset.of n) =
      (kleeneApp (DiscretePoset.of r₁) (DiscretePoset.of n)).bind fun m ↦
        kleeneApp (DiscretePoset.of r₂) m := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def, PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode]
  have hev :
      ((Denumerable.ofNat Nat.Partrec.Code r₂).comp
        (Denumerable.ofNat Nat.Partrec.Code r₁)).eval n =
      ((Denumerable.ofNat Nat.Partrec.Code r₁).eval n).bind fun k ↦
        (Denumerable.ofNat Nat.Partrec.Code r₂).eval k :=
    (Part.bind_eq_bind _ _).symm
  rw [hev]
  refine Part.ext fun z ↦ ?_
  simp only [Part.mem_map_iff, Part.mem_bind_iff, PartialCombinatoryAlgebra.kleeneApp_def]
  constructor
  · rintro ⟨w, ⟨m, hm₁, hm₂⟩, rfl⟩
    exact ⟨DiscretePoset.of m, ⟨m, hm₁, rfl⟩, ⟨w, hm₂, rfl⟩⟩
  · rintro ⟨m, ⟨k, hk, rfl⟩, ⟨w, hw, rfl⟩⟩
    exact ⟨w, ⟨k, hk, hw⟩, rfl⟩

/-- Preorder on `I → GraysonMRPred` in Grayson's modified realizability tripos (`{graysonstopos}`).
-/
@[expose] def graysonMRPreorderedSet (I : Type) : PreorderedSet.{0} where
  carrier := I → GraysonMRPred
  preorder :=
    { le α β := ∃ r : ℕ, ∀ i : I,
        (∀ n ∈ (α i).snd,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).snd) ∧
        (∀ n ∈ (α i).fst,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).fst)
      le_refl α := by
        refine ⟨Encodable.encode Nat.Partrec.Code.id, fun i ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩⟩
        · have hdom : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
              (DiscretePoset.of n)).Dom := by
            rw [kleeneApp_code_id]; exact Part.some_dom _
          refine ⟨hdom, ?_⟩
          have hmem : DiscretePoset.of n ∈
              kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
                (DiscretePoset.of n) := by
            rw [kleeneApp_code_id]; exact Part.mem_some _
          rw [Part.get_eq_of_mem hmem hdom]
          exact hn
        · have hdom : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
              (DiscretePoset.of n)).Dom := by
            rw [kleeneApp_code_id]; exact Part.some_dom _
          refine ⟨hdom, ?_⟩
          have hmem : DiscretePoset.of n ∈
              kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
                (DiscretePoset.of n) := by
            rw [kleeneApp_code_id]; exact Part.mem_some _
          rw [Part.get_eq_of_mem hmem hdom]
          exact hn
      le_trans α β γ hαβ hβγ := by
        obtain ⟨r₁, hr₁⟩ := hαβ
        obtain ⟨r₂, hr₂⟩ := hβγ
        let r : ℕ := Encodable.encode
          ((Denumerable.ofNat Nat.Partrec.Code r₂).comp (Denumerable.ofNat Nat.Partrec.Code r₁))
        refine ⟨r, fun i ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩⟩
        · obtain ⟨h₁, hm₁⟩ := (hr₁ i).1 n hn
          obtain ⟨h₂, hm₂⟩ := (hr₂ i).1 _ hm₁
          let y := (kleeneApp (DiscretePoset.of r₁) (DiscretePoset.of n)).get h₁
          have h₂' : (kleeneApp (DiscretePoset.of r₂) y).Dom := by
            simpa [y] using h₂
          have hmem : (kleeneApp (DiscretePoset.of r₂) y).get h₂' ∈
              kleeneApp (DiscretePoset.of r) (DiscretePoset.of n) := by
            dsimp only [r]; rw [kleeneApp_code_comp, Part.mem_bind_iff]
            exact ⟨y, Part.get_mem h₁, Part.get_mem h₂'⟩
          refine ⟨hmem.1, ?_⟩
          rw [Part.get_eq_of_mem hmem hmem.1]
          simpa [y] using hm₂
        · obtain ⟨h₁, hm₁⟩ := (hr₁ i).2 n hn
          obtain ⟨h₂, hm₂⟩ := (hr₂ i).2 _ hm₁
          let y := (kleeneApp (DiscretePoset.of r₁) (DiscretePoset.of n)).get h₁
          have h₂' : (kleeneApp (DiscretePoset.of r₂) y).Dom := by
            simpa [y] using h₂
          have hmem : (kleeneApp (DiscretePoset.of r₂) y).get h₂' ∈
              kleeneApp (DiscretePoset.of r) (DiscretePoset.of n) := by
            dsimp only [r]; rw [kleeneApp_code_comp, Part.mem_bind_iff]
            exact ⟨y, Part.get_mem h₁, Part.get_mem h₂'⟩
          refine ⟨hmem.1, ?_⟩
          rw [Part.get_eq_of_mem hmem hmem.1]
          simpa [y] using hm₂ }

/-- Ordering on `graysonMRPreorderedSet I`. -/
@[simp, grind =] theorem graysonMRPreorderedSet_le_iff (I : Type)
    {α β : I → GraysonMRPred} :
    (graysonMRPreorderedSet I).le α β ↔
      ∃ r : ℕ, ∀ i : I,
        (∀ n ∈ (α i).snd,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).snd) ∧
        (∀ n ∈ (α i).fst,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).fst) :=
  iff_of_eq ((graysonMRPreorderedSet I).le_def α β)

/-- Grayson's modified realizability indexed preorder `M : Setᵒᵖ → Preorder`
(`{graysonstopos}`). -/
@[expose] def graysonMRIndexedPreorder : IndexedPreorder.{0, 0} where
  obj := graysonMRPreorderedSet
  reindex {I J} f :=
    { toFun := fun (α : J → GraysonMRPred) ↦ α ∘ f
      monotone' := fun α β h ↦ by
        obtain ⟨r, hr⟩ := (graysonMRPreorderedSet_le_iff J (α := α) (β := β)).mp h
        exact (graysonMRPreorderedSet_le_iff I
          (α := fun i ↦ α (f i)) (β := fun i ↦ β (f i))).mpr ⟨r, fun i ↦ hr (f i)⟩ }
  reindex_id _ α := PreorderedSet.equiv_refl _ α
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _

/-- Fiber preorder of `graysonMRIndexedPreorder` over `I`. -/
@[simp, grind =] theorem graysonMRIndexedPreorder_obj (I : Type) :
    graysonMRIndexedPreorder.obj I = graysonMRPreorderedSet I := by rfl

/-- Reindexing in `graysonMRIndexedPreorder` is precomposition `α ∘ f`. -/
@[simp, grind =] theorem graysonMRIndexedPreorder_reindex {I J : Type} (f : I → J)
    (α : J → GraysonMRPred) : graysonMRIndexedPreorder.reindex f α = α ∘ f := by rfl

end GraysonMRDef

/-! ### Section 7.2: Embedding into `Pow(K_1)^→` and Equivalence `{MRTequiv}` -/

section MRTequiv

/-- Underlying set of a lower set in `kleeneArrowAlgebra.carrier`. -/
def kleeneLowerSetCarrier (s : kleeneArrowAlgebra.carrier) : Set (DiscretePoset ℕ) :=
  @LowerSet.carrier (DiscretePoset ℕ)
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder.toLE s

/-- Embed a set of natural numbers as a lower set in `kleeneArrowAlgebra.carrier`. -/
def discreteLowerSet (X : Set ℕ) : kleeneArrowAlgebra.carrier :=
  @LowerSet.mk (DiscretePoset ℕ)
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder.toLE
    { x : DiscretePoset ℕ | x.val ∈ X }
    (fun a b hab ha ↦ by
      let _ : PartialApplicativePoset (DiscretePoset ℕ) :=
        kleeneFirstPCA.toPartialApplicativePoset
      have heq : b = a :=
        (PartialApplicativePoset.isDiscrete_iff.mp
          PartialCombinatoryAlgebra.kleeneFirstPCA_isDiscrete) b a hab
      exact heq ▸ ha)

/-- Membership in `kleeneLowerSetCarrier (discreteLowerSet X)` coincides with `x.val ∈ X`. -/
@[simp, grind =] theorem mem_discreteLowerSet_iff {X : Set ℕ} {x : DiscretePoset ℕ} :
    x ∈ kleeneLowerSetCarrier (discreteLowerSet X) ↔ x.val ∈ X :=
  Iff.rfl

private lemma kleene_le_iff {x y : kleeneArrowAlgebra.carrier} :
    kleeneArrowAlgebra.toArrowStructure.le x y ↔
      ∀ a : DiscretePoset ℕ, a ∈ kleeneLowerSetCarrier x → a ∈ kleeneLowerSetCarrier y :=
  (@pcaArrowStructure_le_iff (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset x y).trans
    Iff.rfl

/-- Embed a `GraysonMRPred` into `SierpinskiPair kleeneArrowAlgebra.toArrowStructure`. -/
def GraysonMRPred.toSierpinskiPair (p : GraysonMRPred) :
    (kleeneArrowAlgebra.sierpinski kleeneArrowAlgebra_isBinaryImplicative).carrier where
  fst := discreteLowerSet p.fst
  snd := discreteLowerSet p.snd
  le_snd := kleene_le_iff.mpr fun _ hx ↦ p.subset_snd hx

@[simp, grind =] theorem GraysonMRPred.toSierpinskiPair_fst (p : GraysonMRPred) :
    p.toSierpinskiPair.fst = discreteLowerSet p.fst := by rfl

@[simp, grind =] theorem GraysonMRPred.toSierpinskiPair_snd (p : GraysonMRPred) :
    p.toSierpinskiPair.snd = discreteLowerSet p.snd := by rfl

/-- Membership in the modification subtripos `(A^→)^j` reduces to `(⊥, ⊤) ≤ α` in `P(I)`. -/
theorem sierpinski_modification_mem_iff_botTop_le (A : ArrowAlgebra.{u})
    (hbin : A.toArrowStructure.IsBinaryImplicative) {I : Type*}
    (α : I → (A.sierpinski hbin).carrier) :
    ((A.sierpinski hbin).piUniformPreHeyting I).le (A.modificationNucleus hbin ∘ α) α ↔
      ((A.sierpinski hbin).piUniformPreHeyting I).le
        (fun _ ↦ botTopPair A.toArrowStructure) α := by
  let S := A.sierpinski hbin
  let H := S.piUniformPreHeyting I
  let bt : I → S.carrier := fun _ ↦ botTopPair A.toArrowStructure
  have hsup : A.modificationNucleus hbin ∘ α = H.sup α bt := by
    funext i; rfl
  rw [hsup]
  exact ⟨fun h ↦ H.le_trans (H.le_sup_right α bt) h, fun h ↦ H.sup_le (H.le_refl α) h⟩

private lemma pca_botTop_le_iff {P : Type u} [PartialCombinatoryAlgebra P] {I : Type*}
    (α : I → ((pcaArrowAlgebra P).sierpinski
      (pcaArrowStructure_isBinaryImplicative P)).carrier) :
    (((pcaArrowAlgebra P).sierpinski
        (pcaArrowStructure_isBinaryImplicative P)).piUniformPreHeyting I).le
      (fun _ ↦ botTopPair (pcaArrowAlgebra P).toArrowStructure) α ↔
      ∃ a : P, a ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧
        ∀ i : I, a ∈ (@LowerSet.carrier P _ (α i).snd) := by
  let S := (pcaArrowAlgebra P).sierpinski (pcaArrowStructure_isBinaryImplicative P)
  let bt : S.carrier := botTopPair (pcaArrowAlgebra P).toArrowStructure
  let b₀ : LowerSet P := bt.fst
  let b₁ : LowerSet P := bt.snd
  let g₀ : I → LowerSet P := fun i ↦ (α i).fst
  let g₁ : I → LowerSet P := fun i ↦ (α i).snd
  let lhs : LowerSet P := ⨅ i : I, (pcaDownSetHimp b₀ (g₀ i) ⊓ pcaDownSetHimp b₁ (g₁ i))
  have h1 := ArrowAlgebra.sierpinski_iInf_fst (pcaArrowAlgebra P)
    (pcaArrowStructure_isBinaryImplicative P) (fun i ↦ S.himp bt (α i))
  have h2 : (fun i ↦ (S.himp bt (α i)).fst) =
      fun i ↦ pcaDownSetHimp b₀ (g₀ i) ⊓ pcaDownSetHimp b₁ (g₁ i) := by
    funext i
    exact (ArrowAlgebra.sierpinski_himp_fst (pcaArrowAlgebra P)
      (pcaArrowStructure_isBinaryImplicative P) bt (α i)).trans (pcaArrowStructure_inf _ _)
  let rhs₁ : I → LowerSet P := fun i ↦ pcaDownSetHimp b₀ (g₀ i) ⊓ pcaDownSetHimp b₁ (g₁ i)
  have h3 : (pcaArrowAlgebra P).iInf rhs₁ = lhs :=
    pcaArrowStructure_iInf (P := P) rhs₁
  have hmem : (S.piUniformPreHeyting I).le (fun _ ↦ bt) α ↔ lhs ∈ pcaDownSetSep P :=
    (ArrowAlgebra.piUniformPreHeyting_le_iff S I).trans
      ((ArrowAlgebra.mem_sierpinski_sep_iff (pcaArrowAlgebra P)
        (pcaArrowStructure_isBinaryImplicative P)).trans
        (iff_of_eq (congrArg (· ∈ pcaDownSetSep P)
          (h1.trans ((congrArg (pcaArrowAlgebra P).iInf h2).trans h3)))))
  refine hmem.trans ((mem_pcaDownSetSep_iff (P := P)).trans ?_)
  have hbot : b₀ = (⊥ : LowerSet P) := (botTopPair_fst _).trans (pcaArrowStructure_bot P)
  have htop : b₁ = (⊤ : LowerSet P) := (botTopPair_snd _).trans (pcaArrowStructure_top P)
  constructor
  · rintro ⟨r, hr, hr_filt⟩
    have hr' : ∀ i : I, ∀ x : P,
        ∃ h : (PartialApplicativePoset.app r x).Dom,
          (PartialApplicativePoset.app r x).get h ∈ g₁ i := by
      intro i x
      have hiInf : r ∈ lhs := hr
      dsimp only [lhs] at hiInf
      rw [LowerSet.mem_iInf_iff] at hiInf
      have hinf := hiInf i
      rw [LowerSet.mem_inf_iff, mem_pcaDownSetHimp_iff, mem_pcaDownSetHimp_iff] at hinf
      have hxtop : x ∈ b₁ := by rw [htop]; exact LowerSet.mem_top
      exact hinf.2 x hxtop
    rcases isEmpty_or_nonempty I with hEmp | ⟨⟨i₀⟩⟩
    · exact ⟨PartialCombinatoryAlgebra.kComb, PartialCombinatoryAlgebra.kComb_mem,
        fun i ↦ hEmp.elim i⟩
    · obtain ⟨hdom, _⟩ := hr' i₀ PartialCombinatoryAlgebra.kComb
      refine ⟨(PartialApplicativePoset.app r PartialCombinatoryAlgebra.kComb).get hdom,
        PartialCombinatoryAlgebra.isFilter.app_mem hdom hr_filt
          PartialCombinatoryAlgebra.kComb_mem, fun i ↦ ?_⟩
      obtain ⟨_, hmem'⟩ := hr' i PartialCombinatoryAlgebra.kComb
      exact hmem'
  · rintro ⟨a, ha_filt, ha⟩
    let r : P := (PartialApplicativePoset.app PartialCombinatoryAlgebra.kComb a).get
      (PartialCombinatoryAlgebra.kComb_dom₁ a)
    have hr_filt : r ∈ (PartialCombinatoryAlgebra.filter : Set P) :=
      PartialCombinatoryAlgebra.isFilter.app_mem (PartialCombinatoryAlgebra.kComb_dom₁ a)
        PartialCombinatoryAlgebra.kComb_mem ha_filt
    refine ⟨r, ?_, hr_filt⟩
    dsimp only [lhs]
    rw [LowerSet.mem_iInf_iff]
    intro i
    rw [LowerSet.mem_inf_iff, mem_pcaDownSetHimp_iff, mem_pcaDownSetHimp_iff]
    refine ⟨fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · rw [hbot] at hx; exact False.elim hx
    · refine ⟨PartialCombinatoryAlgebra.kComb_dom₂ a x, ?_⟩
      rw [PartialCombinatoryAlgebra.kComb_app a x]
      exact ha i

private lemma pca_subtripos_le_iff {P : Type u} [PartialCombinatoryAlgebra P] {I : Type*}
    (α β : I → ((pcaArrowAlgebra P).sierpinski
      (pcaArrowStructure_isBinaryImplicative P)).carrier) :
    (((pcaArrowAlgebra P).sierpinski
        (pcaArrowStructure_isBinaryImplicative P)).piUniformPreHeyting I).le α β ↔
      ∃ r : P, r ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧ ∀ i : I,
        (∀ x : P, x ∈ (@LowerSet.carrier P _ (α i).snd) →
          ∃ h : (PartialApplicativePoset.app r x).Dom,
            (PartialApplicativePoset.app r x).get h ∈ (@LowerSet.carrier P _ (β i).snd)) ∧
        (∀ x : P, x ∈ (@LowerSet.carrier P _ (α i).fst) →
          ∃ h : (PartialApplicativePoset.app r x).Dom,
            (PartialApplicativePoset.app r x).get h ∈ (@LowerSet.carrier P _ (β i).fst)) := by
  let S := (pcaArrowAlgebra P).sierpinski (pcaArrowStructure_isBinaryImplicative P)
  let f₀ : I → LowerSet P := fun i ↦ (α i).fst
  let f₁ : I → LowerSet P := fun i ↦ (α i).snd
  let g₀ : I → LowerSet P := fun i ↦ (β i).fst
  let g₁ : I → LowerSet P := fun i ↦ (β i).snd
  let lhs : LowerSet P := ⨅ i : I, (pcaDownSetHimp (f₀ i) (g₀ i) ⊓ pcaDownSetHimp (f₁ i) (g₁ i))
  have h1 := ArrowAlgebra.sierpinski_iInf_fst (pcaArrowAlgebra P)
    (pcaArrowStructure_isBinaryImplicative P) (fun i ↦ S.himp (α i) (β i))
  have h2 : (fun i ↦ (S.himp (α i) (β i)).fst) =
      fun i ↦ pcaDownSetHimp (f₀ i) (g₀ i) ⊓ pcaDownSetHimp (f₁ i) (g₁ i) := by
    funext i
    exact (ArrowAlgebra.sierpinski_himp_fst (pcaArrowAlgebra P)
      (pcaArrowStructure_isBinaryImplicative P) (α i) (β i)).trans (pcaArrowStructure_inf _ _)
  let rhs₁ : I → LowerSet P := fun i ↦ pcaDownSetHimp (f₀ i) (g₀ i) ⊓ pcaDownSetHimp (f₁ i) (g₁ i)
  have h3 : (pcaArrowAlgebra P).iInf rhs₁ = lhs :=
    pcaArrowStructure_iInf (P := P) rhs₁
  have hmem : (S.piUniformPreHeyting I).le α β ↔ lhs ∈ pcaDownSetSep P :=
    (ArrowAlgebra.piUniformPreHeyting_le_iff S I).trans
      ((ArrowAlgebra.mem_sierpinski_sep_iff (pcaArrowAlgebra P)
        (pcaArrowStructure_isBinaryImplicative P)).trans
        (iff_of_eq (congrArg (· ∈ pcaDownSetSep P)
          (h1.trans ((congrArg (pcaArrowAlgebra P).iInf h2).trans h3)))))
  refine hmem.trans ((mem_pcaDownSetSep_iff (P := P)).trans ?_)
  constructor
  · rintro ⟨r, hr, hr_filt⟩
    refine ⟨r, hr_filt, fun i ↦ ?_⟩
    have hiInf : r ∈ lhs := hr
    dsimp only [lhs] at hiInf
    rw [LowerSet.mem_iInf_iff] at hiInf
    have hinf := hiInf i
    rw [LowerSet.mem_inf_iff, mem_pcaDownSetHimp_iff, mem_pcaDownSetHimp_iff] at hinf
    exact ⟨hinf.2, hinf.1⟩
  · rintro ⟨r, hr_filt, hr⟩
    refine ⟨r, ?_, hr_filt⟩
    dsimp only [lhs]
    rw [LowerSet.mem_iInf_iff]
    intro i
    rw [LowerSet.mem_inf_iff, mem_pcaDownSetHimp_iff, mem_pcaDownSetHimp_iff]
    exact ⟨(hr i).2, (hr i).1⟩

private lemma kleene_botTop_le_iff_exists_mem_snd {I : Type}
    (α : I → (kleeneArrowAlgebra.sierpinski kleeneArrowAlgebra_isBinaryImplicative).carrier) :
    ((kleeneArrowAlgebra.sierpinski kleeneArrowAlgebra_isBinaryImplicative).piUniformPreHeyting
      I).le (fun _ ↦ botTopPair kleeneArrowAlgebra.toArrowStructure) α ↔
      ∃ a : DiscretePoset ℕ, ∀ i : I, a ∈ kleeneLowerSetCarrier (α i).snd := by
  have hfilt : @PartialCombinatoryAlgebra.filter (DiscretePoset ℕ) kleeneFirstPCA = Set.univ :=
    PartialApplicativePoset.isAbsoluteFilter_iff.mp
      PartialCombinatoryAlgebra.kleeneFirstPCA_isAbsolute
  refine (@pca_botTop_le_iff (DiscretePoset ℕ) kleeneFirstPCA I α).trans ?_
  constructor
  · rintro ⟨a, _, ha⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, hfilt.symm ▸ Set.mem_univ a, ha⟩

private theorem kleene_subtripos_le_iff_grayson {I : Type}
    (α β : I → (kleeneArrowAlgebra.sierpinski kleeneArrowAlgebra_isBinaryImplicative).carrier) :
    ((kleeneArrowAlgebra.sierpinski kleeneArrowAlgebra_isBinaryImplicative).piUniformPreHeyting
      I).le α β ↔
      ∃ r : ℕ, ∀ i : I,
        (∀ x : DiscretePoset ℕ, x ∈ kleeneLowerSetCarrier (α i).snd →
          ∃ h : (kleeneApp (DiscretePoset.of r) x).Dom,
            (kleeneApp (DiscretePoset.of r) x).get h ∈ kleeneLowerSetCarrier (β i).snd) ∧
        (∀ x : DiscretePoset ℕ, x ∈ kleeneLowerSetCarrier (α i).fst →
          ∃ h : (kleeneApp (DiscretePoset.of r) x).Dom,
            (kleeneApp (DiscretePoset.of r) x).get h ∈ kleeneLowerSetCarrier (β i).fst) := by
  have hfilt : @PartialCombinatoryAlgebra.filter (DiscretePoset ℕ) kleeneFirstPCA = Set.univ :=
    PartialApplicativePoset.isAbsoluteFilter_iff.mp
      PartialCombinatoryAlgebra.kleeneFirstPCA_isAbsolute
  refine (@pca_subtripos_le_iff (DiscretePoset ℕ) kleeneFirstPCA I α β).trans ?_
  constructor
  · rintro ⟨r, _, hr⟩
    refine ⟨r.val, fun i ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · obtain ⟨h, hm⟩ := (hr i).1 x hx
      have happ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x =
          kleeneApp (DiscretePoset.of r.val) x := by
        rw [DiscretePoset.of_val, PartialCombinatoryAlgebra.kleeneFirstPCA_app]
      have h' : (kleeneApp (DiscretePoset.of r.val) x).Dom := happ ▸ h
      have hget : (kleeneApp (DiscretePoset.of r.val) x).get h' =
          (@PartialApplicativePoset.app (DiscretePoset ℕ)
            kleeneFirstPCA.toPartialApplicativePoset r x).get h := by
        refine Part.get_eq_of_mem ?_ h'
        rw [← happ]
        exact Part.get_mem h
      exact ⟨h', hget.symm ▸ hm⟩
    · obtain ⟨h, hm⟩ := (hr i).2 x hx
      have happ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x =
          kleeneApp (DiscretePoset.of r.val) x := by
        rw [DiscretePoset.of_val, PartialCombinatoryAlgebra.kleeneFirstPCA_app]
      have h' : (kleeneApp (DiscretePoset.of r.val) x).Dom := happ ▸ h
      have hget : (kleeneApp (DiscretePoset.of r.val) x).get h' =
          (@PartialApplicativePoset.app (DiscretePoset ℕ)
            kleeneFirstPCA.toPartialApplicativePoset r x).get h := by
        refine Part.get_eq_of_mem ?_ h'
        rw [← happ]
        exact Part.get_mem h
      exact ⟨h', hget.symm ▸ hm⟩
  · rintro ⟨r, hr⟩
    refine ⟨DiscretePoset.of r, hfilt.symm ▸ Set.mem_univ _, fun i ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · obtain ⟨h, hm⟩ := (hr i).1 x hx
      have happ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x =
          kleeneApp (DiscretePoset.of r) x :=
        PartialCombinatoryAlgebra.kleeneFirstPCA_app _ _
      have h' : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).Dom := happ.symm ▸ h
      have hget : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).get h' =
          (kleeneApp (DiscretePoset.of r) x).get h := by
        refine Part.get_eq_of_mem ?_ h'
        rw [happ]
        exact Part.get_mem h
      exact ⟨h', hget.symm ▸ hm⟩
    · obtain ⟨h, hm⟩ := (hr i).2 x hx
      have happ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x =
          kleeneApp (DiscretePoset.of r) x :=
        PartialCombinatoryAlgebra.kleeneFirstPCA_app _ _
      have h' : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).Dom := happ.symm ▸ h
      have hget : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).get h' =
          (kleeneApp (DiscretePoset.of r) x).get h := by
        refine Part.get_eq_of_mem ?_ h'
        rw [happ]
        exact Part.get_mem h
      exact ⟨h', hget.symm ▸ hm⟩

private theorem graysonMR_le_iff_toSierpinskiPair_le (I : Type) (α β : I → GraysonMRPred) :
    (graysonMRPreorderedSet I).le α β ↔
      ((kleeneArrowAlgebra.sierpinski kleeneArrowAlgebra_isBinaryImplicative).piUniformPreHeyting
        I).le (fun i ↦ (α i).toSierpinskiPair) (fun i ↦ (β i).toSierpinskiPair) := by
  rw [graysonMRPreorderedSet_le_iff, kleene_subtripos_le_iff_grayson]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · obtain ⟨hdom, hmem⟩ := (hr i).1 x.val (mem_discreteLowerSet_iff.mp hx)
      exact ⟨hdom, mem_discreteLowerSet_iff.mpr hmem⟩
    · obtain ⟨hdom, hmem⟩ := (hr i).2 x.val (mem_discreteLowerSet_iff.mp hx)
      exact ⟨hdom, mem_discreteLowerSet_iff.mpr hmem⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩⟩
    · obtain ⟨hdom, hmem⟩ := (hr i).1 (DiscretePoset.of n) (mem_discreteLowerSet_iff.mpr hn)
      exact ⟨hdom, mem_discreteLowerSet_iff.mp hmem⟩
    · obtain ⟨hdom, hmem⟩ := (hr i).2 (DiscretePoset.of n) (mem_discreteLowerSet_iff.mpr hn)
      exact ⟨hdom, mem_discreteLowerSet_iff.mp hmem⟩

/-- Involution on `ℕ` swapping `0` and `a` while fixing all other natural numbers. -/
def swapZero (a x : ℕ) : ℕ :=
  if x = 0 then a else if x = a then 0 else x

/-- Evaluating `swapZero a` at `0` returns `a`. -/
theorem swapZero_zero (a : ℕ) : swapZero a 0 = a := by
  simp [swapZero]

/-- `swapZero a` is an involution on `ℕ`. -/
theorem swapZero_invol (a x : ℕ) : swapZero a (swapZero a x) = x := by
  dsimp only [swapZero]
  split_ifs <;> omega

/-- `swapZero a` is injective on `ℕ`. -/
theorem swapZero_inj {a x y : ℕ} (h : swapZero a x = swapZero a y) : x = y := by
  simpa [swapZero_invol] using congrArg (swapZero a) h

private lemma primrec_swapZero (a : ℕ) : Primrec (swapZero a) :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const a)
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const a)) (Primrec.const 0) Primrec.id)

private lemma computable_swapZero (a : ℕ) : Computable (swapZero a) :=
  (primrec_swapZero a).to_comp

/-- Every transposition `swapZero a` is realized by a partial recursive code in `K₁`. -/
theorem exists_swapZero_code (a : ℕ) :
    ∃ e : ℕ, ∀ n : ℕ,
      kleeneApp (DiscretePoset.of e) (DiscretePoset.of n) =
        Part.some (DiscretePoset.of (swapZero a n)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (computable_swapZero a))
  refine ⟨Encodable.encode c, fun n ↦ ?_⟩
  rw [PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode]
  have hcn : c.eval n = Part.some (swapZero a n) := congrFun hc n
  change (c.eval n).map DiscretePoset.of = _
  rw [hcn, Part.map_some]

/-- Natural transformation `F : M → P^j` embedding Grayson's modified realizability indexed
preorder into the subtripos `P^j` of `Pow(K_1)^→` (`{MRTequiv}`). -/
noncomputable def graysonMRToSubtriposNatTrans :
    IndexedPreorderNatTrans graysonMRIndexedPreorder
      ((kleeneArrowAlgebra.sierpinski
          kleeneArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        (kleeneArrowAlgebra.modificationNucleus kleeneArrowAlgebra_isBinaryImplicative)
        (kleeneArrowAlgebra.isNucleus_modificationNucleus
          kleeneArrowAlgebra_isBinaryImplicative)) where
  app I :=
    { toFun := fun (α : I → GraysonMRPred) ↦ ⟨fun i ↦ (α i).toSierpinskiPair, by
        rw [sierpinski_modification_mem_iff_botTop_le, kleene_botTop_le_iff_exists_mem_snd]
        refine ⟨DiscretePoset.of 0, fun i ↦ ?_⟩
        exact mem_discreteLowerSet_iff.mpr (α i).zero_mem⟩
      monotone' := fun (α β : I → GraysonMRPred) h ↦
        (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr
          ((graysonMR_le_iff_toSierpinskiPair_le I α β).mp h) }
  naturality _ _ := PreorderedSet.equiv_refl _ _

/-- Underlying function of `graysonMRToSubtriposNatTrans.app I α` at `i`. -/
@[simp, grind =] theorem graysonMRToSubtriposNatTrans_app_apply (I : Type)
    (α : I → GraysonMRPred) (i : I) :
    (graysonMRToSubtriposNatTrans.app I α).1 i = (α i).toSierpinskiPair := by rfl

/-- `graysonMRToSubtriposNatTrans` is pointwise full and faithful (`{MRTequiv}`). -/
theorem graysonMRToSubtriposNatTrans_isPointwiseFullyFaithful :
    graysonMRToSubtriposNatTrans.IsPointwiseFullyFaithful := by
  rw [IndexedPreorderNatTrans.isPointwiseFullyFaithful_iff]
  intro I α β h
  exact (graysonMR_le_iff_toSierpinskiPair_le I α β).mpr
    ((ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mp h)

/-- `graysonMRToSubtriposNatTrans` is pointwise essentially surjective (`{MRTequiv}`,
`{equivvsequiv}`). -/
theorem graysonMRToSubtriposNatTrans_isPointwiseEssSurj :
    graysonMRToSubtriposNatTrans.IsPointwiseEssSurj := by
  rw [IndexedPreorderNatTrans.isPointwiseEssSurj_iff]
  intro I α
  obtain ⟨a, ha⟩ := (kleene_botTop_le_iff_exists_mem_snd α.1).mp
    ((sierpinski_modification_mem_iff_botTop_le kleeneArrowAlgebra
      kleeneArrowAlgebra_isBinaryImplicative α.1).mp α.2)
  obtain ⟨e, he⟩ := exists_swapZero_code a.val
  let β : I → GraysonMRPred := fun i ↦
    { fst := { n : ℕ | DiscretePoset.of (swapZero a.val n) ∈ kleeneLowerSetCarrier (α.1 i).fst }
      snd := { n : ℕ | DiscretePoset.of (swapZero a.val n) ∈ kleeneLowerSetCarrier (α.1 i).snd }
      subset_snd := fun _ hn ↦ (kleene_le_iff.mp (α.1 i).le_snd) _ hn
      zero_mem := by
        change DiscretePoset.of (swapZero a.val 0) ∈ kleeneLowerSetCarrier (α.1 i).snd
        rw [swapZero_zero, DiscretePoset.of_val]
        exact ha i }
  refine ⟨β, (PreorderedSet.equiv_iff _).mpr ⟨
    (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr
      ((kleene_subtripos_le_iff_grayson _ _).mpr ?_),
    (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr
      ((kleene_subtripos_le_iff_grayson _ _).mpr ?_)⟩⟩
  · refine ⟨e, fun i ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · have hdom : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      refine ⟨hdom, ?_⟩
      have hmem : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      rw [Part.get_eq_of_mem hmem hdom]
      exact mem_discreteLowerSet_iff.mp hx
    · have hdom : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      refine ⟨hdom, ?_⟩
      have hmem : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      rw [Part.get_eq_of_mem hmem hdom]
      exact mem_discreteLowerSet_iff.mp hx
  · refine ⟨e, fun i ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · have hdom : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      refine ⟨hdom, ?_⟩
      have hmem : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      rw [Part.get_eq_of_mem hmem hdom]
      refine mem_discreteLowerSet_iff.mpr ?_
      change DiscretePoset.of (swapZero a.val (swapZero a.val x.val)) ∈
        kleeneLowerSetCarrier (α.1 i).snd
      rw [swapZero_invol, DiscretePoset.of_val]
      exact hx
    · have hdom : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      refine ⟨hdom, ?_⟩
      have hmem : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      rw [Part.get_eq_of_mem hmem hdom]
      refine mem_discreteLowerSet_iff.mpr ?_
      change DiscretePoset.of (swapZero a.val (swapZero a.val x.val)) ∈
        kleeneLowerSetCarrier (α.1 i).fst
      rw [swapZero_invol, DiscretePoset.of_val]
      exact hx

/-- Indexed preorder equivalence between `graysonMRIndexedPreorder` and the subtripos `P^j` of
`Pow(K_1)^→` (`{MRTequiv}`, using choice via `IndexedPreorderEquiv.ofNatTrans`). -/
noncomputable def graysonMREquivSubtripos :
    IndexedPreorderEquiv graysonMRIndexedPreorder
      ((kleeneArrowAlgebra.sierpinski
          kleeneArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        (kleeneArrowAlgebra.modificationNucleus kleeneArrowAlgebra_isBinaryImplicative)
        (kleeneArrowAlgebra.isNucleus_modificationNucleus
          kleeneArrowAlgebra_isBinaryImplicative)) :=
  IndexedPreorderEquiv.ofNatTrans graysonMRToSubtriposNatTrans
    graysonMRToSubtriposNatTrans_isPointwiseFullyFaithful
    graysonMRToSubtriposNatTrans_isPointwiseEssSurj

/-- Indexed preorder equivalence between `graysonMRIndexedPreorder` and the arrow tripos of the
modification `kleeneArrowAlgebra.modification` (`{MRTequiv}`). -/
noncomputable def graysonMREquivModification :
    IndexedPreorderEquiv graysonMRIndexedPreorder
      (kleeneArrowAlgebra.modification
        kleeneArrowAlgebra_isBinaryImplicative).arrowTripos.toIndexedPreorder :=
  graysonMREquivSubtripos.trans
    ((ArrowAlgebra.subalgebraEquivSubtripos
      (kleeneArrowAlgebra.sierpinski kleeneArrowAlgebra_isBinaryImplicative)
      (kleeneArrowAlgebra.modificationNucleus kleeneArrowAlgebra_isBinaryImplicative)
      (kleeneArrowAlgebra.isNucleus_modificationNucleus
        kleeneArrowAlgebra_isBinaryImplicative)).symm)

/-- Grayson's modified realizability tripos `M` equipped with a `SetTripos.{0, 0}` structure
transported from the modification of `kleeneArrowAlgebra` (`{MRTequiv}`). -/
@[expose] noncomputable def graysonMRTripos : SetTripos.{0, 0} :=
  SetTripos.ofIndexedPreorderEquiv graysonMREquivModification

/-- Underlying indexed preorder of `graysonMRTripos` is `graysonMRIndexedPreorder`. -/
@[simp, grind =] theorem graysonMRTripos_toIndexedPreorder :
    graysonMRTripos.toIndexedPreorder = graysonMRIndexedPreorder := by rfl

/-- Fiber ordering on `graysonMRTripos` coincides with `graysonMRPreorderedSet I`. -/
@[simp, grind =] theorem graysonMRTripos_le_iff (I : Type)
    {α β : I → GraysonMRPred} :
    (graysonMRTripos.obj I).le α β ↔ (graysonMRPreorderedSet I).le α β :=
  (SetTripos.ofIndexedPreorderEquiv_le_iff graysonMREquivModification I).trans Iff.rfl

/-- Non-vacuity witness: the fiber of `graysonMRTripos` over `PUnit` is nontrivial and has
logically distinct predicates (`{MRTequiv}`). -/
theorem exists_graysonMRTripos_nontrivial :
    Nontrivial (graysonMRTripos.obj PUnit).carrier ∧
      ∃ α β : (graysonMRTripos.obj PUnit).carrier,
        (graysonMRTripos.obj PUnit).le α β ∧ ¬ (graysonMRTripos.obj PUnit).le β α := by
  let p₀ : GraysonMRPred := ⟨∅, {0}, Set.empty_subset _, Set.mem_singleton 0⟩
  let p₁ : GraysonMRPred := ⟨{0}, {0}, Set.Subset.rfl, Set.mem_singleton 0⟩
  let α₀ : PUnit → GraysonMRPred := fun _ ↦ p₀
  let α₁ : PUnit → GraysonMRPred := fun _ ↦ p₁
  refine ⟨⟨⟨α₀, α₁, fun h ↦ ?_⟩⟩, α₀, α₁, ?_, ?_⟩
  · have hmem : (0 : ℕ) ∈ (α₁ PUnit.unit).fst := Set.mem_singleton 0
    rw [← h] at hmem
    exact hmem
  · refine (graysonMRTripos_le_iff PUnit).mpr ((graysonMRPreorderedSet_le_iff PUnit).mpr ?_)
    refine ⟨Encodable.encode Nat.Partrec.Code.id, fun _ ↦ ⟨fun n hn ↦ ?_, fun _ hn ↦ hn.elim⟩⟩
    have hdom : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
        (DiscretePoset.of n)).Dom := by
      rw [kleeneApp_code_id]; exact Part.some_dom _
    refine ⟨hdom, ?_⟩
    have hmem : DiscretePoset.of n ∈
        kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
          (DiscretePoset.of n) := by
      rw [kleeneApp_code_id]; exact Part.mem_some _
    rw [Part.get_eq_of_mem hmem hdom]
    exact hn
  · intro h
    obtain ⟨r, hr⟩ :=
      (graysonMRPreorderedSet_le_iff PUnit).mp ((graysonMRTripos_le_iff PUnit).mp h)
    obtain ⟨_, hmem⟩ := (hr PUnit.unit).2 0 (Set.mem_singleton 0)
    exact hmem

/-- Non-vacuity witness for `ArrowAlgebra.modification`: `kleeneArrowAlgebra.modification` has a
nontrivial carrier. -/
theorem exists_modification_nontrivial :
    ∃ (A : ArrowAlgebra.{0}) (hbin : A.toArrowStructure.IsBinaryImplicative),
      Nontrivial (A.modification hbin).carrier := by
  let x₀ : (kleeneArrowAlgebra.modification kleeneArrowAlgebra_isBinaryImplicative).carrier :=
    ⟨kleeneArrowAlgebra.bot, kleeneArrowAlgebra.bot, kleeneArrowAlgebra.le_refl _⟩
  let x₁ : (kleeneArrowAlgebra.modification kleeneArrowAlgebra_isBinaryImplicative).carrier :=
    ⟨kleeneArrowAlgebra.top, kleeneArrowAlgebra.top, kleeneArrowAlgebra.le_refl _⟩
  refine ⟨kleeneArrowAlgebra, kleeneArrowAlgebra_isBinaryImplicative, ⟨⟨x₀, x₁, fun h ↦ ?_⟩⟩⟩
  have hfst : kleeneArrowAlgebra.bot = kleeneArrowAlgebra.top := congrArg SierpinskiPair.fst h
  let _ : PartialApplicativePoset (DiscretePoset ℕ) :=
    kleeneFirstPCA.toPartialApplicativePoset
  let _ : PartialOrder (DiscretePoset ℕ) := kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
  have htop : kleeneArrowAlgebra.top = (⊤ : LowerSet (DiscretePoset ℕ)) :=
    @pcaArrowStructure_top (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset
  have hbot : kleeneArrowAlgebra.bot = (⊥ : LowerSet (DiscretePoset ℕ)) :=
    @pcaArrowStructure_bot (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset
  have heq : (⊥ : LowerSet (DiscretePoset ℕ)) = (⊤ : LowerSet (DiscretePoset ℕ)) := by
    rw [← hbot, ← htop, hfst]
  have hmem : DiscretePoset.of 0 ∈ (⊥ : LowerSet (DiscretePoset ℕ)) := by
    rw [heq]; exact LowerSet.mem_top
  exact hmem

end MRTequiv

end Papers.arxiv_2308_14096
