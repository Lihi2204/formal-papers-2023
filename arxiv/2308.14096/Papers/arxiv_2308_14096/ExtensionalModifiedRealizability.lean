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

public import Papers.arxiv_2308_14096.ModifiedRealizability
public import Papers.arxiv_2308_14096.Sierpinski
public import Papers.arxiv_2308_14096.Subtriposes
public import Papers.arxiv_2308_14096.PCAApplications
public import Mathlib.Computability.Partrec

/-!
# Extensional Modified Realizability `T` and Domain-Restriction Nuclei (`arXiv:2308.14096v5`)

Formalizes the first half of Section 7.3 of Benno van den Berg and Marcus Briet,
*"Arrow algebras"* (`arXiv:2308.14096v5`), covering quasi-implicativity of `PER(P)` (yielding
`IsBinaryImplicative`), the extensional modified realizability tripos `T` (`{triposT}`,
`{PERtrip}`), an auxiliary meet-of-nuclei lemma, and the domain-restriction nucleus `k`
(`{domnucl}`(iii)), verified under standard Lean axioms.

## Main declarations

- `ArrowStructure.IsQuasiImplicative`, `perArrowStructure_isQuasiImplicative`,
  `kleenePERArrowAlgebra_isQuasiImplicative`, `perArrowAlgebra_isBinaryImplicative`:
  structural quasi-implicativity of `PER(P)` yielding `IsBinaryImplicative` (`{PERtrip}`).
- `KleenePER`, `perComap`, `diagZeroKleenePER`, `kleene_per_botTop_le_iff`,
  `kleene_per_subtripos_le_iff`: `PER(K_1)` carrier and subtripos ordering characterizations.
- `ExtMRPred`, `extMRPreorderedSet`, `extMRIndexedPreorder`, `extMRToSubtriposNatTrans`,
  `extMREquivSubtripos`, `extMREquivModification`, `extMRTripos`, `exists_extMRTripos_nontrivial`:
  equivalence between `T` and the tripos of `(PER(K_1))^m` (`{triposT}`, `{PERtrip}`).
- `ArrowAlgebra.isNucleus_meet`: general meet of nuclei on an arrow algebra (retained as
  auxiliary infrastructure).
- `perRestrictDom`, `sierpinskiRestrictDomNucleus`, `sierpinskiRestrictDomNucleus_idem`,
  `sierpinskiRestrictDomNucleus_mem_sep_iff`, `isNucleus_sierpinskiRestrictDom`:
  domain-restriction nucleus `k` on `PER(P)^→` (`{domnucl}`(iii)).

## Source correspondence

Corresponds to `arrow_algebra_revised.tex`
(`arXiv:2308.14096v5`): Section 7.3 `{triposT}` (lines 1246–1252), `{PERtrip}` (lines
1254–1260, `PER(K_1)`), and `{domnucl}` (lines 1275–1297, specifically `{domnucl}`(iii) at
lines 1282 and 1289–1293). Note: `IsQuasiImplicative` is verified here as a sufficient structural
property of `PER(P)` yielding `perArrowStructure_isBinaryImplicative` (`v5` moved
quasi-implicative prose past `\end{document}` and only needs `IsBinaryImplicative` for
`{PERtrip}`). Minor notation slips in `{triposT}` handled faithfully: `∈ PER(K_1)`
(line 1246), diagonal realizer `r ∈` (line 1249), and `Σ^X` (line 1251). Formalization notes:
None in this part.
-/

public section

namespace Papers.arxiv_2308_14096

open PartialCombinatoryAlgebra (kleeneApp kleeneFirstPCA)
open PartialApplicativePoset (DiscretePoset)

universe u

/-! ### Quasi-Implicativity of PER Arrow Structures -/

section QuasiImplicative

/-- An arrow structure `A` is quasi-implicative when implication distributes over arbitrary
nonempty infima; verified here as a sufficient structural property of `PER(P)` yielding
`perArrowStructure_isBinaryImplicative` (`{PERtrip}` in `arXiv:2308.14096v5`, which moves
quasi-implicative prose past `\end{document}`). -/
def ArrowStructure.IsQuasiImplicative (A : ArrowStructure.{u}) : Prop :=
  ∀ (a : A.carrier) (B : Set A.carrier), B.Nonempty →
    A.himp a (A.sInf B) = A.sInf ((A.himp a) '' B)

/-- Characterization of `ArrowStructure.IsQuasiImplicative`. -/
@[simp, grind =] theorem ArrowStructure.isQuasiImplicative_iff (A : ArrowStructure.{u}) :
    A.IsQuasiImplicative ↔
      ∀ (a : A.carrier) (B : Set A.carrier), B.Nonempty →
        A.himp a (A.sInf B) = A.sInf ((A.himp a) '' B) := by rfl

/-- Every quasi-implicative arrow structure is binary implicative. -/
theorem ArrowStructure.IsQuasiImplicative.isBinaryImplicative {A : ArrowStructure.{u}}
    (hq : A.IsQuasiImplicative) : A.IsBinaryImplicative := by
  rw [ArrowStructure.isBinaryImplicative_iff]
  intro a b b'
  rw [← A.sInf_pair b b', ← A.sInf_pair (A.himp a b) (A.himp a b'),
    hq a {b, b'} ⟨b, Set.mem_insert b {b'}⟩, Set.image_pair]

/-- Every `perArrowStructure P` over a partial applicative poset `P` is quasi-implicative. -/
theorem perArrowStructure_isQuasiImplicative (P : Type u) [PartialApplicativePoset P] :
    (perArrowStructure P).IsQuasiImplicative := by
  intro R B ⟨S₀, hS₀⟩
  let R' : PER P := R
  let S₀' : PER P := S₀
  let B' : Set (PER P) := B
  have hs₁ : (perArrowStructure P).sInf B = InfSet.sInf B' := perArrowStructure_sInf B'
  have hs₂ : (perArrowStructure P).sInf ((perArrowStructure P).himp R '' B) =
      InfSet.sInf ((perHimp R') '' B') := perArrowStructure_sInf _
  have hh : (perArrowStructure P).himp R ((perArrowStructure P).sInf B) =
      perHimp R' (InfSet.sInf B') := by rw [hs₁]; rfl
  rw [hh, hs₂]
  refine PER.ext (LowerSet.ext (Set.ext fun ⟨x, x'⟩ ↦ ?_))
  change (x, x') ∈ perHimp R' (InfSet.sInf B') ↔ (x, x') ∈ InfSet.sInf ((perHimp R') '' B')
  rw [PER.mem_sInf_iff, mem_perHimp_iff]
  constructor
  · rintro hx _ ⟨S, hS, rfl⟩
    rw [mem_perHimp_iff]
    intro y y' hy
    obtain ⟨h₁, h₂, hmem⟩ := hx y y' hy
    exact ⟨h₁, h₂, (PER.mem_sInf_iff.mp hmem) S hS⟩
  · intro hx y y' hy
    have hx₀ : (x, x') ∈ perHimp R' S₀' := hx (perHimp R' S₀') ⟨S₀', hS₀, rfl⟩
    rw [mem_perHimp_iff] at hx₀
    obtain ⟨h₁, h₂, _⟩ := hx₀ y y' hy
    refine ⟨h₁, h₂, PER.mem_sInf_iff.mpr fun S hS ↦ ?_⟩
    have hxS : (x, x') ∈ perHimp R' S := hx (perHimp R' S) ⟨S, hS, rfl⟩
    rw [mem_perHimp_iff] at hxS
    obtain ⟨_, _, hmem⟩ := hxS y y' hy
    exact hmem

/-- `kleenePERArrowAlgebra` is quasi-implicative, yielding `IsBinaryImplicative` as a sufficient
structural property of `PER(K_1)` for `{PERtrip}`. -/
theorem kleenePERArrowAlgebra_isQuasiImplicative :
    kleenePERArrowAlgebra.toArrowStructure.IsQuasiImplicative := by
  rw [kleenePERArrowAlgebra_toArrowStructure]
  exact @perArrowStructure_isQuasiImplicative (DiscretePoset ℕ)
    kleeneFirstPCA.toPartialApplicativePoset

/-- Binary implicativity of `(perArrowAlgebra P).toArrowStructure`. -/
theorem perArrowAlgebra_isBinaryImplicative (P : Type u) [PartialCombinatoryAlgebra P] :
    (perArrowAlgebra P).toArrowStructure.IsBinaryImplicative := by
  rw [perArrowAlgebra_toArrowStructure]
  exact perArrowStructure_isBinaryImplicative P

end QuasiImplicative

/-! ### `PER(P)^→` and `PER(ℕ)` Subtripos Helpers -/

section PERHelpers

/-- Underlying relation set of a downward-closed `PER P`. -/
@[expose] def perCarrier {P : Type u} [PartialOrder P] (R : PER P) : Set (P × P) :=
  R.toLowerSet.carrier

private theorem perCarrier_symm {P : Type u} [PartialOrder P] (R : PER P) {a b : P}
    (h : (a, b) ∈ perCarrier R) : (b, a) ∈ perCarrier R :=
  R.symm h

private theorem perCarrier_trans {P : Type u} [PartialOrder P] (R : PER P) {a b c : P}
    (h₁ : (a, b) ∈ perCarrier R) (h₂ : (b, c) ∈ perCarrier R) : (a, c) ∈ perCarrier R :=
  R.trans h₁ h₂

/-- Inclusion order on `PER P` expressed on `perCarrier`. -/
@[expose] def perLe {P : Type u} [PartialOrder P] (R S : PER P) : Prop :=
  perCarrier R ⊆ perCarrier S

theorem perLe_iff_le {P : Type u} [PartialOrder P] {R S : PER P} : R ≤ S ↔ perLe R S :=
  Iff.rfl

/-- Construct a `PER P` from a downward-closed symmetric transitive set of pairs. -/
def mkPER {P : Type u} [PartialOrder P] (s : Set (P × P))
    (hlower : IsLowerSet s)
    (hsymm : ∀ {a b : P}, (a, b) ∈ s → (b, a) ∈ s)
    (htrans : ∀ {a b c : P}, (a, b) ∈ s → (b, c) ∈ s → (a, c) ∈ s) : PER P where
  toLowerSet := ⟨s, hlower⟩
  symm' := hsymm
  trans' := htrans

@[simp, grind =] theorem mem_perCarrier_mkPER {P : Type u} [PartialOrder P] {s : Set (P × P)}
    {hlower : IsLowerSet s}
    {hsymm : ∀ {a b : P}, (a, b) ∈ s → (b, a) ∈ s}
    {htrans : ∀ {a b c : P}, (a, b) ∈ s → (b, c) ∈ s → (a, c) ∈ s}
    {p : P × P} :
    p ∈ perCarrier (mkPER s hlower hsymm htrans) ↔ p ∈ s := Iff.rfl

private lemma isLowerSet_of_isDiscrete {P : Type u} [PartialApplicativePoset P]
    (hdisc : PartialApplicativePoset.IsDiscrete P) (s : Set (P × P)) :
    IsLowerSet s := fun ⟨a, b⟩ ⟨a', b'⟩ hle hab ↦ by
  have ha : a' = a := (PartialApplicativePoset.isDiscrete_iff.mp hdisc) a' a hle.1
  have hb : b' = b := (PartialApplicativePoset.isDiscrete_iff.mp hdisc) b' b hle.2
  rw [ha, hb]; exact hab

/-- Downward-closed PERs over Kleene's first PCA `K₁`, matching `kleenePERArrowAlgebra.carrier`. -/
abbrev KleenePER : Type :=
  @PER (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder

/-- Underlying relation set of a `KleenePER`. -/
@[expose] noncomputable def kleenePERSet (R : KleenePER) :
    Set (DiscretePoset ℕ × DiscretePoset ℕ) :=
  @perCarrier (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder R

theorem kleenePER_symm (R : KleenePER) {a b : DiscretePoset ℕ}
    (h : (a, b) ∈ kleenePERSet R) : (b, a) ∈ kleenePERSet R :=
  @perCarrier_symm _ kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder R a b h

theorem kleenePER_trans (R : KleenePER) {a b c : DiscretePoset ℕ}
    (h₁ : (a, b) ∈ kleenePERSet R) (h₂ : (b, c) ∈ kleenePERSet R) :
    (a, c) ∈ kleenePERSet R :=
  @perCarrier_trans _ kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder R a b c h₁ h₂

/-- Order relation `R ≤ S` on `KleenePER`. -/
@[expose] noncomputable def kleenePERLe (R S : KleenePER) : Prop :=
  @perLe (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder R S

@[simp, grind =] theorem kleenePERLe_iff {R S : KleenePER} :
    kleenePERLe R S ↔ ∀ p, p ∈ kleenePERSet R → p ∈ kleenePERSet S := Iff.rfl

theorem kleenePER_le_iff {R S : KleenePER} :
    kleenePERArrowAlgebra.toArrowStructure.le R S ↔ kleenePERLe R S :=
  (@perArrowStructure_le_iff (DiscretePoset ℕ)
    kleeneFirstPCA.toPartialApplicativePoset R S).trans
    (@perLe_iff_le (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder R S)

/-- Construct a `KleenePER` from a symmetric, transitive set of pairs on `DiscretePoset ℕ`. -/
noncomputable def mkKleenePER (s : Set (DiscretePoset ℕ × DiscretePoset ℕ))
    (hsymm : ∀ {a b : DiscretePoset ℕ}, (a, b) ∈ s → (b, a) ∈ s)
    (htrans : ∀ {a b c : DiscretePoset ℕ}, (a, b) ∈ s → (b, c) ∈ s → (a, c) ∈ s) :
    KleenePER :=
  @mkPER (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder s
    (@isLowerSet_of_isDiscrete (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset
      PartialCombinatoryAlgebra.kleeneFirstPCA_isDiscrete s)
    hsymm htrans

@[simp, grind =] theorem mem_kleenePERSet_mkKleenePER
    {s : Set (DiscretePoset ℕ × DiscretePoset ℕ)}
    {hsymm : ∀ {a b : DiscretePoset ℕ}, (a, b) ∈ s → (b, a) ∈ s}
    {htrans : ∀ {a b c : DiscretePoset ℕ}, (a, b) ∈ s → (b, c) ∈ s → (a, c) ∈ s}
    {p : DiscretePoset ℕ × DiscretePoset ℕ} :
    p ∈ kleenePERSet (mkKleenePER s hsymm htrans) ↔ p ∈ s :=
  @mem_perCarrier_mkPER (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
    s _ hsymm htrans p

/-- Empty (bottom) `KleenePER`. -/
noncomputable def botKleenePER : KleenePER :=
  @Bot.bot KleenePER
    (@PER.instBot (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder)

@[simp] theorem notMem_botKleenePER (p : DiscretePoset ℕ × DiscretePoset ℕ) :
    p ∉ kleenePERSet botKleenePER := id

/-- Singleton `{(0, 0)}` `KleenePER`. -/
noncomputable def diagZeroKleenePER : KleenePER :=
  mkKleenePER { p | p.1 = DiscretePoset.of 0 ∧ p.2 = DiscretePoset.of 0 }
    (fun h ↦ ⟨h.2, h.1⟩) (fun h₁ h₂ ↦ ⟨h₁.1, h₂.2⟩)

@[simp, grind =] theorem mem_diagZeroKleenePER_iff {x y : DiscretePoset ℕ} :
    (x, y) ∈ kleenePERSet diagZeroKleenePER ↔
      x = DiscretePoset.of 0 ∧ y = DiscretePoset.of 0 := by
  rfl

/-- Pullback of a `KleenePER` along a function `f : ℕ → ℕ`. -/
noncomputable def perComap (f : ℕ → ℕ) (R : KleenePER) : KleenePER :=
  mkKleenePER
    { p | (DiscretePoset.of (f p.1.val), DiscretePoset.of (f p.2.val)) ∈ kleenePERSet R }
    (fun h ↦ kleenePER_symm R h) (fun h₁ h₂ ↦ kleenePER_trans R h₁ h₂)

@[simp, grind =] theorem mem_perComap_iff {f : ℕ → ℕ} {R : KleenePER} {x y : DiscretePoset ℕ} :
    (x, y) ∈ kleenePERSet (perComap f R) ↔
      (DiscretePoset.of (f x.val), DiscretePoset.of (f y.val)) ∈ kleenePERSet R := by
  rfl

theorem perComap_mono {f : ℕ → ℕ} {R S : KleenePER} (h : kleenePERLe R S) :
    kleenePERLe (perComap f R) (perComap f S) := fun _ hp ↦ h hp

/-- Characterization of `(⊥, ⊤) ≤ α` in `PER(P)^→` over any PCA `P`. -/
theorem per_botTop_le_iff {P : Type u} [PartialCombinatoryAlgebra P] {I : Type*}
    (α : I → ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier) :
    (((perArrowAlgebra P).sierpinski
        (perArrowAlgebra_isBinaryImplicative P)).piUniformPreHeyting I).le
      (fun _ ↦ botTopPair (perArrowAlgebra P).toArrowStructure) α ↔
      ∃ a : P, a ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧
        ∀ i : I, (a, a) ∈ perCarrier (α i).snd := by
  let S := (perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)
  let bt : S.carrier := botTopPair (perArrowAlgebra P).toArrowStructure
  let b₀ : PER P := bt.fst
  let b₁ : PER P := bt.snd
  let g₀ : I → PER P := fun i ↦ (α i).fst
  let g₁ : I → PER P := fun i ↦ (α i).snd
  let lhs : PER P := ⨅ i : I, (perHimp b₀ (g₀ i) ⊓ perHimp b₁ (g₁ i))
  have h1 := ArrowAlgebra.sierpinski_iInf_fst (perArrowAlgebra P)
    (perArrowAlgebra_isBinaryImplicative P) (fun i ↦ S.himp bt (α i))
  have h2 : (fun i ↦ (S.himp bt (α i)).fst) =
      fun i ↦ perHimp b₀ (g₀ i) ⊓ perHimp b₁ (g₁ i) := by
    funext i
    exact (ArrowAlgebra.sierpinski_himp_fst (perArrowAlgebra P)
      (perArrowAlgebra_isBinaryImplicative P) bt (α i)).trans (perArrowStructure_inf _ _)
  let rhs₁ : I → PER P := fun i ↦ perHimp b₀ (g₀ i) ⊓ perHimp b₁ (g₁ i)
  have h3 : (perArrowAlgebra P).iInf rhs₁ = lhs := perArrowStructure_iInf (P := P) rhs₁
  have hmem : (S.piUniformPreHeyting I).le (fun _ ↦ bt) α ↔ lhs ∈ perSep P :=
    (ArrowAlgebra.piUniformPreHeyting_le_iff S I).trans
      ((ArrowAlgebra.mem_sierpinski_sep_iff (perArrowAlgebra P)
        (perArrowAlgebra_isBinaryImplicative P)).trans
        (iff_of_eq (congrArg (· ∈ perSep P)
          (h1.trans ((congrArg (perArrowAlgebra P).iInf h2).trans h3)))))
  refine hmem.trans ((mem_perSep_iff_diag (P := P)).trans ?_)
  have hbot : b₀ = (⊥ : PER P) := (botTopPair_fst _).trans (perArrowStructure_bot P)
  have htop : b₁ = (⊤ : PER P) := (botTopPair_snd _).trans (perArrowStructure_top P)
  constructor
  · rintro ⟨r, hr_filt, hr⟩
    have hr' : ∀ i : I, ∀ x : P,
        ∃ h : (PartialApplicativePoset.app r x).Dom,
          ((PartialApplicativePoset.app r x).get h,
           (PartialApplicativePoset.app r x).get h) ∈ g₁ i := by
      intro i x
      have hiInf : (r, r) ∈ lhs := hr
      dsimp only [lhs] at hiInf
      rw [PER.mem_iInf_iff] at hiInf
      have hinf := hiInf i
      rw [PER.mem_inf_iff, mem_perHimp_iff, mem_perHimp_iff] at hinf
      have hxtop : (x, x) ∈ b₁ := by rw [htop]; exact PER.mem_top
      obtain ⟨h₁, _, hmem'⟩ := hinf.2 x x hxtop
      exact ⟨h₁, hmem'⟩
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
    refine ⟨r, hr_filt, ?_⟩
    dsimp only [lhs]
    rw [PER.mem_iInf_iff]
    intro i
    rw [PER.mem_inf_iff, mem_perHimp_iff, mem_perHimp_iff]
    refine ⟨fun x x' hx ↦ ?_, fun x x' _ ↦ ?_⟩
    · rw [hbot] at hx; exact False.elim hx
    · refine ⟨PartialCombinatoryAlgebra.kComb_dom₂ a x,
        PartialCombinatoryAlgebra.kComb_dom₂ a x', ?_⟩
      rw [PartialCombinatoryAlgebra.kComb_app a x, PartialCombinatoryAlgebra.kComb_app a x']
      exact ha i

/-- Characterization of the fiber preorder in `PER(P)^→` over any PCA `P`. -/
theorem per_subtripos_le_iff {P : Type u} [PartialCombinatoryAlgebra P] {I : Type*}
    (α β : I → ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier) :
    (((perArrowAlgebra P).sierpinski
        (perArrowAlgebra_isBinaryImplicative P)).piUniformPreHeyting I).le α β ↔
      ∃ r : P, r ∈ (PartialCombinatoryAlgebra.filter : Set P) ∧ ∀ i : I,
        (∀ x x' : P, (x, x') ∈ perCarrier (α i).snd →
          ∃ h₁ : (PartialApplicativePoset.app r x).Dom,
          ∃ h₂ : (PartialApplicativePoset.app r x').Dom,
            ((PartialApplicativePoset.app r x).get h₁,
             (PartialApplicativePoset.app r x').get h₂) ∈ perCarrier (β i).snd) ∧
        (∀ x x' : P, (x, x') ∈ perCarrier (α i).fst →
          ∃ h₁ : (PartialApplicativePoset.app r x).Dom,
          ∃ h₂ : (PartialApplicativePoset.app r x').Dom,
            ((PartialApplicativePoset.app r x).get h₁,
             (PartialApplicativePoset.app r x').get h₂) ∈ perCarrier (β i).fst) := by
  let S := (perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)
  let f₀ : I → PER P := fun i ↦ (α i).fst
  let f₁ : I → PER P := fun i ↦ (α i).snd
  let g₀ : I → PER P := fun i ↦ (β i).fst
  let g₁ : I → PER P := fun i ↦ (β i).snd
  let lhs : PER P := ⨅ i : I, (perHimp (f₀ i) (g₀ i) ⊓ perHimp (f₁ i) (g₁ i))
  have h1 := ArrowAlgebra.sierpinski_iInf_fst (perArrowAlgebra P)
    (perArrowAlgebra_isBinaryImplicative P) (fun i ↦ S.himp (α i) (β i))
  have h2 : (fun i ↦ (S.himp (α i) (β i)).fst) =
      fun i ↦ perHimp (f₀ i) (g₀ i) ⊓ perHimp (f₁ i) (g₁ i) := by
    funext i
    exact (ArrowAlgebra.sierpinski_himp_fst (perArrowAlgebra P)
      (perArrowAlgebra_isBinaryImplicative P) (α i) (β i)).trans (perArrowStructure_inf _ _)
  let rhs₁ : I → PER P := fun i ↦ perHimp (f₀ i) (g₀ i) ⊓ perHimp (f₁ i) (g₁ i)
  have h3 : (perArrowAlgebra P).iInf rhs₁ = lhs := perArrowStructure_iInf (P := P) rhs₁
  have hmem : (S.piUniformPreHeyting I).le α β ↔ lhs ∈ perSep P :=
    (ArrowAlgebra.piUniformPreHeyting_le_iff S I).trans
      ((ArrowAlgebra.mem_sierpinski_sep_iff (perArrowAlgebra P)
        (perArrowAlgebra_isBinaryImplicative P)).trans
        (iff_of_eq (congrArg (· ∈ perSep P)
          (h1.trans ((congrArg (perArrowAlgebra P).iInf h2).trans h3)))))
  refine hmem.trans ((mem_perSep_iff_diag (P := P)).trans ?_)
  constructor
  · rintro ⟨r, hr_filt, hr⟩
    refine ⟨r, hr_filt, fun i ↦ ?_⟩
    have hiInf : (r, r) ∈ lhs := hr
    dsimp only [lhs] at hiInf
    rw [PER.mem_iInf_iff] at hiInf
    have hinf := hiInf i
    rw [PER.mem_inf_iff, mem_perHimp_iff, mem_perHimp_iff] at hinf
    exact ⟨hinf.2, hinf.1⟩
  · rintro ⟨r, hr_filt, hr⟩
    refine ⟨r, hr_filt, ?_⟩
    dsimp only [lhs]
    rw [PER.mem_iInf_iff]
    intro i
    rw [PER.mem_inf_iff, mem_perHimp_iff, mem_perHimp_iff]
    exact ⟨(hr i).2, (hr i).1⟩

/-- Specialization of `per_botTop_le_iff` to `kleenePERArrowAlgebra`. -/
theorem kleene_per_botTop_le_iff {I : Type}
    (α : I → (kleenePERArrowAlgebra.sierpinski
      kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    ((kleenePERArrowAlgebra.sierpinski
        kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
      (fun _ ↦ botTopPair kleenePERArrowAlgebra.toArrowStructure) α ↔
      ∃ a : DiscretePoset ℕ, ∀ i : I, (a, a) ∈ kleenePERSet (α i).snd := by
  have hfilt : @PartialCombinatoryAlgebra.filter (DiscretePoset ℕ) kleeneFirstPCA = Set.univ :=
    PartialApplicativePoset.isAbsoluteFilter_iff.mp
      PartialCombinatoryAlgebra.kleeneFirstPCA_isAbsolute
  refine (@per_botTop_le_iff (DiscretePoset ℕ) kleeneFirstPCA I α).trans ?_
  constructor
  · rintro ⟨a, _, ha⟩; exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, hfilt.symm ▸ Set.mem_univ a, ha⟩

/-- Specialization of `per_subtripos_le_iff` to `kleenePERArrowAlgebra`. -/
theorem kleene_per_subtripos_le_iff {I : Type}
    (α β : I → (kleenePERArrowAlgebra.sierpinski
      kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    ((kleenePERArrowAlgebra.sierpinski
        kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le α β ↔
      ∃ r : ℕ, ∀ i : I,
        (∀ x x' : DiscretePoset ℕ, (x, x') ∈ kleenePERSet (α i).snd →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) x).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) x').Dom,
            ((kleeneApp (DiscretePoset.of r) x).get h₁,
             (kleeneApp (DiscretePoset.of r) x').get h₂) ∈ kleenePERSet (β i).snd) ∧
        (∀ x x' : DiscretePoset ℕ, (x, x') ∈ kleenePERSet (α i).fst →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) x).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) x').Dom,
            ((kleeneApp (DiscretePoset.of r) x).get h₁,
             (kleeneApp (DiscretePoset.of r) x').get h₂) ∈ kleenePERSet (β i).fst) := by
  have hfilt : @PartialCombinatoryAlgebra.filter (DiscretePoset ℕ) kleeneFirstPCA = Set.univ :=
    PartialApplicativePoset.isAbsoluteFilter_iff.mp
      PartialCombinatoryAlgebra.kleeneFirstPCA_isAbsolute
  refine (@per_subtripos_le_iff (DiscretePoset ℕ) kleeneFirstPCA I α β).trans ?_
  constructor
  · rintro ⟨r, _, hr⟩
    refine ⟨r.val, fun i ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩
    · obtain ⟨h₁, h₂, hm⟩ := (hr i).1 x x' hx
      have ha₁ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x =
          kleeneApp (DiscretePoset.of r.val) x := by
        rw [DiscretePoset.of_val, PartialCombinatoryAlgebra.kleeneFirstPCA_app]
      have ha₂ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x' =
          kleeneApp (DiscretePoset.of r.val) x' := by
        rw [DiscretePoset.of_val, PartialCombinatoryAlgebra.kleeneFirstPCA_app]
      have h₁' : (kleeneApp (DiscretePoset.of r.val) x).Dom := ha₁ ▸ h₁
      have h₂' : (kleeneApp (DiscretePoset.of r.val) x').Dom := ha₂ ▸ h₂
      have hg₁ : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x).get h₁ =
          (kleeneApp (DiscretePoset.of r.val) x).get h₁' :=
        (Part.get_eq_of_mem (by rw [← ha₁]; exact Part.get_mem h₁) h₁').symm
      have hg₂ : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x').get h₂ =
          (kleeneApp (DiscretePoset.of r.val) x').get h₂' :=
        (Part.get_eq_of_mem (by rw [← ha₂]; exact Part.get_mem h₂) h₂').symm
      refine ⟨h₁', h₂', ?_⟩
      rwa [← hg₁, ← hg₂]
    · obtain ⟨h₁, h₂, hm⟩ := (hr i).2 x x' hx
      have ha₁ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x =
          kleeneApp (DiscretePoset.of r.val) x := by
        rw [DiscretePoset.of_val, PartialCombinatoryAlgebra.kleeneFirstPCA_app]
      have ha₂ : @PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x' =
          kleeneApp (DiscretePoset.of r.val) x' := by
        rw [DiscretePoset.of_val, PartialCombinatoryAlgebra.kleeneFirstPCA_app]
      have h₁' : (kleeneApp (DiscretePoset.of r.val) x).Dom := ha₁ ▸ h₁
      have h₂' : (kleeneApp (DiscretePoset.of r.val) x').Dom := ha₂ ▸ h₂
      have hg₁ : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x).get h₁ =
          (kleeneApp (DiscretePoset.of r.val) x).get h₁' :=
        (Part.get_eq_of_mem (by rw [← ha₁]; exact Part.get_mem h₁) h₁').symm
      have hg₂ : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset r x').get h₂ =
          (kleeneApp (DiscretePoset.of r.val) x').get h₂' :=
        (Part.get_eq_of_mem (by rw [← ha₂]; exact Part.get_mem h₂) h₂').symm
      refine ⟨h₁', h₂', ?_⟩
      rwa [← hg₁, ← hg₂]
  · rintro ⟨r, hr⟩
    refine ⟨DiscretePoset.of r, hfilt.symm ▸ Set.mem_univ _, fun i ↦ ⟨fun x x' hx ↦ ?_,
        fun x x' hx ↦ ?_⟩⟩
    · obtain ⟨h₁, h₂, hm⟩ := (hr i).1 x x' hx
      have ha₁ := PartialCombinatoryAlgebra.kleeneFirstPCA_app (DiscretePoset.of r) x
      have ha₂ := PartialCombinatoryAlgebra.kleeneFirstPCA_app (DiscretePoset.of r) x'
      have h₁' : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).Dom := ha₁.symm ▸ h₁
      have h₂' : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x').Dom := ha₂.symm ▸ h₂
      have hg₁ : (kleeneApp (DiscretePoset.of r) x).get h₁ =
          (@PartialApplicativePoset.app (DiscretePoset ℕ)
            kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).get h₁' :=
        (Part.get_eq_of_mem (by rw [ha₁]; exact Part.get_mem h₁) h₁').symm
      have hg₂ : (kleeneApp (DiscretePoset.of r) x').get h₂ =
          (@PartialApplicativePoset.app (DiscretePoset ℕ)
            kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x').get h₂' :=
        (Part.get_eq_of_mem (by rw [ha₂]; exact Part.get_mem h₂) h₂').symm
      refine ⟨h₁', h₂', ?_⟩
      rwa [← hg₁, ← hg₂]
    · obtain ⟨h₁, h₂, hm⟩ := (hr i).2 x x' hx
      have ha₁ := PartialCombinatoryAlgebra.kleeneFirstPCA_app (DiscretePoset.of r) x
      have ha₂ := PartialCombinatoryAlgebra.kleeneFirstPCA_app (DiscretePoset.of r) x'
      have h₁' : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).Dom := ha₁.symm ▸ h₁
      have h₂' : (@PartialApplicativePoset.app (DiscretePoset ℕ)
          kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x').Dom := ha₂.symm ▸ h₂
      have hg₁ : (kleeneApp (DiscretePoset.of r) x).get h₁ =
          (@PartialApplicativePoset.app (DiscretePoset ℕ)
            kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x).get h₁' :=
        (Part.get_eq_of_mem (by rw [ha₁]; exact Part.get_mem h₁) h₁').symm
      have hg₂ : (kleeneApp (DiscretePoset.of r) x').get h₂ =
          (@PartialApplicativePoset.app (DiscretePoset ℕ)
            kleeneFirstPCA.toPartialApplicativePoset (DiscretePoset.of r) x').get h₂' :=
        (Part.get_eq_of_mem (by rw [ha₂]; exact Part.get_mem h₂) h₂').symm
      refine ⟨h₁', h₂', ?_⟩
      rwa [← hg₁, ← hg₂]

end PERHelpers

/-! ### Extensional Modified Realizability Tripos `T` (`{triposT}`, `{PERtrip}`) -/

section ExtMRTripos

/-- Elements of the extensional modified realizability universe
`Σ_T = { (R, S) | R, S ∈ PER(K_1), R ⊆ S, (0, 0) ∈ S }` (`{triposT}`, lines 1246–1252). -/
@[ext] structure ExtMRPred : Type where
  /-- First (stronger) PER `R`. -/
  fst : KleenePER
  /-- Second (potential) PER `S`. -/
  snd : KleenePER
  /-- Inclusion `R ⊆ S`. -/
  le_snd : kleenePERLe fst snd
  /-- Basepoint membership `(0, 0) ∈ S`. -/
  zero_mem : (DiscretePoset.of 0, DiscretePoset.of 0) ∈ kleenePERSet snd

/-- Preorder on `I → ExtMRPred` in the extensional modified realizability tripos (`{triposT}`). -/
@[expose] def extMRPreorderedSet (I : Type) : PreorderedSet.{0} where
  carrier := I → ExtMRPred
  preorder :=
    { le α β := ∃ r : ℕ, ∀ i : I,
        (∀ x x' : DiscretePoset ℕ, (x, x') ∈ kleenePERSet (α i).snd →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) x).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) x').Dom,
            ((kleeneApp (DiscretePoset.of r) x).get h₁,
             (kleeneApp (DiscretePoset.of r) x').get h₂) ∈ kleenePERSet (β i).snd) ∧
        (∀ x x' : DiscretePoset ℕ, (x, x') ∈ kleenePERSet (α i).fst →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) x).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) x').Dom,
            ((kleeneApp (DiscretePoset.of r) x).get h₁,
             (kleeneApp (DiscretePoset.of r) x').get h₂) ∈ kleenePERSet (β i).fst)
      le_refl α := by
        refine ⟨Encodable.encode Nat.Partrec.Code.id, fun i ↦ ⟨fun x x' hx ↦ ?_,
            fun x x' hx ↦ ?_⟩⟩
        · have h₁ : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
              x).Dom := by
            rw [← DiscretePoset.of_val x, kleeneApp_code_id]; exact Part.some_dom _
          have h₂ : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
              x').Dom := by
            rw [← DiscretePoset.of_val x', kleeneApp_code_id]; exact Part.some_dom _
          have hm₁ : x ∈ kleeneApp
              (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x := by
            conv_rhs => rw [← DiscretePoset.of_val x]
            rw [kleeneApp_code_id, DiscretePoset.of_val]; exact Part.mem_some _
          have hm₂ : x' ∈ kleeneApp
              (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x' := by
            conv_rhs => rw [← DiscretePoset.of_val x']
            rw [kleeneApp_code_id, DiscretePoset.of_val]; exact Part.mem_some _
          refine ⟨h₁, h₂, ?_⟩
          rw [Part.get_eq_of_mem hm₁ h₁, Part.get_eq_of_mem hm₂ h₂]
          exact hx
        · have h₁ : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
              x).Dom := by
            rw [← DiscretePoset.of_val x, kleeneApp_code_id]; exact Part.some_dom _
          have h₂ : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id))
              x').Dom := by
            rw [← DiscretePoset.of_val x', kleeneApp_code_id]; exact Part.some_dom _
          have hm₁ : x ∈ kleeneApp
              (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x := by
            conv_rhs => rw [← DiscretePoset.of_val x]
            rw [kleeneApp_code_id, DiscretePoset.of_val]; exact Part.mem_some _
          have hm₂ : x' ∈ kleeneApp
              (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x' := by
            conv_rhs => rw [← DiscretePoset.of_val x']
            rw [kleeneApp_code_id, DiscretePoset.of_val]; exact Part.mem_some _
          refine ⟨h₁, h₂, ?_⟩
          rw [Part.get_eq_of_mem hm₁ h₁, Part.get_eq_of_mem hm₂ h₂]
          exact hx
      le_trans α β γ hαβ hβγ := by
        obtain ⟨r₁, hr₁⟩ := hαβ
        obtain ⟨r₂, hr₂⟩ := hβγ
        let r : ℕ := Encodable.encode
          ((Denumerable.ofNat Nat.Partrec.Code r₂).comp (Denumerable.ofNat Nat.Partrec.Code r₁))
        refine ⟨r, fun i ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩
        · obtain ⟨h₁, h₂, hm⟩ := (hr₁ i).1 x x' hx
          obtain ⟨h₁', h₂', hm'⟩ := (hr₂ i).1 _ _ hm
          let y := (kleeneApp (DiscretePoset.of r₁) x).get h₁
          let y' := (kleeneApp (DiscretePoset.of r₁) x').get h₂
          have hy : (kleeneApp (DiscretePoset.of r₂) y).Dom := by simpa [y] using h₁'
          have hy' : (kleeneApp (DiscretePoset.of r₂) y').Dom := by simpa [y'] using h₂'
          have hmem₁ : (kleeneApp (DiscretePoset.of r₂) y).get hy ∈
              kleeneApp (DiscretePoset.of r) x := by
            dsimp only [r]
            rw [← DiscretePoset.of_val x, kleeneApp_code_comp, Part.mem_bind_iff]
            exact ⟨y, by rw [DiscretePoset.of_val]; exact Part.get_mem h₁, Part.get_mem hy⟩
          have hmem₂ : (kleeneApp (DiscretePoset.of r₂) y').get hy' ∈
              kleeneApp (DiscretePoset.of r) x' := by
            dsimp only [r]
            rw [← DiscretePoset.of_val x', kleeneApp_code_comp, Part.mem_bind_iff]
            exact ⟨y', by rw [DiscretePoset.of_val]; exact Part.get_mem h₂, Part.get_mem hy'⟩
          refine ⟨hmem₁.1, hmem₂.1, ?_⟩
          rw [Part.get_eq_of_mem hmem₁ hmem₁.1, Part.get_eq_of_mem hmem₂ hmem₂.1]
          simpa [y, y'] using hm'
        · obtain ⟨h₁, h₂, hm⟩ := (hr₁ i).2 x x' hx
          obtain ⟨h₁', h₂', hm'⟩ := (hr₂ i).2 _ _ hm
          let y := (kleeneApp (DiscretePoset.of r₁) x).get h₁
          let y' := (kleeneApp (DiscretePoset.of r₁) x').get h₂
          have hy : (kleeneApp (DiscretePoset.of r₂) y).Dom := by simpa [y] using h₁'
          have hy' : (kleeneApp (DiscretePoset.of r₂) y').Dom := by simpa [y'] using h₂'
          have hmem₁ : (kleeneApp (DiscretePoset.of r₂) y).get hy ∈
              kleeneApp (DiscretePoset.of r) x := by
            dsimp only [r]
            rw [← DiscretePoset.of_val x, kleeneApp_code_comp, Part.mem_bind_iff]
            exact ⟨y, by rw [DiscretePoset.of_val]; exact Part.get_mem h₁, Part.get_mem hy⟩
          have hmem₂ : (kleeneApp (DiscretePoset.of r₂) y').get hy' ∈
              kleeneApp (DiscretePoset.of r) x' := by
            dsimp only [r]
            rw [← DiscretePoset.of_val x', kleeneApp_code_comp, Part.mem_bind_iff]
            exact ⟨y', by rw [DiscretePoset.of_val]; exact Part.get_mem h₂, Part.get_mem hy'⟩
          refine ⟨hmem₁.1, hmem₂.1, ?_⟩
          rw [Part.get_eq_of_mem hmem₁ hmem₁.1, Part.get_eq_of_mem hmem₂ hmem₂.1]
          simpa [y, y'] using hm' }

/-- Fiber ordering characterization for `extMRPreorderedSet`. -/
@[simp, grind =] theorem extMRPreorderedSet_le_iff (I : Type) {α β : I → ExtMRPred} :
    (extMRPreorderedSet I).le α β ↔
      ∃ r : ℕ, ∀ i : I,
        (∀ x x' : DiscretePoset ℕ, (x, x') ∈ kleenePERSet (α i).snd →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) x).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) x').Dom,
            ((kleeneApp (DiscretePoset.of r) x).get h₁,
             (kleeneApp (DiscretePoset.of r) x').get h₂) ∈ kleenePERSet (β i).snd) ∧
        (∀ x x' : DiscretePoset ℕ, (x, x') ∈ kleenePERSet (α i).fst →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) x).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) x').Dom,
            ((kleeneApp (DiscretePoset.of r) x).get h₁,
             (kleeneApp (DiscretePoset.of r) x').get h₂) ∈ kleenePERSet (β i).fst) :=
  iff_of_eq ((extMRPreorderedSet I).le_def α β)

/-- Extensional modified realizability indexed preorder `T : Setᵒᵖ → Preorder` (`{triposT}`). -/
@[expose] def extMRIndexedPreorder : IndexedPreorder.{0, 0} where
  obj := extMRPreorderedSet
  reindex {I J} f :=
    { toFun := fun (α : J → ExtMRPred) ↦ α ∘ f
      monotone' := fun α β h ↦ by
        obtain ⟨r, hr⟩ := (extMRPreorderedSet_le_iff J).mp h
        exact (extMRPreorderedSet_le_iff I (α := α ∘ f) (β := β ∘ f)).mpr ⟨r, fun i ↦ hr (f i)⟩ }
  reindex_id _ α := PreorderedSet.equiv_refl _ α
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _

@[simp, grind =] theorem extMRIndexedPreorder_obj (I : Type) :
    extMRIndexedPreorder.obj I = extMRPreorderedSet I := by rfl

@[simp, grind =] theorem extMRIndexedPreorder_reindex {I J : Type} (f : I → J)
    (α : J → ExtMRPred) : extMRIndexedPreorder.reindex f α = α ∘ f := by rfl

/-- Embed `ExtMRPred` into `SierpinskiPair kleenePERArrowAlgebra.toArrowStructure`. -/
def ExtMRPred.toSierpinskiPair (p : ExtMRPred) :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier where
  fst := p.fst
  snd := p.snd
  le_snd := kleenePER_le_iff.mpr p.le_snd

@[simp, grind =] theorem ExtMRPred.toSierpinskiPair_fst (p : ExtMRPred) :
    p.toSierpinskiPair.fst = p.fst := by rfl

@[simp, grind =] theorem ExtMRPred.toSierpinskiPair_snd (p : ExtMRPred) :
    p.toSierpinskiPair.snd = p.snd := by rfl

private theorem extMR_le_iff_toSierpinskiPair_le (I : Type) (α β : I → ExtMRPred) :
    (extMRPreorderedSet I).le α β ↔
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
        (fun i ↦ (α i).toSierpinskiPair) (fun i ↦ (β i).toSierpinskiPair) := by
  rw [extMRPreorderedSet_le_iff, kleene_per_subtripos_le_iff]; rfl

/-- Natural transformation `F : T → P^j` into the modification subtripos of `PER(ℕ)^→`
(`{PERtrip}`). -/
noncomputable def extMRToSubtriposNatTrans :
    IndexedPreorderNatTrans extMRIndexedPreorder
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        (kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative)
        (kleenePERArrowAlgebra.isNucleus_modificationNucleus
          kleenePERArrowAlgebra_isBinaryImplicative)) where
  app I :=
    { toFun := fun (α : I → ExtMRPred) ↦ ⟨fun i ↦ (α i).toSierpinskiPair, by
        rw [sierpinski_modification_mem_iff_botTop_le, kleene_per_botTop_le_iff]
        exact ⟨DiscretePoset.of 0, fun i ↦ (α i).zero_mem⟩⟩
      monotone' := fun (α β : I → ExtMRPred) h ↦
        (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr
          ((extMR_le_iff_toSierpinskiPair_le I α β).mp h) }
  naturality _ _ := PreorderedSet.equiv_refl _ _

@[simp, grind =] theorem extMRToSubtriposNatTrans_app_apply (I : Type)
    (α : I → ExtMRPred) (i : I) :
    (extMRToSubtriposNatTrans.app I α).1 i = (α i).toSierpinskiPair := by rfl

/-- `extMRToSubtriposNatTrans` is pointwise full and faithful (`{PERtrip}`). -/
theorem extMRToSubtriposNatTrans_isPointwiseFullyFaithful :
    extMRToSubtriposNatTrans.IsPointwiseFullyFaithful := by
  rw [IndexedPreorderNatTrans.isPointwiseFullyFaithful_iff]
  intro I α β h
  exact (extMR_le_iff_toSierpinskiPair_le I α β).mpr
    ((ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mp h)

/-- `extMRToSubtriposNatTrans` is pointwise essentially surjective (`{PERtrip}`). -/
theorem extMRToSubtriposNatTrans_isPointwiseEssSurj :
    extMRToSubtriposNatTrans.IsPointwiseEssSurj := by
  rw [IndexedPreorderNatTrans.isPointwiseEssSurj_iff]
  intro I α
  let α' : I → (kleenePERArrowAlgebra.sierpinski
    kleenePERArrowAlgebra_isBinaryImplicative).carrier := α.1
  obtain ⟨a, ha⟩ := (kleene_per_botTop_le_iff α').mp
    ((sierpinski_modification_mem_iff_botTop_le kleenePERArrowAlgebra
      kleenePERArrowAlgebra_isBinaryImplicative α').mp α.2)
  obtain ⟨e, he⟩ := exists_swapZero_code a.val
  let β : I → ExtMRPred := fun i ↦
    { fst := perComap (swapZero a.val) (α' i).fst
      snd := perComap (swapZero a.val) (α' i).snd
      le_snd := perComap_mono (kleenePER_le_iff.mp (α' i).le_snd)
      zero_mem := by
        refine mem_perComap_iff.mpr ?_
        rw [DiscretePoset.val_of, swapZero_zero, DiscretePoset.of_val]
        exact ha i }
  refine ⟨β, (PreorderedSet.equiv_iff _).mpr ⟨
    (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr
      ((kleene_per_subtripos_le_iff _ _).mpr ?_),
    (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr
      ((kleene_per_subtripos_le_iff _ _).mpr ?_)⟩⟩
  · refine ⟨e, fun i ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩
    · have h₁ : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      have h₂ : (kleeneApp (DiscretePoset.of e) x').Dom := by
        rw [← DiscretePoset.of_val x', he]; exact Part.some_dom _
      have hm₁ : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      have hm₂ : DiscretePoset.of (swapZero a.val x'.val) ∈
          kleeneApp (DiscretePoset.of e) x' := by
        conv_rhs => rw [← DiscretePoset.of_val x']
        rw [he]; exact Part.mem_some _
      refine ⟨h₁, h₂, ?_⟩
      rw [Part.get_eq_of_mem hm₁ h₁, Part.get_eq_of_mem hm₂ h₂]
      exact mem_perComap_iff.mp hx
    · have h₁ : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      have h₂ : (kleeneApp (DiscretePoset.of e) x').Dom := by
        rw [← DiscretePoset.of_val x', he]; exact Part.some_dom _
      have hm₁ : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      have hm₂ : DiscretePoset.of (swapZero a.val x'.val) ∈
          kleeneApp (DiscretePoset.of e) x' := by
        conv_rhs => rw [← DiscretePoset.of_val x']
        rw [he]; exact Part.mem_some _
      refine ⟨h₁, h₂, ?_⟩
      rw [Part.get_eq_of_mem hm₁ h₁, Part.get_eq_of_mem hm₂ h₂]
      exact mem_perComap_iff.mp hx
  · refine ⟨e, fun i ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩
    · have h₁ : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      have h₂ : (kleeneApp (DiscretePoset.of e) x').Dom := by
        rw [← DiscretePoset.of_val x', he]; exact Part.some_dom _
      have hm₁ : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      have hm₂ : DiscretePoset.of (swapZero a.val x'.val) ∈
          kleeneApp (DiscretePoset.of e) x' := by
        conv_rhs => rw [← DiscretePoset.of_val x']
        rw [he]; exact Part.mem_some _
      refine ⟨h₁, h₂, ?_⟩
      rw [Part.get_eq_of_mem hm₁ h₁, Part.get_eq_of_mem hm₂ h₂]
      refine mem_perComap_iff.mpr ?_
      rw [DiscretePoset.val_of, DiscretePoset.val_of, swapZero_invol, swapZero_invol,
        DiscretePoset.of_val, DiscretePoset.of_val]
      exact hx
    · have h₁ : (kleeneApp (DiscretePoset.of e) x).Dom := by
        rw [← DiscretePoset.of_val x, he]; exact Part.some_dom _
      have h₂ : (kleeneApp (DiscretePoset.of e) x').Dom := by
        rw [← DiscretePoset.of_val x', he]; exact Part.some_dom _
      have hm₁ : DiscretePoset.of (swapZero a.val x.val) ∈
          kleeneApp (DiscretePoset.of e) x := by
        conv_rhs => rw [← DiscretePoset.of_val x]
        rw [he]; exact Part.mem_some _
      have hm₂ : DiscretePoset.of (swapZero a.val x'.val) ∈
          kleeneApp (DiscretePoset.of e) x' := by
        conv_rhs => rw [← DiscretePoset.of_val x']
        rw [he]; exact Part.mem_some _
      refine ⟨h₁, h₂, ?_⟩
      rw [Part.get_eq_of_mem hm₁ h₁, Part.get_eq_of_mem hm₂ h₂]
      refine mem_perComap_iff.mpr ?_
      rw [DiscretePoset.val_of, DiscretePoset.val_of, swapZero_invol, swapZero_invol,
        DiscretePoset.of_val, DiscretePoset.of_val]
      exact hx

/-- Indexed preorder equivalence between `T` and the subtripos `P^j` of `PER(ℕ)^→`
(`{PERtrip}`). -/
noncomputable def extMREquivSubtripos :
    IndexedPreorderEquiv extMRIndexedPreorder
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        (kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative)
        (kleenePERArrowAlgebra.isNucleus_modificationNucleus
          kleenePERArrowAlgebra_isBinaryImplicative)) :=
  IndexedPreorderEquiv.ofNatTrans extMRToSubtriposNatTrans
    extMRToSubtriposNatTrans_isPointwiseFullyFaithful
    extMRToSubtriposNatTrans_isPointwiseEssSurj

/-- Indexed preorder equivalence between `T` and the arrow tripos of the modification of
`PER(ℕ)` (`{PERtrip}`). -/
noncomputable def extMREquivModification :
    IndexedPreorderEquiv extMRIndexedPreorder
      (kleenePERArrowAlgebra.modification
        kleenePERArrowAlgebra_isBinaryImplicative).arrowTripos.toIndexedPreorder :=
  extMREquivSubtripos.trans
    ((ArrowAlgebra.subalgebraEquivSubtripos
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative)
      (kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative)
      (kleenePERArrowAlgebra.isNucleus_modificationNucleus
        kleenePERArrowAlgebra_isBinaryImplicative)).symm)

/-- The extensional modified realizability tripos `T` as a `SetTripos.{0, 0}` (`{PERtrip}`). -/
@[expose] noncomputable def extMRTripos : SetTripos.{0, 0} :=
  SetTripos.ofIndexedPreorderEquiv extMREquivModification

@[simp, grind =] theorem extMRTripos_toIndexedPreorder :
    extMRTripos.toIndexedPreorder = extMRIndexedPreorder := by rfl

@[simp, grind =] theorem extMRTripos_le_iff (I : Type) {α β : I → ExtMRPred} :
    (extMRTripos.obj I).le α β ↔ (extMRPreorderedSet I).le α β :=
  (SetTripos.ofIndexedPreorderEquiv_le_iff extMREquivModification I).trans Iff.rfl

/-- Non-vacuity witness for `extMRTripos`: nontrivial carrier and strict order separation over
`PUnit`. -/
theorem exists_extMRTripos_nontrivial :
    Nontrivial (extMRTripos.obj PUnit).carrier ∧
      ∃ α β : (extMRTripos.obj PUnit).carrier,
        (extMRTripos.obj PUnit).le α β ∧ ¬ (extMRTripos.obj PUnit).le β α := by
  let p₀ : ExtMRPred :=
    ⟨botKleenePER, diagZeroKleenePER, fun _ h ↦ False.elim h,
      mem_diagZeroKleenePER_iff.mpr ⟨rfl, rfl⟩⟩
  let p₁ : ExtMRPred :=
    ⟨diagZeroKleenePER, diagZeroKleenePER, fun _ h ↦ h,
      mem_diagZeroKleenePER_iff.mpr ⟨rfl, rfl⟩⟩
  let α₀ : PUnit → ExtMRPred := fun _ ↦ p₀
  let α₁ : PUnit → ExtMRPred := fun _ ↦ p₁
  refine ⟨⟨⟨α₀, α₁, fun h ↦ ?_⟩⟩, α₀, α₁, ?_, ?_⟩
  · have hmem : (DiscretePoset.of 0, DiscretePoset.of 0) ∈ kleenePERSet (α₁ PUnit.unit).fst :=
      mem_diagZeroKleenePER_iff.mpr ⟨rfl, rfl⟩
    rw [← h] at hmem
    exact hmem
  · refine (extMRTripos_le_iff PUnit).mpr ((extMRPreorderedSet_le_iff PUnit).mpr ?_)
    refine ⟨Encodable.encode Nat.Partrec.Code.id,
      fun _ ↦ ⟨fun x x' hx ↦ ?_, fun _ _ hx ↦ hx.elim⟩⟩
    have h₁ : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x).Dom := by
      rw [← DiscretePoset.of_val x, kleeneApp_code_id]; exact Part.some_dom _
    have h₂ : (kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x').Dom := by
      rw [← DiscretePoset.of_val x', kleeneApp_code_id]; exact Part.some_dom _
    have hm₁ : x ∈ kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x := by
      conv_rhs => rw [← DiscretePoset.of_val x]
      rw [kleeneApp_code_id, DiscretePoset.of_val]; exact Part.mem_some _
    have hm₂ : x' ∈ kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.id)) x' := by
      conv_rhs => rw [← DiscretePoset.of_val x']
      rw [kleeneApp_code_id, DiscretePoset.of_val]; exact Part.mem_some _
    refine ⟨h₁, h₂, ?_⟩
    rw [Part.get_eq_of_mem hm₁ h₁, Part.get_eq_of_mem hm₂ h₂]
    exact hx
  · intro h
    obtain ⟨r, hr⟩ := (extMRPreorderedSet_le_iff PUnit).mp ((extMRTripos_le_iff PUnit).mp h)
    obtain ⟨_, _, hmem⟩ := (hr PUnit.unit).2 (DiscretePoset.of 0) (DiscretePoset.of 0)
      (mem_diagZeroKleenePER_iff.mpr ⟨rfl, rfl⟩)
    exact hmem

end ExtMRTripos

/-! ### Auxiliary Meet of Nuclei and Domain-Restriction Nucleus (`{domnucl}`(iii)) -/

section DomNucl

/-- Meet of two nuclei `(j × k)(x) := A.meet (j x) (k x)` is a nucleus on `A` (general
meet-of-nuclei lemma retained as auxiliary infrastructure; distinct from `v5` `{domnucl}`(i)). -/
theorem ArrowAlgebra.isNucleus_meet (A : ArrowAlgebra.{u}) {j k : A.carrier → A.carrier}
    (hj : A.IsNucleus j) (hk : A.IsNucleus k) :
    A.IsNucleus (fun x ↦ A.meet (j x) (k x)) where
  mono {_ _} hab := A.meet_mono (hj.mono hab) (hk.mono hab)
  id_le_sep := by
    have hpair : (A.iInf fun a : A.carrier ↦
        A.himp (A.himp a (j a)) (A.himp (A.himp a (k a)) (A.himp a (A.meet (j a) (k a))))) ∈
        A.sep :=
      A.mem_sep_of_le A.iInf_meet_pair_mem
        (A.le_iInf fun a ↦ A.le_trans (A.iInf_le _ a)
          (A.le_trans (A.iInf_le _ (j a)) (A.iInf_le _ (k a))))
    have h1 := sep_closed_under_limited_mp A (fun a ↦ A.himp a (j a)) (fun a ↦ A.himp a (k a))
      (fun a ↦ A.himp a (A.meet (j a) (k a))) hpair hj.id_le_sep
    exact sep_closed_under_limited_mp A (fun a ↦ A.himp a (k a)) (fun a ↦ a)
      (fun a ↦ A.meet (j a) (k a)) h1 hk.id_le_sep
  map_himp_sep := by
    let P := A.carrier × A.carrier
    let H := A.piUniformPreHeyting P
    let X : H.carrier := fun p ↦ p.1
    let Y : H.carrier := fun p ↦ p.2
    let JX : H.carrier := fun p ↦ j p.1
    let KX : H.carrier := fun p ↦ k p.1
    let JY : H.carrier := fun p ↦ j p.2
    let KY : H.carrier := fun p ↦ k p.2
    let M₁ : H.carrier := H.inf JX KX
    let M₂ : H.carrier := H.inf JY KY
    have hj_map : H.le (H.himp X JY) (H.himp JX JY) :=
      (A.piUniformPreHeyting_le_iff P).mpr (A.mem_sep_of_le hj.map_himp_sep
        (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2)))
    have hk_map : H.le (H.himp X KY) (H.himp KX KY) :=
      (A.piUniformPreHeyting_le_iff P).mpr (A.mem_sep_of_le hk.map_himp_sep
        (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2)))
    have hL : H.le (H.himp X M₂) (H.himp X JY) :=
      (H.le_himp_iff _ _ _).mpr (H.le_trans (H.himp_inf_le X M₂) (H.inf_le_left JY KY))
    have hR : H.le (H.himp X M₂) (H.himp X KY) :=
      (H.le_himp_iff _ _ _).mpr (H.le_trans (H.himp_inf_le X M₂) (H.inf_le_right JY KY))
    have hM₁_JY : H.le (H.himp X M₂) (H.himp M₁ JY) :=
      H.le_trans (H.le_trans hL hj_map) ((H.le_himp_iff _ _ _).mpr (H.le_trans
        (H.le_inf (H.inf_le_left _ _) (H.le_trans (H.inf_le_right _ _) (H.inf_le_left JX KX)))
        (H.himp_inf_le JX JY)))
    have hM₁_KY : H.le (H.himp X M₂) (H.himp M₁ KY) :=
      H.le_trans (H.le_trans hR hk_map) ((H.le_himp_iff _ _ _).mpr (H.le_trans
        (H.le_inf (H.inf_le_left _ _) (H.le_trans (H.inf_le_right _ _) (H.inf_le_right JX KX)))
        (H.himp_inf_le KX KY)))
    have hres : H.le (H.himp X M₂) (H.himp M₁ M₂) :=
      (H.le_himp_iff _ _ _).mpr (H.le_inf
        ((H.le_himp_iff _ _ _).mp hM₁_JY) ((H.le_himp_iff _ _ _).mp hM₁_KY))
    exact A.mem_sep_of_le ((A.piUniformPreHeyting_le_iff P).mp hres)
      (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Domain restriction `S ↾ dom(R) = { (x, y) ∈ S | (x, x) ∈ R ∧ (y, y) ∈ R }` on downward-closed
PERs over a partial order `P` (`{domnucl}`(iii), line 1282). -/
def perRestrictDom {P : Type u} [PartialOrder P] (R S : PER P) : PER P where
  toLowerSet :=
    { carrier := { p : P × P | p ∈ S ∧ (p.1, p.1) ∈ R ∧ (p.2, p.2) ∈ R }
      lower' := fun _ _ hle ⟨hS, ha, hb⟩ ↦
        ⟨S.mem_of_le hle.1 hle.2 hS,
         R.mem_of_le hle.1 hle.1 ha,
         R.mem_of_le hle.2 hle.2 hb⟩ }
  symm' h := ⟨S.symm h.1, h.2.2, h.2.1⟩
  trans' h₁ h₂ := ⟨S.trans h₁.1 h₂.1, h₁.2.1, h₂.2.2⟩

@[simp, grind =] theorem mem_perRestrictDom_iff {P : Type u} [PartialOrder P] {R S : PER P}
    {x y : P} :
    (x, y) ∈ perRestrictDom R S ↔ (x, y) ∈ S ∧ (x, x) ∈ R ∧ (y, y) ∈ R := by rfl

theorem perRestrictDom_le_snd {P : Type u} [PartialOrder P] (R S : PER P) :
    perRestrictDom R S ≤ S := fun _ h ↦ h.1

theorem perRestrictDom_mono {P : Type u} [PartialOrder P] {R R' S S' : PER P}
    (hR : R ≤ R') (hS : S ≤ S') :
    perRestrictDom R S ≤ perRestrictDom R' S' := fun _ ⟨h₁, h₂, h₃⟩ ↦
  ⟨hS h₁, hR h₂, hR h₃⟩

/-- The domain-restriction map `k(R, S) = (S ↾ dom(R), S)` on `PER(P)^→`
(`{domnucl}`(iii), line 1282). -/
def sierpinskiRestrictDomNucleus (P : Type u) [PartialCombinatoryAlgebra P] :
    ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier →
      ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier :=
  fun x ↦
    ⟨perRestrictDom x.fst x.snd, x.snd,
      (perArrowStructure_le_iff (P := P)).mpr (perRestrictDom_le_snd x.fst x.snd)⟩

@[simp, grind =] theorem sierpinskiRestrictDomNucleus_fst (P : Type u) [PartialCombinatoryAlgebra P]
    (x : ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier) :
    (sierpinskiRestrictDomNucleus P x).fst = perRestrictDom x.fst x.snd := by rfl

@[simp, grind =] theorem sierpinskiRestrictDomNucleus_snd (P : Type u) [PartialCombinatoryAlgebra P]
    (x : ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier) :
    (sierpinskiRestrictDomNucleus P x).snd = x.snd := by rfl

/-- `sierpinskiRestrictDomNucleus P` is strictly idempotent: `k(k x) = k x`. -/
theorem sierpinskiRestrictDomNucleus_idem (P : Type u) [PartialCombinatoryAlgebra P]
    (x : ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier) :
    sierpinskiRestrictDomNucleus P (sierpinskiRestrictDomNucleus P x) =
      sierpinskiRestrictDomNucleus P x := by
  let x' : SierpinskiPair (perArrowAlgebra P).toArrowStructure := x
  let R : PER P := x'.fst
  let S : PER P := x'.snd
  have hxRS : R ≤ S := (perArrowStructure_le_iff (P := P)).mp x'.le_snd
  apply SierpinskiPair.ext
  · refine PER.ext (LowerSet.ext (Set.ext fun ⟨a, b⟩ ↦ ?_))
    change (a, b) ∈ perRestrictDom (perRestrictDom R S) S ↔ (a, b) ∈ perRestrictDom R S
    simp only [mem_perRestrictDom_iff]
    constructor
    · rintro ⟨hab, ⟨_, ha, _⟩, ⟨_, _, hb⟩⟩; exact ⟨hab, ha, hb⟩
    · rintro ⟨hab, ha, hb⟩; exact ⟨hab, ⟨hxRS ha, ha, ha⟩, ⟨hxRS hb, hb, hb⟩⟩
  · rfl

/-- `sierpinskiRestrictDomNucleus P` preserves separator membership in both directions. -/
theorem sierpinskiRestrictDomNucleus_mem_sep_iff (P : Type u) [PartialCombinatoryAlgebra P]
    (x : ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).carrier) :
    sierpinskiRestrictDomNucleus P x ∈
      ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).sep ↔
      x ∈ ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).sep := by
  let x' : SierpinskiPair (perArrowAlgebra P).toArrowStructure := x
  let R : PER P := x'.fst
  let S : PER P := x'.snd
  have hxRS : R ≤ S := (perArrowStructure_le_iff (P := P)).mp x'.le_snd
  have hL : sierpinskiRestrictDomNucleus P x ∈
      ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).sep ↔
      perRestrictDom R S ∈ perSep P := by
    rw [ArrowAlgebra.mem_sierpinski_sep_iff, perArrowAlgebra_sep]
    exact Iff.rfl
  have hR : x ∈ ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).sep ↔
      R ∈ perSep P := by
    rw [ArrowAlgebra.mem_sierpinski_sep_iff, perArrowAlgebra_sep]
    exact Iff.rfl
  rw [hL, hR, mem_perSep_iff_diag, mem_perSep_iff_diag]
  constructor
  · rintro ⟨a, ha_filt, hmem⟩
    rw [mem_perRestrictDom_iff] at hmem
    exact ⟨a, ha_filt, hmem.2.1⟩
  · rintro ⟨a, ha_filt, haR⟩
    refine ⟨a, ha_filt, ?_⟩
    rw [mem_perRestrictDom_iff]
    exact ⟨hxRS haR, haR, haR⟩

/-- `sierpinskiRestrictDomNucleus P` is a nucleus on `PER(P)^→`
(`{domnucl}`(iii), lines 1282, 1289–1293). -/
theorem isNucleus_sierpinskiRestrictDom (P : Type u) [PartialCombinatoryAlgebra P] :
    ((perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)).IsNucleus
      (sierpinskiRestrictDomNucleus P) where
  mono {x y} hxy := by
    let x' : SierpinskiPair (perArrowAlgebra P).toArrowStructure := x
    let y' : SierpinskiPair (perArrowAlgebra P).toArrowStructure := y
    let Rx : PER P := x'.fst; let Sx : PER P := x'.snd
    let Ry : PER P := y'.fst; let Sy : PER P := y'.snd
    have hxy' : (perArrowAlgebra P).le Rx Ry ∧ (perArrowAlgebra P).le Sx Sy :=
      (ArrowAlgebra.sierpinski_le_iff (perArrowAlgebra P)
        (perArrowAlgebra_isBinaryImplicative P)).mp hxy
    have hR : Rx ≤ Ry := (perArrowStructure_le_iff (P := P)).mp hxy'.1
    have hS : Sx ≤ Sy := (perArrowStructure_le_iff (P := P)).mp hxy'.2
    exact (ArrowAlgebra.sierpinski_le_iff (perArrowAlgebra P)
      (perArrowAlgebra_isBinaryImplicative P)).mpr
      ⟨(perArrowStructure_le_iff (P := P)).mpr (perRestrictDom_mono hR hS),
       (perArrowStructure_le_iff (P := P)).mpr hS⟩
  id_le_sep := by
    let S := (perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)
    let k := sierpinskiRestrictDomNucleus P
    let f : S.carrier → PER P := fun a ↦
      perHimp (a.fst : PER P) (perRestrictDom a.fst a.snd) ⊓ perHimp (a.snd : PER P) a.snd
    let lhs : PER P := ⨅ a : S.carrier, f a
    have h1 := ArrowAlgebra.sierpinski_iInf_fst (perArrowAlgebra P)
      (perArrowAlgebra_isBinaryImplicative P) (fun a ↦ S.himp a (k a))
    have h2 : (fun a : S.carrier ↦ (S.himp a (k a)).fst) = f := by
      funext a
      exact (ArrowAlgebra.sierpinski_himp_fst (perArrowAlgebra P)
        (perArrowAlgebra_isBinaryImplicative P) a (k a)).trans (perArrowStructure_inf _ _)
    have h3 : (perArrowAlgebra P).iInf f = lhs := perArrowStructure_iInf (P := P) f
    have heq : (S.iInf fun a ↦ S.himp a (k a)).fst = lhs :=
      h1.trans ((congrArg (perArrowAlgebra P).iInf h2).trans h3)
    have hlhs : lhs ∈ perSep P := by
      rw [mem_perSep_iff_diag]
      refine ⟨PartialCombinatoryAlgebra.iComb, PartialCombinatoryAlgebra.iComb_mem, ?_⟩
      dsimp only [lhs]
      rw [PER.mem_iInf_iff]
      intro a
      let a' : SierpinskiPair (perArrowAlgebra P).toArrowStructure := a
      let Ra : PER P := a'.fst
      let Sa : PER P := a'.snd
      have haRS : Ra ≤ Sa := (perArrowStructure_le_iff (P := P)).mp a'.le_snd
      change (PartialCombinatoryAlgebra.iComb, PartialCombinatoryAlgebra.iComb) ∈
        perHimp Ra (perRestrictDom Ra Sa) ⊓ perHimp Sa Sa
      rw [PER.mem_inf_iff, mem_perHimp_iff, mem_perHimp_iff]
      refine ⟨fun y y' hy ↦ ?_, fun y y' hy ↦ ?_⟩
      · refine ⟨PartialCombinatoryAlgebra.iComb_dom y,
          PartialCombinatoryAlgebra.iComb_dom y', ?_⟩
        rw [mem_perRestrictDom_iff]
        have hyy : (y, y) ∈ Ra := Ra.trans hy (Ra.symm hy)
        have hy'y' : (y', y') ∈ Ra := Ra.trans (Ra.symm hy) hy
        exact ⟨Sa.mem_of_le (PartialCombinatoryAlgebra.iComb_app_le y)
            (PartialCombinatoryAlgebra.iComb_app_le y') (haRS hy),
          Ra.mem_of_le (PartialCombinatoryAlgebra.iComb_app_le y)
            (PartialCombinatoryAlgebra.iComb_app_le y) hyy,
          Ra.mem_of_le (PartialCombinatoryAlgebra.iComb_app_le y')
            (PartialCombinatoryAlgebra.iComb_app_le y') hy'y'⟩
      · refine ⟨PartialCombinatoryAlgebra.iComb_dom y,
          PartialCombinatoryAlgebra.iComb_dom y', ?_⟩
        exact Sa.mem_of_le (PartialCombinatoryAlgebra.iComb_app_le y)
          (PartialCombinatoryAlgebra.iComb_app_le y') hy
    have hlhs' : lhs ∈ (perArrowAlgebra P).sep := hlhs
    exact (ArrowAlgebra.mem_sierpinski_sep_iff (perArrowAlgebra P)
      (perArrowAlgebra_isBinaryImplicative P)).mpr (heq.symm ▸ hlhs')
  map_himp_sep := by
    let S := (perArrowAlgebra P).sierpinski (perArrowAlgebra_isBinaryImplicative P)
    let k := sierpinskiRestrictDomNucleus P
    let f : S.carrier → S.carrier → PER P := fun a b ↦
      perHimp (perHimp (a.fst : PER P) (perRestrictDom b.fst b.snd) ⊓ perHimp (a.snd : PER P) b.snd)
        (perHimp (perRestrictDom a.fst a.snd) (perRestrictDom b.fst b.snd) ⊓
          perHimp (a.snd : PER P) b.snd) ⊓
      perHimp (perHimp (a.snd : PER P) b.snd) (perHimp (a.snd : PER P) b.snd)
    let lhs : PER P := ⨅ a : S.carrier, ⨅ b : S.carrier, f a b
    have hinner : ∀ a : S.carrier,
        (S.iInf fun b ↦ S.himp (S.himp a (k b)) (S.himp (k a) (k b))).fst = ⨅ b, f a b := by
      intro a
      have h1 := ArrowAlgebra.sierpinski_iInf_fst (perArrowAlgebra P)
        (perArrowAlgebra_isBinaryImplicative P)
        (fun b ↦ S.himp (S.himp a (k b)) (S.himp (k a) (k b)))
      have h2 : (fun b : S.carrier ↦
          (S.himp (S.himp a (k b)) (S.himp (k a) (k b))).fst) = f a := by
        funext b
        have hhimp : ∀ R T : PER P, (perArrowAlgebra P).himp R T = perHimp R T := fun R T ↦ by
          change (perArrowStructure P).himp R T = perHimp R T
          exact perArrowStructure_himp R T
        have h0 := (ArrowAlgebra.sierpinski_himp_fst (perArrowAlgebra P)
          (perArrowAlgebra_isBinaryImplicative P) (S.himp a (k b)) (S.himp (k a) (k b))).trans
          (perArrowStructure_inf _ _)
        have h1' := (ArrowAlgebra.sierpinski_himp_fst (perArrowAlgebra P)
          (perArrowAlgebra_isBinaryImplicative P) a (k b)).trans (perArrowStructure_inf _ _)
        have h2' := (ArrowAlgebra.sierpinski_himp_fst (perArrowAlgebra P)
          (perArrowAlgebra_isBinaryImplicative P) (k a) (k b)).trans (perArrowStructure_inf _ _)
        have h3' := ArrowAlgebra.sierpinski_himp_snd (perArrowAlgebra P)
          (perArrowAlgebra_isBinaryImplicative P) a (k b)
        have h4' := ArrowAlgebra.sierpinski_himp_snd (perArrowAlgebra P)
          (perArrowAlgebra_isBinaryImplicative P) (k a) (k b)
        dsimp only [f]
        rw [h0, h1', h2', h3', h4', sierpinskiRestrictDomNucleus_fst,
          sierpinskiRestrictDomNucleus_fst, sierpinskiRestrictDomNucleus_snd,
          sierpinskiRestrictDomNucleus_snd]
        rw [hhimp, hhimp]
        rfl
      exact h1.trans ((congrArg (perArrowAlgebra P).iInf h2).trans (perArrowStructure_iInf _))
    have houter : (S.iInf fun a ↦ S.iInf fun b ↦
        S.himp (S.himp a (k b)) (S.himp (k a) (k b))).fst = lhs := by
      have h1 := ArrowAlgebra.sierpinski_iInf_fst (perArrowAlgebra P)
        (perArrowAlgebra_isBinaryImplicative P)
        (fun a ↦ S.iInf fun b ↦ S.himp (S.himp a (k b)) (S.himp (k a) (k b)))
      have h2 : (fun a : S.carrier ↦
          (S.iInf fun b ↦ S.himp (S.himp a (k b)) (S.himp (k a) (k b))).fst) =
          fun a ↦ ⨅ b, f a b := funext hinner
      exact h1.trans ((congrArg (perArrowAlgebra P).iInf h2).trans (perArrowStructure_iInf _))
    have hlhs : lhs ∈ perSep P := by
      rw [mem_perSep_iff_diag]
      refine ⟨PartialCombinatoryAlgebra.iComb, PartialCombinatoryAlgebra.iComb_mem, ?_⟩
      dsimp only [lhs]
      rw [PER.mem_iInf_iff]
      intro a
      rw [PER.mem_iInf_iff]
      intro b
      let a' : SierpinskiPair (perArrowAlgebra P).toArrowStructure := a
      let b' : SierpinskiPair (perArrowAlgebra P).toArrowStructure := b
      let Ra : PER P := a'.fst; let Sa : PER P := a'.snd
      let Rb : PER P := b'.fst; let Sb : PER P := b'.snd
      change (PartialCombinatoryAlgebra.iComb, PartialCombinatoryAlgebra.iComb) ∈
        perHimp (perHimp Ra (perRestrictDom Rb Sb) ⊓ perHimp Sa Sb)
          (perHimp (perRestrictDom Ra Sa) (perRestrictDom Rb Sb) ⊓ perHimp Sa Sb) ⊓
        perHimp (perHimp Sa Sb) (perHimp Sa Sb)
      rw [PER.mem_inf_iff, mem_perHimp_iff, mem_perHimp_iff]
      refine ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩
      · refine ⟨PartialCombinatoryAlgebra.iComb_dom x,
          PartialCombinatoryAlgebra.iComb_dom x', ?_⟩
        rw [PER.mem_inf_iff] at hx ⊢
        have hx₁ : (((PartialApplicativePoset.app PartialCombinatoryAlgebra.iComb x).get _),
            ((PartialApplicativePoset.app PartialCombinatoryAlgebra.iComb x').get _)) ∈
            perHimp Ra (perRestrictDom Rb Sb) :=
          (perHimp Ra (perRestrictDom Rb Sb)).mem_of_le
            (PartialCombinatoryAlgebra.iComb_app_le x)
            (PartialCombinatoryAlgebra.iComb_app_le x') hx.1
        have hx₂ : (((PartialApplicativePoset.app PartialCombinatoryAlgebra.iComb x).get _),
            ((PartialApplicativePoset.app PartialCombinatoryAlgebra.iComb x').get _)) ∈
            perHimp Sa Sb :=
          (perHimp Sa Sb).mem_of_le
            (PartialCombinatoryAlgebra.iComb_app_le x)
            (PartialCombinatoryAlgebra.iComb_app_le x') hx.2
        refine ⟨?_, hx₂⟩
        rw [mem_perHimp_iff]
        intro s s' hs
        rw [mem_perRestrictDom_iff] at hs
        rw [mem_perHimp_iff] at hx₁ hx₂
        obtain ⟨hxs, hxs', hU⟩ := hx₂ s s' hs.1
        obtain ⟨_, _, hT₁⟩ := hx₁ s s hs.2.1
        obtain ⟨_, _, hT₂⟩ := hx₁ s' s' hs.2.2
        refine ⟨hxs, hxs', ?_⟩
        rw [mem_perRestrictDom_iff]
        rw [mem_perRestrictDom_iff] at hT₁ hT₂
        exact ⟨hU, hT₁.2.1, hT₂.2.2⟩
      · refine ⟨PartialCombinatoryAlgebra.iComb_dom x,
          PartialCombinatoryAlgebra.iComb_dom x', ?_⟩
        exact (perHimp Sa Sb).mem_of_le
          (PartialCombinatoryAlgebra.iComb_app_le x)
          (PartialCombinatoryAlgebra.iComb_app_le x') hx
    have hlhs' : lhs ∈ (perArrowAlgebra P).sep := hlhs
    exact (ArrowAlgebra.mem_sierpinski_sep_iff (perArrowAlgebra P)
      (perArrowAlgebra_isBinaryImplicative P)).mpr (houter.symm ▸ hlhs')

/-- Specialization of `sierpinskiRestrictDomNucleus` to `kleenePERArrowAlgebra`. -/
noncomputable def kleeneRestrictDomNucleus :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier →
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier :=
  @sierpinskiRestrictDomNucleus (DiscretePoset ℕ) kleeneFirstPCA

@[simp, grind =] theorem kleeneRestrictDomNucleus_fst
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    (kleeneRestrictDomNucleus x).fst =
      @perRestrictDom (DiscretePoset ℕ)
        kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder x.fst x.snd := by rfl

@[simp, grind =] theorem kleeneRestrictDomNucleus_snd
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    (kleeneRestrictDomNucleus x).snd = x.snd := by rfl

theorem kleeneRestrictDomNucleus_idem
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    kleeneRestrictDomNucleus (kleeneRestrictDomNucleus x) = kleeneRestrictDomNucleus x :=
  @sierpinskiRestrictDomNucleus_idem (DiscretePoset ℕ) kleeneFirstPCA x

theorem kleeneRestrictDomNucleus_mem_sep_iff
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    kleeneRestrictDomNucleus x ∈
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).sep ↔
      x ∈ (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).sep :=
  @sierpinskiRestrictDomNucleus_mem_sep_iff (DiscretePoset ℕ) kleeneFirstPCA x

theorem isNucleus_kleeneRestrictDom :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
      kleeneRestrictDomNucleus :=
  @isNucleus_sierpinskiRestrictDom (DiscretePoset ℕ) kleeneFirstPCA

end DomNucl

end Papers.arxiv_2308_14096
