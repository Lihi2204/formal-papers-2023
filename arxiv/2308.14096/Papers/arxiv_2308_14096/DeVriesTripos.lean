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

public import Papers.arxiv_2308_14096.ExtensionalModifiedRealizability
public import Papers.arxiv_2308_14096.ModifiedRealizability
public import Papers.arxiv_2308_14096.Subtriposes
public import Papers.arxiv_2308_14096.ArrowTripos
public import Mathlib.Computability.Partrec

/-!
# De Vries's Extensional Modified Realizability Tripos `V` (`arXiv:2308.14096v5`)

Formalizes the second half of Section 7.3 of Benno van den Berg and Marcus Briet, *"Arrow algebras"*
(`arXiv:2308.14096v5`), covering De Vries's indexed preorder `V` (`{meestripos}`), equivalence and
commutation of nuclei on arrow algebras (`{domnucl}`(i)), the successor-shift nucleus `j` on
`PER(ℕ)^→` and its equivalence with the modification nucleus (`{domnucl}`(ii)), strict commutation
`j ∘ k = k ∘ j` with the domain-restriction nucleus `k` (`{domnucl}`(iii)–(iv)), and the resulting
tripos equivalence `V ≃ B^{jk}` (`{arrowalgfordevries}`), verified under standard Lean axioms.

## Main declarations

- `DeVriesPred`, `deVriesPreorderedSet`, `deVriesIndexedPreorder`: De Vries's extensional
  modified realizability indexed preorder `V` (`{meestripos}`).
- `deVriesBot`, `deVriesTop`, `deVriesPUnit_equiv_bot_or_top`,
  `not_strict_chain_three_deVriesPUnit`: classification of the fiber `V(PUnit)` up to preorder
  equivalence (two classes `bot < top`, no strict 3-chain).
- `ArrowAlgebra.EquivalentNuclei`, `ArrowAlgebra.isNucleus_of_equivalentNuclei`,
  `ArrowAlgebra.isNucleus_comp_of_commute`, `ArrowAlgebra.equivalentNuclei_comp_of_commute`:
  equivalence of nuclei and composition of commuting nuclei (`{domnucl}`(i)).
- `perMapSucc`, `kleeneShiftZeroPER`, `kleeneShiftModNucleus`,
  `equivalentNuclei_kleeneShiftMod_modification`, `isNucleus_kleeneShiftMod`: the successor-shift
  nucleus `j(R, S) = (σ_* R, σ_* S ∪ {(0, 0)})` on `PER(ℕ)^→` (`{domnucl}`(ii)).
- `kleeneShiftMod_comp_restrictDom_eq`, `equivalentNuclei_shiftMod_restrictDom`,
  `isNucleus_kleeneShiftMod_comp_restrictDom`, `isNucleus_restrictDom_comp_kleeneShiftMod`:
  commutation of `j` and `k` (`{domnucl}`(iv)).
- `deVriesShiftNucleus`, `deVriesShiftArrowAlgebra`, `equivalentNuclei_deVriesShift_deVries`,
  `deVriesShiftNucleus_subtripos_mem_iff`, `deVriesToShiftSubtriposNatTrans`,
  `deVriesEquivShiftSubtripos`, `deVriesEquivShiftArrowAlgebra`: the arrow algebra `B^{jk}` and
  equivalence `V ≃ B^{jk}` (`{arrowalgfordevries}`).
- `ArrowAlgebra.isNucleus_comp_of_mem_sep`, `deVriesNucleus`, `isNucleus_deVriesNucleus`,
  `deVriesArrowAlgebra`, `deVriesNucleus_subtripos_mem_iff`, `deVriesToSubtriposNatTrans`,
  `deVriesEquivSubtripos`, `deVriesEquivArrowAlgebra`, `deVriesTripos`,
  `exists_deVriesTripos_nontrivial`: equivalent presentation via `k ∘ j_mod`, induced `SetTripos`
  structure on `V`, and non-vacuity witness.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex`, Section 7.3
(`{meestripos}` lines 1265–1271, equivalence of nuclei line 1273, `{domnucl}` lines 1275–1297,
`{arrowalgfordevries}` lines 1299–1303). Minor notation slips in `{meestripos}`: `\Sigma^I` for
`\Sigma_V^I` (line 1267) and `\beta_0(x)` for `\beta_0(i)` (line 1268).
-/

public section

namespace Papers.arxiv_2308_14096

open PartialCombinatoryAlgebra (kleeneApp kleeneFirstPCA)
open PartialApplicativePoset (DiscretePoset)

universe u w

/-! ### Section 7.3: De Vries's Tripos `V` (`{meestripos}`) -/

section DeVriesDef

/-- Elements of De Vries's universe
`Σ_V = { (A₀, A₁, ∼) | A₀ ⊆ A₁ ⊆ ℕ, 0 ∈ A₁, ∼ equivalence relation on A₁ }` (`{meestripos}`).
The relation `rel : Set (ℕ × ℕ)` is supported strictly on `snd × snd` via `rel_self_iff`. -/
@[ext] structure DeVriesPred : Type where
  /-- First component `A₀ ⊆ ℕ`. -/
  fst : Set ℕ
  /-- Second component `A₁ ⊆ ℕ`. -/
  snd : Set ℕ
  /-- Inclusion `A₀ ⊆ A₁`. -/
  subset_snd : fst ⊆ snd
  /-- Basepoint membership `0 ∈ A₁`. -/
  zero_mem : 0 ∈ snd
  /-- Equivalence relation `∼` supported strictly on `A₁ × A₁`. -/
  rel : Set (ℕ × ℕ)
  /-- Symmetry of `rel`. -/
  rel_symm : ∀ {n m : ℕ}, (n, m) ∈ rel → (m, n) ∈ rel
  /-- Transitivity of `rel`. -/
  rel_trans : ∀ {n m k : ℕ}, (n, m) ∈ rel → (m, k) ∈ rel → (n, k) ∈ rel
  /-- Support and reflexivity on `snd`: `(n, n) ∈ rel ↔ n ∈ snd`. -/
  rel_self_iff : ∀ {n : ℕ}, (n, n) ∈ rel ↔ n ∈ snd

/-- `p.rel` restricts to an `Equivalence` on the subtype `{ n : ℕ // n ∈ p.snd }`. -/
theorem DeVriesPred.toEquivalence (p : DeVriesPred) :
    Equivalence (fun a b : { n : ℕ // n ∈ p.snd } ↦ (a.1, b.1) ∈ p.rel) where
  refl a := p.rel_self_iff.mpr a.2
  symm h := p.rel_symm h
  trans h₁ h₂ := p.rel_trans h₁ h₂

/-- Any `(n, m) ∈ p.rel` implies both `n ∈ p.snd` and `m ∈ p.snd`. -/
theorem DeVriesPred.mem_snd_of_rel {p : DeVriesPred} {n m : ℕ} (h : (n, m) ∈ p.rel) :
    n ∈ p.snd ∧ m ∈ p.snd :=
  ⟨p.rel_self_iff.mp (p.rel_trans h (p.rel_symm h)),
   p.rel_self_iff.mp (p.rel_trans (p.rel_symm h) h)⟩

private lemma part_some_dom_get {α : Type u} {p : Part α} {c : α} (heq : p = Part.some c) :
    ∃ h : p.Dom, p.get h = c :=
  ⟨by rw [heq]; exact Part.some_dom c, Part.get_eq_of_mem (by rw [heq]; exact Part.mem_some c) _⟩

private lemma part_eq_dom_get {α : Type u} {p q : Part α} (heq : p = q) (h : q.Dom) :
    ∃ h' : p.Dom, p.get h' = q.get h :=
  ⟨heq.symm ▸ h, Part.get_eq_of_mem (by rw [heq]; exact Part.get_mem h) _⟩

private lemma kleeneApp_code_const (c n : ℕ) :
    kleeneApp (DiscretePoset.of (Encodable.encode (Nat.Partrec.Code.const c)))
      (DiscretePoset.of n) = Part.some (DiscretePoset.of c) := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const, Part.map_some]

private lemma kleeneApp_comp_dom_get (r₁ r₂ n : ℕ)
    (h₁ : (kleeneApp (DiscretePoset.of r₁) (DiscretePoset.of n)).Dom)
    (h₂ : (kleeneApp (DiscretePoset.of r₂)
      (DiscretePoset.of
        ((kleeneApp (DiscretePoset.of r₁) (DiscretePoset.of n)).get h₁).val)).Dom) :
    let r : ℕ := Encodable.encode
      ((Denumerable.ofNat Nat.Partrec.Code r₂).comp (Denumerable.ofNat Nat.Partrec.Code r₁))
    ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
      (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h =
        (kleeneApp (DiscretePoset.of r₂)
          (DiscretePoset.of
            ((kleeneApp (DiscretePoset.of r₁) (DiscretePoset.of n)).get h₁).val)).get h₂ := by
  let r : ℕ := Encodable.encode
    ((Denumerable.ofNat Nat.Partrec.Code r₂).comp (Denumerable.ofNat Nat.Partrec.Code r₁))
  let y := (kleeneApp (DiscretePoset.of r₁) (DiscretePoset.of n)).get h₁
  have hmem : (kleeneApp (DiscretePoset.of r₂) (DiscretePoset.of y.val)).get h₂ ∈
      kleeneApp (DiscretePoset.of r) (DiscretePoset.of n) := by
    dsimp only [r]; rw [kleeneApp_code_comp, Part.mem_bind_iff]
    exact ⟨y, Part.get_mem h₁, by simp [DiscretePoset.of_val]⟩
  exact ⟨hmem.1, Part.get_eq_of_mem hmem hmem.1⟩

/-- Preorder on `I → DeVriesPred` in De Vries's tripos (`{meestripos}`). -/
@[expose] def deVriesPreorderedSet (I : Type) : PreorderedSet.{0} where
  carrier := I → DeVriesPred
  preorder :=
    { le α β := ∃ r : ℕ, ∀ i : I,
        (∀ n ∈ (α i).snd,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).snd) ∧
        (∀ n ∈ (α i).snd, ∀ m ∈ (α i).snd, (n, m) ∈ (α i).rel →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of m)).Dom,
            (((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h₁).val,
             ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of m)).get h₂).val) ∈ (β i).rel) ∧
        (∀ n ∈ (α i).fst,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).fst)
      le_refl α := by
        refine ⟨Encodable.encode Nat.Partrec.Code.id, fun i ↦
          ⟨fun n hn ↦ ?_, fun n _ m _ hnm ↦ ?_, fun n hn ↦ ?_⟩⟩
        · obtain ⟨h, hg⟩ := part_some_dom_get (kleeneApp_code_id n); exact ⟨h, by rw [hg]; exact hn⟩
        · obtain ⟨h₁, hg₁⟩ := part_some_dom_get (kleeneApp_code_id n)
          obtain ⟨h₂, hg₂⟩ := part_some_dom_get (kleeneApp_code_id m)
          exact ⟨h₁, h₂, by rw [hg₁, hg₂]; exact hnm⟩
        · obtain ⟨h, hg⟩ := part_some_dom_get (kleeneApp_code_id n); exact ⟨h, by rw [hg]; exact hn⟩
      le_trans α β γ hαβ hβγ := by
        obtain ⟨r₁, hr₁⟩ := hαβ; obtain ⟨r₂, hr₂⟩ := hβγ
        let r : ℕ := Encodable.encode
          ((Denumerable.ofNat Nat.Partrec.Code r₂).comp (Denumerable.ofNat Nat.Partrec.Code r₁))
        refine ⟨r, fun i ↦ ⟨fun n hn ↦ ?_, fun n hn m hm hnm ↦ ?_, fun n hn ↦ ?_⟩⟩
        · obtain ⟨h₁, hm₁⟩ := (hr₁ i).1 n hn; obtain ⟨h₂, hm₂⟩ := (hr₂ i).1 _ hm₁
          obtain ⟨h, hg⟩ := kleeneApp_comp_dom_get r₁ r₂ n h₁ h₂; exact ⟨h, by rw [hg]; exact hm₂⟩
        · obtain ⟨h₁, h₂, hrel₁⟩ := (hr₁ i).2.1 n hn m hm hnm
          obtain ⟨hns, hms⟩ := (β i).mem_snd_of_rel hrel₁
          obtain ⟨h₁', h₂', hrel₂⟩ := (hr₂ i).2.1 _ hns _ hms hrel₁
          obtain ⟨h₁'', hg₁⟩ := kleeneApp_comp_dom_get r₁ r₂ n h₁ h₁'
          obtain ⟨h₂'', hg₂⟩ := kleeneApp_comp_dom_get r₁ r₂ m h₂ h₂'
          exact ⟨h₁'', h₂'', by rw [hg₁, hg₂]; exact hrel₂⟩
        · obtain ⟨h₁, hm₁⟩ := (hr₁ i).2.2 n hn; obtain ⟨h₂, hm₂⟩ := (hr₂ i).2.2 _ hm₁
          obtain ⟨h, hg⟩ := kleeneApp_comp_dom_get r₁ r₂ n h₁ h₂
          exact ⟨h, by rw [hg]; exact hm₂⟩ }

/-- Fiber ordering characterization for `deVriesPreorderedSet`. -/
@[simp, grind =] theorem deVriesPreorderedSet_le_iff (I : Type) {α β : I → DeVriesPred} :
    (deVriesPreorderedSet I).le α β ↔
      ∃ r : ℕ, ∀ i : I,
        (∀ n ∈ (α i).snd,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).snd) ∧
        (∀ n ∈ (α i).snd, ∀ m ∈ (α i).snd, (n, m) ∈ (α i).rel →
          ∃ h₁ : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
          ∃ h₂ : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of m)).Dom,
            (((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h₁).val,
             ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of m)).get h₂).val) ∈ (β i).rel) ∧
        (∀ n ∈ (α i).fst,
          ∃ h : (kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).Dom,
            ((kleeneApp (DiscretePoset.of r) (DiscretePoset.of n)).get h).val ∈ (β i).fst) :=
  iff_of_eq ((deVriesPreorderedSet I).le_def α β)

/-- De Vries's indexed preorder `V : Setᵒᵖ → Preorder` (`{meestripos}`). -/
@[expose] def deVriesIndexedPreorder : IndexedPreorder.{0, 0} where
  obj := deVriesPreorderedSet
  reindex {I J} f :=
    { toFun := fun (α : J → DeVriesPred) ↦ α ∘ f
      monotone' := fun α β h ↦ by
        obtain ⟨r, hr⟩ := (deVriesPreorderedSet_le_iff J).mp h
        exact (deVriesPreorderedSet_le_iff I (α := α ∘ f) (β := β ∘ f)).mpr ⟨r, fun i ↦ hr (f i)⟩ }
  reindex_id _ α := PreorderedSet.equiv_refl _ α
  reindex_comp _ _ _ := PreorderedSet.equiv_refl _ _

@[simp, grind =] theorem deVriesIndexedPreorder_obj (I : Type) :
    deVriesIndexedPreorder.obj I = deVriesPreorderedSet I := by rfl

@[simp, grind =] theorem deVriesIndexedPreorder_reindex {I J : Type} (f : I → J)
    (α : J → DeVriesPred) : deVriesIndexedPreorder.reindex f α = α ∘ f := by rfl

end DeVriesDef

/-! ### Fiber `V(PUnit)` Classification -/

section DeVriesPUnit

/-- Bottom element `(∅, {0}, =)` in `DeVriesPred`. -/
def deVriesBot : DeVriesPred where
  fst := ∅
  snd := {0}
  subset_snd := Set.empty_subset _
  zero_mem := Set.mem_singleton 0
  rel := { p : ℕ × ℕ | p.1 = 0 ∧ p.2 = 0 }
  rel_symm h := ⟨h.2, h.1⟩
  rel_trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  rel_self_iff := ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- Top element `({0}, {0}, =)` in `DeVriesPred`. -/
def deVriesTop : DeVriesPred where
  fst := {0}
  snd := {0}
  subset_snd := Set.Subset.rfl
  zero_mem := Set.mem_singleton 0
  rel := { p : ℕ × ℕ | p.1 = 0 ∧ p.2 = 0 }
  rel_symm h := ⟨h.2, h.1⟩
  rel_trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  rel_self_iff := ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

private lemma deVriesPUnit_const_le (p q : DeVriesPred) (c : ℕ) (hc_snd : c ∈ q.snd)
    (hc_fst : p.fst.Nonempty → c ∈ q.fst) :
    (deVriesPreorderedSet PUnit).le (fun _ ↦ p) (fun _ ↦ q) := by
  refine (deVriesPreorderedSet_le_iff PUnit).mpr
    ⟨Encodable.encode (Nat.Partrec.Code.const c), fun _ ↦
      ⟨fun n _ ↦ ?_, fun n _ m _ _ ↦ ?_, fun n hn ↦ ?_⟩⟩
  · obtain ⟨h, hg⟩ := part_some_dom_get (kleeneApp_code_const c n)
    exact ⟨h, by rw [hg]; exact hc_snd⟩
  · obtain ⟨h₁, hg₁⟩ := part_some_dom_get (kleeneApp_code_const c n)
    obtain ⟨h₂, hg₂⟩ := part_some_dom_get (kleeneApp_code_const c m)
    exact ⟨h₁, h₂, by rw [hg₁, hg₂]; exact q.rel_self_iff.mpr hc_snd⟩
  · obtain ⟨h, hg⟩ := part_some_dom_get (kleeneApp_code_const c n)
    exact ⟨h, by rw [hg]; exact hc_fst ⟨n, hn⟩⟩

/-- Every element of `V(PUnit)` is preorder-equivalent to either `fun _ ↦ deVriesBot` or
`fun _ ↦ deVriesTop`. -/
theorem deVriesPUnit_equiv_bot_or_top (α : (deVriesPreorderedSet PUnit).carrier) :
    (deVriesPreorderedSet PUnit).equiv α (fun _ ↦ deVriesBot) ∨
      (deVriesPreorderedSet PUnit).equiv α (fun _ ↦ deVriesTop) := by
  have hα : α = fun _ ↦ α PUnit.unit := funext fun _ ↦ rfl
  rw [hα]
  by_cases hne : (α PUnit.unit).fst.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    refine Or.inr ((PreorderedSet.equiv_iff _).mpr ⟨?_, ?_⟩)
    · exact deVriesPUnit_const_le (α PUnit.unit) deVriesTop 0 (Set.mem_singleton 0)
        fun _ ↦ Set.mem_singleton 0
    · exact deVriesPUnit_const_le deVriesTop (α PUnit.unit) b₀ ((α PUnit.unit).subset_snd hb₀)
        fun _ ↦ hb₀
  · have hemp : (α PUnit.unit).fst = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine Or.inl ((PreorderedSet.equiv_iff _).mpr ⟨?_, ?_⟩)
    · exact deVriesPUnit_const_le (α PUnit.unit) deVriesBot 0 (Set.mem_singleton 0)
        fun h ↦ absurd (hemp ▸ h) (by simp)
    · exact deVriesPUnit_const_le deVriesBot (α PUnit.unit) 0 (α PUnit.unit).zero_mem
        fun ⟨n, hn⟩ ↦ False.elim hn

/-- `V(PUnit)` contains no strict 3-chain `a < b < c`. -/
theorem not_strict_chain_three_deVriesPUnit (a b c : (deVriesPreorderedSet PUnit).carrier)
    (hab : (deVriesPreorderedSet PUnit).le a b) (hbc : (deVriesPreorderedSet PUnit).le b c) :
    (deVriesPreorderedSet PUnit).le b a ∨ (deVriesPreorderedSet PUnit).le c b := by
  have hbt : (deVriesPreorderedSet PUnit).le (fun _ ↦ deVriesTop)
      (fun _ ↦ deVriesBot) → False := by
    intro h; obtain ⟨_, hr⟩ := (deVriesPreorderedSet_le_iff PUnit).mp h
    exact (hr PUnit.unit).2.2 0 (Set.mem_singleton 0) |>.2
  rcases deVriesPUnit_equiv_bot_or_top a with ha | ha <;>
    rcases deVriesPUnit_equiv_bot_or_top b with hb | hb <;>
    rcases deVriesPUnit_equiv_bot_or_top c with hc | hc <;>
    obtain ⟨ha₁, ha₂⟩ := (PreorderedSet.equiv_iff _).mp ha <;>
    obtain ⟨hb₁, hb₂⟩ := (PreorderedSet.equiv_iff _).mp hb <;>
    obtain ⟨hc₁, hc₂⟩ := (PreorderedSet.equiv_iff _).mp hc <;>
    first
    | exact Or.inl ((deVriesPreorderedSet PUnit).le_trans hb₁ ha₂)
    | exact Or.inr ((deVriesPreorderedSet PUnit).le_trans hc₁ hb₂)
    | exact False.elim (hbt ((deVriesPreorderedSet PUnit).le_trans ha₂
        ((deVriesPreorderedSet PUnit).le_trans hab hb₁)))
    | exact False.elim (hbt ((deVriesPreorderedSet PUnit).le_trans hb₂
        ((deVriesPreorderedSet PUnit).le_trans hbc hc₁)))

end DeVriesPUnit

/-! ### Section 7.3: Equivalent Nuclei, Commuting Nuclei, and the Shift Nucleus (`{domnucl}`) -/

section DomNuclV5

/-- Two operations `j₁, j₂ : A → A` on an arrow algebra `A` are equivalent when
`⨅ a, j₁ a → j₂ a ∈ A.sep` and `⨅ a, j₂ a → j₁ a ∈ A.sep`. -/
def ArrowAlgebra.EquivalentNuclei (A : ArrowAlgebra.{u})
    (j₁ j₂ : A.carrier → A.carrier) : Prop :=
  (A.iInf fun a ↦ A.himp (j₁ a) (j₂ a)) ∈ A.sep ∧
    (A.iInf fun a ↦ A.himp (j₂ a) (j₁ a)) ∈ A.sep

/-- Definitional equality for `ArrowAlgebra.EquivalentNuclei`. -/
theorem ArrowAlgebra.equivalentNuclei_def (A : ArrowAlgebra.{u})
    (j₁ j₂ : A.carrier → A.carrier) :
    A.EquivalentNuclei j₁ j₂ =
      ((A.iInf fun a ↦ A.himp (j₁ a) (j₂ a)) ∈ A.sep ∧
        (A.iInf fun a ↦ A.himp (j₂ a) (j₁ a)) ∈ A.sep) := by rfl

/-- Characterization of `ArrowAlgebra.EquivalentNuclei`. -/
@[simp, grind =] theorem ArrowAlgebra.equivalentNuclei_iff (A : ArrowAlgebra.{u})
    {j₁ j₂ : A.carrier → A.carrier} :
    A.EquivalentNuclei j₁ j₂ ↔
      (A.iInf fun a ↦ A.himp (j₁ a) (j₂ a)) ∈ A.sep ∧
        (A.iInf fun a ↦ A.himp (j₂ a) (j₁ a)) ∈ A.sep := by rfl

/-- Reflexivity of `ArrowAlgebra.EquivalentNuclei`. -/
theorem ArrowAlgebra.EquivalentNuclei.refl (A : ArrowAlgebra.{u})
    (j : A.carrier → A.carrier) : A.EquivalentNuclei j j := by
  have h : (A.iInf fun a ↦ A.himp (j a) (j a)) ∈ A.sep :=
    A.mem_sep_of_le A.iComb_mem (A.le_iInf fun a ↦ A.toArrowStructure.iComb_le (j a))
  exact ⟨h, h⟩

/-- Symmetry of `ArrowAlgebra.EquivalentNuclei`. -/
theorem ArrowAlgebra.EquivalentNuclei.symm {A : ArrowAlgebra.{u}}
    {j₁ j₂ : A.carrier → A.carrier} (h : A.EquivalentNuclei j₁ j₂) :
    A.EquivalentNuclei j₂ j₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `ArrowAlgebra.EquivalentNuclei`. -/
theorem ArrowAlgebra.EquivalentNuclei.trans {A : ArrowAlgebra.{u}}
    {j₁ j₂ j₃ : A.carrier → A.carrier}
    (h₁₂ : A.EquivalentNuclei j₁ j₂) (h₂₃ : A.EquivalentNuclei j₂ j₃) :
    A.EquivalentNuclei j₁ j₃ :=
  ⟨A.bComb_mp j₁ j₂ j₃ h₂₃.1 h₁₂.1, A.bComb_mp j₃ j₂ j₁ h₁₂.2 h₂₃.2⟩

/-- Postcomposing equivalent operations with a nucleus preserves equivalence. -/
theorem ArrowAlgebra.EquivalentNuclei.comp_left {A : ArrowAlgebra.{u}}
    {k j₁ j₂ : A.carrier → A.carrier} (hk : A.IsNucleus k) (h : A.EquivalentNuclei j₁ j₂) :
    A.EquivalentNuclei (k ∘ j₁) (k ∘ j₂) :=
  ⟨sep_closed_under_limited_mp A (fun a ↦ A.himp (j₁ a) (j₂ a))
      (fun a ↦ k (j₁ a)) (fun a ↦ k (j₂ a))
      (A.mem_sep_of_le hk.map_himp_himp_sep
        (A.le_iInf fun a ↦ A.le_trans (A.iInf_le _ (j₁ a)) (A.iInf_le _ (j₂ a)))) h.1,
   sep_closed_under_limited_mp A (fun a ↦ A.himp (j₂ a) (j₁ a))
      (fun a ↦ k (j₂ a)) (fun a ↦ k (j₁ a))
      (A.mem_sep_of_le hk.map_himp_himp_sep
        (A.le_iInf fun a ↦ A.le_trans (A.iInf_le _ (j₂ a)) (A.iInf_le _ (j₁ a)))) h.2⟩

/-- Any monotone operation `j₂` equivalent to a nucleus `j₁` is itself a nucleus. -/
theorem ArrowAlgebra.isNucleus_of_equivalentNuclei (A : ArrowAlgebra.{u})
    {j₁ j₂ : A.carrier → A.carrier} (hj₁ : A.IsNucleus j₁)
    (hmono : ∀ ⦃a b : A.carrier⦄, A.le a b → A.le (j₂ a) (j₂ b))
    (heq : A.EquivalentNuclei j₁ j₂) :
    A.IsNucleus j₂ where
  mono := hmono
  id_le_sep := A.bComb_mp (fun a ↦ a) j₁ j₂ heq.1 hj₁.id_le_sep
  map_himp_sep := by
    let P := A.carrier × A.carrier
    let H := A.piUniformPreHeyting P
    let X : H.carrier := fun p ↦ p.1
    let J₁X : H.carrier := fun p ↦ j₁ p.1
    let J₂X : H.carrier := fun p ↦ j₂ p.1
    let J₁Y : H.carrier := fun p ↦ j₁ p.2
    let J₂Y : H.carrier := fun p ↦ j₂ p.2
    have h21Y : H.le J₂Y J₁Y :=
      (A.piUniformPreHeyting_le_iff P).mpr
        (A.mem_sep_of_le heq.2 (A.le_iInf fun p ↦ A.iInf_le _ p.2))
    have h12Y : H.le J₁Y J₂Y :=
      (A.piUniformPreHeyting_le_iff P).mpr
        (A.mem_sep_of_le heq.1 (A.le_iInf fun p ↦ A.iInf_le _ p.2))
    have h21X : H.le J₂X J₁X :=
      (A.piUniformPreHeyting_le_iff P).mpr
        (A.mem_sep_of_le heq.2 (A.le_iInf fun p ↦ A.iInf_le _ p.1))
    have h1 : H.le (H.himp X J₂Y) (H.himp X J₁Y) :=
      (H.le_himp_iff _ _ _).mpr (H.le_trans (H.himp_inf_le X J₂Y) h21Y)
    have h2 : H.le (H.himp X J₁Y) (H.himp J₁X J₁Y) :=
      (A.piUniformPreHeyting_le_iff P).mpr (A.mem_sep_of_le hj₁.map_himp_sep
        (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ p.2)))
    have h3 : H.le (H.himp J₁X J₁Y) (H.himp J₂X J₂Y) :=
      (H.le_himp_iff _ _ _).mpr
        (H.le_trans (H.le_inf (H.inf_le_left _ _) (H.le_trans (H.inf_le_right _ _) h21X))
          (H.le_trans (H.himp_inf_le J₁X J₁Y) h12Y))
    exact A.mem_sep_of_le ((A.piUniformPreHeyting_le_iff P).mp (H.le_trans h1 (H.le_trans h2 h3)))
      (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- Equivalent nuclei cut out the exact same subtripos membership predicate `j ∘ α ≤ α`. -/
theorem ArrowAlgebra.EquivalentNuclei.piUniformPreHeyting_comp_le_iff {A : ArrowAlgebra.{u}}
    {j₁ j₂ : A.carrier → A.carrier} (h : A.EquivalentNuclei j₁ j₂) {I : Type w}
    (α : I → A.carrier) :
    (A.piUniformPreHeyting I).le (j₁ ∘ α) α ↔ (A.piUniformPreHeyting I).le (j₂ ∘ α) α := by
  let H := A.piUniformPreHeyting I
  have h12 : H.le (j₁ ∘ α) (j₂ ∘ α) :=
    (A.piUniformPreHeyting_le_iff I).mpr
      (A.mem_sep_of_le h.1 (A.le_iInf fun i ↦ A.iInf_le _ (α i)))
  have h21 : H.le (j₂ ∘ α) (j₁ ∘ α) :=
    (A.piUniformPreHeyting_le_iff I).mpr
      (A.mem_sep_of_le h.2 (A.le_iInf fun i ↦ A.iInf_le _ (α i)))
  exact ⟨fun h₁ ↦ H.le_trans h21 h₁, fun h₂ ↦ H.le_trans h12 h₂⟩

/-- Equivalent nuclei induce equivalent subtripos indexed preorders `P^{j₁} ≃ P^{j₂}`. -/
def ArrowAlgebra.EquivalentNuclei.subtriposIndexedPreorderEquiv {A : ArrowAlgebra.{u}}
    {j₁ j₂ : A.carrier → A.carrier} (hj₁ : A.IsNucleus j₁) (hj₂ : A.IsNucleus j₂)
    (h : A.EquivalentNuclei j₁ j₂) :
    IndexedPreorderEquiv (A.subtriposIndexedPreorder j₁ hj₁)
      (A.subtriposIndexedPreorder j₂ hj₂) where
  toTrans :=
    { app := fun I ↦
        { toFun := fun α ↦ ⟨α.1, (h.piUniformPreHeyting_comp_le_iff α.1).mp α.2⟩
          monotone' := fun _ _ hle ↦
            (A.subtriposIndexedPreorder_le_iff j₂ hj₂ I).mpr
              ((A.subtriposIndexedPreorder_le_iff j₁ hj₁ I).mp hle) }
      naturality := fun _ _ ↦ (PreorderedSet.equiv_iff _).mpr
        ⟨(A.subtriposIndexedPreorder_le_iff j₂ hj₂ _).mpr ((A.piUniformPreHeyting _).le_refl _),
         (A.subtriposIndexedPreorder_le_iff j₂ hj₂ _).mpr ((A.piUniformPreHeyting _).le_refl _)⟩ }
  invTrans :=
    { app := fun I ↦
        { toFun := fun α ↦ ⟨α.1, (h.piUniformPreHeyting_comp_le_iff α.1).mpr α.2⟩
          monotone' := fun _ _ hle ↦
            (A.subtriposIndexedPreorder_le_iff j₁ hj₁ I).mpr
              ((A.subtriposIndexedPreorder_le_iff j₂ hj₂ I).mp hle) }
      naturality := fun _ _ ↦ (PreorderedSet.equiv_iff _).mpr
        ⟨(A.subtriposIndexedPreorder_le_iff j₁ hj₁ _).mpr ((A.piUniformPreHeyting _).le_refl _),
         (A.subtriposIndexedPreorder_le_iff j₁ hj₁ _).mpr ((A.piUniformPreHeyting _).le_refl _)⟩ }
  left_inv I α := (PreorderedSet.equiv_iff _).mpr
    ⟨(A.subtriposIndexedPreorder_le_iff j₁ hj₁ I).mpr ((A.piUniformPreHeyting I).le_refl α.1),
     (A.subtriposIndexedPreorder_le_iff j₁ hj₁ I).mpr ((A.piUniformPreHeyting I).le_refl α.1)⟩
  right_inv I α := (PreorderedSet.equiv_iff _).mpr
    ⟨(A.subtriposIndexedPreorder_le_iff j₂ hj₂ I).mpr ((A.piUniformPreHeyting I).le_refl α.1),
     (A.subtriposIndexedPreorder_le_iff j₂ hj₂ I).mpr ((A.piUniformPreHeyting I).le_refl α.1)⟩

@[simp, grind =] theorem ArrowAlgebra.EquivalentNuclei.subtriposIndexedPreorderEquiv_toTrans_app_coe
    {A : ArrowAlgebra.{u}} {j₁ j₂ : A.carrier → A.carrier}
    (hj₁ : A.IsNucleus j₁) (hj₂ : A.IsNucleus j₂) (h : A.EquivalentNuclei j₁ j₂)
    (I : Type u) (α : ((A.subtriposIndexedPreorder j₁ hj₁).obj I).carrier) :
    ((h.subtriposIndexedPreorderEquiv hj₁ hj₂).toTrans.app I α).1 = α.1 := by rfl

/-- Composition `j₂ ∘ j₁` of two nuclei is a nucleus whenever
`⨅ b, j₁(j₂(j₁ b)) → j₂(j₁ b) ∈ A.sep`. -/
theorem ArrowAlgebra.isNucleus_comp_of_mem_sep (A : ArrowAlgebra.{u})
    {j₁ j₂ : A.carrier → A.carrier} (hj₁ : A.IsNucleus j₁) (hj₂ : A.IsNucleus j₂)
    (hcomm : (A.iInf fun b ↦ A.himp (j₁ (j₂ (j₁ b))) (j₂ (j₁ b))) ∈ A.sep) :
    A.IsNucleus (j₂ ∘ j₁) where
  mono {_ _} hab := hj₂.mono (hj₁.mono hab)
  id_le_sep := A.bComb_mp (fun a ↦ a) j₁ (fun a ↦ j₂ (j₁ a))
    (A.mem_sep_of_le hj₂.id_le_sep (A.le_iInf fun a ↦ A.iInf_le _ (j₁ a))) hj₁.id_le_sep
  map_himp_sep := by
    let P := A.carrier × A.carrier
    let H := A.piUniformPreHeyting P
    let X : H.carrier := fun p ↦ p.1
    let JX : H.carrier := fun p ↦ j₁ p.1
    let JJX : H.carrier := fun p ↦ j₂ (j₁ p.1)
    let JJY : H.carrier := fun p ↦ j₂ (j₁ p.2)
    let JJJY : H.carrier := fun p ↦ j₁ (j₂ (j₁ p.2))
    have h1 : H.le (H.himp X JJY) (H.himp JX JJJY) :=
      (A.piUniformPreHeyting_le_iff P).mpr (A.mem_sep_of_le hj₁.map_himp_himp_sep
        (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ p.1) (A.iInf_le _ (j₂ (j₁ p.2)))))
    have hcommH : H.le JJJY JJY :=
      (A.piUniformPreHeyting_le_iff P).mpr
        (A.mem_sep_of_le hcomm (A.le_iInf fun p ↦ A.iInf_le _ p.2))
    have h2 : H.le (H.himp JX JJJY) (H.himp JX JJY) :=
      (H.le_himp_iff _ _ _).mpr (H.le_trans (H.himp_inf_le JX JJJY) hcommH)
    have h3 : H.le (H.himp JX JJY) (H.himp JJX JJY) :=
      (A.piUniformPreHeyting_le_iff P).mpr (A.mem_sep_of_le hj₂.map_himp_sep
        (A.le_iInf fun p ↦ A.le_trans (A.iInf_le _ (j₁ p.1)) (A.iInf_le _ (j₁ p.2))))
    exact A.mem_sep_of_le ((A.piUniformPreHeyting_le_iff P).mp (H.le_trans h1 (H.le_trans h2 h3)))
      (A.le_iInf fun a ↦ A.le_iInf fun b ↦ A.iInf_le _ (a, b))

/-- If two nuclei `j₁` and `j₂` commute modulo `A.sep`, then `j₁ ∘ j₂` is a nucleus
(`{domnucl}`(i)). -/
theorem ArrowAlgebra.isNucleus_comp_of_commute (A : ArrowAlgebra.{u})
    {j₁ j₂ : A.carrier → A.carrier} (hj₁ : A.IsNucleus j₁) (hj₂ : A.IsNucleus j₂)
    (hcomm : (A.iInf fun a ↦ A.himp (j₁ (j₂ a)) (j₂ (j₁ a))) ∈ A.sep ∧
      (A.iInf fun a ↦ A.himp (j₂ (j₁ a)) (j₁ (j₂ a))) ∈ A.sep) :
    A.IsNucleus (j₁ ∘ j₂) := by
  refine A.isNucleus_comp_of_mem_sep hj₂ hj₁ ?_
  have h1 : (A.iInf fun b ↦ A.himp (j₂ (j₁ (j₂ b))) (j₁ (j₂ (j₂ b)))) ∈ A.sep :=
    A.mem_sep_of_le hcomm.2 (A.le_iInf fun b ↦ A.iInf_le _ (j₂ b))
  have h2 : (A.iInf fun b ↦ A.himp (j₁ (j₂ (j₂ b))) (j₁ (j₂ b))) ∈ A.sep :=
    sep_closed_under_limited_mp A (fun b ↦ A.himp (j₂ (j₂ b)) (j₂ b))
      (fun b ↦ j₁ (j₂ (j₂ b))) (fun b ↦ j₁ (j₂ b))
      (A.mem_sep_of_le hj₁.map_himp_himp_sep
        (A.le_iInf fun b ↦ A.le_trans (A.iInf_le _ (j₂ (j₂ b))) (A.iInf_le _ (j₂ b))))
      hj₂.idem_sep
  exact A.bComb_mp (fun b ↦ j₂ (j₁ (j₂ b))) (fun b ↦ j₁ (j₂ (j₂ b)))
    (fun b ↦ j₁ (j₂ b)) h2 h1

/-- If two nuclei `j₁` and `j₂` commute modulo `A.sep`, then `j₁ ∘ j₂` and `j₂ ∘ j₁` are
equivalent nuclei on `A` (`{domnucl}`(i)). -/
theorem ArrowAlgebra.equivalentNuclei_comp_of_commute (A : ArrowAlgebra.{u})
    {j₁ j₂ : A.carrier → A.carrier} (hj₁ : A.IsNucleus j₁) (hj₂ : A.IsNucleus j₂)
    (hcomm : (A.iInf fun a ↦ A.himp (j₁ (j₂ a)) (j₂ (j₁ a))) ∈ A.sep ∧
      (A.iInf fun a ↦ A.himp (j₂ (j₁ a)) (j₁ (j₂ a))) ∈ A.sep) :
    A.IsNucleus (j₁ ∘ j₂) ∧ A.IsNucleus (j₂ ∘ j₁) ∧ A.EquivalentNuclei (j₁ ∘ j₂) (j₂ ∘ j₁) :=
  ⟨A.isNucleus_comp_of_commute hj₁ hj₂ hcomm,
   A.isNucleus_comp_of_commute hj₂ hj₁ ⟨hcomm.2, hcomm.1⟩,
   hcomm⟩

private noncomputable def perMapSuccSet (R : KleenePER) :
    Set (DiscretePoset ℕ × DiscretePoset ℕ) :=
  { p | ∃ n m : ℕ, p.1 = DiscretePoset.of (n + 1) ∧ p.2 = DiscretePoset.of (m + 1) ∧
    (DiscretePoset.of n, DiscretePoset.of m) ∈ kleenePERSet R }

private lemma perMapSuccSet_symm (R : KleenePER) {a b : DiscretePoset ℕ}
    (h : (a, b) ∈ perMapSuccSet R) : (b, a) ∈ perMapSuccSet R := by
  obtain ⟨n, m, ha, hb, hR⟩ := h; exact ⟨m, n, hb, ha, kleenePER_symm R hR⟩

private lemma perMapSuccSet_trans (R : KleenePER) {a b c : DiscretePoset ℕ}
    (h₁ : (a, b) ∈ perMapSuccSet R) (h₂ : (b, c) ∈ perMapSuccSet R) :
    (a, c) ∈ perMapSuccSet R := by
  obtain ⟨n, m, ha, hb₁, hR₁⟩ := h₁; obtain ⟨m', k, hb₂, hc, hR₂⟩ := h₂
  have hm : m = m' := Nat.succ.inj (congrArg DiscretePoset.val (hb₁.symm.trans hb₂))
  subst hm; exact ⟨n, k, ha, hc, kleenePER_trans R hR₁ hR₂⟩

/-- Pushforward of a `KleenePER` along the successor map `n ↦ n + 1`:
`σ_* R = { (n + 1, m + 1) | (n, m) ∈ R }` (`{domnucl}`(ii)). -/
noncomputable def perMapSucc (R : KleenePER) : KleenePER :=
  mkKleenePER (perMapSuccSet R) (perMapSuccSet_symm R) (perMapSuccSet_trans R)

@[simp, grind =] theorem mem_perMapSucc_iff {R : KleenePER} {x y : DiscretePoset ℕ} :
    (x, y) ∈ kleenePERSet (perMapSucc R) ↔
      ∃ n m : ℕ, x = DiscretePoset.of (n + 1) ∧ y = DiscretePoset.of (m + 1) ∧
        (DiscretePoset.of n, DiscretePoset.of m) ∈ kleenePERSet R :=
  @mem_kleenePERSet_mkKleenePER (perMapSuccSet R) (perMapSuccSet_symm R)
    (perMapSuccSet_trans R) (x, y)

theorem perMapSucc_mono {R S : KleenePER} (h : kleenePERLe R S) :
    kleenePERLe (perMapSucc R) (perMapSucc S) := by
  rintro ⟨_, _⟩ hxy
  obtain ⟨n, m, rfl, rfl, hR⟩ := mem_perMapSucc_iff.mp hxy
  exact mem_perMapSucc_iff.mpr ⟨n, m, rfl, rfl, h hR⟩

private noncomputable def kleeneShiftZeroSet (S : KleenePER) :
    Set (DiscretePoset ℕ × DiscretePoset ℕ) :=
  { p | (p.1 = DiscretePoset.of 0 ∧ p.2 = DiscretePoset.of 0) ∨
    ∃ n m : ℕ, p.1 = DiscretePoset.of (n + 1) ∧ p.2 = DiscretePoset.of (m + 1) ∧
      (DiscretePoset.of n, DiscretePoset.of m) ∈ kleenePERSet S }

private lemma kleeneShiftZeroSet_symm (S : KleenePER) {a b : DiscretePoset ℕ}
    (h : (a, b) ∈ kleeneShiftZeroSet S) : (b, a) ∈ kleeneShiftZeroSet S := by
  rcases h with ⟨rfl, rfl⟩ | ⟨n, m, ha, hb, hS⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨m, n, hb, ha, kleenePER_symm S hS⟩

private lemma kleeneShiftZeroSet_trans (S : KleenePER) {a b c : DiscretePoset ℕ}
    (h₁ : (a, b) ∈ kleeneShiftZeroSet S) (h₂ : (b, c) ∈ kleeneShiftZeroSet S) :
    (a, c) ∈ kleeneShiftZeroSet S := by
  rcases h₁ with ⟨ha, hb⟩ | ⟨n, m, ha, hb₁, hS₁⟩ <;>
    rcases h₂ with ⟨hb', hc⟩ | ⟨m', k, hb₂, hc, hS₂⟩
  · exact Or.inl ⟨ha, hc⟩
  · exact False.elim (Nat.succ_ne_zero m' (congrArg DiscretePoset.val (hb.symm.trans hb₂)).symm)
  · exact False.elim (Nat.succ_ne_zero m (congrArg DiscretePoset.val (hb₁.symm.trans hb')))
  · have hm : m = m' := Nat.succ.inj (congrArg DiscretePoset.val (hb₁.symm.trans hb₂))
    subst hm; exact Or.inr ⟨n, k, ha, hc, kleenePER_trans S hS₁ hS₂⟩

/-- Pushforward of a `KleenePER` along successor with `(0, 0)` adjoined:
`σ_* S ∪ { (0, 0) }` (`{domnucl}`(ii)). -/
noncomputable def kleeneShiftZeroPER (S : KleenePER) : KleenePER :=
  mkKleenePER (kleeneShiftZeroSet S) (kleeneShiftZeroSet_symm S) (kleeneShiftZeroSet_trans S)

@[simp, grind =] theorem mem_kleeneShiftZeroPER_iff {S : KleenePER} {x y : DiscretePoset ℕ} :
    (x, y) ∈ kleenePERSet (kleeneShiftZeroPER S) ↔
      (x = DiscretePoset.of 0 ∧ y = DiscretePoset.of 0) ∨
        ∃ n m : ℕ, x = DiscretePoset.of (n + 1) ∧ y = DiscretePoset.of (m + 1) ∧
          (DiscretePoset.of n, DiscretePoset.of m) ∈ kleenePERSet S :=
  @mem_kleenePERSet_mkKleenePER (kleeneShiftZeroSet S) (kleeneShiftZeroSet_symm S)
    (kleeneShiftZeroSet_trans S) (x, y)

theorem kleeneShiftZeroPER_mono {R S : KleenePER} (h : kleenePERLe R S) :
    kleenePERLe (kleeneShiftZeroPER R) (kleeneShiftZeroPER S) := by
  rintro ⟨_, _⟩ hxy
  rcases mem_kleeneShiftZeroPER_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨n, m, rfl, rfl, hR⟩
  · exact mem_kleeneShiftZeroPER_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  · exact mem_kleeneShiftZeroPER_iff.mpr (Or.inr ⟨n, m, rfl, rfl, h hR⟩)

/-- The successor-shift operation `j(R, S) = (σ_* R, σ_* S ∪ { (0, 0) })` on `PER(ℕ)^→`
(`{domnucl}`(ii)). -/
noncomputable def kleeneShiftModNucleus :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier →
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier :=
  fun x ↦
    ⟨perMapSucc x.fst, kleeneShiftZeroPER x.snd, by
      refine kleenePER_le_iff.mpr (kleenePERLe_iff.mpr fun ⟨_, _⟩ hab ↦ ?_)
      obtain ⟨n, m, rfl, rfl, hfst⟩ := mem_perMapSucc_iff.mp hab
      have hsnd : (DiscretePoset.of n, DiscretePoset.of m) ∈ kleenePERSet x.snd :=
        (kleenePERLe_iff.mp (kleenePER_le_iff.mp x.le_snd)) _ hfst
      exact mem_kleeneShiftZeroPER_iff.mpr (Or.inr ⟨n, m, rfl, rfl, hsnd⟩)⟩

@[simp, grind =] theorem kleeneShiftModNucleus_fst
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    (kleeneShiftModNucleus x).fst = perMapSucc x.fst := by rfl

@[simp, grind =] theorem kleeneShiftModNucleus_snd
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    (kleeneShiftModNucleus x).snd = kleeneShiftZeroPER x.snd := by rfl

theorem kleeneShiftModNucleus_mono
    {x y : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier}
    (hxy : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).le x y) :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).le
      (kleeneShiftModNucleus x) (kleeneShiftModNucleus y) := by
  obtain ⟨hfst, hsnd⟩ := (ArrowAlgebra.sierpinski_le_iff kleenePERArrowAlgebra
    kleenePERArrowAlgebra_isBinaryImplicative).mp hxy
  exact (ArrowAlgebra.sierpinski_le_iff kleenePERArrowAlgebra
    kleenePERArrowAlgebra_isBinaryImplicative).mpr
    ⟨kleenePER_le_iff.mpr (perMapSucc_mono (kleenePER_le_iff.mp hfst)),
     kleenePER_le_iff.mpr (kleeneShiftZeroPER_mono (kleenePER_le_iff.mp hsnd))⟩

private lemma kleeneApp_code_succ (x : DiscretePoset ℕ) :
    kleeneApp (DiscretePoset.of (Encodable.encode Nat.Partrec.Code.succ)) x =
      Part.some (DiscretePoset.of (x.val + 1)) := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode]
  have hev : Nat.Partrec.Code.eval Nat.Partrec.Code.succ x.val = Part.some (x.val + 1) := rfl
  rw [hev, Part.map_some]

private noncomputable def shiftElimCodeOfComp {f : ℕ → ℕ} (hf : Computable f) :
    Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)).choose

private lemma eval_shiftElimCodeOfComp {f : ℕ → ℕ} (hf : Computable f) (a : ℕ) :
    Nat.Partrec.Code.eval (shiftElimCodeOfComp hf) a = Part.some (f a) :=
  congrFun (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)).choose_spec a

private lemma computable_encode_curry_code (c : Nat.Partrec.Code) :
    Computable fun p : ℕ ↦ Encodable.encode (Nat.Partrec.Code.curry c p) :=
  (Primrec.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id)).to_comp

private def shiftElimPhi (p : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval
    (Denumerable.ofNat Nat.Partrec.Code
      (if p.unpair.2 = 0 then p.unpair.1.unpair.2 else p.unpair.1.unpair.1))
    (p.unpair.2 - 1)

private lemma partrec_shiftElimPhi : Nat.Partrec shiftElimPhi := by
  refine Partrec.nat_iff.mp ?_
  have he : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hf : Primrec fun p : ℕ ↦ p.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hn : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hcode : Computable fun p : ℕ ↦
      if p.unpair.2 = 0 then p.unpair.1.unpair.2 else p.unpair.1.unpair.1 :=
    (Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) hf he).to_comp
  have harg : Computable fun p : ℕ ↦ p.unpair.2 - 1 :=
    (Primrec.nat_sub.comp hn (Primrec.const 1)).to_comp
  exact Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp hcode) harg

private noncomputable def shiftElimPhiCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.mp partrec_shiftElimPhi).choose

private lemma shiftElimPhiCode_spec (p : ℕ) :
    Nat.Partrec.Code.eval shiftElimPhiCode p = shiftElimPhi p :=
  congrFun (Nat.Partrec.Code.exists_code.mp partrec_shiftElimPhi).choose_spec p

private noncomputable def shiftElimG2Code : Nat.Partrec.Code :=
  shiftElimCodeOfComp (computable_encode_curry_code shiftElimPhiCode)

private noncomputable def shiftElimCode : Nat.Partrec.Code :=
  shiftElimCodeOfComp (computable_encode_curry_code shiftElimG2Code)

private noncomputable abbrev kleeneSierp : ArrowAlgebra.{0} :=
  kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative

private noncomputable def kpFst (x : kleeneSierp.carrier) : KleenePER :=
  let x' : SierpinskiPair kleenePERArrowAlgebra.toArrowStructure := x; x'.fst

private noncomputable def kpSnd (x : kleeneSierp.carrier) : KleenePER :=
  let x' : SierpinskiPair kleenePERArrowAlgebra.toArrowStructure := x; x'.snd

private noncomputable def kpHimp (R S : KleenePER) : KleenePER :=
  kleenePERArrowAlgebra.himp R S

private noncomputable def kleeneBotTop : kleeneSierp.carrier :=
  botTopPair kleenePERArrowAlgebra.toArrowStructure

private noncomputable def kleeneBotTopSnd : KleenePER := kpSnd kleeneBotTop

private lemma kpFst_himp (a b : kleeneSierp.carrier) :
    kpFst (kleeneSierp.himp a b) = kpHimp (kpFst a) (kpFst b) ⊓ kpHimp (kpSnd a) (kpSnd b) :=
  (ArrowAlgebra.sierpinski_himp_fst kleenePERArrowAlgebra
    kleenePERArrowAlgebra_isBinaryImplicative a b).trans
    (@perArrowStructure_inf (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset
      (kpHimp (kpFst a) (kpFst b)) (kpHimp (kpSnd a) (kpSnd b)))

private lemma kpSnd_himp (a b : kleeneSierp.carrier) :
    kpSnd (kleeneSierp.himp a b) = kpHimp (kpSnd a) (kpSnd b) :=
  ArrowAlgebra.sierpinski_himp_snd kleenePERArrowAlgebra
    kleenePERArrowAlgebra_isBinaryImplicative a b

private lemma kpFst_shift (x : kleeneSierp.carrier) :
    kpFst (kleeneShiftModNucleus x) = perMapSucc (kpFst x) := kleeneShiftModNucleus_fst x

private lemma kpSnd_shift (x : kleeneSierp.carrier) :
    kpSnd (kleeneShiftModNucleus x) = kleeneShiftZeroPER (kpSnd x) := kleeneShiftModNucleus_snd x

private lemma kpFst_restrict (x : kleeneSierp.carrier) :
    kpFst (kleeneRestrictDomNucleus x) =
      @perRestrictDom (DiscretePoset ℕ)
        kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder (kpFst x) (kpSnd x) :=
  kleeneRestrictDomNucleus_fst x

private lemma kpSnd_restrict (x : kleeneSierp.carrier) :
    kpSnd (kleeneRestrictDomNucleus x) = kpSnd x := kleeneRestrictDomNucleus_snd x

private noncomputable abbrev shiftElimC1 (e : DiscretePoset ℕ) : DiscretePoset ℕ :=
  DiscretePoset.of (Encodable.encode (Nat.Partrec.Code.curry shiftElimG2Code e.val))

private noncomputable abbrev shiftElimC2 (e f : DiscretePoset ℕ) : DiscretePoset ℕ :=
  DiscretePoset.of
    (Encodable.encode (Nat.Partrec.Code.curry shiftElimPhiCode (Nat.pair e.val f.val)))

private lemma shiftElim_app₁ (e : DiscretePoset ℕ) :
    kleeneApp (DiscretePoset.of (Encodable.encode shiftElimCode)) e =
      Part.some (shiftElimC1 e) := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode, shiftElimCode, eval_shiftElimCodeOfComp, Part.map_some]

private lemma shiftElim_app₂ (e f : DiscretePoset ℕ) :
    kleeneApp (shiftElimC1 e) f = Part.some (shiftElimC2 e f) := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, shiftElimG2Code,
    eval_shiftElimCodeOfComp, Part.map_some]

private lemma shiftElim_app₃_zero (e f : DiscretePoset ℕ) :
    kleeneApp (shiftElimC2 e f) (DiscretePoset.of 0) = kleeneApp f (DiscretePoset.of 0) := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def, PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, shiftElimPhiCode_spec,
    shiftElimPhi, Nat.unpair_pair, ↓reduceIte, Nat.zero_sub]

private lemma shiftElim_app₃_succ (e f : DiscretePoset ℕ) (k : ℕ) :
    kleeneApp (shiftElimC2 e f) (DiscretePoset.of (k + 1)) = kleeneApp e (DiscretePoset.of k) := by
  rw [PartialCombinatoryAlgebra.kleeneApp_def, PartialCombinatoryAlgebra.kleeneApp_def]
  simp only [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, shiftElimPhiCode_spec,
    shiftElimPhi, Nat.unpair_pair]
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (Nat.succ_ne_zero k h), Nat.add_sub_cancel]

private lemma mem_kleene_perHimp_iff {R S : KleenePER} {e e' : DiscretePoset ℕ} :
    (e, e') ∈ kleenePERSet (kpHimp R S) ↔
      ∀ y y' : DiscretePoset ℕ, (y, y') ∈ kleenePERSet R →
        ∃ h₁ : (kleeneApp e y).Dom, ∃ h₂ : (kleeneApp e' y').Dom,
          ((kleeneApp e y).get h₁, (kleeneApp e' y').get h₂) ∈ kleenePERSet S := by
  let _ : PartialApplicativePoset (DiscretePoset ℕ) := kleeneFirstPCA.toPartialApplicativePoset
  let _ : PartialOrder (DiscretePoset ℕ) :=
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
  have hhimp : kpHimp R S =
      @perHimp (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset R S :=
    @perArrowStructure_himp (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset R S
  rw [hhimp]
  change (e, e') ∈ @perHimp (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset R S ↔ _
  rw [mem_perHimp_iff]
  constructor
  · intro h y y' hy; obtain ⟨h₁, h₂, hm⟩ := h y y' hy
    obtain ⟨h₁', hg₁⟩ := part_eq_dom_get (PartialCombinatoryAlgebra.kleeneFirstPCA_app e y).symm h₁
    obtain ⟨h₂', hg₂⟩ :=
      part_eq_dom_get (PartialCombinatoryAlgebra.kleeneFirstPCA_app e' y').symm h₂
    exact ⟨h₁', h₂', by rw [hg₁, hg₂]; exact hm⟩
  · intro h y y' hy; obtain ⟨h₁, h₂, hm⟩ := h y y' hy
    obtain ⟨h₁', hg₁⟩ := part_eq_dom_get (PartialCombinatoryAlgebra.kleeneFirstPCA_app e y) h₁
    obtain ⟨h₂', hg₂⟩ := part_eq_dom_get (PartialCombinatoryAlgebra.kleeneFirstPCA_app e' y') h₂
    exact ⟨h₁', h₂', by rw [hg₁, hg₂]; exact hm⟩

private lemma mem_kleene_sierpinski_himp_fst_iff {a b : kleeneSierp.carrier}
    {e e' : DiscretePoset ℕ} :
    (e, e') ∈ kleenePERSet (kpFst (kleeneSierp.himp a b)) ↔
      (e, e') ∈ kleenePERSet (kpHimp (kpFst a) (kpFst b)) ∧
        (e, e') ∈ kleenePERSet (kpHimp (kpSnd a) (kpSnd b)) := by
  let _ : PartialApplicativePoset (DiscretePoset ℕ) := kleeneFirstPCA.toPartialApplicativePoset
  let _ : PartialOrder (DiscretePoset ℕ) :=
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
  rw [kpFst_himp]; exact PER.mem_inf_iff

private lemma zero_mem_botTop_snd :
    (DiscretePoset.of 0, DiscretePoset.of 0) ∈ kleenePERSet kleeneBotTopSnd := by
  let _ : PartialApplicativePoset (DiscretePoset ℕ) := kleeneFirstPCA.toPartialApplicativePoset
  let _ : PartialOrder (DiscretePoset ℕ) :=
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
  change (DiscretePoset.of 0, DiscretePoset.of 0) ∈
    kleenePERSet (botTopPair kleenePERArrowAlgebra.toArrowStructure).snd
  rw [botTopPair_snd]
  have htop : kleenePERArrowAlgebra.toArrowStructure.top = (⊤ : KleenePER) :=
    @perArrowStructure_top (DiscretePoset ℕ) kleeneFirstPCA.toPartialApplicativePoset
  rw [htop]; exact PER.mem_top

private lemma shiftElim_c2_mem_snd {S V : KleenePER} {e e' f f' : DiscretePoset ℕ}
    (he : (e, e') ∈ kleenePERSet (kpHimp S V))
    (hf : (f, f') ∈ kleenePERSet (kpHimp kleeneBotTopSnd V)) :
    (shiftElimC2 e f, shiftElimC2 e' f') ∈
      kleenePERSet (kpHimp (kleeneShiftZeroPER S) V) := by
  rw [mem_kleene_perHimp_iff] at he hf ⊢
  intro y y' hy
  rcases mem_kleeneShiftZeroPER_iff.mp hy with ⟨rfl, rfl⟩ | ⟨n, m, rfl, rfl, hnm⟩
  · obtain ⟨h₁, h₂, hV⟩ := hf (DiscretePoset.of 0) (DiscretePoset.of 0) zero_mem_botTop_snd
    obtain ⟨h₁', hg₁⟩ := part_eq_dom_get (shiftElim_app₃_zero e f) h₁
    obtain ⟨h₂', hg₂⟩ := part_eq_dom_get (shiftElim_app₃_zero e' f') h₂
    exact ⟨h₁', h₂', by rw [hg₁, hg₂]; exact hV⟩
  · obtain ⟨h₁, h₂, hV⟩ := he (DiscretePoset.of n) (DiscretePoset.of m) hnm
    obtain ⟨h₁', hg₁⟩ := part_eq_dom_get (shiftElim_app₃_succ e f n) h₁
    obtain ⟨h₂', hg₂⟩ := part_eq_dom_get (shiftElim_app₃_succ e' f' m) h₂
    exact ⟨h₁', h₂', by rw [hg₁, hg₂]; exact hV⟩

private lemma shiftElim_c2_mem_fst {R U : KleenePER} {e e' f f' : DiscretePoset ℕ}
    (he : (e, e') ∈ kleenePERSet (kpHimp R U)) :
    (shiftElimC2 e f, shiftElimC2 e' f') ∈ kleenePERSet (kpHimp (perMapSucc R) U) := by
  rw [mem_kleene_perHimp_iff] at he ⊢
  intro y y' hy
  obtain ⟨n, m, rfl, rfl, hnm⟩ := mem_perMapSucc_iff.mp hy
  obtain ⟨h₁, h₂, hU⟩ := he (DiscretePoset.of n) (DiscretePoset.of m) hnm
  obtain ⟨h₁', hg₁⟩ := part_eq_dom_get (shiftElim_app₃_succ e f n) h₁
  obtain ⟨h₂', hg₂⟩ := part_eq_dom_get (shiftElim_app₃_succ e' f' m) h₂
  exact ⟨h₁', h₂', by rw [hg₁, hg₂]; exact hU⟩

private lemma shiftElim_c1_mem_snd {x c : kleeneSierp.carrier} {e e' : DiscretePoset ℕ}
    (he : (e, e') ∈ kleenePERSet (kpSnd (kleeneSierp.himp x c))) :
    (shiftElimC1 e, shiftElimC1 e') ∈ kleenePERSet (kpSnd (kleeneSierp.himp
      (kleeneSierp.himp kleeneBotTop c) (kleeneSierp.himp (kleeneShiftModNucleus x) c))) := by
  rw [kpSnd_himp, mem_kleene_perHimp_iff]
  intro f f' hf
  obtain ⟨h₁, hg₁⟩ := part_some_dom_get (shiftElim_app₂ e f)
  obtain ⟨h₂, hg₂⟩ := part_some_dom_get (shiftElim_app₂ e' f')
  refine ⟨h₁, h₂, ?_⟩
  rw [hg₁, hg₂, kpSnd_himp, kpSnd_shift]
  rw [kpSnd_himp] at he hf
  exact shiftElim_c2_mem_snd he hf

private lemma shiftElim_c1_mem_fst {x c : kleeneSierp.carrier} {e e' : DiscretePoset ℕ}
    (he : (e, e') ∈ kleenePERSet (kpFst (kleeneSierp.himp x c))) :
    (shiftElimC1 e, shiftElimC1 e') ∈ kleenePERSet (kpFst (kleeneSierp.himp
      (kleeneSierp.himp kleeneBotTop c) (kleeneSierp.himp (kleeneShiftModNucleus x) c))) := by
  obtain ⟨he_fst, he_snd⟩ := mem_kleene_sierpinski_himp_fst_iff.mp he
  refine mem_kleene_sierpinski_himp_fst_iff.mpr ⟨?_, ?_⟩
  · rw [mem_kleene_perHimp_iff]
    intro f f' hf
    obtain ⟨_, hf_snd⟩ := mem_kleene_sierpinski_himp_fst_iff.mp hf
    obtain ⟨h₁, hg₁⟩ := part_some_dom_get (shiftElim_app₂ e f)
    obtain ⟨h₂, hg₂⟩ := part_some_dom_get (shiftElim_app₂ e' f')
    refine ⟨h₁, h₂, ?_⟩
    rw [hg₁, hg₂]
    refine mem_kleene_sierpinski_himp_fst_iff.mpr ⟨?_, ?_⟩
    · rw [kpFst_shift]; exact shiftElim_c2_mem_fst he_fst
    · rw [kpSnd_shift]; exact shiftElim_c2_mem_snd he_snd hf_snd
  · rw [← kpSnd_himp]
    exact shiftElim_c1_mem_snd (by rw [kpSnd_himp]; exact he_snd)

private lemma iInf_himp_kleeneShiftMod_mem_sep :
    (kleeneSierp.iInf fun x ↦ kleeneSierp.himp x (kleeneShiftModNucleus x)) ∈ kleeneSierp.sep := by
  refine (kleeneSierp.piUniformPreHeyting_le_iff kleeneSierp.carrier).mp
    ((kleene_per_subtripos_le_iff (fun x ↦ x) kleeneShiftModNucleus).mpr
      ⟨Encodable.encode Nat.Partrec.Code.succ, fun z ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩)
  · obtain ⟨h₁, hg₁⟩ := part_some_dom_get (kleeneApp_code_succ x)
    obtain ⟨h₂, hg₂⟩ := part_some_dom_get (kleeneApp_code_succ x')
    refine ⟨h₁, h₂, ?_⟩
    change _ ∈ kleenePERSet (kpSnd (kleeneShiftModNucleus z))
    rw [hg₁, hg₂, kpSnd_shift, mem_kleeneShiftZeroPER_iff]
    exact Or.inr ⟨x.val, x'.val, rfl, rfl, by
      rw [DiscretePoset.of_val, DiscretePoset.of_val]; exact hx⟩
  · obtain ⟨h₁, hg₁⟩ := part_some_dom_get (kleeneApp_code_succ x)
    obtain ⟨h₂, hg₂⟩ := part_some_dom_get (kleeneApp_code_succ x')
    refine ⟨h₁, h₂, ?_⟩
    change _ ∈ kleenePERSet (kpFst (kleeneShiftModNucleus z))
    rw [hg₁, hg₂, kpFst_shift, mem_perMapSucc_iff]
    exact ⟨x.val, x'.val, rfl, rfl, by rw [DiscretePoset.of_val, DiscretePoset.of_val]; exact hx⟩

private lemma iInf_botTop_himp_kleeneShiftMod_mem_sep :
    (kleeneSierp.iInf fun x ↦ kleeneSierp.himp
      (botTopPair kleenePERArrowAlgebra.toArrowStructure) (kleeneShiftModNucleus x)) ∈
      kleeneSierp.sep := by
  refine (kleeneSierp.piUniformPreHeyting_le_iff kleeneSierp.carrier).mp
    ((kleene_per_botTop_le_iff kleeneShiftModNucleus).mpr ⟨DiscretePoset.of 0, fun z ↦ ?_⟩)
  change _ ∈ kleenePERSet (kpSnd (kleeneShiftModNucleus z))
  rw [kpSnd_shift, mem_kleeneShiftZeroPER_iff]
  exact Or.inl ⟨rfl, rfl⟩

private lemma iInf_kleeneShiftMod_elim_mem_sep :
    (kleeneSierp.iInf fun x ↦ kleeneSierp.iInf fun c ↦
      kleeneSierp.himp (kleeneSierp.himp x c)
        (kleeneSierp.himp (kleeneSierp.himp kleeneBotTop c)
          (kleeneSierp.himp (kleeneShiftModNucleus x) c))) ∈ kleeneSierp.sep := by
  have hpair : (kleeneSierp.iInf fun p : kleeneSierp.carrier × kleeneSierp.carrier ↦
      kleeneSierp.himp (kleeneSierp.himp p.1 p.2)
        (kleeneSierp.himp (kleeneSierp.himp kleeneBotTop p.2)
          (kleeneSierp.himp (kleeneShiftModNucleus p.1) p.2))) ∈ kleeneSierp.sep := by
    refine (kleeneSierp.piUniformPreHeyting_le_iff (kleeneSierp.carrier × kleeneSierp.carrier)).mp
      ((kleene_per_subtripos_le_iff
        (fun p : kleeneSierp.carrier × kleeneSierp.carrier ↦ kleeneSierp.himp p.1 p.2)
        (fun p : kleeneSierp.carrier × kleeneSierp.carrier ↦
          kleeneSierp.himp (kleeneSierp.himp kleeneBotTop p.2)
            (kleeneSierp.himp (kleeneShiftModNucleus p.1) p.2))).mpr
        ⟨Encodable.encode shiftElimCode, fun _ ↦ ⟨fun e e' he ↦ ?_, fun e e' he ↦ ?_⟩⟩)
    · obtain ⟨h₁, hg₁⟩ := part_some_dom_get (shiftElim_app₁ e)
      obtain ⟨h₂, hg₂⟩ := part_some_dom_get (shiftElim_app₁ e')
      exact ⟨h₁, h₂, by rw [hg₁, hg₂]; exact shiftElim_c1_mem_snd he⟩
    · obtain ⟨h₁, hg₁⟩ := part_some_dom_get (shiftElim_app₁ e)
      obtain ⟨h₂, hg₂⟩ := part_some_dom_get (shiftElim_app₁ e')
      exact ⟨h₁, h₂, by rw [hg₁, hg₂]; exact shiftElim_c1_mem_fst he⟩
  exact kleeneSierp.mem_sep_of_le hpair
    (kleeneSierp.le_iInf fun x ↦ kleeneSierp.le_iInf fun c ↦ kleeneSierp.iInf_le _ (x, c))

/-- `kleeneShiftModNucleus` is equivalent to the modification nucleus `x ↦ x + (⊥, ⊤)` on
`PER(ℕ)^→` (`{domnucl}`(ii)). -/
theorem equivalentNuclei_kleeneShiftMod_modification :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).EquivalentNuclei
      kleeneShiftModNucleus
      (kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative) := by
  let B := kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative
  let bt : B.carrier := botTopPair kleenePERArrowAlgebra.toArrowStructure
  let j_mod := kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative
  let j_shift := kleeneShiftModNucleus
  refine ⟨?_, ?_⟩
  · have hinst : (B.iInf fun x ↦
        B.himp (B.himp x (B.join x bt))
          (B.himp (B.himp bt (B.join x bt)) (B.himp (j_shift x) (B.join x bt)))) ∈ B.sep :=
      B.mem_sep_of_le iInf_kleeneShiftMod_elim_mem_sep
        (B.le_iInf fun x ↦ B.le_trans (B.iInf_le _ x) (B.iInf_le _ (B.join x bt)))
    have hinl : (B.iInf fun x ↦ B.himp x (B.join x bt)) ∈ B.sep :=
      B.mem_sep_of_le B.iInf_join_inl_mem
        (B.le_iInf fun x ↦ B.le_trans (B.iInf_le _ x) (B.iInf_le _ bt))
    have hinr : (B.iInf fun x ↦ B.himp bt (B.join x bt)) ∈ B.sep :=
      B.mem_sep_of_le B.iInf_join_inr_mem
        (B.le_iInf fun x ↦ B.le_trans (B.iInf_le _ x) (B.iInf_le _ bt))
    have hstep := sep_closed_under_limited_mp B
      (fun x ↦ B.himp x (B.join x bt))
      (fun x ↦ B.himp bt (B.join x bt))
      (fun x ↦ B.himp (j_shift x) (B.join x bt)) hinst hinl
    have hres := sep_closed_under_limited_mp B
      (fun x ↦ B.himp bt (B.join x bt)) j_shift (fun x ↦ B.join x bt) hstep hinr
    have heq : (fun x ↦ B.himp (j_shift x) (B.join x bt)) =
        (fun x ↦ B.himp (j_shift x) (j_mod x)) :=
      funext fun x ↦ by dsimp only [j_mod]; rw [ArrowAlgebra.modificationNucleus_apply]
    rwa [heq] at hres
  · have helim : (B.iInf fun x ↦
        B.himp (B.himp x (j_shift x))
          (B.himp (B.himp bt (j_shift x)) (B.himp (B.join x bt) (j_shift x)))) ∈ B.sep :=
      B.mem_sep_of_le B.iInf_join_elim_mem
        (B.le_iInf fun x ↦ B.le_trans (B.iInf_le _ x)
          (B.le_trans (B.iInf_le _ bt) (B.iInf_le _ (j_shift x))))
    have hstep := sep_closed_under_limited_mp B
      (fun x ↦ B.himp x (j_shift x))
      (fun x ↦ B.himp bt (j_shift x))
      (fun x ↦ B.himp (B.join x bt) (j_shift x)) helim iInf_himp_kleeneShiftMod_mem_sep
    have hres := sep_closed_under_limited_mp B
      (fun x ↦ B.himp bt (j_shift x)) (fun x ↦ B.join x bt) j_shift hstep
      iInf_botTop_himp_kleeneShiftMod_mem_sep
    have heq : (fun x ↦ B.himp (B.join x bt) (j_shift x)) =
        (fun x ↦ B.himp (j_mod x) (j_shift x)) :=
      funext fun x ↦ by dsimp only [j_mod]; rw [ArrowAlgebra.modificationNucleus_apply]
    rwa [heq] at hres

/-- `kleeneShiftModNucleus` is a nucleus on `PER(ℕ)^→` (`{domnucl}`(ii)). -/
theorem isNucleus_kleeneShiftMod :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
      kleeneShiftModNucleus :=
  (kleenePERArrowAlgebra.sierpinski
    kleenePERArrowAlgebra_isBinaryImplicative).isNucleus_of_equivalentNuclei
    (kleenePERArrowAlgebra.isNucleus_modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative)
    (fun _ _ h ↦ kleeneShiftModNucleus_mono h)
    equivalentNuclei_kleeneShiftMod_modification.symm

/-- The successor-shift nucleus `j` and domain-restriction nucleus `k` commute strictly on the
nose: `j (k x) = k (j x)` for all `x ∈ PER(ℕ)^→` (`{domnucl}`(iv)). -/
theorem kleeneShiftMod_comp_restrictDom_eq
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    kleeneShiftModNucleus (kleeneRestrictDomNucleus x) =
      kleeneRestrictDomNucleus (kleeneShiftModNucleus x) := by
  let _ : PartialApplicativePoset (DiscretePoset ℕ) := kleeneFirstPCA.toPartialApplicativePoset
  let _ : PartialOrder (DiscretePoset ℕ) :=
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
  apply SierpinskiPair.ext
  · refine PER.ext (LowerSet.ext (Set.ext fun ⟨a, b⟩ ↦ ?_))
    change (a, b) ∈ kleenePERSet (kpFst (kleeneShiftModNucleus (kleeneRestrictDomNucleus x))) ↔
      (a, b) ∈ kleenePERSet (kpFst (kleeneRestrictDomNucleus (kleeneShiftModNucleus x)))
    rw [kpFst_shift, kpFst_restrict, kpFst_restrict, kpFst_shift, kpSnd_shift]
    change (a, b) ∈ kleenePERSet (perMapSucc (perRestrictDom (kpFst x) (kpSnd x))) ↔
      (a, b) ∈ perRestrictDom (perMapSucc (kpFst x)) (kleeneShiftZeroPER (kpSnd x))
    rw [mem_perMapSucc_iff, mem_perRestrictDom_iff]
    change (∃ n m : ℕ, a = DiscretePoset.of (n + 1) ∧ b = DiscretePoset.of (m + 1) ∧
        (DiscretePoset.of n, DiscretePoset.of m) ∈ perRestrictDom (kpFst x) (kpSnd x)) ↔
      (a, b) ∈ kleenePERSet (kleeneShiftZeroPER (kpSnd x)) ∧
        (a, a) ∈ kleenePERSet (perMapSucc (kpFst x)) ∧
        (b, b) ∈ kleenePERSet (perMapSucc (kpFst x))
    simp only [mem_perRestrictDom_iff, mem_kleeneShiftZeroPER_iff, mem_perMapSucc_iff]
    constructor
    · rintro ⟨n, m, rfl, rfl, hnm_s, hnn_f, hmm_f⟩
      exact ⟨Or.inr ⟨n, m, rfl, rfl, hnm_s⟩,
        ⟨n, n, rfl, rfl, hnn_f⟩, ⟨m, m, rfl, rfl, hmm_f⟩⟩
    · rintro ⟨(⟨rfl, rfl⟩ | ⟨n, m, rfl, rfl, hnm_s⟩),
        ⟨n₁, n₂, ha₁, ha₂, hn_f⟩, ⟨m₁, m₂, hb₁, hb₂, hm_f⟩⟩
      · exact False.elim (Nat.succ_ne_zero n₁ (congrArg DiscretePoset.val ha₁.symm))
      · have hnn₁ : n = n₁ := Nat.succ.inj (congrArg DiscretePoset.val ha₁)
        have hnn₂ : n = n₂ := Nat.succ.inj (congrArg DiscretePoset.val ha₂)
        have hmm₁ : m = m₁ := Nat.succ.inj (congrArg DiscretePoset.val hb₁)
        have hmm₂ : m = m₂ := Nat.succ.inj (congrArg DiscretePoset.val hb₂)
        subst hnn₁; subst hnn₂; subst hmm₁; subst hmm₂
        exact ⟨n, m, rfl, rfl, hnm_s, hn_f, hm_f⟩
  · change kpSnd (kleeneShiftModNucleus (kleeneRestrictDomNucleus x)) =
      kpSnd (kleeneRestrictDomNucleus (kleeneShiftModNucleus x))
    rw [kpSnd_shift, kpSnd_restrict, kpSnd_restrict, kpSnd_shift]

/-- `j ∘ k` and `k ∘ j` are equivalent nuclei on `PER(ℕ)^→` (`{domnucl}`(iv)). -/
theorem equivalentNuclei_shiftMod_restrictDom :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
        (kleeneShiftModNucleus ∘ kleeneRestrictDomNucleus) ∧
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
        (kleeneRestrictDomNucleus ∘ kleeneShiftModNucleus) ∧
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).EquivalentNuclei
        (kleeneShiftModNucleus ∘ kleeneRestrictDomNucleus)
        (kleeneRestrictDomNucleus ∘ kleeneShiftModNucleus) := by
  let B := kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative
  have hcomm : (B.iInf fun a ↦
        B.himp (kleeneShiftModNucleus (kleeneRestrictDomNucleus a))
          (kleeneRestrictDomNucleus (kleeneShiftModNucleus a))) ∈ B.sep ∧
      (B.iInf fun a ↦
        B.himp (kleeneRestrictDomNucleus (kleeneShiftModNucleus a))
          (kleeneShiftModNucleus (kleeneRestrictDomNucleus a))) ∈ B.sep := by
    have hid : (B.iInf fun a ↦
        B.himp (kleeneRestrictDomNucleus (kleeneShiftModNucleus a))
          (kleeneRestrictDomNucleus (kleeneShiftModNucleus a))) ∈ B.sep :=
      B.mem_sep_of_le B.iComb_mem
        (B.le_iInf fun a ↦
          B.toArrowStructure.iComb_le (kleeneRestrictDomNucleus (kleeneShiftModNucleus a)))
    refine ⟨?_, ?_⟩
    · simp_rw [kleeneShiftMod_comp_restrictDom_eq]; exact hid
    · simp_rw [kleeneShiftMod_comp_restrictDom_eq]; exact hid
  exact B.equivalentNuclei_comp_of_commute isNucleus_kleeneShiftMod
    isNucleus_kleeneRestrictDom hcomm

/-- `j ∘ k` is a nucleus on `PER(ℕ)^→` (`{domnucl}`(iv)). -/
theorem isNucleus_kleeneShiftMod_comp_restrictDom :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
      (kleeneShiftModNucleus ∘ kleeneRestrictDomNucleus) :=
  equivalentNuclei_shiftMod_restrictDom.1

/-- `k ∘ j` is a nucleus on `PER(ℕ)^→` (`{domnucl}`(iv)). -/
theorem isNucleus_restrictDom_comp_kleeneShiftMod :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
      (kleeneRestrictDomNucleus ∘ kleeneShiftModNucleus) :=
  equivalentNuclei_shiftMod_restrictDom.2.1

end DomNuclV5

/-! ### Arrow Algebra `B^{jk}` and Tripos Equivalence `V ≃ B^{jk}` (`{arrowalgfordevries}`) -/

section CompositeNucleusAndEquiv

/-- Composite nucleus `j ∘ k` on `PER(ℕ)^→` defining `B^{jk}` (`{arrowalgfordevries}`). -/
noncomputable def deVriesShiftNucleus :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier →
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier :=
  kleeneShiftModNucleus ∘ kleeneRestrictDomNucleus

@[simp, grind =] theorem deVriesShiftNucleus_apply
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    deVriesShiftNucleus x = kleeneShiftModNucleus (kleeneRestrictDomNucleus x) := by rfl

/-- `deVriesShiftNucleus` (`j ∘ k`) is a nucleus on `PER(ℕ)^→` (`{arrowalgfordevries}`). -/
theorem isNucleus_deVriesShiftNucleus :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
      deVriesShiftNucleus :=
  isNucleus_kleeneShiftMod_comp_restrictDom

/-- The arrow algebra `B^{jk}` obtained from `B = PER(ℕ)^→` via `j ∘ k`
(`{arrowalgfordevries}`). -/
@[expose] noncomputable def deVriesShiftArrowAlgebra : ArrowAlgebra.{0} :=
  (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).subalgebra
    deVriesShiftNucleus isNucleus_deVriesShiftNucleus

/-- Equivalent presentation via `k ∘ j_mod` on `PER(ℕ)^→` (`{arrowalgfordevries}`). -/
noncomputable def deVriesNucleus :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier →
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier :=
  kleeneRestrictDomNucleus ∘
    kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative

@[simp, grind =] theorem deVriesNucleus_apply
    (x : (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    deVriesNucleus x =
      kleeneRestrictDomNucleus
        (kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative x) :=
  by rfl

/-- `deVriesShiftNucleus` (`j ∘ k`) and `deVriesNucleus` (`k ∘ j_mod`) are equivalent on
`PER(ℕ)^→`. -/
theorem equivalentNuclei_deVriesShift_deVries :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).EquivalentNuclei
      deVriesShiftNucleus deVriesNucleus :=
  equivalentNuclei_shiftMod_restrictDom.2.2.trans
    (equivalentNuclei_kleeneShiftMod_modification.comp_left isNucleus_kleeneRestrictDom)

/-- `deVriesNucleus` (`k ∘ j_mod`) is a nucleus on `PER(ℕ)^→`. -/
theorem isNucleus_deVriesNucleus :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).IsNucleus
      deVriesNucleus :=
  (kleenePERArrowAlgebra.sierpinski
    kleenePERArrowAlgebra_isBinaryImplicative).isNucleus_of_equivalentNuclei
    isNucleus_kleeneShiftMod_comp_restrictDom
    (fun _ _ h ↦ isNucleus_kleeneRestrictDom.mono
      ((kleenePERArrowAlgebra.isNucleus_modificationNucleus
        kleenePERArrowAlgebra_isBinaryImplicative).mono h))
    equivalentNuclei_deVriesShift_deVries

/-- Equivalent subalgebra `(PER(ℕ)^→)_{k ∘ j_mod}` (`{arrowalgfordevries}`). -/
@[expose] noncomputable def deVriesArrowAlgebra : ArrowAlgebra.{0} :=
  (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).subalgebra
    deVriesNucleus isNucleus_deVriesNucleus

/-- Exact subtripos membership for `k ∘ j_mod`:
`(k ∘ j_mod) ∘ α ≤ α ↔ j_mod ∘ α ≤ α ∧ k ∘ α ≤ α`. -/
theorem deVriesNucleus_subtripos_mem_iff {I : Type w}
    (α : I → (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    ((kleenePERArrowAlgebra.sierpinski
        kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
        (deVriesNucleus ∘ α) α ↔
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
          (kleenePERArrowAlgebra.modificationNucleus
            kleenePERArrowAlgebra_isBinaryImplicative ∘ α) α ∧
        ((kleenePERArrowAlgebra.sierpinski
            kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
          (kleeneRestrictDomNucleus ∘ α) α := by
  let S := kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative
  let H := S.piUniformPreHeyting I
  let j := kleenePERArrowAlgebra.modificationNucleus kleenePERArrowAlgebra_isBinaryImplicative
  let k := kleeneRestrictDomNucleus
  let hj := kleenePERArrowAlgebra.isNucleus_modificationNucleus
    kleenePERArrowAlgebra_isBinaryImplicative
  let hk := isNucleus_kleeneRestrictDom
  have h_id_j : ∀ β, H.le β (j ∘ β) := fun β ↦
    (S.piUniformPreHeyting_le_iff I).mpr
      (S.mem_sep_of_le hj.id_le_sep (S.le_iInf fun i ↦ S.iInf_le _ (β i)))
  have h_id_k : ∀ β, H.le β (k ∘ β) := fun β ↦
    (S.piUniformPreHeyting_le_iff I).mpr
      (S.mem_sep_of_le hk.id_le_sep (S.le_iInf fun i ↦ S.iInf_le _ (β i)))
  have h_mono_k : ∀ {β γ}, H.le β γ → H.le (k ∘ β) (k ∘ γ) := fun {β γ} hβγ ↦
    (S.piUniformPreHeyting_le_iff I).mpr (sep_closed_under_limited_mp S
      (fun i ↦ S.himp (β i) (γ i)) (fun i ↦ k (β i)) (fun i ↦ k (γ i))
      (S.mem_sep_of_le hk.map_himp_himp_sep
        (S.le_iInf fun i ↦ S.le_trans (S.iInf_le _ (β i)) (S.iInf_le _ (γ i))))
      ((S.piUniformPreHeyting_le_iff I).mp hβγ))
  constructor
  · intro h
    refine ⟨H.le_trans (h_id_k (j ∘ α)) h, H.le_trans (h_mono_k (h_id_j α)) h⟩
  · rintro ⟨hjα, hkα⟩
    exact H.le_trans (h_mono_k hjα) hkα

/-- Exact subtripos membership for `j ∘ k` (`{arrowalgfordevries}`):
`(j ∘ k) ∘ α ≤ α ↔ j_mod ∘ α ≤ α ∧ k ∘ α ≤ α`. -/
theorem deVriesShiftNucleus_subtripos_mem_iff {I : Type w}
    (α : I → (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier) :
    ((kleenePERArrowAlgebra.sierpinski
        kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
        (deVriesShiftNucleus ∘ α) α ↔
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
          (kleenePERArrowAlgebra.modificationNucleus
            kleenePERArrowAlgebra_isBinaryImplicative ∘ α) α ∧
        ((kleenePERArrowAlgebra.sierpinski
            kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
          (kleeneRestrictDomNucleus ∘ α) α :=
  (equivalentNuclei_deVriesShift_deVries.piUniformPreHeyting_comp_le_iff α).trans
    (deVriesNucleus_subtripos_mem_iff α)

/-- Convert `(A₁, ∼)` of a `DeVriesPred` into a `KleenePER`. -/
noncomputable def DeVriesPred.toSndPER (p : DeVriesPred) : KleenePER :=
  mkKleenePER { q | (q.1.val, q.2.val) ∈ p.rel }
    (fun h ↦ p.rel_symm h) (fun h₁ h₂ ↦ p.rel_trans h₁ h₂)

@[simp, grind =] theorem DeVriesPred.mem_toSndPER_iff (p : DeVriesPred)
    {x y : DiscretePoset ℕ} :
    (x, y) ∈ kleenePERSet p.toSndPER ↔ (x.val, y.val) ∈ p.rel :=
  @mem_kleenePERSet_mkKleenePER _ (fun h ↦ p.rel_symm h) (fun h₁ h₂ ↦ p.rel_trans h₁ h₂) (x, y)

/-- Convert `(A₀, ∼)` of a `DeVriesPred` into the restricted `KleenePER` `∼ ↾ A₀`. -/
noncomputable def DeVriesPred.toFstPER (p : DeVriesPred) : KleenePER :=
  mkKleenePER { q | (q.1.val, q.2.val) ∈ p.rel ∧ q.1.val ∈ p.fst ∧ q.2.val ∈ p.fst }
    (fun h ↦ ⟨p.rel_symm h.1, h.2.2, h.2.1⟩)
    (fun h₁ h₂ ↦ ⟨p.rel_trans h₁.1 h₂.1, h₁.2.1, h₂.2.2⟩)

@[simp, grind =] theorem DeVriesPred.mem_toFstPER_iff (p : DeVriesPred)
    {x y : DiscretePoset ℕ} :
    (x, y) ∈ kleenePERSet p.toFstPER ↔
      (x.val, y.val) ∈ p.rel ∧ x.val ∈ p.fst ∧ y.val ∈ p.fst :=
  @mem_kleenePERSet_mkKleenePER
    { q | (q.1.val, q.2.val) ∈ p.rel ∧ q.1.val ∈ p.fst ∧ q.2.val ∈ p.fst }
    (fun h ↦ ⟨p.rel_symm h.1, h.2.2, h.2.1⟩)
    (fun h₁ h₂ ↦ ⟨p.rel_trans h₁.1 h₂.1, h₁.2.1, h₂.2.2⟩) (x, y)

/-- Embed `DeVriesPred` into `PER(ℕ)^→` via `(A₀, A₁, ∼) ↦ (∼ ↾ A₀, ∼)`. -/
noncomputable def DeVriesPred.toSierpinskiPair (p : DeVriesPred) :
    (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative).carrier where
  fst := p.toFstPER
  snd := p.toSndPER
  le_snd := kleenePER_le_iff.mpr (kleenePERLe_iff.mpr fun _ h ↦
    p.mem_toSndPER_iff.mpr (p.mem_toFstPER_iff.mp h).1)

@[simp, grind =] theorem DeVriesPred.toSierpinskiPair_fst (p : DeVriesPred) :
    p.toSierpinskiPair.fst = p.toFstPER := by rfl

@[simp, grind =] theorem DeVriesPred.toSierpinskiPair_snd (p : DeVriesPred) :
    p.toSierpinskiPair.snd = p.toSndPER := by rfl

private lemma kleeneRestrictDom_toSierpinskiPair (p : DeVriesPred) :
    kleeneRestrictDomNucleus p.toSierpinskiPair = p.toSierpinskiPair := by
  let _ : PartialApplicativePoset (DiscretePoset ℕ) := kleeneFirstPCA.toPartialApplicativePoset
  let _ : PartialOrder (DiscretePoset ℕ) :=
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
  apply SierpinskiPair.ext
  · refine PER.ext (LowerSet.ext (Set.ext fun ⟨x, y⟩ ↦ ?_))
    rw [kleeneRestrictDomNucleus_fst, DeVriesPred.toSierpinskiPair_fst,
      DeVriesPred.toSierpinskiPair_snd]
    change (x, y) ∈ perRestrictDom p.toFstPER p.toSndPER ↔ (x, y) ∈ kleenePERSet p.toFstPER
    rw [mem_perRestrictDom_iff]
    change (x, y) ∈ kleenePERSet p.toSndPER ∧ (x, x) ∈ kleenePERSet p.toFstPER ∧
      (y, y) ∈ kleenePERSet p.toFstPER ↔ (x, y) ∈ kleenePERSet p.toFstPER
    simp only [DeVriesPred.mem_toSndPER_iff, DeVriesPred.mem_toFstPER_iff]
    exact ⟨fun ⟨hxy, ⟨_, hx, _⟩, ⟨_, _, hy⟩⟩ ↦ ⟨hxy, hx, hy⟩, fun ⟨hxy, hx, hy⟩ ↦
      ⟨hxy, ⟨p.rel_self_iff.mpr (p.subset_snd hx), hx, hx⟩,
        ⟨p.rel_self_iff.mpr (p.subset_snd hy), hy, hy⟩⟩⟩
  · exact kleeneRestrictDomNucleus_snd p.toSierpinskiPair

private theorem deVries_le_iff_toSierpinskiPair_le (I : Type) (α β : I → DeVriesPred) :
    (deVriesPreorderedSet I).le α β ↔
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le
        (fun i ↦ (α i).toSierpinskiPair) (fun i ↦ (β i).toSierpinskiPair) := by
  rw [deVriesPreorderedSet_le_iff, kleene_per_subtripos_le_iff]
  simp only [DeVriesPred.toSierpinskiPair_fst, DeVriesPred.toSierpinskiPair_snd,
    DeVriesPred.mem_toFstPER_iff, DeVriesPred.mem_toSndPER_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩
    · obtain ⟨hxs, hx's⟩ := (α i).mem_snd_of_rel hx
      obtain ⟨h₁, h₂, hrel⟩ := (hr i).2.1 x.val hxs x'.val hx's hx
      exact ⟨DiscretePoset.of_val x ▸ h₁, DiscretePoset.of_val x' ▸ h₂,
        by simpa [DiscretePoset.of_val] using hrel⟩
    · obtain ⟨hrel, hx₀, hx'₀⟩ := hx
      obtain ⟨hxs, hx's⟩ := (α i).mem_snd_of_rel hrel
      obtain ⟨h₁, h₂, hrel'⟩ := (hr i).2.1 x.val hxs x'.val hx's hrel
      obtain ⟨_, hfst₁⟩ := (hr i).2.2 x.val hx₀; obtain ⟨_, hfst₂⟩ := (hr i).2.2 x'.val hx'₀
      exact ⟨DiscretePoset.of_val x ▸ h₁, DiscretePoset.of_val x' ▸ h₂,
        by simpa [DiscretePoset.of_val] using hrel',
        by simpa [DiscretePoset.of_val] using hfst₁,
        by simpa [DiscretePoset.of_val] using hfst₂⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, fun i ↦ ⟨fun n hn ↦ ?_, fun n hn m hm hnm ↦ ?_, fun n hn ↦ ?_⟩⟩
    · obtain ⟨h₁, _, hmem⟩ := (hr i).1 (DiscretePoset.of n) (DiscretePoset.of n)
        ((α i).rel_self_iff.mpr hn)
      exact ⟨h₁, ((β i).mem_snd_of_rel hmem).1⟩
    · exact (hr i).1 (DiscretePoset.of n) (DiscretePoset.of m) hnm
    · obtain ⟨h₁, _, hmem⟩ := (hr i).2 (DiscretePoset.of n) (DiscretePoset.of n)
        ⟨(α i).rel_self_iff.mpr ((α i).subset_snd hn), hn, hn⟩
      exact ⟨h₁, hmem.2.1⟩

/-- Natural transformation `F : V → P^{k ∘ j_mod}` into the `(k ∘ j_mod)`-subtripos of
`PER(ℕ)^→`. -/
noncomputable def deVriesToSubtriposNatTrans :
    IndexedPreorderNatTrans deVriesIndexedPreorder
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        deVriesNucleus isNucleus_deVriesNucleus) where
  app I :=
    { toFun := fun (α : I → DeVriesPred) ↦ ⟨fun i ↦ (α i).toSierpinskiPair, by
        rw [deVriesNucleus_subtripos_mem_iff]
        refine ⟨?_, ?_⟩
        · rw [sierpinski_modification_mem_iff_botTop_le, kleene_per_botTop_le_iff]
          exact ⟨DiscretePoset.of 0, fun i ↦
            (α i).mem_toSndPER_iff.mpr ((α i).rel_self_iff.mpr (α i).zero_mem)⟩
        · rw [show kleeneRestrictDomNucleus ∘ (fun i ↦ (α i).toSierpinskiPair) =
              fun i ↦ (α i).toSierpinskiPair from
            funext fun i ↦ kleeneRestrictDom_toSierpinskiPair (α i)]
          exact ((kleenePERArrowAlgebra.sierpinski
            kleenePERArrowAlgebra_isBinaryImplicative).piUniformPreHeyting I).le_refl _⟩
      monotone' := fun (α β : I → DeVriesPred) h ↦
        (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr
          ((deVries_le_iff_toSierpinskiPair_le I α β).mp h) }
  naturality _ _ := PreorderedSet.equiv_refl _ _

@[simp, grind =] theorem deVriesToSubtriposNatTrans_app_apply (I : Type)
    (α : I → DeVriesPred) (i : I) :
    (deVriesToSubtriposNatTrans.app I α).1 i = (α i).toSierpinskiPair := by rfl

/-- `deVriesToSubtriposNatTrans` is pointwise full and faithful (`{arrowalgfordevries}`). -/
theorem deVriesToSubtriposNatTrans_isPointwiseFullyFaithful :
    deVriesToSubtriposNatTrans.IsPointwiseFullyFaithful := by
  rw [IndexedPreorderNatTrans.isPointwiseFullyFaithful_iff]
  intro I α β h
  exact (deVries_le_iff_toSierpinskiPair_le I α β).mpr
    ((ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mp h)

/-- `deVriesToSubtriposNatTrans` is pointwise essentially surjective (`{arrowalgfordevries}`). -/
theorem deVriesToSubtriposNatTrans_isPointwiseEssSurj :
    deVriesToSubtriposNatTrans.IsPointwiseEssSurj := by
  let _ : PartialApplicativePoset (DiscretePoset ℕ) := kleeneFirstPCA.toPartialApplicativePoset
  let _ : PartialOrder (DiscretePoset ℕ) :=
    kleeneFirstPCA.toPartialApplicativePoset.toPartialOrder
  rw [IndexedPreorderNatTrans.isPointwiseEssSurj_iff]
  intro I α
  let S := kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative
  let H := S.piUniformPreHeyting I
  let α' : I → S.carrier := α.1
  let αs : I → SierpinskiPair kleenePERArrowAlgebra.toArrowStructure := α.1
  obtain ⟨hjα, hkα⟩ := (deVriesNucleus_subtripos_mem_iff α').mp α.2
  obtain ⟨a, ha⟩ := (kleene_per_botTop_le_iff α').mp
    ((sierpinski_modification_mem_iff_botTop_le kleenePERArrowAlgebra
      kleenePERArrowAlgebra_isBinaryImplicative α').mp hjα)
  obtain ⟨e, he⟩ := exists_swapZero_code a.val
  have hswap : ∀ x : DiscretePoset ℕ,
      ∃ h : (kleeneApp (DiscretePoset.of e) x).Dom,
        (kleeneApp (DiscretePoset.of e) x).get h = DiscretePoset.of (swapZero a.val x.val) :=
    fun x ↦ part_some_dom_get (by rw [← DiscretePoset.of_val x]; exact he x.val)
  let β : I → DeVriesPred := fun i ↦
    { fst := { n : ℕ | (DiscretePoset.of (swapZero a.val n),
        DiscretePoset.of (swapZero a.val n)) ∈ kleenePERSet (αs i).fst }
      snd := { n : ℕ | (DiscretePoset.of (swapZero a.val n),
        DiscretePoset.of (swapZero a.val n)) ∈ kleenePERSet (αs i).snd }
      subset_snd := fun _ hn ↦
        (kleenePERLe_iff.mp (kleenePER_le_iff.mp (αs i).le_snd)) _ hn
      zero_mem := by
        change (DiscretePoset.of (swapZero a.val 0),
          DiscretePoset.of (swapZero a.val 0)) ∈ kleenePERSet (αs i).snd
        rw [swapZero_zero, DiscretePoset.of_val]
        exact ha i
      rel := { q : ℕ × ℕ | (DiscretePoset.of (swapZero a.val q.1),
        DiscretePoset.of (swapZero a.val q.2)) ∈ kleenePERSet (αs i).snd }
      rel_symm h := kleenePER_symm (αs i).snd h
      rel_trans h₁ h₂ := kleenePER_trans (αs i).snd h₁ h₂
      rel_self_iff := Iff.rfl }
  let γ : I → S.carrier := kleeneRestrictDomNucleus ∘ α'
  have hk_id : H.le α' γ := (S.piUniformPreHeyting_le_iff I).mpr
    (S.mem_sep_of_le isNucleus_kleeneRestrictDom.id_le_sep
      (S.le_iInf fun i ↦ S.iInf_le _ (α' i)))
  have hβγ : H.le (fun i ↦ (β i).toSierpinskiPair) γ := by
    refine (kleene_per_subtripos_le_iff _ _).mpr
      ⟨e, fun i ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩
    · obtain ⟨h₁, hg₁⟩ := hswap x; obtain ⟨h₂, hg₂⟩ := hswap x'
      refine ⟨h₁, h₂, ?_⟩
      rw [hg₁, hg₂]
      exact (congrArg (fun p ↦ _ ∈ kleenePERSet p) (kleeneRestrictDomNucleus_snd (α' i))).mpr
        (by rw [DeVriesPred.toSierpinskiPair_snd, DeVriesPred.mem_toSndPER_iff] at hx; exact hx)
    · obtain ⟨h₁, hg₁⟩ := hswap x; obtain ⟨h₂, hg₂⟩ := hswap x'
      refine ⟨h₁, h₂, ?_⟩
      rw [hg₁, hg₂]
      let aif : KleenePER := (αs i).fst; let ais : KleenePER := (αs i).snd
      have hfst : (γ i).fst = perRestrictDom aif ais := kleeneRestrictDomNucleus_fst (α' i)
      rw [hfst]
      change (DiscretePoset.of (swapZero a.val x.val),
          DiscretePoset.of (swapZero a.val x'.val)) ∈ perRestrictDom aif ais
      rw [mem_perRestrictDom_iff]
      rw [DeVriesPred.toSierpinskiPair_fst, DeVriesPred.mem_toFstPER_iff] at hx
      exact hx
  have hγβ : H.le γ (fun i ↦ (β i).toSierpinskiPair) := by
    have hinv : ∀ z : DiscretePoset ℕ,
        DiscretePoset.of (swapZero a.val (swapZero a.val z.val)) = z := fun z ↦ by
      rw [swapZero_invol, DiscretePoset.of_val]
    refine (kleene_per_subtripos_le_iff _ _).mpr
      ⟨e, fun i ↦ ⟨fun x x' hx ↦ ?_, fun x x' hx ↦ ?_⟩⟩
    · obtain ⟨h₁, hg₁⟩ := hswap x; obtain ⟨h₂, hg₂⟩ := hswap x'
      refine ⟨h₁, h₂, ?_⟩
      rw [hg₁, hg₂, DeVriesPred.toSierpinskiPair_snd, DeVriesPred.mem_toSndPER_iff]
      change (DiscretePoset.of (swapZero a.val (swapZero a.val x.val)),
        DiscretePoset.of (swapZero a.val (swapZero a.val x'.val))) ∈ kleenePERSet (αs i).snd
      rw [hinv, hinv]
      exact (congrArg (fun p ↦ (x, x') ∈ kleenePERSet p)
        (kleeneRestrictDomNucleus_snd (α' i))).mp hx
    · obtain ⟨h₁, hg₁⟩ := hswap x; obtain ⟨h₂, hg₂⟩ := hswap x'
      refine ⟨h₁, h₂, ?_⟩
      rw [hg₁, hg₂, DeVriesPred.toSierpinskiPair_fst, DeVriesPred.mem_toFstPER_iff]
      let aif : KleenePER := (αs i).fst; let ais : KleenePER := (αs i).snd
      have hx' : (x, x') ∈ perRestrictDom aif ais :=
        (congrArg (fun p ↦ (x, x') ∈ kleenePERSet p)
          (kleeneRestrictDomNucleus_fst (α' i))).mp hx
      rw [mem_perRestrictDom_iff] at hx'
      change (DiscretePoset.of (swapZero a.val (swapZero a.val x.val)),
            DiscretePoset.of (swapZero a.val (swapZero a.val x'.val))) ∈ kleenePERSet ais ∧
          (DiscretePoset.of (swapZero a.val (swapZero a.val x.val)),
            DiscretePoset.of (swapZero a.val (swapZero a.val x.val))) ∈ kleenePERSet aif ∧
          (DiscretePoset.of (swapZero a.val (swapZero a.val x'.val)),
            DiscretePoset.of (swapZero a.val (swapZero a.val x'.val))) ∈ kleenePERSet aif
      rw [hinv, hinv]; exact hx'
  exact ⟨β, (PreorderedSet.equiv_iff _).mpr
    ⟨(ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr (H.le_trans hβγ hkα),
     (ArrowAlgebra.subtriposIndexedPreorder_le_iff _ _ _ I).mpr (H.le_trans hk_id hγβ)⟩⟩

/-- Indexed preorder equivalence between `V` and the `(k ∘ j_mod)`-subtripos `P^{k ∘ j_mod}` of
`PER(ℕ)^→`. -/
noncomputable def deVriesEquivSubtripos :
    IndexedPreorderEquiv deVriesIndexedPreorder
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        deVriesNucleus isNucleus_deVriesNucleus) :=
  IndexedPreorderEquiv.ofNatTrans deVriesToSubtriposNatTrans
    deVriesToSubtriposNatTrans_isPointwiseFullyFaithful
    deVriesToSubtriposNatTrans_isPointwiseEssSurj

/-- Indexed preorder equivalence between `V` and `deVriesArrowAlgebra.arrowTripos`. -/
noncomputable def deVriesEquivArrowAlgebra :
    IndexedPreorderEquiv deVriesIndexedPreorder deVriesArrowAlgebra.arrowTripos.toIndexedPreorder :=
  deVriesEquivSubtripos.trans
    ((ArrowAlgebra.subalgebraEquivSubtripos
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative)
      deVriesNucleus isNucleus_deVriesNucleus).symm)

/-- Natural transformation `F : V → P^{j ∘ k}` into the `(j ∘ k)`-subtripos of `PER(ℕ)^→`
(`{arrowalgfordevries}`). -/
noncomputable def deVriesToShiftSubtriposNatTrans :
    IndexedPreorderNatTrans deVriesIndexedPreorder
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        deVriesShiftNucleus isNucleus_deVriesShiftNucleus) :=
  (equivalentNuclei_deVriesShift_deVries.symm.subtriposIndexedPreorderEquiv
    isNucleus_deVriesNucleus isNucleus_deVriesShiftNucleus).toTrans.comp
    deVriesToSubtriposNatTrans

@[simp, grind =] theorem deVriesToShiftSubtriposNatTrans_app_apply (I : Type)
    (α : I → DeVriesPred) (i : I) :
    (deVriesToShiftSubtriposNatTrans.app I α).1 i = (α i).toSierpinskiPair :=
  (congrFun ((congrArg Subtype.val
    (IndexedPreorderNatTrans.comp_app _ deVriesToSubtriposNatTrans I α)).trans
    (ArrowAlgebra.EquivalentNuclei.subtriposIndexedPreorderEquiv_toTrans_app_coe
      isNucleus_deVriesNucleus isNucleus_deVriesShiftNucleus _ I _)) i).trans
    (deVriesToSubtriposNatTrans_app_apply I α i)

/-- Indexed preorder equivalence between `V` and the `(j ∘ k)`-subtripos `P^{j ∘ k}` of
`PER(ℕ)^→` (`{arrowalgfordevries}`). -/
noncomputable def deVriesEquivShiftSubtripos :
    IndexedPreorderEquiv deVriesIndexedPreorder
      ((kleenePERArrowAlgebra.sierpinski
          kleenePERArrowAlgebra_isBinaryImplicative).subtriposIndexedPreorder
        deVriesShiftNucleus isNucleus_deVriesShiftNucleus) :=
  deVriesEquivSubtripos.trans
    (equivalentNuclei_deVriesShift_deVries.symm.subtriposIndexedPreorderEquiv
      isNucleus_deVriesNucleus isNucleus_deVriesShiftNucleus)

/-- Indexed preorder equivalence between `V` and `deVriesShiftArrowAlgebra.arrowTripos`
(`B^{jk}`, `{arrowalgfordevries}`). -/
noncomputable def deVriesEquivShiftArrowAlgebra :
    IndexedPreorderEquiv deVriesIndexedPreorder
      deVriesShiftArrowAlgebra.arrowTripos.toIndexedPreorder :=
  deVriesEquivShiftSubtripos.trans
    ((ArrowAlgebra.subalgebraEquivSubtripos
      (kleenePERArrowAlgebra.sierpinski kleenePERArrowAlgebra_isBinaryImplicative)
      deVriesShiftNucleus isNucleus_deVriesShiftNucleus).symm)

/-- De Vries's indexed preorder `V` equipped with a `SetTripos.{0, 0}` structure transported from
`deVriesShiftArrowAlgebra` (`B^{jk}`, `{arrowalgfordevries}`). -/
@[expose] noncomputable def deVriesTripos : SetTripos.{0, 0} :=
  SetTripos.ofIndexedPreorderEquiv deVriesEquivShiftArrowAlgebra

@[simp, grind =] theorem deVriesTripos_toIndexedPreorder :
    deVriesTripos.toIndexedPreorder = deVriesIndexedPreorder := by rfl

@[simp, grind =] theorem deVriesTripos_le_iff (I : Type) {α β : I → DeVriesPred} :
    (deVriesTripos.obj I).le α β ↔ (deVriesPreorderedSet I).le α β :=
  (SetTripos.ofIndexedPreorderEquiv_le_iff deVriesEquivShiftArrowAlgebra I).trans Iff.rfl

/-- Non-vacuity witness for `deVriesTripos`: nontrivial carrier and strict separation
`deVriesBot < deVriesTop` over `PUnit`. -/
theorem exists_deVriesTripos_nontrivial :
    Nontrivial (deVriesTripos.obj PUnit).carrier ∧
      ∃ α β : (deVriesTripos.obj PUnit).carrier,
        (deVriesTripos.obj PUnit).le α β ∧ ¬ (deVriesTripos.obj PUnit).le β α := by
  let α₀ : PUnit → DeVriesPred := fun _ ↦ deVriesBot
  let α₁ : PUnit → DeVriesPred := fun _ ↦ deVriesTop
  refine ⟨⟨⟨α₀, α₁, fun h ↦ ?_⟩⟩, α₀, α₁, ?_, ?_⟩
  · exact (congrArg (fun f ↦ (0 : ℕ) ∈ (f PUnit.unit).fst) h).mpr (Set.mem_singleton 0)
  · exact (deVriesTripos_le_iff PUnit).mpr (deVriesPUnit_const_le deVriesBot deVriesTop 0
      (Set.mem_singleton 0) fun ⟨_, hn⟩ ↦ False.elim hn)
  · intro h
    obtain ⟨_, hr⟩ := (deVriesPreorderedSet_le_iff PUnit).mp ((deVriesTripos_le_iff PUnit).mp h)
    exact (hr PUnit.unit).2.2 0 (Set.mem_singleton 0) |>.2

end CompositeNucleusAndEquiv

end Papers.arxiv_2308_14096
