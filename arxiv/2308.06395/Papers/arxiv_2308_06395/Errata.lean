module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "On ideals in quantales, II", arXiv:2308.06395v1 (2023-08-11; Appl. Gen. Topol.
26(1), 2025, pp. 483-499), https://arxiv.org/abs/2308.06395. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2308_06395.Connectedness
public import Papers.arxiv_2308_06395.Separation

/-!
# Statement Discrepancies and Sharpness Counterexamples on Integral Quantales

This module collects the concrete counterexamples and unconditional identities witnessing the
statement discrepancies in Amartya Goswami, "On ideals in quantales, II" (`arXiv:2308.06395v1`),
each living on a genuine integral commutative quantale (`[CommMonoid Q]`, `[CompleteLattice Q]`,
`[IsQuantale Q]`, `[MultiplicativeLattice.IsIntegral Q]`) and satisfying all standing hypotheses
of the paper:

All paper-specific declarations live in `namespace Papers.arxiv_2308_06395`.

1. **Hull-kernel criterion (`\label{hkt}`, `main.tex:185-191`)**: on the 5-element distributive
   frame quantale `OfFrame FiveDiamondTop`, the class `𝒮 = {⊥, principal mid}` consists solely
   of proper ideals, contains every maximal ideal, yields a nontrivial quantale space, makes
   `subsetUpArrow` a Kuratowski closure operator, and makes `subbasicCloseds 𝒮` a closed basis,
   even though `⊥ ∈ 𝒮` is not strongly irreducible and `upArrow 𝒮` fails to distribute over
   arbitrary ideal-set unions (`exists_integral_maxSubset_kuratowski_not_stronglyIrred`). This
   strengthens `exists_integral_isKuratowskiClosureOp_not_forall_isStronglyIrred`
   (`OfFrame (Bool × Bool)`, `Topology.lean`) by removing subsingleton degeneracy and including all
   maximal ideals, alongside `forall_isStronglyIrred_iff_upArrow_union` (`Topology.lean`).
2. **$T_1$ separation (`\label{ZariskiT1}`, `main.tex:376-378`)**: on `ChainThreeNil`, the proper
   ideal space contains every maximal ideal yet fails `T1Space`
   (`t1_backward_counterexample_chainThreeNil`). On `OfFrame (Fin 3 → Bool)`, a two-maximal-ideal
   subspace is nontrivial and $T_1$ while omitting the third maximal ideal
   (`t1_forward_counterexample_fin3Bool`), and two incomparable non-maximal proper ideals give a
   nontrivial $T_1$ space containing no maximal ideal (`t1_proof_converse_counterexample_fin3Bool`).
3. **Sobriety criterion (`\label{sob}` and `\label{soc}`, `main.tex:387-394`)**: the displayed
   set-intersection inclusion `(⋂ J ∈ {J ∈ 𝒮 | I ≤ J}, upArrow 𝒮 {J}) ⊆ upArrow 𝒮 {I}` holds
   unconditionally whenever `(upArrow 𝒮 {I}).Nonempty` (`sInter_upArrow_upper_subset`), and holds
   vacuously on a descending chain of principal proper ideals in `OfFrame (Set ℕ)` that fails
   `QuasiSober` (`sobriety_condition_tautology_counterexample_set_nat`).
4. **Homomorphism axioms (`main.tex:476-489`) and contraction maps (`\label{conmap}(2)-(3)`,
   `main.tex:493-503`)**: omitting preservation of `⊥` and `⊤` allows empty or improper preimages
   of proper prime ideals (`exists_mulLatticeHom_preimage_empty`,
   `exists_mulLatticeHom_map_bot_contraction_fails`). For the surjective `fin4ToFin3` with
   `ker = ⊥`, every proper ideal of `OfFrame (Fin n)` is multiplicatively prime
   (`isMulPrime_of_isProper_ofFrame_fin`), so both proper and prime classes satisfy
   `ContractionMaps`, yet `QuantaleSpace 𝒮'` has 2 points while `upArrow 𝒮 {fin4ToFin3.ker}` has 3
   points and cannot be homeomorphic (`fin4ToFin3_proper_not_homeomorph_upArrow_ker`,
   `fin4ToFin3_mulPrime_not_homeomorph_upArrow_ker`). Finally, `IntegralHom.id` on `ChainThreeNil`
   from maximal ideals into proper ideals satisfies `ContractionMaps` and `ker ≤ sInf 𝒮`, yet
   fails `DenseRange` (`conmap_three_counterexample_chainThreeNil`).

## Main declarations

- `FiveDiamondTop`, `FiveDiamondTop.toFin`, `FiveDiamondTop.ofFin`, `FiveDiamondTop.equivFinFive`,
  `FiveDiamondTop.toTriple`, `FiveDiamondTop.supOp`, `FiveDiamondTop.infOp`,
  `FiveDiamondTop.instNontrivial`, `FiveDiamondTop.instFintype`,
  `FiveDiamondTop.instDistribLattice`, `FiveDiamondTop.instDecidableLE`,
  `FiveDiamondTop.instDecidableLT`, `FiveDiamondTop.instBoundedOrder`,
  `FiveDiamondTop.instCompleteLattice`, `FiveDiamondTop.instOrderFrame`,
  `FiveDiamondTop.bot_lt_left`, `FiveDiamondTop.bot_lt_right`, `FiveDiamondTop.left_lt_mid`,
  `FiveDiamondTop.right_lt_mid`, `FiveDiamondTop.mid_lt_top`, `FiveDiamondTop.left_inf_right`,
  `FiveDiamondTop.left_sup_right`: the 5-element finite distributive frame `bot < left, right <
  mid < top`.
- `exists_integral_maxSubset_kuratowski_not_stronglyIrred`: sharpness counterexample to
  `\label{hkt}` with `Max ⊆ 𝒮`, `Nontrivial (QuantaleSpace 𝒮)`, and `𝒮 ⊆ I^+_Q`.
- `t1_backward_counterexample_chainThreeNil`, `t1_forward_counterexample_fin3Bool`,
  `t1_proof_converse_counterexample_fin3Bool`: counterexamples to `\label{ZariskiT1}` and its
  proof converse.
- `sInter_upArrow_upper_subset`, `sobriety_condition_tautology_counterexample_set_nat`:
  unconditional tautology proof for `\label{soc}` and non-sober counterexample over
  `OfFrame (Set ℕ)`.
- `exists_mulLatticeHom_preimage_empty`, `exists_mulLatticeHom_map_bot_contraction_fails`,
  `isMulPrime_of_isProper_ofFrame_fin`, `mulPrime_eq_isProper_ofFrame_fin`,
  `fin4ToFin3_surjective`, `fin4ToFin3_ker_eq_bot`, `fin4ToFin3_proper_not_homeomorph_upArrow_ker`,
  `fin4ToFin3_contractionMaps_mulPrime`, `fin4ToFin3_mulPrime_not_homeomorph_upArrow_ker`,
  `conmap_three_counterexample_chainThreeNil`: counterexamples to homomorphism contraction without
  `⊥`/`⊤` preservation and to `\label{conmap}(2)-(3)`.

## Source correspondence

Addresses statement discrepancies in Amartya Goswami, "On ideals in quantales, II",
`arXiv:2308.06395v1`:

- `\label{hkt}` (`main.tex:185-191`): `exists_integral_maxSubset_kuratowski_not_stronglyIrred`
  (alongside `exists_integral_isKuratowskiClosureOp_not_forall_isStronglyIrred` and
  `forall_isStronglyIrred_iff_upArrow_union` from `Topology.lean`)
- `\label{ZariskiT1}` (`main.tex:376-378`): `t1_backward_counterexample_chainThreeNil`,
  `t1_forward_counterexample_fin3Bool`, `t1_proof_converse_counterexample_fin3Bool`
- `\label{sob}` and `\label{soc}` (`main.tex:387-394`): `sInter_upArrow_upper_subset`,
  `sobriety_condition_tautology_counterexample_set_nat`
- Homomorphism axioms (`main.tex:476-489`): `exists_mulLatticeHom_preimage_empty`,
  `exists_mulLatticeHom_map_bot_contraction_fails`
- `\label{conmap}(2)` and `\label{conmap}(3)` / `\label{den}` (`main.tex:493-503`):
  `isMulPrime_of_isProper_ofFrame_fin`, `fin4ToFin3_surjective`, `fin4ToFin3_ker_eq_bot`,
  `fin4ToFin3_proper_not_homeomorph_upArrow_ker`, `fin4ToFin3_contractionMaps_mulPrime`,
  `fin4ToFin3_mulPrime_not_homeomorph_upArrow_ker`, `conmap_three_counterexample_chainThreeNil`

## Formalization Notes

See `README.md#formalization-notes` and the four discrepancy analyses documented above.
-/

@[expose] public section

open Set TopologicalSpace Topology
open scoped Topology PaperLib.Order.Ideal PaperLib.Ideal PaperLib.MultiplicativeLattice.OfFrame
open scoped PaperLib.MultiplicativeLattice.MulLatticeHom

namespace Papers.arxiv_2308_06395

open PaperLib.Quantale
open MultiplicativeLattice (OfFrame MulLatticeHom)

/-! ### Five-element distributive frame `FiveDiamondTop` -/

/-- Five-element finite distributive lattice `bot < left, right < mid < top`, where
`left ⊓ right = bot` and `left ⊔ right = mid`. -/
inductive FiveDiamondTop : Type
  | bot : FiveDiamondTop
  | left : FiveDiamondTop
  | right : FiveDiamondTop
  | mid : FiveDiamondTop
  | top : FiveDiamondTop
  deriving DecidableEq, Repr

namespace FiveDiamondTop

/-- Embedding of `FiveDiamondTop` into `Fin 5`. -/
def toFin : FiveDiamondTop → Fin 5
  | bot => 0
  | left => 1
  | right => 2
  | mid => 3
  | top => 4

/-- Inverse map from `Fin 5` to `FiveDiamondTop`. -/
def ofFin : Fin 5 → FiveDiamondTop
  | ⟨0, _⟩ => bot
  | ⟨1, _⟩ => left
  | ⟨2, _⟩ => right
  | ⟨3, _⟩ => mid
  | ⟨4, _⟩ => top

/-- Equivalence between `FiveDiamondTop` and `Fin 5`. -/
def equivFinFive : FiveDiamondTop ≃ Fin 5 :=
  ⟨toFin, ofFin, fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

@[simp, grind =]
theorem equivFinFive_apply (x : FiveDiamondTop) : equivFinFive x = toFin x := rfl

@[simp, grind =]
theorem equivFinFive_symm_apply (i : Fin 5) : equivFinFive.symm i = ofFin i := rfl

/-- `FiveDiamondTop` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial FiveDiamondTop :=
  ⟨⟨bot, top, fun h ↦ by cases h⟩⟩

/-- `FiveDiamondTop` is finite with five elements. -/
instance instFintype : Fintype FiveDiamondTop :=
  Fintype.ofEquiv (Fin 5) equivFinFive.symm

/-- Sublattice embedding of `FiveDiamondTop` into `Bool × Bool × Bool`. -/
def toTriple : FiveDiamondTop → Bool × Bool × Bool
  | bot => (false, false, false)
  | left => (true, false, false)
  | right => (false, true, false)
  | mid => (true, true, false)
  | top => (true, true, true)

/-- `FiveDiamondTop.toTriple` is injective. -/
theorem toTriple_injective : Function.Injective toTriple := fun a b h ↦ by
  cases a <;> cases b <;> cases h <;> rfl

/-- Binary join operation on `FiveDiamondTop`. -/
def supOp : FiveDiamondTop → FiveDiamondTop → FiveDiamondTop
  | top, _ | _, top => top
  | mid, _ | _, mid => mid
  | left, right | right, left => mid
  | left, _ | _, left => left
  | right, _ | _, right => right
  | bot, bot => bot

/-- Binary meet operation on `FiveDiamondTop`. -/
def infOp : FiveDiamondTop → FiveDiamondTop → FiveDiamondTop
  | bot, _ | _, bot => bot
  | top, x | x, top => x
  | mid, x | x, mid => x
  | left, left => left
  | right, right => right
  | left, right | right, left => bot

/-- `FiveDiamondTop.toTriple` preserves `supOp`. -/
@[simp, grind =]
theorem toTriple_supOp (a b : FiveDiamondTop) :
    (supOp a b).toTriple = a.toTriple ⊔ b.toTriple := by
  cases a <;> cases b <;> rfl

/-- `FiveDiamondTop.toTriple` preserves `infOp`. -/
@[simp, grind =]
theorem toTriple_infOp (a b : FiveDiamondTop) :
    (infOp a b).toTriple = a.toTriple ⊓ b.toTriple := by
  cases a <;> cases b <;> rfl

/-- Distributive lattice structure on `FiveDiamondTop` induced by its sublattice embedding into
`Bool × Bool × Bool`. -/
instance instDistribLattice : DistribLattice FiveDiamondTop where
  le a b := a.toTriple ≤ b.toTriple
  lt a b := a.toTriple < b.toTriple
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := toTriple_injective (le_antisymm h1 h2)
  sup := supOp
  le_sup_left a b := show a.toTriple ≤ (supOp a b).toTriple by
    rw [toTriple_supOp]; exact le_sup_left
  le_sup_right a b := show b.toTriple ≤ (supOp a b).toTriple by
    rw [toTriple_supOp]; exact le_sup_right
  sup_le a b c h1 h2 := show (supOp a b).toTriple ≤ c.toTriple by
    rw [toTriple_supOp]; exact sup_le h1 h2
  inf := infOp
  inf_le_left a b := show (infOp a b).toTriple ≤ a.toTriple by
    rw [toTriple_infOp]; exact inf_le_left
  inf_le_right a b := show (infOp a b).toTriple ≤ b.toTriple by
    rw [toTriple_infOp]; exact inf_le_right
  le_inf a b c h1 h2 := show a.toTriple ≤ (infOp b c).toTriple by
    rw [toTriple_infOp]; exact le_inf h1 h2
  le_sup_inf a b c := show ((supOp a b).infOp (supOp a c)).toTriple ≤
      (supOp a (infOp b c)).toTriple by
    rw [toTriple_infOp, toTriple_supOp, toTriple_supOp, toTriple_supOp, toTriple_infOp]
    exact le_sup_inf

/-- Decidability of `≤` on `FiveDiamondTop`. -/
instance instDecidableLE : DecidableRel (· ≤ · : FiveDiamondTop → FiveDiamondTop → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.toTriple ≤ b.toTriple))

/-- Decidability of `<` on `FiveDiamondTop`. -/
instance instDecidableLT : DecidableRel (· < · : FiveDiamondTop → FiveDiamondTop → Prop) :=
  fun a b ↦ decidable_of_iff (a.toTriple ≤ b.toTriple ∧ ¬ b.toTriple ≤ a.toTriple)
    lt_iff_le_not_ge.symm

/-- Bounded order structure on `FiveDiamondTop` with bottom `bot` and top `top`. -/
instance instBoundedOrder : BoundedOrder FiveDiamondTop where
  top := top
  bot := bot
  le_top x := show x.toTriple ≤ (true, true, true) by cases x <;> decide
  bot_le x := show (false, false, false) ≤ x.toTriple by cases x <;> decide

/-- Complete lattice structure on `FiveDiamondTop`. -/
noncomputable instance instCompleteLattice : CompleteLattice FiveDiamondTop :=
  Fintype.toCompleteLattice FiveDiamondTop

/-- `Order.Frame` structure on the finite distributive lattice `FiveDiamondTop`. -/
noncomputable instance instOrderFrame : Order.Frame FiveDiamondTop :=
  Order.Frame.ofMinimalAxioms ⟨fun a s ↦ by
    classical
    have hs : s.Finite := Set.toFinite s
    have hsSup : sSup s = hs.toFinset.sup id :=
      le_antisymm
        (sSup_le fun b hb ↦ Finset.le_sup (f := id) (hs.mem_toFinset.mpr hb))
        (Finset.sup_le fun b hb ↦ le_sSup (hs.mem_toFinset.mp hb))
    have hdistrib : a ⊓ hs.toFinset.sup id = hs.toFinset.sup (fun b ↦ a ⊓ b) := by
      induction hs.toFinset using Finset.induction_on with
      | empty => simp
      | insert b t _ ih =>
        rw [Finset.sup_insert, Finset.sup_insert, inf_sup_left, ih]
        rfl
    rw [hsSup, hdistrib]
    exact Finset.sup_le fun b hb ↦ le_biSup (fun x ↦ a ⊓ x) (hs.mem_toFinset.mp hb)⟩

/-- Strict order `bot < left` in `FiveDiamondTop`. -/
theorem bot_lt_left : (bot : FiveDiamondTop) < left := by decide

/-- Strict order `bot < right` in `FiveDiamondTop`. -/
theorem bot_lt_right : (bot : FiveDiamondTop) < right := by decide

/-- Strict order `left < mid` in `FiveDiamondTop`. -/
theorem left_lt_mid : (left : FiveDiamondTop) < mid := by decide

/-- Strict order `right < mid` in `FiveDiamondTop`. -/
theorem right_lt_mid : (right : FiveDiamondTop) < mid := by decide

/-- Strict order `mid < top` in `FiveDiamondTop`. -/
theorem mid_lt_top : (mid : FiveDiamondTop) < top := by decide

/-- `left ⊓ right = bot` in `FiveDiamondTop`. -/
@[simp, grind =]
theorem left_inf_right : (left : FiveDiamondTop) ⊓ right = bot := rfl

/-- `left ⊔ right = mid` in `FiveDiamondTop`. -/
@[simp, grind =]
theorem left_sup_right : (left : FiveDiamondTop) ⊔ right = mid := rfl

private lemma le_mid_of_ne_top {x : FiveDiamondTop} (hx : x ≠ top) : x ≤ mid := by
  cases x <;> first | exact absurd rfl hx | decide

end FiveDiamondTop

/-! ### Erratum 1: Hull-kernel criterion -/

section HullKernelErratum

/-- Sharpness counterexample to the necessity direction of the hull-kernel criterion over an
integral commutative quantale: on `OfFrame FiveDiamondTop`, the proper ideal class
`𝒮 = {⊥, Order.Ideal.principal (OfFrame.toOfFrame FiveDiamondTop.mid)}` contains every maximal
ideal and produces a nontrivial quantale space whose `subsetUpArrow` is a Kuratowski closure
operator (making `subbasicCloseds 𝒮` a closed basis), yet `⊥ ∈ 𝒮` is not strongly irreducible and
`upArrow 𝒮` fails to distribute over arbitrary ideal-set unions. -/
theorem exists_integral_maxSubset_kuratowski_not_stronglyIrred :
    ∃ 𝒮 : Set (Order.Ideal (OfFrame FiveDiamondTop)),
      (∀ I ∈ 𝒮, I.IsProper) ∧
      (∀ M : Order.Ideal (OfFrame FiveDiamondTop), M.IsMaximal → M ∈ 𝒮) ∧
      Nontrivial (QuantaleSpace 𝒮) ∧
      IsKuratowskiClosureOp (subsetUpArrow (𝒮 := 𝒮)) ∧
      IsClosedBasis (subbasicCloseds 𝒮) ∧
      ¬ (∀ S ∈ 𝒮, IsStronglyIrred S) ∧
      ¬ (∀ X Y : Set (Order.Ideal (OfFrame FiveDiamondTop)),
        upArrow 𝒮 (X ∪ Y) = upArrow 𝒮 X ∪ upArrow 𝒮 Y) := by
  let Q := OfFrame FiveDiamondTop
  let I0 : Order.Ideal Q := ⊥
  let I1 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame FiveDiamondTop.mid)
  let 𝒮 : Set (Order.Ideal Q) := {I0, I1}
  have h01 : I0 ≠ I1 := fun h ↦ by
    have hmem : OfFrame.toOfFrame FiveDiamondTop.mid ∈ I0 := h ▸ Order.Ideal.mem_principal_self
    change OfFrame.toOfFrame FiveDiamondTop.mid ∈ (⊥ : Order.Ideal Q) at hmem
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
    exact (by decide : ¬ FiveDiamondTop.mid ≤ FiveDiamondTop.bot) hmem
  have hnot10 : ¬ I1 ≤ I0 := fun hle ↦ h01 (le_antisymm bot_le hle)
  have hprop0 : I0.IsProper := Order.Ideal.isProper_principal_iff.mpr bot_ne_top
  have hprop1 : I1.IsProper := Order.Ideal.isProper_principal_iff.mpr
    fun h ↦ by cases congrArg OfFrame.of h
  have hprop : ∀ I ∈ 𝒮, I.IsProper := by
    rintro I (rfl | rfl)
    · exact hprop0
    · exact hprop1
  have hmax : ∀ M : Order.Ideal Q, M.IsMaximal → M ∈ 𝒮 := by
    intro M hM
    have hMle : M ≤ I1 := by
      rintro ⟨a⟩ hx
      rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of]
      exact FiveDiamondTop.le_mid_of_ne_top fun ha ↦
        hM.toIsProper.top_notMem (OfFrame.ext (ha.trans OfFrame.of_top.symm) ▸ hx)
    rcases eq_or_lt_of_le hMle with hMeq | hMlt
    · exact Or.inr hMeq
    · exact absurd (hM.maximal_proper hMlt) hprop1.ne_univ
  let p0 : QuantaleSpace 𝒮 := QuantaleSpace.mk I0 (Set.mem_insert I0 {I1})
  let p1 : QuantaleSpace 𝒮 := QuantaleSpace.mk I1 (Set.mem_insert_of_mem I0 rfl)
  have hnontriv : Nontrivial (QuantaleSpace 𝒮) :=
    ⟨⟨p0, p1, fun h ↦ h01 (congrArg QuantaleSpace.val h)⟩⟩
  have hkur : IsKuratowskiClosureOp (subsetUpArrow (𝒮 := 𝒮)) := by
    refine ⟨⟨subsetUpArrow_empty, subset_subsetUpArrow, fun s t ↦ ?_⟩, subsetUpArrow_idem⟩
    refine Set.Subset.antisymm (fun J hJ ↦ ?_)
      (Set.union_subset (subsetUpArrow_mono Set.subset_union_left)
        (subsetUpArrow_mono Set.subset_union_right))
    have hp_mem : ∀ {u : Set (QuantaleSpace 𝒮)}, p0 ∈ u → subsetUpArrow u = Set.univ := by
      intro u hu
      refine Set.eq_univ_iff_forall.mpr fun K ↦ ?_
      have hne : (QuantaleSpace.val '' u : Set (Order.Ideal Q)).Nonempty := ⟨I0, p0, hu, rfl⟩
      rw [subsetUpArrow_def, mem_upArrow_iff_of_nonempty hne]
      have hp0_mem : (⊥ : Order.Ideal Q) ∈ QuantaleSpace.val '' u := ⟨p0, hu, rfl⟩
      exact (sInf_le hp0_mem).trans bot_le
    by_cases hs0 : p0 ∈ s
    · exact Or.inl ((hp_mem hs0).symm ▸ Set.mem_univ J)
    · by_cases ht0 : p0 ∈ t
      · exact Or.inr ((hp_mem ht0).symm ▸ Set.mem_univ J)
      · have hsub1 : ∀ {u : Set (QuantaleSpace 𝒮)}, p0 ∉ u → u ⊆ {p1} := by
          intro u hu K hKu
          rcases K.mem with hK | hK
          · have hKp0 : K = p0 := QuantaleSpace.ext hK
            exact absurd (hKp0 ▸ hKu) hu
          · exact Set.mem_singleton_iff.mpr (QuantaleSpace.ext (Set.mem_singleton_iff.mp hK))
        have hst_sub : s ∪ t ⊆ {p1} := Set.union_subset (hsub1 hs0) (hsub1 ht0)
        have hJ1 : J ∈ upArrow 𝒮 {I1} := by
          have hsub_u := subsetUpArrow_mono hst_sub hJ
          rwa [subsetUpArrow_singleton] at hsub_u
        have hJ_eq : J = p1 := by
          rw [mem_upArrow_singleton] at hJ1
          rcases J.mem with hJ0 | hJ1'
          · exact absurd (show I1 ≤ I0 from hJ0 ▸ hJ1) hnot10
          · exact QuantaleSpace.ext (Set.mem_singleton_iff.mp hJ1')
        have hst_ne : (QuantaleSpace.val '' (s ∪ t) : Set (Order.Ideal Q)).Nonempty :=
          (mem_upArrow_iff.mp hJ).1
        rw [Set.image_union, Set.union_nonempty] at hst_ne
        rcases hst_ne with hs_ne | ht_ne
        · obtain ⟨_, K, hKs, rfl⟩ := hs_ne
          exact Or.inl (subset_subsetUpArrow s (hJ_eq ▸ (hsub1 hs0 hKs) ▸ hKs))
        · obtain ⟨_, K, hKt, rfl⟩ := ht_ne
          exact Or.inr (subset_subsetUpArrow t (hJ_eq ▸ (hsub1 ht0 hKt) ▸ hKt))
  have hbasis : IsClosedBasis (subbasicCloseds 𝒮) :=
    (isKuratowskiClosureOp_subsetUpArrow_iff_isClosedBasis 𝒮).mp hkur
  have hnot_sirr : ¬ (∀ S ∈ 𝒮, IsStronglyIrred S) := by
    intro h
    have hirr0 : IsStronglyIrred I0 := h I0 (Set.mem_insert I0 {I1})
    let Jleft : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame FiveDiamondTop.left)
    let Jright : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame FiveDiamondTop.right)
    have hinf_le : Jleft ⊓ Jright ≤ (⊥ : Order.Ideal Q) := by
      rintro ⟨a⟩ hx
      obtain ⟨hl, hr⟩ := Order.Ideal.mem_inf.mp hx
      have hal : a ≤ FiveDiamondTop.left := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hl)
      have har : a ≤ FiveDiamondTop.right := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hr)
      have hab : a ≤ FiveDiamondTop.bot := (le_inf hal har).trans_eq rfl
      rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
        ← OfFrame.of_le_of, OfFrame.of_bot]
      exact hab
    rcases hirr0 hinf_le with hL | hR
    · have hmem : OfFrame.toOfFrame FiveDiamondTop.left ∈ (⊥ : Order.Ideal Q) :=
        hL Order.Ideal.mem_principal_self
      rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
        ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
      exact (by decide : ¬ FiveDiamondTop.left ≤ FiveDiamondTop.bot) hmem
    · have hmem : OfFrame.toOfFrame FiveDiamondTop.right ∈ (⊥ : Order.Ideal Q) :=
        hR Order.Ideal.mem_principal_self
      rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
        ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
      exact (by decide : ¬ FiveDiamondTop.right ≤ FiveDiamondTop.bot) hmem
  have hnot_un : ¬ (∀ X Y : Set (Order.Ideal Q),
      upArrow 𝒮 (X ∪ Y) = upArrow 𝒮 X ∪ upArrow 𝒮 Y) := by
    rwa [← forall_isStronglyIrred_iff_upArrow_union]
  exact ⟨𝒮, hprop, hmax, hnontriv, hkur, hbasis, hnot_sirr, hnot_un⟩

end HullKernelErratum

/-! ### Erratum 2: $T_1$ separation -/

section T1Erratum

/-- Backward counterexample to the $T_1$ characterization: on `ChainThreeNil`, the space of proper
ideals satisfies `𝒮 ⊆ I^+_Q`, contains every maximal ideal, and is nontrivial, yet is not a
$T_1$-space. -/
theorem t1_backward_counterexample_chainThreeNil :
    let 𝒮 : Set (Order.Ideal ChainThreeNil) := {I | I.IsProper}
    (∀ I ∈ 𝒮, I.IsProper) ∧
      (∀ M : Order.Ideal ChainThreeNil, M.IsMaximal → M ∈ 𝒮) ∧
      Nontrivial (QuantaleSpace 𝒮) ∧
      ¬ T1Space (QuantaleSpace 𝒮) :=
  ⟨fun _ hI ↦ hI, fun _ hM ↦ hM.toIsProper,
    nontrivial_quantaleSpace_proper_chainThreeNil, not_t1Space_proper_chainThreeNil⟩

private lemma isMaximal_fin3Bool_compl (k : Fin 3) :
    (Order.Ideal.principal (OfFrame.toOfFrame (fun i : Fin 3 ↦ decide (i ≠ k)))).IsMaximal := by
  let m : Fin 3 → Bool := fun i ↦ decide (i ≠ k)
  have hm_ne : OfFrame.toOfFrame m ≠ (⊤ : OfFrame (Fin 3 → Bool)) := fun htop ↦ by
    have heq : m = ⊤ := (congrArg OfFrame.of htop).trans OfFrame.of_top
    have hfalse : m k = false := by simp [m]
    have htrue : m k = true := congrFun heq k
    exact absurd (hfalse.symm.trans htrue) (by decide)
  refine Order.Ideal.isMaximal_iff_isCoatom.mpr
    ⟨(Order.Ideal.isProper_principal_iff.mpr hm_ne).ne_top, fun J hlt ↦ ?_⟩
  obtain ⟨⟨f⟩, hxJ, hxM⟩ := Set.not_subset.mp (not_le_of_gt hlt)
  have hf_not_le : ¬ f ≤ m := fun hle ↦ hxM (Order.Ideal.mem_principal.mpr hle)
  have hfk : f k = true := by
    by_contra hfalse
    apply hf_not_le
    intro i
    by_cases hik : i = k
    · subst hik; cases hfi : f i <;> simp_all [m]
    · simp [m, hik]
  have hsup_top :
      OfFrame.toOfFrame f ⊔ OfFrame.toOfFrame m = (⊤ : OfFrame (Fin 3 → Bool)) := by
    apply OfFrame.ext
    rw [OfFrame.of_sup, OfFrame.of_top]
    funext i
    by_cases hik : i = k
    · subst hik; change (f i || m i) = true; simp [hfk]
    · change (f i || m i) = true; simp [m, hik]
  exact Order.Ideal.top_mem_iff_eq_top.mp
    (hsup_top ▸ J.sup_mem hxJ (hlt.le Order.Ideal.mem_principal_self))

/-- Forward counterexample to the $T_1$ characterization: over `OfFrame (Fin 3 → Bool)`,
taking two maximal ideals omits the third maximal ideal yet yields a nontrivial proper
$T_1$ quantale space. -/
theorem t1_forward_counterexample_fin3Bool :
    let Q := OfFrame (Fin 3 → Bool)
    let M0 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame fun i ↦ decide (i ≠ 0))
    let M1 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame fun i ↦ decide (i ≠ 1))
    let 𝒮 : Set (Order.Ideal Q) := {M0, M1}
    (∀ I ∈ 𝒮, I.IsProper) ∧
      Nontrivial (QuantaleSpace 𝒮) ∧
      T1Space (QuantaleSpace 𝒮) ∧
      ∃ M : Order.Ideal Q, M.IsMaximal ∧ M ∉ 𝒮 := by
  let Q := OfFrame (Fin 3 → Bool)
  let m0 : Fin 3 → Bool := fun i ↦ decide (i ≠ 0)
  let m1 : Fin 3 → Bool := fun i ↦ decide (i ≠ 1)
  let m2 : Fin 3 → Bool := fun i ↦ decide (i ≠ 2)
  let M0 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame m0)
  let M1 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame m1)
  let M2 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame m2)
  let 𝒮 : Set (Order.Ideal Q) := {M0, M1}
  have hm0 : M0.IsMaximal := isMaximal_fin3Bool_compl 0
  have hm1 : M1.IsMaximal := isMaximal_fin3Bool_compl 1
  have hm2 : M2.IsMaximal := isMaximal_fin3Bool_compl 2
  have hmax : ∀ I ∈ 𝒮, I.IsMaximal := by
    rintro I (rfl | rfl)
    · exact hm0
    · exact hm1
  have h01 : M0 ≠ M1 := fun h ↦ by
    have hmem : OfFrame.toOfFrame m0 ∈ M1 := h ▸ Order.Ideal.mem_principal_self
    have hle : m0 ≤ m1 := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hmem)
    exact (by decide : ¬ m0 1 ≤ m1 1) (hle 1)
  have h20 : M2 ≠ M0 := fun h ↦ by
    have hmem : OfFrame.toOfFrame m2 ∈ M0 := h ▸ Order.Ideal.mem_principal_self
    have hle : m2 ≤ m0 := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hmem)
    exact (by decide : ¬ m2 0 ≤ m0 0) (hle 0)
  have h21 : M2 ≠ M1 := fun h ↦ by
    have hmem : OfFrame.toOfFrame m2 ∈ M1 := h ▸ Order.Ideal.mem_principal_self
    have hle : m2 ≤ m1 := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hmem)
    exact (by decide : ¬ m2 1 ≤ m1 1) (hle 1)
  refine ⟨fun I hI ↦ (hmax I hI).toIsProper,
    ⟨⟨QuantaleSpace.mk M0 (Set.mem_insert M0 {M1}),
      QuantaleSpace.mk M1 (Set.mem_insert_of_mem M0 rfl),
      fun h ↦ h01 (congrArg QuantaleSpace.val h)⟩⟩,
    t1Space_of_subset_maximal hmax, M2, hm2, fun h ↦ h.elim h20 h21⟩

/-- Counterexample to the proof's claim that $T_1$ implies all points are maximal: over
`OfFrame (Fin 3 → Bool)`, two incomparable principal non-maximal proper ideals form a
nontrivial $T_1$ quantale space whose points are not maximal. -/
theorem t1_proof_converse_counterexample_fin3Bool :
    let Q := OfFrame (Fin 3 → Bool)
    let I0 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame fun i ↦ decide (i = 0))
    let I1 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame fun i ↦ decide (i = 1))
    let 𝒮 : Set (Order.Ideal Q) := {I0, I1}
    (∀ I ∈ 𝒮, I.IsProper) ∧
      Nontrivial (QuantaleSpace 𝒮) ∧
      T1Space (QuantaleSpace 𝒮) ∧
      ¬ (∀ I ∈ 𝒮, I.IsMaximal) := by
  let Q := OfFrame (Fin 3 → Bool)
  let e0 : Fin 3 → Bool := fun i ↦ decide (i = 0)
  let e1 : Fin 3 → Bool := fun i ↦ decide (i = 1)
  let m1 : Fin 3 → Bool := fun i ↦ decide (i ≠ 1)
  let I0 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame e0)
  let I1 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame e1)
  let M1 : Order.Ideal Q := Order.Ideal.principal (OfFrame.toOfFrame m1)
  let 𝒮 : Set (Order.Ideal Q) := {I0, I1}
  have hne0 : OfFrame.toOfFrame e0 ≠ (⊤ : Q) := fun h ↦
    (by decide : e0 1 ≠ true) (congrFun ((congrArg OfFrame.of h).trans OfFrame.of_top) 1)
  have hne1 : OfFrame.toOfFrame e1 ≠ (⊤ : Q) := fun h ↦
    (by decide : e1 0 ≠ true) (congrFun ((congrArg OfFrame.of h).trans OfFrame.of_top) 0)
  have hnot01 : ¬ I0 ≤ I1 := fun hle ↦
    (by decide : ¬ e0 0 ≤ e1 0)
      (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp (hle Order.Ideal.mem_principal_self)) 0)
  have hnot10 : ¬ I1 ≤ I0 := fun hle ↦
    (by decide : ¬ e1 1 ≤ e0 1)
      (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp (hle Order.Ideal.mem_principal_self)) 1)
  have hprop : ∀ I ∈ 𝒮, I.IsProper := by
    rintro I (rfl | rfl)
    · exact Order.Ideal.isProper_principal_iff.mpr hne0
    · exact Order.Ideal.isProper_principal_iff.mpr hne1
  have hnontriv : Nontrivial (QuantaleSpace 𝒮) :=
    ⟨⟨QuantaleSpace.mk I0 (Set.mem_insert I0 {I1}),
      QuantaleSpace.mk I1 (Set.mem_insert_of_mem I0 rfl),
      fun h ↦ hnot01 (congrArg QuantaleSpace.val h).le⟩⟩
  have ht1 : T1Space (QuantaleSpace 𝒮) := by
    rw [t1Space_iff_forall_le_eq]
    intro A B hAB
    rcases A.mem with hA | hA <;> rcases B.mem with hB | hB
    · exact QuantaleSpace.ext (hA.trans hB.symm)
    · exact absurd (hA ▸ hB ▸ hAB) hnot01
    · exact absurd (hA ▸ hB ▸ hAB) hnot10
    · exact QuantaleSpace.ext (hA.trans hB.symm)
  have hnot_max : ¬ (∀ I ∈ 𝒮, I.IsMaximal) := by
    intro hmax
    have hM1 : M1.IsMaximal := isMaximal_fin3Bool_compl 1
    have hI0M1 : I0 ≤ M1 := Order.Ideal.principal_le_iff.mpr
      (Order.Ideal.mem_principal.mpr (OfFrame.of_le_of.mp fun i ↦ by fin_cases i <;> decide))
    have hneI0M1 : I0 ≠ M1 := fun heq ↦ by
      have hmem : OfFrame.toOfFrame m1 ∈ I0 := heq ▸ Order.Ideal.mem_principal_self
      exact (by decide : ¬ m1 2 ≤ e0 2)
        (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hmem) 2)
    exact hM1.toIsProper.ne_univ
      ((hmax I0 (Set.mem_insert I0 {I1})).maximal_proper (lt_of_le_of_ne hI0M1 hneI0M1))
  exact ⟨hprop, hnontriv, ht1, hnot_max⟩

end T1Erratum

/-! ### Erratum 3: Sobriety condition tautology (`\label{sob}` and `\label{soc}`) -/

section SobrietyErratum

/-- Unconditional tautology proof of the displayed sobriety condition: whenever `upArrow 𝒮 {I}`
is nonempty, the intersection `⋂ J ∈ {J ∈ 𝒮 | I ≤ J}, upArrow 𝒮 {J}` is automatically
contained in `upArrow 𝒮 {I}` for every join-semilattice with bottom `Q` and every `𝒮`. -/
theorem sInter_upArrow_upper_subset {Q : Type*} [SemilatticeSup Q] [OrderBot Q]
    (𝒮 : Set (Order.Ideal Q)) (I : Order.Ideal Q) (hne : (upArrow 𝒮 {I}).Nonempty) :
    (⋂ J ∈ {J : Order.Ideal Q | J ∈ 𝒮 ∧ I ≤ J}, upArrow 𝒮 {J}) ⊆ upArrow 𝒮 {I} := by
  obtain ⟨J₀, hJ₀⟩ := hne
  intro K hK
  have hIJ₀ : I ≤ J₀.val := mem_upArrow_singleton.mp hJ₀
  have hKJ₀ : J₀.val ≤ K.val :=
    mem_upArrow_singleton.mp (Set.mem_iInter₂.mp hK J₀.val ⟨J₀.mem, hIJ₀⟩)
  exact mem_upArrow_singleton.mpr (hIJ₀.trans hKJ₀)

/-- Sobriety counterexample over the integral commutative quantale `OfFrame (Set ℕ)`: the
descending chain `𝒮 = Set.range fun n ↦ Order.Ideal.principal (OfFrame.toOfFrame (Set.Ici (n + 1)))`
consists of proper ideals, gives a nontrivial quantale space, and satisfies the displayed condition
`(⋂ J ∈ {J ∈ 𝒮 | I ≤ J}, upArrow 𝒮 {J}) ⊆ upArrow 𝒮 {I}` for every nonempty irreducible
`upArrow 𝒮 {I}`, yet fails `QuasiSober`. -/
theorem sobriety_condition_tautology_counterexample_set_nat :
    let Q := OfFrame (Set ℕ)
    let 𝒮 : Set (Order.Ideal Q) :=
      Set.range fun n : ℕ ↦ Order.Ideal.principal (OfFrame.toOfFrame (Set.Ici (n + 1)))
    (∀ J ∈ 𝒮, J.IsProper) ∧
      Nontrivial (QuantaleSpace 𝒮) ∧
      (∀ I : Order.Ideal Q, (upArrow 𝒮 {I}).Nonempty → IsIrreducible (upArrow 𝒮 {I}) →
        (⋂ J ∈ {J : Order.Ideal Q | J ∈ 𝒮 ∧ I ≤ J}, upArrow 𝒮 {J}) ⊆ upArrow 𝒮 {I}) ∧
      ¬ QuasiSober (QuantaleSpace 𝒮) := by
  let Q := OfFrame (Set ℕ)
  let J : ℕ → Order.Ideal Q := fun n ↦ Order.Ideal.principal (OfFrame.toOfFrame (Set.Ici (n + 1)))
  let 𝒮 : Set (Order.Ideal Q) := Set.range J
  have hprop : ∀ K ∈ 𝒮, K.IsProper := by
    rintro K ⟨n, rfl⟩
    refine Order.Ideal.isProper_principal_iff.mpr fun htop ↦ ?_
    have huniv : Set.univ = Set.Ici (n + 1) :=
      OfFrame.of_top.symm.trans (congrArg OfFrame.of htop.symm)
    have h0 : (0 : ℕ) ∈ Set.Ici (n + 1) := huniv ▸ Set.mem_univ 0
    exact absurd (Set.mem_Ici.mp h0) (by omega)
  have hJ_anti : ∀ {m n : ℕ}, m ≤ n → J n ≤ J m := fun hmn ↦
    Order.Ideal.principal_le_iff.mpr
      (Order.Ideal.mem_principal.mpr (OfFrame.of_le_of.mp
        (Set.Ici_subset_Ici.mpr (Nat.add_le_add_right hmn 1))))
  have h01 : J 0 ≠ J 1 := fun heq ↦ by
    have hmem : OfFrame.toOfFrame (Set.Ici 1) ∈ J 1 := heq ▸ Order.Ideal.mem_principal_self
    have h12 : (1 : ℕ) ∈ Set.Ici 2 :=
      (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hmem)) (Set.mem_Ici.mpr le_rfl)
    exact absurd (Set.mem_Ici.mp h12) (by omega)
  have hnontriv : Nontrivial (QuantaleSpace 𝒮) :=
    ⟨⟨QuantaleSpace.mk (J 0) ⟨0, rfl⟩, QuantaleSpace.mk (J 1) ⟨1, rfl⟩,
      fun h ↦ h01 (congrArg QuantaleSpace.val h)⟩⟩
  have hne : (upArrow 𝒮 {⊥}).Nonempty := by
    rw [upArrow_singleton_bot]
    exact ⟨QuantaleSpace.mk (J 0) ⟨0, rfl⟩, Set.mem_univ _⟩
  have hirr : IsIrreducible (upArrow 𝒮 {⊥}) := by
    rw [upArrow_singleton_bot]
    refine ⟨⟨QuantaleSpace.mk (J 0) ⟨0, rfl⟩, Set.mem_univ _⟩, fun u v hu hv hnu hnv ↦ ?_⟩
    obtain ⟨x, -, hxu⟩ := hnu
    obtain ⟨y, -, hyv⟩ := hnv
    obtain ⟨m, hm⟩ := x.mem
    obtain ⟨n, hn⟩ := y.mem
    rcases le_total m n with hmn | hnm
    · have hspec : y ⤳ x := QuantaleSpace.specializes_iff_le.mpr (hm ▸ hn ▸ hJ_anti hmn)
      exact ⟨y, Set.mem_univ _, hspec.mem_open hu hxu, hyv⟩
    · have hspec : x ⤳ y := QuantaleSpace.specializes_iff_le.mpr (hm ▸ hn ▸ hJ_anti hnm)
      exact ⟨x, Set.mem_univ _, hxu, hspec.mem_open hv hyv⟩
  have hsInf_eq : sInf {K : Order.Ideal Q | K ∈ 𝒮 ∧ ⊥ ≤ K} = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro ⟨a⟩ hA
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot]
    intro k hk
    have haJ : OfFrame.toOfFrame a ∈ J k := Order.Ideal.mem_sInf.mp hA (J k) ⟨⟨k, rfl⟩, bot_le⟩
    have hsub : a ⊆ Set.Ici (k + 1) := OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp haJ)
    exact absurd (Set.mem_Ici.mp (hsub hk)) (Nat.not_succ_le_self k)
  have hsInf_notMem : sInf {K : Order.Ideal Q | K ∈ 𝒮 ∧ ⊥ ≤ K} ∉ 𝒮 := by
    rw [hsInf_eq]
    rintro ⟨n, hn⟩
    have hmem : OfFrame.toOfFrame (Set.Ici (n + 1)) ∈ (⊥ : Order.Ideal Q) :=
      hn ▸ Order.Ideal.mem_principal_self
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
    exact hmem (Set.mem_Ici.mpr le_rfl)
  have hnot_qs : ¬ QuasiSober (QuantaleSpace 𝒮) := by
    rw [quasiSober_iff_forall_irred_sInf_mem]
    intro hsob
    exact hsInf_notMem (hsob ⊥ hne hirr)
  exact ⟨hprop, hnontriv, fun I hIne _ ↦ sInter_upArrow_upper_subset 𝒮 I hIne, hnot_qs⟩

end SobrietyErratum

/-! ### Erratum 4: Homomorphism axioms and contraction maps -/

section HomomorphismAxiomsErratum

private def boolToFin3Hom (f : Bool → Fin 3) (hf : Monotone f) :
    MulLatticeHom (OfFrame Bool) (OfFrame (Fin 3)) where
  toFun x := OfFrame.toOfFrame (f x.of)
  map_sup' := fun ⟨a⟩ ⟨b⟩ ↦ congrArg OfFrame.toOfFrame (hf.map_sup a b)
  map_inf' := fun ⟨a⟩ ⟨b⟩ ↦ congrArg OfFrame.toOfFrame (hf.map_inf a b)
  map_mul' := fun ⟨a⟩ ⟨b⟩ ↦ congrArg OfFrame.toOfFrame (hf.map_inf a b)

/-- Without requiring `⊥` preservation, a monotone `MulLatticeHom` can have empty preimage of
the zero ideal `⊥`: `false ↦ 1, true ↦ 2` from `OfFrame Bool` to `OfFrame (Fin 3)` is
a `MulLatticeHom` whose preimage of `⊥` is empty. -/
theorem exists_mulLatticeHom_preimage_empty :
    ∃ φ : MulLatticeHom (OfFrame Bool) (OfFrame (Fin 3)),
      Monotone φ ∧
      φ ⁻¹' ((⊥ : Order.Ideal (OfFrame (Fin 3))) : Set (OfFrame (Fin 3))) = ∅ := by
  let f : Bool → Fin 3 | false => 1 | true => 2
  let φ := boolToFin3Hom f fun a b hab ↦ by revert hab; cases a <;> cases b <;> decide
  refine ⟨φ, φ.monotone, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨a⟩ hx
  have hmem : OfFrame.toOfFrame (f a) ∈ (⊥ : Order.Ideal (OfFrame (Fin 3))) := hx
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
    ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
  cases a <;> exact absurd hmem (by decide)

/-- Even when a monotone injective `MulLatticeHom` preserves `⊥`, omitting `⊤` preservation
causes contraction to fail for proper and multiplicatively prime ideals: `false ↦ 0, true ↦ 1`
from `OfFrame Bool` to `OfFrame (Fin 3)` pulls back the prime proper ideal
`Order.Ideal.principal (OfFrame.toOfFrame (1 : Fin 3))` to `Set.univ` (the improper ideal
`⊤`). -/
theorem exists_mulLatticeHom_map_bot_contraction_fails :
    ∃ (φ : MulLatticeHom (OfFrame Bool) (OfFrame (Fin 3)))
      (P' : Order.Ideal (OfFrame (Fin 3))),
      Monotone φ ∧ φ ⊥ = ⊥ ∧ Function.Injective φ ∧
      IsMulPrime P' ∧ P'.IsProper ∧
      φ ⁻¹' (P' : Set (OfFrame (Fin 3))) = Set.univ ∧
      ∃ hne : (φ ⁻¹' (P' : Set (OfFrame (Fin 3)))).Nonempty,
        PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal φ P' hne = ⊤ ∧
        ¬ (PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal φ P' hne).IsProper ∧
        ¬ IsMulPrime (PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal φ P' hne) := by
  let f : Bool → Fin 3 | false => 0 | true => 1
  let φ := boolToFin3Hom f fun a b hab ↦ by revert hab; cases a <;> cases b <;> decide
  let P' : Order.Ideal (OfFrame (Fin 3)) := Order.Ideal.principal (OfFrame.toOfFrame (1 : Fin 3))
  have hP'prop : P'.IsProper := Order.Ideal.isProper_principal_iff.mpr fun htop ↦
    (by decide : (1 : Fin 3) ≠ 2) ((congrArg OfFrame.of htop).trans OfFrame.of_top)
  have hP'prime : IsMulPrime P' := by
    refine isMulPrime_iff.mpr ⟨hP'prop, ?_⟩
    rintro ⟨a⟩ ⟨b⟩ hxy
    rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of, OfFrame.of_mul] at hxy
    rcases le_total a b with hab | hba
    · exact Or.inl (Order.Ideal.mem_principal.mpr (OfFrame.of_le_of.mp
        ((inf_eq_left.mpr hab) ▸ hxy)))
    · exact Or.inr (Order.Ideal.mem_principal.mpr (OfFrame.of_le_of.mp
        ((inf_eq_right.mpr hba) ▸ hxy)))
  have hinj : Function.Injective φ := by
    rintro ⟨a⟩ ⟨b⟩ hxy
    have hfab : f a = f b := congrArg OfFrame.of hxy
    cases a <;> cases b <;> first | rfl | exact absurd hfab (by decide)
  have hpre : φ ⁻¹' (P' : Set (OfFrame (Fin 3))) = Set.univ := by
    ext ⟨a⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, Set.mem_univ, iff_true]
    change OfFrame.toOfFrame (f a) ∈ P'
    rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of]
    cases a <;> decide
  have hne : (φ ⁻¹' (P' : Set (OfFrame (Fin 3)))).Nonempty := ⟨⊥, hpre ▸ Set.mem_univ _⟩
  have htop : PaperLib.MultiplicativeLattice.MulLatticeHom.preimageIdeal φ P' hne = ⊤ :=
    SetLike.ext fun b ↦ by
      rw [PaperLib.MultiplicativeLattice.MulLatticeHom.mem_preimageIdeal_iff]
      change b ∈ φ ⁻¹' (P' : Set (OfFrame (Fin 3))) ↔ b ∈ (⊤ : Order.Ideal (OfFrame Bool))
      rw [hpre]
      exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_univ _⟩
  exact ⟨φ, P', φ.monotone, rfl, hinj, hP'prime, hP'prop, hpre, hne, htop,
    fun hp ↦ hp.ne_top htop, fun hmp ↦ hmp.1.ne_top htop⟩

end HomomorphismAxiomsErratum

section FinMulPrime

/-- Every proper order ideal of `OfFrame (Fin n)` is multiplicatively prime. -/
theorem isMulPrime_of_isProper_ofFrame_fin {n : ℕ} [NeZero n]
    {I : Order.Ideal (OfFrame (Fin n))} (hI : I.IsProper) : IsMulPrime I := by
  refine isMulPrime_iff.mpr ⟨hI, ?_⟩
  rintro ⟨a⟩ ⟨b⟩ hxy
  change OfFrame.toOfFrame (a ⊓ b) ∈ I at hxy
  rcases le_total a b with hab | hba
  · exact Or.inl ((inf_eq_left.mpr hab) ▸ hxy)
  · exact Or.inr ((inf_eq_right.mpr hba) ▸ hxy)

/-- In `OfFrame (Fin n)`, the class of multiplicatively prime ideals coincides with the
class of proper ideals. -/
theorem mulPrime_eq_isProper_ofFrame_fin (n : ℕ) [NeZero n] :
    {P : Order.Ideal (OfFrame (Fin n)) | IsMulPrime P} =
      {I : Order.Ideal (OfFrame (Fin n)) | I.IsProper} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.1, isMulPrime_of_isProper_ofFrame_fin⟩

end FinMulPrime

section ConmapErratum

private lemma fin4ToFin3_symm (a : Fin 4) :
    fin4ToFin3 (OfFrame.toOfFrame a) =
      OfFrame.toOfFrame (match a with | 0 => (0 : Fin 3) | 1 => 1 | 2 => 1 | 3 => 2) := by
  fin_cases a <;> rfl

/-- `fin4ToFin3` is surjective. -/
theorem fin4ToFin3_surjective : Function.Surjective fin4ToFin3 := fun ⟨b⟩ ↦ by
  fin_cases b
  · exact ⟨OfFrame.toOfFrame (0 : Fin 4), rfl⟩
  · exact ⟨OfFrame.toOfFrame (1 : Fin 4), rfl⟩
  · exact ⟨OfFrame.toOfFrame (3 : Fin 4), rfl⟩

/-- The kernel of `fin4ToFin3` equals `⊥`. -/
theorem fin4ToFin3_ker_eq_bot : fin4ToFin3.ker = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro ⟨a⟩ hx
  rw [IntegralHom.mem_ker_iff] at hx
  change fin4ToFin3 (OfFrame.toOfFrame a) = ⊥ at hx
  rw [fin4ToFin3_symm] at hx
  have hx' := (congrArg OfFrame.of hx).trans OfFrame.of_bot
  rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
    ← OfFrame.of_le_of, OfFrame.of_bot]
  fin_cases a
  · rfl
  · exact absurd hx' (by decide)
  · exact absurd hx' (by decide)
  · exact absurd hx' (by decide)

private lemma proper_ofFrame_fin3_cases {I' : Order.Ideal (OfFrame (Fin 3))}
    (hI' : I'.IsProper) :
    I' = ⊥ ∨ I' = Order.Ideal.principal (OfFrame.toOfFrame (1 : Fin 3)) := by
  have h2_not : OfFrame.toOfFrame (2 : Fin 3) ∉ I' := hI'.top_notMem
  by_cases h1 : OfFrame.toOfFrame (1 : Fin 3) ∈ I'
  · right
    refine le_antisymm ?_ (Order.Ideal.principal_le_iff.mpr h1)
    rintro ⟨a⟩ hx
    rw [Order.Ideal.mem_principal, ← OfFrame.of_le_of]
    fin_cases a
    · decide
    · decide
    · exact absurd hx h2_not
  · left
    refine le_antisymm ?_ bot_le
    rintro ⟨a⟩ hx
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot]
    fin_cases a
    · decide
    · exact absurd hx h1
    · exact absurd hx h2_not

/-- Counterexample to `\label{conmap}(2)` on proper ideals: `fin4ToFin3` is surjective, yet the
proper ideal space of `OfFrame (Fin 3)` (size 2) is not homeomorphic to
`upArrow {I | I.IsProper} {fin4ToFin3.ker}` (size 3). -/
theorem fin4ToFin3_proper_not_homeomorph_upArrow_ker :
    ¬ Nonempty
      (QuantaleSpace {I' : Order.Ideal (OfFrame (Fin 3)) | I'.IsProper} ≃ₜ
        upArrow {I : Order.Ideal (OfFrame (Fin 4)) | I.IsProper}
          {fin4ToFin3.ker}) := by
  rintro ⟨e⟩
  let 𝒮4 : Set (Order.Ideal (OfFrame (Fin 4))) := {I | I.IsProper}
  let I4_0 : Order.Ideal (OfFrame (Fin 4)) := ⊥
  let I4_1 : Order.Ideal (OfFrame (Fin 4)) := Order.Ideal.principal (OfFrame.toOfFrame (1 : Fin 4))
  let I4_2 : Order.Ideal (OfFrame (Fin 4)) := Order.Ideal.principal (OfFrame.toOfFrame (2 : Fin 4))
  have hprop0 : I4_0.IsProper := Order.Ideal.isProper_principal_iff.mpr bot_ne_top
  have hprop1 : I4_1.IsProper := Order.Ideal.isProper_principal_iff.mpr fun h ↦
    (by decide : (1 : Fin 4) ≠ 3) ((congrArg OfFrame.of h).trans OfFrame.of_top)
  have hprop2 : I4_2.IsProper := Order.Ideal.isProper_principal_iff.mpr fun h ↦
    (by decide : (2 : Fin 4) ≠ 3) ((congrArg OfFrame.of h).trans OfFrame.of_top)
  have hker_of : ∀ {I : Order.Ideal (OfFrame (Fin 4))} (hI : I.IsProper),
      QuantaleSpace.mk I hI ∈ upArrow 𝒮4 {fin4ToFin3.ker} := fun _ ↦ by
    rw [mem_upArrow_singleton, fin4ToFin3_ker_eq_bot]; exact bot_le
  let q0 : upArrow 𝒮4 {fin4ToFin3.ker} := ⟨QuantaleSpace.mk I4_0 hprop0, hker_of hprop0⟩
  let q1 : upArrow 𝒮4 {fin4ToFin3.ker} := ⟨QuantaleSpace.mk I4_1 hprop1, hker_of hprop1⟩
  let q2 : upArrow 𝒮4 {fin4ToFin3.ker} := ⟨QuantaleSpace.mk I4_2 hprop2, hker_of hprop2⟩
  have h01 : q0 ≠ q1 := fun h ↦ by
    have hval : I4_0 = I4_1 := congrArg (fun q ↦ q.1.val) h
    have hmem : OfFrame.toOfFrame (1 : Fin 4) ∈ I4_0 := hval ▸ Order.Ideal.mem_principal_self
    change OfFrame.toOfFrame (1 : Fin 4) ∈ (⊥ : Order.Ideal (OfFrame (Fin 4))) at hmem
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
    exact (by decide : ¬ (1 : Fin 4) ≤ 0) hmem
  have h02 : q0 ≠ q2 := fun h ↦ by
    have hval : I4_0 = I4_2 := congrArg (fun q ↦ q.1.val) h
    have hmem : OfFrame.toOfFrame (2 : Fin 4) ∈ I4_0 := hval ▸ Order.Ideal.mem_principal_self
    change OfFrame.toOfFrame (2 : Fin 4) ∈ (⊥ : Order.Ideal (OfFrame (Fin 4))) at hmem
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal,
      ← OfFrame.of_le_of, OfFrame.of_bot] at hmem
    exact (by decide : ¬ (2 : Fin 4) ≤ 0) hmem
  have h12 : q1 ≠ q2 := fun h ↦ by
    have hval : I4_1 = I4_2 := congrArg (fun q ↦ q.1.val) h
    have hmem : OfFrame.toOfFrame (2 : Fin 4) ∈ I4_1 := hval ▸ Order.Ideal.mem_principal_self
    exact (by decide : ¬ (2 : Fin 4) ≤ 1)
      (OfFrame.of_le_of.mpr (Order.Ideal.mem_principal.mp hmem))
  have hc0 := proper_ofFrame_fin3_cases (e.symm q0).mem
  have hc1 := proper_ofFrame_fin3_cases (e.symm q1).mem
  have hc2 := proper_ofFrame_fin3_cases (e.symm q2).mem
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
    first
    | exact h01 (e.symm.injective (QuantaleSpace.ext (h0.trans h1.symm)))
    | exact h02 (e.symm.injective (QuantaleSpace.ext (h0.trans h2.symm)))
    | exact h12 (e.symm.injective (QuantaleSpace.ext (h1.trans h2.symm)))

/-- Multiplicatively prime ideals satisfy the contraction property along `fin4ToFin3`. -/
theorem fin4ToFin3_contractionMaps_mulPrime :
    ContractionMaps fin4ToFin3
      {P : Order.Ideal (OfFrame (Fin 4)) | IsMulPrime P}
      {P' : Order.Ideal (OfFrame (Fin 3)) | IsMulPrime P'} :=
  contractionMaps_mulPrime fin4ToFin3

/-- Counterexample to `\label{conmap}(2)` even on the Zariski spectrum of multiplicatively prime
ideals: `fin4ToFin3` is surjective and satisfies `ContractionMaps` on prime ideals, yet the prime
spectrum of `OfFrame (Fin 3)` is not homeomorphic to
`upArrow {P | IsMulPrime P} {fin4ToFin3.ker}`. -/
theorem fin4ToFin3_mulPrime_not_homeomorph_upArrow_ker :
    ¬ Nonempty
      (QuantaleSpace {P' : Order.Ideal (OfFrame (Fin 3)) | IsMulPrime P'} ≃ₜ
        upArrow {P : Order.Ideal (OfFrame (Fin 4)) | IsMulPrime P}
          {fin4ToFin3.ker}) := by
  rw [mulPrime_eq_isProper_ofFrame_fin 3, mulPrime_eq_isProper_ofFrame_fin 4]
  exact fin4ToFin3_proper_not_homeomorph_upArrow_ker

/-- Counterexample to `\label{conmap}(3)` for standard named ideal classes:
taking `φ = IntegralHom.id ChainThreeNil`, `𝒮 = {I | I.IsProper}`, and `𝒮' = {M | M.IsMaximal}`
gives `ContractionMaps φ 𝒮 𝒮'`, `φ.ker ≤ sInf 𝒮`, and `Nontrivial (QuantaleSpace 𝒮)`, yet
`comapSpace φ hφ` does not have dense range. -/
theorem conmap_three_counterexample_chainThreeNil :
    let 𝒮 : Set (Order.Ideal ChainThreeNil) := {I | I.IsProper}
    let 𝒮' : Set (Order.Ideal ChainThreeNil) := {M | M.IsMaximal}
    let φ : IntegralHom ChainThreeNil ChainThreeNil := IntegralHom.id ChainThreeNil
    let hφ : ContractionMaps φ 𝒮 𝒮' := fun _ hM ↦ hM.toIsProper
    ContractionMaps φ 𝒮 𝒮' ∧
      φ.ker ≤ sInf 𝒮 ∧
      Nontrivial (QuantaleSpace 𝒮) ∧
      ¬ DenseRange (comapSpace φ hφ) := by
  let 𝒮 : Set (Order.Ideal ChainThreeNil) := {I | I.IsProper}
  let 𝒮' : Set (Order.Ideal ChainThreeNil) := {M | M.IsMaximal}
  let φ : IntegralHom ChainThreeNil ChainThreeNil := IntegralHom.id ChainThreeNil
  let hφ : ContractionMaps φ 𝒮 𝒮' := fun _ hM ↦ hM.toIsProper
  refine ⟨hφ, ?_, nontrivial_quantaleSpace_proper_chainThreeNil, ?_⟩
  · intro x hx
    rw [IntegralHom.mem_ker_iff, IntegralHom.id_apply] at hx
    subst hx
    exact Order.Ideal.bot_mem _
  · intro hdense
    let Mmid : Order.Ideal ChainThreeNil := Order.Ideal.principal ChainThreeNil.mid
    have hMmid_max : Mmid.IsMaximal := by
      obtain ⟨M, hM, _⟩ := isLocalQuantale_chainThreeNil
      have hMmid_prop : Mmid.IsProper :=
        Order.Ideal.isProper_principal_iff.mpr fun htop ↦ by cases htop
      have hMle : M ≤ Mmid := by
        intro x hx
        rw [Order.Ideal.mem_principal]
        cases x with
        | bot => exact bot_le
        | mid => exact le_rfl
        | top => exact absurd hx hM.toIsProper.top_notMem
      rcases eq_or_lt_of_le hMle with hEq | hlt
      · exact hEq ▸ hM
      · exact absurd (hM.maximal_proper hlt) hMmid_prop.ne_univ
    have hsub : Set.range (comapSpace φ hφ) ⊆ upArrow 𝒮 {Mmid} := by
      rintro _ ⟨M', rfl⟩
      rw [mem_upArrow_singleton, comapSpace_val, comap_id]
      obtain ⟨_, _, huniq⟩ := isLocalQuantale_chainThreeNil
      exact ((huniq M'.val M'.mem).trans (huniq Mmid hMmid_max).symm).ge
    have hbot_prop : (⊥ : Order.Ideal ChainThreeNil).IsProper :=
      Order.Ideal.isProper_principal_iff.mpr bot_ne_top
    let pbot : QuantaleSpace 𝒮 := QuantaleSpace.mk ⊥ hbot_prop
    have hpbot_in : pbot ∈ upArrow 𝒮 {Mmid} :=
      closure_minimal hsub (isClosed_upArrow 𝒮 {Mmid}) (hdense pbot)
    rw [mem_upArrow_singleton] at hpbot_in
    have hmem : ChainThreeNil.mid ∈ (⊥ : Order.Ideal ChainThreeNil) :=
      hpbot_in Order.Ideal.mem_principal_self
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, le_bot_iff] at hmem
    cases hmem

end ConmapErratum

end Papers.arxiv_2308_06395

end
