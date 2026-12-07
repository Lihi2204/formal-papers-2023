module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain Theory in Constructive
   and Predicative Univalent Foundations", arXiv:2301.12405 (v8),
   https://arxiv.org/abs/2301.12405v8. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12405.IdealCompletion
public import Papers.arxiv_2301_12405.BilimitAndCompactBases

/-!
# Exponentials with Small Bases via Rounded Ideal Completions and Scott Retracts

Chapter 4, Section 4.13.3 (`mainmatter/continuous-and-algebraic.tex`, lines 2684–2796) of Tom de
Jong, *Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2301.12405v8`),
formalized under standard Lean axioms.

## Main declarations

- `conjScottHom`, `VScottRetract.vScottHom`, `EpPair.vScottHom`: Scott continuous conjugation
  `f ↦ l ∘ f ∘ r` on exponentials, lifting Scott continuous retracts and embedding-projection pairs
  from `D, E` to `VScottHom D E`.
- `FiniteJoinClosure`, `IsClosedUnderFiniteJoins`, `directifiedSmallBasis`,
  `directifiedFiniteJoinClosure`, `close_basis_under_finite_joins`: closure of small bases under
  finite joins (`b_⊥` and `∨`) and closure of any small basis on a `v`-sup-complete `v`-dcpo via
  list directification.
- `belowIdealBot`, `belowIdealJoin`, `isLUB_belowIdealJoin`, `isVSupLattice_roundedIdeal_below`:
  `v`-sup-completeness of the rounded ideal completion `RoundedIdeal (belowAbstractBasis sb)` when
  `sb` is closed under finite joins.
- `expIdealScottRetract`, `expSmallBasis`, `expStructurallyContinuous`,
  `HasUnspecifiedSmallBasis.vScottHom`, `dyadicToOmegaSmallBasis`: small bases on exponentials
  `E^D` via Scott continuous retracts of algebraic ideal completions, instantiated on the
  non-algebraic dyadic ideal completion.

## Source correspondence

- §4.13.3 (Definition "Closure under finite joins") →
  `FiniteJoinClosure`, `IsClosedUnderFiniteJoins`, `isClosedUnderFiniteJoins_iff`
- §4.13.3 (`close-basis-under-finite-joins`) → `directifiedSmallBasis`,
  `directifiedFiniteJoinClosure`, `close_basis_under_finite_joins`
- §4.13.3 (`sup-complete-ideal-completion`) → `belowIdealBot`, `belowIdealBot_le`,
  `belowIdealJoinWitness`, `belowIdealJoinSubset`, `belowIdealJoin`, `isLUB_belowIdealJoin`,
  `isVSupLattice_roundedIdeal_below`, `isVSupLattice_roundedIdeal_of_isClosedUnderFiniteJoins`
- §4.13.3 (`exponentials-with-small-bases-via-retract`) → `conjScottHom`,
  `VScottRetract.vScottHom`, `expIdealScottRetract`, `expSmallBasis`, `expStructurallyContinuous`,
  `HasUnspecifiedSmallBasis.vScottHom`, `isContinuousVdcpo_vScottHom_of_smallBasis`

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2301_12405

/-! ## Conjugation of Scott continuous maps and retracts / e-p pairs on exponentials -/

section ExponentialConjugation
universe v u₁ u₂ u₃ u₄
variable {D : Type u₁} {E : Type u₂} {D' : Type u₃} {E' : Type u₄}
  [PartialOrder D] [PartialOrder E] [PartialOrder D'] [PartialOrder E']
  [IsVdcpo.{v} D] [IsVdcpo.{v} E] [IsVdcpo.{v} D'] [IsVdcpo.{v} E']

/-- Scott continuous pre- and post-composition operator `f ↦ l ∘ f ∘ r` from `VScottHom.{v} D E`
to `VScottHom.{v} D' E'` given `r : VScottHom.{v} D' D` and `l : VScottHom.{v} E E'`. -/
def conjScottHom (r : VScottHom.{v} D' D) (l : VScottHom.{v} E E') :
    VScottHom.{v} (VScottHom.{v} D E) (VScottHom.{v} D' E') where
  toFun f := l.comp (f.comp r)
  continuous' := by
    have hm : Monotone (fun f : VScottHom.{v} D E ↦ l.comp (f.comp r)) :=
      fun _ _ hfg x ↦ l.monotone (hfg (r x))
    rw [isVdcpoContinuous_of_monotone_iff.{v} hm]; intro I α hα x
    simp only [VScottHom.comp_apply, VScottHom.dirSup_apply]
    rw [l.map_dirSup (fun i : I ↦ α i (r x)) (isDirectedFamily_apply α hα (r x))]
    exact dirSup_mono _ _ fun _ ↦ le_rfl

theorem conjScottHom_eq_comp (r : VScottHom.{v} D' D) (l : VScottHom.{v} E E')
    (f : VScottHom.{v} D E) : conjScottHom r l f = l.comp (f.comp r) := rfl

@[simp] theorem conjScottHom_apply (r : VScottHom.{v} D' D) (l : VScottHom.{v} E E')
    (f : VScottHom.{v} D E) (x : D') : conjScottHom r l f x = l (f (r x)) := rfl

@[simp] theorem conjScottHom_id :
    conjScottHom (VScottHom.id : VScottHom.{v} D D) (VScottHom.id : VScottHom.{v} E E) =
      VScottHom.id := by ext; rfl

/-- Given Scott continuous retracts `srD : VScottRetract D D'` and `srE : VScottRetract E E'`,
the exponential `VScottHom D E` is a Scott continuous retract of `VScottHom D' E'` via
`s(f) = s_E ∘ f ∘ r_D` and `r(g) = r_E ∘ g ∘ s_D`. -/
def VScottRetract.vScottHom (srD : VScottRetract.{v} D D') (srE : VScottRetract.{v} E E') :
    VScottRetract.{v} (VScottHom.{v} D E) (VScottHom.{v} D' E') where
  sec := conjScottHom srD.ret srE.sec
  ret := conjScottHom srD.sec srE.ret
  ret_sec f := VScottHom.ext fun x ↦ by simp

@[simp] theorem VScottRetract.vScottHom_sec_apply (srD : VScottRetract.{v} D D')
    (srE : VScottRetract.{v} E E') (f : VScottHom.{v} D E) (x : D') :
    (srD.vScottHom srE).sec f x = srE.sec (f (srD.ret x)) := rfl

@[simp] theorem VScottRetract.vScottHom_ret_apply (srD : VScottRetract.{v} D D')
    (srE : VScottRetract.{v} E E') (g : VScottHom.{v} D' E') (x : D) :
    (srD.vScottHom srE).ret g x = srE.ret (g (srD.sec x)) := rfl

/-- Given embedding-projection pairs `epD : EpPair D D'` and `epE : EpPair E E'`, conjugation
yields an embedding-projection pair from `VScottHom D E` to `VScottHom D' E'` with
`emb(f) = ε_E ∘ f ∘ π_D` and `proj(g) = π_E ∘ g ∘ ε_D`. -/
def EpPair.vScottHom (epD : EpPair.{v} D D') (epE : EpPair.{v} E E') :
    EpPair.{v} (VScottHom.{v} D E) (VScottHom.{v} D' E') where
  emb := conjScottHom epD.proj epE.emb
  proj := conjScottHom epD.emb epE.proj
  proj_emb f := VScottHom.ext fun x ↦ by simp
  emb_proj_le g x :=
    (epE.emb_proj_le (g (epD.emb (epD.proj x)))).trans (g.monotone (epD.emb_proj_le x))

@[simp] theorem EpPair.vScottHom_emb_apply (epD : EpPair.{v} D D') (epE : EpPair.{v} E E')
    (f : VScottHom.{v} D E) (x : D') :
    (epD.vScottHom epE).emb f x = epE.emb (f (epD.proj x)) := rfl

@[simp] theorem EpPair.vScottHom_proj_apply (epD : EpPair.{v} D D') (epE : EpPair.{v} E E')
    (g : VScottHom.{v} D' E') (x : D) :
    (epD.vScottHom epE).proj g x = epE.proj (g (epD.emb x)) := rfl
end ExponentialConjugation

/-! ## Closure of small bases under finite joins -/

section FiniteJoinClosedBasis
universe v u
variable {D : Type u} [PartialOrder D] [IsVdcpo.{v} D] [IsVSupLattice.{v} D]

/-- Data witnessing that a small basis `sb : SmallBasis.{v, u} D` on a `v`-sup-complete `v`-dcpo `D`
is closed under finite joins: a bottom code `botElem` with `sb.map botElem = vSupBot` and a binary
join operation `joinElem` on `sb.Carrier` preserved by `sb.map`. -/
structure FiniteJoinClosure (sb : SmallBasis.{v, u} D) : Type (max v u) where
  /-- Distinguished basis code representing the least element `vSupBot` of `D`. -/
  botElem : sb.Carrier
  /-- Compatibility of `botElem` with `sb.map` and `vSupBot`. -/
  map_botElem : sb.map botElem = vSupBot.{v}
  /-- Binary join operation on basis codes in `sb.Carrier`. -/
  joinElem : sb.Carrier → sb.Carrier → sb.Carrier
  /-- Preservation of binary joins by `sb.map`: `β(b ∨ c) = β(b) ∨ β(c)`. -/
  map_joinElem : ∀ b c : sb.Carrier, sb.map (joinElem b c) = vSupJoin.{v} (sb.map b) (sb.map c)

/-- Propositional predicate asserting that a small basis `sb` on `D` is closed under finite
joins. -/
def IsClosedUnderFiniteJoins (sb : SmallBasis.{v, u} D) : Prop :=
  Nonempty (FiniteJoinClosure sb)

theorem isClosedUnderFiniteJoins_def (sb : SmallBasis.{v, u} D) :
    IsClosedUnderFiniteJoins sb = Nonempty (FiniteJoinClosure sb) := rfl

theorem isClosedUnderFiniteJoins_iff {sb : SmallBasis.{v, u} D} :
    IsClosedUnderFiniteJoins sb ↔
      ∃ (bBot : sb.Carrier) (join : sb.Carrier → sb.Carrier → sb.Carrier),
        sb.map bBot = vSupBot.{v} ∧
          ∀ b c : sb.Carrier, sb.map (join b c) = vSupJoin.{v} (sb.map b) (sb.map c) :=
  ⟨fun ⟨fjc⟩ ↦ ⟨fjc.botElem, fjc.joinElem, fjc.map_botElem, fjc.map_joinElem⟩,
   fun ⟨bBot, join, hb, hj⟩ ↦ ⟨⟨bBot, hb, join, hj⟩⟩⟩

/-- Iterated finite join `b_0 ∨ ⋯ ∨ b_{n-1}` in `sb.Carrier` induced by `fjc : FiniteJoinClosure sb`
on a list `l : List sb.Carrier`. -/
def FiniteJoinClosure.foldList {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb) :
    List sb.Carrier → sb.Carrier
  | [] => fjc.botElem
  | b :: l => fjc.joinElem b (fjc.foldList l)

@[simp] theorem FiniteJoinClosure.foldList_nil {sb : SmallBasis.{v, u} D}
    (fjc : FiniteJoinClosure sb) : fjc.foldList [] = fjc.botElem := rfl

@[simp] theorem FiniteJoinClosure.foldList_cons {sb : SmallBasis.{v, u} D}
    (fjc : FiniteJoinClosure sb) (b : sb.Carrier) (l : List sb.Carrier) :
    fjc.foldList (b :: l) = fjc.joinElem b (fjc.foldList l) := rfl

/-- Applying `sb.map` to `fjc.foldList l` computes `directification sb.map l` in `D`. -/
@[simp] theorem FiniteJoinClosure.map_foldList {sb : SmallBasis.{v, u} D}
    (fjc : FiniteJoinClosure sb) :
    ∀ l : List sb.Carrier, sb.map (fjc.foldList l) = directification.{v} sb.map l
  | [] => fjc.map_botElem
  | b :: l => (fjc.map_joinElem b (fjc.foldList l)).trans
      (congrArg (vSupJoin.{v} (sb.map b)) (fjc.map_foldList l))

/-- Every rounded ideal `L` of `belowAbstractBasis sb` contains `fjc.botElem` because `L` is
inhabited and downward closed with respect to `≤_β`. -/
theorem FiniteJoinClosure.botElem_mem_ideal {sb : SmallBasis.{v, u} D}
    (fjc : FiniteJoinClosure sb) (L : RoundedIdeal.{v} (belowAbstractBasis sb)) :
    (L.subset fjc.botElem).Hold := by
  obtain ⟨c, hcL⟩ := L.nonempty_mem
  exact L.isLower hcL ((hold_belowAbstractBasis_rel sb fjc.botElem c).mpr
    (fjc.map_botElem.trans_le (vSupBot_le (sb.map c))))

/-- Every rounded ideal `L` of `belowAbstractBasis sb` is closed under `fjc.joinElem` because `L`
is semidirected and downward closed with respect to `≤_β`. -/
theorem FiniteJoinClosure.joinElem_mem_ideal {sb : SmallBasis.{v, u} D}
    (fjc : FiniteJoinClosure sb) (L : RoundedIdeal.{v} (belowAbstractBasis sb))
    {b c : sb.Carrier} (hb : (L.subset b).Hold) (hc : (L.subset c).Hold) :
    (L.subset (fjc.joinElem b c)).Hold := by
  obtain ⟨d, hdL, hbd, hcd⟩ := L.semidirected_mem hb hc
  refine L.isLower hdL ((hold_belowAbstractBasis_rel sb (fjc.joinElem b c) d).mpr ?_)
  rw [fjc.map_joinElem]
  exact vSupJoin_le ((hold_belowAbstractBasis_rel sb b d).mp hbd)
    ((hold_belowAbstractBasis_rel sb c d).mp hcd)

/-- Every rounded ideal `L` of `belowAbstractBasis sb` contains `fjc.foldList l` whenever all
elements of `l` belong to `L`. -/
theorem FiniteJoinClosure.foldList_mem_ideal {sb : SmallBasis.{v, u} D}
    (fjc : FiniteJoinClosure sb) (L : RoundedIdeal.{v} (belowAbstractBasis sb)) :
    ∀ {l : List sb.Carrier}, (∀ x ∈ l, (L.subset x).Hold) → (L.subset (fjc.foldList l)).Hold
  | [], _ => fjc.botElem_mem_ideal L
  | b :: _, hl => fjc.joinElem_mem_ideal L (hl b List.mem_cons_self)
      (fjc.foldList_mem_ideal L fun x hx ↦ hl x (List.mem_cons_of_mem b hx))

/-- Directification of a small basis `sb : SmallBasis.{v, u} D` on a `v`-sup-complete `v`-dcpo `D`
is again a small basis for `D`, with carrier `List sb.Carrier` and map `directification sb.map`,
proved via `SmallBasis.ofSubbasis` along singleton lists `b ↦ [b]`. -/
noncomputable def directifiedSmallBasis (sb : SmallBasis.{v, u} D) : SmallBasis.{v, u} D :=
  let hw : ∀ (l : List sb.Carrier) (x : D),
      SmallTypeData.{v, 0} (PLift (VWayBelow.{v} (directification.{v} sb.map l) x)) :=
    fun l x ↦ sb.smallTypeData_vWayBelow (directification.{v} sb.map l) x
  have hsing : ∀ (x : D),
      (fun w : sb.ddsetIdx x ↦ directification.{v} sb.map [w.1]) = fun w ↦ sb.map w.1 :=
    fun _ ↦ funext fun w ↦ directification_singleton sb.map w.1
  SmallBasis.ofSubbasis (directification.{v} sb.map) (fun l x ↦ (hw l x).1) (fun l x ↦ (hw l x).2)
    (fun x ↦ sb.ddsetIdx x)
    (fun x w ↦ ⟨[w.1], (hw [w.1] x).2.symm
      ⟨by rw [directification_singleton]; exact sb.vWayBelow_of_carrier w.2⟩⟩)
    (fun x ↦ by rw [hsing x]; exact sb.directed_approx x)
    (fun x ↦ by rw [hsing x]; exact sb.sup_approx x)

@[simp] theorem directifiedSmallBasis_carrier (sb : SmallBasis.{v, u} D) :
    (directifiedSmallBasis sb).Carrier = List sb.Carrier := rfl

@[simp] theorem directifiedSmallBasis_map (sb : SmallBasis.{v, u} D) :
    (directifiedSmallBasis sb).map = directification.{v} sb.map := rfl

/-- Canonical `FiniteJoinClosure` structure on `directifiedSmallBasis sb` given by `[]` and list
concatenation `++`. -/
noncomputable def directifiedFiniteJoinClosure (sb : SmallBasis.{v, u} D) :
    FiniteJoinClosure (directifiedSmallBasis sb) where
  botElem := []
  map_botElem := rfl
  joinElem := List.append
  map_joinElem := directification_append sb.map

/-- For any small basis `sb` on a `v`-sup-complete `v`-dcpo `D`, `directification sb.map` is a small
basis map and `directifiedSmallBasis sb` is closed under finite joins. -/
theorem close_basis_under_finite_joins (sb : SmallBasis.{v, u} D) :
    IsSmallBasisMap.{v} (directification.{v} sb.map) ∧
      IsClosedUnderFiniteJoins (directifiedSmallBasis sb) :=
  ⟨(directifiedSmallBasis sb).isSmallBasisMap, ⟨directifiedFiniteJoinClosure sb⟩⟩

/-! ## `v`-sup-completeness of `Idl_v(B, ≤_β)` -/

/-- Least rounded ideal `↓b_⊥ = { b ∈ B | β(b) ≤ ⊥ }` in `RoundedIdeal (belowAbstractBasis sb)`
when `sb` is closed under finite joins via `fjc`. -/
def belowIdealBot {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb) :
    RoundedIdeal.{v} (belowAbstractBasis sb) :=
  principalIdeal (belowAbstractBasis sb) fjc.botElem

/-- `belowIdealBot fjc` is below every rounded ideal `I` of `belowAbstractBasis sb`. -/
theorem belowIdealBot_le {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb)
    (I : RoundedIdeal.{v} (belowAbstractBasis sb)) : belowIdealBot fjc ≤ I :=
  principalIdeal_le_of_mem (fjc.botElem_mem_ideal I)

/-- `Type v` propositionally truncated witness type for membership of `b : sb.Carrier` in the binary
join `I ∨ J` of two rounded ideals `I, J : RoundedIdeal.{v} (belowAbstractBasis sb)`: existence of
finite lists `lI` in `I` and `lJ` in `J` with `β(b) ≤ β(foldList (lI ++ lJ))`. -/
def belowIdealJoinWitness {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb)
    (I J : RoundedIdeal.{v} (belowAbstractBasis sb)) (b : sb.Carrier) : Type v :=
  Trunc (Σ (lI lJ : List sb.Carrier),
    (∀ x : { x : sb.Carrier // x ∈ lI }, (I.subset x.1).El) ×
    (∀ y : { y : sb.Carrier // y ∈ lJ }, (J.subset y.1).El) ×
    ((belowAbstractBasis sb).rel b (fjc.foldList (lI ++ lJ))).El)

/-- Underlying `Powerset.{v, v} sb.Carrier` subset of the binary join ideal of `I` and `J`. -/
def belowIdealJoinSubset {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb)
    (I J : RoundedIdeal.{v} (belowAbstractBasis sb)) : Powerset.{v, v} sb.Carrier :=
  fun b ↦ Omega.ofSubsingleton (belowIdealJoinWitness fjc I J b)

/-- Explicit membership characterization of `belowIdealJoinSubset fjc I J`. -/
theorem hold_belowIdealJoinSubset {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb)
    (I J : RoundedIdeal.{v} (belowAbstractBasis sb)) (b : sb.Carrier) :
    (belowIdealJoinSubset fjc I J b).Hold ↔
      ∃ (lI lJ : List sb.Carrier),
        (∀ x ∈ lI, (I.subset x).Hold) ∧ (∀ y ∈ lJ, (J.subset y).Hold) ∧
          sb.map b ≤ sb.map (fjc.foldList (lI ++ lJ)) := by
  change (Omega.ofSubsingleton (belowIdealJoinWitness fjc I J b)).Hold ↔ _
  rw [Omega.hold_ofSubsingleton, belowIdealJoinWitness, nonempty_trunc_iff]
  constructor
  · rintro ⟨⟨lI, lJ, hI, hJ, hle⟩⟩
    exact ⟨lI, lJ, fun x hx ↦ (hI ⟨x, hx⟩).down.down, fun y hy ↦ (hJ ⟨y, hy⟩).down.down,
      (hold_belowAbstractBasis_rel sb b _).mp hle.down.down⟩
  · rintro ⟨lI, lJ, hI, hJ, hle⟩
    exact ⟨⟨lI, lJ, fun ⟨x, hx⟩ ↦ ULift.up ⟨hI x hx⟩, fun ⟨y, hy⟩ ↦ ULift.up ⟨hJ y hy⟩,
      ULift.up ⟨(hold_belowAbstractBasis_rel sb b _).mpr hle⟩⟩⟩

/-- Binary join `I ∨ J` of two rounded ideals in `RoundedIdeal.{v} (belowAbstractBasis sb)` when
`sb` is closed under finite joins via `fjc`. -/
def belowIdealJoin {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb)
    (I J : RoundedIdeal.{v} (belowAbstractBasis sb)) :
    RoundedIdeal.{v} (belowAbstractBasis sb) where
  subset := belowIdealJoinSubset fjc I J
  isLower {a b} hb hab := by
    obtain ⟨lI, lJ, hI, hJ, hble⟩ := (hold_belowIdealJoinSubset fjc I J b).mp hb
    exact (hold_belowIdealJoinSubset fjc I J a).mpr
      ⟨lI, lJ, hI, hJ, ((hold_belowAbstractBasis_rel sb a b).mp hab).trans hble⟩
  nonempty_mem :=
    ⟨fjc.botElem, (hold_belowIdealJoinSubset fjc I J fjc.botElem).mpr
      ⟨[], [], by simp, by simp, le_rfl⟩⟩
  semidirected_mem {a₁ a₂} h₁ h₂ := by
    obtain ⟨lI₁, lJ₁, hI₁, hJ₁, hle₁⟩ := (hold_belowIdealJoinSubset fjc I J a₁).mp h₁
    obtain ⟨lI₂, lJ₂, hI₂, hJ₂, hle₂⟩ := (hold_belowIdealJoinSubset fjc I J a₂).mp h₂
    let lI := lI₁ ++ lI₂
    let lJ := lJ₁ ++ lJ₂
    let c := fjc.foldList (lI ++ lJ)
    have hc : (belowIdealJoinSubset fjc I J c).Hold :=
      (hold_belowIdealJoinSubset fjc I J c).mpr
        ⟨lI, lJ, fun x hx ↦ (List.mem_append.mp hx).elim (hI₁ x) (hI₂ x),
          fun y hy ↦ (List.mem_append.mp hy).elim (hJ₁ y) (hJ₂ y), le_rfl⟩
    have hsub₁ : lI₁ ++ lJ₁ ⊆ lI ++ lJ := fun x hx ↦
      (List.mem_append.mp hx).elim
        (fun h ↦ List.mem_append_left lJ (List.mem_append_left lI₂ h))
        (fun h ↦ List.mem_append_right lI (List.mem_append_left lJ₂ h))
    have hsub₂ : lI₂ ++ lJ₂ ⊆ lI ++ lJ := fun x hx ↦
      (List.mem_append.mp hx).elim
        (fun h ↦ List.mem_append_left lJ (List.mem_append_right lI₁ h))
        (fun h ↦ List.mem_append_right lI (List.mem_append_right lJ₁ h))
    refine ⟨c, hc, (hold_belowAbstractBasis_rel sb a₁ c).mpr ?_,
      (hold_belowAbstractBasis_rel sb a₂ c).mpr ?_⟩
    · calc sb.map a₁ ≤ sb.map (fjc.foldList (lI₁ ++ lJ₁)) := hle₁
        _ = directification.{v} sb.map (lI₁ ++ lJ₁) := fjc.map_foldList _
        _ ≤ directification.{v} sb.map (lI ++ lJ) := directification_mono_sublist hsub₁
        _ = sb.map c := (fjc.map_foldList _).symm
    · calc sb.map a₂ ≤ sb.map (fjc.foldList (lI₂ ++ lJ₂)) := hle₂
        _ = directification.{v} sb.map (lI₂ ++ lJ₂) := fjc.map_foldList _
        _ ≤ directification.{v} sb.map (lI ++ lJ) := directification_mono_sublist hsub₂
        _ = sb.map c := (fjc.map_foldList _).symm

/-- `belowIdealJoin fjc I J` is the least upper bound of `{I, J}` in
`RoundedIdeal.{v} (belowAbstractBasis sb)`. -/
theorem isLUB_belowIdealJoin {sb : SmallBasis.{v, u} D} (fjc : FiniteJoinClosure sb)
    (I J : RoundedIdeal.{v} (belowAbstractBasis sb)) :
    IsLUB {I, J} (belowIdealJoin fjc I J) := by
  refine ⟨?_, fun L hL b hb ↦ ?_⟩
  · rintro K (rfl | rfl) b hb
    · refine (hold_belowIdealJoinSubset fjc K J b).mpr ⟨[b], [], ?_, by simp, ?_⟩
      · intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hb
      · exact ((fjc.map_foldList [b]).trans (directification_singleton sb.map b)).symm.le
    · refine (hold_belowIdealJoinSubset fjc I K b).mpr ⟨[], [b], by simp, ?_, ?_⟩
      · intro y hy; rcases List.mem_singleton.mp hy with rfl; exact hb
      · exact ((fjc.map_foldList [b]).trans (directification_singleton sb.map b)).symm.le
  · have hIL : I ≤ L := hL (Set.mem_insert I {J})
    have hJL : J ≤ L := hL (Set.mem_insert_of_mem I (Set.mem_singleton J))
    obtain ⟨lI, lJ, hI, hJ, hble⟩ := (hold_belowIdealJoinSubset fjc I J b).mp hb
    have hmemL : (L.subset (fjc.foldList (lI ++ lJ))).Hold :=
      fjc.foldList_mem_ideal L fun x hx ↦
        (List.mem_append.mp hx).elim (fun h ↦ hIL x (hI x h)) (fun h ↦ hJL x (hJ x h))
    exact L.isLower hmemL ((hold_belowAbstractBasis_rel sb b _).mpr hble)

/-- If `D` is a `v`-sup-complete `v`-dcpo and `sb : SmallBasis.{v, u} D` is closed under finite
joins via `fjc`, then `RoundedIdeal.{v} (belowAbstractBasis sb)` is `v`-sup-complete. -/
theorem isVSupLattice_roundedIdeal_below {sb : SmallBasis.{v, u} D}
    (fjc : FiniteJoinClosure sb) :
    IsVSupLattice.{v, v + 1} (RoundedIdeal.{v} (belowAbstractBasis sb)) :=
  isVSupLattice_of_finJoins (belowIdealBot fjc) (belowIdealBot_le fjc)
    (belowIdealJoin fjc) (isLUB_belowIdealJoin fjc)

/-- Propositional formulation of `isVSupLattice_roundedIdeal_below` from
`IsClosedUnderFiniteJoins sb`. -/
theorem isVSupLattice_roundedIdeal_of_isClosedUnderFiniteJoins {sb : SmallBasis.{v, u} D}
    (h : IsClosedUnderFiniteJoins sb) :
    IsVSupLattice.{v, v + 1} (RoundedIdeal.{v} (belowAbstractBasis sb)) :=
  let ⟨fjc⟩ := h; isVSupLattice_roundedIdeal_below fjc
end FiniteJoinClosedBasis

/-! ## Exponentials with small bases -/

section ExponentialSmallBasis
universe v u₁ u₂
variable {D : Type u₁} {E : Type u₂} [PartialOrder D] [PartialOrder E]
  [IsVdcpo.{v} D] [IsVdcpo.{v} E] [IsVSupLattice.{v} E]

/-- Canonical Scott continuous retract exhibiting `VScottHom.{v} D E` as a retract of the algebraic
exponential `VScottHom.{v} (RoundedIdeal (belowAbstractBasis sbD))
(RoundedIdeal (belowAbstractBasis (directifiedSmallBasis sbE)))`. -/
noncomputable def expIdealScottRetract (sbD : SmallBasis.{v, u₁} D) (sbE : SmallBasis.{v, u₂} E) :
    VScottRetract.{v} (VScottHom.{v} D E)
      (VScottHom.{v} (RoundedIdeal.{v} (belowAbstractBasis sbD))
        (RoundedIdeal.{v} (belowAbstractBasis (directifiedSmallBasis sbE)))) :=
  (idlBelowScottRetract sbD).vScottHom (idlBelowScottRetract (directifiedSmallBasis sbE))

/-- If `D` and `E` are `v`-dcpos equipped with specified small bases `sbD` and `sbE` and `E` is
`v`-sup-complete, then the exponential `VScottHom.{v} D E` has a specified small basis obtained by
retracting the small compact basis on the exponential of their algebraic ideal completions. -/
noncomputable def expSmallBasis (sbD : SmallBasis.{v, u₁} D) (sbE : SmallBasis.{v, u₂} E) :
    SmallBasis.{v, max u₁ u₂} (VScottHom.{v} D E) :=
  let sbE' := directifiedSmallBasis sbE
  let fjcE := directifiedFiniteJoinClosure sbE
  let scbD' := idlSmallCompactBasis (belowAbstractBasis sbD) (refl_belowAbstractBasis sbD)
  let scbE' := idlSmallCompactBasis (belowAbstractBasis sbE') (refl_belowAbstractBasis sbE')
  let _ : IsVSupLattice.{v, v + 1} (RoundedIdeal.{v} (belowAbstractBasis sbE')) :=
    isVSupLattice_roundedIdeal_below fjcE
  ((expSmallCompactBasis scbD' scbE').toSmallBasis).retract (expIdealScottRetract sbD sbE)

/-- Structural continuity of `VScottHom.{v} D E` induced by `expSmallBasis sbD sbE` when `E` is
`v`-sup-complete. -/
noncomputable def expStructurallyContinuous (sbD : SmallBasis.{v, u₁} D)
    (sbE : SmallBasis.{v, u₂} E) : StructurallyContinuous.{v, max u₁ u₂} (VScottHom.{v} D E) :=
  (expSmallBasis sbD sbE).toStructurallyContinuous

/-- Closure of `HasUnspecifiedSmallBasis` under exponentials `VScottHom.{v} D E` when `E` is
`v`-sup-complete, proved constructively via `Trunc.bind` and `Trunc.map`. -/
theorem HasUnspecifiedSmallBasis.vScottHom
    (hD : HasUnspecifiedSmallBasis.{v, u₁} D) (hE : HasUnspecifiedSmallBasis.{v, u₂} E) :
    HasUnspecifiedSmallBasis.{v, max u₁ u₂} (VScottHom.{v} D E) :=
  let ⟨tD⟩ := hD; let ⟨tE⟩ := hE
  ⟨tD.bind fun sbD ↦ tE.map fun sbE ↦ expSmallBasis sbD sbE⟩

/-- Continuity of `VScottHom.{v} D E` whenever `D` and `E` have unspecified small bases and `E` is
`v`-sup-complete. -/
theorem isContinuousVdcpo_vScottHom_of_smallBasis
    (hD : HasUnspecifiedSmallBasis.{v, u₁} D) (hE : HasUnspecifiedSmallBasis.{v, u₂} E) :
    IsContinuousVdcpo.{v, max u₁ u₂} (VScottHom.{v} D E) :=
  (hD.vScottHom hE).isContinuousVdcpo
end ExponentialSmallBasis

/-! ## Non-degenerate instantiation on a strictly continuous (non-algebraic) domain -/

/-- Concrete specified small basis on `VScottHom.{0} (RoundedIdeal.{0} dyadicAbstractBasis)
Omega.{0}`, whose domain `RoundedIdeal.{0} dyadicAbstractBasis` is continuous with zero compact
elements (`not_isAlgebraicVdcpo_dyadicIdeal`) so `expSmallCompactBasis` does not apply. -/
noncomputable def dyadicToOmegaSmallBasis :
    SmallBasis.{0, 1} (VScottHom.{0} (RoundedIdeal.{0} dyadicAbstractBasis) Omega.{0}) :=
  expSmallBasis dyadicIdealSmallBasis omegaSmallCompactBasis.toSmallBasis

/-- Continuity of the Scott-open predicate exponential on `RoundedIdeal.{0} dyadicAbstractBasis`. -/
theorem isContinuousVdcpo_dyadicToOmega :
    IsContinuousVdcpo.{0, 1} (VScottHom.{0} (RoundedIdeal.{0} dyadicAbstractBasis) Omega.{0}) :=
  dyadicToOmegaSmallBasis.toStructurallyContinuous.isContinuousVdcpo

end Papers.arxiv_2301_12405
