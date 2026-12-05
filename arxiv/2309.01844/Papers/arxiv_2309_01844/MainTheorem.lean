module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Computability.TuringDegree.CEDegree
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2309_01844.Defs
public import Papers.arxiv_2309_01844.InvariantFactorSearch
public import Papers.arxiv_2309_01844.MainCancelLoop
public import Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Papers.arxiv_2309_01844.ErrataChecks
import Papers.arxiv_2309_01844.FiniteCyclicCancellation
import Papers.arxiv_2309_01844.RankLowerBound
import TauCeti.Computability.RecursiveIn

/-!
# Main Uniform Cancellation Theorem and Exact $\mathbf{0}'$ Turing Degree

Assembles the $\mathbf{0}'$-computable invariant-factor decomposition
(`invariantFactorGenerators`) and inductive cyclic-peeling loop (`mainCancelIter`) into the
uniform $\mathbf{0}'$-computable Walker cancellation operator `mainCancelFun`, proving Theorem 2.6,
Deveau's non-uniform cancellation theorem (Theorem 1.2 Part 1), the exact Turing degree
$\mathbf{0}'$ (`TuringDegree.halting`) characterization, Theorem 1.3, and joint non-vacuity
witnesses on the mixed computable abelian group $\mathbb{Z}_2 \times \mathbb{Z}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2309_01844.mainCancelFun`, `Papers.arxiv_2309_01844.mainCancelFun_def`,
  `Papers.arxiv_2309_01844.recursiveIn_zeroJump_mainCancelFun`: $\mathbf{0}'$-partial recursive
  uniform cancellation operator $F(e, a, b, g, h, r)$ combining Lemma 2.5 and the $(k + r)$-step
  cyclic-peeling loop.
- `Papers.arxiv_2309_01844.main_theorem_part_1`: Theorem 2.6,
  correctness of `mainCancelFun (e, a, b, g, h, r)` on valid rank-annotated instances.
- `Papers.arxiv_2309_01844.deveau_nonuniform_cancellation`: Deveau's non-uniform cancellation
  theorem (Theorem 1.2 Part 1).
- `Papers.arxiv_2309_01844.mainCancelFun_turingEquivalent_zeroJump`,
  `Papers.arxiv_2309_01844.mainCancelFun_turingDegree_eq_halting`: exact Turing equivalence
  with $\emptyset'$ and equality `TuringDegree.ofPFun (pfunOracle mainCancelFun) =
  TuringDegree.halting`.
- `Papers.arxiv_2309_01844.main_theorem`: Theorem 1.3, combining the
  $\mathbf{0}'$-upper bound (Theorem 2.6) with the $\emptyset'$-lower bound for both partial and
  total uniform cancellation operators.
- `Papers.arxiv_2309_01844.exists_nonvacuous_main_theorem_part_1_witness`: joint non-vacuity
  witness instantiating `main_theorem_part_1` and `deveau_nonuniform_cancellation` on both a
  rank-$0$ torsion instance and a rank-$1$ infinite cyclic instance inside the mixed computable
  group $\mathbb{Z}_2 \times \mathbb{Z}$.

## Source correspondence

- Theorem 1.2 Part 1 (Deveau's non-uniform effective cancellation):
  `Draft2.tex`, lines 108–115 (`arXiv:2309.01844`).
- Theorem 1.3:
  `Draft2.tex`, lines 135–142 and 571–582 (`arXiv:2309.01844`).
- Theorem 2.6:
  `Draft2.tex`, lines 411–426 (`arXiv:2309.01844`).

## Source notes and errata

- At `Draft2.tex`, line 412 (statement of Theorem 2.6, ), the source
  contains a stray `,i` typographical error in `\varphi_{F(e,a,b,g,h,r,i)}`, whereas the preamble
  of the same sentence, Theorem 1.3 (`Draft2.tex`, lines 139 and 575), and the proof
  (`Draft2.tex`, line 416) all specify the 6-argument function $F(e,a,b,g,h,r)$.
- No mathematical errata beyond those already documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### $\mathbf{0}'$-computable uniform cancellation operator `mainCancelFun` -/

/-- Uniform $\mathbf{0}'$-computable cancellation operator $F(e, a, b, g, h, r)$ for Theorem 2.6:
computes invariant-factor generators `(afA, qsA, freeA)` for $A$ and `(afB, qsB, freeB)` for $B$
via `invariantFactorGenerators`, then executes `mainCancelIter` for `afA.length + freeA.length`
peeling steps starting from `idGroupIsoIndex`. -/
noncomputable def mainCancelFun (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Part ℕ :=
  let e := q.1
  let a := q.2.1
  let b := q.2.2.1
  let g := q.2.2.2.1
  let h := q.2.2.2.2.1
  let r := q.2.2.2.2.2
  (invariantFactorGenerators (e, a, r)).bind fun resA ↦
    (invariantFactorGenerators (e, b, r)).bind fun resB ↦
      (mainCancelIter (((e, g, h), (resA.1 ++ resA.2.2, resB.1 ++ resB.2.2), idGroupIsoIndex),
        resA.1.length + resA.2.2.length)).map fun st ↦ st.2.2

/-- Definitional unfolding of `mainCancelFun`. -/
theorem mainCancelFun_def (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    mainCancelFun q =
      (invariantFactorGenerators (q.1, q.2.1, q.2.2.2.2.2)).bind fun resA ↦
        (invariantFactorGenerators (q.1, q.2.2.1, q.2.2.2.2.2)).bind fun resB ↦
          (mainCancelIter (((q.1, q.2.2.2.1, q.2.2.2.2.1),
            (resA.1 ++ resA.2.2, resB.1 ++ resB.2.2), idGroupIsoIndex),
            resA.1.length + resA.2.2.length)).map fun st ↦ st.2.2 := by
  rfl

private theorem recursiveIn_bind_ctx {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α × β →. γ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ (f a).bind fun b ↦ g (a, b)) := by
  have hp : RecursiveIn O (fun a ↦ (f a).map fun b ↦ (a, b)) := by
    change Nat.RecursiveIn O fun n ↦
      (decode (α := α) n : Part α).bind fun a ↦ Part.map encode ((f a).map fun b ↦ (a, b))
    have hid₀ : Nat.RecursiveIn O fun n ↦
        (decode (α := α) n : Part α).bind fun a ↦ Part.map encode (Part.some a) :=
      (Computable.id (α := α)).recursiveIn
    have hid : Nat.RecursiveIn O fun n ↦ (decode (α := α) n : Part α).map encode :=
      hid₀.of_eq fun n ↦ by
        cases decode (α := α) n with
        | none => simp
        | some a => simp [Part.bind_some_eq_map]
    have hf' : Nat.RecursiveIn O fun n ↦
        (decode (α := α) n : Part α).bind fun a ↦ (f a).map encode := hf
    refine (Nat.RecursiveIn.pair hid hf').of_eq fun n ↦ ?_
    cases decode (α := α) n with
    | none => simp [Seq.seq]
    | some a =>
      simp only [Part.coe_some, Part.map_some, Part.bind_some, Seq.seq, Functor.map]
      ext k
      rw [Part.mem_map_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hy
        exact ⟨(a, b), Part.mem_map (fun b ↦ (a, b)) hb, by simp [encode_prod_val]⟩
      · rintro ⟨p, hp', rfl⟩
        obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hp'
        exact ⟨encode b, Part.mem_map encode hb, by simp [encode_prod_val]⟩
  refine (RecursiveIn.bind hp hg).of_eq fun a ↦ Part.ext fun z ↦ ?_
  constructor
  · intro hz
    obtain ⟨p, hp', hzp⟩ := Part.mem_bind_iff.mp hz
    obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).mp hp'
    exact Part.mem_bind hb hzp
  · intro hz
    obtain ⟨b, hb, hzb⟩ := Part.mem_bind_iff.mp hz
    exact Part.mem_bind (Part.mem_map (fun b ↦ (a, b)) hb) hzb

private abbrev McIn := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev InvRes := List ℕ × List ℕ × List ℕ

private def mcInE (q : McIn) : ℕ := q.1
private def mcInA (q : McIn) : ℕ := q.2.1
private def mcInB (q : McIn) : ℕ := q.2.2.1
private def mcInG (q : McIn) : ℕ := q.2.2.2.1
private def mcInH (q : McIn) : ℕ := q.2.2.2.2.1
private def mcInR (q : McIn) : ℕ := q.2.2.2.2.2

private theorem comp_mcInE : Computable mcInE := Computable.fst
private theorem comp_mcInA : Computable mcInA := Computable.fst.comp Computable.snd
private theorem comp_mcInB : Computable mcInB :=
  Computable.fst.comp (Computable.snd.comp Computable.snd)
private theorem comp_mcInG : Computable mcInG :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
private theorem comp_mcInH : Computable mcInH :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp Computable.snd)))
private theorem comp_mcInR : Computable mcInR :=
  Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp Computable.snd)))

/-- `mainCancelFun` is partial recursive in $\mathbf{0}'$. -/
theorem recursiveIn_zeroJump_mainCancelFun :
    RecursiveIn {(∅ : Set ℕ).jump.oracle} mainCancelFun := by
  let O : Set (ℕ →. ℕ) := {(∅ : Set ℕ).jump.oracle}
  have hA : RecursiveIn O (fun q : McIn ↦
      invariantFactorGenerators (mcInE q, mcInA q, mcInR q)) :=
    (RecursiveIn.bind (comp_mcInE.pair (comp_mcInA.pair comp_mcInR)).computableIn.recursiveIn
      recursiveIn_zeroJump_invariantFactorGenerators).of_eq fun _ ↦ Part.bind_some _ _
  have hB : RecursiveIn O (fun p : McIn × InvRes ↦
      invariantFactorGenerators (mcInE p.1, mcInB p.1, mcInR p.1)) :=
    (RecursiveIn.bind
      (((comp_mcInE.comp Computable.fst).pair
        ((comp_mcInB.comp Computable.fst).pair (comp_mcInR.comp Computable.fst)))
        |>.computableIn.recursiveIn)
      recursiveIn_zeroJump_invariantFactorGenerators).of_eq fun _ ↦ Part.bind_some _ _
  let Q := (McIn × InvRes) × InvRes
  have hqE : Computable (fun q : Q ↦ mcInE q.1.1) :=
    comp_mcInE.comp (Computable.fst.comp Computable.fst)
  have hqG : Computable (fun q : Q ↦ mcInG q.1.1) :=
    comp_mcInG.comp (Computable.fst.comp Computable.fst)
  have hqH : Computable (fun q : Q ↦ mcInH q.1.1) :=
    comp_mcInH.comp (Computable.fst.comp Computable.fst)
  have hqAfA : Computable (fun q : Q ↦ q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hqFreeA : Computable (fun q : Q ↦ q.1.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hqAfB : Computable (fun q : Q ↦ q.2.1) :=
    Computable.fst.comp Computable.snd
  have hqFreeB : Computable (fun q : Q ↦ q.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hAs : Computable (fun q : Q ↦ q.1.2.1 ++ q.1.2.2.2) :=
    Computable.list_append.comp hqAfA hqFreeA
  have hBs : Computable (fun q : Q ↦ q.2.1 ++ q.2.2.2) :=
    Computable.list_append.comp hqAfB hqFreeB
  have hN : Computable (fun q : Q ↦ q.1.2.1.length + q.1.2.2.2.length) :=
    Primrec.nat_add.to_comp.comp
      (Computable.list_length.comp hqAfA) (Computable.list_length.comp hqFreeA)
  have hIterArg : Computable (fun q : Q ↦
      (((mcInE q.1.1, mcInG q.1.1, mcInH q.1.1),
        (q.1.2.1 ++ q.1.2.2.2, q.2.1 ++ q.2.2.2), idGroupIsoIndex),
        q.1.2.1.length + q.1.2.2.2.length)) :=
    ((hqE.pair (hqG.pair hqH)).pair ((hAs.pair hBs).pair (Computable.const idGroupIsoIndex))).pair
      hN
  have hIter : RecursiveIn O (fun q : Q ↦
      mainCancelIter (((mcInE q.1.1, mcInG q.1.1, mcInH q.1.1),
        (q.1.2.1 ++ q.1.2.2.2, q.2.1 ++ q.2.2.2), idGroupIsoIndex),
        q.1.2.1.length + q.1.2.2.2.length)) :=
    (RecursiveIn.bind hIterArg.computableIn.recursiveIn recursiveIn_zeroJump_mainCancelIter).of_eq
      fun _ ↦ Part.bind_some _ _
  have hOut : Computable (fun p : Q × MainCancelState ↦ p.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hIterMap : RecursiveIn O (fun q : Q ↦
      (mainCancelIter (((mcInE q.1.1, mcInG q.1.1, mcInH q.1.1),
        (q.1.2.1 ++ q.1.2.2.2, q.2.1 ++ q.2.2.2), idGroupIsoIndex),
        q.1.2.1.length + q.1.2.2.2.length)).map fun st ↦ st.2.2) :=
    (recursiveIn_bind_ctx hIter hOut.computableIn.recursiveIn).of_eq
      fun _ ↦ Part.bind_some_eq_map _ _
  exact (recursiveIn_bind_ctx hA (recursiveIn_bind_ctx hB hIterMap)).of_eq fun _ ↦ rfl

attribute [local irreducible] mainCancelFun

/-! ### Correctness of `mainCancelFun` (Theorem 2.6 and Theorem 1.2 Part 1) -/

private theorem isOfFinAddOrder_map_hom {A B : Type*} [AddMonoid A] [AddMonoid B]
    (f : A →+ B) {x : A} (hx : IsOfFinAddOrder x) : IsOfFinAddOrder (f x) := by
  rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hx with ⟨n, hn, hnx⟩
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩

private noncomputable def zmultiplesAddEquivOfAddOrderOf {E : Type*} [AddCommGroup E] {x y : E}
    (hord : addOrderOf x = addOrderOf y) :
    AddSubgroup.zmultiples x ≃+ AddSubgroup.zmultiples y := by
  let x' : AddSubgroup.zmultiples x := ⟨x, AddSubgroup.mem_zmultiples x⟩
  let y' : AddSubgroup.zmultiples y := ⟨y, AddSubgroup.mem_zmultiples y⟩
  have hx' : ∀ z : AddSubgroup.zmultiples x, z ∈ AddSubgroup.zmultiples x' := fun z ↦ by
    rcases AddSubgroup.mem_zmultiples_iff.mp z.2 with ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  have hy' : ∀ z : AddSubgroup.zmultiples y, z ∈ AddSubgroup.zmultiples y' := fun z ↦ by
    rcases AddSubgroup.mem_zmultiples_iff.mp z.2 with ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  have hord' : addOrderOf x' = addOrderOf y' := by
    rw [AddSubgroup.addOrderOf_mk, AddSubgroup.addOrderOf_mk, hord]
  exact addEquivOfAddOrderOfEq hx' hy' hord'

private theorem map_val_ofFn_append {e a r : ℕ} {he : IsCompAbelianGroupIndex e}
    (ha : IsCompSubgroupIndex he a) {af free : List ℕ} (hfree_len : free.length = r)
    (haf_a : ∀ x ∈ af, x ∈ compSet a) (hfree_a : ∀ x ∈ free, x ∈ compSet a) :
    (List.ofFn (fun i : Fin af.length ↦ (compSubgroupElem he ha af[i.1]).1) ++
      List.ofFn (fun j : Fin r ↦ (compSubgroupElem he ha (free[j.1]?.getD 0)).1)).map
      CompGroup.val = af ++ free := by
  refine List.ext_getElem (by simp [hfree_len]) fun i hi1 _ ↦ ?_
  have hi : i < af.length + r := by simpa using hi1
  rw [List.getElem_map]
  by_cases hlt : i < af.length
  · rw [List.getElem_append_left hlt]
    have hl : i < (List.ofFn fun k : Fin af.length ↦
        (compSubgroupElem he ha af[k.1]).1).length := by simp [hlt]
    rw [List.getElem_append_left hl, List.getElem_ofFn]
    exact compSubgroupElem_val (haf_a _ (List.getElem_mem hlt))
  · have hj : i - af.length < r := by omega
    have hj_free : i - af.length < free.length := hfree_len ▸ hj
    have hl : (List.ofFn fun k : Fin af.length ↦
        (compSubgroupElem he ha af[k.1]).1).length ≤ i := by rw [List.length_ofFn]; omega
    have hge : af.length ≤ i := by omega
    rw [List.getElem_append_right hl, List.getElem_append_right hge]
    simp only [List.length_ofFn, List.getElem_ofFn, List.getElem?_eq_getElem hj_free,
      Option.getD_some]
    exact compSubgroupElem_val (hfree_a _ (List.getElem_mem hj_free))

/-- Theorem 2.6 (, `Draft2.tex` lines 411–426): given computable
abelian group index `e`, computable subgroup indices `a, b, g, h` with
$E = A \oplus G = B \oplus H$, $A \simeq_+ B$ finitely generated of rank `r`,
`mainCancelFun (e, a, b, g, h, r)` converges to an index `idx` computing an additive group
isomorphism `compSubgroup he hg ≃+ compSubgroup he hh`. -/
theorem main_theorem_part_1 {e a b g h r : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hAB : Nonempty (compSubgroup he ha ≃+ compSubgroup he hb))
    (hA_fg : AddGroup.FG (compSubgroup he ha))
    (hr : Module.finrank ℤ (compSubgroup he ha) = r) :
    ∃ idx ∈ mainCancelFun (e, a, b, g, h, r), IsGroupIsoIndex he hg hh idx := by
  obtain ⟨eAB⟩ := hAB
  let _ : AddGroup.FG (compSubgroup he ha) := hA_fg
  have hB_fg : AddGroup.FG (compSubgroup he hb) :=
    AddGroup.fg_of_surjective (f := eAB.toAddMonoidHom) eAB.surjective
  have hrB : Module.finrank ℤ (compSubgroup he hb) = r := by
    rw [← eAB.toIntLinearEquiv.finrank_eq, hr]
  obtain ⟨afA, qsA, freeA, hmemA, hlenA, hfreeA_len, hafA_a, hfreeA_a, _, hqsA_eq, hordA,
      hfreeA_nontor, hintA⟩ := cyclic_decomposition_of_compSubgroup he ha hr
  obtain ⟨afB, qsB, freeB, hmemB, hlenB, hfreeB_len, hafB_a, hfreeB_a, _, hqsB_eq, hordB,
      hfreeB_nontor, hintB⟩ := cyclic_decomposition_of_compSubgroup he hb hrB
  let _ : Finite (AddCommGroup.torsion (compSubgroup he ha)) :=
    finite_torsion_of_fg (compSubgroup he ha)
  let _ : Finite (AddCommGroup.torsion (compSubgroup he hb)) :=
    finite_torsion_of_fg (compSubgroup he hb)
  let eTor :
      AddCommGroup.torsion (compSubgroup he ha) ≃+
        AddCommGroup.torsion (compSubgroup he hb) :=
    { toFun := fun t ↦ ⟨eAB t.1, isOfFinAddOrder_map_hom eAB.toAddMonoidHom t.2⟩
      invFun := fun t ↦ ⟨eAB.symm t.1, isOfFinAddOrder_map_hom eAB.symm.toAddMonoidHom t.2⟩
      left_inv := fun t ↦ Subtype.ext (eAB.left_inv t.1)
      right_inv := fun t ↦ Subtype.ext (eAB.right_inv t.1)
      map_add' := fun t₁ t₂ ↦ Subtype.ext (eAB.map_add t₁.1 t₂.1) }
  have hqs_eq : qsA = qsB := by
    rw [hqsA_eq, hqsB_eq]
    exact AddCommGroup.invariantFactors_congr eTor
  have hlen_af : afA.length = afB.length := by
    rw [hlenA, hlenB, hqs_eq]
  let as : List (CompGroup he) :=
    List.ofFn (fun i : Fin afA.length ↦ (compSubgroupElem he ha afA[i.1]).1) ++
    List.ofFn (fun j : Fin r ↦ (compSubgroupElem he ha (freeA[j.1]?.getD 0)).1)
  let bs : List (CompGroup he) :=
    List.ofFn (fun i : Fin afB.length ↦ (compSubgroupElem he hb afB[i.1]).1) ++
    List.ofFn (fun j : Fin r ↦ (compSubgroupElem he hb (freeB[j.1]?.getD 0)).1)
  have has_len : as.length = afA.length + r := by simp [as]
  have hbs_len : bs.length = afA.length + r := by simp [bs, hlen_af]
  have has_map : as.map CompGroup.val = afA ++ freeA :=
    map_val_ofFn_append ha hfreeA_len hafA_a hfreeA_a
  have hbs_map : bs.map CompGroup.val = afB ++ freeB :=
    map_val_ofFn_append hb hfreeB_len hafB_a hfreeB_a
  have hIntA : IsInternalListTail as (compSubgroup he hg) ⊤ :=
    isInternalListTail_of_isInternal_append hAG _ _ hintA
  have hIntB : IsInternalListTail bs (compSubgroup he hh) ⊤ :=
    isInternalListTail_of_isInternal_append hBH _ _ hintB
  have hIso : ∀ (i : ℕ) (hi : i < afA.length + r),
      Nonempty (AddSubgroup.zmultiples (as[i]'(has_len ▸ hi)) ≃+
        AddSubgroup.zmultiples (bs[i]'(hbs_len ▸ hi))) := by
    intro i hi
    refine ⟨zmultiplesAddEquivOfAddOrderOf ?_⟩
    by_cases hlt : i < afA.length
    · have hltB : i < afB.length := hlen_af ▸ hlt
      have has_l : i < (List.ofFn fun k : Fin afA.length ↦
          (compSubgroupElem he ha afA[k.1]).1).length := by simp [hlt]
      have hbs_l : i < (List.ofFn fun k : Fin afB.length ↦
          (compSubgroupElem he hb afB[k.1]).1).length := by simp [hltB]
      have ha_eq : as[i]'(has_len ▸ hi) = (compSubgroupElem he ha afA[i]).1 := by
        dsimp only [as]; rw [List.getElem_append_left has_l, List.getElem_ofFn]
      have hb_eq : bs[i]'(hbs_len ▸ hi) = (compSubgroupElem he hb afB[i]).1 := by
        dsimp only [bs]; rw [List.getElem_append_left hbs_l, List.getElem_ofFn]
      have hordA_i : addOrderOf (as[i]'(has_len ▸ hi)) = qsA[i]'(hlenA ▸ hlt) := by
        rw [ha_eq, ← AddSubgroup.addOrderOf_mk (compSubgroupElem he ha afA[i]).1
          (compSubgroupElem he ha afA[i]).2]
        have h1 := hordA ⟨i, hlenA ▸ hlt⟩
        rwa [List.getElem?_eq_getElem hlt, Option.getD_some] at h1
      have hordB_i : addOrderOf (bs[i]'(hbs_len ▸ hi)) = qsB[i]'(hlenB ▸ hltB) := by
        rw [hb_eq, ← AddSubgroup.addOrderOf_mk (compSubgroupElem he hb afB[i]).1
          (compSubgroupElem he hb afB[i]).2]
        have h1 := hordB ⟨i, hlenB ▸ hltB⟩
        rwa [List.getElem?_eq_getElem hltB, Option.getD_some] at h1
      rw [hordA_i, hordB_i]
      simp [hqs_eq]
    · have hj : i - afA.length < r := by omega
      have has_l : (List.ofFn fun k : Fin afA.length ↦
          (compSubgroupElem he ha afA[k.1]).1).length ≤ i := by rw [List.length_ofFn]; omega
      have hbs_l : (List.ofFn fun k : Fin afB.length ↦
          (compSubgroupElem he hb afB[k.1]).1).length ≤ i := by
        rw [List.length_ofFn, ← hlen_af]; omega
      have ha_eq : as[i]'(has_len ▸ hi) =
          (compSubgroupElem he ha (freeA[i - afA.length]?.getD 0)).1 := by
        dsimp only [as]; rw [List.getElem_append_right has_l]
        simp only [List.length_ofFn, List.getElem_ofFn]
      have hb_eq : bs[i]'(hbs_len ▸ hi) =
          (compSubgroupElem he hb (freeB[i - afB.length]?.getD 0)).1 := by
        dsimp only [bs]; rw [List.getElem_append_right hbs_l]
        simp only [List.length_ofFn, List.getElem_ofFn]
      have hordA_i : addOrderOf (as[i]'(has_len ▸ hi)) = 0 := by
        rw [ha_eq, ← AddSubgroup.addOrderOf_mk _ (compSubgroupElem he ha _).2,
          addOrderOf_eq_zero_iff]
        exact hfreeA_nontor ⟨i - afA.length, hj⟩
      have hordB_i : addOrderOf (bs[i]'(hbs_len ▸ hi)) = 0 := by
        rw [hb_eq, ← AddSubgroup.addOrderOf_mk _ (compSubgroupElem he hb _).2,
          addOrderOf_eq_zero_iff]
        exact hfreeB_nontor ⟨i - afB.length, hlen_af ▸ hj⟩
      exact hordA_i.trans hordB_i.symm
  obtain ⟨st, hst_mem, hst_iso⟩ := isGroupIsoIndex_mainCancelIter he hg hh (afA.length + r) he
    hg hh as bs has_len hbs_len hIntA hIntB hIso idGroupIsoIndex (AddEquiv.refl _)
    (fun x ↦ evalCode_idGroupIsoIndex x.1.val) (AddEquiv.refl _) (fun _ ↦ rfl)
  rw [has_map, hbs_map, ← hfreeA_len] at hst_mem
  refine ⟨st.2.2, ?_, hst_iso⟩
  rw [mainCancelFun_def]
  exact Part.mem_bind hmemA (Part.mem_bind hmemB (Part.mem_map _ hst_mem))

/-- Deveau's non-uniform effective cancellation theorem (Theorem 1.2 Part 1, `Draft2.tex` line
109): if $\mathcal{G}_e = A \oplus G = B \oplus H$ with $A \simeq_+ B$ finitely generated, then
there exists an index of a computable isomorphism `compSubgroup he hg ≃+ compSubgroup he hh`. -/
theorem deveau_nonuniform_cancellation {e a b g h : ℕ} (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hAB : Nonempty (compSubgroup he ha ≃+ compSubgroup he hb))
    (hA_fg : AddGroup.FG (compSubgroup he ha)) :
    ∃ idx : ℕ, IsGroupIsoIndex he hg hh idx := by
  obtain ⟨idx, _, hiso⟩ := main_theorem_part_1 he ha hb hg hh hAG hBH hAB hA_fg rfl
  exact ⟨idx, hiso⟩

/-! ### Exact $\mathbf{0}'$ Turing degree and Main Theorem (Theorem 1.3) -/

/-- The uniform cancellation operator `mainCancelFun` is Turing equivalent to $\emptyset'$. -/
theorem mainCancelFun_turingEquivalent_zeroJump :
    TuringEquivalent (pfunOracle mainCancelFun) (∅ : Set ℕ).jump.oracle := by
  refine ⟨turingReducible_pfunOracle_iff.mpr recursiveIn_zeroJump_mainCancelFun, ?_⟩
  exact uniform_walker_cancellation_lower_bound_pfun mainCancelFun
    fun e a b g h r he ha hb hg hh hAG hBH hAB hA_fg _ hr _ ↦
      main_theorem_part_1 he ha hb hg hh hAG hBH hAB hA_fg hr

/-- The Turing degree of `pfunOracle mainCancelFun` equals `TuringDegree.halting` ($\mathbf{0}'$).
-/
theorem mainCancelFun_turingDegree_eq_halting :
    TuringDegree.ofPFun (pfunOracle mainCancelFun) = TuringDegree.halting := by
  rw [← TuringDegree.ofSet_jump_empty, TuringDegree.ofSet_eq_ofPFun_oracle,
    TuringDegree.ofPFun_eq_ofPFun_iff]
  exact mainCancelFun_turingEquivalent_zeroJump

/-- Theorem 1.3 (, `Draft2.tex` lines 135–142 and 571–578): there exists a
$\mathbf{0}'$-computable uniform operator $F(e, a, b, g, h, r)$ of exact Turing degree
$\mathbf{0}'$ (`TuringDegree.halting`) solving Walker's cancellation problem for finitely
generated summands $A \simeq_+ B$ of rank $r$, and every partial or total uniform solution $F$
computes $\emptyset'$. -/
theorem main_theorem :
    (∃ F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ →. ℕ,
      RecursiveIn {(∅ : Set ℕ).jump.oracle} F ∧
      TuringDegree.ofPFun (pfunOracle F) = TuringDegree.halting ∧
      ∀ (e a b g h r : ℕ) (he : IsCompAbelianGroupIndex e)
        (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
        (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
        IsCompl (compSubgroup he ha) (compSubgroup he hg) →
        IsCompl (compSubgroup he hb) (compSubgroup he hh) →
        Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) →
        AddGroup.FG (compSubgroup he ha) →
        Module.finrank ℤ (compSubgroup he ha) = r →
        ∃ idx ∈ F (e, a, b, g, h, r), IsGroupIsoIndex he hg hh idx) ∧
    (∀ F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ →. ℕ,
      (∀ (e a b g h r : ℕ) (he : IsCompAbelianGroupIndex e)
        (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
        (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
        IsCompl (compSubgroup he ha) (compSubgroup he hg) →
        IsCompl (compSubgroup he hb) (compSubgroup he hh) →
        Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) →
        AddGroup.FG (compSubgroup he ha) →
        Module.finrank ℤ (compSubgroup he ha) = r →
        ∃ idx ∈ F (e, a, b, g, h, r), IsGroupIsoIndex he hg hh idx) →
      TuringReducible (∅ : Set ℕ).jump.oracle (pfunOracle F)) ∧
    (∀ F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ,
      (∀ (e a b g h r : ℕ) (he : IsCompAbelianGroupIndex e)
        (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
        (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
        IsCompl (compSubgroup he ha) (compSubgroup he hg) →
        IsCompl (compSubgroup he hb) (compSubgroup he hh) →
        Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) →
        AddGroup.FG (compSubgroup he ha) →
        Module.finrank ℤ (compSubgroup he ha) = r →
        IsGroupIsoIndex he hg hh (F (e, a, b, g, h, r))) →
      TuringReducible (∅ : Set ℕ).jump.oracle (funOracle F)) := by
  refine ⟨⟨mainCancelFun, recursiveIn_zeroJump_mainCancelFun,
    mainCancelFun_turingDegree_eq_halting, ?_⟩, ?_, ?_⟩
  · intro _ _ _ _ _ _ he ha hb hg hh hAG hBH hAB hA_fg hr
    exact main_theorem_part_1 he ha hb hg hh hAG hBH hAB hA_fg hr
  · intro F hF
    exact uniform_walker_cancellation_lower_bound_pfun F
      fun e a b g h r he ha hb hg hh hAG hBH hAB hA_fg _ hr _ ↦
        hF e a b g h r he ha hb hg hh hAG hBH hAB hA_fg hr
  · intro F hF
    exact uniform_walker_cancellation_lower_bound F
      fun e a b g h r he ha hb hg hh hAG hBH hAB hA_fg _ hr _ ↦
        hF e a b g h r he ha hb hg hh hAG hBH hAB hA_fg hr

/-! ### Joint non-vacuity witness on $\mathbb{Z}_2 \times \mathbb{Z}$ -/

private theorem addGroup_fg_of_finite (A : Type*) [AddCommGroup A] [Finite A] : AddGroup.FG A :=
  AddGroup.fg_iff.mpr ⟨Set.univ, AddSubgroup.closure_univ, Set.finite_univ⟩

private theorem finrank_zero_of_finite (A : Type*) [AddCommGroup A] [Finite A] :
    Module.finrank ℤ A = 0 := by
  have htop : (AddCommGroup.torsion A).toIntSubmodule = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ isOfFinAddOrder_of_finite x
  have _ : Subsingleton (A ⧸ (AddCommGroup.torsion A).toIntSubmodule) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  rw [← finrank_quotient_torsion_eq]
  exact Module.finrank_zero_of_subsingleton

private noncomputable def complQuotAddEquiv {E : Type*} [AddCommGroup E] {A G : AddSubgroup E}
    (hAG : IsCompl A G) : G ≃+ (E ⧸ A) :=
  AddEquiv.ofBijective
    ((QuotientAddGroup.mk' A).comp G.subtype)
    ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      have hxA : (x : E) ∈ A := (QuotientAddGroup.eq_zero_iff (x : E)).mp hx
      exact Subtype.ext (AddSubgroup.mem_bot.mp (hAG.disjoint.le_bot ⟨hxA, x.2⟩)),
    fun q ↦ QuotientAddGroup.induction_on q fun x ↦ by
      have hx : x ∈ A ⊔ G := by rw [hAG.codisjoint.eq_top]; trivial
      rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, g, hg, rfl⟩
      refine ⟨⟨g, hg⟩, QuotientAddGroup.eq.mpr ?_⟩
      change -(g : E) + (a + g) ∈ A
      simpa using ha⟩

private theorem finrank_zmod2_prod_int : Module.finrank ℤ (ZMod 2 × ℤ) = 1 := by
  let π : (ZMod 2 × ℤ) →+ ℤ := AddMonoidHom.snd (ZMod 2) ℤ
  have hker : π.ker = AddCommGroup.torsion (ZMod 2 × ℤ) := by
    ext ⟨x, z⟩
    rw [AddMonoidHom.mem_ker, AddCommGroup.mem_torsion]
    change z = 0 ↔ IsOfFinAddOrder (x, z)
    constructor
    · rintro rfl
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, Prod.ext ?_ (smul_zero 2)⟩
      change (2 : ℕ) • x = 0
      rw [nsmul_eq_mul]
      exact ZMod.natCast_self 2 ▸ zero_mul x
    · intro hfin
      rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin with ⟨n, hn, hnz⟩
      have hz : (n : ℤ) * z = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.snd hnz
      exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  have hker_lin :
      (AddCommGroup.torsion (ZMod 2 × ℤ)).toIntSubmodule = LinearMap.ker π.toIntLinearMap :=
    Submodule.ext fun p ↦ (SetLike.ext_iff.mp hker p).symm
  have heqv : ((ZMod 2 × ℤ) ⧸ (AddCommGroup.torsion (ZMod 2 × ℤ)).toIntSubmodule) ≃ₗ[ℤ] ℤ :=
    (Submodule.quotEquivOfEq _ _ hker_lin).trans
      (LinearMap.quotKerEquivOfSurjective π.toIntLinearMap Prod.snd_surjective)
  rw [← finrank_quotient_torsion_eq, heqv.finrank_eq, CommSemiring.finrank_self]

private theorem addGroup_fg_zmod2_prod_int : AddGroup.FG (ZMod 2 × ℤ) := by
  refine AddGroup.fg_iff.mpr ⟨{((1 : ZMod 2), (0 : ℤ)), ((0 : ZMod 2), (1 : ℤ))}, ?_,
    (Set.finite_singleton _).insert _⟩
  refine eq_top_iff.mpr fun ⟨x, z⟩ _ ↦ ?_
  have h1 : ((1 : ZMod 2), (0 : ℤ)) ∈
      AddSubgroup.closure {((1 : ZMod 2), (0 : ℤ)), ((0 : ZMod 2), (1 : ℤ))} :=
    AddSubgroup.subset_closure (Set.mem_insert _ _)
  have h2 : ((0 : ZMod 2), (1 : ℤ)) ∈
      AddSubgroup.closure {((1 : ZMod 2), (0 : ℤ)), ((0 : ZMod 2), (1 : ℤ))} :=
    AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hx : ((x.val : ℤ) • ((1 : ZMod 2), (0 : ℤ)) + z • ((0 : ZMod 2), (1 : ℤ))) = (x, z) := by
    ext <;> simp
  rw [← hx]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ h1 _) (AddSubgroup.zsmul_mem _ h2 _)

/-- Joint non-vacuity witness on the computable numbering of $\mathbb{Z}_2 \times \mathbb{Z}$
via `exists_nonvacuous_cyclic_and_deveau_witness`: instantiates both `main_theorem_part_1` and
`deveau_nonuniform_cancellation` on the rank-$0$ torsion instance `(e, a, b, g, h, 0)` and on the
swapped rank-$1$ infinite cyclic instance `(e, g, h, a, b, 1)`. -/
theorem exists_nonvacuous_main_theorem_part_1_witness :
    ∃ (e a b g h : ℕ) (he : IsCompAbelianGroupIndex e)
      (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
      (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
      Nonempty (CompGroup he ≃+ ZMod 2 × ℤ) ∧
      IsCompl (compSubgroup he ha) (compSubgroup he hg) ∧
      IsCompl (compSubgroup he hb) (compSubgroup he hh) ∧
      Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) ∧
      AddGroup.FG (compSubgroup he ha) ∧
      Module.finrank ℤ (compSubgroup he ha) = 0 ∧
      (∃ idx₀ ∈ mainCancelFun (e, a, b, g, h, 0), IsGroupIsoIndex he hg hh idx₀) ∧
      (∃ idx₀', IsGroupIsoIndex he hg hh idx₀') ∧
      IsCompl (compSubgroup he hg) (compSubgroup he ha) ∧
      IsCompl (compSubgroup he hh) (compSubgroup he hb) ∧
      Nonempty (compSubgroup he hg ≃+ compSubgroup he hh) ∧
      AddGroup.FG (compSubgroup he hg) ∧
      Module.finrank ℤ (compSubgroup he hg) = 1 ∧
      (∃ idx₁ ∈ mainCancelFun (e, g, h, a, b, 1), IsGroupIsoIndex he ha hb idx₁) ∧
      (∃ idx₁', IsGroupIsoIndex he ha hb idx₁') := by
  obtain ⟨e, a, b, g, h, fIdx, _, _, he, ha, hb, hg, hh, ⟨eqv⟩, hAG, hBH, _, hA_fin, _,
    hA_card, hIsoAB, _, _, _, _, _⟩ := exists_nonvacuous_cyclic_and_deveau_witness
  have hAB : Nonempty (compSubgroup he ha ≃+ compSubgroup he hb) :=
    ⟨((isGroupIsoIndex_def he ha hb fIdx).mp hIsoAB).choose⟩
  let _ : Finite (compSubgroup he ha) := hA_fin
  have hA_fg : AddGroup.FG (compSubgroup he ha) := addGroup_fg_of_finite _
  have hrA : Module.finrank ℤ (compSubgroup he ha) = 0 := finrank_zero_of_finite _
  have hmt0 := main_theorem_part_1 he ha hb hg hh hAG hBH hAB hA_fg hrA
  have hdev0 := deveau_nonuniform_cancellation he ha hb hg hh hAG hBH hAB hA_fg
  rcases hmt0 with ⟨idx₀, hidx₀_mem, hIsoGH⟩
  have hGH : Nonempty (compSubgroup he hg ≃+ compSubgroup he hh) :=
    ⟨((isGroupIsoIndex_def he hg hh idx₀).mp hIsoGH).choose⟩
  let _ : AddGroup.FG (ZMod 2 × ℤ) := addGroup_fg_zmod2_prod_int
  have hE_fg : AddGroup.FG (CompGroup he) :=
    AddGroup.fg_of_surjective (f := eqv.symm.toAddMonoidHom) eqv.symm.surjective
  let _ : AddGroup.FG (CompGroup he) := hE_fg
  let qEquiv : compSubgroup he hg ≃+ (CompGroup he ⧸ compSubgroup he ha) :=
    complQuotAddEquiv hAG
  have hG_fg : AddGroup.FG (compSubgroup he hg) :=
    AddGroup.fg_of_surjective
      (f := qEquiv.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' (compSubgroup he ha)))
      (qEquiv.symm.surjective.comp (QuotientAddGroup.mk'_surjective _))
  have hA_le_tor : compSubgroup he ha ≤ AddCommGroup.torsion (CompGroup he) := fun x hx ↦ by
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (isOfFinAddOrder_of_finite (⟨x, hx⟩ : compSubgroup he ha))
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, congrArg (compSubgroup he ha).subtype hnx⟩
  let eTor : AddCommGroup.torsion (CompGroup he) ≃+ AddCommGroup.torsion (ZMod 2 × ℤ) :=
    { toFun := fun t ↦ ⟨eqv t.1, isOfFinAddOrder_map_hom eqv.toAddMonoidHom t.2⟩
      invFun := fun t ↦ ⟨eqv.symm t.1, isOfFinAddOrder_map_hom eqv.symm.toAddMonoidHom t.2⟩
      left_inv := fun t ↦ Subtype.ext (eqv.left_inv t.1)
      right_inv := fun t ↦ Subtype.ext (eqv.right_inv t.1)
      map_add' := fun t₁ t₂ ↦ Subtype.ext (eqv.map_add t₁.1 t₂.1) }
  have htor_card : Nat.card (AddCommGroup.torsion (CompGroup he)) ≤ 2 := by
    let f : AddCommGroup.torsion (ZMod 2 × ℤ) → ZMod 2 := fun t ↦ t.1.1
    have hf : Function.Injective f := fun t₁ t₂ h ↦ Subtype.ext <| by
      have hz0 : ∀ t : AddCommGroup.torsion (ZMod 2 × ℤ), t.1.2 = 0 := fun t ↦ by
        rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp t.2 with ⟨n, hn, hnz⟩
        exact (mul_eq_zero.mp (by simpa [nsmul_eq_mul] using congrArg Prod.snd hnz)).resolve_left
          (Int.natCast_ne_zero.mpr hn.ne')
      exact Prod.ext h ((hz0 t₁).trans (hz0 t₂).symm)
    rw [Nat.card_congr eTor.toEquiv]
    simpa [Nat.card_zmod] using Nat.card_le_card_of_injective f hf
  let _ : Finite (AddCommGroup.torsion (CompGroup he)) := finite_torsion_of_fg (CompGroup he)
  have hA_eq_tor : compSubgroup he ha = AddCommGroup.torsion (CompGroup he) := by
    let incl := AddSubgroup.inclusion hA_le_tor
    have hbij : Function.Bijective incl := by
      let _ : Fintype (compSubgroup he ha) := Fintype.ofFinite _
      let _ : Fintype (AddCommGroup.torsion (CompGroup he)) := Fintype.ofFinite _
      have hle := Fintype.card_le_of_injective incl (AddSubgroup.inclusion_injective hA_le_tor)
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hle
      refine (Fintype.bijective_iff_injective_and_card incl).mpr
        ⟨AddSubgroup.inclusion_injective hA_le_tor, ?_⟩
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
      omega
    ext x
    refine ⟨fun hx ↦ hA_le_tor hx, fun hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
    have hy' : y.1 = x := congrArg Subtype.val hy
    exact hy' ▸ y.2
  have hA_lin_eq : (compSubgroup he ha).toIntSubmodule =
      (AddCommGroup.torsion (CompGroup he)).toIntSubmodule :=
    Submodule.ext fun x ↦ SetLike.ext_iff.mp hA_eq_tor x
  have hG_lin : compSubgroup he hg ≃ₗ[ℤ]
      (CompGroup he ⧸ (AddCommGroup.torsion (CompGroup he)).toIntSubmodule) :=
    qEquiv.toIntLinearEquiv.trans (Submodule.quotEquivOfEq _ _ hA_lin_eq)
  have hrG : Module.finrank ℤ (compSubgroup he hg) = 1 := by
    rw [hG_lin.finrank_eq, finrank_quotient_torsion_eq, eqv.toIntLinearEquiv.finrank_eq,
      finrank_zmod2_prod_int]
  have hmt1 := main_theorem_part_1 he hg hh ha hb hAG.symm hBH.symm hGH hG_fg hrG
  have hdev1 := deveau_nonuniform_cancellation he hg hh ha hb hAG.symm hBH.symm hGH hG_fg
  exact ⟨e, a, b, g, h, he, ha, hb, hg, hh, ⟨eqv⟩, hAG, hBH, hAB, hA_fg, hrA,
    ⟨idx₀, hidx₀_mem, hIsoGH⟩, hdev0, hAG.symm, hBH.symm, hGH, hG_fg, hrG, hmt1, hdev1⟩

end Papers.arxiv_2309_01844
