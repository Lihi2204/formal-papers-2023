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

public import Papers.arxiv_2309_01844.FinitePrimePowerCancel
public import Mathlib.Computability.Partrec
import all Papers.arxiv_2309_01844.NumberedGroups
import PaperLib.Computability.EffectiveAlgebra.Basic
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Computability.Primrec.Bitwise

/-!
# Deveau's Uniform Effective Finite Cancellation (Theorem 1.2 Part 2)

Uniform computable cancellation for finite direct summands $A \cong B$ in numbered computable
abelian groups $\mathcal{G}_e$ given indices for $E, A, B, G, H$, an isomorphism index
$f : A \to B$, and finite generator lists $\bar{a}, \bar{b}$, formalizing Deveau's uniform finite
cancellation theorem (Theorem 1.2 Part 2) of Layth Al-Hellawi, Rachael Alvir, Barbara F. Csima,
and Xinyue Xie, *"Effectiveness of Walker's Cancellation Theorem"* (`arXiv:2309.01844`,
`Draft2.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_01844.deveauUniformCancelIndex`: uniform computable operator producing an
  isomorphism index $G \to H$ from $(e, a, b, g, h, f_{\mathrm{idx}}, \bar{a}, \bar{b})$.
- `Papers.arxiv_2309_01844.computable_deveauUniformCancelIndex`: computability of
  `deveauUniformCancelIndex`.
- `Papers.arxiv_2309_01844.isGroupIsoIndex_deveauUniformCancelIndex`: correctness of
  `deveauUniformCancelIndex` for finite complemented subgroups with given isomorphism and
  generators.
- `Papers.arxiv_2309_01844.deveau_uniform_finite_cancellation`: Theorem 1.2 Part 2.

## Source correspondence

- Deveau's uniform finite cancellation theorem:
  `Draft2.tex`, lines 108–120 (`arXiv:2309.01844`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 2.2).
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

open scoped DirectSum

/-! ### Partial recursive linear combinations and list-predicate helpers -/

private theorem partrec_cond {α σ : Type*} [Primcodable α] [Primcodable σ]
    {c : α → Bool} {f g : α →. σ} (hc : Computable c) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a ↦ if c a then f a else g a) :=
  (Partrec.cond hc hf hg).of_eq fun a ↦ by cases c a <;> rfl

private theorem primrecRel_mem_list {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (x : α) ↦ x ∈ L) :=
  (PrimrecRel.exists_mem_list Primrec.eq.primrecRel).of_eq fun L x ↦ by simp [eq_comm]

private theorem primrecPred_list_nodup : PrimrecPred (List.Nodup : List ℕ → Prop) := by
  have hinner :
      PrimrecRel (fun (p : List ℕ × ℕ) (j : ℕ) ↦ j ≤ p.2 ∨ p.1[p.2]? ≠ p.1[j]?) :=
    ((Primrec.nat_le.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).or
      ((Primrec.eq.comp
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
        (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).not)).primrecRel
  have hmid :
      PrimrecRel (fun (L : List ℕ) (i : ℕ) ↦ ∀ j < L.length, i < j → L[i]? ≠ L[j]?) :=
    (hinner.forall_lt_bound (Primrec.list_length.comp Primrec.fst)).primrecRel.of_eq fun L i ↦ by
      simp only [ne_eq]
      exact forall₂_congr fun j _ ↦ by rw [← not_le]; exact or_iff_not_imp_left
  refine (hmid.forall_lt_bound Primrec.list_length).of_eq fun L ↦ ?_
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij hEq
    exact h i hi j hj hij
      (by rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hEq])
  · intro h i hi j hj hij
    have hne : L[i] ≠ L[j] := h i j hi hj hij
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    exact fun hEq ↦ hne (Option.some.inj hEq)

private def evalListLinCombAux (e : ℕ) (zs : List ℤ) (gs : List ℕ) : ℕ → Part ℕ
  | 0 => Part.some (groupZeroCode e)
  | k + 1 =>
    (evalListLinCombAux e zs gs k).bind fun acc ↦
      ((zs[k]?.bind fun z ↦ gs[k]?.map fun g ↦ (z, g)) : Part (ℤ × ℕ)).bind fun p ↦
        (evalGroupZSMul e p.1 p.2).bind fun term ↦ evalGroupAdd e acc term

private def evalListLinComb (e : ℕ) (zs : List ℤ) (gs : List ℕ) : Part ℕ :=
  if zs.length == gs.length then evalListLinCombAux e zs gs gs.length else Part.none

private abbrev LinCombCtx := ℕ × List ℤ × List ℕ
private abbrev LinCombLoopCtx := LinCombCtx × (ℕ × ℕ)
private abbrev LinCombStepCtx := LinCombLoopCtx × (ℤ × ℕ)

private def lcE (p : LinCombCtx) : ℕ := p.1
private def lcZs (p : LinCombCtx) : List ℤ := p.2.1
private def lcGs (p : LinCombCtx) : List ℕ := p.2.2

private theorem primrec_lcE : Primrec lcE := Primrec.fst
private theorem primrec_lcZs : Primrec lcZs := Primrec.fst.comp Primrec.snd
private theorem primrec_lcGs : Primrec lcGs := Primrec.snd.comp Primrec.snd

private def lcOpt (q : LinCombLoopCtx) : Option (ℤ × ℕ) :=
  (lcZs q.1)[q.2.1]?.bind fun z ↦ (lcGs q.1)[q.2.1]?.map fun g ↦ (z, g)

private theorem computable_lcOpt : Computable lcOpt := by
  have hz : Computable (fun q : LinCombLoopCtx ↦ (lcZs q.1)[q.2.1]?) :=
    Computable.list_getElem?.comp (primrec_lcZs.to_comp.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have hg : Computable (fun r : LinCombLoopCtx × ℤ ↦ (lcGs r.1.1)[r.1.2.1]?) :=
    Computable.list_getElem?.comp (primrec_lcGs.to_comp.comp (Computable.fst.comp Computable.fst))
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have hmap : Computable₂ (fun (r : LinCombLoopCtx × ℤ) (g : ℕ) ↦ (r.2, g)) :=
    ((Computable.snd.comp Computable.fst).pair Computable.snd).to₂
  exact (Computable.option_bind hz (Computable.option_map hg hmap).to₂).of_eq fun _ ↦ rfl

private theorem partrec_lcTerm :
    Partrec (fun r : LinCombStepCtx ↦ evalGroupZSMul (lcE r.1.1) r.2.1 r.2.2) := by
  have harg : Computable (fun r : LinCombStepCtx ↦ (lcE r.1.1, r.2.1, r.2.2)) :=
    (primrec_lcE.to_comp.comp (Computable.fst.comp Computable.fst)).pair
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.snd))
  exact (partrec_evalGroupZSMul.comp harg).of_eq fun _ ↦ rfl

private theorem partrec₂_lcAdd :
    Partrec₂ (fun (r : LinCombStepCtx) (term : ℕ) ↦ evalGroupAdd (lcE r.1.1) r.1.2.2 term) := by
  have harg : Computable (fun s : LinCombStepCtx × ℕ ↦ (lcE s.1.1.1, s.1.1.2.2, s.2)) :=
    (primrec_lcE.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
        Computable.snd)
  exact (partrec_evalGroupAdd.comp harg).to₂.of_eq fun _ ↦ rfl

private theorem partrec₂_lcStep :
    Partrec₂ (fun (p : LinCombCtx) (kacc : ℕ × ℕ) ↦
      (lcOpt (p, kacc) : Part (ℤ × ℕ)).bind fun zc ↦
        (evalGroupZSMul (lcE p) zc.1 zc.2).bind fun term ↦ evalGroupAdd (lcE p) kacc.2 term) :=
  ((Computable.ofOption computable_lcOpt).bind (partrec_lcTerm.bind partrec₂_lcAdd).to₂).of_eq
    (g := fun q : LinCombCtx × (ℕ × ℕ) ↦
      (lcOpt q : Part (ℤ × ℕ)).bind fun zc ↦
        (evalGroupZSMul (lcE q.1) zc.1 zc.2).bind fun term ↦
          evalGroupAdd (lcE q.1) q.2.2 term)
    fun _ ↦ rfl

private theorem partrec_evalListLinComb :
    Partrec (fun p : LinCombCtx ↦ evalListLinComb p.1 p.2.1 p.2.2) := by
  have haux : Partrec (fun p : LinCombCtx ↦
      evalListLinCombAux (lcE p) (lcZs p) (lcGs p) (lcGs p).length) := by
    have hrec := Partrec.nat_rec (Computable.list_length.comp primrec_lcGs.to_comp)
      (Computable.partrec (primrec_groupZeroCode.to_comp.comp primrec_lcE.to_comp)) partrec₂_lcStep
    refine hrec.of_eq fun ⟨e, zs, gs⟩ ↦ ?_
    suffices ∀ k : ℕ, Nat.rec (Part.some (groupZeroCode e))
        (fun y IH ↦ IH.bind fun acc ↦
          ((zs[y]?.bind fun z ↦ gs[y]?.map fun g ↦ (z, g)) : Part (ℤ × ℕ)).bind fun p ↦
            (evalGroupZSMul e p.1 p.2).bind fun term ↦ evalGroupAdd e acc term) k =
        evalListLinCombAux e zs gs k from this gs.length
    intro k
    induction k with
    | zero => rfl
    | succ k ih => dsimp only; rw [ih]; rfl
  have hcond : Computable (fun p : LinCombCtx ↦ (lcZs p).length == (lcGs p).length) :=
    (Primrec.beq.comp (Primrec.list_length.comp primrec_lcZs)
      (Primrec.list_length.comp primrec_lcGs)).to_comp
  exact (partrec_cond hcond haux Partrec.none).of_eq fun ⟨e, zs, gs⟩ ↦ rfl

private theorem list_sum_ofFn {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (List.ofFn f).sum = ∑ i : Fin n, f i
  | 0, f => by simp
  | n + 1, f => by
    rw [List.ofFn_succ, List.sum_cons, list_sum_ofFn (fun i : Fin n ↦ f i.succ),
      Fin.sum_univ_succ]

private theorem evalListLinComb_val {e : ℕ} (he : IsCompAbelianGroupIndex e)
    (zs : List ℤ) (gs : List (CompGroup he)) (hz : zs.length = gs.length) :
    evalListLinComb e zs (gs.map CompGroup.val) =
      Part.some (∑ i : Fin gs.length, zs[i.1]'(by omega) • gs[i.1]).val := by
  have hlen : (zs.length == (gs.map CompGroup.val).length) = true := by simp [hz]
  rw [evalListLinComb, hlen, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, List.length_map]
  suffices ∀ k (hk : k ≤ gs.length),
      evalListLinCombAux e zs (gs.map CompGroup.val) k =
        Part.some (∑ i : Fin k, zs[i.1]'(by omega) •
          gs[i.1]'(Nat.lt_of_lt_of_le i.2 hk)).val by
    exact this gs.length le_rfl
  intro k hk
  induction k with
  | zero => simp [evalListLinCombAux]
  | succ k ih =>
    have hk' : k ≤ gs.length := Nat.le_of_succ_le hk
    rw [evalListLinCombAux, ih hk', Part.bind_some]
    have hzk : zs[k]? = some (zs[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hgk : (gs.map CompGroup.val)[k]? = some gs[k].val := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    rw [hzk, hgk]
    simp only [Option.bind_some, Option.map_some, Part.coe_some, Part.bind_some,
      evalGroupZSMul_val, evalGroupAdd_val]
    congr 2
    rw [Fin.sum_univ_castSucc]
    rfl

private theorem mem_closure_range_iff_exists_sum_zsmul {A : Type*} [AddCommGroup A] {m : ℕ}
    (f : Fin m → A) (x : A) :
    x ∈ AddSubgroup.closure (Set.range f) ↔ ∃ c : Fin m → ℤ, ∑ i, c i • f i = x := by
  let S : AddSubgroup A :=
    { carrier := {y | ∃ c : Fin m → ℤ, ∑ i, c i • f i = y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [Pi.neg_apply, Finset.sum_neg_distrib]⟩ }
  have hle1 : AddSubgroup.closure (Set.range f) ≤ S := (AddSubgroup.closure_le S).mpr <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨fun j ↦ if j = i then 1 else 0, by simp⟩
  have hle2 : S ≤ AddSubgroup.closure (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    exact AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) (c i)
  exact SetLike.ext_iff.mp (le_antisymm hle1 hle2) x

/-! ### Computable subgroup enumeration from generators -/

private def IsGeneratedSubgroupList (q : ℕ × List ℕ) (T : List ℕ) : Prop :=
  T.Nodup ∧
  groupZeroCode q.1 ∈ T ∧
  (∀ c ∈ q.2, c ∈ T) ∧
  (∀ x ∈ T, ∃ negx ∈ evalGroupNeg q.1 x, negx ∈ T) ∧
  (∀ x ∈ T, ∀ y ∈ T, ∃ s ∈ evalGroupAdd q.1 x y, s ∈ T) ∧
  (∀ x ∈ T, ∃ zs : List ℤ, zs.length = q.2.length ∧ x ∈ evalListLinComb q.1 zs q.2)

private theorem rePred_exists_evalListLinComb :
    REPred (fun r : ((ℕ × List ℕ) × ℕ) × List ℤ ↦
      r.2.length = r.1.1.2.length ∧ r.1.2 ∈ evalListLinComb r.1.1.1 r.2 r.1.1.2) := by
  have hlen : REPred (fun r : ((ℕ × List ℕ) × ℕ) × List ℤ ↦ r.2.length = r.1.1.2.length) :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp
        (Primrec.fst.comp Primrec.fst)))).computablePred.to_re
  have hgraph := PaperLib.partrec_iff_rePred_graph.mp partrec_evalListLinComb
  have hproj : Computable (fun r : ((ℕ × List ℕ) × ℕ) × List ℤ ↦
      ((r.1.1.1, r.2, r.1.1.2), r.1.2)) :=
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.pair
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))).pair
      (Computable.snd.comp Computable.fst)
  have heval : REPred (fun r : ((ℕ × List ℕ) × ℕ) × List ℤ ↦
      r.1.2 ∈ evalListLinComb r.1.1.1 r.2 r.1.1.2) :=
    (rePred_preimage hgraph hproj).of_eq fun _ ↦ Iff.rfl
  exact hlen.and heval

private theorem rePred_forall_mem_evalListLinComb :
    REPred (fun q : (ℕ × List ℕ) × List ℕ ↦
      ∀ x ∈ q.2, ∃ zs : List ℤ, zs.length = q.1.2.length ∧ x ∈ evalListLinComb q.1.1 zs q.1.2) := by
  have hex := PaperLib.REPred.exists_primcodable rePred_exists_evalListLinComb
  have hinner : REPred (fun w : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
      ∃ zs : List ℤ, zs.length = w.1.1.2.length ∧ w.2 ∈ evalListLinComb w.1.1.1 zs w.1.1.2) :=
    (rePred_preimage hex ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq
      fun _ ↦ Iff.rfl
  exact (PaperLib.REPred.forall_mem_list Computable.snd hinner).of_eq fun _ ↦ Iff.rfl

private theorem rePred_list_subset :
    REPred (fun q : List ℕ × List ℕ ↦ ∀ x ∈ q.1, x ∈ q.2) :=
  (PaperLib.REPred.forall_mem_list Computable.fst
    ((primrecRel_mem_list.comp (Primrec.snd.comp Primrec.fst)
      Primrec.snd).computablePred.to_re)).of_eq fun _ ↦ Iff.rfl

private abbrev GenSubCtx := (ℕ × List ℕ) × List ℕ

private def gsE (p : GenSubCtx) : ℕ := p.1.1
private def gsGens (p : GenSubCtx) : List ℕ := p.1.2
private def gsT (p : GenSubCtx) : List ℕ := p.2

private theorem primrec_gsE : Primrec gsE := Primrec.fst.comp Primrec.fst
private theorem primrec_gsGens : Primrec gsGens := Primrec.snd.comp Primrec.fst
private theorem primrec_gsT : Primrec gsT := Primrec.snd

private theorem rePred_gs_neg_elem :
    REPred (fun r : (ℕ × List ℕ) × ℕ ↦ ∃ negx ∈ evalGroupNeg r.1.1 r.2, negx ∈ r.1.2) := by
  have hg := PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupNeg
  have h1 : REPred (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ w.2 ∈ evalGroupNeg w.1.1.1 w.1.2) :=
    (rePred_preimage hg (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ w.2 ∈ w.1.1.2) :=
    (primrecRel_mem_list.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd).computablePred.to_re
  exact (PaperLib.REPred.exists_primcodable (h1.and h2)).of_eq fun _ ↦ Iff.rfl

private theorem rePred_gs_neg :
    REPred (fun p : GenSubCtx ↦
      ∀ x ∈ gsT p, ∃ negx ∈ evalGroupNeg (gsE p) x, negx ∈ gsT p) := by
  have hinner : REPred (fun w : GenSubCtx × ℕ ↦
      ∃ negx ∈ evalGroupNeg (gsE w.1) w.2, negx ∈ gsT w.1) :=
    (rePred_preimage rePred_gs_neg_elem
      (((primrec_gsE.comp Primrec.fst).pair (primrec_gsT.comp Primrec.fst)).to_comp.pair
        Computable.snd)).of_eq fun _ ↦ Iff.rfl
  exact (PaperLib.REPred.forall_mem_list primrec_gsT.to_comp hinner).of_eq fun _ ↦ Iff.rfl

private theorem rePred_gs_add_elem :
    REPred (fun r : ((ℕ × List ℕ) × ℕ) × ℕ ↦
      ∃ s ∈ evalGroupAdd r.1.1.1 r.1.2 r.2, s ∈ r.1.1.2) := by
  have hg := PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupAdd
  have hproj : Computable (fun w : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ ↦
      ((w.1.1.1.1, w.1.1.2, w.1.2), w.2)) :=
    ((Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst))).pair Computable.snd
  have h1 : REPred (fun w : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ ↦
      w.2 ∈ evalGroupAdd w.1.1.1.1 w.1.1.2 w.1.2) :=
    (rePred_preimage hg hproj).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun w : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ ↦ w.2 ∈ w.1.1.1.2) :=
    (primrecRel_mem_list.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      Primrec.snd).computablePred.to_re
  exact (PaperLib.REPred.exists_primcodable (h1.and h2)).of_eq fun _ ↦ Iff.rfl

private theorem rePred_gs_add_inner :
    REPred (fun q : (ℕ × List ℕ) × ℕ ↦
      ∀ y ∈ q.1.2, ∃ s ∈ evalGroupAdd q.1.1 q.2 y, s ∈ q.1.2) :=
  (PaperLib.REPred.forall_mem_list (Computable.snd.comp Computable.fst)
    rePred_gs_add_elem).of_eq fun _ ↦ Iff.rfl

private theorem rePred_gs_add :
    REPred (fun p : GenSubCtx ↦
      ∀ x ∈ gsT p, ∀ y ∈ gsT p, ∃ s ∈ evalGroupAdd (gsE p) x y, s ∈ gsT p) := by
  have hinner : REPred (fun w : GenSubCtx × ℕ ↦
      ∀ y ∈ gsT w.1, ∃ s ∈ evalGroupAdd (gsE w.1) w.2 y, s ∈ gsT w.1) :=
    (rePred_preimage rePred_gs_add_inner
      (((primrec_gsE.comp Primrec.fst).pair (primrec_gsT.comp Primrec.fst)).to_comp.pair
        Computable.snd)).of_eq fun _ ↦ Iff.rfl
  exact (PaperLib.REPred.forall_mem_list primrec_gsT.to_comp hinner).of_eq fun _ ↦ Iff.rfl

private theorem rePred_isGeneratedSubgroupList :
    REPred (fun p : GenSubCtx ↦ IsGeneratedSubgroupList p.1 p.2) := by
  have hc1 : REPred (fun p : GenSubCtx ↦ (gsT p).Nodup) :=
    (primrecPred_list_nodup.comp primrec_gsT).computablePred.to_re
  have hc2 : REPred (fun p : GenSubCtx ↦ groupZeroCode (gsE p) ∈ gsT p) :=
    (primrecRel_mem_list.comp primrec_gsT
      (primrec_groupZeroCode.comp primrec_gsE)).computablePred.to_re
  have hc3 : REPred (fun p : GenSubCtx ↦ ∀ c ∈ gsGens p, c ∈ gsT p) :=
    rePred_preimage rePred_list_subset (primrec_gsGens.pair primrec_gsT).to_comp
  have hc6 : REPred (fun p : GenSubCtx ↦
      ∀ x ∈ gsT p, ∃ zs : List ℤ,
        zs.length = (gsGens p).length ∧ x ∈ evalListLinComb (gsE p) zs (gsGens p)) :=
    rePred_preimage rePred_forall_mem_evalListLinComb
      ((primrec_gsE.pair primrec_gsGens).pair primrec_gsT).to_comp
  exact (hc1.and (hc2.and (hc3.and (rePred_gs_neg.and (rePred_gs_add.and hc6))))).of_eq
    fun _ ↦ Iff.rfl

private theorem enumerateGeneratedSubgroupSpec :
    ∃ sel : ℕ × List ℕ →. List ℕ, Partrec sel ∧
      (∀ q T, T ∈ sel q → IsGeneratedSubgroupList q T) ∧
      ∀ q, (sel q).Dom ↔ ∃ T, IsGeneratedSubgroupList q T :=
  PaperLib.REPred.exists_partrec_selector rePred_isGeneratedSubgroupList

private noncomputable def enumerateGeneratedSubgroup (q : ℕ × List ℕ) : Part (List ℕ) :=
  enumerateGeneratedSubgroupSpec.choose q

private theorem partrec_enumerateGeneratedSubgroup : Partrec enumerateGeneratedSubgroup :=
  enumerateGeneratedSubgroupSpec.choose_spec.1

private theorem enumerateGeneratedSubgroup_spec {e a : ℕ} {gens : List ℕ}
    (he : IsCompAbelianGroupIndex e) (ha : IsCompSubgroupIndex he a)
    (hfin : Finite (compSubgroup he ha)) (hgens : IsSubgroupGeneratorList he ha gens) :
    ∃ T : List ℕ, enumerateGeneratedSubgroup (e, gens) = Part.some T ∧
      T.Nodup ∧ (∀ x ∈ T, x ∈ compSet (groupDomIdx e)) ∧
      (∀ x : CompGroup he, x.val ∈ T ↔ x ∈ compSubgroup he ha) := by
  rcases (isSubgroupGeneratorList_def he ha gens).mp hgens with ⟨hgens1, hgens2⟩
  let S := compSubgroup he ha
  let _ : Fintype S := Fintype.ofFinite S
  let gs : List (CompGroup he) :=
    gens.attach.map fun c ↦ ⟨c.1, ha.subset_dom (hgens1 c.1 c.2)⟩
  have hgs_map : gs.map CompGroup.val = gens := by
    simp [gs, List.map_map, Function.comp_def]
  have hgs_len : gs.length = gens.length := by simp [gs]
  have hgs_mem_gens : ∀ i : Fin gs.length, gs[i.1].val ∈ gens := fun i ↦ by
    have hmem : gs[i.1].val ∈ gs.map CompGroup.val := List.mem_map_of_mem (List.getElem_mem i.2)
    rwa [hgs_map] at hmem
  have hgs_mem : ∀ i : Fin gs.length, gs[i.1] ∈ S := fun i ↦
    (mem_compSubgroup_iff _).mpr (hgens1 gs[i.1].val (hgs_mem_gens i))
  let T₀ : List ℕ := (Finset.univ : Finset S).toList.map (fun x : S ↦ x.1.val)
  have hT0_nodup : T₀.Nodup :=
    (Finset.nodup_toList _).map fun x y hxy ↦ Subtype.ext (CompGroup.ext hxy)
  have hT0_iff (x : ℕ) : x ∈ T₀ ↔ ∃ y : S, y.1.val = x := by
    simp [T₀]
  have hT0_spec : IsGeneratedSubgroupList (e, gens) T₀ := by
    refine ⟨hT0_nodup, (hT0_iff _).mpr ⟨0, by simp⟩, fun c hc ↦ ?_, fun x hx ↦ ?_,
      fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
    · exact (hT0_iff c).mpr ⟨⟨⟨c, ha.subset_dom (hgens1 c hc)⟩,
        (mem_compSubgroup_iff _).mpr (hgens1 c hc)⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := (hT0_iff x).mp hx
      exact ⟨(-y.1).val, by rw [evalGroupNeg_val]; exact Part.mem_some _,
        (hT0_iff _).mpr ⟨-y, rfl⟩⟩
    · obtain ⟨x', rfl⟩ := (hT0_iff x).mp hx
      obtain ⟨y', rfl⟩ := (hT0_iff y).mp hy
      exact ⟨(x'.1 + y'.1).val, by rw [evalGroupAdd_val]; exact Part.mem_some _,
        (hT0_iff _).mpr ⟨x' + y', rfl⟩⟩
    · obtain ⟨y, rfl⟩ := (hT0_iff x).mp hx
      have hrange : Set.range (fun i : Fin gs.length ↦ gs[i.1]) =
          {z : CompGroup he | z.val ∈ gens} := by
        ext z
        simp only [Set.mem_range, Set.mem_ofPred_eq]
        refine ⟨by rintro ⟨i, rfl⟩; exact hgs_mem_gens i, fun hz ↦ ?_⟩
        rw [← hgs_map] at hz
        rcases List.mem_map.mp hz with ⟨w, hw, hwz⟩
        rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi⟩, CompGroup.ext hwz⟩
      have hy_cl : y.1 ∈ AddSubgroup.closure (Set.range (fun i : Fin gs.length ↦ gs[i.1])) := by
        rw [hrange, hgens2]; exact y.2
      obtain ⟨c, hc⟩ := (mem_closure_range_iff_exists_sum_zsmul
        (fun i : Fin gs.length ↦ gs[i.1]) y.1).mp hy_cl
      let zs : List ℤ := List.ofFn c
      have hzs_len : zs.length = gens.length := by simp [zs, gs]
      refine ⟨zs, hzs_len, ?_⟩
      rw [← hgs_map, evalListLinComb_val he zs gs (hzs_len.trans hgs_len.symm),
        Part.mem_some_iff]
      congr 2
      exact hc.symm.trans (Finset.sum_congr rfl fun i _ ↦ by simp [zs])
  have hdom : (enumerateGeneratedSubgroup (e, gens)).Dom :=
    (enumerateGeneratedSubgroupSpec.choose_spec.2.2 (e, gens)).mpr ⟨T₀, hT0_spec⟩
  let T := (enumerateGeneratedSubgroup (e, gens)).get hdom
  have hT_spec : IsGeneratedSubgroupList (e, gens) T :=
    enumerateGeneratedSubgroupSpec.choose_spec.2.1 (e, gens) T (Part.get_mem hdom)
  rcases hT_spec with ⟨hnodup, hzero, hmem_gens, hneg, hadd, hcomb⟩
  have hT_sub : ∀ x ∈ T, x ∈ compSet (groupDomIdx e) := fun x hx ↦ by
    obtain ⟨zs, hzs_len, hmem⟩ := hcomb x hx
    rw [← hgs_map, evalListLinComb_val he zs gs (hzs_len.trans hgs_len.symm),
      Part.mem_some_iff] at hmem
    rw [hmem]
    exact CompGroup.property _
  refine ⟨T, Part.eq_some_iff.mpr (Part.get_mem hdom), hnodup, hT_sub, fun x ↦ ⟨fun hxT ↦ ?_,
      fun hxS ↦ ?_⟩⟩
  · obtain ⟨zs, hzs_len, hmem⟩ := hcomb x.val hxT
    have hlen_zg : zs.length = gs.length := hzs_len.trans hgs_len.symm
    rw [← hgs_map, evalListLinComb_val he zs gs hlen_zg, Part.mem_some_iff] at hmem
    have hx_eq :
        x = ∑ i : Fin gs.length, zs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_zg.symm) • gs[i.1] :=
      CompGroup.ext hmem
    rw [hx_eq]
    exact AddSubgroup.sum_mem S fun i _ ↦ S.zsmul_mem (hgs_mem i) _
  · let K : AddSubgroup (CompGroup he) :=
      { carrier := {z : CompGroup he | z.val ∈ T}
        zero_mem' := by change (0 : CompGroup he).val ∈ T; rw [CompGroup.zero_val]; exact hzero
        add_mem' := by
          intro z₁ z₂ hz₁ hz₂
          obtain ⟨s, hs, hsT⟩ := hadd z₁.val hz₁ z₂.val hz₂
          rw [evalGroupAdd_val, Part.mem_some_iff] at hs
          rwa [hs] at hsT
        neg_mem' := by
          intro z hz
          obtain ⟨nx, hnx, hnxT⟩ := hneg z.val hz
          rw [evalGroupNeg_val, Part.mem_some_iff] at hnx
          rwa [hnx] at hnxT }
    have hK_gens : {z : CompGroup he | z.val ∈ gens} ⊆ (K : Set (CompGroup he)) :=
      fun z hz ↦ hmem_gens z.val hz
    have hle : S ≤ K := by
      dsimp only [S]
      rw [← hgens2]
      exact (AddSubgroup.closure_le K).mpr hK_gens
    exact hle hxS

private theorem natCard_eq_length_of_enum {e a : ℕ} {he : IsCompAbelianGroupIndex e}
    {ha : IsCompSubgroupIndex he a} {T : List ℕ} (hnodup : T.Nodup)
    (hdom : ∀ x ∈ T, x ∈ compSet (groupDomIdx e))
    (hiff : ∀ x : CompGroup he, x.val ∈ T ↔ x ∈ compSubgroup he ha) :
    Nat.card (compSubgroup he ha) = T.length := by
  let f : Fin T.length → compSubgroup he ha := fun i ↦
    ⟨⟨T[i.1], hdom T[i.1] (List.getElem_mem i.2)⟩, (hiff _).mp (List.getElem_mem i.2)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ Fin.ext
      ((hnodup.getElem_inj_iff (i := i.1) (j := j.1) (hi := i.2) (hj := j.2)).mp ?_), fun x ↦ ?_⟩
    · exact congrArg (fun z : compSubgroup he ha ↦ z.1.val) hij
    · obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp ((hiff x.1).mpr x.2)
      exact ⟨⟨i, hi⟩, Subtype.ext (CompGroup.ext hxi)⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij).symm).trans (Nat.card_fin T.length)

/-! ### Prime-power primary basis search and internal direct-sum soundness -/

private def powOrderList (ps ks : List ℕ) : List ℕ :=
  (List.range ps.length).map fun i ↦ (ps.getD i 0) ^ (ks.getD i 0)

private theorem primrec₂_powOrderList : Primrec₂ powOrderList := by
  have hpow : Primrec₂ (fun (q : List ℕ × List ℕ) (i : ℕ) ↦ (q.1.getD i 0) ^ (q.2.getD i 0)) :=
    (Primrec.nat_pow.comp ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    hpow).to₂

private theorem powOrderList_eq_zipWith {ps ks : List ℕ} (hlen : ps.length = ks.length) :
    powOrderList ps ks = List.zipWith (· ^ ·) ps ks := by
  apply List.ext_getElem
  · simp [powOrderList, hlen]
  · intro i h1 h2
    have hip : i < ps.length := by simpa [powOrderList] using h1
    have hik : i < ks.length := hlen ▸ hip
    simp only [powOrderList, List.getElem_map, List.getElem_range, List.getElem_zipWith,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hik,
      Option.getD_some]

private theorem powOrderList_prod_eq_fin_prod {ps ks : List ℕ} (hlen : ps.length = ks.length) :
    (powOrderList ps ks).prod = ∏ i : Fin ps.length, ps[i.1] ^ ks[i.1]'(hlen ▸ i.2) := by
  have hofFn : powOrderList ps ks =
      List.ofFn fun i : Fin ps.length ↦ ps[i.1] ^ ks[i.1]'(hlen ▸ i.2) := by
    apply List.ext_getElem
    · simp [powOrderList]
    · intro i h1 h2
      have hip : i < ps.length := by simpa [powOrderList] using h1
      have hik : i < ks.length := hlen ▸ hip
      simp only [powOrderList, List.getElem_map, List.getElem_range, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hip, List.getElem?_eq_getElem hik,
        Option.getD_some]
  rw [hofFn]
  clear hofFn
  let f : Fin ps.length → ℕ := fun i ↦ ps[i.1] ^ ks[i.1]'(hlen ▸ i.2)
  suffices ∀ {n : ℕ} (g : Fin n → ℕ), (List.ofFn g).prod = ∏ i : Fin n, g i from this f
  intro n
  induction n with
  | zero => intro g; simp
  | succ n ih =>
    intro g
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ g i.succ), Fin.prod_univ_succ]

private def IsPrimePowBasisSpec (q : ℕ × List ℕ × List ℕ × ℕ)
    (res : List ℕ × List ℕ × List ℕ) : Prop :=
  res.1.length = res.2.1.length ∧
  res.2.2.length = res.2.1.length ∧
  q.2.2.1.length = q.2.1.length ∧
  (∀ x ∈ res.1, x ∈ q.2.1) ∧
  (∀ x ∈ res.1, ∃ y ∈ evalCode q.2.2.2 x, y ∈ q.2.2.1) ∧
  (∀ p ∈ res.2.1, p.Prime) ∧
  (∀ k ∈ res.2.2, 0 < k) ∧
  (∀ i ∈ List.range res.1.length,
    groupZeroCode q.1 ∈
      evalGroupNSMul q.1 ((res.2.1.getD i 0) ^ (res.2.2.getD i 0)) (res.1.getD i 0) ∧
    ∀ m ∈ List.range ((res.2.1.getD i 0) ^ (res.2.2.getD i 0)),
      m = 0 ∨ ∃ y ∈ evalGroupNSMul q.1 m (res.1.getD i 0), y ≠ groupZeroCode q.1) ∧
  (powOrderList res.2.1 res.2.2).prod = q.2.1.length ∧
  (∀ x ∈ q.2.1, ∃ cs : List ℤ, cs.length = res.1.length ∧ x ∈ evalListLinComb q.1 cs res.1)

private abbrev PPBCtx := (ℕ × List ℕ × List ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

private def pbE (p : PPBCtx) : ℕ := p.1.1
private def pbAllA (p : PPBCtx) : List ℕ := p.1.2.1
private def pbAllB (p : PPBCtx) : List ℕ := p.1.2.2.1
private def pbFIdx (p : PPBCtx) : ℕ := p.1.2.2.2
private def pbAf (p : PPBCtx) : List ℕ := p.2.1
private def pbPs (p : PPBCtx) : List ℕ := p.2.2.1
private def pbKs (p : PPBCtx) : List ℕ := p.2.2.2

private theorem primrec_pbE : Primrec pbE := Primrec.fst.comp Primrec.fst
private theorem primrec_pbAllA : Primrec pbAllA :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
private theorem primrec_pbAllB : Primrec pbAllB :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
private theorem primrec_pbFIdx : Primrec pbFIdx :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
private theorem primrec_pbAf : Primrec pbAf := Primrec.fst.comp Primrec.snd
private theorem primrec_pbPs : Primrec pbPs :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
private theorem primrec_pbKs : Primrec pbKs :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

private theorem rePred_pb_h1 : REPred (fun p : PPBCtx ↦ (pbAf p).length = (pbPs p).length) :=
  (Primrec.eq.comp (Primrec.list_length.comp primrec_pbAf)
    (Primrec.list_length.comp primrec_pbPs)).computablePred.to_re

private theorem rePred_pb_h2 : REPred (fun p : PPBCtx ↦ (pbKs p).length = (pbPs p).length) :=
  (Primrec.eq.comp (Primrec.list_length.comp primrec_pbKs)
    (Primrec.list_length.comp primrec_pbPs)).computablePred.to_re

private theorem rePred_pb_h3 :
    REPred (fun p : PPBCtx ↦ (pbAllB p).length = (pbAllA p).length) :=
  (Primrec.eq.comp (Primrec.list_length.comp primrec_pbAllB)
    (Primrec.list_length.comp primrec_pbAllA)).computablePred.to_re

private theorem rePred_pb_h4 : REPred (fun p : PPBCtx ↦ ∀ x ∈ pbAf p, x ∈ pbAllA p) :=
  rePred_preimage rePred_list_subset (primrec_pbAf.pair primrec_pbAllA).to_comp

private theorem rePred_pb_h5_elem :
    REPred (fun r : (ℕ × List ℕ) × ℕ ↦ ∃ y ∈ evalCode r.1.1 r.2, y ∈ r.1.2) := by
  have hg := PaperLib.partrec_iff_rePred_graph.mp partrec₂_evalCode
  have h1 : REPred (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ w.2 ∈ evalCode w.1.1.1 w.1.2) :=
    (rePred_preimage hg (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun w : ((ℕ × List ℕ) × ℕ) × ℕ ↦ w.2 ∈ w.1.1.2) :=
    (primrecRel_mem_list.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd).computablePred.to_re
  exact (PaperLib.REPred.exists_primcodable (h1.and h2)).of_eq fun _ ↦ Iff.rfl

private theorem rePred_pb_h5_list :
    REPred (fun q : (ℕ × List ℕ) × List ℕ ↦ ∀ x ∈ q.2, ∃ y ∈ evalCode q.1.1 x, y ∈ q.1.2) := by
  have hinner : REPred (fun w : ((ℕ × List ℕ) × List ℕ) × ℕ ↦
      ∃ y ∈ evalCode w.1.1.1 w.2, y ∈ w.1.1.2) :=
    (rePred_preimage rePred_pb_h5_elem
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  exact (PaperLib.REPred.forall_mem_list Computable.snd hinner).of_eq fun _ ↦ Iff.rfl

private theorem rePred_pb_h5 :
    REPred (fun p : PPBCtx ↦ ∀ x ∈ pbAf p, ∃ y ∈ evalCode (pbFIdx p) x, y ∈ pbAllB p) :=
  rePred_preimage rePred_pb_h5_list ((primrec_pbFIdx.pair primrec_pbAllB).pair primrec_pbAf).to_comp

private theorem rePred_pb_h6 : REPred (fun p : PPBCtx ↦ ∀ pr ∈ pbPs p, pr.Prime) := by
  have hlist : REPred (fun L : List ℕ ↦ ∀ pr ∈ L, pr.Prime) :=
    (PaperLib.REPred.forall_mem_list Computable.id
      ((Primrec.nat_prime.comp Primrec.snd).computablePred.to_re)).of_eq fun _ ↦ Iff.rfl
  exact rePred_preimage hlist primrec_pbPs.to_comp

private theorem rePred_pb_h7 : REPred (fun p : PPBCtx ↦ ∀ k ∈ pbKs p, 0 < k) := by
  have hlist : REPred (fun L : List ℕ ↦ ∀ k ∈ L, 0 < k) :=
    (PaperLib.REPred.forall_mem_list Computable.id
      ((Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).computablePred.to_re)).of_eq
      fun _ ↦ Iff.rfl
  exact rePred_preimage hlist primrec_pbKs.to_comp

private def pbGetPow (r : PPBCtx × ℕ) : ℕ :=
  (pbPs r.1).getD r.2 0 ^ (pbKs r.1).getD r.2 0

private def pbGetAf (r : PPBCtx × ℕ) : ℕ :=
  (pbAf r.1).getD r.2 0

private theorem primrec_pbGetPow : Primrec pbGetPow :=
  Primrec.nat_pow.comp
    ((Primrec.list_getD 0).comp (primrec_pbPs.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD 0).comp (primrec_pbKs.comp Primrec.fst) Primrec.snd)

private theorem primrec_pbGetAf : Primrec pbGetAf :=
  (Primrec.list_getD 0).comp (primrec_pbAf.comp Primrec.fst) Primrec.snd

private theorem rePred_pb_h8a :
    REPred (fun r : PPBCtx × ℕ ↦
      groupZeroCode (pbE r.1) ∈ evalGroupNSMul (pbE r.1) (pbGetPow r) (pbGetAf r)) := by
  have hnsGraph := PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupNSMul
  have harg : Computable (fun r : PPBCtx × ℕ ↦
      ((pbE r.1, pbGetPow r, pbGetAf r), groupZeroCode (pbE r.1))) :=
    (((primrec_pbE.comp Primrec.fst).pair (primrec_pbGetPow.pair primrec_pbGetAf)).pair
      (primrec_groupZeroCode.comp (primrec_pbE.comp Primrec.fst))).to_comp
  exact (rePred_preimage hnsGraph harg).of_eq fun _ ↦ Iff.rfl

private theorem rePred_pb_h8b_elem :
    REPred (fun s : (ℕ × ℕ) × ℕ ↦
      s.2 = 0 ∨ ∃ y ∈ evalGroupNSMul s.1.1 s.2 s.1.2, y ≠ groupZeroCode s.1.1) := by
  have hm0 : REPred (fun s : (ℕ × ℕ) × ℕ ↦ s.2 = 0) :=
    (Primrec.eq.comp Primrec.snd (Primrec.const 0)).computablePred.to_re
  have hnsGraph := PaperLib.partrec_iff_rePred_graph.mp partrec_evalGroupNSMul
  have h1 : REPred (fun w : ((ℕ × ℕ) × ℕ) × ℕ ↦ w.2 ∈ evalGroupNSMul w.1.1.1 w.1.2 w.1.1.2) :=
    (rePred_preimage hnsGraph
      (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))).pair
        Computable.snd)).of_eq fun _ ↦ Iff.rfl
  have h2 : REPred (fun w : ((ℕ × ℕ) × ℕ) × ℕ ↦ w.2 ≠ groupZeroCode w.1.1.1) :=
    ((Primrec.eq.comp Primrec.snd
      (primrec_groupZeroCode.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).not).computablePred.to_re
  have hne : REPred (fun s : (ℕ × ℕ) × ℕ ↦
      ∃ y ∈ evalGroupNSMul s.1.1 s.2 s.1.2, y ≠ groupZeroCode s.1.1) :=
    (PaperLib.REPred.exists_primcodable (h1.and h2)).of_eq fun _ ↦ Iff.rfl
  exact hm0.or hne

private theorem rePred_pb_h8b_range :
    REPred (fun q : (ℕ × ℕ) × ℕ ↦
      ∀ m ∈ List.range q.2,
        m = 0 ∨ ∃ y ∈ evalGroupNSMul q.1.1 m q.1.2, y ≠ groupZeroCode q.1.1) := by
  have hinner : REPred (fun w : ((ℕ × ℕ) × ℕ) × ℕ ↦
      w.2 = 0 ∨ ∃ y ∈ evalGroupNSMul w.1.1.1 w.2 w.1.1.2, y ≠ groupZeroCode w.1.1.1) :=
    (rePred_preimage rePred_pb_h8b_elem
      ((Computable.fst.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ Iff.rfl
  exact (PaperLib.REPred.forall_mem_list (Primrec.list_range.comp Primrec.snd).to_comp hinner).of_eq
    fun _ ↦ Iff.rfl

private theorem rePred_pb_h8b :
    REPred (fun r : PPBCtx × ℕ ↦
      ∀ m ∈ List.range (pbGetPow r),
        m = 0 ∨ ∃ y ∈ evalGroupNSMul (pbE r.1) m (pbGetAf r), y ≠ groupZeroCode (pbE r.1)) :=
  (rePred_preimage rePred_pb_h8b_range
    (((primrec_pbE.comp Primrec.fst).pair primrec_pbGetAf).pair primrec_pbGetPow).to_comp).of_eq
    fun _ ↦ Iff.rfl

private theorem rePred_pb_h8 :
    REPred (fun p : PPBCtx ↦
      ∀ i ∈ List.range (pbAf p).length,
        groupZeroCode (pbE p) ∈
          evalGroupNSMul (pbE p) ((pbPs p).getD i 0 ^ (pbKs p).getD i 0) ((pbAf p).getD i 0) ∧
        ∀ m ∈ List.range ((pbPs p).getD i 0 ^ (pbKs p).getD i 0),
          m = 0 ∨ ∃ y ∈ evalGroupNSMul (pbE p) m ((pbAf p).getD i 0),
            y ≠ groupZeroCode (pbE p)) :=
  (PaperLib.REPred.forall_mem_list
    (Primrec.list_range.comp (Primrec.list_length.comp primrec_pbAf)).to_comp
    (rePred_pb_h8a.and rePred_pb_h8b)).of_eq fun _ ↦ Iff.rfl

private theorem rePred_pb_h9 :
    REPred (fun p : PPBCtx ↦ (powOrderList (pbPs p) (pbKs p)).prod = (pbAllA p).length) := by
  have hprod : Primrec (fun p : PPBCtx ↦ (powOrderList (pbPs p) (pbKs p)).prod) :=
    (Primrec.list_foldr
      (primrec₂_powOrderList.comp primrec_pbPs primrec_pbKs)
      (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p ↦ List.prod_eq_foldr.symm
  exact (Primrec.eq.comp hprod (Primrec.list_length.comp primrec_pbAllA)).computablePred.to_re

private theorem rePred_pb_h10 :
    REPred (fun p : PPBCtx ↦
      ∀ x ∈ pbAllA p, ∃ cs : List ℤ,
        cs.length = (pbAf p).length ∧ x ∈ evalListLinComb (pbE p) cs (pbAf p)) :=
  rePred_preimage rePred_forall_mem_evalListLinComb
    ((primrec_pbE.pair primrec_pbAf).pair primrec_pbAllA).to_comp

private theorem rePred_isPrimePowBasisSpec :
    REPred (fun p : PPBCtx ↦ IsPrimePowBasisSpec p.1 p.2) :=
  (rePred_pb_h1.and (rePred_pb_h2.and (rePred_pb_h3.and (rePred_pb_h4.and (rePred_pb_h5.and
    (rePred_pb_h6.and (rePred_pb_h7.and (rePred_pb_h8.and
      (rePred_pb_h9.and rePred_pb_h10))))))))).of_eq fun _ ↦ Iff.rfl

private theorem findPrimePowBasisSpec :
    ∃ sel : ℕ × List ℕ × List ℕ × ℕ →. List ℕ × List ℕ × List ℕ, Partrec sel ∧
      (∀ q res, res ∈ sel q → IsPrimePowBasisSpec q res) ∧
      ∀ q, (sel q).Dom ↔ ∃ res, IsPrimePowBasisSpec q res :=
  PaperLib.REPred.exists_partrec_selector rePred_isPrimePowBasisSpec

private noncomputable def findPrimePowBasis
    (q : ℕ × List ℕ × List ℕ × ℕ) : Part (List ℕ × List ℕ × List ℕ) :=
  findPrimePowBasisSpec.choose q

private theorem partrec_findPrimePowBasis : Partrec findPrimePowBasis :=
  findPrimePowBasisSpec.choose_spec.1

private theorem findPrimePowBasis_dom_iff (q : ℕ × List ℕ × List ℕ × ℕ) :
    (findPrimePowBasis q).Dom ↔ ∃ res, IsPrimePowBasisSpec q res :=
  findPrimePowBasisSpec.choose_spec.2.2 q

private theorem findPrimePowBasis_sound {q : ℕ × List ℕ × List ℕ × ℕ}
    {res : List ℕ × List ℕ × List ℕ} (h : res ∈ findPrimePowBasis q) :
    IsPrimePowBasisSpec q res :=
  findPrimePowBasisSpec.choose_spec.2.1 q res h

private noncomputable def directSumDropZeroEquiv (ι : Type) [DecidableEq ι] (p k : ι → ℕ) :
    (⨁ i : {i : ι // 0 < k i}, ZMod (p i.1 ^ k i.1)) ≃+ ⨁ i : ι, ZMod (p i ^ k i) where
  toFun := DirectSum.toAddMonoid fun i ↦ DirectSum.of (fun j ↦ ZMod (p j ^ k j)) i.1
  invFun := DirectSum.toAddMonoid fun i ↦
    if h : 0 < k i then DirectSum.of (fun j : {i : ι // 0 < k i} ↦ ZMod (p j.1 ^ k j.1)) ⟨i, h⟩
    else 0
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x => simp [i.2]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [DirectSum.toAddMonoid_of]
      split_ifs with h
      · simp
      · have hk0 : k i = 0 := Nat.eq_zero_of_not_pos h
        have _ : Subsingleton (ZMod (p i ^ k i)) := by rw [hk0, pow_zero]; infer_instance
        simp [Subsingleton.elim x 0]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_add' := map_add _

private theorem addOrderOf_zmod_one_pos {n : ℕ} (hn : 1 < n) : addOrderOf (1 : ZMod n) = n := by
  have _ : NeZero n := ⟨by omega⟩
  exact ZMod.addOrderOf_one n

private theorem exists_isPrimePowBasisSpec {e a b fIdx : ℕ}
    (he : IsCompAbelianGroupIndex e) (ha : IsCompSubgroupIndex he a)
    (hb : IsCompSubgroupIndex he b) (hfinA : Finite (compSubgroup he ha))
    (_hfinB : Finite (compSubgroup he hb)) (hiso : IsGroupIsoIndex he ha hb fIdx)
    {allA allB : List ℕ} (hA_nodup : allA.Nodup) (hB_nodup : allB.Nodup)
    (hA_dom : ∀ x ∈ allA, x ∈ compSet (groupDomIdx e))
    (hB_dom : ∀ x ∈ allB, x ∈ compSet (groupDomIdx e))
    (hA_iff : ∀ x : CompGroup he, x.val ∈ allA ↔ x ∈ compSubgroup he ha)
    (hB_iff : ∀ x : CompGroup he, x.val ∈ allB ↔ x ∈ compSubgroup he hb) :
    ∃ res, IsPrimePowBasisSpec (e, allA, allB, fIdx) res := by
  classical
  let A := compSubgroup he ha
  let B := compSubgroup he hb
  obtain ⟨φ, hφ⟩ := (isGroupIsoIndex_def he ha hb fIdx).mp hiso
  have hcardAB : allB.length = allA.length := by
    rw [← natCard_eq_length_of_enum hA_nodup hA_dom hA_iff,
      ← natCard_eq_length_of_enum hB_nodup hB_dom hB_iff]
    exact Nat.card_congr φ.symm.toEquiv
  obtain ⟨ι, hι, p, hp, k, ⟨eA0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
  let ι' := {i : ι // 0 < k i}
  have _ : ∀ j : ι', NeZero (p j.1 ^ k j.1) := fun j ↦ ⟨pow_ne_zero _ (hp _).ne_zero⟩
  let eA : A ≃+ ⨁ i : ι', ZMod (p i.1 ^ k i.1) := eA0.trans (directSumDropZeroEquiv ι p k).symm
  obtain ⟨eFin⟩ := Trunc.nonempty (Fintype.truncEquivFin ι')
  let m := Fintype.card ι'
  let p' : Fin m → ℕ := fun i ↦ p (eFin.symm i).1
  let k' : Fin m → ℕ := fun i ↦ k (eFin.symm i).1
  have hp' : ∀ i : Fin m, (p' i).Prime := fun i ↦ hp _
  have hk' : ∀ i : Fin m, 0 < k' i := fun i ↦ (eFin.symm i).2
  let aGen : Fin m → A := fun i ↦
    eA.symm (DirectSum.of (fun j : ι' ↦ ZMod (p j.1 ^ k j.1)) (eFin.symm i) 1)
  let af : List ℕ := List.ofFn fun i : Fin m ↦ (aGen i).1.val
  let ps : List ℕ := List.ofFn p'
  let ks : List ℕ := List.ofFn k'
  refine ⟨(af, ps, ks), by simp [af, ps], by simp [ks, ps], hcardAB, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun pr hpr ↦ ?_, fun r hr ↦ ?_, fun i hi ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    simp only [af, List.getElem_ofFn]
    exact (hA_iff (aGen ⟨i, by simpa [af] using hi⟩).1).mpr (aGen _).2
  · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    simp only [af, List.getElem_ofFn]
    let ag := aGen ⟨i, by simpa [af] using hi⟩
    refine ⟨(φ ag).1.val, by rw [hφ ag]; exact Part.mem_some _, (hB_iff (φ ag).1).mpr (φ ag).2⟩
  · rcases List.mem_iff_getElem.mp hpr with ⟨i, hi, rfl⟩
    simp only [ps, List.getElem_ofFn]
    exact hp' _
  · rcases List.mem_iff_getElem.mp hr with ⟨i, hi, rfl⟩
    simp only [ks, List.getElem_ofFn]
    exact hk' _
  · have hi' : i < m := by simpa [af] using hi
    let idx : Fin m := ⟨i, hi'⟩
    have hps_i : ps.getD i 0 = p' idx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [ps] using hi')]
      simp [ps, idx]
    have hks_i : ks.getD i 0 = k' idx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [ks] using hi')]
      simp [ks, idx]
    have haf_i : af.getD i 0 = (aGen idx).1.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [af] using hi')]
      simp [af, idx]
    have h1lt : 1 < p' idx ^ k' idx := one_lt_pow₀ (hp' idx).one_lt (hk' idx).ne'
    have hord_gen : addOrderOf (aGen idx) = p' idx ^ k' idx := by
      rw [AddEquiv.addOrderOf_eq, addOrderOf_injective
        (DirectSum.of (fun j : ι' ↦ ZMod (p j.1 ^ k j.1)) (eFin.symm idx))
        (DirectSum.of_injective _) 1, addOrderOf_zmod_one_pos h1lt]
    rw [hps_i, hks_i, haf_i]
    refine ⟨?_, fun m₀ hm₀ ↦ ?_⟩
    · have hzeroA : (p' idx ^ k' idx) • aGen idx = 0 := by
        rw [← hord_gen, addOrderOf_nsmul_eq_zero]
      have hzeroE : (p' idx ^ k' idx) • (aGen idx).1 = 0 :=
        congrArg Subtype.val hzeroA
      rw [evalGroupNSMul_val, hzeroE, Part.mem_some_iff, CompGroup.zero_val]
    · rw [List.mem_range] at hm₀
      by_cases hm_pos : m₀ = 0
      · exact Or.inl hm_pos
      · refine Or.inr ⟨(m₀ • (aGen idx).1).val, by rw [evalGroupNSMul_val]; exact Part.mem_some _,
          fun h0 ↦ ?_⟩
        have hm0E : m₀ • (aGen idx).1 = 0 := CompGroup.ext (h0.trans (CompGroup.zero_val he).symm)
        have hm0A : m₀ • aGen idx = 0 := Subtype.ext hm0E
        have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hm0A
        rw [hord_gen] at hdvd
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm_pos) hm₀ hdvd
  · have hlen_pk : ps.length = ks.length := by simp [ps, ks]
    have hps_len : ps.length = m := by simp [ps]
    rw [powOrderList_prod_eq_fin_prod hlen_pk, ← natCard_eq_length_of_enum hA_nodup hA_dom hA_iff]
    have hprod_m : (∏ i : Fin ps.length, ps[i.1] ^ ks[i.1]'(hlen_pk ▸ i.2)) =
        ∏ i : Fin m, p' i ^ k' i := by
      refine Fintype.prod_equiv (finCongr hps_len) _ _ fun i ↦ ?_
      simp [ps, ks]
      rfl
    have hcard_i (i : Fin m) : Nat.card (ZMod (p' i ^ k' i)) = p' i ^ k' i := by
      have _ : NeZero (p' i ^ k' i) := ⟨pow_ne_zero _ (hp' i).ne_zero⟩
      exact Nat.card_zmod _
    rw [hprod_m]
    calc ∏ i : Fin m, p' i ^ k' i
        = ∏ i : Fin m, Nat.card (ZMod (p' i ^ k' i)) :=
          Finset.prod_congr rfl fun i _ ↦ (hcard_i i).symm
      _ = Nat.card (∀ i : Fin m, ZMod (p' i ^ k' i)) := (Nat.card_pi).symm
      _ = Nat.card (⨁ j : ι', ZMod (p j.1 ^ k j.1)) := by
          let e1 : (⨁ j : ι', ZMod (p j.1 ^ k j.1)) ≃+ ⨁ i : Fin m, ZMod (p' i ^ k' i) :=
            DirectSum.equivCongrLeft eFin
          exact Nat.card_congr (e1.trans (DirectSum.addEquivProd _)).toEquiv.symm
      _ = Nat.card A := Nat.card_congr eA.toEquiv.symm
  · have hx_dom : x ∈ compSet (groupDomIdx e) := hA_dom x hx
    let y : A := ⟨⟨x, hx_dom⟩, (hA_iff ⟨x, hx_dom⟩).mp hx⟩
    let d : ⨁ j : ι', ZMod (p j.1 ^ k j.1) := eA y
    let c : Fin m → ℤ := fun i ↦ ((d (eFin.symm i)).val : ℤ)
    have hc_sum : (∑ i : Fin m, c i • aGen i) = y := by
      apply eA.injective
      rw [map_sum]
      have hterm (i : Fin m) :
          eA (c i • aGen i) =
            DirectSum.of (fun j : ι' ↦ ZMod (p j.1 ^ k j.1)) (eFin.symm i) (d (eFin.symm i)) := by
        rw [map_zsmul]
        dsimp [aGen]
        rw [eA.apply_symm_apply, ← DirectSum.of_smul]
        congr 1
        dsimp [c]
        rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
      simp_rw [hterm]
      change (∑ i : Fin m, DirectSum.of (fun j : ι' ↦ ZMod (p j.1 ^ k j.1))
        (eFin.symm i) (d (eFin.symm i))) = d
      rw [Equiv.sum_comp eFin.symm (fun j : ι' ↦
        DirectSum.of (fun j : ι' ↦ ZMod (p j.1 ^ k j.1)) j (d j))]
      exact DirectSum.sum_univ_of d
    let cs : List ℤ := List.ofFn c
    refine ⟨cs, by simp [cs, af], ?_⟩
    let asE : List (CompGroup he) := List.ofFn fun i : Fin m ↦ (aGen i).1
    have hasE_len : asE.length = m := by simp [asE]
    have hcs_len : cs.length = asE.length := by simp [cs, asE]
    have haf_eq : af = asE.map CompGroup.val := by
      simp [af, asE, List.map_ofFn, Function.comp_def]
    rw [haf_eq, evalListLinComb_val he cs asE hcs_len, Part.mem_some_iff]
    have hsumE : (∑ i : Fin asE.length, cs[i.1]'(by omega) • asE[i.1]) = y.1 := by
      have h1 : y.1 = ∑ i : Fin m, c i • (aGen i).1 := by
        rw [← hc_sum]
        change A.subtype (∑ i : Fin m, c i • aGen i) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      rw [h1, ← Fin.sum_congr' (fun i : Fin m ↦ c i • (aGen i).1) hasE_len]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cs, asE]
      rfl
    exact (congrArg CompGroup.val hsumE).symm

private theorem isInternal_map_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {m : ℕ} (φ : A ≃+ B) {S : Fin m → AddSubgroup A} {T : Fin m → AddSubgroup B}
    (hST : ∀ i : Fin m, (S i).map φ.toAddMonoidHom = T i) (hS : DirectSum.IsInternal S) :
    DirectSum.IsInternal T := by
  have hST' : ∀ i : Fin m, AddSubgroup.map (↑φ : A →+ B) (S i) = T i := fun i ↦
    AddSubgroup.ext fun z ↦ by simpa using SetLike.ext_iff.mp (hST i) z
  let ψ : (⨁ i, S i) ≃+ ⨁ i, T i :=
    DirectSum.congrAddEquiv fun i ↦
      (φ.addSubgroupMap (S i)).trans (AddEquiv.addSubgroupCongr (hST' i))
  have hcomm : DirectSum.coeAddMonoidHom T ∘ ψ = φ ∘ DirectSum.coeAddMonoidHom S := by
    ext x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      change (DirectSum.coeAddMonoidHom T)
        (ψ.toAddMonoidHom (DirectSum.of (fun j ↦ ↥(S j)) i x)) =
        φ ((DirectSum.coeAddMonoidHom S) (DirectSum.of (fun j ↦ ↥(S j)) i x))
      dsimp only [ψ]
      rw [DirectSum.coe_congrAddEquiv, DirectSum.map_of, DirectSum.coeAddMonoidHom_of,
        DirectSum.coeAddMonoidHom_of]
      rfl
    | add x y hx hy =>
      simp only [Function.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  have hcomp : Function.Bijective (DirectSum.coeAddMonoidHom T ∘ ψ) := by
    rw [hcomm]; exact φ.bijective.comp hS
  exact (Function.Bijective.of_comp_iff (DirectSum.coeAddMonoidHom T) ψ.bijective).mp hcomp

private theorem isInternal_of_isPrimePowBasisSpec {e a b g h fIdx : ℕ}
    (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hfinA : Finite (compSubgroup he ha)) (_hfinB : Finite (compSubgroup he hb))
    (hiso : IsGroupIsoIndex he ha hb fIdx)
    {allA allB : List ℕ} (hA_nodup : allA.Nodup) (_hB_nodup : allB.Nodup)
    (hA_dom : ∀ x ∈ allA, x ∈ compSet (groupDomIdx e))
    (_hB_dom : ∀ x ∈ allB, x ∈ compSet (groupDomIdx e))
    (hA_iff : ∀ x : CompGroup he, x.val ∈ allA ↔ x ∈ compSubgroup he ha)
    (_hB_iff : ∀ x : CompGroup he, x.val ∈ allB ↔ x ∈ compSubgroup he hb)
    {af ps ks : List ℕ} (hspec : IsPrimePowBasisSpec (e, allA, allB, fIdx) (af, ps, ks)) :
    ∃ (asE bsE : List (CompGroup he)) (orders : List ℕ),
      asE.map CompGroup.val = af ∧
      evalPartMap evalCode fIdx af = Part.some (bsE.map CompGroup.val) ∧
      orders = powOrderList ps ks ∧
      bsE.length = asE.length ∧ orders.length = asE.length ∧
      IsInternalListTail asE (compSubgroup he hg) ⊤ ∧
      IsInternalListTail bsE (compSubgroup he hh) ⊤ ∧
      (∀ (i : ℕ) (hi : i < asE.length), ∃ p k : ℕ, p.Prime ∧
        (∀ ho : i < orders.length, orders[i]'ho = p ^ k) ∧
        addOrderOf asE[i] = p ^ k ∧
        (∀ hb' : i < bsE.length, addOrderOf (bsE[i]'hb') = p ^ k)) := by
  classical
  rcases hspec with
    ⟨hlen_ap, hlen_kp, _, haf_memA, _, hps_prime, hks_pos, hord_spec, hprod_len, hlin_span⟩
  let A := compSubgroup he ha
  let B := compSubgroup he hb
  obtain ⟨φ, hφ⟩ := (isGroupIsoIndex_def he ha hb fIdx).mp hiso
  let asA : List A := af.attach.map fun x ↦
    ⟨⟨x.1, hA_dom x.1 (haf_memA x.1 x.2)⟩, (hA_iff _).mp (haf_memA x.1 x.2)⟩
  let asE : List (CompGroup he) := asA.map Subtype.val
  let bsA : List B := asA.map φ
  let bsE : List (CompGroup he) := bsA.map Subtype.val
  let orders : List ℕ := powOrderList ps ks
  have hasA_len : asA.length = af.length := by simp [asA]
  have hasE_len : asE.length = af.length := by simp [asE, asA]
  have hasE_map : asE.map CompGroup.val = af := by
    simp [asE, asA, List.map_map, Function.comp_def]
  have hbsE_len : bsE.length = asE.length := by simp [bsE, bsA, asE]
  have hord_len : orders.length = asE.length := by
    simp [orders, powOrderList, hlen_ap.symm, hasE_len]
  have hbf_eval : evalPartMap evalCode fIdx af = Part.some (bsE.map CompGroup.val) := by
    let gFun : ℕ → ℕ := fun x ↦ if hx : ∃ y : A, y.1.val = x then (φ hx.choose).1.val else 0
    have hg_spec : ∀ y : A, gFun y.1.val = (φ y).1.val := fun y ↦ by
      have hex : ∃ z : A, z.1.val = y.1.val := ⟨y, rfl⟩
      have hchoose : hex.choose = y := Subtype.ext (CompGroup.ext hex.choose_spec)
      simp only [gFun, dite_eq_left hex, hchoose]
    have hpt : ∀ x ∈ af, evalCode fIdx x = Part.some (gFun x) := fun x hx ↦ by
      let y : A := ⟨⟨x, hA_dom x (haf_memA x hx)⟩, (hA_iff _).mp (haf_memA x hx)⟩
      change evalCode fIdx y.1.val = Part.some (gFun y.1.val)
      rw [hφ y, hg_spec y]
    rw [evalPartMap_eq hpt]
    congr 1
    rw [← hasE_map]
    simp only [asE, bsE, bsA, List.map_map, Function.comp_def]
    exact List.map_congr_left fun y _ ↦ hg_spec y
  have hord_each : ∀ (i : ℕ) (hi : i < asE.length), ∃ p k : ℕ, p.Prime ∧
      orders[i]'(hord_len ▸ hi) = p ^ k ∧
      addOrderOf asE[i] = p ^ k ∧
      addOrderOf (bsE[i]'(hbsE_len ▸ hi)) = p ^ k := by
    intro i hi
    have hiaf : i < af.length := hasE_len ▸ hi
    have hips : i < ps.length := hlen_ap ▸ hiaf
    have hiks : i < ks.length := hlen_kp ▸ hips
    let p := ps[i]
    let k := ks[i]
    have hp : p.Prime := hps_prime p (List.getElem_mem hips)
    have hk : 0 < k := hks_pos k (List.getElem_mem hiks)
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hps_get : ps.getD i 0 = p := by simp [List.getD_eq_getElem?_getD, hips, p]
    have hks_get : ks.getD i 0 = k := by simp [List.getD_eq_getElem?_getD, hiks, k]
    have haf_get : af.getD i 0 = asE[i].val := by
      have h1 : af.getD i 0 = af[i] := by simp [List.getD_eq_getElem?_getD, hiaf]
      have h2 : af[i] = asE[i].val := by
        calc af[i]
            = (asE.map CompGroup.val)[i]'(by simpa [hasE_map] using hiaf) := by simp [hasE_map]
          _ = asE[i].val := by simp
      exact h1.trans h2
    obtain ⟨hz0, hmin⟩ := hord_spec i (List.mem_range.mpr hiaf)
    rw [hps_get, hks_get, haf_get] at hz0 hmin
    have hns0 : (p ^ k) • asE[i] = 0 := by
      rw [evalGroupNSMul_val, Part.mem_some_iff, ← CompGroup.zero_val he] at hz0
      exact CompGroup.ext hz0.symm
    have hoa : addOrderOf asE[i] = p ^ k := by
      have hdvd : addOrderOf asE[i] ∣ p ^ k := addOrderOf_dvd_of_nsmul_eq_zero hns0
      have hpos : 0 < addOrderOf asE[i] := Nat.pos_of_dvd_of_pos hdvd hpk_pos
      have hle : addOrderOf asE[i] ≤ p ^ k := Nat.le_of_dvd hpk_pos hdvd
      by_contra hne
      have hlt : addOrderOf asE[i] < p ^ k := lt_of_le_of_ne hle hne
      rcases hmin (addOrderOf asE[i]) (List.mem_range.mpr hlt) with h0 | ⟨y, hy, hny⟩
      · exact hpos.ne' h0
      · rw [evalGroupNSMul_val, Part.mem_some_iff] at hy
        exact hny (by rw [hy, addOrderOf_nsmul_eq_zero, CompGroup.zero_val])
    have hob : addOrderOf (bsE[i]'(hbsE_len ▸ hi)) = p ^ k := by
      have hiA : i < asA.length := hasA_len ▸ hiaf
      have hasA_eq : (asA[i]'hiA).1 = asE[i] := by simp [asE]
      have hbsA_eq : bsE[i]'(hbsE_len ▸ hi) = (φ (asA[i]'hiA)).1 := by simp [bsE, bsA]
      rw [hbsA_eq]
      change addOrderOf (B.subtype (φ (asA[i]'hiA))) = p ^ k
      rw [addOrderOf_injective B.subtype Subtype.val_injective, AddEquiv.addOrderOf_eq,
        ← addOrderOf_injective A.subtype Subtype.val_injective]
      change addOrderOf (asA[i]'hiA).1 = p ^ k
      rw [hasA_eq]
      exact hoa
    have hord_i : orders[i]'(hord_len ▸ hi) = p ^ k := by
      have hget : orders[i]'(hord_len ▸ hi) =
          ((List.range ps.length).map fun j ↦ ps.getD j 0 ^ ks.getD j 0)[i]'(by
            simpa [List.length_map, List.length_range] using hips) := rfl
      rw [hget, List.getElem_map, List.getElem_range, hps_get, hks_get]
    exact ⟨p, k, hp, hord_i, hoa, hob⟩
  have hlen_ea : asE.length = asA.length := hasE_len.trans hasA_len.symm
  have hlen_oa : orders.length = asA.length := hord_len.trans hlen_ea
  let S : Fin asA.length → AddSubgroup A := fun i ↦ AddSubgroup.zmultiples asA[i.1]
  have hS_surj : Function.Surjective (DirectSum.coeAddMonoidHom S) := by
    intro y
    obtain ⟨cs, hcs_len, hcs_eval⟩ := hlin_span y.1.val ((hA_iff y.1).mpr y.2)
    have hlen_ce : cs.length = asE.length := hcs_len.trans hasE_len.symm
    have hlen_ca : cs.length = asA.length := hcs_len.trans hasA_len.symm
    rw [← hasE_map, evalListLinComb_val he cs asE hlen_ce,
      Part.mem_some_iff] at hcs_eval
    have hy_sum :
        y = ∑ i : Fin asA.length, cs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ca.symm) • asA[i.1] := by
      apply Subtype.ext
      change A.subtype y = A.subtype
        (∑ i : Fin asA.length, cs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ca.symm) • asA[i.1])
      rw [map_sum]
      refine CompGroup.ext (hcs_eval.trans ?_)
      congr 1
      rw [← Fin.sum_congr'
        (fun i : Fin asE.length ↦ cs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ce.symm) • asE[i.1])
        hlen_ea.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change cs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ca.symm) •
          asE[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ea.symm) =
        A.subtype (cs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ca.symm) • asA[i.1])
      rw [map_zsmul]
      simp [asE]
    let d : ⨁ i : Fin asA.length, S i := ∑ i : Fin asA.length,
      DirectSum.of (fun j ↦ ↥(S j)) i
        ⟨cs[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ca.symm) • asA[i.1],
          AddSubgroup.zsmul_mem_zmultiples _ _⟩
    refine ⟨d, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact hy_sum.symm
  have hS_card (i : Fin asA.length) :
      Nat.card (S i) = orders[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_oa.symm) := by
    obtain ⟨p, k, _, hord_i, hoa, _⟩ := hord_each i.1 (Nat.lt_of_lt_of_eq i.2 hlen_ea.symm)
    have hasA_val : (asA[i.1] : CompGroup he) =
        asE[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_ea.symm) := by simp [asE]
    rw [Nat.card_zmultiples, AddSubgroup.addOrderOf_mk, hasA_val, hoa, ← hord_i]
  have hS_fin (i : Fin asA.length) : Finite (S i) := by
    obtain ⟨p, k, hp, hord_i, _, _⟩ := hord_each i.1 (Nat.lt_of_lt_of_eq i.2 hlen_ea.symm)
    refine Nat.finite_of_card_ne_zero ?_
    rw [hS_card i, hord_i]
    exact pow_ne_zero k hp.ne_zero
  have hDS_fin : Finite (⨁ i : Fin asA.length, S i) :=
    Finite.of_equiv _ (DirectSum.addEquivProd _).symm.toEquiv
  have _ : Fintype (⨁ i : Fin asA.length, S i) := Fintype.ofFinite _
  have _ : Fintype A := Fintype.ofFinite A
  have hS_card_eq : Nat.card (⨁ i : Fin asA.length, S i) = Nat.card A := by
    have hprod_fin : (∏ i : Fin asA.length, Nat.card (S i)) = orders.prod := by
      calc ∏ i : Fin asA.length, Nat.card (S i)
          = ∏ i : Fin asA.length, orders[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_oa.symm) :=
            Finset.prod_congr rfl fun i _ ↦ hS_card i
        _ = orders.prod := by
            have hof : orders = List.ofFn fun i : Fin asA.length ↦
                orders[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_oa.symm) := by
              apply List.ext_getElem
              · simp [hlen_oa]
              · intro j hj1 hj2; simp
            conv_rhs => rw [hof]
            clear hof
            let g : Fin asA.length → ℕ :=
              fun i ↦ orders[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen_oa.symm)
            suffices ∀ {m : ℕ} (f : Fin m → ℕ), ∏ i : Fin m, f i = (List.ofFn f).prod from this g
            intro m
            induction m with
            | zero => intro f; simp
            | succ m ih => intro f; rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, ih]
    rw [Nat.card_congr (DirectSum.addEquivProd (fun i : Fin asA.length ↦ S i)).toEquiv,
      Nat.card_pi, hprod_fin, hprod_len, natCard_eq_length_of_enum hA_nodup hA_dom hA_iff]
  have hIntA : DirectSum.IsInternal S :=
    (Fintype.bijective_iff_surjective_and_card (DirectSum.coeAddMonoidHom S)).mpr
      ⟨hS_surj, by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hS_card_eq]⟩
  let T : Fin asA.length → AddSubgroup B :=
    fun i ↦ AddSubgroup.zmultiples (bsA[i.1]'(by simp [bsA]))
  have hST : ∀ i : Fin asA.length, (S i).map φ.toAddMonoidHom = T i := fun i ↦ by
    ext x
    simp only [S, T, AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff,
      AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      simp only [bsA, List.getElem_map]
      exact (map_zsmul φ z asA[i.1]).symm
    · rintro ⟨z, rfl⟩
      refine ⟨z • asA[i.1], ⟨z, rfl⟩, ?_⟩
      simp only [bsA, List.getElem_map]
      exact map_zsmul φ z asA[i.1]
  have hIntB : DirectSum.IsInternal T := isInternal_map_addEquiv φ hST hIntA
  have hIntA_tail : IsInternalListTail asE (compSubgroup he hg) ⊤ := by
    have hIntA' : DirectSum.IsInternal (fun idx : Fin (asA.length + 0) ↦
        AddSubgroup.zmultiples
          (Fin.append (fun i : Fin asA.length ↦ asA[i.1]) Fin.elim0 idx)) := by
      have heq : (fun idx : Fin (asA.length + 0) ↦
          AddSubgroup.zmultiples
            (Fin.append (fun i : Fin asA.length ↦ asA[i.1]) Fin.elim0 idx)) = S := by
        ext idx x
        have hcast : idx = Fin.castAdd 0 ⟨idx.1, idx.2⟩ := Fin.ext rfl
        rw [hcast, Fin.append_left]
        rfl
      rw [heq]; exact hIntA
    have hraw := isInternalListTail_of_isInternal_append hAG
      (fun i : Fin asA.length ↦ asA[i.1]) Fin.elim0 hIntA'
    have hlist : List.ofFn (fun i : Fin asA.length ↦ (asA[i.1] : CompGroup he)) ++
        List.ofFn (fun j : Fin 0 ↦ ((Fin.elim0 j : A) : CompGroup he)) = asE := by
      simp only [List.ofFn_zero, List.append_nil]
      apply List.ext_getElem
      · simp [asE]
      · intro i hi1 hi2; simp [asE]
    rwa [hlist] at hraw
  have hIntB_tail : IsInternalListTail bsE (compSubgroup he hh) ⊤ := by
    have hIntB' : DirectSum.IsInternal (fun idx : Fin (asA.length + 0) ↦
        AddSubgroup.zmultiples (Fin.append
          (fun i : Fin asA.length ↦ bsA[i.1]'(by simp [bsA])) Fin.elim0 idx)) := by
      have heq : (fun idx : Fin (asA.length + 0) ↦
          AddSubgroup.zmultiples (Fin.append
            (fun i : Fin asA.length ↦ bsA[i.1]'(by simp [bsA])) Fin.elim0 idx)) = T := by
        ext idx x
        have hcast : idx = Fin.castAdd 0 ⟨idx.1, idx.2⟩ := Fin.ext rfl
        rw [hcast, Fin.append_left]
        rfl
      rw [heq]; exact hIntB
    have hraw := isInternalListTail_of_isInternal_append hBH
      (fun i : Fin asA.length ↦ bsA[i.1]'(by simp [bsA])) Fin.elim0 hIntB'
    have hlist : List.ofFn (fun i : Fin asA.length ↦
          ((bsA[i.1]'(by simp [bsA]) : B) : CompGroup he)) ++
        List.ofFn (fun j : Fin 0 ↦ ((Fin.elim0 j : B) : CompGroup he)) = bsE := by
      simp only [List.ofFn_zero, List.append_nil]
      apply List.ext_getElem
      · simp [bsE, bsA]
      · intro i hi1 hi2; simp [bsE, bsA]
    rwa [hlist] at hraw
  exact ⟨asE, bsE, orders, hasE_map, hbf_eval, rfl, hbsE_len, hord_len, hIntA_tail, hIntB_tail,
    fun i hi ↦ by
      obtain ⟨p, k, hp, h1, h2, h3⟩ := hord_each i hi
      exact ⟨p, k, hp, fun _ ↦ h1, h2, fun _ ↦ h3⟩⟩

/-! ### Uniform computable finite cancellation operator (Theorem 1.2 Part 2) -/

private noncomputable def deveauUniformCancelFun
    (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) (x : ℕ) : Part ℕ :=
  let e := q.1
  let g := q.2.2.2.1
  let h := q.2.2.2.2.1
  let fIdx := q.2.2.2.2.2.1
  let aGens := q.2.2.2.2.2.2.1
  let bGens := q.2.2.2.2.2.2.2
  (enumerateGeneratedSubgroup (e, aGens)).bind fun allA ↦
    (enumerateGeneratedSubgroup (e, bGens)).bind fun allB ↦
      (findPrimePowBasis (e, allA, allB, fIdx)).bind fun res ↦
        (evalPartMap evalCode fIdx res.1).bind fun bf ↦
          evalCode (cancelPrimePowListIndex e g h res.1 bf (powOrderList res.2.1 res.2.2)) x

private abbrev DUCQ := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ
private abbrev DUCP := DUCQ × ℕ
private abbrev DUCR2 := (DUCP × List ℕ) × List ℕ
private abbrev DUCR3 := DUCR2 × (List ℕ × List ℕ × List ℕ)

private def duE (q : DUCQ) : ℕ := q.1
private def duG (q : DUCQ) : ℕ := q.2.2.2.1
private def duH (q : DUCQ) : ℕ := q.2.2.2.2.1
private def duFIdx (q : DUCQ) : ℕ := q.2.2.2.2.2.1
private def duAGens (q : DUCQ) : List ℕ := q.2.2.2.2.2.2.1
private def duBGens (q : DUCQ) : List ℕ := q.2.2.2.2.2.2.2

private theorem primrec_duE : Primrec duE := Primrec.fst
private theorem primrec_duG : Primrec duG :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
private theorem primrec_duH : Primrec duH :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
private theorem primrec_duFIdx : Primrec duFIdx :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp Primrec.snd))))
private theorem primrec_duAGens : Primrec duAGens :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
private theorem primrec_duBGens : Primrec duBGens :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))

private theorem partrec_duA :
    Partrec (fun p : DUCP ↦ enumerateGeneratedSubgroup (duE p.1, duAGens p.1)) :=
  partrec_enumerateGeneratedSubgroup.comp
    ((primrec_duE.comp Primrec.fst).pair (primrec_duAGens.comp Primrec.fst)).to_comp

private theorem partrec₂_duB :
    Partrec₂ (fun (p : DUCP) (_ : List ℕ) ↦
      enumerateGeneratedSubgroup (duE p.1, duBGens p.1)) :=
  (partrec_enumerateGeneratedSubgroup.comp
    (((primrec_duE.comp Primrec.fst).pair (primrec_duBGens.comp Primrec.fst)).comp
      Primrec.fst).to_comp).to₂

private theorem partrec₂_duBasis :
    Partrec₂ (fun (q : DUCP × List ℕ) (allB : List ℕ) ↦
      findPrimePowBasis (duE q.1.1, q.2, allB, duFIdx q.1.1)) := by
  have harg : Computable (fun r : DUCR2 ↦
      (duE r.1.1.1, r.1.2, r.2, duFIdx r.1.1.1)) :=
    (primrec_duE.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.snd.comp Computable.fst).pair
        (Computable.snd.pair
          (primrec_duFIdx.to_comp.comp
            (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
  exact (partrec_findPrimePowBasis.comp harg).of_eq
    (g := fun r : DUCR2 ↦ findPrimePowBasis (duE r.1.1.1, r.1.2, r.2, duFIdx r.1.1.1))
    fun _ ↦ rfl

private theorem partrec₂_duMapBf :
    Partrec₂ (fun (q : DUCR2) (res : List ℕ × List ℕ × List ℕ) ↦
      evalPartMap evalCode (duFIdx q.1.1.1) res.1) := by
  have hf : Computable (fun r : DUCR3 ↦ duFIdx r.1.1.1.1) :=
    primrec_duFIdx.to_comp.comp
      (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
  have hl : Computable (fun r : DUCR3 ↦ r.2.1) := Computable.fst.comp Computable.snd
  exact ((partrec₂_evalPartMap partrec₂_evalCode).comp hf hl).of_eq
    (g := fun r : DUCR3 ↦ evalPartMap evalCode (duFIdx r.1.1.1.1) r.2.1)
    fun _ ↦ rfl

private theorem computable_duCancel :
    Computable (fun r : DUCR3 × List ℕ ↦
      cancelPrimePowListIndex (duE r.1.1.1.1.1) (duG r.1.1.1.1.1) (duH r.1.1.1.1.1)
        r.1.2.1 r.2 (powOrderList r.1.2.2.1 r.1.2.2.2)) := by
  have hq : Primrec (fun r : DUCR3 × List ℕ ↦ r.1.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have he : Computable (fun r : DUCR3 × List ℕ ↦ duE r.1.1.1.1.1) :=
    (primrec_duE.comp hq).to_comp
  have hg : Computable (fun r : DUCR3 × List ℕ ↦ duG r.1.1.1.1.1) :=
    (primrec_duG.comp hq).to_comp
  have hh : Computable (fun r : DUCR3 × List ℕ ↦ duH r.1.1.1.1.1) :=
    (primrec_duH.comp hq).to_comp
  have haf : Computable (fun r : DUCR3 × List ℕ ↦ r.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hord : Computable (fun r : DUCR3 × List ℕ ↦ powOrderList r.1.2.2.1 r.1.2.2.2) :=
    (primrec₂_powOrderList.to_comp.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))).of_eq
      (g := fun r : DUCR3 × List ℕ ↦ powOrderList r.1.2.2.1 r.1.2.2.2) fun _ ↦ rfl
  have hpair : Computable (fun r : DUCR3 × List ℕ ↦
      (duE r.1.1.1.1.1, duG r.1.1.1.1.1, duH r.1.1.1.1.1,
        r.1.2.1, r.2, powOrderList r.1.2.2.1 r.1.2.2.2)) :=
    he.pair (hg.pair (hh.pair (haf.pair (Computable.snd.pair hord))))
  exact (computable_cancelPrimePowListIndex.comp hpair).of_eq
    (g := fun r : DUCR3 × List ℕ ↦
      cancelPrimePowListIndex (duE r.1.1.1.1.1) (duG r.1.1.1.1.1) (duH r.1.1.1.1.1)
        r.1.2.1 r.2 (powOrderList r.1.2.2.1 r.1.2.2.2))
    fun _ ↦ rfl

private theorem partrec₂_duEval :
    Partrec₂ (fun (q : DUCR3) (bf : List ℕ) ↦
      evalCode (cancelPrimePowListIndex (duE q.1.1.1.1) (duG q.1.1.1.1) (duH q.1.1.1.1)
        q.2.1 bf (powOrderList q.2.2.1 q.2.2.2)) q.1.1.1.2) := by
  have hx : Computable (fun r : DUCR3 × List ℕ ↦ r.1.1.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp
      (Primrec.fst.comp Primrec.fst)))).to_comp
  exact (partrec₂_evalCode.comp computable_duCancel hx).of_eq
    (g := fun r : DUCR3 × List ℕ ↦
      evalCode (cancelPrimePowListIndex (duE r.1.1.1.1.1) (duG r.1.1.1.1.1) (duH r.1.1.1.1.1)
        r.1.2.1 r.2 (powOrderList r.1.2.2.1 r.1.2.2.2)) r.1.1.1.1.2)
    fun _ ↦ rfl

private theorem partrec₂_deveauUniformCancelFun : Partrec₂ deveauUniformCancelFun :=
  (partrec_duA.bind (partrec₂_duB.bind (partrec₂_duBasis.bind
    (partrec₂_duMapBf.bind partrec₂_duEval).to₂).to₂).to₂).to₂.of_eq
    (g := fun p : DUCP ↦ deveauUniformCancelFun p.1 p.2) fun _ ↦ rfl

private theorem deveauUniformCancelIndexSpec :
    ∃ idx : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ → ℕ, Computable idx ∧
      ∀ q x, evalCode (idx q) x = deveauUniformCancelFun q x :=
  exists_computable_index_of_partrec₂ partrec₂_deveauUniformCancelFun

/-- Uniformly computes an isomorphism index `G → H` from group index `e`, subgroup indices
`a, b, g, h`, isomorphism index `fIdx : A → B`, and finite generator lists `aGens, bGens`. -/
noncomputable def deveauUniformCancelIndex (e a b g h fIdx : ℕ) (aGens bGens : List ℕ) : ℕ :=
  deveauUniformCancelIndexSpec.choose (e, a, b, g, h, fIdx, aGens, bGens)

/-- `deveauUniformCancelIndex` is computable in `(e, a, b, g, h, fIdx, aGens, bGens)`. -/
theorem computable_deveauUniformCancelIndex :
    Computable (fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ ↦
      deveauUniformCancelIndex q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
        q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2) :=
  deveauUniformCancelIndexSpec.choose_spec.1

private theorem evalCode_deveauUniformCancelIndex_raw
    (e a b g h fIdx : ℕ) (aGens bGens : List ℕ) (x : ℕ) :
    evalCode (deveauUniformCancelIndex e a b g h fIdx aGens bGens) x =
      deveauUniformCancelFun (e, a, b, g, h, fIdx, aGens, bGens) x :=
  deveauUniformCancelIndexSpec.choose_spec.2 (e, a, b, g, h, fIdx, aGens, bGens) x

attribute [local irreducible] evalListLinCombAux evalListLinComb enumerateGeneratedSubgroup
  powOrderList findPrimePowBasis deveauUniformCancelFun deveauUniformCancelIndex

/-- Correctness of `deveauUniformCancelIndex`: for any computable abelian group $\mathcal{G}_e$
with complementary subgroups $E = A \oplus G = B \oplus H$, finite $A$ and $B$, computable
isomorphism $f : A \to B$, and generator lists `aGens, bGens`, `deveauUniformCancelIndex` returns
an index of a computable group isomorphism $G \simeq_+ H$. -/
theorem isGroupIsoIndex_deveauUniformCancelIndex
    (e a b g h fIdx : ℕ) (aGens bGens : List ℕ)
    (he : IsCompAbelianGroupIndex e)
    (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
    (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h)
    (hAG : IsCompl (compSubgroup he ha) (compSubgroup he hg))
    (hBH : IsCompl (compSubgroup he hb) (compSubgroup he hh))
    (hfinA : Finite (compSubgroup he ha)) (hfinB : Finite (compSubgroup he hb))
    (hiso : IsGroupIsoIndex he ha hb fIdx)
    (haGens : IsSubgroupGeneratorList he ha aGens)
    (hbGens : IsSubgroupGeneratorList he hb bGens) :
    IsGroupIsoIndex he hg hh (deveauUniformCancelIndex e a b g h fIdx aGens bGens) := by
  obtain ⟨allA, hallA_eval, hA_nodup, hA_dom, hA_iff⟩ :=
    enumerateGeneratedSubgroup_spec he ha hfinA haGens
  obtain ⟨allB, hallB_eval, hB_nodup, hB_dom, hB_iff⟩ :=
    enumerateGeneratedSubgroup_spec he hb hfinB hbGens
  obtain ⟨⟨af, ps, ks⟩, hres_eval, hres_spec⟩ :
      ∃ res : List ℕ × List ℕ × List ℕ,
        findPrimePowBasis (e, allA, allB, fIdx) = Part.some res ∧
        IsPrimePowBasisSpec (e, allA, allB, fIdx) res := by
    have hdom_basis : (findPrimePowBasis (e, allA, allB, fIdx)).Dom :=
      (findPrimePowBasis_dom_iff (e, allA, allB, fIdx)).mpr
        (exists_isPrimePowBasisSpec he ha hb hfinA hfinB hiso hA_nodup hB_nodup hA_dom hB_dom
          hA_iff hB_iff)
    exact ⟨_, Part.eq_some_iff.mpr (Part.get_mem hdom_basis),
      findPrimePowBasis_sound (Part.get_mem hdom_basis)⟩
  obtain ⟨asE, bsE, orders, hasE_map, hbf_eval, hord_eq, hbsE_len, hord_len, hIntA, hIntB, hord⟩ :=
    isInternal_of_isPrimePowBasisSpec he ha hb hg hh hAG hBH hfinA hfinB hiso
      hA_nodup hB_nodup hA_dom hB_dom hA_iff hB_iff hres_spec
  let cIdx := cancelPrimePowListIndex e g h (asE.map CompGroup.val) (bsE.map CompGroup.val) orders
  have hcIdx : IsGroupIsoIndex he hg hh cIdx :=
    isGroupIsoIndex_cancelPrimePowListIndex he hg hh asE bsE orders hbsE_len hord_len
      hIntA hIntB fun i hi ↦ by
        obtain ⟨p, k, hp, ho, ha', hb'⟩ := hord i hi
        exact ⟨p, k, hp, ho _, ha', hb' _⟩
  rcases (isGroupIsoIndex_def he hg hh cIdx).mp hcIdx with ⟨φ, hφ⟩
  rw [isGroupIsoIndex_def]
  refine ⟨φ, fun x ↦ ?_⟩
  rw [evalCode_deveauUniformCancelIndex_raw, deveauUniformCancelFun]
  dsimp only
  rw [hallA_eval, Part.bind_some, hallB_eval, Part.bind_some, hres_eval, Part.bind_some,
    hbf_eval, Part.bind_some, ← hasE_map, ← hord_eq]
  exact hφ x

/-- **Deveau's Uniform Finite Cancellation Theorem (Theorem 1.2 Part 2)**: there exists a single
computable function `F` which, given indices `(e, a, b, g, h)` for a computable abelian group $E$
and computable subgroups $E = A \oplus G = B \oplus H$ with $A, B$ finite, an index `fIdx` of a
computable isomorphism $f : A \to B$, and finite generator lists `aGens, bGens` for $A$ and $B$,
outputs an index of a computable isomorphism $G \simeq_+ H$. -/
theorem deveau_uniform_finite_cancellation :
    ∃ F : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ → ℕ, Computable F ∧
      ∀ (e a b g h fIdx : ℕ) (aGens bGens : List ℕ)
        (he : IsCompAbelianGroupIndex e)
        (ha : IsCompSubgroupIndex he a) (hb : IsCompSubgroupIndex he b)
        (hg : IsCompSubgroupIndex he g) (hh : IsCompSubgroupIndex he h),
        IsCompl (compSubgroup he ha) (compSubgroup he hg) →
        IsCompl (compSubgroup he hb) (compSubgroup he hh) →
        Finite (compSubgroup he ha) →
        Finite (compSubgroup he hb) →
        IsGroupIsoIndex he ha hb fIdx →
        IsSubgroupGeneratorList he ha aGens →
        IsSubgroupGeneratorList he hb bGens →
        IsGroupIsoIndex he hg hh (F (e, a, b, g, h, fIdx, aGens, bGens)) :=
  ⟨fun q ↦ deveauUniformCancelIndex q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2,
    computable_deveauUniformCancelIndex,
    fun e a b g h fIdx aGens bGens he ha hb hg hh hAG hBH hfinA hfinB hiso haGens hbGens ↦
      isGroupIsoIndex_deveauUniformCancelIndex e a b g h fIdx aGens bGens
        he ha hb hg hh hAG hBH hfinA hfinB hiso haGens hbGens⟩

end Papers.arxiv_2309_01844

