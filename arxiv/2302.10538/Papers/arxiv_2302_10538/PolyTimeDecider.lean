module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Papers.arxiv_2302_10538.Defs
public import Papers.arxiv_2302_10538.MWLAlgorithm
public import Papers.arxiv_2302_10538.MWLAndLogic
public import Papers.arxiv_2302_10538.PolyTimeMWL

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Polynomial-Time Decidability of $\mathcal{L}_t^+$-Feasibility (`thm:main5`)

Defines `mwlDecider`, proves its correctness `mwlDecider_eq_true_iff` against `MWLEquiv`,
establishes polynomial-time computability of every stage of `mwlDecider` via `ArrayMachine`
combinators and `ComputableInPolyTime.iterate_unary`, and deduces Theorem 1.4 (`thm:main5`:
`lasserrePlusEquiv_inP`).

## Main declarations

* `Papers.arxiv_2302_10538.mwlDecider`: Boolean decider for `MWLEquiv t p.1.2 p.2.2`.
* `Papers.arxiv_2302_10538.mwlDecider_eq_true_iff`: exact equivalence with `MWLEquiv`.
* `Papers.arxiv_2302_10538.mwlDecider_polyTime`: `ComputableInPolyTime` certificate for
  `mwlDecider t`.
* `Papers.arxiv_2302_10538.lasserrePlusEquiv_inP`: Theorem 1.4 (`thm:main5`, `InP` membership of
  `LasserrePlusEquiv t` for all `t ≥ 1`).

## Source correspondence

Corresponds to Theorem 1.4 (`thm:main5`, Section 1.1) and Section 5 (`sec:polytime`) of
`final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph Computability

section DeciderAndCorrectness

/-- Boolean decider for `MWLEquiv t p.1.2 p.2.2` on
`SimpleGraph.FinGraph × SimpleGraph.FinGraph`. -/
@[expose] noncomputable def mwlDecider (t : ℕ)
    (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) : Bool :=
  let n₁ := nOf p.1; let n₂ := nOf p.2
  if decide (n₁ = n₂) then
    if decide (n₁ = 0) then true
    else
      let N := n₁ ^ (2 * t); let Mdim := 2 * N; let MN := mwlMatrixRun t p
      let okA := (List.range N).all fun a ↦ decide
        (((List.range N).filter fun a' ↦ MN.getD (a' * Mdim + a) false).length =
          ((List.range N).filter fun b' ↦ MN.getD ((N + b') * Mdim + a) false).length)
      let okB := (List.range N).all fun b ↦ decide
        (((List.range N).filter fun a' ↦ MN.getD (a' * Mdim + (N + b)) false).length =
          ((List.range N).filter fun b' ↦ MN.getD ((N + b') * Mdim + (N + b)) false).length)
      okA && okB
  else false

/-- Exact correctness of `mwlDecider`: for `1 ≤ t` and `p : FinGraph × FinGraph`,
`mwlDecider t p = true ↔ MWLEquiv t p.1.2 p.2.2`. -/
theorem mwlDecider_eq_true_iff {t : ℕ} (ht : 1 ≤ t)
    (p : SimpleGraph.FinGraph × SimpleGraph.FinGraph) :
    mwlDecider t p = true ↔ MWLEquiv t p.1.2 p.2.2 := by
  classical
  rcases p with ⟨⟨n₁, G⟩, ⟨n₂, H⟩⟩
  rw [mwlDecider]; simp only [nOf_eq]
  by_cases hn12 : n₁ = n₂
  · subst hn12
    by_cases hn0 : n₁ = 0
    · subst hn0; simp only [↓reduceIte, decide_true, true_iff]
      intro r; rw [mwlEquivAt_def]; dsimp only
      have hempty : IsEmpty ((Fin t → Fin 0) × (Fin t → Fin 0)) :=
        ⟨fun q ↦ Fin.elim0 (q.1 ⟨0, ht⟩)⟩
      simp [Finset.univ_eq_empty]
    · have hn : 0 < n₁ := Nat.pos_of_ne_zero hn0
      simp only [decide_true, hn0, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      rw [mwlEquiv_iff_mwlEquivAt_bound t G H]; dsimp only; rw [mwlEquivAt_def]; dsimp only
      have hcard_fin : @Fintype.card (Fin n₁) (Fintype.ofFinite (Fin n₁)) = n₁ := by
        convert Fintype.card_fin n₁
      rw [hcard_fin]
      let N := n₁ ^ (2 * t); let Mdim := 2 * N
      let MN := mwlMatrixRun t (⟨n₁, G⟩, ⟨n₁, H⟩)
      have hMN : MatrixCorrect t n₁ hn G H N MN := mwlMatrixRun_correct hn G H
      have hcnt (bH : Bool) (x : ℕ) (hx : x < Mdim) :
          ((List.range N).filter fun i ↦
              MN.getD ((if bH then N + i else i) * Mdim + x) false).length =
            (Finset.univ.val.map fun q : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
              if bH then mwlColor H t N q.1 q.2 else mwlColor G t N q.1 q.2).count
              (sumColor G H t N (decodeSumPair n₁ t x hn)) := by
        let target := sumColor G H t N (decodeSumPair n₁ t x hn)
        have hfilt := filter_range_length_eq_count (finPairEquiv n₁ t hn)
          (fun i ↦ MN.getD ((if bH then N + i else i) * Mdim + x) false)
          (fun q : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦ decide
            ((if bH then mwlColor H t N q.1 q.2 else mwlColor G t N q.1 q.2) = target))
          fun i ↦ by
            rw [Bool.eq_iff_iff, decide_eq_true_eq]
            cases bH
            · have h := hMN.2 i.1 x (by omega) hx
              rw [decodeSumPair_lt hn i.2] at h; exact h
            · have h := hMN.2 (N + i.1) x (by omega) hx
              rw [decodeSumPair_ge hn (by omega : n₁ ^ (2 * t) ≤ N + i.1),
                show N + i.1 - n₁ ^ (2 * t) = i.1 by omega] at h
              exact h
        rw [hfilt]; simp only [decide_eq_true_eq, count_map_univ]; rfl
      have hmem (bH : Bool) (c : MWLColor t N)
          (hc : c ∈ Finset.univ.val.map fun q : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
            if bH then mwlColor H t N q.1 q.2 else mwlColor G t N q.1 q.2) :
          ∃ idx < N, c =
            sumColor G H t N (decodeSumPair n₁ t (if bH then N + idx else idx) hn) := by
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hc
        rcases hc with ⟨q, rfl⟩
        let i := (finPairEquiv n₁ t hn).symm q
        refine ⟨i.1, i.2, ?_⟩
        have hq : pairOfNat n₁ t i.1 hn = q := (finPairEquiv n₁ t hn).apply_symm_apply q
        cases bH
        · simp only [Bool.false_eq_true, ↓reduceIte, decodeSumPair_lt hn i.2, hq]; rfl
        · simp only [↓reduceIte]
          rw [decodeSumPair_ge hn (by omega : n₁ ^ (2 * t) ≤ N + i.1),
            show N + i.1 - n₁ ^ (2 * t) = i.1 by omega, hq]; rfl
      have hM_congr :
          ((Finset.univ.val.map fun p : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
              mwlColor G t N p.1 p.2) =
            Finset.univ.val.map fun q : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
              mwlColor H t N q.1 q.2) ↔
          (let _ : Fintype (Fin n₁) := Fintype.ofFinite (Fin n₁)
           let _ : DecidableEq (Fin n₁) := Classical.decEq (Fin n₁)
           (Finset.univ.val.map fun p : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
              mwlColor G t N p.1 p.2) =
            Finset.univ.val.map fun q : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
              mwlColor H t N q.1 q.2) := by congr!
      rw [← hM_congr]
      have hcntG := fun x (hx : x < Mdim) ↦ by simpa [N, Mdim, MN] using hcnt false x hx
      have hcntH := fun x (hx : x < Mdim) ↦ by simpa [N, Mdim, MN] using hcnt true x hx
      constructor
      · rintro ⟨hA, hB⟩; refine Multiset.ext.mpr fun c ↦ ?_
        by_cases hca : c ∈ Finset.univ.val.map fun q : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
            mwlColor G t N q.1 q.2
        · obtain ⟨a, ha, rfl⟩ := hmem false c (by simpa using hca)
          have hAa := hA a ha; simp only [List.getD_eq_getElem?_getD] at hAa
          simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [N]
          rw [← hcntG a (by omega), ← hcntH a (by omega)]; exact hAa
        · by_cases hcb : c ∈ Finset.univ.val.map fun q : (Fin t → Fin n₁) × (Fin t → Fin n₁) ↦
              mwlColor H t N q.1 q.2
          · obtain ⟨b, hb, rfl⟩ := hmem true c (by simpa using hcb)
            have hBb := hB b hb; simp only [List.getD_eq_getElem?_getD] at hBb
            simp only [↓reduceIte]; dsimp only [N]
            rw [← hcntG (n₁ ^ (2 * t) + b) (by omega), ← hcntH (n₁ ^ (2 * t) + b) (by omega)]
            exact hBb
          · rw [Multiset.count_eq_zero.mpr hca, Multiset.count_eq_zero.mpr hcb]
      · intro hmult; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · simp only [List.getD_eq_getElem?_getD]
          rw [hcntG a (by omega), hcntH a (by omega), hmult]
        · simp only [List.getD_eq_getElem?_getD]
          rw [hcntG (N + b) (by omega), hcntH (N + b) (by omega), hmult]
  · simp only [hn12, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff]
    intro hmwl; have hc := hmwl.card_eq ht; simp only [Fintype.card_fin] at hc; exact hn12 hc

end DeciderAndCorrectness

section PolyTimeCombinators

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma add_pt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma sub_pt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma mul_pt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma div_pt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma mod_pt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma lt_pt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma eq_pt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma getD_pt {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool}
    {i : α → ℕ} (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma pow_const_pt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (k : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simpa using pconst (ea := ea) (eb := unaryUnit) 1
  | succ k ih => exact (mul_pt ih hf).of_eq fun x ↦ (pow_succ (f x) k).symm

private lemma list_all_pt {α αΓ β : Type} [Finite αΓ] {ea : α → List αΓ} (L : List β)
    (P : β → α → Bool) (hP : ∀ b ∈ L, ComputableInPolyTime ea encodeBool (P b)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ L.all fun b ↦ P b x) := by
  induction L with
  | nil => simpa using pconst (ea := ea) (eb := encodeBool) true
  | cons b L' ih =>
    exact ((hP b (by simp)).and (ih fun c hc ↦ hP c (by simp [hc]))).of_eq fun _ ↦ rfl

private lemma list_sum_pt {α αΓ β : Type} [Finite αΓ] {ea : α → List αΓ} (L : List β)
    (f : β → α → ℕ) (hf : ∀ b ∈ L, ComputableInPolyTime ea unaryUnit (f b)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (L.map fun b ↦ f b x).sum) := by
  induction L with
  | nil => simpa using pconst (ea := ea) (eb := unaryUnit) 0
  | cons b L' ih =>
    exact (add_pt (hf b (by simp)) (ih fun c hc ↦ hf c (by simp [hc]))).of_eq fun _ ↦ rfl

end PolyTimeCombinators

section PolyTimeDeciderProof

private noncomputable abbrev PairEnc :=
  encodeProdList SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph

private lemma encodeFinGraph_pt :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma nOf_pt : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit nOf :=
  (computableInPolyTime_length SimpleGraph.encodeFinGraph).comp computableInPolyTime_isqrt_unary

private lemma adjBit_pt {α αΓ : Type} {ea : α → List αΓ}
    {p : α → FinGraph × FinGraph} {n N a u v : α → ℕ}
    (hp : ComputableInPolyTime ea PairEnc p) (hn : ComputableInPolyTime ea unaryUnit n)
    (hN : ComputableInPolyTime ea unaryUnit N) (ha : ComputableInPolyTime ea unaryUnit a)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool (fun x ↦ adjBit (p x) (n x) (N x) (a x) (u x) (v x)) :=
  let idx := add_pt (mul_pt hu hn) hv
  (ComputableInPolyTime.ite (lt_pt ha hN)
    (getD_pt ((hp.comp pfst).comp encodeFinGraph_pt) idx)
    (getD_pt ((hp.comp psnd).comp encodeFinGraph_pt) idx)).of_eq
    fun x ↦ by rw [adjBit_apply]; simp

private lemma mwlInitMatrix_pt (t : ℕ) :
    ComputableInPolyTime PairEnc (id : List Bool → List Bool) (mwlInitMatrix t) := by
  let enc := encodeProdList PairEnc unaryUnit
  have hp : ComputableInPolyTime enc PairEnc Prod.fst := pfst
  have hab : ComputableInPolyTime enc unaryUnit Prod.snd := psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ nOf q.1.1) := hp.comp (pfst.comp nOf_pt)
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ nOf q.1.1 ^ (2 * t)) :=
    pow_const_pt hn (2 * t)
  have hMdim : ComputableInPolyTime enc unaryUnit (fun q ↦ 2 * nOf q.1.1 ^ (2 * t)) :=
    mul_pt (pconst 2) hN
  have ha : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2 / (2 * nOf q.1.1 ^ (2 * t))) :=
    div_pt hab hMdim
  have hb : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2 % (2 * nOf q.1.1 ^ (2 * t))) :=
    mod_pt hab hMdim
  have ha' : ComputableInPolyTime enc unaryUnit (fun q ↦
      if q.2 / (2 * nOf q.1.1 ^ (2 * t)) < nOf q.1.1 ^ (2 * t)
      then q.2 / (2 * nOf q.1.1 ^ (2 * t))
      else q.2 / (2 * nOf q.1.1 ^ (2 * t)) - nOf q.1.1 ^ (2 * t)) :=
    (ComputableInPolyTime.ite (lt_pt ha hN) ha (sub_pt ha hN)).of_eq fun _ ↦ by simp
  have hb' : ComputableInPolyTime enc unaryUnit (fun q ↦
      if q.2 % (2 * nOf q.1.1 ^ (2 * t)) < nOf q.1.1 ^ (2 * t)
      then q.2 % (2 * nOf q.1.1 ^ (2 * t))
      else q.2 % (2 * nOf q.1.1 ^ (2 * t)) - nOf q.1.1 ^ (2 * t)) :=
    (ComputableInPolyTime.ite (lt_pt hb hN) hb (sub_pt hb hN)).of_eq fun _ ↦ by simp
  have hentry : ComputableInPolyTime enc encodeBool (fun q ↦ mwlInitEntry t q.1 q.2) := by
    refine (list_all_pt (List.finRange (2 * t)) (fun i q ↦ (List.finRange (2 * t)).all fun j ↦
      let n := nOf q.1.1; let N := n ^ (2 * t); let Mdim := 2 * N
      let a := q.2 / Mdim; let b := q.2 % Mdim
      let a' := if a < N then a else a - N; let b' := if b < N then b else b - N
      let ai := (a' / n ^ i.1) % n; let aj := (a' / n ^ j.1) % n
      let bi := (b' / n ^ i.1) % n; let bj := (b' / n ^ j.1) % n
      (decide (ai = aj) == decide (bi = bj)) &&
        (adjBit q.1 n N a ai aj == adjBit q.1 n N b bi bj)) fun i _ ↦ ?_).of_eq fun _ ↦ rfl
    refine list_all_pt (List.finRange (2 * t)) _ fun j _ ↦ ?_
    have hai := mod_pt (div_pt ha' (pow_const_pt hn i.1)) hn
    have haj := mod_pt (div_pt ha' (pow_const_pt hn j.1)) hn
    have hbi := mod_pt (div_pt hb' (pow_const_pt hn i.1)) hn
    have hbj := mod_pt (div_pt hb' (pow_const_pt hn j.1)) hn
    exact (eq_pt hai haj).beq_bool (eq_pt hbi hbj) |>.and
      ((adjBit_pt hp hn hN ha hai haj).beq_bool (adjBit_pt hp hn hN hb hbi hbj))
  have hbound : ComputableInPolyTime PairEnc unaryUnit
      (fun p ↦ (2 * nOf p.1 ^ (2 * t)) * (2 * nOf p.1 ^ (2 * t))) :=
    let hM := mul_pt (pconst 2) (pow_const_pt (pfst.comp nOf_pt) (2 * t))
    mul_pt hM hM
  exact hbound.build_bool_list hentry

private lemma permIdx_pt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (t : ℕ) (σ : Equiv.Perm (Fin (2 * t))) {n a : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n) (ha : ComputableInPolyTime ea unaryUnit a) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ permIdx (n x) t σ (a x)) := by
  have hbase (g : α → ℕ) (hg : ComputableInPolyTime ea unaryUnit g) :
      ComputableInPolyTime ea unaryUnit (fun x ↦ permIdxBase (n x) t σ (g x)) :=
    list_sum_pt (List.finRange (2 * t))
      (fun k x ↦ ((g x / n x ^ (σ k).1) % n x) * n x ^ k.1)
      fun k _ ↦ mul_pt (mod_pt (div_pt hg (pow_const_pt hn (σ k).1)) hn) (pow_const_pt hn k.1)
  have hN := pow_const_pt hn (2 * t)
  exact (ComputableInPolyTime.ite (lt_pt ha hN) (hbase a ha)
    (add_pt hN (hbase (fun x ↦ a x - n x ^ (2 * t)) (sub_pt ha hN)))).of_eq
    fun x ↦ by rw [permIdx_apply]; simp

private lemma mwlHalfMatrix_pt (t : ℕ) :
    ComputableInPolyTime (encodeProdList PairEnc (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ mwlHalfMatrix t q.1 q.2) := by
  let enc0 := encodeProdList PairEnc (id : List Bool → List Bool)
  let enc := encodeProdList enc0 unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ nOf q.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp nOf_pt
  have hMdim := mul_pt (pconst 2) (pow_const_pt hn (2 * t))
  have ha := div_pt psnd hMdim
  have hb := mod_pt psnd hMdim
  have hM : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hentry : ComputableInPolyTime enc encodeBool (fun q ↦ mwlHalfEntry t q.1.1 q.1.2 q.2) :=
    list_all_pt (Finset.univ : Finset (Equiv.Perm (Fin (2 * t)))).toList
      (fun σ (q : ((FinGraph × FinGraph) × List Bool) × ℕ) ↦ q.1.2.getD
        (permIdx (nOf q.1.1.1) t σ (q.2 / (2 * nOf q.1.1.1 ^ (2 * t))) *
          (2 * nOf q.1.1.1 ^ (2 * t)) +
         permIdx (nOf q.1.1.1) t σ (q.2 % (2 * nOf q.1.1.1 ^ (2 * t)))) false)
      fun σ _ ↦ getD_pt hM
        (add_pt (mul_pt (permIdx_pt t σ hn ha) hMdim) (permIdx_pt t σ hn hb))
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun q ↦ (2 * nOf q.1.1 ^ (2 * t)) * (2 * nOf q.1.1 ^ (2 * t))) :=
    let hM := mul_pt (pconst 2) (pow_const_pt ((pfst.comp pfst).comp nOf_pt) (2 * t))
    mul_pt hM hM
  exact hbound.build_bool_list hentry

private lemma rowPair_pt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (t : ℕ)
    {n a w : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit n)
    (ha : ComputableInPolyTime ea unaryUnit a) (hw : ComputableInPolyTime ea unaryUnit w) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ rowPair (n x) t (a x) (w x)) :=
  let hNt := pow_const_pt hn t; let hN := pow_const_pt hn (2 * t)
  (ComputableInPolyTime.ite (lt_pt ha hN)
    (add_pt (mod_pt ha hNt) (mul_pt hNt hw))
    (add_pt (add_pt hN (mod_pt (sub_pt ha hN) hNt)) (mul_pt hNt hw))).of_eq
    fun x ↦ by rw [rowPair_apply]; simp

private lemma colPair_pt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (t : ℕ)
    {n w a : α → ℕ} (hn : ComputableInPolyTime ea unaryUnit n)
    (hw : ComputableInPolyTime ea unaryUnit w) (ha : ComputableInPolyTime ea unaryUnit a) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ colPair (n x) t (w x) (a x)) :=
  let hNt := pow_const_pt hn t; let hN := pow_const_pt hn (2 * t)
  (ComputableInPolyTime.ite (lt_pt ha hN)
    (add_pt hw (mul_pt hNt (div_pt ha hNt)))
    (add_pt (add_pt hN hw) (mul_pt hNt (div_pt (sub_pt ha hN) hNt)))).of_eq
    fun x ↦ by rw [colPair_apply]; simp

private lemma mwlMatchPair_pt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (t : ℕ)
    {n Mdim : α → ℕ} {M' : α → List Bool} {x w y w₁ : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hMdim : ComputableInPolyTime ea unaryUnit Mdim)
    (hM' : ComputableInPolyTime ea (id : List Bool → List Bool) M')
    (hx : ComputableInPolyTime ea unaryUnit x) (hw : ComputableInPolyTime ea unaryUnit w)
    (hy : ComputableInPolyTime ea unaryUnit y) (hw₁ : ComputableInPolyTime ea unaryUnit w₁) :
    ComputableInPolyTime ea encodeBool
      (fun z ↦ mwlMatchPair (n z) t (Mdim z) (M' z) (x z) (w z) (y z) (w₁ z)) :=
  (getD_pt hM' (add_pt (mul_pt (rowPair_pt t hn hx hw) hMdim) (rowPair_pt t hn hy hw₁))).and
    (getD_pt hM' (add_pt (mul_pt (colPair_pt t hn hw hx) hMdim) (colPair_pt t hn hw₁ hy)))

private lemma mwlSameMultiset_pt (t : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q ↦ mwlSameMultiset q.1.1 t q.1.2 q.2.1 q.2.2) := by
  let enc0 := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
    (encodeProdList unaryUnit unaryUnit)
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hNt0 : ComputableInPolyTime enc0 unaryUnit (fun q ↦ q.1.1 ^ t) := pow_const_pt hn0 t
  have hcnt (bLeft bRight : Bool) : ComputableInPolyTime (encodeProdList enc0 unaryUnit) unaryUnit
      (fun s ↦ ((List.range (s.1.1.1 ^ t)).filter fun w ↦
        mwlMatchPair s.1.1.1 t (2 * s.1.1.1 ^ (2 * t)) s.1.1.2
          (if bLeft then s.1.2.1 else s.1.2.2) w
          (if bRight then s.1.2.1 else s.1.2.2) s.2).length) := by
    let enc2 := encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit
    have hn : ComputableInPolyTime enc2 unaryUnit (fun u ↦ u.1.1.1.1) :=
      pfst.comp (pfst.comp hn0)
    have hMdim := mul_pt (pconst 2) (pow_const_pt hn (2 * t))
    have hM' : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun u ↦ u.1.1.1.2) :=
      pfst.comp (pfst.comp (pfst.comp psnd))
    have ha : ComputableInPolyTime enc2 unaryUnit (fun u ↦ u.1.1.2.1) :=
      pfst.comp (pfst.comp (psnd.comp pfst))
    have hb : ComputableInPolyTime enc2 unaryUnit (fun u ↦ u.1.1.2.2) :=
      pfst.comp (pfst.comp (psnd.comp psnd))
    cases bLeft <;> cases bRight
    · exact ((pfst.comp hNt0).count_lt
        (mwlMatchPair_pt t hn hMdim hM' hb psnd hb (pfst.comp psnd))).of_eq fun _ ↦ rfl
    · exact ((pfst.comp hNt0).count_lt
        (mwlMatchPair_pt t hn hMdim hM' hb psnd ha (pfst.comp psnd))).of_eq fun _ ↦ rfl
    · exact ((pfst.comp hNt0).count_lt
        (mwlMatchPair_pt t hn hMdim hM' ha psnd hb (pfst.comp psnd))).of_eq fun _ ↦ rfl
    · exact ((pfst.comp hNt0).count_lt
        (mwlMatchPair_pt t hn hMdim hM' ha psnd ha (pfst.comp psnd))).of_eq fun _ ↦ rfl
  have hc1 := hNt0.forall_lt (eq_pt (hcnt true true) (hcnt false true))
  have hc2 := hNt0.forall_lt (eq_pt (hcnt true false) (hcnt false false))
  exact (hc1.and hc2).of_eq fun _ ↦ rfl

private lemma mwlFullStep_pt (t : ℕ) :
    ComputableInPolyTime (encodeProdList PairEnc (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ mwlFullStep t q.1 q.2) := by
  let enc0 := encodeProdList PairEnc (id : List Bool → List Bool)
  let encM := encodeProdList enc0 (id : List Bool → List Bool)
  have hM' : ComputableInPolyTime enc0 encM (fun q ↦ (q, mwlHalfMatrix t q.1 q.2)) :=
    (computableInPolyTime_id enc0).prodMk (mwlHalfMatrix_pt t)
  let enc := encodeProdList encM unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun u ↦ nOf u.1.1.1.1) :=
    ((pfst.comp pfst).comp (pfst.comp pfst)).comp nOf_pt
  have hMdim := mul_pt (pconst 2) (pow_const_pt hn (2 * t))
  have hM'_in : ComputableInPolyTime enc (id : List Bool → List Bool) (fun u ↦ u.1.2) :=
    pfst.comp psnd
  have ha := div_pt psnd hMdim
  have hb := mod_pt psnd hMdim
  have hsame : ComputableInPolyTime enc encodeBool
      (fun u ↦ mwlSameMultiset (nOf u.1.1.1.1) t u.1.2
        (u.2 / (2 * nOf u.1.1.1.1 ^ (2 * t))) (u.2 % (2 * nOf u.1.1.1.1 ^ (2 * t)))) :=
    ((hn.prodMk hM'_in).prodMk (ha.prodMk hb)).comp (mwlSameMultiset_pt t)
  have hbuild := (mul_pt (mul_pt (pconst 2) (pow_const_pt ((pfst.comp pfst).comp (pfst.comp nOf_pt))
      (2 * t))) (mul_pt (pconst 2) (pow_const_pt ((pfst.comp pfst).comp (pfst.comp nOf_pt))
      (2 * t)))).build_bool_list ((getD_pt hM'_in psnd).and hsame)
  exact (hM'.comp hbuild).of_eq fun _ ↦ rfl

private lemma mwlMatrixRun_pt (t : ℕ) :
    ComputableInPolyTime PairEnc (id : List Bool → List Bool) (mwlMatrixRun t) := by
  let bound : FinGraph × FinGraph → ℕ := fun p ↦ nOf p.1 ^ (2 * t)
  have hbound : ComputableInPolyTime PairEnc unaryUnit bound :=
    pow_const_pt (pfst.comp nOf_pt) (2 * t)
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList PairEnc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun q ↦ mwlFullStep t q.1.1 q.2) :=
    ((pfst.comp pfst).prodMk psnd).comp (mwlFullStep_pt t)
  let S : Polynomial ℕ := Polynomial.C 4 * Polynomial.X ^ (2 * t)
  have hS : ∀ p j, j ≤ bound p →
      (iterUnary (fun q ↦ mwlFullStep t q.1.1 q.2) (mwlInitMatrix t) p j).length ≤
        S.eval (PairEnc p).length := fun p j _ ↦ by
    have hlen_step : ∀ k, (iterUnary (fun q ↦ mwlFullStep t q.1.1 q.2)
        (mwlInitMatrix t) p k).length = (2 * p.1.1 ^ (2 * t)) * (2 * p.1.1 ^ (2 * t)) := fun k ↦ by
      cases k with
      | zero => simp [iterUnary_zero]
      | succ k => simp [iterUnary_succ]
    have hp1 : p.1.1 * p.1.1 ≤ (PairEnc p).length := by
      simp [PairEnc, length_encodeProdList, length_encodeFinGraph]
    have hpow : p.1.1 ^ (4 * t) ≤ (PairEnc p).length ^ (2 * t) := by
      calc p.1.1 ^ (4 * t) = (p.1.1 * p.1.1) ^ (2 * t) := by
            rw [← sq, ← pow_mul]; ring_nf
        _ ≤ (PairEnc p).length ^ (2 * t) := Nat.pow_le_pow_left hp1 _
    rw [hlen_step j]
    have h4 : (2 * p.1.1 ^ (2 * t)) * (2 * p.1.1 ^ (2 * t)) = 4 * p.1.1 ^ (4 * t) := by
      calc (2 * p.1.1 ^ (2 * t)) * (2 * p.1.1 ^ (2 * t))
        _ = 4 * (p.1.1 ^ (2 * t) * p.1.1 ^ (2 * t)) := by ring
        _ = 4 * p.1.1 ^ (4 * t) := by rw [← pow_add]; ring_nf
    rw [h4]; simp only [S, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact Nat.mul_le_mul_left 4 hpow
  exact hbound.iterate_unary (mwlInitMatrix_pt t) hstep S hS

/-- Polynomial-time computability of `mwlDecider t` under `encodeProdList encodeFinGraph`. -/
theorem mwlDecider_polyTime (t : ℕ) :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph)
      encodeBool (mwlDecider t) := by
  have hn₁ : ComputableInPolyTime PairEnc unaryUnit (fun p ↦ nOf p.1) := pfst.comp nOf_pt
  have hn₂ : ComputableInPolyTime PairEnc unaryUnit (fun p ↦ nOf p.2) := psnd.comp nOf_pt
  have hN : ComputableInPolyTime PairEnc unaryUnit (fun p ↦ nOf p.1 ^ (2 * t)) :=
    pow_const_pt hn₁ (2 * t)
  let encM := encodeProdList PairEnc (id : List Bool → List Bool)
  have hprep : ComputableInPolyTime PairEnc encM (fun p ↦ (p, mwlMatrixRun t p)) :=
    (computableInPolyTime_id PairEnc).prodMk (mwlMatrixRun_pt t)
  have hcnt (bCol bRow : Bool) :
      ComputableInPolyTime (encodeProdList encM unaryUnit) unaryUnit
        (fun s ↦ ((List.range (nOf s.1.1.1 ^ (2 * t))).filter fun i ↦
          s.1.2.getD ((if bRow then nOf s.1.1.1 ^ (2 * t) + i else i) *
            (2 * nOf s.1.1.1 ^ (2 * t)) +
            (if bCol then nOf s.1.1.1 ^ (2 * t) + s.2 else s.2)) false).length) := by
    let enc2 := encodeProdList (encodeProdList encM unaryUnit) unaryUnit
    have hN2 : ComputableInPolyTime enc2 unaryUnit (fun u ↦ nOf u.1.1.1.1 ^ (2 * t)) :=
      (pfst.comp (pfst.comp pfst)).comp hN
    have hMdim := mul_pt (pconst 2) hN2
    have hMN : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun u ↦ u.1.1.2) :=
      pfst.comp (pfst.comp psnd)
    cases bCol <;> cases bRow
    · exact (((pfst.comp pfst).comp hN).count_lt
        (getD_pt hMN (add_pt (mul_pt psnd hMdim) (pfst.comp psnd)))).of_eq fun _ ↦ rfl
    · exact (((pfst.comp pfst).comp hN).count_lt
        (getD_pt hMN (add_pt (mul_pt (add_pt hN2 psnd) hMdim) (pfst.comp psnd)))).of_eq
        fun _ ↦ rfl
    · exact (((pfst.comp pfst).comp hN).count_lt
        (getD_pt hMN (add_pt (mul_pt psnd hMdim) (add_pt hN2 (pfst.comp psnd))))).of_eq
        fun _ ↦ rfl
    · exact (((pfst.comp pfst).comp hN).count_lt
        (getD_pt hMN (add_pt (mul_pt (add_pt hN2 psnd) hMdim) (add_pt hN2 (pfst.comp psnd))))).of_eq
        fun _ ↦ rfl
  have hokA := (pfst.comp hN).forall_lt (eq_pt (hcnt false false) (hcnt false true))
  have hokB := (pfst.comp hN).forall_lt (eq_pt (hcnt true false) (hcnt true true))
  have hcheck : ComputableInPolyTime PairEnc encodeBool (fun p ↦
      let N := nOf p.1 ^ (2 * t); let Mdim := 2 * N; let MN := mwlMatrixRun t p
      let okA := (List.range N).all fun a ↦ decide
        (((List.range N).filter fun a' ↦ MN.getD (a' * Mdim + a) false).length =
          ((List.range N).filter fun b' ↦ MN.getD ((N + b') * Mdim + a) false).length)
      let okB := (List.range N).all fun b ↦ decide
        (((List.range N).filter fun a' ↦ MN.getD (a' * Mdim + (N + b)) false).length =
          ((List.range N).filter fun b' ↦ MN.getD ((N + b') * Mdim + (N + b)) false).length)
      okA && okB) :=
    (hprep.comp (hokA.and hokB)).of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite (eq_pt hn₁ hn₂)
    (ComputableInPolyTime.ite (eq_pt hn₁ (pconst 0)) (pconst true) hcheck) (pconst false)).of_eq
    fun _ ↦ rfl

end PolyTimeDeciderProof

section MainTheorem

/-- Theorem `thm:main5`: for every `t ≥ 1`, level-`t` Lasserre feasibility with non-negativity
constraints (`LasserrePlusEquiv t`) is decidable in deterministic polynomial time. -/
theorem lasserrePlusEquiv_inP (t : ℕ) (ht : 1 ≤ t) :
    Computability.InP
      (Computability.encodeProdList SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph)
      {p : SimpleGraph.FinGraph × SimpleGraph.FinGraph | LasserrePlusEquiv t p.1.2 p.2.2} := by
  have hset : {p : SimpleGraph.FinGraph × SimpleGraph.FinGraph | LasserrePlusEquiv t p.1.2 p.2.2} =
      {p : SimpleGraph.FinGraph × SimpleGraph.FinGraph | mwlDecider t p = true} := by
    ext p; simp only [Set.mem_ofPred_eq]
    exact ((lasserrePlusEquiv_mwl_mt_tfae ht p.1.2 p.2.2).out 1 2).trans
      (mwlDecider_eq_true_iff ht p).symm
  rw [hset]
  exact Computability.InP.of_bool_computableInPolyTime (mwlDecider t) (mwlDecider_polyTime t)

end MainTheorem

end Papers.arxiv_2302_10538
