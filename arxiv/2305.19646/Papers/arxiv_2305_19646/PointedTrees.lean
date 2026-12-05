module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, Benjamin Siskind, "Part 1 of
   Martin’s Conjecture for order-preserving and measure-preserving functions", arXiv:2305.19646,
   https://arxiv.org/abs/2305.19646, DOI: https://doi.org/10.1090/jams/1046. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers
public import PaperLib.SetTheory.FineStructureDeterminacy.BorelDeterminacy
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames

import PaperLib.Computability.BushyTree.OraclePrefix
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Pointed Perfect Trees, Tree Thinning, and Martin's Cone Theorem

Pointed-perfect-tree framework for Lutz and Siskind (`arXiv:2305.19646`, JAMS 2024): cone subtrees,
Section 1.4 Proposition (`main.tex:352`), Lemmas 2.1, 2.2, 2.7 (`main.tex:438, 460, 534`), Martin's
Pointed Perfect Tree Theorem (Theorem 2.3), and Martin's Cone Theorem (Theorem 1.1).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Computability Descriptive Descriptive.Tree Encodable MeasureTheory PiNat Set
open PaperLib.Computability PaperLib.Oracle.Single TauCeti.Oracle.Single
open TopologicalSpace Topology

/-! ### Private relative-computability and list-prefix helpers -/

section Helpers
variable {O : Set (ℕ →. ℕ)} {α β : Type*} [Primcodable α] [Primcodable β]

private theorem cantorOracle_eq_coe (x : ℕ → Bool) :
    cantorOracle x = ((fun n ↦ Bool.toNat (x n)) : ℕ →. ℕ) := funext (cantorOracle_apply x)
private theorem computableIn_self (x : ℕ → Bool) : ComputableIn {cantorOracle x} x :=
  turingLe_iff_computableIn.mp (turingLe_refl x)
private theorem computableIn_of_eq {f g : α → β} (hf : ComputableIn O f) (h : ∀ a, f a = g a) :
    ComputableIn O g := RecursiveIn.of_eq hf fun a ↦ congrArg Part.some (h a)
private theorem computableIn_of_turingLe {x y : ℕ → Bool} (h : turingLe x y) {f : α → β}
    (hf : ComputableIn {cantorOracle x} f) : ComputableIn {cantorOracle y} f :=
  hf.subst fun _ hg ↦ (Set.mem_singleton_iff.mp hg) ▸ turingLe_iff_oracle.mp h
private theorem computableIn_cond {c : α → Bool} {f g : α → β} (hc : ComputableIn O c)
    (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O (fun a ↦ if c a then f a else g a) := computableIn_of_eq
  ((Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    ).computableIn.comp (hc.pair (hf.pair hg))) fun a ↦ by cases c a <;> rfl
private theorem computablePredIn_treeMem (T : tree Bool) :
    ComputablePredIn {cantorOracle (treeToCantor T)} (fun u : List Bool ↦ u ∈ T) :=
  computablePredIn_iff.mpr ⟨fun u ↦ treeToCantor T (encode u),
    (computableIn_self (treeToCantor T)).comp Primrec.encode.computableIn,
    fun u ↦ (treeToCantor_encode_eq_true_iff T u).symm⟩
private theorem turingLe_tree_of_computablePredIn {T : tree Bool} {a : ℕ → Bool}
    (h : ComputablePredIn {cantorOracle a} (fun u : List Bool ↦ u ∈ T)) :
    turingLe (treeToCantor T) a := by
  classical
  obtain ⟨dec, hdec, hdecp⟩ := computablePredIn_iff.mp h
  exact turingLe_iff_computableIn.mpr <| computableIn_of_eq
    (hdec.comp Primrec.list_ofNatBool.computableIn) fun n ↦ by
      rw [treeToCantor_def]
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact (hdecp _).symm)
private theorem computableIn_of_exists_sound {a : ℕ → Bool} {f : α → β} {P : (α × β) × ℕ → Prop}
    (hP : ComputablePredIn {cantorOracle a} P) (hex : ∀ x, ∃ m, P ((x, f x), m))
    (hsound : ∀ x b m, P ((x, b), m) → b = f x) : ComputableIn {cantorOracle a} f := by
  rw [cantorOracle_eq_coe] at hP ⊢
  exact computableIn_iff_rePredIn_graph.mpr <| hP.rePredIn_exists_nat.of_eq fun ⟨x, b⟩ ↦
    ⟨fun ⟨m, hm⟩ ↦ (hsound x b m hm).symm, fun h ↦ by dsimp only at h ⊢; exact h ▸ hex x⟩
private theorem computableIn_natFind {a : ℕ → Bool} {P : α → ℕ → Prop} [∀ x, DecidablePred (P x)]
    (hP : ComputablePredIn {cantorOracle a} (fun q : α × ℕ ↦ P q.1 q.2))
    (hex : ∀ x, ∃ m, P x m) : ComputableIn {cantorOracle a} (fun x ↦ Nat.find (hex x)) := by
  rw [cantorOracle_eq_coe] at hP ⊢
  refine computableIn_iff_rePredIn_graph.mpr ((hP.and (computablePredIn_forall_lt
    (P := fun x k ↦ ¬ P x k) hP.not)).rePredIn.of_eq fun ⟨x, m⟩ ↦ ⟨fun ⟨h1, h2⟩ ↦
      le_antisymm (Nat.find_min' _ h1) (not_lt.mp fun h ↦ h2 _ h (Nat.find_spec _)),
    fun hm ↦ by dsimp only at hm ⊢; rw [← hm]; exact ⟨Nat.find_spec _, fun _ ↦ Nat.find_min _⟩⟩)
private noncomputable def foldNatFind {P : List Bool → ℕ → Prop} [∀ s, DecidablePred (P s)]
    (hex : ∀ s, ∃ p, P s p) (p0 p1 : ℕ → List Bool) (w : List Bool) : List Bool :=
  w.foldl (fun acc b ↦ if b then p1 (Nat.find (hex acc)) else p0 (Nat.find (hex acc))) []
private theorem computableIn_foldNatFind {a : ℕ → Bool} {P : List Bool → ℕ → Prop}
    [∀ s, DecidablePred (P s)] (hex : ∀ s, ∃ p, P s p)
    (hP : ComputablePredIn {cantorOracle a} (fun q : List Bool × ℕ ↦ P q.1 q.2))
    {p0 p1 : ℕ → List Bool} (h0 : Primrec p0) (h1 : Primrec p1) :
    ComputableIn {cantorOracle a} (foldNatFind hex p0 p1) := by
  let f acc (b : Bool) := if b then p1 (Nat.find (hex acc)) else p0 (Nat.find (hex acc))
  have hf := (computableIn_natFind hP hex).comp
    (ComputableIn.snd.comp (ComputableIn.snd (α := List Bool) (β := ℕ × List Bool)))
  have hrec : ComputableIn₂ {cantorOracle a}
      (fun (w : List Bool) (q : ℕ × List Bool) ↦ f q.2 (w.getD q.1 false)) :=
    computableIn_cond ((Primrec.list_getD false).comp Primrec.fst
      (Primrec.fst.comp Primrec.snd)).computableIn
      (h1.computableIn.comp hf) (h0.computableIn.comp hf)
  refine computableIn_of_eq (ComputableIn.nat_rec Primrec.list_length.computableIn
    (ComputableIn.const []) hrec) fun w ↦ by
      have ht : ∀ k ≤ w.length, Nat.rec (motive := fun _ ↦ List Bool) []
          (fun j acc ↦ f acc (w.getD j false)) k = (w.take k).foldl f [] :=
        Nat.rec (fun _ ↦ rfl) fun k ih hk ↦ by
          have hlt := Nat.lt_of_succ_le hk; change f (Nat.rec [] _ k) (w.getD k false) = _
          rw [ih hlt.le, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
            List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt, Option.getD_some]
      simpa [foldNatFind] using ht w.length le_rfl
private theorem computablePredIn_isPrefix {f g : α → List Bool} (hf : ComputableIn O f)
    (hg : ComputableIn O g) : ComputablePredIn O (fun a ↦ f a <+: g a) :=
  (computablePredIn_eq hf (Primrec.list_take.computableIn.comp
    ((Primrec.list_length.computableIn.comp hf).pair hg))).of_eq
    fun _ ↦ List.prefix_iff_eq_take.symm
private def bitsOfNat (m k : ℕ) : List Bool := (List.range m).map (Nat.testBit k)
private theorem primrec₂_bitsOfNat : Primrec₂ bitsOfNat :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
private theorem exists_bitsOfNat (τ : List Bool) : ∃ k < 2 ^ τ.length, bitsOfNat τ.length k = τ :=
  let S : Finset ℕ := (Finset.range τ.length).filter (fun i ↦ τ.getD i false = true)
  ⟨Finset.equivBitIndices.symm S, Finset.equivBitIndices_symm_apply S ▸ Nat.geomSum_lt
    (by decide : 2 ≤ 2) fun _ hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
    List.ext_getElem (by simp [bitsOfNat]) fun i hi _ ↦ by
      have hlt : i < τ.length := by simpa [bitsOfNat] using hi
      simpa [bitsOfNat] using Bool.eq_iff_iff.mpr (show (Finset.equivBitIndices.symm S).testBit i =
        true ↔ τ[i] = true by simp [S, hlt, List.getD_eq_getElem?_getD])⟩
private theorem prefix_of_prefix_le {a b c : List Bool} (ha : a <+: c) (hb : b <+: c)
    (hle : a.length ≤ b.length) : a <+: b := by
  obtain ⟨_, rfl⟩ := hb; have ha' := congrArg (List.take a.length) (List.prefix_iff_eq_take.mp ha)
  rw [List.take_length, List.take_take, min_self, List.take_append_of_le_length hle] at ha'
  exact List.prefix_iff_eq_take.mpr ha'
private theorem exists_split_prefix : ∀ {a b : List Bool}, ¬ (a <+: b) → ¬ (b <+: a) →
    ∃ v x y, x ≠ y ∧ v ++ [x] <+: a ∧ v ++ [y] <+: b
  | [], _, h, _ => absurd List.nil_prefix h
  | _, [], _, h => absurd List.nil_prefix h
  | x :: a, y :: b, h1, h2 => if hxy : x = y then
      let ⟨v, c, d, hcd, ha, hb⟩ := exists_split_prefix (a := a) (b := b)
        (fun h ↦ h1 <| hxy ▸ List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        (fun h ↦ h2 <| hxy ▸ List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      ⟨x :: v, c, d, hcd, by simpa, by simpa [hxy]⟩
    else ⟨[], x, y, hxy, by simp, by simp⟩
private theorem seqPrefix_limit_of_chain {f : ℕ → List Bool} (hstep : ∀ n, f n <+: f (n + 1))
    (hlen : ∀ n, n ≤ (f n).length) (n : ℕ) :
    seqPrefix (fun i ↦ (f (i + 1)).getD i false) (f n).length = f n :=
  have hmono {m k} (h : m ≤ k) : f m <+: f k :=
    Nat.le_induction (List.prefix_refl _) (fun r _ ih ↦ ih.trans (hstep r)) k h
  List.ext_getElem (by simp) fun i hi _ ↦ by
    have hi1 : i < (f (i + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hlen _)
    simp only [getElem_seqPrefix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      Option.getD_some]
    rw [(hmono (le_max_right n (i + 1))).getElem hi1,
      ← (hmono (le_max_left n (i + 1))).getElem (by simpa using hi)]
private def listAnswers (τ : List Bool) (z : ℕ) : Option ℕ := (τ.map Bool.toNat)[z]?
private theorem listAnswers_seqPrefix (y : ℕ → Bool) {m z : ℕ} (hz : z < m) :
    listAnswers (seqPrefix y m) z = some (Bool.toNat (y z)) := by
  simp [listAnswers, List.getElem?_eq_getElem (by simpa using hz : z < (seqPrefix y m).length)]
private def evalOut (c : Code) (τ : List Bool) (m i : ℕ) : Option ℕ :=
  (Code.evaln (listAnswers τ) m c i).map Code.Halt.output
private theorem primrec_evalOut (c : Code) :
    Primrec (fun p : (List Bool × ℕ) × ℕ ↦ evalOut c p.1.1 p.1.2 p.2) :=
  Primrec.option_map (Code.primrec_evaln_list.comp <| (Primrec.list_map
    (Primrec.fst.comp Primrec.fst) (Primrec.cond Primrec.snd (Primrec.const 1)
      (Primrec.const 0)).to₂).pair <| (Primrec.snd.comp Primrec.fst).pair
        ((Primrec.const c).pair Primrec.snd)) (Code.Halt.primrec_output.comp Primrec.snd).to₂
private theorem evalOut_sound {c : Code} {τ : List Bool} {m i v : ℕ} {y : ℕ → Bool}
    (hy : y ∈ wordCylinder τ) (hev : evalOut c τ m i = some v) :
    v ∈ Code.eval (cantorOracle y) c i := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hev
  refine Code.evaln_sound hd fun z _ w hw ↦ ?_
  rw [listAnswers, List.getElem?_map, Option.map_eq_some_iff] at hw
  obtain ⟨b, hb, rfl⟩ := hw; obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rw [cantorOracle_apply, Part.mem_some_iff, mem_wordCylinder_iff.mp hy z hlt]
private theorem exists_evaln_cantor {c : Code} {y : ℕ → Bool} {i v : ℕ}
    (h : v ∈ Code.eval (cantorOracle y) c i) :
    ∃ k d, Code.evaln (fun z ↦ some (Bool.toNat (y z))) k c i = some d ∧ d.output = v :=
  Code.exists_evaln_eq_some_of_mem_eval
    (fun _ _ hw ↦ by rw [cantorOracle_apply, Part.mem_some_iff] at hw; simp [hw]) h
private theorem evalOut_seqPrefix {c : Code} {y : ℕ → Bool} {k m i : ℕ} {d : Code.Halt}
    (hkm : k ≤ m) (hev : Code.evaln (fun z ↦ some (Bool.toNat (y z))) k c i = some d) :
    evalOut c (seqPrefix y m) m i = some d.output := by
  simp [evalOut, Code.evaln_eq_some_of_eqOn (Code.evaln_mono hkm hev) fun _ hz ↦
    (listAnswers_seqPrefix y ((mem_Iio.mp hz).trans_le ((Code.evaln_use_le hev).trans hkm))).symm]
end Helpers

/-! ### Shared splitting-scheme tree builder (used in Lemma 2.7 and Theorem 2.3) -/

private structure SplittingScheme where
  φ : List Bool → List Bool
  nil_eq : φ [] = []
  mono : ∀ w b, φ w <+: φ (w ++ [b])
  incomp : ∀ w, ¬ (φ (w ++ [false]) <+: φ (w ++ [true])) ∧
    ¬ (φ (w ++ [true]) <+: φ (w ++ [false]))
private theorem SplittingScheme.length_le (S : SplittingScheme) (w : List Bool) :
    w.length ≤ (S.φ w).length :=
  List.reverseRecOn w (by simp [S.nil_eq]) fun w b ih ↦ by
    have hlt : (S.φ w).length < (S.φ (w ++ [b])).length := by
      by_contra! h; have heq := (S.mono w b).eq_of_length (le_antisymm (S.mono w b).length_le h)
      cases b; exacts [(S.incomp w).1 (heq ▸ S.mono w true), (S.incomp w).2 (heq ▸ S.mono w false)]
    simp only [List.length_append, List.length_singleton]; omega
private theorem SplittingScheme.prefix_mono (S : SplittingScheme) {w₁ w₂ : List Bool}
    (h : w₁ <+: w₂) : S.φ w₁ <+: S.φ w₂ :=
  let ⟨r, hr⟩ := h; hr ▸ List.reverseRecOn r (by simp) fun r b ih ↦ by
    rw [← List.append_assoc]; exact ih.trans (S.mono _ b)
private theorem SplittingScheme.not_prefix_of_ne (S : SplittingScheme) {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) : ¬ (S.φ w₁ <+: S.φ w₂) := fun hpref ↦ by
  obtain ⟨v, c, d, hcd, h1, h2⟩ := exists_split_prefix
    (fun h ↦ hne (h.eq_of_length hlen)) (fun h ↦ hne (h.eq_of_length hlen.symm).symm)
  rcases le_total (S.φ (v ++ [c])).length (S.φ (v ++ [d])).length with h | h
  · have := prefix_of_prefix_le ((S.prefix_mono h1).trans hpref) (S.prefix_mono h2) h
    cases c <;> cases d <;> simp_all [S.incomp]
  · have := prefix_of_prefix_le (S.prefix_mono h2) ((S.prefix_mono h1).trans hpref) h
    cases c <;> cases d <;> simp_all [S.incomp]
private def SplittingScheme.tree (S : SplittingScheme) : tree Bool where
  val := {u : List Bool | ∃ w : List Bool, w.length = u.length ∧ u <+: S.φ w}
  property := fun u a ⟨w, hwlen, hpref⟩ ↦
    have hu : u.length ≤ w.length := by simp at hwlen; omega
    ⟨w.take u.length, by simp [hu], prefix_of_prefix_le ((List.prefix_append u [a]).trans hpref)
      (S.prefix_mono (List.take_prefix u.length w))
      (by simpa [hu] using S.length_le (w.take u.length))⟩
private theorem SplittingScheme.mem_tree_φ (S : SplittingScheme) (w : List Bool) : S.φ w ∈ S.tree :=
  have := S.length_le w
  ⟨w ++ List.replicate ((S.φ w).length - w.length) false, by simp; omega,
    S.prefix_mono (List.prefix_append w _)⟩
private theorem SplittingScheme.isPerfectTree (S : SplittingScheme) : IsPerfectTree S.tree := by
  rw [isPerfectTree_def, isSacksTree_iff_nil_mem_and_forall_exists_isSplittingNode]
  refine ⟨⟨[], rfl, List.nil_prefix⟩, fun u ⟨w, _, huw⟩ ↦ ?_⟩
  obtain ⟨v, c, d, hcd, hvc, hvd⟩ := exists_split_prefix (S.incomp w).1 (S.incomp w).2
  have hw_le : (S.φ w).length ≤ v.length := by
    by_contra! hlt; have h1 := prefix_of_prefix_le hvc (S.mono w false) (by simp; omega)
    exact hcd (List.singleton_injective (List.append_cancel_left
      ((prefix_of_prefix_le (h1.trans (S.mono w true)) hvd (by simp)).eq_of_length (by simp))))
  have hvF := (List.prefix_append v [c]).trans hvc
  exact ⟨v, huw.trans (prefix_of_prefix_le (S.mono w false) hvF hw_le),
    mem_of_prefix hvF (S.mem_tree_φ _), c, d, hcd,
    mem_of_prefix hvc (S.mem_tree_φ _), mem_of_prefix hvd (S.mem_tree_φ _)⟩
private theorem SplittingScheme.turingLe_tree (S : SplittingScheme) {a : ℕ → Bool}
    (hφ : ComputableIn {cantorOracle a} S.φ) : turingLe (treeToCantor S.tree) a :=
  turingLe_tree_of_computablePredIn <| (computablePredIn_exists_lt_of_bound
    (Primrec.nat_pow.comp (Primrec.const 2) Primrec.list_length).computableIn
    (computablePredIn_isPrefix ComputableIn.fst (hφ.comp (primrec₂_bitsOfNat.computableIn.comp
      ((Primrec.list_length.comp Primrec.fst).computableIn.pair ComputableIn.snd))))).of_eq
    fun u ↦ ⟨fun ⟨k, _, hk⟩ ↦ ⟨bitsOfNat u.length k, by simp [bitsOfNat], hk⟩,
      fun ⟨w, hwl, hw⟩ ↦ let ⟨k, hk, hkw⟩ := exists_bitsOfNat w; ⟨k, hwl ▸ hk, by rwa [← hwl, hkw]⟩⟩
private theorem SplittingScheme.exists_branch_of_mem_body (S : SplittingScheme) {x : ℕ → Bool}
    (hx : x ∈ body S.tree) : ∃ b : ℕ → Bool, ∀ k : ℕ, x ∈ wordCylinder (S.φ (seqPrefix b k)) := by
  classical
  have hstep w (hw : x ∈ wordCylinder (S.φ w)) : ∃ b, x ∈ wordCylinder (S.φ (w ++ [b])) := by
    let N := max (S.φ (w ++ [false])).length (S.φ (w ++ [true])).length; obtain ⟨v, hv, hvp⟩ := hx N
    have hwN : w.length < v.length := by have h := S.length_le (w ++ [false]); simp at hv h; omega
    have hvw : v.take w.length = w := by
      by_contra hne; have h2 := S.prefix_mono (List.take_prefix w.length v)
      have h1 : S.φ w <+: S.φ v := (List.prefix_iff_eq_take.mpr <| by
        rw [take_seqPrefix, Nat.min_eq_left ((S.mono w false).length_le.trans (le_max_left _ _))]
        exact (mem_wordCylinder_iff_seqPrefix_eq.mp hw).symm).trans hvp
      rcases le_total (S.φ (v.take w.length)).length (S.φ w).length with h | h
      · exact S.not_prefix_of_ne (by simp [hwN.le]) hne (prefix_of_prefix_le h2 h1 h)
      · exact S.not_prefix_of_ne (by simp [hwN.le]) (Ne.symm hne) (prefix_of_prefix_le h1 h2 h)
    have hwb : w ++ [v[w.length]] <+: v := by
      simpa [hvw, List.take_add_one, List.getElem?_eq_getElem hwN]
        using List.take_prefix (w.length + 1) v
    have hle : (S.φ (w ++ [v[w.length]])).length ≤ N := by
      cases v[w.length]; exacts [le_max_left _ _, le_max_right _ _]
    exact ⟨v[w.length], mem_wordCylinder_iff_seqPrefix_eq.mpr <| by
      simpa [take_seqPrefix, Nat.min_eq_left hle] using (List.prefix_iff_eq_take.mp
        (prefix_of_prefix_le (S.prefix_mono hwb) hvp (by simpa using hle))).symm⟩
  let go : ℕ → {w : List Bool // x ∈ wordCylinder (S.φ w)} := Nat.rec
    ⟨[], mem_wordCylinder_iff_seqPrefix_eq.mpr (by simp [S.nil_eq])⟩
    fun _ p ↦ ⟨p.1 ++ [(hstep p.1 p.2).choose], (hstep p.1 p.2).choose_spec⟩
  exact ⟨fun k ↦ (hstep (go k).1 (go k).2).choose, fun k ↦ (Nat.rec rfl
    (fun _ ih ↦ by rw [seqPrefix_succ, ih]) k : seqPrefix _ k = (go k).1) ▸ (go k).2⟩

/-! ### 1. Cone subtrees of pointed perfect trees -/

/-- Every cone subtree `T_σ` is Turing reducible to `T`. -/
theorem turingLe_coneSubtree {T : tree Bool} (σ : List Bool) :
    turingLe (treeToCantor (Descriptive.Tree.coneSubtree T σ)) (treeToCantor T) :=
  turingLe_tree_of_computablePredIn <| (computablePredIn_treeMem T).and <|
    (computablePredIn_isPrefix ComputableIn.id (ComputableIn.const σ)).or
      (computablePredIn_isPrefix (ComputableIn.const σ) ComputableIn.id)
/-- Every cone subtree `T_σ` (`σ ∈ T`) of a pointed perfect tree `T` is a pointed perfect tree. -/
theorem IsPointedPerfectTree.coneSubtree {T : tree Bool} (hT : IsPointedPerfectTree T)
    {σ : List Bool} (hσ : σ ∈ T) : IsPointedPerfectTree (Descriptive.Tree.coneSubtree T σ) :=
  ⟨hT.1.coneSubtree hσ, fun x hx ↦
    turingLe_trans (turingLe_coneSubtree σ) (hT.2 x (body_mono (coneSubtree_le T σ) hx))⟩

/-! ### 2. Proposition (Section 1.4, `main.tex:352`): pointed perfect trees cover a cone -/

/-- Proposition (Section 1.4, `main.tex:352`): if `T` is a pointed perfect tree, then every
`x ∈ Cone(T)` is Turing equivalent to some branch `y ∈ [T]`. -/
theorem IsPointedPerfectTree.exists_mem_body_turingEquiv {T : tree Bool}
    (hT : IsPointedPerfectTree T) {x : ℕ → Bool} (hx : x ∈ turingCone (treeToCantor T)) :
    ∃ y ∈ body T, turingEquiv x y := by
  classical
  let Q u p := u ∉ T ∨ (u <+: List.ofNatBool p ∧ List.ofNatBool p ++ [false] ∈ T ∧
    List.ofNatBool p ++ [true] ∈ T)
  have hex : ∀ u, ∃ p, Q u p := fun u ↦ if hu : u ∈ T then
      let ⟨v, huv, _, a, b, hab, ha, hb⟩ := hT.1.exists_isSplittingNode hu
      ⟨encode v, Or.inr (by rw [List.ofNatBool_encode]; cases a <;> cases b <;> simp_all)⟩
    else ⟨0, Or.inl hu⟩
  let splitNode u := List.ofNatBool (Nat.find (hex u))
  have hsp {u} (hu : u ∈ T) :
      u <+: splitNode u ∧ splitNode u ++ [false] ∈ T ∧ splitNode u ++ [true] ∈ T :=
    (Nat.find_spec (hex u)).resolve_left (not_not.mpr hu)
  let navNode : ℕ → List Bool := fun n ↦ n.rec [] fun k u ↦ splitNode u ++ [x k]
  have hnav_mem n : navNode n ∈ T := Nat.rec hT.1.nil_mem (fun k ih ↦ by
    change splitNode (navNode k) ++ [x k] ∈ T; cases x k; exacts [(hsp ih).2.1, (hsp ih).2.2]) n
  have hnav_len n : n ≤ (navNode n).length := Nat.rec le_rfl (fun k ih ↦ by
    have := (hsp (hnav_mem k)).1.length_le
    change k + 1 ≤ (splitNode (navNode k) ++ [x k]).length; simp; omega) n
  let y i := (navNode (i + 1)).getD i false
  have hy_pref n : seqPrefix y (navNode n).length = navNode n := seqPrefix_limit_of_chain
    (fun k ↦ (hsp (hnav_mem k)).1.trans (List.prefix_append _ _)) hnav_len n
  have hy_body : y ∈ body T := fun k ↦
    mem_of_prefix (hy_pref k ▸ seqPrefix_prefix_of_le y (hnav_len k)) (hnav_mem k)
  have hsplit_c : ComputableIn {cantorOracle (treeToCantor T)} splitNode :=
    let hTm := computablePredIn_treeMem T
    let hv := Primrec.list_ofNatBool.comp (Primrec.snd (α := List Bool))
    Primrec.list_ofNatBool.computableIn.comp <| computableIn_natFind
      ((hTm.preimage (ComputableIn.fst (α := List Bool) (β := ℕ))).not.or <|
        (computablePredIn_isPrefix ComputableIn.fst hv.computableIn).and <|
          (hTm.preimage (Primrec.list_concat.comp hv (Primrec.const false)).computableIn).and
            (hTm.preimage (Primrec.list_concat.comp hv (Primrec.const true)).computableIn)) hex
  have hy_le : turingLe y (turingJoin (treeToCantor T) x) :=
    let hsp' := computableIn_of_turingLe (turingLe_turingJoin_left (treeToCantor T) x) hsplit_c
    let hx' := turingLe_iff_computableIn.mp (turingLe_turingJoin_right (treeToCantor T) x)
    have hst : ComputableIn₂ {cantorOracle (turingJoin (treeToCantor T) x)}
        (fun (_ : ℕ) (q : ℕ × List Bool) ↦ splitNode q.2 ++ [x q.1]) :=
      Primrec.list_concat.computableIn.comp
        ((hsp'.comp (ComputableIn.snd.comp ComputableIn.snd)).pair
          (hx'.comp (ComputableIn.fst.comp ComputableIn.snd)))
    turingLe_iff_computableIn.mpr <| (Primrec.list_getD false).computableIn.comp
      (((ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hst).comp
        Primrec.succ.computableIn).pair ComputableIn.id)
  have hx_le : turingLe x (turingJoin (treeToCantor T) y) := by
    have hsp' := computableIn_of_turingLe (turingLe_turingJoin_left (treeToCantor T) y) hsplit_c
    have hy' := turingLe_iff_computableIn.mp (turingLe_turingJoin_right (treeToCantor T) y)
    have hbit k : x k = y (splitNode (navNode k)).length := by
      simpa [navNode] using (mem_wordCylinder_iff.mp (mem_wordCylinder_iff_seqPrefix_eq.mpr
        (hy_pref (k + 1))) (splitNode (navNode k)).length (by simp [navNode])).symm
    have hsp2 := hsp'.comp (ComputableIn.snd.comp (ComputableIn.snd (α := ℕ) (β := ℕ × List Bool)))
    have hst : ComputableIn₂ {cantorOracle (turingJoin (treeToCantor T) y)}
        (fun (_ : ℕ) (q : ℕ × List Bool) ↦ splitNode q.2 ++ [y (splitNode q.2).length]) :=
      Primrec.list_concat.computableIn.comp
        (hsp2.pair (hy'.comp (Primrec.list_length.computableIn.comp hsp2)))
    have hnav_c : ComputableIn {cantorOracle (turingJoin (treeToCantor T) y)} navNode :=
      computableIn_of_eq (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hst)
        (Nat.rec rfl fun n ih ↦ by dsimp only [id_eq] at ih ⊢; rw [ih, ← hbit n])
    exact turingLe_iff_computableIn.mpr <| computableIn_of_eq
      (hy'.comp (Primrec.list_length.computableIn.comp (hsp'.comp hnav_c))) fun k ↦ (hbit k).symm
  exact ⟨y, hy_body, turingEquiv_iff.mpr
    ⟨turingLe_trans hx_le (turingJoin_turingLe_iff.mpr ⟨hT.2 y hy_body, turingLe_refl y⟩),
     turingLe_trans hy_le (turingJoin_turingLe_iff.mpr ⟨hx, turingLe_refl x⟩)⟩⟩

/-! ### 3. Lemma 2.1 (`lemma:framework_continuousinverse`) and Lemma 2.2 (`lemma:framework_main`) -/

/-- Lemma 2.1 (`lemma:framework_continuousinverse`, `main.tex:438`): if `T` is a perfect tree and
`g : [T] → 2^ω` is computable and injective, then `x ≤_T g(x) ⊕ T` for every `x ∈ [T]`. -/
theorem turingLe_of_isComputableOn_injOn_body {T : tree Bool} (hT : IsPerfectTree T)
    {g : (ℕ → Bool) → (ℕ → Bool)} (hg : IsComputableOn (body T) g) (hinj : Set.InjOn g (body T))
    {x : ℕ → Bool} (hx : x ∈ body T) : turingLe x (turingJoin (g x) (treeToCantor T)) := by
  obtain ⟨c, hc⟩ := hg; let O : Set (ℕ →. ℕ) := {cantorOracle (turingJoin (g x) (treeToCantor T))}
  let Dis τ m i := evalOut c τ m i ≠ none ∧ evalOut c τ m i ≠ some (Bool.toNat (g x i))
  let P (q : (ℕ × Bool) × ℕ) := q.1.1 < q.2 ∧ ∀ k < 2 ^ q.2, bitsOfNat q.2 k ∈ T →
    (bitsOfNat q.2 k)[q.1.1]? = some (!q.1.2) → ∃ i < q.2, Dis (bitsOfNat q.2 k) q.2 i
  have hgx_c := turingLe_iff_computableIn.mp (turingLe_turingJoin_left (g x) (treeToCantor T))
  have hT_pred : ComputablePredIn O (· ∈ T) :=
    let ⟨f, hf, hfp⟩ := computablePredIn_iff.mp (computablePredIn_treeMem T)
    computablePredIn_iff.mpr
      ⟨f, computableIn_of_turingLe (turingLe_turingJoin_right _ _) hf, hfp⟩
  have hDis_pred : ComputablePredIn O (fun p : (List Bool × ℕ) × ℕ ↦ Dis p.1.1 p.1.2 p.2) :=
    (computablePredIn_eq (primrec_evalOut c).computableIn (ComputableIn.const none)).not.and
      (computablePredIn_eq (primrec_evalOut c).computableIn (Primrec.option_some.computableIn.comp
        ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
          (hgx_c.comp ComputableIn.snd)))).not
  have hP_comp : ComputablePredIn O P :=
    let hτ : Primrec (fun r : ((ℕ × Bool) × ℕ) × ℕ ↦ bitsOfNat r.1.2 r.2) :=
      primrec₂_bitsOfNat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    ((computablePredIn_eq (Primrec.nat_sub.comp (Primrec.succ.comp
      (Primrec.fst.comp Primrec.fst)) Primrec.snd).computableIn (ComputableIn.const 0)).of_eq
      fun _ ↦ Nat.sub_eq_zero_iff_le).and <| computablePredIn_forall_lt_of_bound
      (Primrec.nat_pow.comp (Primrec.const 2) Primrec.snd).computableIn <|
      computablePredIn_imp (hT_pred.preimage hτ.computableIn) <| computablePredIn_imp
        (computablePredIn_eq (Primrec.list_getElem?.comp hτ
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).computableIn (Primrec.option_some.comp
            (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).computableIn) <|
        computablePredIn_exists_lt_of_bound (Primrec.snd.comp Primrec.fst).computableIn
          (hDis_pred.preimage (((hτ.comp Primrec.fst).pair
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair Primrec.snd).computableIn)
  have hsound n b m (hp : P ((n, b), m)) : b = x n := by
    by_contra hne; have hxb : x n = !b := by cases b <;> cases h : x n <;> simp_all
    obtain ⟨k, hk, hkw⟩ := exists_bitsOfNat (seqPrefix x m); rw [length_seqPrefix] at hk hkw
    obtain ⟨i, _, hne_none, hne_val⟩ := hp.2 k hk (hkw ▸ hx m)
      (by rw [hkw, List.getElem?_eq_getElem (by simpa using hp.1), getElem_seqPrefix, hxb])
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne_none
    exact hne_val (hv.trans (congrArg some (Part.mem_unique
      (evalOut_sound (hkw ▸ self_mem_wordCylinder_seqPrefix x m) hv) (hc x hx i))))
  have hex n : ∃ m, P ((n, x n), m) := by
    let V r : Set (ℕ → Bool) := ⋃ u ∈ {u : List Bool | u.length = r + n + 1 ∧
      ∃ i < r + n + 1, Dis u (r + n + 1) i}, wordCylinder u
    have hV_mem r y : y ∈ V r ↔ ∃ i < r + n + 1, Dis (seqPrefix y (r + n + 1)) (r + n + 1) i := by
      simp only [V, mem_iUnion, mem_ofPred_eq, exists_prop, mem_wordCylinder_iff_seqPrefix_eq]
      exact ⟨fun ⟨u, ⟨hl, hu⟩, hyu⟩ ↦ by rw [hl] at hyu; exact hyu ▸ hu,
        fun h ↦ ⟨seqPrefix y (r + n + 1), ⟨length_seqPrefix _ _, h⟩, by simp⟩⟩
    have hV_dir : Directed (· ⊆ ·) V := directed_of_isDirected_le fun r₁ r₂ hr y hy ↦ by
      obtain ⟨i, hi, hne_none, hne_val⟩ := (hV_mem r₁ y).mp hy
      obtain ⟨d, hd⟩ : ∃ d, Code.evaln (listAnswers (seqPrefix y (r₁ + n + 1))) (r₁ + n + 1) c i =
          some d := Option.ne_none_iff_exists'.mp (by simpa [evalOut] using hne_none)
      have hd' : Code.evaln (listAnswers (seqPrefix y (r₂ + n + 1))) (r₂ + n + 1) c i = some d :=
        Code.evaln_eq_some_of_eqOn (Code.evaln_mono (by omega) hd) fun z hz ↦ by
          have hzd : z < r₁ + n + 1 := (mem_Iio.mp hz).trans_le (Code.evaln_use_le hd)
          rw [listAnswers_seqPrefix y hzd, listAnswers_seqPrefix y (by omega)]
      exact (hV_mem r₂ y).mpr ⟨i, by omega, by simp [evalOut, hd'],
        by simpa [evalOut, hd'] using (by simpa [evalOut, hd] using hne_val)⟩
    have hcover : body T ∩ (fun y : ℕ → Bool ↦ y n) ⁻¹' {!(x n)} ⊆ ⋃ r, V r := fun y ⟨hyT, hyn⟩ ↦ by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (show g y ≠ g x from fun h ↦ by
        cases hx' : x n <;> simp_all [hinj hyT hx h])
      obtain ⟨k, d, hev, hout⟩ := exists_evaln_cantor (hc y hyT i)
      refine mem_iUnion.mpr ⟨max i k, (hV_mem _ y).mpr ⟨i, by omega, ?_⟩⟩
      dsimp only [Dis]; rw [evalOut_seqPrefix (m := max i k + n + 1) (by omega) hev, hout]
      exact ⟨by simp, fun h ↦ by cases h1 : g y i <;> cases h2 : g x i <;> simp_all⟩
    obtain ⟨r₀, hr₀⟩ := ((isClosed_body T).inter ((isClosed_discrete ({!(x n)} : Set Bool)).preimage
      (continuous_apply n))).isCompact.elim_directed_cover V
      (fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_wordCylinder _) hcover hV_dir
    refine ⟨r₀ + n + 1, show n < r₀ + n + 1 by omega, fun k _ hτT hτn ↦ ?_⟩
    obtain ⟨y, hycyl, hyT⟩ := hT.isPruned.mem_iff_nonempty_wordCylinder_inter_body.mp hτT
    obtain ⟨hlt, hτn⟩ := List.getElem?_eq_some_iff.mp hτn
    exact (by simpa [bitsOfNat] using mem_wordCylinder_iff_seqPrefix_eq.mp hycyl :
      seqPrefix y (r₀ + n + 1) = bitsOfNat (r₀ + n + 1) k) ▸ (hV_mem r₀ y).mp (hr₀ ⟨hyT, by
        rw [mem_preimage, mem_singleton_iff, mem_wordCylinder_iff.mp hycyl n hlt, hτn]⟩)
  exact turingLe_iff_computableIn.mpr (computableIn_of_exists_sound hP_comp hex hsound)

/-- Lemma 2.2 (`lemma:framework_main`, `main.tex:460`): a Turing-invariant, measure-preserving `f`
above a computable injective `g : [T] → 2^ω` on a pointed perfect `T` is above `id` on a cone. -/
theorem isAboveIdOnCone_of_pointedPerfectTree_computable_injOn
    {f g : (ℕ → Bool) → (ℕ → Bool)} {T : tree Bool} (hinv : IsTuringInvariant f)
    (hmp : IsMeasurePreserving f) (hT : IsPointedPerfectTree T)
    (hg_comp : IsComputableOn (body T) g) (hg_inj : Set.InjOn g (body T))
    (hg_le : ∀ x ∈ body T, turingLe (g x) (f x)) : IsAboveIdOnCone f := by
  obtain ⟨b, hb⟩ := hmp (treeToCantor T); refine ⟨turingJoin b (treeToCantor T), fun x hx ↦ ?_⟩
  obtain ⟨y, hyT, hy⟩ := hT.exists_mem_body_turingEquiv
    (turingLe_trans (turingLe_turingJoin_right b _) hx)
  exact turingLe_trans (turingEquiv_iff.mp hy).1 <| turingLe_trans (turingLe_trans
    (turingLe_of_isComputableOn_injOn_body hT.1 hg_comp hg_inj hyT) (turingJoin_turingLe_iff.mpr
      ⟨hg_le y hyT, hb y (turingLe_trans (turingLe_trans (turingLe_turingJoin_left b _) hx)
        (turingEquiv_iff.mp hy).1)⟩)) (turingEquiv_iff.mp (hinv hy)).2

/-! ### 4. Lemma 2.7 (`lemma:framework_thinning`): Tree Thinning Lemma -/
private theorem ne_of_evalOut_disagree {c : Code} {T : tree Bool} {g : (ℕ → Bool) → (ℕ → Bool)}
    (hc : ComputesOn c (body T) g) {τ₁ τ₂ : List Bool} {i s : ℕ}
    (h1 : evalOut c τ₁ s i ≠ none) (h2 : evalOut c τ₂ s i ≠ none)
    (hne : evalOut c τ₁ s i ≠ evalOut c τ₂ s i) {x y : ℕ → Bool}
    (hxT : x ∈ body T) (hyT : y ∈ body T) (hx : x ∈ wordCylinder τ₁) (hy : y ∈ wordCylinder τ₂) :
    g x ≠ g y := fun hEq ↦ by
  obtain ⟨v₁, hv₁⟩ := Option.ne_none_iff_exists'.mp h1
  obtain ⟨v₂, hv₂⟩ := Option.ne_none_iff_exists'.mp h2
  rw [hv₁, hv₂, Part.mem_unique (evalOut_sound hx hv₁) (hc x hxT i), hEq,
    ← Part.mem_unique (evalOut_sound hy hv₂) (hc y hyT i)] at hne; exact hne rfl
/-- Lemma 2.7 (`lemma:framework_thinning`, `main.tex:534`, Tree Thinning Lemma): a computable `g`
on `[T]` (pointed perfect `T`) is injective on pointed perfect `S ≤ T` or constant on `[T_σ]`. -/
theorem tree_thinning {T : tree Bool} (hT : IsPointedPerfectTree T) {g : (ℕ → Bool) → (ℕ → Bool)}
    (hg : IsComputableOn (body T) g) :
    (∃ S : tree Bool, S ≤ T ∧ IsPointedPerfectTree S ∧ Set.InjOn g (body S)) ∨
    (∃ σ ∈ T, ∀ x ∈ body (Descriptive.Tree.coneSubtree T σ),
      ∀ y ∈ body (Descriptive.Tree.coneSubtree T σ), g x = g y) := by
  classical
  rw [or_iff_not_imp_right]; intro hconst; push Not at hconst; obtain ⟨c, hc⟩ := hg
  let p0 (p : ℕ) := List.ofNatBool p.unpair.1.unpair.1
  let p1 (p : ℕ) := List.ofNatBool p.unpair.1.unpair.2
  let Q (σ : List Bool) (p : ℕ) : Prop :=
    let i := p.unpair.2.unpair.1; let s := p.unpair.2.unpair.2
    σ ∉ T ∨ (p0 p ∈ T ∧ p1 p ∈ T ∧ σ <+: p0 p ∧ σ <+: p1 p ∧
      evalOut c (p0 p) s i ≠ none ∧ evalOut c (p1 p) s i ≠ none ∧
      evalOut c (p0 p) s i ≠ evalOut c (p1 p) s i)
  have hE : ∀ σ, ∃ p, Q σ p := fun σ ↦ if hσ : σ ∈ T then by
    obtain ⟨x, hx, y, hy, hne⟩ := hconst σ hσ; rw [body_coneSubtree] at hx hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    obtain ⟨k₁, d₁, hev₁, ho₁⟩ := exists_evaln_cantor (hc x hx.1 i)
    obtain ⟨k₂, d₂, hev₂, ho₂⟩ := exists_evaln_cantor (hc y hy.1 i)
    let s := max (max k₁ k₂) σ.length
    refine ⟨Nat.pair (Nat.pair (encode (seqPrefix x s)) (encode (seqPrefix y s))) (Nat.pair i s),
      Or.inr ?_⟩
    simp only [p0, p1, Nat.unpair_pair, List.ofNatBool_encode]
    rw [evalOut_seqPrefix (m := s) (by omega) hev₁, evalOut_seqPrefix (m := s) (by omega) hev₂]
    exact ⟨hx.1 s, hy.1 s,
      mem_wordCylinder_iff_seqPrefix_eq.mp hx.2 ▸ seqPrefix_prefix_of_le x (le_max_right _ _),
      mem_wordCylinder_iff_seqPrefix_eq.mp hy.2 ▸ seqPrefix_prefix_of_le y (le_max_right _ _),
      by simp, by simp, fun h ↦ by
        rw [Option.some.injEq, ho₁, ho₂] at h; cases h1 : g x i <;> cases h2 : g y i <;> simp_all⟩
  else ⟨0, Or.inl hσ⟩
  have hp0 : Primrec p0 := Primrec.list_ofNatBool.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hp1 : Primrec p1 := Primrec.list_ofNatBool.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hQ_comp : ComputablePredIn {cantorOracle (treeToCantor T)}
      (fun q : List Bool × ℕ ↦ Q q.1 q.2) := by
    let O : Set (ℕ →. ℕ) := {cantorOracle (treeToCantor T)}; let hTm := computablePredIn_treeMem T
    let hSnd : Primrec (Prod.snd : List Bool × ℕ → ℕ) := Primrec.snd
    let hp2 := Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hSnd))
    let ho {f : ℕ → List Bool} (hp : Primrec f) : ComputableIn O _ := ((primrec_evalOut c).comp
      (((hp.comp hSnd).pair (Primrec.snd.comp hp2)).pair (Primrec.fst.comp hp2))).computableIn
    exact (hTm.preimage (ComputableIn.fst (α := List Bool) (β := ℕ))).not.or <|
      (hTm.preimage (hp0.comp hSnd).computableIn).and <|
      (hTm.preimage (hp1.comp hSnd).computableIn).and <|
      (computablePredIn_isPrefix ComputableIn.fst (hp0.comp hSnd).computableIn).and <|
      (computablePredIn_isPrefix ComputableIn.fst (hp1.comp hSnd).computableIn).and <|
      (computablePredIn_eq (ho hp0) (ComputableIn.const none)).not.and <|
      (computablePredIn_eq (ho hp1) (ComputableIn.const none)).not.and
      (computablePredIn_eq (ho hp0) (ho hp1)).not
  let φ := foldNatFind hE p0 p1
  have hφ0 w : φ (w ++ [false]) = p0 (Nat.find (hE (φ w))) := by simp [φ, foldNatFind]
  have hφ1 w : φ (w ++ [true]) = p1 (Nat.find (hE (φ w))) := by simp [φ, foldNatFind]
  have hφ_mem (w : List Bool) : φ w ∈ T := List.reverseRecOn w hT.1.nil_mem fun w b ih ↦ by
    have h := (Nat.find_spec (hE (φ w))).resolve_left (not_not.mpr ih)
    cases b; exacts [hφ0 w ▸ h.1, hφ1 w ▸ h.2.1]
  have hsp w := (Nat.find_spec (hE (φ w))).resolve_left (not_not.mpr (hφ_mem w))
  let sch : SplittingScheme := {
    φ := φ, nil_eq := rfl
    mono := fun w b ↦ by cases b; exacts [hφ0 w ▸ (hsp w).2.2.1, hφ1 w ▸ (hsp w).2.2.2.1]
    incomp := fun w ↦ by
      have ⟨_, _, _, _, h1, h2, hne⟩ := hsp w; rw [← hφ0 w] at h1 hne; rw [← hφ1 w] at h2 hne
      have hpr b := hT.1.isPruned.mem_iff_nonempty_wordCylinder_inter_body.mp (hφ_mem (w ++ [b]))
      exact ⟨fun h ↦ let ⟨x, hc1, hx⟩ := hpr true
          ne_of_evalOut_disagree hc h1 h2 hne hx hx (h.wordCylinder_subset hc1) hc1 rfl,
        fun h ↦ let ⟨x, hc1, hx⟩ := hpr false
          ne_of_evalOut_disagree hc h1 h2 hne hx hx hc1 (h.wordCylinder_subset hc1) rfl⟩ }
  have hS_le : sch.tree ≤ T := fun _ ⟨w, _, huw⟩ ↦ mem_of_prefix huw (hφ_mem w)
  refine ⟨sch.tree, hS_le, ⟨sch.isPerfectTree, fun x hx ↦ turingLe_trans
    (sch.turingLe_tree (computableIn_foldNatFind hE hQ_comp hp0 hp1))
    (hT.2 x (body_mono hS_le hx))⟩, fun x hx y hy hgxy ↦ ?_⟩
  by_contra hxy; obtain ⟨bx, hbx⟩ := sch.exists_branch_of_mem_body hx
  obtain ⟨by_, hby⟩ := sch.exists_branch_of_mem_body hy
  have hex_i : ∃ i, bx i ≠ by_ i := by
    by_contra! heq; have hbe : bx = by_ := funext heq; subst hbe; refine hxy (funext fun i ↦ ?_)
    have hi : i < (sch.φ (seqPrefix bx (i + 1))).length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (by simpa using sch.length_le (seqPrefix bx (i + 1)))
    exact (mem_wordCylinder_iff.mp (hbx (i + 1)) i hi).trans
      (mem_wordCylinder_iff.mp (hby (i + 1)) i hi).symm
  let j := Nat.find hex_i
  have hpeq : seqPrefix bx j = seqPrefix by_ j := List.ext_getElem (by simp) fun i hi _ ↦ by
    rw [getElem_seqPrefix, getElem_seqPrefix]
    exact not_not.mp (Nat.find_min hex_i (by rw [length_seqPrefix] at hi; exact hi))
  have ⟨_, _, _, _, h1, h2, hne⟩ := hsp (seqPrefix bx j)
  rw [← hφ0] at h1 hne; rw [← hφ1] at h2 hne
  have hx1 := hbx (j + 1); have hy1 := hby (j + 1); rw [seqPrefix_succ] at hx1 hy1
  rw [← hpeq] at hy1; have hxT := body_mono hS_le hx; have hyT := body_mono hS_le hy
  cases hbxj : bx j <;> cases hbyj : by_ j
  · exact Nat.find_spec hex_i (hbxj.trans hbyj.symm)
  · exact ne_of_evalOut_disagree hc h1 h2 hne hxT hyT (hbxj ▸ hx1) (hbyj ▸ hy1) hgxy
  · exact ne_of_evalOut_disagree hc h1 h2 hne hyT hxT (hbyj ▸ hy1) (hbxj ▸ hx1) hgxy.symm
  · exact Nat.find_spec hex_i (hbxj.trans hbyj.symm)

/-- Corollary of Lemma 2.7 (`main.tex:541`): every computable `g` on `[T]` for a pointed perfect
tree `T` is either constant or injective on a pointed perfect subtree `S ≤ T`. -/
theorem exists_pointedPerfectTree_const_or_injOn {T : tree Bool} (hT : IsPointedPerfectTree T)
    {g : (ℕ → Bool) → (ℕ → Bool)} (hg : IsComputableOn (body T) g) :
    ∃ S : tree Bool, S ≤ T ∧ IsPointedPerfectTree S ∧
      ((∀ x ∈ body S, ∀ y ∈ body S, g x = g y) ∨ Set.InjOn g (body S)) :=
  (tree_thinning hT hg).elim (fun ⟨S, hST, hS, hi⟩ ↦ ⟨S, hST, hS, Or.inr hi⟩)
    fun ⟨σ, hσ, hc⟩ ↦ ⟨_, coneSubtree_le T σ, hT.coneSubtree hσ, Or.inl hc⟩

/-! ### 5. Theorem 2.3 (Martin's Pointed Perfect Tree Theorem) and Theorem 1.1 (Cone Theorem) -/

/-- Player I's Cantor real extracted from the even coordinates of a Baire-space play `p : ℕ → ℕ`. -/
def martinGamePlayI (p : ℕ → ℕ) : ℕ → Bool := fun k ↦ decide (p (2 * k) % 2 = 1)
/-- Definitional unfolding of `martinGamePlayI`. -/
theorem martinGamePlayI_def p : martinGamePlayI p = fun k ↦ decide (p (2 * k) % 2 = 1) := rfl
/-- `martinGamePlayI` is continuous from Baire space to Cantor space. -/
theorem continuous_martinGamePlayI : Continuous martinGamePlayI := continuous_pi fun _ ↦
  (continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (m % 2 = 1))).comp (continuous_apply _)
/-- Player II's Cantor real extracted from the odd coordinates of a Baire-space play `p : ℕ → ℕ`. -/
def martinGamePlayII (p : ℕ → ℕ) : ℕ → Bool := fun k ↦ decide (p (2 * k + 1) % 2 = 1)
/-- Definitional unfolding of `martinGamePlayII`. -/
theorem martinGamePlayII_def p : martinGamePlayII p = fun k ↦ decide (p (2 * k + 1) % 2 = 1) := rfl
/-- `martinGamePlayII` is continuous from Baire space to Cantor space. -/
theorem continuous_martinGamePlayII : Continuous martinGamePlayII := continuous_pi fun _ ↦
  (continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (m % 2 = 1))).comp (continuous_apply _)
/-- Martin's pointed-perfect-tree payoff: Player I's real lies in `A` and computes Player II's. -/
def martinPointedPayoff (A : Set (ℕ → Bool)) : Set (ℕ → ℕ) :=
  {p : ℕ → ℕ | martinGamePlayI p ∈ A ∧ turingLe (martinGamePlayII p) (martinGamePlayI p)}
/-- Definitional unfolding of `martinPointedPayoff`. -/
theorem martinPointedPayoff_def (A : Set (ℕ → Bool)) :
    martinPointedPayoff A =
      {p : ℕ → ℕ | martinGamePlayI p ∈ A ∧ turingLe (martinGamePlayII p) (martinGamePlayI p)} := rfl
/-- If `A ⊆ 2^ω` is Borel, then `martinPointedPayoff A ⊆ ω^ω` is Borel. -/
theorem measurableSet_martinPointedPayoff {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    MeasurableSet (martinPointedPayoff A) :=
  (hA.preimage continuous_martinGamePlayI.measurable).inter (measurableSet_turingLe_prod.preimage
    (continuous_martinGamePlayII.prodMk continuous_martinGamePlayI).measurable)
/-- If `A ⊆ 2^ω` is projective, then `martinPointedPayoff A ⊆ ω^ω` is projective. -/
theorem isProjectiveSet_martinPointedPayoff {A : Set (ℕ → Bool)} (hA : IsProjectiveSet A) :
    IsProjectiveSet (martinPointedPayoff A) :=
  let ⟨n, hn, hAn⟩ := hA
  ⟨n, hn, (hAn.preimage continuous_martinGamePlayI).inter
    (((measurableSet_iff_isProjectiveDelta_one.mp measurableSet_turingLe_prod).1.preimage
      (continuous_martinGamePlayII.prodMk continuous_martinGamePlayI)).mono hn)⟩
private def martinJoinPref (c : ℕ → Bool) (s : List Bool) : List Bool :=
  (List.range (2 * s.length)).map fun n ↦ if n.bodd then s.getD n.div2 false else c n.div2
private def martinHPref (c : ℕ → Bool) (s : List Bool) : List Bool :=
  (List.range (martinJoinPref c s).length).map fun k ↦ c (encode ((martinJoinPref c s).take k))
private theorem seqPrefix_turingJoin_eq (c : ℕ → Bool) {s : List Bool} {z : ℕ → Bool}
    (hz : z ∈ wordCylinder s) : seqPrefix (turingJoin c z) (2 * s.length) = martinJoinPref c s :=
  List.ext_getElem (by simp [martinJoinPref]) fun n hn _ ↦ by
    have hdiv : n.div2 < s.length := by simp at hn; rw [Nat.div2_val]; omega
    simp only [getElem_seqPrefix, martinJoinPref, List.getElem_map, List.getElem_range,
      turingJoin_def]
    cases n.bodd <;> simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hdiv,
      mem_wordCylinder_iff.mp hz _ hdiv]
private theorem martinHPref_wordCylinder {c : ℕ → Bool} {h : (ℕ → Bool) → ℕ → Bool}
    (hh : ∀ z k, h z k = c (encode (seqPrefix (turingJoin c z) k)))
    {s : List Bool} {z : ℕ → Bool} (hz : z ∈ wordCylinder s) :
    h z ∈ wordCylinder (martinHPref c s) :=
  mem_wordCylinder_iff.mpr fun k hk ↦ by
    have hk' : k < 2 * s.length := by simpa [martinHPref, martinJoinPref] using hk
    simp only [martinHPref, List.getElem_map, List.getElem_range, hh,
      ← seqPrefix_turingJoin_eq c hz, take_seqPrefix, Nat.min_eq_left hk'.le]
private theorem martinHPref_mono (c : ℕ → Bool) {s₁ s₂ : List Bool} (h : s₁ <+: s₂) :
    martinHPref c s₁ <+: martinHPref c s₂ :=
  let hz₂ := prependWord_mem_wordCylinder s₂ zeroReal
  let f y k := c (encode (seqPrefix (turingJoin c y) k))
  (mem_wordCylinder_iff_seqPrefix_eq.mp <| martinHPref_wordCylinder (h := f) (fun _ _ ↦ rfl)
    (h.wordCylinder_subset hz₂)) ▸ (mem_wordCylinder_iff_seqPrefix_eq.mp <|
    martinHPref_wordCylinder (h := f) (fun _ _ ↦ rfl) hz₂) ▸ seqPrefix_prefix_of_le
    (f (prependWord s₂ zeroReal)) (by simpa [martinHPref, martinJoinPref] using h.length_le)
private theorem martinHPref_computableIn (c : ℕ → Bool) :
    ComputableIn {cantorOracle c} (martinHPref c) :=
  have hj : ComputableIn₂ {cantorOracle c}
      (fun (s : List Bool) (n : ℕ) ↦ if n.bodd then s.getD n.div2 false else c n.div2) :=
    computableIn_cond (Primrec.nat_bodd.comp Primrec.snd).computableIn
      ((Primrec.list_getD false).comp Primrec.fst (Primrec.nat_div2.comp Primrec.snd)).computableIn
      ((computableIn_self c).comp (Primrec.nat_div2.comp Primrec.snd).computableIn)
  have hjoin : ComputableIn {cantorOracle c} (martinJoinPref c) := computableIn_of_eq
    ((ComputableIn₂.list_range_map hj).comp (ComputableIn.id.pair
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length).computableIn)) fun _ ↦ rfl
  have ho : ComputableIn₂ {cantorOracle c} (fun (s : List Bool) (k : ℕ) ↦ c (encode (s.take k))) :=
    (computableIn_self c).comp
      (Primrec.encode.comp (Primrec.list_take.comp Primrec.snd Primrec.fst)).computableIn
  computableIn_of_eq ((ComputableIn₂.list_range_map ho).comp
    (hjoin.pair (Primrec.list_length.computableIn.comp hjoin))) fun _ ↦ rfl
private theorem not_countable_wordCylinder_bool (s : List Bool) :
    ¬ (wordCylinder s : Set (ℕ → Bool)).Countable := fun hcnt ↦
  exists_isSacksTree_le_and_le_iff_not_countable_inter.mp
    ⟨(⊤ : tree Bool), isSacksTree_top, le_rfl, le_rfl⟩ (by
      simpa using (hcnt.preimage (prependWord_injective s)).mono fun z _ ↦
        prependWord_mem_wordCylinder s z)
/-- Theorem 2.3 (`thm:intro_pointed` / `lemma:framework_pointed`, `main.tex:358, 483`): if `A` is
cofinal and `martinPointedPayoff A` is determined, some pointed perfect tree `T` has `[T] ⊆ A`. -/
theorem martin_pointed_perfect_tree {A : Set (ℕ → Bool)} (hcof : IsCofinal A)
    (hdet : IsDetermined (martinPointedPayoff A)) :
    ∃ T : tree Bool, IsPointedPerfectTree T ∧ body T ⊆ A := by
  classical
  rcases hdet with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · let cσ : ℕ → Bool := fun n ↦ let u := List.ofNatBool n
      decide (playAgainstOne σ (fun i ↦ (u.getD i false).toNat) (2 * u.length) % 2 = 1)
    let h z := martinGamePlayI (playAgainstOne σ (fun i ↦ (turingJoin cσ z i).toNat))
    have hh_eq z k : h z k = cσ (encode (seqPrefix (turingJoin cσ z) k)) := by
      change decide (playAgainstOne σ _ (2 * k) % 2 = 1) =
        decide (playAgainstOne σ _ (2 * (List.ofNatBool _).length) % 2 = 1)
      simp only [List.ofNatBool_encode, length_seqPrefix]; congr 3
      exact playAgainstOne_two_mul_congr σ fun i hi ↦ by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hi : i < (seqPrefix (turingJoin cσ z) k).length)]
    have hh_mem z : h z ∈ A ∧ turingLe (turingJoin cσ z) (h z) := by
      have hII : martinGamePlayII (playAgainstOne σ (fun i ↦ (turingJoin cσ z i).toNat)) =
          turingJoin cσ z := funext fun k ↦ by
        simp only [martinGamePlayII, playAgainstOne_two_mul_add_one]
        cases turingJoin cσ z k <;> rfl
      simpa [martinPointedPayoff, h, hII] using
        hσ (followsOne_playAgainstOne σ (fun i ↦ (turingJoin cσ z i).toNat))
    let p0 (p : ℕ) := List.ofNatBool p.unpair.1; let p1 (p : ℕ) := List.ofNatBool p.unpair.2
    let Q (s : List Bool) (p : ℕ) : Prop := s <+: p0 p ∧ s <+: p1 p ∧
      ¬ (martinHPref cσ (p0 p) <+: martinHPref cσ (p1 p)) ∧
      ¬ (martinHPref cσ (p1 p) <+: martinHPref cσ (p0 p))
    have hex : ∀ s, ∃ p, Q s p := fun s ↦ by
      have ⟨z₁, hz₁, z₂, hz₂, hne⟩ : ∃ z₁ ∈ wordCylinder s, ∃ z₂ ∈ wordCylinder s, h z₁ ≠ h z₂ := by
        by_contra! hc; exact not_countable_wordCylinder_bool s <| (countable_turingPreds
          (h (prependWord s zeroReal))).mono fun z hz ↦
            hc z hz _ (prependWord_mem_wordCylinder s zeroReal) ▸
              turingLe_trans (turingLe_turingJoin_right cσ z) (hh_mem z).2
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne; let m := max s.length (k + 1)
      have hlen z : k < (martinHPref cσ (seqPrefix z m)).length := by
        simp [martinHPref, martinJoinPref]; omega
      have hcm z := mem_wordCylinder_iff.mp
        (martinHPref_wordCylinder hh_eq (self_mem_wordCylinder_seqPrefix z m)) k (hlen z)
      refine ⟨Nat.pair (encode (seqPrefix z₁ m)) (encode (seqPrefix z₂ m)), ?_⟩
      simp only [Q, p0, p1, Nat.unpair_pair, List.ofNatBool_encode]
      exact ⟨mem_wordCylinder_iff_seqPrefix_eq.mp hz₁ ▸ seqPrefix_prefix_of_le z₁ (le_max_left _ _),
        mem_wordCylinder_iff_seqPrefix_eq.mp hz₂ ▸ seqPrefix_prefix_of_le z₂ (le_max_left _ _),
        fun hp ↦ hk ((hcm z₁).trans ((hp.getElem (hlen z₁)).trans (hcm z₂).symm)),
        fun hp ↦ hk ((hcm z₁).trans ((hp.getElem (hlen z₂)).symm.trans (hcm z₂).symm))⟩
    have hhPref_c := martinHPref_computableIn cσ
    have hp0 : Primrec p0 := Primrec.list_ofNatBool.comp (Primrec.fst.comp Primrec.unpair)
    have hp1 : Primrec p1 := Primrec.list_ofNatBool.comp (Primrec.snd.comp Primrec.unpair)
    have hQ_comp : ComputablePredIn {cantorOracle cσ} (fun q : List Bool × ℕ ↦ Q q.1 q.2) :=
      let hs0 := (hp0.comp (Primrec.snd (α := List Bool))).computableIn (O := {cantorOracle cσ})
      let hs1 := (hp1.comp (Primrec.snd (α := List Bool))).computableIn (O := {cantorOracle cσ})
      (computablePredIn_isPrefix ComputableIn.fst hs0).and <|
        (computablePredIn_isPrefix ComputableIn.fst hs1).and <|
          (computablePredIn_isPrefix (hhPref_c.comp hs0) (hhPref_c.comp hs1)).not.and
            (computablePredIn_isPrefix (hhPref_c.comp hs1) (hhPref_c.comp hs0)).not
    let inWord := foldNatFind hex p0 p1
    have hin_pref w b : inWord w <+: inWord (w ++ [b]) := by
      have hsp := Nat.find_spec (hex (inWord w))
      cases b <;> simpa [inWord, foldNatFind] using (by first | exact hsp.1 | exact hsp.2.1)
    let sch : SplittingScheme := {
      φ := fun w ↦ martinHPref cσ (inWord w), nil_eq := rfl
      mono := fun w b ↦ martinHPref_mono cσ (hin_pref w b)
      incomp := fun w ↦ by simpa [inWord, foldNatFind] using (Nat.find_spec (hex (inWord w))).2.2 }
    have hbody_eq x (hx : x ∈ body sch.tree) : ∃ z, x = h z := by
      obtain ⟨b, hb⟩ := sch.exists_branch_of_mem_body hx; let f k := inWord (seqPrefix b (2 * k))
      have hz k : (fun i ↦ (f (i + 1)).getD i false) ∈ wordCylinder (f k) :=
        mem_wordCylinder_iff_seqPrefix_eq.mpr <| seqPrefix_limit_of_chain (fun n ↦ by
          simpa [f, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, seqPrefix_succ] using
            (hin_pref (seqPrefix b (2 * n)) _).trans (hin_pref _ _)) (fun n ↦ by
          have hle := sch.length_le (seqPrefix b (2 * n))
          simp only [sch, martinHPref, martinJoinPref, List.length_map, List.length_range,
            length_seqPrefix] at hle; dsimp only [f]; omega) k
      refine ⟨fun i ↦ (f (i + 1)).getD i false, funext fun i ↦ ?_⟩
      have hi : i < (sch.φ (seqPrefix b (2 * (i + 1)))).length := by
        have := sch.length_le (seqPrefix b (2 * (i + 1))); simp at this; omega
      exact (mem_wordCylinder_iff.mp (hb (2 * (i + 1))) i hi).trans
        (mem_wordCylinder_iff.mp (martinHPref_wordCylinder hh_eq (hz (i + 1))) i hi).symm
    exact ⟨sch.tree, ⟨sch.isPerfectTree, fun x hx ↦ let ⟨z, hz⟩ := hbody_eq x hx
      hz ▸ turingLe_trans
        (sch.turingLe_tree (hhPref_c.comp (computableIn_foldNatFind hex hQ_comp hp0 hp1)))
        (turingLe_trans (turingLe_turingJoin_left cσ z) (hh_mem z).2)⟩,
      fun x hx ↦ let ⟨z, hz⟩ := hbody_eq x hx; hz ▸ (hh_mem z).1⟩
  · exfalso
    let cτ : ℕ → Bool := fun n ↦ let u := List.ofNatBool n
      decide (playAgainstTwo τ (fun i ↦ (u.getD i false).toNat) (2 * (u.length - 1) + 1) % 2 = 1)
    obtain ⟨x, hxA, hcx⟩ := hcof cτ; let p := playAgainstTwo τ (fun i ↦ (x i).toNat)
    have hpI : martinGamePlayI p = x := funext fun k ↦ by
      simp only [martinGamePlayI, p, playAgainstTwo_two_mul]; cases x k <;> rfl
    have hpII k : martinGamePlayII p k = cτ (encode (seqPrefix x (k + 1))) := by
      simp only [martinGamePlayII, cτ, List.ofNatBool_encode, length_seqPrefix,
        Nat.add_sub_cancel, p]; congr 3
      exact playAgainstTwo_two_mul_add_one_congr τ fun i hi ↦ by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega : i < (seqPrefix x (k + 1)).length)]
    have hseq_c : ComputableIn {cantorOracle x} (fun k ↦ seqPrefix x (k + 1)) :=
      computableIn_of_eq ((ComputableIn₂.list_range_map (show ComputableIn₂ _
        (fun (_ : Unit) i ↦ x i) from (computableIn_self x).comp ComputableIn.snd)).comp
        ((ComputableIn.const ()).pair Primrec.succ.computableIn)) fun _ ↦
          List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    exact hτ (followsTwo_playAgainstTwo τ _) ⟨hpI.symm ▸ hxA, hpI.symm ▸
      turingLe_iff_computableIn.mpr (computableIn_of_eq ((turingLe_iff_computableIn.mp hcx).comp
        (Primrec.encode.computableIn.comp hseq_c)) fun k ↦ (hpII k).symm)⟩

/-- Borel Martin's Pointed Perfect Tree Theorem (unconditional under standard Lean axioms). -/
theorem martin_pointed_perfect_tree_borel {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    (hcof : IsCofinal A) : ∃ T : tree Bool, IsPointedPerfectTree T ∧ body T ⊆ A :=
  martin_pointed_perfect_tree hcof (borel_determinacy (measurableSet_martinPointedPayoff hA))
/-- Projective Martin's Pointed Perfect Tree Theorem under `Descriptive.ProjectiveDeterminacy`. -/
theorem martin_pointed_perfect_tree_projective (hPD : ProjectiveDeterminacy) {A : Set (ℕ → Bool)}
    (hA : IsProjectiveSet A) (hcof : IsCofinal A) : ∃ T, IsPointedPerfectTree T ∧ body T ⊆ A :=
  martin_pointed_perfect_tree hcof
    (hPD.isDetermined_of_isProjectiveSet (isProjectiveSet_martinPointedPayoff hA))
/-- Theorem 1.1 (`main.tex:207`, Martin's Cone Theorem): every Turing-invariant set `A ⊆ 2^ω`
whose Martin game payoff is determined contains a Turing cone or is disjoint from one. -/
theorem martin_cone_theorem {A : Set (ℕ → Bool)} (hinv : IsTuringInvariantSet A)
    (hdet : IsDetermined (martinPointedPayoff A)) :
    (∃ a, turingCone a ⊆ A) ∨ (∃ a, turingCone a ⊆ Aᶜ) := by
  by_cases hcof : IsCofinal A
  · obtain ⟨T, hT, hsub⟩ := martin_pointed_perfect_tree hcof hdet
    exact Or.inl ⟨treeToCantor T, fun x hx ↦
      let ⟨y, hyT, hy⟩ := hT.exists_mem_body_turingEquiv hx; (hinv hy).mpr (hsub hyT)⟩
  · rw [isCofinal_def] at hcof; push Not at hcof
    exact Or.inr <| hcof.imp fun _ ha _ hx hxA ↦ ha _ hxA hx
/-- Borel Martin's Cone Theorem (unconditional under standard Lean axioms). -/
theorem martin_cone_theorem_borel {A : Set (ℕ → Bool)} (hinv : IsTuringInvariantSet A)
    (hA : MeasurableSet A) : (∃ a, turingCone a ⊆ A) ∨ (∃ a, turingCone a ⊆ Aᶜ) :=
  martin_cone_theorem hinv (borel_determinacy (measurableSet_martinPointedPayoff hA))
/-- Projective Martin's Cone Theorem under `Descriptive.ProjectiveDeterminacy`. -/
theorem martin_cone_theorem_projective (hPD : ProjectiveDeterminacy) {A : Set (ℕ → Bool)}
    (hinv : IsTuringInvariantSet A) (hA : IsProjectiveSet A) :
    (∃ a, turingCone a ⊆ A) ∨ (∃ a, turingCone a ⊆ Aᶜ) :=
  martin_cone_theorem hinv
    (hPD.isDetermined_of_isProjectiveSet (isProjectiveSet_martinPointedPayoff hA))
/-- Degree-level Martin's Cone Theorem on `TotalTuringDegree`. -/
theorem martin_cone_theorem_deg {S : Set TotalTuringDegree}
    (hdet : IsDetermined (martinPointedPayoff (degT ⁻¹' S))) :
    (∃ d, degCone d ⊆ S) ∨ (∃ d, degCone d ⊆ Sᶜ) :=
  (martin_cone_theorem (fun _ _ h ↦ by rw [turingEquiv_def] at h; simp [h]) hdet).elim
    (fun ⟨a, ha⟩ ↦ Or.inl ⟨degT a, fun e he ↦ by obtain ⟨x, rfl⟩ := degT_surjective e; exact ha he⟩)
    (fun ⟨a, ha⟩ ↦ Or.inr ⟨degT a, fun e he ↦ by obtain ⟨x, rfl⟩ := degT_surjective e; exact ha he⟩)
/-- Degree-level Borel Martin's Cone Theorem (unconditional under standard Lean axioms). -/
theorem martin_cone_theorem_deg_borel {S : Set TotalTuringDegree}
    (hS : MeasurableSet (degT ⁻¹' S)) : (∃ d, degCone d ⊆ S) ∨ (∃ d, degCone d ⊆ Sᶜ) :=
  martin_cone_theorem_deg (borel_determinacy (measurableSet_martinPointedPayoff hS))
/-- Degree-level Projective Martin's Cone Theorem under `Descriptive.ProjectiveDeterminacy`. -/
theorem martin_cone_theorem_deg_projective (hPD : ProjectiveDeterminacy)
    {S : Set TotalTuringDegree} (hS : IsProjectiveSet (degT ⁻¹' S)) :
    (∃ d, degCone d ⊆ S) ∨ (∃ d, degCone d ⊆ Sᶜ) :=
  martin_cone_theorem_deg
    (hPD.isDetermined_of_isProjectiveSet (isProjectiveSet_martinPointedPayoff hS))

end Papers.arxiv_2305_19646
