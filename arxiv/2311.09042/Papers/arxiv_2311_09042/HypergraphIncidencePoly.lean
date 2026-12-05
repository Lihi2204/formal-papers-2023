module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2311_09042.HypergraphOneInThree

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Canonical `Fin`-Indexed Edge Enumeration and Incident-Edge Order for `FinHypergraph3`

Constructs canonical computable bijections `finEdgeEquiv : Fin (#H.2.edges) ≃ H.2.edges` and
`finIncOrd : Fin k ≃ H.2.incEdges x` (for `k`-regular `H : FinHypergraph3`) by enumerating
ordered vertex triples `(a, b, c)` (`a < b < c`), together with polynomial-time computations of
the hyperedge count `#H.2.edges` and the incident-edge matching predicate `finIncMatch` used by
the gadget reductions in Theorems 4 and 5 of `arXiv:2311.09042`.

## Main declarations

- `Papers.arxiv_2311_09042.edgeTriplePred`, `Papers.arxiv_2311_09042.incTriplePred`:
  decidable predicates selecting canonical ordered hyperedge triples `a < b < c`.
- `Papers.arxiv_2311_09042.finEdgeEquiv`, `Papers.arxiv_2311_09042.finIncOrd`: computable
  bijections indexing `H.2.edges` and `H.2.incEdges x`.
- `Papers.arxiv_2311_09042.finNumEdges`,
  `Papers.arxiv_2311_09042.computableInPolyTime_finNumEdges`,
  `Papers.arxiv_2311_09042.finIncMatch`,
  `Papers.arxiv_2311_09042.computableInPolyTime_finIncMatch`,
  `Papers.arxiv_2311_09042.finIncMatch_iff`: polynomial-time edge count and incidence matching
  characterization.

## Source correspondence

- Section 3 (`main.tex:804-810` and `main.tex:990-996`): indexing hyperedges `v_e` and incident
  hyperedge orderings $1 \le i \le k$ for the polynomial-time constructions of $G_H^c$ and
  $\bar{G}_H^c$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open Finset Computability

/-! ### Section 1: Ordered Triple Enumeration and Filter-Range Rank Helpers -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

/-- Decidable indicator selecting the unique canonical index `idx = (a * n + b) * n + c` with
`a < b < c < n` for each hyperedge `{a, b, c}` of `H : FinHypergraph3`. -/
def edgeTriplePred (H : FinHypergraph3) (idx : ℕ) : Bool :=
  let n := H.1
  let a := idx / (n * n)
  let b := (idx / n) % n
  let c := idx % n
  decide (idx < n * n * n) && decide (a < b) && decide (b < c) && hasTriple (H, a, b, c)

lemma edgeTriplePred_def (H : FinHypergraph3) (idx : ℕ) :
    edgeTriplePred H idx =
      let n := H.1
      let a := idx / (n * n)
      let b := (idx / n) % n
      let c := idx % n
      decide (idx < n * n * n) && decide (a < b) && decide (b < c) &&
        hasTriple (H, a, b, c) := by rfl

/-- Indicator restricting `edgeTriplePred H idx` to triples containing vertex `x`. -/
def incTriplePred (H : FinHypergraph3) (x idx : ℕ) : Bool :=
  let n := H.1
  edgeTriplePred H idx &&
    (decide (idx / (n * n) = x) || decide ((idx / n) % n = x) || decide (idx % n = x))

lemma incTriplePred_def (H : FinHypergraph3) (x idx : ℕ) :
    incTriplePred H x idx =
      let n := H.1
      edgeTriplePred H idx &&
        (decide (idx / (n * n) = x) || decide ((idx / n) % n = x) ||
          decide (idx % n = x)) := by rfl

private lemma filter_range_pairwise_lt (N : ℕ) (P : ℕ → Bool) :
    ((List.range N).filter P).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter P

private lemma filter_range_nodup (N : ℕ) (P : ℕ → Bool) :
    ((List.range N).filter P).Nodup :=
  (filter_range_pairwise_lt N P).imp (fun h ↦ h.ne)

private lemma filter_range_getElem_rank (N : ℕ) (P : ℕ → Bool) (k : ℕ)
    (hk : k < ((List.range N).filter P).length) :
    let idx := ((List.range N).filter P)[k]'hk
    idx < N ∧ P idx = true ∧ ((List.range idx).filter P).length = k := by
  have hmem : ((List.range N).filter P)[k]'hk ∈ (List.range N).filter P := List.getElem_mem hk
  obtain ⟨hmemR, hP⟩ := List.mem_filter.mp hmem
  have hltN : ((List.range N).filter P)[k]'hk < N := List.mem_range.mp hmemR
  set idx := ((List.range N).filter P)[k]'hk
  have hsplit : List.range N = List.range idx ++ idx :: (List.range (N - idx - 1)).map
      (idx + 1 + ·) := by
    have h1 : List.range N = List.range idx ++ (List.range (N - idx)).map (idx + ·) := by
      conv_lhs => rw [show N = idx + (N - idx) by omega, List.range_add]
    rw [h1]; congr 1
    have h2 : N - idx = 1 + (N - idx - 1) := by omega
    rw [h2, List.range_add, List.range_one]
    simp [Nat.add_assoc]
  have hfilt : (List.range N).filter P = (List.range idx).filter P ++ idx ::
      ((List.range (N - idx - 1)).map (idx + 1 + ·)).filter P := by
    conv_lhs => rw [hsplit]
    rw [List.filter_append, List.filter_cons, hP]; rfl
  have hcount : ((List.range N).filter P).length =
      ((List.range idx).filter P).length + 1 +
        (((List.range (N - idx - 1)).map (idx + 1 + ·)).filter P).length := by
    rw [hfilt]; simp; omega
  have hnd := filter_range_nodup N P
  have hlen_lt : ((List.range idx).filter P).length < ((List.range N).filter P).length := by
    omega
  have hget_k : ((List.range N).filter P)[((List.range idx).filter P).length]'hlen_lt = idx := by
    have := congrArg (·[((List.range idx).filter P).length]?) hfilt
    rw [List.getElem?_eq_getElem hlen_lt, List.getElem?_append_right le_rfl] at this
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at this
    exact this
  have hinj : ((List.range idx).filter P).length = k :=
    (List.Nodup.getElem_inj_iff hnd).mp hget_k
  exact ⟨hltN, hP, hinj⟩

private lemma filter_range_eq_of_rank {N : ℕ} {P : ℕ → Bool} {k idx : ℕ}
    (hk : k < ((List.range N).filter P).length)
    (_hlt : idx < N) (hP : P idx = true) (hrk : ((List.range idx).filter P).length = k) :
    ((List.range N).filter P)[k]'hk = idx := by
  have h1 := filter_range_getElem_rank N P k hk
  set j := ((List.range N).filter P)[k]'hk
  have hcmp : ∀ a b : ℕ, a < b → P a = true → P b = true →
      ((List.range a).filter P).length < ((List.range b).filter P).length := by
    intro a b hab hPa _
    have hsp : List.range b = List.range a ++ a :: (List.range (b - a - 1)).map (a + 1 + ·) := by
      have h' : List.range b = List.range a ++ (List.range (b - a)).map (a + ·) := by
        conv_lhs => rw [show b = a + (b - a) by omega, List.range_add]
      rw [h']; congr 1
      rw [show b - a = 1 + (b - a - 1) by omega, List.range_add, List.range_one]
      simp [Nat.add_assoc]
    rw [hsp, List.filter_append, List.filter_cons, hPa]
    simp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjlt | hidxlt
  · have := hcmp j idx hjlt h1.2.1 hP; omega
  · have := hcmp idx j hidxlt hP h1.2.1; omega

/-! ### Section 2: Canonical `Fin`-Indexed Edge and Incidence Bijections -/

private lemma triple_idx_bounds {n idx : ℕ} (h : idx < n * n * n) :
    0 < n ∧ idx / (n * n) < n ∧ (idx / n) % n < n ∧ idx % n < n := by
  have hn : 0 < n := by
    by_contra h0; have he0 : n = 0 := by omega
    subst he0; simp at h
  have ha : idx / (n * n) < n := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
  exact ⟨hn, ha, Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩

private lemma lin3_recombine {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    let idx := (a * n + b) * n + c
    idx < n * n * n ∧ idx / (n * n) = a ∧ (idx / n) % n = b ∧ idx % n = c := by
  have h1 : a * n + b < n * n := by
    calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
      _ = (a + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n ha
  have h2 : (a * n + b) * n + c < n * n * n := by
    calc (a * n + b) * n + c < (a * n + b) * n + n := Nat.add_lt_add_left hc _
      _ = (a * n + b + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n * n := Nat.mul_le_mul_right n h1
  have hn : 0 < n := Nat.zero_lt_of_lt hc
  have dm1_div : ((a * n + b) * n + c) / n = a * n + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hc, Nat.zero_add]
  have dm1_mod : ((a * n + b) * n + c) % n = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  have dm2_div : (a * n + b) / n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have dm2_mod : (a * n + b) % n = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  refine ⟨h2, ?_, ?_, dm1_mod⟩
  · rw [← Nat.div_div_eq_div_mul, dm1_div, dm2_div]
  · rw [dm1_div, dm2_mod]

private def edgeToTripleIdx (H : FinHypergraph3) (e : H.2.edges) : ℕ :=
  let s := e.1.sort (· ≤ ·)
  have hs : s.length = 3 := (Finset.length_sort (· ≤ ·)).trans (H.2.edge_card e.1 e.2)
  let a := s[0]'(by omega)
  let b := s[1]'(by omega)
  let c := s[2]'(by omega)
  (a.1 * H.1 + b.1) * H.1 + c.1

private def tripleIdxToEdge (H : FinHypergraph3) (idx : ℕ) (h : edgeTriplePred H idx = true) :
    H.2.edges :=
  let h1 := Bool.and_eq_true _ _ |>.mp h
  let h2 := Bool.and_eq_true _ _ |>.mp h1.1
  let h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have hlt : idx < H.1 * H.1 * H.1 := of_decide_eq_true h3.1
  have hb := triple_idx_bounds hlt
  have htri : hasTriple (H, idx / (H.1 * H.1), (idx / H.1) % H.1, idx % H.1) = true := h1.2
  ⟨{⟨idx / (H.1 * H.1), hb.2.1⟩, ⟨(idx / H.1) % H.1, hb.2.2.1⟩, ⟨idx % H.1, hb.2.2.2⟩}, by
    rw [hasTriple_def, dite_eq_left ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩, decide_eq_true_eq] at htri
    exact htri⟩

private lemma tripleIdxToEdge_congr {H : FinHypergraph3} {idx₁ idx₂ : ℕ}
    (heq : idx₁ = idx₂) (h₁ : edgeTriplePred H idx₁ = true) (h₂ : edgeTriplePred H idx₂ = true) :
    tripleIdxToEdge H idx₁ h₁ = tripleIdxToEdge H idx₂ h₂ := by
  subst heq; rfl

private lemma edgeToTripleIdx_spec (H : FinHypergraph3) (e : H.2.edges) :
    edgeTriplePred H (edgeToTripleIdx H e) = true ∧
      ∀ h, tripleIdxToEdge H (edgeToTripleIdx H e) h = e := by
  let s := e.1.sort (· ≤ ·)
  have hs : s.length = 3 := (Finset.length_sort (· ≤ ·)).trans (H.2.edge_card e.1 e.2)
  let a := s[0]'(by omega); let b := s[1]'(by omega); let c := s[2]'(by omega)
  have hsort : s.Pairwise (· ≤ ·) := e.1.pairwise_sort (· ≤ ·)
  have hnd : s.Nodup := e.1.sort_nodup (· ≤ ·)
  have hpw := List.pairwise_iff_getElem.mp hsort
  have hndpw := List.pairwise_iff_getElem.mp hnd
  have hab : a.1 < b.1 := lt_of_le_of_ne (hpw 0 1 (by omega) (by omega) (by omega))
    (fun h ↦ hndpw 0 1 (by omega) (by omega) (by omega) (Fin.ext h))
  have hbc : b.1 < c.1 := lt_of_le_of_ne (hpw 1 2 (by omega) (by omega) (by omega))
    (fun h ↦ hndpw 1 2 (by omega) (by omega) (by omega) (Fin.ext h))
  have he_eq : ({a, b, c} : Finset (Fin H.1)) = e.1 := by
    have hseq : s = [a, b, c] := by
      refine List.ext_getElem (by simp [hs]) fun i hi _ ↦ ?_
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
    ext x
    have hm : x ∈ s ↔ x ∈ e.1 := Finset.mem_sort (· ≤ ·)
    rw [← hm, hseq]
    simp [a, b, c]
  have hlin := lin3_recombine a.2 b.2 c.2
  have hpred : edgeTriplePred H (edgeToTripleIdx H e) = true := by
    change edgeTriplePred H ((a.1 * H.1 + b.1) * H.1 + c.1) = true
    rw [edgeTriplePred_def, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨decide_eq_true hlin.1, decide_eq_true (by rw [hlin.2.1, hlin.2.2.1]; exact hab)⟩,
      decide_eq_true (by rw [hlin.2.2.1, hlin.2.2.2]; exact hbc)⟩, ?_⟩
    rw [hlin.2.1, hlin.2.2.1, hlin.2.2.2, hasTriple_def, dite_eq_left ⟨a.2, b.2, c.2⟩,
      decide_eq_true_eq]
    simpa only [Fin.eta, he_eq] using e.2
  refine ⟨hpred, fun h ↦ Subtype.ext ?_⟩
  change ({⟨edgeToTripleIdx H e / (H.1 * H.1), _⟩, ⟨(edgeToTripleIdx H e / H.1) % H.1, _⟩,
    ⟨edgeToTripleIdx H e % H.1, _⟩} : Finset (Fin H.1)) = e.1
  have hv0 : edgeToTripleIdx H e / (H.1 * H.1) = a.1 := hlin.2.1
  have hv1 : (edgeToTripleIdx H e / H.1) % H.1 = b.1 := hlin.2.2.1
  have hv2 : edgeToTripleIdx H e % H.1 = c.1 := hlin.2.2.2
  simpa [Fin.ext_iff, hv0, hv1, hv2] using he_eq

private lemma edgeToTripleIdx_tripleIdxToEdge (H : FinHypergraph3) (idx : ℕ)
    (h : edgeTriplePred H idx = true) :
    edgeToTripleIdx H (tripleIdxToEdge H idx h) = idx := by
  have h1 := Bool.and_eq_true _ _ |>.mp h
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have h3 := Bool.and_eq_true _ _ |>.mp h2.1
  have hlt : idx < H.1 * H.1 * H.1 := of_decide_eq_true h3.1
  have hab : idx / (H.1 * H.1) < (idx / H.1) % H.1 := of_decide_eq_true h3.2
  have hbc : (idx / H.1) % H.1 < idx % H.1 := of_decide_eq_true h2.2
  have hb := triple_idx_bounds hlt
  let a : Fin H.1 := ⟨idx / (H.1 * H.1), hb.2.1⟩
  let b : Fin H.1 := ⟨(idx / H.1) % H.1, hb.2.2.1⟩
  let c : Fin H.1 := ⟨idx % H.1, hb.2.2.2⟩
  have hsort_eq : (tripleIdxToEdge H idx h).1.sort (· ≤ ·) = [a, b, c] := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      ((tripleIdxToEdge H idx h).1.pairwise_sort (· ≤ ·)) ?_ ?_
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_,
        List.pairwise_singleton _ _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> [exact hab.le; exact (hab.trans hbc).le]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact hbc.le
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
          not_false_eq_true, and_true, List.nodup_nil]
        refine ⟨⟨fun h' ↦ ?_, fun h' ↦ ?_⟩, fun h' ↦ ?_⟩
        · have := congrArg Fin.val h'; dsimp [a, b] at this; omega
        · have := congrArg Fin.val h'; dsimp [a, c] at this; omega
        · have := congrArg Fin.val h'; dsimp [b, c] at this; omega)]
      intro x; rw [Finset.mem_sort]
      simp [tripleIdxToEdge, a, b, c]
  have hlen : ((tripleIdxToEdge H idx h).1.sort (· ≤ ·)).length = 3 := by rw [hsort_eq]; rfl
  have hs0 : ((tripleIdxToEdge H idx h).1.sort (· ≤ ·))[0]'(by omega) = a := by
    have hg := congrArg (·[0]?) hsort_eq
    rw [List.getElem?_eq_getElem (by omega)] at hg; exact Option.some.inj hg
  have hs1 : ((tripleIdxToEdge H idx h).1.sort (· ≤ ·))[1]'(by omega) = b := by
    have hg := congrArg (·[1]?) hsort_eq
    rw [List.getElem?_eq_getElem (by omega)] at hg; exact Option.some.inj hg
  have hs2 : ((tripleIdxToEdge H idx h).1.sort (· ≤ ·))[2]'(by omega) = c := by
    have hg := congrArg (·[2]?) hsort_eq
    rw [List.getElem?_eq_getElem (by omega)] at hg; exact Option.some.inj hg
  dsimp only [edgeToTripleIdx]
  rw [hs0, hs1, hs2]
  change (a.1 * H.1 + b.1) * H.1 + c.1 = idx
  dsimp only [a, b, c]
  have h1' : idx / (H.1 * H.1) * H.1 + (idx / H.1) % H.1 = idx / H.1 := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ H.1, Nat.div_add_mod]
  rw [h1', Nat.mul_comm _ H.1, Nat.div_add_mod]

private def edgeIdxs (H : FinHypergraph3) : List ℕ :=
  (List.range (H.1 * H.1 * H.1)).filter (edgeTriplePred H)

private def finIncIdxs (H : FinHypergraph3) (x : Fin H.1) : List ℕ :=
  (List.range (H.1 * H.1 * H.1)).filter (incTriplePred H x.1)

private lemma length_edgeIdxs (H : FinHypergraph3) : (edgeIdxs H).length = #H.2.edges := by
  have hnd : (edgeIdxs H).Nodup := filter_range_nodup _ _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun idx hidx ↦ (tripleIdxToEdge H idx
      (List.mem_filter.mp (List.mem_toFinset.mp hidx)).2).1) ?_ ?_ ?_
  · intro idx hidx
    exact (tripleIdxToEdge H idx (List.mem_filter.mp (List.mem_toFinset.mp hidx)).2).2
  · intro i₁ h₁ i₂ h₂ heq
    have hi₁ := (List.mem_filter.mp (List.mem_toFinset.mp h₁)).2
    have hi₂ := (List.mem_filter.mp (List.mem_toFinset.mp h₂)).2
    have h1 := edgeToTripleIdx_tripleIdxToEdge H i₁ hi₁
    have h2 := edgeToTripleIdx_tripleIdxToEdge H i₂ hi₂
    have heq' : tripleIdxToEdge H i₁ hi₁ = tripleIdxToEdge H i₂ hi₂ := Subtype.ext heq
    rw [← h1, ← h2, heq']
  · intro e he
    have hsp := edgeToTripleIdx_spec H ⟨e, he⟩
    have h1 := Bool.and_eq_true _ _ |>.mp hsp.1
    have h2 := Bool.and_eq_true _ _ |>.mp h1.1
    have h3 := Bool.and_eq_true _ _ |>.mp h2.1
    have hlt : edgeToTripleIdx H ⟨e, he⟩ < H.1 * H.1 * H.1 := of_decide_eq_true h3.1
    refine ⟨edgeToTripleIdx H ⟨e, he⟩, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hsp.1⟩), ?_⟩
    exact congrArg Subtype.val (hsp.2 hsp.1)

/-- Canonical computable bijection `Fin (#H.2.edges) ≃ H.2.edges` ordering hyperedges by
`(a * n + b) * n + c` (`a < b < c`). -/
def finEdgeEquiv (H : FinHypergraph3) : Fin (#H.2.edges) ≃ H.2.edges where
  toFun eId :=
    let idx := (edgeIdxs H)[eId.1]'(by rw [length_edgeIdxs]; exact eId.2)
    tripleIdxToEdge H idx (List.mem_filter.mp (List.getElem_mem _)).2
  invFun e :=
    let idx := edgeToTripleIdx H e
    have hsp := edgeToTripleIdx_spec H e
    have hlt : idx < H.1 * H.1 * H.1 := of_decide_eq_true
      ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp
        ((Bool.and_eq_true _ _ |>.mp hsp.1).1)).1)).1)
    have hmem : idx ∈ edgeIdxs H := List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hsp.1⟩
    ⟨(edgeIdxs H).idxOf idx, by rw [← length_edgeIdxs]; exact List.idxOf_lt_length_iff.mpr hmem⟩
  left_inv eId := by
    apply Fin.ext
    have hget_lt : eId.1 < (edgeIdxs H).length := by rw [length_edgeIdxs]; exact eId.2
    have hP : edgeTriplePred H ((edgeIdxs H)[eId.1]'hget_lt) = true :=
      (List.mem_filter.mp (List.getElem_mem hget_lt)).2
    have h_eq : edgeToTripleIdx H (tripleIdxToEdge H ((edgeIdxs H)[eId.1]'hget_lt) hP) =
        (edgeIdxs H)[eId.1]'hget_lt := edgeToTripleIdx_tripleIdxToEdge H _ hP
    change (edgeIdxs H).idxOf (edgeToTripleIdx H _) = eId.1
    rw [h_eq]
    exact (List.Nodup.getElem_inj_iff (filter_range_nodup _ _)).mp
      (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hget_lt)))
  right_inv e := by
    have hsp := edgeToTripleIdx_spec H e
    have hlt : edgeToTripleIdx H e < H.1 * H.1 * H.1 := of_decide_eq_true
      ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp
        ((Bool.and_eq_true _ _ |>.mp hsp.1).1)).1)).1)
    have hmem : edgeToTripleIdx H e ∈ edgeIdxs H :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hsp.1⟩
    have hget_lt := List.idxOf_lt_length_iff.mpr hmem
    have hget : (edgeIdxs H)[(edgeIdxs H).idxOf (edgeToTripleIdx H e)]'hget_lt =
        edgeToTripleIdx H e := List.getElem_idxOf hget_lt
    dsimp only
    exact (tripleIdxToEdge_congr hget _ hsp.1).trans (hsp.2 hsp.1)

private lemma mem_tripleIdxToEdge_iff (H : FinHypergraph3) (idx : ℕ)
    (h : edgeTriplePred H idx = true) (x : Fin H.1) :
    x ∈ (tripleIdxToEdge H idx h).1 ↔ incTriplePred H x.1 idx = true := by
  rw [incTriplePred_def, h, Bool.true_and, Bool.or_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  simp only [tripleIdxToEdge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  simp only [eq_comm, or_assoc]

private lemma length_finIncIdxs (H : FinHypergraph3) (x : Fin H.1) :
    (finIncIdxs H x).length = H.2.degree x := by
  have hnd : (finIncIdxs H x).Nodup := filter_range_nodup _ _
  rw [← List.toFinset_card_of_nodup hnd, TauCeti.UniformHypergraph.degree_def]
  refine Finset.card_bij (fun idx hidx ↦ (tripleIdxToEdge H idx
      ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_toFinset.mp hidx)).2).1)).1)
      ?_ ?_ ?_
  · intro idx hidx
    have hinc := (List.mem_filter.mp (List.mem_toFinset.mp hidx)).2
    have hP := (Bool.and_eq_true _ _ |>.mp hinc).1
    refine TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨(tripleIdxToEdge H idx hP).2, ?_⟩
    exact (mem_tripleIdxToEdge_iff H idx hP x).mpr hinc
  · intro i₁ h₁ i₂ h₂ heq
    have hi₁ := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_toFinset.mp h₁)).2).1
    have hi₂ := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_toFinset.mp h₂)).2).1
    have heq' : tripleIdxToEdge H i₁ hi₁ = tripleIdxToEdge H i₂ hi₂ := Subtype.ext heq
    rw [← edgeToTripleIdx_tripleIdxToEdge H i₁ hi₁,
      ← edgeToTripleIdx_tripleIdxToEdge H i₂ hi₂, heq']
  · intro e he
    obtain ⟨heE, hxe⟩ := TauCeti.UniformHypergraph.mem_incEdges_iff.mp he
    have hsp := edgeToTripleIdx_spec H ⟨e, heE⟩
    have hlt : edgeToTripleIdx H ⟨e, heE⟩ < H.1 * H.1 * H.1 := of_decide_eq_true
      ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp
        ((Bool.and_eq_true _ _ |>.mp hsp.1).1)).1)).1)
    have hmem_e : x ∈ (tripleIdxToEdge H (edgeToTripleIdx H ⟨e, heE⟩) hsp.1).1 := by
      rw [hsp.2 hsp.1]; exact hxe
    have hinc := (mem_tripleIdxToEdge_iff H _ hsp.1 x).mp hmem_e
    refine ⟨edgeToTripleIdx H ⟨e, heE⟩, List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hinc⟩), ?_⟩
    exact congrArg Subtype.val (hsp.2 hsp.1)

/-- Canonical computable bijection `Fin k ≃ H.2.incEdges x` for a `k`-regular `3`-uniform
hypergraph `H : FinHypergraph3` on `Fin H.1`. -/
def finIncOrd (H : FinHypergraph3) {k : ℕ} (hreg : ∀ x : Fin H.1, H.2.degree x = k)
    (x : Fin H.1) : Fin k ≃ H.2.incEdges x where
  toFun i :=
    let idx := (finIncIdxs H x)[i.1]'(by rw [length_finIncIdxs, hreg x]; exact i.2)
    have hinc : incTriplePred H x.1 idx = true := (List.mem_filter.mp (List.getElem_mem _)).2
    have hP : edgeTriplePred H idx = true := (Bool.and_eq_true _ _ |>.mp hinc).1
    ⟨(tripleIdxToEdge H idx hP).1, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr
      ⟨(tripleIdxToEdge H idx hP).2, (mem_tripleIdxToEdge_iff H idx hP x).mpr hinc⟩⟩
  invFun e :=
    have heE := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp e.2).1
    have hxe := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp e.2).2
    let idx := edgeToTripleIdx H ⟨e.1, heE⟩
    have hsp := edgeToTripleIdx_spec H ⟨e.1, heE⟩
    have hlt : idx < H.1 * H.1 * H.1 := of_decide_eq_true
      ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp
        ((Bool.and_eq_true _ _ |>.mp hsp.1).1)).1)).1)
    have hinc := (mem_tripleIdxToEdge_iff H idx hsp.1 x).mp (by rw [hsp.2 hsp.1]; exact hxe)
    have hmem : idx ∈ finIncIdxs H x := List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hinc⟩
    ⟨(finIncIdxs H x).idxOf idx,
      by rw [← hreg x, ← length_finIncIdxs]; exact List.idxOf_lt_length_iff.mpr hmem⟩
  left_inv i := by
    apply Fin.ext
    have hget_lt : i.1 < (finIncIdxs H x).length := by rw [length_finIncIdxs, hreg x]; exact i.2
    have hinc : incTriplePred H x.1 ((finIncIdxs H x)[i.1]'hget_lt) = true :=
      (List.mem_filter.mp (List.getElem_mem hget_lt)).2
    have hP : edgeTriplePred H ((finIncIdxs H x)[i.1]'hget_lt) = true :=
      (Bool.and_eq_true _ _ |>.mp hinc).1
    have heq : edgeToTripleIdx H
        (⟨(tripleIdxToEdge H ((finIncIdxs H x)[i.1]'hget_lt) hP).1,
          (tripleIdxToEdge H ((finIncIdxs H x)[i.1]'hget_lt) hP).2⟩ : H.2.edges) =
        (finIncIdxs H x)[i.1]'hget_lt :=
      edgeToTripleIdx_tripleIdxToEdge H _ hP
    change (finIncIdxs H x).idxOf (edgeToTripleIdx H _) = i.1
    rw [heq]
    exact (List.Nodup.getElem_inj_iff (filter_range_nodup _ _)).mp
      (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hget_lt)))
  right_inv e := by
    have heE := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp e.2).1
    have hsp := edgeToTripleIdx_spec H ⟨e.1, heE⟩
    have hlt : edgeToTripleIdx H ⟨e.1, heE⟩ < H.1 * H.1 * H.1 := of_decide_eq_true
      ((Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp
        ((Bool.and_eq_true _ _ |>.mp hsp.1).1)).1)).1)
    have hxe := (TauCeti.UniformHypergraph.mem_incEdges_iff.mp e.2).2
    have hinc := (mem_tripleIdxToEdge_iff H _ hsp.1 x).mp (by rw [hsp.2 hsp.1]; exact hxe)
    have hmem : edgeToTripleIdx H ⟨e.1, heE⟩ ∈ finIncIdxs H x :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hinc⟩
    have hget_lt := List.idxOf_lt_length_iff.mpr hmem
    have hget : (finIncIdxs H x)[(finIncIdxs H x).idxOf (edgeToTripleIdx H ⟨e.1, heE⟩)]'hget_lt =
        edgeToTripleIdx H ⟨e.1, heE⟩ := List.getElem_idxOf hget_lt
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((tripleIdxToEdge_congr hget _ hsp.1).trans (hsp.2 hsp.1))

/-! ### Section 3: Polytime Edge Count and Incidence-Edge Matching -/

/-- Hyperedge count of `H : FinHypergraph3` computed via ordered triple enumeration. -/
def finNumEdges (H : FinHypergraph3) : ℕ :=
  ((List.range (H.1 * H.1 * H.1)).filter (edgeTriplePred H)).length

lemma finNumEdges_eq_card (H : FinHypergraph3) : finNumEdges H = #H.2.edges :=
  length_edgeIdxs H

private lemma poly_hypergraphNumVerts :
    ComputableInPolyTime encodeFinHypergraph3 unaryUnit (fun H : FinHypergraph3 ↦ H.1) :=
  computableInPolyTime_hypergraphNumVerts.of_eq fun H ↦ hypergraphNumVerts_def H

private lemma poly_edgeTriplePred :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph3 unaryUnit) encodeBool
      (fun p : FinHypergraph3 × ℕ ↦ edgeTriplePred p.1 p.2) := by
  let enc := encodeProdList encodeFinHypergraph3 unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p : FinHypergraph3 × ℕ ↦ p.1.1) :=
    pfst.comp poly_hypergraphNumVerts
  have ha := pdiv psnd (pmul hn hn)
  have hb := pmod (pdiv psnd hn) hn
  have hc := pmod psnd hn
  have hlt := plt psnd (pmul (pmul hn hn) hn)
  have hord := (plt ha hb).and (plt hb hc)
  have htri := (pfst.prodMk (ha.prodMk (hb.prodMk hc))).comp computableInPolyTime_hasTriple
  exact ((hlt.and hord).and htri).of_eq fun ⟨H, idx⟩ ↦ by
    rw [edgeTriplePred_def]; simp only [Bool.and_assoc, Function.comp_apply]

/-- Computing `#H.2.edges` (`finNumEdges H`) from `encodeFinHypergraph3` is in FP. -/
theorem computableInPolyTime_finNumEdges :
    ComputableInPolyTime encodeFinHypergraph3 unaryUnit finNumEdges :=
  ((pmul (pmul poly_hypergraphNumVerts poly_hypergraphNumVerts) poly_hypergraphNumVerts).count_lt
    poly_edgeTriplePred).of_eq fun _ ↦ rfl

/-- Polytime indicator testing whether the `i`-th incident edge of `x` equals the `eId`-th
edge of `H`. -/
def finIncMatch (H : FinHypergraph3) (x i eId : ℕ) : Bool :=
  (List.range (H.1 * H.1 * H.1)).any fun idx ↦
    incTriplePred H x idx &&
      decide (((List.range idx).filter (incTriplePred H x)).length = i) &&
      decide (((List.range idx).filter (edgeTriplePred H)).length = eId)

lemma finIncMatch_def (H : FinHypergraph3) (x i eId : ℕ) :
    finIncMatch H x i eId =
      (List.range (H.1 * H.1 * H.1)).any fun idx ↦
        incTriplePred H x idx &&
          decide (((List.range idx).filter (incTriplePred H x)).length = i) &&
          decide (((List.range idx).filter (edgeTriplePred H)).length = eId) := by rfl

private lemma poly_incTriplePred :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeFinHypergraph3 unaryUnit) unaryUnit)
      encodeBool (fun q : (FinHypergraph3 × ℕ) × ℕ ↦ incTriplePred q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList encodeFinHypergraph3 unaryUnit) unaryUnit
  have hH : ComputableInPolyTime enc encodeFinHypergraph3 (fun q ↦ q.1.1) := pfst.comp pfst
  have hx : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1) :=
    hH.comp poly_hypergraphNumVerts
  have hP := (hH.prodMk psnd).comp poly_edgeTriplePred
  have ha := pdiv psnd (pmul hn hn)
  have hb := pmod (pdiv psnd hn) hn
  have hc := pmod psnd hn
  have hmem := ((peq ha hx).or (peq hb hx)).or (peq hc hx)
  exact (hP.and hmem).of_eq fun ⟨⟨H, x⟩, idx⟩ ↦ (incTriplePred_def H x idx).symm

/-- Computing `finIncMatch` on `(H, x, i, eId)` is in FP. -/
theorem computableInPolyTime_finIncMatch :
    ComputableInPolyTime
      (encodeProdList encodeFinHypergraph3
        (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
      encodeBool (fun q : FinHypergraph3 × ℕ × ℕ × ℕ ↦ finIncMatch q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let enc := encodeProdList encodeFinHypergraph3
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
  let enc1 := encodeProdList enc unaryUnit
  have hH0 : ComputableInPolyTime enc encodeFinHypergraph3 (fun q ↦ q.1) := pfst
  have hn0 := hH0.comp poly_hypergraphNumVerts
  have hbound := pmul (pmul hn0 hn0) hn0
  have hH1 : ComputableInPolyTime enc1 encodeFinHypergraph3 (fun r ↦ r.1.1) := pfst.comp pfst
  have hx1 : ComputableInPolyTime enc1 unaryUnit (fun r ↦ r.1.2.1) := pfst.comp (psnd.comp pfst)
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun r ↦ r.1.2.2.1) :=
    pfst.comp (psnd.comp (psnd.comp pfst))
  have he1 : ComputableInPolyTime enc1 unaryUnit (fun r ↦ r.1.2.2.2) :=
    pfst.comp (psnd.comp (psnd.comp psnd))
  have hinc := ((hH1.prodMk hx1).prodMk psnd).comp poly_incTriplePred
  have hrankInc : ComputableInPolyTime enc1 unaryUnit
      (fun r : (FinHypergraph3 × ℕ × ℕ × ℕ) × ℕ ↦
        ((List.range r.2).filter (incTriplePred r.1.1 r.1.2.1)).length) :=
    psnd.count_lt (((((pfst.comp hH1).prodMk (pfst.comp hx1)).prodMk psnd).comp
      poly_incTriplePred))
  have hrankEdge : ComputableInPolyTime enc1 unaryUnit
      (fun r : (FinHypergraph3 × ℕ × ℕ × ℕ) × ℕ ↦
        ((List.range r.2).filter (edgeTriplePred r.1.1)).length) :=
    psnd.count_lt (((pfst.comp hH1).prodMk psnd).comp poly_edgeTriplePred)
  exact (hbound.exists_lt ((hinc.and (peq hrankInc hi1)).and (peq hrankEdge he1))).of_eq
    fun _ ↦ rfl

/-- Exact equivalence between `finIncMatch H x.1 i.1 eId.1 = true` and incidence matching
`(finIncOrd H hreg x i).1 = (finEdgeEquiv H eId).1`. -/
theorem finIncMatch_iff (H : FinHypergraph3) {k : ℕ} (hreg : ∀ x : Fin H.1, H.2.degree x = k)
    (x : Fin H.1) (i : Fin k) (eId : Fin (#H.2.edges)) :
    finIncMatch H x.1 i.1 eId.1 = true ↔
      (finIncOrd H hreg x i).1 = (finEdgeEquiv H eId).1 := by
  rw [finIncMatch_def, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  have hi_len : i.1 < (finIncIdxs H x).length := by
    rw [length_finIncIdxs, hreg x]; exact i.2
  have he_len : eId.1 < (edgeIdxs H).length := by
    rw [length_edgeIdxs]; exact eId.2
  have h1 := filter_range_getElem_rank (H.1 * H.1 * H.1) (incTriplePred H x.1) i.1 hi_len
  have h2 := filter_range_getElem_rank (H.1 * H.1 * H.1) (edgeTriplePred H) eId.1 he_len
  set idx₁ := (finIncIdxs H x)[i.1]'hi_len
  set idx₂ := (edgeIdxs H)[eId.1]'he_len
  have hP₁ : edgeTriplePred H idx₁ = true := (Bool.and_eq_true _ _ |>.mp h1.2.1).1
  have hP₂ : edgeTriplePred H idx₂ = true := h2.2.1
  have hid_eq : (finIncOrd H hreg x i).1 = (finEdgeEquiv H eId).1 ↔ idx₁ = idx₂ := by
    dsimp only [finIncOrd, finEdgeEquiv]
    constructor
    · intro h
      have hsub : tripleIdxToEdge H idx₁ hP₁ = tripleIdxToEdge H idx₂ hP₂ := Subtype.ext h
      have := congrArg (edgeToTripleIdx H) hsub
      rwa [edgeToTripleIdx_tripleIdxToEdge, edgeToTripleIdx_tripleIdxToEdge] at this
    · intro heq
      exact congrArg Subtype.val (tripleIdxToEdge_congr heq hP₁ hP₂)
  rw [hid_eq]
  constructor
  · rintro ⟨idx, hlt, ⟨hinc, hr1⟩, hr2⟩
    have hP : edgeTriplePred H idx = true := (Bool.and_eq_true _ _ |>.mp hinc).1
    have hidx1 := filter_range_eq_of_rank hi_len hlt hinc hr1
    have hidx2 := filter_range_eq_of_rank he_len hlt hP hr2
    exact hidx1.trans hidx2.symm
  · intro heq
    refine ⟨idx₁, h1.1, ⟨h1.2.1, h1.2.2⟩, heq ▸ h2.2.2⟩

end Papers.arxiv_2311_09042
