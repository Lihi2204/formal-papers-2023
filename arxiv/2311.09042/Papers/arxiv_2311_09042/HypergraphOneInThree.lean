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

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import Papers.arxiv_2311_09042.HypergraphOneInThreeGadgets

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# Unconditional $\mathrm{NP}$-Completeness of $k$-Regular $3$-Hypergraph $1$-in-$3$-Colouring

Defines the canonical finite `3`-uniform hypergraph carrier `FinHypergraph3` and injective unary
plus adjacency-cube encoding `encodeFinHypergraph3`, proves polynomial-time vertex-count, triple-
membership, vertex-degree, and `k`-regularity decision procedures, proves $\mathrm{NP}$-membership
of `hypergraphOneInThreeLanguage` (`h-1-in-3-col`) and `kRegularHypergraphOneInThreeLanguage k`,
constructs the polynomial-time Karp reduction `threeSATToKRegularHypergraph` from `3`-SAT
(`threeSATLanguage`) for every fixed `k ≥ 3`, and establishes unconditional $\mathrm{NP}$-
completeness of both languages under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_09042.FinHypergraph3`,
  `Papers.arxiv_2311_09042.encodeFinHypergraph3`,
  `Papers.arxiv_2311_09042.encodeFinHypergraph3_injective`: canonical finite `3`-uniform
  hypergraph carrier and injective bit-string encoding.
- `Papers.arxiv_2311_09042.hypergraphNumVerts`, `Papers.arxiv_2311_09042.hasTriple`,
  `Papers.arxiv_2311_09042.hypergraphDeg`, `Papers.arxiv_2311_09042.isKRegular3`:
  polynomial-time extractors and `k`-regularity test (`inP_isKRegular3`).
- `Papers.arxiv_2311_09042.hypergraphOneInThreeLanguage`,
  `Papers.arxiv_2311_09042.kRegularHypergraphOneInThreeLanguage`,
  `Papers.arxiv_2311_09042.hypergraphOneInThreeLanguage_inNP`,
  `Papers.arxiv_2311_09042.kRegularHypergraphOneInThreeLanguage_inNP`: decision languages and
  $\mathrm{NP}$-membership proofs.
- `Papers.arxiv_2311_09042.threeSATToKRegularHypergraph`,
  `Papers.arxiv_2311_09042.computableInPolyTime_threeSATToKRegularHypergraph`,
  `Papers.arxiv_2311_09042.polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree`,
  `Papers.arxiv_2311_09042.isNPComplete_kRegularHypergraphOneInThreeLanguage`,
  `Papers.arxiv_2311_09042.isNPComplete_hypergraphOneInThreeLanguage`: unconditional
  $\mathrm{NP}$-completeness for all `k ≥ 3` and general `h-1-in-3-col`, plus concrete
  witness separations (`hypergraphOneInThree_witness_separation`).

## Source correspondence

- Section 3 (`main.tex:742-763`, citing Kratochvíl 2003): `h-1-in-3-col` (`Problem 2`) and
  $\mathrm{NP}$-hardness/completeness of `k`-regular $3$-uniform hypergraph $1$-in-$3$-colouring
  for $k \ge 3$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open Finset Computability

/-! ### Section 1: Canonical `FinHypergraph3` Carrier, Encoding, and Polytime Primitives -/

/-- Canonical carrier of finite `3`-uniform hypergraphs on `Fin n`. -/
abbrev FinHypergraph3 : Type := Σ n : ℕ, TauCeti.UniformHypergraph 3 (Fin n)

/-- Canonical bit-string encoding of `H = ⟨n, H₂⟩ : FinHypergraph3`: the vertex count `n` in
prefix-free unary (`1^n 0`) followed by the `n^3` triple-membership bits
`decide ({a, b, c} ∈ H₂.edges)` in row-major `(a, b, c)` order. -/
def encodeFinHypergraph3 (H : FinHypergraph3) : List Bool :=
  encodeUnaryNat H.1 ++ (List.finRange H.1).flatMap fun a ↦
    (List.finRange H.1).flatMap fun b ↦
      (List.finRange H.1).map fun c ↦ decide (({a, b, c} : Finset (Fin H.1)) ∈ H.2.edges)

lemma encodeFinHypergraph3_def (H : FinHypergraph3) :
    encodeFinHypergraph3 H = encodeUnaryNat H.1 ++ (List.finRange H.1).flatMap fun a ↦
      (List.finRange H.1).flatMap fun b ↦
        (List.finRange H.1).map fun c ↦
          decide (({a, b, c} : Finset (Fin H.1)) ∈ H.2.edges) := by rfl

private def tripleBitTable (n : ℕ) (P : Fin n → Fin n → Fin n → Bool) : List Bool :=
  (List.finRange n).flatMap fun a ↦
    (List.finRange n).flatMap fun b ↦
      (List.finRange n).map fun c ↦ P a b c

private lemma length_tripleBitTable (n : ℕ) (P : Fin n → Fin n → Fin n → Bool) :
    (tripleBitTable n P).length = n * n * n := by
  have h1 (a : Fin n) : ((List.finRange n).flatMap fun b ↦
      (List.finRange n).map fun c ↦ P a b c).length = n * n := by
    simp [List.length_flatMap, List.map_const']
  rw [tripleBitTable, List.length_flatMap, List.map_congr_left (fun a _ ↦ h1 a),
    List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  ring

private lemma flatMap_const_length_getD {α : Type*} (L : List α) (g : α → List Bool) (m : ℕ)
    (hm : ∀ x ∈ L, (g x).length = m) {i j : ℕ} (hi : i < L.length) (hj : j < m) :
    (L.flatMap g).getD (i * m + j) false = (g (L[i]'hi)).getD j false := by
  induction L generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    have hx : (g x).length = m := hm x (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (g x).length ≤ (i' + 1) * m + j := by rw [hx, Nat.add_one_mul]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
        show (i' + 1) * m + j - (g x).length = i' * m + j by rw [hx, Nat.add_one_mul]; omega,
        ← List.getD_eq_getElem?_getD]
      exact ih (fun y hy ↦ hm y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hi)

private lemma getD_tripleBitTable (n : ℕ) (P : Fin n → Fin n → Fin n → Bool) (a b c : Fin n) :
    (tripleBitTable n P).getD ((a.1 * n + b.1) * n + c.1) false = P a b c := by
  have h1 (x : Fin n) : ((List.finRange n).flatMap fun b' ↦
      (List.finRange n).map fun c' ↦ P x b' c').length = n * n := by
    simp [List.length_flatMap, List.map_const']
  have h2 (y : Fin n) : ((List.finRange n).map fun c' ↦ P a y c').length = n := by simp
  have hbc : b.1 * n + c.1 < n * n := by
    calc b.1 * n + c.1 < b.1 * n + n := Nat.add_lt_add_left c.2 _
      _ = (b.1 + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n b.2
  rw [show (a.1 * n + b.1) * n + c.1 = a.1 * (n * n) + (b.1 * n + c.1) by ring]
  rw [tripleBitTable, flatMap_const_length_getD _ _ (n * n) (fun x _ ↦ h1 x)
    (by simp [a.2]) hbc]
  have ha : (List.finRange n)[a.1]'(by simp [a.2]) = a := by simp
  rw [ha, flatMap_const_length_getD _ _ n (fun y _ ↦ h2 y) (by simp [b.2]) c.2]
  have hb : (List.finRange n)[b.1]'(by simp [b.2]) = b := by simp
  rw [hb, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp [c.2])]
  simp

private lemma lin3_lt {a b c n : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) :
    (a * n + b) * n + c < n * n * n := by
  have h1 : a * n + b < n * n := by
    calc a * n + b < a * n + n := Nat.add_lt_add_left hb _
      _ = (a + 1) * n := by rw [Nat.add_one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n ha
  calc (a * n + b) * n + c < (a * n + b) * n + n := Nat.add_lt_add_left hc _
    _ = (a * n + b + 1) * n := by rw [Nat.add_one_mul]
    _ ≤ n * n * n := Nat.mul_le_mul_right n h1

private lemma lin3_div_mod {idx n : ℕ} :
    ((idx / (n * n)) * n + (idx / n) % n) * n + idx % n = idx := by
  have h1 : (idx / (n * n)) * n + (idx / n) % n = idx / n := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_comm _ n, Nat.div_add_mod]
  rw [h1, Nat.mul_comm _ n, Nat.div_add_mod]

private lemma tripleBitTable_eq_map_range (n : ℕ) (P : ℕ → ℕ → ℕ → Bool) :
    tripleBitTable n (fun a b c ↦ P a.1 b.1 c.1) =
      (List.range (n * n * n)).map fun idx ↦ P (idx / (n * n)) ((idx / n) % n) (idx % n) := by
  refine List.ext_getElem (by simp [length_tripleBitTable]) fun idx h1 h2 ↦ ?_
  have h1' : idx < n * n * n := by
    rw [← length_tripleBitTable n (fun a b c ↦ P a.1 b.1 c.1)]; exact h1
  have hn : 0 < n := by
    by_contra h0; have he0 : n = 0 := by omega
    subst he0; simp at h1'
  have ha : idx / (n * n) < n := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
  have hb : (idx / n) % n < n := Nat.mod_lt _ hn
  have hc : idx % n < n := Nat.mod_lt _ hn
  have hget : (tripleBitTable n (fun a b c ↦ P a.1 b.1 c.1))[idx]'h1 =
      (tripleBitTable n (fun a b c ↦ P a.1 b.1 c.1)).getD idx false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; rfl
  rw [hget]
  conv_lhs => rw [← lin3_div_mod (idx := idx) (n := n)]
  rw [getD_tripleBitTable _ _ ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩]
  simp

private lemma getD_append_add_len (L₁ L₂ : List Bool) (q : ℕ) :
    (L₁ ++ L₂).getD (L₁.length + q) false = L₂.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Exact bit-length of `encodeFinHypergraph3 H`: `H.1 + 1 + H.1 * H.1 * H.1`. -/
@[simp, grind =]
lemma length_encodeFinHypergraph3 (H : FinHypergraph3) :
    (encodeFinHypergraph3 H).length = H.1 + 1 + H.1 * H.1 * H.1 := by
  rw [encodeFinHypergraph3_def, List.length_append, length_encodeUnaryNat,
    show ((List.finRange H.1).flatMap _) = tripleBitTable H.1 _ from rfl, length_tripleBitTable]

/-- The vertex count `H.1` is bounded by `(encodeFinHypergraph3 H).length`. -/
lemma numVerts_le_length_encodeFinHypergraph3 (H : FinHypergraph3) :
    H.1 ≤ (encodeFinHypergraph3 H).length := by
  rw [length_encodeFinHypergraph3]; omega

/-- Extracting the prefix-free unary token `0` from `encodeFinHypergraph3 H` recovers `H.1`. -/
@[simp, grind =]
lemma nthUnaryToken_encodeFinHypergraph3 (H : FinHypergraph3) :
    nthUnaryToken (encodeFinHypergraph3 H) 0 = H.1 := by
  rw [encodeFinHypergraph3_def, nthUnaryToken_encodeUnaryNat_append]

/-- Reading bit `H.1 + 1 + (a.1 * H.1 + b.1) * H.1 + c.1` of `encodeFinHypergraph3 H` recovers
`decide ({a, b, c} ∈ H.2.edges)`. -/
@[simp, grind =]
lemma getD_encodeFinHypergraph3 (H : FinHypergraph3) (a b c : Fin H.1) :
    (encodeFinHypergraph3 H)[H.1 + 1 + (a.1 * H.1 + b.1) * H.1 + c.1]?.getD false =
      decide (({a, b, c} : Finset (Fin H.1)) ∈ H.2.edges) := by
  rw [← List.getD_eq_getElem?_getD, encodeFinHypergraph3_def, Nat.add_assoc (H.1 + 1),
    ← length_encodeUnaryNat H.1, getD_append_add_len]
  exact getD_tripleBitTable H.1 _ a b c

/-- `encodeFinHypergraph3` is injective on `FinHypergraph3`. -/
theorem encodeFinHypergraph3_injective : Function.Injective encodeFinHypergraph3 := by
  rintro ⟨n₁, G₁⟩ ⟨n₂, G₂⟩ heq
  have hn : n₁ = n₂ := by
    simpa [nthUnaryToken_encodeFinHypergraph3] using congrArg (nthUnaryToken · 0) heq
  subst hn; refine Sigma.ext rfl (heq_of_eq (TauCeti.UniformHypergraph.ext (Finset.ext fun e ↦ ?_)))
  have hmem (A B : TauCeti.UniformHypergraph 3 (Fin n₁))
      (hab : encodeFinHypergraph3 ⟨n₁, A⟩ = encodeFinHypergraph3 ⟨n₁, B⟩)
      (he : e ∈ A.edges) : e ∈ B.edges := by
    obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp (A.edge_card e he)
    have hget := congrArg (fun L : List Bool ↦
      L[n₁ + 1 + (a.1 * n₁ + b.1) * n₁ + c.1]?.getD false) hab
    rw [getD_encodeFinHypergraph3 ⟨n₁, A⟩ a b c, getD_encodeFinHypergraph3 ⟨n₁, B⟩ a b c] at hget
    exact of_decide_eq_true (hget.symm.trans (decide_eq_true he))
  exact ⟨hmem G₁ G₂ heq, hmem G₂ G₁ heq.symm⟩

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma encodeFinHypergraph3_id :
    ComputableInPolyTime encodeFinHypergraph3 (id : List Bool → List Bool) encodeFinHypergraph3 :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Number of vertices `H.1` of `H : FinHypergraph3`. -/
def hypergraphNumVerts (H : FinHypergraph3) : ℕ := H.1

lemma hypergraphNumVerts_def (H : FinHypergraph3) : hypergraphNumVerts H = H.1 := by rfl

/-- Extracting `hypergraphNumVerts` in unary is computable in polynomial time. -/
theorem computableInPolyTime_hypergraphNumVerts :
    ComputableInPolyTime encodeFinHypergraph3 unaryUnit hypergraphNumVerts :=
  ((encodeFinHypergraph3_id.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun H ↦ nthUnaryToken_encodeFinHypergraph3 H

/-- Triple-membership indicator on `FinHypergraph3 × ℕ × ℕ × ℕ`. -/
def hasTriple (p : FinHypergraph3 × ℕ × ℕ × ℕ) : Bool :=
  if h : p.2.1 < p.1.1 ∧ p.2.2.1 < p.1.1 ∧ p.2.2.2 < p.1.1 then
    decide (({⟨p.2.1, h.1⟩, ⟨p.2.2.1, h.2.1⟩, ⟨p.2.2.2, h.2.2⟩} : Finset (Fin p.1.1)) ∈
      p.1.2.edges)
  else false

lemma hasTriple_def (p : FinHypergraph3 × ℕ × ℕ × ℕ) :
    hasTriple p = if h : p.2.1 < p.1.1 ∧ p.2.2.1 < p.1.1 ∧ p.2.2.2 < p.1.1 then
      decide (({⟨p.2.1, h.1⟩, ⟨p.2.2.1, h.2.1⟩, ⟨p.2.2.2, h.2.2⟩} : Finset (Fin p.1.1)) ∈
        p.1.2.edges)
    else false := by rfl

/-- Deciding `hasTriple` from `encodeFinHypergraph3` is computable in polynomial time. -/
theorem computableInPolyTime_hasTriple :
    ComputableInPolyTime
      (encodeProdList encodeFinHypergraph3
        (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
      encodeBool hasTriple := by
  let enc := encodeProdList encodeFinHypergraph3
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
  have hn : ComputableInPolyTime enc unaryUnit (fun p : FinHypergraph3 × ℕ × ℕ × ℕ ↦ p.1.1) :=
    pfst.comp computableInPolyTime_hypergraphNumVerts
  have ha : ComputableInPolyTime enc unaryUnit (fun p : FinHypergraph3 × ℕ × ℕ × ℕ ↦ p.2.1) :=
    psnd.comp pfst
  have hb : ComputableInPolyTime enc unaryUnit (fun p : FinHypergraph3 × ℕ × ℕ × ℕ ↦ p.2.2.1) :=
    psnd.comp (psnd.comp pfst)
  have hc : ComputableInPolyTime enc unaryUnit (fun p : FinHypergraph3 × ℕ × ℕ × ℕ ↦ p.2.2.2) :=
    psnd.comp (psnd.comp psnd)
  have hbnd := (plt ha hn).and ((plt hb hn).and (plt hc hn))
  have hidx := padd (padd (padd hn (pconst 1)) (pmul (padd (pmul ha hn) hb) hn)) hc
  have hbit := pgetD (pfst.comp encodeFinHypergraph3_id) hidx
  refine (hbnd.and hbit).of_eq fun ⟨H, a, b, c⟩ ↦ ?_
  rw [hasTriple_def]
  by_cases h : a < H.1 ∧ b < H.1 ∧ c < H.1
  · simp only [h, Bool.true_and, decide_true]
    simpa [List.getD_eq_getElem?_getD] using
      getD_encodeFinHypergraph3 H ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2⟩
  · have hf : (decide (a < H.1) && (decide (b < H.1) && decide (c < H.1))) = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact h ht
    rw [dite_eq_right h]; simp [hf]

/-- Vertex degree of `u : ℕ` in `H : FinHypergraph3` (`H.2.degree ⟨u, hu⟩` if `u < H.1`, else
`0`). -/
def hypergraphDeg (p : FinHypergraph3 × ℕ) : ℕ :=
  if hu : p.2 < p.1.1 then p.1.2.degree ⟨p.2, hu⟩ else 0

lemma hypergraphDeg_def (p : FinHypergraph3 × ℕ) :
    hypergraphDeg p = if hu : p.2 < p.1.1 then p.1.2.degree ⟨p.2, hu⟩ else 0 := by rfl

private lemma length_filter_range_eq_card (m : ℕ) (P : ℕ → Bool) :
    ((List.range m).filter P).length = #((Finset.range m).filter fun i ↦ P i = true) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    cases h : P m <;> simp [h]

private lemma hypergraphDeg_eq_count (H : FinHypergraph3) (u : ℕ) :
    hypergraphDeg (H, u) = ((List.range (H.1 * H.1)).filter fun idx ↦
      decide (idx / H.1 < idx % H.1) && decide (idx / H.1 ≠ u) && decide (idx % H.1 ≠ u) &&
        hasTriple (H, u, idx / H.1, idx % H.1)).length := by
  rw [hypergraphDeg_def, length_filter_range_eq_card]
  by_cases hu : u < H.1
  · simp only [hu, ↓reduceDIte]
    have hpos : 0 < H.1 := Nat.zero_lt_of_lt hu
    let uF : Fin H.1 := ⟨u, hu⟩
    let f (idx : ℕ) : Finset (Fin H.1) :=
      {uF, ⟨(idx / H.1) % H.1, Nat.mod_lt _ hpos⟩, ⟨idx % H.1, Nat.mod_lt _ hpos⟩}
    rw [TauCeti.UniformHypergraph.degree_def]
    refine (Finset.card_bij (fun idx _ ↦ f idx) ?_ ?_ ?_).symm
    · intro idx hidx
      rw [Finset.mem_filter, Finset.mem_range] at hidx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hidx
      have hdiv : idx / H.1 < H.1 := (Nat.div_lt_iff_lt_mul hpos).mpr hidx.1
      have hmod : idx % H.1 < H.1 := Nat.mod_lt _ hpos
      have ht := hidx.2.2
      rw [hasTriple_def, dite_eq_left ⟨hu, hdiv, hmod⟩, decide_eq_true_eq] at ht
      refine TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨?_, Finset.mem_insert_self _ _⟩
      simpa only [f, Nat.mod_eq_of_lt hdiv] using ht
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi₁ hi₂
      have hd₁ : i₁ / H.1 < H.1 := (Nat.div_lt_iff_lt_mul hpos).mpr hi₁.1
      have hd₂ : i₂ / H.1 < H.1 := (Nat.div_lt_iff_lt_mul hpos).mpr hi₂.1
      have hm₁ : i₁ % H.1 < H.1 := Nat.mod_lt _ hpos
      have hm₂ : i₂ % H.1 < H.1 := Nat.mod_lt _ hpos
      let b₁ : Fin H.1 := ⟨i₁ / H.1, hd₁⟩; let c₁ : Fin H.1 := ⟨i₁ % H.1, hm₁⟩
      let b₂ : Fin H.1 := ⟨i₂ / H.1, hd₂⟩; let c₂ : Fin H.1 := ⟨i₂ % H.1, hm₂⟩
      have hne : b₁ ≠ uF ∧ c₁ ≠ uF ∧ b₂ ≠ uF ∧ c₂ ≠ uF :=
        ⟨fun h ↦ hi₁.2.1.1.2 (congrArg Fin.val h), fun h ↦ hi₁.2.1.2 (congrArg Fin.val h),
         fun h ↦ hi₂.2.1.1.2 (congrArg Fin.val h), fun h ↦ hi₂.2.1.2 (congrArg Fin.val h)⟩
      have he' : ({b₁, c₁} : Finset (Fin H.1)) = {b₂, c₂} := by
        refine Finset.ext fun x ↦ ?_
        have hx := congrArg (x ∈ ·) heq
        simp only [f, Nat.mod_eq_of_lt hd₁, Nat.mod_eq_of_lt hd₂,
          Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        constructor <;> intro h
        · have hne_x : x ≠ uF := by rcases h with rfl | rfl <;> [exact hne.1; exact hne.2.1]
          have := hx.mp (Or.inr h); tauto
        · have hne_x : x ≠ uF := by rcases h with rfl | rfl <;> [exact hne.2.2.1; exact hne.2.2.2]
          have := hx.mpr (Or.inr h); tauto
      have hb1 : b₁ = b₂ ∨ b₁ = c₂ := by simpa using (Finset.ext_iff.mp he' b₁).mp (by simp)
      have hb2 : b₂ = b₁ ∨ b₂ = c₁ := by simpa using (Finset.ext_iff.mp he' b₂).mpr (by simp)
      have hc1 : c₁ = b₂ ∨ c₁ = c₂ := by simpa using (Finset.ext_iff.mp he' c₁).mp (by simp)
      have hdiv_eq : i₁ / H.1 = i₂ / H.1 := by
        rcases hb1 with h | h <;> rcases hb2 with h' | h'
        · exact congrArg Fin.val h
        · exact congrArg Fin.val h
        · exact (congrArg Fin.val h').symm
        · have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val h'
          dsimp [b₁, c₁, b₂, c₂] at h1 h2; omega
      have hmod_eq : i₁ % H.1 = i₂ % H.1 := by
        rcases hc1 with h | h
        · have h1 := congrArg Fin.val h; dsimp [b₂, c₁] at h1; omega
        · exact congrArg Fin.val h
      have h1 := Nat.div_add_mod i₁ H.1; have h2 := Nat.div_add_mod i₂ H.1
      rw [hdiv_eq, hmod_eq] at h1; omega
    · intro e he
      obtain ⟨heE, hu_mem⟩ := TauCeti.UniformHypergraph.mem_incEdges_iff.mp he
      have hcard2 : (e.erase uF).card = 2 := by
        rw [Finset.card_erase_of_mem hu_mem, H.2.edge_card e heE]
      obtain ⟨x, y, hxy, he_er⟩ := Finset.card_eq_two.mp hcard2
      have hne_u : x ≠ uF ∧ y ≠ uF := by
        have hx : x ∈ e.erase uF := by rw [he_er]; simp
        have hy : y ∈ e.erase uF := by rw [he_er]; simp
        exact ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1⟩
      let b : Fin H.1 := if x.1 < y.1 then x else y
      let c : Fin H.1 := if x.1 < y.1 then y else x
      have hbc_lt : b.1 < c.1 := by
        dsimp [b, c]; split_ifs with hlt
        · exact hlt
        · exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hxy.symm)
      have hb_ne : b ≠ uF := by dsimp [b]; split_ifs <;> [exact hne_u.1; exact hne_u.2]
      have hc_ne : c ≠ uF := by dsimp [c]; split_ifs <;> [exact hne_u.2; exact hne_u.1]
      have he_eq : {uF, b, c} = e := by
        have hbc_set : ({b, c} : Finset (Fin H.1)) = {x, y} := by
          dsimp [b, c]; split_ifs with hlt
          · rfl
          · exact Finset.pair_comm y x
        rw [← Finset.insert_erase hu_mem, he_er, ← hbc_set]
      let idx := b.1 * H.1 + c.1
      have hidx_lt : idx < H.1 * H.1 := by
        calc b.1 * H.1 + c.1 < b.1 * H.1 + H.1 := Nat.add_lt_add_left c.2 _
          _ = (b.1 + 1) * H.1 := by rw [Nat.add_one_mul]
          _ ≤ H.1 * H.1 := Nat.mul_le_mul_right H.1 b.2
      have hdm := div_mod_lin (i := b.1) c.2
      have hdiv : idx / H.1 = b.1 := hdm.1
      have hmod : idx % H.1 = c.1 := hdm.2
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx_lt, ?_⟩, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, hdiv, hmod, hasTriple_def]
        refine ⟨⟨⟨hbc_lt, Fin.val_ne_of_ne hb_ne⟩, Fin.val_ne_of_ne hc_ne⟩, ?_⟩
        rw [dite_eq_left ⟨hu, b.2, c.2⟩, decide_eq_true_eq]
        simpa only [Fin.eta] using (he_eq ▸ heE)
      · simp only [f, hdiv, hmod, Nat.mod_eq_of_lt b.2, Fin.eta]
        exact he_eq
  · simp only [hu, ↓reduceDIte]
    symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx _ hflt
    simp only [Bool.and_eq_true, hasTriple_def] at hflt
    rw [dite_eq_right (fun h ↦ hu h.1)] at hflt
    simp at hflt

/-- Computing `hypergraphDeg` in unary is computable in polynomial time. -/
theorem computableInPolyTime_hypergraphDeg :
    ComputableInPolyTime (encodeProdList encodeFinHypergraph3 unaryUnit)
      unaryUnit hypergraphDeg := by
  let enc0 := encodeProdList encodeFinHypergraph3 unaryUnit
  let enc := encodeProdList enc0 unaryUnit
  have hH : ComputableInPolyTime enc encodeFinHypergraph3
      (fun q : (FinHypergraph3 × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hn : ComputableInPolyTime enc unaryUnit
      (fun q : (FinHypergraph3 × ℕ) × ℕ ↦ q.1.1.1) :=
    hH.comp computableInPolyTime_hypergraphNumVerts
  have hu : ComputableInPolyTime enc unaryUnit
      (fun q : (FinHypergraph3 × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hb := pdiv psnd hn
  have hc := pmod psnd hn
  have ht := (hH.prodMk (hu.prodMk (hb.prodMk hc))).comp computableInPolyTime_hasTriple
  have hP := (((plt hb hc).and (peq hb hu).not).and (peq hc hu).not).and ht
  have hbound : ComputableInPolyTime enc0 unaryUnit (fun p : FinHypergraph3 × ℕ ↦ p.1.1 * p.1.1) :=
    pmul (pfst.comp computableInPolyTime_hypergraphNumVerts)
      (pfst.comp computableInPolyTime_hypergraphNumVerts)
  exact (hbound.count_lt hP).of_eq fun ⟨H, u⟩ ↦ (hypergraphDeg_eq_count H u).symm

/-- Decidable `k`-regularity indicator for `H : FinHypergraph3`. -/
def isKRegular3 (k : ℕ) (H : FinHypergraph3) : Bool :=
  (List.range H.1).all fun u ↦ decide (hypergraphDeg (H, u) = k)

lemma isKRegular3_def (k : ℕ) (H : FinHypergraph3) :
    isKRegular3 k H = (List.range H.1).all fun u ↦ decide (hypergraphDeg (H, u) = k) := by rfl

lemma isKRegular3_eq_true_iff (k : ℕ) (H : FinHypergraph3) :
    isKRegular3 k H = true ↔ ∀ v : Fin H.1, H.2.degree v = k := by
  rw [isKRegular3_def, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq, hypergraphDeg_def]
  exact ⟨fun h v ↦ by simpa [v.2] using h v.1 v.2, fun h u hu ↦ by simp [hu, h ⟨u, hu⟩]⟩

/-- Deciding `isKRegular3 k` is computable in polynomial time for any fixed `k : ℕ`. -/
theorem computableInPolyTime_isKRegular3 (k : ℕ) :
    ComputableInPolyTime encodeFinHypergraph3 encodeBool (isKRegular3 k) :=
  computableInPolyTime_hypergraphNumVerts.forall_lt
    (peq computableInPolyTime_hypergraphDeg (pconst k))

/-! ### Section 2: Decision Languages and $\mathrm{NP}$ Membership -/

/-- `h-1-in-3-col` (`main.tex:748-752`): finite `3`-uniform hypergraphs admitting a
`1`-in-`3`-colouring. -/
def hypergraphOneInThreeLanguage : Set FinHypergraph3 :=
  {H : FinHypergraph3 | HasOneInThreeColoring H.2}

lemma hypergraphOneInThreeLanguage_def :
    hypergraphOneInThreeLanguage = {H : FinHypergraph3 | HasOneInThreeColoring H.2} := by rfl

@[simp, grind =]
lemma mem_hypergraphOneInThreeLanguage_iff {H : FinHypergraph3} :
    H ∈ hypergraphOneInThreeLanguage ↔ HasOneInThreeColoring H.2 := Iff.rfl

/-- `k`-regular `3`-uniform hypergraph `1`-in-`3`-colouring language (`main.tex:755-756`). -/
def kRegularHypergraphOneInThreeLanguage (k : ℕ) : Set FinHypergraph3 :=
  {H : FinHypergraph3 | (∀ v : Fin H.1, H.2.degree v = k) ∧ HasOneInThreeColoring H.2}

lemma kRegularHypergraphOneInThreeLanguage_def (k : ℕ) :
    kRegularHypergraphOneInThreeLanguage k =
      {H : FinHypergraph3 | (∀ v : Fin H.1, H.2.degree v = k) ∧ HasOneInThreeColoring H.2} := by
  rfl

@[simp, grind =]
lemma mem_kRegularHypergraphOneInThreeLanguage_iff {k : ℕ} {H : FinHypergraph3} :
    H ∈ kRegularHypergraphOneInThreeLanguage k ↔
      (∀ v : Fin H.1, H.2.degree v = k) ∧ HasOneInThreeColoring H.2 := Iff.rfl

/-- `k`-regularity of finite `3`-uniform hypergraphs belongs to `InP encodeFinHypergraph3`. -/
theorem inP_isKRegular3 (k : ℕ) :
    InP encodeFinHypergraph3 {H : FinHypergraph3 | ∀ v : Fin H.1, H.2.degree v = k} := by
  have hP := InP.of_bool_computableInPolyTime (isKRegular3 k) (computableInPolyTime_isKRegular3 k)
  convert hP using 1; ext H; simp [isKRegular3_eq_true_iff]

private lemma poly_exactlyOneTrue {α αΓ : Type} {ea : α → List αΓ} {f₁ f₂ f₃ : α → Bool}
    (h₁ : ComputableInPolyTime ea encodeBool f₁)
    (h₂ : ComputableInPolyTime ea encodeBool f₂)
    (h₃ : ComputableInPolyTime ea encodeBool f₃) :
    ComputableInPolyTime ea encodeBool (fun x ↦ exactlyOneTrue (f₁ x) (f₂ x) (f₃ x)) :=
  ((((h₁.and h₂.not).and h₃.not).or ((h₁.not.and h₂).and h₃.not)).or
    ((h₁.not.and h₂.not).and h₃)).of_eq fun x ↦ (exactlyOneTrue_def (f₁ x) (f₂ x) (f₃ x)).symm

private lemma triple_ne_of_card_three {α : Type*} [DecidableEq α] {a b c : α}
    (hc : ({a, b, c} : Finset α).card = 3) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have hsub : ({a, b, c} : Finset α) ⊆ {b, c} := by intro x; simp [h]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  · have hsub : ({a, b, c} : Finset α) ⊆ {b, c} := by intro x; simp [h]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  · have hsub : ({a, b, c} : Finset α) ⊆ {a, b} := by intro x; simp [h]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega

/-- `hypergraphOneInThreeLanguage` (`h-1-in-3-col`) belongs to `InNP encodeFinHypergraph3`. -/
theorem hypergraphOneInThreeLanguage_inNP :
    InNP encodeFinHypergraph3 hypergraphOneInThreeLanguage := by
  let enc := encodeProdList encodeFinHypergraph3 (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  have hH : ComputableInPolyTime encI encodeFinHypergraph3
      (fun q : (FinHypergraph3 × List Bool) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hw : ComputableInPolyTime encI (id : List Bool → List Bool)
      (fun q : (FinHypergraph3 × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hn : ComputableInPolyTime encI unaryUnit
      (fun q : (FinHypergraph3 × List Bool) × ℕ ↦ q.1.1.1) :=
    hH.comp computableInPolyTime_hypergraphNumVerts
  have ha := pdiv psnd (pmul hn hn)
  have hb := pmod (pdiv psnd hn) hn
  have hc := pmod psnd hn
  have ht := (hH.prodMk (ha.prodMk (hb.prodMk hc))).comp computableInPolyTime_hasTriple
  have he1 := poly_exactlyOneTrue (pgetD hw ha) (pgetD hw hb) (pgetD hw hc)
  have hP := ht.not.or he1
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : FinHypergraph3 × List Bool ↦
      p.1.1 * p.1.1 * p.1.1) :=
    pmul (pmul (pfst.comp computableInPolyTime_hypergraphNumVerts)
      (pfst.comp computableInPolyTime_hypergraphNumVerts))
      (pfst.comp computableInPolyTime_hypergraphNumVerts)
  have hlenEq := peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
    (pfst.comp computableInPolyTime_hypergraphNumVerts)
  refine inNP_iff.mpr ⟨Polynomial.X, _, hlenEq.and (hbound.forall_lt hP), fun H ↦ ?_⟩
  simp only [mem_hypergraphOneInThreeLanguage_iff, hasOneInThreeColoring_def,
    isOneInThreeColoring_def, Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    hypergraphNumVerts_def, Function.comp_apply]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨(List.finRange H.1).map φ,
      by simpa using numVerts_le_length_encodeFinHypergraph3 H, by simp, fun idx hidx ↦ ?_⟩
    have hget (v : Fin H.1) : ((List.finRange H.1).map φ).getD v.1 false = φ v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]; simp
    by_cases ht' : hasTriple (H, idx / (H.1 * H.1), (idx / H.1) % H.1, idx % H.1) = true
    · right
      have hpos : 0 < H.1 := by
        by_contra h0; have he0 : H.1 = 0 := by omega
        rw [he0] at hidx; simp at hidx
      have ha_lt : idx / (H.1 * H.1) < H.1 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by linarith)
      have hb_lt : (idx / H.1) % H.1 < H.1 := Nat.mod_lt _ hpos
      have hc_lt : idx % H.1 < H.1 := Nat.mod_lt _ hpos
      rw [hasTriple_def, dite_eq_left ⟨ha_lt, hb_lt, hc_lt⟩, decide_eq_true_eq] at ht'
      obtain ⟨hne12, hne13, hne23⟩ := triple_ne_of_card_three (H.2.edge_card _ ht')
      rw [hget ⟨_, ha_lt⟩, hget ⟨_, hb_lt⟩, hget ⟨_, hc_lt⟩]
      exact (card_filter_triple_eq_one_iff hne12 hne13 hne23 φ).mp (hφ _ ht')
    · left; exact Bool.eq_false_iff.mpr ht'
  · rintro ⟨w, _, _, hall⟩
    refine ⟨fun v ↦ w.getD v.1 false, fun e he ↦ ?_⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (H.2.edge_card e he)
    let idx := (a.1 * H.1 + b.1) * H.1 + c.1
    have hlt := lin3_lt a.2 b.2 c.2
    have hdm := div_mod_lin (i := a.1 * H.1 + b.1) c.2
    have hdm' := div_mod_lin (i := a.1) b.2
    have ha_eq : idx / (H.1 * H.1) = a.1 := by
      rw [← Nat.div_div_eq_div_mul]; dsimp only [idx]; rw [hdm.1, hdm'.1]
    have hb_eq : (idx / H.1) % H.1 = b.1 := by dsimp only [idx]; rw [hdm.1, hdm'.2]
    have hc_eq : idx % H.1 = c.1 := by dsimp only [idx]; exact hdm.2
    have hstep := hall idx hlt
    rw [ha_eq, hb_eq, hc_eq] at hstep
    have ht_true : hasTriple (H, a.1, b.1, c.1) = true := by
      rw [hasTriple_def, dite_eq_left ⟨a.2, b.2, c.2⟩, decide_eq_true_eq]; exact he
    rcases hstep with hf | he1
    · exact absurd ht_true (by simp [hf])
    · exact (card_filter_triple_eq_one_iff hab hac hbc _).mpr he1

/-- `kRegularHypergraphOneInThreeLanguage k` belongs to `InNP encodeFinHypergraph3` for all `k`. -/
theorem kRegularHypergraphOneInThreeLanguage_inNP (k : ℕ) :
    InNP encodeFinHypergraph3 (kRegularHypergraphOneInThreeLanguage k) := by
  have hinter := hypergraphOneInThreeLanguage_inNP.inter_inP (inP_isKRegular3 k)
  convert hinter using 1; ext H; simp [Set.mem_inter_iff, and_comm]

/-! ### Section 3: Polynomial-Time Reduction from `3`-SAT (`k ≥ 3`) -/

/-- Karp reduction mapping `Φ : ThreeSATInstance` to a `k`-regular `3`-uniform hypergraph on
`Fin` (`k ≥ 3`), equisatisfiable with `Φ ∈ threeSATLanguage`. -/
noncomputable def threeSATToKRegularHypergraph (k : ℕ) (hk : 3 ≤ k) (Φ : ThreeSATInstance) :
    FinHypergraph3 :=
  if hm : 0 < Φ.clauses.length then
    ⟨boostedVerts k (baseNumVerts Φ) (baseDegree Φ), boostedSatHypergraph hk hm⟩
  else
    ⟨3 * k, tripartiteHypergraph k (by omega)⟩

lemma threeSATToKRegularHypergraph_def (k : ℕ) (hk : 3 ≤ k) (Φ : ThreeSATInstance) :
    threeSATToKRegularHypergraph k hk Φ =
      if hm : 0 < Φ.clauses.length then
        ⟨boostedVerts k (baseNumVerts Φ) (baseDegree Φ), boostedSatHypergraph hk hm⟩
      else
        ⟨3 * k, tripartiteHypergraph k (by omega)⟩ := by rfl

/-- Every vertex of `threeSATToKRegularHypergraph k hk Φ` has exact degree `k`. -/
theorem threeSATToKRegularHypergraph_degree {k : ℕ} (hk : 3 ≤ k) (Φ : ThreeSATInstance) :
    ∀ v : Fin (threeSATToKRegularHypergraph k hk Φ).1,
      (threeSATToKRegularHypergraph k hk Φ).2.degree v = k := by
  by_cases hm : 0 < Φ.clauses.length
  · have heq : threeSATToKRegularHypergraph k hk Φ =
        ⟨boostedVerts k (baseNumVerts Φ) (baseDegree Φ), boostedSatHypergraph hk hm⟩ := by
      rw [threeSATToKRegularHypergraph_def, dite_eq_left hm]
    rw [heq]; exact boostedSatHypergraph_degree hk hm
  · have heq : threeSATToKRegularHypergraph k hk Φ =
        ⟨3 * k, tripartiteHypergraph k (by omega)⟩ := by
      rw [threeSATToKRegularHypergraph_def, dite_eq_right hm]
    rw [heq]; exact tripartiteHypergraph_degree (by omega)

/-- Correctness of the Karp reduction: `threeSATToKRegularHypergraph k hk Φ` belongs to
`kRegularHypergraphOneInThreeLanguage k` iff `Φ ∈ threeSATLanguage`. -/
theorem threeSATToKRegularHypergraph_mem_iff {k : ℕ} (hk : 3 ≤ k) (Φ : ThreeSATInstance) :
    threeSATToKRegularHypergraph k hk Φ ∈ kRegularHypergraphOneInThreeLanguage k ↔
      Φ ∈ threeSATLanguage := by
  rw [mem_kRegularHypergraphOneInThreeLanguage_iff,
    and_iff_right (threeSATToKRegularHypergraph_degree hk Φ)]
  by_cases hm : 0 < Φ.clauses.length
  · have heq : threeSATToKRegularHypergraph k hk Φ =
        ⟨boostedVerts k (baseNumVerts Φ) (baseDegree Φ), boostedSatHypergraph hk hm⟩ := by
      rw [threeSATToKRegularHypergraph_def, dite_eq_left hm]
    rw [heq]; exact boostedSatHypergraph_hasOneInThreeColoring_iff hk hm
  · have heq : threeSATToKRegularHypergraph k hk Φ =
        ⟨3 * k, tripartiteHypergraph k (by omega)⟩ := by
      rw [threeSATToKRegularHypergraph_def, dite_eq_right hm]
    have hnil : Φ.clauses = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [heq]
    exact iff_of_true (tripartiteHypergraph_hasOneInThreeColoring (by omega))
      ⟨fun _ ↦ false, fun _ hc ↦ by simp [hnil] at hc⟩

private lemma poly_clauseLitVar :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit)
      unaryUnit (fun q ↦ clauseLitVar q.1.1 q.1.2 q.2) :=
  (ComputableInPolyTime.ite (peq psnd (pconst 0)) (pfst.comp computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite (peq psnd (pconst 1)) (pfst.comp computableInPolyTime_clauseLit2Var)
      (pfst.comp computableInPolyTime_clauseLit3Var))).of_eq fun ⟨⟨Φ, j⟩, r⟩ ↦ by
    simp [clauseLitVar_def]

private lemma poly_clauseLitPol :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeThreeSAT unaryUnit) unaryUnit)
      encodeBool (fun q ↦ clauseLitPol q.1.1 q.1.2 q.2) :=
  (ComputableInPolyTime.ite (peq psnd (pconst 0)) (pfst.comp computableInPolyTime_clauseLit1Pol)
    (ComputableInPolyTime.ite (peq psnd (pconst 1)) (pfst.comp computableInPolyTime_clauseLit2Pol)
      (pfst.comp computableInPolyTime_clauseLit3Pol))).of_eq fun ⟨⟨Φ, j⟩, r⟩ ↦ by
    simp [clauseLitPol_def]

private lemma poly_baseVarVerts :
    ComputableInPolyTime encodeThreeSAT unaryUnit baseVarVerts :=
  (pmul (pconst 6) (pmul computableInPolyTime_numVars_threeSAT
    (pmul (pconst 3) computableInPolyTime_numClauses_threeSAT))).of_eq fun Φ ↦
    (baseVarVerts_def Φ).symm

private lemma poly_baseNumVerts :
    ComputableInPolyTime encodeThreeSAT unaryUnit baseNumVerts :=
  (padd poly_baseVarVerts (pmul (pconst 6) computableInPolyTime_numClauses_threeSAT)).of_eq
    fun Φ ↦ (baseNumVerts_def Φ).symm

private lemma poly_baseDegree :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ baseDegree p.1 p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hS : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦
      3 * p.1.clauses.length) :=
    pmul (pconst 3) (pfst.comp computableInPolyTime_numClauses_threeSAT)
  have hV : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦
      baseVarVerts p.1) := pfst.comp poly_baseVarVerts
  have hi : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦
      (p.2 / 6) / (3 * p.1.clauses.length)) := pdiv (pdiv psnd (pconst 6)) hS
  have hs : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦
      (p.2 / 6) % (3 * p.1.clauses.length)) := pmod (pdiv psnd (pconst 6)) hS
  have hl := (pfst.prodMk (pdiv hs (pconst 3))).prodMk (pmod hs (pconst 3))
  have hlvar := hl.comp poly_clauseLitVar
  have hlpol := hl.comp poly_clauseLitPol
  have h0 := padd (padd (pconst 1) (ComputableInPolyTime.ite (plt (pconst 0) hs)
      (pconst 1) (pconst 0)))
    (ComputableInPolyTime.ite ((peq hlvar hi).and (hlpol.beq_bool (pconst false)))
      (pconst 1) (pconst 0))
  have h1 := padd (padd (pconst 1) (ComputableInPolyTime.ite (plt (padd hs (pconst 1)) hS)
      (pconst 1) (pconst 0)))
    (ComputableInPolyTime.ite ((peq hlvar hi).and (hlpol.beq_bool (pconst true)))
      (pconst 1) (pconst 0))
  have hm6 : ComputableInPolyTime enc unaryUnit (fun p : ThreeSATInstance × ℕ ↦ p.2 % 6) :=
    pmod psnd (pconst 6)
  have hbr := ComputableInPolyTime.ite (peq hm6 (pconst 0)) h0
    (ComputableInPolyTime.ite (peq hm6 (pconst 1)) h1
      (ComputableInPolyTime.ite (peq hm6 (pconst 3)) (pconst 2)
        (ComputableInPolyTime.ite (peq hm6 (pconst 5))
          (ComputableInPolyTime.ite (plt (padd hs (pconst 1)) hS) (pconst 3) (pconst 2))
          (pconst 3))))
  have helse : ComputableInPolyTime enc unaryUnit _ :=
    ComputableInPolyTime.ite (plt (pmod (psub psnd hV) (pconst 6)) (pconst 3))
      (pconst 2) (pconst 1)
  refine (ComputableInPolyTime.ite (plt psnd hV) hbr helse).of_eq fun ⟨Φ, u⟩ ↦ ?_
  rw [baseDegree_def]
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]

private lemma boosterOff_le_mul (k : ℕ) (d₀ : ℕ → ℕ) (j : ℕ) :
    boosterOff k d₀ j ≤ j * k := by
  induction j with
  | zero => rw [boosterOff_def]; simp
  | succ j ih => rw [boosterOff_succ, Nat.add_one_mul]; omega

private lemma poly_boosterOff (k : ℕ) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ boosterOff k (baseDegree p.1) p.2) := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  let step : ((ThreeSATInstance × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ q.2 ++ List.replicate (k - baseDegree q.1.1.1 q.1.2) true
  have hinv : ∀ (p : ThreeSATInstance × ℕ) (j : ℕ),
      iterUnary step (fun _ ↦ []) p j = List.replicate (boosterOff k (baseDegree p.1) j) true := by
    intro ⟨Φ, u⟩ j; induction j with
    | zero => rw [boosterOff_def]; simp
    | succ j ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      rw [← List.replicate_add, boosterOff_succ]
  have hd : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit)
      (id : List Bool → List Bool)) unaryUnit
      (fun q : ((ThreeSATInstance × ℕ) × ℕ) × List Bool ↦ k - baseDegree q.1.1.1 q.1.2) :=
    psub (pconst k) ((((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp poly_baseDegree)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit)
      (id : List Bool → List Bool)) (id : List Bool → List Bool) step :=
    papp psnd ((hd.prodMk (pconst true)).comp computableInPolyTime_list_replicate)
  have hiter := psnd.iterate_unary (ea := enc) (pconst []) hstep
    (Polynomial.C k * Polynomial.X) fun ⟨Φ, u⟩ j hj ↦ by
      rw [hinv (Φ, u) j, List.length_replicate]
      have h1 := boosterOff_le_mul k (baseDegree Φ) j
      have h2 : u ≤ (enc (Φ, u)).length := by simp [enc]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact h1.trans ((Nat.mul_le_mul_right k hj).trans
        (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k h2))
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq
    fun ⟨Φ, u⟩ ↦ by
      change (iterUnary step (fun _ ↦ []) (Φ, u) u).length = _
      rw [hinv (Φ, u) u, List.length_replicate]

private lemma poly_boostedVerts (k : ℕ) :
    ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ boostedVerts k (baseNumVerts Φ) (baseDegree Φ)) :=
  (padd (pmul (pconst k) poly_baseNumVerts)
    (pmul (((computableInPolyTime_id encodeThreeSAT).prodMk poly_baseNumVerts).comp
      (poly_boosterOff k)) (pconst (3 * k - 1)))).of_eq fun Φ ↦
    (boostedVerts_def k (baseNumVerts Φ) (baseDegree Φ)).symm

private abbrev enc3Sat : ThreeSATInstance × ℕ × ℕ × ℕ → List (Bool ⊕ Unit ⊕ Unit ⊕ Unit) :=
  encodeProdList encodeThreeSAT (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
private lemma pΦ3 : ComputableInPolyTime enc3Sat encodeThreeSAT
    (fun q : ThreeSATInstance × ℕ × ℕ × ℕ ↦ q.1) := pfst
private lemma pa3 : ComputableInPolyTime enc3Sat unaryUnit
    (fun q : ThreeSATInstance × ℕ × ℕ × ℕ ↦ q.2.1) := psnd.comp pfst
private lemma pb3 : ComputableInPolyTime enc3Sat unaryUnit
    (fun q : ThreeSATInstance × ℕ × ℕ × ℕ ↦ q.2.2.1) := psnd.comp (psnd.comp pfst)
private lemma pc3 : ComputableInPolyTime enc3Sat unaryUnit
    (fun q : ThreeSATInstance × ℕ × ℕ × ℕ ↦ q.2.2.2) := psnd.comp (psnd.comp psnd)

private lemma poly_baseOrdEdge :
    ComputableInPolyTime enc3Sat encodeBool (fun q ↦ baseOrdEdge q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have pS := pmul (pconst 3) (pΦ3.comp computableInPolyTime_numClauses_threeSAT)
  have pV := pΦ3.comp poly_baseVarVerts
  have pN := pΦ3.comp poly_baseNumVerts
  have pa6 := pdiv pa3 (pconst 6); have pb6 := pdiv pb3 (pconst 6); have pc6 := pdiv pc3 (pconst 6)
  have pam := pmod pa3 (pconst 6); have pbm := pmod pb3 (pconst 6); have pcm := pmod pc3 (pconst 6)
  have hrole :=
    ((peq pam (pconst 2)).and ((peq pbm (pconst 3)).and (peq pcm (pconst 4)))).or
    (((peq pam (pconst 2)).and ((peq pbm (pconst 3)).and (peq pcm (pconst 5)))).or
    (((peq pam (pconst 2)).and ((peq pbm (pconst 4)).and (peq pcm (pconst 5)))).or
     ((peq pam (pconst 0)).and ((peq pbm (pconst 1)).and (peq pcm (pconst 4))))))
  have hc1 := (plt pa3 pb3).and ((plt pb3 pc3).and ((plt pc3 pV).and
    ((peq pa6 pb6).and ((peq pb6 pc6).and hrole))))
  have hc2 := (plt pa3 pb3).and ((plt pb3 pc3).and ((plt pc3 pV).and ((peq pa6 pb6).and
    ((peq pam (pconst 1)).and ((peq pbm (pconst 5)).and ((peq pcm (pconst 0)).and
      ((peq pc6 (padd pa6 (pconst 1))).and (plt (padd (pmod pa6 pS) (pconst 1)) pS))))))))
  have paV6 := pdiv (psub pa3 pV) (pconst 6)
  have pbV6 := pdiv (psub pb3 pV) (pconst 6)
  have pcV6 := pdiv (psub pc3 pV) (pconst 6)
  have paVm := pmod (psub pa3 pV) (pconst 6)
  have pbVm := pmod (psub pb3 pV) (pconst 6)
  have pcVm := pmod (psub pc3 pV) (pconst 6)
  have hc3 := (ple pV pa3).and ((plt pa3 pb3).and ((plt pb3 pc3).and ((plt pc3 pN).and
    ((peq paV6 pbV6).and ((peq pbV6 pcV6).and ((peq paVm (pconst 0)).and
      ((peq pbVm (pconst 1)).and (peq pcVm (pconst 2)))))))))
  have hlitIdx := (pΦ3.prodMk pbV6).prodMk pbVm
  have hlitV := hlitIdx.comp poly_clauseLitVar
  have hlitP := hlitIdx.comp poly_clauseLitPol
  have hlitOff : ComputableInPolyTime enc3Sat unaryUnit _ :=
    ComputableInPolyTime.ite hlitP (pconst 1) (pconst 0)
  have hrhs := padd (pmul (pconst 6) (padd (pmul hlitV pS) (padd (pmul (pconst 3) pbV6) pbVm)))
    hlitOff
  have hc4 := (plt pa3 pV).and ((ple pV pb3).and ((plt pb3 pc3).and ((plt pc3 pN).and
    ((peq pbV6 pcV6).and ((plt pbVm (pconst 3)).and
      ((peq pcVm (padd pbVm (pconst 3))).and (peq pa3 hrhs)))))))
  refine (((hc1.or hc2).or hc3).or hc4).of_eq fun ⟨Φ, a, b, c⟩ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  rw [baseOrdEdge_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.cond_eq_ite,
    Function.comp_apply, or_assoc]

private lemma poly_boostedOrdEdge (k : ℕ) :
    ComputableInPolyTime enc3Sat encodeBool
      (fun q ↦ boostedOrdEdge k q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have pN₀ := pΦ3.comp poly_baseNumVerts
  have pbase := pmul (pconst k) pN₀
  have pW : ComputableInPolyTime enc3Sat unaryUnit (fun _ ↦ 3 * k - 1) := pconst (3 * k - 1)
  have pN := pΦ3.comp (poly_boostedVerts k)
  have pBaseOrd := (pΦ3.prodMk ((pmod pa3 pN₀).prodMk ((pmod pb3 pN₀).prodMk (pmod pc3 pN₀)))).comp
    poly_baseOrdEdge
  have hc1 := ((plt pa3 pb3).and ((plt pb3 pc3).and ((plt pc3 pbase).and
    ((peq (pdiv pa3 pN₀) (pdiv pb3 pN₀)).and (peq (pdiv pb3 pN₀) (pdiv pc3 pN₀)))))).and pBaseOrd
  have paW := pdiv (psub pa3 pbase) pW
  have pbW := pdiv (psub pb3 pbase) pW
  have pcW := pdiv (psub pc3 pbase) pW
  have paWm := pmod (psub pa3 pbase) pW
  have pbWm := pmod (psub pb3 pbase) pW
  have pcWm := pmod (psub pc3 pbase) pW
  have pOff0 := (pΦ3.prodMk (pmod pa3 pN₀)).comp (poly_boosterOff k)
  have pOff1 := (pΦ3.prodMk (padd (pmod pa3 pN₀) (pconst 1))).comp (poly_boosterOff k)
  have hc2 := (plt pa3 pbase).and ((ple pbase pb3).and ((plt pb3 pc3).and ((plt pc3 pN).and
    ((peq pbW pcW).and ((ple pOff0 pbW).and ((plt pbW pOff1).and
      ((peq pbWm (padd (pconst (k - 1)) (pdiv pa3 pN₀))).and
        (peq pcWm (padd (pconst (2 * k - 1)) (pdiv pa3 pN₀))))))))))
  have hrhs := padd (pconst (2 * k - 1))
    (pmod (padd (padd (psub pbWm (pconst (k - 1))) paWm) (pconst 1)) (pconst k))
  have hc3 := (ple pbase pa3).and ((plt pa3 pb3).and ((plt pb3 pc3).and ((plt pc3 pN).and
    ((peq paW pbW).and ((peq pbW pcW).and ((plt paWm (pconst (k - 1))).and
      ((ple (pconst (k - 1)) pbWm).and ((plt pbWm (pconst (2 * k - 1))).and
        (peq pcWm hrhs)))))))))
  refine ((hc1.or hc2).or hc3).of_eq fun ⟨Φ, a, b, c⟩ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  rw [boostedOrdEdge_def]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply,
    and_assoc, or_assoc]

private lemma poly_symOrdPred_boosted (k : ℕ) :
    ComputableInPolyTime enc3Sat encodeBool
      (fun q ↦ symOrdPred (boostedOrdEdge k q.1) q.2.1 q.2.2.1 q.2.2.2) := by
  let p (f₁ f₂ f₃ : ThreeSATInstance × ℕ × ℕ × ℕ → ℕ)
      (h₁ : ComputableInPolyTime enc3Sat unaryUnit f₁)
      (h₂ : ComputableInPolyTime enc3Sat unaryUnit f₂)
      (h₃ : ComputableInPolyTime enc3Sat unaryUnit f₃) :=
    (pΦ3.prodMk (h₁.prodMk (h₂.prodMk h₃))).comp (poly_boostedOrdEdge k)
  exact ((((((p _ _ _ pa3 pb3 pc3).or (p _ _ _ pa3 pc3 pb3)).or (p _ _ _ pb3 pa3 pc3)).or
    (p _ _ _ pb3 pc3 pa3)).or (p _ _ _ pc3 pa3 pb3)).or (p _ _ _ pc3 pb3 pa3)).of_eq
    fun ⟨Φ, a, b, c⟩ ↦ (symOrdPred_def (boostedOrdEdge k Φ) a b c).symm

/-- The Karp reduction `threeSATToKRegularHypergraph k hk` is computable in polynomial time
from `encodeThreeSAT` to `encodeFinHypergraph3`. -/
theorem computableInPolyTime_threeSATToKRegularHypergraph (k : ℕ) (hk : 3 ≤ k) :
    ComputableInPolyTime encodeThreeSAT encodeFinHypergraph3
      (threeSATToKRegularHypergraph k hk) := by
  have hN := poly_boostedVerts k
  have hN3 := pmul (pmul hN hN) hN
  have hN' : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun q : ThreeSATInstance × ℕ ↦ boostedVerts k (baseNumVerts q.1) (baseDegree q.1)) :=
    pfst.comp hN
  have ha := pdiv psnd (pmul hN' hN')
  have hb := pmod (pdiv psnd hN') hN'
  have hc := pmod psnd hN'
  have hEntry := (pfst.prodMk (ha.prodMk (hb.prodMk hc))).comp (poly_symOrdPred_boosted k)
  have hBoosted := papp (hN.comp computableInPolyTime_encodeUnaryNat) (hN3.build_bool_list hEntry)
  have hCond := plt (pconst 0) computableInPolyTime_numClauses_threeSAT
  let emptyGraph : FinHypergraph3 := ⟨3 * k, tripartiteHypergraph k (by omega)⟩
  refine (ComputableInPolyTime.ite hCond hBoosted
    (pconst (eb := (id : List Bool → List Bool)) (encodeFinHypergraph3 emptyGraph))).of_encode_eq
    fun Φ ↦ ?_
  rw [threeSATToKRegularHypergraph_def]
  by_cases hm : 0 < Φ.clauses.length
  · simp only [hm, ↓reduceDIte, decide_true, ↓reduceIte]
    rw [encodeFinHypergraph3_def]
    congr 1
    have htri : (fun a b c : Fin (boostedVerts k (baseNumVerts Φ) (baseDegree Φ)) ↦
        decide (({a, b, c} : Finset _) ∈ (boostedSatHypergraph hk hm).edges)) =
        fun a b c ↦ symOrdPred (boostedOrdEdge k Φ) a.1 b.1 c.1 := by
      funext a b c; apply Bool.eq_iff_iff.mpr
      simpa using boostedSatHypergraph_triple_mem_iff hk hm a b c
    change tripleBitTable _ _ = _
    rw [htri, tripleBitTable_eq_map_range]; rfl
  · simp only [hm, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ### Section 4: Unconditional $\mathrm{NP}$-Completeness and Witness Separations -/

/-- `threeSATLanguage` polynomial-time many-one reduces to
`kRegularHypergraphOneInThreeLanguage k` for every `k ≥ 3`. -/
theorem polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeManyOneReducible encodeThreeSAT encodeFinHypergraph3
      threeSATLanguage (kRegularHypergraphOneInThreeLanguage k) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToKRegularHypergraph k hk, computableInPolyTime_threeSATToKRegularHypergraph k hk,
      fun Φ ↦ (threeSATToKRegularHypergraph_mem_iff hk Φ).symm⟩

/-- For every `k ≥ 3`, `kRegularHypergraphOneInThreeLanguage k` is unconditionally
$\mathrm{NP}$-hard under `encodeFinHypergraph3`. -/
theorem isNPHard_kRegularHypergraphOneInThreeLanguage {k : ℕ} (hk : 3 ≤ k) :
    IsNPHard encodeFinHypergraph3 (kRegularHypergraphOneInThreeLanguage k) :=
  IsNPHard.of_threeSAT_reducible (polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree hk)

/-- For every `k ≥ 3`, `kRegularHypergraphOneInThreeLanguage k` is unconditionally
$\mathrm{NP}$-complete under `encodeFinHypergraph3`. -/
theorem isNPComplete_kRegularHypergraphOneInThreeLanguage {k : ℕ} (hk : 3 ≤ k) :
    IsNPComplete encodeFinHypergraph3 (kRegularHypergraphOneInThreeLanguage k) :=
  IsNPComplete.of_threeSAT_reducible (kRegularHypergraphOneInThreeLanguage_inNP k)
    (polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree hk)

/-- `kRegularHypergraphOneInThreeLanguage k` reduces in polynomial time to
`hypergraphOneInThreeLanguage` by filtering out non-`k`-regular inputs to $K_4^{(3)}$. -/
theorem polyTimeManyOneReducible_kRegular_hypergraphOneInThree (k : ℕ) :
    PolyTimeManyOneReducible encodeFinHypergraph3 encodeFinHypergraph3
      (kRegularHypergraphOneInThreeLanguage k) hypergraphOneInThreeLanguage := by
  let noInst : FinHypergraph3 := ⟨4, TauCeti.UniformHypergraph.complete 3 (Fin 4)⟩
  let f : FinHypergraph3 → FinHypergraph3 := fun H ↦ if isKRegular3 k H then H else noInst
  refine polyTimeManyOneReducible_iff.mpr ⟨f, ComputableInPolyTime.ite
      (computableInPolyTime_isKRegular3 k) (computableInPolyTime_id _) (pconst noInst), fun H ↦ ?_⟩
  by_cases hreg : isKRegular3 k H = true
  · simp [f, hreg, (isKRegular3_eq_true_iff k H).mp hreg]
  · have hndeg : ¬ ∀ v : Fin H.1, H.2.degree v = k := fun h ↦
      hreg ((isKRegular3_eq_true_iff k H).mpr h)
    simp [f, hreg, hndeg, noInst, not_hasOneInThreeColoring_complete_fin4]

/-- `hypergraphOneInThreeLanguage` (`h-1-in-3-col`) is unconditionally $\mathrm{NP}$-hard. -/
theorem isNPHard_hypergraphOneInThreeLanguage :
    IsNPHard encodeFinHypergraph3 hypergraphOneInThreeLanguage :=
  (isNPHard_kRegularHypergraphOneInThreeLanguage (by decide : 3 ≤ 3)).of_manyOneReducible
    (polyTimeManyOneReducible_kRegular_hypergraphOneInThree 3)

/-- `hypergraphOneInThreeLanguage` (`h-1-in-3-col`) is unconditionally $\mathrm{NP}$-complete. -/
theorem isNPComplete_hypergraphOneInThreeLanguage :
    IsNPComplete encodeFinHypergraph3 hypergraphOneInThreeLanguage :=
  isNPComplete_iff.mpr ⟨hypergraphOneInThreeLanguage_inNP, isNPHard_hypergraphOneInThreeLanguage⟩

/-- Negative witness (`fig:GHc`): $K_4^{(3)}$ is not in `hypergraphOneInThreeLanguage`. -/
theorem completeFin4_not_mem_hypergraphOneInThreeLanguage :
    (⟨4, TauCeti.UniformHypergraph.complete 3 (Fin 4)⟩ : FinHypergraph3) ∉
      hypergraphOneInThreeLanguage := not_hasOneInThreeColoring_complete_fin4

/-- Positive witness: `tripartiteHypergraph 3` is in `kRegularHypergraphOneInThreeLanguage 3`. -/
theorem tripartite3_mem_kRegularHypergraphOneInThreeLanguage :
    (⟨3 * 3, tripartiteHypergraph 3 (by decide)⟩ : FinHypergraph3) ∈
      kRegularHypergraphOneInThreeLanguage 3 :=
  ⟨tripartiteHypergraph_degree (by decide), tripartiteHypergraph_hasOneInThreeColoring (by decide)⟩

/-- Non-vacuity witness separation for `kRegularHypergraphOneInThreeLanguage 3` and
`hypergraphOneInThreeLanguage`. -/
theorem hypergraphOneInThree_witness_separation :
    ∃ H₁ H₂ : FinHypergraph3,
      H₁ ∈ kRegularHypergraphOneInThreeLanguage 3 ∧ H₁ ∈ hypergraphOneInThreeLanguage ∧
      H₂ ∉ kRegularHypergraphOneInThreeLanguage 3 ∧ H₂ ∉ hypergraphOneInThreeLanguage :=
  ⟨⟨3 * 3, tripartiteHypergraph 3 (by decide)⟩, ⟨4, TauCeti.UniformHypergraph.complete 3 (Fin 4)⟩,
    tripartite3_mem_kRegularHypergraphOneInThreeLanguage,
    tripartiteHypergraph_hasOneInThreeColoring (by decide),
    fun h ↦ not_hasOneInThreeColoring_complete_fin4 h.2,
    completeFin4_not_mem_hypergraphOneInThreeLanguage⟩

end Papers.arxiv_2311_09042
