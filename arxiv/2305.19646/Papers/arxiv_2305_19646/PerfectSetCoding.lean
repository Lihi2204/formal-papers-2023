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

import TauCeti.Computability.SingleOracle.Relative

/-!
# Perfect Set Coding and Countably Directed Cofinality

Formalization of Section 4.1 ("A theorem on perfect sets") of Patrick Lutz and Benjamin Siskind,
*Part 1 of Martin's Conjecture for order-preserving and measure-preserving functions*
(`arXiv:2305.19646`, JAMS 2024):
- Lexicographic order `cantorLexLe` and eventually constant elements `IsEventuallyConstantIn`
  (`main.tex:871`).
- Theorem 4.3 (`thm:basis`, `main.tex:892–1063`): given a perfect set $A \subseteq 2^\omega$, a
  countable dense subset $B \subseteq A$, and $c \in 2^\omega$ computing every $b \in B$, every
  $x \in 2^\omega$ is computed by $c \oplus y_0 \oplus y_1 \oplus y_2 \oplus y_3$ for some
  $y_0, y_1, y_2, y_3 \in A$.
- Countably directed sets `IsCountablyDirected` (`main.tex:1069`) and Corollary 4.5
  (`cor:op_directed`, `main.tex:1073–1086`).

## Main declarations
* `Papers.arxiv_2305_19646.cantorLexLe`, `Papers.arxiv_2305_19646.IsEventuallyConstantIn`.
* `Papers.arxiv_2305_19646.MatchesCode`,
  `Papers.arxiv_2305_19646.exists_four_coding_of_perfect`.
* `Papers.arxiv_2305_19646.IsCountablyDirected`,
  `Papers.arxiv_2305_19646.isCofinal_of_isCountablyDirected_of_perfect_subset`,
  `Papers.arxiv_2305_19646.isCofinal_of_isCountablyDirected_of_perfectTree`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`, Section 4.1):
  Definition (`main.tex:871`), Theorem 4.3 (`main.tex:892–1063`),
  Definition (`main.tex:1069`), and Corollary 4.5 (`main.tex:1073–1086`).
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Descriptive Encodable PaperLib.Oracle.Single Set
open TauCeti.Oracle.Single TopologicalSpace Topology

/-! ### Lexicographic order and eventually constant elements (`main.tex:871`) -/

/-- The standard lexicographic order $x \le y$ on Cantor space `ℕ → Bool`. -/
def cantorLexLe (x y : ℕ → Bool) : Prop :=
  x = y ∨ ∃ k : ℕ, (∀ i < k, x i = y i) ∧ x k = false ∧ y k = true

/-- Definitional unfolding of `cantorLexLe`. -/
theorem cantorLexLe_def (x y : ℕ → Bool) :
    cantorLexLe x y = (x = y ∨ ∃ k : ℕ, (∀ i < k, x i = y i) ∧ x k = false ∧ y k = true) := rfl

/-- `x` is **eventually constant in `A`** (`main.tex:871`) if `x ∈ A` and from some position `n`
onward, `x` is either lexicographically minimal or maximal among elements of `A` sharing its
length-`n` prefix. -/
def IsEventuallyConstantIn (A : Set (ℕ → Bool)) (x : ℕ → Bool) : Prop :=
  x ∈ A ∧ ∃ n : ℕ,
    (∀ y ∈ A, (∀ i < n, x i = y i) → cantorLexLe x y) ∨
    (∀ y ∈ A, (∀ i < n, x i = y i) → cantorLexLe y x)

/-- Definitional unfolding of `IsEventuallyConstantIn`. -/
theorem isEventuallyConstantIn_def (A : Set (ℕ → Bool)) (x : ℕ → Bool) :
    IsEventuallyConstantIn A x =
      (x ∈ A ∧ ∃ n : ℕ,
        (∀ y ∈ A, (∀ i < n, x i = y i) → cantorLexLe x y) ∨
        (∀ y ∈ A, (∀ i < n, x i = y i) → cantorLexLe y x)) := rfl

/-! ### Dense subsets of perfect sets and bounded program matching -/

private lemma eq_of_toNat_eq {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma infinite_dense_agree_prefix {A B : Set (ℕ → Bool)} (hA : Perfect A)
    (hBsub : B ⊆ A) (hBdense : A ⊆ closure B) {b : ℕ → Bool} (hb : b ∈ B) (L : ℕ) :
    {y ∈ B | ∀ i < L, y i = b i}.Infinite := by
  intro hfin
  let U : Set (ℕ → Bool) := {y | ∀ i < L, y i = b i}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i ∈ Finset.range L, (fun y : ℕ → Bool ↦ y i) ⁻¹' {b i} by ext y; simp [U]]
    exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)
  have hW_open : IsOpen (U \ ({y ∈ B | ∀ i < L, y i = b i} \ {b})) :=
    hU_open.sdiff hfin.sdiff.isClosed
  obtain ⟨a, ⟨haW, haA⟩, hab⟩ := preperfect_iff_nhds.mp hA.acc b (hBsub hb) _
    (hW_open.mem_nhds ⟨fun _ _ ↦ rfl, fun h ↦ h.2 rfl⟩)
  obtain ⟨b', ⟨hb'W, hb'ne⟩, hb'B⟩ := mem_closure_iff.mp (hBdense haA) _
    (hW_open.sdiff isClosed_singleton) ⟨haW, hab⟩
  exact hb'W.2 ⟨⟨hb'B, hb'W.1⟩, hb'ne⟩

/-- In a dense subset `B` of a perfect set `A ⊆ 2^ω`, every `b ∈ B` admits another element
`b' ∈ B` agreeing with `b` on `< L` and differing from `b`. -/
theorem exists_mem_dense_agree_prefix_ne {A B : Set (ℕ → Bool)} (hA : Perfect A)
    (hBsub : B ⊆ A) (hBdense : A ⊆ closure B) {b : ℕ → Bool} (hb : b ∈ B) (L : ℕ) :
    ∃ b' ∈ B, (∀ i < L, b' i = b i) ∧ b' ≠ b := by
  obtain ⟨b', ⟨hb'B, hagr⟩, hne⟩ :=
    ((infinite_dense_agree_prefix hA hBsub hBdense hb L).sdiff (Set.finite_singleton b)).nonempty
  exact ⟨b', hb'B, hagr, hne⟩

private def ComputesReal (c y : ℕ → Bool) (e : ℕ) : Prop :=
  ∀ m : ℕ, Bool.toNat (y m) ∈ Code.eval (cantorOracle c) (Denumerable.ofNat Code e) m

private lemma turingLe_iff_exists_computesReal {b c : ℕ → Bool} :
    turingLe b c ↔ ∃ e : ℕ, ComputesReal c b e := by
  rw [turingLe_iff_exists_code]
  exact ⟨fun ⟨code, hc⟩ ↦ ⟨encode code, by simpa [ComputesReal] using hc⟩,
    fun ⟨e, he⟩ ↦ ⟨Denumerable.ofNat Code e, he⟩⟩

private noncomputable def minCode (c b : ℕ → Bool) (h : turingLe b c) : ℕ := by
  classical exact Nat.find (turingLe_iff_exists_computesReal.mp h)

private lemma minCode_spec {c b : ℕ → Bool} (h : turingLe b c) :
    ComputesReal c b (minCode c b h) := by
  classical exact Nat.find_spec (turingLe_iff_exists_computesReal.mp h)

private lemma minCode_min {c b : ℕ → Bool} (h : turingLe b c) {e : ℕ}
    (he : e < minCode c b h) : ¬ ComputesReal c b e := by
  classical exact Nat.find_min (turingLe_iff_exists_computesReal.mp h) he

private lemma exists_mem_dense_agree_prefix_no_small_code {A B : Set (ℕ → Bool)} {c : ℕ → Bool}
    (hA : Perfect A) (hBsub : B ⊆ A) (hBdense : A ⊆ closure B) {b : ℕ → Bool} (hb : b ∈ B)
    (L K : ℕ) : ∃ b' ∈ B, (∀ i < L, b' i = b i) ∧ ∀ e ≤ K, ¬ ComputesReal c b' e := by
  have hFfin : (⋃ e ∈ Set.Iic K, {y : ℕ → Bool | ComputesReal c y e}).Finite :=
    (Set.finite_Iic K).biUnion fun _ _ ↦ Set.Subsingleton.finite fun _ h₁ _ h₂ ↦
      funext fun m ↦ eq_of_toNat_eq (Part.mem_unique (h₁ m) (h₂ m))
  obtain ⟨b', ⟨hb'B, hagr⟩, hnotF⟩ :=
    ((infinite_dense_agree_prefix hA hBsub hBdense hb L).sdiff hFfin).nonempty
  exact ⟨b', hb'B, hagr, fun _ he hc ↦ hnotF (Set.mem_biUnion he hc)⟩

/-- Program index `e` with oracle `c` and fuel `l₁` halts on all inputs `m < l₀` and agrees with
`y m` on all such inputs (`main.tex:990–993`). -/
def MatchesCode (c y : ℕ → Bool) (e l₀ l₁ : ℕ) : Prop :=
  ∀ m < l₀, ∃ d : Code.Halt,
    Code.evaln (Code.partAnswers (cantorOracle c)) l₁ (Denumerable.ofNat Code e) m = some d ∧
      d.output = Bool.toNat (y m)

/-- Definitional unfolding of `MatchesCode`. -/
theorem matchesCode_def (c y : ℕ → Bool) (e l₀ l₁ : ℕ) :
    MatchesCode c y e l₀ l₁ =
      ∀ m < l₀, ∃ d : Code.Halt,
        Code.evaln (Code.partAnswers (cantorOracle c)) l₁ (Denumerable.ofNat Code e) m = some d ∧
          d.output = Bool.toNat (y m) := rfl

private lemma matchesCode_sound {c y : ℕ → Bool} {e l₀ l₁ m : ℕ}
    (h : MatchesCode c y e l₀ l₁) (hm : m < l₀) :
    Bool.toNat (y m) ∈ Code.eval (cantorOracle c) (Denumerable.ofNat Code e) m := by
  obtain ⟨d, hd, hout⟩ := h m hm
  exact hout ▸ Code.evaln_sound hd fun _ _ _ hv ↦ Code.partAnswers_eq_some_iff.mp hv

private lemma matchesCode_mono_fuel {c y : ℕ → Bool} {e l₀ l₁ l₁' : ℕ}
    (h : MatchesCode c y e l₀ l₁) (hle : l₁ ≤ l₁') : MatchesCode c y e l₀ l₁' := fun m hm ↦
  let ⟨d, hd, hout⟩ := h m hm; ⟨d, Code.evaln_mono hle hd, hout⟩

private lemma matchesCode_congr {c y₁ y₂ : ℕ → Bool} {e l₀ l₁ : ℕ}
    (h : ∀ m < l₀, y₁ m = y₂ m) : MatchesCode c y₁ e l₀ l₁ ↔ MatchesCode c y₂ e l₀ l₁ :=
  forall₂_congr fun m hm ↦ by rw [h m hm]

private lemma exists_bound_refute_lt {c b : ℕ → Bool} {eStar : ℕ}
    (hmin : ∀ e < eStar, ¬ ComputesReal c b e) :
    ∃ L : ℕ, ∀ e < eStar, ∀ l₀ ≥ L, ∀ l₁ : ℕ, ¬ MatchesCode c b e l₀ l₁ := by
  suffices ∃ L : ℕ, ∀ e < eStar, ∃ m < L,
      Bool.toNat (b m) ∉ Code.eval (cantorOracle c) (Denumerable.ofNat Code e) m from
    let ⟨L, hL⟩ := this
    ⟨L, fun e he _ hl₀ _ hm ↦
      let ⟨m, hmL, hnot⟩ := hL e he; hnot (matchesCode_sound hm (lt_of_lt_of_le hmL hl₀))⟩
  induction eStar with
  | zero => exact ⟨0, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨L₁, hL₁⟩ := ih fun e he ↦ hmin e (Nat.lt_succ_of_lt he)
    have hnotk := hmin k (Nat.lt_succ_self k)
    unfold ComputesReal at hnotk; push Not at hnotk
    obtain ⟨m₀, hm₀⟩ := hnotk
    refine ⟨max L₁ (m₀ + 1), fun e he ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with hlt | rfl
    · let ⟨m, hmL, hnot⟩ := hL₁ e hlt; exact ⟨m, lt_of_lt_of_le hmL (le_max_left _ _), hnot⟩
    · exact ⟨m₀, lt_of_lt_of_le (Nat.lt_succ_self m₀) (le_max_right _ _), hm₀⟩

private lemma exists_fuel_matchesCode {c b : ℕ → Bool} {e : ℕ}
    (he : ComputesReal c b e) (l₀ : ℕ) : ∃ l₁ : ℕ, MatchesCode c b e l₀ l₁ := by
  induction l₀ with
  | zero => exact ⟨0, fun _ hm ↦ (Nat.not_lt_zero _ hm).elim⟩
  | succ k ih =>
    obtain ⟨l₁, hl₁⟩ := ih
    obtain ⟨s, d, hs, hout⟩ :=
      (Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle c))
        (fun _ _ ↦ Code.partAnswers_eq_some_iff)).mp (he k)
    refine ⟨max l₁ s, fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact matchesCode_mono_fuel hl₁ (le_max_left l₁ s) m hlt
    · exact ⟨d, Code.evaln_mono (le_max_right l₁ s) hs, hout⟩

/-! ### Oracle-computable combinators and parity indexing -/

private def allLt {α : Type*} (p : α × ℕ → Bool) (q : α × ℕ) : Bool :=
  Nat.rec true (fun m ih ↦ ih && p (q.1, m)) q.2

private lemma allLt_eq_true_iff {α : Type*} (p : α × ℕ → Bool) (a : α) (n : ℕ) :
    allLt p (a, n) = true ↔ ∀ m < n, p (a, m) = true := by
  induction n with
  | zero => simp [allLt]
  | succ k ih =>
    change (allLt p (a, k) && p (a, k)) = true ↔ _
    rw [Bool.and_eq_true, ih]
    refine ⟨fun ⟨hk, hlast⟩ m hm ↦ ?_, fun h ↦
      ⟨fun m hm ↦ h m (Nat.lt_succ_of_lt hm), h k (Nat.lt_succ_self k)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl; exacts [hk m hlt, hlast]

private lemma computableIn_allLt {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {p : α × ℕ → Bool} (hp : ComputableIn G p) : ComputableIn G (allLt p) := by
  have hstep : ComputableIn₂ G (fun (q : α × ℕ) (r : ℕ × Bool) ↦ r.2 && p (q.1, r.1)) :=
    Primrec.and.computableIn.comp <| (ComputableIn.snd.comp ComputableIn.snd).pair <|
      hp.comp <| (ComputableIn.fst.comp ComputableIn.fst).pair
        (ComputableIn.fst.comp ComputableIn.snd)
  exact ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const true) hstep

private lemma recursiveIn_comp {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {G : Set (ℕ →. ℕ)} {f : β →. γ} {g : α → β} (hf : RecursiveIn G f) (hg : ComputableIn G g) :
    RecursiveIn G (fun a ↦ f (g a)) :=
  (PaperLib.Computability.RecursiveIn.bind hg.recursiveIn hf).of_eq fun _ ↦ Part.bind_some _ _

private lemma recursiveIn_rfind_bool {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {b : α × ℕ → Bool} (hb : ComputableIn G b) :
    RecursiveIn G (fun a ↦ Nat.rfind fun n ↦ Part.some (b (a, n))) := by
  have h01 : ComputableIn G (fun q : α × ℕ ↦ bif b q then (0 : ℕ) else 1) :=
    (Primrec.cond Primrec.id (Primrec.const (0 : ℕ)) (Primrec.const 1)).computableIn.comp hb
  refine (Nat.RecursiveIn.rfind h01).of_eq fun n ↦ ?_
  cases e : decode (α := α) n with
  | none => simpa [e, decode_prod_val] using Nat.rfind_zero_none (fun _ ↦ Part.none) rfl
  | some a =>
    simp only [decode_prod_val, Nat.unpair_pair, decode_nat, Option.map_some, e,
      Option.bind_some, Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some]
    congr 1; funext k; cases b (a, k) <;> rfl

private lemma recursiveIn_pair {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {G : Set (ℕ →. ℕ)} {f : α →. β} {g : α →. γ} (hf : RecursiveIn G f) (hg : RecursiveIn G g) :
    RecursiveIn G (fun a ↦ (f a).bind fun b ↦ (g a).map fun c ↦ (b, c)) := by
  refine (Nat.RecursiveIn.pair hf hg).of_eq fun n ↦ ?_
  cases e : decode (α := α) n with
  | none => simp [Seq.seq]
  | some a =>
    ext k
    simp only [Part.coe_some, Part.bind_some, Seq.seq, Part.map_eq_map,
      Part.mem_bind_iff, Part.mem_map_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨(b, c), ⟨b, hb, c, hc, rfl⟩, rfl⟩
    · rintro ⟨⟨b, c⟩, ⟨b', hb', c', hc', hbc⟩, rfl⟩
      rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
      exact ⟨Nat.pair (encode b'), ⟨encode b', ⟨b', hb', rfl⟩, rfl⟩,
        encode c', ⟨c', hc', rfl⟩, rfl⟩

private lemma recursiveIn_nat_rec {β : Type*} [Primcodable β] {G : Set (ℕ →. ℕ)}
    {b₀ : β} {step : ℕ × β →. β} (hstep : RecursiveIn G step) :
    RecursiveIn G
      (fun n : ℕ ↦ Nat.rec (motive := fun _ ↦ Part β) (Part.some b₀)
        (fun k ih ↦ ih.bind fun b ↦ step (k, b)) n) := by
  have hp := (Nat.RecursiveIn.prec (Nat.Primrec.const (encode b₀)).recursiveIn
    (hstep.comp_primrec Nat.Primrec.right)).comp_primrec
    (Primrec.nat_iff.1 (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))
  refine hp.of_eq fun n ↦ ?_
  simp only [decode_nat, Part.coe_some, Part.bind_some, Nat.unpair_pair, id_eq, Part.bind_eq_bind]
  let lhs : ℕ → Part ℕ := Nat.rec (Part.some (encode b₀)) fun y IH ↦ IH.bind fun i ↦
    ((decode (α := ℕ × β) (Nat.pair y i) : Part (ℕ × β)).bind fun a ↦ (step a).map encode)
  let rhs : ℕ → Part β := Nat.rec (Part.some b₀) fun k ih ↦ ih.bind fun b ↦ step (k, b)
  change lhs n = (rhs n).map encode
  induction n with
  | zero => simp [lhs, rhs]
  | succ k ih =>
    change (lhs k).bind _ = ((rhs k).bind _).map encode
    rw [ih]; ext m
    simp only [Part.mem_bind_iff, Part.mem_map_iff, decode_prod_val, Nat.unpair_pair, decode_nat,
      Option.bind_some]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨b, hb, rfl⟩, hmem⟩
      rw [encodek, Option.map_some, Part.coe_some] at hmem
      obtain ⟨a, ha, c, hc, rfl⟩ := hmem
      rw [Part.mem_some_iff] at ha; subst ha; exact ⟨c, ⟨b, hb, hc⟩, rfl⟩
    · rintro ⟨c, ⟨b, hb, hc⟩, rfl⟩
      refine ⟨encode b, ⟨b, hb, rfl⟩, ?_⟩
      rw [encodek, Option.map_some, Part.coe_some]; exact ⟨(k, b), Part.mem_some _, c, hc, rfl⟩

private def act0 (n : ℕ) : Fin 4 := if n.bodd then 2 else 0
private def act1 (n : ℕ) : Fin 4 := if n.bodd then 3 else 1
private def tgt0 (n : ℕ) : Fin 4 := if n.bodd then 0 else 2
private def tgt1 (n : ℕ) : Fin 4 := if n.bodd then 1 else 3

private lemma act_succ (n : ℕ) : act0 (n + 1) = tgt0 n ∧ act1 (n + 1) = tgt1 n := by
  unfold act0 act1 tgt0 tgt1; cases hn : n.bodd <;> simp [Nat.bodd_succ, hn]

private lemma forall_fin4_byParity {P : Fin 4 → Prop} (n : ℕ)
    (ha0 : P (act0 n)) (ha1 : P (act1 n)) (ht0 : P (tgt0 n)) (ht1 : P (tgt1 n)) :
    ∀ i : Fin 4, P i := fun i ↦ by
  fin_cases i <;> cases hn : n.bodd <;>
    simp only [act0, act1, tgt0, tgt1, hn, Bool.false_eq_true, ↓reduceIte] at ha0 ha1 ht0 ht1 <;>
    assumption

private def assignByParity {α : Type*} (n : ℕ) (a0 a1 t0 t1 : α) : Fin 4 → α
  | ⟨0, _⟩ => if n.bodd then t0 else a0
  | ⟨1, _⟩ => if n.bodd then t1 else a1
  | ⟨2, _⟩ => if n.bodd then a0 else t0
  | ⟨3, _⟩ => if n.bodd then a1 else t1

private lemma assignByParity_spec {α : Type*} (n : ℕ) (a0 a1 t0 t1 : α) :
    assignByParity n a0 a1 t0 t1 (act0 n) = a0 ∧ assignByParity n a0 a1 t0 t1 (act1 n) = a1 ∧
    assignByParity n a0 a1 t0 t1 (tgt0 n) = t0 ∧ assignByParity n a0 a1 t0 t1 (tgt1 n) = t1 := by
  unfold act0 act1 tgt0 tgt1; cases hn : n.bodd <;> simp [assignByParity, hn]

/-! ### Decoding process (`main.tex:983–1038`) -/

private lemma primrec_nat_beq : Primrec (fun p : ℕ × ℕ ↦ p.1 == p.2) :=
  Primrec.of_eq (Primrec.eq.decide : Primrec (fun p : ℕ × ℕ ↦ decide (p.1 = p.2))) fun p ↦ by
    by_cases h : p.1 = p.2 <;> simp [h]

/-- Encoded bounded evaluation: `0` if `evaln` diverges, `d.output + 1` if it halts with `d`. -/
private def evalOut (c : ℕ → Bool) (p : ℕ × ℕ × ℕ) : ℕ :=
  ((Code.evaln (fun z ↦ some (Bool.toNat (c z))) p.1 (Denumerable.ofNat Code p.2.1) p.2.2).map
    fun d ↦ d.output + 1).getD 0

private lemma computableIn_evalOut {O : Set (ℕ →. ℕ)} {c : ℕ → Bool} (hc : ComputableIn O c) :
    ComputableIn O (evalOut c) := by
  have hbn : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl
  have hσ : ComputableIn₂ O (fun (_ : ℕ) (z : ℕ) ↦ Bool.toNat (c z)) :=
    (hbn.computableIn.comp hc).comp ComputableIn.snd
  have hargs : ComputableIn O (fun p : ℕ × ℕ × ℕ ↦ (0, p.1, Denumerable.ofNat Code p.2.1, p.2.2)) :=
    (ComputableIn.const 0).pair <| ComputableIn.fst.pair <|
      ((Computable.ofNat Code).computableIn.comp (ComputableIn.fst.comp ComputableIn.snd)).pair
        (ComputableIn.snd.comp ComputableIn.snd)
  have hpost : Primrec (fun o : Option Code.Halt ↦ (o.map fun d ↦ d.output + 1).getD 0) :=
    Primrec.option_getD_default.comp
      (Primrec.option_map₁ (Primrec.succ.comp Code.Halt.primrec_output))
  exact hpost.computableIn.comp ((Code.computableIn_evaln hσ).comp hargs)

private def evalMatchesBool (c z : ℕ → Bool) (q : (ℕ × ℕ) × ℕ) : Bool :=
  evalOut c (q.1.2, q.1.1, q.2) == Bool.toNat (z q.2) + 1

private lemma evalMatchesBool_iff (c z : ℕ → Bool) (e l₁ m : ℕ) :
    evalMatchesBool c z ((e, l₁), m) = true ↔
      ∃ d : Code.Halt,
        Code.evaln (Code.partAnswers (cantorOracle c)) l₁ (Denumerable.ofNat Code e) m = some d ∧
          d.output = Bool.toNat (z m) := by
  simp only [evalMatchesBool, evalOut, beq_iff_eq, partAnswers_cantorOracle]
  cases Code.evaln (fun z ↦ some (Bool.toNat (c z))) l₁ (Denumerable.ofNat Code e) m <;> simp

private lemma computableIn_evalMatchesBool {O : Set (ℕ →. ℕ)} {c z : ℕ → Bool}
    (hc : ComputableIn O c) (hz : ComputableIn O z) :
    ComputableIn O (evalMatchesBool c z) := by
  have hargC : Primrec (fun q : (ℕ × ℕ) × ℕ ↦ (q.1.2, q.1.1, q.2)) :=
    (Primrec.snd.comp Primrec.fst).pair <| (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hbn : Primrec (fun b : Bool ↦ Bool.toNat b + 1) :=
    (Primrec.cond Primrec.id (Primrec.const 2) (Primrec.const 1)).of_eq fun b ↦ by cases b <;> rfl
  have hlhs := (computableIn_evalOut hc).comp (hargC.computableIn (O := O))
  have hrhs := (hbn.computableIn (O := O)).comp
    (hz.comp (ComputableIn.snd (O := O) (α := ℕ × ℕ) (β := ℕ)))
  have hres := (primrec_nat_beq.computableIn (O := O)).comp (hlhs.pair hrhs)
  exact hres

private def findDisagree (c z : ℕ → Bool) (e : ℕ) : Part ℕ :=
  (Nat.rfind fun p ↦ Part.some <|
    allLt (evalMatchesBool c z) ((e, p.unpair.2), p.unpair.1) &&
    evalMatchesBool c (fun m ↦ !z m) ((e, p.unpair.2), p.unpair.1)).bind fun p ↦
    Part.some p.unpair.1

private lemma recursiveIn_findDisagree {O : Set (ℕ →. ℕ)} {c z : ℕ → Bool}
    (hc : ComputableIn O c) (hz : ComputableIn O z) : RecursiveIn O (findDisagree c z) := by
  have hm := computableIn_evalMatchesBool hc hz
  have hmn := computableIn_evalMatchesBool hc ((Primrec.not.computableIn (O := O)).comp hz)
  have harg : Primrec (fun q : ℕ × ℕ ↦ ((q.1, q.2.unpair.2), q.2.unpair.1)) :=
    (Primrec.fst.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).pair
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have h1 := (computableIn_allLt hm).comp (harg.computableIn (O := O))
  have h2 := hmn.comp (harg.computableIn (O := O))
  have htest := (Primrec.and.computableIn (O := O)).comp (h1.pair h2)
  exact PaperLib.Computability.RecursiveIn.bind (recursiveIn_rfind_bool htest)
    (Primrec.fst.comp Primrec.unpair).computableIn.recursiveIn

private lemma findDisagree_spec {c z b : ℕ → Bool} {e l : ℕ} (hb : ComputesReal c b e)
    (hlt : ∀ m < l, z m = b m) (hne : z l ≠ b l) : l ∈ findDisagree c z e := by
  let test (p : ℕ) : Bool :=
    allLt (evalMatchesBool c z) ((e, p.unpair.2), p.unpair.1) &&
    evalMatchesBool c (fun m ↦ !z m) ((e, p.unpair.2), p.unpair.1)
  have htest_iff (k t : ℕ) : test (Nat.pair k t) = true ↔
      MatchesCode c z e k t ∧ ∃ d : Code.Halt,
        Code.evaln (Code.partAnswers (cantorOracle c)) t (Denumerable.ofNat Code e) k = some d ∧
          d.output = Bool.toNat (!z k) := by
    simp [test, allLt_eq_true_iff, evalMatchesBool_iff, MatchesCode]
  obtain ⟨t, ht⟩ := exists_fuel_matchesCode hb (l + 1)
  have hnot_eq : b l = !z l := by cases h1 : z l <;> cases h2 : b l <;> simp_all
  have hdom : (Nat.rfind fun p ↦ Part.some (test p)).Dom :=
    (@Nat.rfind_dom (fun p ↦ Part.some (test p))).mpr
      ⟨Nat.pair l t, Part.mem_some_iff.mpr ((htest_iff l t).mpr ⟨fun m hm ↦
          let ⟨d, hd, hout⟩ := ht m (Nat.lt_succ_of_lt hm); ⟨d, hd, by rw [hout, hlt m hm]⟩,
        let ⟨d, hd, hout⟩ := ht l (Nat.lt_succ_self l); ⟨d, hd, by rw [hout, hnot_eq]⟩⟩).symm,
        fun _ ↦ trivial⟩
  obtain ⟨p₀, hp₀⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨hm₀, d₀, hd₀, hout₀⟩ := (htest_iff p₀.unpair.1 p₀.unpair.2).mp
    (by rw [Nat.pair_unpair]; exact (Part.mem_some_iff.mp (Nat.mem_rfind.mp hp₀).1).symm)
  have hp₀_eq : p₀.unpair.1 = l := le_antisymm
    (by by_contra! hlt'
        exact hne (eq_of_toNat_eq (Part.mem_unique (matchesCode_sound hm₀ hlt') (hb l))))
    (by by_contra! hlt'
        have h1 := Code.evaln_sound hd₀ fun _ _ _ hv ↦ Code.partAnswers_eq_some_iff.mp hv
        have h2 := eq_of_toNat_eq (hout₀.symm.trans (Part.mem_unique h1 (hb p₀.unpair.1)))
        rw [← hlt _ hlt'] at h2; cases z p₀.unpair.1 <;> simp at h2)
  exact Part.mem_bind hp₀ (by rw [hp₀_eq]; exact Part.mem_some l)

private def findCode (c z : ℕ → Bool) (p : ℕ × ℕ) : Part ℕ :=
  Nat.rfind fun e ↦ Part.some (allLt (evalMatchesBool c z) ((e, p.2), p.1))

private lemma recursiveIn_findCode {O : Set (ℕ →. ℕ)} {c z : ℕ → Bool}
    (hc : ComputableIn O c) (hz : ComputableIn O z) : RecursiveIn O (findCode c z) := by
  have harg : Primrec (fun q : (ℕ × ℕ) × ℕ ↦ ((q.2, q.1.2), q.1.1)) :=
    (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.fst)
  have hpred := (computableIn_allLt (computableIn_evalMatchesBool hc hz)).comp
    (harg.computableIn (O := O))
  exact recursiveIn_rfind_bool hpred

private lemma findCode_spec {c z : ℕ → Bool} {l₀ l₁ eStar : ℕ}
    (hmatch : MatchesCode c z eStar l₀ l₁) (hmin : ∀ e < eStar, ¬ MatchesCode c z e l₀ l₁) :
    eStar ∈ findCode c z (l₀, l₁) := by
  have hiff (e : ℕ) :
      allLt (evalMatchesBool c z) ((e, l₁), l₀) = true ↔ MatchesCode c z e l₀ l₁ :=
    (allLt_eq_true_iff _ _ _).trans (forall₂_congr fun m _ ↦ evalMatchesBool_iff c z e l₁ m)
  refine (@Nat.mem_rfind (fun e ↦ Part.some (allLt (evalMatchesBool c z) ((e, l₁), l₀)))
    eStar).mpr ⟨Part.mem_some_iff.mpr ((hiff eStar).mpr hmatch).symm, fun {e} he ↦ ?_⟩
  exact Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (mt (hiff e).mp (hmin e he))).symm

private def decodeHalf (c a0 a1 t0 t1 : ℕ → Bool) (st : ℕ × ℕ) : Part (ℕ × ℕ) :=
  ((findDisagree c a0 st.1).bind fun l₀ ↦ (findDisagree c a1 st.2).map fun l₁ ↦ (l₀, l₁)).bind
    fun p ↦ (findCode c t0 p).bind fun e0 ↦ (findCode c t1 p).map fun e1 ↦ (e0, e1)

private lemma recursiveIn_decodeHalf {O : Set (ℕ →. ℕ)} {c a0 a1 t0 t1 : ℕ → Bool}
    (hc : ComputableIn O c) (ha0 : ComputableIn O a0) (ha1 : ComputableIn O a1)
    (ht0 : ComputableIn O t0) (ht1 : ComputableIn O t1) :
    RecursiveIn O (decodeHalf c a0 a1 t0 t1) :=
  PaperLib.Computability.RecursiveIn.bind
    (recursiveIn_pair (recursiveIn_comp (recursiveIn_findDisagree hc ha0) ComputableIn.fst)
      (recursiveIn_comp (recursiveIn_findDisagree hc ha1) ComputableIn.snd))
    (recursiveIn_pair (recursiveIn_findCode hc ht0) (recursiveIn_findCode hc ht1))

private lemma turingLe_of_decoder {c x : ℕ → Bool} {y : Fin 4 → ℕ → Bool} {eA eB : ℕ → ℕ}
    (hstep : ∀ n : ℕ, ∃ (b0 b1 : ℕ → Bool) (l₀ l₁ : ℕ),
      ComputesReal c b0 (eA n) ∧ ComputesReal c b1 (eB n) ∧
      (∀ m < l₀, y (act0 n) m = b0 m) ∧ y (act0 n) l₀ ≠ b0 l₀ ∧
      (∀ m < l₁, y (act1 n) m = b1 m) ∧ y (act1 n) l₁ ≠ b1 l₁ ∧
      MatchesCode c (y (tgt0 n)) (eA (n + 1)) l₀ l₁ ∧
      (∀ e < eA (n + 1), ¬ MatchesCode c (y (tgt0 n)) e l₀ l₁) ∧
      MatchesCode c (y (tgt1 n)) (eB (n + 1)) l₀ l₁ ∧
      (∀ e < eB (n + 1), ¬ MatchesCode c (y (tgt1 n)) e l₀ l₁))
    (hbit : ∀ n : ℕ, decide (eB (n + 1) ≤ eA (n + 1)) = x n) :
    turingLe x (turingJoin c (turingJoin (y 0) (turingJoin (y 1) (turingJoin (y 2) (y 3))))) := by
  let J := turingJoin c (turingJoin (y 0) (turingJoin (y 1) (turingJoin (y 2) (y 3))))
  let O : Set (ℕ →. ℕ) := {cantorOracle J}
  have hc_comp : ComputableIn O c := turingLe_iff_computableIn.mp (turingLe_turingJoin_left _ _)
  have hyJ : ∀ i : Fin 4, ComputableIn O (y i) := fun i ↦ turingLe_iff_computableIn.mp <| by
    have h0 := turingLe_turingJoin_right c
      (turingJoin (y 0) (turingJoin (y 1) (turingJoin (y 2) (y 3))))
    have h1 := turingLe_trans (turingLe_turingJoin_right _ _) h0
    have h2 := turingLe_trans (turingLe_turingJoin_right _ _) h1
    fin_cases i
    exacts [turingLe_trans (turingLe_turingJoin_left _ _) h0,
      turingLe_trans (turingLe_turingJoin_left _ _) h1,
      turingLe_trans (turingLe_turingJoin_left _ _) h2,
      turingLe_trans (turingLe_turingJoin_right _ _) h2]
  let decodeStep (q : ℕ × ℕ × ℕ) : Part (ℕ × ℕ) :=
    bif q.1.bodd then decodeHalf c (y 2) (y 3) (y 0) (y 1) q.2
    else decodeHalf c (y 0) (y 1) (y 2) (y 3) q.2
  have hdecodeStep : RecursiveIn O decodeStep := by
    have hOdd := recursiveIn_comp
      (recursiveIn_decodeHalf hc_comp (hyJ 2) (hyJ 3) (hyJ 0) (hyJ 1))
      (ComputableIn.snd (O := O) (α := ℕ) (β := ℕ × ℕ))
    have hEven := recursiveIn_comp
      (recursiveIn_decodeHalf hc_comp (hyJ 0) (hyJ 1) (hyJ 2) (hyJ 3))
      (ComputableIn.snd (O := O) (α := ℕ) (β := ℕ × ℕ))
    have hpar : ComputableIn O (fun m : ℕ ↦ m.unpair.1.bodd) :=
      (Primrec.nat_bodd.comp (Primrec.fst.comp Primrec.unpair)).computableIn
    refine (Nat.RecursiveIn.cond hpar hOdd hEven).of_eq fun m ↦ ?_
    simp only [decode_prod_val, decode_nat, Option.map_some, Option.bind_some, Part.coe_some,
      Part.bind_some, decodeStep]
    cases m.unpair.1.bodd <;> rfl
  let decodeRun : ℕ → Part (ℕ × ℕ) :=
    Nat.rec (Part.some (eA 0, eB 0)) fun k ih ↦ ih.bind fun st ↦ decodeStep (k, st)
  have hdecodeRun_mem (n : ℕ) : (eA n, eB n) ∈ decodeRun n := by
    induction n with
    | zero => exact Part.mem_some _
    | succ k ih =>
      refine Part.mem_bind ih ?_
      obtain ⟨b0, b1, l₀, l₁, hb0, hb1, hl0_lt, hl0_ne, hl1_lt, hl1_ne,
        hm0, hmin0, hm1, hmin1⟩ := hstep k
      cases hk : k.bodd <;> (
        simp only [decodeStep, decodeHalf, hk, Bool.cond_false, Bool.cond_true]
        simp only [act0, act1, tgt0, tgt1, hk, Bool.false_eq_true, ↓reduceIte]
          at hl0_lt hl0_ne hl1_lt hl1_ne hm0 hmin0 hm1 hmin1
        exact Part.mem_bind
          (Part.mem_bind (findDisagree_spec hb0 hl0_lt hl0_ne)
            (Part.mem_map (fun l₁ ↦ (l₀, l₁)) (findDisagree_spec hb1 hl1_lt hl1_ne)))
          (Part.mem_bind (findCode_spec hm0 hmin0)
            (Part.mem_map (fun e1 ↦ (eA (k + 1), e1)) (findCode_spec hm1 hmin1))))
  have hle_prim : Primrec (fun p : ℕ × ℕ ↦ decide (p.2 ≤ p.1)) :=
    (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.const true) (Primrec.const false)).of_eq fun p ↦ by
        by_cases h : p.2 ≤ p.1 <;> simp [h]
  have hdecodeBit : RecursiveIn O
      (fun n ↦ (decodeRun (n + 1)).bind fun p ↦ Part.some (decide (p.2 ≤ p.1))) :=
    PaperLib.Computability.RecursiveIn.bind
      (recursiveIn_comp (recursiveIn_nat_rec hdecodeStep) ComputableIn.succ)
      hle_prim.computableIn.recursiveIn
  exact turingLe_iff_computableIn.mpr <| RecursiveIn.of_eq_tot hdecodeBit fun n ↦
    Part.mem_bind (hdecodeRun_mem (n + 1)) (by rw [hbit n]; exact Part.mem_some _)

/-! ### Coding process and Theorem 4.3 (`thm:basis`, `main.tex:892–1063`) -/

private structure CoderState where
  idx : Fin 4 → ℕ
  len : Fin 4 → ℕ
  eA : ℕ
  eB : ℕ

private lemma exists_enum_first_disagree {A B : Set (ℕ → Bool)} {enum : ℕ → ℕ → Bool}
    (hA : Perfect A) (hBsub : B ⊆ A) (hBdense : A ⊆ closure B)
    (hB_eq : B = Set.range enum) (k0 L : ℕ) :
    ∃ k' l' : ℕ, L ≤ l' ∧ (∀ m < l', enum k' m = enum k0 m) ∧ enum k' l' ≠ enum k0 l' := by
  classical
  obtain ⟨b', hb', hagr, hne⟩ :=
    exists_mem_dense_agree_prefix_ne hA hBsub hBdense (hB_eq ▸ Set.mem_range_self k0) L
  obtain ⟨k', hk'⟩ := hB_eq ▸ hb'
  have hex : ∃ m : ℕ, enum k' m ≠ enum k0 m := Function.ne_iff.mp (hk'.symm ▸ hne)
  refine ⟨k', Nat.find hex, ?_, fun m hm ↦ not_not.mp (Nat.find_min hex hm), Nat.find_spec hex⟩
  by_contra! hlt
  exact Nat.find_spec hex (hk'.symm ▸ hagr (Nat.find hex) hlt)

private lemma exists_coderStep {A B : Set (ℕ → Bool)} {c : ℕ → Bool} (x : ℕ → Bool)
    {enum : ℕ → ℕ → Bool} (hA : Perfect A) (hBsub : B ⊆ A) (hBdense : A ⊆ closure B)
    (hB_eq : B = Set.range enum) (hc : ∀ b ∈ B, turingLe b c) (n : ℕ) (s : CoderState) :
    ∃ s' : CoderState,
      (s'.eA = minCode c (enum (s'.idx (tgt0 n))) (hc _ (hB_eq ▸ Set.mem_range_self _)) ∧
       s'.eB = minCode c (enum (s'.idx (tgt1 n))) (hc _ (hB_eq ▸ Set.mem_range_self _))) ∧
      decide (s'.eB ≤ s'.eA) = x n ∧
      (∀ i : Fin 4, s.len i + 1 ≤ s'.len i) ∧
      (∀ i : Fin 4, ∀ k < s.len i, enum (s'.idx i) k = enum (s.idx i) k) ∧
      ∃ l₀' l₁' : ℕ,
        l₀' + 1 = s'.len (act0 n) ∧
        (∀ k < l₀', enum (s'.idx (act0 n)) k = enum (s.idx (act0 n)) k) ∧
        enum (s'.idx (act0 n)) l₀' ≠ enum (s.idx (act0 n)) l₀' ∧
        l₁' + 1 = s'.len (act1 n) ∧
        (∀ k < l₁', enum (s'.idx (act1 n)) k = enum (s.idx (act1 n)) k) ∧
        enum (s'.idx (act1 n)) l₁' ≠ enum (s.idx (act1 n)) l₁' ∧
        l₀' ≤ s'.len (tgt0 n) ∧ l₀' ≤ s'.len (tgt1 n) ∧
        MatchesCode c (enum (s'.idx (tgt0 n))) s'.eA l₀' l₁' ∧
        (∀ e < s'.eA, ¬ MatchesCode c (enum (s'.idx (tgt0 n))) e l₀' l₁') ∧
        MatchesCode c (enum (s'.idx (tgt1 n))) s'.eB l₀' l₁' ∧
        (∀ e < s'.eB, ¬ MatchesCode c (enum (s'.idx (tgt1 n))) e l₀' l₁') := by
  have henum (k : ℕ) : enum k ∈ B := hB_eq ▸ Set.mem_range_self k
  have hce (k : ℕ) : turingLe (enum k) c := hc _ (henum k)
  have hPickLarger (j : Fin 4) (K : ℕ) :
      ∃ k' : ℕ, (∀ i < s.len j, enum k' i = enum (s.idx j) i) ∧
        K < minCode c (enum k') (hce k') := by
    obtain ⟨b', hb', hagr, hno⟩ := exists_mem_dense_agree_prefix_no_small_code (c := c)
      hA hBsub hBdense (henum (s.idx j)) (s.len j) K
    obtain ⟨k', hk'⟩ := hB_eq ▸ hb'
    refine ⟨k', fun i hi ↦ hk'.symm ▸ hagr i hi, ?_⟩
    by_contra! hle; exact hno _ hle (hk' ▸ minCode_spec (hce k'))
  obtain ⟨kT0, kT1, hagrT0, hagrT1, hbit⟩ : ∃ kT0 kT1 : ℕ,
      (∀ i < s.len (tgt0 n), enum kT0 i = enum (s.idx (tgt0 n)) i) ∧
      (∀ i < s.len (tgt1 n), enum kT1 i = enum (s.idx (tgt1 n)) i) ∧
      decide (minCode c (enum kT1) (hce kT1) ≤ minCode c (enum kT0) (hce kT0)) = x n := by
    cases hxn : x n
    · obtain ⟨kT1, hagr1, hlt⟩ := hPickLarger (tgt1 n) (minCode c (enum (s.idx (tgt0 n))) (hce _))
      exact ⟨s.idx (tgt0 n), kT1, fun _ _ ↦ rfl, hagr1, by simp [Nat.not_le.mpr hlt]⟩
    · obtain ⟨kT0, hagr0, hlt⟩ := hPickLarger (tgt0 n) (minCode c (enum (s.idx (tgt1 n))) (hce _))
      exact ⟨kT0, s.idx (tgt1 n), hagr0, fun _ _ ↦ rfl, by simp [Nat.le_of_lt hlt]⟩
  let eT0 := minCode c (enum kT0) (hce kT0)
  let eT1 := minCode c (enum kT1) (hce kT1)
  obtain ⟨L0, hL0⟩ :=
    exists_bound_refute_lt (c := c) (b := enum kT0) (fun _ h ↦ minCode_min (hce kT0) h)
  obtain ⟨L1, hL1⟩ :=
    exists_bound_refute_lt (c := c) (b := enum kT1) (fun _ h ↦ minCode_min (hce kT1) h)
  obtain ⟨kA0, l₀', hl₀_le, hl₀'_lt, hl₀'_ne⟩ := exists_enum_first_disagree hA hBsub hBdense hB_eq
    (s.idx (act0 n)) (max (s.len (act0 n)) (max L0 L1))
  obtain ⟨F0, hF0⟩ := exists_fuel_matchesCode (minCode_spec (hce kT0)) l₀'
  obtain ⟨F1, hF1⟩ := exists_fuel_matchesCode (minCode_spec (hce kT1)) l₀'
  obtain ⟨kA1, l₁', hl₁_le, hl₁'_lt, hl₁'_ne⟩ := exists_enum_first_disagree hA hBsub hBdense hB_eq
    (s.idx (act1 n)) (max (s.len (act1 n)) (max F0 F1))
  let s' : CoderState :=
    { idx := assignByParity n kA0 kA1 kT0 kT1
      len := assignByParity n (l₀' + 1) (l₁' + 1)
        (max (s.len (tgt0 n) + 1) l₀') (max (s.len (tgt1 n) + 1) l₀')
      eA := eT0, eB := eT1 }
  obtain ⟨hiA0, hiA1, hiT0, hiT1⟩ := assignByParity_spec n kA0 kA1 kT0 kT1
  obtain ⟨hlA0, hlA1, hlT0, hlT1⟩ := assignByParity_spec n (l₀' + 1) (l₁' + 1)
    (max (s.len (tgt0 n) + 1) l₀') (max (s.len (tgt1 n) + 1) l₀')
  refine ⟨s', ⟨by simp [s', hiT0, eT0], by simp [s', hiT1, eT1]⟩, hbit,
    forall_fin4_byParity n
      (by simp only [s', hlA0]; omega) (by simp only [s', hlA1]; omega)
      (by simp only [s', hlT0]; omega) (by simp only [s', hlT1]; omega),
    forall_fin4_byParity n
      (fun k hk ↦ by rw [show s'.idx (act0 n) = kA0 from hiA0]; exact hl₀'_lt k (by omega))
      (fun k hk ↦ by rw [show s'.idx (act1 n) = kA1 from hiA1]; exact hl₁'_lt k (by omega))
      (fun k hk ↦ by rw [show s'.idx (tgt0 n) = kT0 from hiT0]; exact hagrT0 k hk)
      (fun k hk ↦ by rw [show s'.idx (tgt1 n) = kT1 from hiT1]; exact hagrT1 k hk),
    l₀', l₁',
    hlA0.symm, by simpa [s', hiA0] using hl₀'_lt, by simpa [s', hiA0] using hl₀'_ne,
    hlA1.symm, by simpa [s', hiA1] using hl₁'_lt, by simpa [s', hiA1] using hl₁'_ne,
    by simp only [s', hlT0]; omega, by simp only [s', hlT1]; omega,
    by simpa [s', hiT0, eT0] using matchesCode_mono_fuel hF0 (by omega),
    fun e he ↦ by simpa [s', hiT0, eT0] using hL0 e he l₀' (by omega) l₁',
    by simpa [s', hiT1, eT1] using matchesCode_mono_fuel hF1 (by omega),
    fun e he ↦ by simpa [s', hiT1, eT1] using hL1 e he l₀' (by omega) l₁'⟩

/-- **Theorem 4.3** (`thm:basis`, `main.tex:892–1063`): given a perfect set `A ⊆ 2^ω`, a countable
dense subset `B ⊆ A`, and a real `c` computing every `b ∈ B`, every real `x : ℕ → Bool` is
computed by `c ⊕ y₀ ⊕ y₁ ⊕ y₂ ⊕ y₃` for some `y₀, y₁, y₂, y₃ ∈ A`. -/
theorem exists_four_coding_of_perfect {A B : Set (ℕ → Bool)} {c : ℕ → Bool}
    (hA : Perfect A) (hAne : A.Nonempty) (hBsub : B ⊆ A) (hBcnt : B.Countable)
    (hBdense : A ⊆ closure B) (hc : ∀ b ∈ B, turingLe b c) (x : ℕ → Bool) :
    ∃ y₀ y₁ y₂ y₃ : ℕ → Bool, y₀ ∈ A ∧ y₁ ∈ A ∧ y₂ ∈ A ∧ y₃ ∈ A ∧
      turingLe x (turingJoin c (turingJoin y₀ (turingJoin y₁ (turingJoin y₂ y₃)))) := by
  classical
  have hBne : B.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, -, hbB⟩ := mem_closure_iff.mp (hBdense ha) Set.univ isOpen_univ trivial
    exact ⟨b, hbB⟩
  obtain ⟨enum, hB_eq⟩ := hBcnt.exists_eq_range hBne
  have henum (k : ℕ) : enum k ∈ B := hB_eq ▸ Set.mem_range_self k
  have hce (k : ℕ) : turingLe (enum k) c := hc _ (henum k)
  let s₀ : CoderState :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, minCode c (enum 0) (hce 0), minCode c (enum 0) (hce 0)⟩
  let state : ℕ → CoderState :=
    Nat.rec s₀ fun n s ↦ (exists_coderStep x hA hBsub hBdense hB_eq hc n s).choose
  have hstep_spec (n : ℕ) :=
    (exists_coderStep x hA hBsub hBdense hB_eq hc n (state n)).choose_spec
  have hlen_ge (n : ℕ) (i : Fin 4) : n ≤ (state n).len i := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact le_trans (Nat.succ_le_succ ih) ((hstep_spec k).2.2.1 i)
  have hlen_mono {m n : ℕ} (hmn : m ≤ n) (i : Fin 4) : (state m).len i ≤ (state n).len i := by
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_trans (Nat.le_succ _) ((hstep_spec _).2.2.1 i))
  have hpref_le {m n : ℕ} (hmn : m ≤ n) (i : Fin 4) {k : ℕ} (hk : k < (state m).len i) :
      enum ((state n).idx i) k = enum ((state m).idx i) k := by
    induction hmn with
    | refl => rfl
    | @step r hmr ih =>
      rw [(hstep_spec r).2.2.2.1 i k (lt_of_lt_of_le hk (hlen_mono hmr i)), ih]
  have hstate_comp (n : ℕ) :
      ComputesReal c (enum ((state n).idx (act0 n))) (state n).eA ∧
      ComputesReal c (enum ((state n).idx (act1 n))) (state n).eB := by
    cases n with
    | zero => exact ⟨minCode_spec (hce 0), minCode_spec (hce 0)⟩
    | succ k =>
      obtain ⟨heA, heB⟩ := (hstep_spec k).1; rw [(act_succ k).1, (act_succ k).2]
      exact ⟨heA ▸ minCode_spec _, heB ▸ minCode_spec _⟩
  let y (i : Fin 4) : ℕ → Bool := fun k ↦ enum ((state (k + 1)).idx i) k
  have hy_agree (n : ℕ) (i : Fin 4) {k : ℕ} (hk : k < (state n).len i) :
      y i k = enum ((state n).idx i) k := by
    rcases le_total n (k + 1) with hle | hle
    · exact hpref_le hle i hk
    · exact (hpref_le hle i (lt_of_lt_of_le (Nat.lt_succ_self k) (hlen_ge (k + 1) i))).symm
  have hy_mem (i : Fin 4) : y i ∈ A := by
    rw [← hA.closed.closure_eq, mem_closure_iff]
    intro U hU hyU
    obtain ⟨N, hN⟩ := exists_wordCylinder_seqPrefix_subset hU hyU
    refine ⟨enum ((state N).idx i), hN (mem_wordCylinder_iff_seqPrefix_eq.mpr ?_), hBsub (henum _)⟩
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [length_seqPrefix] at hk; simp only [getElem_seqPrefix]
    exact (hy_agree N i (lt_of_lt_of_le hk (hlen_ge N i))).symm
  refine ⟨y 0, y 1, y 2, y 3, hy_mem 0, hy_mem 1, hy_mem 2, hy_mem 3,
    turingLe_of_decoder (y := y) (eA := fun n ↦ (state n).eA) (eB := fun n ↦ (state n).eB)
      (fun k ↦ ?_) (fun k ↦ (hstep_spec k).2.1)⟩
  obtain ⟨l₀', l₁', hl0_len, hl0_lt, hl0_ne, hl1_len, hl1_lt, hl1_ne,
    ht0_len, ht1_len, hm0, hmin0, hm1, hmin1⟩ := (hstep_spec k).2.2.2.2
  have hEq0 : ∀ m < l₀', y (tgt0 k) m = enum ((state (k + 1)).idx (tgt0 k)) m := fun m hm ↦
    hy_agree (k + 1) (tgt0 k) (lt_of_lt_of_le hm ht0_len)
  have hEq1 : ∀ m < l₀', y (tgt1 k) m = enum ((state (k + 1)).idx (tgt1 k)) m := fun m hm ↦
    hy_agree (k + 1) (tgt1 k) (lt_of_lt_of_le hm ht1_len)
  refine ⟨enum ((state k).idx (act0 k)), enum ((state k).idx (act1 k)), l₀', l₁',
    (hstate_comp k).1, (hstate_comp k).2,
    fun m hm ↦ (hy_agree (k + 1) (act0 k) (hl0_len ▸ Nat.lt_succ_of_lt hm)).trans (hl0_lt m hm),
    (hy_agree (k + 1) (act0 k) (by rw [← hl0_len]; exact Nat.lt_succ_self l₀')).symm ▸ hl0_ne,
    fun m hm ↦ (hy_agree (k + 1) (act1 k) (hl1_len ▸ Nat.lt_succ_of_lt hm)).trans (hl1_lt m hm),
    (hy_agree (k + 1) (act1 k) (by rw [← hl1_len]; exact Nat.lt_succ_self l₁')).symm ▸ hl1_ne,
    (matchesCode_congr hEq0).mpr hm0, fun e he ↦ mt (matchesCode_congr hEq0).mp (hmin0 e he),
    (matchesCode_congr hEq1).mpr hm1, fun e he ↦ mt (matchesCode_congr hEq1).mp (hmin1 e he)⟩

/-! ### Countably directed sets and Corollary 4.5 (`main.tex:1069–1086`) -/

/-- A subset `A ⊆ 2^ω` is **countably directed for Turing reducibility** (`main.tex:1069`) if
every countable subset `B ⊆ A` has a Turing upper bound inside `A`. -/
def IsCountablyDirected (A : Set (ℕ → Bool)) : Prop :=
  ∀ B ⊆ A, B.Countable → ∃ x ∈ A, ∀ y ∈ B, turingLe y x

/-- Definitional unfolding of `IsCountablyDirected`. -/
theorem isCountablyDirected_def (A : Set (ℕ → Bool)) :
    IsCountablyDirected A =
      ∀ B ⊆ A, B.Countable → ∃ x ∈ A, ∀ y ∈ B, turingLe y x := rfl

/-- **Corollary 4.5** (`cor:op_directed`, `main.tex:1073–1086`): if `A ⊆ 2^ω` is countably
directed for Turing reducibility and contains a nonempty perfect set `P`, then `A` is cofinal in
the Turing degrees. -/
theorem isCofinal_of_isCountablyDirected_of_perfect_subset {A P : Set (ℕ → Bool)}
    (hdir : IsCountablyDirected A) (hPsub : P ⊆ A) (hP : Perfect P) (hPne : P.Nonempty) :
    IsCofinal A := by
  obtain ⟨B, hBcnt, hBsub, hBdense⟩ := TopologicalSpace.exists_countable_dense_subset P
  obtain ⟨c, hcA, hc⟩ := hdir B (hBsub.trans hPsub) hBcnt
  intro x
  obtain ⟨y₀, y₁, y₂, y₃, hy₀, hy₁, hy₂, hy₃, hcode⟩ :=
    exists_four_coding_of_perfect hP hPne hBsub hBcnt hBdense hc x
  let S : Set (ℕ → Bool) := {c, y₀, y₁, y₂, y₃}
  have hSsub : S ⊆ A := by
    rintro z (rfl | rfl | rfl | rfl | rfl)
    exacts [hcA, hPsub hy₀, hPsub hy₁, hPsub hy₂, hPsub hy₃]
  have hScnt : S.Countable :=
    ((((Set.finite_singleton y₃).insert y₂).insert y₁).insert y₀ |>.insert c).countable
  obtain ⟨y, hyA, hy⟩ := hdir S hSsub hScnt
  refine ⟨y, hyA, turingLe_trans hcode ?_⟩
  simp only [turingJoin_turingLe_iff]
  exact ⟨hy c (by simp [S]), hy y₀ (by simp [S]), hy y₁ (by simp [S]),
    hy y₂ (by simp [S]), hy y₃ (by simp [S])⟩

/-- Convenience specialization of Corollary 4.5 to the body of a perfect binary tree
`T : Descriptive.tree Bool`. -/
theorem isCofinal_of_isCountablyDirected_of_perfectTree {A : Set (ℕ → Bool)}
    {T : Descriptive.tree Bool} (hdir : IsCountablyDirected A) (hT : IsPerfectTree T)
    (hsub : Descriptive.Tree.body T ⊆ A) : IsCofinal A :=
  isCofinal_of_isCountablyDirected_of_perfect_subset hdir hsub hT.perfect_body hT.nonempty_body

end Papers.arxiv_2305_19646
