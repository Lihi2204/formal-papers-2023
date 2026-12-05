module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.CFGCore
public import Papers.arxiv_2309_02749.FinAutomata
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Primrec.List

/-!
# Section 3 (Part 5): Unambiguous CFGs — Decidability of `O(1)` and `Ω(n)` Lower Bound

Formalization of two theorems on unambiguous context-free grammars from Section 3 of Victor Mitrana
and Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`):

* Theorem (`main.tex:227-230`): given an unambiguous context-free grammar `G`, it is algorithmically
  decidable whether `dnreg_G(n) ∈ O(1)`.
* Theorem `theorem5` (`main.tex:248-251`): if `G` is an unambiguous context-free grammar generating
  a non-regular language, then `dnreg_G(n) ∈ Ω(n)`.

Both results follow from a single structural dichotomy (`hasUsefulNonregCycle_iff`): a useful
non-regular dependency cycle (`HasUsefulNonregCycle G`) implies `dnreg_G ∈ Ω(n)` for every
unambiguous grammar `G`, whereas the absence of such a cycle uniformly bounds `dnreg_G(n) ≤ C` for
every context-free grammar `G` (without requiring `G` to be reduced or proper).

## Main definitions

* `Papers.arxiv_2309_02749.IsProductive`, `IsProdRule`, `ProdDepStep`, `ProdDepReach`:
  productive nonterminals and productive nonterminal dependency reachability.
* `Papers.arxiv_2309_02749.HasUsefulNonregCycle`: existence of an accessible productive
  non-regular rule `A → α` with a productive dependency cycle returning from some `B ∈ α` to `A`.
* `Papers.arxiv_2309_02749.decNoUsefulNonregCycle`: primitive recursive decision procedure for
  `¬ HasUsefulNonregCycle G.toCFG`.

## Main results

* `isBigO_one_of_not_hasUsefulNonregCycle`: `¬ HasUsefulNonregCycle G → dnreg_G ∈ O(1)`.
* `isBigOmega_id_of_hasUsefulNonregCycle`: for unambiguous `G`,
  `HasUsefulNonregCycle G → dnreg_G ∈ Ω(n)`.
* `dnreg_bigOmega_of_unambiguous_not_regular` (Theorem `theorem5`, `main.tex:248-251`): every
  unambiguous CFG generating a non-regular language satisfies `dnreg_G ∈ Ω(n)`.
* `FinCFG.exists_computable_decider_dnreg_bigO_one_of_unambiguous` (Theorem, `main.tex:227-230`):
  there is a primitive recursive (hence computable) total decider deciding
  `IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)` on every unambiguous `G : FinCFG`.
-/

public section

namespace Papers.arxiv_2309_02749

/-! ### Productive dependency graph and useful non-regular cycles -/

/-- A nonterminal `A` of `G` is *productive* (co-accessible) if it derives some terminal word. -/
def IsProductive {T : Type*} (G : ContextFreeGrammar T) (A : G.NT) : Prop :=
  ∃ u : List T, G.Derives [Symbol.nonterminal A] (u.map Symbol.terminal)

/-- A rule `r` of `G` is *productive* if `r ∈ G.rules` and every nonterminal in `r.output` is
productive. -/
def IsProdRule {T : Type*} (G : ContextFreeGrammar T) (r : ContextFreeRule T G.NT) : Prop :=
  r ∈ G.rules ∧ ∀ B : G.NT, Symbol.nonterminal B ∈ r.output → IsProductive G B

/-- One-step productive dependency: `A` has a productive rule containing `B` on its right-hand
side. -/
def ProdDepStep {T : Type*} (G : ContextFreeGrammar T) (A B : G.NT) : Prop :=
  ∃ r : ContextFreeRule T G.NT, IsProdRule G r ∧ r.input = A ∧ Symbol.nonterminal B ∈ r.output

/-- Reflexive-transitive closure of `ProdDepStep G`. -/
def ProdDepReach {T : Type*} (G : ContextFreeGrammar T) (A B : G.NT) : Prop :=
  Relation.ReflTransGen (ProdDepStep G) A B

/-- `G` has a *useful non-regular cycle* if some nonterminal `A` reachable from `G.initial` via
productive rules has a productive non-regular rule `r` (`r.input = A`) with a right-hand-side
nonterminal `B` from which `A` is productively reachable. -/
def HasUsefulNonregCycle {T : Type*} (G : ContextFreeGrammar T) : Prop :=
  ∃ (A : G.NT) (r : ContextFreeRule T G.NT),
    ProdDepReach G G.initial A ∧ IsProdRule G r ∧ r.input = A ∧ ¬ IsRegularRule r ∧
    ∃ B : G.NT, Symbol.nonterminal B ∈ r.output ∧ ProdDepReach G B A

private lemma isProductive_iff_nonempty_parseTree {T : Type*} {G : ContextFreeGrammar T}
    {A : G.NT} : IsProductive G A ↔ Nonempty (ParseTree G (.nonterminal A)) := by
  constructor
  · rintro ⟨u, hu⟩
    rcases derives_iff_exists_cfgDeriv.mp hu with ⟨k, hd⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, _, _⟩
    exact ⟨t⟩
  · rintro ⟨t⟩
    exact ⟨t.yield, t.toCFGDeriv.to_derives⟩

private lemma exists_parseForest_of_prod {T : Type*} {G : ContextFreeGrammar T}
    (ss : List (Symbol T G.NT))
    (h : ∀ B : G.NT, Symbol.nonterminal B ∈ ss → IsProductive G B) :
    Nonempty (ParseForest G ss) := by
  induction ss with
  | nil => exact ⟨.nil⟩
  | cons s rest ih =>
    rcases ih (fun B hB ↦ h B (List.mem_cons_of_mem _ hB)) with ⟨frest⟩
    cases s with
    | terminal a => exact ⟨.cons (.leaf a) frest⟩
    | nonterminal B =>
      rcases isProductive_iff_nonempty_parseTree.mp (h B List.mem_cons_self) with ⟨tB⟩
      exact ⟨.cons tB frest⟩

private lemma parseTree_cast_props {T : Type*} {G : ContextFreeGrammar T}
    {s₁ s₂ : Symbol T G.NT} (h : s₁ = s₂) (t : ParseTree G s₁) :
    (h ▸ t).yield = t.yield ∧ (h ▸ t).nonregCount = t.nonregCount := by
  subst h; exact ⟨rfl, rfl⟩

private lemma parseForest_cast_props_u {T : Type*} {G : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T G.NT)} (h : s₁ = s₂) (f : ParseForest G s₁) :
    (h ▸ f).yield = f.yield ∧ (h ▸ f).nonregCount = f.nonregCount ∧ (h ▸ f).size = f.size := by
  subst h; exact ⟨rfl, rfl, rfl⟩

private lemma exists_plug_of_prodRule {T : Type*} {G : ContextFreeGrammar T}
    {r : ContextFreeRule T G.NT} {B : G.NT}
    (hpr : IsProdRule G r) (hB : Symbol.nonterminal B ∈ r.output) :
    ∃ (f : ParseTree G (.nonterminal B) → ParseTree G (.nonterminal r.input))
      (u v : List T) (c : ℕ),
      (if IsRegularRule r then 0 else 1) ≤ c ∧
      ∀ t : ParseTree G (.nonterminal B),
        (f t).yield = u ++ t.yield ++ v ∧ (f t).nonregCount = c + t.nonregCount := by
  rcases List.append_of_mem hB with ⟨p, q, hsplit⟩
  have hp : Nonempty (ParseForest G p) :=
    exists_parseForest_of_prod p fun X hX ↦ hpr.2 X (by rw [hsplit]; simp [hX])
  have hq : Nonempty (ParseForest G q) :=
    exists_parseForest_of_prod q fun X hX ↦ hpr.2 X (by rw [hsplit]; simp [hX])
  rcases hp with ⟨fp⟩
  rcases hq with ⟨fq⟩
  have hsplit' : p ++ (Symbol.nonterminal B :: q) = r.output := by
    simpa [List.append_assoc] using hsplit.symm
  let f : ParseTree G (.nonterminal B) → ParseTree G (.nonterminal r.input) := fun t ↦
    ParseTree.node r hpr.1 (hsplit' ▸ fp.append (.cons t fq))
  let c : ℕ := (if IsRegularRule r then 0 else 1) + fp.nonregCount + fq.nonregCount
  refine ⟨f, fp.yield, fq.yield, c, by omega, fun t ↦ ?_⟩
  have hcast := parseForest_cast_props_u hsplit' (fp.append (.cons t fq))
  refine ⟨?_, ?_⟩
  · dsimp only [f]
    rw [ParseTree.yield_node, hcast.1, ParseForest.yield_append, ParseForest.yield_cons,
      List.append_assoc]
  · dsimp only [f]
    rw [ParseTree.nonregCount_node, hcast.2.1, ParseForest.nonregCount_append,
      ParseForest.nonregCount_cons]
    dsimp only [c]; omega

private lemma exists_plug_of_prodDepReach {T : Type*} {G : ContextFreeGrammar T} {A B : G.NT}
    (h : ProdDepReach G A B) :
    ∃ (f : ParseTree G (.nonterminal B) → ParseTree G (.nonterminal A))
      (u v : List T) (c : ℕ),
      ∀ t : ParseTree G (.nonterminal B),
        (f t).yield = u ++ t.yield ++ v ∧ (f t).nonregCount = c + t.nonregCount := by
  induction h with
  | refl =>
    exact ⟨id, [], [], 0, fun t ↦ ⟨by simp, by simp⟩⟩
  | @tail C D _ hCD ih =>
    rcases ih with ⟨f₁, u₁, v₁, c₁, hf₁⟩
    rcases hCD with ⟨r, hpr, rfl, hD⟩
    rcases exists_plug_of_prodRule hpr hD with ⟨f₂, u₂, v₂, c₂, _, hf₂⟩
    refine ⟨f₁ ∘ f₂, u₁ ++ u₂, v₂ ++ v₁, c₁ + c₂, fun t ↦ ?_⟩
    rcases hf₂ t with ⟨hy₂, hc₂⟩
    rcases hf₁ (f₂ t) with ⟨hy₁, hc₁⟩
    refine ⟨?_, ?_⟩
    · simp only [Function.comp_apply, hy₁, hy₂, List.append_assoc]
    · simp only [Function.comp_apply, hc₁, hc₂]; omega

/-! ### Part 1: `HasUsefulNonregCycle` implies `dnreg_G ∈ Ω(n)` for unambiguous grammars -/

/-- If an unambiguous grammar `G` has a useful non-regular cycle, then `dnreg_G ∈ Ω(n)`. -/
theorem isBigOmega_id_of_hasUsefulNonregCycle {T : Type*} [Finite T]
    {G : ContextFreeGrammar T} (hU : IsUnambiguous G) (hcyc : HasUsefulNonregCycle G) :
    IsBigOmega (dnregGrammar G) id := by
  rcases hcyc with ⟨A, r, hreachA, hpr, rfl, hnr, B, hB, hreachBA⟩
  rcases exists_plug_of_prodDepReach hreachA with ⟨fRoot, x, y, cRoot, hfRoot⟩
  rcases exists_plug_of_prodRule hpr hB with ⟨fStep, u₁, v₁, cStep, hcStep, hfStep⟩
  rcases exists_plug_of_prodDepReach hreachBA with ⟨fBack, u₂, v₂, cBack, hfBack⟩
  have hBprod : IsProductive G B := hpr.2 B hB
  rcases isProductive_iff_nonempty_parseTree.mp hBprod with ⟨tB0⟩
  let tBase : ParseTree G (.nonterminal r.input) := fStep tB0
  let step : ParseTree G (.nonterminal r.input) → ParseTree G (.nonterminal r.input) :=
    fStep ∘ fBack
  let u : List T := u₁ ++ u₂
  let v : List T := v₂ ++ v₁
  let cCyc : ℕ := cStep + cBack
  have hcCyc_pos : 1 ≤ cCyc := by
    simp only [hnr, ↓reduceIte] at hcStep; dsimp only [cCyc]; omega
  have hstep : ∀ t : ParseTree G (.nonterminal r.input),
      (step t).yield = u ++ t.yield ++ v ∧ (step t).nonregCount = cCyc + t.nonregCount := by
    intro t
    rcases hfBack t with ⟨hy₂, hc₂⟩
    rcases hfStep (fBack t) with ⟨hy₁, hc₁⟩
    refine ⟨?_, ?_⟩
    · simp only [step, Function.comp_apply, hy₁, hy₂, u, v, List.append_assoc]
    · simp only [step, Function.comp_apply, hc₁, hc₂, cCyc]; omega
  let iterTree : ℕ → ParseTree G (.nonterminal r.input) :=
    fun k ↦ step^[k] tBase
  have hiter_zero : iterTree 0 = tBase := rfl
  have hiter_succ : ∀ k, iterTree (k + 1) = step (iterTree k) := fun k ↦
    Function.iterate_succ_apply' step k tBase
  have hiter_len : ∀ k, (iterTree k).yield.length =
      tBase.yield.length + k * (u.length + v.length) := by
    intro k
    induction k with
    | zero => simp [hiter_zero]
    | succ k ih =>
      rw [hiter_succ, (hstep (iterTree k)).1, List.length_append, List.length_append, ih]
      ring
  have hiter_cnt : ∀ k, (iterTree k).nonregCount = k * cCyc + tBase.nonregCount := by
    intro k
    induction k with
    | zero => simp [hiter_zero]
    | succ k ih =>
      rw [hiter_succ, (hstep (iterTree k)).2, ih]
      ring
  have huv_pos : 1 ≤ u.length + v.length := by
    by_contra h0
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy01 : (fRoot (iterTree 0)).yield = (fRoot (iterTree 1)).yield := by
      have h0y := (hfRoot (iterTree 0)).1
      have h1y := (hfRoot (iterTree 1)).1
      have hs0 := (hstep (iterTree 0)).1
      simp only [hu0, hv0, List.nil_append, List.append_nil] at hs0
      rw [h0y, h1y, hiter_succ 0, hs0]
    have heq : fRoot (iterTree 0) = fRoot (iterTree 1) :=
      hU (fRoot (iterTree 0)).yield (fRoot (iterTree 0)) (fRoot (iterTree 1)) rfl hy01.symm
    have hcnt := congrArg ParseTree.nonregCount heq
    rw [(hfRoot (iterTree 0)).2, (hfRoot (iterTree 1)).2, hiter_cnt 0, hiter_cnt 1] at hcnt
    omega
  let baseLen : ℕ := x.length + tBase.yield.length + y.length
  let C : ℕ := baseLen + (u.length + v.length) + 1
  rw [isBigOmega_iff]
  refine ⟨C, by dsimp only [C]; omega, fun N ↦ ?_⟩
  let k : ℕ := max N 1
  let tk : ParseTree G (.nonterminal G.initial) := fRoot (iterTree k)
  have hlen : tk.yield.length = baseLen + k * (u.length + v.length) := by
    have hy := (hfRoot (iterTree k)).1
    rw [hy, List.length_append, List.length_append, hiter_len k]
    dsimp only [baseLen]; omega
  have hcnt : k ≤ tk.nonregCount := by
    have hc := (hfRoot (iterTree k)).2
    rw [hc, hiter_cnt k]
    have hk1 : k * 1 ≤ k * cCyc := Nat.mul_le_mul_left k hcCyc_pos
    omega
  have hne : tk.yield ≠ [] := by
    intro hnil
    have h0 : tk.yield.length = 0 := by simp [hnil]
    have hk1 : 1 ≤ k := le_max_right N 1
    have hmul : 1 * 1 ≤ k * (u.length + v.length) := Nat.mul_le_mul hk1 huv_pos
    omega
  have hdn : k ≤ dnregGrammar G tk.yield.length := by
    have h1 := dnregWord_eq_of_unambiguous hU tk
    have h2 := dnregWord_le_dnregGrammar G hne
    omega
  refine ⟨tk.yield.length, ?_, ?_, ?_⟩
  · have hkN : N ≤ k := le_max_left N 1
    have hmul : k * 1 ≤ k * (u.length + v.length) := Nat.mul_le_mul_left k huv_pos
    omega
  · simp only [id_eq]
    have hk1 : 1 ≤ k := le_max_right N 1
    have hmul : 1 * 1 ≤ k * (u.length + v.length) := Nat.mul_le_mul hk1 huv_pos
    omega
  · simp only [id_eq]
    have hk1 : 1 ≤ k := le_max_right N 1
    have hb : baseLen ≤ baseLen * k := Nat.le_mul_of_pos_right baseLen hk1
    have hlen_le : tk.yield.length ≤ C * k := by
      rw [hlen]
      dsimp only [C]
      nlinarith
    exact le_trans hlen_le (Nat.mul_le_mul_left C hdn)

/-! ### Part 2: `¬ HasUsefulNonregCycle` implies `dnreg_G ∈ O(1)` for every CFG -/

private def IsNonregAnc {T : Type*} (G : ContextFreeGrammar T) (X A : G.NT) : Prop :=
  ProdDepReach G G.initial X ∧
  ∃ r : ContextFreeRule T G.NT, IsProdRule G r ∧ r.input = X ∧ ¬ IsRegularRule r ∧
    ∃ B : G.NT, Symbol.nonterminal B ∈ r.output ∧ ProdDepReach G B A

private lemma isNonregAnc_trans_step {T : Type*} {G : ContextFreeGrammar T} {X A B : G.NT}
    (hXA : IsNonregAnc G X A) (hAB : ProdDepStep G A B) : IsNonregAnc G X B := by
  rcases hXA with ⟨hinit, r, hpr, rfl, hnr, C, hC, hCA⟩
  exact ⟨hinit, r, hpr, rfl, hnr, C, hC, hCA.tail hAB⟩

private lemma parseTree_all_prod {T : Type*} {G : ContextFreeGrammar T} :
    ∀ (sz : ℕ),
      (∀ {s : Symbol T G.NT} (t : ParseTree G s), t.size ≤ sz →
        match s with
        | .terminal _ => True
        | .nonterminal A => IsProductive G A) ∧
      (∀ {ss : List (Symbol T G.NT)} (f : ParseForest G ss), f.size ≤ sz →
        ∀ B, Symbol.nonterminal B ∈ ss → IsProductive G B) := by
  intro sz
  induction sz with
  | zero =>
    refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
    · match t, hs with | .leaf _, hs | .node _ _ _, hs => simp at hs
    · match f, hs with
      | .nil, _ => intro _ h; cases h
      | .cons _ _, hs => simp at hs
  | succ sz' ih =>
    refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
    · match t with
      | .leaf _ => trivial
      | .node r hr ch =>
        exact ⟨(ParseTree.node r hr ch).yield, (ParseTree.node r hr ch).toCFGDeriv.to_derives⟩
    · match f, hs with
      | .nil, _ => intro _ h; cases h
      | .cons h tl, hs =>
        simp only [ParseForest.size_cons] at hs
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact ih.1 h (by omega)
        · exact ih.2 tl (by omega) B hB'

private def nonregDepthBound (R : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 1 + R * nonregDepthBound R d

private lemma parseForest_nonregCount_terminal {T : Type*} {G : ContextFreeGrammar T}
    {w : List T} (f : ParseForest G (w.map Symbol.terminal)) :
    f.nonregCount = 0 :=
  f.toCFGDeriv.map_terminal_inv.2

/-- If `G` has no useful non-regular cycle, then every parse tree rooted at `G.initial` uses a
uniformly bounded number of non-regular rules. -/
theorem parseTree_nonregCount_le_of_not_hasUsefulNonregCycle {T : Type*}
    {G : ContextFreeGrammar T} (hno : ¬ HasUsefulNonregCycle G) :
    ∃ C : ℕ, ∀ t : ParseTree G (.nonterminal G.initial), t.nonregCount ≤ C := by
  classical
  let R : ℕ := 1 + G.rules.sup (fun r ↦ r.output.length)
  let Nset : Finset G.NT := activeNTs G
  have hmain : ∀ (sz : ℕ),
      (∀ {s : Symbol T G.NT} (t : ParseTree G s), t.size ≤ sz →
        ∀ (V : Finset G.NT), V ⊆ Nset →
          (match s with
          | .terminal _ => True
          | .nonterminal A => ProdDepReach G G.initial A ∧ ∀ X ∈ V, IsNonregAnc G X A) →
          t.nonregCount ≤ nonregDepthBound R (Nset.card - V.card)) ∧
      (∀ {ss : List (Symbol T G.NT)} (f : ParseForest G ss), f.size ≤ sz →
        ∀ (V : Finset G.NT), V ⊆ Nset →
          (∀ A, Symbol.nonterminal A ∈ ss →
            ProdDepReach G G.initial A ∧ ∀ X ∈ V, IsNonregAnc G X A) →
          f.nonregCount ≤ ss.length * nonregDepthBound R (Nset.card - V.card)) := by
    intro sz
    induction sz with
    | zero =>
      refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
      · match t, hs with | .leaf _, hs | .node _ _ _, hs => simp at hs
      · match f, hs with
        | .nil, _ => intro _ _ _; simp
        | .cons _ _, hs => simp at hs
    | succ sz' ih =>
      refine ⟨fun t hs V hVsub hinv ↦ ?_, fun f hs V hVsub hinv ↦ ?_⟩
      · match t, hs, hinv with
        | .leaf _, _, _ => simp
        | .node r hr ch, hs, ⟨hreach, hanc⟩ =>
          have hpr : IsProdRule G r := ⟨hr, (parseTree_all_prod ch.size).2 ch le_rfl⟩
          have hr_len : r.output.length ≤ R := by
            have hsup := Finset.le_sup (f := fun r' : ContextFreeRule T G.NT ↦ r'.output.length) hr
            dsimp only [R]; omega
          by_cases hreg : IsRegularRule r
          · simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte, zero_add]
            rcases (isRegularRule_iff r).mp hreg with ⟨w, hw⟩ | ⟨w, B, hw⟩
            · let ch' : ParseForest G (w.map Symbol.terminal) := hw ▸ ch
              have hch' := parseForest_cast_props_u hw ch
              rw [← hch'.2.1, parseForest_nonregCount_terminal ch']
              exact Nat.zero_le _
            · let ch' : ParseForest G (w.map Symbol.terminal ++ [Symbol.nonterminal B]) := hw ▸ ch
              have hch' := parseForest_cast_props_u hw ch
              let sp := ParseForest.split (w.map Symbol.terminal) ch'
              have hsp_eq : sp.1.append sp.2 = ch' := ParseForest.append_split _ _
              match hsp2 : sp.2 with
              | .cons tB .nil =>
                have hcnt : ch.nonregCount = tB.nonregCount := by
                  have hsp_c := congrArg ParseForest.nonregCount hsp_eq
                  rw [← hch'.2.1]
                  change ch'.nonregCount = tB.nonregCount
                  rw [← hsp_c, ParseForest.nonregCount_append,
                    parseForest_nonregCount_terminal sp.1, zero_add, hsp2,
                    ParseForest.nonregCount_cons, ParseForest.nonregCount_nil, add_zero]
                have htB_sz : tB.size ≤ sz' := by
                  have hsz := ParseForest.size_append sp.1 sp.2
                  rw [hsp_eq, hch'.2.2, hsp2, ParseForest.size_cons, ParseForest.size_nil] at hsz
                  simp only [ParseTree.size_node] at hs; omega
                have hBmem : Symbol.nonterminal B ∈ r.output := by rw [hw]; simp
                have hstepB : ProdDepStep G r.input B := ⟨r, hpr, rfl, hBmem⟩
                rw [hcnt]
                exact ih.1 tB htB_sz V hVsub
                  ⟨hreach.tail hstepB, fun X hX ↦ isNonregAnc_trans_step (hanc X hX) hstepB⟩
          · simp only [ParseTree.nonregCount_node, hreg, ↓reduceIte]
            have hnotmem : r.input ∉ V := by
              intro hmem
              rcases hanc r.input hmem with ⟨hinit, r', hpr', hrin, hnr', B', hB', hBA'⟩
              exact hno ⟨r.input, r', hinit, hpr', hrin, hnr', B', hB', hBA'⟩
            have hinN : r.input ∈ Nset := input_mem_activeNTs hr
            let V' : Finset G.NT := insert r.input V
            have hV'sub : V' ⊆ Nset := Finset.insert_subset hinN hVsub
            have hV'card : V'.card = V.card + 1 := Finset.card_insert_of_notMem hnotmem
            have hV'le : V'.card ≤ Nset.card := Finset.card_le_card hV'sub
            have hd_eq : Nset.card - V.card = (Nset.card - V'.card) + 1 := by omega
            have hch_inv : ∀ B, Symbol.nonterminal B ∈ r.output →
                ProdDepReach G G.initial B ∧ ∀ X ∈ V', IsNonregAnc G X B := by
              intro B hB
              have hstepB : ProdDepStep G r.input B := ⟨r, hpr, rfl, hB⟩
              refine ⟨hreach.tail hstepB, fun X hX ↦ ?_⟩
              rcases Finset.mem_insert.mp hX with rfl | hXV
              · exact ⟨hreach, r, hpr, rfl, hreg, B, hB, Relation.ReflTransGen.refl⟩
              · exact isNonregAnc_trans_step (hanc X hXV) hstepB
            have hch_le := ih.2 ch (by simp only [ParseTree.size_node] at hs; omega)
              V' hV'sub hch_inv
            rw [hd_eq, nonregDepthBound]
            have hmul : r.output.length * nonregDepthBound R (Nset.card - V'.card) ≤
                R * nonregDepthBound R (Nset.card - V'.card) := Nat.mul_le_mul_right _ hr_len
            omega
      · match f, hs, hinv with
        | .nil, _, _ => simp
        | @ParseForest.cons _ _ s ss' h tl, hs, hinv =>
          simp only [ParseForest.size_cons] at hs
          simp only [ParseForest.nonregCount_cons, List.length_cons]
          have h1 : h.nonregCount ≤ nonregDepthBound R (Nset.card - V.card) := by
            refine ih.1 h (by omega) V hVsub ?_
            cases s with
            | terminal _ => trivial
            | nonterminal A => exact hinv A List.mem_cons_self
          have h2 : tl.nonregCount ≤ ss'.length * nonregDepthBound R (Nset.card - V.card) :=
            ih.2 tl (by omega) V hVsub fun A hA ↦ hinv A (List.mem_cons_of_mem _ hA)
          rw [Nat.add_mul, Nat.one_mul]
          omega
  refine ⟨nonregDepthBound R Nset.card, fun t ↦ ?_⟩
  have h0 := (hmain t.size).1 t le_rfl ∅ (Finset.empty_subset _)
    ⟨Relation.ReflTransGen.refl, fun X hX ↦ by cases hX⟩
  simpa using h0

/-- If `G` has no useful non-regular cycle, then `dnreg_G ∈ O(1)`. -/
theorem isBigO_one_of_not_hasUsefulNonregCycle {T : Type*} [Finite T]
    {G : ContextFreeGrammar T} (hno : ¬ HasUsefulNonregCycle G) :
    IsBigO (dnregGrammar G) (fun _ ↦ 1) := by
  rcases parseTree_nonregCount_le_of_not_hasUsefulNonregCycle hno with ⟨C, hC⟩
  rw [isBigO_const_one_iff]
  refine ⟨C, fun n ↦ ?_⟩
  rw [dnregGrammar_le_iff]
  intro w _ _
  by_cases hw : w ∈ G.language
  · rcases derives_iff_exists_cfgDeriv.mp hw with ⟨k, hd⟩
    rcases cfgDeriv_iff_exists_parseTree.mp hd with ⟨t, hy, _⟩
    have hle := dnregWord_le_of_deriv G (hy ▸ t.toCFGDeriv)
    exact le_trans hle (hC t)
  · rw [dnregWord_eq_zero_of_not_mem G hw]
    exact Nat.zero_le C

/-- Exact characterization for unambiguous CFGs: `dnreg_G ∈ O(1)` iff `G` has no useful
non-regular cycle. -/
theorem isBigO_one_iff_not_hasUsefulNonregCycle {T : Type*} [Finite T]
    {G : ContextFreeGrammar T} (hU : IsUnambiguous G) :
    IsBigO (dnregGrammar G) (fun _ ↦ 1) ↔ ¬ HasUsefulNonregCycle G :=
  ⟨fun hbigO hcyc ↦ (isBigOmega_id_of_hasUsefulNonregCycle hU hcyc).not_isBigO_one hbigO,
    isBigO_one_of_not_hasUsefulNonregCycle⟩

/-! ### Theorem `theorem5` (`main.tex:248-251`) -/

/-- **Theorem `theorem5` (`main.tex:248-251`)**: Every unambiguous context-free grammar `G`
generating a non-regular language satisfies `dnreg_G(n) ∈ Ω(n)`. -/
theorem dnreg_bigOmega_of_unambiguous_not_regular {T : Type*} [Finite T]
    (G : ContextFreeGrammar T) (hU : IsUnambiguous G) (hNR : ¬ G.language.IsRegular) :
    IsBigOmega (dnregGrammar G) id := by
  have hnotO1 : ¬ IsBigO (dnregGrammar G) (fun _ ↦ 1) := by
    intro hO1
    have hmem : G.language ∈ DNREG (T := T) (fun _ ↦ 1) := mem_dnreg_iff.mpr ⟨G, rfl, hO1⟩
    rw [dnreg_one_eq_reg] at hmem
    exact hNR hmem
  have hcyc : HasUsefulNonregCycle G := by
    by_contra hno
    exact hnotO1 (isBigO_one_of_not_hasUsefulNonregCycle hno)
  exact isBigOmega_id_of_hasUsefulNonregCycle hU hcyc

/-! ### Decidability of `dnreg_G ∈ O(1)` for unambiguous CFGs (`main.tex:227-230`) -/

private def isRightLinearRawU : List (Bool × ℕ) → Bool
  | [] => true
  | [(true, _)] => true
  | (false, _) :: rest => isRightLinearRawU rest
  | (true, _) :: _ :: _ => false

private lemma isRightLinearRawU_encodeSym_iff {numT numNT : ℕ}
    (l : List (Symbol (Fin numT) (Fin (numNT + 1)))) :
    isRightLinearRawU (l.map FinCFG.encodeSym) = true ↔
      (∃ w : List (Fin numT), l = w.map Symbol.terminal) ∨
      (∃ (w : List (Fin numT)) (B : Fin (numNT + 1)),
        l = w.map Symbol.terminal ++ [Symbol.nonterminal B]) := by
  induction l with
  | nil => exact ⟨fun _ ↦ Or.inl ⟨[], rfl⟩, fun _ ↦ rfl⟩
  | cons s rest ih =>
    cases s with
    | terminal a =>
      simp only [List.map_cons, FinCFG.encodeSym_terminal, isRightLinearRawU, ih]
      constructor
      · rintro (⟨w, rfl⟩ | ⟨w, B, rfl⟩)
        · exact Or.inl ⟨a :: w, rfl⟩
        · exact Or.inr ⟨a :: w, B, rfl⟩
      · rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
        · cases w with
          | nil => simp at hw
          | cons b ws => simp only [List.map_cons, List.cons.injEq] at hw; exact Or.inl ⟨ws, hw.2⟩
        · cases w with
          | nil => simp at hw
          | cons b ws =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hw
            exact Or.inr ⟨ws, B, hw.2⟩
    | nonterminal A =>
      cases rest with
      | nil => exact ⟨fun _ ↦ Or.inr ⟨[], A, rfl⟩, fun _ ↦ rfl⟩
      | cons s₂ rest₂ =>
        simp only [List.map_cons, FinCFG.encodeSym_nonterminal, isRightLinearRawU,
          Bool.false_eq_true, false_iff]
        rintro (⟨w, hw⟩ | ⟨w, B, hw⟩)
        · cases w <;> simp at hw
        · cases w <;> simp at hw

private lemma isRightLinearRawU_eq_true_iff {numT numNT : ℕ}
    (r : ContextFreeRule (Fin numT) (Fin (numNT + 1))) :
    isRightLinearRawU (FinCFG.encodeRule r).2 = true ↔ IsRegularRule r := by
  simp only [FinCFG.encodeRule_eq, isRightLinearRawU_encodeSym_iff]
  exact (isRegularRule_iff r).symm

/-- One fixpoint step computing productive nonterminals of a raw `FinCFG`. -/
def cfgProdStep (numT numNT : ℕ) (rules : List (ℕ × List (Bool × ℕ)))
    (prod : List ℕ) : List ℕ :=
  prod ++ (rules.filter fun r ↦
    FinCFG.validRule numT numNT r &&
    r.2.all fun s ↦ !s.1 || decide (s.2 ∈ prod)).map Prod.fst

/-- `k`-step fixpoint iteration computing productive nonterminals of a raw `FinCFG`. -/
def cfgProdIter (numT numNT : ℕ) (rules : List (ℕ × List (Bool × ℕ))) : ℕ → List ℕ
  | 0 => []
  | k + 1 => cfgProdStep numT numNT rules (cfgProdIter numT numNT rules k)

/-- Productive dependency edges extracted from valid productive rules of a raw `FinCFG`. -/
def cfgProdEdges (numT numNT : ℕ) (rules : List (ℕ × List (Bool × ℕ)))
    (prod : List ℕ) : List (ℕ × ℕ) :=
  (rules.filter fun r ↦
    FinCFG.validRule numT numNT r &&
    r.2.all fun s ↦ !s.1 || decide (s.2 ∈ prod)).flatMap fun r ↦
    r.2.flatMap fun s ↦ if s.1 then [(r.1, s.2)] else []

/-- Effective Boolean decider checking whether `G.toCFG` has no useful non-regular cycle
(`main.tex:227-230`). -/
def decNoUsefulNonregCycle (G : FinCFG) : Bool :=
  let prod := cfgProdIter G.numT G.numNT G.rules (G.numNT + 1)
  let prodRules := G.rules.filter fun r ↦
    FinCFG.validRule G.numT G.numNT r &&
    r.2.all fun s ↦ !s.1 || decide (s.2 ∈ prod)
  let edges := cfgProdEdges G.numT G.numNT G.rules prod
  let acc := listReachable edges [G.initial % (G.numNT + 1)] (G.numNT + 1)
  !(prodRules.any fun r ↦
    decide (r.1 ∈ acc) && !isRightLinearRawU r.2 &&
    r.2.any fun s ↦ s.1 && decide (r.1 ∈ listReachable edges [s.2] (G.numNT + 1)))

private lemma mem_cfgProdIter_mono (numT numNT : ℕ) (rules : List (ℕ × List (Bool × ℕ)))
    {k₁ k₂ x : ℕ} (hle : k₁ ≤ k₂) (hx : x ∈ cfgProdIter numT numNT rules k₁) :
    x ∈ cfgProdIter numT numNT rules k₂ := by
  induction hle with
  | refl => exact hx
  | step _ ih => simp [cfgProdIter, cfgProdStep, ih]

private lemma cfgProdIter_lt (G : FinCFG) :
    ∀ k x, x ∈ cfgProdIter G.numT G.numNT G.rules k → x < G.numNT + 1 := by
  intro k
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro x hx
    simp only [cfgProdIter, cfgProdStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true] at hx
    rcases hx with hx | ⟨r, ⟨_, hval, _⟩, rfl⟩
    · exact ih x hx
    · rcases (FinCFG.validRule_iff_exists_decode r).mp hval with ⟨r', rfl⟩
      exact r'.input.isLt

private lemma cfgProdIter_sound (G : FinCFG) :
    ∀ k (A : Fin (G.numNT + 1)),
      A.val ∈ cfgProdIter G.numT G.numNT G.rules k → IsProductive G.toCFG A := by
  intro k
  induction k with
  | zero => intro _ h; cases h
  | succ k ih =>
    intro A hA
    simp only [cfgProdIter, cfgProdStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hA
    rcases hA with hA | ⟨rawR, ⟨hmem, hval, hall⟩, hfst⟩
    · exact ih A hA
    · rcases (FinCFG.validRule_iff_exists_decode rawR).mp hval with ⟨r0, rfl⟩
      let r : ContextFreeRule (Fin G.numT) G.toCFG.NT := r0
      have hr_mem : r ∈ G.toCFG.rules := (G.mem_toCFG_rules_iff r).mpr hmem
      have hA_eq : r.input = A := Fin.ext hfst
      have hprod_rhs : ∀ B : G.toCFG.NT, Symbol.nonterminal B ∈ r.output →
          IsProductive G.toCFG B := by
        intro B hB
        have h1 := hall (FinCFG.encodeSym (.nonterminal B))
          (List.mem_map_of_mem (f := FinCFG.encodeSym) hB)
        simp only [FinCFG.encodeSym_nonterminal_toCFG, Bool.true_eq_false, false_or] at h1
        exact ih B h1
      rcases exists_parseForest_of_prod r.output hprod_rhs with ⟨ch⟩
      rw [← hA_eq]
      exact isProductive_iff_nonempty_parseTree.mpr ⟨.node r hr_mem ch⟩

private lemma cfgProdIter_complete (G : FinCFG) (A : G.toCFG.NT)
    (h : IsProductive G.toCFG A) :
    A.val ∈ cfgProdIter G.numT G.numNT G.rules (G.numNT + 1) := by
  classical
  let N := G.numNT + 1
  let S : ℕ → Finset ℕ := fun k ↦ (cfgProdIter G.numT G.numNT G.rules k).toFinset
  have hS_sub : ∀ k, S k ⊆ Finset.range N := fun k x hx ↦
    Finset.mem_range.mpr (cfgProdIter_lt G k x (List.mem_toFinset.mp hx))
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := fun k x hx ↦
    List.mem_toFinset.mpr
      (mem_cfgProdIter_mono G.numT G.numNT G.rules (Nat.le_succ k) (List.mem_toFinset.mp hx))
  have hex_fix : ∃ k ≤ N, S (k + 1) = S k := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ N + 1, k ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : (S k).card < (S (k + 1)).card :=
          Finset.card_lt_card (lt_of_le_of_ne (hS_mono k) (Ne.symm (hno k (by omega))))
        have := ih (by omega); omega
    have h1 := hcard (N + 1) le_rfl
    have h2 : (S (N + 1)).card ≤ (Finset.range N).card := Finset.card_le_card (hS_sub (N + 1))
    rw [Finset.card_range] at h2; omega
  rcases hex_fix with ⟨k₀, hk₀, hfix⟩
  have hclosed : ∀ r ∈ G.toCFG.rules,
      (∀ B : G.toCFG.NT, Symbol.nonterminal B ∈ r.output → B.val ∈ S k₀) → r.input.val ∈ S k₀ := by
    intro r hr hB
    rw [← hfix, List.mem_toFinset]
    simp only [cfgProdIter, cfgProdStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    right
    refine ⟨FinCFG.encodeRule r, ⟨(G.mem_toCFG_rules_iff r).mp hr,
      (FinCFG.validRule_iff_exists_decode _).mpr ⟨r, rfl⟩, ?_⟩, rfl⟩
    intro p hp
    rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
    cases s with
    | terminal _ => left; rfl
    | nonterminal B => right; exact List.mem_toFinset.mp (hB B hs)
  have htree : ∀ (sz : ℕ),
      (∀ {s : Symbol (Fin G.numT) G.toCFG.NT} (t : ParseTree G.toCFG s), t.size ≤ sz →
        match s with
        | .terminal _ => True
        | .nonterminal X => X.val ∈ S k₀) ∧
      (∀ {ss : List (Symbol (Fin G.numT) G.toCFG.NT)} (f : ParseForest G.toCFG ss), f.size ≤ sz →
        ∀ B : G.toCFG.NT, Symbol.nonterminal B ∈ ss → B.val ∈ S k₀) := by
    intro sz
    induction sz with
    | zero =>
      refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
      · match t, hs with | .leaf _, hs | .node _ _ _, hs => simp at hs
      · match f, hs with
        | .nil, _ => intro _ hB; cases hB
        | .cons _ _, hs => simp at hs
    | succ sz' ih =>
      refine ⟨fun t hs ↦ ?_, fun f hs ↦ ?_⟩
      · match t, hs with
        | .leaf _, _ => trivial
        | .node r hr ch, hs =>
          simp only [ParseTree.size_node] at hs
          exact hclosed r hr (ih.2 ch (by omega))
      · match f, hs with
        | .nil, _ => intro _ hB; cases hB
        | .cons hd tl, hs =>
          simp only [ParseForest.size_cons] at hs
          intro B hB
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact ih.1 hd (by omega)
          · exact ih.2 tl (by omega) B hB'
  rcases isProductive_iff_nonempty_parseTree.mp h with ⟨t⟩
  exact mem_cfgProdIter_mono G.numT G.numNT G.rules hk₀
    (List.mem_toFinset.mp ((htree t.size).1 t le_rfl))

private lemma mem_cfgProdIter_iff (G : FinCFG) (A : G.toCFG.NT) :
    A.val ∈ cfgProdIter G.numT G.numNT G.rules (G.numNT + 1) ↔ IsProductive G.toCFG A :=
  ⟨cfgProdIter_sound G (G.numNT + 1) A, cfgProdIter_complete G A⟩

private lemma mem_cfgProdEdges_iff (G : FinCFG) (e : ℕ × ℕ) :
    e ∈ cfgProdEdges G.numT G.numNT G.rules
        (cfgProdIter G.numT G.numNT G.rules (G.numNT + 1)) ↔
      ∃ (A B : G.toCFG.NT), e = (A.val, B.val) ∧ ProdDepStep G.toCFG A B := by
  let prod := cfgProdIter G.numT G.numNT G.rules (G.numNT + 1)
  simp only [cfgProdEdges, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨rawR, ⟨hmem, hval, hall⟩, s, hs, hite⟩
    cases s with
    | mk b x =>
      cases b with
      | false => simp at hite
      | true =>
        simp only [↓reduceIte, List.mem_singleton] at hite
        rcases (FinCFG.validRule_iff_exists_decode rawR).mp hval with ⟨r0, rfl⟩
        let r : ContextFreeRule (Fin G.numT) G.toCFG.NT := r0
        have hr_mem : r ∈ G.toCFG.rules := (G.mem_toCFG_rules_iff r).mpr hmem
        have hpr : IsProdRule G.toCFG r := by
          refine ⟨hr_mem, fun B hB ↦ ?_⟩
          have h1 := hall (FinCFG.encodeSym (.nonterminal B))
            (List.mem_map_of_mem (f := FinCFG.encodeSym) hB)
          simp only [FinCFG.encodeSym_nonterminal_toCFG, Bool.true_eq_false, false_or] at h1
          exact (mem_cfgProdIter_iff G B).mp h1
        rcases List.mem_map.mp hs with ⟨sym, hsym, heq⟩
        cases sym with
        | terminal _ => simp [FinCFG.encodeSym_terminal] at heq
        | nonterminal B =>
          simp only [FinCFG.encodeSym_nonterminal, Prod.mk.injEq, true_and] at heq
          subst heq
          exact ⟨r.input, B, hite, ⟨r, hpr, rfl, hsym⟩⟩
  · rintro ⟨A, B, rfl, r, hpr, rfl, hB⟩
    refine ⟨FinCFG.encodeRule r, ⟨(G.mem_toCFG_rules_iff r).mp hpr.1,
      (FinCFG.validRule_iff_exists_decode _).mpr ⟨r, rfl⟩, ?_⟩,
      FinCFG.encodeSym (.nonterminal B), List.mem_map_of_mem (f := FinCFG.encodeSym) hB, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨sym, hsym, rfl⟩
      cases sym with
      | terminal _ => left; rfl
      | nonterminal C => right; exact (mem_cfgProdIter_iff G C).mpr (hpr.2 C hsym)
    · simp [FinCFG.encodeRule_toCFG, FinCFG.encodeSym_nonterminal_toCFG]

private lemma prodDepReach_iff_mem_listReachable (G : FinCFG) (A B : G.toCFG.NT) :
    ProdDepReach G.toCFG A B ↔
      B.val ∈ listReachable
        (cfgProdEdges G.numT G.numNT G.rules
          (cfgProdIter G.numT G.numNT G.rules (G.numNT + 1)))
        [A.val] (G.numNT + 1) := by
  let edges := cfgProdEdges G.numT G.numNT G.rules
    (cfgProdIter G.numT G.numNT G.rules (G.numNT + 1))
  have hedges_lt : ∀ e ∈ edges, e.1 < G.numNT + 1 ∧ e.2 < G.numNT + 1 := by
    intro e he
    rcases (mem_cfgProdEdges_iff G e).mp he with ⟨X, Y, rfl, _⟩
    exact ⟨X.isLt, Y.isLt⟩
  constructor
  · intro h
    have hrtg : Relation.ReflTransGen (fun u v ↦ (u, v) ∈ edges) A.val B.val := by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail C D _ hCD ih =>
        exact ih.tail ((mem_cfgProdEdges_iff G (C.val, D.val)).mpr ⟨C, D, rfl, hCD⟩)
    exact mem_listReachable_bound edges [A.val] (G.numNT + 1)
      (fun s hs ↦ by simp only [List.mem_singleton] at hs; subst hs; exact A.isLt)
      hedges_lt List.mem_cons_self hrtg
  · intro hmem
    rcases mem_listReachable_imp_reflTransGen edges [A.val] (G.numNT + 1) B.val hmem with
      ⟨s, hs, hrtg⟩
    simp only [List.mem_singleton] at hs
    subst hs
    have hgen : ∀ (x y : ℕ), Relation.ReflTransGen (fun u v ↦ (u, v) ∈ edges) x y →
        ∀ (hx : x < G.numNT + 1) (hy : y < G.numNT + 1),
          ProdDepReach G.toCFG (⟨x, hx⟩ : Fin (G.numNT + 1)) (⟨y, hy⟩ : Fin (G.numNT + 1)) := by
      intro x y hpath
      induction hpath with
      | refl => intro hx hy; exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        intro hx hz
        have hlt := hedges_lt (y, z) hyz
        rcases (mem_cfgProdEdges_iff G (y, z)).mp hyz with ⟨Y, Z, hYZ, hstep⟩
        simp only [Prod.mk.injEq] at hYZ
        have hY : Y = ⟨y, hlt.1⟩ := Fin.ext hYZ.1.symm
        have hZ : Z = ⟨z, hz⟩ := Fin.ext hYZ.2.symm
        subst hY; subst hZ
        exact (ih hx hlt.1).tail hstep
    exact hgen A.val B.val hrtg A.isLt B.isLt

/-- Exact semantic correctness of `decNoUsefulNonregCycle`. -/
theorem decNoUsefulNonregCycle_eq_true_iff (G : FinCFG) :
    decNoUsefulNonregCycle G = true ↔ ¬ HasUsefulNonregCycle G.toCFG := by
  let prod := cfgProdIter G.numT G.numNT G.rules (G.numNT + 1)
  let edges := cfgProdEdges G.numT G.numNT G.rules prod
  let acc := listReachable edges [G.initial % (G.numNT + 1)] (G.numNT + 1)
  have hinit_val : G.toCFG.initial.val = G.initial % (G.numNT + 1) := rfl
  unfold decNoUsefulNonregCycle
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  apply not_congr
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨rawR, ⟨hmem, hval, hall⟩, ⟨hacc, hnr_raw⟩, s, hs, hs1, hback⟩
    rcases (FinCFG.validRule_iff_exists_decode rawR).mp hval with ⟨r0, rfl⟩
    let r : ContextFreeRule (Fin G.numT) G.toCFG.NT := r0
    have hr_mem : r ∈ G.toCFG.rules := (G.mem_toCFG_rules_iff r).mpr hmem
    have hpr : IsProdRule G.toCFG r := by
      refine ⟨hr_mem, fun B hB ↦ ?_⟩
      have h1 := hall (FinCFG.encodeSym (.nonterminal B))
        (List.mem_map_of_mem (f := FinCFG.encodeSym) hB)
      simp only [FinCFG.encodeSym_nonterminal_toCFG, Bool.true_eq_false, false_or] at h1
      exact (mem_cfgProdIter_iff G B).mp h1
    have hreachA : ProdDepReach G.toCFG G.toCFG.initial r.input :=
      (prodDepReach_iff_mem_listReachable G G.toCFG.initial r.input).mpr hacc
    have hnr : ¬ IsRegularRule r := by
      intro hreg
      have h1 := (isRightLinearRawU_eq_true_iff r).mpr hreg
      rw [hnr_raw] at h1; exact Bool.false_ne_true h1
    rcases List.mem_map.mp hs with ⟨sym, hsym, rfl⟩
    cases sym with
    | terminal _ => simp [FinCFG.encodeSym_terminal] at hs1
    | nonterminal B =>
      have hreachBA : ProdDepReach G.toCFG B r.input :=
        (prodDepReach_iff_mem_listReachable G B r.input).mpr hback
      exact ⟨r.input, r, hreachA, hpr, rfl, hnr, B, hsym, hreachBA⟩
  · rintro ⟨A, r, hreachA, hpr, rfl, hnr, B, hB, hreachBA⟩
    refine ⟨FinCFG.encodeRule r, ⟨(G.mem_toCFG_rules_iff r).mp hpr.1,
      (FinCFG.validRule_iff_exists_decode _).mpr ⟨r, rfl⟩, ?_⟩, ⟨?_, ?_⟩,
      FinCFG.encodeSym (.nonterminal B), List.mem_map_of_mem (f := FinCFG.encodeSym) hB, rfl, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨sym, hsym, rfl⟩
      cases sym with
      | terminal _ => left; rfl
      | nonterminal C => right; exact (mem_cfgProdIter_iff G C).mpr (hpr.2 C hsym)
    · exact (prodDepReach_iff_mem_listReachable G G.toCFG.initial r.input).mp hreachA
    · rw [Bool.eq_false_iff]; intro hreg; exact hnr ((isRightLinearRawU_eq_true_iff r).mp hreg)
    · exact (prodDepReach_iff_mem_listReachable G B r.input).mp hreachBA

/-! ### Primitive recursiveness of `decNoUsefulNonregCycle` -/

private lemma primrec_isRightLinearRawU : Primrec isRightLinearRawU := by
  let stepFn : (Bool × ℕ) → ℕ → ℕ := fun s st ↦
    if st = 0 then 1 else if st = 1 then (if s.1 then 2 else 1) else 2
  have hstep : Primrec₂ (fun (_ : List (Bool × ℕ)) (p : (Bool × ℕ) × ℕ) ↦ stepFn p.1 p.2) := by
    have hs : PrimrecPred (fun u : List (Bool × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.1.1 = true) :=
      Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
    have hst0 : PrimrecPred (fun u : List (Bool × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.2 = 0) :=
      Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)
    have hst1 : PrimrecPred (fun u : List (Bool × ℕ) × ((Bool × ℕ) × ℕ) ↦ u.2.2 = 1) :=
      Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    exact (Primrec.ite hst0 (Primrec.const 1)
      (Primrec.ite hst1 (Primrec.ite hs (Primrec.const 2) (Primrec.const 1))
        (Primrec.const 2))).to₂.of_eq fun _ _ ↦ rfl
  have hfold := Primrec.list_foldr Primrec.id (Primrec.const 0) hstep
  have hrel : PrimrecPred (fun l : List (Bool × ℕ) ↦ l.foldr stepFn 0 ≠ 2) :=
    (Primrec.eq.comp hfold (Primrec.const 2)).not
  refine hrel.decide.of_eq fun l ↦ ?_
  have hspec : ∀ l : List (Bool × ℕ),
      (l.foldr stepFn 0 = 0 ∧ l = []) ∨
      (l.foldr stepFn 0 = 1 ∧ isRightLinearRawU l = true) ∨
      (l.foldr stepFn 0 = 2 ∧ isRightLinearRawU l = false) := by
    intro l
    induction l with
    | nil => left; exact ⟨rfl, rfl⟩
    | cons s rest ih =>
      rcases ih with ⟨hf, rfl⟩ | ⟨hf, hr⟩ | ⟨hf, hr⟩
      · right; left; refine ⟨by simp [stepFn, hf], ?_⟩
        cases s with | mk b _ => cases b <;> rfl
      · cases s with
        | mk b x =>
          cases b with
          | false => right; left; exact ⟨by simp [stepFn, hf], hr⟩
          | true =>
            right; right; refine ⟨by simp [stepFn, hf], ?_⟩
            cases rest with
            | nil => simp [stepFn] at hf
            | cons _ _ => rfl
      · right; right; refine ⟨by simp [stepFn, hf], ?_⟩
        cases s with
        | mk b _ =>
          cases b with
          | false => exact hr
          | true =>
            cases rest with
            | nil => simp [stepFn] at hf
            | cons _ _ => rfl
  rcases hspec l with ⟨hf, rfl⟩ | ⟨hf, hr⟩ | ⟨hf, hr⟩
  · simp [hf, isRightLinearRawU]
  · simp [hf, hr]
  · simp [hf, hr]

private lemma primrec_validRuleU :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦ FinCFG.validRule p.1.1 p.1.2 p.2) := by
  have hsym : PrimrecRel (fun (s : Bool × ℕ) (nm : ℕ × ℕ) ↦
      FinCFG.validSym nm.1 nm.2 s = true) := by
    have hT : PrimrecPred (fun u : (Bool × ℕ) × (ℕ × ℕ) ↦ u.1.2 < u.2.2 + 1) :=
      Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
    have hF : PrimrecPred (fun u : (Bool × ℕ) × (ℕ × ℕ) ↦ u.1.2 < u.2.1) :=
      Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
    have hb : Primrec (fun u : (Bool × ℕ) × (ℕ × ℕ) ↦ FinCFG.validSym u.2.1 u.2.2 u.1) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
        hT.decide hF.decide).of_eq fun u ↦ by
          rcases u with ⟨⟨b, x⟩, ⟨nt, nnt⟩⟩; cases b <;> rfl
    exact Primrec.eq.comp hb (Primrec.const true)
  have hall : PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦
      ∀ s ∈ p.2.2, FinCFG.validSym p.1.1 p.1.2 s = true) :=
    (PrimrecRel.forall_mem_list hsym).comp (Primrec.snd.comp Primrec.snd) Primrec.fst
  have hlt : PrimrecPred (fun p : (ℕ × ℕ) × (ℕ × List (Bool × ℕ)) ↦ p.2.1 < p.1.2 + 1) :=
    Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
  refine (hlt.and hall).decide.of_eq fun p ↦ ?_
  rw [FinCFG.validRule_eq]
  by_cases h1 : p.2.1 < p.1.2 + 1 ∧ ∀ s ∈ p.2.2, FinCFG.validSym p.1.1 p.1.2 s = true
  · rw [decide_eq_true h1, eq_comm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact h1
  · rw [decide_eq_false h1, eq_comm, Bool.eq_false_iff]
    intro hb; rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb; exact h1 hb

private abbrev RawCFGU := ℕ × ℕ × ℕ × List (ℕ × List (Bool × ℕ))

private lemma primrec_prodRuleFilter :
    Primrec (fun p : ((ℕ × ℕ) × List (ℕ × List (Bool × ℕ))) × List ℕ ↦
      p.1.2.filter fun r ↦
        FinCFG.validRule p.1.1.1 p.1.1.2 r &&
        r.2.all fun s ↦ !s.1 || decide (s.2 ∈ p.2)) := by
  have hsym : PrimrecRel (fun (s : Bool × ℕ) (prod : List ℕ) ↦
      s.1 = false ∨ s.2 ∈ prod) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const false)).or
      (primrecRel_mem_nat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hrule : PrimrecRel (fun (r : ℕ × List (Bool × ℕ)) (q : (ℕ × ℕ) × List ℕ) ↦
      FinCFG.validRule q.1.1 q.1.2 r = true ∧
      ∀ s ∈ r.2, s.1 = false ∨ s.2 ∈ q.2) :=
    (Primrec.eq.comp
      (primrec_validRuleU.comp ((Primrec.fst.comp Primrec.snd).pair Primrec.fst))
      (Primrec.const true)).and
    ((PrimrecRel.forall_mem_list hsym).comp
      (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have hfilt := (PrimrecRel.listFilter hrule).comp
    (Primrec.snd.comp Primrec.fst) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  refine hfilt.of_eq fun p ↦ ?_
  congr 1; funext r
  by_cases h1 : FinCFG.validRule p.1.1.1 p.1.1.2 r = true ∧
      ∀ s ∈ r.2, s.1 = false ∨ s.2 ∈ p.2
  · rw [decide_eq_true h1, eq_comm, Bool.and_eq_true, List.all_eq_true]
    refine ⟨h1.1, fun s hs ↦ ?_⟩
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    exact h1.2 s hs
  · rw [decide_eq_false h1, eq_comm, Bool.eq_false_iff]
    intro hb; rw [Bool.and_eq_true, List.all_eq_true] at hb
    refine h1 ⟨hb.1, fun s hs ↦ ?_⟩
    have := hb.2 s hs
    rwa [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this

/-- `decNoUsefulNonregCycle` is primitive recursive. -/
theorem primrec_decNoUsefulNonregCycle : Primrec decNoUsefulNonregCycle := by
  have hstep : Primrec (fun p : ((ℕ × ℕ) × List (ℕ × List (Bool × ℕ))) × List ℕ ↦
      cfgProdStep p.1.1.1 p.1.1.2 p.1.2 p.2) :=
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_map primrec_prodRuleFilter (Primrec.fst.comp Primrec.snd).to₂)).of_eq
      fun _ ↦ rfl
  have hraw : Primrec (fun t : RawCFGU ↦
      let prod := cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1)
      let prodRules := t.2.2.2.filter fun r ↦
        FinCFG.validRule t.2.1 t.1 r &&
        r.2.all fun s ↦ !s.1 || decide (s.2 ∈ prod)
      let edges := cfgProdEdges t.2.1 t.1 t.2.2.2 prod
      let acc := listReachable edges [t.2.2.1 % (t.1 + 1)] (t.1 + 1)
      !(prodRules.any fun r ↦
        decide (r.1 ∈ acc) && !isRightLinearRawU r.2 &&
        r.2.any fun s ↦ s.1 && decide (r.1 ∈ listReachable edges [s.2] (t.1 + 1)))) := by
    have hnt : Primrec (fun t : RawCFGU ↦ t.1) := Primrec.fst
    have ht : Primrec (fun t : RawCFGU ↦ t.2.1) := Primrec.fst.comp Primrec.snd
    have hinit : Primrec (fun t : RawCFGU ↦ t.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hrules : Primrec (fun t : RawCFGU ↦ t.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hctx : Primrec (fun t : RawCFGU ↦ ((t.2.1, t.1), t.2.2.2)) :=
      (ht.pair hnt).pair hrules
    have hprod : Primrec (fun t : RawCFGU ↦ cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1)) := by
      have hrec := Primrec.nat_rec' (Primrec.succ.comp hnt) (Primrec.const ([] : List ℕ))
        (hstep.comp ((hctx.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))).to₂
      refine hrec.of_eq fun t ↦ ?_
      have hi : ∀ k, Nat.rec ([] : List ℕ) (fun _ IH ↦ cfgProdStep t.2.1 t.1 t.2.2.2 IH) k =
          cfgProdIter t.2.1 t.1 t.2.2.2 k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp only [cfgProdIter, ← ih]
      exact hi (t.1 + 1)
    have hprodRules : Primrec (fun t : RawCFGU ↦
        t.2.2.2.filter fun r ↦
          FinCFG.validRule t.2.1 t.1 r &&
          r.2.all fun s ↦ !s.1 || decide (s.2 ∈ cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1))) :=
      primrec_prodRuleFilter.comp (hctx.pair hprod)
    have hrEdges : Primrec₂ (fun (_ : RawCFGU) (r : ℕ × List (Bool × ℕ)) ↦
        r.2.flatMap fun s ↦ if s.1 then [(r.1, s.2)] else []) := by
      have hs : Primrec₂ (fun (r : ℕ × List (Bool × ℕ)) (s : Bool × ℕ) ↦
          if s.1 then [(r.1, s.2)] else []) :=
        (Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
          (Primrec.list_cons.comp
            ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))
            (Primrec.const []))
          (Primrec.const [])).to₂.of_eq fun r s ↦ by cases s.1 <;> rfl
      exact (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd)
        (hs.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    have hedges : Primrec (fun t : RawCFGU ↦
        cfgProdEdges t.2.1 t.1 t.2.2.2 (cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1))) :=
      (Primrec.list_flatMap hprodRules hrEdges).of_eq fun _ ↦ rfl
    have hacc : Primrec (fun t : RawCFGU ↦
        listReachable
          (cfgProdEdges t.2.1 t.1 t.2.2.2 (cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1)))
          [t.2.2.1 % (t.1 + 1)] (t.1 + 1)) :=
      primrec_listReachable.comp
        ((hedges.pair (Primrec.list_cons.comp
          (Primrec.nat_mod.comp hinit (Primrec.succ.comp hnt)) (Primrec.const []))).pair
          (Primrec.succ.comp hnt))
    let Q := (List (ℕ × ℕ) × List ℕ) × ℕ
    have hsymRel : PrimrecRel (fun (s : Bool × ℕ) (p : Q × ℕ) ↦
        s.1 = true ∧ p.2 ∈ listReachable p.1.1.1 [s.2] (p.1.2 + 1)) := by
      have hreachS : Primrec (fun u : (Bool × ℕ) × (Q × ℕ) ↦
          listReachable u.2.1.1.1 [u.1.2] (u.2.1.2 + 1)) :=
        primrec_listReachable.comp
          (((Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
            (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const []))).pair
            (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      exact (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true)).and
        (primrecRel_mem_nat.comp (Primrec.snd.comp Primrec.snd) hreachS)
    have hruleRel : PrimrecRel (fun (r : ℕ × List (Bool × ℕ)) (q : Q) ↦
        (r.1 ∈ q.1.2 ∧ isRightLinearRawU r.2 = false) ∧
        ∃ s ∈ r.2, s.1 = true ∧ r.1 ∈ listReachable q.1.1 [s.2] (q.2 + 1)) :=
      ((primrecRel_mem_nat.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).and
        (Primrec.eq.comp (primrec_isRightLinearRawU.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const false))).and
      ((PrimrecRel.exists_mem_list hsymRel).comp
        (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.pair (Primrec.fst.comp Primrec.fst)))
    have hanyPred : PrimrecPred (fun t : RawCFGU ↦
        ∃ r ∈ (t.2.2.2.filter fun r ↦
            FinCFG.validRule t.2.1 t.1 r &&
            r.2.all fun s ↦ !s.1 || decide (s.2 ∈ cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1))),
          (r.1 ∈ listReachable
              (cfgProdEdges t.2.1 t.1 t.2.2.2 (cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1)))
              [t.2.2.1 % (t.1 + 1)] (t.1 + 1) ∧
            isRightLinearRawU r.2 = false) ∧
          ∃ s ∈ r.2, s.1 = true ∧ r.1 ∈ listReachable
            (cfgProdEdges t.2.1 t.1 t.2.2.2 (cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1)))
            [s.2] (t.1 + 1)) :=
      (PrimrecRel.exists_mem_list hruleRel).comp hprodRules ((hedges.pair hacc).pair hnt)
    refine hanyPred.not.decide.of_eq fun t ↦ ?_
    dsimp only []
    by_cases h : ∃ r ∈ (t.2.2.2.filter fun r ↦
          FinCFG.validRule t.2.1 t.1 r &&
          r.2.all fun s ↦ !s.1 || decide (s.2 ∈ cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1))),
        (r.1 ∈ listReachable
            (cfgProdEdges t.2.1 t.1 t.2.2.2 (cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1)))
            [t.2.2.1 % (t.1 + 1)] (t.1 + 1) ∧
          isRightLinearRawU r.2 = false) ∧
        ∃ s ∈ r.2, s.1 = true ∧ r.1 ∈ listReachable
          (cfgProdEdges t.2.1 t.1 t.2.2.2 (cfgProdIter t.2.1 t.1 t.2.2.2 (t.1 + 1)))
          [s.2] (t.1 + 1)
    · rw [decide_eq_false (not_not.mpr h), eq_comm, Bool.not_eq_false']
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact h
    · rw [decide_eq_true h, eq_comm, Bool.not_eq_true', Bool.eq_false_iff]
      intro hb
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
      exact h hb
  exact (hraw.comp (Primrec.of_equiv (e := FinCFG.equivTuple))).of_eq fun _ ↦ rfl

/-- `¬ HasUsefulNonregCycle G.toCFG` is a primitive recursive predicate on `FinCFG`. -/
theorem FinCFG.primrecPred_not_hasUsefulNonregCycle :
    PrimrecPred (fun G : FinCFG ↦ ¬ HasUsefulNonregCycle G.toCFG) :=
  (Primrec.eq.comp primrec_decNoUsefulNonregCycle (Primrec.const true)).of_eq
    decNoUsefulNonregCycle_eq_true_iff

/-- **Theorem (`main.tex:227-230`)**: There exists a primitive recursive (hence computable) total
decision procedure `f : FinCFG → Bool` that decides whether `dnreg_G(n) ∈ O(1)` for every
unambiguous context-free grammar `G`. -/
theorem FinCFG.exists_computable_decider_dnreg_bigO_one_of_unambiguous :
    ∃ f : FinCFG → Bool, Computable f ∧
      ∀ G : FinCFG, IsUnambiguous G.toCFG →
        (f G = true ↔ IsBigO (dnregGrammar G.toCFG) (fun _ ↦ 1)) :=
  ⟨decNoUsefulNonregCycle, primrec_decNoUsefulNonregCycle.to_comp, fun G hU ↦
    (decNoUsefulNonregCycle_eq_true_iff G).trans (isBigO_one_iff_not_hasUsefulNonregCycle hU).symm⟩

end Papers.arxiv_2309_02749
