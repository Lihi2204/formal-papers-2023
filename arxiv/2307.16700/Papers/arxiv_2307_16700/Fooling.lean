module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2307_16700.Defs

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Fooling Set and Distinguishability Lower Bounds

This module proves the three state lower-bound techniques used throughout `arXiv:2307.16700`:

1. **Myhill–Nerode pairwise distinguishability** for complete `1DFA`s (`Mathlib.DFA`).
2. **Birget's fooling set lemma** (`[Bir92]`) for `1NFA`s (`Mathlib.NFA`).
3. **Lemma 1 (`lemma:fooling`, lines 1004–1032)**: equal-length fooling set lower bound for
   forgetting 1-limited automata (`ForgettingLA`), together with the refined first-reach
   injectivity theorem (`fla_first_reach_inj`) used to establish sharp state lower bounds at
   the right end-marker.

## Main results

- `dfa_card_ge_of_distinguishable`: pairwise distinguishable prefixes yield a `1DFA` state lower
  bound.
- `nfa_card_ge_of_foolingSet`: Birget's fooling set lower bound for `Mathlib.NFA`.
- `fla_first_reach_inj`: equal-length fooling sets force pairwise distinct first-reach states
  on `ForgettingLA`s.
- `fla_card_ge_of_foolingSet`: **Lemma 1 (`lemma:fooling`)** of `arXiv:2307.16700`.
-/

public section

namespace Papers.arxiv_2307_16700

/-- If `x : ι → List α` is a family of pairwise distinguishable prefixes for `L`, then every
complete `1DFA` accepting `L` has at least `Fintype.card ι` states. -/
theorem dfa_card_ge_of_distinguishable {α Q ι : Type*} [Fintype Q] [Fintype ι]
    {L : Language α} (M : DFA α Q) (hacc : M.accepts = L)
    (x : ι → List α)
    (hdist : ∀ i j, i ≠ j → ∃ z : List α, ¬ (x i ++ z ∈ L ↔ x j ++ z ∈ L)) :
    Fintype.card ι ≤ Fintype.card Q := by
  apply Fintype.card_le_of_injective (fun i => M.eval (x i))
  intro i j heq
  dsimp only at heq
  by_contra hne
  obtain ⟨z, hz⟩ := hdist i j hne
  apply hz
  rw [← hacc, DFA.mem_accepts, DFA.mem_accepts]
  change M.evalFrom M.start (x i ++ z) ∈ M.accept ↔ M.evalFrom M.start (x j ++ z) ∈ M.accept
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  change M.evalFrom (M.eval (x i)) z ∈ M.accept ↔ M.evalFrom (M.eval (x j)) z ∈ M.accept
  rw [heq]

/-- **Birget's Fooling Set Lemma (`[Bir92]`)**: if `(x i, y i)` satisfies `x i ++ y i ∈ L` for
all `i` and `x i ++ y j ∉ L ∨ x j ++ y i ∉ L` for all `i ≠ j`, then every `1NFA` (`Mathlib.NFA`)
accepting `L` has at least `Fintype.card ι` states. -/
theorem nfa_card_ge_of_foolingSet {α Q ι : Type*} [Fintype Q] [Fintype ι]
    {L : Language α} (M : NFA α Q) (hacc : M.accepts = L)
    (x y : ι → List α)
    (hmem : ∀ i, x i ++ y i ∈ L)
    (hfool : ∀ i j, i ≠ j → x i ++ y j ∉ L ∨ x j ++ y i ∉ L) :
    Fintype.card ι ≤ Fintype.card Q := by
  have hex : ∀ i : ι, ∃ q : Q, q ∈ M.evalFrom M.start (x i) ∧
      ∃ f ∈ M.accept, f ∈ M.evalFrom {q} (y i) := by
    intro i
    have hi : x i ++ y i ∈ M.accepts := hacc ▸ hmem i
    rw [NFA.mem_accepts] at hi
    obtain ⟨f, hf, hfeval⟩ := hi
    change f ∈ M.evalFrom M.start (x i ++ y i) at hfeval
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hfeval
    obtain ⟨q, hq, hfq⟩ := hfeval
    exact ⟨q, hq, f, hf, hfq⟩
  choose q hqx hqy using hex
  apply Fintype.card_le_of_injective q
  intro i j heq
  by_contra hne
  have hij : x i ++ y j ∈ L := by
    rw [← hacc, NFA.mem_accepts]
    obtain ⟨f, hf, hfq⟩ := hqy j
    refine ⟨f, hf, ?_⟩
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨q i, hqx i, heq ▸ hfq⟩
  have hji : x j ++ y i ∈ L := by
    rw [← hacc, NFA.mem_accepts]
    obtain ⟨f, hf, hfq⟩ := hqy i
    refine ⟨f, hf, ?_⟩
    rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
    exact ⟨q j, hqx j, heq.symm ▸ hfq⟩
  rcases hfool i j hne with h | h
  · exact h hij
  · exact h hji

/-- Refined first-reach extraction for `ForgettingLA`s (the core engine of Lemma 1 and our
tight end-marker lower bounds): given an equal-length fooling family `(x i, y i)` with
`(x i).length = m`, there exists an injective map `q : ι → Q` such that on input `x i` alone,
`M` reaches `(q i, m + 1, frozenTape (x i) m)` (i.e., the right end-marker `◁` with all `m`
input cells frozen), and on input `x i ++ y i`, `M` reaches an accepting configuration from
`(q i, m + 1, frozenTape (x i ++ y i) m)`. -/
theorem fla_first_reach_inj {α Q ι : Type*}
    {L : Language α} (M : ForgettingLA α Q) (hacc : M.accepts = L)
    (m : ℕ) (x y : ι → List α)
    (hlen : ∀ i, (x i).length = m)
    (hmem : ∀ i, x i ++ y i ∈ L)
    (hfool : ∀ i j, i ≠ j → x i ++ y j ∉ L ∨ x j ++ y i ∉ L) :
    ∃ q : ι → Q,
      Function.Injective q ∧
      (∀ i, M.Reaches (x i) (M.initCfg (x i)) ⟨q i, m + 1, frozenTape (x i) m⟩) ∧
      (∀ i, ∃ c, M.Reaches (x i ++ y i)
        ⟨q i, m + 1, frozenTape (x i ++ y i) m⟩ c ∧ M.IsAccepting (x i ++ y i) c) := by
  have hdecomp : ∀ i : ι, ∃ q : Q,
      (∀ v : List α, M.Reaches (x i ++ v) (M.initCfg (x i ++ v))
        ⟨q, m + 1, frozenTape (x i ++ v) m⟩) ∧
      (∃ c, M.Reaches (x i ++ y i)
        ⟨q, m + 1, frozenTape (x i ++ y i) m⟩ c ∧ M.IsAccepting (x i ++ y i) c) := by
    intro i
    have hi : x i ++ y i ∈ M.accepts := hacc ▸ hmem i
    rw [ForgettingLA.mem_accepts] at hi
    obtain ⟨c_acc, hreach, hc_acc⟩ := hi
    rw [ForgettingLA.isAccepting_iff] at hc_acc
    rw [ForgettingLA.reaches_iff_exists_run] at hreach
    obtain ⟨T, r, h0, hlast⟩ := hreach
    have hstart : (r.cfg 0).pos ≤ m + 1 := by
      rw [h0]; simp
    have hend : m + 1 ≤ (r.cfg (Fin.last T)).pos := by
      rw [hlast, hc_acc.1, List.length_append, hlen i]; omega
    obtain ⟨t, ht_pos, ht_first⟩ := r.exists_first_reach hstart hend
    have ht_tape : (r.cfg t).tape = frozenTape (x i ++ y i) m :=
      r.tape_eq_frozenTape_at_first_reach h0 (by simp [hlen i]) t ht_pos ht_first
    let q := (r.cfg t).state
    refine ⟨q, ?_, ?_⟩
    · intro v
      let r_pref : M.Run (x i ++ y i) t.val :=
        ⟨fun s => r.cfg ⟨s.val, by omega⟩, fun s => r.step_valid ⟨s.val, by omega⟩⟩
      have hrp0 : r_pref.cfg 0 = M.initCfg (x i ++ y i) := h0
      have hrp_stay : ∀ s : Fin t.val, (r_pref.cfg s.castSucc).pos ≤ (x i).length := by
        intro s
        rw [hlen i]
        exact ht_first ⟨s.val, by omega⟩ (by exact s.isLt)
      obtain ⟨r', hr'0, hr'eq⟩ := r_pref.transport_prefix hrp0 hrp_stay
      have hr'_last_pos : (r'.cfg (Fin.last t.val)).pos = m + 1 := by
        rw [(hr'eq (Fin.last t.val)).2]
        exact ht_pos
      have hr'_last_state : (r'.cfg (Fin.last t.val)).state = q := by
        rw [(hr'eq (Fin.last t.val)).1]
        rfl
      have hr'_first : ∀ s : Fin (t.val + 1), s < Fin.last t.val → (r'.cfg s).pos ≤ m := by
        intro s hs
        rw [(hr'eq s).2]
        exact ht_first ⟨s.val, by omega⟩ (by exact hs)
      have hr'_last_tape : (r'.cfg (Fin.last t.val)).tape = frozenTape (x i ++ v) m :=
        r'.tape_eq_frozenTape_at_first_reach hr'0 (by simp [hlen i]) (Fin.last t.val)
          hr'_last_pos hr'_first
      rw [ForgettingLA.reaches_iff_exists_run]
      refine ⟨t.val, r', hr'0, ?_⟩
      exact FConfig.ext hr'_last_state hr'_last_pos hr'_last_tape
    · refine ⟨c_acc, ?_, ForgettingLA.isAccepting_iff.mpr hc_acc⟩
      rw [ForgettingLA.reaches_iff_exists_run]
      let r_suf : M.Run (x i ++ y i) (T - t.val) :=
        ⟨fun s => r.cfg ⟨t.val + s.val, by omega⟩, fun s => by
          have hstep := r.step_valid ⟨t.val + s.val, by omega⟩
          have h1 : (⟨t.val + s.val, by omega⟩ : Fin T).castSucc =
              ⟨t.val + s.castSucc.val, by omega⟩ := Fin.ext rfl
          have h2 : (⟨t.val + s.val, by omega⟩ : Fin T).succ =
              ⟨t.val + s.succ.val, by omega⟩ := Fin.ext (by simp; omega)
          rw [h1, h2] at hstep
          exact hstep⟩
      refine ⟨T - t.val, r_suf, ?_, ?_⟩
      · exact FConfig.ext rfl ht_pos ht_tape
      · have hidx : (⟨t.val + (Fin.last (T - t.val)).val, by omega⟩ : Fin (T + 1)) =
            Fin.last T := by
          ext; simp [Fin.last]; omega
        change r.cfg ⟨t.val + (Fin.last (T - t.val)).val, by omega⟩ = c_acc
        rw [hidx]
        exact hlast
  choose q hpref hsuf using hdecomp
  refine ⟨q, ?_, ?_, hsuf⟩
  · intro i j heq
    by_contra hne
    have hpaste : ∀ a b : ι, q a = q b → x a ++ y b ∈ L := by
      intro a b hab
      rw [← hacc, ForgettingLA.mem_accepts]
      obtain ⟨c, hreach_b, hc_b⟩ := hsuf b
      rw [ForgettingLA.isAccepting_iff] at hc_b
      have hreach_a := hpref a (y b)
      have hreach_b' : M.Reaches (x a ++ y b)
          ⟨q b, m + 1, frozenTape (x b ++ y b) m⟩ c :=
        ForgettingLA.reaches_transport_suffix ((hlen b).trans (hlen a).symm) hreach_b
      have htp_eq : frozenTape (x b ++ y b) m = frozenTape (x a ++ y b) m := by
        simpa [hlen b, hlen a] using
          frozenTape_agree_suffix (x b) (x a) (y b) ((hlen b).trans (hlen a).symm)
      rw [htp_eq, ← hab] at hreach_b'
      refine ⟨c, Relation.ReflTransGen.trans hreach_a hreach_b', ?_⟩
      rw [ForgettingLA.isAccepting_iff]
      exact ⟨by simpa [List.length_append, hlen a, hlen b] using hc_b.1, hc_b.2⟩
    rcases hfool i j hne with h | h
    · exact h (hpaste i j heq)
    · exact h (hpaste j i heq.symm)
  · intro i
    simpa using hpref i []

/-- **Lemma 1 (`lemma:fooling`, lines 1004–1032 of `arXiv:2307.16700`)**:
Let `L ⊆ α*` be a language and `{(x i, y i) | i ∈ ι}` a family of word pairs such that all
`x i` have the same length `m`, `x i ++ y i ∈ L` for all `i`, and for all `i ≠ j` either
`x i ++ y j ∉ L` or `x j ++ y i ∉ L`. Then every forgetting 1-limited automaton accepting `L`
has at least `Fintype.card ι` states. -/
theorem fla_card_ge_of_foolingSet {α Q ι : Type*} [Fintype Q] [Fintype ι]
    {L : Language α} (M : ForgettingLA α Q) (hacc : M.accepts = L)
    (m : ℕ) (x y : ι → List α)
    (hlen : ∀ i, (x i).length = m)
    (hmem : ∀ i, x i ++ y i ∈ L)
    (hfool : ∀ i j, i ≠ j → x i ++ y j ∉ L ∨ x j ++ y i ∉ L) :
    Fintype.card ι ≤ Fintype.card Q := by
  obtain ⟨q, hinj, -, -⟩ := fla_first_reach_inj M hacc m x y hlen hmem hfool
  exact Fintype.card_le_of_injective q hinj

end Papers.arxiv_2307_16700
