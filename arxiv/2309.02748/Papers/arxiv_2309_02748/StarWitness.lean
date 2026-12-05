module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galina Jirásková, "Operations on Boolean
   and Alternating Finite Automata", arXiv:2309.02748, https://arxiv.org/abs/2309.02748, DOI:
   https://doi.org/10.4204/EPTCS.386.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02748.Operations

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Palmovský's Star Witness and Theorem 12 Tightness

Formalizes Palmovský's binary `N`-state DFA `palDFA` (`main.tex:628-663`, Figure `fig:pal`), which
has `N / 2` final states for even `N ≥ 4` and whose Kleene star requires more than `2^(N - 1)`
deterministic states, proving:

* **Theorem 12 (tightness)** (`main.tex:612-636`): for every `1 ≤ n` and binary alphabet
  `|Σ| ≥ 2`, there exists a language `L` accepted by an `n`-state AFA such that every BFA
  accepting `L∗` has at least `2^n` states.

The shared `palDFA` construction and transition lemmas are also reused in `ConcatWitness.lean`.
-/

public section

namespace Papers.arxiv_2309_02748

universe u

section PalmovskyDFA

variable {α : Type u}

/-- Palmovský's binary `N`-state witness DFA (`N ≥ 4`, `main.tex:638-663`, `fig:pal`):
`a` cycles `+1 mod N`, `b` fixes `0` and `N - 1`, shifts `1..N - 3` by `+1`, and maps `N - 2 ↦ 0`;
the accepting states are `{ N / 2, ..., N - 1 }` (`N / 2` final states when `N` is even). -/
noncomputable def palDFA (a : α) (N : ℕ) (hN : 4 ≤ N) : DFA α (Fin N) where
  step q sym := by
    classical
    exact if sym = a then
        ⟨(q.val + 1) % N, Nat.mod_lt _ (by omega)⟩
      else if q.val = 0 then ⟨0, by omega⟩
      else if q.val = N - 1 then ⟨N - 1, by omega⟩
      else if q.val = N - 2 then ⟨0, by omega⟩
      else ⟨(q.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  start := ⟨0, by omega⟩
  accept := { q | N / 2 ≤ q.val }

theorem palDFA_start {a : α} {N : ℕ} (hN : 4 ≤ N) :
    (palDFA a N hN).start = ⟨0, by omega⟩ := by rfl

theorem palDFA_mem_accept {a : α} {N : ℕ} (hN : 4 ≤ N) (q : Fin N) :
    q ∈ (palDFA a N hN).accept ↔ N / 2 ≤ q.val := by rfl

theorem palDFA_accept_card {a : α} {N : ℕ} (hN : 4 ≤ N) (heven : N % 2 = 0) :
    Nat.card (palDFA a N hN).accept = N / 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : (palDFA a N hN).accept ≃ Fin (N / 2) :=
    { toFun := fun q ↦ ⟨q.1.val - N / 2, by have := q.1.isLt; omega⟩
      invFun := fun i ↦ ⟨⟨N / 2 + i.val, by have := i.isLt; omega⟩, by
        change N / 2 ≤ N / 2 + i.val; omega⟩
      left_inv := fun ⟨⟨q, hq⟩, hge⟩ ↦ by
        ext
        change N / 2 + (q - N / 2) = q
        change N / 2 ≤ q at hge
        omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext
        change N / 2 + i - N / 2 = i
        omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem palDFA_step_a {a : α} {N : ℕ} (hN : 4 ≤ N) (q : Fin N) :
    (palDFA a N hN).step q a = ⟨(q.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  classical
  simp [palDFA]

theorem palDFA_step_b {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) (q : Fin N) :
    (palDFA a N hN).step q b =
      if q.val = 0 then ⟨0, by omega⟩
      else if q.val = N - 1 then ⟨N - 1, by omega⟩
      else if q.val = N - 2 then ⟨0, by omega⟩
      else ⟨(q.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  classical
  simp [palDFA, hab]

theorem palDFA_evalFrom_a_rep {a : α} {N : ℕ} (hN : 4 ≤ N) (q : Fin N) (k : ℕ) :
    (palDFA a N hN).evalFrom q (List.replicate k a) =
      ⟨(q.val + k) % N, Nat.mod_lt _ (by omega)⟩ := by
  induction k generalizing q with
  | zero =>
    ext
    simp [Nat.mod_eq_of_lt q.isLt]
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, palDFA_step_a, ih]
    ext
    change ((q.val + 1) % N + k) % N = (q.val + (k + 1)) % N
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega

theorem palDFA_evalFrom_b_rep_zero {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) (k : ℕ) :
    (palDFA a N hN).evalFrom ⟨0, by omega⟩ (List.replicate k b) = ⟨0, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, palDFA_step_b hab]
    simpa using ih

theorem palDFA_evalFrom_b_rep_last {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) (k : ℕ) :
    (palDFA a N hN).evalFrom ⟨N - 1, by omega⟩ (List.replicate k b) = ⟨N - 1, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, palDFA_step_b hab]
    have h0 : N - 1 ≠ 0 := by omega
    simpa [h0] using ih

theorem palDFA_evalFrom_b_rep_mid {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) (q : Fin N)
    (k : ℕ) (hq0 : 1 ≤ q.val) (hqk : q.val + k ≤ N - 2) :
    (palDFA a N hN).evalFrom q (List.replicate k b) = ⟨q.val + k, by omega⟩ := by
  induction k generalizing q with
  | zero =>
    ext; simp
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, palDFA_step_b hab]
    have h0 : q.val ≠ 0 := by omega
    have h1 : q.val ≠ N - 1 := by omega
    have h2 : q.val ≠ N - 2 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    have hfin : (⟨(q.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨q.val + 1, by omega⟩ := by
      ext; change (q.val + 1) % N = q.val + 1; exact Nat.mod_eq_of_lt (by omega)
    rw [hfin, ih ⟨q.val + 1, by omega⟩ (by change 1 ≤ q.val + 1; omega)
      (by change q.val + 1 + k ≤ N - 2; omega)]
    ext; change q.val + 1 + k = q.val + (k + 1); omega

/-- Reading `b^(N - 2)` collapses every state `q ≠ N - 1` of `palDFA` to `0` while fixing `N - 1`.
-/
theorem palDFA_evalFrom_b_collapse {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) (q : Fin N) :
    (palDFA a N hN).evalFrom q (List.replicate (N - 2) b) =
      if q.val = N - 1 then ⟨N - 1, by omega⟩ else ⟨0, by omega⟩ := by
  by_cases hlast : q.val = N - 1
  · have hq : q = ⟨N - 1, by omega⟩ := Fin.ext hlast
    rw [hq, palDFA_evalFrom_b_rep_last hab]
    simp
  · simp only [hlast, ↓reduceIte]
    by_cases h0 : q.val = 0
    · have hq : q = ⟨0, by omega⟩ := Fin.ext h0
      rw [hq, palDFA_evalFrom_b_rep_zero hab]
    · have hlt : q.val ≤ N - 2 := by have := q.isLt; omega
      have hsplit : N - 2 = (N - 2 - q.val) + 1 + (q.val - 1) := by omega
      rw [hsplit, List.replicate_add, List.replicate_add, DFA.evalFrom_of_append,
        DFA.evalFrom_of_append]
      rw [palDFA_evalFrom_b_rep_mid hab hN q (N - 2 - q.val) (by omega) (by omega)]
      have hq' : (⟨q.val + (N - 2 - q.val), by omega⟩ : Fin N) = ⟨N - 2, by omega⟩ := by
        ext; change q.val + (N - 2 - q.val) = N - 2; omega
      rw [hq', List.replicate_one, DFA.evalFrom_singleton, palDFA_step_b hab]
      have hne0 : N - 2 ≠ 0 := by omega
      have hne1 : N - 2 ≠ N - 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      exact palDFA_evalFrom_b_rep_zero hab hN (q.val - 1)

end PalmovskyDFA

section StarLowerBound

variable {α : Type u}

private abbrev StarState (a : α) (N : ℕ) (hN : 4 ≤ N) :=
  Option { S : Set (Fin N) // (∃ q ∈ S, q ∈ (palDFA a N hN).accept) → (palDFA a N hN).start ∈ S }

private noncomputable abbrev starBase {a : α} {N : ℕ} {hN : 4 ≤ N}
    (st : StarState a N hN) : Set (Fin N) :=
  match st with
  | none => {(palDFA a N hN).start}
  | some U => U.1

private def mkStarZero {a : α} {N : ℕ} (hN : 4 ≤ N) (T : Set (Fin N)) : StarState a N hN :=
  some ⟨insert ⟨0, by omega⟩ T, fun _ ↦ Set.mem_insert _ _⟩

private theorem starPal_step_some_b {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N)
    (T : Set (Fin N)) :
    (starDFA (palDFA a N hN)).step (mkStarZero hN T) b =
      mkStarZero hN ((fun q ↦ (palDFA a N hN).step q b) '' T) := by
  rcases starDFA_step_eq_some (palDFA a N hN) (mkStarZero hN T) b with ⟨S, hstep, hspec⟩
  rw [hstep]
  simp only [mkStarZero, Option.some.injEq]
  apply Subtype.ext; ext r
  rw [hspec]
  simp only [mkStarZero, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro (⟨q, rfl | hqT, rfl⟩ | ⟨rfl, _⟩)
    · left; rw [palDFA_step_b hab]; simp
    · right; exact ⟨q, hqT, rfl⟩
    · left; rfl
  · rintro (rfl | ⟨q, hqT, rfl⟩)
    · left; exact ⟨⟨0, by omega⟩, Or.inl rfl, by rw [palDFA_step_b hab]; simp⟩
    · left; exact ⟨q, Or.inr hqT, rfl⟩

private theorem starPal_evalFrom_b_rep {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N)
    (T : Set (Fin N)) (k : ℕ) :
    (starDFA (palDFA a N hN)).evalFrom (mkStarZero hN T) (List.replicate k b) =
      mkStarZero hN ((fun q ↦ (palDFA a N hN).evalFrom q (List.replicate k b)) '' T) := by
  induction k generalizing T with
  | zero =>
    simp [mkStarZero]
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, starPal_step_some_b hab, ih]
    congr 1; ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, ⟨q, hqT, rfl⟩, rfl⟩
      exact ⟨q, hqT, rfl⟩
    · rintro ⟨q, hqT, rfl⟩
      exact ⟨(palDFA a N hN).step q b, ⟨q, hqT, rfl⟩, rfl⟩

private theorem starPal_step_b_any {a b : α} {N : ℕ} (hN : 4 ≤ N)
    (st : StarState a N hN) :
    ∃ S : { S : Set (Fin N) // (∃ q ∈ S, q ∈ (palDFA a N hN).accept) →
        (palDFA a N hN).start ∈ S },
      (starDFA (palDFA a N hN)).step st b = some S ∧
      (∀ q ∈ starBase st, (palDFA a N hN).step q b ∈ S.1) ∧
      (∀ r ∈ S.1, r.val = 0 ∨ ∃ q ∈ starBase st, (palDFA a N hN).step q b = r) := by
  rcases starDFA_step_eq_some (palDFA a N hN) st b with ⟨S, hstep, hspec⟩
  refine ⟨S, hstep, ?_, ?_⟩
  · intro q hq
    exact (hspec _).mpr (Or.inl ⟨q, by cases st <;> exact hq, rfl⟩)
  · intro r hr
    rcases (hspec r).mp hr with ⟨q, hq, rfl⟩ | ⟨rfl, _⟩
    · exact Or.inr ⟨q, by cases st <;> exact hq, rfl⟩
    · exact Or.inl rfl

private theorem starPal_evalFrom_b_rep_any {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N)
    (st : StarState a N hN) (k : ℕ) :
    (∀ q ∈ starBase st,
      (palDFA a N hN).evalFrom q (List.replicate k b) ∈
        starBase ((starDFA (palDFA a N hN)).evalFrom st (List.replicate k b))) ∧
    (∀ r ∈ starBase ((starDFA (palDFA a N hN)).evalFrom st (List.replicate k b)),
      r.val = 0 ∨ ∃ q ∈ starBase st, (palDFA a N hN).evalFrom q (List.replicate k b) = r) := by
  induction k generalizing st with
  | zero =>
    refine ⟨fun q hq ↦ hq, fun r hr ↦ Or.inr ⟨r, hr, rfl⟩⟩
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons]
    rcases starPal_step_b_any (b := b) hN st with ⟨S, hstep, hlo, hhi⟩
    rw [hstep]
    rcases ih (some S) with ⟨ihlo, ihhi⟩
    refine ⟨fun q hq ↦ ihlo _ (hlo q hq), fun r hr ↦ ?_⟩
    rcases ihhi r hr with hr0 | ⟨s, hs, rfl⟩
    · exact Or.inl hr0
    · rcases hhi s hs with hs0 | ⟨q, hq, rfl⟩
      · left
        have hs' : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs', palDFA_evalFrom_b_rep_zero hab]
      · exact Or.inr ⟨q, hq, rfl⟩

private theorem starPal_evalFrom_a_rep_any {a : α} {N : ℕ} (hN : 4 ≤ N)
    (st : StarState a N hN) (k : ℕ) (hk : k ≤ N - 1) :
    (∀ q ∈ starBase st,
      (⟨(q.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ∈
        starBase ((starDFA (palDFA a N hN)).evalFrom st (List.replicate k a))) ∧
    (∀ r ∈ starBase ((starDFA (palDFA a N hN)).evalFrom st (List.replicate k a)),
      r.val < k ∨ ∃ q ∈ starBase st, (q.val + k) % N = r.val) := by
  induction k generalizing st with
  | zero =>
    refine ⟨fun q hq ↦ ?_, fun r hr ↦ Or.inr ⟨r, hr, by simp [Nat.mod_eq_of_lt r.isLt]⟩⟩
    simpa [Nat.mod_eq_of_lt q.isLt] using hq
  | succ k ih =>
    rw [List.replicate_succ', DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    rcases ih st (by omega) with ⟨ihlo, ihhi⟩
    set st1 := (starDFA (palDFA a N hN)).evalFrom st (List.replicate k a)
    rcases starDFA_step_eq_some (palDFA a N hN) st1 a with ⟨S, hstep, hspec⟩
    rw [hstep]
    have hstep_base : ∀ r : Fin N,
        r ∈ starBase (some S) ↔
          (∃ s ∈ starBase st1, (⟨(s.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = r) ∨
          (r = ⟨0, by omega⟩ ∧ ∃ s ∈ starBase st1,
            (⟨(s.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ∈ (palDFA a N hN).accept) := by
      intro r
      change r ∈ S.1 ↔ _
      rw [hspec]
      simp only [palDFA_step_a, palDFA_start, starBase]
      cases st1 <;> rfl
    refine ⟨fun q hq ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hstep_base]
      left
      refine ⟨⟨(q.val + k) % N, Nat.mod_lt _ (by omega)⟩, ihlo q hq, ?_⟩
      ext
      change ((q.val + k) % N + 1) % N = (q.val + (k + 1)) % N
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    · rw [hstep_base] at hr
      rcases hr with ⟨s, hs, rfl⟩ | ⟨rfl, _⟩
      · rcases ihhi s hs with hslt | ⟨q, hq, hqeq⟩
        · left
          change (s.val + 1) % N < k + 1
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · right
          refine ⟨q, hq, ?_⟩
          change (q.val + (k + 1)) % N = (s.val + 1) % N
          rw [← Nat.add_assoc, Nat.add_mod, hqeq, Nat.mod_eq_of_lt (by omega : 1 < N)]
      · left; change 0 < k + 1; omega

/-- Testing `x ∈ starBase st` (`1 ≤ x.val`) via `a^(N - 1 - x) b^(N - 2)` in `starDFA (palDFA)`. -/
private theorem starPal_distinguish {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N)
    (st : StarState a N hN) (x : Fin N) (hx : 1 ≤ x.val) :
    (starDFA (palDFA a N hN)).evalFrom st
      (List.replicate (N - 1 - x.val) a ++ List.replicate (N - 2) b) ∈
        (starDFA (palDFA a N hN)).accept ↔ x ∈ starBase st := by
  have hlt := x.isLt
  have hk_lt : N - 1 - x.val < N - 1 := by omega
  rw [DFA.evalFrom_of_append]
  set st1 := (starDFA (palDFA a N hN)).evalFrom st (List.replicate (N - 1 - x.val) a)
  set st2 := (starDFA (palDFA a N hN)).evalFrom st1 (List.replicate (N - 2) b)
  have hst2_some : ∃ S2, st2 = some S2 := by
    have hsplit : N - 2 = (N - 3) + 1 := by omega
    have h2 : st2 = (starDFA (palDFA a N hN)).step
        ((starDFA (palDFA a N hN)).evalFrom st1 (List.replicate (N - 3) b)) b := by
      change (starDFA (palDFA a N hN)).evalFrom st1 (List.replicate (N - 2) b) = _
      rw [hsplit, List.replicate_succ', DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    rw [h2]
    rcases starDFA_step_eq_some (palDFA a N hN) _ b with ⟨S2, hstep, _⟩
    exact ⟨S2, hstep⟩
  rcases hst2_some with ⟨S2, hS2⟩
  have hacc_iff : st2 ∈ (starDFA (palDFA a N hN)).accept ↔
      ∃ r ∈ starBase st2, r ∈ (palDFA a N hN).accept := by
    rw [hS2, starDFA_mem_accept_some]
  rw [hacc_iff]
  rcases starPal_evalFrom_a_rep_any hN st (N - 1 - x.val) (by omega) with ⟨halo, hahi⟩
  rcases starPal_evalFrom_b_rep_any hab hN st1 (N - 2) with ⟨hblo, hbhi⟩
  constructor
  · rintro ⟨r, hr, hracc⟩
    have hrne0 : r.val ≠ 0 := by
      change N / 2 ≤ r.val at hracc; omega
    rcases hbhi r hr with hr0 | ⟨s, hs, hseval⟩
    · exact absurd hr0 hrne0
    · rw [palDFA_evalFrom_b_collapse hab] at hseval
      split_ifs at hseval with hslast
      · rcases hahi s hs with hslt | ⟨q, hq, hqeq⟩
        · omega
        · have hqx : q = x := by
            ext
            have hqlt := q.isLt
            by_cases hsum : q.val + (N - 1 - x.val) < N
            · rw [Nat.mod_eq_of_lt hsum] at hqeq; omega
            · have h2 : q.val + (N - 1 - x.val) = (q.val + (N - 1 - x.val) - N) + N := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hqeq
              omega
          exact hqx ▸ hq
      · rw [← hseval] at hrne0; exact absurd rfl hrne0
  · intro hxst
    have hlast1 : (⟨N - 1, by omega⟩ : Fin N) ∈ starBase st1 := by
      have h := halo x hxst
      have hfin : (⟨(x.val + (N - 1 - x.val)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨N - 1, by omega⟩ := by
        ext
        change (x.val + (N - 1 - x.val)) % N = N - 1
        rw [show x.val + (N - 1 - x.val) = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rwa [hfin] at h
    have hlast2 : (⟨N - 1, by omega⟩ : Fin N) ∈ starBase st2 := by
      have h := hblo _ hlast1
      rwa [palDFA_evalFrom_b_rep_last hab] at h
    exact ⟨⟨N - 1, by omega⟩, hlast2, by change N / 2 ≤ N - 1; omega⟩

private def StarReach {a : α} {N : ℕ} (hN : 4 ≤ N) (T : Finset (Fin N)) : Prop :=
  ∃ w : List α, (starDFA (palDFA a N hN)).eval w = mkStarZero hN (T : Set (Fin N))

private theorem starReach_empty {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) :
    StarReach (a := a) hN ∅ := by
  refine ⟨[b], ?_⟩
  rw [DFA.eval, starDFA_start, DFA.evalFrom_singleton]
  rcases starDFA_step_eq_some (palDFA a N hN) none b with ⟨S, hstep, hspec⟩
  rw [hstep]
  simp only [mkStarZero, Option.some.injEq]
  apply Subtype.ext; ext r
  rw [hspec]
  simp only [Set.mem_singleton_iff, exists_eq_left, palDFA_step_b hab,
    Finset.coe_empty, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false]
  constructor
  · rintro (rfl | ⟨rfl, _⟩)
    · change (if (0 : ℕ) = 0 then (⟨0, by omega⟩ : Fin N) else _) = ⟨0, by omega⟩; simp
    · rfl
  · rintro rfl
    left
    change (if (0 : ℕ) = 0 then (⟨0, by omega⟩ : Fin N) else _) = ⟨0, by omega⟩; simp

private theorem starReach_singleton_last {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) :
    StarReach (a := a) hN {⟨N - 1, by omega⟩} := by
  refine ⟨List.replicate (N - 1) a ++ List.replicate (N - 2) b, ?_⟩
  rw [DFA.eval, starDFA_start, DFA.evalFrom_of_append]
  set st1 := (starDFA (palDFA a N hN)).evalFrom none (List.replicate (N - 1) a)
  set st2 := (starDFA (palDFA a N hN)).evalFrom st1 (List.replicate (N - 2) b)
  have hst2_some : ∃ S2, st2 = some S2 := by
    have hsplit : N - 2 = (N - 3) + 1 := by omega
    have h2 : st2 = (starDFA (palDFA a N hN)).step
        ((starDFA (palDFA a N hN)).evalFrom st1 (List.replicate (N - 3) b)) b := by
      change (starDFA (palDFA a N hN)).evalFrom st1 (List.replicate (N - 2) b) = _
      rw [hsplit, List.replicate_succ', DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    rw [h2]
    rcases starDFA_step_eq_some (palDFA a N hN) _ b with ⟨S2, hstep, _⟩
    exact ⟨S2, hstep⟩
  rcases hst2_some with ⟨S2, hS2⟩
  rw [hS2]
  simp only [mkStarZero, Option.some.injEq]
  apply Subtype.ext
  rcases starPal_evalFrom_a_rep_any hN (none : StarState a N hN) (N - 1) (le_refl _) with
    ⟨halo, _⟩
  rcases starPal_evalFrom_b_rep_any hab hN st1 (N - 2) with ⟨hblo, hbhi⟩
  have hlast1 : (⟨N - 1, by omega⟩ : Fin N) ∈ starBase st1 := by
    have h := halo ⟨0, by omega⟩ rfl
    have hfin : (⟨(0 + (N - 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨N - 1, by omega⟩ := by
      ext; change (0 + (N - 1)) % N = N - 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rwa [hfin] at h
  have hlast2 : (⟨N - 1, by omega⟩ : Fin N) ∈ S2.1 := by
    have h := hblo _ hlast1
    rw [palDFA_evalFrom_b_rep_last hab] at h
    change _ ∈ starBase st2 at h
    rw [hS2] at h
    exact h
  have h0_2 : (⟨0, by omega⟩ : Fin N) ∈ S2.1 :=
    S2.2 ⟨⟨N - 1, by omega⟩, hlast2, by change N / 2 ≤ N - 1; omega⟩
  ext r
  simp only [Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hr
    have hr' : r ∈ starBase st2 := by rw [hS2]; exact hr
    rcases hbhi r hr' with hr0 | ⟨s, _, hseval⟩
    · exact Or.inl (Fin.ext hr0)
    · rw [palDFA_evalFrom_b_collapse hab] at hseval
      split_ifs at hseval with hslast
      · exact Or.inr hseval.symm
      · exact Or.inl hseval.symm
  · rintro (rfl | rfl)
    · exact h0_2
    · exact hlast2

private theorem starReach_step_a {a : α} {N : ℕ} (hN : 4 ≤ N) {U : Finset (Fin N)}
    (hspawn : (⟨N - 2, by omega⟩ : Fin N) ∈ U ∨ (⟨N - 1, by omega⟩ : Fin N) ∈ U)
    (hreach : StarReach (a := a) hN U) :
    StarReach (a := a) hN
      (insert ⟨1, by omega⟩
        ((U.filter (fun u ↦ u.val ≠ N - 1)).image
          (fun u ↦ (⟨(u.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)))) := by
  classical
  rcases hreach with ⟨w, hw⟩
  refine ⟨w ++ [a], ?_⟩
  rw [DFA.eval_append_singleton, hw]
  rcases starDFA_step_eq_some (palDFA a N hN) (mkStarZero hN (U : Set (Fin N))) a with
    ⟨S, hstep, hspec⟩
  rw [hstep]
  simp only [mkStarZero, Option.some.injEq]
  apply Subtype.ext; ext r
  rw [hspec]
  simp only [mkStarZero, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_image, Finset.mem_filter, palDFA_step_a]
  constructor
  · rintro (⟨q, rfl | hqU, rfl⟩ | ⟨rfl, _⟩)
    · right; left
      ext; change (0 + 1) % N = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · by_cases hqlast : q.val = N - 1
      · left
        ext; change (q.val + 1) % N = 0; rw [hqlast, show N - 1 + 1 = N by omega, Nat.mod_self]
      · right; right
        exact ⟨q, ⟨hqU, hqlast⟩, rfl⟩
    · left; rfl
  · rintro (rfl | rfl | ⟨q, ⟨hqU, _⟩, rfl⟩)
    · rcases hspawn with hN2 | hN1
      · right
        refine ⟨rfl, ⟨N - 2, by omega⟩, Or.inr hN2, ?_⟩
        change N / 2 ≤ (N - 2 + 1) % N
        rw [show N - 2 + 1 = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        omega
      · left
        refine ⟨⟨N - 1, by omega⟩, Or.inr hN1, ?_⟩
        ext; change (N - 1 + 1) % N = 0
        rw [show N - 1 + 1 = N by omega, Nat.mod_self]
    · left
      refine ⟨⟨0, by omega⟩, Or.inl rfl, ?_⟩
      ext; change (0 + 1) % N = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · left
      exact ⟨q, Or.inr hqU, rfl⟩

private theorem starReach_shift_b {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N)
    {T : Finset (Fin N)} (k : ℕ)
    (hT : ∀ t ∈ T, 1 ≤ t.val ∧ (t.val = N - 1 ∨ t.val + k ≤ N - 2))
    (hreach : StarReach (a := a) hN T) :
    StarReach (a := a) hN
      (T.image (fun t ↦ if t.val = N - 1 then ⟨N - 1, by omega⟩
        else ⟨(t.val + k) % N, Nat.mod_lt _ (by omega)⟩)) := by
  classical
  rcases hreach with ⟨w, hw⟩
  refine ⟨w ++ List.replicate k b, ?_⟩
  rw [DFA.eval, DFA.evalFrom_of_append]
  change (starDFA (palDFA a N hN)).evalFrom ((starDFA (palDFA a N hN)).eval w)
    (List.replicate k b) = _
  rw [hw, starPal_evalFrom_b_rep hab]
  congr 1; ext r
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rcases hT t ht with ⟨ht1, hlast | hle⟩
    · have ht' : t = ⟨N - 1, by omega⟩ := Fin.ext hlast
      rw [ht', palDFA_evalFrom_b_rep_last hab]
      simp
    · have hne : t.val ≠ N - 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [palDFA_evalFrom_b_rep_mid hab hN t k ht1 hle]
      ext; change (t.val + k) % N = t.val + k; exact Nat.mod_eq_of_lt (by omega)
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    rcases hT t ht with ⟨ht1, hlast | hle⟩
    · have ht' : t = ⟨N - 1, by omega⟩ := Fin.ext hlast
      rw [ht', palDFA_evalFrom_b_rep_last hab]
      simp
    · have hne : t.val ≠ N - 1 := by omega
      simp only [hne, ↓reduceIte]
      rw [palDFA_evalFrom_b_rep_mid hab hN t k ht1 hle]
      ext; change t.val + k = (t.val + k) % N; exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Constructive reachability of `mkStarZero hN T` for EVERY `T ⊆ {1..N - 1}` by induction on
`T.card`. -/
private theorem starReach_all {a b : α} (hab : b ≠ a) {N : ℕ} (hN : 4 ≤ N) :
    ∀ (k : ℕ) (T : Finset (Fin N)), (∀ t ∈ T, 1 ≤ t.val) → T.card = k →
      StarReach (a := a) hN T := by
  classical
  intro k
  induction k with
  | zero =>
    intro T _ hcard
    rw [Finset.card_eq_zero.mp hcard]
    exact starReach_empty hab hN
  | succ k ih =>
    -- First prove the case `⟨N - 1, _⟩ ∈ T` for every `T` of card `k + 1`
    have hwithLast : ∀ (T : Finset (Fin N)), (∀ t ∈ T, 1 ≤ t.val) → T.card = k + 1 →
        (⟨N - 1, by omega⟩ : Fin N) ∈ T → StarReach (a := a) hN T := by
      intro T hTpos hTcard hlast
      let Tmid := T.erase ⟨N - 1, by omega⟩
      by_cases hmid_empty : Tmid = ∅
      · have hTeq : T = {⟨N - 1, by omega⟩} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have : x ∈ Tmid := Finset.mem_erase.mpr ⟨hne, hx⟩
            rw [hmid_empty] at this
            exact Finset.notMem_empty _ this
          · rintro rfl; exact hlast
        rw [hTeq]
        exact starReach_singleton_last hab hN
      · have hmid_ne : Tmid.Nonempty := Finset.nonempty_iff_ne_empty.mpr hmid_empty
        let t₁ := Tmid.min' hmid_ne
        have ht₁_mem : t₁ ∈ Tmid := Finset.min'_mem Tmid hmid_ne
        have ht₁_T : t₁ ∈ T := Finset.mem_of_mem_erase ht₁_mem
        have ht₁_ne : t₁ ≠ ⟨N - 1, by omega⟩ := (Finset.mem_erase.mp ht₁_mem).1
        have ht₁_ge : 1 ≤ t₁.val := hTpos t₁ ht₁_T
        have ht₁_le : t₁.val ≤ N - 2 := by
          have := t₁.isLt
          have : t₁.val ≠ N - 1 := fun h ↦ ht₁_ne (Fin.ext h)
          omega
        let d := t₁.val - 1
        let T' := insert (⟨N - 1, by omega⟩ : Fin N)
          (Tmid.image (fun t ↦ (⟨t.val - d, by have := t.isLt; omega⟩ : Fin N)))
        have h1_in_T' : (⟨1, by omega⟩ : Fin N) ∈ T' := by
          apply Finset.mem_insert_of_mem
          refine Finset.mem_image.mpr ⟨t₁, ht₁_mem, ?_⟩
          ext; change t₁.val - d = 1; omega
        let U := (T'.erase ⟨1, by omega⟩).image
          (fun t ↦ (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin N))
        have hU_pos : ∀ u ∈ U, 1 ≤ u.val := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          rcases Finset.mem_erase.mp ht with ⟨htne1, htT'⟩
          rcases Finset.mem_insert.mp htT' with rfl | htimg
          · change N - 1 - 1 ≥ 1; omega
          · rcases Finset.mem_image.mp htimg with ⟨s, hs, rfl⟩
            have hs_ge : t₁.val ≤ s.val := Finset.min'_le Tmid s hs
            have hne1 : s.val - d ≠ 1 := fun h ↦ htne1 (Fin.ext h)
            change s.val - d - 1 ≥ 1; omega
        have hN2_U : (⟨N - 2, by omega⟩ : Fin N) ∈ U := by
          refine Finset.mem_image.mpr ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
          · exact Finset.mem_erase.mpr
              ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                Finset.mem_insert_self _ _⟩
          · ext; change N - 1 - 1 = N - 2; omega
        have hT'_card : T'.card = k + 1 := by
          have hnot_in : (⟨N - 1, by omega⟩ : Fin N) ∉
              Tmid.image (fun t ↦ (⟨t.val - d, by have := t.isLt; omega⟩ : Fin N)) := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨s, hs, hsEq⟩
            have hsne : s.val ≠ N - 1 := fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
            have hslt := s.isLt
            have hval := congrArg Fin.val hsEq
            dsimp at hval
            omega
          have hinj : Set.InjOn (fun t : Fin N ↦ (⟨t.val - d, by have := t.isLt; omega⟩ : Fin N))
              (Tmid : Set (Fin N)) := by
            intro x hx y hy hxy
            have hxge : t₁.val ≤ x.val := Finset.min'_le Tmid x hx
            have hyge : t₁.val ≤ y.val := Finset.min'_le Tmid y hy
            have hval := congrArg Fin.val hxy
            dsimp at hval
            ext; omega
          rw [Finset.card_insert_of_notMem hnot_in, Finset.card_image_of_injOn hinj,
            Finset.card_erase_of_mem hlast, hTcard]
          omega
        have hU_card : U.card = k := by
          have hinj : Set.InjOn (fun t : Fin N ↦ (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin N))
              ((T'.erase ⟨1, by omega⟩) : Set (Fin N)) := by
            intro x hx y hy hxy
            have hxge : 1 ≤ x.val := by
              rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hx) with rfl | hxm
              · change 1 ≤ N - 1; omega
              · rcases Finset.mem_image.mp hxm with ⟨s, hs, rfl⟩
                have := Finset.min'_le Tmid s hs; dsimp; omega
            have hyge : 1 ≤ y.val := by
              rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hy) with rfl | hym
              · change 1 ≤ N - 1; omega
              · rcases Finset.mem_image.mp hym with ⟨s, hs, rfl⟩
                have := Finset.min'_le Tmid s hs; dsimp; omega
            have hval := congrArg Fin.val hxy
            dsimp at hval
            ext; omega
          rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem h1_in_T', hT'_card]
          omega
        have hU_reach : StarReach (a := a) hN U := ih U hU_pos hU_card
        have hstep := starReach_step_a hN (Or.inl hN2_U) hU_reach
        have hstep_eq : insert ⟨1, by omega⟩
            ((U.filter (fun u ↦ u.val ≠ N - 1)).image
              (fun u ↦ (⟨(u.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))) = T' := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨u, ⟨huU, _⟩, rfl⟩)
            · exact h1_in_T'
            · rcases Finset.mem_image.mp huU with ⟨t, ht, rfl⟩
              have htge : 1 ≤ t.val := by
                rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase ht) with rfl | htm
                · change 1 ≤ N - 1; omega
                · rcases Finset.mem_image.mp htm with ⟨s, hs, rfl⟩
                  have := Finset.min'_le Tmid s hs; dsimp; omega
              have hfin : (⟨((t.val - 1) + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = t := by
                ext; change (t.val - 1 + 1) % N = t.val
                rw [show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt t.isLt]
              rw [hfin]
              exact Finset.mem_of_mem_erase ht
          · intro hxT'
            by_cases hx1 : x = ⟨1, by omega⟩
            · exact Or.inl hx1
            · right
              have hxge : 2 ≤ x.val := by
                have hxne : x.val ≠ 1 := fun h ↦ hx1 (Fin.ext h)
                rcases Finset.mem_insert.mp hxT' with rfl | hxm
                · change 2 ≤ N - 1; omega
                · rcases Finset.mem_image.mp hxm with ⟨s, hs, rfl⟩
                  have := Finset.min'_le Tmid s hs; dsimp at hxne ⊢; omega
              have hxlt := x.isLt
              refine ⟨⟨x.val - 1, by omega⟩, ⟨Finset.mem_image.mpr
                ⟨x, Finset.mem_erase.mpr ⟨hx1, hxT'⟩, rfl⟩, by dsimp; omega⟩, ?_⟩
              ext; change (x.val - 1 + 1) % N = x.val
              rw [show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hxlt]
        rw [hstep_eq] at hstep
        have hT'_cond : ∀ t ∈ T', 1 ≤ t.val ∧ (t.val = N - 1 ∨ t.val + d ≤ N - 2) := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | htm
          · exact ⟨by change 1 ≤ N - 1; omega, Or.inl rfl⟩
          · rcases Finset.mem_image.mp htm with ⟨s, hs, rfl⟩
            have hsge : t₁.val ≤ s.val := Finset.min'_le Tmid s hs
            have hsne : s.val ≠ N - 1 := fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
            have hslt := s.isLt
            exact ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩
        have hshift := starReach_shift_b hab hN d hT'_cond hstep
        have hshift_eq : T'.image (fun t ↦ if t.val = N - 1 then ⟨N - 1, by omega⟩
            else ⟨(t.val + d) % N, Nat.mod_lt _ (by omega)⟩) = T := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨t, ht, rfl⟩
            rcases Finset.mem_insert.mp ht with rfl | htm
            · simpa using hlast
            · rcases Finset.mem_image.mp htm with ⟨s, hs, rfl⟩
              have hsge : t₁.val ≤ s.val := Finset.min'_le Tmid s hs
              have hsne : s.val ≠ N - 1 := fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
              have hslt := s.isLt
              have hne' : s.val - d ≠ N - 1 := by omega
              simp only [hne', ↓reduceIte]
              have hfin : (⟨(s.val - d + d) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = s := by
                ext; change (s.val - d + d) % N = s.val
                rw [show s.val - d + d = s.val by omega, Nat.mod_eq_of_lt hslt]
              rw [hfin]
              exact Finset.mem_of_mem_erase hs
          · intro hxT
            by_cases hxlast : x = ⟨N - 1, by omega⟩
            · subst hxlast
              exact ⟨⟨N - 1, by omega⟩, Finset.mem_insert_self _ _, by simp⟩
            · have hxmid : x ∈ Tmid := Finset.mem_erase.mpr ⟨hxlast, hxT⟩
              have hxge : t₁.val ≤ x.val := Finset.min'_le Tmid x hxmid
              have hxne : x.val ≠ N - 1 := fun h ↦ hxlast (Fin.ext h)
              have hxlt := x.isLt
              refine ⟨⟨x.val - d, by omega⟩, Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨x, hxmid, rfl⟩), ?_⟩
              have hne' : x.val - d ≠ N - 1 := by omega
              simp only [hne', ↓reduceIte]
              ext; change (x.val - d + d) % N = x.val
              rw [show x.val - d + d = x.val by omega, Nat.mod_eq_of_lt hxlt]
        rwa [hshift_eq] at hshift
    -- Now handle arbitrary `T` of card `k + 1`
    intro T hTpos hTcard
    by_cases hlast : (⟨N - 1, by omega⟩ : Fin N) ∈ T
    · exact hwithLast T hTpos hTcard hlast
    · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      let t₁ := T.min' hTne
      have ht₁_mem : t₁ ∈ T := Finset.min'_mem T hTne
      have ht₁_ge : 1 ≤ t₁.val := hTpos t₁ ht₁_mem
      have ht₁_ne : t₁.val ≠ N - 1 := fun h ↦
        hlast ((show t₁ = ⟨N - 1, by omega⟩ from Fin.ext h) ▸ ht₁_mem)
      let d := t₁.val - 1
      let T' := T.image (fun t ↦ (⟨t.val - d, by have := t.isLt; omega⟩ : Fin N))
      have h1_in_T' : (⟨1, by omega⟩ : Fin N) ∈ T' :=
        Finset.mem_image.mpr ⟨t₁, ht₁_mem, by ext; change t₁.val - d = 1; omega⟩
      let U := insert (⟨N - 1, by omega⟩ : Fin N)
        ((T'.erase ⟨1, by omega⟩).image (fun t ↦ (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin N)))
      have hU_pos : ∀ u ∈ U, 1 ≤ u.val := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hum
        · change 1 ≤ N - 1; omega
        · rcases Finset.mem_image.mp hum with ⟨t, ht, rfl⟩
          rcases Finset.mem_erase.mp ht with ⟨htne1, htT'⟩
          rcases Finset.mem_image.mp htT' with ⟨s, hs, rfl⟩
          have hsge : t₁.val ≤ s.val := Finset.min'_le T s hs
          have hne1 : s.val - d ≠ 1 := fun h ↦ htne1 (Fin.ext h)
          change 1 ≤ s.val - d - 1; omega
      have hT'_card : T'.card = k + 1 := by
        have hinj : Set.InjOn (fun t : Fin N ↦ (⟨t.val - d, by have := t.isLt; omega⟩ : Fin N))
            (T : Set (Fin N)) := by
          intro x hx y hy hxy
          have hxge : t₁.val ≤ x.val := Finset.min'_le T x hx
          have hyge : t₁.val ≤ y.val := Finset.min'_le T y hy
          have hval := congrArg Fin.val hxy
          dsimp at hval
          ext; omega
        rw [Finset.card_image_of_injOn hinj, hTcard]
      have hU_card : U.card = k + 1 := by
        have hnot : (⟨N - 1, by omega⟩ : Fin N) ∉
            (T'.erase ⟨1, by omega⟩).image
              (fun t ↦ (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin N)) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨t, ht, htEq⟩
          have htlt := t.isLt
          have hval := congrArg Fin.val htEq
          dsimp at hval
          omega
        have hinj : Set.InjOn (fun t : Fin N ↦ (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin N))
            ((T'.erase ⟨1, by omega⟩) : Set (Fin N)) := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hx) with ⟨sx, hsx, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy) with ⟨sy, hsy, rfl⟩
          have hsxge : t₁.val ≤ sx.val := Finset.min'_le T sx hsx
          have hsyge : t₁.val ≤ sy.val := Finset.min'_le T sy hsy
          have hval := congrArg Fin.val hxy
          dsimp at hval
          ext; change sx.val - d = sy.val - d; omega
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
          Finset.card_erase_of_mem h1_in_T', hT'_card]
        omega
      have hU_reach : StarReach (a := a) hN U :=
        hwithLast U hU_pos hU_card (Finset.mem_insert_self _ _)
      have hstep := starReach_step_a hN (Or.inr (Finset.mem_insert_self _ _)) hU_reach
      have hstep_eq : insert ⟨1, by omega⟩
          ((U.filter (fun u ↦ u.val ≠ N - 1)).image
            (fun u ↦ (⟨(u.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N))) = T' := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨u, ⟨huU, hune⟩, rfl⟩)
          · exact h1_in_T'
          · rcases Finset.mem_insert.mp huU with rfl | hum
            · exact absurd rfl hune
            · rcases Finset.mem_image.mp hum with ⟨t, ht, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_of_mem_erase ht) with ⟨s, hs, rfl⟩
              have hsge : t₁.val ≤ s.val := Finset.min'_le T s hs
              have hslt := s.isLt
              have hfin : (⟨(s.val - d - 1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
                  ⟨s.val - d, by omega⟩ := by
                ext; change (s.val - d - 1 + 1) % N = s.val - d
                rw [show s.val - d - 1 + 1 = s.val - d by omega, Nat.mod_eq_of_lt (by omega)]
              rw [hfin]
              exact Finset.mem_of_mem_erase ht
        · intro hxT'
          by_cases hx1 : x = ⟨1, by omega⟩
          · exact Or.inl hx1
          · right
            rcases Finset.mem_image.mp hxT' with ⟨s, hs, rfl⟩
            have hsge : t₁.val ≤ s.val := Finset.min'_le T s hs
            have hsne : s.val ≠ N - 1 := fun h ↦
              hlast ((show s = ⟨N - 1, by omega⟩ from Fin.ext h) ▸ hs)
            have hslt := s.isLt
            have hne1 : s.val - d ≠ 1 := fun h ↦ hx1 (Fin.ext h)
            refine ⟨⟨s.val - d - 1, by omega⟩, ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨⟨s.val - d, by omega⟩, Finset.mem_erase.mpr ⟨hx1, hxT'⟩, rfl⟩), by dsimp; omega⟩,
              ?_⟩
            ext; change (s.val - d - 1 + 1) % N = s.val - d
            rw [show s.val - d - 1 + 1 = s.val - d by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hstep_eq] at hstep
      have hT'_cond : ∀ t ∈ T', 1 ≤ t.val ∧ (t.val = N - 1 ∨ t.val + d ≤ N - 2) := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
        have hsge : t₁.val ≤ s.val := Finset.min'_le T s hs
        have hsne : s.val ≠ N - 1 := fun h ↦
          hlast ((show s = ⟨N - 1, by omega⟩ from Fin.ext h) ▸ hs)
        have hslt := s.isLt
        exact ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩
      have hshift := starReach_shift_b hab hN d hT'_cond hstep
      have hshift_eq : T'.image (fun t ↦ if t.val = N - 1 then ⟨N - 1, by omega⟩
          else ⟨(t.val + d) % N, Nat.mod_lt _ (by omega)⟩) = T := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨t, ht, rfl⟩
          rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
          have hsge : t₁.val ≤ s.val := Finset.min'_le T s hs
          have hsne : s.val ≠ N - 1 := fun h ↦
            hlast ((show s = ⟨N - 1, by omega⟩ from Fin.ext h) ▸ hs)
          have hslt := s.isLt
          have hne' : s.val - d ≠ N - 1 := by omega
          simp only [hne', ↓reduceIte]
          have hfin : (⟨(s.val - d + d) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = s := by
            ext; change (s.val - d + d) % N = s.val
            rw [show s.val - d + d = s.val by omega, Nat.mod_eq_of_lt hslt]
          rwa [hfin]
        · intro hxT
          have hxge : t₁.val ≤ x.val := Finset.min'_le T x hxT
          have hxne : x.val ≠ N - 1 := fun h ↦
            hlast ((show x = ⟨N - 1, by omega⟩ from Fin.ext h) ▸ hxT)
          have hxlt := x.isLt
          refine ⟨⟨x.val - d, by omega⟩, Finset.mem_image.mpr ⟨x, hxT, rfl⟩, ?_⟩
          have hne' : x.val - d ≠ N - 1 := by omega
          simp only [hne', ↓reduceIte]
          ext; change (x.val - d + d) % N = x.val
          rw [show x.val - d + d = x.val by omega, Nat.mod_eq_of_lt hxlt]
      rwa [hshift_eq] at hshift

/-- **Theorem 12 (tightness)** (`main.tex:612-636`): for every `1 ≤ n` and binary alphabet
`|Σ| ≥ 2`, there exists a language `L` accepted by an `n`-state AFA such that every BFA accepting
`L∗` has at least `2^n` states. -/
theorem thm_star_afa_to_bfa_tight {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Language α, HasAFA L n ∧ ∀ k : ℕ, HasBFA (KStar.kstar L) k → 2 ^ n ≤ k := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hba : b ≠ a := Ne.symm hab
  by_cases hn1 : n = 1
  · subst hn1
    -- For n = 1: 2-state DFA (1 final state) accepting words with an odd number of `a`'s.
    let D : DFA α Bool :=
      { step := fun q sym ↦ if sym = a then !q else q
        start := false
        accept := {true} }
    have hD_fin : Nat.card D.accept = 1 := by
      rw [Nat.card_eq_fintype_card]
      change Fintype.card { x : Bool // x = true } = 1
      exact Fintype.card_subtype_eq true
    have hL_afa : HasAFA D.accepts.reverse 1 := by
      apply co_dfa_to_afa (le_refl 1)
      exact hasDFAWithFinal_iff.mpr ⟨Bool, inferInstance, inferInstance, D,
        by simp, by rw [hD_fin]; norm_num, rfl⟩
    refine ⟨D.accepts.reverse, hL_afa, fun k hk ↦ ?_⟩
    have hrev_kstar : (KStar.kstar D.accepts.reverse).reverse = KStar.kstar D.accepts := by
      ext w
      simp only [Language.mem_reverse, Language.mem_kstar]
      constructor
      · rintro ⟨L', hflat, hL'⟩
        refine ⟨L'.reverse.map List.reverse, ?_, fun y hy ↦ ?_⟩
        · rw [List.map_reverse, ← List.reverse_flatten, ← hflat, List.reverse_reverse]
        · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          exact hL' z (List.mem_reverse.mp hz)
      · rintro ⟨L', hflat, hL'⟩
        refine ⟨L'.reverse.map List.reverse, ?_, fun y hy ↦ ?_⟩
        · rw [List.map_reverse, ← List.reverse_flatten, ← hflat]
        · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          rw [List.reverse_reverse]
          exact hL' z (List.mem_reverse.mp hz)
    have ha_in : [a] ∈ D.accepts := by simp [D, DFA.mem_accepts]
    have hba_in : [b, a] ∈ D.accepts := by simp [D, DFA.mem_accepts, DFA.eval, hba]
    have hab_in : [a, b] ∈ D.accepts := by simp [D, DFA.mem_accepts, DFA.eval, hba]
    have hb_not : ∀ w : List α, (∀ c ∈ w, c = b) → w ∉ D.accepts := by
      intro w hw
      have hev : D.eval w = false := by
        induction w using List.reverseRecOn with
        | nil => rfl
        | append_singleton w c ih =>
          rw [DFA.eval_append_singleton, ih (fun x hx ↦ hw x (by simp [hx]))]
          have hc : c = b := hw c (by simp)
          simp [D, hc, hba]
      simp [DFA.mem_accepts, hev, D]
    have hb_kstar_not : ∀ w : List α, w ≠ [] → (∀ c ∈ w, c = b) → w ∉ KStar.kstar D.accepts := by
      intro w hne hw hmem
      rcases Language.mem_kstar_iff_exists_nonempty.mp hmem with ⟨L', hflat, hL'⟩
      cases L' with
      | nil => exact hne (by simpa using hflat)
      | cons x xs =>
        rcases hL' x (List.mem_cons_self ..) with ⟨hx, _⟩
        exact hb_not x (fun c hc ↦ hw c (by
          rw [hflat]; exact List.mem_flatten.mpr ⟨x, List.mem_cons_self .., hc⟩)) hx
    -- 3 pairwise distinct left quotients of KStar.kstar D.accepts: [], [b], [a]
    let ws : Fin 3 → List α
      | ⟨0, _⟩ => []
      | ⟨1, _⟩ => [b]
      | ⟨2, _⟩ => [a]
    have hpair : Pairwise fun i j : Fin 3 ↦
        (KStar.kstar D.accepts.reverse).reverse.leftQuotient (ws i) ≠
        (KStar.kstar D.accepts.reverse).reverse.leftQuotient (ws j) := by
      rw [hrev_kstar]
      intro i j hne heq
      have hiff : ∀ u, u ∈ (KStar.kstar D.accepts).leftQuotient (ws i) ↔
          u ∈ (KStar.kstar D.accepts).leftQuotient (ws j) := fun u ↦ by rw [heq]
      fin_cases i <;> fin_cases j
      · exact hne rfl
      · have h0 := (hiff []).mp (by simp [ws, Language.nil_mem_kstar])
        exact hb_kstar_not [b] (by simp) (by simp)
          (by simpa [ws, Language.mem_leftQuotient] using h0)
      · have h2 := (hiff [b]).mpr (by
          simp only [ws, Language.mem_leftQuotient]
          exact Language.join_mem_kstar (L := [[a, b]]) (by simpa using hab_in))
        exact hb_kstar_not [b] (by simp) (by simp)
          (by simpa [ws, Language.mem_leftQuotient] using h2)
      · have h0 := (hiff []).mpr (by simp [ws, Language.nil_mem_kstar])
        exact hb_kstar_not [b] (by simp) (by simp)
          (by simpa [ws, Language.mem_leftQuotient] using h0)
      · exact hne rfl
      · have h2 := (hiff []).mpr (by
          simp only [ws, Language.mem_leftQuotient, List.append_nil]
          exact Language.join_mem_kstar (L := [[a]]) (by simpa using ha_in))
        exact hb_kstar_not [b] (by simp) (by simp)
          (by simpa [ws, Language.mem_leftQuotient] using h2)
      · have h2 := (hiff [b]).mp (by
          simp only [ws, Language.mem_leftQuotient]
          exact Language.join_mem_kstar (L := [[a, b]]) (by simpa using hab_in))
        exact hb_kstar_not [b] (by simp) (by simp)
          (by simpa [ws, Language.mem_leftQuotient] using h2)
      · have h2 := (hiff []).mp (by
          simp only [ws, Language.mem_leftQuotient, List.append_nil]
          exact Language.join_mem_kstar (L := [[a]]) (by simpa using ha_in))
        exact hb_kstar_not [b] (by simp) (by simp)
          (by simpa [ws, Language.mem_leftQuotient] using h2)
      · exact hne rfl
    rcases hasBFA_iff.mp hk with ⟨σ, _, _, M, hMcard, hMacc⟩
    rw [← hMcard]
    exact bfa_card_ge_of_rev_leftQuotient (by omega) M hMacc ws hpair (by simp)
  · -- n ≥ 2: N = 2^n ≥ 4, even
    have hn2 : 2 ≤ n := by omega
    let N := 2 ^ n
    have hN : 4 ≤ N := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn2
    have heven : N % 2 = 0 := by
      have hpow : N = 2 * 2 ^ (n - 1) := by
        dsimp [N]
        conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
      omega
    let D := palDFA a N hN
    have hL_afa : HasAFA D.accepts.reverse n := by
      apply co_dfa_to_afa hn
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
      refine hasDFAWithFinal_iff.mpr
        ⟨Fin N, inferInstance, inferInstance, D, Fintype.card_fin N, ?_, rfl⟩
      rw [palDFA_accept_card hN heven]
      have hpow : N = 2 * 2 ^ (n - 1) := by
        dsimp [N]
        conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
      omega
    refine ⟨D.accepts.reverse, hL_afa, fun k hk ↦ ?_⟩
    have hrev_kstar : (KStar.kstar D.accepts.reverse).reverse = (starDFA D).accepts := by
      rw [starDFA_accepts]
      ext w
      simp only [Language.mem_reverse, Language.mem_kstar]
      constructor
      · rintro ⟨L', hflat, hL'⟩
        refine ⟨L'.reverse.map List.reverse, ?_, fun y hy ↦ ?_⟩
        · rw [List.map_reverse, ← List.reverse_flatten, ← hflat, List.reverse_reverse]
        · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          exact hL' z (List.mem_reverse.mp hz)
      · rintro ⟨L', hflat, hL'⟩
        refine ⟨L'.reverse.map List.reverse, ?_, fun y hy ↦ ?_⟩
        · rw [List.map_reverse, ← List.reverse_flatten, ← hflat]
        · rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          rw [List.reverse_reverse]
          exact hL' z (List.mem_reverse.mp hz)
    -- Index 2^(N-1) + 1 reachable states by `Option (Finset (Fin (N - 1)))`
    let liftSet (S : Finset (Fin (N - 1))) : Finset (Fin N) :=
      S.image (fun i ↦ ⟨i.val + 1, by have := i.isLt; omega⟩)
    have hlift_pos : ∀ (S : Finset (Fin (N - 1))) (t : Fin N), t ∈ liftSet S → 1 ≤ t.val := by
      intro S t ht
      rcases Finset.mem_image.mp ht with ⟨i, _, rfl⟩
      dsimp; omega
    have hreach : ∀ S : Finset (Fin (N - 1)), StarReach (a := a) hN (liftSet S) :=
      fun S ↦ starReach_all hba hN (liftSet S).card (liftSet S) (hlift_pos S) rfl
    choose wS hwS using hreach
    let ws : Option (Finset (Fin (N - 1))) → List α
      | none => []
      | some S => wS S
    have hev_ws : ∀ x : Option (Finset (Fin (N - 1))),
        (starDFA (palDFA a N hN)).eval (ws x) =
          match x with
          | none => none
          | some S => mkStarZero hN (liftSet S : Set (Fin N)) := by
      intro x
      cases x with
      | none => exact starDFA_start _
      | some S => exact hwS S
    have hpair : Pairwise fun x y : Option (Finset (Fin (N - 1))) ↦
        (KStar.kstar D.accepts.reverse).reverse.leftQuotient (ws x) ≠
        (KStar.kstar D.accepts.reverse).reverse.leftQuotient (ws y) := by
      rw [hrev_kstar]
      intro x y hne heq
      apply hne
      have hiff : ∀ u, (starDFA (palDFA a N hN)).evalFrom
          ((starDFA (palDFA a N hN)).eval (ws x)) u ∈ (starDFA (palDFA a N hN)).accept ↔
          (starDFA (palDFA a N hN)).evalFrom
          ((starDFA (palDFA a N hN)).eval (ws y)) u ∈ (starDFA (palDFA a N hN)).accept := by
        intro u
        have h : u ∈ (starDFA D).accepts.leftQuotient (ws x) ↔
            u ∈ (starDFA D).accepts.leftQuotient (ws y) := by rw [heq]
        simpa only [Language.mem_leftQuotient, DFA.mem_accepts, DFA.eval,
          DFA.evalFrom_of_append] using h
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some Sy =>
          by_cases hSy : Sy = ∅
          · subst hSy
            have h0 := hiff []
            rw [hev_ws none, hev_ws (some ∅), DFA.evalFrom_nil, DFA.evalFrom_nil] at h0
            have hacc_y := h0.mp (starDFA_mem_accept_none _)
            change some ⟨insert ⟨0, by omega⟩ (liftSet ∅ : Set (Fin N)), _⟩ ∈
              (starDFA (palDFA a N hN)).accept at hacc_y
            rw [starDFA_mem_accept_some] at hacc_y
            rcases hacc_y with ⟨q, hq, hqacc⟩
            simp only [liftSet, Finset.image_empty, Finset.coe_empty, Set.mem_insert_iff,
              Set.mem_empty_iff_false, or_false] at hq
            subst hq
            change N / 2 ≤ 0 at hqacc
            omega
          · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSy
            let q : Fin N := ⟨i.val + 1, by have := i.isLt; omega⟩
            have hdist := hiff (List.replicate (N - 1 - q.val) a ++ List.replicate (N - 2) b)
            rw [hev_ws none, hev_ws (some Sy),
              starPal_distinguish hba hN _ q (by dsimp [q]; omega),
              starPal_distinguish hba hN _ q (by dsimp [q]; omega)] at hdist
            have hq_in : q ∈ starBase (mkStarZero (a := a) hN (liftSet Sy : Set (Fin N))) :=
              Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
            have hq_none := hdist.mpr hq_in
            change q ∈ ({⟨0, by omega⟩} : Set (Fin N)) at hq_none
            have := congrArg Fin.val (Set.mem_singleton_iff.mp hq_none)
            dsimp [q] at this; omega
      | some Sx =>
        cases y with
        | none =>
          by_cases hSx : Sx = ∅
          · subst hSx
            have h0 := hiff []
            rw [hev_ws (some ∅), hev_ws none, DFA.evalFrom_nil, DFA.evalFrom_nil] at h0
            have hacc_x := h0.mpr (starDFA_mem_accept_none _)
            change some ⟨insert ⟨0, by omega⟩ (liftSet ∅ : Set (Fin N)), _⟩ ∈
              (starDFA (palDFA a N hN)).accept at hacc_x
            rw [starDFA_mem_accept_some] at hacc_x
            rcases hacc_x with ⟨q, hq, hqacc⟩
            simp only [liftSet, Finset.image_empty, Finset.coe_empty, Set.mem_insert_iff,
              Set.mem_empty_iff_false, or_false] at hq
            subst hq
            change N / 2 ≤ 0 at hqacc
            omega
          · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSx
            let q : Fin N := ⟨i.val + 1, by have := i.isLt; omega⟩
            have hdist := hiff (List.replicate (N - 1 - q.val) a ++ List.replicate (N - 2) b)
            rw [hev_ws (some Sx), hev_ws none,
              starPal_distinguish hba hN _ q (by dsimp [q]; omega),
              starPal_distinguish hba hN _ q (by dsimp [q]; omega)] at hdist
            have hq_in : q ∈ starBase (mkStarZero (a := a) hN (liftSet Sx : Set (Fin N))) :=
              Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
            have hq_none := hdist.mp hq_in
            change q ∈ ({⟨0, by omega⟩} : Set (Fin N)) at hq_none
            have := congrArg Fin.val (Set.mem_singleton_iff.mp hq_none)
            dsimp [q] at this; omega
        | some Sy =>
          congr 1
          ext i
          let q : Fin N := ⟨i.val + 1, by have := i.isLt; omega⟩
          have hdist := hiff (List.replicate (N - 1 - q.val) a ++ List.replicate (N - 2) b)
          rw [hev_ws (some Sx), hev_ws (some Sy),
            starPal_distinguish hba hN _ q (by dsimp [q]; omega),
            starPal_distinguish hba hN _ q (by dsimp [q]; omega)] at hdist
          have hmem_iff : ∀ S : Finset (Fin (N - 1)),
              q ∈ starBase (mkStarZero (a := a) hN (liftSet S : Set (Fin N))) ↔ i ∈ S := by
            intro S
            change q ∈ insert (⟨0, by omega⟩ : Fin N) (liftSet S : Set (Fin N)) ↔ i ∈ S
            simp only [Set.mem_insert_iff, Finset.mem_coe, liftSet, Finset.mem_image]
            constructor
            · rintro (hq0 | ⟨j, hj, hjq⟩)
              · have := congrArg Fin.val hq0; dsimp [q] at this; omega
              · have hji : j = i := by
                  ext; have := congrArg Fin.val hjq; dsimp [q] at this; omega
                exact hji ▸ hj
            · intro hi; exact Or.inr ⟨i, hi, rfl⟩
          rwa [hmem_iff Sx, hmem_iff Sy] at hdist
    rcases hasBFA_iff.mp hk with ⟨σ, _, _, M, hMcard, hMacc⟩
    rw [← hMcard]
    refine bfa_card_ge_of_rev_leftQuotient (by omega) M hMacc ws hpair ?_
    rw [Fintype.card_option, Fintype.card_finset, Fintype.card_fin]
    dsimp [N]
    omega

end StarLowerBound

end Papers.arxiv_2309_02748
