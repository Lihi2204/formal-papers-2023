module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs

import Papers.arxiv_2301_03708.MatrixSemigroup
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Exact `2^n - 1` Lower Bound for NFA vs. PNFA (Theorem 2 / Leung 1998)

Formalization and unconditional proof of Theorem 2 of `arXiv:2301.03708` (citing Leung 1998):
for every `n : ℕ`, there exists an `n`-state NFA `leungNFA n` over the 3-letter alphabet `Fin 3`
such that any polynomially ambiguous NFA (PNFA) recognizing its language has at least `2 ^ n - 1`
states.

## Proof overview

For `n ≥ 1`, `leungNFA n` has states `Fin n`, start `{0}`, accept `{0}`, and transitions:
- `0` (`a`): cyclic shift `i ↦ i + 1 (mod n)`,
- `1` (`b`): kill state `0`, preserve `i ≠ 0`,
- `2` (`c`): complete transition `i ↦ Fin n`.

Given any PNFA `B` with `B.accepts = (leungNFA n).accepts`:
1. Trim `B` to `M := trimNFA B` (`≤ |Q|` states). Every SCC of `M` is unambiguous.
2. By topological killer-chain elimination, there is a universal SCC `C` satisfying
   `sccMatrix M C w ≠ 0 ↔ NonZeroWord n w`.
3. Taking a minimal-rank `w₀` with `NonZeroWord n w₀` and an idempotent power `z = (c w₀ c)^p`,
   `E := sccMatrix M C z = A * B` (`B * A = 1`, `rank E = |R| = r ≥ 1`), and for every `w` with
   `NonZeroWord n w`, `P(w) = B * sccMatrix M C w * A` is a permutation matrix on `R`, so its
   entry sum is `r`.
4. Using diagonal filter words `diagWord n S` (`S ⊆ Fin n` nonempty), the `(2^n - 1) × (2^n - 1)`
   intersection indicator matrix `K_{S, T} = [S ∩ T ≠ ∅]` satisfies `r • K = U * V` through
   `sccStates M C`. By inclusion-exclusion `K = Zᵀ * D * Z`, `K` has full rank `2^n - 1`,
   forcing `2^n - 1 ≤ |sccStates M C| ≤ |Q|`.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. The `n`-State Witness NFA `leungNFA` -/

/-- The `n`-state NFA `A_n` over `Fin 3` (`0 = a` cyclic shift, `1 = b` kill `0`, `2 = c`
all-ones), with start state `0` and accept state `0` (empty when `n = 0`). -/
def leungNFA (n : ℕ) : NFA (Fin 3) (Fin n) where
  step s a :=
    match a.1 with
    | 0 => {⟨(s.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩}
    | 1 => if s.1 = 0 then ∅ else {s}
    | _ => Set.univ
  start := {s | s.1 = 0}
  accept := {s | s.1 = 0}

/-- A word `w : List (Fin 3)` is *nonzero* for `leungNFA n` if it induces at least one
state-to-state transition in `leungNFA n`. -/
private def NonZeroWord (n : ℕ) (w : List (Fin 3)) : Prop :=
  ∃ p q : Fin n, q ∈ (leungNFA n).evalFrom {p} w

private theorem leungNFA_step_zero {n : ℕ} (s : Fin n) :
    (leungNFA n).step s 0 =
      {⟨(s.1 + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos s).ne')⟩} :=
  rfl

private theorem leungNFA_step_one {n : ℕ} (s : Fin n) :
    (leungNFA n).step s 1 = if s.1 = 0 then ∅ else {s} :=
  rfl

private theorem leungNFA_step_two {n : ℕ} (s : Fin n) :
    (leungNFA n).step s 2 = Set.univ :=
  rfl

private theorem leungNFA_evalFrom_replicate_zero {n : ℕ} (hn : 0 < n) (k : ℕ) (s : Fin n) :
    (leungNFA n).evalFrom {s} (List.replicate k (0 : Fin 3)) =
      {⟨(s.1 + k) % n, Nat.mod_lt _ hn⟩} := by
  induction k generalizing s with
  | zero =>
    simp [Nat.mod_eq_of_lt s.2]
  | succ k ih =>
    rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton, leungNFA_step_zero, ih]
    congr 1
    apply Fin.ext
    simp only [Nat.mod_add_mod]
    congr 1
    omega

/-- The word `killWord n j` kills state `j` and acts as the identity on all other states. -/
private def killWord (n : ℕ) (j : Fin n) : List (Fin 3) :=
  List.replicate ((n - j.1) % n) 0 ++ [1] ++ List.replicate j.1 0

private theorem leungNFA_evalFrom_killWord {n : ℕ} (hn : 0 < n) (j s : Fin n) :
    (leungNFA n).evalFrom {s} (killWord n j) = if s = j then ∅ else {s} := by
  unfold killWord
  rw [NFA.evalFrom_append, NFA.evalFrom_append, leungNFA_evalFrom_replicate_zero hn,
    NFA.evalFrom_singleton, NFA.stepSet_singleton, leungNFA_step_one]
  have hmod : (s.1 + (n - j.1) % n) % n = 0 ↔ s = j := by
    rw [Nat.add_mod_mod]
    constructor
    · intro h
      have h1 : s.1 + (n - j.1) < 2 * n := by omega
      have hdiv : n ∣ s.1 + (n - j.1) := Nat.dvd_of_mod_eq_zero h
      obtain ⟨t, ht⟩ := hdiv
      have ht_lt : t < 2 := by nlinarith
      have ht_cases : t = 0 ∨ t = 1 := by omega
      rcases ht_cases with rfl | rfl
      · omega
      · apply Fin.ext; omega
    · intro h
      subst h
      have : s.1 + (n - s.1) = n := Nat.add_sub_of_le (le_of_lt s.2)
      rw [this, Nat.mod_self]
  by_cases hsj : s = j
  · have h0 : (s.1 + (n - j.1) % n) % n = 0 := hmod.mpr hsj
    simp only [h0, ↓reduceIte]
    simp only [hsj, ↓reduceIte]
    have hempty : ∀ w : List (Fin 3), (leungNFA n).evalFrom ∅ w = ∅ := by
      intro w
      induction w with
      | nil => rfl
      | cons a w ih => simp [ih]
    exact hempty _
  · have hne : (s.1 + (n - j.1) % n) % n ≠ 0 := fun h => hsj (hmod.mp h)
    simp only [hne, ↓reduceIte, hsj]
    rw [leungNFA_evalFrom_replicate_zero hn]
    congr 1
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc]
    have hsum : (n - j.1) % n + j.1 ≡ 0 [MOD n] := by
      change ((n - j.1) % n + j.1) % n = 0 % n
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_of_lt j.2), Nat.mod_self, Nat.zero_mod]
    have : (s.1 + ((n - j.1) % n + j.1)) % n = s.1 % n := by
      rw [Nat.add_mod, hsum, Nat.zero_mod, add_zero, Nat.mod_mod]
    rw [this, Nat.mod_eq_of_lt s.2]

private theorem leungNFA_evalFrom_flatMap_killWord {n : ℕ} (hn : 0 < n)
    (ks : List (Fin n)) (s : Fin n) :
    (leungNFA n).evalFrom {s} (ks.flatMap (killWord n)) = if s ∈ ks then ∅ else {s} := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.flatMap_cons, NFA.evalFrom_append, leungNFA_evalFrom_killWord hn]
    by_cases hsk : s = k
    · simp only [hsk, ↓reduceIte, List.mem_cons, true_or]
      have hempty : ∀ w : List (Fin 3), (leungNFA n).evalFrom ∅ w = ∅ := by
        intro w
        induction w with
        | nil => rfl
        | cons a w ihw => simp [ihw]
      exact hempty _
    · simp only [hsk, ↓reduceIte, List.mem_cons, false_or]
      exact ih

/-- Diagonal filter word `d_S`: acts as the identity on states in `S` and kills states outside
`S`. -/
private def diagWord (n : ℕ) (S : Finset (Fin n)) : List (Fin 3) :=
  ((List.finRange n).filter fun j => decide (j ∉ S)).flatMap (killWord n)

private theorem leungNFA_evalFrom_diagWord {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n)) (s : Fin n) :
    (leungNFA n).evalFrom {s} (diagWord n S) = if s ∈ S then {s} else ∅ := by
  unfold diagWord
  rw [leungNFA_evalFrom_flatMap_killWord hn]
  by_cases hs : s ∈ S
  · simp [hs]
  · simp [hs]

private theorem nonZeroWord_diagWord_append_iff {n : ℕ} (hn : 0 < n) (S T : Finset (Fin n)) :
    NonZeroWord n (diagWord n S ++ diagWord n T) ↔ (S ∩ T).Nonempty := by
  unfold NonZeroWord
  constructor
  · rintro ⟨p, q, hq⟩
    rw [NFA.evalFrom_append, leungNFA_evalFrom_diagWord hn] at hq
    by_cases hpS : p ∈ S
    · simp only [hpS, ↓reduceIte, leungNFA_evalFrom_diagWord hn] at hq
      by_cases hpT : p ∈ T
      · exact ⟨p, Finset.mem_inter.mpr ⟨hpS, hpT⟩⟩
      · simp [hpT] at hq
    · simp only [hpS, ↓reduceIte] at hq
      have hempty : ∀ w : List (Fin 3), (leungNFA n).evalFrom ∅ w = ∅ := by
        intro w
        induction w with
        | nil => rfl
        | cons a w ih => simp [ih]
      rw [hempty] at hq
      exact False.elim hq
  · rintro ⟨p, hp⟩
    obtain ⟨hpS, hpT⟩ := Finset.mem_inter.mp hp
    refine ⟨p, p, ?_⟩
    rw [NFA.evalFrom_append, leungNFA_evalFrom_diagWord hn]
    simp only [hpS, ↓reduceIte, leungNFA_evalFrom_diagWord hn, hpT]
    rfl

private theorem leungNFA_evalFrom_two_nonempty {n : ℕ} (p q : Fin n) :
    q ∈ (leungNFA n).evalFrom {p} [2] := by
  rw [NFA.evalFrom_singleton, NFA.stepSet_singleton, leungNFA_step_two]
  trivial

private theorem nonZeroWord_of_mem_accepts {n : ℕ} {u w v : List (Fin 3)}
    (h : u ++ w ++ v ∈ (leungNFA n).accepts) : NonZeroWord n w := by
  rw [NFA.mem_accepts, NFA.evalFrom_append, NFA.evalFrom_append] at h
  obtain ⟨t, _, ht⟩ := h
  rw [NFA.mem_evalFrom_iff_exists] at ht
  obtain ⟨q, hq, _⟩ := ht
  rw [NFA.mem_evalFrom_iff_exists] at hq
  obtain ⟨p, _, hpq⟩ := hq
  exact ⟨p, q, hpq⟩

private theorem mem_accepts_of_sandwich_two {n : ℕ} (hn : 0 < n) {w : List (Fin 3)}
    (hw : NonZeroWord n w) : [2] ++ w ++ [2] ∈ (leungNFA n).accepts := by
  obtain ⟨p, q, hpq⟩ := hw
  rw [NFA.mem_accepts]
  refine ⟨⟨0, hn⟩, rfl, ?_⟩
  rw [NFA.evalFrom_append, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
  refine ⟨q, ?_, leungNFA_evalFrom_two_nonempty q ⟨0, hn⟩⟩
  rw [NFA.mem_evalFrom_iff_exists]
  refine ⟨p, ?_, hpq⟩
  rw [NFA.mem_evalFrom_iff_exists]
  exact ⟨⟨0, hn⟩, rfl, leungNFA_evalFrom_two_nonempty ⟨0, hn⟩ p⟩

private theorem nonZeroWord_chain_two {n : ℕ} (hn : 0 < n) (z : ℕ → List (Fin 3))
    (hz : ∀ i, NonZeroWord n (z i)) :
    ∀ k : ℕ, (Nat.rec (motive := fun _ => List (Fin 3)) [2]
      (fun i acc => acc ++ z i ++ [2]) k) ∈ (leungNFA n).accepts := by
  have hreach : ∀ k : ℕ, ∀ p q : Fin n,
      q ∈ (leungNFA n).evalFrom {p}
        (Nat.rec (motive := fun _ => List (Fin 3)) [2] (fun i acc => acc ++ z i ++ [2]) k) := by
    intro k
    induction k with
    | zero =>
      intro p q
      exact leungNFA_evalFrom_two_nonempty p q
    | succ k ih =>
      intro p q
      change q ∈ (leungNFA n).evalFrom {p}
        ((Nat.rec (motive := fun _ => List (Fin 3)) [2]
          (fun i acc => acc ++ z i ++ [2]) k ++ z k) ++ [2])
      obtain ⟨r₁, r₂, hr⟩ := hz k
      rw [NFA.evalFrom_append, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      refine ⟨r₂, ?_, leungNFA_evalFrom_two_nonempty r₂ q⟩
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨r₁, ih p r₁, hr⟩
  intro k
  rw [NFA.mem_accepts]
  refine ⟨⟨0, hn⟩, rfl, ?_⟩
  rw [NFA.mem_evalFrom_iff_exists]
  exact ⟨⟨0, hn⟩, rfl, hreach k ⟨0, hn⟩ ⟨0, hn⟩⟩

/-! ## 2. Inclusion-Exclusion Full Rank of the Intersection Indicator Matrix -/

private abbrev NonemptySub (n : ℕ) := {S : Finset (Fin n) // S.Nonempty}

private theorem card_nonemptySub (n : ℕ) : Fintype.card (NonemptySub n) = 2 ^ n - 1 := by
  classical
  have h1 : Fintype.card (NonemptySub n) =
      (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty).card :=
    Fintype.card_subtype _
  have h2 : Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty) =
      (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ X ∈ A.powerset, (-1 : ℚ) ^ X.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro X hX Y hY heq
        have hXa : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
        have hYa : a ∉ Y := fun h => ha (Finset.mem_powerset.mp hY h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert hXa, Finset.erase_insert hYa] using this)]
      have hterm : ∑ X ∈ s.powerset, (-1 : ℚ) ^ (insert a X).card =
          - ∑ X ∈ s.powerset, (-1 : ℚ) ^ X.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun X hX => ?_
        have hXa : a ∉ X := fun h => ha (Finset.mem_powerset.mp hX h)
        rw [Finset.card_insert_of_notMem hXa, pow_succ]
        ring
      rw [hterm, add_neg_cancel]
      simp [Finset.insert_ne_empty]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a X))

private theorem sum_nonempty_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ X ∈ A.powerset.erase ∅, (-1 : ℚ) ^ (X.card - 1) = if A.Nonempty then 1 else 0 := by
  by_cases hA : A.Nonempty
  · have hne : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hA
    have h0 := sum_powerset_neg_one_pow A
    simp only [hne, ↓reduceIte] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset A)] at h0
    simp only [Finset.card_empty, pow_zero] at h0
    have hneg : ∑ X ∈ A.powerset.erase ∅, (-1 : ℚ) ^ X.card =
        - ∑ X ∈ A.powerset.erase ∅, (-1 : ℚ) ^ (X.card - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXne : X ≠ ∅ := (Finset.mem_erase.mp hX).1
      have hpos : 1 ≤ X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXne)
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
      ring
    rw [hneg] at h0
    simp only [hA, ↓reduceIte]
    linarith
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe
    simp

/-- The `(2^n - 1) × (2^n - 1)` intersection indicator matrix over `ℚ` has full rank `2^n - 1`. -/
private theorem rank_interIndicatorMatrix (n : ℕ) :
    let K : Matrix (NonemptySub n) (NonemptySub n) ℚ :=
      Matrix.of fun S T => if (S.1 ∩ T.1).Nonempty then 1 else 0
    K.rank = 2 ^ n - 1 := by
  classical
  intro K
  let Z : Matrix (NonemptySub n) (NonemptySub n) ℚ :=
    Matrix.of fun X S => if X.1 ⊆ S.1 then 1 else 0
  let D : Matrix (NonemptySub n) (NonemptySub n) ℚ :=
    Matrix.diagonal fun X => (-1 : ℚ) ^ (X.1.card - 1)
  have hfac : Z.transpose * D * Z = K := by
    ext S T
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Z, D, K,
      Matrix.of_apply]
    have hsum : ∑ X : NonemptySub n,
        (∑ Y : NonemptySub n, (if Y.1 ⊆ S.1 then (1 : ℚ) else 0) *
          (if Y = X then (-1 : ℚ) ^ (Y.1.card - 1) else 0)) *
        (if X.1 ⊆ T.1 then 1 else 0) =
        ∑ X : NonemptySub n,
          if X.1 ⊆ S.1 ∧ X.1 ⊆ T.1 then (-1 : ℚ) ^ (X.1.card - 1) else 0 := by
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_eq_single X]
      · simp only [↓reduceIte]
        by_cases h1 : X.1 ⊆ S.1 <;> by_cases h2 : X.1 ⊆ T.1 <;> simp [h1, h2]
      · intro Y _ hYX
        simp [hYX]
      · intro hX
        exact absurd (Finset.mem_univ X) hX
    rw [hsum]
    have hsub :
        (∑ X : NonemptySub n,
          if X.1 ⊆ S.1 ∧ X.1 ⊆ T.1 then (-1 : ℚ) ^ (X.1.card - 1) else 0) =
        ∑ X ∈ (S.1 ∩ T.1).powerset.erase ∅, (-1 : ℚ) ^ (X.card - 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun X _ => X.1) ?_ ?_ ?_ ?_
      · intro X hX
        have hst := (Finset.mem_filter.mp hX).2
        exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp X.2,
          Finset.mem_powerset.mpr (Finset.subset_inter hst.1 hst.2)⟩
      · intro X₁ _ X₂ _ heq
        exact Subtype.ext heq
      · intro X hX
        obtain ⟨hne, hpow⟩ := Finset.mem_erase.mp hX
        have hsub' := Finset.mem_powerset.mp hpow
        exact ⟨⟨X, Finset.nonempty_iff_ne_empty.mpr hne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨Finset.subset_inter_iff.mp hsub' |>.1, Finset.subset_inter_iff.mp hsub' |>.2⟩⟩, rfl⟩
      · intro _ _; rfl
    rw [hsub, sum_nonempty_powerset_neg_one_pow]
  -- Show `Z.mulVecLin`, `D.mulVecLin`, `Zᵀ.mulVecLin` are all injective.
  have hZ_inj : Function.Injective Z.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- Strong downward induction on `n - X.1.card`.
    have hzero : ∀ d : ℕ, ∀ X : NonemptySub n, n - X.1.card = d → v X = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro X hXd
        have hrow := congrFun hv X
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Z, Matrix.of_apply,
          Pi.zero_apply] at hrow
        have hsum : ∑ S : NonemptySub n, (if X.1 ⊆ S.1 then (1 : ℚ) else 0) * v S = v X := by
          rw [Finset.sum_eq_single X]
          · simp
          · intro S _ hSX
            by_cases hsub : X.1 ⊆ S.1
            · have hlt : X.1.card < S.1.card := Finset.card_lt_card
                (lt_of_le_of_ne hsub (fun heq => hSX (Subtype.ext heq.symm)))
              have hS_le : S.1.card ≤ n := by
                simpa using Finset.card_le_univ S.1
              have hvS : v S = 0 := ih (n - S.1.card) (by omega) S rfl
              simp [hvS]
            · simp [hsub]
          · intro hX; exact absurd (Finset.mem_univ X) hX
        rw [hsum] at hrow
        exact hrow
    funext X
    exact hzero (n - X.1.card) X rfl
  have hZt_inj : Function.Injective Z.transpose.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hzero : ∀ d : ℕ, ∀ S : NonemptySub n, S.1.card = d → v S = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro S hSd
        have hrow := congrFun hv S
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Z, Matrix.of_apply, Pi.zero_apply] at hrow
        have hsum : ∑ X : NonemptySub n, (if X.1 ⊆ S.1 then (1 : ℚ) else 0) * v X = v S := by
          rw [Finset.sum_eq_single S]
          · simp
          · intro X _ hXS
            by_cases hsub : X.1 ⊆ S.1
            · have hlt : X.1.card < S.1.card := Finset.card_lt_card
                (lt_of_le_of_ne hsub (fun heq => hXS (Subtype.ext heq)))
              have hvX : v X = 0 := ih X.1.card (by omega) X rfl
              simp [hvX]
            · simp [hsub]
          · intro hS; exact absurd (Finset.mem_univ S) hS
        rw [hsum] at hrow
        exact hrow
    funext S
    exact hzero S.1.card S rfl
  have hD_inj : Function.Injective D.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext X
    have hrow := congrFun hv X
    simp only [Matrix.mulVecLin_apply, D, Matrix.mulVec_diagonal, Pi.zero_apply] at hrow
    have hne : (-1 : ℚ) ^ (X.1.card - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hrow).resolve_left hne
  have hK_inj : Function.Injective K.mulVecLin := by
    rw [← hfac]
    have hcomp : (Z.transpose * D * Z).mulVecLin =
        Z.transpose.mulVecLin.comp (D.mulVecLin.comp Z.mulVecLin) := by
      ext v i
      simp
    rw [hcomp]
    exact hZt_inj.comp (hD_inj.comp hZ_inj)
  have hker : LinearMap.ker K.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hK_inj
  have hrank := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, card_nonemptySub] at hrank
  exact hrank

/-! ## 3. Main Theorem 2 (Leung 1998) -/

/-- **Theorem 2 (Leung 1998)**: For every `n : ℕ`, there exists an `n`-state NFA `A` over `Fin 3`
such that any PNFA recognizing `A.accepts` has at least `2 ^ n - 1` states. -/
theorem leung_nfa_vs_pnfa (n : ℕ) :
    ∃ A : NFA (Fin 3) (Fin n),
      ∀ {Q : Type*} [Fintype Q] (B : NFA (Fin 3) Q),
        IsPNFA B → B.accepts = A.accepts → 2 ^ n - 1 ≤ Fintype.card Q := by
  classical
  refine ⟨leungNFA n, ?_⟩
  intro Q _ B hpnfa hacc
  by_cases hn0 : n = 0
  · subst hn0
    simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  -- Step 1: Trim `B` to useful states.
  let M := trimNFA B
  let σ := {s : Q // IsUsefulState B s}
  have htrim : IsTrimmed M := trimNFA_isTrimmed B
  have hMpnfa : IsPNFA M := trimNFA_isPNFA hpnfa
  have hMacc : M.accepts = (leungNFA n).accepts := (trimNFA_accepts B).trans hacc
  have hloop : ∀ s w, pathCount M s s w ≤ 1 := pathCount_self_le_one_of_isPNFA htrim hMpnfa
  -- Step 2: Find a universal SCC `C` that reads every `NonZeroWord n w`.
  have hUnivSCC : ∃ C : SCC M, ∀ w : List (Fin 3), NonZeroWord n w → sccMatrix M C w ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨L, hnd, hmem, hord⟩ := exists_scc_topo_order M
    let z : ℕ → List (Fin 3) := fun i =>
      if hi : i < L.length then Classical.choose (hno L[i]) else [2]
    have hz_nz : ∀ i, NonZeroWord n (z i) := by
      intro i
      by_cases hi : i < L.length
      · simp only [z, hi, ↓reduceDIte]
        exact (Classical.choose_spec (hno L[i])).1
      · simp only [z, hi, ↓reduceDIte]
        exact ⟨⟨0, hn⟩, ⟨0, hn⟩, leungNFA_evalFrom_two_nonempty _ _⟩
    have hz_kill : ∀ (i : ℕ) (hi : i < L.length), sccMatrix M L[i] (z i) = 0 := by
      intro i hi
      simp only [z, hi, ↓reduceDIte]
      exact (Classical.choose_spec (hno L[i])).2
    let Z := Nat.rec (motive := fun _ => List (Fin 3)) [2]
      (fun i acc => acc ++ z i ++ [2]) L.length
    have hZ_in : Z ∈ M.accepts := by
      rw [hMacc]
      exact nonZeroWord_chain_two hn z hz_nz L.length
    rw [NFA.accepts_iff_exists_path] at hZ_in
    obtain ⟨s, _, t, _, ⟨p⟩⟩ := hZ_in
    have hpos : 0 < pathCount M s t Z := (pathCount_pos_iff_nonempty M s t Z).mpr ⟨p⟩
    have h0 : pathCount M s t Z = 0 :=
      not_path_of_killer_chain L hnd hmem hord z (fun _ => [2]) hz_kill s t
    omega
  obtain ⟨C, hC_univ⟩ := hUnivSCC
  -- Converse: if `sccMatrix M C w ≠ 0`, then `NonZeroWord n w`.
  have hC_iff : ∀ w : List (Fin 3), sccMatrix M C w ≠ 0 ↔ NonZeroWord n w := by
    intro w
    refine ⟨fun hne => ?_, hC_univ w⟩
    have hex : ∃ p q : sccStates M C, 0 < pathCount M p.1 q.1 w := by
      by_contra hno
      push Not at hno
      apply hne
      rw [sccMatrix_eq_zero_iff]
      intro p q
      have := hno p q
      omega
    obtain ⟨p, q, hpq⟩ := hex
    obtain ⟨⟨u, hu⟩, _⟩ := isUsefulState_iff.mp ((isTrimmed_iff.mp htrim) p.1)
    obtain ⟨_, ⟨v, f, hf, hfv⟩⟩ := isUsefulState_iff.mp ((isTrimmed_iff.mp htrim) q.1)
    have huwv : u ++ w ++ v ∈ M.accepts := by
      rw [NFA.mem_accepts]
      refine ⟨f, hf, ?_⟩
      rw [NFA.evalFrom_append, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      refine ⟨q.1, ?_, hfv⟩
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨p.1, hu, (pathCount_pos_iff_mem_evalFrom M p.1 q.1 w).mp hpq⟩
    rw [hMacc] at huwv
    exact nonZeroWord_of_mem_accepts huwv
  -- Step 3: Minimal-rank nonzero word and its idempotent power `z`.
  have hexRank : ∃ r : ℕ, ∃ w : List (Fin 3), NonZeroWord n w ∧ (sccMatrix M C w).rank = r :=
    ⟨_, [2], ⟨⟨0, hn⟩, ⟨0, hn⟩, leungNFA_evalFrom_two_nonempty _ _⟩, rfl⟩
  let r := Nat.find hexRank
  obtain ⟨w₀, hw₀_nz, hw₀_rank⟩ := Nat.find_spec hexRank
  have hw₀_rank' : (sccMatrix M C w₀).rank = r := hw₀_rank
  have hr_min : ∀ w : List (Fin 3), NonZeroWord n w → r ≤ (sccMatrix M C w).rank :=
    fun w hw => Nat.find_min' hexRank ⟨w, hw, rfl⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hw₀_rank'
    have hM0 : sccMatrix M C w₀ = 0 := by
      have hrange : LinearMap.range (sccMatrix M C w₀).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hw₀_rank'
      ext p q
      have hmem : (sccMatrix M C w₀).mulVec (Pi.single q 1) ∈
          (⊥ : Submodule ℚ (sccStates M C → ℚ)) := by
        rw [← hrange]
        exact LinearMap.mem_range_self _ _
      have hzero : (sccMatrix M C w₀).mulVec (Pi.single q 1) = 0 := by simpa using hmem
      simpa [Matrix.mulVec_single] using congrFun hzero p
    exact hC_univ w₀ hw₀_nz hM0
  -- Form `z₀ = [2] ++ w₀ ++ [2]` and take an idempotent power `z = repeatWord k z₀`.
  let z₀ : List (Fin 3) := [2] ++ w₀ ++ [2]
  have hz₀_nz : NonZeroWord n z₀ :=
    nonZeroWord_of_mem_accepts (u := []) (v := [])
      (by simpa [z₀] using mem_accepts_of_sandwich_two hn hw₀_nz)
  have hpow_scc : ∀ k : ℕ, 1 ≤ k →
      (sccMatrix M C z₀) ^ k = sccMatrix M C (repeatWord k z₀) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k' =>
        rw [pow_succ', repeatWord_succ, sccMatrix_append M C z₀, ih (Nat.succ_pos _)]
  have hpow01 : ∀ k : ℕ, 1 ≤ k → ∀ p q : sccStates M C,
      ((sccMatrix M C z₀) ^ k) p q = 0 ∨ ((sccMatrix M C z₀) ^ k) p q = 1 := by
    intro k hk p q
    rw [hpow_scc k hk]
    exact sccMatrix_zero_or_one hloop C (repeatWord k z₀) p q
  obtain ⟨kp, hkp1, hkp_idem⟩ := exists_idempotent_pow_zero_one hpow01
  let z := repeatWord kp z₀
  let E := sccMatrix M C z
  have hE_idem : E * E = E := by
    simpa [E, z, ← hpow_scc kp hkp1] using hkp_idem
  have hE01 : ∀ p q : sccStates M C, E p q = 0 ∨ E p q = 1 :=
    sccMatrix_zero_or_one hloop C z
  -- `z` maps every state to every state in `leungNFA n`!
  have hz_all : ∀ p q : Fin n, q ∈ (leungNFA n).evalFrom {p} z := by
    have hz₀_all : ∀ p q : Fin n, q ∈ (leungNFA n).evalFrom {p} z₀ := by
      intro p q
      obtain ⟨a, b, hab⟩ := hw₀_nz
      rw [NFA.evalFrom_append, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      refine ⟨b, ?_, leungNFA_evalFrom_two_nonempty b q⟩
      rw [NFA.mem_evalFrom_iff_exists]
      exact ⟨a, leungNFA_evalFrom_two_nonempty p a, hab⟩
    have hgen : ∀ k : ℕ, 1 ≤ k → ∀ p q : Fin n,
        q ∈ (leungNFA n).evalFrom {p} (repeatWord k z₀) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hz₀_all
        | succ k' =>
          intro p q
          rw [repeatWord_succ, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
          exact ⟨⟨0, hn⟩, hz₀_all p ⟨0, hn⟩, ih (Nat.succ_pos _) ⟨0, hn⟩ q⟩
    exact hgen kp hkp1
  have hz_nz : NonZeroWord n z := ⟨⟨0, hn⟩, ⟨0, hn⟩, hz_all ⟨0, hn⟩ ⟨0, hn⟩⟩
  have hE_rank : E.rank = r := by
    have hle : E.rank ≤ r := by
      have hfactor : E = sccMatrix M C [2] * sccMatrix M C w₀ *
          (sccMatrix M C [2] * sccMatrix M C (repeatWord (kp - 1) z₀)) := by
        have hsplit : z = [2] ++ w₀ ++ ([2] ++ repeatWord (kp - 1) z₀) := by
          have h1 : kp = (kp - 1) + 1 := by omega
          conv_lhs => rw [show z = repeatWord ((kp - 1) + 1) z₀ by rw [← h1]]
          rw [repeatWord_succ]
          simp [z₀, List.append_assoc]
        simp only [E, hsplit, sccMatrix_append, Matrix.mul_assoc]
      rw [hfactor]
      calc (sccMatrix M C [2] * sccMatrix M C w₀ *
              (sccMatrix M C [2] * sccMatrix M C (repeatWord (kp - 1) z₀))).rank
          ≤ (sccMatrix M C [2] * sccMatrix M C w₀).rank := Matrix.rank_mul_le_left _ _
        _ ≤ (sccMatrix M C w₀).rank := Matrix.rank_mul_le_right _ _
        _ = r := hw₀_rank
    exact le_antisymm hle (hr_min z hz_nz)
  -- Step 4: `{0, 1}`-idempotent factorization `E = A_mat * B_mat`.
  obtain ⟨hE_cardR, hBA, hAB⟩ := zero_one_idempotent_factorization hE01 hE_idem
  let R := {p : sccStates M C // E p p = 1}
  let A_mat : Matrix (sccStates M C) R ℚ := Matrix.of fun i p => E i p.1
  let B_mat : Matrix R (sccStates M C) ℚ := Matrix.of fun p j => E p.1 j
  have hcardR : Fintype.card R = r := by
    rw [← hE_rank, hE_cardR]
  have hEA : E * A_mat = A_mat := by
    ext i p
    have := congrFun (congrFun hE_idem i) p.1
    simpa [Matrix.mul_apply, A_mat] using this
  have hBE : B_mat * E = B_mat := by
    ext p j
    have := congrFun (congrFun hE_idem p.1) j
    simpa [Matrix.mul_apply, B_mat] using this
  -- Step 5: For every `NonZeroWord n w`, `P(w) = B_mat * sccMatrix M C w * A_mat` has sum `r`.
  have hPermSum : ∀ w : List (Fin 3),
      ∑ p : R, ∑ q : R, (B_mat * sccMatrix M C w * A_mat) p q =
        if NonZeroWord n w then (r : ℚ) else 0 := by
    intro w
    by_cases hw : NonZeroWord n w
    · simp only [hw, ↓reduceIte]
      let P := B_mat * sccMatrix M C w * A_mat
      have hP_pow : ∀ k : ℕ, 1 ≤ k →
          P ^ k = B_mat * sccMatrix M C (repeatWord k (w ++ z)) * A_mat := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero =>
            rw [pow_one, repeatWord_one, sccMatrix_append]
            calc P = B_mat * sccMatrix M C w * (E * A_mat) := by rw [hEA]
              _ = B_mat * (sccMatrix M C w * E) * A_mat := by simp only [Matrix.mul_assoc]
          | succ k' =>
            rw [pow_succ', repeatWord_succ, sccMatrix_append, sccMatrix_append,
              ih (Nat.succ_pos _)]
            calc P * (B_mat * sccMatrix M C (repeatWord (k' + 1) (w ++ z)) * A_mat)
                = B_mat * sccMatrix M C w * (A_mat * B_mat) *
                    sccMatrix M C (repeatWord (k' + 1) (w ++ z)) * A_mat := by
                  simp only [P, Matrix.mul_assoc]
              _ = B_mat * (sccMatrix M C w * E *
                    sccMatrix M C (repeatWord (k' + 1) (w ++ z))) * A_mat := by
                  rw [hAB]; simp only [Matrix.mul_assoc]
      have hP_pow01 : ∀ k : ℕ, 1 ≤ k → ∀ p q : R, (P ^ k) p q = 0 ∨ (P ^ k) p q = 1 := by
        intro k hk p q
        rw [hP_pow k hk]
        have hsub : (B_mat * sccMatrix M C (repeatWord k (w ++ z)) * A_mat) p q =
            sccMatrix M C (z ++ repeatWord k (w ++ z) ++ z) p.1 q.1 := by
          have h1 : B_mat * sccMatrix M C (repeatWord k (w ++ z)) * A_mat =
              Matrix.of fun a b : R =>
                (E * sccMatrix M C (repeatWord k (w ++ z)) * E) a.1 b.1 := by
            ext a b
            simp only [Matrix.mul_apply, B_mat, A_mat, Matrix.of_apply]
          rw [h1, Matrix.of_apply, sccMatrix_append, sccMatrix_append]
        rw [hsub]
        exact sccMatrix_zero_or_one hloop C _ p.1 q.1
      have hzwz_nz : NonZeroWord n (z ++ w ++ z) := by
        obtain ⟨a, b, hab⟩ := hw
        refine ⟨⟨0, hn⟩, ⟨0, hn⟩, ?_⟩
        rw [NFA.evalFrom_append, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
        refine ⟨b, ?_, hz_all b ⟨0, hn⟩⟩
        rw [NFA.mem_evalFrom_iff_exists]
        exact ⟨a, hz_all ⟨0, hn⟩ a, hab⟩
      have hP_rank : P.rank = Fintype.card R := by
        have hge : r ≤ P.rank := by
          have hzwz_eq : sccMatrix M C (z ++ w ++ z) = A_mat * P * B_mat := by
            rw [sccMatrix_append, sccMatrix_append]
            calc E * sccMatrix M C w * E
                = (A_mat * B_mat) * sccMatrix M C w * (A_mat * B_mat) := by rw [hAB]
              _ = A_mat * P * B_mat := by simp only [P, Matrix.mul_assoc]
          calc r ≤ (sccMatrix M C (z ++ w ++ z)).rank := hr_min _ hzwz_nz
            _ = (A_mat * P * B_mat).rank := by rw [hzwz_eq]
            _ ≤ (A_mat * P).rank := Matrix.rank_mul_le_left _ _
            _ ≤ P.rank := Matrix.rank_mul_le_right _ _
        have hle : P.rank ≤ Fintype.card R := Matrix.rank_le_card_height P
        omega
      obtain ⟨π, hπ⟩ := isPermMatrix_of_fullRank_zero_one_powers hP_rank hP_pow01
      calc ∑ p : R, ∑ q : R, P p q
          = ∑ p : R, ∑ q : R, (if π p = q then (1 : ℚ) else 0) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hπ p q
        _ = ∑ _p : R, (1 : ℚ) := Finset.sum_congr rfl fun p _ => by simp
        _ = (Fintype.card R : ℚ) := by simp
        _ = (r : ℚ) := by rw [hcardR]
    · simp only [hw, ↓reduceIte]
      have h0 : sccMatrix M C w = 0 := by
        by_contra hne
        exact hw ((hC_iff w).mp hne)
      simp [h0]
  -- Step 6: Factor `r • K = U * V` through `sccStates M C`.
  let U : Matrix (NonemptySub n) (sccStates M C) ℚ :=
    Matrix.of fun S c => ∑ p : R, (B_mat * sccMatrix M C (diagWord n S.1)) p c
  let V : Matrix (sccStates M C) (NonemptySub n) ℚ :=
    Matrix.of fun c T => ∑ q : R, (sccMatrix M C (diagWord n T.1) * A_mat) c q
  let K : Matrix (NonemptySub n) (NonemptySub n) ℚ :=
    Matrix.of fun S T => if (S.1 ∩ T.1).Nonempty then 1 else 0
  have hUV : U * V = (r : ℚ) • K := by
    ext S T
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [U, V, K, Matrix.of_apply]
    have hswap :
        ∑ c : sccStates M C,
          (∑ p : R, (B_mat * sccMatrix M C (diagWord n S.1)) p c) *
          (∑ q : R, (sccMatrix M C (diagWord n T.1) * A_mat) c q) =
        ∑ p : R, ∑ q : R,
          (B_mat * sccMatrix M C (diagWord n S.1 ++ diagWord n T.1) * A_mat) p q := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hmul :
          (B_mat * sccMatrix M C (diagWord n S.1 ++ diagWord n T.1) * A_mat) p q =
          ((B_mat * sccMatrix M C (diagWord n S.1)) *
            (sccMatrix M C (diagWord n T.1) * A_mat)) p q := by
        rw [sccMatrix_append]
        simp only [Matrix.mul_assoc]
      rw [hmul, Matrix.mul_apply]
    rw [hswap, hPermSum, nonZeroWord_diagWord_append_iff hn]
    split_ifs <;> ring
  -- Step 7: Compare ranks!
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrank_smul : ((r : ℚ) • K).rank = K.rank := by
    have hrange : LinearMap.range ((r : ℚ) • K).mulVecLin = LinearMap.range K.mulVecLin := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(r : ℚ) • x, by rw [Matrix.mulVec_smul]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(r : ℚ)⁻¹ • x, by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hr_ne,
          one_smul]⟩
    exact congrArg (fun S : Submodule ℚ (NonemptySub n → ℚ) => Module.finrank ℚ S) hrange
  have hrank_le : (U * V).rank ≤ Fintype.card (sccStates M C) :=
    le_trans (Matrix.rank_mul_le_left U V) (Matrix.rank_le_card_width U)
  have hcard_C_le : Fintype.card (sccStates M C) ≤ Fintype.card Q :=
    le_trans (Fintype.card_subtype_le _) (trimNFA_card_le B)
  have hKrank : K.rank = 2 ^ n - 1 := rank_interIndicatorMatrix n
  rw [hUV, hrank_smul, hKrank] at hrank_le
  exact le_trans hrank_le hcard_C_le

/-- Non-vacuity witness for Theorem 2: for every `n : ℕ`, the language `(leungNFA n).accepts` is
recognized by a PNFA (namely its determinization `(leungNFA n).toDFA.toNFA`, which is a UFA). -/
theorem leung_nfa_vs_pnfa_nonvacuous (n : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (B : NFA (Fin 3) Q),
      IsPNFA B ∧ B.accepts = (leungNFA n).accepts ∧ 2 ^ n - 1 ≤ Fintype.card Q := by
  classical
  let D := (leungNFA n).toDFA
  let B := D.toNFA
  have hBacc : B.accepts = (leungNFA n).accepts := by
    rw [DFA.toNFA_correct, NFA.toDFA_correct]
  have hUFA : IsUFA B := by
    rw [isUFA_iff]
    intro w
    have hpath : ∀ s t : Set (Fin n), ∀ x : List (Fin 3),
        pathCount B s t x = if D.evalFrom s x = t then 1 else 0 := by
      intro s t x
      induction x generalizing s with
      | nil =>
        rw [pathCount_nil]
        rfl
      | cons a x ih =>
        rw [pathCount_cons]
        have hstep : ∀ u : Set (Fin n), u ∈ B.step s a ↔ u = D.step s a := fun u => Iff.rfl
        simp_rw [hstep, ih]
        rw [Finset.sum_eq_single (D.step s a)]
        · simp only [↓reduceIte, one_mul]
          rfl
        · intro u _ hu
          simp [hu]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [acceptingRunCount_eq_sum]
    have hstart : ∀ s : Set (Fin n), s ∈ B.start ↔ s = D.start := fun s => Iff.rfl
    simp_rw [hstart, hpath]
    rw [Finset.sum_eq_single D.start]
    · simp only [↓reduceIte, one_mul]
      rw [Finset.sum_eq_single (D.evalFrom D.start w)]
      · split_ifs <;> simp
      · intro t _ ht
        simp [Ne.symm ht]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs
      simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPNFA : IsPNFA B := hUFA.isFNFA.isPNFA
  have hlb : 2 ^ n - 1 ≤ Fintype.card (Set (Fin n)) := by
    rw [Fintype.card_set, Fintype.card_fin]
    exact Nat.sub_le (2 ^ n) 1
  exact ⟨Set (Fin n), inferInstance, B, hPNFA, hBacc, hlb⟩

end Papers.arxiv_2301_03708
