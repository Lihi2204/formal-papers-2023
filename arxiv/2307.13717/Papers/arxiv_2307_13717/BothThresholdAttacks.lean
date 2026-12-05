module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Durbet, Kevin Thiry-Atighehchi, Dorine
   Chagnon, Paul-Marie Grollemund, "Exploit the Leak: Understanding Risks in Biometric
   Matchers", arXiv:2307.13717v1, https://arxiv.org/abs/2307.13717v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13717.BelowThresholdAttacks
public import Papers.arxiv_2307_13717.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Active Attacks under Leakage Below and Above the Threshold (Section 3.1.3)

Formalizes Section 3.1.3 (`main.tex:338-396`) of `arXiv:2307.13717`:

- **Theorem 4 (`th-both-minimal`, `main.tex:344-346`)**:
  - *Sharp repair under `2 * ε ≤ n`*: `bothMinimalAttack` combines exhaustive search (`≤ 2^(n - ε)`
    queries) with Pagnin et al.'s Center Search Attack (`≤ n + 2 * ε` queries, including the
    boundary case `2 * ε = n`) to recover every `x : Fin n → Fin 2` in at most
    `2 ^ (n - ε) + n + 2 * ε` queries.
  - *Counterexamples without `2 * ε ≤ n`*: proves impossibility when `n ≤ ε` (`n ≥ 1`), an
    information-theoretic lower bound of `2 ^ n - 1` queries when `ε = n - 1`, and a refutation of
    the unrestricted Big-$\mathcal{O}(2 ^ (n - ε) + n + 2 * ε)$ claim even under `ε < n`.
- **Theorem 5 (`th-both-dist-leak`, `main.tex:354-356`)**: `bothDistAttack` recovers any
  `x : Fin n → Fin q` (`1 ≤ q`) from `bothDistOracle x ε` in at most `n * q` queries.
- **Theorem 6 (`th-both-pos-leak`, `main.tex:366-368`)** and **Figure 2
  (`fig:reverse_master_mind`, `main.tex:374-386`)**: `bothPosAttack` recovers any
  `x : Fin n → Fin q` (`1 ≤ q`) from `bothPosOracle x ε` in `q - 1 ≤ q` queries, verified
  concretely on `(0, 1, 3, 2, 2) ∈ Z_4^5`.
- **Theorem 7 (`th-both-pos-and-val-leak`, `main.tex:390-392`)**: `bothPosValAttack` recovers any
  `x : Fin n → Fin q` (`1 ≤ q`) from `bothPosValOracle x ε` in `1` query.
-/

public section

namespace Papers.arxiv_2307_13717

open Cslib

/-! ### Binary Bit-Flipping Utilities -/

/-- Flip a bit in `Fin 2`. -/
def flipBit (b : Fin 2) : Fin 2 :=
  ⟨1 - b.val, by omega⟩

/-- Flipping a bit strictly changes its value. -/
theorem flipBit_ne (b : Fin 2) : flipBit b ≠ b := by
  intro h
  have := congrArg Fin.val h
  simp only [flipBit] at this
  omega

private lemma flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by
  apply Fin.ext
  simp only [flipBit]
  omega

private lemma eq_flipBit_of_ne {a b : Fin 2} (h : a ≠ b) : a = flipBit b := by
  apply Fin.ext
  have hne : a.val ≠ b.val := fun hv ↦ h (Fin.ext hv)
  simp only [flipBit]
  omega

/-- Flip coordinate `i` of a binary vector `y : Fin n → Fin 2`. -/
def flipCoord {n : ℕ} (y : Fin n → Fin 2) (i : Fin n) : Fin n → Fin 2 :=
  Function.update y i (flipBit (y i))

/-- Evaluating `flipCoord y i` at `i` gives `flipBit (y i)`. -/
@[simp] theorem flipCoord_self {n : ℕ} (y : Fin n → Fin 2) (i : Fin n) :
    flipCoord y i i = flipBit (y i) := by
  simp [flipCoord]

/-- Bitwise complement of a binary vector `y : Fin n → Fin 2`. -/
def bitComplement {n : ℕ} (y : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i ↦ flipBit (y i)

private lemma bitComplement_involutive {n : ℕ} (y : Fin n → Fin 2) :
    bitComplement (bitComplement y) = y := by
  funext i
  exact flipBit_flipBit (y i)

/-- Flipping a matching coordinate increases the Hamming distance by `1`. -/
theorem hammingDist_flipCoord_of_eq {n : ℕ} (x y : Fin n → Fin 2) (i : Fin n)
    (heq : x i = y i) :
    hammingDist x (flipCoord y i) = hammingDist x y + 1 :=
  hammingDist_update_of_eq x y i (flipBit (y i)) heq (flipBit_ne (y i))

private lemma hammingDist_flipCoord_of_ne {n : ℕ} (x y : Fin n → Fin 2) (i : Fin n)
    (hne : x i ≠ y i) :
    hammingDist x (flipCoord y i) + 1 = hammingDist x y := by
  have hflip : flipBit (y i) = x i := (eq_flipBit_of_ne hne).symm
  simpa [flipCoord, hflip] using hammingDist_update_self_of_ne x y i hne

private lemma hammingDist_le_pred_iff_ne_bitComplement {n : ℕ} (hn : 1 ≤ n)
    (x y : Fin n → Fin 2) :
    hammingDist x y ≤ n - 1 ↔ y ≠ bitComplement x := by
  have hle : hammingDist x y ≤ n := by
    simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := x) (y := y)
  have heq_iff : hammingDist x y = n ↔ y = bitComplement x := by
    constructor
    · intro hcard
      have huniv : errorPositions x y = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [card_errorPositions, Fintype.card_fin]
        exact hcard
      funext i
      have hne : x i ≠ y i := by
        have : i ∈ errorPositions x y := by rw [huniv]; exact Finset.mem_univ i
        exact mem_errorPositions.mp this
      exact eq_flipBit_of_ne hne.symm
    · rintro rfl
      have huniv : errorPositions x (bitComplement x) = Finset.univ := by
        ext i
        simp [mem_errorPositions, bitComplement, (flipBit_ne (x i)).symm]
      rw [← card_errorPositions, huniv, Finset.card_univ, Fintype.card_fin]
  constructor
  · intro h hcomp
    have := heq_iff.mpr hcomp
    omega
  · intro hne
    have hnot : hammingDist x y ≠ n := mt heq_iff.mp hne
    omega

/-! ### Theorem 4: Minimal Leakage (`th-both-minimal`) — Center Search Attack -/

/-- Flip all coordinates in a set `S : Finset (Fin n)`. -/
private def flipSet {n : ℕ} (S : Finset (Fin n)) (y : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun j ↦ if j ∈ S then flipBit (y j) else y j

private lemma flipCoord_flipSet {n : ℕ} {S : Finset (Fin n)} {y : Fin n → Fin 2} {i : Fin n}
    (hi : i ∉ S) :
    flipCoord (flipSet S y) i = flipSet (insert i S) y := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [flipCoord, flipSet, hi]
  · simp [flipCoord, flipSet, hji]

private lemma hammingDist_flipSet_add {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Fin 2) :
    hammingDist x (flipSet S y) + (S ∩ errorPositions x y).card =
      hammingDist x y + (S \ errorPositions x y).card := by
  have h1 : errorPositions x (flipSet S y) =
      (errorPositions x y \ S) ∪ (S \ errorPositions x y) := by
    ext j
    simp only [mem_errorPositions, Finset.mem_union, Finset.mem_sdiff, flipSet]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
      constructor
      · intro hne hxy
        exact hne (eq_flipBit_of_ne hxy)
      · intro hnot
        have hxy : x j = y j := not_not.mp hnot
        rw [hxy]
        exact (flipBit_ne (y j)).symm
    · simp only [hj, ↓reduceIte, not_false_eq_true, and_true, false_and, or_false]
  have hdisj : Disjoint (errorPositions x y \ S) (S \ errorPositions x y) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 ↦ (Finset.mem_sdiff.mp hj1).2 (Finset.mem_sdiff.mp hj2).1
  have hcard1 : hammingDist x (flipSet S y) =
      (errorPositions x y \ S).card + (S \ errorPositions x y).card := by
    rw [← card_errorPositions, h1, Finset.card_union_of_disjoint hdisj]
  have hcard2 : (errorPositions x y \ S).card + (S ∩ errorPositions x y).card =
      hammingDist x y := by
    rw [← card_errorPositions, Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter (errorPositions x y) S
  omega

/-- Phase 2B of Center Search: given a boundary vector `z` at distance exactly `ε` from `x`,
flipping each coordinate `j ∈ idx` individually determines `x j` in `1` query per index. -/
def probeBoundary {n : ℕ} (z : Fin n → Fin 2) :
    List (Fin n) → (Fin n → Fin 2) → OracleComp (constSpec n 2 Bool) (Fin n → Fin 2)
  | [], acc => pure acc
  | j :: js, acc => do
      let ok ← OracleComp.query (spec := constSpec n 2 Bool) (flipCoord z j)
      let acc' := if ok then Function.update acc j (flipBit (z j)) else Function.update acc j (z j)
      probeBoundary z js acc'

private lemma isQueryBounded_probeBoundary {n : ℕ} (z : Fin n → Fin 2) (idx : List (Fin n))
    (acc : Fin n → Fin 2) :
    OracleComp.IsQueryBounded (probeBoundary z idx acc) idx.length := by
  induction idx generalizing acc with
  | nil => exact OracleComp.IsCostBounded.pure acc 0
  | cons j js ih =>
    have hq := OracleComp.IsCostBounded.query (spec := constSpec n 2 Bool)
      (cost := fun _ ↦ 1) (flipCoord z j)
    have hcont : ∀ ok : Bool, OracleComp.IsQueryBounded
        (probeBoundary z js
          (if ok then Function.update acc j (flipBit (z j)) else Function.update acc j (z j)))
        js.length := fun ok ↦ ih _
    unfold probeBoundary
    refine (hq.bind hcont).mono ?_
    simp [Nat.add_comm]

private lemma runOracle_probeBoundary {n ε : ℕ} {x z : Fin n → Fin 2}
    (hbd : hammingDist x z = ε) (idx : List (Fin n)) (acc : Fin n → Fin 2)
    (hinv : ∀ k : Fin n, k ∉ idx → acc k = x k) :
    runOracle (minimalOracle x ε) (probeBoundary z idx acc) = x := by
  induction idx generalizing acc with
  | nil =>
    simp only [probeBoundary, runOracle_pure]
    funext k
    exact hinv k (by simp)
  | cons j js ih =>
    simp only [probeBoundary, runOracle_bind, runOracle_query]
    apply ih
    intro k hk
    by_cases hkj : k = j
    · subst hkj
      by_cases hxj : x k = z k
      · have hdist : hammingDist x (flipCoord z k) = ε + 1 := by
          rw [hammingDist_flipCoord_of_eq x z k hxj, hbd]
        have hor : minimalOracle x ε (flipCoord z k) = false :=
          minimalOracle_eq_false_iff.mpr (by omega)
        simp [hor, hxj]
      · have hdist : hammingDist x (flipCoord z k) + 1 = ε := by
          rw [hammingDist_flipCoord_of_ne x z k hxj, hbd]
        have hor : minimalOracle x ε (flipCoord z k) = true :=
          minimalOracle_eq_true_iff.mpr (by omega)
        simp [hor, (eq_flipBit_of_ne hxj).symm]
    · split_ifs <;> simp [Function.update_of_ne hkj, hinv k (by simp [hkj, hk])]

/-- Phase 2A of Center Search: sequentially flips coordinates in `idx` until the first rejected
query, returning `(z, i₀)` with `hammingDist x z = ε` and `z i₀ = x i₀`, or `none` if all flips
stay accepted. -/
def walkToBoundary {n : ℕ} :
    List (Fin n) → (Fin n → Fin 2) →
      OracleComp (constSpec n 2 Bool) (Option ((Fin n → Fin 2) × Fin n))
  | [], _ => pure none
  | i :: is, z => do
      let ok ← OracleComp.query (spec := constSpec n 2 Bool) (flipCoord z i)
      if ok then walkToBoundary is (flipCoord z i) else pure (some (z, i))

private lemma isQueryBounded_walkToBoundary {n : ℕ} (idx : List (Fin n)) (z : Fin n → Fin 2) :
    OracleComp.IsQueryBounded (walkToBoundary idx z) idx.length := by
  induction idx generalizing z with
  | nil => exact OracleComp.IsCostBounded.pure none 0
  | cons i is ih =>
    have hq := OracleComp.IsCostBounded.query (spec := constSpec n 2 Bool)
      (cost := fun _ ↦ 1) (flipCoord z i)
    have hcont : ∀ ok : Bool, OracleComp.IsQueryBounded
        (if ok then walkToBoundary is (flipCoord z i) else pure (some (z, i))) is.length := by
      intro ok
      split_ifs
      · exact ih _
      · exact OracleComp.IsCostBounded.pure _ _
    unfold walkToBoundary
    refine (hq.bind hcont).mono ?_
    simp [Nat.add_comm]

private lemma runOracle_walkToBoundary_spec {n ε : ℕ} {x : Fin n → Fin 2}
    (idx : List (Fin n)) (hnodup : idx.Nodup) (S : Finset (Fin n))
    (hdisj : ∀ i ∈ idx, i ∉ S) (y : Fin n → Fin 2)
    (hle : hammingDist x (flipSet S y) ≤ ε) :
    (∃ z i₀, runOracle (minimalOracle x ε) (walkToBoundary idx (flipSet S y)) = some (z, i₀) ∧
      hammingDist x z = ε ∧ z i₀ = x i₀) ∨
    (runOracle (minimalOracle x ε) (walkToBoundary idx (flipSet S y)) = none ∧
      hammingDist x (flipSet (S ∪ idx.toFinset) y) ≤ ε) := by
  induction idx generalizing S with
  | nil =>
    right
    simp [walkToBoundary, hle]
  | cons i is ih =>
    simp only [walkToBoundary, runOracle_bind, runOracle_query]
    have hiS : i ∉ S := hdisj i List.mem_cons_self
    have hnodup' : i ∉ is ∧ is.Nodup := List.nodup_cons.mp hnodup
    by_cases hok : minimalOracle x ε (flipCoord (flipSet S y) i) = true
    · simp only [hok, ↓reduceIte]
      have hdist_le : hammingDist x (flipSet (insert i S) y) ≤ ε := by
        rw [← flipCoord_flipSet hiS]
        exact minimalOracle_eq_true_iff.mp hok
      have hdisj' : ∀ j ∈ is, j ∉ insert i S := by
        intro j hj hmem
        rcases Finset.mem_insert.mp hmem with rfl | hjS
        · exact hnodup'.1 hj
        · exact hdisj j (List.mem_cons_of_mem i hj) hjS
      rw [flipCoord_flipSet hiS]
      have hrec := ih hnodup'.2 (insert i S) hdisj' hdist_le
      have hunion : insert i S ∪ is.toFinset = S ∪ (i :: is).toFinset := by
        ext j
        simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      rwa [hunion] at hrec
    · have hfalse : minimalOracle x ε (flipCoord (flipSet S y) i) = false :=
        Bool.eq_false_iff.mpr hok
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, runOracle_pure]
      left
      have hgt : ε < hammingDist x (flipCoord (flipSet S y) i) :=
        minimalOracle_eq_false_iff.mp hfalse
      have hxi : x i = flipSet S y i := by
        by_contra hne
        have hdec := hammingDist_flipCoord_of_ne x (flipSet S y) i hne
        omega
      have hinc := hammingDist_flipCoord_of_eq x (flipSet S y) i hxi
      exact ⟨flipSet S y, i, rfl, by omega, hxi.symm⟩

/-- Pagnin et al.'s Center Search Attack on `Fin n → Fin 2` for `2 * ε ≤ n`, starting from an
accepted vector `y` (`hammingDist x y ≤ ε`) and using at most `n + 2 * ε` queries. -/
def centerSearchAttack (n ε : ℕ) (y : Fin n → Fin 2) :
    OracleComp (constSpec n 2 Bool) (Fin n → Fin 2) :=
  if 2 * ε < n then do
    match ← walkToBoundary ((List.finRange n).take (2 * ε + 1)) y with
    | some (z, i₀) => probeBoundary z ((List.finRange n).erase i₀) z
    | none => pure y
  else do
    match ← walkToBoundary (List.finRange n) y with
    | some (z, i₀) => probeBoundary z ((List.finRange n).erase i₀) z
    | none => probeBoundary y (List.finRange n) y

/-- Query complexity and correctness of `centerSearchAttack` whenever `2 * ε ≤ n`. -/
theorem centerSearchAttack_spec {n ε : ℕ} (h2ε : 2 * ε ≤ n) (y : Fin n → Fin 2) :
    OracleComp.IsQueryBounded (centerSearchAttack n ε y) (n + 2 * ε) ∧
    ∀ x : Fin n → Fin 2, hammingDist x y ≤ ε →
      runOracle (minimalOracle x ε) (centerSearchAttack n ε y) = x := by
  refine ⟨?_, ?_⟩
  · unfold centerSearchAttack
    split_ifs with hlt
    · have h1 := isQueryBounded_walkToBoundary ((List.finRange n).take (2 * ε + 1)) y
      have hlen1 : ((List.finRange n).take (2 * ε + 1)).length = 2 * ε + 1 := by
        rw [List.length_take, List.length_finRange]
        omega
      rw [hlen1] at h1
      have hcont : ∀ res : Option ((Fin n → Fin 2) × Fin n),
          OracleComp.IsQueryBounded
            (match res with
              | some (z, i₀) => probeBoundary z ((List.finRange n).erase i₀) z
              | none => pure y) (n - 1) := by
        intro res
        rcases res with _ | ⟨z, i₀⟩
        · exact OracleComp.IsCostBounded.pure y _
        · have h2 := isQueryBounded_probeBoundary z ((List.finRange n).erase i₀) z
          have hlen2 : ((List.finRange n).erase i₀).length = n - 1 := by
            rw [List.length_erase_of_mem (List.mem_finRange i₀), List.length_finRange]
          rwa [hlen2] at h2
      refine (h1.bind hcont).mono ?_
      omega
    · have h1 := isQueryBounded_walkToBoundary (List.finRange n) y
      rw [List.length_finRange] at h1
      have hcont : ∀ res : Option ((Fin n → Fin 2) × Fin n),
          OracleComp.IsQueryBounded
            (match res with
              | some (z, i₀) => probeBoundary z ((List.finRange n).erase i₀) z
              | none => probeBoundary y (List.finRange n) y) n := by
        intro res
        rcases res with _ | ⟨z, i₀⟩
        · simpa [List.length_finRange] using isQueryBounded_probeBoundary y (List.finRange n) y
        · have h2 := isQueryBounded_probeBoundary z ((List.finRange n).erase i₀) z
          have hlen2 : ((List.finRange n).erase i₀).length ≤ n := by
            rw [List.length_erase_of_mem (List.mem_finRange i₀), List.length_finRange]
            omega
          exact h2.mono hlen2
      refine (h1.bind hcont).mono ?_
      omega
  · intro x hle
    have hflip_empty : flipSet (∅ : Finset (Fin n)) y = y := by
      funext j
      simp [flipSet]
    unfold centerSearchAttack
    split_ifs with hlt
    · simp only [runOracle_bind]
      have hnodup : ((List.finRange n).take (2 * ε + 1)).Nodup :=
        (List.nodup_finRange n).take
      have hwalk := runOracle_walkToBoundary_spec ((List.finRange n).take (2 * ε + 1)) hnodup ∅
        (fun _ _ ↦ Finset.notMem_empty _) y (by simpa [hflip_empty] using hle)
      rw [hflip_empty] at hwalk
      rcases hwalk with ⟨z, i₀, hres, hbd, hzi⟩ | ⟨_, hfinal⟩
      · rw [hres]
        apply runOracle_probeBoundary hbd ((List.finRange n).erase i₀) z
        intro k hk
        by_cases hki : k = i₀
        · subst hki; exact hzi
        · exfalso
          exact hk ((List.mem_erase_of_ne hki).mpr (List.mem_finRange k))
      · exfalso
        set S : Finset (Fin n) := ((List.finRange n).take (2 * ε + 1)).toFinset
        have hScard : S.card = 2 * ε + 1 := by
          rw [List.toFinset_card_of_nodup hnodup, List.length_take, List.length_finRange]
          omega
        have hfinal' : hammingDist x (flipSet S y) ≤ ε := by
          simpa [S, Finset.empty_union] using hfinal
        have hid := hammingDist_flipSet_add S x y
        have ha : (S ∩ errorPositions x y).card ≤ hammingDist x y := by
          rw [← card_errorPositions]
          exact Finset.card_le_card Finset.inter_subset_right
        have hab : (S \ errorPositions x y).card + (S ∩ errorPositions x y).card = S.card :=
          Finset.card_sdiff_add_card_inter S (errorPositions x y)
        omega
    · simp only [runOracle_bind]
      have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
      have hwalk := runOracle_walkToBoundary_spec (List.finRange n) hnodup ∅
        (fun _ _ ↦ Finset.notMem_empty _) y (by simpa [hflip_empty] using hle)
      rw [hflip_empty] at hwalk
      rcases hwalk with ⟨z, i₀, hres, hbd, hzi⟩ | ⟨hres, hfinal⟩
      · rw [hres]
        apply runOracle_probeBoundary hbd ((List.finRange n).erase i₀) z
        intro k hk
        by_cases hki : k = i₀
        · subst hki; exact hzi
        · exfalso
          exact hk ((List.mem_erase_of_ne hki).mpr (List.mem_finRange k))
      · rw [hres]
        set S : Finset (Fin n) := (List.finRange n).toFinset
        have hScard : S.card = n := by
          rw [List.toFinset_card_of_nodup hnodup, List.length_finRange]
        have hfinal' : hammingDist x (flipSet S y) ≤ ε := by
          simpa [S, Finset.empty_union] using hfinal
        have hid := hammingDist_flipSet_add S x y
        have ha : (S ∩ errorPositions x y).card ≤ hammingDist x y := by
          rw [← card_errorPositions]
          exact Finset.card_le_card Finset.inter_subset_right
        have hab : (S \ errorPositions x y).card + (S ∩ errorPositions x y).card = S.card :=
          Finset.card_sdiff_add_card_inter S (errorPositions x y)
        have hbd : hammingDist x y = ε := by omega
        exact runOracle_probeBoundary hbd (List.finRange n) y
          (fun k hk ↦ absurd (List.mem_finRange k) hk)

/-- Full minimal-leakage attack on `Fin n → Fin 2` (`main.tex:344-350`): prefix exhaustive search
followed by Pagnin et al.'s Center Search Attack. -/
def bothMinimalAttack (n ε : ℕ) : OracleComp (constSpec n 2 Bool) (Fin n → Fin 2) := do
  match ← searchList id (prefixCandidates n 2 ε (by omega)) with
  | some (y, true) => centerSearchAttack n ε y
  | _ => pure (fun _ ↦ 0)

/-- **Theorem 4 (`th-both-minimal`, `main.tex:344-346`) — repaired with `2 * ε ≤ n`**:
for all `n, ε : ℕ` with `2 * ε ≤ n`, `bothMinimalAttack n ε` recovers every `x : Fin n → Fin 2`
from `minimalOracle x ε` in at most `2 ^ (n - ε) + n + 2 * ε` queries. -/
theorem theorem_both_minimal {n ε : ℕ} (h2ε : 2 * ε ≤ n) :
    OracleComp.IsQueryBounded (bothMinimalAttack n ε) (2 ^ (n - ε) + n + 2 * ε) ∧
    ∀ x : Fin n → Fin 2,
      runOracle (minimalOracle x ε) (bothMinimalAttack n ε) = x := by
  refine ⟨?_, ?_⟩
  · have h1 := isQueryBounded_searchList (n := n) (q := 2) (R := Bool)
      id (prefixCandidates n 2 ε (by omega))
    rw [length_prefixCandidates] at h1
    have hcont : ∀ res : Option ((Fin n → Fin 2) × Bool),
        OracleComp.IsQueryBounded
          (match res with
            | some (y, true) => centerSearchAttack n ε y
            | _ => pure (fun _ ↦ 0)) (n + 2 * ε) := by
      intro res
      rcases res with _ | ⟨y, _ | _⟩
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · exact (centerSearchAttack_spec h2ε y).1
    unfold bothMinimalAttack
    refine (h1.bind hcont).mono ?_
    omega
  · intro x
    simp only [bothMinimalAttack, runOracle_bind]
    obtain ⟨y₀, hy₀, hdist₀⟩ := exists_mem_prefixCandidates_hammingDist_le (by omega) x (ε := ε)
    have hex : ∃ y ∈ prefixCandidates n 2 ε (by omega), id (minimalOracle x ε y) = true :=
      ⟨y₀, hy₀, by simp [hdist₀]⟩
    obtain ⟨y, r, hres, -, hor, hr⟩ := runOracle_searchList_of_exists hex
    have hr_true : r = true := hr
    subst hr_true
    rw [hres]
    exact (centerSearchAttack_spec h2ε y).2 x (minimalOracle_eq_true_iff.mp hor)

/-- Big-$\mathcal{O}$ form of Theorem 4 (`th-both-minimal`) under `2 * ε ≤ n`. -/
theorem theorem_both_minimal_bigO :
    ∃ C : ℕ, ∀ (n ε : ℕ), 2 * ε ≤ n →
      ∃ prog : OracleComp (constSpec n 2 Bool) (Fin n → Fin 2),
        OracleComp.IsQueryBounded prog (C * (2 ^ (n - ε) + n + 2 * ε)) ∧
        ∀ x : Fin n → Fin 2, runOracle (minimalOracle x ε) prog = x := by
  refine ⟨1, fun n ε h2ε ↦ ⟨bothMinimalAttack n ε, ?_, (theorem_both_minimal h2ε).2⟩⟩
  simpa using (theorem_both_minimal h2ε).1

/-! ### Counterexamples to Unrestricted Theorem 4 (Without `2 * ε ≤ n`) -/

/-- Counterexample (a) to unrestricted Theorem 4 (`main.tex:344-346`): whenever `1 ≤ n ≤ ε`,
`minimalOracle x ε` is identically `true`, so no program can recover all `x : Fin n → Fin 2`. -/
theorem theorem_both_minimal_impossible_of_le {n ε : ℕ} (hn : 1 ≤ n) (hle : n ≤ ε)
    (prog : OracleComp (constSpec n 2 Bool) (Fin n → Fin 2)) :
    ¬ ∀ x : Fin n → Fin 2, runOracle (minimalOracle x ε) prog = x := by
  intro hrec
  let x₀ : Fin n → Fin 2 := fun _ ↦ 0
  let x₁ : Fin n → Fin 2 := fun _ ↦ 1
  have hor : minimalOracle x₀ ε = minimalOracle x₁ ε := by
    funext y
    have h0 : hammingDist x₀ y ≤ ε :=
      (hammingDist_le_card_fintype (x := x₀) (y := y)).trans (by simpa [Fintype.card_fin])
    have h1 : hammingDist x₁ y ≤ ε :=
      (hammingDist_le_card_fintype (x := x₁) (y := y)).trans (by simpa [Fintype.card_fin])
    rw [minimalOracle_eq_true_iff.mpr h0, minimalOracle_eq_true_iff.mpr h1]
  have hEq : x₀ = x₁ := by
    calc
      x₀ = runOracle (minimalOracle x₀ ε) prog := (hrec x₀).symm
      _ = runOracle (minimalOracle x₁ ε) prog := by rw [hor]
      _ = x₁ := hrec x₁
  have hval := congrFun hEq ⟨0, hn⟩
  simp [x₀, x₁] at hval

/-- Execute a binary oracle program against the constant-`true` oracle while recording queries. -/
private def traceAllTrue {n : ℕ} {α : Type} :
    OracleComp (constSpec n 2 Bool) α → List (Fin n → Fin 2) × α
  | .pure a => ([], a)
  | .liftBind q cont =>
      let res := traceAllTrue (cont true)
      (q :: res.1, res.2)

private lemma traceAllTrue_length_le {n : ℕ} {α : Type} {prog : OracleComp (constSpec n 2 Bool) α}
    {k : ℕ} (hb : OracleComp.IsQueryBounded prog k) :
    (traceAllTrue prog).1.length ≤ k := by
  induction hb with
  | pure a k =>
    change ([].length : ℕ) ≤ k
    simp
  | liftBind q cont m _ ih =>
    change (q :: (traceAllTrue (cont true)).1).length ≤ m + 1
    have := ih true
    simp only [List.length_cons]
    omega

private lemma runOracle_eq_traceAllTrue {n : ℕ} {α : Type}
    (oracle : (Fin n → Fin 2) → Bool) (prog : OracleComp (constSpec n 2 Bool) α)
    (htrue : ∀ q ∈ (traceAllTrue prog).1, oracle q = true) :
    runOracle oracle prog = (traceAllTrue prog).2 := by
  induction prog using OracleComp.induction with
  | pure a =>
    rw [runOracle_pure]
    rfl
  | query_bind q cont ih =>
    have hq : oracle q = true := htrue q List.mem_cons_self
    have hrest : ∀ q' ∈ (traceAllTrue (cont true)).1, oracle q' = true :=
      fun q' hq' ↦ htrue q' (List.mem_cons_of_mem q hq')
    change runOracle oracle (OracleComp.query q >>= cont) = (traceAllTrue (cont true)).2
    rw [runOracle_bind, runOracle_query, hq]
    exact ih true hrest

/-- Counterexample (b) to unrestricted Theorem 4 (`main.tex:344-346`): for `ε = n - 1` (`1 ≤ n`),
every adaptive oracle program recovering all `x : Fin n → Fin 2` requires at least `2 ^ n - 1`
queries in the worst case. -/
theorem theorem_both_minimal_lower_bound_pred {n k : ℕ} (hn : 1 ≤ n)
    (prog : OracleComp (constSpec n 2 Bool) (Fin n → Fin 2))
    (hb : OracleComp.IsQueryBounded prog k) (hk : k < 2 ^ n - 1) :
    ¬ ∀ x : Fin n → Fin 2, runOracle (minimalOracle x (n - 1)) prog = x := by
  intro hrec
  let qs : List (Fin n → Fin 2) := (traceAllTrue prog).1
  let bad : Finset (Fin n → Fin 2) := (qs.map bitComplement).toFinset
  have hbad_le : bad.card ≤ k := by
    calc
      bad.card ≤ (qs.map bitComplement).length := List.toFinset_card_le _
      _ = qs.length := List.length_map _
      _ ≤ k := traceAllTrue_length_le hb
  have hgood_card : 2 ≤ (Finset.univ \ bad).card := by
    have h1 : (Finset.univ \ bad).card + bad.card = 2 ^ n := by
      have hsub : bad ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      simpa [Fintype.card_pi, Fintype.card_fin] using this
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ bad).card)
  have hrun : ∀ x ∈ Finset.univ \ bad,
      runOracle (minimalOracle x (n - 1)) prog = (traceAllTrue prog).2 := by
    intro x hx
    have hx_notbad : x ∉ bad := (Finset.mem_sdiff.mp hx).2
    apply runOracle_eq_traceAllTrue
    intro q hq
    apply minimalOracle_eq_true_iff.mpr
    rw [hammingDist_le_pred_iff_ne_bitComplement hn]
    intro hcomp
    apply hx_notbad
    rw [List.mem_toFinset]
    exact List.mem_map.mpr ⟨q, hq, by rw [hcomp, bitComplement_involutive]⟩
  have hEq : x₁ = x₂ := by
    calc
      x₁ = runOracle (minimalOracle x₁ (n - 1)) prog := (hrec x₁).symm
      _ = (traceAllTrue prog).2 := hrun x₁ hx₁
      _ = runOracle (minimalOracle x₂ (n - 1)) prog := (hrun x₂ hx₂).symm
      _ = x₂ := hrec x₂
  exact hne hEq

private lemma sq_add_one_lt_two_pow {n : ℕ} (hn : 5 ≤ n) : n * n + 1 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 5 ≤ m
    · have ihm := ih hm
      have hstep : (m + 1) * (m + 1) + 1 ≤ 2 * (m * m + 1) := by nlinarith
      rw [pow_succ']
      omega
    · have : m = 4 := by omega
      subst this
      decide

/-- Refutation of unrestricted Big-$\mathcal{O}$ Theorem 4 (`main.tex:344-346`) even when `ε < n`:
no constant `C` bounds the minimal-leakage query complexity by `C * (2 ^ (n - ε) + n + 2 * ε)`
for all `ε < n`, because `ε = n - 1` requires `≥ 2 ^ n - 1` queries while the stated bound is
`3 * C * n`. -/
theorem theorem_both_minimal_bigO_counterexample :
    ¬ ∃ C : ℕ, ∀ (n ε : ℕ), ε < n →
      ∃ prog : OracleComp (constSpec n 2 Bool) (Fin n → Fin 2),
        OracleComp.IsQueryBounded prog (C * (2 ^ (n - ε) + n + 2 * ε)) ∧
        ∀ x : Fin n → Fin 2, runOracle (minimalOracle x ε) prog = x := by
  rintro ⟨C, hC⟩
  let n : ℕ := 3 * C + 5
  have hn5 : 5 ≤ n := by omega
  obtain ⟨prog, hb, hrec⟩ := hC n (n - 1) (by omega)
  have hbound : C * (2 ^ (n - (n - 1)) + n + 2 * (n - 1)) = 3 * C * n := by
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub]
    have h1 : 2 ^ 1 + n + 2 * (n - 1) = 3 * n := by omega
    rw [h1]
    ring
  rw [hbound] at hb
  have hlt : 3 * C * n < 2 ^ n - 1 := by
    have hsq : n * n + 1 < 2 ^ n := sq_add_one_lt_two_pow hn5
    have h3C : 3 * C < n := by omega
    have hcn : 3 * C * n < n * n := Nat.mul_lt_mul_of_pos_right h3C (by omega)
    omega
  exact theorem_both_minimal_lower_bound_pred (by omega) prog hb hlt hrec

/-! ### Theorem 5: Distance Leakage Below and Above Threshold (`th-both-dist-leak`) -/

/-- Nonzero alphabet elements `1, 2, ..., q - 1` in `Fin q`. -/
def nonzeroAlphabet (q : ℕ) : List (Fin q) :=
  (List.finRange (q - 1)).map fun k ↦ ⟨k.val + 1, by omega⟩

private lemma length_nonzeroAlphabet (q : ℕ) : (nonzeroAlphabet q).length = q - 1 := by
  simp [nonzeroAlphabet, List.length_finRange]

private lemma mem_nonzeroAlphabet_of_ne_zero {q : ℕ} (hq : 1 ≤ q) {a : Fin q}
    (hne : a ≠ ⟨0, by omega⟩) : a ∈ nonzeroAlphabet q := by
  have hpos : 0 < a.val := by
    by_contra h
    exact hne (Fin.ext (by change a.val = 0; omega))
  exact List.mem_map.mpr ⟨⟨a.val - 1, by omega⟩, List.mem_finRange _, Fin.ext (by simp; omega)⟩

/-- Hill-climb on a single coordinate `i` starting from `y` with `y i = 0` and known distance `d`,
testing candidate symbols `cs`. -/
def bothDistCoord {n q : ℕ} (i : Fin n) (y : Fin n → Fin q) (d : ℕ) :
    List (Fin q) → OracleComp (constSpec n q (Bool × ℕ)) ((Fin n → Fin q) × ℕ)
  | [] => pure (y, d)
  | c :: cs => do
      let r ← OracleComp.query (spec := constSpec n q (Bool × ℕ)) (Function.update y i c)
      if r.2 < d then pure (Function.update y i c, r.2) else bothDistCoord i y d cs

private lemma isQueryBounded_bothDistCoord {n q : ℕ} (i : Fin n) (y : Fin n → Fin q) (d : ℕ)
    (cs : List (Fin q)) :
    OracleComp.IsQueryBounded (bothDistCoord i y d cs) cs.length := by
  induction cs with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons c cs ih =>
    have hq := OracleComp.IsCostBounded.query (spec := constSpec n q (Bool × ℕ))
      (cost := fun _ ↦ 1) (Function.update y i c)
    have hcont : ∀ r : Bool × ℕ, OracleComp.IsQueryBounded
        (if r.2 < d then pure (Function.update y i c, r.2) else bothDistCoord i y d cs)
        cs.length := by
      intro r
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · exact ih
    unfold bothDistCoord
    refine (hq.bind hcont).mono ?_
    simp [Nat.add_comm]

private lemma runOracle_bothDistCoord {n q ε : ℕ} (hq : 1 ≤ q) {x y : Fin n → Fin q} {i : Fin n}
    {d : ℕ} {cs : List (Fin q)} (hd : hammingDist x y = d) (hy0 : y i = ⟨0, by omega⟩)
    (hcs : ∀ c ∈ cs, c ≠ ⟨0, by omega⟩) (hmem : x i ≠ ⟨0, by omega⟩ → x i ∈ cs) :
    runOracle (bothDistOracle x ε) (bothDistCoord i y d cs) =
      (Function.update y i (x i), hammingDist x (Function.update y i (x i))) := by
  induction cs with
  | nil =>
    simp only [bothDistCoord, runOracle_pure]
    have hx0 : x i = ⟨0, by omega⟩ := by
      by_contra hne
      exact absurd (hmem hne) (by simp)
    have hupd : Function.update y i (x i) = y := by
      rw [hx0, ← hy0, Function.update_eq_self]
    rw [hupd, hd]
  | cons c cs ih =>
    simp only [bothDistCoord, runOracle_bind, runOracle_query, bothDistOracle_snd]
    have hc0 : c ≠ ⟨0, by omega⟩ := hcs c List.mem_cons_self
    by_cases hxi0 : x i = ⟨0, by omega⟩
    · have hdist : hammingDist x (Function.update y i c) = d + 1 := by
        rw [hammingDist_update_of_eq x y i c (by rw [hxi0, hy0]) (by rw [hy0]; exact hc0), hd]
      have hnot : ¬ (d + 1 < d) := by omega
      simp only [hdist, hnot, ↓reduceIte]
      exact ih (fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc')) (fun h ↦ absurd hxi0 h)
    · have hne : x i ≠ y i := by rw [hy0]; exact hxi0
      by_cases hcx : c = x i
      · subst hcx
        have hdec : hammingDist x (Function.update y i (x i)) + 1 = d :=
          (hammingDist_update_self_of_ne x y i hne).trans hd
        have hlt : hammingDist x (Function.update y i (x i)) < d := by omega
        simp [hlt]
      · have hsame : hammingDist x (Function.update y i c) = d :=
          (hammingDist_update_of_ne_of_ne x y i c hne hcx).trans hd
        simp only [hsame, lt_irrefl, ↓reduceIte]
        apply ih (fun c' hc' ↦ hcs c' (List.mem_cons_of_mem c hc'))
        intro _
        rcases List.mem_cons.mp (hmem hxi0) with h | h
        · exact absurd h.symm hcx
        · exact h

/-- Sequential coordinate-by-coordinate hill-climbing for `bothDistOracle`. -/
def bothDistClimb {n q : ℕ} :
    List (Fin n) → (Fin n → Fin q) → ℕ → OracleComp (constSpec n q (Bool × ℕ)) (Fin n → Fin q)
  | [], y, _ => pure y
  | i :: is, y, d => do
      let (y', d') ← bothDistCoord i y d (nonzeroAlphabet q)
      bothDistClimb is y' d'

private lemma isQueryBounded_bothDistClimb {n q : ℕ} (idx : List (Fin n)) (y : Fin n → Fin q)
    (d : ℕ) :
    OracleComp.IsQueryBounded (bothDistClimb idx y d) (idx.length * (q - 1)) := by
  induction idx generalizing y d with
  | nil =>
    simp only [bothDistClimb, List.length_nil, zero_mul]
    exact OracleComp.IsCostBounded.pure y 0
  | cons i is ih =>
    have h1 := isQueryBounded_bothDistCoord i y d (nonzeroAlphabet q)
    rw [length_nonzeroAlphabet] at h1
    have hcont : ∀ p : (Fin n → Fin q) × ℕ,
        OracleComp.IsQueryBounded (bothDistClimb is p.1 p.2) (is.length * (q - 1)) :=
      fun p ↦ ih p.1 p.2
    unfold bothDistClimb
    refine (h1.bind hcont).mono ?_
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private lemma runOracle_bothDistClimb {n q ε : ℕ} (hq : 1 ≤ q) {x : Fin n → Fin q}
    (idx : List (Fin n)) (hnodup : idx.Nodup) (y : Fin n → Fin q) (d : ℕ)
    (hd : hammingDist x y = d)
    (hzero : ∀ j ∈ idx, y j = ⟨0, by omega⟩)
    (hfix : ∀ j : Fin n, j ∉ idx → y j = x j) :
    runOracle (bothDistOracle x ε) (bothDistClimb idx y d) = x := by
  induction idx generalizing y d with
  | nil =>
    simp only [bothDistClimb, runOracle_pure]
    funext j
    exact hfix j (by simp)
  | cons i is ih =>
    simp only [bothDistClimb, runOracle_bind]
    have hnodup' := List.nodup_cons.mp hnodup
    have hcs : ∀ c ∈ nonzeroAlphabet q, c ≠ ⟨0, by omega⟩ := by
      intro c hc h0
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hc
      have := congrArg Fin.val (hk.trans h0)
      simp at this
    have hstep := runOracle_bothDistCoord (ε := ε) hq hd (hzero i List.mem_cons_self) hcs
      (fun hne ↦ mem_nonzeroAlphabet_of_ne_zero hq hne)
    rw [hstep]
    apply ih hnodup'.2 (Function.update y i (x i)) (hammingDist x (Function.update y i (x i))) rfl
    · intro j hj
      have hji : j ≠ i := fun h ↦ hnodup'.1 (h ▸ hj)
      rw [Function.update_of_ne hji]
      exact hzero j (List.mem_cons_of_mem i hj)
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hfix j (by simp [hji, hj])

/-- Active hill-climbing attack recovering `x : Fin n → Fin q` (`1 ≤ q`) from `bothDistOracle x ε`
(`main.tex:354-361`). -/
def bothDistAttack (n q : ℕ) (hq : 1 ≤ q) :
    OracleComp (constSpec n q (Bool × ℕ)) (Fin n → Fin q) :=
  if n = 0 then
    pure (fun _ ↦ ⟨0, by omega⟩)
  else do
    let y₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
    let r ← OracleComp.query (spec := constSpec n q (Bool × ℕ)) y₀
    bothDistClimb (List.finRange n) y₀ r.2

/-- **Theorem 5 (`th-both-dist-leak`, `main.tex:354-356`) — exact query complexity & recovery**:
`bothDistAttack n q hq` recovers every `x : Fin n → Fin q` (`1 ≤ q`) from `bothDistOracle x ε`
in at most `n * q` queries (`0` when `n = 0`, `1 + n * (q - 1) ≤ n * q` when `n ≥ 1`). -/
theorem theorem_both_dist_leak {n q ε : ℕ} (hq : 1 ≤ q) :
    OracleComp.IsQueryBounded (bothDistAttack n q hq) (n * q) ∧
    ∀ x : Fin n → Fin q,
      runOracle (bothDistOracle x ε) (bothDistAttack n q hq) = x := by
  refine ⟨?_, ?_⟩
  · unfold bothDistAttack
    split_ifs with hn0
    · exact OracleComp.IsCostBounded.pure _ _
    · have hq1 := OracleComp.IsCostBounded.query (spec := constSpec n q (Bool × ℕ))
        (cost := fun _ ↦ 1) (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q))
      have hcont : ∀ r : Bool × ℕ, OracleComp.IsQueryBounded
          (bothDistClimb (List.finRange n) (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q)) r.2)
          (n * (q - 1)) := by
        intro r
        simpa [List.length_finRange] using
          isQueryBounded_bothDistClimb (List.finRange n)
            (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q)) r.2
      have hle : 1 + n * (q - 1) ≤ n * q := by
        have hn1 : 1 ≤ n := by omega
        have hqeq : (q - 1) + 1 = q := by omega
        calc
          1 + n * (q - 1) ≤ n + n * (q - 1) := Nat.add_le_add_right hn1 _
          _ = n * (q - 1) + n := Nat.add_comm _ _
          _ = n * ((q - 1) + 1) := (Nat.mul_add_one n (q - 1)).symm
          _ = n * q := by rw [hqeq]
      exact (hq1.bind hcont).mono hle
  · intro x
    unfold bothDistAttack
    split_ifs with hn0
    · simp only [runOracle_pure]
      funext i
      exact absurd i.isLt (by omega)
    · simp only [runOracle_bind, runOracle_query, bothDistOracle_snd]
      exact runOracle_bothDistClimb hq (List.finRange n) (List.nodup_finRange n)
        (fun _ ↦ ⟨0, by omega⟩) (hammingDist x (fun _ ↦ ⟨0, by omega⟩)) rfl
        (fun _ _ ↦ rfl) (fun j hj ↦ absurd (List.mem_finRange j) hj)

/-- Big-$\mathcal{O}$ form of Theorem 5 (`th-both-dist-leak`): for all `q ≥ 1` and `n, ε : ℕ`,
`bothDistAttack` recovers every `x : Fin n → Fin q` in at most `n * q` queries. -/
theorem theorem_both_dist_leak_bigO :
    ∃ C : ℕ, ∀ (n q ε : ℕ), 1 ≤ q →
      ∃ prog : OracleComp (constSpec n q (Bool × ℕ)) (Fin n → Fin q),
        OracleComp.IsQueryBounded prog (C * (n * q)) ∧
        ∀ x : Fin n → Fin q, runOracle (bothDistOracle x ε) prog = x := by
  refine ⟨1, fun n q ε hq ↦ ⟨bothDistAttack n q hq, ?_, (theorem_both_dist_leak hq).2⟩⟩
  simpa using (theorem_both_dist_leak (ε := ε) hq).1

/-! ### Theorem 6: Error-Position Leakage Below and Above Threshold (`th-both-pos-leak`) -/

/-- Sweep constant vectors `(c, ..., c)` for `c ∈ cs`, recording each coordinate `i` not flagged
as erroneous. -/
def bothPosSweep {n q : ℕ} :
    List (Fin q) → (Fin n → Fin q) →
      OracleComp (constSpec n q (Bool × Finset (Fin n))) (Fin n → Fin q)
  | [], acc => pure acc
  | c :: cs, acc => do
      let r ← OracleComp.query (spec := constSpec n q (Bool × Finset (Fin n))) (fun _ ↦ c)
      let acc' : Fin n → Fin q := fun i ↦ if i ∉ r.2 then c else acc i
      bothPosSweep cs acc'

private lemma isQueryBounded_bothPosSweep {n q : ℕ} (cs : List (Fin q)) (acc : Fin n → Fin q) :
    OracleComp.IsQueryBounded (bothPosSweep cs acc) cs.length := by
  induction cs generalizing acc with
  | nil => exact OracleComp.IsCostBounded.pure acc 0
  | cons c cs ih =>
    have hq := OracleComp.IsCostBounded.query
      (spec := constSpec n q (Bool × Finset (Fin n))) (cost := fun _ ↦ 1) (fun _ ↦ c)
    have hcont : ∀ r : Bool × Finset (Fin n), OracleComp.IsQueryBounded
        (bothPosSweep cs (fun i ↦ if i ∉ r.2 then c else acc i)) cs.length :=
      fun _ ↦ ih _
    unfold bothPosSweep
    refine (hq.bind hcont).mono ?_
    simp [Nat.add_comm]

private lemma runOracle_bothPosSweep {n q ε : ℕ} {x : Fin n → Fin q}
    (cs : List (Fin q)) (acc : Fin n → Fin q)
    (hinv : ∀ i : Fin n, x i ∉ cs → acc i = x i) :
    runOracle (bothPosOracle x ε) (bothPosSweep cs acc) = x := by
  induction cs generalizing acc with
  | nil =>
    simp only [bothPosSweep, runOracle_pure]
    funext i
    exact hinv i (by simp)
  | cons c cs ih =>
    simp only [bothPosSweep, runOracle_bind, runOracle_query, bothPosOracle_snd]
    apply ih
    intro i hi_not
    by_cases hic : x i = c
    · have hnot_err : i ∉ errorPositions x (fun _ ↦ c) := by
        simp [mem_errorPositions, hic]
      simp [hnot_err, hic]
    · have herr : i ∈ errorPositions x (fun _ ↦ c) := mem_errorPositions.mpr hic
      simp [herr, hinv i (by simp [hic, hi_not])]

/-- Active attack recovering `x : Fin n → Fin q` (`1 ≤ q`) from `bothPosOracle x ε` in `q - 1`
constant-vector queries (`main.tex:366-372`). -/
def bothPosAttack (n q : ℕ) (hq : 1 ≤ q) :
    OracleComp (constSpec n q (Bool × Finset (Fin n))) (Fin n → Fin q) :=
  bothPosSweep (initAlphabet q) (fun _ ↦ ⟨q - 1, by omega⟩)

/-- **Theorem 6 (`th-both-pos-leak`, `main.tex:366-368`) — exact query complexity & recovery**:
`bothPosAttack n q hq` recovers every `x : Fin n → Fin q` (`1 ≤ q`) from `bothPosOracle x ε` in
at most `q - 1 ≤ q` queries. -/
theorem theorem_both_pos_leak {n q ε : ℕ} (hq : 1 ≤ q) :
    OracleComp.IsQueryBounded (bothPosAttack n q hq) (q - 1) ∧
    q - 1 ≤ q ∧
    ∀ x : Fin n → Fin q,
      runOracle (bothPosOracle x ε) (bothPosAttack n q hq) = x := by
  refine ⟨?_, by omega, ?_⟩
  · unfold bothPosAttack
    simpa [length_initAlphabet] using isQueryBounded_bothPosSweep (n := n) (initAlphabet q)
      (fun _ ↦ ⟨q - 1, by omega⟩)
  · intro x
    unfold bothPosAttack
    apply runOracle_bothPosSweep
    intro i hnot
    exact (eq_last_of_notMem_initAlphabet (by omega) hnot).symm

/-- Big-$\mathcal{O}$ form of Theorem 6 (`th-both-pos-leak`): for all `q ≥ 1` and `n, ε : ℕ`,
`bothPosAttack` recovers every `x : Fin n → Fin q` in at most `q` queries. -/
theorem theorem_both_pos_leak_bigO :
    ∃ C : ℕ, ∀ (n q ε : ℕ), 1 ≤ q →
      ∃ prog : OracleComp (constSpec n q (Bool × Finset (Fin n))) (Fin n → Fin q),
        OracleComp.IsQueryBounded prog (C * q) ∧
        ∀ x : Fin n → Fin q, runOracle (bothPosOracle x ε) prog = x := by
  refine ⟨1, fun n q ε hq ↦ ⟨bothPosAttack n q hq, ?_, (theorem_both_pos_leak hq).2.2⟩⟩
  simpa using (theorem_both_pos_leak (n := n) (ε := ε) hq).1.mono (by omega)

/-- Concrete verification of Figure 2 (`fig:reverse_master_mind`, `main.tex:374-386`): in
`Fin 5 → Fin 4`, hidden vector `(0, 1, 3, 2, 2)` is recovered by `bothPosAttack 5 4` in `3`
queries (`(0,0,0,0,0)`, `(1,1,1,1,1)`, `(2,2,2,2,2)`, inferring `3` by elimination). -/
theorem figure_reverse_mastermind_witness (ε : ℕ) :
    let x : Fin 5 → Fin 4 := ![0, 1, 3, 2, 2]
    OracleComp.IsQueryBounded (bothPosAttack 5 4 (by omega)) 3 ∧
      runOracle (bothPosOracle x ε) (bothPosAttack 5 4 (by omega)) = x := by
  exact ⟨(theorem_both_pos_leak (n := 5) (q := 4) (ε := ε) (by omega)).1,
    (theorem_both_pos_leak (n := 5) (q := 4) (ε := ε) (by omega)).2.2 ![0, 1, 3, 2, 2]⟩

/-! ### Theorem 7: Positions and Values Below and Above Threshold (`th-both-pos-and-val-leak`) -/

/-- Active attack recovering `x : Fin n → Fin q` (`1 ≤ q`) from `bothPosValOracle x ε` in `1`
query (`main.tex:390-396`). -/
def bothPosValAttack (n q : ℕ) (hq : 1 ≤ q) :
    OracleComp (constSpec n q (Bool × (Fin n → ℤ))) (Fin n → Fin q) := do
  let y₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
  let r ← OracleComp.query (spec := constSpec n q (Bool × (Fin n → ℤ))) y₀
  pure (reconstructFromDiff (by omega) y₀ r.2)

/-- **Theorem 7 (`th-both-pos-and-val-leak`, `main.tex:390-392`) — exact query complexity &
recovery**: `bothPosValAttack n q hq` recovers every `x : Fin n → Fin q` (`1 ≤ q`) from
`bothPosValOracle x ε` in exactly `1` query. -/
theorem theorem_both_pos_and_val_leak {n q ε : ℕ} (hq : 1 ≤ q) :
    OracleComp.IsQueryBounded (bothPosValAttack n q hq) 1 ∧
    ∀ x : Fin n → Fin q,
      runOracle (bothPosValOracle x ε) (bothPosValAttack n q hq) = x := by
  refine ⟨?_, ?_⟩
  · have hq1 := OracleComp.IsCostBounded.query (spec := constSpec n q (Bool × (Fin n → ℤ)))
      (cost := fun _ ↦ 1) (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q))
    have hcont : ∀ r : Bool × (Fin n → ℤ),
        OracleComp.IsQueryBounded (spec := constSpec n q (Bool × (Fin n → ℤ)))
          (pure (reconstructFromDiff (by omega) (fun _ : Fin n ↦ (⟨0, by omega⟩ : Fin q)) r.2))
          0 :=
      fun _ ↦ OracleComp.IsCostBounded.pure _ 0
    unfold bothPosValAttack
    refine (hq1.bind hcont).mono ?_
    omega
  · intro x
    simp only [bothPosValAttack, runOracle_bind, runOracle_query, bothPosValOracle_snd,
      runOracle_pure, reconstructFromDiff_errorDiff]

/-- Big-$\mathcal{O}$ form of Theorem 7 (`th-both-pos-and-val-leak`): for all `q ≥ 1` and
`n, ε : ℕ`, `bothPosValAttack` recovers every `x : Fin n → Fin q` in `1` query. -/
theorem theorem_both_pos_and_val_leak_bigO :
    ∃ C : ℕ, ∀ (n q ε : ℕ), 1 ≤ q →
      ∃ prog : OracleComp (constSpec n q (Bool × (Fin n → ℤ))) (Fin n → Fin q),
        OracleComp.IsQueryBounded prog C ∧
        ∀ x : Fin n → Fin q, runOracle (bothPosValOracle x ε) prog = x :=
  ⟨1, fun n q ε hq ↦ ⟨bothPosValAttack n q hq, (theorem_both_pos_and_val_leak (ε := ε) hq).1,
    (theorem_both_pos_and_val_leak (ε := ε) hq).2⟩⟩

end Papers.arxiv_2307_13717
