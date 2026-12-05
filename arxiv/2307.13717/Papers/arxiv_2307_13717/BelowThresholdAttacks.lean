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

public import Papers.arxiv_2307_13717.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card

/-!
# Active Attacks under Leakage Below the Threshold (Section 3.1.2)

Formalizes Section 3.1.2 (`main.tex:293-336`) of `arXiv:2307.13717`:

- **Theorem 1 (`th-below-leak-dist`, `main.tex:301-303`)**: `belowDistAttack` recovers any
  `x : Fin n → Fin q` (`2 ≤ q`) from `belowDistOracle x ε` in at most
  `q ^ (n - ε) + n + (q - 2) * ε ≤ 2 * (q ^ (n - ε) + q * ε)` queries.
- **Theorem 2 (`th-below-leak-pos`, `main.tex:313-315`)**: `belowPosAttack` recovers any
  `x : Fin n → Fin q` (`1 ≤ q`) from `belowPosOracle x ε` in at most
  `q ^ (n - ε) + (q - 1) ≤ q ^ (n - ε) + q` queries.
- **Theorem 3 (`th-below-leak-value-and-pos`, `main.tex:327-329`)**: `belowPosValAttack` recovers
  any `x : Fin n → Fin q` (`1 ≤ q`) from `belowPosValOracle x ε` in at most `q ^ (n - ε)` queries.
-/

public section

namespace Papers.arxiv_2307_13717

open Cslib

/-! ### Theorem 1: Leakage of Distance Below the Threshold (`th-below-leak-dist`) -/

/-- The list of all alphabet symbols in `Fin q` distinct from `v`. -/
def otherValues {q : ℕ} (v : Fin q) : List (Fin q) :=
  (List.finRange q).filter (· ≠ v)

private lemma mem_otherValues {q : ℕ} {v w : Fin q} : w ∈ otherValues v ↔ w ≠ v := by
  simp [otherValues, List.mem_finRange]

private lemma length_otherValues {q : ℕ} (v : Fin q) : (otherValues v).length = q - 1 := by
  have hnodup : (otherValues v).Nodup := (List.nodup_finRange q).filter _
  have htoFinset : (otherValues v).toFinset = Finset.univ.erase v := by
    ext w
    simp [otherValues]
  rw [← List.toFinset_card_of_nodup hnodup, htoFinset, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

/-- Try candidate values `vs` at coordinate `i`, returning the first update that strictly reduces
the leaked distance below `d`. -/
def tryRemaining {n q : ℕ} (i : Fin n) (y : Fin n → Fin q) (d : ℕ) :
    List (Fin q) → OracleComp (constSpec n q (Option ℕ)) (Fin n → Fin q)
  | [] => pure y
  | v :: vs => do
      let r ← OracleComp.query (spec := constSpec n q (Option ℕ)) (Function.update y i v)
      match r with
      | some d' => if d' < d then pure (Function.update y i v) else tryRemaining i y d vs
      | none => tryRemaining i y d vs

private lemma isQueryBounded_tryRemaining {n q : ℕ} (i : Fin n) (y : Fin n → Fin q) (d : ℕ)
    (vs : List (Fin q)) :
    OracleComp.IsQueryBounded (tryRemaining i y d vs) vs.length := by
  induction vs with
  | nil => exact OracleComp.IsCostBounded.pure y 0
  | cons v vs ih =>
    dsimp only [tryRemaining]
    have hq := OracleComp.IsCostBounded.query (spec := constSpec n q (Option ℕ))
      (cost := fun _ ↦ 1) (Function.update y i v)
    refine (hq.bind (m := vs.length) fun r ↦ ?_).mono (by simp [Nat.add_comm])
    cases r with
    | none => exact ih
    | some d' =>
      dsimp only
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · exact ih

private lemma runOracle_tryRemaining {n q ε : ℕ} {x y : Fin n → Fin q} {i : Fin n} {d : ℕ}
    {vs : List (Fin q)} (hd : hammingDist x y = d) (hle : d ≤ ε) (hne : x i ≠ y i)
    (hmem : x i ∈ vs) :
    runOracle (belowDistOracle x ε) (tryRemaining i y d vs) = Function.update y i (x i) := by
  induction vs with
  | nil => cases hmem
  | cons v vs ih =>
    simp only [tryRemaining, runOracle_bind, runOracle_query]
    by_cases hv : v = x i
    · subst hv
      have hdist : hammingDist x (Function.update y i (x i)) + 1 = d :=
        (hammingDist_update_self_of_ne x y i hne).trans hd
      have hle' : hammingDist x (Function.update y i (x i)) ≤ ε := by omega
      have hlt' : hammingDist x (Function.update y i (x i)) < d := by omega
      have hor : belowDistOracle x ε (Function.update y i (x i)) =
          some (hammingDist x (Function.update y i (x i))) :=
        belowDistOracle_eq_some_iff.mpr ⟨hle', rfl⟩
      simp [hor, hlt']
    · have hdist : hammingDist x (Function.update y i v) = d :=
        (hammingDist_update_of_ne_of_ne x y i v hne hv).trans hd
      have hle' : hammingDist x (Function.update y i v) ≤ ε := by omega
      have hor : belowDistOracle x ε (Function.update y i v) = some d :=
        belowDistOracle_eq_some_iff.mpr ⟨hle', hdist⟩
      have hmem' : x i ∈ vs := by
        rcases List.mem_cons.mp hmem with rfl | hvs
        · exact absurd rfl hv
        · exact hvs
      simp only [hor, lt_irrefl, ↓reduceIte]
      exact ih hmem'

/-- Phase 2 hill-climber for `belowDistOracle`: scans coordinates `idx` with remaining-error
budget `rem`, spending `1` query on correct coordinates and at most `q - 1` queries on erroneous
coordinates. -/
def belowDistClimb {n q : ℕ} (hq : 2 ≤ q) :
    List (Fin n) → ℕ → (Fin n → Fin q) → ℕ →
      OracleComp (constSpec n q (Option ℕ)) (Fin n → Fin q)
  | [], _, y, _ => pure y
  | _, 0, y, _ => pure y
  | i :: is, rem + 1, y, d =>
      match otherValues (y i) with
      | [] => pure y
      | v₁ :: rest => do
          let r ← OracleComp.query (spec := constSpec n q (Option ℕ)) (Function.update y i v₁)
          match r with
          | some d' =>
              if d' < d then
                belowDistClimb hq is rem (Function.update y i v₁) d'
              else if d' = d then do
                let y' ← tryRemaining i y d rest
                belowDistClimb hq is rem y' (d - 1)
              else
                belowDistClimb hq is (rem + 1) y d
          | none =>
              belowDistClimb hq is (rem + 1) y d

private lemma isQueryBounded_belowDistClimb {n q : ℕ} (hq : 2 ≤ q) (idx : List (Fin n))
    (rem : ℕ) (y : Fin n → Fin q) (d : ℕ) :
    OracleComp.IsQueryBounded (belowDistClimb hq idx rem y d)
      (idx.length + (q - 2) * rem) := by
  induction idx generalizing rem y d with
  | nil => exact OracleComp.IsCostBounded.pure y _
  | cons i is ih =>
    cases rem with
    | zero => exact OracleComp.IsCostBounded.pure y _
    | succ rem =>
      unfold belowDistClimb
      cases hoth : otherValues (y i) with
      | nil => exact OracleComp.IsCostBounded.pure y _
      | cons v₁ rest =>
        have hrest_len : rest.length = q - 2 := by
          have hlen := length_otherValues (y i)
          rw [hoth, List.length_cons] at hlen
          omega
        have hq1 := OracleComp.IsCostBounded.query (spec := constSpec n q (Option ℕ))
          (cost := fun _ ↦ 1) (Function.update y i v₁)
        refine (hq1.bind (m := is.length + (q - 2) * (rem + 1)) fun r ↦ ?_).mono
          (by rw [List.length_cons]; omega)
        cases r with
        | none => exact ih (rem + 1) y d
        | some d' =>
          dsimp only
          split_ifs with hlt heq
          · exact (ih rem (Function.update y i v₁) d').mono (by
              have : (q - 2) * rem ≤ (q - 2) * (rem + 1) := Nat.mul_le_mul_left _ (by omega)
              omega)
          · have htry := isQueryBounded_tryRemaining i y d rest
            have hbind := htry.bind (fun y' ↦ ih rem y' (d - 1))
            exact hbind.mono (by
              rw [hrest_len]
              have : q - 2 + (is.length + (q - 2) * rem) =
                  is.length + (q - 2) * (rem + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
                omega
              omega)
          · exact ih (rem + 1) y d

private lemma runOracle_belowDistClimb {n q ε : ℕ} (hq : 2 ≤ q) {x : Fin n → Fin q}
    (idx : List (Fin n)) (rem : ℕ) (y : Fin n → Fin q) (d : ℕ)
    (hd : hammingDist x y = d) (hle : d ≤ ε) (hrem : d ≤ rem)
    (hfix : ∀ j : Fin n, j ∉ idx → y j = x j) :
    runOracle (belowDistOracle x ε) (belowDistClimb hq idx rem y d) = x := by
  induction idx generalizing rem y d with
  | nil =>
    simp only [belowDistClimb, runOracle_pure]
    funext j
    exact hfix j (by simp)
  | cons i is ih =>
    cases rem with
    | zero =>
      simp only [belowDistClimb, runOracle_pure]
      have hd0 : hammingDist x y = 0 := by omega
      exact (hammingDist_eq_zero.mp hd0).symm
    | succ rem =>
      unfold belowDistClimb
      cases hoth : otherValues (y i) with
      | nil =>
        have hlen := length_otherValues (y i)
        rw [hoth, List.length_nil] at hlen
        omega
      | cons v₁ rest =>
        simp only [runOracle_bind, runOracle_query]
        have hv₁_ne : v₁ ≠ y i := by
          have : v₁ ∈ otherValues (y i) := by simp [hoth]
          exact mem_otherValues.mp this
        by_cases hxi : x i = y i
        · have hdist : hammingDist x (Function.update y i v₁) = d + 1 := by
            rw [hammingDist_update_of_eq x y i v₁ hxi hv₁_ne, hd]
          have hfix' : ∀ j : Fin n, j ∉ is → y j = x j := by
            intro j hj
            by_cases hji : j = i
            · subst hji; exact hxi.symm
            · exact hfix j (by simp [hji, hj])
          by_cases hle1 : d + 1 ≤ ε
          · have hor : belowDistOracle x ε (Function.update y i v₁) = some (d + 1) :=
              belowDistOracle_eq_some_iff.mpr ⟨by omega, hdist⟩
            have h1 : ¬ (d + 1 < d) := by omega
            have h2 : ¬ (d + 1 = d) := by omega
            simp only [hor, h1, h2, ↓reduceIte]
            exact ih (rem + 1) y d hd hle hrem hfix'
          · have hor : belowDistOracle x ε (Function.update y i v₁) = none :=
              belowDistOracle_eq_none_iff.mpr (by omega)
            simp only [hor]
            exact ih (rem + 1) y d hd hle hrem hfix'
        · by_cases hv₁_eq : v₁ = x i
          · subst hv₁_eq
            have hdist_add : hammingDist x (Function.update y i (x i)) + 1 = d :=
              (hammingDist_update_self_of_ne x y i hxi).trans hd
            have hlt : hammingDist x (Function.update y i (x i)) < d := by omega
            have hle' : hammingDist x (Function.update y i (x i)) ≤ ε := by omega
            have hor : belowDistOracle x ε (Function.update y i (x i)) =
                some (hammingDist x (Function.update y i (x i))) :=
              belowDistOracle_eq_some_iff.mpr ⟨hle', rfl⟩
            simp only [hor, hlt, ↓reduceIte]
            apply ih rem (Function.update y i (x i)) (hammingDist x (Function.update y i (x i)))
              rfl hle' (by omega)
            intro j hj
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              exact hfix j (by simp [hji, hj])
          · have hdist : hammingDist x (Function.update y i v₁) = d :=
              (hammingDist_update_of_ne_of_ne x y i v₁ hxi hv₁_eq).trans hd
            have hor : belowDistOracle x ε (Function.update y i v₁) = some d :=
              belowDistOracle_eq_some_iff.mpr ⟨by omega, hdist⟩
            simp only [hor, lt_irrefl, ↓reduceIte, runOracle_bind]
            have hmem_rest : x i ∈ rest := by
              have hmem_all : x i ∈ otherValues (y i) := mem_otherValues.mpr hxi
              rw [hoth] at hmem_all
              rcases List.mem_cons.mp hmem_all with h | h
              · exact absurd h.symm hv₁_eq
              · exact h
            have htry := runOracle_tryRemaining hd hle hxi hmem_rest
            rw [htry]
            have hdist_add : hammingDist x (Function.update y i (x i)) + 1 = d :=
              (hammingDist_update_self_of_ne x y i hxi).trans hd
            apply ih rem (Function.update y i (x i)) (d - 1) (by omega) (by omega) (by omega)
            intro j hj
            by_cases hji : j = i
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              exact hfix j (by simp [hji, hj])

/-- Active attack recovering `x : Fin n → Fin q` (`2 ≤ q`) from `belowDistOracle x ε`
(`main.tex:301-309`). -/
def belowDistAttack (n q ε : ℕ) (hq : 2 ≤ q) :
    OracleComp (constSpec n q (Option ℕ)) (Fin n → Fin q) := do
  match ← searchList Option.isSome (prefixCandidates n q ε (by omega)) with
  | some (y, some d) => belowDistClimb hq (List.finRange n) ε y d
  | _ => pure (fun _ ↦ ⟨0, by omega⟩)

/-- **Theorem 1 (`th-below-leak-dist`, `main.tex:301-303`) — exact query complexity & recovery**:
`belowDistAttack n q ε hq` recovers every `x : Fin n → Fin q` (`2 ≤ q`) from `belowDistOracle x ε`
in at most `q ^ (n - ε) + n + (q - 2) * ε ≤ 2 * (q ^ (n - ε) + q * ε)` queries. -/
theorem theorem_below_leak_dist {n q ε : ℕ} (hq : 2 ≤ q) :
    OracleComp.IsQueryBounded (belowDistAttack n q ε hq) (q ^ (n - ε) + n + (q - 2) * ε) ∧
    q ^ (n - ε) + n + (q - 2) * ε ≤ 2 * (q ^ (n - ε) + q * ε) ∧
    ∀ x : Fin n → Fin q,
      runOracle (belowDistOracle x ε) (belowDistAttack n q ε hq) = x := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := isQueryBounded_searchList (n := n) (q := q) (R := Option ℕ)
      Option.isSome (prefixCandidates n q ε (by omega))
    rw [length_prefixCandidates] at h1
    have hcont : ∀ res : Option ((Fin n → Fin q) × Option ℕ),
        OracleComp.IsQueryBounded
          (match res with
            | some (y, some d) => belowDistClimb hq (List.finRange n) ε y d
            | _ => pure (fun _ ↦ ⟨0, by omega⟩))
          (n + (q - 2) * ε) := by
      intro res
      rcases res with _ | ⟨y, _ | d⟩
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · simpa [List.length_finRange] using
          isQueryBounded_belowDistClimb hq (List.finRange n) ε y d
    unfold belowDistAttack
    exact (h1.bind hcont).mono (by omega)
  · have hpow : n - ε ≤ q ^ (n - ε) := by
      have h2 : n - ε ≤ 2 ^ (n - ε) := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact h2.trans (Nat.pow_le_pow_left hq (n - ε))
    have hn_le : n ≤ (n - ε) + ε := by omega
    have hmul : (q - 2) * ε + ε ≤ q * ε := by
      have : (q - 2 + 1) * ε ≤ q * ε := Nat.mul_le_mul_right ε (by omega)
      linarith
    omega
  · intro x
    simp only [belowDistAttack, runOracle_bind]
    obtain ⟨y₀, hy₀, hdist₀⟩ := exists_mem_prefixCandidates_hammingDist_le (by omega) x (ε := ε)
    have hex : ∃ y ∈ prefixCandidates n q ε (by omega),
        Option.isSome (belowDistOracle x ε y) = true := by
      refine ⟨y₀, hy₀, ?_⟩
      rw [belowDistOracle_eq_some_iff.mpr ⟨hdist₀, rfl⟩]
      rfl
    obtain ⟨y, r, hres, -, hor, hr⟩ := runOracle_searchList_of_exists hex
    rw [hres]
    cases r with
    | none => simp at hr
    | some d =>
      obtain ⟨hle, hdeq⟩ := belowDistOracle_eq_some_iff.mp hor
      have hdle : d ≤ ε := by omega
      exact runOracle_belowDistClimb hq (List.finRange n) ε y d hdeq hdle hdle
        (fun j hj ↦ absurd (List.mem_finRange j) hj)

/-- Big-$\mathcal{O}$ form of Theorem 1 (`th-below-leak-dist`): there is an explicit universal
constant `C = 2` such that for all `q ≥ 2` and `n, ε : ℕ`, `belowDistAttack` recovers every
`x : Fin n → Fin q` in at most `C * (q ^ (n - ε) + q * ε)` queries. -/
theorem theorem_below_leak_dist_bigO :
    ∃ C : ℕ, ∀ (n q ε : ℕ), 2 ≤ q →
      ∃ prog : OracleComp (constSpec n q (Option ℕ)) (Fin n → Fin q),
        OracleComp.IsQueryBounded prog (C * (q ^ (n - ε) + q * ε)) ∧
        ∀ x : Fin n → Fin q, runOracle (belowDistOracle x ε) prog = x := by
  refine ⟨2, fun n q ε hq ↦ ⟨belowDistAttack n q ε hq, ?_, (theorem_below_leak_dist hq).2.2⟩⟩
  exact (theorem_below_leak_dist hq).1.mono (theorem_below_leak_dist hq).2.1

/-! ### Theorem 2: Leakage of Error Positions Below the Threshold (`th-below-leak-pos`) -/

/-- Phase 2 recovery from an accepted vector `y` and its leaked error-position set `E`:
tests each candidate symbol `c ∈ cs` simultaneously across all positions in `E`, keeping known
coordinates outside `E` equal to `y` so every query remains within distance `ε`. -/
def belowPosSweep {n q : ℕ} (y : Fin n → Fin q) (E : Finset (Fin n)) :
    List (Fin q) → (Fin n → Fin q) →
      OracleComp (constSpec n q (Option (Finset (Fin n)))) (Fin n → Fin q)
  | [], acc => pure acc
  | c :: cs, acc => do
      let qvec : Fin n → Fin q := fun i ↦ if i ∈ E then c else y i
      let r ← OracleComp.query (spec := constSpec n q (Option (Finset (Fin n)))) qvec
      match r with
      | some E' =>
          let acc' : Fin n → Fin q := fun i ↦ if i ∈ E ∧ i ∉ E' then c else acc i
          belowPosSweep y E cs acc'
      | none =>
          belowPosSweep y E cs acc

private lemma isQueryBounded_belowPosSweep {n q : ℕ} (y : Fin n → Fin q) (E : Finset (Fin n))
    (cs : List (Fin q)) (acc : Fin n → Fin q) :
    OracleComp.IsQueryBounded (belowPosSweep y E cs acc) cs.length := by
  induction cs generalizing acc with
  | nil => exact OracleComp.IsCostBounded.pure acc 0
  | cons c cs ih =>
    dsimp only [belowPosSweep]
    have hq := OracleComp.IsCostBounded.query
      (spec := constSpec n q (Option (Finset (Fin n)))) (cost := fun _ ↦ 1)
      (fun i ↦ if i ∈ E then c else y i)
    refine (hq.bind (m := cs.length) fun r ↦ ?_).mono (by simp [Nat.add_comm])
    cases r <;> exact ih _

private lemma runOracle_belowPosSweep {n q ε : ℕ} {x y : Fin n → Fin q} {E : Finset (Fin n)}
    (hE : errorPositions x y = E) (hle : hammingDist x y ≤ ε)
    (cs : List (Fin q)) (acc : Fin n → Fin q)
    (hinv : ∀ i : Fin n, (i ∉ E ∨ x i ∉ cs) → acc i = x i) :
    runOracle (belowPosOracle x ε) (belowPosSweep y E cs acc) = x := by
  induction cs generalizing acc with
  | nil =>
    simp only [belowPosSweep, runOracle_pure]
    funext i
    exact hinv i (Or.inr (by simp))
  | cons c cs ih =>
    simp only [belowPosSweep, runOracle_bind, runOracle_query]
    let qvec : Fin n → Fin q := fun i ↦ if i ∈ E then c else y i
    have hsub : errorPositions x qvec ⊆ E := by
      intro i hi
      by_contra hnot
      have hiE : i ∉ errorPositions x y := by rwa [hE]
      have hxy : x i = y i := not_not.mp (mt mem_errorPositions.mpr hiE)
      have hne : x i ≠ qvec i := mem_errorPositions.mp hi
      exact hne (by simp [qvec, hnot, hxy])
    have hdist_le : hammingDist x qvec ≤ ε := by
      calc
        hammingDist x qvec = (errorPositions x qvec).card := (card_errorPositions x qvec).symm
        _ ≤ E.card := Finset.card_le_card hsub
        _ = hammingDist x y := by rw [← hE, card_errorPositions]
        _ ≤ ε := hle
    have hor : belowPosOracle x ε (fun i ↦ if i ∈ E then c else y i) =
        some (errorPositions x qvec) :=
      belowPosOracle_eq_some_iff.mpr ⟨hdist_le, rfl⟩
    rw [hor]
    apply ih
    intro i hcase
    rcases hcase with hi_notE | hi_notcs
    · have hcond : ¬ (i ∈ E ∧ i ∉ errorPositions x qvec) := fun h ↦ hi_notE h.1
      simp only [hcond, ↓reduceIte]
      exact hinv i (Or.inl hi_notE)
    · by_cases hic : x i = c
      · by_cases hiE : i ∈ E
        · have hnot_err : i ∉ errorPositions x qvec := by
            simp [mem_errorPositions, qvec, hiE, hic]
          simp [hiE, hnot_err, hic]
        · have hcond : ¬ (i ∈ E ∧ i ∉ errorPositions x qvec) := fun h ↦ hiE h.1
          simp only [hcond, ↓reduceIte]
          exact hinv i (Or.inl hiE)
      · have hnot_mem : x i ∉ c :: cs := by simp [hic, hi_notcs]
        have hcond : ¬ (i ∈ E ∧ i ∉ errorPositions x qvec) := by
          intro h
          have hEq : x i = qvec i := not_not.mp (mt mem_errorPositions.mpr h.2)
          have : x i = c := by simpa [qvec, h.1] using hEq
          exact hic this
        simp only [hcond, ↓reduceIte]
        exact hinv i (Or.inr hnot_mem)

/-- The list of the first `q - 1` alphabet symbols `0, 1, ..., q - 2` in `Fin q`. -/
def initAlphabet (q : ℕ) : List (Fin q) :=
  (List.finRange (q - 1)).map fun k ↦ ⟨k.val, by omega⟩

/-- `initAlphabet q` has length `q - 1`. -/
theorem length_initAlphabet (q : ℕ) : (initAlphabet q).length = q - 1 := by
  simp [initAlphabet, List.length_finRange]

/-- Any element of `Fin q` absent from `initAlphabet q` equals `q - 1`. -/
theorem eq_last_of_notMem_initAlphabet {q : ℕ} (hq : 0 < q) {a : Fin q}
    (hnot : a ∉ initAlphabet q) : a = ⟨q - 1, by omega⟩ := by
  apply Fin.ext
  change a.val = q - 1
  by_contra hne
  have hlt : a.val < q - 1 := by omega
  apply hnot
  exact List.mem_map.mpr ⟨⟨a.val, hlt⟩, List.mem_finRange _, Fin.ext rfl⟩

/-- Active attack recovering `x : Fin n → Fin q` (`1 ≤ q`) from `belowPosOracle x ε`
(`main.tex:313-320`). -/
def belowPosAttack (n q ε : ℕ) (hq : 1 ≤ q) :
    OracleComp (constSpec n q (Option (Finset (Fin n)))) (Fin n → Fin q) := do
  match ← searchList Option.isSome (prefixCandidates n q ε (by omega)) with
  | some (y, some E) =>
      let initAcc : Fin n → Fin q := fun i ↦ if i ∈ E then ⟨q - 1, by omega⟩ else y i
      belowPosSweep y E (initAlphabet q) initAcc
  | _ => pure (fun _ ↦ ⟨0, by omega⟩)

/-- **Theorem 2 (`th-below-leak-pos`, `main.tex:313-315`) — exact query complexity & recovery**:
`belowPosAttack n q ε hq` recovers every `x : Fin n → Fin q` (`1 ≤ q`) from `belowPosOracle x ε`
in at most `q ^ (n - ε) + (q - 1) ≤ q ^ (n - ε) + q` queries. -/
theorem theorem_below_leak_pos {n q ε : ℕ} (hq : 1 ≤ q) :
    OracleComp.IsQueryBounded (belowPosAttack n q ε hq) (q ^ (n - ε) + (q - 1)) ∧
    q ^ (n - ε) + (q - 1) ≤ q ^ (n - ε) + q ∧
    ∀ x : Fin n → Fin q,
      runOracle (belowPosOracle x ε) (belowPosAttack n q ε hq) = x := by
  refine ⟨?_, by omega, ?_⟩
  · have h1 := isQueryBounded_searchList (n := n) (q := q)
      (R := Option (Finset (Fin n))) Option.isSome (prefixCandidates n q ε (by omega))
    rw [length_prefixCandidates] at h1
    have hcont : ∀ res : Option ((Fin n → Fin q) × Option (Finset (Fin n))),
        OracleComp.IsQueryBounded
          (match res with
            | some (y, some E) =>
                belowPosSweep y E (initAlphabet q)
                  (fun i ↦ if i ∈ E then ⟨q - 1, by omega⟩ else y i)
            | _ => pure (fun _ ↦ ⟨0, by omega⟩))
          (q - 1) := by
      intro res
      rcases res with _ | ⟨y, _ | E⟩
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · simpa [length_initAlphabet] using
          isQueryBounded_belowPosSweep y E (initAlphabet q)
            (fun i ↦ if i ∈ E then ⟨q - 1, by omega⟩ else y i)
    unfold belowPosAttack
    exact h1.bind hcont
  · intro x
    simp only [belowPosAttack, runOracle_bind]
    obtain ⟨y₀, hy₀, hdist₀⟩ := exists_mem_prefixCandidates_hammingDist_le (by omega) x (ε := ε)
    have hex : ∃ y ∈ prefixCandidates n q ε (by omega),
        Option.isSome (belowPosOracle x ε y) = true := by
      refine ⟨y₀, hy₀, ?_⟩
      rw [belowPosOracle_eq_some_iff.mpr ⟨hdist₀, rfl⟩]
      rfl
    obtain ⟨y, r, hres, -, hor, hr⟩ := runOracle_searchList_of_exists hex
    rw [hres]
    cases r with
    | none => simp at hr
    | some E =>
      obtain ⟨hle, hE⟩ := belowPosOracle_eq_some_iff.mp hor
      exact runOracle_belowPosSweep hE hle (initAlphabet q)
        (fun i ↦ if i ∈ E then ⟨q - 1, by omega⟩ else y i)
        (fun i hcase ↦ by
          rcases hcase with hi_notE | hnot
          · have hiE' : i ∉ errorPositions x y := by rwa [hE]
            simp [hi_notE, (not_not.mp (mt mem_errorPositions.mpr hiE')).symm]
          · split_ifs with hiE
            · exact (eq_last_of_notMem_initAlphabet (by omega) hnot).symm
            · have hiE' : i ∉ errorPositions x y := by rwa [hE]
              exact (not_not.mp (mt mem_errorPositions.mpr hiE')).symm)

/-- Big-$\mathcal{O}$ form of Theorem 2 (`th-below-leak-pos`): for all `q ≥ 1` and `n, ε : ℕ`,
`belowPosAttack` recovers every `x : Fin n → Fin q` in at most `q ^ (n - ε) + q` queries. -/
theorem theorem_below_leak_pos_bigO :
    ∃ C : ℕ, ∀ (n q ε : ℕ), 1 ≤ q →
      ∃ prog : OracleComp (constSpec n q (Option (Finset (Fin n)))) (Fin n → Fin q),
        OracleComp.IsQueryBounded prog (C * (q ^ (n - ε) + q)) ∧
        ∀ x : Fin n → Fin q, runOracle (belowPosOracle x ε) prog = x := by
  refine ⟨1, fun n q ε hq ↦ ⟨belowPosAttack n q ε hq, ?_, (theorem_below_leak_pos hq).2.2⟩⟩
  simpa using (theorem_below_leak_pos hq).1.mono (theorem_below_leak_pos hq).2.1

/-! ### Theorem 3: Error Positions and Values Below Threshold (`th-below-leak-value-and-pos`) -/

/-- Active attack recovering `x : Fin n → Fin q` (`1 ≤ q`) from `belowPosValOracle x ε`
(`main.tex:327-335`). -/
def belowPosValAttack (n q ε : ℕ) (hq : 1 ≤ q) :
    OracleComp (constSpec n q (Option (Fin n → ℤ))) (Fin n → Fin q) := do
  match ← searchList Option.isSome (prefixCandidates n q ε (by omega)) with
  | some (y, some d) => pure (reconstructFromDiff (by omega) y d)
  | _ => pure (fun _ ↦ ⟨0, by omega⟩)

/-- **Theorem 3 (`th-below-leak-value-and-pos`, `main.tex:327-329`) — exact query complexity &
recovery**: `belowPosValAttack n q ε hq` recovers every `x : Fin n → Fin q` (`1 ≤ q`) from
`belowPosValOracle x ε` in at most `q ^ (n - ε)` queries. -/
theorem theorem_below_leak_value_and_pos {n q ε : ℕ} (hq : 1 ≤ q) :
    OracleComp.IsQueryBounded (belowPosValAttack n q ε hq) (q ^ (n - ε)) ∧
    ∀ x : Fin n → Fin q,
      runOracle (belowPosValOracle x ε) (belowPosValAttack n q ε hq) = x := by
  refine ⟨?_, ?_⟩
  · have h1 := isQueryBounded_searchList (n := n) (q := q)
      (R := Option (Fin n → ℤ)) Option.isSome (prefixCandidates n q ε (by omega))
    rw [length_prefixCandidates] at h1
    have hcont : ∀ res : Option ((Fin n → Fin q) × Option (Fin n → ℤ)),
        OracleComp.IsQueryBounded (spec := constSpec n q (Option (Fin n → ℤ)))
          (match res with
            | some (y, some d) => pure (reconstructFromDiff (by omega) y d)
            | _ => pure (fun _ ↦ ⟨0, by omega⟩)) 0 := by
      intro res
      rcases res with _ | ⟨y, _ | d⟩
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
      · exact OracleComp.IsCostBounded.pure _ _
    unfold belowPosValAttack
    exact (h1.bind hcont).mono (by omega)
  · intro x
    simp only [belowPosValAttack, runOracle_bind]
    obtain ⟨y₀, hy₀, hdist₀⟩ := exists_mem_prefixCandidates_hammingDist_le (by omega) x (ε := ε)
    have hex : ∃ y ∈ prefixCandidates n q ε (by omega),
        Option.isSome (belowPosValOracle x ε y) = true := by
      refine ⟨y₀, hy₀, ?_⟩
      rw [belowPosValOracle_eq_some_iff.mpr ⟨hdist₀, rfl⟩]
      rfl
    obtain ⟨y, r, hres, -, hor, hr⟩ := runOracle_searchList_of_exists hex
    rw [hres]
    cases r with
    | none => simp at hr
    | some d =>
      obtain ⟨-, hdeq⟩ := belowPosValOracle_eq_some_iff.mp hor
      simp only [runOracle_pure, ← hdeq, reconstructFromDiff_errorDiff]

/-- Big-$\mathcal{O}$ form of Theorem 3 (`th-below-leak-value-and-pos`): for all `q ≥ 1` and
`n, ε : ℕ`, `belowPosValAttack` recovers every `x : Fin n → Fin q` in at most `q ^ (n - ε)`
queries. -/
theorem theorem_below_leak_value_and_pos_bigO :
    ∃ C : ℕ, ∀ (n q ε : ℕ), 1 ≤ q →
      ∃ prog : OracleComp (constSpec n q (Option (Fin n → ℤ))) (Fin n → Fin q),
        OracleComp.IsQueryBounded prog (C * q ^ (n - ε)) ∧
        ∀ x : Fin n → Fin q, runOracle (belowPosValOracle x ε) prog = x := by
  refine ⟨1, fun n q ε hq ↦ ⟨belowPosValAttack n q ε hq, ?_,
    (theorem_below_leak_value_and_pos hq).2⟩⟩
  simpa using (theorem_below_leak_value_and_pos hq).1

end Papers.arxiv_2307_13717
