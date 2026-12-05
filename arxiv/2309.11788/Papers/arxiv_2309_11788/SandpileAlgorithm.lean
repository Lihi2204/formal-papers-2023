module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import Papers.arxiv_2309_11788.Sandpile

/-!
# Minimal Recurrent Reduction Algorithm and the MVP Outcome Map

This module formalizes the reduction algorithm taking any recurrent Abelian sandpile configuration
on the complete graph to a minimal recurrent configuration, proves its termination, invariance of
the MVP parking outcome along each iteration, and establishes that the MVP outcome of the
Cori–Rossin parking function `coriRossinPF` equals the canonical toppling permutation `canonTopp`
of the reduced minimal recurrent configuration, together with the classical parking variant.
All proofs rely solely on standard Lean axioms.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`),
  Section 5.2: Algorithm 5.4,
  Remark 5.5, Example 5.6,
  Proposition 5.7,
  Theorem 5.8,
  Lemma 5.9,
  Lemma 5.10, and
  Remark 5.11.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Stability, recurrence, and `coriRossinPF` update helpers -/

/-- Every recurrent configuration is stable. -/
theorem isStableConfig_of_isRecurrentConfig {n : ℕ} {hn : 1 ≤ n} {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : IsStableConfig c :=
  ((isRecurrentConfig_iff_forall_add hn).mp hc).1

/-- Every minimal recurrent configuration is recurrent. -/
theorem isRecurrentConfig_of_isMinRecurrentConfig {n : ℕ} {hn : 1 ≤ n} {c : SandpileConfig n}
    (hc : IsMinRecurrentConfig hn c) : IsRecurrentConfig hn c :=
  ((isMinRecurrentConfig_iff_def hn).mp hc).1

/-- Every minimal recurrent configuration is stable. -/
theorem isStableConfig_of_isMinRecurrentConfig {n : ℕ} {hn : 1 ≤ n} {c : SandpileConfig n}
    (hc : IsMinRecurrentConfig hn c) : IsStableConfig c :=
  isStableConfig_of_isRecurrentConfig (isRecurrentConfig_of_isMinRecurrentConfig hc)

private lemma coriRossinPF_congr {n : ℕ} {c₁ c₂ : SandpileConfig n} (h : c₁ = c₂)
    (hc₁ : IsStableConfig c₁) (hc₂ : IsStableConfig c₂) :
    coriRossinPF c₁ hc₁ = coriRossinPF c₂ hc₂ := by subst h; rfl

private lemma sub_singleGrain_eq_update {n : ℕ} (c : SandpileConfig n) (i : Fin n) :
    c - singleGrain i = Function.update c i (c i - 1) := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-- Updating a stable configuration at vertex `i` updates its Cori–Rossin parking function at `i`
to `n - 1 - v`. -/
theorem coriRossinPF_update {n : ℕ} {c : SandpileConfig n} (hc : IsStableConfig c) (i : Fin n)
    {v : ℕ} (hv : v < n) (hc' : IsStableConfig (Function.update c i v)) :
    coriRossinPF (Function.update c i v) hc' =
      Function.update (coriRossinPF c hc) i ⟨n - 1 - v, by omega⟩ := by
  ext k; by_cases hk : k = i <;> simp [hk]

/-! ### First duplicate finder -/

private def findDupLt {n : ℕ} (c : SandpileConfig n) (j : Fin n) :
    (k : ℕ) → k ≤ j.1 → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
    match findDupLt c j k (Nat.le_of_succ_le hk) with
    | some i => some i
    | none =>
      let i : Fin n := ⟨k, lt_trans (Nat.lt_of_succ_le hk) j.isLt⟩
      if c i = c j then some i else none

private lemma findDupLt_eq_none_iff {n : ℕ} (c : SandpileConfig n) (j : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ j.1),
      findDupLt c j k hk = none ↔ ∀ i : Fin n, i.1 < k → c i ≠ c j
  | 0, _ => by simp [findDupLt]
  | k + 1, hk => by
    rw [findDupLt]
    rcases hprev : findDupLt c j k (Nat.le_of_succ_le hk) with _ | i₀
    · have ih := (findDupLt_eq_none_iff c j k (Nat.le_of_succ_le hk)).mp hprev
      dsimp only; split_ifs with heq
      · simp only [false_iff, not_forall, not_not]
        exact ⟨⟨k, lt_trans (Nat.lt_of_succ_le hk) j.isLt⟩, Nat.lt_succ_self k, heq⟩
      · simp only [true_iff]
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heqk
        · exact ih i hlt
        · exact (Fin.ext heqk : i = ⟨k, lt_trans (Nat.lt_of_succ_le hk) j.isLt⟩) ▸ heq
    · have hnot := (findDupLt_eq_none_iff c j k (Nat.le_of_succ_le hk)).not.mp (by simp [hprev])
      dsimp only; simp only [reduceCtorEq, false_iff]
      exact fun hall ↦ hnot fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)

private lemma findDupLt_eq_some_iff {n : ℕ} (c : SandpileConfig n) (j : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ j.1) (i : Fin n),
      findDupLt c j k hk = some i ↔
        i.1 < k ∧ c i = c j ∧ ∀ a : Fin n, a < i → c a ≠ c j
  | 0, _, _ => by simp [findDupLt]
  | k + 1, hk, i => by
    rw [findDupLt]
    rcases hprev : findDupLt c j k (Nat.le_of_succ_le hk) with _ | i₀
    · have hnone := (findDupLt_eq_none_iff c j k (Nat.le_of_succ_le hk)).mp hprev
      dsimp only; split_ifs with heq
      · simp only [Option.some.injEq]
        refine ⟨by rintro rfl; exact ⟨Nat.lt_succ_self k, heq, fun a ha ↦ hnone a ha⟩,
          fun ⟨hi_lt, hci, _⟩ ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | heqk
        · exact absurd hci (hnone i hlt)
        · exact Fin.ext heqk.symm
      · simp only [false_iff, not_and]; intro hi_lt hci _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | heqk
        · exact absurd hci (hnone i hlt)
        · exact heq ((Fin.ext heqk.symm :
            (⟨k, lt_trans (Nat.lt_of_succ_le hk) j.isLt⟩ : Fin n) = i) ▸ hci)
    · have ih := (findDupLt_eq_some_iff c j k (Nat.le_of_succ_le hk) i₀).mp hprev
      dsimp only; simp only [Option.some.injEq]
      refine ⟨by rintro rfl; exact ⟨Nat.lt_succ_of_lt ih.1, ih.2.1, ih.2.2⟩,
        fun ⟨hi_lt, hci, hmin⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | heqk
      · exact Option.some.inj (hprev.symm.trans
          ((findDupLt_eq_some_iff c j k (Nat.le_of_succ_le hk) i).mpr ⟨hlt, hci, hmin⟩))
      · exact absurd ih.2.1 (hmin i₀ (Fin.lt_def.mpr (heqk ▸ ih.1)))

private def firstDupUpTo {n : ℕ} (c : SandpileConfig n) :
    (m : ℕ) → m ≤ n → Option (Fin n × Fin n)
  | 0, _ => none
  | m + 1, hm =>
    match firstDupUpTo c m (Nat.le_of_succ_le hm) with
    | some p => some p
    | none => let j : Fin n := ⟨m, hm⟩; (findDupLt c j m le_rfl).map (·, j)

private lemma firstDupUpTo_eq_none_iff {n : ℕ} (c : SandpileConfig n) :
    ∀ (m : ℕ) (hm : m ≤ n),
      firstDupUpTo c m hm = none ↔ ∀ a b : Fin n, a < b → b.1 < m → c a ≠ c b
  | 0, _ => by simp [firstDupUpTo]
  | m + 1, hm => by
    rw [firstDupUpTo]
    rcases hprev : firstDupUpTo c m (Nat.le_of_succ_le hm) with _ | p
    · have ih := (firstDupUpTo_eq_none_iff c m (Nat.le_of_succ_le hm)).mp hprev
      dsimp only; rw [Option.map_eq_none_iff, findDupLt_eq_none_iff]
      refine ⟨fun h a b hab hbm ↦ ?_, fun h a ham ↦
        h a ⟨m, hm⟩ (Fin.lt_def.mpr ham) (Nat.lt_succ_self m)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hbm with hlt | heqm
      · exact ih a b hab hlt
      · exact (Fin.ext heqm : b = ⟨m, hm⟩) ▸ h a (heqm ▸ hab)
    · have hnot := (firstDupUpTo_eq_none_iff c m (Nat.le_of_succ_le hm)).not.mp (by simp [hprev])
      dsimp only; simp only [reduceCtorEq, false_iff]
      exact fun hall ↦ hnot fun a b hab hbm ↦ hall a b hab (Nat.lt_succ_of_lt hbm)

private lemma firstDupUpTo_eq_some_iff {n : ℕ} (c : SandpileConfig n) :
    ∀ (m : ℕ) (hm : m ≤ n) (i j : Fin n),
      firstDupUpTo c m hm = some (i, j) ↔
        j.1 < m ∧ i < j ∧ c i = c j ∧ ∀ a b : Fin n, a < b → b < j → c a ≠ c b
  | 0, _, _, _ => by simp [firstDupUpTo]
  | m + 1, hm, i, j => by
    rw [firstDupUpTo]
    rcases hprev : firstDupUpTo c m (Nat.le_of_succ_le hm) with _ | ⟨i₀, j₀⟩
    · have hnone := (firstDupUpTo_eq_none_iff c m (Nat.le_of_succ_le hm)).mp hprev
      dsimp only; rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨i', hi', heq⟩; cases heq
        have hi := (findDupLt_eq_some_iff c ⟨m, hm⟩ m le_rfl i).mp hi'
        exact ⟨Nat.lt_succ_self m, hi.1, hi.2.1, fun a b hab hbj ↦ hnone a b hab hbj⟩
      · rintro ⟨hjm, hij, hcij, hfirst⟩
        have hjm_eq : j.1 = m := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heqm
          · exact absurd hcij (hnone i j hij hlt)
          · exact heqm
        have hj_eq : j = ⟨m, hm⟩ := Fin.ext hjm_eq
        refine ⟨i, (findDupLt_eq_some_iff c ⟨m, hm⟩ m le_rfl i).mpr
          ⟨hjm_eq ▸ hij, hj_eq ▸ hcij, fun a ha hca' ↦
            hfirst a i ha hij (hca'.trans (hj_eq ▸ hcij).symm)⟩, by rw [hj_eq]⟩
    · have ih := (firstDupUpTo_eq_some_iff c m (Nat.le_of_succ_le hm) i₀ j₀).mp hprev
      dsimp only; simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨by rintro ⟨rfl, rfl⟩; exact ⟨Nat.lt_succ_of_lt ih.1, ih.2.1, ih.2.2.1, ih.2.2.2⟩,
        fun ⟨hjm, hij, hcij, hfirst⟩ ↦ ?_⟩
      have hlt_m : j.1 < m := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heqm
        · exact hlt
        · exact absurd ih.2.2.1 (hfirst i₀ j₀ ih.2.1 (Fin.lt_def.mpr (heqm ▸ ih.1)))
      exact Prod.mk.inj (Option.some.inj (hprev.symm.trans
        ((firstDupUpTo_eq_some_iff c m (Nat.le_of_succ_le hm) i j).mpr
          ⟨hlt_m, hij, hcij, hfirst⟩)))

/-- Returns `some (i, j)` for the lexicographically first duplicate pair (`i < j`, `c i = c j`,
minimizing `j` first), or `none` when `c` is injective. -/
def firstDup? {n : ℕ} (c : SandpileConfig n) : Option (Fin n × Fin n) :=
  firstDupUpTo c n le_rfl

/-- Characterization of `firstDup? c = none`: `c` is injective. -/
theorem firstDup?_eq_none_iff {n : ℕ} {c : SandpileConfig n} :
    firstDup? c = none ↔ Function.Injective c := by
  rw [firstDup?, firstDupUpTo_eq_none_iff]
  refine ⟨fun h a b hab ↦ ?_, fun hinj a b hab _ heq ↦ ne_of_lt hab (hinj heq)⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd hab (h a b hlt b.isLt)
  · rfl
  · exact absurd hab.symm (h b a hgt a.isLt)

/-- Characterization of `firstDup? c = some (i, j)`: `i < j`, `c i = c j`, and no duplicates
occur strictly before index `j`. -/
theorem firstDup?_eq_some_iff {n : ℕ} {c : SandpileConfig n} {i j : Fin n} :
    firstDup? c = some (i, j) ↔
      i < j ∧ c i = c j ∧ ∀ a b : Fin n, a < b → b < j → c a ≠ c b := by
  rw [firstDup?, firstDupUpTo_eq_some_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨j.isLt, h⟩⟩

/-! ### Inner decrement loop `minrecStepAux` -/

private def minrecStepLoop {n : ℕ} (i j : Fin n) : ℕ → SandpileConfig n → SandpileConfig n
  | 0, c => c
  | k + 1, c =>
    if 0 < c i ∧ ∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ c j' = c i then
      minrecStepLoop i j k (Function.update c i (c i - 1))
    else c

private lemma minrecStepLoop_eq_of_le {n : ℕ} (i j : Fin n) :
    ∀ (m : ℕ) {c : SandpileConfig n}, c i ≤ m →
      minrecStepLoop i j m c = minrecStepLoop i j (c i) c
  | 0, c, h => by rw [Nat.le_zero.mp h]
  | m + 1, c, _ => by
    by_cases hcond : 0 < c i ∧ ∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ c j' = c i
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hcond.1.ne'
      have h1 : minrecStepLoop i j (m + 1) c =
          minrecStepLoop i j m (Function.update c i (c i - 1)) := by
        rw [minrecStepLoop, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot]
      have h2 : minrecStepLoop i j (c i) c =
          minrecStepLoop i j t (Function.update c i (c i - 1)) := by
        rw [congrArg (fun k ↦ minrecStepLoop i j k c) ht, minrecStepLoop,
          ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot]
      rw [h1, h2]
      exact (minrecStepLoop_eq_of_le i j m (by simp; omega)).trans
        (minrecStepLoop_eq_of_le i j t (by simp; omega)).symm
    · rw [minrecStepLoop, ite_eq_right_iff.mpr fun h' ↦ absurd h' hcond]
      rcases Nat.eq_zero_or_pos (c i) with h0 | hpos
      · rw [h0, minrecStepLoop]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [congrArg (fun k ↦ minrecStepLoop i j k c) ht, minrecStepLoop,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hcond]

/-- Inner decrement loop: decreases `c i` by `1` while `0 < c i` and `c i` duplicates some
earlier-or-equal index `j' ≤ j` (`j' ≠ i`). -/
def minrecStepAux {n : ℕ} (c : SandpileConfig n) (i j : Fin n) : SandpileConfig n :=
  minrecStepLoop i j (c i) c

/-- Recurrence equation for `minrecStepAux`. -/
theorem minrecStepAux_eq {n : ℕ} (c : SandpileConfig n) (i j : Fin n) :
    minrecStepAux c i j =
      if 0 < c i ∧ ∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ c j' = c i then
        minrecStepAux (c - singleGrain i) i j
      else c := by
  rw [minrecStepAux]
  rcases Nat.eq_zero_or_pos (c i) with h0 | hpos
  · rw [h0, minrecStepLoop, ite_eq_right_iff.mpr fun h ↦ by omega]
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hloop := minrecStepLoop_eq_of_le i j t (c := Function.update c i (c i - 1))
      (by simp only [Function.update_self]; omega)
    rw [congrArg (fun k ↦ minrecStepLoop i j k c) ht, minrecStepLoop]
    split_ifs with hcond
    · rw [hloop, ← sub_singleGrain_eq_update, minrecStepAux]
    · rfl

private lemma minrecStepAux_rec {n : ℕ} (i j : Fin n)
    (P : SandpileConfig n → SandpileConfig n → Prop)
    (hbase : ∀ c : SandpileConfig n,
      ¬ (0 < c i ∧ ∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ c j' = c i) → P c c)
    (hstep : ∀ c : SandpileConfig n, 0 < c i →
      (∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ c j' = c i) →
      P (c - singleGrain i) (minrecStepAux (c - singleGrain i) i j) →
      P c (minrecStepAux (c - singleGrain i) i j))
    (c : SandpileConfig n) : P c (minrecStepAux c i j) := by
  have hmain : ∀ m : ℕ, ∀ c : SandpileConfig n, c i ≤ m → P c (minrecStepAux c i j) := by
    intro m; induction m with
    | zero =>
      intro c hc; rw [minrecStepAux_eq, ite_eq_right_iff.mpr fun h ↦ by omega]
      exact hbase c fun h ↦ by omega
    | succ m ih =>
      intro c hc; rw [minrecStepAux_eq]; split_ifs with hcond
      · exact hstep c hcond.1 hcond.2
          (ih _ (by simp only [Pi.sub_apply, singleGrain_apply, ↓reduceIte]; omega))
      · exact hbase c hcond
  exact hmain (c i) c le_rfl

/-- Pointwise monotonicity of `minrecStepAux`. -/
theorem minrecStepAux_le {n : ℕ} (c : SandpileConfig n) (i j : Fin n) :
    minrecStepAux c i j ≤ c :=
  minrecStepAux_rec i j (fun d r ↦ r ≤ d) (fun _ _ ↦ le_rfl)
    (fun _ _ _ ih ↦ ih.trans fun _ ↦ Nat.sub_le _ _) c

/-- `minrecStepAux c i j` leaves every vertex `k ≠ i` unchanged. -/
theorem minrecStepAux_apply_ne {n : ℕ} (c : SandpileConfig n) {i j k : Fin n} (hki : k ≠ i) :
    minrecStepAux c i j k = c k :=
  minrecStepAux_rec i j (fun d r ↦ r k = d k) (fun _ _ ↦ rfl)
    (fun _ _ _ ih ↦ ih.trans (by simp [hki])) c

/-- Expressing `minrecStepAux c i j` as a single-coordinate `Function.update`. -/
theorem minrecStepAux_eq_update {n : ℕ} (c : SandpileConfig n) (i j : Fin n) :
    minrecStepAux c i j = Function.update c i (minrecStepAux c i j i) := by
  ext k; by_cases hk : k = i <;> simp [hk, minrecStepAux_apply_ne c]

/-- When `0 < c i` and `i` collides with some `j' ≤ j` (`j' ≠ i`), `minrecStepAux` strictly
decreases vertex `i`. -/
theorem minrecStepAux_lt_of_dup {n : ℕ} {c : SandpileConfig n} {i j : Fin n}
    (hpos : 0 < c i) (hdup : ∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ c j' = c i) :
    minrecStepAux c i j i < c i := by
  rw [minrecStepAux_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hpos, hdup⟩ h]
  have hle := minrecStepAux_le (c - singleGrain i) i j i
  simp only [Pi.sub_apply, singleGrain_apply, ↓reduceIte] at hle; omega

/-- `minrecStepAux` preserves recurrence. -/
theorem isRecurrentConfig_minrecStepAux {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) (i j : Fin n) :
    IsRecurrentConfig hn (minrecStepAux c i j) :=
  minrecStepAux_rec i j (fun d r ↦ IsRecurrentConfig hn d → IsRecurrentConfig hn r)
    (fun _ _ hd ↦ hd)
    (fun _ _ ⟨_, _, hj'ne, heq⟩ ih hd ↦
      ih (isRecurrentConfig_sub_singleGrain_of_eq hn hd hj'ne.symm heq.symm)) c hc

/-- For a recurrent configuration `c`, the output value `minrecStepAux c i j i` avoids all values
`c j'` with `j' ≤ j` and `j' ≠ i`. -/
theorem minrecStepAux_ne_of_isRecurrentConfig {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) (i j : Fin n) :
    ∀ j' : Fin n, j' ≤ j → j' ≠ i → c j' ≠ minrecStepAux c i j i := by
  refine minrecStepAux_rec i j
    (fun d r ↦ IsRecurrentConfig hn d → ∀ j' : Fin n, j' ≤ j → j' ≠ i → d j' ≠ r i)
    (fun d hnot hd j' hj' hj'ne heq ↦
      hnot ⟨one_le_of_isRecurrentConfig_of_eq hn hd hj'ne.symm heq.symm, j', hj', hj'ne, heq⟩)
    (fun d _ ⟨w, _, hwne, hweq⟩ ih hd j' hj' hj'ne heq ↦ ?_) c hc
  exact ih (isRecurrentConfig_sub_singleGrain_of_eq hn hd hwne.symm hweq.symm)
    j' hj' hj'ne (by simp [hj'ne, heq])

/-- Every intermediate value strictly above `minrecStepAux c i j i` and at most `c i` occurs at
some index `j' ≤ j` with `j' ≠ i`. -/
theorem exists_eq_of_lt_of_le_minrecStepAux {n : ℕ} {c : SandpileConfig n} {i j : Fin n}
    {t : ℕ} (hlt : minrecStepAux c i j i < t) (hle : t ≤ c i) :
    ∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ c j' = t := by
  refine minrecStepAux_rec i j
    (fun d r ↦ r i < t → t ≤ d i → ∃ j' : Fin n, j' ≤ j ∧ j' ≠ i ∧ d j' = t)
    (fun _ _ hlt' hle' ↦ by omega) (fun d _ hdup ih hlt' hle' ↦ ?_) c hlt hle
  rcases eq_or_lt_of_le hle' with rfl | ht_lt
  · exact hdup
  · obtain ⟨j', hj', hj'ne, heq⟩ := ih hlt'
      (by simp only [Pi.sub_apply, singleGrain_apply, ↓reduceIte]; omega)
    exact ⟨j', hj', hj'ne, by simpa [hj'ne] using heq⟩

private lemma sum_minrecStepAux_lt {n : ℕ} {c : SandpileConfig n} {x j : Fin n}
    (hpos : 0 < c x) (hdup : ∃ y : Fin n, y ≤ j ∧ y ≠ x ∧ c y = c x) :
    ∑ k : Fin n, minrecStepAux c x j k < ∑ k : Fin n, c k :=
  Finset.sum_lt_sum (fun k _ ↦ minrecStepAux_le c x j k)
    ⟨x, Finset.mem_univ x, minrecStepAux_lt_of_dup hpos hdup⟩

/-! ### Iteration engine, `minrecStep`, and `minrec` -/

private def minrecIter {n : ℕ} (pick : Fin n × Fin n → Fin n) :
    ℕ → SandpileConfig n → SandpileConfig n
  | 0, c => c
  | m + 1, c =>
    match firstDup? c with
    | none => c
    | some p =>
      let x := pick p
      if 0 < c x then minrecIter pick m (minrecStepAux c x p.2) else c

private lemma minrecIter_step_lt {n : ℕ} (pick : Fin n × Fin n → Fin n)
    (hpick : ∀ p : Fin n × Fin n, p.1 < p.2 → pick p = p.1 ∨ pick p = p.2)
    {c : SandpileConfig n} {p : Fin n × Fin n} (hdup : firstDup? c = some p)
    (hpos : 0 < c (pick p)) :
    ∑ k : Fin n, minrecStepAux c (pick p) p.2 k < ∑ k : Fin n, c k := by
  obtain ⟨hij, hcij, _⟩ := firstDup?_eq_some_iff.mp hdup
  rcases hpick p hij with hx | hx <;> rw [hx] at hpos ⊢
  · exact sum_minrecStepAux_lt hpos ⟨p.2, le_rfl, ne_of_gt hij, hcij.symm⟩
  · exact sum_minrecStepAux_lt hpos ⟨p.1, le_of_lt hij, ne_of_lt hij, hcij⟩

private lemma minrecIter_eq_of_le {n : ℕ} (pick : Fin n × Fin n → Fin n)
    (hpick : ∀ p : Fin n × Fin n, p.1 < p.2 → pick p = p.1 ∨ pick p = p.2) :
    ∀ (m : ℕ) {c : SandpileConfig n}, (∑ k : Fin n, c k) ≤ m →
      minrecIter pick m c = minrecIter pick (∑ k : Fin n, c k) c
  | 0, c, h => by rw [Nat.le_zero.mp h]
  | m + 1, c, _ => by
    rcases Nat.eq_zero_or_pos (∑ k : Fin n, c k) with h0 | hsum_pos
    · have hc0 : ∀ k : Fin n, c k = 0 := fun k ↦
        Nat.le_zero.mp (h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
      rw [h0, minrecIter, minrecIter]
      rcases firstDup? c with _ | p
      · rfl
      · dsimp only; rw [ite_eq_right_iff.mpr fun h' ↦ by simp [hc0] at h']
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hsum_pos.ne'
      rw [congrArg (fun k ↦ minrecIter pick k c) ht, minrecIter, minrecIter]
      rcases hdup : firstDup? c with _ | p
      · rfl
      · dsimp only; by_cases hcx : 0 < c (pick p)
        · have hlt := minrecIter_step_lt pick hpick hdup hcx
          simp only [ite_eq_left_iff.mpr fun h' ↦ absurd hcx h']
          exact (minrecIter_eq_of_le pick hpick m (by omega)).trans
            (minrecIter_eq_of_le pick hpick t (by omega)).symm
        · simp only [ite_eq_right_iff.mpr fun h' ↦ absurd h' hcx]

private lemma minrecIter_eq {n : ℕ} (pick : Fin n × Fin n → Fin n)
    (hpick : ∀ p : Fin n × Fin n, p.1 < p.2 → pick p = p.1 ∨ pick p = p.2)
    (c : SandpileConfig n) :
    minrecIter pick (∑ k : Fin n, c k) c =
      match firstDup? c with
      | none => c
      | some p =>
        if 0 < c (pick p) then
          minrecIter pick (∑ k : Fin n, minrecStepAux c (pick p) p.2 k)
            (minrecStepAux c (pick p) p.2)
        else c := by
  rcases Nat.eq_zero_or_pos (∑ k : Fin n, c k) with h0 | hsum_pos
  · have hc0 : ∀ k : Fin n, c k = 0 := fun k ↦
      Nat.le_zero.mp (h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    rw [h0, minrecIter]
    rcases firstDup? c with _ | p
    · rfl
    · dsimp only; rw [ite_eq_right_iff.mpr fun h' ↦ by simp [hc0] at h']
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hsum_pos.ne'
    rw [congrArg (fun k ↦ minrecIter pick k c) ht, minrecIter]
    rcases hdup : firstDup? c with _ | p
    · rfl
    · dsimp only; by_cases hcx : 0 < c (pick p)
      · have hlt := minrecIter_step_lt pick hpick hdup hcx
        simp only [ite_eq_left_iff.mpr fun h' ↦ absurd hcx h']
        exact minrecIter_eq_of_le pick hpick t (by omega)
      · simp only [ite_eq_right_iff.mpr fun h' ↦ absurd h' hcx]

private lemma minrecBy_ind {n : ℕ} (hn : 1 ≤ n) (pick : Fin n × Fin n → Fin n)
    (hpick : ∀ p : Fin n × Fin n, p.1 < p.2 → pick p = p.1 ∨ pick p = p.2)
    (P : ∀ c : SandpileConfig n, IsRecurrentConfig hn c → Prop)
    (hbase : ∀ c (hc : IsRecurrentConfig hn c), firstDup? c = none → P c hc)
    (hstep : ∀ c (hc : IsRecurrentConfig hn c) {i j : Fin n}, firstDup? c = some (i, j) →
      let c' := minrecStepAux c (pick (i, j)) j
      ∀ (hc' : IsRecurrentConfig hn c'), P c' hc' → P c hc)
    {c : SandpileConfig n} (hc : IsRecurrentConfig hn c) : P c hc := by
  have hmain : ∀ m : ℕ, ∀ c : SandpileConfig n, ∀ hc : IsRecurrentConfig hn c,
      ∑ k : Fin n, c k = m → P c hc := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro c hc hsum; rcases hdup : firstDup? c with _ | ⟨i, j⟩
      · exact hbase c hc hdup
      · obtain ⟨hij, hcij, _⟩ := firstDup?_eq_some_iff.mp hdup
        have hpos : 0 < c (pick (i, j)) := by
          rcases hpick (i, j) hij with hx | hx <;> rw [hx]
          · exact one_le_of_isRecurrentConfig_of_eq hn hc (ne_of_lt hij) hcij
          · exact one_le_of_isRecurrentConfig_of_eq hn hc (ne_of_gt hij) hcij.symm
        have hc' := isRecurrentConfig_minrecStepAux hn hc (pick (i, j)) j
        exact hstep c hc hdup hc'
          (ih _ (hsum ▸ minrecIter_step_lt pick hpick hdup hpos) _ hc' rfl)
  exact hmain (∑ k : Fin n, c k) c hc rfl

/-- Single iteration of the reduction algorithm: finds the first duplicate pair `(i, j)` and
decrements `c i` via `minrecStepAux`. -/
def minrecStep {n : ℕ} (c : SandpileConfig n) : SandpileConfig n :=
  match firstDup? c with | none => c | some (i, j) => minrecStepAux c i j

/-- Definitional unfolding of `minrecStep`. -/
theorem minrecStep_def {n : ℕ} (c : SandpileConfig n) :
    minrecStep c = match firstDup? c with | none => c | some (i, j) => minrecStepAux c i j := by
  rfl

/-- `minrecStep` fixes configurations with no duplicates. -/
theorem minrecStep_of_firstDup?_eq_none {n : ℕ} {c : SandpileConfig n}
    (hdup : firstDup? c = none) : minrecStep c = c := by simp [minrecStep, hdup]

/-- Unfolding `minrecStep` at a first duplicate pair `(i, j)`. -/
theorem minrecStep_of_firstDup?_eq_some {n : ℕ} {c : SandpileConfig n} {i j : Fin n}
    (hdup : firstDup? c = some (i, j)) : minrecStep c = minrecStepAux c i j := by
  simp [minrecStep, hdup]

/-- `minrecStep` preserves recurrence. -/
theorem isRecurrentConfig_minrecStep {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : IsRecurrentConfig hn (minrecStep c) := by
  rw [minrecStep_def]; rcases firstDup? c with _ | ⟨i, j⟩
  · exact hc
  · exact isRecurrentConfig_minrecStepAux hn hc i j

/-- `minrecStep` is pointwise nonincreasing. -/
theorem minrecStep_le {n : ℕ} (c : SandpileConfig n) : minrecStep c ≤ c := by
  rw [minrecStep_def]; rcases firstDup? c with _ | ⟨i, j⟩
  · exact le_rfl
  · exact minrecStepAux_le c i j

/-- Full reduction algorithm iterating `minrecStep` until no duplicates remain (terminating via
total grain weight whenever `0 < c i`). -/
def minrec {n : ℕ} (c : SandpileConfig n) : SandpileConfig n :=
  minrecIter Prod.fst (∑ k : Fin n, c k) c

/-- Recurrence equation for `minrec`. -/
theorem minrec_eq {n : ℕ} (c : SandpileConfig n) :
    minrec c =
      match firstDup? c with
      | none => c
      | some (i, j) => if 0 < c i then minrec (minrecStepAux c i j) else c := by
  have h := minrecIter_eq Prod.fst (fun _ _ ↦ Or.inl rfl) c
  rcases hdup : firstDup? c with _ | ⟨i, j⟩ <;> simpa [minrec, hdup] using h

/-- `minrec` fixes configurations with no duplicate values. -/
theorem minrec_of_firstDup?_eq_none {n : ℕ} {c : SandpileConfig n}
    (hdup : firstDup? c = none) : minrec c = c := by rw [minrec_eq, hdup]

/-- `minrec` fixes injective configurations. -/
theorem minrec_of_injective {n : ℕ} {c : SandpileConfig n} (hinj : Function.Injective c) :
    minrec c = c := minrec_of_firstDup?_eq_none (firstDup?_eq_none_iff.mpr hinj)

/-- One-step unfolding of `minrec` when `firstDup? c = some (i, j)` and `0 < c i`. -/
theorem minrec_of_firstDup?_eq_some_of_pos {n : ℕ} {c : SandpileConfig n} {i j : Fin n}
    (hdup : firstDup? c = some (i, j)) (hpos : 0 < c i) :
    minrec c = minrec (minrecStep c) := by
  rw [minrec_eq, hdup]; dsimp only
  rw [ite_eq_left_iff.mpr fun h' ↦ absurd hpos h', minrecStep_of_firstDup?_eq_some hdup]

/-- One-step unfolding of `minrec` on a recurrent configuration at `firstDup? c = some (i, j)`. -/
theorem minrec_of_firstDup?_eq_some {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j : Fin n} (hdup : firstDup? c = some (i, j)) :
    minrec c = minrec (minrecStep c) :=
  minrec_of_firstDup?_eq_some_of_pos hdup (one_le_of_isRecurrentConfig_of_eq hn hc
    (ne_of_lt (firstDup?_eq_some_iff.mp hdup).1) (firstDup?_eq_some_iff.mp hdup).2.1)

/-! ### Termination and injectivity -/

private lemma firstDup?_minrecStepAux_lt {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j x : Fin n} (hdup : firstDup? c = some (i, j))
    (hx : x = i ∨ x = j) :
    firstDup? (minrecStepAux c x j) = none ∨
      ∃ i' j' : Fin n, firstDup? (minrecStepAux c x j) = some (i', j') ∧ j < j' := by
  rcases hdup' : firstDup? (minrecStepAux c x j) with _ | ⟨i', j'⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨i', j', rfl, ?_⟩
    obtain ⟨hij, hcij, hfirst⟩ := firstDup?_eq_some_iff.mp hdup
    obtain ⟨hij', hcij', _⟩ := firstDup?_eq_some_iff.mp hdup'
    by_contra hle
    have hj'_le : j' ≤ j := le_of_not_gt hle
    have hi'_le : i' ≤ j := (le_of_lt hij').trans hj'_le
    have hne_x := minrecStepAux_ne_of_isRecurrentConfig hn hc x j
    by_cases hi'x : i' = x
    · subst hi'x
      exact hne_x j' hj'_le (ne_of_gt hij')
        ((minrecStepAux_apply_ne c (ne_of_gt hij')).symm.trans hcij'.symm)
    · by_cases hj'x : j' = x
      · subst hj'x
        exact hne_x i' hi'_le (ne_of_lt hij')
          ((minrecStepAux_apply_ne c (ne_of_lt hij')).symm.trans hcij')
      · have hceq : c i' = c j' := by
          rw [← minrecStepAux_apply_ne c hi'x, ← minrecStepAux_apply_ne c hj'x, hcij']
        rcases lt_or_eq_of_le hj'_le with hj'_lt | rfl
        · exact hfirst i' j' hij' hj'_lt hceq
        · have hi'_eq : i' = i := by
            rcases lt_trichotomy i' i with hlt | rfl | hgt
            · exact absurd (hceq.trans hcij.symm) (hfirst i' i hlt hij)
            · rfl
            · exact absurd (hcij.trans hceq.symm) (hfirst i i' hgt hij')
          rcases hx with rfl | rfl <;> [exact hi'x hi'_eq; exact hj'x rfl]

/-- At each step on a recurrent configuration, either no duplicates remain or the new first
duplicate index strictly increases. -/
theorem firstDup?_minrecStep_lt {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j : Fin n} (hdup : firstDup? c = some (i, j)) :
    firstDup? (minrecStep c) = none ∨
      ∃ i' j' : Fin n, firstDup? (minrecStep c) = some (i', j') ∧ j < j' := by
  rw [minrecStep_of_firstDup?_eq_some hdup]
  exact firstDup?_minrecStepAux_lt hn hc hdup (Or.inl rfl)

/-- For any recurrent configuration `c`, `minrec c` is injective. -/
theorem injective_minrec {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : Function.Injective (minrec c) :=
  minrecBy_ind hn Prod.fst (fun _ _ ↦ Or.inl rfl) (fun d _ ↦ Function.Injective (minrec d))
    (fun d _ hdup ↦ by rw [minrec_of_firstDup?_eq_none hdup]; exact firstDup?_eq_none_iff.mp hdup)
    (fun d hd i j hdup _ ih ↦ by
      rw [minrec_of_firstDup?_eq_some hn hd hdup, minrecStep_of_firstDup?_eq_some hdup]; exact ih)
    hc

/-! ### Example on 12 vertices -/

/-- The recurrent `12`-vertex configuration `(11, 9, 5, 8, 1, 9, 4, 8, 4, 9, 10, 0)`. -/
def algoExample12 : SandpileConfig 12 := ![11, 9, 5, 8, 1, 9, 4, 8, 4, 9, 10, 0]

/-- Definitional unfolding of `algoExample12`. -/
theorem algoExample12_def : algoExample12 = ![11, 9, 5, 8, 1, 9, 4, 8, 4, 9, 10, 0] := by rfl

/-- `algoExample12` is recurrent. -/
theorem isRecurrentConfig_algoExample12 :
    IsRecurrentConfig (by decide : 1 ≤ 12) algoExample12 := by
  have hstab : IsStableConfig algoExample12 := isStableConfig_iff.mpr (by decide)
  refine (isRecurrentConfig_iff_isParkingFunction_of_isStable (by decide) hstab).mpr ?_
  rw [Combinatorics.isParkingFunction_iff]
  have hfilt : ∀ j : Fin 12,
      (Finset.univ.filter fun i : Fin 12 ↦ coriRossinPF algoExample12 hstab i ≤ j) =
        Finset.univ.filter fun i : Fin 12 ↦ 12 - 1 - algoExample12 i ≤ j.1 := fun j ↦ by
    ext i; simp [Fin.le_def]
  simp_rw [hfilt]; decide

/-- First iteration on `algoExample12` (`i = 1, j = 5`, lowering value `9` to `7`). -/
theorem minrecStep_algoExample12_iter1 :
    minrecStep algoExample12 = ![11, 7, 5, 8, 1, 9, 4, 8, 4, 9, 10, 0] := funext (by decide)

/-- Second iteration on `algoExample12` (`i = 3, j = 7`, lowering value `8` to `6`). -/
theorem minrecStep_algoExample12_iter2 :
    minrecStep ![11, 7, 5, 8, 1, 9, 4, 8, 4, 9, 10, 0] =
      ![11, 7, 5, 6, 1, 9, 4, 8, 4, 9, 10, 0] := funext (by decide)

/-- Third iteration on `algoExample12` (`i = 6, j = 8`, lowering value `4` to `3`). -/
theorem minrecStep_algoExample12_iter3 :
    minrecStep ![11, 7, 5, 6, 1, 9, 4, 8, 4, 9, 10, 0] =
      ![11, 7, 5, 6, 1, 9, 3, 8, 4, 9, 10, 0] := funext (by decide)

/-- Fourth iteration on `algoExample12` (`i = 5, j = 9`, lowering value `9` to `2`). -/
theorem minrecStep_algoExample12_iter4 :
    minrecStep ![11, 7, 5, 6, 1, 9, 3, 8, 4, 9, 10, 0] =
      ![11, 7, 5, 6, 1, 2, 3, 8, 4, 9, 10, 0] := funext (by decide)

/-- Final reduced minimal recurrent output on `algoExample12`. -/
theorem minrec_algoExample12 :
    minrec algoExample12 = ![11, 7, 5, 6, 1, 2, 3, 8, 4, 9, 10, 0] := funext (by decide)

/-! ### Minimal recurrence output -/

/-- `minrec` preserves recurrence. -/
theorem isRecurrentConfig_minrec {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : IsRecurrentConfig hn (minrec c) :=
  minrecBy_ind hn Prod.fst (fun _ _ ↦ Or.inl rfl)
    (fun d _ ↦ IsRecurrentConfig hn (minrec d))
    (fun d hd hdup ↦ by rw [minrec_of_firstDup?_eq_none hdup]; exact hd)
    (fun d hd i j hdup _ ih ↦ by
      rw [minrec_of_firstDup?_eq_some hn hd hdup, minrecStep_of_firstDup?_eq_some hdup]; exact ih)
    hc

/-- For any recurrent configuration `c`, `minrec c` is a minimal recurrent configuration. -/
theorem isMinRecurrentConfig_minrec {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : IsMinRecurrentConfig hn (minrec c) :=
  (isMinRecurrentConfig_iff hn).mpr
    ⟨(isStableConfig_iff).mp (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrec hn hc)),
      injective_minrec hn hc⟩

/-- `minrec c` is pointwise bounded above by `c`. -/
theorem minrec_le {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n} (hc : IsRecurrentConfig hn c) :
    minrec c ≤ c :=
  minrecBy_ind hn Prod.fst (fun _ _ ↦ Or.inl rfl) (fun d _ ↦ minrec d ≤ d)
    (fun d _ hdup ↦ by rw [minrec_of_firstDup?_eq_none hdup])
    (fun d hd i j hdup _ ih ↦ by
      rw [minrec_of_firstDup?_eq_some hn hd hdup, minrecStep_of_firstDup?_eq_some hdup]
      exact ih.trans (minrecStepAux_le d i j)) hc

/-- The reduction map `recurrentConfigs hn → minRecurrentConfigs hn`. -/
def minrecConfig {n : ℕ} (hn : 1 ≤ n) (c : recurrentConfigs hn) : minRecurrentConfigs hn :=
  ⟨minrec c.1, (mem_minRecurrentConfigs hn).mpr
    (isMinRecurrentConfig_minrec hn ((mem_recurrentConfigs hn).mp c.2))⟩

/-- Definitional unfolding of `minrecConfig`. -/
theorem minrecConfig_def {n : ℕ} (hn : 1 ≤ n) (c : recurrentConfigs hn) :
    minrecConfig hn c = ⟨minrec c.1, (mem_minRecurrentConfigs hn).mpr
      (isMinRecurrentConfig_minrec hn ((mem_recurrentConfigs hn).mp c.2))⟩ := by
  rfl

/-- Underlying configuration of `minrecConfig hn c`. -/
@[simp]
theorem minrecConfig_coe {n : ℕ} (hn : 1 ≤ n) (c : recurrentConfigs hn) :
    (minrecConfig hn c).1 = minrec c.1 := by
  rfl

/-! ### MVP outcome invariance and canonical toppling theorem -/

private lemma coriRossinPF_outcome_step_aux {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j x : Fin n} (hdup : firstDup? c = some (i, j))
    (hx : x = i ∨ x = j) (hpos : 0 < c x)
    (hdup_x : ∃ y : Fin n, y ≤ j ∧ y ≠ x ∧ c y = c x) :
    let c' := minrecStepAux c x j
    let hc_stab := isStableConfig_of_isRecurrentConfig hc
    let hc'_stab :=
      isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrecStepAux hn hc x j)
    let p := coriRossinPF c hc_stab
    let s' : Fin n := ⟨n - 1 - c' x, by have := (isStableConfig_iff).mp hc'_stab x; omega⟩
    i < j ∧ p i = p j ∧ (∀ a b : Fin n, a < b → b < j → p a ≠ p b) ∧
      p j < s' ∧ (∀ k ≤ j, p k ≠ s') ∧
      (∀ t : Fin n, p j < t → t < s' → ∃ k ≤ j, p k = t) ∧
      coriRossinPF c' hc'_stab = Function.update p x s' := by
  intro c' hc_stab hc'_stab p s'
  obtain ⟨hij, hcij, hfirst⟩ := firstDup?_eq_some_iff.mp hdup
  have hc_lt : ∀ k : Fin n, c k < n := (isStableConfig_iff).mp hc_stab
  have hc'_lt : ∀ k : Fin n, c' k < n := (isStableConfig_iff).mp hc'_stab
  have hc'x_lt : c' x < c x := minrecStepAux_lt_of_dup hpos hdup_x
  have hcx_eq_cj : c x = c j := by rcases hx with rfl | rfl <;> simp [hcij]
  refine ⟨hij, Fin.ext (by simp [p, hcij]), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab hbj hpeq
    have hca := hc_lt a; have hcb := hc_lt b
    have hval := congr_arg Fin.val hpeq; simp only [p, coriRossinPF_val] at hval
    exact hfirst a b hab hbj (by omega)
  · simp only [Fin.lt_def, p, s', coriRossinPF_val]; have hcj := hc_lt j; omega
  · intro k hkj hpk
    have hck := hc_lt k; have hc'x := hc'_lt x
    have hval := congr_arg Fin.val hpk; simp only [p, s', coriRossinPF_val] at hval
    dsimp only [c'] at hval hc'x ⊢; by_cases hkx : k = x
    · subst hkx; dsimp only [c'] at hc'x_lt; omega
    · exact minrecStepAux_ne_of_isRecurrentConfig hn hc x j k hkj hkx (by omega)
  · intro t hjt hts'
    simp only [Fin.lt_def, p, s', coriRossinPF_val] at hjt hts'
    have ht_lt : t.1 < n := t.isLt; have hcj := hc_lt j; dsimp only [c'] at hts'
    obtain ⟨k, hkj, -, hck⟩ := exists_eq_of_lt_of_le_minrecStepAux
      (c := c) (i := x) (j := j) (t := n - 1 - t.1) (by omega) (by omega)
    have hck_lt := hc_lt k
    exact ⟨k, hkj, Fin.ext (by simp only [p, coriRossinPF_val]; omega)⟩
  · dsimp only [c']
    rw [coriRossinPF_congr (minrecStepAux_eq_update c x j) hc'_stab
      (by rw [← minrecStepAux_eq_update c x j]; exact hc'_stab)]
    exact coriRossinPF_update hc_stab x (hc'_lt x) _

/-- A single iteration of the reduction algorithm preserves the MVP parking outcome of the
Cori–Rossin parking function. -/
theorem mvpOutcome?_coriRossinPF_minrecStep {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) :
    Combinatorics.mvpOutcome?
        (coriRossinPF (minrecStep c)
          (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrecStep hn hc))) =
      Combinatorics.mvpOutcome? (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) := by
  rcases hdup : firstDup? c with _ | ⟨i, j⟩
  · rw [coriRossinPF_congr (minrecStep_of_firstDup?_eq_none hdup) _
      (isStableConfig_of_isRecurrentConfig hc)]
  · obtain ⟨hij, hcij, _⟩ := firstDup?_eq_some_iff.mp hdup
    have hpos : 0 < c i := one_le_of_isRecurrentConfig_of_eq hn hc (ne_of_lt hij) hcij
    have hrec' := isRecurrentConfig_minrecStepAux hn hc i j
    have hc'_stab := isStableConfig_of_isRecurrentConfig hrec'
    obtain ⟨_, hpij, hfirst, hs'_gt, hs'_free, hs'_min, hupd⟩ :=
      coriRossinPF_outcome_step_aux hn hc hdup (Or.inl rfl) hpos
        ⟨j, le_rfl, ne_of_gt hij, hcij.symm⟩
    rw [coriRossinPF_congr (minrecStep_of_firstDup?_eq_some hdup) _ hc'_stab, hupd]
    exact Combinatorics.mvpOutcome?_update_firstCollision hij hpij hfirst hs'_gt hs'_free hs'_min

/-- Full reduction preserves the partial MVP parking outcome of `coriRossinPF`. -/
theorem mvpOutcome?_coriRossinPF_minrec {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) :
    Combinatorics.mvpOutcome?
        (coriRossinPF (minrec c)
          (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrec hn hc))) =
      Combinatorics.mvpOutcome? (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) := by
  refine minrecBy_ind hn Prod.fst (fun _ _ ↦ Or.inl rfl)
    (fun d hd ↦ Combinatorics.mvpOutcome?
        (coriRossinPF (minrec d)
          (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrec hn hd))) =
      Combinatorics.mvpOutcome? (coriRossinPF d (isStableConfig_of_isRecurrentConfig hd)))
    (fun d hd hdup ↦ by
      rw [coriRossinPF_congr (minrec_of_firstDup?_eq_none hdup) _
        (isStableConfig_of_isRecurrentConfig hd)])
    (fun d hd i j hdup hc' ih ↦ by
      have hstep := mvpOutcome?_coriRossinPF_minrecStep hn hd
      rw [coriRossinPF_congr (minrecStep_of_firstDup?_eq_some hdup) _
        (isStableConfig_of_isRecurrentConfig hc')] at hstep
      rw [coriRossinPF_congr (by rw [minrec_of_firstDup?_eq_some hn hd hdup,
        minrecStep_of_firstDup?_eq_some hdup] : minrec d = minrec (minrecStepAux d i j)) _
        (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrec hn hc'))]
      exact ih.trans hstep) hc

/-- For a minimal recurrent configuration `c`, the MVP outcome of its Cori–Rossin parking function
coincides with its canonical toppling permutation `canonTopp`. -/
theorem mvpOutcome_coriRossinPF_of_isMinRecurrentConfig {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsMinRecurrentConfig hn c)
    (hpf : Combinatorics.IsParkingFunction
      (coriRossinPF c (isStableConfig_of_isMinRecurrentConfig hc))) :
    Combinatorics.mvpOutcome (coriRossinPF c (isStableConfig_of_isMinRecurrentConfig hc)) hpf =
      canonTopp hn c hc := by
  refine Combinatorics.mvpOutcome_eq_of_forall_apply_eq hpf fun s ↦ Fin.ext ?_
  simp only [coriRossinPF_val, apply_canonTopp]; have := s.isLt; omega

/-- Main theorem: for any recurrent configuration `c`, the MVP outcome of `coriRossinPF c` equals
the canonical toppling permutation `canonTopp` of the minimal recurrent output `minrec c`. -/
theorem mvpOutcome_coriRossinPF_eq_canonTopp_minrec {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsRecurrentConfig hn c)
    (hpf : Combinatorics.IsParkingFunction
      (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc))) :
    Combinatorics.mvpOutcome (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) hpf =
      canonTopp hn (minrec c) (isMinRecurrentConfig_minrec hn hc) := by
  have hmin := isMinRecurrentConfig_minrec hn hc
  have hpf' : Combinatorics.IsParkingFunction
      (coriRossinPF (minrec c) (isStableConfig_of_isMinRecurrentConfig hmin)) :=
    (isRecurrentConfig_iff_isParkingFunction_of_isStable hn _).mp (isRecurrentConfig_minrec hn hc)
  have hopt : Combinatorics.mvpOutcome?
      (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) =
      some (canonTopp hn (minrec c) hmin) := by
    rw [← mvpOutcome?_coriRossinPF_minrec hn hc,
      Combinatorics.mvpOutcome?_of_isParkingFunction hpf',
      mvpOutcome_coriRossinPF_of_isMinRecurrentConfig hn hmin hpf']
  exact Option.some.inj ((Combinatorics.mvpOutcome?_of_isParkingFunction hpf).symm.trans hopt)

/-! ### Classical parking variant -/

/-- Classical parking variant of one reduction step: finds the first duplicate index `j` and
decrements `c j` instead of `c i`. -/
def minrecClassicalStep {n : ℕ} (c : SandpileConfig n) : SandpileConfig n :=
  match firstDup? c with | none => c | some (_, j) => minrecStepAux c j j

/-- Definitional unfolding of `minrecClassicalStep`. -/
theorem minrecClassicalStep_def {n : ℕ} (c : SandpileConfig n) :
    minrecClassicalStep c =
      match firstDup? c with | none => c | some (_, j) => minrecStepAux c j j := by
  rfl

/-- `minrecClassicalStep` fixes configurations with no duplicates. -/
theorem minrecClassicalStep_of_firstDup?_eq_none {n : ℕ} {c : SandpileConfig n}
    (hdup : firstDup? c = none) : minrecClassicalStep c = c := by
  simp [minrecClassicalStep, hdup]

/-- Unfolding `minrecClassicalStep` at a first duplicate pair `(i, j)`. -/
theorem minrecClassicalStep_of_firstDup?_eq_some {n : ℕ} {c : SandpileConfig n} {i j : Fin n}
    (hdup : firstDup? c = some (i, j)) : minrecClassicalStep c = minrecStepAux c j j := by
  simp [minrecClassicalStep, hdup]

/-- `minrecClassicalStep` preserves recurrence. -/
theorem isRecurrentConfig_minrecClassicalStep {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : IsRecurrentConfig hn (minrecClassicalStep c) := by
  rw [minrecClassicalStep_def]; rcases firstDup? c with _ | ⟨_, j⟩
  · exact hc
  · exact isRecurrentConfig_minrecStepAux hn hc j j

/-- `minrecClassicalStep` is pointwise nonincreasing. -/
theorem minrecClassicalStep_le {n : ℕ} (c : SandpileConfig n) : minrecClassicalStep c ≤ c := by
  rw [minrecClassicalStep_def]; rcases firstDup? c with _ | ⟨_, j⟩
  · exact le_rfl
  · exact minrecStepAux_le c j j

/-- In `minrecClassicalStep`, either no duplicates remain or the new first duplicate index
strictly increases. -/
theorem firstDup?_minrecClassicalStep_lt {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j : Fin n} (hdup : firstDup? c = some (i, j)) :
    firstDup? (minrecClassicalStep c) = none ∨
      ∃ i' j' : Fin n, firstDup? (minrecClassicalStep c) = some (i', j') ∧ j < j' := by
  rw [minrecClassicalStep_of_firstDup?_eq_some hdup]
  exact firstDup?_minrecStepAux_lt hn hc hdup (Or.inr rfl)

/-- Classical parking variant of the full reduction algorithm, iterating `minrecClassicalStep`. -/
def minrecClassical {n : ℕ} (c : SandpileConfig n) : SandpileConfig n :=
  minrecIter Prod.snd (∑ k : Fin n, c k) c

/-- Recurrence equation for `minrecClassical`. -/
theorem minrecClassical_eq {n : ℕ} (c : SandpileConfig n) :
    minrecClassical c =
      match firstDup? c with
      | none => c
      | some (_, j) => if 0 < c j then minrecClassical (minrecStepAux c j j) else c := by
  have h := minrecIter_eq Prod.snd (fun _ _ ↦ Or.inr rfl) c
  rcases hdup : firstDup? c with _ | ⟨i, j⟩ <;> simpa [minrecClassical, hdup] using h

/-- `minrecClassical` fixes configurations with no duplicate values. -/
theorem minrecClassical_of_firstDup?_eq_none {n : ℕ} {c : SandpileConfig n}
    (hdup : firstDup? c = none) : minrecClassical c = c := by rw [minrecClassical_eq, hdup]

/-- `minrecClassical` fixes injective configurations. -/
theorem minrecClassical_of_injective {n : ℕ} {c : SandpileConfig n}
    (hinj : Function.Injective c) : minrecClassical c = c :=
  minrecClassical_of_firstDup?_eq_none (firstDup?_eq_none_iff.mpr hinj)

/-- One-step unfolding of `minrecClassical` on a recurrent configuration at
`firstDup? c = some (i, j)`. -/
theorem minrecClassical_of_firstDup?_eq_some {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) {i j : Fin n} (hdup : firstDup? c = some (i, j)) :
    minrecClassical c = minrecClassical (minrecClassicalStep c) := by
  obtain ⟨hij, hcij, _⟩ := firstDup?_eq_some_iff.mp hdup
  have hpos : 0 < c j := one_le_of_isRecurrentConfig_of_eq hn hc (ne_of_gt hij) hcij.symm
  rw [minrecClassical_eq, hdup]; dsimp only
  rw [ite_eq_left_iff.mpr fun h' ↦ absurd hpos h', minrecClassicalStep_of_firstDup?_eq_some hdup]

/-- `minrecClassical` preserves recurrence. -/
theorem isRecurrentConfig_minrecClassical {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : IsRecurrentConfig hn (minrecClassical c) :=
  minrecBy_ind hn Prod.snd (fun _ _ ↦ Or.inr rfl)
    (fun d _ ↦ IsRecurrentConfig hn (minrecClassical d))
    (fun d hd hdup ↦ by rw [minrecClassical_of_firstDup?_eq_none hdup]; exact hd)
    (fun d hd i j hdup _ ih ↦ by
      rw [minrecClassical_of_firstDup?_eq_some hn hd hdup,
        minrecClassicalStep_of_firstDup?_eq_some hdup]; exact ih) hc

/-- For any recurrent configuration `c`, `minrecClassical c` is injective. -/
theorem injective_minrecClassical {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : Function.Injective (minrecClassical c) :=
  minrecBy_ind hn Prod.snd (fun _ _ ↦ Or.inr rfl)
    (fun d _ ↦ Function.Injective (minrecClassical d))
    (fun d _ hdup ↦ by
      rw [minrecClassical_of_firstDup?_eq_none hdup]; exact firstDup?_eq_none_iff.mp hdup)
    (fun d hd i j hdup _ ih ↦ by
      rw [minrecClassical_of_firstDup?_eq_some hn hd hdup,
        minrecClassicalStep_of_firstDup?_eq_some hdup]; exact ih) hc

/-- For any recurrent configuration `c`, `minrecClassical c` is minimal recurrent. -/
theorem isMinRecurrentConfig_minrecClassical {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : IsMinRecurrentConfig hn (minrecClassical c) :=
  (isMinRecurrentConfig_iff hn).mpr
    ⟨(isStableConfig_iff).mp
      (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrecClassical hn hc)),
      injective_minrecClassical hn hc⟩

/-- `minrecClassical c` is pointwise bounded above by `c`. -/
theorem minrecClassical_le {n : ℕ} (hn : 1 ≤ n) {c : SandpileConfig n}
    (hc : IsRecurrentConfig hn c) : minrecClassical c ≤ c :=
  minrecBy_ind hn Prod.snd (fun _ _ ↦ Or.inr rfl) (fun d _ ↦ minrecClassical d ≤ d)
    (fun d _ hdup ↦ by rw [minrecClassical_of_firstDup?_eq_none hdup])
    (fun d hd i j hdup _ ih ↦ by
      rw [minrecClassical_of_firstDup?_eq_some hn hd hdup,
        minrecClassicalStep_of_firstDup?_eq_some hdup]
      exact ih.trans (minrecStepAux_le d j j)) hc

/-- A single iteration of `minrecClassicalStep` preserves the classical parking outcome of the
Cori–Rossin parking function. -/
theorem classicalOutcome?_coriRossinPF_minrecClassicalStep {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsRecurrentConfig hn c) :
    Combinatorics.classicalOutcomePerm?
        (coriRossinPF (minrecClassicalStep c)
          (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrecClassicalStep hn hc))) =
      Combinatorics.classicalOutcomePerm?
        (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) := by
  rcases hdup : firstDup? c with _ | ⟨i, j⟩
  · rw [coriRossinPF_congr (minrecClassicalStep_of_firstDup?_eq_none hdup) _
      (isStableConfig_of_isRecurrentConfig hc)]
  · obtain ⟨hij, hcij, _⟩ := firstDup?_eq_some_iff.mp hdup
    have hpos : 0 < c j := one_le_of_isRecurrentConfig_of_eq hn hc (ne_of_gt hij) hcij.symm
    have hrec' := isRecurrentConfig_minrecStepAux hn hc j j
    have hc'_stab := isStableConfig_of_isRecurrentConfig hrec'
    obtain ⟨_, hpij, hfirst, hs'_gt, hs'_free, hs'_min, hupd⟩ :=
      coriRossinPF_outcome_step_aux hn hc hdup (Or.inr rfl) hpos
        ⟨i, le_of_lt hij, ne_of_lt hij, hcij⟩
    rw [coriRossinPF_congr (minrecClassicalStep_of_firstDup?_eq_some hdup) _ hc'_stab, hupd]
    exact Combinatorics.classicalOutcomePerm?_update_firstCollision
      hij hpij hfirst hs'_gt hs'_free hs'_min

/-- Full classical reduction preserves the partial classical parking outcome of `coriRossinPF`. -/
theorem classicalOutcome?_coriRossinPF_minrecClassical {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsRecurrentConfig hn c) :
    Combinatorics.classicalOutcomePerm?
        (coriRossinPF (minrecClassical c)
          (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrecClassical hn hc))) =
      Combinatorics.classicalOutcomePerm?
        (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) := by
  refine minrecBy_ind hn Prod.snd (fun _ _ ↦ Or.inr rfl)
    (fun d hd ↦ Combinatorics.classicalOutcomePerm?
        (coriRossinPF (minrecClassical d)
          (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrecClassical hn hd))) =
      Combinatorics.classicalOutcomePerm?
        (coriRossinPF d (isStableConfig_of_isRecurrentConfig hd)))
    (fun d hd hdup ↦ by
      rw [coriRossinPF_congr (minrecClassical_of_firstDup?_eq_none hdup) _
        (isStableConfig_of_isRecurrentConfig hd)])
    (fun d hd i j hdup hc' ih ↦ by
      have hstep := classicalOutcome?_coriRossinPF_minrecClassicalStep hn hd
      rw [coriRossinPF_congr (minrecClassicalStep_of_firstDup?_eq_some hdup) _
        (isStableConfig_of_isRecurrentConfig hc')] at hstep
      rw [coriRossinPF_congr (by rw [minrecClassical_of_firstDup?_eq_some hn hd hdup,
        minrecClassicalStep_of_firstDup?_eq_some hdup] :
        minrecClassical d = minrecClassical (minrecStepAux d j j)) _
        (isStableConfig_of_isRecurrentConfig (isRecurrentConfig_minrecClassical hn hc'))]
      exact ih.trans hstep) hc

/-- For a minimal recurrent configuration `c`, the classical parking outcome of `coriRossinPF c`
coincides with its canonical toppling permutation `canonTopp`. -/
theorem classicalOutcome_coriRossinPF_of_isMinRecurrentConfig {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsMinRecurrentConfig hn c)
    (hpf : Combinatorics.IsParkingFunction
      (coriRossinPF c (isStableConfig_of_isMinRecurrentConfig hc))) :
    Combinatorics.classicalOutcomePerm
        (coriRossinPF c (isStableConfig_of_isMinRecurrentConfig hc)) hpf =
      canonTopp hn c hc := by
  have hp_eq :
      coriRossinPF c (isStableConfig_of_isMinRecurrentConfig hc) =
        (⇑(canonTopp hn c hc)⁻¹ : Fin n → Fin n) := by
    ext k
    have hinv := (canonTopp hn c hc).apply_symm_apply k
    have hcval := apply_canonTopp hn c hc ((canonTopp hn c hc).symm k)
    rw [hinv] at hcval
    simp only [coriRossinPF_val, Equiv.Perm.coe_inv]
    have hlt := ((canonTopp hn c hc).symm k).isLt
    omega
  have hm : Combinatorics.classicalOutcomePerm?
      (coriRossinPF c (isStableConfig_of_isMinRecurrentConfig hc)) =
      some (canonTopp hn c hc) :=
    hp_eq ▸ Combinatorics.classicalOutcomePerm?_symm_coe (canonTopp hn c hc)
  exact Option.some.inj
    ((Combinatorics.classicalOutcomePerm?_of_isParkingFunction hpf).symm.trans hm)

/-- For any recurrent configuration `c`, the classical parking outcome of `coriRossinPF c` equals
the canonical toppling permutation `canonTopp` of the classically reduced minimal recurrent
configuration `minrecClassical c`. -/
theorem classicalOutcome_coriRossinPF_eq_canonTopp_minrecClassical {n : ℕ} (hn : 1 ≤ n)
    {c : SandpileConfig n} (hc : IsRecurrentConfig hn c)
    (hpf : Combinatorics.IsParkingFunction
      (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc))) :
    Combinatorics.classicalOutcomePerm
        (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) hpf =
      canonTopp hn (minrecClassical c) (isMinRecurrentConfig_minrecClassical hn hc) := by
  have hmin := isMinRecurrentConfig_minrecClassical hn hc
  have hpf' : Combinatorics.IsParkingFunction
      (coriRossinPF (minrecClassical c) (isStableConfig_of_isMinRecurrentConfig hmin)) :=
    (isRecurrentConfig_iff_isParkingFunction_of_isStable hn _).mp
      (isRecurrentConfig_minrecClassical hn hc)
  have hopt : Combinatorics.classicalOutcomePerm?
      (coriRossinPF c (isStableConfig_of_isRecurrentConfig hc)) =
      some (canonTopp hn (minrecClassical c) hmin) := by
    rw [← classicalOutcome?_coriRossinPF_minrecClassical hn hc,
      Combinatorics.classicalOutcomePerm?_of_isParkingFunction hpf',
      classicalOutcome_coriRossinPF_of_isMinRecurrentConfig hn hmin hpf']
  exact Option.some.inj
    ((Combinatorics.classicalOutcomePerm?_of_isParkingFunction hpf).symm.trans hopt)

end Papers.arxiv_2309_11788
