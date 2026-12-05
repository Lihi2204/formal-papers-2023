module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Braden L. Crimmins, J. Alex Halderman,
   Bradley Sturt, "Improving the Security of United States Elections with Robust Optimization",
   arXiv:2308.02306 (v1), https://arxiv.org/abs/2308.02306v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02306.CuttingPlane
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Robust Logic and Accuracy Testing: Malicious Test Decks, Solution Reuse, and Translation

Formalizes deliberately flawed (adversarial) test decks under weak state-level requirements
(Appendix B, Proposition 6 and Theorem 4) and the ballot-style normalization, solution-reuse, and
contest-removal solution-translation methods (Appendix E.1 and Appendix E.2, including Lemma 4 and
early-termination optimality) from Crimmins, Halderman, and Sturt (`arXiv:2308.02306v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02306.BallotStyle.exists_adversaryDeck` and
  `BallotStyle.exists_adversaryDeck_distinct_withinContest`: adversarial test decks leaving `σ ∈ Σ`
  undetected under positive-vote (`prop:adversary`) and within-contest distinct-vote
  (`thm:swap_adversary`) requirements, plus positive-exponent equivalence and converse necessity.
- `Papers.arxiv_2308_02306.BallotStyleIso`, `BallotStyleIso.mapDeck`,
  `BallotStyleIso.isFeasibleROSwap_mapDeck_iff`, `BallotStyleIso.isOptimalROSwap_mapDeck_iff`, and
  `BallotStyle.reindexContests`: ballot-style isomorphism and solution reuse (`appx:reuse:1`).
- `Papers.arxiv_2308_02306.BallotStyle.removeContests`, `BallotStyle.restrictDeck`,
  `BallotStyle.IsFeasibleROSwap.removeContests`,
  `BallotStyle.IsOptimalROSwap.isFeasibleROSwap_removeContests`, and
  `BallotStyle.isOptimalROSwap_restrictDeck_of_isOptimalROSubset`: contest-removal solution
  translation and early-termination optimality (`lem:solution_reduction`).

## Source correspondence

- `main.tex` (`arXiv:2308.02306v1`), lines 1282–1307, 1440–1470,
  1850–1884, and 1957–1997 (`prop:adversary`, `thm:swap_adversary`, `appx:reuse:1`,
  `lem:solution_reduction`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_02306

/-! ### Deliberately Flawed Test Decks (`appx:malicious-decks`) -/

section SingletonDeck

/-- Singleton-per-candidate test deck `β_b = {e(b)}` of length `|𝒩|` (`prop:adversary`). -/
noncomputable def BallotStyle.singletonAdversaryDeck (Cand : Type*) [Fintype Cand] :
    Fin (Fintype.card Cand) → Finset Cand := fun b ↦ {(Fintype.equivFin Cand).symm b}

@[simp]
theorem BallotStyle.singletonAdversaryDeck_apply (Cand : Type*) [Fintype Cand]
    (b : Fin (Fintype.card Cand)) :
    BallotStyle.singletonAdversaryDeck Cand b = {(Fintype.equivFin Cand).symm b} := by rfl

/-- In `singletonAdversaryDeck`, every candidate receives raw vote count `1`. -/
theorem BallotStyle.voteCount_singletonAdversaryDeck {Cand : Type*} [Fintype Cand] (i : Cand) :
    voteCount (BallotStyle.singletonAdversaryDeck Cand) i = 1 := by
  classical
  rw [voteCount_eq_card_filter]
  have hfilter : (Finset.univ.filter fun b : Fin (Fintype.card Cand) ↦
      i ∈ BallotStyle.singletonAdversaryDeck Cand b) = {Fintype.equivFin Cand i} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      BallotStyle.singletonAdversaryDeck_apply, Finset.mem_singleton]
    exact ⟨fun h ↦ by simpa using congr_arg (Fintype.equivFin Cand) h.symm,
      fun h ↦ by simpa using congr_arg (Fintype.equivFin Cand).symm h.symm⟩
  rw [hfilter, Finset.card_singleton]

end SingletonDeck

section MaliciousDecks

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Every ballot in `singletonAdversaryDeck` is valid (`∈ ℬ`). -/
theorem singletonAdversaryDeck_mem_validBallots (S : BallotStyle Cand Contest)
    (b : Fin (Fintype.card Cand)) : singletonAdversaryDeck Cand b ∈ S.validBallots :=
  S.singleton_mem_validBallots _

/-- In `singletonAdversaryDeck`, the honest tally of every candidate equals `1`. -/
theorem honestTally_singletonAdversaryDeck (S : BallotStyle Cand Contest) (i : Cand) :
    S.honestTally (singletonAdversaryDeck Cand) i = 1 := by
  rw [S.honestTally_eq_voteCount S.singletonAdversaryDeck_mem_validBallots i,
    voteCount_singletonAdversaryDeck]

/-- Every bijection `σ` produces the honest tally `1` per candidate on `singletonAdversaryDeck`
(`prop:adversary`). -/
theorem swapTally_singletonAdversaryDeck (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) :
    S.swapTally σ (singletonAdversaryDeck Cand) = S.honestTally (singletonAdversaryDeck Cand) := by
  classical
  rw [S.swapTally_eq_honestTally_iff S.singletonAdversaryDeck_mem_validBallots σ]
  refine ⟨fun _ ↦ by rw [voteCount_singletonAdversaryDeck, voteCount_singletonAdversaryDeck],
    fun c b ↦ ?_⟩
  rw [S.swapContestCount_eq_card_filter]
  refine (Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_).trans (S.one_le_maxVotes c)
  rw [Finset.mem_filter, singletonAdversaryDeck_apply, Finset.mem_singleton] at hj₁ hj₂
  exact σ.injective (hj₁.2.trans hj₂.2.symm)

/-- For every non-identity bijection `σ ∈ Σ`, there exists a valid test deck giving every
candidate at least one vote while leaving `σ` completely undetected (`prop:adversary`). -/
theorem exists_adversaryDeck (S : BallotStyle Cand Contest) :
    ∀ σ ∈ swapSet Cand,
      ∃ (B : ℕ) (β : Fin B → Finset Cand),
        0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
          (∀ i : Cand, 1 ≤ S.honestTally β i) ∧ S.swapTally σ β = S.honestTally β := by
  intro σ _
  refine ⟨Fintype.card Cand, singletonAdversaryDeck Cand, S.card_cand_pos,
    S.singletonAdversaryDeck_mem_validBallots, fun i ↦ ?_, S.swapTally_singletonAdversaryDeck σ⟩
  rw [S.honestTally_singletonAdversaryDeck i]

/-- Equivalence between checking the cycle-contest condition of `thm:swap_adversary` over all
`n : ℕ` (including `n = 0`) and over positive integers `1 ≤ n`. -/
theorem forall_pow_mem_candidates_iff_pos (S : BallotStyle Cand Contest) (σ : Equiv.Perm Cand) :
    (∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ n : ℕ,
      (σ ^ n) i ∈ S.candidates c ↔ (σ ^ n) i = i) ↔
      (∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ n : ℕ, 1 ≤ n →
        ((σ ^ n) i ∈ S.candidates c ↔ (σ ^ n) i = i)) := by
  refine ⟨fun h c i hi n _ ↦ h c i hi n, fun h c i hi n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [hi]
  · exact h c i hi n hpos

/-- Necessity of the cycle-disjointness condition: if a valid deck assigns distinct vote totals to
distinct candidates within every contest and leaves `σ` undetected, then no cycle of `σ` can visit
two distinct candidates of the same contest (`appx:malicious-decks`). -/
theorem pow_mem_candidates_iff_of_distinct_withinContest (S : BallotStyle Cand Contest)
    {σ : Equiv.Perm Cand} {B : ℕ} {β : Fin B → Finset Cand}
    (hβ : ∀ b : Fin B, β b ∈ S.validBallots)
    (hdist : ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
      i ≠ j → S.honestTally β i ≠ S.honestTally β j)
    (hundet : S.swapTally σ β = S.honestTally β) :
    ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ n : ℕ,
      (σ ^ n) i ∈ S.candidates c ↔ (σ ^ n) i = i := by
  obtain ⟨hvotes, _⟩ := (S.swapTally_eq_honestTally_iff hβ σ).mp hundet
  have hpow : ∀ (n : ℕ) (i : Cand), voteCount β ((σ ^ n) i) = voteCount β i := fun n ↦ by
    induction n with
    | zero => intro i; simp
    | succ n ih => intro i; rw [pow_succ', Equiv.Perm.mul_apply, ← hvotes ((σ ^ n) i), ih i]
  intro c i hi n
  refine ⟨fun hmem ↦ ?_, fun heq ↦ heq.symm ▸ hi⟩
  by_contra hne
  have hne_tally := hdist c i hi ((σ ^ n) i) hmem (Ne.symm hne)
  rw [S.honestTally_eq_voteCount hβ i, S.honestTally_eq_voteCount hβ ((σ ^ n) i),
    hpow n i] at hne_tally
  exact hne_tally rfl

private lemma eq_of_sameCycle_of_mem_candidates (S : BallotStyle Cand Contest)
    {σ : Equiv.Perm Cand}
    (hcycle : ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ n : ℕ,
      (σ ^ n) i ∈ S.candidates c ↔ (σ ^ n) i = i)
    {c : Contest} {i j : Cand} (hi : i ∈ S.candidates c) (hj : j ∈ S.candidates c)
    (hsc : σ.SameCycle i j) : i = j := by
  rcases hsc with ⟨m, hm⟩
  by_cases hm0 : 0 ≤ m
  · have hnat : ((σ ^ m.toNat : Equiv.Perm Cand)) i = j := by
      simpa [← zpow_natCast, Int.toNat_of_nonneg hm0] using hm
    exact ((hcycle c i hi m.toNat).mp (hnat.symm ▸ hj)).symm.trans hnat
  · let n : ℕ := (-m).toNat
    have hn : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hnat : ((σ ^ n : Equiv.Perm Cand)) j = i := by
      calc
        ((σ ^ n : Equiv.Perm Cand)) j = (σ ^ (n : ℤ)) ((σ ^ m) i) := by rw [← hm, zpow_natCast]
        _ = (σ ^ ((n : ℤ) + m)) i := by rw [← Equiv.Perm.mul_apply, ← zpow_add]
        _ = i := by simp [hn]
    exact hnat.symm.trans ((hcycle c j hj n).mp (hnat.symm ▸ hi))

/-- Cycle-orbit adversarial deck construction for any candidate permutation `σ` satisfying the
cycle-contest condition (`thm:swap_adversary`). -/
theorem exists_adversaryDeck_distinct_withinContest_of_perm (S : BallotStyle Cand Contest)
    (σ : Equiv.Perm Cand)
    (hcycle : ∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ n : ℕ,
      (σ ^ n) i ∈ S.candidates c ↔ (σ ^ n) i = i) :
    ∃ (B : ℕ) (β : Fin B → Finset Cand),
      0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
        (∀ i : Cand, 1 ≤ S.honestTally β i) ∧
        (∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
          i ≠ j → S.honestTally β i ≠ S.honestTally β j) ∧
        S.swapTally σ β = S.honestTally β := by
  classical
  let s : Setoid Cand := ⟨σ.SameCycle, Equiv.Perm.SameCycle.refl σ,
    fun h ↦ Equiv.Perm.SameCycle.symm h, fun h₁ h₂ ↦ Equiv.Perm.SameCycle.trans h₁ h₂⟩
  let Orbit := Quotient s
  let _ : Fintype Orbit := Fintype.ofFinite Orbit
  let K : ℕ := Fintype.card Orbit
  have hOrbit_ne : Nonempty Orbit := ⟨Quotient.mk s (Classical.choice S.cand_nonempty)⟩
  have hK : 0 < K := @Fintype.card_pos Orbit _ hOrbit_ne
  let eo : Orbit ≃ Fin K := Fintype.equivFin Orbit
  let orbitSet : Orbit → Finset Cand := fun O ↦ Finset.univ.filter fun x ↦ Quotient.mk s x = O
  let Idx := Σ k : Fin K, Fin (k.val + 1)
  let B : ℕ := Fintype.card Idx
  have hIdx_ne : Nonempty Idx := ⟨⟨⟨0, hK⟩, ⟨0, Nat.succ_pos 0⟩⟩⟩
  have hB : 0 < B := @Fintype.card_pos Idx _ hIdx_ne
  let eb : Fin B ≃ Idx := (Fintype.equivFin Idx).symm
  let β : Fin B → Finset Cand := fun b ↦ orbitSet (eo.symm (eb b).1)
  have horbit_valid : ∀ O : Orbit, orbitSet O ∈ S.validBallots := fun O ↦ by
    rw [S.mem_validBallots_iff]
    intro c
    rw [S.contestCount_eq_card_inter]
    refine (Finset.card_le_one.mpr fun i hi j hj ↦ ?_).trans (S.one_le_maxVotes c)
    rcases Finset.mem_inter.mp hi with ⟨hic, hio⟩
    rcases Finset.mem_inter.mp hj with ⟨hjc, hjo⟩
    rw [Finset.mem_filter] at hio hjo
    exact S.eq_of_sameCycle_of_mem_candidates hcycle hic hjc
      (Quotient.exact (hio.2.trans hjo.2.symm))
  have hβ_valid : ∀ b : Fin B, β b ∈ S.validBallots := fun b ↦ horbit_valid _
  have hvote : ∀ i : Cand, voteCount β i = (eo (Quotient.mk s i)).val + 1 := fun i ↦ by
    rw [voteCount_eq_card_filter]
    let k₀ : Fin K := eo (Quotient.mk s i)
    have hbij : (Finset.univ : Finset (Fin (k₀.val + 1))).card =
        (Finset.univ.filter fun b : Fin B ↦ i ∈ β b).card := by
      refine Finset.card_bij (fun t _ ↦ eb.symm ⟨k₀, t⟩) (fun t _ ↦ ?_) (fun t₁ _ t₂ _ h ↦ ?_)
        (fun b hb ↦ ?_)
      · simp [β, orbitSet, k₀]
      · exact eq_of_heq (Sigma.mk.inj_iff.mp (eb.symm.injective h)).2
      · have hq : Quotient.mk s i = eo.symm (eb b).1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).2).2
        have hk : (eb b).1 = k₀ := by simpa [k₀] using (congr_arg eo hq).symm
        refine ⟨Fin.cast (congr_arg (fun k : Fin K ↦ k.val + 1) hk) (eb b).2,
          Finset.mem_univ _, ?_⟩
        apply eb.injective
        rw [eb.apply_symm_apply]
        refine Sigma.ext hk.symm ?_
        exact (Fin.heq_ext_iff (by simp [hk])).mpr rfl
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hinv_orbit : ∀ (O : Orbit) (x : Cand), σ x ∈ orbitSet O ↔ x ∈ orbitSet O := fun O x ↦ by
    have hq : Quotient.mk s (σ x) = Quotient.mk s x := Quotient.sound ⟨-1, by simp⟩
    simp only [orbitSet, Finset.mem_filter, Finset.mem_univ, true_and, hq]
  refine ⟨B, β, hB, hβ_valid, fun i ↦ ?_, fun c i hi j hj hne heq ↦ ?_, ?_⟩
  · rw [S.honestTally_eq_voteCount hβ_valid i, hvote i]
    exact Nat.succ_pos _
  · rw [S.honestTally_eq_voteCount hβ_valid i, S.honestTally_eq_voteCount hβ_valid j,
      hvote i, hvote j] at heq
    have hq : Quotient.mk s i = Quotient.mk s j := eo.injective (Fin.ext (Nat.succ.inj heq))
    exact hne (S.eq_of_sameCycle_of_mem_candidates hcycle hi hj (Quotient.exact hq))
  · ext i
    rw [S.swapTally_eq_sum_ite σ β i, S.honestTally_eq_sum_ite β i]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsc_eq : S.swapContestCount σ (S.contestOf i) (β b) =
        S.contestCount (S.contestOf i) (β b) := by
      rw [S.swapContestCount_eq_card_filter, S.contestCount_eq_card_filter]
      congr 1; ext j; simp only [Finset.mem_filter, β, hinv_orbit]
    have hmem_eq : σ i ∈ β b ↔ i ∈ β b := hinv_orbit _ i
    simp only [hsc_eq, hmem_eq]

/-- For every non-identity bijection `σ ∈ Σ` whose cycles contain at most one candidate from each
contest, there exists a valid test deck giving every candidate at least one vote and distinct vote
totals within each contest while leaving `σ` undetected (`thm:swap_adversary`). -/
theorem exists_adversaryDeck_distinct_withinContest (S : BallotStyle Cand Contest) :
    ∀ σ ∈ swapSet Cand,
      (∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ n : ℕ,
        (σ ^ n) i ∈ S.candidates c ↔ (σ ^ n) i = i) →
      ∃ (B : ℕ) (β : Fin B → Finset Cand),
        0 < B ∧ (∀ b : Fin B, β b ∈ S.validBallots) ∧
          (∀ i : Cand, 1 ≤ S.honestTally β i) ∧
          (∀ (c : Contest), ∀ i ∈ S.candidates c, ∀ j ∈ S.candidates c,
            i ≠ j → S.honestTally β i ≠ S.honestTally β j) ∧
          S.swapTally σ β = S.honestTally β :=
  fun σ _ hcycle ↦ S.exists_adversaryDeck_distinct_withinContest_of_perm σ hcycle

end BallotStyle

end MaliciousDecks

/-! ### Solution Reuse via Ballot-Style Isomorphism (`appx:reuse:1`) -/

section SolutionReuse

/-- Structure-preserving isomorphism between two ballot styles `S₁` and `S₂`, transporting
candidates and contests while preserving per-contest candidate sets and selection limits
(`appx:reuse:1`). -/
@[ext]
structure BallotStyleIso {Cand₁ Contest₁ Cand₂ Contest₂ : Type*}
    [Fintype Cand₁] [Fintype Contest₁] [Fintype Cand₂] [Fintype Contest₂]
    (S₁ : BallotStyle Cand₁ Contest₁) (S₂ : BallotStyle Cand₂ Contest₂) where
  /-- Bijection between candidate sets. -/
  candEquiv : Cand₁ ≃ Cand₂
  /-- Bijection between contest sets. -/
  contestEquiv : Contest₁ ≃ Contest₂
  /-- Candidate sets commute with `candEquiv` and `contestEquiv`. -/
  map_candidates : ∀ c : Contest₁,
    (S₁.candidates c).map candEquiv.toEmbedding = S₂.candidates (contestEquiv c)
  /-- Per-contest selection limits are preserved along `contestEquiv`. -/
  map_maxVotes : ∀ c : Contest₁, S₂.maxVotes (contestEquiv c) = S₁.maxVotes c

namespace BallotStyleIso

variable {Cand₁ Contest₁ Cand₂ Contest₂ Cand₃ Contest₃ : Type*}
  [Fintype Cand₁] [Fintype Contest₁] [Fintype Cand₂] [Fintype Contest₂]
  [Fintype Cand₃] [Fintype Contest₃]
  {S₁ : BallotStyle Cand₁ Contest₁} {S₂ : BallotStyle Cand₂ Contest₂}
  {S₃ : BallotStyle Cand₃ Contest₃}

/-- Identity isomorphism on a ballot style. -/
def refl (S : BallotStyle Cand₁ Contest₁) : BallotStyleIso S S :=
  ⟨Equiv.refl Cand₁, Equiv.refl Contest₁, fun _ ↦ by simp, fun _ ↦ rfl⟩

/-- Inverse ballot-style isomorphism (`appx:reuse:1`). -/
def symm (iso : BallotStyleIso S₁ S₂) : BallotStyleIso S₂ S₁ where
  candEquiv := iso.candEquiv.symm
  contestEquiv := iso.contestEquiv.symm
  map_candidates := fun c ↦ by
    ext i; rw [Finset.mem_map_equiv, Equiv.symm_symm]
    conv_lhs => rw [← iso.contestEquiv.apply_symm_apply c, ← iso.map_candidates]
    simp
  map_maxVotes := fun c ↦ by simpa using (iso.map_maxVotes (iso.contestEquiv.symm c)).symm

/-- Composition of ballot-style isomorphisms. -/
def trans (iso₁ : BallotStyleIso S₁ S₂) (iso₂ : BallotStyleIso S₂ S₃) : BallotStyleIso S₁ S₃ where
  candEquiv := iso₁.candEquiv.trans iso₂.candEquiv
  contestEquiv := iso₁.contestEquiv.trans iso₂.contestEquiv
  map_candidates := fun c ↦ by
    ext k; rw [Finset.mem_map_equiv, Equiv.trans_apply, ← iso₂.map_candidates,
      Finset.mem_map_equiv, ← iso₁.map_candidates, Finset.mem_map_equiv]; rfl
  map_maxVotes := fun c ↦ by simp [iso₂.map_maxVotes, iso₁.map_maxVotes]

@[simp]
theorem mem_candidates_iff (iso : BallotStyleIso S₁ S₂) {c : Contest₁} {i : Cand₁} :
    iso.candEquiv i ∈ S₂.candidates (iso.contestEquiv c) ↔ i ∈ S₁.candidates c := by
  rw [← iso.map_candidates]; simp

theorem contestOf_candEquiv (iso : BallotStyleIso S₁ S₂) (i : Cand₁) :
    S₂.contestOf (iso.candEquiv i) = iso.contestEquiv (S₁.contestOf i) :=
  S₂.contestOf_eq_iff.mpr (iso.mem_candidates_iff.mpr (S₁.mem_candidates_contestOf i))

/-- Transports a single ballot along `iso.candEquiv`. -/
def mapBallot (iso : BallotStyleIso S₁ S₂) (β : Finset Cand₁) : Finset Cand₂ :=
  β.map iso.candEquiv.toEmbedding

@[simp]
theorem mem_mapBallot_iff (iso : BallotStyleIso S₁ S₂) {β : Finset Cand₁} {i : Cand₁} :
    iso.candEquiv i ∈ iso.mapBallot β ↔ i ∈ β := by simp [mapBallot]

@[simp]
theorem symm_mapBallot (iso : BallotStyleIso S₁ S₂) (β : Finset Cand₁) :
    iso.symm.mapBallot (iso.mapBallot β) = β := by ext i; simp [mapBallot, symm]

/-- Transports a test deck `β : Fin B → Finset Cand₁` along `iso` (`appx:reuse:1`). -/
def mapDeck (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    (β : Fin B → Finset Cand₁) : Fin B → Finset Cand₂ := fun b ↦ iso.mapBallot (β b)

theorem mapDeck_def (iso : BallotStyleIso S₁ S₂) {B : ℕ} (β : Fin B → Finset Cand₁) :
    iso.mapDeck β = fun b ↦ iso.mapBallot (β b) := by rfl

@[simp]
theorem mapDeck_apply (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    (β : Fin B → Finset Cand₁) (b : Fin B) : iso.mapDeck β b = iso.mapBallot (β b) := by rfl

@[simp]
theorem symm_mapDeck (iso : BallotStyleIso S₁ S₂) {B : ℕ} (β : Fin B → Finset Cand₁) :
    iso.symm.mapDeck (iso.mapDeck β) = β := by ext b i; simp

theorem voteCount_mapDeck (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    (β : Fin B → Finset Cand₁) (i : Cand₁) :
    voteCount (iso.mapDeck β) (iso.candEquiv i) = voteCount β i := by
  classical rw [voteCount_eq_card_filter, voteCount_eq_card_filter]; congr 1; ext b; simp

theorem swapContestCount_mapBallot (iso : BallotStyleIso S₁ S₂)
    (σ : Equiv.Perm Cand₁) (c : Contest₁) (β : Finset Cand₁) :
    S₂.swapContestCount (iso.candEquiv.permCongr σ) (iso.contestEquiv c) (iso.mapBallot β) =
      S₁.swapContestCount σ c β := by
  classical
  rw [S₂.swapContestCount_eq_card_filter, S₁.swapContestCount_eq_card_filter, ← iso.map_candidates]
  refine Finset.card_bij (fun j _ ↦ iso.candEquiv.symm j) (fun j hj ↦ ?_)
    (fun _ _ _ _ heq ↦ iso.candEquiv.symm.injective heq) (fun i hi ↦ ?_)
  · rcases Finset.mem_filter.mp hj with ⟨hjc, hjβ⟩
    rcases Finset.mem_map.mp hjc with ⟨i, hic, rfl⟩
    simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Finset.mem_filter] at hjβ ⊢
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, iso.mem_mapBallot_iff] at hjβ
    exact ⟨hic, hjβ⟩
  · rcases Finset.mem_filter.mp hi with ⟨hic, hiβ⟩
    refine ⟨iso.candEquiv i, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨i, hic, rfl⟩, ?_⟩,
      iso.candEquiv.symm_apply_apply i⟩
    rwa [Equiv.permCongr_apply, Equiv.symm_apply_apply, iso.mem_mapBallot_iff]

theorem contestCount_mapBallot (iso : BallotStyleIso S₁ S₂) (c : Contest₁) (β : Finset Cand₁) :
    S₂.contestCount (iso.contestEquiv c) (iso.mapBallot β) = S₁.contestCount c β := by
  have h := iso.swapContestCount_mapBallot 1 c β
  have hp : iso.candEquiv.permCongr (1 : Equiv.Perm Cand₁) = 1 := by ext x; simp
  rwa [hp, S₂.swapContestCount_one, S₁.swapContestCount_one] at h

theorem mapBallot_mem_validBallots_iff (iso : BallotStyleIso S₁ S₂) {β : Finset Cand₁} :
    iso.mapBallot β ∈ S₂.validBallots ↔ β ∈ S₁.validBallots := by
  rw [S₂.mem_validBallots_iff, S₁.mem_validBallots_iff]
  refine ⟨fun h c ↦ ?_, fun h c₂ ↦ ?_⟩
  · have hc := h (iso.contestEquiv c); rwa [iso.contestCount_mapBallot, iso.map_maxVotes] at hc
  · obtain ⟨c, rfl⟩ := iso.contestEquiv.surjective c₂
    rw [iso.contestCount_mapBallot, iso.map_maxVotes]; exact h c

private lemma ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = if Q then 1 else 0 := by
  by_cases hP : P
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hP hc, ite_eq_left_iff.mpr fun hc ↦ absurd (h.mp hP) hc]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hP,
      ite_eq_right_iff.mpr fun hc ↦ absurd (h.mpr hc) hP]

theorem swapTally_mapDeck (iso : BallotStyleIso S₁ S₂) (σ : Equiv.Perm Cand₁) {B : ℕ}
    (β : Fin B → Finset Cand₁) (i : Cand₁) :
    S₂.swapTally (iso.candEquiv.permCongr σ) (iso.mapDeck β) (iso.candEquiv i) =
      S₁.swapTally σ β i := by
  classical
  rw [S₂.swapTally_eq_sum_ite, S₁.swapTally_eq_sum_ite, iso.contestOf_candEquiv]
  refine Finset.sum_congr rfl fun b _ ↦ ite_one_zero_congr ?_
  rw [mapDeck_apply, iso.swapContestCount_mapBallot, iso.map_maxVotes, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, iso.mem_mapBallot_iff]

theorem honestTally_mapDeck (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    (β : Fin B → Finset Cand₁) (i : Cand₁) :
    S₂.honestTally (iso.mapDeck β) (iso.candEquiv i) = S₁.honestTally β i := by
  have h := iso.swapTally_mapDeck 1 β i
  have hp : iso.candEquiv.permCongr (1 : Equiv.Perm Cand₁) = 1 := by ext x; simp
  rwa [hp, S₂.swapTally_one, S₁.swapTally_one] at h

/-- Exact preservation of `(RO-Σ)` feasibility under a ballot-style isomorphism (`appx:reuse:1`). -/
theorem isFeasibleROSwap_mapDeck (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    {β : Fin B → Finset Cand₁} (hfeas : S₁.IsFeasibleROSwap B β) :
    S₂.IsFeasibleROSwap B (iso.mapDeck β) := by
  rcases (S₁.isFeasibleROSwap_def B β).mp hfeas with ⟨hB, hval, hdet⟩
  rw [S₂.isFeasibleROSwap_def]
  refine ⟨hB, fun b ↦ iso.mapBallot_mem_validBallots_iff.mpr (hval b), fun σ₂ hσ₂ heq ↦ ?_⟩
  let σ₁ : Equiv.Perm Cand₁ := iso.candEquiv.permCongr.symm σ₂
  have hσ₂_eq : iso.candEquiv.permCongr σ₁ = σ₂ := iso.candEquiv.permCongr.apply_symm_apply σ₂
  have hσ₁ : σ₁ ∈ swapSet Cand₁ := mem_swapSet_iff.mpr fun h1 ↦
    mem_swapSet_iff.mp hσ₂ (by rw [← hσ₂_eq, h1]; ext x; simp)
  refine hdet σ₁ hσ₁ (funext fun i ↦ ?_)
  rw [← iso.swapTally_mapDeck σ₁ β i, ← iso.honestTally_mapDeck β i, hσ₂_eq, heq]

/-- Two-sided equivalence of `(RO-Σ)` feasibility along `iso.mapDeck` (`appx:reuse:1`). -/
@[simp]
theorem isFeasibleROSwap_mapDeck_iff (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    {β : Fin B → Finset Cand₁} :
    S₂.IsFeasibleROSwap B (iso.mapDeck β) ↔ S₁.IsFeasibleROSwap B β :=
  ⟨fun h ↦ by simpa using iso.symm.isFeasibleROSwap_mapDeck h, iso.isFeasibleROSwap_mapDeck⟩

/-- Exact preservation of `(RO-Σ)` optimality under a ballot-style isomorphism (`appx:reuse:1`). -/
theorem isOptimalROSwap_mapDeck (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    {β : Fin B → Finset Cand₁} (hopt : S₁.IsOptimalROSwap B β) :
    S₂.IsOptimalROSwap B (iso.mapDeck β) := by
  rw [S₁.isOptimalROSwap_iff] at hopt; rw [S₂.isOptimalROSwap_iff]
  exact ⟨iso.isFeasibleROSwap_mapDeck hopt.1, fun B' β' hfeas' ↦
    hopt.2 B' (iso.symm.mapDeck β') (iso.symm.isFeasibleROSwap_mapDeck hfeas')⟩

/-- Two-sided equivalence of `(RO-Σ)` optimality along `iso.mapDeck` (`appx:reuse:1`). -/
theorem isOptimalROSwap_mapDeck_iff (iso : BallotStyleIso S₁ S₂) {B : ℕ}
    {β : Fin B → Finset Cand₁} :
    S₂.IsOptimalROSwap B (iso.mapDeck β) ↔ S₁.IsOptimalROSwap B β :=
  ⟨fun h ↦ by simpa using iso.symm.isOptimalROSwap_mapDeck h, iso.isOptimalROSwap_mapDeck⟩

end BallotStyleIso

namespace BallotStyle

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

/-- Reindexes the contests of a ballot style `S` along a permutation `τ : Equiv.Perm Contest`
(such as sorting contests in decreasing order of `(|𝒩_c|, v_c)` in `appx:reuse:1`). -/
def reindexContests (S : BallotStyle Cand Contest) (τ : Equiv.Perm Contest) :
    BallotStyle Cand Contest where
  candidates := fun c ↦ S.candidates (τ.symm c)
  maxVotes := fun c ↦ S.maxVotes (τ.symm c)
  contest_nonempty := S.contest_nonempty
  exists_contest := fun i ↦ let ⟨c, hc⟩ := S.exists_contest i; ⟨τ c, by simpa using hc⟩
  pairwiseDisjoint := fun _ _ hne ↦ S.pairwiseDisjoint fun heq ↦ hne (τ.symm.injective heq)
  one_le_maxVotes := fun c ↦ S.one_le_maxVotes (τ.symm c)
  maxVotes_le_card := fun c ↦ S.maxVotes_le_card (τ.symm c)

/-- Canonical `BallotStyleIso` between `S` and `S.reindexContests τ` (`appx:reuse:1`). -/
def isoReindexContests (S : BallotStyle Cand Contest) (τ : Equiv.Perm Contest) :
    BallotStyleIso S (S.reindexContests τ) where
  candEquiv := Equiv.refl Cand
  contestEquiv := τ
  map_candidates := fun c ↦ by simp [reindexContests]
  map_maxVotes := fun c ↦ by simp [reindexContests]

end BallotStyle

end SolutionReuse

/-! ### Solution Translation via Contest Removal (`lem:solution_reduction`) -/

section SolutionTranslation

variable {Cand Contest : Type*} [Fintype Cand] [Fintype Contest]

namespace BallotStyle

/-- Remaining contests `𝒞 \ C̄` after removing `C̄` (`lem:solution_reduction`). -/
abbrev RemainingContest (_S : BallotStyle Cand Contest) (C_bar : Finset Contest) : Type _ :=
  {c : Contest // c ∉ C_bar}

/-- Remaining candidates `𝒩 \ 𝒩̄` outside `C̄` (`lem:solution_reduction`). -/
abbrev RemainingCand (S : BallotStyle Cand Contest) (C_bar : Finset Contest) : Type _ :=
  {i : Cand // S.contestOf i ∉ C_bar}

/-- Candidates `𝒩̄ = ⋃_{c ∈ C̄} 𝒩_c` in the removed contests `C̄` (`lem:solution_reduction`). -/
noncomputable def removedCandidates (S : BallotStyle Cand Contest)
    (C_bar : Finset Contest) : Finset Cand := by
  classical exact C_bar.biUnion S.candidates

@[simp]
theorem mem_removedCandidates_iff (S : BallotStyle Cand Contest)
    {C_bar : Finset Contest} {i : Cand} :
    i ∈ S.removedCandidates C_bar ↔ S.contestOf i ∈ C_bar := by
  classical
  rw [removedCandidates, Finset.mem_biUnion]
  exact ⟨fun ⟨c, hc, hi⟩ ↦ (S.contestOf_eq_iff.mpr hi) ▸ hc,
    fun hc ↦ ⟨S.contestOf i, hc, S.mem_candidates_contestOf i⟩⟩

/-- Candidate set of a remaining contest `c ∈ 𝒞 \ C̄` viewed inside `S.RemainingCand C_bar`. -/
noncomputable def remainingCandidates (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (c : S.RemainingContest C_bar) : Finset (S.RemainingCand C_bar) := by
  classical
  let _ : Fintype (S.RemainingCand C_bar) := Fintype.ofFinite _
  exact Finset.univ.filter fun i ↦ i.1 ∈ S.candidates c.1

@[simp]
theorem mem_remainingCandidates_iff (S : BallotStyle Cand Contest) {C_bar : Finset Contest}
    {c : S.RemainingContest C_bar} {i : S.RemainingCand C_bar} :
    i ∈ S.remainingCandidates C_bar c ↔ i.1 ∈ S.candidates c.1 := by
  classical simp [remainingCandidates]

theorem card_remainingCandidates (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (c : S.RemainingContest C_bar) :
    (S.remainingCandidates C_bar c).card = (S.candidates c.1).card := by
  refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ S.mem_remainingCandidates_iff.mp hi)
    (fun _ _ _ _ heq ↦ Subtype.ext heq) fun j hj ↦ ?_
  exact ⟨⟨j, (S.contestOf_eq_iff.mpr hj) ▸ c.2⟩, S.mem_remainingCandidates_iff.mpr hj, rfl⟩

/-- Restricts a filled-out ballot `β_b` to `𝒩 \ 𝒩̄` (`β_b \ 𝒩̄`, `lem:solution_reduction`). -/
noncomputable def restrictBallot (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (β_b : Finset Cand) : Finset (S.RemainingCand C_bar) := by
  classical
  let _ : Fintype (S.RemainingCand C_bar) := Fintype.ofFinite _
  exact Finset.univ.filter fun i ↦ i.1 ∈ β_b

@[simp]
theorem mem_restrictBallot_iff (S : BallotStyle Cand Contest) {C_bar : Finset Contest}
    {β_b : Finset Cand} {i : S.RemainingCand C_bar} :
    i ∈ S.restrictBallot C_bar β_b ↔ i.1 ∈ β_b := by
  classical simp [restrictBallot]

/-- Viewing `S.restrictBallot C_bar β_b` inside `Cand` yields `β_b \ 𝒩̄`
(`lem:solution_reduction`). -/
theorem map_restrictBallot_eq_sdiff (S : BallotStyle Cand Contest) [DecidableEq Cand]
    (C_bar : Finset Contest) (β_b : Finset Cand) :
    (S.restrictBallot C_bar β_b).map (Function.Embedding.subtype _) =
      β_b \ S.removedCandidates C_bar := by
  ext j
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    mem_restrictBallot_iff, Finset.mem_sdiff, mem_removedCandidates_iff]
  exact ⟨fun ⟨i, hi_not, hi_mem, heq⟩ ↦ ⟨heq ▸ hi_mem, heq ▸ hi_not⟩,
    fun ⟨hj_mem, hj_not⟩ ↦ ⟨j, hj_not, hj_mem, rfl⟩⟩

/-- Restricts a deck `(β_1, …, β_B)` to `(β_1 \ 𝒩̄, …, β_B \ 𝒩̄)` (`lem:solution_reduction`). -/
noncomputable def restrictDeck (S : BallotStyle Cand Contest) (C_bar : Finset Contest) {B : ℕ}
    (β : Fin B → Finset Cand) : Fin B → Finset (S.RemainingCand C_bar) :=
  fun b ↦ S.restrictBallot C_bar (β b)

theorem restrictDeck_def (S : BallotStyle Cand Contest) (C_bar : Finset Contest) {B : ℕ}
    (β : Fin B → Finset Cand) :
    S.restrictDeck C_bar β = fun b ↦ S.restrictBallot C_bar (β b) := by rfl

@[simp]
theorem restrictDeck_apply (S : BallotStyle Cand Contest) (C_bar : Finset Contest) {B : ℕ}
    (β : Fin B → Finset Cand) (b : Fin B) :
    S.restrictDeck C_bar β b = S.restrictBallot C_bar (β b) := by rfl

section WithReducedStyle

variable [DecidableEq Contest]

/-- Ballot style `(𝒩 \ 𝒩̄, 𝒞 \ C̄, {𝒩_c}_{c ∈ 𝒞 \ C̄}, {v_c}_{c ∈ 𝒞 \ C̄})` obtained by
removing a proper subset `C̄ ⊂ 𝒞` of contests (`lem:solution_reduction`). -/
noncomputable def removeContests (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (hrem : ∃ c : Contest, c ∉ C_bar) :
    BallotStyle (S.RemainingCand C_bar) (S.RemainingContest C_bar) where
  candidates := S.remainingCandidates C_bar
  maxVotes := fun c ↦ S.maxVotes c.1
  contest_nonempty := let ⟨c, hc⟩ := hrem; ⟨⟨c, hc⟩⟩
  exists_contest := fun i ↦
    ⟨⟨S.contestOf i.1, i.2⟩, S.mem_remainingCandidates_iff.mpr (S.mem_candidates_contestOf i.1)⟩
  pairwiseDisjoint := fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦ hne (Subtype.ext
    (S.contest_eq_of_mem (S.mem_remainingCandidates_iff.mp hi₁)
      (S.mem_remainingCandidates_iff.mp hi₂)))
  one_le_maxVotes := fun c ↦ S.one_le_maxVotes c.1
  maxVotes_le_card := fun c ↦ (S.card_remainingCandidates C_bar c).symm ▸ S.maxVotes_le_card c.1

@[simp]
theorem removeContests_candidates (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (hrem : ∃ c : Contest, c ∉ C_bar) (c : S.RemainingContest C_bar) :
    (S.removeContests C_bar hrem).candidates c = S.remainingCandidates C_bar c := by rfl

@[simp]
theorem removeContests_maxVotes (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (hrem : ∃ c : Contest, c ∉ C_bar) (c : S.RemainingContest C_bar) :
    (S.removeContests C_bar hrem).maxVotes c = S.maxVotes c.1 := by rfl

@[simp]
theorem removeContests_contestOf_val (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (hrem : ∃ c : Contest, c ∉ C_bar) (i : S.RemainingCand C_bar) :
    ((S.removeContests C_bar hrem).contestOf i).1 = S.contestOf i.1 := by
  have hm := (S.removeContests C_bar hrem).mem_candidates_contestOf i
  exact (S.contestOf_eq_iff.mpr (S.mem_remainingCandidates_iff.mp hm)).symm

theorem contestCount_restrictBallot (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (hrem : ∃ c : Contest, c ∉ C_bar) (c : S.RemainingContest C_bar) (β_b : Finset Cand) :
    (S.removeContests C_bar hrem).contestCount c (S.restrictBallot C_bar β_b) =
      S.contestCount c.1 β_b := by
  classical
  rw [(S.removeContests C_bar hrem).contestCount_eq_card_filter, S.contestCount_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun j hj ↦ ?_)
  · rcases Finset.mem_filter.mp hi with ⟨hic, hiβ⟩
    exact Finset.mem_filter.mpr ⟨S.mem_remainingCandidates_iff.mp hic,
      S.mem_restrictBallot_iff.mp hiβ⟩
  · rcases Finset.mem_filter.mp hj with ⟨hjc, hjβ⟩
    exact ⟨⟨j, (S.contestOf_eq_iff.mpr hjc) ▸ c.2⟩, Finset.mem_filter.mpr
      ⟨S.mem_remainingCandidates_iff.mpr hjc, S.mem_restrictBallot_iff.mpr hjβ⟩, rfl⟩

/-- Removing contests preserves ballot validity (`β_b ∈ ℬ → β_b \ 𝒩̄ ∈ ℬ'`). -/
theorem restrictBallot_mem_validBallots (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (hrem : ∃ c : Contest, c ∉ C_bar) {β_b : Finset Cand} (hβ : β_b ∈ S.validBallots) :
    S.restrictBallot C_bar β_b ∈ (S.removeContests C_bar hrem).validBallots := by
  rw [(S.removeContests C_bar hrem).mem_validBallots_iff]
  intro c
  rw [S.contestCount_restrictBallot C_bar hrem c β_b, S.removeContests_maxVotes]
  exact (S.mem_validBallots_iff.mp hβ) c.1

private lemma swapTally_ofSubtype_eq_honestTally_of_mem_removed (S : BallotStyle Cand Contest)
    {C_bar : Finset Contest} (σ' : Equiv.Perm (S.RemainingCand C_bar)) {B : ℕ}
    (β : Fin B → Finset Cand) {i : Cand} (hi : S.contestOf i ∈ C_bar) :
    S.swapTally (Equiv.Perm.ofSubtype σ') β i = S.honestTally β i := by
  classical
  have hfix : ∀ j ∈ S.candidates (S.contestOf i), Equiv.Perm.ofSubtype σ' j = j := fun j hj ↦
    Equiv.Perm.ofSubtype_apply_of_not_mem σ' ((S.contestOf_eq_iff.mpr hj) ▸ not_not.mpr hi)
  rw [S.swapTally_eq_sum_ite, S.honestTally_eq_sum_ite]
  refine Finset.sum_congr rfl fun b _ ↦ BallotStyleIso.ite_one_zero_congr ?_
  have hsc : S.swapContestCount (Equiv.Perm.ofSubtype σ') (S.contestOf i) (β b) =
      S.contestCount (S.contestOf i) (β b) := by
    rw [S.swapContestCount_eq_card_filter, S.contestCount_eq_card_filter]
    congr 1; ext j; simp only [Finset.mem_filter]
    exact and_congr_right fun hjc ↦ by rw [hfix j hjc]
  rw [hfix i (S.mem_candidates_contestOf i), hsc]

private lemma swapTally_restrictDeck_eq_swapTally_ofSubtype (S : BallotStyle Cand Contest)
    (C_bar : Finset Contest) (hrem : ∃ c : Contest, c ∉ C_bar)
    (σ' : Equiv.Perm (S.RemainingCand C_bar)) {B : ℕ} (β : Fin B → Finset Cand)
    (i : S.RemainingCand C_bar) :
    (S.removeContests C_bar hrem).swapTally σ' (S.restrictDeck C_bar β) i =
      S.swapTally (Equiv.Perm.ofSubtype σ') β i.1 := by
  classical
  let S' := S.removeContests C_bar hrem
  rw [S'.swapTally_eq_sum_ite, S.swapTally_eq_sum_ite]
  refine Finset.sum_congr rfl fun b _ ↦ BallotStyleIso.ite_one_zero_congr ?_
  have hmem : σ' i ∈ S.restrictDeck C_bar β b ↔ Equiv.Perm.ofSubtype σ' i.1 ∈ β b := by
    rw [restrictDeck_apply, S.mem_restrictBallot_iff,
      (Equiv.Perm.ofSubtype_apply_of_mem σ' i.2).symm]
  have hsc : S'.swapContestCount σ' (S'.contestOf i) (S.restrictDeck C_bar β b) =
      S.swapContestCount (Equiv.Perm.ofSubtype σ') (S.contestOf i.1) (β b) := by
    rw [S'.swapContestCount_eq_card_filter, S.swapContestCount_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun k hk ↦ ?_)
    · rcases Finset.mem_filter.mp hj with ⟨hjc, hjβ⟩
      have hjc' : j.1 ∈ S.candidates (S.contestOf i.1) := by
        have h1 := S.mem_remainingCandidates_iff.mp hjc
        rwa [S.removeContests_contestOf_val] at h1
      rw [restrictDeck_apply, S.mem_restrictBallot_iff,
        (Equiv.Perm.ofSubtype_apply_of_mem σ' j.2).symm] at hjβ
      exact Finset.mem_filter.mpr ⟨hjc', hjβ⟩
    · rcases Finset.mem_filter.mp hk with ⟨hkc, hkβ⟩
      have hk_not : S.contestOf k ∉ C_bar := (S.contestOf_eq_iff.mpr hkc) ▸ i.2
      refine ⟨⟨k, hk_not⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [S.removeContests_candidates, S.mem_remainingCandidates_iff,
          S.removeContests_contestOf_val]
        exact hkc
      · rwa [restrictDeck_apply, S.mem_restrictBallot_iff,
          (Equiv.Perm.ofSubtype_apply_of_mem σ' hk_not).symm]
  rw [hmem, hsc, S.removeContests_maxVotes, S.removeContests_contestOf_val]

theorem honestTally_restrictDeck (S : BallotStyle Cand Contest) (C_bar : Finset Contest)
    (hrem : ∃ c : Contest, c ∉ C_bar) {B : ℕ} (β : Fin B → Finset Cand)
    (i : S.RemainingCand C_bar) :
    (S.removeContests C_bar hrem).honestTally (S.restrictDeck C_bar β) i =
      S.honestTally β i.1 := by
  have h := S.swapTally_restrictDeck_eq_swapTally_ofSubtype C_bar hrem 1 β i
  rwa [(S.removeContests C_bar hrem).swapTally_one, map_one, S.swapTally_one] at h

/-- Removing any proper subset `C̄ ⊂ 𝒞` of contests maps every feasible `(RO-Σ)` deck `(B, β)` of
`S` to a feasible `(RO-Σ)` deck `(B, β_1 \ 𝒩̄, …, β_B \ 𝒩̄)` of `S.removeContests C_bar hrem`
(`lem:solution_reduction`). -/
theorem IsFeasibleROSwap.removeContests {S : BallotStyle Cand Contest} {B : ℕ}
    {β : Fin B → Finset Cand} (hfeas : S.IsFeasibleROSwap B β)
    (C_bar : Finset Contest) (hrem : ∃ c : Contest, c ∉ C_bar) :
    (S.removeContests C_bar hrem).IsFeasibleROSwap B (S.restrictDeck C_bar β) := by
  classical
  let S' := S.removeContests C_bar hrem
  rcases (S.isFeasibleROSwap_def B β).mp hfeas with ⟨hB, hval, hdet⟩
  rw [S'.isFeasibleROSwap_def]
  refine ⟨hB, fun b ↦ S.restrictBallot_mem_validBallots C_bar hrem (hval b),
    fun σ' hσ' heq' ↦ ?_⟩
  have hσ : Equiv.Perm.ofSubtype σ' ∈ swapSet Cand := by
    rw [mem_swapSet_iff] at hσ' ⊢
    exact fun h1 ↦ hσ' (Equiv.Perm.ofSubtype_injective (by simpa using h1))
  refine hdet (Equiv.Perm.ofSubtype σ') hσ ?_
  ext x
  by_cases hx : S.contestOf x ∉ C_bar
  · rw [← S.swapTally_restrictDeck_eq_swapTally_ofSubtype C_bar hrem σ' β ⟨x, hx⟩,
      ← S.honestTally_restrictDeck C_bar hrem β ⟨x, hx⟩]
    exact congr_fun heq' ⟨x, hx⟩
  · exact S.swapTally_ofSubtype_eq_honestTally_of_mem_removed σ' β (not_not.mp hx)

/-- Direct statement of `lem:solution_reduction`: restricting an optimal `(RO-Σ)` test deck of `S`
by removing the candidates `𝒩̄` of a proper contest subset `C̄ ⊂ 𝒞` yields a feasible `(RO-Σ)` test
deck for the reduced ballot style. -/
theorem IsOptimalROSwap.isFeasibleROSwap_removeContests {S : BallotStyle Cand Contest} {B : ℕ}
    {β : Fin B → Finset Cand} (hopt : S.IsOptimalROSwap B β)
    (C_bar : Finset Contest) (hrem : ∃ c : Contest, c ∉ C_bar) :
    (S.removeContests C_bar hrem).IsFeasibleROSwap B (S.restrictDeck C_bar β) :=
  ((S.isOptimalROSwap_iff B β).mp hopt).1.removeContests C_bar hrem

/-- Early-termination optimality criterion (`appx:reuse`): if `(B, β)` is feasible for `(RO-Σ)` on
a more complex ballot style `S` and an iteration of the cutting-plane method on the reduced style
`S.removeContests C_bar hrem` attains `(RO-Σ̂)` lower bound `B_lb` with `B ≤ B_lb`, then the
translated deck `(B, S.restrictDeck C_bar β)` is optimal for `(RO-Σ)` and `B_lb = B`. -/
theorem isOptimalROSwap_restrictDeck_of_isOptimalROSubset (S : BallotStyle Cand Contest)
    (C_bar : Finset Contest) (hrem : ∃ c : Contest, c ∉ C_bar)
    {B B_lb : ℕ} {β : Fin B → Finset Cand}
    {SigmaHat : Finset (Equiv.Perm (S.RemainingCand C_bar))}
    {β_lb : Fin B_lb → Finset (S.RemainingCand C_bar)}
    (hfeas : S.IsFeasibleROSwap B β)
    (hsub : SigmaHat ⊆ swapSet (S.RemainingCand C_bar))
    (hopt_lb : (S.removeContests C_bar hrem).IsOptimalROSubset SigmaHat B_lb β_lb)
    (hle : B ≤ B_lb) :
    (S.removeContests C_bar hrem).IsOptimalROSwap B (S.restrictDeck C_bar β) ∧ B_lb = B := by
  let S' := S.removeContests C_bar hrem
  have hfeas' : S'.IsFeasibleROSwap B (S.restrictDeck C_bar β) := hfeas.removeContests C_bar hrem
  have hlb_le : ∀ (B' : ℕ) (β' : Fin B' → Finset (S.RemainingCand C_bar)),
      S'.IsFeasibleROSwap B' β' → B_lb ≤ B' := fun B' β' hB' ↦
    ((S'.isOptimalROSubset_iff SigmaHat B_lb β_lb).mp hopt_lb).2 B' β'
      (S'.isFeasibleROSubset_anti hsub ((S'.isFeasibleROSubset_swapSet_iff B' β').mpr hB'))
  exact ⟨(S'.isOptimalROSwap_iff B (S.restrictDeck C_bar β)).mpr
      ⟨hfeas', fun B' β' hB' ↦ hle.trans (hlb_le B' β' hB')⟩,
    le_antisymm (hlb_le B (S.restrictDeck C_bar β) hfeas') hle⟩

end WithReducedStyle

end BallotStyle

end SolutionTranslation

end Papers.arxiv_2308_02306
