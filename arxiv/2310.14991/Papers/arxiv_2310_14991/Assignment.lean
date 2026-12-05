module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cembrano, Svenja M. Griesbach,
   Maximilian J. Stahlberg, "Deterministic Impartial Selection with Weights", arXiv:2310.14991,
   https://arxiv.org/abs/2310.14991, DOI: https://doi.org/10.1145/3677177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2310_14991.Defs
public import Papers.arxiv_2310_14991.PartitionSystems
public import Papers.arxiv_2310_14991.Selection

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.PiLex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impartial Assignment (Section 5)

This module formalizes Section 5 of *Deterministic Impartial Selection with Weights*
(Cembrano, Griesbach, and Stahlberg, `arXiv:2310.14991`):

- Valid injective candidate tuples `validTuples` and Algorithm 3:
  `assignMechanism` (for any `PartitionSystem`) and `assignMech` (`\textsc{Assign}_k`, using
  `canonicalPartitionSystem`).
- Lemma 5.2: `lemma_bound_nice_assignment`, proving
  impartiality and `(1 / (2b))`-optimality of `\textsc{Assign}_k`.
- Algorithm 4: `genAssignmentMechanism`
  (`\textsc{Gen}^{\mathrm{AS}}_{\mathrm{Alg}, k}`).
- Lemma 5.3:
  `lemma_bounds_extension_assignment`, proving impartiality and
  `(\tilde{k} / k) \tilde{\alpha}`-optimality of `\textsc{Gen}^{\mathrm{AS}}_{\mathrm{Alg}, k}`.
- Theorem 5.1: `theorem_assignment`, establishing the main assignment
  approximation guarantee `\alpha = (k - k \bmod 2) / (2k \lceil 2n / (k - k \bmod 2) \rceil)` for
  `1 < k < n`, `mk \le n`, and `k - k \bmod 2 \ge 2\sqrt{n}`.

## Main definitions

- `validTuples`: injective `m`-tuples of agents inside a candidate set `T`.
- `assignMechanism`, `assignMech`: Algorithm 3 (`\textsc{Assign}_k`).
- `genAssignmentMechanism`: Algorithm 4 (`\textsc{Gen}^{\mathrm{AS}}_{\mathrm{Alg}, k}`).

## Main results

- `lemma_bound_nice_assignment`: Lemma 5.2.
- `lemma_bounds_extension_assignment`: Lemma 5.3.
- `theorem_assignment`: Theorem 5.1.
-/

public section

open scoped Finset

namespace Papers.arxiv_2310_14991

/-! ### Injective candidate tuples -/

/-- The finite set of injective `m`-tuples `(v_0, ..., v_{m-1})` taking values in `T ⊆ Fin n`,
viewed in `Lex (Fin m → Fin n)` for lexicographic tie-breaking (Algorithm 3). -/
noncomputable def validTuples {n : ℕ} (T : Finset (Fin n)) (m : ℕ) :
    Finset (Lex (Fin m → Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin m → Fin n)).filter
    (fun v ↦ Function.Injective v ∧ ∀ l : Fin m, v l ∈ T) |>.image toLex

/-- Membership characterization of `validTuples T m`. -/
theorem mem_validTuples_iff {n : ℕ} {T : Finset (Fin n)} {m : ℕ} (v : Lex (Fin m → Fin n)) :
    v ∈ validTuples T m ↔ Function.Injective (ofLex v) ∧ ∀ l : Fin m, ofLex v l ∈ T := by
  classical
  unfold validTuples
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hv
    exact ⟨ofLex v, hv, rfl⟩

/-- Whenever `m ≤ #T`, any `j ∈ T` can be placed at any job coordinate `l₀ : Fin m` and extended
to a valid injective tuple in `validTuples T m`. -/
theorem exists_validTuple_with_apply {n m : ℕ} {T : Finset (Fin n)} (hmT : m ≤ T.card)
    (l₀ : Fin m) {j : Fin n} (hj : j ∈ T) :
    ∃ v ∈ validTuples T m, ofLex v l₀ = j := by
  classical
  have hcard_erase : m - 1 ≤ (T.erase j).card := by
    rw [Finset.card_erase_of_mem hj]
    omega
  obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hcard_erase
  have hcard_dom : Fintype.card {l : Fin m // l ≠ l₀} = Fintype.card {x : Fin n // x ∈ T'} := by
    have h1 : Fintype.card {l : Fin m // l ≠ l₀} = (Finset.univ.erase l₀).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun l ↦ by simp)
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ l₀), Finset.card_univ, Fintype.card_fin,
      Fintype.card_coe, hT'card]
  let e : {l : Fin m // l ≠ l₀} ≃ {x : Fin n // x ∈ T'} := Fintype.equivOfCardEq hcard_dom
  let v : Fin m → Fin n := fun l ↦ if hl : l = l₀ then j else (e ⟨l, hl⟩).1
  refine ⟨toLex v, (mem_validTuples_iff (toLex v)).mpr ⟨?_, ?_⟩, ?_⟩
  · intro l₁ l₂ heq
    by_cases h1 : l₁ = l₀ <;> by_cases h2 : l₂ = l₀
    · exact h1.trans h2.symm
    · have hmem : (e ⟨l₂, h2⟩).1 ∈ T.erase j := hT'sub (e ⟨l₂, h2⟩).2
      have hne : (e ⟨l₂, h2⟩).1 ≠ j := (Finset.mem_erase.mp hmem).1
      have : j = (e ⟨l₂, h2⟩).1 := by simpa [v, h1, h2] using heq
      exact absurd this.symm hne
    · have hmem : (e ⟨l₁, h1⟩).1 ∈ T.erase j := hT'sub (e ⟨l₁, h1⟩).2
      have hne : (e ⟨l₁, h1⟩).1 ≠ j := (Finset.mem_erase.mp hmem).1
      have : (e ⟨l₁, h1⟩).1 = j := by simpa [v, h1, h2] using heq
      exact absurd this hne
    · have heq' : (e ⟨l₁, h1⟩).1 = (e ⟨l₂, h2⟩).1 := by simpa [v, h1, h2] using heq
      have hsub := e.injective (Subtype.ext heq')
      exact congrArg Subtype.val hsub
  · intro l
    by_cases hl : l = l₀
    · simpa [v, hl] using hj
    · simpa [v, hl] using Finset.erase_subset j T (hT'sub (e ⟨l, hl⟩).2)
  · simp [v]

/-- Whenever `m ≤ #T`, `validTuples T m` is nonempty. -/
theorem validTuples_nonempty {n m : ℕ} {T : Finset (Fin n)} (hmT : m ≤ T.card) :
    (validTuples T m).Nonempty := by
  cases m with
  | zero =>
    refine ⟨toLex Fin.elim0, (mem_validTuples_iff _).mpr ⟨fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩⟩
  | succ m' =>
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hTne
    obtain ⟨v, hv, _⟩ := exists_validTuple_with_apply hmT ⟨0, Nat.zero_lt_succ m'⟩ hj
    exact ⟨v, hv⟩

/-! ### Algorithm 3 (`Assign_k`) and Lemma 5.2 (`lem:bound-nice-n-k-assignment`) -/

/-- The partial assignment tuple `\mathbf{x}^p : \mathrm{Fin}\, m \to \mathrm{Fin}\, n`
chosen for partition `p` in Algorithm 3. -/
noncomputable def assignTuple {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b)
    (A : Fin m → WeightMatrix n) (p : Fin k) : Fin m → Fin n :=
  ofLex (lexMax (validTuples (S.cand p) m)
    (validTuples_nonempty (by rw [S.card_cand p]; exact hmb))
    (fun v ↦ ∑ l : Fin m, modifiedScore S (A l) p (ofLex v l)))

/-- `assignTuple S hmb A p` is injective across jobs. -/
theorem assignTuple_injective {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b)
    (A : Fin m → WeightMatrix n) (p : Fin k) : Function.Injective (assignTuple S hmb A p) :=
  ((mem_validTuples_iff _).mp (lexMax_mem _ _ _)).1

/-- Every entry of `assignTuple S hmb A p` lies in `S_2^p`. -/
theorem assignTuple_mem_cand {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b)
    (A : Fin m → WeightMatrix n) (p : Fin k) (l : Fin m) :
    assignTuple S hmb A p l ∈ S.cand p :=
  ((mem_validTuples_iff _).mp (lexMax_mem _ _ _)).2 l

/-- Equation (10): the sum of modified scores of
`\mathbf{x}^p` dominates the modified score of any single candidate `j ∈ S_2^p` for any job
`\hat{\ell}`. -/
theorem modifiedScore_le_sum_assignTuple {n k b m : ℕ} (S : PartitionSystem (Fin n) k b)
    (hmb : m ≤ b) (A : Fin m → WeightMatrix n) (p : Fin k) (l₀ : Fin m) {j : Fin n}
    (hj : j ∈ S.cand p) :
    modifiedScore S (A l₀) p j ≤
      ∑ l : Fin m, modifiedScore S (A l) p (assignTuple S hmb A p l) := by
  obtain ⟨v, hv_mem, hv_eq⟩ := exists_validTuple_with_apply (by rw [S.card_cand p]; exact hmb) l₀ hj
  have hmax := val_le_val_lexMax (validTuples (S.cand p) m)
    (validTuples_nonempty (by rw [S.card_cand p]; exact hmb))
    (fun w ↦ ∑ l : Fin m, modifiedScore S (A l) p (ofLex w l)) hv_mem
  have hsingle :
      modifiedScore S (A l₀) p j ≤ ∑ l : Fin m, modifiedScore S (A l) p (ofLex v l) := by
    calc
      modifiedScore S (A l₀) p j = modifiedScore S (A l₀) p (ofLex v l₀) := by rw [hv_eq]
      _ ≤ ∑ l : Fin m, modifiedScore S (A l) p (ofLex v l) :=
            Finset.single_le_sum (fun l _ ↦ modifiedScore_nonneg S (A l) p (ofLex v l))
              (Finset.mem_univ l₀)
  exact hsingle.trans hmax

/-- The set `L(j)` of jobs to which agent `j` is initially assigned before the deduplication
loop of Algorithm 3. -/
noncomputable def initJobs {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b)
    (A : Fin m → WeightMatrix n) (j : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun l : Fin m ↦ ∃ p : Fin k, assignTuple S hmb A p l = j

/-- Membership characterization of `initJobs`: agent `j` can only be assigned in its two
candidacy partitions `l(j)` and `r(j)`. -/
theorem mem_initJobs_iff {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b)
    (A : Fin m → WeightMatrix n) (j : Fin n) (l : Fin m) :
    l ∈ initJobs S hmb A j ↔
      assignTuple S hmb A (S.leftIdx j) l = j ∨ assignTuple S hmb A (S.rightIdx j) l = j := by
  classical
  simp only [initJobs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    have hj_cand : j ∈ S.cand p := hp ▸ assignTuple_mem_cand S hmb A p l
    rcases (S.mem_cand_iff_eq_leftIdx_or_rightIdx j p).mp hj_cand with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (hl | hr)
    · exact ⟨S.leftIdx j, hl⟩
    · exact ⟨S.rightIdx j, hr⟩

/-- Each agent is initially assigned to at most `2` jobs (`|L(j)| ≤ 2`). -/
theorem card_initJobs_le_two {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b)
    (A : Fin m → WeightMatrix n) (j : Fin n) : (initJobs S hmb A j).card ≤ 2 := by
  classical
  let L₁ : Finset (Fin m) := Finset.univ.filter fun l : Fin m ↦
    assignTuple S hmb A (S.leftIdx j) l = j
  let L₂ : Finset (Fin m) := Finset.univ.filter fun l : Fin m ↦
    assignTuple S hmb A (S.rightIdx j) l = j
  have hsub : initJobs S hmb A j ⊆ L₁ ∪ L₂ := by
    intro l hl
    rcases (mem_initJobs_iff S hmb A j l).mp hl with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h2⟩)
  have hL₁ : L₁.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro l₁ hl₁ l₂ hl₂
    exact assignTuple_injective S hmb A (S.leftIdx j)
      ((Finset.mem_filter.mp hl₁).2.trans (Finset.mem_filter.mp hl₂).2.symm)
  have hL₂ : L₂.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro l₁ hl₁ l₂ hl₂
    exact assignTuple_injective S hmb A (S.rightIdx j)
      ((Finset.mem_filter.mp hl₁).2.trans (Finset.mem_filter.mp hl₂).2.symm)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le L₁ L₂).trans (by omega))

/-- For an agent `j` with nonempty `initJobs S hmb A j`, the unique surviving job after the
deduplication loop of Algorithm 3: the lexicographic maximizer of `(\sigma(j; A_\ell), \ell)`
over `L(j)`. -/
noncomputable def bestJob {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b)
    (A : Fin m → WeightMatrix n) (j : Fin n) (hne : (initJobs S hmb A j).Nonempty) : Fin m :=
  lexMax (initJobs S hmb A j) hne (fun l ↦ agentScore (A l) j)

/-- **Algorithm 3:** the partition-based `(n, m, k)`-assignment
mechanism `\textsc{Assign}_k` associated with a robust balanced partition system `S` when `m ≤ b`.
Each agent appearing in `1` or `2` jobs keeps the job maximizing `(\sigma(j; A_\ell), \ell)`. -/
noncomputable def assignMechanism {n k b m : ℕ} (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b) :
    AssignmentMechanism n m k where
  assign A := {
    sets := fun l ↦ by
      classical
      exact Finset.univ.filter fun j : Fin n ↦
        ∃ hne : (initJobs S hmb A j).Nonempty, bestJob S hmb A j hne = l
    card_le := fun l ↦ by
      classical
      have hsub :
          (Finset.univ.filter fun j : Fin n ↦
            ∃ hne : (initJobs S hmb A j).Nonempty, bestJob S hmb A j hne = l) ⊆
            Finset.univ.image (fun p : Fin k ↦ assignTuple S hmb A p l) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨hne, hbest⟩
        have hl_mem : l ∈ initJobs S hmb A j := hbest ▸ lexMax_mem _ hne _
        rcases (mem_initJobs_iff S hmb A j l).mp hl_mem with h1 | h2
        · exact Finset.mem_image.mpr ⟨S.leftIdx j, Finset.mem_univ _, h1⟩
        · exact Finset.mem_image.mpr ⟨S.rightIdx j, Finset.mem_univ _, h2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    pairwiseDisjoint := fun l₁ l₂ hne ↦ by
      classical
      dsimp only
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rcases (Finset.mem_filter.mp hj₁).2 with ⟨hne₁, hbest₁⟩
      rcases (Finset.mem_filter.mp hj₂).2 with ⟨hne₂, hbest₂⟩
      exact hne (hbest₁.symm.trans hbest₂)
  }

/-- Membership characterization of the final job sets returned by `assignMechanism`. -/
theorem mem_assignMechanism_sets_iff {n k b m : ℕ} (S : PartitionSystem (Fin n) k b)
    (hmb : m ≤ b) (A : Fin m → WeightMatrix n) (l : Fin m) (j : Fin n) :
    j ∈ ((assignMechanism S hmb).assign A).sets l ↔
      ∃ hne : (initJobs S hmb A j).Nonempty, bestJob S hmb A j hne = l := by
  classical
  simp [assignMechanism]

/-- The canonical `\textsc{Assign}_k` mechanism using `canonicalPartitionSystem`. -/
noncomputable def assignMech {n k b m : ℕ} (hk_pos : 0 < k) (hmk : m * k ≤ n) (hk_even : 2 ∣ k)
    (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) : AssignmentMechanism n m k :=
  assignMechanism (canonicalPartitionSystem hk_pos hk_even hkb hb_le) (by
    have hmul : k * m ≤ k * b := by linarith
    exact le_of_mul_le_mul_left hmul hk_pos)

/-- Impartiality of `assignMechanism` (first part of Lemma 5.2). -/
theorem assignMechanism_isImpartial {n k b m : ℕ} (S : PartitionSystem (Fin n) k b)
    (hmb : m ≤ b) : (assignMechanism S hmb).IsImpartial := by
  rw [AssignmentMechanism.isImpartial_iff]
  intro A A' j hA l
  have htuple_eq : ∀ p : Fin k, j ∈ S.cand p →
      assignTuple S hmb A p = assignTuple S hmb A' p := by
    intro p hjp
    unfold assignTuple
    congr 1
    refine lexMax_congr _ _ fun v _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    exact modifiedScore_congr_of_agreesExcept S (hA l') hjp (ofLex v l')
  have hinit_eq : initJobs S hmb A j = initJobs S hmb A' j := by
    ext l'
    rw [mem_initJobs_iff, mem_initJobs_iff,
      htuple_eq (S.leftIdx j) (S.mem_cand_leftIdx j),
      htuple_eq (S.rightIdx j) (S.mem_cand_rightIdx j)]
  have hscore_eq : ∀ l' : Fin m, agentScore (A l') j = agentScore (A' l') j :=
    fun l' ↦ agentScore_eq_of_agreesExcept (hA l')
  simp only [mem_assignMechanism_sets_iff]
  constructor
  · rintro ⟨hne, hbest⟩
    have hne' : (initJobs S hmb A' j).Nonempty := hinit_eq ▸ hne
    refine ⟨hne', ?_⟩
    rw [← hbest]
    unfold bestJob
    refine eq_lexMax_of_forall_le ?_ ?_ |>.symm
    · rw [← hinit_eq]; exact lexMax_mem _ hne _
    · intro l' hl'
      rw [← hinit_eq] at hl'
      rw [← hscore_eq l', ← hscore_eq (lexMax (initJobs S hmb A j) hne _)]
      exact le_lexMax _ hne (fun l'' ↦ agentScore (A l'') j) hl'
  · rintro ⟨hne', hbest'⟩
    have hne : (initJobs S hmb A j).Nonempty := hinit_eq.symm ▸ hne'
    refine ⟨hne, ?_⟩
    rw [← hbest']
    unfold bestJob
    refine eq_lexMax_of_forall_le ?_ ?_ |>.symm
    · rw [hinit_eq]; exact lexMax_mem _ hne' _
    · intro l' hl'
      rw [hinit_eq] at hl'
      rw [hscore_eq l', hscore_eq (lexMax (initJobs S hmb A' j) hne' _)]
      exact le_lexMax _ hne' (fun l'' ↦ agentScore (A' l'') j) hl'

/-- Equation (11): for every agent `j` and every job
`\ell_0`, the sum of modified scores of the partial assignments in `l(j)` and `r(j)` dominates
`\sigma(j; A_{\ell_0})`. -/
theorem agentScore_le_sum_assignTuple_pair {n k b m : ℕ} (S : PartitionSystem (Fin n) k b)
    (hmb : m ≤ b) (A : Fin m → WeightMatrix n) (j : Fin n) (l₀ : Fin m) :
    agentScore (A l₀) j ≤
      (∑ l : Fin m, modifiedScore S (A l) (S.leftIdx j) (assignTuple S hmb A (S.leftIdx j) l)) +
        (∑ l : Fin m,
          modifiedScore S (A l) (S.rightIdx j) (assignTuple S hmb A (S.rightIdx j) l)) := by
  rw [← modifiedScore_left_add_right S (A l₀) j]
  exact add_le_add
    (modifiedScore_le_sum_assignTuple S hmb A (S.leftIdx j) l₀ (S.mem_cand_leftIdx j))
    (modifiedScore_le_sum_assignTuple S hmb A (S.rightIdx j) l₀ (S.mem_cand_rightIdx j))

/-- Equation (12): twice the score of `assignMechanism`
is at least the total modified score across all jobs and all `k` partitions. -/
theorem sum_modifiedScore_assignTuple_le_two_mul_score {n k b m : ℕ}
    (S : PartitionSystem (Fin n) k b) (hmb : m ≤ b) (A : Fin m → WeightMatrix n) :
    ∑ l : Fin m, ∑ p : Fin k, modifiedScore S (A l) p (assignTuple S hmb A p l) ≤
      2 * assignScore A ((assignMechanism S hmb).assign A) := by
  classical
  -- Step 1: For each job l, ∑_p modifiedScore(x_l^p) ≤ ∑_{j : l ∈ initJobs j} score(j; A_l)
  have hjob_bound : ∀ l : Fin m,
      ∑ p : Fin k, modifiedScore S (A l) p (assignTuple S hmb A p l) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ∈ initJobs S hmb A j), agentScore (A l) j := by
    intro l
    let X_l := Finset.univ.filter fun j : Fin n ↦ l ∈ initJobs S hmb A j
    let P_L : Finset (Fin k) :=
      Finset.univ.filter fun p : Fin k ↦ p = S.leftIdx (assignTuple S hmb A p l)
    let P_R : Finset (Fin k) :=
      Finset.univ.filter fun p : Fin k ↦ p = S.rightIdx (assignTuple S hmb A p l)
    have hdisj : Disjoint P_L P_R := by
      rw [Finset.disjoint_left]
      intro p hpL hpR
      exact S.leftIdx_ne_rightIdx (assignTuple S hmb A p l)
        ((Finset.mem_filter.mp hpL).2.symm.trans (Finset.mem_filter.mp hpR).2)
    have hunion : P_L ∪ P_R = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P_L, P_R]
      exact (S.mem_cand_iff_eq_leftIdx_or_rightIdx _ p).mp (assignTuple_mem_cand S hmb A p l)
    have himg_sub : ∀ P : Finset (Fin k),
        P.image (fun p ↦ assignTuple S hmb A p l) ⊆ X_l := fun P j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨p, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (S.mem_cand_iff_eq_leftIdx_or_rightIdx _ p).mp
        (assignTuple_mem_cand S hmb A p l) with h1 | h2
      · exact (mem_initJobs_iff S hmb A _ l).mpr (Or.inl (h1 ▸ rfl))
      · exact (mem_initJobs_iff S hmb A _ l).mpr (Or.inr (h2 ▸ rfl))
    have hL : ∑ p ∈ P_L, modifiedScore S (A l) p (assignTuple S hmb A p l) ≤
        ∑ j ∈ X_l, modifiedScore S (A l) (S.leftIdx j) j := by
      have heq : ∑ p ∈ P_L, modifiedScore S (A l) p (assignTuple S hmb A p l) =
          ∑ p ∈ P_L, modifiedScore S (A l) (S.leftIdx (assignTuple S hmb A p l))
            (assignTuple S hmb A p l) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2]
      rw [heq]
      have hinj : Set.InjOn (fun p ↦ assignTuple S hmb A p l) (P_L : Set (Fin k)) := by
        intro p₁ hp₁ p₂ hp₂ hcand
        dsimp only at hcand
        have h1 : p₁ = S.leftIdx (assignTuple S hmb A p₁ l) := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂ = S.leftIdx (assignTuple S hmb A p₂ l) := (Finset.mem_filter.mp hp₂).2
        rw [h1, h2, hcand]
      rw [← Finset.sum_image (f := fun j ↦ modifiedScore S (A l) (S.leftIdx j) j) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (himg_sub P_L)
        fun j _ _ ↦ modifiedScore_nonneg S (A l) (S.leftIdx j) j
    have hR : ∑ p ∈ P_R, modifiedScore S (A l) p (assignTuple S hmb A p l) ≤
        ∑ j ∈ X_l, modifiedScore S (A l) (S.rightIdx j) j := by
      have heq : ∑ p ∈ P_R, modifiedScore S (A l) p (assignTuple S hmb A p l) =
          ∑ p ∈ P_R, modifiedScore S (A l) (S.rightIdx (assignTuple S hmb A p l))
            (assignTuple S hmb A p l) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2]
      rw [heq]
      have hinj : Set.InjOn (fun p ↦ assignTuple S hmb A p l) (P_R : Set (Fin k)) := by
        intro p₁ hp₁ p₂ hp₂ hcand
        dsimp only at hcand
        have h1 : p₁ = S.rightIdx (assignTuple S hmb A p₁ l) := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂ = S.rightIdx (assignTuple S hmb A p₂ l) := (Finset.mem_filter.mp hp₂).2
        rw [h1, h2, hcand]
      rw [← Finset.sum_image (f := fun j ↦ modifiedScore S (A l) (S.rightIdx j) j) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (himg_sub P_R)
        fun j _ _ ↦ modifiedScore_nonneg S (A l) (S.rightIdx j) j
    calc
      ∑ p : Fin k, modifiedScore S (A l) p (assignTuple S hmb A p l)
          = ∑ p ∈ P_L ∪ P_R, modifiedScore S (A l) p (assignTuple S hmb A p l) := by rw [hunion]
      _ = (∑ p ∈ P_L, modifiedScore S (A l) p (assignTuple S hmb A p l)) +
            (∑ p ∈ P_R, modifiedScore S (A l) p (assignTuple S hmb A p l)) :=
              Finset.sum_union hdisj
      _ ≤ (∑ j ∈ X_l, modifiedScore S (A l) (S.leftIdx j) j) +
            (∑ j ∈ X_l, modifiedScore S (A l) (S.rightIdx j) j) := add_le_add hL hR
      _ = ∑ j ∈ X_l, (modifiedScore S (A l) (S.leftIdx j) j +
            modifiedScore S (A l) (S.rightIdx j) j) := (Finset.sum_add_distrib).symm
      _ = ∑ j ∈ X_l, agentScore (A l) j :=
            Finset.sum_congr rfl fun j _ ↦ modifiedScore_left_add_right S (A l) j
  -- Step 2: Swap sums over l and j and bound ∑_{l ∈ L(j)} score(j; A_l) by 2 * best score
  let Z : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (initJobs S hmb A j).Nonempty
  have hswap :
      ∑ l : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ∈ initJobs S hmb A j),
        agentScore (A l) j =
      ∑ j ∈ Z, ∑ l ∈ initJobs S hmb A j, agentScore (A l) j := by
    calc
      ∑ l : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ∈ initJobs S hmb A j),
          agentScore (A l) j
          = ∑ l : Fin m, ∑ j : Fin n,
              if l ∈ initJobs S hmb A j then agentScore (A l) j else 0 :=
                Finset.sum_congr rfl fun l _ ↦ Finset.sum_filter _ _
      _ = ∑ j : Fin n, ∑ l : Fin m,
            if l ∈ initJobs S hmb A j then agentScore (A l) j else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ l ∈ initJobs S hmb A j, agentScore (A l) j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← Finset.sum_filter]
              congr 1
              ext l
              simp
      _ = ∑ j ∈ Z, ∑ l ∈ initJobs S hmb A j, agentScore (A l) j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Z) fun j _ hjZ ↦ ?_
            have hemp : initJobs S hmb A j = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
                hjZ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
            rw [hemp, Finset.sum_empty]
  -- Step 3: Express assignScore as ∑_{j ∈ Z} score(j; A_{best(j)})
  have hassign_eq :
      assignScore A ((assignMechanism S hmb).assign A) =
        ∑ j ∈ Z, if hne : (initJobs S hmb A j).Nonempty then
          agentScore (A (bestJob S hmb A j hne)) j else 0 := by
    rw [assignScore_eq_sum]
    calc
      ∑ l : Fin m, score (A l) (((assignMechanism S hmb).assign A).sets l)
          = ∑ l : Fin m, ∑ j ∈ ((assignMechanism S hmb).assign A).sets l, agentScore (A l) j :=
              Finset.sum_congr rfl fun l _ ↦ score_eq_sum_agentScore _ _
      _ = ∑ l : Fin m, ∑ j : Fin n,
            if j ∈ ((assignMechanism S hmb).assign A).sets l then agentScore (A l) j else 0 :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [← Finset.sum_filter]
                congr 1
                ext j
                simp
      _ = ∑ j : Fin n, ∑ l : Fin m,
            if j ∈ ((assignMechanism S hmb).assign A).sets l then agentScore (A l) j else 0 :=
              Finset.sum_comm
      _ = ∑ j : Fin n, if hne : (initJobs S hmb A j).Nonempty then
            agentScore (A (bestJob S hmb A j hne)) j else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hne : (initJobs S hmb A j).Nonempty
              · rw [dite_eq_left_of_eq_true (eq_true hne)]
                rw [Finset.sum_eq_single (bestJob S hmb A j hne)]
                · have hmem : j ∈ ((assignMechanism S hmb).assign A).sets (bestJob S hmb A j hne) :=
                    (mem_assignMechanism_sets_iff S hmb A _ j).mpr ⟨hne, rfl⟩
                  simp [hmem]
                · intro l _ hlne
                  have hnot : j ∉ ((assignMechanism S hmb).assign A).sets l := by
                    rw [mem_assignMechanism_sets_iff]
                    rintro ⟨_, hbest⟩
                    exact hlne hbest.symm
                  simp [hnot]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [dite_eq_right_of_eq_false (eq_false hne)]
                refine Finset.sum_eq_zero fun l _ ↦ ?_
                have hnot : j ∉ ((assignMechanism S hmb).assign A).sets l := by
                  rw [mem_assignMechanism_sets_iff]
                  rintro ⟨hne', _⟩
                  exact hne hne'
                simp [hnot]
      _ = ∑ j ∈ Z, if hne : (initJobs S hmb A j).Nonempty then
            agentScore (A (bestJob S hmb A j hne)) j else 0 := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Z) fun j _ hjZ ↦ ?_
              have hnot : ¬ (initJobs S hmb A j).Nonempty := fun hne ↦
                hjZ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              simp [hnot]
  -- Combine Steps 1, 2, 3
  calc
    ∑ l : Fin m, ∑ p : Fin k, modifiedScore S (A l) p (assignTuple S hmb A p l)
        ≤ ∑ l : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ l ∈ initJobs S hmb A j),
            agentScore (A l) j := Finset.sum_le_sum fun l _ ↦ hjob_bound l
    _ = ∑ j ∈ Z, ∑ l ∈ initJobs S hmb A j, agentScore (A l) j := hswap
    _ ≤ ∑ j ∈ Z, 2 * (if hne : (initJobs S hmb A j).Nonempty then
          agentScore (A (bestJob S hmb A j hne)) j else 0) := by
          refine Finset.sum_le_sum fun j hjZ ↦ ?_
          have hne : (initJobs S hmb A j).Nonempty := (Finset.mem_filter.mp hjZ).2
          rw [dite_eq_left_of_eq_true (eq_true hne)]
          have hcard2 : ((initJobs S hmb A j).card : ℝ) ≤ 2 := by
            exact_mod_cast card_initJobs_le_two S hmb A j
          have hmax_le : ∑ l ∈ initJobs S hmb A j, agentScore (A l) j ≤
              ((initJobs S hmb A j).card : ℝ) * agentScore (A (bestJob S hmb A j hne)) j := by
            calc
              ∑ l ∈ initJobs S hmb A j, agentScore (A l) j
                  ≤ ∑ _l ∈ initJobs S hmb A j, agentScore (A (bestJob S hmb A j hne)) j :=
                    Finset.sum_le_sum fun l hl ↦
                      val_le_val_lexMax (initJobs S hmb A j) hne
                        (fun l' ↦ agentScore (A l') j) hl
              _ = ((initJobs S hmb A j).card : ℝ) * agentScore (A (bestJob S hmb A j hne)) j := by
                    rw [Finset.sum_const, nsmul_eq_mul]
          exact hmax_le.trans (mul_le_mul_of_nonneg_right hcard2 (agentScore_nonneg _ _))
    _ = 2 * ∑ j ∈ Z, if hne : (initJobs S hmb A j).Nonempty then
          agentScore (A (bestJob S hmb A j hne)) j else 0 := (Finset.mul_sum _ _ _).symm
    _ = 2 * assignScore A ((assignMechanism S hmb).assign A) := by rw [hassign_eq]

/-- Approximation ratio `1 / (2 * b)` of `assignMechanism` (second part of Lemma 5.2). -/
theorem assignMechanism_isAlphaOptimal {n k b m : ℕ} (S : PartitionSystem (Fin n) k b)
    (hb : 0 < b) (hmb : m ≤ b) :
    (assignMechanism S hmb).IsAlphaOptimal (1 / (2 * (b : ℝ))) := by
  classical
  rw [AssignmentMechanism.isAlphaOptimal_iff]
  intro A
  let X := optAssign k A
  let U : Finset (Fin n) := Finset.univ.biUnion X.sets
  -- For each j ∈ U, pick its unique assigned job jobOf j
  have hex_job : ∀ j ∈ U, ∃ l : Fin m, j ∈ X.sets l := fun j hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨l, -, hjl⟩
    exact ⟨l, hjl⟩
  -- Handle m = 0 separately so job does not need 0 < m
  by_cases hm0 : m = 0
  · subst hm0
    have hopt0 : optAssignScore k A = 0 := by
      rw [← assignScore_optAssign k A, assignScore_eq_sum]
      simp
    rw [hopt0, mul_zero]
    exact assignScore_nonneg A _
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let job : Fin n → Fin m := fun j ↦
      if hj : j ∈ U then (hex_job j hj).choose else ⟨0, hm_pos⟩
    have hjob_mem : ∀ j (hj : j ∈ U), j ∈ X.sets (job j) := fun j hj ↦ by
      simp only [job, hj, ↓reduceDIte]
      exact (hex_job j hj).choose_spec
    have hjob_unique : ∀ j l, j ∈ X.sets l → job j = l := fun j l hjl ↦ by
      have hjU : j ∈ U := Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hjl⟩
      have h1 : j ∈ X.sets (job j) := hjob_mem j hjU
      by_contra hne
      exact Finset.disjoint_left.mp (X.pairwiseDisjoint hne) h1 hjl
    have hscore_U : ∑ j ∈ U, agentScore (A (job j)) j = optAssignScore k A := by
      rw [← assignScore_optAssign k A, assignScore_eq_sum]
      change ∑ j ∈ Finset.univ.biUnion X.sets, agentScore (A (job j)) j =
        ∑ l : Fin m, score (A l) (X.sets l)
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [score_eq_sum_agentScore]
        exact Finset.sum_congr rfl fun j hjl ↦ by rw [hjob_unique j l hjl]
      · intro l₁ _ l₂ _ hne
        exact X.pairwiseDisjoint hne
    obtain ⟨f, hdisj, hunion, hindep⟩ := S.exists_independent_partition U
    have hunion' : Finset.univ.biUnion f = U := by
      ext x; rw [← hunion]; simp
    have hpart : ∀ t : Fin b,
        ∑ j ∈ f t, agentScore (A (job j)) j ≤
          2 * assignScore A ((assignMechanism S hmb).assign A) := by
      intro t
      let Q := (f t).biUnion fun j ↦ ({S.leftIdx j, S.rightIdx j} : Finset (Fin k))
      have hpair_disj : Set.PairwiseDisjoint (f t : Set (Fin n))
          (fun j ↦ ({S.leftIdx j, S.rightIdx j} : Finset (Fin k))) := by
        intro u hu v hv huv
        rw [Function.onFun, Finset.disjoint_left]
        intro p hpu hpv
        have hu_cand : u ∈ S.cand p := (S.mem_cand_iff_eq_leftIdx_or_rightIdx u p).mpr (by
          simpa using hpu)
        have hv_cand : v ∈ S.cand p := (S.mem_cand_iff_eq_leftIdx_or_rightIdx v p).mpr (by
          simpa using hpv)
        exact hindep t u hu v hv huv p hu_cand hv_cand
      let g : Fin k → ℝ := fun p ↦
        ∑ l : Fin m, modifiedScore S (A l) p (assignTuple S hmb A p l)
      have hg_nonneg : ∀ p : Fin k, 0 ≤ g p := fun p ↦
        Finset.sum_nonneg fun l _ ↦ modifiedScore_nonneg S (A l) p _
      have hsum_Q : ∑ p ∈ Q, g p = ∑ j ∈ f t, (g (S.leftIdx j) + g (S.rightIdx j)) := by
        rw [Finset.sum_biUnion hpair_disj]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_pair (S.leftIdx_ne_rightIdx j)
      calc
        ∑ j ∈ f t, agentScore (A (job j)) j
            ≤ ∑ j ∈ f t, (g (S.leftIdx j) + g (S.rightIdx j)) :=
              Finset.sum_le_sum fun j _ ↦ agentScore_le_sum_assignTuple_pair S hmb A j (job j)
        _ = ∑ p ∈ Q, g p := hsum_Q.symm
        _ ≤ ∑ p : Fin k, g p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q) fun p _ _ ↦ hg_nonneg p
        _ = ∑ l : Fin m, ∑ p : Fin k, modifiedScore S (A l) p (assignTuple S hmb A p l) :=
              Finset.sum_comm
        _ ≤ 2 * assignScore A ((assignMechanism S hmb).assign A) :=
              sum_modifiedScore_assignTuple_le_two_mul_score S hmb A
    have hsum_parts : ∑ t : Fin b, ∑ j ∈ f t, agentScore (A (job j)) j = optAssignScore k A := by
      rw [← hscore_U, ← hunion', Finset.sum_biUnion]
      intro t₁ _ t₂ _ hne
      exact hdisj hne
    have hmul : optAssignScore k A ≤
        (2 * (b : ℝ)) * assignScore A ((assignMechanism S hmb).assign A) := by
      calc
        optAssignScore k A
            = ∑ t : Fin b, ∑ j ∈ f t, agentScore (A (job j)) j := hsum_parts.symm
        _ ≤ ∑ _t : Fin b, (2 * assignScore A ((assignMechanism S hmb).assign A)) :=
              Finset.sum_le_sum fun t _ ↦ hpart t
        _ = (b : ℝ) * (2 * assignScore A ((assignMechanism S hmb).assign A)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (2 * (b : ℝ)) * assignScore A ((assignMechanism S hmb).assign A) := by ring
    have h2b_pos : (0 : ℝ) < 2 * (b : ℝ) := by
      have hb_real : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      linarith
    rw [one_div, inv_mul_le_iff₀ h2b_pos]
    exact hmul

/-- **Lemma 5.2:** Under `k < n`, `m * k ≤ n`, `2 ∣ k`,
`k * b = 2 * n`, and `b ≤ k / 2`, `\textsc{Assign}_k` is an impartial and `(1 / (2b))`-optimal
`(n, m, k)`-assignment mechanism. -/
theorem lemma_bound_nice_assignment {n m k b : ℕ} (hk_pos : 0 < k) (hkn : k < n)
    (hmk : m * k ≤ n) (hk_even : 2 ∣ k) (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) :
    (assignMech hk_pos hmk hk_even hkb hb_le).IsImpartial ∧
      (assignMech hk_pos hmk hk_even hkb hb_le).IsAlphaOptimal (1 / (2 * (b : ℝ))) := by
  have hb_pos : 0 < b := by
    have hmul : k * 2 < k * b := by omega
    have h2b : 2 < b := lt_of_mul_lt_mul_left hmul (Nat.zero_le k)
    omega
  exact ⟨assignMechanism_isImpartial _ _, assignMechanism_isAlphaOptimal _ hb_pos _⟩

/-! ### Algorithm 4 (`Gen^AS`) and Lemma 5.3 (`lem:bounds-nice-not-nice-n-k-assignment`) -/

/-- Restrict a feasible assignment on `Fin n'` with capacity `k'` to `Fin n` with capacity `k`
for `k' ≤ k` and `n ≤ n'`. -/
def restrictAssignment {n n' m k k' : ℕ} (hk'k : k' ≤ k) (hnn' : n ≤ n')
    (X : FeasibleAssignment n' m k') : FeasibleAssignment n m k where
  sets l := restrictAgents hnn' (X.sets l)
  card_le l := (card_restrictAgents_le hnn' _).trans ((X.card_le l).trans hk'k)
  pairwiseDisjoint l₁ l₂ hne := by
    dsimp only
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact Finset.disjoint_left.mp (X.pairwiseDisjoint hne)
      ((mem_restrictAgents_iff hnn' _ j).mp hj₁)
      ((mem_restrictAgents_iff hnn' _ j).mp hj₂)

/-- **Algorithm 4:** extend an `(n', m, k')`-assignment
mechanism `alg` to an `(n, m, k)`-assignment mechanism
`\textsc{Gen}^{\mathrm{AS}}_{\mathrm{Alg}, k}` for `k' ≤ k` and `n ≤ n'` by zero-padding each
job matrix and restricting to `Fin n`. -/
def genAssignmentMechanism {n n' m k k' : ℕ} (hk'k : k' ≤ k) (hnn' : n ≤ n')
    (alg : AssignmentMechanism n' m k') : AssignmentMechanism n m k where
  assign A := restrictAssignment hk'k hnn' (alg.assign fun l ↦ padWeightMatrix n' (A l))

/-- **Lemma 5.3:** If `alg` is an impartial
and `\tilde{\alpha}`-optimal `(\tilde{n}, m, \tilde{k})`-assignment mechanism with
`0 < \tilde{k} ≤ k`, `n ≤ \tilde{n}`, and `0 ≤ \tilde{\alpha}`, then
`\textsc{Gen}^{\mathrm{AS}}_{\mathrm{Alg}, k}` is an impartial and
`(\tilde{k} / k) \tilde{\alpha}`-optimal `(n, m, k)`-assignment mechanism. -/
theorem lemma_bounds_extension_assignment {n' m k' k n : ℕ} (hk'_pos : 0 < k') (hk'k : k' ≤ k)
    (hnn' : n ≤ n') {α' : ℝ} (hα' : 0 ≤ α')
    (alg : AssignmentMechanism n' m k') (himp : alg.IsImpartial) (hopt : alg.IsAlphaOptimal α') :
    (genAssignmentMechanism hk'k hnn' alg).IsImpartial ∧
      (genAssignmentMechanism hk'k hnn' alg).IsAlphaOptimal (((k' : ℝ) / (k : ℝ)) * α') := by
  constructor
  · rw [AssignmentMechanism.isImpartial_iff]
    intro A A' i hA l
    simp only [genAssignmentMechanism, restrictAssignment, mem_restrictAgents_iff]
    exact (AssignmentMechanism.isImpartial_iff alg).mp himp
      (fun l' ↦ padWeightMatrix n' (A l')) (fun l' ↦ padWeightMatrix n' (A' l'))
      (Fin.castLE hnn' i) (fun l' ↦ agreesExcept_padWeightMatrix hnn' (hA l')) l
  · rw [AssignmentMechanism.isAlphaOptimal_iff]
    intro A
    let X := optAssign k A
    -- For each job l, extract Y_l ⊆ X.sets l with #Y_l ≤ k' and k' * score(X_l) ≤ k * score(Y_l)
    have hex_sub : ∀ l : Fin m, ∃ Y : Finset (Fin n),
        Y ⊆ X.sets l ∧ Y.card ≤ k' ∧
          (k' : ℝ) * score (A l) (X.sets l) ≤ (k : ℝ) * score (A l) Y := by
      intro l
      by_cases hle : (X.sets l).card ≤ k'
      · refine ⟨X.sets l, Finset.Subset.refl _, hle, ?_⟩
        have hk'_le_k : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'k
        exact mul_le_mul_of_nonneg_right hk'_le_k (score_nonneg _ _)
      · have hk'_le_card : k' ≤ (X.sets l).card := Nat.le_of_not_ge hle
        obtain ⟨Y, hYsub, hYcard, havg⟩ :=
          exists_subset_card_mul_sum_ge hk'_pos hk'_le_card (agentScore (A l))
        rw [← score_eq_sum_agentScore, ← score_eq_sum_agentScore] at havg
        refine ⟨Y, hYsub, le_of_eq hYcard, havg.trans ?_⟩
        have hcard_le_k : ((X.sets l).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast X.card_le l
        exact mul_le_mul_of_nonneg_right hcard_le_k (score_nonneg _ _)
    -- Lift the resulting family Y into a feasible assignment on Fin n' with capacity k'
    let Y' : FeasibleAssignment n' m k' := {
      sets := fun l ↦ (hex_sub l).choose.image (Fin.castLE hnn')
      card_le := fun l ↦ by
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective hnn')]
        exact (hex_sub l).choose_spec.2.1
      pairwiseDisjoint := fun l₁ l₂ hne ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨j₂, hj₂, heq⟩
        have h12 : j₂ = j₁ := Fin.castLE_injective hnn' heq
        exact Finset.disjoint_left.mp (X.pairwiseDisjoint hne)
          ((hex_sub l₁).choose_spec.1 hj₁) ((hex_sub l₂).choose_spec.1 (h12 ▸ hj₂))
    }
    let Apad : Fin m → WeightMatrix n' := fun l ↦ padWeightMatrix n' (A l)
    have hY'_score : assignScore Apad Y' = ∑ l : Fin m, score (A l) (hex_sub l).choose := by
      rw [assignScore_eq_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [score_eq_sum_agentScore, score_eq_sum_agentScore,
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hnn' h)]
      exact Finset.sum_congr rfl fun j _ ↦ agentScore_padWeightMatrix_castLE hnn' (A l) j
    have hmul_sum : (k' : ℝ) * optAssignScore k A ≤ (k : ℝ) * optAssignScore k' Apad := by
      calc
        (k' : ℝ) * optAssignScore k A
            = (k' : ℝ) * assignScore A X := by rw [assignScore_optAssign]
        _ = ∑ l : Fin m, (k' : ℝ) * score (A l) (X.sets l) := by
              rw [assignScore_eq_sum, Finset.mul_sum]
        _ ≤ ∑ l : Fin m, (k : ℝ) * score (A l) (hex_sub l).choose :=
              Finset.sum_le_sum fun l _ ↦ (hex_sub l).choose_spec.2.2
        _ = (k : ℝ) * assignScore Apad Y' := by rw [← Finset.mul_sum, hY'_score]
        _ ≤ (k : ℝ) * optAssignScore k' Apad := by
              gcongr
              exact assignScore_le_optAssignScore Apad Y'
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le hk'_pos hk'k
    have hopt_ratio : ((k' : ℝ) / (k : ℝ)) * optAssignScore k A ≤ optAssignScore k' Apad := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      linarith
    have halg := (AssignmentMechanism.isAlphaOptimal_iff alg α').mp hopt Apad
    have hgen_score : assignScore A ((genAssignmentMechanism hk'k hnn' alg).assign A) =
        assignScore Apad (alg.assign Apad) := by
      rw [assignScore_eq_sum, assignScore_eq_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact score_restrictAgents_eq_score_pad hnn' (A l) ((alg.assign Apad).sets l)
    rw [hgen_score]
    calc
      ((k' : ℝ) / (k : ℝ)) * α' * optAssignScore k A
          = α' * (((k' : ℝ) / (k : ℝ)) * optAssignScore k A) := by ring
      _ ≤ α' * optAssignScore k' Apad := by gcongr
      _ ≤ assignScore Apad (alg.assign Apad) := halg

/-! ### Theorem 5.1 (`thm:assignment`) -/

/-- **Theorem 5.1:** For `1 < k < n`, `m * k ≤ n`, and
`k - k \bmod 2 \ge 2\sqrt{n}`, there exists an impartial `(n, m, k)`-assignment mechanism that is
`\alpha`-optimal with
`\alpha = (k - k \bmod 2) / (2k \lceil 2n / (k - k \bmod 2) \rceil)`. -/
theorem theorem_assignment {n m k : ℕ} (hk_gt : 1 < k) (hkn : k < n) (hmk : m * k ≤ n)
    (hsqrt : 2 * Real.sqrt (n : ℝ) ≤ ((k - k % 2 : ℕ) : ℝ)) :
    ∃ f : AssignmentMechanism n m k,
      f.IsImpartial ∧
        f.IsAlphaOptimal
          (((k - k % 2 : ℕ) : ℝ) /
            (2 * (k : ℝ) * (Nat.ceil ((2 * (n : ℝ)) / ((k - k % 2 : ℕ) : ℝ)) : ℝ))) := by
  set k' := k - k % 2
  set b := Nat.ceil ((2 * (n : ℝ)) / (k' : ℝ))
  set n' := (k' / 2) * b
  obtain ⟨hk'_pos, hk'_le, hk'_lt_n', hn_le, hk'_even, hkb_eq, hb_le, hb_pos⟩ :=
    nice_params_of_sqrt hk_gt hkn hsqrt
  have hmk' : m * k' ≤ n' :=
    (Nat.mul_le_mul_left m hk'_le).trans (hmk.trans hn_le)
  let base := assignMech hk'_pos hmk' hk'_even hkb_eq hb_le
  obtain ⟨himp_base, hopt_base⟩ :=
    lemma_bound_nice_assignment hk'_pos hk'_lt_n' hmk' hk'_even hkb_eq hb_le
  have hα_nonneg : 0 ≤ (1 : ℝ) / (2 * (b : ℝ)) := by positivity
  obtain ⟨himp, hopt⟩ := lemma_bounds_extension_assignment hk'_pos hk'_le hn_le hα_nonneg
    base himp_base hopt_base
  refine ⟨genAssignmentMechanism hk'_le hn_le base, himp, ?_⟩
  have hα_eq :
      ((k' : ℝ) / (k : ℝ)) * (1 / (2 * (b : ℝ))) = (k' : ℝ) / (2 * (k : ℝ) * (b : ℝ)) := by
    ring
  rwa [hα_eq] at hopt

end Papers.arxiv_2310_14991
