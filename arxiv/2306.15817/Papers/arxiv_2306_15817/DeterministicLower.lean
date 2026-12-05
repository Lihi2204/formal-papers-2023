module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Oblivious Lower Bound for `(n, p)`-NOE

This module proves Subsection 3.2 (`main.tex:228-254`) of Yu and Zhan (`arXiv:2306.15817`)
under standard Lean axioms:

* `time_ge_of_det_oblivious_npNOE`: every deterministic oblivious layered branching program
  computing `(n, p)`-NOE (for `n > 1` and prime `p ∣ n`) queries all `n` coordinates (`n ≤ T`).
* `det_oblivious_lower_bound_npNOE` (Lemma 3.3, `main.tex:229-253`): every deterministic
  oblivious layered branching program of space `S` and time `T` computing `(n, p)`-NOE
  satisfies `n³ / (128 p) ≤ T² (S + log₂ T)`.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### Subsection 3.2: Deterministic Oblivious Lower Bound -/

private theorem card_filter_le_mul_of_fiber_le {q₀ n S m r : ℕ}
    (A : Finset (Fin q₀)) (hA : A.card = r)
    (heavy : Finset (Fin q₀ → Fin n))
    (hfiber : ∀ cB : (Finset.univ \ A : Finset (Fin q₀)) → Fin n,
      (Finset.univ.filter fun cA : A → Fin n ↦
        (fun j : Fin q₀ ↦
          if hj : j ∈ A then cA ⟨j, hj⟩
          else cB ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩) ∈ heavy).card ≤
        2 ^ S * (n - m) ^ r) :
    heavy.card ≤ 2 ^ S * (n - m) ^ r * n ^ (q₀ - r) := by
  let B : Finset (Fin q₀) := Finset.univ \ A
  let merge : (A → Fin n) → (B → Fin n) → (Fin q₀ → Fin n) := fun cA cB j ↦
    if hj : j ∈ A then cA ⟨j, hj⟩ else cB ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let e : ((A → Fin n) × (B → Fin n)) ≃ (Fin q₀ → Fin n) :=
    { toFun := fun p ↦ merge p.1 p.2
      invFun := fun c ↦ (fun j ↦ c j.1, fun j ↦ c j.1)
      left_inv := fun ⟨cA, cB⟩ ↦ Prod.ext
        (funext fun j ↦ dite_eq_left j.2)
        (funext fun j ↦ dite_eq_right (Finset.mem_sdiff.mp j.2).2)
      right_inv := fun c ↦ funext fun j ↦ by
        by_cases hj : j ∈ A
        · exact dite_eq_left hj
        · exact dite_eq_right hj }
  have hcard_eq : heavy.card =
      ∑ cB : B → Fin n, (Finset.univ.filter fun cA : A → Fin n ↦ merge cA cB ∈ heavy).card := by
    have h1 : heavy.card =
        (Finset.univ.filter fun p : (A → Fin n) × (B → Fin n) ↦ merge p.1 p.2 ∈ heavy).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr
        (Equiv.subtypeEquiv e.symm fun c ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change c ∈ heavy ↔ e (e.symm c) ∈ heavy
          rw [e.apply_symm_apply])
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun cB _ ↦ ?_
    rw [Finset.card_filter]
  have hB_card : B.card = q₀ - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, hA]
  rw [hcard_eq]
  calc (∑ cB : B → Fin n, (Finset.univ.filter fun cA : A → Fin n ↦ merge cA cB ∈ heavy).card)
      ≤ ∑ _cB : B → Fin n, 2 ^ S * (n - m) ^ r := Finset.sum_le_sum fun cB _ ↦ hfiber cB
    _ = Fintype.card (B → Fin n) * (2 ^ S * (n - m) ^ r) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 2 ^ S * (n - m) ^ r * n ^ (q₀ - r) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hB_card, mul_comm]

/-- Extract `r` pairwise disjoint subsets of size `p` from any `Finset α` of cardinality at
least `r * p`. -/
private theorem exists_disjoint_parts_of_card_ge {α : Type*} {A : Finset α}
    (p : ℕ) :
    ∀ (r : ℕ), r * p ≤ A.card →
      ∃ parts : Fin r → Finset α,
        (∀ i, parts i ⊆ A) ∧
        (∀ i, (parts i).card = p) ∧
        Pairwise (fun i j ↦ Disjoint (parts i) (parts j))
  | 0, _ => ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | r + 1, hcard => by
    classical
    have hp_le : p ≤ A.card := by
      have : 1 * p ≤ (r + 1) * p := Nat.mul_le_mul_right p (Nat.le_add_left 1 r)
      omega
    obtain ⟨P₀, hP₀_sub, hP₀_card⟩ := Finset.exists_subset_card_eq hp_le
    have hrem : r * p ≤ (A \ P₀).card := by
      rw [Finset.card_sdiff_of_subset hP₀_sub, hP₀_card]
      have : (r + 1) * p = r * p + p := by ring
      omega
    obtain ⟨rest, hrest_sub, hrest_card, hrest_disj⟩ :=
      exists_disjoint_parts_of_card_ge p r hrem
    refine ⟨Fin.cons P₀ rest, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hP₀_sub (fun j ↦ (hrest_sub j).trans Finset.sdiff_subset) i
    · intro i
      exact Fin.cases hP₀_card hrest_card i
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
          exact (Finset.disjoint_sdiff.mono_right (hrest_sub j))
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          exact (Finset.disjoint_sdiff.mono_right (hrest_sub i)).symm
        | succ j =>
          exact hrest_disj (fun h ↦ hij (congrArg Fin.succ h))

/-- Adversarial stage-avoiding partition construction (Steps 1–3 of Lemma 3.3,
`main.tex:233-240`): given `ℓ` query sets `Q : Fin ℓ → Finset (Fin n)` each of size `≤ b`,
if `ℓ * r * p + b ≤ n` and `p ∣ n` (`0 < p`), there exists a partition of `Fin n` into
`q₀ = n / p` pairwise disjoint parts `parts : Fin q₀ → Finset (Fin n)` of size `p` such that
for every stage `k : Fin ℓ`, there is a set `avoid k : Finset (Fin q₀)` of cardinality `r`
whose parts are all disjoint from `Q k`. -/
private theorem exists_adversarial_partition {n p b ℓ r : ℕ} (hp : 0 < p) (hdvd : p ∣ n)
    (Q : Fin ℓ → Finset (Fin n)) (hQ : ∀ k, (Q k).card ≤ b) (hfit : ℓ * r * p + b ≤ n) :
    ∃ (parts : Fin (n / p) → Finset (Fin n)) (avoid : Fin ℓ → Finset (Fin (n / p))),
      (∀ j, (parts j).card = p) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (parts j₁) (parts j₂)) ∧
      (∀ i : Fin n, ∃ j : Fin (n / p), i ∈ parts j) ∧
      (∀ k : Fin ℓ, (avoid k).card = r ∧ ∀ j ∈ avoid k, Disjoint (parts j) (Q k)) := by
  -- Step 2: inductively choose `m * r` pairwise disjoint parts of size `p` for the first `m`
  -- stages.
  have hstep2 : ∀ (m : ℕ) (hm : m ≤ ℓ),
      ∃ stageParts : Fin (m * r) → Finset (Fin n),
        (∀ j, (stageParts j).card = p) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (stageParts j₁) (stageParts j₂)) ∧
        (∀ (k : ℕ) (hk : k < m) (s : Fin r),
          Disjoint (stageParts ⟨k * r + s.val, by
            have : (k + 1) * r ≤ m * r := Nat.mul_le_mul_right r hk
            have : (k + 1) * r = k * r + r := by ring
            omega⟩) (Q ⟨k, lt_of_lt_of_le hk hm⟩)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun j ↦ (j.cast (Nat.zero_mul r)).elim0,
        fun j ↦ (j.cast (Nat.zero_mul r)).elim0,
        fun j ↦ (j.cast (Nat.zero_mul r)).elim0,
        fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨prev, hprev_card, hprev_disj, hprev_avoid⟩ := ih (Nat.le_of_succ_le hm)
      let used : Finset (Fin n) := Finset.univ.biUnion prev
      have hused_card : used.card = m * r * p := by
        dsimp [used]
        rw [Finset.card_biUnion (fun i _ j _ h ↦ hprev_disj h)]
        simp [hprev_card, mul_assoc]
      let avail : Finset (Fin n) := Finset.univ \ (used ∪ Q ⟨m, hm⟩)
      have havail : r * p ≤ avail.card := by
        have hunion : (used ∪ Q ⟨m, hm⟩).card ≤ m * r * p + b := by
          refine (Finset.card_union_le _ _).trans ?_
          rw [hused_card]
          exact Nat.add_le_add_left (hQ ⟨m, hm⟩) _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        have hmr : (m + 1) * r * p ≤ ℓ * r * p :=
          Nat.mul_le_mul_right p (Nat.mul_le_mul_right r hm)
        have hexp : (m + 1) * r * p = m * r * p + r * p := by ring
        omega
      obtain ⟨fresh, hfresh_sub, hfresh_card, hfresh_disj⟩ :=
        exists_disjoint_parts_of_card_ge p r havail
      let next : Fin ((m + 1) * r) → Finset (Fin n) := fun j ↦
        if hj : j.val < m * r then prev ⟨j.val, hj⟩
        else fresh ⟨j.val - m * r, by
          have h1 := j.isLt
          have h2 : (m + 1) * r = m * r + r := by ring
          omega⟩
      have hfresh_disj_prev : ∀ (a : Fin (m * r)) (s : Fin r), Disjoint (prev a) (fresh s) := by
        intro a s
        refine Finset.disjoint_left.mpr fun x hxa hxs ↦ ?_
        have hmem := Finset.mem_sdiff.mp (hfresh_sub s hxs)
        exact hmem.2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hxa⟩))
      have hfresh_disj_Q : ∀ s : Fin r, Disjoint (fresh s) (Q ⟨m, hm⟩) := by
        intro s
        refine Finset.disjoint_left.mpr fun x hxs hxq ↦ ?_
        exact (Finset.mem_sdiff.mp (hfresh_sub s hxs)).2 (Finset.mem_union_right _ hxq)
      refine ⟨next, ?_, ?_, ?_⟩
      · intro j
        dsimp only [next]
        split_ifs with hj
        · exact hprev_card _
        · exact hfresh_card _
      · intro j₁ j₂ hne
        dsimp only [next]
        split_ifs with h1 h2 h2
        · exact hprev_disj (i := ⟨j₁.val, h1⟩) (j := ⟨j₂.val, h2⟩)
            fun h ↦ hne (Fin.ext (congrArg (fun x : Fin (m * r) ↦ x.val) h))
        · exact hfresh_disj_prev _ _
        · exact (hfresh_disj_prev _ _).symm
        · refine hfresh_disj (i := ⟨j₁.val - m * r, _⟩) (j := ⟨j₂.val - m * r, _⟩)
            fun h ↦ hne (Fin.ext ?_)
          have hv : j₁.val - m * r = j₂.val - m * r := congrArg Fin.val h
          omega
      · intro k hk s
        dsimp only [next]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
        · have hjlt : k * r + s.val < m * r := by
            have : (k + 1) * r ≤ m * r := Nat.mul_le_mul_right r hlt
            have : (k + 1) * r = k * r + r := by ring
            omega
          rw [dite_eq_left hjlt]
          exact hprev_avoid k hlt s
        · subst hkeq
          have hjge : ¬(k * r + s.val < k * r) := by omega
          rw [dite_eq_right hjge]
          have hsf : (⟨k * r + s.val - k * r, by
              have h1 : (k + 1) * r = k * r + r := by ring
              have := s.isLt; omega⟩ : Fin r) = s := by ext; dsimp; omega
          rw [hsf]
          exact hfresh_disj_Q s
  obtain ⟨sp, hsp_card, hsp_disj, hsp_avoid⟩ := hstep2 ℓ le_rfl
  -- Step 3: partition the remaining `n - ℓ * r * p` elements into `(n / p - ℓ * r)` parts of size
  -- `p`.
  let q₀ : ℕ := n / p
  have hqp : q₀ * p = n := Nat.div_mul_cancel hdvd
  have hℓr_le : ℓ * r ≤ q₀ := by
    refine (Nat.le_div_iff_mul_le hp).mpr (by omega)
  let usedAll : Finset (Fin n) := Finset.univ.biUnion sp
  have husedAll_card : usedAll.card = ℓ * r * p := by
    dsimp [usedAll]
    rw [Finset.card_biUnion (fun i _ j _ h ↦ hsp_disj h)]
    simp [hsp_card, mul_assoc]
  let remSet : Finset (Fin n) := Finset.univ \ usedAll
  have hrem_card : (q₀ - ℓ * r) * p ≤ remSet.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      husedAll_card, Nat.sub_mul, hqp]
  obtain ⟨tail, htail_sub, htail_card, htail_disj⟩ :=
    exists_disjoint_parts_of_card_ge p (q₀ - ℓ * r) hrem_card
  let parts : Fin q₀ → Finset (Fin n) := fun j ↦
    if hj : j.val < ℓ * r then sp ⟨j.val, hj⟩
    else tail ⟨j.val - ℓ * r, by have := j.isLt; omega⟩
  have hparts_card : ∀ j, (parts j).card = p := by
    intro j; dsimp only [parts]; split_ifs <;> [exact hsp_card _; exact htail_card _]
  have hparts_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (parts j₁) (parts j₂)) := by
    have hsp_tail : ∀ a b, Disjoint (sp a) (tail b) := fun a b ↦
      Finset.disjoint_left.mpr fun x hxa hxb ↦
        (Finset.mem_sdiff.mp (htail_sub b hxb)).2
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hxa⟩)
    intro j₁ j₂ hne
    dsimp only [parts]
    split_ifs with h1 h2 h2
    · exact hsp_disj (i := ⟨j₁.val, h1⟩) (j := ⟨j₂.val, h2⟩)
        fun h ↦ hne (Fin.ext (congrArg (fun x : Fin (ℓ * r) ↦ x.val) h))
    · exact hsp_tail _ _
    · exact (hsp_tail _ _).symm
    · refine htail_disj (i := ⟨j₁.val - ℓ * r, _⟩) (j := ⟨j₂.val - ℓ * r, _⟩)
        fun h ↦ hne (Fin.ext ?_)
      have hv : j₁.val - ℓ * r = j₂.val - ℓ * r := congrArg Fin.val h
      omega
  have hparts_cover : ∀ i : Fin n, ∃ j : Fin q₀, i ∈ parts j := by
    have hunion_eq : Finset.univ.biUnion parts = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_biUnion (fun a _ b _ h ↦ hparts_disj h)]
      simp [hparts_card, hqp]
    intro i
    have hi : i ∈ Finset.univ.biUnion parts := by rw [hunion_eq]; exact Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let avoid : Fin ℓ → Finset (Fin q₀) := fun k ↦
    Finset.univ.image fun s : Fin r ↦
      ⟨k.val * r + s.val, by
        have : (k.val + 1) * r ≤ ℓ * r := Nat.mul_le_mul_right r k.isLt
        have : (k.val + 1) * r = k.val * r + r := by ring
        omega⟩
  refine ⟨parts, avoid, hparts_card, hparts_disj, hparts_cover, fun k ↦ ⟨?_, ?_⟩⟩
  · dsimp only [avoid]
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin r
    · intro s₁ s₂ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨s, _, rfl⟩
    have hjlt : k.val * r + s.val < ℓ * r := by
      have : (k.val + 1) * r ≤ ℓ * r := Nat.mul_le_mul_right r k.isLt
      have : (k.val + 1) * r = k.val * r + r := by ring
      omega
    dsimp only [parts]
    rw [dite_eq_left hjlt]
    exact hsp_avoid k.val k.isLt s

/-- Every deterministic oblivious branching program solving `(n, p)`-NOE (with `n > 1` and
prime `p ∣ n`) must query all `n` input coordinates, hence satisfies `n ≤ T`. -/
theorem time_ge_of_det_oblivious_npNOE {n p S T : ℕ} (hn : 1 < n) (hp : p.Prime) (hdvd : p ∣ n)
    (P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n))
    (hTS : P.HasTimeSpace S T) (hobl : P.IsOblivious)
    (hcomp : P.ComputesSet (npNonOccurringElements p)) :
    n ≤ T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  suffices hPt : n ≤ P.time from hPt.trans (P.hasTimeSpace_iff.mp hTS).1
  by_contra! hlt
  let queried : Finset (Fin n) := Finset.univ.image (P.obliviousQuery hobl)
  have hq_lt : queried.card < n :=
    Finset.card_image_le.trans_lt (by simpa [Fintype.card_fin] using hlt)
  have hex : ∃ i₀ : Fin n, i₀ ∉ queried := by
    by_contra! hall
    have heq : queried = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ, Fintype.card_fin] at hq_lt
    exact lt_irrefl n hq_lt
  obtain ⟨i₀, hi₀⟩ := hex
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨1, hn⟩
  have hc01 : c₀ ≠ c₁ := by intro h; have := congrArg Fin.val h; dsimp [c₀, c₁] at this; omega
  let X : Fin n → Fin n := fun _ ↦ c₀
  let X' : Fin n → Fin n := Function.update X i₀ c₁
  have hagree : ∀ t : Fin P.time,
      X (P.obliviousQuery hobl t) = X' (P.obliviousQuery hobl t) := by
    intro t
    have hne : P.obliviousQuery hobl t ≠ i₀ := fun heq ↦
      hi₀ (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t))
    simp [X', Function.update_of_ne hne]
  have hcomp' := P.computesSet_iff.mp hcomp
  have hout_eq : npNonOccurringElements p X = npNonOccurringElements p X' := by
    rw [← hcomp' X, ← hcomp' X']
    exact P.pathOutputs_congr_of_isOblivious hobl hagree
  -- On `X`, `c₀` occurs `n` times (`p ∣ n`) and every other `c` occurs `0` times, so `c₁ ∈ NOE(X)`.
  have hX_prom : AllCountsMultipleOf p X := by
    rw [allCountsMultipleOf_iff]
    intro c
    by_cases hc : c = c₀
    · subst hc
      have hcnt : occurrenceCount X c₀ = n := by
        rw [← card_filter_eq_occurrenceCount]; simp [X]
      rw [hcnt]; exact hdvd
    · have hcnt : occurrenceCount X c = 0 := by
        rw [← card_filter_eq_occurrenceCount]; simp [X, Ne.symm hc]
      rw [hcnt]; exact dvd_zero p
  have hc₁_mem : c₁ ∈ npNonOccurringElements p X := by
    rw [npNonOccurringElements_of_allCountsMultipleOf hX_prom, mem_nonOccurringElements_iff]
    intro _; exact hc01
  -- On `X'`, `c₁` occurs exactly once (`¬ p ∣ 1`), so `NOE(X') = ∅`.
  have hX'_not : ¬AllCountsMultipleOf p X' := by
    intro h
    have hc1_cnt : occurrenceCount X' c₁ = 1 := by
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ X' i = c₁) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, X']
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [X, hc01, hi]
      rw [← card_filter_eq_occurrenceCount, hfilt, Finset.card_singleton]
    have hd1 := (allCountsMultipleOf_iff.mp h) c₁
    rw [hc1_cnt] at hd1
    exact hp.not_dvd_one hd1
  rw [hout_eq, npNonOccurringElements_of_not_allCountsMultipleOf hX'_not] at hc₁_mem
  exact Finset.notMem_empty c₁ hc₁_mem

/-- **Lemma 3.3 (Deterministic Oblivious Lower Bound, `main.tex:229-253`).**
Any deterministic oblivious layered branching program with space `S` and time `T` that
correctly computes `(n, p)`-NOE (for `n > 1` and prime `p ∣ n`) satisfies
`T² (S + log₂ T) ≥ n³ / (128 p)`. -/
theorem det_oblivious_lower_bound_npNOE {n p S T : ℕ} (hn : 1 < n) (hp : p.Prime) (hdvd : p ∣ n)
    (P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n))
    (hTS : P.HasTimeSpace S T) (hobl : P.IsOblivious)
    (hcomp : P.ComputesSet (npNonOccurringElements p)) :
    (n : ℝ) ^ 3 / (128 * (p : ℝ)) ≤ (T : ℝ) ^ 2 * ((S : ℝ) + Real.logb 2 (T : ℝ)) := by
  have hTn : n ≤ T := time_ge_of_det_oblivious_npNOE hn hp hdvd P hTS hobl hcomp
  have hT2 : 2 ≤ T := (Nat.succ_le_of_lt hn).trans hTn
  have hlogT_ge1 : (1 : ℝ) ≤ Real.logb 2 (T : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (T : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hT2)
  have hSlog_ge1 : (1 : ℝ) ≤ (S : ℝ) + Real.logb 2 (T : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) S]
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpn : p ≤ n := Nat.le_of_dvd (by omega) hdvd
  -- Case 1: `p = n` (immediate from `T ≥ n`).
  by_cases hpeq : p = n
  · subst hpeq
    have hTr : (p : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTn
    calc (p : ℝ) ^ 3 / (128 * (p : ℝ))
        = (p : ℝ) ^ 2 / 128 := by field_simp [hp_pos_r.ne']
      _ ≤ (p : ℝ) ^ 2 * 1 := by nlinarith [sq_nonneg (p : ℝ)]
      _ ≤ (T : ℝ) ^ 2 * ((S : ℝ) + Real.logb 2 (T : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ hp_pos_r.le hTr 2) hSlog_ge1 zero_le_one (sq_nonneg _)
  -- Case 2: `n² < 16 T p` (so `T > n² / (16 p)` and `T ≥ n` gives `T² ≥ n³ / (16 p)`).
  · by_cases hlargeT : n ^ 2 < 16 * T * p
    · have hlt_r : (n : ℝ) ^ 2 ≤ 16 * (T : ℝ) * (p : ℝ) := by exact_mod_cast hlargeT.le
      have hT_lb : (n : ℝ) ^ 2 / (16 * (p : ℝ)) ≤ (T : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hTr : (n : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTn
      calc (n : ℝ) ^ 3 / (128 * (p : ℝ))
          ≤ (n : ℝ) ^ 3 / (16 * (p : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity)
              (by positivity)]; nlinarith [pow_pos (show (0:ℝ) < n by positivity) 3]
        _ = ((n : ℝ) ^ 2 / (16 * (p : ℝ))) * (n : ℝ) := by ring
        _ ≤ (T : ℝ) * (T : ℝ) :=
            mul_le_mul hT_lb hTr (Nat.cast_nonneg n) (Nat.cast_nonneg T)
        _ = (T : ℝ) ^ 2 * 1 := by ring
        _ ≤ (T : ℝ) ^ 2 * ((S : ℝ) + Real.logb 2 (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hSlog_ge1 (sq_nonneg _)
    -- Case 3 (main adversarial argument): `p < n` (so `n ≥ 2p ≥ 4`) and `16 T p ≤ n²`.
    · push Not at hlargeT
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let q₀ : ℕ := n / p
      have hq₀_ge2 : 2 ≤ q₀ := by
        have hqp : q₀ * p = n := Nat.div_mul_cancel hdvd
        by_contra hlt2
        have hqle : q₀ ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with h0 | h1
        · rw [h0, zero_mul] at hqp; omega
        · rw [h1, one_mul] at hqp; exact hpeq hqp
      have hn4 : 4 ≤ n := by
        have hqp : q₀ * p = n := Nat.div_mul_cancel hdvd
        have := hp.two_le
        nlinarith
      let b : ℕ := n / 2
      have hb2 : 2 ≤ b := by dsimp [b]; omega
      have hb_pos : 0 < b := by omega
      let ℓ : ℕ := (T + b - 1) / b
      have hℓ_cover : T ≤ ℓ * b := by
        have hdm := Nat.div_add_mod (T + b - 1) b
        have hmod : (T + b - 1) % b < b := Nat.mod_lt _ hb_pos
        dsimp [ℓ]
        have : b * ((T + b - 1) / b) = (T + b - 1) / b * b := mul_comm _ _
        omega
      have hℓ_ge2 : 2 ≤ ℓ := by
        by_contra! hlt2
        have : ℓ ≤ 1 := by omega
        have : T ≤ b := hℓ_cover.trans (by nlinarith)
        dsimp [b] at this
        omega
      have hℓ_le_T : ℓ ≤ T := by
        refine (Nat.div_le_iff_le_mul_add_pred hb_pos).mpr ?_
        have : 2 * T ≤ b * T := Nat.mul_le_mul_right T hb2
        omega
      have hℓ_upper : ℓ * n ≤ 4 * T := by
        have h1 : ℓ * b ≤ T + b := by
          have hdm := Nat.div_mul_le_self (T + b - 1) b
          dsimp [ℓ]; omega
        have h2n5b : 2 * n ≤ 5 * b := by dsimp [b]; omega
        have h2bT : 2 * b ≤ T := by dsimp [b]; omega
        have h4 : 4 * (ℓ * n) ≤ 16 * T := by
          calc 4 * (ℓ * n) = 2 * ℓ * (2 * n) := by ring
            _ ≤ 2 * ℓ * (5 * b) := Nat.mul_le_mul_left _ h2n5b
            _ = 10 * (ℓ * b) := by ring
            _ ≤ 10 * (T + b) := Nat.mul_le_mul_left 10 h1
            _ ≤ 16 * T := by omega
        omega
      let r : ℕ := n / (2 * ℓ * p)
      have h2ℓp_pos : 0 < 2 * ℓ * p :=
        Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hp.pos
      have h2ℓp_le : 2 * ℓ * p ≤ n / 2 := by
        have hmul : (2 * ℓ * p) * n ≤ (n / 2) * n + (n - 1) := by
          have h1 : (2 * ℓ * p) * n = 2 * (ℓ * n) * p := by ring
          have h2 : 2 * (ℓ * n) * p ≤ 2 * (4 * T) * p :=
            Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hℓ_upper)
          have h3 : 2 * (4 * T) * p * 2 = 16 * T * p := by ring
          have h4 : 2 * (4 * T) * p ≤ n * n / 2 := by
            refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
            rw [h3, ← sq]; exact hlargeT
          have h5 : n * n / 2 ≤ (n / 2) * n + (n - 1) := by
            have hhalf : n ≤ 2 * (n / 2) + 1 := by omega
            have hm := Nat.mul_le_mul_right n hhalf
            have hexp : (2 * (n / 2) + 1) * n = 2 * ((n / 2) * n) + n := by ring
            omega
          omega
        by_contra! hgt
        have hge : (n / 2 + 1) * n ≤ (2 * ℓ * p) * n := Nat.mul_le_mul_right n hgt
        have hexp : (n / 2 + 1) * n = (n / 2) * n + n := by ring
        omega
      have hr_ge1 : 1 ≤ r := (Nat.le_div_iff_mul_le h2ℓp_pos).mpr (by omega)
      have hr_lb : (n : ℝ) ^ 2 / (16 * (T : ℝ) * (p : ℝ)) ≤ (r : ℝ) := by
        have hr_mul : n ≤ (2 * r) * (2 * ℓ * p) := by
          have hdm := Nat.div_add_mod n (2 * ℓ * p)
          have hmod : n % (2 * ℓ * p) < 2 * ℓ * p := Nat.mod_lt _ h2ℓp_pos
          have hrm : (2 * ℓ * p) * r ≤ (2 * ℓ * p) * r := le_rfl
          have he1 : (2 * r) * (2 * ℓ * p) = (2 * ℓ * p) * r + (2 * ℓ * p) * r := by ring
          have he2 : 2 * ℓ * p ≤ (2 * ℓ * p) * r := Nat.le_mul_of_pos_right _ hr_ge1
          have hdm' : (2 * ℓ * p) * r + n % (2 * ℓ * p) = n := hdm
          omega
        have hmul_T : n * n ≤ 16 * r * T * p := by
          calc n * n ≤ ((2 * r) * (2 * ℓ * p)) * n := Nat.mul_le_mul_right n hr_mul
            _ = 4 * r * (ℓ * n) * p := by ring
            _ ≤ 4 * r * (4 * T) * p :=
                Nat.mul_le_mul_right p (Nat.mul_le_mul_left (4 * r) hℓ_upper)
            _ = 16 * r * T * p := by ring
        have hT_pos_r : (0 : ℝ) < (T : ℝ) := by positivity
        rw [div_le_iff₀ (by positivity)]
        have hcast : ((n * n : ℕ) : ℝ) ≤ ((16 * r * T * p : ℕ) : ℝ) := by exact_mod_cast hmul_T
        push_cast at hcast
        nlinarith
      have hfit : ℓ * r * p + b ≤ n := by
        have h1 : r * (2 * ℓ * p) ≤ n := Nat.div_mul_le_self n (2 * ℓ * p)
        have he : r * (2 * ℓ * p) = 2 * (ℓ * r * p) := by ring
        dsimp [b]
        omega
      -- Obtain the adversarial partition `parts : Fin q₀ → Finset (Fin n)`.
      let Q : Fin ℓ → Finset (Fin n) := fun k ↦
        P.stageQuerySet hobl (P.stageStart b k.val) (P.stageLen b k.val)
      have hQ_le : ∀ k : Fin ℓ, (Q k).card ≤ b := fun k ↦
        (P.card_stageQuerySet_le hobl _ _).trans (P.stageLen_le b k.val)
      obtain ⟨parts, avoid, hparts_card, hparts_disj, hparts_cover, havoid⟩ :=
        exists_adversarial_partition hp.pos hdvd Q hQ_le hfit
      -- Map each index `i : Fin n` to its unique part `partOf i : Fin q₀`.
      let partOf : Fin n → Fin q₀ := fun i ↦ (hparts_cover i).choose
      have hmem_partOf : ∀ i : Fin n, i ∈ parts (partOf i) := fun i ↦ (hparts_cover i).choose_spec
      have hpartOf_eq : ∀ {i : Fin n} {j : Fin q₀}, i ∈ parts j → partOf i = j := by
        intro i j hij
        by_contra hne
        exact Finset.disjoint_left.mp (hparts_disj hne) (hmem_partOf i) hij
      -- Adversarial input family `inp c : Fin n → Fin n` parameterized by `c : Fin q₀ → Fin n`.
      let inp : (Fin q₀ → Fin n) → (Fin n → Fin n) := fun c i ↦ c (partOf i)
      have hinp_prom : ∀ c : Fin q₀ → Fin n, AllCountsMultipleOf p (inp c) := by
        intro c
        rw [allCountsMultipleOf_iff]
        intro y
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ inp c i = y) =
            (Finset.univ.filter fun j : Fin q₀ ↦ c j = y).biUnion parts := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, inp]
          constructor
          · intro hy; exact ⟨partOf i, hy, hmem_partOf i⟩
          · rintro ⟨j, hy, hij⟩; rw [hpartOf_eq hij]; exact hy
        rw [← card_filter_eq_occurrenceCount, hfilt,
          Finset.card_biUnion (fun a _ b _ h ↦ hparts_disj h)]
        simp [hparts_card, dvd_mul_left]
      -- Output threshold `m = ⌈n / (2 ℓ)⌉ = (n + 2 ℓ - 1) / (2 ℓ)`.
      have h2ℓ_pos : 0 < 2 * ℓ := by omega
      let m : ℕ := (n + 2 * ℓ - 1) / (2 * ℓ)
      have hm_lb : (n : ℝ) / (2 * (ℓ : ℝ)) ≤ (m : ℝ) := by
        have hmul : n ≤ m * (2 * ℓ) := by
          have hdm : (2 * ℓ) * m + (n + 2 * ℓ - 1) % (2 * ℓ) = n + 2 * ℓ - 1 :=
            Nat.div_add_mod (n + 2 * ℓ - 1) (2 * ℓ)
          have hmod : (n + 2 * ℓ - 1) % (2 * ℓ) < 2 * ℓ := Nat.mod_lt _ h2ℓ_pos
          have hmc : m * (2 * ℓ) = (2 * ℓ) * m := mul_comm _ _
          omega
        have hℓ_pos_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
        rw [div_le_iff₀ (by positivity)]
        exact_mod_cast hmul
      have hm_le_n : m ≤ n := by
        refine (Nat.div_le_iff_le_mul_add_pred h2ℓ_pos).mpr ?_
        have h1 : 2 * n ≤ (2 * ℓ) * n := Nat.mul_le_mul_right n (by omega)
        have h2 : 2 * ℓ ≤ n := by have := hp.two_le; nlinarith
        omega
      have hm_pos : 1 ≤ m := (Nat.le_div_iff_mul_le h2ℓ_pos).mpr (by omega)
      have hTS' := P.hasTimeSpace_iff.mp hTS
      have hcomp' := P.computesSet_iff.mp hcomp
      -- Every `c : Fin q₀ → Fin n` must have at least one stage `k` emitting `≥ m` elements.
      let stgOut : Fin ℓ → (Fin q₀ → Fin n) → Finset (Fin n) := fun k c ↦
        P.stageOutputs (inp c) (P.stageStart b k.val) (P.stageLen b k.val)
          (P.stageStart_add_stageLen_le b k.val)
      have hex_stage_per_c : ∀ c : Fin q₀ → Fin n, ∃ k : Fin ℓ, m ≤ (stgOut k c).card := by
        intro c
        by_contra! hsmall
        have hnoe_card : n - n / p ≤ (P.pathOutputs (inp c)).card := by
          rw [hcomp' (inp c), npNonOccurringElements_of_allCountsMultipleOf (hinp_prom c)]
          exact sub_div_le_card_nonOccurringElements hp.pos (hinp_prom c).allCountsZeroOrGe
        have hhalf : n ≤ 2 * (n - n / p) := by
          have : n / p ≤ n / 2 := Nat.div_le_div_left hp.two_le (by norm_num)
          omega
        have hsum := P.card_pathOutputs_le_sum_stages (inp c) hb_pos (hTS'.1.trans hℓ_cover)
        have hsum_le : (∑ k : Fin ℓ, (stgOut k c).card) ≤ ℓ * (m - 1) := by
          calc (∑ k : Fin ℓ, (stgOut k c).card)
              ≤ ∑ _k : Fin ℓ, (m - 1) :=
                Finset.sum_le_sum fun k _ ↦ Nat.le_sub_one_of_lt (hsmall k)
            _ = ℓ * (m - 1) := by simp
        have hm1_mul : (m - 1) * (2 * ℓ) < n := by
          have h1 : m * (2 * ℓ) ≤ n + 2 * ℓ - 1 := by
            have hd := Nat.div_mul_le_self (n + 2 * ℓ - 1) (2 * ℓ)
            have hc : (n + 2 * ℓ - 1) / (2 * ℓ) * (2 * ℓ) = m * (2 * ℓ) := rfl
            omega
          have h2 : (m - 1) * (2 * ℓ) + 2 * ℓ = m * (2 * ℓ) := by
            calc (m - 1) * (2 * ℓ) + 2 * ℓ = (m - 1 + 1) * (2 * ℓ) := by ring
              _ = m * (2 * ℓ) := by congr 1; omega
          omega
        have htot : 2 * (P.pathOutputs (inp c)).card < n := by
          have h1 : (P.pathOutputs (inp c)).card ≤ ℓ * (m - 1) := hsum.trans hsum_le
          have h2 : 2 * (ℓ * (m - 1)) = (m - 1) * (2 * ℓ) := by ring
          omega
        omega
      -- Pigeonhole over `k : Fin ℓ`: some stage `k` succeeds on at least `n ^ q₀ / ℓ` inputs `c`.
      let heavy : Fin ℓ → Finset (Fin q₀ → Fin n) := fun k ↦
        Finset.univ.filter fun c ↦ m ≤ (stgOut k c).card
      have hex_heavy_k : ∃ k : Fin ℓ, n ^ q₀ ≤ ℓ * (heavy k).card := by
        by_contra! hall
        have hcov : (Finset.univ : Finset (Fin q₀ → Fin n)) ⊆ Finset.univ.biUnion heavy := by
          intro c _
          obtain ⟨k, hk⟩ := hex_stage_per_c c
          exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
            Finset.mem_filter.mpr ⟨Finset.mem_univ c, hk⟩⟩
        have hcard : n ^ q₀ ≤ ∑ k : Fin ℓ, (heavy k).card := by
          calc n ^ q₀ = (Finset.univ : Finset (Fin q₀ → Fin n)).card := by simp
            _ ≤ (Finset.univ.biUnion heavy).card := Finset.card_le_card hcov
            _ ≤ ∑ k : Fin ℓ, (heavy k).card := Finset.card_biUnion_le
        have hmul : ℓ * n ^ q₀ ≤ ∑ k : Fin ℓ, ℓ * (heavy k).card := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left ℓ hcard
        have hlt : (∑ k : Fin ℓ, ℓ * (heavy k).card) < ℓ * n ^ q₀ := by
          calc (∑ k : Fin ℓ, ℓ * (heavy k).card)
              < ∑ _k : Fin ℓ, n ^ q₀ :=
                Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
                  (fun k _ ↦ hall k)
            _ = ℓ * n ^ q₀ := by simp
        omega
      obtain ⟨k, hk_lb⟩ := hex_heavy_k
      -- Upper bound `(heavy k).card ≤ 2 ^ S * (n - m) ^ r * n ^ (q₀ - r)` by splitting `c` into
      -- its coordinates on `avoid k` (size `r`) and on `rest = univ \ avoid k` (size `q₀ - r`).
      let A : Finset (Fin q₀) := avoid k
      let B : Finset (Fin q₀) := Finset.univ \ A
      have hA_card : A.card = r := (havoid k).1
      have hB_card : B.card = q₀ - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
          Fintype.card_fin, hA_card]
      let merge : (A → Fin n) → (B → Fin n) → (Fin q₀ → Fin n) := fun cA cB j ↦
        if hj : j ∈ A then cA ⟨j, hj⟩ else cB ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let a0 : A → Fin n := fun _ ↦ ⟨0, by omega⟩
      let aLayer : Fin (P.time + 1) :=
        ⟨P.stageStart b k.val,
          Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (P.stageStart_add_stageLen_le b k.val))⟩
      -- For fixed `cB` and starting state `v`, stage outputs are independent of `cA`!
      have hstg_indep : ∀ (cA : A → Fin n) (cB : B → Fin n) (v : Fin (P.width aLayer)),
          P.stageOutputsFrom (inp (merge cA cB)) (P.stageStart b k.val) (P.stageLen b k.val)
            (P.stageStart_add_stageLen_le b k.val) v =
          P.stageOutputsFrom (inp (merge a0 cB)) (P.stageStart b k.val) (P.stageLen b k.val)
            (P.stageStart_add_stageLen_le b k.val) v := by
        intro cA cB v
        refine P.stageOutputsFrom_congr_of_isOblivious hobl _ _ _ v fun t h1 h2 ↦ ?_
        have hq_mem : P.obliviousQuery hobl t ∈ Q k :=
          P.obliviousQuery_mem_stageQuerySet hobl h1 h2
        have hnotA : partOf (P.obliviousQuery hobl t) ∉ A := by
          intro hinA
          exact Finset.disjoint_left.mp ((havoid k).2 _ hinA)
            (hmem_partOf (P.obliviousQuery hobl t)) hq_mem
        simp only [inp, merge, dite_eq_right hnotA]
      have hfiber_bound : ∀ cB : B → Fin n,
          (Finset.univ.filter fun cA : A → Fin n ↦ merge cA cB ∈ heavy k).card ≤
            2 ^ S * (n - m) ^ r := by
        intro cB
        let outOf : Fin (P.width aLayer) → Finset (Fin n) := fun v ↦
          P.stageOutputsFrom (inp (merge a0 cB)) (P.stageStart b k.val) (P.stageLen b k.val)
            (P.stageStart_add_stageLen_le b k.val) v
        let compat : Fin (P.width aLayer) → Finset (A → Fin n) := fun v ↦
          if m ≤ (outOf v).card then
            Fintype.piFinset fun _ : A ↦ Finset.univ \ outOf v
          else
            ∅
        have hsub : (Finset.univ.filter fun cA : A → Fin n ↦ merge cA cB ∈ heavy k) ⊆
            Finset.univ.biUnion compat := by
          intro cA hcA
          have hmem : m ≤ (stgOut k (merge cA cB)).card :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hcA).2).2
          let v := P.stateAt (inp (merge cA cB)) aLayer
          have hout_eq : stgOut k (merge cA cB) = outOf v := hstg_indep cA cB v
          rw [hout_eq] at hmem
          refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩
          dsimp only [compat]
          rw [ite_eq_left hmem, Fintype.mem_piFinset]
          intro j
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbad ↦ ?_⟩
          have hin_path : cA j ∈ P.pathOutputs (inp (merge cA cB)) :=
            P.stageOutputs_subset_pathOutputs (inp (merge cA cB)) _ _ _ (hout_eq.symm ▸ hbad)
          rw [hcomp' (inp (merge cA cB)),
            npNonOccurringElements_of_allCountsMultipleOf (hinp_prom _),
            mem_nonOccurringElements_iff] at hin_path
          obtain ⟨i, hi⟩ : (parts j.1).Nonempty :=
            Finset.card_pos.mp (by rw [hparts_card j.1]; exact hp.pos)
          have hval : inp (merge cA cB) i = cA j := by
            simp only [inp, hpartOf_eq hi, merge, j.2, ↓reduceDIte]
          exact hin_path i hval
        calc (Finset.univ.filter fun cA : A → Fin n ↦ merge cA cB ∈ heavy k).card
            ≤ (Finset.univ.biUnion compat).card := Finset.card_le_card hsub
          _ ≤ ∑ v : Fin (P.width aLayer), (compat v).card := Finset.card_biUnion_le
          _ ≤ ∑ _v : Fin (P.width aLayer), (n - m) ^ r := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              dsimp only [compat]
              split_ifs with hmv
              · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
                  Fintype.card_coe, hA_card,
                  Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin]
                exact Nat.pow_le_pow_left (Nat.sub_le_sub_left hmv n) r
              · exact Nat.zero_le _
          _ = P.width aLayer * (n - m) ^ r := by simp
          _ ≤ 2 ^ S * (n - m) ^ r := Nat.mul_le_mul_right _ (hTS'.2 aLayer)
      have hheavy_ub : (heavy k).card ≤ 2 ^ S * (n - m) ^ r * n ^ (q₀ - r) :=
        card_filter_le_mul_of_fiber_le A hA_card (heavy k) hfiber_bound
      -- Combine `1 / T ≤ 1 / ℓ ≤ 2 ^ S * (1 - m / n) ^ r ≤ 2 ^ S * exp(-m r / n)`!
      have hr_le_q₀ : r ≤ q₀ := by
        rw [← hA_card]
        exact (Finset.card_le_univ A).trans_eq (Fintype.card_fin q₀)
      have hprob_ineq : 1 / (T : ℝ) ≤ (2 : ℝ) ^ S * Real.exp (-((m : ℝ) * (r : ℝ) / (n : ℝ))) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hnq_pos : (0 : ℝ) < (n : ℝ) ^ q₀ := pow_pos hn_pos q₀
        have hℓ_pos_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
        have hT_pos_r : (0 : ℝ) < (T : ℝ) := by positivity
        have h1 : 1 / (T : ℝ) ≤ 1 / (ℓ : ℝ) :=
          one_div_le_one_div_of_le hℓ_pos_r (by exact_mod_cast hℓ_le_T)
        have h2 : 1 / (ℓ : ℝ) ≤ ((heavy k).card : ℝ) / (n : ℝ) ^ q₀ := by
          rw [div_le_div_iff₀ hℓ_pos_r hnq_pos, one_mul]
          have hc : ((n ^ q₀ : ℕ) : ℝ) ≤ ((ℓ * (heavy k).card : ℕ) : ℝ) :=
            by exact_mod_cast hk_lb
          simpa [mul_comm] using hc
        have h3 : ((heavy k).card : ℝ) / (n : ℝ) ^ q₀ ≤
            (2 : ℝ) ^ S * (1 - (m : ℝ) / (n : ℝ)) ^ r := by
          have hub_r : ((heavy k).card : ℝ) ≤
              (2 : ℝ) ^ S * ((n - m : ℕ) : ℝ) ^ r * (n : ℝ) ^ (q₀ - r) := by
            exact_mod_cast hheavy_ub
          have hsplit : (n : ℝ) ^ q₀ = (n : ℝ) ^ r * (n : ℝ) ^ (q₀ - r) := by
            rw [← pow_add, Nat.add_sub_of_le hr_le_q₀]
          have hsub_div : ((n - m : ℕ) : ℝ) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) := by
            rw [Nat.cast_sub hm_le_n, sub_div, div_self hn_pos.ne']
          calc ((heavy k).card : ℝ) / (n : ℝ) ^ q₀
              ≤ ((2 : ℝ) ^ S * ((n - m : ℕ) : ℝ) ^ r * (n : ℝ) ^ (q₀ - r)) /
                  ((n : ℝ) ^ r * (n : ℝ) ^ (q₀ - r)) := by
                rw [← hsplit]; exact div_le_div_of_nonneg_right hub_r hnq_pos.le
            _ = (2 : ℝ) ^ S * (((n - m : ℕ) : ℝ) / (n : ℝ)) ^ r := by
                have hnr_ne : (n : ℝ) ^ r ≠ 0 := (pow_pos hn_pos r).ne'
                have hnq_ne : (n : ℝ) ^ (q₀ - r) ≠ 0 := (pow_pos hn_pos _).ne'
                rw [div_pow]
                field_simp [hnr_ne, hnq_ne]
            _ = (2 : ℝ) ^ S * (1 - (m : ℝ) / (n : ℝ)) ^ r := by rw [hsub_div]
        have h4 : (1 - (m : ℝ) / (n : ℝ)) ^ r ≤ Real.exp (-((m : ℝ) * (r : ℝ) / (n : ℝ))) := by
          have hnn : 0 ≤ 1 - (m : ℝ) / (n : ℝ) := by
            rw [sub_nonneg, div_le_one hn_pos]
            exact_mod_cast hm_le_n
          have hexp : 1 - (m : ℝ) / (n : ℝ) ≤ Real.exp (-(m : ℝ) / (n : ℝ)) := by
            have h := Real.add_one_le_exp (-((m : ℝ) / (n : ℝ)))
            have hneg : -((m : ℝ) / (n : ℝ)) = -(m : ℝ) / (n : ℝ) := by ring
            rw [hneg] at h
            linarith
          calc (1 - (m : ℝ) / (n : ℝ)) ^ r
              ≤ (Real.exp (-(m : ℝ) / (n : ℝ))) ^ r := pow_le_pow_left₀ hnn hexp r
            _ = Real.exp ((r : ℝ) * (-(m : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ r).symm
            _ = Real.exp (-((m : ℝ) * (r : ℝ) / (n : ℝ))) := by congr 1; ring
        exact (h1.trans h2).trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
      -- Take logarithms: `m * r / n ≤ ln(T * 2^S) = (S + log₂ T) * ln 2 ≤ S + log₂ T`.
      have hexp_le : Real.exp ((m : ℝ) * (r : ℝ) / (n : ℝ)) ≤ (T : ℝ) * (2 : ℝ) ^ S := by
        have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
        have hexp_pos : 0 < Real.exp ((m : ℝ) * (r : ℝ) / (n : ℝ)) := Real.exp_pos _
        have hfac_nn : 0 ≤ (T : ℝ) * Real.exp ((m : ℝ) * (r : ℝ) / (n : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hprob_ineq hfac_nn
        have hlhs : (T : ℝ) * Real.exp ((m : ℝ) * (r : ℝ) / (n : ℝ)) * (1 / (T : ℝ)) =
            Real.exp ((m : ℝ) * (r : ℝ) / (n : ℝ)) := by field_simp [hT_pos.ne']
        have hrhs : (T : ℝ) * Real.exp ((m : ℝ) * (r : ℝ) / (n : ℝ)) *
            ((2 : ℝ) ^ S * Real.exp (-((m : ℝ) * (r : ℝ) / (n : ℝ)))) =
            (T : ℝ) * (2 : ℝ) ^ S := by
          set u := (m : ℝ) * (r : ℝ) / (n : ℝ)
          calc (T : ℝ) * Real.exp u * ((2 : ℝ) ^ S * Real.exp (-u))
              = (T : ℝ) * (2 : ℝ) ^ S * (Real.exp u * Real.exp (-u)) := by ring
            _ = (T : ℝ) * (2 : ℝ) ^ S * 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            _ = (T : ℝ) * (2 : ℝ) ^ S := mul_one _
        rw [hlhs, hrhs] at hmul
        exact hmul
      have hmr_le : (m : ℝ) * (r : ℝ) / (n : ℝ) ≤ (S : ℝ) + Real.logb 2 (T : ℝ) := by
        have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
        have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
        have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp, Real.log_mul hT_pos.ne' h2S_pos.ne', Real.log_pow] at hlog
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogT : Real.log (T : ℝ) = Real.logb 2 (T : ℝ) * Real.log 2 := by
          rw [Real.logb, div_mul_cancel₀ _ hlog2_pos.ne']
        rw [hlogT] at hlog
        have hsum_pos : 0 < (S : ℝ) + Real.logb 2 (T : ℝ) := by linarith
        nlinarith
      -- Finally `m ≥ n² / (8 T)` and `r ≥ n² / (16 T p)` give `m r / n ≥ n³ / (128 T² p)`.
      have hm_lb_T : (n : ℝ) ^ 2 / (8 * (T : ℝ)) ≤ (m : ℝ) := by
        have hℓ_pos_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
        have hT_pos_r : (0 : ℝ) < (T : ℝ) := by positivity
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
        have hℓ_r : (ℓ : ℝ) * (n : ℝ) ≤ 4 * (T : ℝ) := by exact_mod_cast hℓ_upper
        refine le_trans ?_ hm_lb
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hT_pos_r) (mul_pos (by norm_num) hℓ_pos_r)]
        nlinarith
      have hmr_lb : (n : ℝ) ^ 3 / (128 * (T : ℝ) ^ 2 * (p : ℝ)) ≤
          (m : ℝ) * (r : ℝ) / (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
        have heq : (n : ℝ) ^ 3 / (128 * (T : ℝ) ^ 2 * (p : ℝ)) =
            ((n : ℝ) ^ 2 / (8 * (T : ℝ))) * ((n : ℝ) ^ 2 / (16 * (T : ℝ) * (p : ℝ))) /
              (n : ℝ) := by
          have hn0 := hn_pos.ne'; have hT0 := hT_pos.ne'; have hp0 := hp_pos_r.ne'
          field_simp [hn0, hT0, hp0]; ring
        rw [heq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul hm_lb_T hr_lb (by positivity) (Nat.cast_nonneg m)) hn_pos.le
      have hT2_pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hmr_lb.trans hmr_le) hT2_pos.le
      have heq2 : (n : ℝ) ^ 3 / (128 * (p : ℝ)) =
          (T : ℝ) ^ 2 * ((n : ℝ) ^ 3 / (128 * (T : ℝ) ^ 2 * (p : ℝ))) := by
        have hT0 : (T : ℝ) ≠ 0 := by positivity
        have hp0 := hp_pos_r.ne'
        field_simp [hT0, hp0]
      exact heq2.trans_le hmul

end Papers.arxiv_2306_15817
