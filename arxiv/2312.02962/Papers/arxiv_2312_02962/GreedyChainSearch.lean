module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alitzel López Sánchez, Manuel Lafond,
   "Predicting Horizontal Gene Transfers with Perfect Transfer Networks", arXiv:2312.02962 (v1),
   https://arxiv.org/abs/2312.02962. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02962.GreedyCompletion

/-!
# Support-Chain Binary Search and Inner-Loop Execution for Algorithm 2

Implements support-chain extraction, monotone `τ`-chain binary search, and the step-counted
inner subdivision-transfer loop of Algorithm 2 for Alitzel López Sánchez
and Manuel Lafond, *Predicting Horizontal Gene Transfers with Perfect Transfer Networks*
(`arXiv:2312.02962v1`).

## Main declarations

- `Papers.arxiv_2312_02962.supportChainFrom`
- `Papers.arxiv_2312_02962.bsearchChain`
- `Papers.arxiv_2312_02962.GreedyState`, `Papers.arxiv_2312_02962.GreedyCompletionTrace`
- `Papers.arxiv_2312_02962.greedySingleStepExec`, `Papers.arxiv_2312_02962.greedyInnerLoopExec`
- `Papers.arxiv_2312_02962.greedyInnerLoopExec_spec`
-/
@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_02962

section SupportChainAndBinarySearch

/-- Follows minimum-indexed support out-neighbors from `u` for up to `fuel` steps until reaching a
sink of `D`. -/
noncomputable def supportChainFrom {m : ℕ} (D : Digraph (Fin m)) :
    ℕ → Fin m → List (Fin m)
  | 0, u => [u]
  | fuel + 1, u =>
    let outs := @Finset.filter (Fin m) (fun v ↦ D.Adj u v) (Classical.decPred _) Finset.univ
    if h : outs.Nonempty then
      u :: supportChainFrom D fuel (outs.min' h)
    else
      [u]

private lemma supportChainFrom_ne_nil {m : ℕ} (D : Digraph (Fin m)) (fuel : ℕ) (u : Fin m) :
    supportChainFrom D fuel u ≠ [] := by
  cases fuel with
  | zero => simp [supportChainFrom]
  | succ k =>
    dsimp only [supportChainFrom]
    split_ifs
    · simp
    · simp

private lemma supportChainFrom_head {m : ℕ} (D : Digraph (Fin m)) (fuel : ℕ) (u : Fin m) :
    (supportChainFrom D fuel u).head (supportChainFrom_ne_nil D fuel u) = u := by
  cases fuel with
  | zero => rfl
  | succ k =>
    dsimp only [supportChainFrom]
    split_ifs
    · rfl
    · rfl

private lemma supportChainFrom_adj_chain {m : ℕ} (D : Digraph (Fin m)) :
    ∀ (fuel : ℕ) (u : Fin m),
      List.IsChain D.Adj (supportChainFrom D fuel u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u
    simp [supportChainFrom]
  | succ k ih =>
    intro u
    dsimp only [supportChainFrom]
    set outs := @Finset.filter (Fin m) (fun v ↦ D.Adj u v) (Classical.decPred _) Finset.univ
    by_cases h : outs.Nonempty
    · rw [dite_eq_left h]
      have hmin_mem : outs.min' h ∈ outs := Finset.min'_mem outs h
      have hadj : D.Adj u (outs.min' h) :=
        (@Finset.mem_filter (Fin m) (fun v ↦ D.Adj u v) (Classical.decPred _)
          Finset.univ (outs.min' h)).mp hmin_mem |>.2
      have hsub := ih (outs.min' h)
      cases hch : supportChainFrom D k (outs.min' h) with
      | nil => exact (supportChainFrom_ne_nil D k (outs.min' h) hch).elim
      | cons w ws =>
        have hw_eq : w = outs.min' h := by
          have hh := supportChainFrom_head D k (outs.min' h)
          simp only [hch, List.head_cons] at hh
          exact hh
        rw [hw_eq] at hch ⊢
        rw [hch] at hsub
        exact List.IsChain.cons_cons hadj hsub
    · rw [dite_eq_right h]
      simp

private lemma isChain_reach_of_mem {α : Type*} {R : α → α → Prop} :
    ∀ {xs : List α} (_hch : List.IsChain R xs) (hne : xs ≠ []) {z : α},
      z ∈ xs → ReflTransGen R (xs.head hne) z := by
  intro xs hch
  induction hch with
  | nil =>
    intro hne
    exact (hne rfl).elim
  | singleton a =>
    intro _ z hz
    simp only [List.mem_singleton, List.head_cons] at hz ⊢
    subst hz
    exact ReflTransGen.refl
  | @cons_cons a b rest hab hrest ih =>
    intro _ z hz
    simp only [List.head_cons]
    rcases List.mem_cons.mp hz with rfl | hz_rest
    · exact ReflTransGen.refl
    · exact ReflTransGen.head hab (ih (List.cons_ne_nil b rest) hz_rest)

private lemma isChain_nodup_of_acyclic {m : ℕ} {D : Digraph (Fin m)} (hacyc : D.IsAcyclic) :
    ∀ {xs : List (Fin m)}, List.IsChain D.Adj xs → xs.Nodup := by
  intro xs hch
  induction hch with
  | nil => exact List.nodup_nil
  | singleton _ => exact List.nodup_singleton _
  | @cons_cons a b rest hab hrest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro ha_in
    have hreach := isChain_reach_of_mem hrest (List.cons_ne_nil b rest) ha_in
    simp only [List.head_cons] at hreach
    exact hacyc a (TransGen.head' hab hreach)

private lemma supportChainFrom_length_le_card {m : ℕ} {D : Digraph (Fin m)}
    (hacyc : D.IsAcyclic) (fuel : ℕ) (u : Fin m) :
    (supportChainFrom D fuel u).length ≤ m := by
  have hnd := isChain_nodup_of_acyclic hacyc (supportChainFrom_adj_chain D fuel u)
  calc
    (supportChainFrom D fuel u).length
        = (supportChainFrom D fuel u).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
    _ = m := Fintype.card_fin m

private lemma supportChainFrom_getLast_isSink {m : ℕ} {D : Digraph (Fin m)}
    (hacyc : D.IsAcyclic) :
    ∀ (fuel : ℕ) (u : Fin m),
      (reachableFinset D u).card ≤ fuel →
      D.IsSink ((supportChainFrom D fuel u).getLast (supportChainFrom_ne_nil D fuel u)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u hcard
    exfalso
    have hu_in : u ∈ reachableFinset D u := mem_reachableFinset_iff.mpr ReflTransGen.refl
    have hpos : 0 < (reachableFinset D u).card := Finset.card_pos.mpr ⟨u, hu_in⟩
    omega
  | succ k ih =>
    intro u hcard
    have hne := supportChainFrom_ne_nil D (k + 1) u
    dsimp only [supportChainFrom] at hne ⊢
    set outs := @Finset.filter (Fin m) (fun v ↦ D.Adj u v) (Classical.decPred _) Finset.univ
    by_cases h : outs.Nonempty
    · have hmin_mem : outs.min' h ∈ outs := Finset.min'_mem outs h
      have hadj : D.Adj u (outs.min' h) :=
        (@Finset.mem_filter (Fin m) (fun v ↦ D.Adj u v) (Classical.decPred _)
          Finset.univ (outs.min' h)).mp hmin_mem |>.2
      have hssub : reachableFinset D (outs.min' h) ⊂ reachableFinset D u := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, ?_⟩
        · rw [mem_reachableFinset_iff] at hz ⊢
          exact ReflTransGen.head hadj hz
        · intro heq
          have hu_in : u ∈ reachableFinset D u := mem_reachableFinset_iff.mpr ReflTransGen.refl
          rw [← heq, mem_reachableFinset_iff] at hu_in
          exact hacyc u (TransGen.head' hadj hu_in)
      have hlt := Finset.card_lt_card hssub
      have hsink_sub := ih (outs.min' h) (by omega)
      have hlast_eq :
          (dite outs.Nonempty
            (fun h1 ↦ u :: supportChainFrom D k (outs.min' h1))
            (fun _ ↦ [u])).getLast hne =
          (supportChainFrom D k (outs.min' h)).getLast
            (supportChainFrom_ne_nil D k (outs.min' h)) := by
        simp only [dite_eq_left h]
        exact List.getLast_cons (supportChainFrom_ne_nil D k (outs.min' h))
      rwa [hlast_eq]
    · have hlast_eq :
          (dite outs.Nonempty
            (fun h1 ↦ u :: supportChainFrom D k (outs.min' h1))
            (fun _ ↦ [u])).getLast hne = u := by
        simp [dite_eq_right h]
      rw [hlast_eq]
      intro w huw
      have hw_mem : w ∈ outs :=
        (@Finset.mem_filter (Fin m) (fun v ↦ D.Adj u v) (Classical.decPred _)
          Finset.univ w).mpr ⟨Finset.mem_univ _, huw⟩
      exact h ⟨w, hw_mem⟩

/-- Binary search along a non-empty support path `p₀ :: ps` (with `target < τ p₀` and
`τ (ps.getLast) ≤ target`), returning a consecutive pair `(w', w)` satisfying `target < τ w'` and
`τ w ≤ target` together with the number of `τ`-comparisons executed. -/
noncomputable def bsearchChain {m : ℕ} (τ : Fin m → ℝ) (target : ℝ) :
    Fin m → List (Fin m) → (Fin m × Fin m) × ℕ
  | p₀, [] => ((p₀, p₀), 1)
  | p₀, [v] => ((p₀, v), 1)
  | p₀, v₁ :: v₂ :: rest =>
    let ps := v₁ :: v₂ :: rest
    let half := ps.length / 2
    let pre := ps.take (half - 1)
    match hdrop : ps.drop (half - 1) with
    | [] => ((p₀, v₁), 1)
    | mid :: tail =>
      have _ := hdrop
      if target < τ mid then
        let r := bsearchChain τ target mid tail
        (r.1, r.2 + 1)
      else
        let r := bsearchChain τ target p₀ (pre ++ [mid])
        (r.1, r.2 + 1)
termination_by _ ps => ps.length
decreasing_by
  · have hdrop_len : (mid :: tail).length =
        (v₁ :: v₂ :: rest).length - ((v₁ :: v₂ :: rest).length / 2 - 1) := by
      rw [← hdrop, List.length_drop]
    simp only [List.length_cons] at hdrop_len ⊢
    omega
  · rw [List.length_append, List.length_take]
    simp only [List.length_cons, List.length_nil]
    omega

private lemma isChain_append_iff {α : Type*} {R : α → α → Prop} :
    ∀ (xs ys : List α),
      List.IsChain R (xs ++ ys) ↔
        List.IsChain R xs ∧ List.IsChain R ys ∧
        (∀ x, xs.getLast? = some x → ∀ y, ys.head? = some y → R x y) := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    simp
  | cons a rest ih =>
    intro ys
    cases rest with
    | nil =>
      cases ys with
      | nil => simp
      | cons b ys' =>
        simp only [List.singleton_append, List.isChain_cons_cons, List.IsChain.singleton,
          true_and, List.getLast?_singleton, Option.some.injEq, forall_eq', List.head?_cons]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    | cons a₂ rest' =>
      have ih' := ih (ys := ys)
      simp only [List.cons_append, List.isChain_cons_cons] at ih' ⊢
      rw [ih']
      have hlast : (a :: a₂ :: rest').getLast? = (a₂ :: rest').getLast? := rfl
      rw [hlast]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩,
        fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma bsearchChain_spec {m : ℕ} {D : Digraph (Fin m)} (τ : Fin m → ℝ) (target : ℝ) :
    ∀ (n_len : ℕ) (p₀ : Fin m) (ps : List (Fin m)) (hne : ps ≠ []),
      ps.length = n_len →
      List.IsChain D.Adj (p₀ :: ps) →
      target < τ p₀ →
      τ (ps.getLast hne) ≤ target →
      D.Adj (bsearchChain τ target p₀ ps).1.1 (bsearchChain τ target p₀ ps).1.2 ∧
      target < τ (bsearchChain τ target p₀ ps).1.1 ∧
      τ (bsearchChain τ target p₀ ps).1.2 ≤ target ∧
      (bsearchChain τ target p₀ ps).1.2 ∈ ps ∧
      ((bsearchChain τ target p₀ ps).1.1 = p₀ ∨
        (bsearchChain τ target p₀ ps).1.1 ∈ ps) := by
  intro n_len
  induction n_len using Nat.strong_induction_on with
  | ind n_len ih =>
    intro p₀ ps hne hlen hchain hgt hle_last
    cases ps with
    | nil => exact (hne rfl).elim
    | cons v₁ tail₀ =>
      cases tail₀ with
      | nil =>
        rw [bsearchChain]
        simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true] at hchain
        simp only [List.getLast_singleton] at hle_last
        exact ⟨hchain, hgt, hle_last, List.mem_singleton_self _, Or.inl rfl⟩
      | cons v₂ rest =>
        set ps := v₁ :: v₂ :: rest
        have hps_ge2 : 2 ≤ ps.length := by simp [ps]
        set half := ps.length / 2
        have hhalf_pos : 1 ≤ half := by omega
        have hhalf_lt : half < ps.length := by omega
        set pre := ps.take (half - 1)
        rw [bsearchChain]
        cases hdrop : (v₁ :: v₂ :: rest).drop ((v₁ :: v₂ :: rest).length / 2 - 1) with
        | nil =>
          exfalso
          have hd_len :
              ((v₁ :: v₂ :: rest).drop ((v₁ :: v₂ :: rest).length / 2 - 1)).length =
                ps.length - (half - 1) := List.length_drop
          rw [hdrop, List.length_nil] at hd_len
          omega
        | cons mid tail =>
          dsimp only
          have hsplit : pre ++ (mid :: tail) = ps := by
            dsimp only [pre]
            rw [← hdrop]
            exact List.take_append_drop (half - 1) ps
          have hpre_len : pre.length = half - 1 := by
            dsimp only [pre]
            rw [List.length_take]
            omega
          have htail_len : tail.length = ps.length - half := by
            have hd_len : (mid :: tail).length = ps.length - (half - 1) := by
              rw [← hdrop, List.length_drop]
            simp only [List.length_cons] at hd_len
            omega
          have htail_ne : tail ≠ [] := by
            intro ht0
            rw [ht0, List.length_nil] at htail_len
            omega
          have hmid_in_ps : mid ∈ ps := by
            rw [← hsplit]
            exact List.mem_append_right _ (List.mem_cons_self ..)
          have hchain_full : List.IsChain D.Adj ((p₀ :: pre) ++ (mid :: tail)) := by
            simpa [List.cons_append, hsplit] using hchain
          obtain ⟨hch_left0, hch_right, hlink⟩ := (isChain_append_iff _ _).mp hchain_full
          by_cases hcmp : target < τ mid
          · rw [ite_eq_left hcmp]
            -- Use direct `congrArg` on `List.getLast?` to avoid dependent `getLast` casts:
            have hlast_opt : tail.getLast? = ps.getLast? := by
              have h1 : (ps).getLast? = (pre ++ (mid :: tail)).getLast? :=
                congrArg List.getLast? hsplit.symm
              rw [h1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil mid tail)]
              cases tail with
              | nil => exact (htail_ne rfl).elim
              | cons t₁ ts => rfl
            have hlast_val : tail.getLast htail_ne = ps.getLast hne := by
              apply Option.some_injective
              rw [← List.getLast?_eq_some_getLast htail_ne,
                ← List.getLast?_eq_some_getLast hne, hlast_opt]
            have hle_tail : τ (tail.getLast htail_ne) ≤ target := hlast_val ▸ hle_last
            obtain ⟨hadj_r, hgt_r, hle_r, hin_tail, hp1_r⟩ :=
              ih tail.length (by omega) mid tail htail_ne rfl hch_right hcmp hle_tail
            have hsub_tail : ∀ x ∈ tail, x ∈ ps := by
              intro x hx
              rw [← hsplit]
              exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
            refine ⟨hadj_r, hgt_r, hle_r, hsub_tail _ hin_tail, ?_⟩
            rcases hp1_r with hp_mid | hp_t
            · right
              dsimp only
              rw [hp_mid]
              exact hmid_in_ps
            · exact Or.inr (hsub_tail _ hp_t)
          · rw [ite_eq_right hcmp]
            have hle_mid : τ mid ≤ target := not_lt.mp hcmp
            let leftPs := pre ++ [mid]
            have hleft_ne : leftPs ≠ [] := List.append_ne_nil_of_right_ne_nil pre
              (List.cons_ne_nil mid [])
            have hleft_len : leftPs.length = half := by
              dsimp only [leftPs]
              rw [List.length_append, List.length_singleton, hpre_len]
              omega
            have hch_left : List.IsChain D.Adj (p₀ :: leftPs) := by
              change List.IsChain D.Adj ((p₀ :: pre) ++ [mid])
              rw [isChain_append_iff]
              refine ⟨hch_left0, List.IsChain.singleton mid, ?_⟩
              intro x hx y hy
              simp only [List.head?_singleton, Option.some.injEq] at hy
              subst hy
              exact hlink x hx mid rfl
            have hleft_last : leftPs.getLast hleft_ne = mid := by
              apply Option.some_injective
              rw [← List.getLast?_eq_some_getLast hleft_ne]
              dsimp only [leftPs]
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil mid []),
                List.getLast?_singleton]
            obtain ⟨hadj_l, hgt_l, hle_l, hin_left, hp1_l⟩ :=
              ih leftPs.length (by omega) p₀ leftPs hleft_ne rfl hch_left hgt
                (hleft_last ▸ hle_mid)
            have hsub_left : ∀ x ∈ leftPs, x ∈ ps := by
              intro x hx
              dsimp only [leftPs] at hx
              rw [← hsplit]
              rcases List.mem_append.mp hx with hxp | hxm
              · exact List.mem_append_left _ hxp
              · rw [List.mem_singleton] at hxm
                subst hxm
                exact List.mem_append_right _ (List.mem_cons_self ..)
            refine ⟨hadj_l, hgt_l, hle_l, hsub_left _ hin_left, ?_⟩
            rcases hp1_l with hp0 | hpl
            · exact Or.inl hp0
            · exact Or.inr (hsub_left _ hpl)

private lemma bsearchChain_steps_le_pow {m : ℕ} (τ : Fin m → ℝ) (target : ℝ) :
    ∀ (d : ℕ) (p₀ : Fin m) (ps : List (Fin m)),
      ps.length ≤ 2 ^ d →
      (bsearchChain τ target p₀ ps).2 ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro p₀ ps hlen
    cases ps with
    | nil => simp [bsearchChain]
    | cons v₁ tail₀ =>
      cases tail₀ with
      | nil => simp [bsearchChain]
      | cons v₂ rest =>
        simp only [List.length_cons, Nat.pow_zero] at hlen
        omega
  | succ k ih =>
    intro p₀ ps hlen
    cases ps with
    | nil =>
      rw [bsearchChain]
      omega
    | cons v₁ tail₀ =>
      cases tail₀ with
      | nil =>
        rw [bsearchChain]
        omega
      | cons v₂ rest =>
        set ps := v₁ :: v₂ :: rest
        set half := ps.length / 2
        set pre := ps.take (half - 1)
        rw [bsearchChain]
        cases hdrop : (v₁ :: v₂ :: rest).drop ((v₁ :: v₂ :: rest).length / 2 - 1) with
        | nil =>
          dsimp only
          omega
        | cons mid tail =>
          dsimp only
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hps_ge2 : 2 ≤ ps.length := by simp [ps]
          by_cases hcmp : target < τ mid
          · rw [ite_eq_left hcmp]
            have htail_len : tail.length ≤ 2 ^ k := by
              have hd_len : (mid :: tail).length = ps.length - (half - 1) := by
                rw [← hdrop, List.length_drop]
              simp only [List.length_cons] at hd_len
              omega
            have hrec := ih mid tail htail_len
            omega
          · rw [ite_eq_right hcmp]
            have hleft_len : (pre ++ [mid]).length ≤ 2 ^ k := by
              dsimp only [pre]
              rw [List.length_append, List.length_take, List.length_singleton]
              omega
            have hrec := ih p₀ (pre ++ [mid]) hleft_len
            dsimp only [pre, half, ps] at hrec
            omega

end SupportChainAndBinarySearch

section InstrumentedGreedyExecution

/-- Intermediate state of `transferAdditionGreedy`. -/
structure GreedyState (V C : Type*) where
  /-- Current vertex count `m = |V(Gm)|`. -/
  numVerts : ℕ
  /-- Current tree-based network `Gm`. -/
  net : TreeBasedNetwork (Fin numVerts)
  /-- Current `C`-labeling `lm`. -/
  labeling : CharLabeling (Fin numVerts) C
  /-- Current time-consistent map `τm : Fin m → ℝ`. -/
  timeMap : Fin numVerts → ℝ
  /-- Current base-tree embedding `V(T) ↪ Fin m`. -/
  baseEmb : V → Fin numVerts
  /-- Accumulated primitive steps in the flat `𝒯_G`-walk execution model. -/
  graphSteps : ℕ
  /-- Accumulated primitive steps in the base-tree + binary-searched chain model. -/
  indexedSteps : ℕ

/-- Complete step-instrumented output trace of `transferAdditionGreedy`. -/
structure GreedyCompletionTrace (V C : Type*) extends GreedyCompletionOutput V C where
  /-- Actual primitive graph-traversal, sorting, subdivision, and label-update operations executed
  on `Gm` during Algorithm 2. -/
  graphSteps : ℕ
  /-- Actual operation count when locating `(w', w)` along each monotone `τ`-chain via
  `bsearchChain` after locating the base-tree edge in `|V(T)|` steps. -/
  indexedSteps : ℕ

/-- Classical decidability of the timestamp tie-broken total order `timeOrder τ` on `Fin n`. -/
noncomputable local instance instDecidableRelTimeOrderExec {n : ℕ} (τ : Fin n → ℝ) :
    DecidableRel (timeOrder τ) := fun x y ↦
  inferInstanceAs (Decidable (τ y < τ x ∨ (τ y = τ x ∧ x ≤ y)))

local instance instIsTransTimeOrderExec {n : ℕ} (τ : Fin n → ℝ) :
    IsTrans (Fin n) (timeOrder τ) where
  trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨e1, l1⟩
    · rcases hyz with h2 | ⟨e2, _⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (e2 ▸ h1)
    · rcases hyz with h2 | ⟨e2, l2⟩
      · exact Or.inl (e1 ▸ h2)
      · exact Or.inr ⟨e2.trans e1, le_trans l1 l2⟩

local instance instStdAntisymmTimeOrderExec {n : ℕ} (τ : Fin n → ℝ) :
    Std.Antisymm (timeOrder τ) where
  antisymm x y hxy hyx := by
    rcases hxy with h1 | ⟨_, l1⟩
    · rcases hyx with h2 | ⟨_, _⟩
      · linarith
      · linarith
    · rcases hyx with h2 | ⟨_, l2⟩
      · linarith
      · exact le_antisymm l1 l2

local instance instStdTotalTimeOrderExec {n : ℕ} (τ : Fin n → ℝ) :
    Std.Total (timeOrder τ) where
  total x y := by
    rcases lt_trichotomy (τ y) (τ x) with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨h2, hxy⟩)
      · exact Or.inr (Or.inr ⟨h2.symm, hyx⟩)
    · exact Or.inr (Or.inl h3)

/-- Single inner-loop subdivision-transfer step of Algorithm 2 (`\label{alg:greedy}`, lines
630–637), locating `(w', w)` via `supportChainFrom` and `bsearchChain` and updating step
counters. -/
noncomputable def greedySingleStepExec {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {n : ℕ} (c : C) (st : GreedyState V C) (rc aprev : Fin st.numVerts)
    (lift : Fin n → Fin st.numVerts) (a_next : Fin n) :
    Σ st' : GreedyState V C, Fin st'.numVerts × Fin st'.numVerts × (Fin n → Fin st'.numVerts) := by
  classical
  let m := st.numVerts
  let Gm := st.net
  let τm := st.timeMap
  let lm := st.labeling
  let a₂ := lift a_next
  let chain := supportChainFrom Gm.support m aprev
  let in1 := (Finset.univ : Finset (Fin m)).filter fun p ↦ Gm.support.Adj p aprev
  let in2 := (Finset.univ : Finset (Fin m)).filter fun p ↦ Gm.support.Adj p a₂
  if hin : in1.Nonempty ∧ in2.Nonempty then
    let a'₁ := in1.min' hin.1
    let a'₂ := in2.min' hin.2
    let bres := bsearchChain τm (τm a₂) a'₁ chain
    let w' := bres.1.1
    let w := bres.1.2
    let bsearchSt := bres.2
    if hvalid : Gm.support.Adj w' w ∧ Gm.support.Adj a'₂ a₂ ∧ ¬ (w' = a'₂ ∧ w = a₂) ∧
        τm a₂ < τm w' ∧ τm w ≤ τm a₂ ∧ τm a₂ < τm a'₂ ∧ IsTimeConsistentMap Gm τm then
      let G_sub := subdivideNetwork Gm τm hvalid.2.2.2.2.2.2 hvalid.1 hvalid.2.1 hvalid.2.2.1
        hvalid.2.2.2.1 hvalid.2.2.2.2.1 hvalid.2.2.2.2.2.1
      let τ_sub : Fin m ⊕ Bool → ℝ := fun p ↦
        match p with
        | .inl x => τm x
        | .inr _ => (min (τm w') (τm a'₂) + τm a₂) / 2
      let l_sub : CharLabeling (Fin m ⊕ Bool) C := fun p ↦
        match p with
        | .inl x => lm x
        | .inr false => ((lm w ∩ lm w') ∪ {c} : Finset C)
        | .inr true => ((lm a'₂ ∩ lm a₂) ∪ {c} : Finset C)
      let rc_sub : Fin m ⊕ Bool := if w' = a'₁ then .inr false else .inl rc
      let m_next := Fintype.card (Fin m ⊕ Bool)
      let e_sub : (Fin m ⊕ Bool) ≃ Fin m_next := Fintype.equivFin (Fin m ⊕ Bool)
      let st' : GreedyState V C := {
        numVerts := m_next
        net := transportTreeBasedNetwork G_sub e_sub
        labeling := fun i ↦ l_sub (e_sub.symm i)
        timeMap := fun i ↦ τ_sub (e_sub.symm i)
        baseEmb := fun v ↦ e_sub (.inl (st.baseEmb v))
        graphSteps := st.graphSteps + chain.length + 2 * Fintype.card C + 1
        indexedSteps := st.indexedSteps + Fintype.card V + bsearchSt + 2 * Fintype.card C + 1
      }
      exact ⟨st', (e_sub rc_sub, e_sub (.inr true), fun x ↦ e_sub (.inl (lift x)))⟩
    else
      exact ⟨st, (rc, aprev, lift)⟩
  else
    exact ⟨st, (rc, aprev, lift)⟩

/-- Inner loop of `transferAdditionGreedy` (`\label{alg:greedy}`, lines 624–643) over the sorted
tail `rem` of first-appearance nodes of character `c`. -/
noncomputable def greedyInnerLoopExec {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {n : ℕ} (c : C) :
    List (Fin n) →
    (st : GreedyState V C) →
    Fin st.numVerts →
    Fin st.numVerts →
    (Fin n → Fin st.numVerts) →
    GreedyState V C
  | [], st, _, _, _ => st
  | a_next :: rem', st, rc, aprev, lift =>
    let step := greedySingleStepExec c st rc aprev lift a_next
    greedyInnerLoopExec c rem' step.1 step.2.1 step.2.2.1 step.2.2.2


/-- Invariant preservation and operation-count bound for `greedyInnerLoopExec` across the
sorted tail `rem` of first-appearance nodes of character `c`. -/
theorem greedyInnerLoopExec_spec {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {T : Digraph V} {lam : CharLabeling V C} {n : ℕ}
    (G : TreeBasedNetwork (Fin n)) (τ : Fin n → ℝ)
    (done : Finset C) (c : C) (hc_not_done : c ∉ done) {d_pow : ℕ} :
    ∀ (rem : List (Fin n)) (st : GreedyState V C) (rc aprev : Fin st.numVerts)
      (lift : Fin n → Fin st.numVerts),
      st.numVerts + 2 * rem.length ≤ 2 ^ d_pow →
      IsTimeConsistentMap st.net st.timeMap →
      (∀ u ∈ networkLeaves st.net.support, st.timeMap u = 0) →
      (∀ u : Fin st.numVerts, 0 ≤ st.timeMap u) →
      IsBaseTreeEmbedding T st.net st.baseEmb →
      (∀ v : V, st.labeling (st.baseEmb v) = lam v) →
      IsNoLoss st.net.support st.labeling →
      (∀ d ∈ done, HasUniqueOrigin st.net.digraph (charVerts st.labeling d)) →
      (∀ d ∉ insert c done, ∀ u : Fin st.numVerts,
        d ∈ st.labeling u ↔
          ∃ v : V, d ∈ lam v ∧ ReflTransGen st.net.support.Adj (st.baseEmb v) u) →
      Function.Injective lift →
      (∀ x : Fin n, x ∈ networkLeaves G.support ↔ lift x ∈ networkLeaves st.net.support) →
      (∀ x : Fin n, st.timeMap (lift x) = τ x) →
      (hrc : c ∈ st.labeling rc) →
      (haprev : IsFirstAppearance st.net.support st.labeling c aprev) →
      ReflTransGen (st.net.digraph.induce (charVerts st.labeling c)).Adj
        ⟨rc, hrc⟩ ⟨aprev, haprev.mem_self⟩ →
      (rc = aprev ∨ ∀ x ∈ rem, st.timeMap (lift x) < st.timeMap aprev) →
      (∀ x ∈ rem, IsFirstAppearance st.net.support st.labeling c (lift x)) →
      (∀ x ∈ rem, lift x ≠ aprev) →
      (∀ x ∈ rem, st.timeMap (lift x) ≤ st.timeMap aprev) →
      rem.Nodup →
      rem.Pairwise (timeOrder τ) →
      (∀ u : Fin st.numVerts, ∀ hu : c ∈ st.labeling u,
        ReflTransGen (st.net.digraph.induce (charVerts st.labeling c)).Adj ⟨rc, hrc⟩ ⟨u, hu⟩ ∨
        ∃ x ∈ rem, ReflTransGen st.net.support.Adj (lift x) u) →
      let st' := greedyInnerLoopExec c rem st rc aprev lift
      IsTimeConsistentMap st'.net st'.timeMap ∧
      (∀ u ∈ networkLeaves st'.net.support, st'.timeMap u = 0) ∧
      (∀ u : Fin st'.numVerts, 0 ≤ st'.timeMap u) ∧
      IsBaseTreeEmbedding T st'.net st'.baseEmb ∧
      (∀ v : V, st'.labeling (st'.baseEmb v) = lam v) ∧
      IsNoLoss st'.net.support st'.labeling ∧
      (∀ d ∈ insert c done, HasUniqueOrigin st'.net.digraph (charVerts st'.labeling d)) ∧
      (∀ d ∉ insert c done, ∀ u : Fin st'.numVerts,
        d ∈ st'.labeling u ↔
          ∃ v : V, d ∈ lam v ∧ ReflTransGen st'.net.support.Adj (st'.baseEmb v) u) ∧
      st'.net.transfer.arcCount = st.net.transfer.arcCount + rem.length ∧
      st'.numVerts = st.numVerts + 2 * rem.length ∧
      st'.graphSteps ≤
        st.graphSteps + rem.length * ((st.numVerts + 2 * rem.length) + 2 * Fintype.card C + 1) ∧
      st'.indexedSteps ≤
        st.indexedSteps +
          rem.length * (Fintype.card V + (d_pow + 1) + 2 * Fintype.card C + 1) := by
  classical
  intro rem
  induction rem with
  | nil =>
    intro st rc aprev lift _ hτm hleaf0m hnonnegm hbasem hpresm hnoLossm
      hdonem hremm _ _ _ hrc _ _ _ _ _ _ _ _ hcovm
    dsimp only [greedyInnerLoopExec]
    refine ⟨hτm, hleaf0m, hnonnegm, hbasem, hpresm, hnoLossm, ?_, hremm, by simp, by simp,
      by simp, by simp⟩
    intro d hd
    rcases Finset.mem_insert.mp hd with hdc | hd_old
    · rw [hdc]
      refine ⟨rc, ⟨hrc, fun u hu ↦ ?_⟩, fun r' ⟨hr'_mem, hr'_reach⟩ ↦ ?_⟩
      · rcases hcovm u hu with hpath | ⟨_, hmem_nil, _⟩
        · exact hpath
        · cases hmem_nil
      · have hto_rc := hr'_reach rc hrc
        rcases reflTransGen_iff_eq_or_transGen.mp hto_rc with heq | htr
        · exact (congrArg Subtype.val heq).symm
        · rcases hcovm r' hr'_mem with hpath_r' | ⟨_, hmem_nil, _⟩
          · have hcyc_ind : TransGen
                (st.net.digraph.induce (charVerts st.labeling c)).Adj
                ⟨rc, hrc⟩ ⟨rc, hrc⟩ := by
              rcases reflTransGen_iff_eq_or_transGen.mp hpath_r' with heq_ab | htr_ab
              · exact heq_ab ▸ htr
              · exact htr_ab.trans htr
            have hcyc : TransGen st.net.digraph.Adj rc rc := by
              have hgen : ∀ a b : charVerts st.labeling c,
                  TransGen (st.net.digraph.induce (charVerts st.labeling c)).Adj a b →
                  TransGen st.net.digraph.Adj a.1 b.1 := by
                intro a b hab
                induction hab with
                | single h =>
                  rw [Digraph.induce_adj] at h
                  exact TransGen.single h
                | @tail _ _ _ hbc ih =>
                  rw [Digraph.induce_adj] at hbc
                  exact ih.tail hbc
              exact hgen _ _ hcyc_ind
            exact (st.net.isBinaryNetwork_digraph.isAcyclic rc hcyc).elim
          · cases hmem_nil
    · exact hdonem d hd_old
  | cons a_next rem' ih =>
    intro st rc aprev lift hpow_bd hτm hleaf0m hnonnegm hbasem hpresm hnoLossm
      hdonem hremm hlift_inj hlift_leaf hlift_time hrc haprev hrc_to_aprev hrc_eq_or_lt
      hrem_fa hrem_ne hrem_le hrem_nodup hrem_sorted hcovm
    dsimp only [greedyInnerLoopExec]
    let m := st.numVerts
    let Gm := st.net
    let τm := st.timeMap
    let lm := st.labeling
    let embm := st.baseEmb
    let a₂ := lift a_next
    have ha_next_fa : IsFirstAppearance Gm.support lm c a₂ := hrem_fa a_next (List.mem_cons_self ..)
    have ha_next_ne : a₂ ≠ aprev := hrem_ne a_next (List.mem_cons_self ..)
    have ha_next_le : τm a₂ ≤ τm aprev := hrem_le a_next (List.mem_cons_self ..)
    let in1 := (Finset.univ : Finset (Fin m)).filter fun p ↦ Gm.support.Adj p aprev
    let in2 := (Finset.univ : Finset (Fin m)).filter fun p ↦ Gm.support.Adj p a₂
    obtain ⟨p1, hp1_adj, hp1_not⟩ := haprev.1
    obtain ⟨p2, hp2_adj, hp2_not⟩ := ha_next_fa.1
    have hin1_ne : in1.Nonempty := ⟨p1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_adj⟩⟩
    have hin2_ne : in2.Nonempty := ⟨p2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2_adj⟩⟩
    have hin_both : in1.Nonempty ∧ in2.Nonempty := ⟨hin1_ne, hin2_ne⟩
    let a'₁ := in1.min' hin1_ne
    let a'₂ := in2.min' hin2_ne
    have ha'₁a₁ : Gm.support.Adj a'₁ aprev := (Finset.mem_filter.mp (Finset.min'_mem in1 hin1_ne)).2
    have ha'₂a₂ : Gm.support.Adj a'₂ a₂ := (Finset.mem_filter.mp (Finset.min'_mem in2 hin2_ne)).2
    have ha'₁_eq : a'₁ = p1 :=
      Gm.isRootedTree_support.isRootedForest.eq_of_adj_right ha'₁a₁ hp1_adj
    have ha'₂_eq : a'₂ = p2 :=
      Gm.isRootedTree_support.isRootedForest.eq_of_adj_right ha'₂a₂ hp2_adj
    have ha'₁_not : c ∉ lm a'₁ := ha'₁_eq ▸ hp1_not
    have ha'₂_not : c ∉ lm a'₂ := ha'₂_eq ▸ hp2_not
    have hcardm_ne1 : Fintype.card (Fin m) ≠ 1 := by
      intro h1
      have hsub : Subsingleton (Fin m) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
      exact ha_next_ne (Subsingleton.elim a₂ aprev)
    let chain := supportChainFrom Gm.support m aprev
    have hch_ne : chain ≠ [] := supportChainFrom_ne_nil Gm.support m aprev
    have hch_head : chain.head hch_ne = aprev := supportChainFrom_head Gm.support m aprev
    have hch_len : chain.length ≤ m :=
      supportChainFrom_length_le_card Gm.isRootedTree_support.isAcyclic m aprev
    have hch_chain : List.IsChain Gm.support.Adj (a'₁ :: chain) := by
      cases hce : chain with
      | nil => exact (hch_ne hce).elim
      | cons hd tl =>
        have hhd : hd = aprev := by
          simp only [hce, List.head_cons] at hch_head
          exact hch_head
        have h1 : List.IsChain Gm.support.Adj chain :=
          supportChainFrom_adj_chain Gm.support m aprev
        rw [hce] at h1
        rw [hhd] at h1 ⊢
        exact List.IsChain.cons_cons ha'₁a₁ h1
    have hlast_sink : Gm.support.IsSink (chain.getLast hch_ne) := by
      refine supportChainFrom_getLast_isSink Gm.isRootedTree_support.isAcyclic m aprev ?_
      calc
        (reachableFinset Gm.support aprev).card
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
    have hlast_reach : ReflTransGen Gm.support.Adj aprev (chain.getLast hch_ne) := by
      rw [← hch_head]
      exact isChain_reach_of_mem (supportChainFrom_adj_chain Gm.support m aprev) hch_ne
        (List.getLast_mem hch_ne)
    have hlast_leaf : chain.getLast hch_ne ∈ networkLeaves Gm.support := by
      rw [mem_networkLeaves_iff_of_card_ne_one hcardm_ne1]
      refine ⟨?_, Digraph.isSink_iff_outDegree_eq_zero.mp hlast_sink⟩
      have hle1 := Gm.isRootedTree_support.isRootedForest.inDegree_le_one (chain.getLast hch_ne)
      have htr : TransGen Gm.support.Adj a'₁ (chain.getLast hch_ne) :=
        TransGen.head' ha'₁a₁ hlast_reach
      obtain ⟨q, _, hq_last⟩ := TransGen.tail'_iff.mp htr
      have hpos : 0 < Gm.support.inDegree (chain.getLast hch_ne) :=
        Digraph.inDegree_pos_iff.mpr ⟨q, hq_last⟩
      omega
    have ha'₁_gt : τm a₂ < τm a'₁ := lt_of_le_of_lt ha_next_le (hτm.1 ha'₁a₁)
    have hlast_le : τm (chain.getLast hch_ne) ≤ τm a₂ := by
      dsimp only [τm]
      rw [hleaf0m _ hlast_leaf]
      exact hnonnegm a₂
    obtain ⟨hw'w, hw'_gt, hw_le, hw_in_ch, hw'_in_ch⟩ :=
      bsearchChain_spec (D := Gm.support) τm (τm a₂) chain.length a'₁ chain hch_ne rfl
        hch_chain ha'₁_gt hlast_le
    let bres := bsearchChain τm (τm a₂) a'₁ chain
    let w' := bres.1.1
    let w := bres.1.2
    let bsearchSt := bres.2
    have haprev_w : ReflTransGen Gm.support.Adj aprev w := by
      rw [← hch_head]
      exact isChain_reach_of_mem (supportChainFrom_adj_chain Gm.support m aprev) hch_ne hw_in_ch
    have hincomp_12 := firstAppearance_pairwise_incomparable
      Gm.isRootedTree_support.isRootedForest haprev ha_next_fa ha_next_ne.symm
    have hne_edge : ¬ (w' = a'₂ ∧ w = a₂) := by
      rintro ⟨_, hwa₂⟩
      exact hincomp_12.1 (hwa₂ ▸ haprev_w)
    have ha'₂_gt : τm a₂ < τm a'₂ := hτm.1 ha'₂a₂
    have hcw : c ∈ lm w := haprev.2 w haprev_w
    have hw'_iff : w' = a'₁ ↔ w = aprev := by
      constructor
      · intro hw'eq
        rcases hw'_in_ch with _ | hw'_ch
        · rcases reflTransGen_iff_eq_or_transGen.mp haprev_w with hweq | htr
          · exact hweq
          · exfalso
            obtain ⟨z, haprev_z, hzw⟩ := TransGen.tail'_iff.mp htr
            have hza'₁ : z = a'₁ :=
              Gm.isRootedTree_support.isRootedForest.eq_of_adj_right hzw (hw'eq ▸ hw'w)
            exact Gm.isRootedTree_support.isAcyclic a'₁
              (TransGen.head' ha'₁a₁ (hza'₁ ▸ haprev_z))
        · exfalso
          have haprev_w' : ReflTransGen Gm.support.Adj aprev w' := by
            rw [← hch_head]
            exact isChain_reach_of_mem (supportChainFrom_adj_chain Gm.support m aprev) hch_ne hw'_ch
          exact Gm.isRootedTree_support.isAcyclic a'₁
            (TransGen.head' ha'₁a₁ (hw'eq ▸ haprev_w'))
      · intro hweq
        exact Gm.isRootedTree_support.isRootedForest.eq_of_adj_right (hweq ▸ hw'w) ha'₁a₁
    have hrc_eq_of_w : w = aprev → rc = aprev := by
      intro hweq
      rcases hrc_eq_or_lt with hrceq | hlt_all
      · exact hrceq
      · exfalso
        have h1 : τm a₂ < τm aprev := hlt_all a_next (List.mem_cons_self ..)
        have h2 : τm aprev ≤ τm a₂ := hweq ▸ hw_le
        linarith
    have hvalid_hold : Gm.support.Adj w' w ∧ Gm.support.Adj a'₂ a₂ ∧ ¬ (w' = a'₂ ∧ w = a₂) ∧
        τm a₂ < τm w' ∧ τm w ≤ τm a₂ ∧ τm a₂ < τm a'₂ ∧ IsTimeConsistentMap Gm τm :=
      ⟨hw'w, ha'₂a₂, hne_edge, hw'_gt, hw_le, ha'₂_gt, hτm⟩
    have hbsearch_le : bsearchSt ≤ d_pow + 1 := by
      refine bsearchChain_steps_le_pow τm (τm a₂) d_pow a'₁ chain ?_
      simp only [List.length_cons] at hpow_bd
      omega
    obtain ⟨htc_s, hleaf0_s, hnonneg_s, hbase_s, hpres_s, hnoLoss_s, hdone_s, hrem_s,
      hfa_true_s, hfa_other_s, hrc_s, hlift_c_s, hrc_new_s⟩ :=
      subdivideGreedyStep_invariants Gm τm lm embm done c
        hτm hleaf0m hnonnegm hbasem hpresm hnoLossm hdonem hremm hc_not_done
        hrc haprev ha_next_fa ha'₁a₁ ha'₂a₂ ha'₂_not hw'w haprev_w
        hw'_gt hw_le ha'₂_gt hne_edge hcw hw'_iff hrc_eq_of_w hrc_to_aprev
    let G_sub := subdivideNetwork Gm τm hτm hw'w ha'₂a₂ hne_edge hw'_gt hw_le ha'₂_gt
    let τ_sub : Fin m ⊕ Bool → ℝ := fun p ↦
      match p with
      | .inl x => τm x
      | .inr _ => (min (τm w') (τm a'₂) + τm a₂) / 2
    let l_sub : CharLabeling (Fin m ⊕ Bool) C := fun p ↦
      match p with
      | .inl x => lm x
      | .inr false => ((lm w ∩ lm w') ∪ {c} : Finset C)
      | .inr true => ((lm a'₂ ∩ lm a₂) ∪ {c} : Finset C)
    let rc_sub : Fin m ⊕ Bool := if w' = a'₁ then .inr false else .inl rc
    let m_next := Fintype.card (Fin m ⊕ Bool)
    let e_sub : (Fin m ⊕ Bool) ≃ Fin m_next := Fintype.equivFin (Fin m ⊕ Bool)
    let st_next : GreedyState V C := {
      numVerts := m_next
      net := transportTreeBasedNetwork G_sub e_sub
      labeling := fun i ↦ l_sub (e_sub.symm i)
      timeMap := fun i ↦ τ_sub (e_sub.symm i)
      baseEmb := fun v ↦ e_sub (.inl (embm v))
      graphSteps := st.graphSteps + chain.length + 2 * Fintype.card C + 1
      indexedSteps := st.indexedSteps + Fintype.card V + bsearchSt + 2 * Fintype.card C + 1
    }
    let rc_next : Fin m_next := e_sub rc_sub
    let aprev_next : Fin m_next := e_sub (.inr true)
    let lift_next : Fin n → Fin m_next := fun x ↦ e_sub (.inl (lift x))
    have hstep_eq : greedySingleStepExec c st rc aprev lift a_next =
        ⟨st_next, (rc_next, aprev_next, lift_next)⟩ := by
      dsimp only [greedySingleStepExec]
      rw [dite_eq_left hin_both, dite_eq_left hvalid_hold]
    rw [hstep_eq]
    have hm_next_eq : m_next = m + 2 := by
      simp [m_next, Fintype.card_sum, Fintype.card_bool]
    have hcard_sub_ne1 : Fintype.card (Fin m ⊕ Bool) ≠ 1 := by
      simp only [Fintype.card_sum, Fintype.card_bool]
      omega
    have hleaf_sub_inl : ∀ x : Fin m,
        (.inl x : Fin m ⊕ Bool) ∈ networkLeaves G_sub.support ↔
          x ∈ networkLeaves Gm.support := by
      intro x
      rw [mem_networkLeaves_iff_of_card_ne_one hcard_sub_ne1,
        mem_networkLeaves_iff_of_card_ne_one hcardm_ne1]
      change (subdivideSupport Gm.support w' w a'₂ a₂).inDegree (.inl x) = 1 ∧
        (subdivideSupport Gm.support w' w a'₂ a₂).outDegree (.inl x) = 0 ↔
        Gm.support.inDegree x = 1 ∧ Gm.support.outDegree x = 0
      rw [subdivideSupport_inDegree_inl Gm hw'w ha'₂a₂ hne_edge,
        subdivideSupport_outDegree_inl Gm hw'w ha'₂a₂ hne_edge]
    have hlift_path_next : ∀ a b : charVerts l_sub c,
        ReflTransGen (G_sub.digraph.induce (charVerts l_sub c)).Adj a b →
        ReflTransGen (st_next.net.digraph.induce (charVerts st_next.labeling c)).Adj
          ⟨e_sub a.1, by
            simp only [mem_charVerts_iff, st_next, e_sub.symm_apply_apply]
            exact a.2⟩
          ⟨e_sub b.1, by
            simp only [mem_charVerts_iff, st_next, e_sub.symm_apply_apply]
            exact b.2⟩ := by
      intro a b hab
      induction hab with
      | refl => exact ReflTransGen.refl
      | @tail u v _ huv ih_p =>
        rw [Digraph.induce_adj] at huv
        refine ih_p.tail ?_
        rw [Digraph.induce_adj]
        change G_sub.digraph.Adj (e_sub.symm (e_sub u.1)) (e_sub.symm (e_sub v.1))
        rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply]
        exact huv
    have hrc_next_mem : c ∈ st_next.labeling rc_next := by
      simp only [st_next, rc_next, e_sub.symm_apply_apply]
      exact hrc_s
    have haprev_next_fa : IsFirstAppearance st_next.net.support st_next.labeling c aprev_next := by
      obtain ⟨⟨p, hp_adj, hp_not⟩, hp_desc⟩ := hfa_true_s
      refine ⟨⟨e_sub p, ?_, ?_⟩, ?_⟩
      · change G_sub.support.Adj (e_sub.symm (e_sub p)) (e_sub.symm aprev_next)
        rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply]
        exact hp_adj
      · simp only [st_next, e_sub.symm_apply_apply]
        exact hp_not
      · intro q hq
        rw [transport_support_reach_iff, e_sub.symm_apply_apply] at hq
        exact hp_desc _ hq
    have hrc_to_aprev_next :
        ReflTransGen (st_next.net.digraph.induce (charVerts st_next.labeling c)).Adj
          ⟨rc_next, hrc_next_mem⟩ ⟨aprev_next, haprev_next_fa.mem_self⟩ := by
      obtain ⟨ht_mem, hpath⟩ := hrc_new_s (.inr true) (Or.inr (Or.inl rfl))
      exact hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨.inr true, ht_mem⟩ hpath
    have hlt_rem' : ∀ x ∈ rem', st_next.timeMap (lift_next x) < st_next.timeMap aprev_next := by
      intro x hx
      simp only [st_next, lift_next, aprev_next, e_sub.symm_apply_apply, τ_sub]
      have hx_le : τm (lift x) ≤ τm a₂ := by
        dsimp only [τm, a₂]
        rw [hlift_time x, hlift_time a_next]
        exact timeOrder_le ((List.pairwise_cons.mp hrem_sorted).1 x hx)
      have hmin_gt : τm a₂ < min (τm w') (τm a'₂) := lt_min hw'_gt ha'₂_gt
      linarith
    have hpow_next : st_next.numVerts + 2 * rem'.length ≤ 2 ^ d_pow := by
      dsimp only [st_next]
      simp only [List.length_cons] at hpow_bd
      omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      ih st_next rc_next aprev_next lift_next hpow_next
        ⟨fun _ _ h ↦ htc_s.1 h, fun _ _ h ↦ htc_s.2 h⟩
        (fun u hu ↦ by
          rw [transport_mem_leaves_iff] at hu
          exact hleaf0_s _ hu)
        (fun _ ↦ hnonneg_s _)
        ⟨hbase_s.1, e_sub.injective.comp hbase_s.2.1,
          fun w₀ ↦ by
            have hb1 := hbase_s.2.2.1 w₀
            change w₀ ∈ networkLeaves T ↔ .inl (embm w₀) ∈ networkLeaves G_sub.support at hb1
            exact hb1.trans ((transport_mem_leaves_iff G_sub e_sub
              (e_sub (.inl (embm w₀)))).trans (by rw [e_sub.symm_apply_apply])).symm,
          fun x y ↦ by
            have hb1 := hbase_s.2.2.2.1 x y
            change ReflTransGen T.Adj x y ↔
              ReflTransGen G_sub.support.Adj (.inl (embm x)) (.inl (embm y)) at hb1
            exact hb1.trans ((transport_support_reach_iff G_sub e_sub
              (e_sub (.inl (embm x))) (e_sub (.inl (embm y)))).trans
              (by rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply])).symm,
          fun i hi ↦ by
            have hnot : e_sub.symm i ∉ Set.range (Sum.inl ∘ embm) := by
              rintro ⟨v, hv⟩
              exact hi ⟨v, by
                dsimp [st_next]
                change e_sub ((Sum.inl ∘ embm) v) = i
                rw [hv, e_sub.apply_symm_apply]⟩
            have hsub := hbase_s.2.2.2.2 (e_sub.symm i) hnot
            rw [mem_subdivisionNodes_iff] at hsub ⊢
            have hinSet : st_next.net.support.inNeighborSet i =
                e_sub '' G_sub.support.inNeighborSet (e_sub.symm i) := by
              refine Set.Subset.antisymm ?_ ?_
              · intro x hx
                exact ⟨e_sub.symm x, hx, e_sub.apply_symm_apply x⟩
              · rintro _ ⟨u, hu, rfl⟩
                change G_sub.support.Adj (e_sub.symm (e_sub u)) (e_sub.symm i)
                rw [e_sub.symm_apply_apply]
                exact hu
            have houtSet : st_next.net.support.outNeighborSet i =
                e_sub '' G_sub.support.outNeighborSet (e_sub.symm i) := by
              refine Set.Subset.antisymm ?_ ?_
              · intro x hx
                exact ⟨e_sub.symm x, hx, e_sub.apply_symm_apply x⟩
              · rintro _ ⟨u, hu, rfl⟩
                change G_sub.support.Adj (e_sub.symm i) (e_sub.symm (e_sub u))
                rw [e_sub.symm_apply_apply]
                exact hu
            rw [Digraph.inDegree_def, Digraph.outDegree_def, hinSet, houtSet,
              Set.ncard_image_of_injective _ e_sub.injective,
              Set.ncard_image_of_injective _ e_sub.injective,
              ← Digraph.inDegree_def, ← Digraph.outDegree_def]
            exact hsub⟩
        (fun v ↦ by
          dsimp only [st_next]
          rw [e_sub.symm_apply_apply]
          exact hpres_s v)
        (fun _ _ h ↦ hnoLoss_s h)
        (fun d hd ↦ transport_hasUniqueOrigin e_sub (hdone_s d hd))
        (fun d hd u ↦ by
          dsimp only [st_next]
          refine (hrem_s d hd (e_sub.symm u)).trans
            (exists_congr fun v ↦ and_congr_right fun _ ↦ ?_)
          rw [transport_support_reach_iff, e_sub.symm_apply_apply])
        (e_sub.injective.comp (Sum.inl_injective.comp hlift_inj))
        (fun x ↦ (hlift_leaf x).trans
          ((hleaf_sub_inl (lift x)).symm.trans
            ((transport_mem_leaves_iff G_sub e_sub (lift_next x)).trans
              (by simp only [lift_next, e_sub.symm_apply_apply])).symm))
        (fun x ↦ by
          dsimp only [st_next, lift_next, τ_sub]
          rw [e_sub.symm_apply_apply]
          exact hlift_time x)
        hrc_next_mem haprev_next_fa hrc_to_aprev_next (Or.inr hlt_rem')
        (fun x hx ↦ by
          have hx_ne_aprev : lift x ≠ aprev := hrem_ne x (List.mem_cons_of_mem _ hx)
          have hx_ne_anext : lift x ≠ a₂ := by
            intro heq
            have hxa : x = a_next := hlift_inj heq
            subst hxa
            exact (List.nodup_cons.mp hrem_nodup).1 hx
          obtain ⟨⟨p, hp_adj, hp_not⟩, hp_desc⟩ := hfa_other_s (lift x)
            (hrem_fa x (List.mem_cons_of_mem _ hx)) hx_ne_aprev hx_ne_anext
          refine ⟨⟨e_sub p, ?_, ?_⟩, ?_⟩
          · change G_sub.support.Adj (e_sub.symm (e_sub p)) (e_sub.symm (lift_next x))
            rw [e_sub.symm_apply_apply, e_sub.symm_apply_apply]
            exact hp_adj
          · simp only [st_next, e_sub.symm_apply_apply]
            exact hp_not
          · intro q hq
            rw [transport_support_reach_iff, e_sub.symm_apply_apply] at hq
            exact hp_desc _ hq)
        (fun x _ h ↦ absurd (e_sub.injective h) (by simp))
        (fun x hx ↦ le_of_lt (hlt_rem' x hx))
        (List.nodup_cons.mp hrem_nodup).2
        (List.pairwise_cons.mp hrem_sorted).2
        (fun u hu ↦ by
          have hu' : c ∈ l_sub (e_sub.symm u) := hu
          cases hsymm : e_sub.symm u with
          | inl y =>
            have hy_mem : c ∈ lm y := by
              rw [hsymm] at hu'
              exact hu'
            rcases hcovm y hy_mem with hpath_y | ⟨x, hx_mem, hx_reach⟩
            · left
              have hp1 := hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨.inl y, hy_mem⟩
                (hlift_c_s y hy_mem hpath_y)
              have heq_u : (⟨e_sub (.inl y), by
                  simp only [mem_charVerts_iff, st_next, e_sub.symm_apply_apply]
                  exact hy_mem⟩ : charVerts st_next.labeling c) = ⟨u, hu⟩ :=
                Subtype.ext (by
                  dsimp only
                  rw [← hsymm, e_sub.apply_symm_apply])
              rwa [heq_u] at hp1
            · rcases List.mem_cons.mp hx_mem with rfl | hx_rem'
              · left
                obtain ⟨hmem_y, hpath_y⟩ := hrc_new_s (.inl y)
                  (Or.inr (Or.inr ⟨y, rfl, hx_reach⟩))
                have hp1 := hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨.inl y, hmem_y⟩ hpath_y
                have heq_u : (⟨e_sub (.inl y), by
                    simp only [mem_charVerts_iff, st_next, e_sub.symm_apply_apply]
                    exact hmem_y⟩ : charVerts st_next.labeling c) = ⟨u, hu⟩ :=
                  Subtype.ext (by
                    dsimp only
                    rw [← hsymm, e_sub.apply_symm_apply])
                rwa [heq_u] at hp1
              · right
                refine ⟨x, hx_rem', ?_⟩
                rw [transport_support_reach_iff, hsymm]
                dsimp [lift_next]
                rw [e_sub.symm_apply_apply]
                exact reflTransGen_subdivideSupport_inl hx_reach
          | inr b =>
            left
            have hor : e_sub.symm u = .inr false ∨ e_sub.symm u = .inr true ∨
                ∃ y, e_sub.symm u = .inl y ∧ ReflTransGen Gm.support.Adj a₂ y := by
              cases b with
              | false => exact Or.inl hsymm
              | true => exact Or.inr (Or.inl hsymm)
            obtain ⟨hmem_b, hpath_b⟩ := hrc_new_s (e_sub.symm u) hor
            have hp1 := hlift_path_next ⟨rc_sub, hrc_s⟩ ⟨e_sub.symm u, hmem_b⟩ hpath_b
            have heq_u : (⟨e_sub (e_sub.symm u), by
                rw [e_sub.apply_symm_apply]
                exact hu⟩ : charVerts st_next.labeling c) = ⟨u, hu⟩ :=
              Subtype.ext (e_sub.apply_symm_apply u)
            rwa [heq_u] at hp1)
    have harc_step : st_next.net.transfer.arcCount = st.net.transfer.arcCount + 1 := by
      rw [transport_arcCount]
      exact arcCount_subdivideTransferGraph Gm.transfer
    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      rw [h10]
      dsimp only [st_next, m]
      rw [hm_next_eq]
      omega
    · simp only [List.length_cons]
      dsimp only [st_next] at h11
      have hch_le' : chain.length ≤ st.numVerts + 2 * (rem'.length + 1) := by omega
      have hmul_eq : m_next + 2 * rem'.length = st.numVerts + 2 * (rem'.length + 1) := by omega
      rw [hmul_eq] at h11
      set B := st.numVerts + 2 * (rem'.length + 1) + 2 * Fintype.card C + 1
      calc
        (greedyInnerLoopExec c rem' st_next rc_next aprev_next lift_next).graphSteps
            ≤ st.graphSteps + chain.length + 2 * Fintype.card C + 1 + rem'.length * B := h11
        _ ≤ st.graphSteps + B + rem'.length * B := by
              have hstep_B : chain.length + 2 * Fintype.card C + 1 ≤ B := by
                dsimp only [B]
                omega
              omega
        _ = st.graphSteps + (rem'.length + 1) * B := by ring
    · simp only [List.length_cons]
      dsimp only [st_next] at h12
      set B_idx := Fintype.card V + (d_pow + 1) + 2 * Fintype.card C + 1
      calc
        (greedyInnerLoopExec c rem' st_next rc_next aprev_next lift_next).indexedSteps
            ≤ st.indexedSteps + Fintype.card V + bsearchSt + 2 * Fintype.card C + 1 +
                rem'.length * B_idx := h12
        _ ≤ st.indexedSteps + B_idx + rem'.length * B_idx := by
              have hstep_idx : Fintype.card V + bsearchSt + 2 * Fintype.card C + 1 ≤ B_idx := by
                dsimp only [B_idx]
                omega
              omega
        _ = st.indexedSteps + (rem'.length + 1) * B_idx := by ring


end InstrumentedGreedyExecution

end Papers.arxiv_2312_02962
