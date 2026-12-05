module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13498.Defs
public import Papers.arxiv_2310_13498.VertexArena
public import Papers.arxiv_2310_13498.UniversalTreeEmbed
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Universal-Tree Progress Measures, Lifting, and Edge Subdivision for Parity Games

Formalizes the foundational half of the Jurdziński–Lazić (2017) universal-tree progress-measure
solver for finite parity games (paired with Zielonka completeness in `ParityGameZielonka.lean`):

* Computable list lattice operations (`utOptMinList`, `utOptMaxList`) on `UTree h b ∪ {⊤}`.
* Vertex-priority parity games `VParityGame V`, progress measures `IsProgressMeasure`, and
  soundness (`isProgressMeasure_sound`).
* Uniform progress trees `IsProgressTree` over vertex blocks and embedding into `UTree h b` via
  `embedPTree` (`progressMeasure_of_isProgressTree`, `isProgressTree_eveWinsPosFrom`).
* Monotone lifting operator `vLiftAll` and convergence within `|V| * |UTree h b|` rounds
  (`vLiftAll_iter_converges`).
* Edge-subdivision equivalence `edgeToVertexGame` from edge-priority `ParityGame` to
  `VParityGame` (`edgeToVertexGame_eveWinsFrom_iff`).

## Main definitions

* `Papers.arxiv_2310_13498.utOptMinList`, `Papers.arxiv_2310_13498.utOptMaxList`:
  computable list minimum/maximum on `UTree h b ∪ {⊤}`.
* `Papers.arxiv_2310_13498.VParityGame`: finite vertex-priority parity game on `VertexArena V`.
* `Papers.arxiv_2310_13498.VParityGame.IsProgressMeasure`,
  `Papers.arxiv_2310_13498.VParityGame.IsProgressTree`,
  `Papers.arxiv_2310_13498.VParityGame.vLiftVert`,
  `Papers.arxiv_2310_13498.VParityGame.vLiftAll`: progress measures, progress trees, and
  monotone lifting.
* `Papers.arxiv_2310_13498.edgeToVertexGame`: edge-subdivision reduction from `ParityGame` to
  `VParityGame`.

## Main results

* `Papers.arxiv_2310_13498.VParityGame.isProgressMeasure_sound`: progress measures witness
  positional Eve winning strategies on all finite-valued vertices.
* `Papers.arxiv_2310_13498.VParityGame.progressMeasure_of_isProgressTree`: universal-tree
  embedding converts any progress tree with `< 2 ^ (b + 1)` leaves into a valid progress measure.
* `Papers.arxiv_2310_13498.VParityGame.vLiftAll_iter_converges`: monotone least fixed-point
  convergence within `|V| * |UTree h b|` iterations.
* `Papers.arxiv_2310_13498.edgeToVertexGame_eveWinsFrom_iff`: `edgeToVertexGame` preserves
  `EveWins`.
-/

public section

open Filter

namespace Papers.arxiv_2310_13498

/-! ### List Lattice Operations and Prefix Monotonicity on `UTree h b ∪ {⊤}` -/

theorem isUTreeOpt_utOptMin {h b : ℕ} {x y : Option (List (List Bool))}
    (hx : IsUTreeOpt h b x) (hy : IsUTreeOpt h b y) : IsUTreeOpt h b (utOptMin x y) := by
  rcases utOptMin_eq_left_or_right x y with hEq | hEq <;> rw [hEq] <;> assumption

theorem isUTreeOpt_utOptMax {h b : ℕ} {x y : Option (List (List Bool))}
    (hx : IsUTreeOpt h b x) (hy : IsUTreeOpt h b y) : IsUTreeOpt h b (utOptMax x y) := by
  rcases utOptMax_eq_left_or_right x y with hEq | hEq <;> rw [hEq] <;> assumption

theorem utOptLe_utOptMin_iff (a b c : Option (List (List Bool))) :
    utOptLe (utOptMin a b) c ↔ utOptLe a c ∨ utOptLe b c := by
  cases h : utOptLeBool a b with
  | true =>
    rw [utOptMin_of_leBool_true h]
    have hab := (utOptLeBool_eq_true_iff a b).mp h
    exact ⟨Or.inl, fun h' ↦ h'.elim id (utOptLe_trans hab)⟩
  | false =>
    rw [utOptMin_of_leBool_false h]
    have hba : utOptLe b a := (utOptLe_total a b).resolve_left fun h1 ↦ by
      rw [(utOptLeBool_eq_true_iff a b).mpr h1] at h; exact Bool.noConfusion h
    exact ⟨Or.inr, fun h' ↦ h'.elim (utOptLe_trans hba) id⟩

theorem utOptLe_utOptMax_iff (a b c : Option (List (List Bool))) :
    utOptLe (utOptMax a b) c ↔ utOptLe a c ∧ utOptLe b c := by
  cases h : utOptLeBool a b with
  | true =>
    rw [utOptMax_of_leBool_true h]
    have hab := (utOptLeBool_eq_true_iff a b).mp h
    exact ⟨fun hbc ↦ ⟨utOptLe_trans hab hbc, hbc⟩, fun h' ↦ h'.2⟩
  | false =>
    rw [utOptMax_of_leBool_false h]
    have hba : utOptLe b a := (utOptLe_total a b).resolve_left fun h1 ↦ by
      rw [(utOptLeBool_eq_true_iff a b).mpr h1] at h; exact Bool.noConfusion h
    exact ⟨fun hac ↦ ⟨hac, utOptLe_trans hba hac⟩, fun h' ↦ h'.1⟩

/-- Minimum of a list of optional universal-tree values (`none` if empty). -/
@[expose] def utOptMinList : List (Option (List (List Bool))) → Option (List (List Bool))
  | [] => none
  | x :: xs => utOptMin x (utOptMinList xs)

/-- `utOptMinList` of the empty list is `none` (`⊤`). -/
@[simp] theorem utOptMinList_nil : utOptMinList [] = none := rfl

/-- `utOptMinList` on a cons cell. -/
@[simp] theorem utOptMinList_cons (x : Option (List (List Bool)))
    (xs : List (Option (List (List Bool)))) :
    utOptMinList (x :: xs) = utOptMin x (utOptMinList xs) := rfl

/-- Maximum of a list of optional universal-tree values (`some (minUTree h b)` if empty). -/
@[expose] def utOptMaxList (h b : ℕ) :
    List (Option (List (List Bool))) → Option (List (List Bool))
  | [] => some (minUTree h b)
  | x :: xs => utOptMax x (utOptMaxList h b xs)

/-- `utOptMaxList` of the empty list is `some (minUTree h b)`. -/
@[simp] theorem utOptMaxList_nil (h b : ℕ) : utOptMaxList h b [] = some (minUTree h b) := rfl

/-- `utOptMaxList` on a cons cell. -/
@[simp] theorem utOptMaxList_cons (h b : ℕ) (x : Option (List (List Bool)))
    (xs : List (Option (List (List Bool)))) :
    utOptMaxList h b (x :: xs) = utOptMax x (utOptMaxList h b xs) := rfl

theorem isUTreeOpt_utOptMinList {h b : ℕ} {l : List (Option (List (List Bool)))}
    (hl : ∀ x ∈ l, IsUTreeOpt h b x) : IsUTreeOpt h b (utOptMinList l) := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    exact isUTreeOpt_utOptMin (hl x List.mem_cons_self)
      (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

theorem isUTreeOpt_utOptMaxList {h b : ℕ} {l : List (Option (List (List Bool)))}
    (hl : ∀ x ∈ l, IsUTreeOpt h b x) : IsUTreeOpt h b (utOptMaxList h b l) := by
  induction l with
  | nil => exact isUTreeLeaf_minUTree h b
  | cons x xs ih =>
    exact isUTreeOpt_utOptMax (hl x List.mem_cons_self)
      (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))

theorem utOptLe_utOptMinList_iff {l : List (Option (List (List Bool)))}
    (hne : l ≠ []) {c : Option (List (List Bool))} :
    utOptLe (utOptMinList l) c ↔ ∃ x ∈ l, utOptLe x c := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [utOptMinList, List.mem_singleton, exists_eq_left]
      rw [utOptLe_utOptMin_iff]
      constructor
      · rintro (h | h)
        · exact h
        · cases c with
          | none => exact trivial
          | some _ => exact False.elim h
      · exact Or.inl
    | cons y ys =>
      rw [utOptMinList, utOptLe_utOptMin_iff, ih (List.cons_ne_nil _ _)]
      constructor
      · rintro (hx | ⟨z, hz, hzc⟩)
        · exact ⟨x, List.mem_cons_self, hx⟩
        · exact ⟨z, List.mem_cons_of_mem _ hz, hzc⟩
      · rintro ⟨z, hz, hzc⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl hzc
        · exact Or.inr ⟨z, hz', hzc⟩

theorem utOptLe_utOptMaxList_iff {h b : ℕ} {l : List (Option (List (List Bool)))}
    {c : Option (List (List Bool))} (hc : IsUTreeOpt h b c) :
    utOptLe (utOptMaxList h b l) c ↔ ∀ x ∈ l, utOptLe x c := by
  induction l with
  | nil =>
    simp only [utOptMaxList, List.not_mem_nil, IsEmpty.forall_iff, implies_true, iff_true]
    cases c with
    | none => trivial
    | some cl => exact minUTree_le hc
  | cons x xs ih =>
    rw [utOptMaxList, utOptLe_utOptMax_iff, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- `utOptMinList` depends only on the set of elements (for nonempty lists). -/
theorem utOptMinList_eq_of_mem_iff {l₁ l₂ : List (Option (List (List Bool)))}
    (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    utOptMinList l₁ = utOptMinList l₂ := by
  apply utOptLe_antisymm
  · rw [utOptLe_utOptMinList_iff hne₁]
    obtain ⟨x, hx₂, hle⟩ := (utOptLe_utOptMinList_iff hne₂).mp (utOptLe_refl _)
    exact ⟨x, (hmem x).mpr hx₂, hle⟩
  · rw [utOptLe_utOptMinList_iff hne₂]
    obtain ⟨x, hx₁, hle⟩ := (utOptLe_utOptMinList_iff hne₁).mp (utOptLe_refl _)
    exact ⟨x, (hmem x).mp hx₁, hle⟩

/-- `utOptMaxList` depends only on the set of valid elements. -/
theorem utOptMaxList_eq_of_mem_iff {h b : ℕ} {l₁ l₂ : List (Option (List (List Bool)))}
    (hv₁ : ∀ x ∈ l₁, IsUTreeOpt h b x) (hv₂ : ∀ x ∈ l₂, IsUTreeOpt h b x)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    utOptMaxList h b l₁ = utOptMaxList h b l₂ := by
  apply utOptLe_antisymm
  · rw [utOptLe_utOptMaxList_iff (isUTreeOpt_utOptMaxList hv₂)]
    intro x hx₁
    exact (utOptLe_utOptMaxList_iff (isUTreeOpt_utOptMaxList hv₂)).mp (utOptLe_refl _)
      x ((hmem x).mp hx₁)
  · rw [utOptLe_utOptMaxList_iff (isUTreeOpt_utOptMaxList hv₁)]
    intro x hx₂
    exact (utOptLe_utOptMaxList_iff (isUTreeOpt_utOptMaxList hv₁)).mp (utOptLe_refl _)
      x ((hmem x).mpr hx₂)

theorem utLe_take_of_utLe {k : ℕ} {u v : List (List Bool)} (hle : utLe u v) :
    utLe (u.take k) (v.take k) := by
  induction k generalizing u v with
  | zero => exact utLe_refl []
  | succ k ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact utLe_refl []
      | cons _ _ => exact utLe_nil_left _
    | cons s ss =>
      cases v with
      | nil => exact absurd hle (utLe_cons_nil s ss)
      | cons t ts =>
        simp only [List.take_succ_cons, utLe_cons_cons_iff] at hle ⊢
        cases hst : bitStrCmp s t with
        | lt => simp
        | eq => rw [hst] at hle; exact ih hle
        | gt => rw [hst] at hle; simp at hle

/-! ### Vertex-Priority Parity Games -/

/-- A finite vertex-priority parity game on a `VertexArena V`. -/
structure VParityGame (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Underlying finite game arena without dead ends. -/
  arena : VertexArena V
  /-- Vertex priority assignment. -/
  prio : V → ℕ
  /-- Upper bound on vertex priorities. -/
  maxPrio : ℕ
  /-- Every vertex priority is at most `maxPrio`. -/
  prio_le : ∀ v, prio v ≤ maxPrio

namespace VParityGame

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A history-dependent strategy for Eve in `G`. -/
@[expose] def IsValidEve (G : VParityGame V) (σ : List V → V → V) : Prop :=
  ∀ h v, G.arena.isEve v = true → σ h v ∈ G.arena.edges v

/-- A play `π` follows Eve's history-dependent strategy `σ`. -/
@[expose] def FollowsEve (G : VParityGame V) (σ : List V → V → V) (π : ℕ → V) : Prop :=
  ∀ n, G.arena.isEve (π n) = true → π (n + 1) = σ (List.ofFn fun i : Fin n ↦ π i.1) (π n)

/-- Eve wins `G` from `v₀` via a history-dependent strategy. -/
@[expose] def EveWinsFrom (G : VParityGame V) (v₀ : V) : Prop :=
  ∃ σ : List V → V → V, G.IsValidEve σ ∧
    ∀ π, G.arena.IsPlayFrom v₀ π → G.FollowsEve σ π → SatisfiesParity fun n ↦ G.prio (π n)

/-- Eve wins `G` from `v₀` via a positional strategy. -/
@[expose] def EveWinsPosFrom (G : VParityGame V) (v₀ : V) : Prop :=
  ∃ σ : V → V, G.arena.IsValidPosEve σ ∧
    ∀ π, G.arena.IsPlayFrom v₀ π → G.arena.FollowsPosEve σ π → SatisfiesParity fun n ↦ G.prio (π n)

/-- Adam wins `G` from `v₀` via a positional strategy `τ`. -/
@[expose] def AdamWinsPosWith (G : VParityGame V) (τ : V → V) (v₀ : V) : Prop :=
  (∀ v, G.arena.isEve v = false → τ v ∈ G.arena.edges v) ∧
    ∀ π, G.arena.IsPlayFrom v₀ π →
      (∀ n, G.arena.isEve (π n) = false → π (n + 1) = τ (π n)) →
      ¬ SatisfiesParity fun n ↦ G.prio (π n)

theorem eveWinsFrom_of_pos {G : VParityGame V} {v₀ : V} (h : G.EveWinsPosFrom v₀) :
    G.EveWinsFrom v₀ := by
  obtain ⟨σ, hval, hwin⟩ := h
  exact ⟨fun _ v ↦ σ v, fun _ v ho ↦ hval v ho, fun π hp hf ↦ hwin π hp hf⟩

/-- Playing an Eve strategy against a positional Adam strategy produces a play, so Eve cannot win
from any vertex where Adam has a winning positional strategy `τ`. -/
theorem not_eveWinsFrom_of_adamWinsPosWith {G : VParityGame V} {τ : V → V} {v₀ : V}
    (hA : G.AdamWinsPosWith τ v₀) : ¬ G.EveWinsFrom v₀ := by
  rintro ⟨σ, hσv, hσw⟩
  obtain ⟨hτv, hτw⟩ := hA
  let stepHist : List V × V → List V × V := fun ⟨h, v⟩ ↦
    (h ++ [v], if G.arena.isEve v = true then σ h v else τ v)
  let state : ℕ → List V × V := fun n ↦ stepHist^[n] ([], v₀)
  let π : ℕ → V := fun n ↦ (state n).2
  have hstate_succ : ∀ n, state (n + 1) = stepHist (state n) := fun n ↦
    Function.iterate_succ_apply' stepHist n ([], v₀)
  have hhist_eq : ∀ n, (state n).1 = List.ofFn fun i : Fin n ↦ π i.1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstate_succ n]
      dsimp only [stepHist]
      rw [ih]
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp only [List.length_ofFn] at hk2
      rw [List.getElem_ofFn]
      by_cases hkn : k < n
      · rw [List.getElem_append_left (by simp [hkn]), List.getElem_ofFn]
      · have hkeq : k = n := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]
        simp [π]
  have hstep : ∀ n, π (n + 1) =
      if G.arena.isEve (π n) = true then σ (List.ofFn fun i : Fin n ↦ π i.1) (π n)
      else τ (π n) := by
    intro n
    dsimp only [π]
    rw [hstate_succ n]
    dsimp only [stepHist]
    rw [hhist_eq n]
  have hplay : G.arena.IsPlayFrom v₀ π := by
    refine ⟨rfl, fun n ↦ ?_⟩
    rw [hstep n]
    split_ifs with ho
    · exact hσv _ (π n) ho
    · exact hτv (π n) (Bool.eq_false_iff.mpr ho)
  have hfE : G.FollowsEve σ π := fun n ho ↦ by rw [hstep n, ite_eq_left ho]
  have hfA : ∀ n, G.arena.isEve (π n) = false → π (n + 1) = τ (π n) := fun n ho ↦ by
    rw [hstep n, ite_eq_right (by simp [ho])]
  exact hτw π hplay hfA (hσw π hplay hfE)

/-- Restrict a vertex-priority parity game to a closed subset `U` with a new priority cap `d'`. -/
@[expose] def restrict (G : VParityGame V) (U : Finset V)
    (hclosed : ∀ v ∈ U, ∃ u ∈ G.arena.edges v, u ∈ U) (d' : ℕ)
    (hprio : ∀ v ∈ U, G.prio v ≤ d') : VParityGame { v : V // v ∈ U } where
  arena := G.arena.restrict U hclosed
  prio v := G.prio v.1
  maxPrio := d'
  prio_le v := hprio v.1 v.2

/-- Underlying arena of `VParityGame.restrict`. -/
@[simp] theorem restrict_arena (G : VParityGame V) (U : Finset V)
    (hclosed : ∀ v ∈ U, ∃ u ∈ G.arena.edges v, u ∈ U) (d' : ℕ)
    (hprio : ∀ v ∈ U, G.prio v ≤ d') :
    (G.restrict U hclosed d' hprio).arena = G.arena.restrict U hclosed := rfl

/-- Priority function of `VParityGame.restrict`. -/
@[simp] theorem restrict_prio (G : VParityGame V) (U : Finset V)
    (hclosed : ∀ v ∈ U, ∃ u ∈ G.arena.edges v, u ∈ U) (d' : ℕ)
    (hprio : ∀ v ∈ U, G.prio v ≤ d') (v : { v : V // v ∈ U }) :
    (G.restrict U hclosed d' hprio).prio v = G.prio v.1 := rfl

/-- Maximum priority cap of `VParityGame.restrict`. -/
@[simp] theorem restrict_maxPrio (G : VParityGame V) (U : Finset V)
    (hclosed : ∀ v ∈ U, ∃ u ∈ G.arena.edges v, u ∈ U) (d' : ℕ)
    (hprio : ∀ v ∈ U, G.prio v ≤ d') :
    (G.restrict U hclosed d' hprio).maxPrio = d' := rfl

/-- Shifting a priority sequence by a constant offset preserves parity acceptance. -/
theorem satisfiesParity_shift {p : ℕ → ℕ} (N : ℕ) :
    SatisfiesParity (fun j ↦ p (N + j)) ↔ SatisfiesParity p := by
  have hfreq : ∀ m, (∃ᶠ j in atTop, p (N + j) = m) ↔ (∃ᶠ n in atTop, p n = m) := by
    intro m
    simp only [frequently_atTop]
    constructor
    · intro h K
      obtain ⟨j, hj, hEq⟩ := h K
      exact ⟨N + j, by omega, hEq⟩
    · intro h K
      obtain ⟨n, hn, hEq⟩ := h (N + K)
      exact ⟨n - N, by omega, by rw [Nat.add_sub_of_le (by omega)]; exact hEq⟩
  have hev : ∀ m, (∀ᶠ j in atTop, p (N + j) ≤ m) ↔ (∀ᶠ n in atTop, p n ≤ m) := by
    intro m
    simp only [eventually_atTop]
    constructor
    · rintro ⟨K, hK⟩
      exact ⟨N + K, fun n hn ↦ by
        have := hK (n - N) (by omega)
        rwa [Nat.add_sub_of_le (by omega)] at this⟩
    · rintro ⟨K, hK⟩
      exact ⟨K, fun j hj ↦ hK (N + j) (by omega)⟩
  constructor
  · rintro ⟨m, hm, hf, hb⟩
    exact ⟨m, hm, (hfreq m).mp hf, (hev m).mp hb⟩
  · rintro ⟨m, hm, hf, hb⟩
    exact ⟨m, hm, (hfreq m).mpr hf, (hev m).mpr hb⟩

/-! ### Progress Measures and Soundness -/

/-- A valid universal-tree progress measure `μ : V → Option (List (List Bool))` on `UTree h b`. -/
@[expose] def IsProgressMeasure (G : VParityGame V) (h b : ℕ)
    (μ : V → Option (List (List Bool))) : Prop :=
  (∀ v, IsUTreeOpt h b (μ v)) ∧
    ∀ v,
      (G.arena.isEve v = true → ∃ u ∈ G.arena.edges v, progLe h (G.prio v) (μ u) (μ v)) ∧
      (G.arena.isEve v = false → ∀ u ∈ G.arena.edges v, progLe h (G.prio v) (μ u) (μ v))

/-- **Soundness of universal-tree progress measures:** if `μ` is a valid progress measure on
`UTree h b`, then Eve has a positional winning strategy from every vertex with `μ v ≠ none`. -/
theorem isProgressMeasure_sound {G : VParityGame V} {h b : ℕ}
    {μ : V → Option (List (List Bool))} (hμ : G.IsProgressMeasure h b μ)
    {v₀ : V} (hv₀ : μ v₀ ≠ none) : G.EveWinsPosFrom v₀ := by
  classical
  let σ : V → V := fun v ↦
    if ho : G.arena.isEve v = true then ((hμ.2 v).1 ho).choose
    else (G.arena.nonempty_edges v).choose
  refine ⟨σ, fun v ho ↦ by simp only [σ, dite_eq_left ho]; exact ((hμ.2 v).1 ho).choose_spec.1,
    fun π hplay hfol ↦ ?_⟩
  have hstep : ∀ n, progLe h (G.prio (π n)) (μ (π (n + 1))) (μ (π n)) := by
    intro n
    by_cases ho : G.arena.isEve (π n) = true
    · rw [hfol n ho]
      simp only [σ, dite_eq_left ho]
      exact ((hμ.2 (π n)).1 ho).choose_spec.2
    · exact (hμ.2 (π n)).2 (Bool.eq_false_iff.mpr ho) (π (n + 1)) (hplay.2 n)
  have hne : ∀ n, μ (π n) ≠ none := by
    intro n
    induction n with
    | zero => rwa [hplay.1]
    | succ n ih =>
      intro hnone
      have hs := hstep n
      rw [hnone] at hs
      cases hprev : μ (π n) with
      | none => exact ih hprev
      | some _ => rw [hprev] at hs; exact hs
  let t : ℕ → List (List Bool) := fun n ↦ (μ (π n)).get (Option.isSome_iff_ne_none.mpr (hne n))
  have ht_eq : ∀ n, μ (π n) = some (t n) := fun n ↦ (Option.some_get _).symm
  have ht_val : ∀ n, IsUTreeLeaf h b (t n) := fun n ↦ by
    have := hμ.1 (π n); rwa [ht_eq n] at this
  by_contra hnot
  obtain ⟨m, hmf, hmb⟩ := exists_max_infOcc_of_bdd (fun n ↦ G.prio_le (π n))
  have hodd : m % 2 = 1 := by
    by_contra hev
    have hmev : Even m := Nat.even_iff.mpr (by omega)
    exact hnot ⟨m, hmev, hmf, hmb⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmb
  let k := h - m / 2
  have hdecr_le : ∀ n ≥ N, utLe ((t (n + 1)).take k) ((t n).take k) := by
    intro n hn
    have hst := hstep n
    rw [ht_eq n, ht_eq (n + 1)] at hst
    have hle_k : k ≤ h - G.prio (π n) / 2 := by
      have : G.prio (π n) / 2 ≤ m / 2 := Nat.div_le_div_right (hN n hn)
      omega
    have hfull : utLe ((t (n + 1)).take (h - G.prio (π n) / 2))
        ((t n).take (h - G.prio (π n) / 2)) := by
      by_cases hev : G.prio (π n) % 2 = 0
      · exact (progLe_some_some_even hev _ _).mp hst
      · exact (utLe_iff_lt_or_eq _ _).mpr (Or.inl ((progLe_some_some_odd hev _ _).mp hst))
    have htake := utLe_take_of_utLe (k := k) hfull
    rwa [List.take_take, List.take_take, Nat.min_eq_left hle_k] at htake
  have hdecr_lt : ∀ n ≥ N, G.prio (π n) = m → utLt ((t (n + 1)).take k) ((t n).take k) := by
    intro n _ hpm
    have hst := hstep n
    rw [ht_eq n, ht_eq (n + 1), hpm] at hst
    exact (progLe_some_some_odd (by omega) _ _).mp hst
  have hmono : ∀ {a b : ℕ}, N ≤ a → a ≤ b → utLe ((t b).take k) ((t a).take k) := by
    intro a b ha hab
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact utLe_refl _
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact utLe_refl _
      · exact utLe_trans (hdecr_le b (by omega)) (ih (by omega))
  -- Build an infinite strictly increasing sequence `idx j ≥ N` with `G.prio (π (idx j)) = m`.
  have hnext : ∀ K, ∃ n ≥ K, G.prio (π n) = m := fun K ↦ frequently_atTop.mp hmf K
  let idx : ℕ → ℕ := Nat.rec (hnext N).choose fun _ prev ↦ (hnext (prev + 1)).choose
  have hidx_ge : ∀ j, N ≤ idx j := by
    intro j; induction j with
    | zero => exact (hnext N).choose_spec.1
    | succ j ih => exact ih.trans ((Nat.le_succ _).trans (hnext _).choose_spec.1)
  have hidx_prio : ∀ j, G.prio (π (idx j)) = m := by
    intro j; cases j with
    | zero => exact (hnext N).choose_spec.2
    | succ j => exact (hnext _).choose_spec.2
  have hidx_succ : ∀ j, idx j + 1 ≤ idx (j + 1) := fun j ↦ (hnext (idx j + 1)).choose_spec.1
  have hstrict : ∀ {i j : ℕ}, i < j → utLt ((t (idx j)).take k) ((t (idx i)).take k) := by
    intro i j hij
    have hstep1 : utLt ((t (idx i + 1)).take k) ((t (idx i)).take k) :=
      hdecr_lt (idx i) (hidx_ge i) (hidx_prio i)
    have hge : idx i + 1 ≤ idx j := by
      have hinc : ∀ {a b}, a < b → idx a + 1 ≤ idx b := by
        intro a b hab
        induction b with
        | zero => omega
        | succ b ih =>
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt'
          · exact hidx_succ a
          · exact (ih hlt').trans ((Nat.le_succ _).trans (hidx_succ b))
      exact hinc hij
    exact utLt_of_le_of_lt (hmono (by have := hidx_ge i; omega) hge) hstep1
  -- All `(t (idx j)).take k` belong to the finite list `utList k b`, contradicting strict decrease.
  have hmem_ut : ∀ j, (t (idx j)).take k ∈ utList k b := by
    intro j
    rw [mem_utList_iff]
    refine ⟨by rw [List.length_take, (ht_val _).1]; omega,
      (bitsSum_take_le k _).trans (ht_val _).2⟩
  let f : ℕ → { x : List (List Bool) // x ∈ (utList k b).toFinset } :=
    fun j ↦ ⟨(t (idx j)).take k, List.mem_toFinset.mpr (hmem_ut j)⟩
  obtain ⟨i, j, hne_ij, heq_f⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : (t (idx i)).take k = (t (idx j)).take k := congrArg Subtype.val heq_f
  rcases Nat.lt_or_gt_of_ne hne_ij with hlt | hgt
  · have hlt' := hstrict hlt; rw [heq] at hlt'; exact absurd hlt' (utLt_irrefl _)
  · have hlt' := hstrict hgt; rw [heq] at hlt'; exact absurd hlt' (utLt_irrefl _)

/-! ### Progress Trees over Vertex Blocks and Universal Tree Embedding -/

/-- A uniform ordered tree `T : PTree (Finset V)` of height `h` certifying Eve's winning region
`W` in `G`. -/
@[expose] def IsProgressTree (G : VParityGame V) (h : ℕ) (W : Finset V)
    (T : PTree (Finset V)) : Prop :=
  T.IsUniform h ∧
    (∀ S ∈ T.leaves, S.Nonempty) ∧
    T.leaves.Pairwise Disjoint ∧
    (∀ v, v ∈ W ↔ ∃ S ∈ T.leaves, v ∈ S) ∧
    ∀ v ∈ W, ∀ Sv ∈ T.leaves, v ∈ Sv →
      (G.arena.isEve v = true →
        ∃ u ∈ G.arena.edges v, ∃ Su ∈ T.leaves, u ∈ Su ∧
          if G.prio v % 2 = 0 then T.WeakLeftOf (h - G.prio v / 2) Su Sv
          else T.LeftOf (h - G.prio v / 2) Su Sv) ∧
      (G.arena.isEve v = false →
        ∀ u ∈ G.arena.edges v, ∃ Su ∈ T.leaves, u ∈ Su ∧
          if G.prio v % 2 = 0 then T.WeakLeftOf (h - G.prio v / 2) Su Sv
          else T.LeftOf (h - G.prio v / 2) Su Sv)

private theorem leaves_nodup_of_pairwise_disjoint {α : Type*} {l : List (Finset α)}
    (hne : ∀ S ∈ l, S.Nonempty) (hpw : l.Pairwise Disjoint) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons S rest ih =>
    obtain ⟨hdisj, hpw'⟩ := List.pairwise_cons.mp hpw
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_,
      ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)) hpw'⟩
    obtain ⟨v, hv⟩ := hne S List.mem_cons_self
    exact Finset.disjoint_left.mp (hdisj S hmem) hv hv

theorem pTree_numLeaves_le_card {α : Type*} {W : Finset α}
    {T : PTree (Finset α)} (hne : ∀ S ∈ T.leaves, S.Nonempty) (hpw : T.leaves.Pairwise Disjoint)
    (hcov : ∀ v, v ∈ W ↔ ∃ S ∈ T.leaves, v ∈ S) :
    T.numLeaves ≤ W.card := by
  classical
  rw [← T.length_leaves_eq_numLeaves]
  have hsub : ∀ S ∈ T.leaves, S ⊆ W := fun S hS v hv ↦ (hcov v).mpr ⟨S, hS, hv⟩
  have hmem_fold : ∀ (l : List (Finset α)) (x : α),
      x ∈ l.foldr (· ∪ ·) (∅ : Finset α) → ∃ R ∈ l, x ∈ R := by
    intro l x hx
    induction l with
    | nil => simp at hx
    | cons R rs ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hx
      rcases hx with h1 | h2
      · exact ⟨R, List.mem_cons_self, h1⟩
      · obtain ⟨R', hR', hxR'⟩ := ih h2
        exact ⟨R', List.mem_cons_of_mem _ hR', hxR'⟩
  have haux : ∀ l : List (Finset α),
      (∀ S ∈ l, S.Nonempty) → l.Pairwise Disjoint → (∀ S ∈ l, S ⊆ W) →
      l.length ≤ (l.foldr (· ∪ ·) (∅ : Finset α)).card ∧
        l.foldr (· ∪ ·) (∅ : Finset α) ⊆ W := by
    intro l hne' hpw' hsub'
    induction l with
    | nil => simp
    | cons S rest ih =>
      obtain ⟨hdisj, hpw_r⟩ := List.pairwise_cons.mp hpw'
      obtain ⟨hlen_r, hsub_r⟩ := ih (fun x hx ↦ hne' x (List.mem_cons_of_mem _ hx)) hpw_r
        (fun x hx ↦ hsub' x (List.mem_cons_of_mem _ hx))
      have hdisj_fold : Disjoint S (rest.foldr (· ∪ ·) (∅ : Finset α)) := by
        rw [Finset.disjoint_left]
        intro x hxS hxF
        obtain ⟨R, hR, hxR⟩ := hmem_fold rest x hxF
        exact Finset.disjoint_left.mp (hdisj R hR) hxS hxR
      refine ⟨?_, Finset.union_subset (hsub' S List.mem_cons_self) hsub_r⟩
      rw [List.length_cons, List.foldr_cons, Finset.card_union_of_disjoint hdisj_fold]
      have hpos := (hne' S List.mem_cons_self).card_pos
      omega
  obtain ⟨hlen, hfold_sub⟩ := haux T.leaves hne hpw hsub
  exact hlen.trans (Finset.card_le_card hfold_sub)

/-- Embedding a progress tree `T` for `W` into `UTree h b` (when `T.numLeaves < 2 ^ (b + 1)`)
produces a valid universal-tree progress measure finite precisely on `W`. -/
theorem progressMeasure_of_isProgressTree {G : VParityGame V} {h b : ℕ} {W : Finset V}
    {T : PTree (Finset V)} (hT : G.IsProgressTree h W T) (hlt : T.numLeaves < 2 ^ (b + 1)) :
    ∃ μ : V → Option (List (List Bool)),
      G.IsProgressMeasure h b μ ∧ ∀ v, μ v ≠ none ↔ v ∈ W := by
  classical
  obtain ⟨hUnif, hne, hpw, hcov, hstep⟩ := hT
  have hnd : T.leaves.Nodup := leaves_nodup_of_pairwise_disjoint hne hpw
  obtain ⟨hmap, hval⟩ := embedPTree_valid hUnif hlt
  let μ : V → Option (List (List Bool)) := fun v ↦
    if hmem : ∃ p ∈ embedPTree h b T, v ∈ p.1 then some hmem.choose.2 else none
  have huniq : ∀ {v : V} {S₁ S₂ : Finset V}, S₁ ∈ T.leaves → S₂ ∈ T.leaves →
      v ∈ S₁ → v ∈ S₂ → S₁ = S₂ := by
    intro v S₁ S₂ h1 h2 hv1 hv2
    by_contra hneS
    have hdisj : Disjoint S₁ S₂ := by
      have hpw_el := List.pairwise_iff_getElem.mp hpw
      obtain ⟨i, hi, hSi⟩ := List.getElem_of_mem h1
      obtain ⟨j, hj, hSj⟩ := List.getElem_of_mem h2
      have hij : i ≠ j := by rintro rfl; exact hneS (hSi.symm.trans hSj)
      rcases Nat.lt_or_gt_of_ne hij with hlt' | hgt'
      · exact hSi ▸ hSj ▸ hpw_el i j hi hj hlt'
      · exact (hSi ▸ hSj ▸ hpw_el j i hj hi hgt').symm
    exact Finset.disjoint_left.mp hdisj hv1 hv2
  have hcode_uniq : ∀ {S : Finset V} {c₁ c₂ : List (List Bool)},
      (S, c₁) ∈ embedPTree h b T → (S, c₂) ∈ embedPTree h b T → c₁ = c₂ := by
    intro S c₁ c₂ h1 h2
    obtain ⟨i, hi, hci⟩ := List.getElem_of_mem h1
    obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem h2
    have hmap_nd : ((embedPTree h b T).map Prod.fst).Nodup := hmap ▸ hnd
    have hij : i = j := by
      have hget := List.nodup_iff_injective_getElem.mp hmap_nd
      have hi' : i < ((embedPTree h b T).map Prod.fst).length := by simp [hi]
      have hj' : j < ((embedPTree h b T).map Prod.fst).length := by simp [hj]
      have hfst : ((embedPTree h b T).map Prod.fst)[i]'hi' =
          ((embedPTree h b T).map Prod.fst)[j]'hj' := by
        simp only [List.getElem_map, hci, hcj]
      exact Fin.mk.inj (hget (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) hfst)
    subst hij
    exact (Prod.mk.inj (hci.symm.trans hcj)).2
  have hμ_spec : ∀ v S c, (S, c) ∈ embedPTree h b T → v ∈ S → μ v = some c := by
    intro v S c hp hvS
    have hex : ∃ p ∈ embedPTree h b T, v ∈ p.1 := ⟨(S, c), hp, hvS⟩
    simp only [μ, dite_eq_left hex]
    have hmem' := hex.choose_spec.1
    have hvS' := hex.choose_spec.2
    have hS_l : S ∈ T.leaves := hmap ▸ List.mem_map.mpr ⟨(S, c), hp, rfl⟩
    have hS'_l : hex.choose.1 ∈ T.leaves := hmap ▸ List.mem_map.mpr ⟨hex.choose, hmem', rfl⟩
    have hSeq : hex.choose.1 = S := huniq hS'_l hS_l hvS' hvS
    have hpair : (S, hex.choose.2) ∈ embedPTree h b T := by
      rw [← hSeq, Prod.mk.eta]; exact hmem'
    exact congrArg some (hcode_uniq hpair hp)
  have hμ_iff : ∀ v, μ v ≠ none ↔ v ∈ W := by
    intro v
    rw [hcov v]
    constructor
    · intro hne_v
      have hex : ∃ p ∈ embedPTree h b T, v ∈ p.1 := by
        by_contra hnot
        simp only [μ, dite_eq_right hnot] at hne_v
        exact hne_v rfl
      obtain ⟨p, hp, hvp⟩ := hex
      exact ⟨p.1, hmap ▸ List.mem_map.mpr ⟨p, hp, rfl⟩, hvp⟩
    · rintro ⟨S, hS, hvS⟩
      rw [← hmap, List.mem_map] at hS
      obtain ⟨⟨S', c⟩, hmem', hEq⟩ := hS
      dsimp only at hEq; subst hEq
      rw [hμ_spec v S' c hmem' hvS]
      simp
  refine ⟨μ, ⟨?_, ?_⟩, hμ_iff⟩
  · intro v
    by_cases hv : ∃ p ∈ embedPTree h b T, v ∈ p.1
    · simp only [μ, dite_eq_left hv]
      exact hval hv.choose hv.choose_spec.1
    · simp only [μ, dite_eq_right hv]; trivial
  · intro v
    by_cases hvW : v ∈ W
    · obtain ⟨Sv, hSv, hvSv⟩ := (hcov v).mp hvW
      have hSv' := hSv
      rw [← hmap, List.mem_map] at hSv'
      obtain ⟨⟨Sv', cv⟩, hcv_mem, hEqv⟩ := hSv'
      dsimp only at hEqv; subst hEqv
      have hμv : μ v = some cv := hμ_spec v Sv' cv hcv_mem hvSv
      have hst := hstep v hvW Sv' hSv hvSv
      have hbridge : ∀ {u Su}, Su ∈ T.leaves → u ∈ Su →
          (if G.prio v % 2 = 0 then T.WeakLeftOf (h - G.prio v / 2) Su Sv'
            else T.LeftOf (h - G.prio v / 2) Su Sv') →
          progLe h (G.prio v) (μ u) (μ v) := by
        intro u Su hSu huSu hrel
        have hSu' := hSu
        rw [← hmap, List.mem_map] at hSu'
        obtain ⟨⟨Su', cu⟩, hcu_mem, hEqu⟩ := hSu'
        dsimp only at hEqu; subst hEqu
        rw [hμ_spec u Su' cu hcu_mem huSu, hμv]
        by_cases hev : G.prio v % 2 = 0
        · rw [ite_eq_left hev] at hrel
          exact (progLe_some_some_even hev _ _).mpr
            ((embedPTree_order hUnif hlt hnd hcu_mem hcv_mem).2 hrel)
        · rw [ite_eq_right hev] at hrel
          exact (progLe_some_some_odd hev _ _).mpr
            ((embedPTree_order hUnif hlt hnd hcu_mem hcv_mem).1 hrel)
      constructor
      · intro ho
        obtain ⟨u, hue, Su, hSu, huSu, hrel⟩ := hst.1 ho
        exact ⟨u, hue, hbridge hSu huSu hrel⟩
      · intro ho u hue
        obtain ⟨Su, hSu, huSu, hrel⟩ := hst.2 ho u hue
        exact hbridge hSu huSu hrel
    · have hμv : μ v = none := by
        by_contra hne_v; exact hvW ((hμ_iff v).mp hne_v)
      rw [hμv]
      constructor
      · intro _
        obtain ⟨u, hue⟩ := G.arena.nonempty_edges v
        exact ⟨u, hue, trivial⟩
      · intro _ u _; trivial

/-- Every vertex in a progress tree `T` for `G` is won positionally by Eve. -/
theorem isProgressTree_eveWinsPosFrom {G : VParityGame V} {h : ℕ} {W : Finset V}
    {T : PTree (Finset V)} (hT : G.IsProgressTree h W T) {v : V} (hv : v ∈ W) :
    G.EveWinsPosFrom v := by
  let b := Nat.log 2 (Fintype.card V)
  have hlt : T.numLeaves < 2 ^ (b + 1) := by
    have h1 := pTree_numLeaves_le_card hT.2.1 hT.2.2.1 hT.2.2.2.1
    have h2 : W.card ≤ Fintype.card V := Finset.card_le_univ W
    have h3 : Fintype.card V < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) _
    omega
  obtain ⟨μ, hμ, hiff⟩ := progressMeasure_of_isProgressTree hT hlt
  exact isProgressMeasure_sound hμ ((hiff v).mpr hv)

/-! ### Monotone Lifting Operator and Least Fixed-Point Convergence -/

/-- One vertex update of the universal-tree progress-measure lifting operator. -/
@[expose] noncomputable def vLiftVert (G : VParityGame V) (h b : ℕ)
    (μ : V → Option (List (List Bool))) (v : V) : Option (List (List Bool)) :=
  let vals := (G.arena.edges v).toList.map fun u ↦ liftVal h b (G.prio v) (μ u)
  if G.arena.isEve v = true then utOptMinList vals else utOptMaxList h b vals

/-- Simultaneous lifting of all vertices in `G`. -/
@[expose] noncomputable def vLiftAll (G : VParityGame V) (h b : ℕ)
    (μ : V → Option (List (List Bool))) : V → Option (List (List Bool)) :=
  fun v ↦ vLiftVert G h b μ v

/-- Pointwise evaluation of `vLiftAll`. -/
theorem vLiftAll_apply (G : VParityGame V) (h b : ℕ)
    (μ : V → Option (List (List Bool))) (v : V) :
    G.vLiftAll h b μ v = G.vLiftVert h b μ v := rfl

/-- Evaluation of `vLiftVert` at an Eve vertex. -/
theorem vLiftVert_of_isEve {G : VParityGame V} {h b : ℕ}
    {μ : V → Option (List (List Bool))} {v : V} (ho : G.arena.isEve v = true) :
    G.vLiftVert h b μ v =
      utOptMinList ((G.arena.edges v).toList.map fun u ↦ liftVal h b (G.prio v) (μ u)) := by
  simp [vLiftVert, ho]

/-- Evaluation of `vLiftVert` at an Adam vertex. -/
theorem vLiftVert_of_not_isEve {G : VParityGame V} {h b : ℕ}
    {μ : V → Option (List (List Bool))} {v : V} (ho : G.arena.isEve v = false) :
    G.vLiftVert h b μ v =
      utOptMaxList h b ((G.arena.edges v).toList.map fun u ↦ liftVal h b (G.prio v) (μ u)) := by
  simp [vLiftVert, ho]

theorem isUTreeOpt_vLiftAll {G : VParityGame V} {h b : ℕ}
    {μ : V → Option (List (List Bool))} (hμ : ∀ v, IsUTreeOpt h b (μ v)) (v : V) :
    IsUTreeOpt h b (G.vLiftAll h b μ v) := by
  simp only [vLiftAll, vLiftVert]
  have hv : ∀ x ∈ (G.arena.edges v).toList.map (fun u ↦ liftVal h b (G.prio v) (μ u)),
      IsUTreeOpt h b x := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    exact liftVal_valid (hμ u)
  split_ifs
  · exact isUTreeOpt_utOptMinList hv
  · exact isUTreeOpt_utOptMaxList hv

theorem utOptLe_vLiftAll_iff {G : VParityGame V} {h b : ℕ}
    {μ ν : V → Option (List (List Bool))}
    (hμ : ∀ v, IsUTreeOpt h b (μ v)) (hν : ∀ v, IsUTreeOpt h b (ν v)) (v : V) :
    utOptLe (G.vLiftAll h b μ v) (ν v) ↔
      (G.arena.isEve v = true → ∃ u ∈ G.arena.edges v, progLe h (G.prio v) (μ u) (ν v)) ∧
      (G.arena.isEve v = false → ∀ u ∈ G.arena.edges v, progLe h (G.prio v) (μ u) (ν v)) := by
  simp only [vLiftAll, vLiftVert]
  have hne : ((G.arena.edges v).toList.map fun u ↦ liftVal h b (G.prio v) (μ u)) ≠ [] := by
    obtain ⟨u, hu⟩ := G.arena.nonempty_edges v
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩)
  by_cases ho : G.arena.isEve v = true
  · rw [ite_eq_left ho, utOptLe_utOptMinList_iff hne]
    simp only [ho, true_implies, Bool.true_eq_false, IsEmpty.forall_iff, and_true, List.mem_map,
      Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hle⟩
      exact ⟨u, hu, (utOptLe_liftVal_iff (hμ u) (hν v)).mp hle⟩
    · rintro ⟨u, hu, hpr⟩
      exact ⟨_, ⟨u, hu, rfl⟩, (utOptLe_liftVal_iff (hμ u) (hν v)).mpr hpr⟩
  · have hof : G.arena.isEve v = false := Bool.eq_false_iff.mpr ho
    rw [ite_eq_right ho, utOptLe_utOptMaxList_iff (hν v)]
    simp only [hof, Bool.false_eq_true, IsEmpty.forall_iff, true_implies, true_and, List.mem_map,
      Finset.mem_toList]
    constructor
    · intro hall u hu
      exact (utOptLe_liftVal_iff (hμ u) (hν v)).mp (hall _ ⟨u, hu, rfl⟩)
    · rintro hall _ ⟨u, hu, rfl⟩
      exact (utOptLe_liftVal_iff (hμ u) (hν v)).mpr (hall u hu)

theorem vLiftAll_mono {G : VParityGame V} {h b : ℕ}
    {μ₁ μ₂ : V → Option (List (List Bool))}
    (h1 : ∀ v, IsUTreeOpt h b (μ₁ v)) (h2 : ∀ v, IsUTreeOpt h b (μ₂ v))
    (hle : ∀ v, utOptLe (μ₁ v) (μ₂ v)) (v : V) :
    utOptLe (G.vLiftAll h b μ₁ v) (G.vLiftAll h b μ₂ v) := by
  have h2' : ∀ w, IsUTreeOpt h b (G.vLiftAll h b μ₂ w) := G.isUTreeOpt_vLiftAll h2
  rw [G.utOptLe_vLiftAll_iff h1 h2' v]
  have href := (G.utOptLe_vLiftAll_iff h2 h2' v).mp (utOptLe_refl _)
  constructor
  · intro ho
    obtain ⟨u, hu, hpr⟩ := href.1 ho
    have hlv := (utOptLe_liftVal_iff (h2 u) (h2' v)).mpr hpr
    exact ⟨u, hu, (utOptLe_liftVal_iff (h1 u) (h2' v)).mp
      (utOptLe_trans (liftVal_mono (h1 u) (h2 u) (hle u)) hlv)⟩
  · intro ho u hu
    have hlv := (utOptLe_liftVal_iff (h2 u) (h2' v)).mpr (href.2 ho u hu)
    exact (utOptLe_liftVal_iff (h1 u) (h2' v)).mp
      (utOptLe_trans (liftVal_mono (h1 u) (h2 u) (hle u)) hlv)

private noncomputable def utOptRank (h b : ℕ) (x : Option (List (List Bool))) : ℕ :=
  match x with
  | none => (utList h b).length
  | some t => ((utList h b).filter fun s ↦ utCmp s t == .lt).length

private theorem utOptRank_le (h b : ℕ) (x : Option (List (List Bool))) :
    utOptRank h b x ≤ (utList h b).length := by
  cases x with
  | none => exact le_rfl
  | some _ => exact List.length_filter_le _ _

private theorem utOptRank_lt_of_lt {h b : ℕ} {x y : Option (List (List Bool))}
    (hx : IsUTreeOpt h b x) (hle : utOptLe x y) (hne : x ≠ y) :
    utOptRank h b x < utOptRank h b y := by
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hne
    | some _ => exact False.elim hle
  | some tx =>
    have htx_mem : tx ∈ utList h b := (mem_utList_iff h b tx).mpr hx
    cases y with
    | none =>
      simp only [utOptRank]
      have hlen : ∀ l : List (List (List Bool)), tx ∈ l →
          (l.filter fun s ↦ utCmp s tx == .lt).length < l.length := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons a as ih =>
          simp only [List.filter_cons, List.length_cons]
          rcases List.mem_cons.mp hl with rfl | hl'
          · have hfalse : (utCmp tx tx == .lt) = false := by simp [utCmp_refl]
            rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.lt_succ_of_le (List.length_filter_le _ _)
          · split_ifs
            · exact Nat.succ_lt_succ (ih hl')
            · exact Nat.lt_succ_of_le ((ih hl').le)
      exact hlen _ htx_mem
    | some ty =>
      have hlt : utLt tx ty := ((utLe_iff_lt_or_eq tx ty).mp hle).resolve_right
        fun hEq ↦ hne (congrArg some hEq)
      simp only [utOptRank]
      have hsub : ∀ l : List (List (List Bool)), tx ∈ l →
          (l.filter fun s ↦ utCmp s tx == .lt).length <
            (l.filter fun s ↦ utCmp s ty == .lt).length := by
        intro l hl
        induction l with
        | nil => simp at hl
        | cons a as ih =>
          have hle_tail : (as.filter fun s ↦ utCmp s tx == .lt).length ≤
              (as.filter fun s ↦ utCmp s ty == .lt).length := by
            clear ih hl
            induction as with
            | nil => exact le_rfl
            | cons z zs ihz =>
              simp only [List.filter_cons]
              by_cases hz : utLt z tx
              · have hz1 : (utCmp z tx == .lt) = true := beq_iff_eq.mpr hz
                have hz2 : (utCmp z ty == .lt) = true := beq_iff_eq.mpr (utLt_trans hz hlt)
                simp only [hz1, hz2, ↓reduceIte, List.length_cons]
                exact Nat.succ_le_succ ihz
              · have hz1 : (utCmp z tx == .lt) = false :=
                  Bool.eq_false_iff.mpr fun h1 ↦ hz (beq_iff_eq.mp h1)
                simp only [hz1, Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · exact ihz.trans (Nat.le_succ _)
                · exact ihz
          simp only [List.filter_cons]
          rcases List.mem_cons.mp hl with rfl | hl'
          · have hf : (utCmp tx tx == .lt) = false := by simp [utCmp_refl]
            have ht : (utCmp tx ty == .lt) = true := beq_iff_eq.mpr hlt
            rw [hf, ht]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            exact Nat.lt_succ_of_le hle_tail
          · by_cases ha : utLt a tx
            · have ha1 : (utCmp a tx == .lt) = true := beq_iff_eq.mpr ha
              have ha2 : (utCmp a ty == .lt) = true := beq_iff_eq.mpr (utLt_trans ha hlt)
              simp only [ha1, ha2, ↓reduceIte, List.length_cons]
              exact Nat.succ_lt_succ (ih hl')
            · have ha1 : (utCmp a tx == .lt) = false :=
                Bool.eq_false_iff.mpr fun h1 ↦ ha (beq_iff_eq.mp h1)
              simp only [ha1, Bool.false_eq_true, ↓reduceIte]
              split_ifs
              · exact (ih hl').trans (Nat.lt_succ_self _)
              · exact ih hl'
      exact hsub _ htx_mem

/-- **Monotone Fixed-Point Convergence:** iterating `vLiftAll` from `minUTree h b` converges to a
fixed point within `Fintype.card V * (utList h b).length` steps. -/
theorem vLiftAll_iter_converges (G : VParityGame V) (h b : ℕ) :
    let μ₀ : V → Option (List (List Bool)) := fun _ ↦ some (minUTree h b)
    let R := Fintype.card V * (utList h b).length
    (∀ r v, IsUTreeOpt h b ((G.vLiftAll h b)^[r] μ₀ v)) ∧
    (∀ r v, utOptLe ((G.vLiftAll h b)^[r] μ₀ v) ((G.vLiftAll h b)^[r + 1] μ₀ v)) ∧
    (∀ ν, G.IsProgressMeasure h b ν → ∀ r v, utOptLe ((G.vLiftAll h b)^[r] μ₀ v) (ν v)) ∧
    G.vLiftAll h b ((G.vLiftAll h b)^[R] μ₀) = (G.vLiftAll h b)^[R] μ₀ := by
  intro μ₀ R
  have hval : ∀ r v, IsUTreeOpt h b ((G.vLiftAll h b)^[r] μ₀ v) := by
    intro r
    induction r with
    | zero => intro _; exact isUTreeLeaf_minUTree h b
    | succ r ih =>
      intro v
      rw [Function.iterate_succ_apply']
      exact G.isUTreeOpt_vLiftAll ih v
  have hinc : ∀ r v, utOptLe ((G.vLiftAll h b)^[r] μ₀ v) ((G.vLiftAll h b)^[r + 1] μ₀ v) := by
    intro r
    induction r with
    | zero =>
      intro v
      simp only [Function.iterate_zero, id_eq, μ₀]
      have hv := hval 1 v
      cases h1 : (G.vLiftAll h b)^[1] μ₀ v with
      | none => trivial
      | some l =>
        rw [h1] at hv
        exact minUTree_le hv
    | succ r ih =>
      intro v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact G.vLiftAll_mono (hval r) (hval (r + 1)) ih v
  have hleast : ∀ ν, G.IsProgressMeasure h b ν → ∀ r v,
      utOptLe ((G.vLiftAll h b)^[r] μ₀ v) (ν v) := by
    intro ν hν r
    induction r with
    | zero =>
      intro v
      simp only [Function.iterate_zero, id_eq, μ₀]
      cases hνv : ν v with
      | none => trivial
      | some l =>
        have hv := hν.1 v; rw [hνv] at hv; exact minUTree_le hv
    | succ r ih =>
      intro v
      rw [Function.iterate_succ_apply']
      have hlv : utOptLe (G.vLiftAll h b ν v) (ν v) :=
        (G.utOptLe_vLiftAll_iff hν.1 hν.1 v).mpr (hν.2 v)
      exact utOptLe_trans (G.vLiftAll_mono (hval r) hν.1 ih v) hlv
  have hfix_ex : ∃ r ≤ R, G.vLiftAll h b ((G.vLiftAll h b)^[r] μ₀) = (G.vLiftAll h b)^[r] μ₀ := by
    by_contra hall
    push Not at hall
    let score : ℕ → ℕ := fun r ↦ ∑ v : V, utOptRank h b ((G.vLiftAll h b)^[r] μ₀ v)
    have hscore_inc : ∀ r ≤ R, score r < score (r + 1) := by
      intro r hr
      have hne_fn : (G.vLiftAll h b)^[r] μ₀ ≠ (G.vLiftAll h b)^[r + 1] μ₀ := by
        rw [Function.iterate_succ_apply']; exact (hall r hr).symm
      obtain ⟨v₀, hv₀⟩ : ∃ v₀, (G.vLiftAll h b)^[r] μ₀ v₀ ≠ (G.vLiftAll h b)^[r + 1] μ₀ v₀ := by
        by_contra hEq; push Not at hEq; exact hne_fn (funext hEq)
      refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀,
        utOptRank_lt_of_lt (hval r v₀) (hinc r v₀) hv₀⟩
      by_cases heqv : (G.vLiftAll h b)^[r] μ₀ v = (G.vLiftAll h b)^[r + 1] μ₀ v
      · rw [heqv]
      · exact (utOptRank_lt_of_lt (hval r v) (hinc r v) heqv).le
    have hscore_ge : ∀ r ≤ R + 1, r ≤ score r := by
      intro r hr
      induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
        have h1 := ih (by omega)
        have h2 := hscore_inc r (by omega)
        omega
    have hscore_le : score (R + 1) ≤ R := by
      calc score (R + 1)
          ≤ ∑ _v : V, (utList h b).length :=
            Finset.sum_le_sum fun v _ ↦ utOptRank_le h b _
        _ = R := by simp [R]
    have := hscore_ge (R + 1) le_rfl
    omega
  obtain ⟨r, hr, hfix⟩ := hfix_ex
  have hstay : ∀ k, (G.vLiftAll h b)^[r + k] μ₀ = (G.vLiftAll h b)^[r] μ₀ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have hR_eq : (G.vLiftAll h b)^[R] μ₀ = (G.vLiftAll h b)^[r] μ₀ := by
    rw [← Nat.add_sub_of_le hr, hstay]
  exact ⟨hval, hinc, hleast, by rw [hR_eq, hfix]⟩

end VParityGame

/-! ### Edge-Subdivision Equivalence: `ParityGame` to `VParityGame` -/

/-- Edge-subdivision vertex-priority parity game associated with a well-formed edge-priority
`ParityGame`: vertices `0, ..., n - 1` represent original vertices (priority `0`), and vertices
`n + i` represent edge `i` (priority `(G.edges[i]).prio`, unique successor `(G.edges[i]).dst`). -/
@[expose] def edgeToVertexGame (G : ParityGame) (hwf : G.WellFormed) :
    VParityGame (Fin (G.owner.length + G.edges.length)) where
  arena :=
    { isEve := fun v ↦ if v.1 < G.owner.length then G.owner.getD v.1 false else true
      edges := fun v ↦
        if _ : v.1 < G.owner.length then
          Finset.univ.filter fun u : Fin (G.owner.length + G.edges.length) ↦
            ∃ h : G.owner.length ≤ u.1,
              (G.edges[u.1 - G.owner.length]'(by omega)).src = v.1
        else
          { ⟨(G.edges[v.1 - G.owner.length]'(by omega)).dst, by
              have hmem := List.getElem_mem (show v.1 - G.owner.length < G.edges.length by omega)
              have := (hwf.2.2.1 _ hmem).2.1
              omega⟩ }
      nonempty_edges := fun v ↦ by
        split_ifs with hv
        · obtain ⟨e, he, hsrc⟩ := hwf.2.2.2 v.1 hv
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          refine ⟨⟨G.owner.length + i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          exact ⟨Nat.le_add_right _ _, by simpa [Nat.add_sub_cancel_left] using hsrc⟩
        · exact Finset.singleton_nonempty _ }
  prio := fun v ↦
    if _ : v.1 < G.owner.length then 0
    else (G.edges[v.1 - G.owner.length]'(by omega)).prio
  maxPrio := G.maxPrio
  prio_le := fun v ↦ by
    split_ifs with hv
    · exact Nat.zero_le _
    · exact (hwf.2.2.1 _ (List.getElem_mem (by omega))).2.2.2

/-- Ownership of an original vertex in `edgeToVertexGame`. -/
theorem edgeToVertexGame_isEve_orig {G : ParityGame} (hwf : G.WellFormed)
    {v : Fin (G.owner.length + G.edges.length)} (hv : v.1 < G.owner.length) :
    (edgeToVertexGame G hwf).arena.isEve v = G.owner.getD v.1 false := by
  simp [edgeToVertexGame, hv]

/-- Every edge-subdivision vertex in `edgeToVertexGame` is owned by Eve. -/
theorem edgeToVertexGame_isEve_edge {G : ParityGame} (hwf : G.WellFormed)
    {v : Fin (G.owner.length + G.edges.length)} (hv : ¬ v.1 < G.owner.length) :
    (edgeToVertexGame G hwf).arena.isEve v = true := by
  simp [edgeToVertexGame, hv]

/-- Priority of an original vertex in `edgeToVertexGame` is `0`. -/
theorem edgeToVertexGame_prio_orig {G : ParityGame} (hwf : G.WellFormed)
    {v : Fin (G.owner.length + G.edges.length)} (hv : v.1 < G.owner.length) :
    (edgeToVertexGame G hwf).prio v = 0 := by
  simp [edgeToVertexGame, hv]

/-- Priority of an edge-subdivision vertex in `edgeToVertexGame` is that edge's priority. -/
theorem edgeToVertexGame_prio_edge {G : ParityGame} (hwf : G.WellFormed)
    {v : Fin (G.owner.length + G.edges.length)} (hv : ¬ v.1 < G.owner.length) :
    (edgeToVertexGame G hwf).prio v =
      (G.edges[v.1 - G.owner.length]'(by have := v.2; omega)).prio := by
  simp [edgeToVertexGame, hv]

/-- Outgoing edges from an original vertex in `edgeToVertexGame`. -/
theorem edgeToVertexGame_mem_edges_orig {G : ParityGame} (hwf : G.WellFormed)
    {v u : Fin (G.owner.length + G.edges.length)} (hv : v.1 < G.owner.length) :
    u ∈ (edgeToVertexGame G hwf).arena.edges v ↔
      ∃ h : G.owner.length ≤ u.1,
        (G.edges[u.1 - G.owner.length]'(by have := u.2; omega)).src = v.1 := by
  simp [edgeToVertexGame, hv]

/-- Outgoing edges from an edge-subdivision vertex in `edgeToVertexGame`. -/
theorem edgeToVertexGame_edges_edge {G : ParityGame} (hwf : G.WellFormed)
    {v : Fin (G.owner.length + G.edges.length)} (hv : ¬ v.1 < G.owner.length) :
    (edgeToVertexGame G hwf).arena.edges v =
      { ⟨(G.edges[v.1 - G.owner.length]'(by have := v.2; omega)).dst, by
          have hmem := List.getElem_mem (show v.1 - G.owner.length < G.edges.length by
            have := v.2; omega)
          have := (hwf.2.2.1 _ hmem).2.1; omega⟩ } := by
  simp [edgeToVertexGame, hv]

/-- Edge subdivision preserves `EveWins` on every well-formed parity game. -/
theorem edgeToVertexGame_eveWinsFrom_iff (G : ParityGame) (hwf : G.WellFormed) :
    (edgeToVertexGame G hwf).EveWinsFrom ⟨G.init, by have := hwf.1; omega⟩ ↔ G.EveWins := by
  classical
  let V := edgeToVertexGame G hwf
  let n := G.owner.length
  let m := G.edges.length
  have hm_pos : 0 < m := by
    obtain ⟨e, he, _⟩ := hwf.2.2.2 G.init hwf.1; exact List.length_pos_of_mem he
  have hedge_from_orig : ∀ {v u : Fin (n + m)} (_ : v.1 < n),
      u ∈ V.arena.edges v ↔
        ∃ h : n ≤ u.1, (G.edges[u.1 - n]'(by omega)).src = v.1 := by
    intro v u hv; simp [V, edgeToVertexGame, n, hv]
  have hedge_from_edge : ∀ {v u : Fin (n + m)} (hv : ¬ v.1 < n),
      u ∈ V.arena.edges v ↔ u.1 = (G.edges[v.1 - n]'(by omega)).dst := by
    intro v u hv
    simp [V, edgeToVertexGame, n, hv, Fin.ext_iff]
  have heve_orig : ∀ {v : Fin (n + m)} (_ : v.1 < n), V.arena.isEve v = G.owner.getD v.1 false := by
    intro v hv; simp [V, edgeToVertexGame, n, hv]
  have hprio_orig : ∀ {v : Fin (n + m)} (_ : v.1 < n), V.prio v = 0 := by
    intro v hv; simp [V, edgeToVertexGame, n, hv]
  have hprio_edge : ∀ {v : Fin (n + m)} (hv : ¬ v.1 < n),
      V.prio v = (G.edges[v.1 - n]'(by omega)).prio := by
    intro v hv; simp [V, edgeToVertexGame, n, hv]
  let toEdgeHist : List (Fin (n + m)) → List (Fin m) := fun hist ↦
    (List.range (hist.length / 2)).map fun k ↦
      if hk : 2 * k + 1 < hist.length then
        if hge : n ≤ (hist[2 * k + 1]'hk).1 then
          ⟨(hist[2 * k + 1]'hk).1 - n, by have := (hist[2 * k + 1]'hk).2; omega⟩
        else ⟨0, hm_pos⟩
      else ⟨0, hm_pos⟩
  let toVertHist : List (Fin m) → List (Fin (n + m)) := fun h ↦
    h.flatMap fun i ↦
      [⟨(G.edges[i]).src, by
          have hlt : (G.edges[i]).src < n := (hwf.2.2.1 _ (List.getElem_mem i.2)).1; omega⟩,
       ⟨n + i.1, by omega⟩]
  have hvh_len : ∀ l : List (Fin m), (toVertHist l).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [toVertHist, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons] at ih ⊢
      omega
  have hparity_alt : ∀ (ρ : ℕ → Fin m) (π : ℕ → Fin (n + m)),
      (∀ k, (π (2 * k)).1 < n) →
      (∀ k, (π (2 * k + 1)).1 = n + (ρ k).1) →
      ((SatisfiesParity fun t ↦ V.prio (π t)) ↔ SatisfiesParity fun k ↦ (G.edges[ρ k]).prio) := by
    intro ρ π horig hedge
    have hp_eq : ∀ t, V.prio (π t) = if t % 2 = 0 then 0 else (G.edges[ρ (t / 2)]).prio := by
      intro t
      by_cases hev : t % 2 = 0
      · rw [ite_eq_left hev]
        have ht : t = 2 * (t / 2) := by omega
        rw [ht]; exact hprio_orig (horig (t / 2))
      · rw [ite_eq_right hev]
        have ht : t = 2 * (t / 2) + 1 := by omega
        rw [ht, hprio_edge (by have := hedge (t / 2); omega)]
        have hsub : (π (2 * (t / 2) + 1)).1 - n = (ρ (t / 2)).1 := by have := hedge (t / 2); omega
        have hc : ∀ {a b : ℕ} (ha : a < G.edges.length) (hb : b < G.edges.length),
            a = b → G.edges[a]'ha = G.edges[b]'hb := by rintro a _ ha hb rfl; rfl
        exact congrArg ParityEdge.prio (hc _ (ρ ((2 * (t / 2) + 1) / 2)).2
          (hsub.trans (congrArg (fun k ↦ (ρ k).1) (by omega))))
    refine satisfiesParity_of_infOcc_pad (d := G.maxPrio) (c₀ := 0)
      (fun k ↦ (hwf.2.2.1 _ (List.getElem_mem (ρ k).2)).2.2.2)
      (fun t ↦ V.prio_le (π t)) (fun _ ↦ Nat.zero_le _) ?_ ?_
    · intro p hp
      rw [frequently_atTop] at hp ⊢
      intro K
      obtain ⟨k, hk, hEq⟩ := hp K
      refine ⟨2 * k + 1, by omega, ?_⟩
      rw [hp_eq (2 * k + 1)]
      simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * k + 1) / 2 = k by omega]
      exact hEq
    · intro p hp
      by_cases hp0 : p = 0
      · exact Or.inr hp0
      · left
        rw [frequently_atTop] at hp ⊢
        intro K
        obtain ⟨t, ht, hEq⟩ := hp (2 * K + 1)
        rw [hp_eq t] at hEq
        split_ifs at hEq with hev
        · exact absurd hEq.symm hp0
        · exact ⟨t / 2, by omega, hEq⟩
  constructor
  · rintro ⟨σV, hσVv, hσVw⟩
    have hlast_lt : ∀ h : List (Fin m), G.lastVertex h < n := fun h ↦ by
      cases hl : h.getLast? with
      | none => rw [ParityGame.lastVertex_of_getLast?_eq_none hl]; exact hwf.1
      | some i =>
        rw [ParityGame.lastVertex_of_getLast?_eq_some hl]
        exact (hwf.2.2.1 _ (List.getElem_mem i.2)).2.1
    let σ : G.Strategy := fun h ↦
      let u := σV (toVertHist h) ⟨G.lastVertex h, by have := hlast_lt h; omega⟩
      if hge : n ≤ u.1 then ⟨u.1 - n, by have := u.2; omega⟩ else ⟨0, hm_pos⟩
    refine ⟨σ, ?_, ?_⟩
    · intro h _ ho
      have hv_lt : G.lastVertex h < n := hlast_lt h
      have hmem := hσVv (toVertHist h) ⟨G.lastVertex h, by omega⟩
        (by rw [heve_orig hv_lt]; exact ho)
      obtain ⟨hge, hsrc⟩ := (hedge_from_orig hv_lt).mp hmem
      simp only [σ, dite_eq_left hge]
      exact hsrc
    · intro ρ hplay hfol
      let π : ℕ → Fin (n + m) := fun t ↦
        if t % 2 = 0 then
          ⟨(G.edges[ρ (t / 2)]).src, by
            have hlt : (G.edges[ρ (t / 2)]).src < n :=
              (hwf.2.2.1 _ (List.getElem_mem (ρ (t / 2)).2)).1
            omega⟩
        else ⟨n + (ρ (t / 2)).1, by have := (ρ (t / 2)).2; omega⟩
      have horig : ∀ k, (π (2 * k)).1 < n := fun k ↦ by
        simp only [π, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
        exact (hwf.2.2.1 _ (List.getElem_mem (ρ k).2)).1
      have hedge : ∀ k, (π (2 * k + 1)).1 = n + (ρ k).1 := fun k ↦ by
        simp only [π, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * k + 1) / 2 = k by omega]
      have hπ_play : V.arena.IsPlayFrom ⟨G.init, by have := hwf.1; omega⟩ π := by
        refine ⟨Fin.ext (by simp only [π, Nat.zero_mod, ↓reduceIte, Nat.zero_div]; exact hplay.1),
          fun t ↦ ?_⟩
        by_cases hev : t % 2 = 0
        · have ht : t = 2 * (t / 2) := by omega
          rw [ht, hedge_from_orig (horig (t / 2))]
          refine ⟨by have := hedge (t / 2); omega, ?_⟩
          have hsub : (π (2 * (t / 2) + 1)).1 - n = (ρ (t / 2)).1 := by
            have := hedge (t / 2); omega
          have hsrc_eq : (π (2 * (t / 2))).1 = (G.edges[ρ (t / 2)]).src := by simp [π]
          rw [hsrc_eq]
          congr 1
          have hc : ∀ {a b : ℕ} (ha : a < G.edges.length) (hb : b < G.edges.length),
              a = b → G.edges[a]'ha = G.edges[b]'hb := by rintro a _ ha hb rfl; rfl
          exact hc _ (ρ (t / 2)).2 hsub
        · have ht : t = 2 * (t / 2) + 1 := by omega
          rw [ht, hedge_from_edge (by have := hedge (t / 2); omega)]
          have hnxt : 2 * (t / 2) + 1 + 1 = 2 * (t / 2 + 1) := by omega
          rw [hnxt]
          have h1 : (π (2 * (t / 2 + 1))).1 = (G.edges[ρ (t / 2 + 1)]).src := by simp [π]
          have hsub : (π (2 * (t / 2) + 1)).1 - n = (ρ (t / 2)).1 := by
            have := hedge (t / 2); omega
          rw [h1, hplay.2 (t / 2)]
          congr 1
          have hc : ∀ {a b : ℕ} (ha : a < G.edges.length) (hb : b < G.edges.length),
              a = b → G.edges[a]'ha = G.edges[b]'hb := by rintro a _ ha hb rfl; rfl
          exact (hc _ (ρ (t / 2)).2 hsub).symm
      have hget_vh : ∀ (l : List (Fin m)) (j : ℕ) (hj : j < (toVertHist l).length),
          ((toVertHist l)[j]'hj).1 =
            if j % 2 = 0 then (G.edges[l[j / 2]'(by rw [hvh_len] at hj; omega)]).src
            else n + (l[j / 2]'(by rw [hvh_len] at hj; omega)).1 := by
        intro l
        induction l with
        | nil => intro j hj; simp [hvh_len] at hj
        | cons a as ih =>
          intro j hj
          cases j with
          | zero => rfl
          | succ j =>
            cases j with
            | zero => rfl
            | succ j =>
              have hj' : j < (toVertHist as).length := by
                rw [hvh_len] at hj ⊢; simp at hj; omega
              have hstep_fm : ((toVertHist (a :: as))[j + 2]'hj).1 = ((toVertHist as)[j]'hj').1 :=
                rfl
              rw [hstep_fm, ih j hj']
              have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
              have hc : ∀ {u w : ℕ} (hu : u < (a :: as).length) (hw : w < (a :: as).length),
                  u = w → (a :: as)[u]'hu = (a :: as)[w]'hw := by rintro u _ hu hw rfl; rfl
              have heq_el : (a :: as)[(j + 2) / 2]'(by rw [hvh_len] at hj; omega) =
                  as[j / 2]'(by rw [hvh_len] at hj'; omega) :=
                hc (by rw [hvh_len] at hj; omega) (by rw [hvh_len] at hj'; simp; omega) hdiv
              by_cases hje : j % 2 = 0
              · rw [ite_eq_left hje, ite_eq_left (by omega : (j + 2) % 2 = 0)]
                exact congrArg (fun x : Fin m ↦ (G.edges[x]).src) heq_el.symm
              · rw [ite_eq_right hje, ite_eq_right (by omega : ¬ (j + 2) % 2 = 0)]
                exact congrArg (fun x : Fin m ↦ n + x.1) heq_el.symm
      have hlast_ofFn : ∀ k : ℕ, G.lastVertex (List.ofFn fun i : Fin k ↦ ρ i.1) =
          (G.edges[ρ k]).src := by
        intro k
        cases k with
        | zero => exact hplay.1.symm
        | succ j =>
          have hne_p : (List.ofFn fun i : Fin (j + 1) ↦ ρ i.1) ≠ [] := by simp
          rw [ParityGame.lastVertex_eq_getLast hne_p]
          have hget : (List.ofFn fun i : Fin (j + 1) ↦ ρ i.1).getLast hne_p = ρ j := by
            rw [List.getLast_eq_getElem]
            simp only [List.getElem_ofFn]; exact congrArg ρ (by simp)
          simp only [hget]
          exact (hplay.2 j).symm
      have hπ_fol : V.FollowsEve σV π := by
        intro t hot
        by_cases hev : t % 2 = 0
        · have ht : t = 2 * (t / 2) := by omega
          set k := t / 2
          rw [ht] at hot ⊢
          have hok : G.owner.getD (G.edges[ρ k]).src false = true := by
            rw [heve_orig (horig k)] at hot
            simpa [π] using hot
          have hρk := hfol k hok
          set pref := List.ofFn fun i : Fin k ↦ ρ i.1
          have hlast_eq : G.lastVertex pref = (G.edges[ρ k]).src := hlast_ofFn k
          have hvh_eq : toVertHist pref = List.ofFn fun i : Fin (2 * k) ↦ π i.1 := by
            refine List.ext_getElem (by rw [hvh_len, List.length_ofFn, List.length_ofFn])
              fun j hj1 hj2 ↦ ?_
            apply Fin.ext
            rw [hget_vh pref j hj1]
            by_cases hj_ev : j % 2 = 0
            · simp [hj_ev, π, pref]
            · simp [hj_ev, π, pref]
          have hσV_mem := hσVv (toVertHist pref) (π (2 * k)) hot
          obtain ⟨hge, _⟩ := (hedge_from_orig (horig k)).mp hσV_mem
          have hv_eq : (⟨G.lastVertex pref, by have := hlast_lt pref; omega⟩ : Fin (n + m)) =
              π (2 * k) := Fin.ext (by simp [π, hlast_eq])
          have hσ_eq : σV (toVertHist pref) ⟨G.lastVertex pref, by have := hlast_lt pref; omega⟩ =
              σV (toVertHist pref) (π (2 * k)) := congrArg (σV (toVertHist pref)) hv_eq
          have hρk' : (ρ k).1 = (σV (toVertHist pref) (π (2 * k))).1 - n := by
            have := congrArg Fin.val hρk
            dsimp only [σ] at this
            have hge' : n ≤ (σV (toVertHist pref)
                ⟨G.lastVertex pref, by have := hlast_lt pref; omega⟩).1 := by
              rw [hσ_eq]; exact hge
            rw [dite_eq_left hge'] at this
            dsimp only at this
            rw [hσ_eq] at this
            exact this
          have hσ_vh : σV (toVertHist pref) (π (2 * k)) =
              σV (List.ofFn fun i : Fin (2 * k) ↦ π i.1) (π (2 * k)) :=
            congrArg (fun h ↦ σV h (π (2 * k))) hvh_eq
          apply Fin.ext
          rw [hedge k, hρk', ← hσ_vh]
          omega
        · have ht : t = 2 * (t / 2) + 1 := by omega
          rw [ht]
          have h1 := (hedge_from_edge (by have := hedge (t / 2); omega)).mp
            (hπ_play.2 (2 * (t / 2) + 1))
          have h2 := (hedge_from_edge (by have := hedge (t / 2); omega)).mp
            (hσVv (List.ofFn fun i : Fin (2 * (t / 2) + 1) ↦ π i.1) (π (2 * (t / 2) + 1))
              (ht ▸ hot))
          exact Fin.ext (h1.trans h2.symm)
      exact (hparity_alt ρ π horig hedge).mp (hσVw π hπ_play hπ_fol)
  · rintro ⟨σ, hσv, hσw⟩
    let σV : List (Fin (n + m)) → Fin (n + m) → Fin (n + m) := fun hist v ↦
      if hv : v.1 < n then
        if hhist : G.IsHistory (toEdgeHist hist) ∧ G.lastVertex (toEdgeHist hist) = v.1 ∧
            G.owner.getD v.1 false = true then
          ⟨n + (σ (toEdgeHist hist)).1, by have := (σ (toEdgeHist hist)).2; omega⟩
        else (V.arena.nonempty_edges v).choose
      else (V.arena.nonempty_edges v).choose
    refine ⟨σV, ?_, ?_⟩
    · intro hist v _
      simp only [σV]
      split_ifs with hv hcond
      · rw [hedge_from_orig hv]
        refine ⟨Nat.le_add_right _ _, ?_⟩
        have hsrc := hσv (toEdgeHist hist) hcond.1 (hcond.2.1 ▸ hcond.2.2)
        simpa [Nat.add_sub_cancel_left, hcond.2.1] using hsrc
      · exact (V.arena.nonempty_edges v).choose_spec
      · exact (V.arena.nonempty_edges v).choose_spec
    · intro π hplay hfol
      have halt : ∀ k, (π (2 * k)).1 < n ∧ n ≤ (π (2 * k + 1)).1 ∧
          (G.edges[(π (2 * k + 1)).1 - n]'(by have := (π (2 * k + 1)).2; omega)).src =
            (π (2 * k)).1 ∧
          (π (2 * k + 2)).1 =
            (G.edges[(π (2 * k + 1)).1 - n]'(by have := (π (2 * k + 1)).2; omega)).dst := by
        intro k
        have horig : ∀ j, (π (2 * j)).1 < n := by
          intro j; induction j with
          | zero => rw [hplay.1]; exact hwf.1
          | succ j ih =>
            obtain ⟨hge, _⟩ := (hedge_from_orig ih).mp (hplay.2 (2 * j))
            have hdst := (hedge_from_edge (by omega : ¬ (π (2 * j + 1)).1 < n)).mp
              (hplay.2 (2 * j + 1))
            have h2 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
            rw [h2, hdst]
            exact (hwf.2.2.1 _ (List.getElem_mem (by have := (π (2 * j + 1)).2; omega))).2.1
        obtain ⟨hge, hsrc⟩ := (hedge_from_orig (horig k)).mp (hplay.2 (2 * k))
        have hdst := (hedge_from_edge (by omega : ¬ (π (2 * k + 1)).1 < n)).mp
          (hplay.2 (2 * k + 1))
        exact ⟨horig k, hge, hsrc, hdst⟩
      let ρ : ℕ → Fin m := fun k ↦
        ⟨(π (2 * k + 1)).1 - n, by have := (π (2 * k + 1)).2; omega⟩
      have horig : ∀ k, (π (2 * k)).1 < n := fun k ↦ (halt k).1
      have hedge : ∀ k, (π (2 * k + 1)).1 = n + (ρ k).1 := fun k ↦ by
        have := (halt k).2.1; dsimp only [ρ]; omega
      have hρ_play : G.IsPlay ρ := by
        refine ⟨?_, fun k ↦ ?_⟩
        · have h0 := (halt 0).2.2.1; simpa [ρ, hplay.1] using h0
        · have h1 := (halt (k + 1)).2.2.1
          have h2 := (halt k).2.2.2
          have : 2 * (k + 1) = 2 * k + 2 := by omega
          simpa [ρ, this, h2] using h1
      have hρ_fol : G.FollowsEveStrategy σ ρ := by
        intro k hok
        have hv_eq : (G.edges[ρ k]).src = (π (2 * k)).1 := (halt k).2.2.1
        have hot : V.arena.isEve (π (2 * k)) = true := by
          rw [heve_orig (horig k), ← hv_eq]; exact hok
        have hstep := hfol (2 * k) hot
        set prefV := List.ofFn fun i : Fin (2 * k) ↦ π i.1
        have htoE : toEdgeHist prefV = List.ofFn fun i : Fin k ↦ ρ i.1 := by
          refine List.ext_getElem (by simp [toEdgeHist, prefV]) fun j hj1 hj2 ↦ ?_
          simp only [toEdgeHist, prefV, List.length_ofFn, List.getElem_map, List.getElem_range,
            List.getElem_ofFn]
          have hlt2 : 2 * j + 1 < 2 * k := by simp [List.length_ofFn] at hj2; omega
          have hgej : n ≤ (π (2 * j + 1)).1 := (halt j).2.1
          simp only [hlt2, ↓reduceDIte, hgej, ρ]
        have hhist_ok : G.IsHistory (toEdgeHist prefV) := by
          rw [htoE]
          intro j hj
          simp only [List.length_ofFn] at hj
          simp only [List.getElem_ofFn]
          cases j with
          | zero => exact hρ_play.1
          | succ j => exact hρ_play.2 j
        have hlast_ok : G.lastVertex (toEdgeHist prefV) = (π (2 * k)).1 := by
          rw [htoE]
          cases k with
          | zero =>
            change G.lastVertex [] = (π 0).1
            rw [ParityGame.lastVertex_nil, hplay.1]
          | succ j =>
            have hne_p : (List.ofFn fun i : Fin (j + 1) ↦ ρ i.1) ≠ [] := by simp
            rw [ParityGame.lastVertex_eq_getLast hne_p]
            have hget : (List.ofFn fun i : Fin (j + 1) ↦ ρ i.1).getLast hne_p = ρ j := by
              rw [List.getLast_eq_getElem]
              simp only [List.getElem_ofFn]; exact congrArg ρ (by simp)
            simp only [hget]
            have h2 := (halt j).2.2.2
            have : 2 * (j + 1) = 2 * j + 2 := by omega
            simpa [ρ, this] using h2.symm
        have hcond : G.IsHistory (toEdgeHist prefV) ∧
            G.lastVertex (toEdgeHist prefV) = (π (2 * k)).1 ∧
            G.owner.getD (π (2 * k)).1 false = true :=
          ⟨hhist_ok, hlast_ok, hv_eq ▸ hok⟩
        have hval : (π (2 * k + 1)).1 = (σV prefV (π (2 * k))).1 := congrArg Fin.val hstep
        dsimp only [σV] at hval
        rw [dite_eq_left (horig k), dite_eq_left hcond] at hval
        dsimp only at hval
        rw [htoE] at hval
        apply Fin.ext
        change (π (2 * k + 1)).1 - n = (σ (List.ofFn fun i : Fin k ↦ ρ i.1)).1
        omega
      exact (hparity_alt ρ π horig hedge).mpr (hσw ρ hρ_play hρ_fol)

end Papers.arxiv_2310_13498
