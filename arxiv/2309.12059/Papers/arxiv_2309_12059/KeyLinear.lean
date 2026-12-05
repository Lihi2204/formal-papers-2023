module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.TripathVarNice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# GF(2) key-linear relation engine for two-atom self-join queries

This module analyzes the binary relation induced on key tuples `Fin S.keyArity → Bool` by the
homomorphism constraints of a two-atom query `q`. Because any Boolean assignment `μ : ℕ → Bool`
lifts componentwise under XOR, the induced step relation `KeyStep q` is a linear relation over
`GF(2)`.

## Main definitions

* `KeyVec`, `vzero`, `vxor`: Boolean key vectors of length `S.keyArity` with componentwise XOR.
* `KeyStepA`, `KeyStep`: key-tuple transition relations induced by `q`.
* `KeyChainA`, `KeyChain`, `HasFwd`, `HasBwd`, `InCore`: chains and core elements.
* `ForcedAB`, `ForcedBA`: finite-horizon forcing predicates (`r`-step forward/backward forcing of
  the zero key).

## Main results

* `forcedBA_of_forcedAB`: symmetry of finite-horizon forcing (`ForcedAB q r → ForcedBA q N`).
* `no_triangle_tripath_of_finite_r0`: if `∃ r, ForcedAB q r`, no tripath for `q` is a
  triangle-tripath.
* `not_forcedAB_one_of_variableNice`, `not_forcedBA_one_of_variableNice`: a query admitting a
  `VariableNice` tripath satisfies `¬ForcedAB q 1` and `¬ForcedBA q 1`.
* `exists_detour_vectors_of_finite_r0`: existence of the 4 distinct GF(2) detour vectors
  `a₀, a₁, b₀, b₁` for the universal 7-step `BA`-start detour when `∃ r, ForcedAB q r`.
* `exists_height_walk_of_not_forcedAB`: height-indexed Boolean key walk for arbitrary direction
  sequences when `¬∃ r, ForcedAB q r`.
* `exists_sep_walk_of_not_forced`: separating Boolean key walk (`w 0 = 0`, `w pos ≠ 0`) for
  arbitrary direction sequences starting with `AB` or `BA` when `¬∃ r, ForcedAB q r` and
  `¬∃ r, ForcedBA q r`.
-/

public section

namespace Papers.arxiv_2309_12059

/-! ### Boolean key vectors and `KeyStepA` / `KeyStep` -/

/-- A Boolean key vector of length `S.keyArity`. -/
abbrev KeyVec (S : Schema) := Fin S.keyArity → Bool

/-- Zero Boolean key vector. -/
@[expose] def vzero (S : Schema) : KeyVec S := Function.const (Fin S.keyArity) false

theorem vzero_apply (S : Schema) (i : Fin S.keyArity) : vzero S i = false := rfl

/-- Componentwise XOR of two Boolean key vectors. -/
@[expose] def vxor {S : Schema} (u v : KeyVec S) : KeyVec S := fun i => xor (u i) (v i)

theorem vxor_self {S : Schema} (u : KeyVec S) : vxor u u = vzero S := by
  funext i; simp [vxor, vzero]

theorem vxor_zero {S : Schema} (u : KeyVec S) : vxor u (vzero S) = u := by
  funext i; simp [vxor, vzero]

theorem zero_vxor {S : Schema} (u : KeyVec S) : vxor (vzero S) u = u := by
  funext i; simp [vxor, vzero]

theorem vxor_comm {S : Schema} (u v : KeyVec S) : vxor u v = vxor v u := by
  funext i; simp [vxor, Bool.xor_comm]

theorem vxor_assoc {S : Schema} (u v w : KeyVec S) : vxor (vxor u v) w = vxor u (vxor v w) := by
  funext i; simp [vxor]

theorem vxor_eq_zero_iff {S : Schema} {u v : KeyVec S} : vxor u v = vzero S ↔ u = v := by
  constructor
  · intro h; funext i
    have hi := congrFun h i
    simp only [vxor, vzero] at hi
    cases hu : u i <;> cases hv : v i <;> simp_all
  · rintro rfl; exact vxor_self u

theorem vxor_cancel_left {S : Schema} (u v : KeyVec S) : vxor u (vxor u v) = v := by
  rw [← vxor_assoc, vxor_self, zero_vxor]

theorem vxor_cancel_right {S : Schema} (u v : KeyVec S) : vxor (vxor u v) v = u := by
  rw [vxor_assoc, vxor_self, vxor_zero]

/-- Key-tuple transition relation induced by `q` over any domain `α`. -/
@[expose] def KeyStepA {α : Type*} {S : Schema} (q : Query S)
    (u v : Fin S.keyArity → α) : Prop :=
  ∃ μ : ℕ → α,
    (∀ i : Fin S.keyArity, μ (q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = u i) ∧
    (∀ i : Fin S.keyArity, μ (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = v i)

/-- Boolean (`GF(2)`) key-tuple transition relation induced by `q`. -/
@[expose] def KeyStep {S : Schema} (q : Query S) (u v : KeyVec S) : Prop :=
  KeyStepA q u v

theorem keyStepA_of_matchesPair {α : Type*} {S : Schema} {q : Query S}
    {a b : Fact α S.arity} (h : MatchesPair q a b) : KeyStepA q (bkey S a) (bkey S b) := by
  rcases h with ⟨μ, hA, hB⟩
  exact ⟨μ, fun i => hA _, fun i => hB _⟩

theorem keyStepA_map {α β : Type*} {S : Schema} {q : Query S} {u v : Fin S.keyArity → α}
    (φ : α → β) (h : KeyStepA q u v) : KeyStepA q (φ ∘ u) (φ ∘ v) := by
  rcases h with ⟨μ, hA, hB⟩
  exact ⟨φ ∘ μ, fun i => congrArg φ (hA i), fun i => congrArg φ (hB i)⟩

theorem keyStepA_swap_iff {α : Type*} {S : Schema} {q : Query S} {u v : Fin S.keyArity → α} :
    KeyStepA q.swap u v ↔ KeyStepA q v u := by
  constructor <;> rintro ⟨μ, hA, hB⟩ <;> exact ⟨μ, hB, hA⟩

theorem keyStep_zero {S : Schema} (q : Query S) : KeyStep q (vzero S) (vzero S) :=
  ⟨fun _ => false, fun _ => rfl, fun _ => rfl⟩

theorem keyStep_vxor {S : Schema} {q : Query S} {u₁ v₁ u₂ v₂ : KeyVec S}
    (h1 : KeyStep q u₁ v₁) (h2 : KeyStep q u₂ v₂) :
    KeyStep q (vxor u₁ u₂) (vxor v₁ v₂) := by
  rcases h1 with ⟨μ₁, hA1, hB1⟩
  rcases h2 with ⟨μ₂, hA2, hB2⟩
  refine ⟨fun w => xor (μ₁ w) (μ₂ w), fun i => ?_, fun i => ?_⟩
  · simp [vxor, hA1 i, hA2 i]
  · simp [vxor, hB1 i, hB2 i]

/-- Lifting a `MatchesPair q x y` over `α` and a `KeyStepA q u v` over `β` to a product
`MatchesPair q x' y'` over `α × β`. -/
theorem exists_prod_matchesPair_of_keyStepA {α β : Type*} {S : Schema} {q : Query S}
    {x y : Fact α S.arity} (hxy : MatchesPair q x y)
    {u v : Fin S.keyArity → β} (huv : KeyStepA q u v) :
    ∃ x' y' : Fact (α × β) S.arity,
      MatchesPair q x' y' ∧
      (∀ j, (x' j).1 = x j) ∧ (∀ j, (y' j).1 = y j) ∧
      bkey S x' = (fun i => (bkey S x i, u i)) ∧
      bkey S y' = (fun i => (bkey S y i, v i)) := by
  rcases hxy with ⟨μ, hA, hB⟩
  rcases huv with ⟨ν, hνA, hνB⟩
  refine ⟨fun j => (x j, ν (q.atomA j)), fun j => (y j, ν (q.atomB j)),
    ⟨fun w => (μ w, ν w), fun j => Prod.ext (hA j) rfl, fun j => Prod.ext (hB j) rfl⟩,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · funext i; exact Prod.ext rfl (hνA i)
  · funext i; exact Prod.ext rfl (hνB i)

theorem exists_nonzero_keyStep_zero_left {S : Schema} {q : Query S} (htwd : TwoWayDet q) :
    ∃ u : KeyVec S, u ≠ vzero S ∧ KeyStep q (vzero S) u := by
  obtain ⟨w₀, hw₀B, hw₀A⟩ := exists_keyB_not_keyA htwd
  rcases Finset.mem_image.mp hw₀B with ⟨i₀, -, hi₀⟩
  simp only [bkey_apply] at hi₀
  let μ : ℕ → Bool := fun w => decide (w ∉ key S q.atomA)
  let u : KeyVec S := fun i => μ (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩)
  refine ⟨u, ?_, ⟨μ, fun i => ?_, fun _ => rfl⟩⟩
  · intro h0
    have hi := congrFun h0 i₀
    simp only [u, μ, hi₀, hw₀A, not_false_eq_true, decide_true, vzero] at hi
    cases hi
  · have hm : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp [μ, hm, vzero]

theorem exists_nonzero_keyStep_zero_right {S : Schema} {q : Query S} (htwd : TwoWayDet q) :
    ∃ v : KeyVec S, v ≠ vzero S ∧ KeyStep q v (vzero S) := by
  obtain ⟨v, hne, hstep⟩ := exists_nonzero_keyStep_zero_left htwd.swap
  exact ⟨v, hne, keyStepA_swap_iff.mp hstep⟩

/-! ### Chains, forward/backward reachability, core, and finite-horizon forcing -/

/-- Length-`n` forward chain of `KeyStepA q` transitions. -/
inductive KeyChainA {α : Type*} {S : Schema} (q : Query S) :
    ℕ → (Fin S.keyArity → α) → (Fin S.keyArity → α) → Prop where
  | zero (u : Fin S.keyArity → α) : KeyChainA q 0 u u
  | succ {n : ℕ} {u v w : Fin S.keyArity → α} :
      KeyStepA q u v → KeyChainA q n v w → KeyChainA q (n + 1) u w

/-- Length-`n` forward Boolean key chain. -/
abbrev KeyChain {S : Schema} (q : Query S) := KeyChainA (α := Bool) q

theorem KeyChainA.trans {α : Type*} {S : Schema} {q : Query S} {m n : ℕ}
    {u v w : Fin S.keyArity → α} (h1 : KeyChainA q m u v) (h2 : KeyChainA q n v w) :
    KeyChainA q (m + n) u w := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hstep _ ih =>
    simpa [Nat.succ_add] using KeyChainA.succ hstep (ih h2)

theorem KeyChainA.snoc {α : Type*} {S : Schema} {q : Query S} {n : ℕ}
    {u v w : Fin S.keyArity → α} (h1 : KeyChainA q n u v) (h2 : KeyStepA q v w) :
    KeyChainA q (n + 1) u w :=
  h1.trans (KeyChainA.succ h2 (KeyChainA.zero w))

theorem KeyChainA.swap {α : Type*} {S : Schema} {q : Query S} {n : ℕ}
    {u v : Fin S.keyArity → α} (h : KeyChainA q n u v) : KeyChainA q.swap n v u := by
  induction h with
  | zero u => exact KeyChainA.zero u
  | succ hstep _ ih => exact ih.snoc (keyStepA_swap_iff.mpr hstep)

private theorem query_swap_swap {S : Schema} (q : Query S) : q.swap.swap = q := by
  cases q; rfl

theorem KeyChainA.swap_iff {α : Type*} {S : Schema} {q : Query S} {n : ℕ}
    {u v : Fin S.keyArity → α} : KeyChainA q.swap n v u ↔ KeyChainA q n u v :=
  ⟨fun h => by simpa [query_swap_swap] using h.swap, KeyChainA.swap⟩

theorem KeyChainA.map {α β : Type*} {S : Schema} {q : Query S} {n : ℕ}
    {u v : Fin S.keyArity → α} (φ : α → β) (h : KeyChainA q n u v) :
    KeyChainA q n (φ ∘ u) (φ ∘ v) := by
  induction h with
  | zero u => exact KeyChainA.zero (φ ∘ u)
  | succ hstep _ ih => exact KeyChainA.succ (keyStepA_map φ hstep) ih

theorem KeyChain.zero_zero {S : Schema} (q : Query S) :
    ∀ n : ℕ, KeyChain q n (vzero S) (vzero S)
  | 0 => KeyChainA.zero _
  | n + 1 => KeyChainA.succ (keyStep_zero q) (KeyChain.zero_zero q n)

theorem KeyChain.vxor {S : Schema} {q : Query S} {n : ℕ} {u₁ v₁ u₂ v₂ : KeyVec S}
    (h1 : KeyChain q n u₁ v₁) (h2 : KeyChain q n u₂ v₂) :
    KeyChain q n (vxor u₁ u₂) (vxor v₁ v₂) := by
  induction h1 generalizing u₂ v₂ with
  | zero _ =>
    cases h2
    exact KeyChainA.zero _
  | succ hs1 _ ih =>
    cases h2 with
    | succ hs2 hc2 => exact KeyChainA.succ (keyStep_vxor hs1 hs2) (ih hc2)

theorem KeyChain.of_zero_le {S : Schema} {q : Query S} {m n : ℕ} {u : KeyVec S}
    (hle : m ≤ n) (h : KeyChain q m (vzero S) u) : KeyChain q n (vzero S) u := by
  have h1 := (KeyChain.zero_zero q (n - m)).trans h
  rwa [Nat.sub_add_cancel hle] at h1

theorem KeyChain.to_zero_le {S : Schema} {q : Query S} {m n : ℕ} {u : KeyVec S}
    (hle : m ≤ n) (h : KeyChain q m u (vzero S)) : KeyChain q n u (vzero S) := by
  have h1 := h.trans (KeyChain.zero_zero q (n - m))
  rwa [Nat.add_sub_cancel' hle] at h1

theorem keyChain_to_fun {S : Schema} {q : Query S} {n : ℕ} {u v : KeyVec S}
    (h : KeyChain q n u v) :
    ∃ f : Fin (n + 1) → KeyVec S, f 0 = u ∧ f ⟨n, Nat.lt_succ_self n⟩ = v ∧
      ∀ i : Fin n, KeyStep q (f i.castSucc) (f i.succ) := by
  induction h with
  | zero u =>
    exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | @succ m a b c hab _ ih =>
    rcases ih with ⟨f, hf0, hfn, hstep⟩
    refine ⟨Fin.cons a f, rfl, hfn, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [KeyStep, hf0] using hab
    · intro j; simpa using hstep j

theorem keyChain_of_fun {S : Schema} {q : Query S} :
    ∀ {n : ℕ} (f : Fin (n + 1) → KeyVec S),
      (∀ i : Fin n, KeyStep q (f i.castSucc) (f i.succ)) →
      KeyChain q n (f 0) (f ⟨n, Nat.lt_succ_self n⟩)
  | 0, f, _ => KeyChainA.zero (f 0)
  | _ + 1, f, hstep =>
    KeyChainA.succ (hstep 0)
      (keyChain_of_fun (fun j => f j.succ) (fun j => hstep j.succ))

/-- `HasFwd q n u`: `u` has a forward Boolean key chain of length `n`. -/
@[expose] def HasFwd {S : Schema} (q : Query S) (n : ℕ) (u : KeyVec S) : Prop :=
  ∃ v : KeyVec S, KeyChain q n u v

/-- `HasBwd q n v`: `v` has a backward Boolean key chain of length `n`. -/
@[expose] def HasBwd {S : Schema} (q : Query S) (n : ℕ) (v : KeyVec S) : Prop :=
  ∃ u : KeyVec S, KeyChain q n u v

/-- `InCore q u`: `u` has forward and backward Boolean key chains of every length. -/
@[expose] def InCore {S : Schema} (q : Query S) (u : KeyVec S) : Prop :=
  ∀ n : ℕ, HasFwd q n u ∧ HasBwd q n u

/-- `ForcedAB q r`: any `u` reached in one step from `0` with a length-`r` forward chain must
be `0`. -/
@[expose] def ForcedAB {S : Schema} (q : Query S) (r : ℕ) : Prop :=
  ∀ u : KeyVec S, KeyStep q (vzero S) u → HasFwd q r u → u = vzero S

/-- `ForcedBA q r`: symmetric backward forcing predicate. -/
@[expose] def ForcedBA {S : Schema} (q : Query S) (r : ℕ) : Prop :=
  ∀ v : KeyVec S, KeyStep q v (vzero S) → HasBwd q r v → v = vzero S

theorem hasFwd_iff_hasBwd_swap {S : Schema} {q : Query S} {n : ℕ} {u : KeyVec S} :
    HasFwd q n u ↔ HasBwd q.swap n u :=
  exists_congr fun _ => KeyChainA.swap_iff.symm

theorem forcedBA_iff_forcedAB_swap {S : Schema} {q : Query S} {r : ℕ} :
    ForcedBA q r ↔ ForcedAB q.swap r := by
  constructor <;> intro h u hs hr
  · exact h u (keyStepA_swap_iff.mp hs)
      (by simpa [query_swap_swap] using hasFwd_iff_hasBwd_swap.mp hr)
  · exact h u (keyStepA_swap_iff.mpr hs)
      (hasFwd_iff_hasBwd_swap.mpr (by simpa [query_swap_swap] using hr))

theorem HasFwd.mono {S : Schema} {q : Query S} {m n : ℕ} {u : KeyVec S}
    (hle : m ≤ n) (h : HasFwd q n u) : HasFwd q m u := by
  rcases h with ⟨v, hc⟩
  rcases keyChain_to_fun hc with ⟨f, hf0, -, hstep⟩
  refine ⟨f ⟨m, by omega⟩, ?_⟩
  rw [← hf0]
  exact keyChain_of_fun (fun j : Fin (m + 1) => f ⟨j.1, by omega⟩)
    (fun i : Fin m => hstep ⟨i.1, by omega⟩)

theorem HasBwd.mono {S : Schema} {q : Query S} {m n : ℕ} {v : KeyVec S}
    (hle : m ≤ n) (h : HasBwd q n v) : HasBwd q m v := by
  have h1 : HasFwd q.swap n v := hasFwd_iff_hasBwd_swap.mpr (by simpa [query_swap_swap] using h)
  have h2 := h1.mono hle
  simpa [query_swap_swap] using hasFwd_iff_hasBwd_swap.mp h2

theorem hasFwd_vxor {S : Schema} {q : Query S} {n : ℕ} {u₁ u₂ : KeyVec S}
    (h1 : HasFwd q n u₁) (h2 : HasFwd q n u₂) : HasFwd q n (vxor u₁ u₂) := by
  rcases h1 with ⟨v₁, hc1⟩; rcases h2 with ⟨v₂, hc2⟩
  exact ⟨vxor v₁ v₂, hc1.vxor hc2⟩

theorem hasBwd_vxor {S : Schema} {q : Query S} {n : ℕ} {v₁ v₂ : KeyVec S}
    (h1 : HasBwd q n v₁) (h2 : HasBwd q n v₂) : HasBwd q n (vxor v₁ v₂) := by
  rcases h1 with ⟨u₁, hc1⟩; rcases h2 with ⟨u₂, hc2⟩
  exact ⟨vxor u₁ u₂, hc1.vxor hc2⟩

/-! ### Pigeonhole stabilization and symmetry (`ForcedAB → ForcedBA`) -/

theorem card_keyVec (S : Schema) : Fintype.card (KeyVec S) = 2 ^ S.keyArity := by
  simp [KeyVec]

/-- If `u` has a forward chain of length `≥ 2 ^ S.keyArity`, it has forward chains of ALL
lengths (pigeonhole yields a directed cycle). -/
theorem hasFwd_all_of_card_le {S : Schema} {q : Query S} {N : ℕ} {u : KeyVec S}
    (hN : 2 ^ S.keyArity ≤ N) (h : HasFwd q N u) : ∀ m : ℕ, HasFwd q m u := by
  rcases h with ⟨v, hc⟩
  rcases keyChain_to_fun hc with ⟨f, hf0, -, hstep⟩
  have hlt : Fintype.card (KeyVec S) < Fintype.card (Fin (N + 1)) := by
    rw [card_keyVec, Fintype.card_fin]; omega
  obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hord : ∃ p q' : Fin (N + 1), p.1 < q'.1 ∧ f p = f q' := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · exact ⟨a, b, hlt', hab⟩
    · exact ⟨b, a, hgt', hab.symm⟩
  rcases hord with ⟨p, q', hpq, hfpq⟩
  let d := q'.1 - p.1
  have hd : 0 < d := by omega
  intro m
  let g : Fin (m + 1) → KeyVec S := fun k =>
    if hk : k.1 < p.1 then f ⟨k.1, by omega⟩
    else f ⟨p.1 + (k.1 - p.1) % d, by
      have : (k.1 - p.1) % d < d := Nat.mod_lt _ hd
      omega⟩
  have hg0 : g 0 = u := by
    dsimp only [g]; split_ifs with h0
    · exact hf0
    · simp only [Fin.val_zero] at h0 ⊢
      have hp0 : p.1 = 0 := by omega
      simp only [hp0, Nat.zero_sub, Nat.zero_mod, Nat.add_zero]
      exact hf0
  have hg_step : ∀ i : Fin m, KeyStep q (g i.castSucc) (g i.succ) := by
    intro i
    dsimp only [g]
    by_cases h1 : i.1 < p.1
    · by_cases h2 : i.1 + 1 < p.1
      · simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
        exact hstep ⟨i.1, by omega⟩
      · have hip : i.1 + 1 = p.1 := by omega
        simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ,
          hip, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
        have hs := hstep ⟨i.1, by omega⟩
        convert hs using 2
        · ext; rfl
        · ext; simp [hip]
    · have h2 : ¬(i.1 + 1 < p.1) := by omega
      simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
      let r := (i.1 - p.1) % d
      have hr : r < d := Nat.mod_lt _ hd
      have hsucc : i.1 + 1 - p.1 = (i.1 - p.1) + 1 := by omega
      by_cases hlast : r + 1 < d
      · have hmod : (i.1 + 1 - p.1) % d = r + 1 := by
          rw [hsucc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d),
            Nat.mod_eq_of_lt hlast]
        have hs := hstep ⟨p.1 + r, by omega⟩
        convert hs using 2
        · ext; rfl
        · ext; simp [hmod, Nat.add_assoc]
      · have hrd : r + 1 = d := by omega
        have hmod : (i.1 + 1 - p.1) % d = 0 := by
          rw [hsucc, Nat.add_mod]
          by_cases hd1 : d = 1
          · simp [hd1, Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (by omega : 1 < d)]
            have : (i.1 - p.1) % d + 1 = d := hrd
            rw [this, Nat.mod_self]
        have hpr : p.1 + r + 1 = q'.1 := by omega
        have hs := hstep ⟨p.1 + r, by omega⟩
        have hfp : f ⟨p.1 + (i.1 + 1 - p.1) % d, by
            have : (i.1 + 1 - p.1) % d < d := Nat.mod_lt _ hd; omega⟩ =
            f (⟨p.1 + r, by omega⟩ : Fin N).succ := by
          have h1' : (⟨p.1 + (i.1 + 1 - p.1) % d, by
              have : (i.1 + 1 - p.1) % d < d := Nat.mod_lt _ hd; omega⟩ : Fin (N + 1)) = p := by
            ext; simp [hmod]
          have h2' : (⟨p.1 + r, by omega⟩ : Fin N).succ = q' := by ext; exact hpr
          rw [h1', h2', hfpq]
        rw [hfp]
        exact hs
  exact ⟨g ⟨m, Nat.lt_succ_self m⟩, hg0 ▸ keyChain_of_fun g hg_step⟩

/-- On a finite type `D`, any endomorphism `F : D → D` is injective on `Set.range (F^[N])`
whenever `Fintype.card D ≤ N`. -/
private theorem iterate_injOn_range_of_card_le {D : Type*} [Fintype D]
    (F : D → D) {N : ℕ} (hN : Fintype.card D ≤ N) :
    ∀ x y : D, F (F^[N] x) = F (F^[N] y) → F^[N] x = F^[N] y := by
  classical
  let s : ℕ → Finset D := fun k => Finset.univ.image (F^[k])
  have hs_succ : ∀ k, s (k + 1) = (s k).image F := by
    intro k; ext z; simp only [s, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨F^[k] x, ⟨x, rfl⟩, (Function.iterate_succ_apply' F k x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, Function.iterate_succ_apply' F k x⟩
  have hs_sub : ∀ k, s (k + 1) ⊆ s k := by
    intro k z hz
    rcases Finset.mem_image.mp hz with ⟨x, -, rfl⟩
    exact Finset.mem_image.mpr ⟨F x, Finset.mem_univ _, (Function.iterate_succ_apply F k x).symm⟩
  have hs_eq_of_eq : ∀ {k}, s (k + 1) = s k → ∀ m, k ≤ m → s (m + 1) = s m := by
    intro k hk m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact hk
    | succ m _ ih => rw [hs_succ (m + 1), ih, ← hs_succ m]; exact ih
  have hex : ∃ k ≤ Fintype.card D, s (k + 1) = s k := by
    by_contra hno
    push Not at hno
    have hdrop : ∀ k ≤ Fintype.card D + 1, (s k).card + k ≤ Fintype.card D := by
      intro k hk
      induction k with
      | zero =>
        have : s 0 = Finset.univ := by ext x; simp [s]
        rw [this, Finset.card_univ]; omega
      | succ k ih =>
        have hlt : (s (k + 1)).card < (s k).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs_sub k, hno k (by omega)⟩)
        have := ih (by omega)
        omega
    have := hdrop (Fintype.card D + 1) le_rfl
    omega
  rcases hex with ⟨k, hk, hsk⟩
  have hSN : s (N + 1) = s N := hs_eq_of_eq hsk N (by omega)
  have hcard : ((s N).image F).card = (s N).card := by rw [← hs_succ N, hSN]
  have hinj : Set.InjOn F (s N : Set D) := Finset.card_image_iff.mp hcard
  intro x y hxy
  exact hinj (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
    (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)) hxy

/-- **Symmetry of finite-horizon forcing**: `ForcedAB q r₁` implies `ForcedBA q N` where
`N = max r₁ (2 ^ S.keyArity)`. -/
theorem forcedBA_of_forcedAB {S : Schema} {q : Query S} {r₁ : ℕ} (hAB : ForcedAB q r₁) :
    ForcedBA q (max r₁ (2 ^ S.keyArity)) := by
  classical
  let N := max r₁ (2 ^ S.keyArity)
  have hN1 : r₁ ≤ N := le_max_left _ _
  have hN2 : 2 ^ S.keyArity ≤ N := le_max_right _ _
  let D := { u : KeyVec S // HasFwd q N u }
  have hD_card : Fintype.card D ≤ N := by
    calc
      Fintype.card D ≤ Fintype.card (KeyVec S) := Fintype.card_subtype_le _
      _ = 2 ^ S.keyArity := card_keyVec S
      _ ≤ N := hN2
  have hD_step : ∀ u : D, ∃ v : D, KeyStep q u.1 v.1 := by
    intro u
    obtain ⟨w, hc⟩ := hasFwd_all_of_card_le hN2 u.2 (N + 1)
    cases hc with
    | succ hstep hrest => exact ⟨⟨_, ⟨w, hrest⟩⟩, hstep⟩
  have hD_uniq : ∀ u v₁ v₂ : D, KeyStep q u.1 v₁.1 → KeyStep q u.1 v₂.1 → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2
    have hstep : KeyStep q (vzero S) (vxor v₁.1 v₂.1) := by
      rw [← vxor_self u.1]; exact keyStep_vxor h1 h2
    have hfwd : HasFwd q r₁ (vxor v₁.1 v₂.1) := (hasFwd_vxor v₁.2 v₂.2).mono hN1
    exact Subtype.ext (vxor_eq_zero_iff.mp (hAB _ hstep hfwd))
  let F : D → D := fun u => (hD_step u).choose
  have hF_step : ∀ u : D, KeyStep q u.1 (F u).1 := fun u => (hD_step u).choose_spec
  have hF_eq : ∀ {u v : D}, KeyStep q u.1 v.1 → v = F u :=
    fun h => hD_uniq _ _ _ h (hF_step _)
  let zD : D := ⟨vzero S, ⟨vzero S, KeyChain.zero_zero q N⟩⟩
  have hFz : F zD = zD := (hF_eq (keyStep_zero q)).symm
  have hFz_iter : ∀ k, F^[k] zD = zD := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hFz]
  intro v hv0 hbwd
  rcases hbwd with ⟨u₀, hc⟩
  rcases keyChain_to_fun hc with ⟨g, -, hgN, hstep⟩
  have hgD : ∀ i : Fin (N + 1), HasFwd q N (g i) := by
    intro i
    have h1 : KeyChain q (N - i.1) (g i) (g ⟨N, Nat.lt_succ_self N⟩) := by
      have hk := keyChain_of_fun (n := N - i.1)
        (fun j : Fin (N - i.1 + 1) => g ⟨i.1 + j.1, by omega⟩)
        (fun j : Fin (N - i.1) => by
          have hs := hstep ⟨i.1 + j.1, by omega⟩
          convert hs using 2 <;> ext <;> simp [Nat.add_assoc])
      convert hk using 2 <;> ext <;> simp; omega
    rw [hgN] at h1
    have h2 : KeyChain q (N - i.1 + 1) (g i) (vzero S) := h1.snoc hv0
    have h3 : KeyChain q (N - i.1 + 1 + i.1) (g i) (vzero S) :=
      h2.trans (KeyChain.zero_zero q i.1)
    exact HasFwd.mono (by omega) ⟨vzero S, h3⟩
  let gd : Fin (N + 1) → D := fun i => ⟨g i, hgD i⟩
  have hgd_iter : ∀ k (hk : k ≤ N), gd ⟨k, by omega⟩ = F^[k] (gd 0) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih (by omega)]
      exact hF_eq (hstep ⟨k, by omega⟩)
  have hgdN : gd ⟨N, Nat.lt_succ_self N⟩ = F^[N] (gd 0) := hgd_iter N le_rfl
  have hF_v : F (F^[N] (gd 0)) = F (F^[N] zD) := by
    rw [← hgdN, hFz_iter N, hFz]
    exact (hF_eq (show KeyStep q (gd ⟨N, Nat.lt_succ_self N⟩).1 zD.1 by
      dsimp only [gd, zD]; rw [hgN]; exact hv0)).symm
  have heq := iterate_injOn_range_of_card_le F hD_card (gd 0) zD hF_v
  rw [← hgdN, hFz_iter N] at heq
  exact hgN.symm.trans (congrArg Subtype.val heq)

/-! ### `U = A_inf ⊕ B_inf` theorem and exclusion of triangle-tripaths under finite `r₀` -/

/-- Vectors reachable from `0` in finitely many forward steps. -/
private def AInf {S : Schema} (q : Query S) (u : KeyVec S) : Prop :=
  ∃ m : ℕ, KeyChain q m (vzero S) u

/-- Vectors reaching `0` in finitely many forward steps. -/
private def BInf {S : Schema} (q : Query S) (u : KeyVec S) : Prop :=
  ∃ m : ℕ, KeyChain q m u (vzero S)

/-- Sum subspace `AInf ⊕ BInf`. -/
private def InU {S : Schema} (q : Query S) (u : KeyVec S) : Prop :=
  ∃ a b : KeyVec S, AInf q a ∧ BInf q b ∧ u = vxor a b

private theorem aInf_zero {S : Schema} (q : Query S) : AInf q (vzero S) :=
  ⟨0, KeyChainA.zero _⟩

private theorem bInf_zero {S : Schema} (q : Query S) : BInf q (vzero S) :=
  ⟨0, KeyChainA.zero _⟩

private theorem aInf_step {S : Schema} {q : Query S} {a a' : KeyVec S}
    (ha : AInf q a) (hs : KeyStep q a a') : AInf q a' := by
  rcases ha with ⟨m, hc⟩; exact ⟨m + 1, hc.snoc hs⟩

private theorem bInf_step_bwd {S : Schema} {q : Query S} {b b' : KeyVec S}
    (hb : BInf q b) (hs : KeyStep q b' b) : BInf q b' := by
  rcases hb with ⟨m, hc⟩; exact ⟨m + 1, KeyChainA.succ hs hc⟩

private theorem aInf_exists_pred {S : Schema} {q : Query S} {a : KeyVec S} (ha : AInf q a) :
    ∃ a' : KeyVec S, AInf q a' ∧ KeyStep q a' a := by
  rcases ha with ⟨m, hc⟩
  rcases m with _ | m
  · cases hc; exact ⟨vzero S, aInf_zero q, keyStep_zero q⟩
  · rcases keyChain_to_fun hc with ⟨f, hf0, hfn, hstep⟩
    refine ⟨f ⟨m, by omega⟩, ⟨m, ?_⟩, ?_⟩
    · rw [← hf0]
      exact keyChain_of_fun (fun j : Fin (m + 1) => f ⟨j.1, by omega⟩)
        (fun i : Fin m => hstep ⟨i.1, by omega⟩)
    · simpa [hfn] using hstep ⟨m, Nat.lt_succ_self m⟩

private theorem bInf_exists_succ {S : Schema} {q : Query S} {b : KeyVec S} (hb : BInf q b) :
    ∃ b' : KeyVec S, BInf q b' ∧ KeyStep q b b' := by
  rcases hb with ⟨m, hc⟩
  cases hc with
  | zero => exact ⟨vzero S, bInf_zero q, keyStep_zero q⟩
  | succ hs hrest => exact ⟨_, ⟨_, hrest⟩, hs⟩

private theorem aInf_inter_hasFwd_eq_zero {S : Schema} {q : Query S} {r₁ : ℕ}
    (hAB : ForcedAB q r₁) {x : KeyVec S} (hA : AInf q x) (hF : HasFwd q r₁ x) :
    x = vzero S := by
  rcases hA with ⟨m, hc⟩
  induction m generalizing x with
  | zero => cases hc; rfl
  | succ m ih =>
    rcases keyChain_to_fun hc with ⟨f, hf0, hfn, hstep⟩
    let y := f ⟨m, by omega⟩
    have hyA : KeyChain q m (vzero S) y := by
      rw [← hf0]
      exact keyChain_of_fun (fun j : Fin (m + 1) => f ⟨j.1, by omega⟩)
        (fun i : Fin m => hstep ⟨i.1, by omega⟩)
    have hyx : KeyStep q y x := by simpa [y, hfn] using hstep ⟨m, Nat.lt_succ_self m⟩
    have hyF : HasFwd q r₁ y := by
      rcases hF with ⟨w, hcw⟩
      exact HasFwd.mono (Nat.le_succ r₁) ⟨w, KeyChainA.succ hyx hcw⟩
    have hy0 : y = vzero S := ih hyF hyA
    rw [hy0] at hyx
    exact hAB x hyx hF

private theorem bInf_inter_hasBwd_eq_zero {S : Schema} {q : Query S} {r₁ : ℕ}
    (hAB : ForcedAB q r₁) {x : KeyVec S} (hB : BInf q x)
    (hBw : HasBwd q (max r₁ (2 ^ S.keyArity)) x) : x = vzero S := by
  have hBA := forcedBA_of_forcedAB hAB
  have hA' : AInf q.swap x := by rcases hB with ⟨m, hc⟩; exact ⟨m, hc.swap⟩
  have hF' : HasFwd q.swap (max r₁ (2 ^ S.keyArity)) x :=
    hasFwd_iff_hasBwd_swap.mpr (by simpa [query_swap_swap] using hBw)
  exact aInf_inter_hasFwd_eq_zero (forcedBA_iff_forcedAB_swap.mp hBA) hA' hF'

private theorem aInf_inter_bInf_eq_zero {S : Schema} {q : Query S} {r₁ : ℕ}
    (hAB : ForcedAB q r₁) {x : KeyVec S} (hA : AInf q x) (hB : BInf q x) :
    x = vzero S := by
  rcases hB with ⟨m, hc⟩
  have hF : HasFwd q r₁ x :=
    HasFwd.mono (Nat.le_add_left _ _) ⟨vzero S, hc.trans (KeyChain.zero_zero q r₁)⟩
  exact aInf_inter_hasFwd_eq_zero hAB hA hF

private theorem inU_step_fwd {S : Schema} {q : Query S} {u v : KeyVec S}
    (hu : InU q u) (hs : KeyStep q u v) : InU q v := by
  rcases hu with ⟨a, b, ha, hb, rfl⟩
  obtain ⟨b', hb', hbb'⟩ := bInf_exists_succ hb
  have hsa : KeyStep q a (vxor v b') := by
    have h1 := keyStep_vxor hs hbb'
    rwa [vxor_cancel_right] at h1
  exact ⟨vxor v b', b', aInf_step ha hsa, hb', (vxor_cancel_right v b').symm⟩

private theorem inU_step_bwd {S : Schema} {q : Query S} {u v : KeyVec S}
    (hv : InU q v) (hs : KeyStep q u v) : InU q u := by
  rcases hv with ⟨a, b, ha, hb, rfl⟩
  obtain ⟨a', ha', ha'a⟩ := aInf_exists_pred ha
  have hsb : KeyStep q (vxor u a') b := by
    have h1 := keyStep_vxor hs ha'a
    rwa [vxor_comm a b, vxor_cancel_right] at h1
  exact ⟨a', vxor u a', ha', bInf_step_bwd hb hsb,
    ((vxor_comm a' (vxor u a')).trans (vxor_cancel_right u a')).symm⟩

private theorem inU_inter_inCore_eq_zero {S : Schema} {q : Query S} {r₁ : ℕ}
    (hAB : ForcedAB q r₁) {c : KeyVec S} (hU : InU q c) (hC : InCore q c) :
    c = vzero S := by
  classical
  rcases hU with ⟨a, b, ha, ⟨m, hbm⟩, rfl⟩
  let N := max r₁ (2 ^ S.keyArity)
  have hN1 : r₁ ≤ N := le_max_left _ _
  have hN2 : 2 ^ S.keyArity ≤ N := le_max_right _ _
  let D := { u : KeyVec S // HasFwd q N u }
  have hD_card : Fintype.card D ≤ N := by
    calc
      Fintype.card D ≤ Fintype.card (KeyVec S) := Fintype.card_subtype_le _
      _ = 2 ^ S.keyArity := card_keyVec S
      _ ≤ N := hN2
  have hD_step : ∀ u : D, ∃ v : D, KeyStep q u.1 v.1 := by
    intro u
    obtain ⟨w, hc⟩ := hasFwd_all_of_card_le hN2 u.2 (N + 1)
    cases hc with
    | succ hstep hrest => exact ⟨⟨_, ⟨w, hrest⟩⟩, hstep⟩
  have hD_uniq : ∀ u v₁ v₂ : D, KeyStep q u.1 v₁.1 → KeyStep q u.1 v₂.1 → v₁ = v₂ := by
    intro u v₁ v₂ h1 h2
    have hstep : KeyStep q (vzero S) (vxor v₁.1 v₂.1) := by
      rw [← vxor_self u.1]; exact keyStep_vxor h1 h2
    exact Subtype.ext (vxor_eq_zero_iff.mp (hAB _ hstep ((hasFwd_vxor v₁.2 v₂.2).mono hN1)))
  let F : D → D := fun u => (hD_step u).choose
  have hF_step : ∀ u : D, KeyStep q u.1 (F u).1 := fun u => (hD_step u).choose_spec
  have hF_eq : ∀ {u v : D}, KeyStep q u.1 v.1 → v = F u :=
    fun h => hD_uniq _ _ _ h (hF_step _)
  let zD : D := ⟨vzero S, ⟨vzero S, KeyChain.zero_zero q N⟩⟩
  have hFz : F zD = zD := (hF_eq (keyStep_zero q)).symm
  have hFz_iter : ∀ k, F^[k] zD = zD := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hFz]
  -- `c := vxor a b` is in `Set.range (F^[N])` because `HasBwd q N c` and `HasFwd q N c`!
  obtain ⟨u₀, hcbwd⟩ := (hC N).2
  rcases keyChain_to_fun hcbwd with ⟨g, -, hgN, hstep⟩
  have hgD : ∀ i : Fin (N + 1), HasFwd q N (g i) := by
    intro i
    have h1 : KeyChain q (N - i.1) (g i) (vxor a b) := by
      have hk := keyChain_of_fun (n := N - i.1)
        (fun j : Fin (N - i.1 + 1) => g ⟨i.1 + j.1, by omega⟩)
        (fun j : Fin (N - i.1) => by
          have hs := hstep ⟨i.1 + j.1, by omega⟩
          convert hs using 2 <;> ext <;> simp [Nat.add_assoc])
      rw [← hgN]; convert hk using 2 <;> ext <;> simp; omega
    obtain ⟨w, hcw⟩ := (hC N).1
    exact HasFwd.mono (by omega) ⟨w, h1.trans hcw⟩
  let gd : Fin (N + 1) → D := fun i => ⟨g i, hgD i⟩
  have hgdN : gd ⟨N, Nat.lt_succ_self N⟩ = F^[N] (gd 0) := by
    have hiter : ∀ k (hk : k ≤ N), gd ⟨k, by omega⟩ = F^[k] (gd 0) := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ← ih (by omega)]
        exact hF_eq (hstep ⟨k, by omega⟩)
    exact hiter N le_rfl
  let cD : D := ⟨vxor a b, (hC N).1⟩
  have hcD_eq : cD = F^[N] (gd 0) := by
    have h1 : cD = gd ⟨N, Nat.lt_succ_self N⟩ := Subtype.ext hgN.symm
    exact h1.trans hgdN
  -- Build length-`m` forward chain `cD → F cD → ... → F^[m] cD`.
  have hchain_F : ∀ k, KeyChain q k cD.1 (F^[k] cD).1 := by
    intro k; induction k with
    | zero => exact KeyChainA.zero _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.snoc (hF_step (F^[k] cD))
  have hcm_chain : KeyChain q m a (F^[m] cD).1 := by
    have h1 := (hchain_F m).vxor hbm
    simpa [cD, vxor_cancel_right, vxor_zero] using h1
  have hcm_A : AInf q (F^[m] cD).1 := by
    rcases ha with ⟨k, hka⟩; exact ⟨k + m, hka.trans hcm_chain⟩
  have hcm_0 : (F^[m] cD).1 = vzero S :=
    aInf_inter_hasFwd_eq_zero hAB hcm_A ((F^[m] cD).2.mono hN1)
  have hFm_eq : F^[m] (F^[N] (gd 0)) = F^[m] (F^[N] zD) := by
    rw [← hcD_eq, hFz_iter N, hFz_iter m]
    exact Subtype.ext hcm_0
  have hinj_m : ∀ k, F^[k] (F^[N] (gd 0)) = F^[k] (F^[N] zD) → F^[N] (gd 0) = F^[N] zD := by
    intro k; induction k with
    | zero => exact id
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hk
      have hcomm1 : F^[k] (F^[N] (gd 0)) = F^[N] (F^[k] (gd 0)) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
      have hcomm2 : F^[k] (F^[N] zD) = F^[N] (F^[k] zD) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
      rw [hcomm1, hcomm2] at hk
      have h1 := iterate_injOn_range_of_card_le F hD_card (F^[k] (gd 0)) (F^[k] zD) hk
      rw [← hcomm1, ← hcomm2] at h1
      exact ih h1
  have hfinal := hinj_m m hFm_eq
  rw [← hcD_eq, hFz_iter N] at hfinal
  exact congrArg Subtype.val hfinal

/-- **No triangle-tripath when `r₀` is finite**: if `∃ r, ForcedAB q r`, no tripath for `q` can
be a triangle-tripath. -/
theorem no_triangle_tripath_of_finite_r0 {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (hfin : ∃ r : ℕ, ForcedAB q r) (T : Tripath (α := α) q) :
    ¬T.IsTriangleTripath := by
  rcases hfin with ⟨r₁, hAB⟩
  intro htri
  have hsub := T.escape_root
  rw [Finset.not_subset] at hsub
  rcases hsub with ⟨y, hy_g, hy_u0⟩
  let φ : α → Bool := fun x => decide (x = y)
  have hu0_zero : φ ∘ bkey S T.u₀ = vzero S := by
    funext i
    have hne : bkey S T.u₀ i ≠ y := fun h =>
      hy_u0 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    simp [φ, vzero, hne]
  have hstem_U : ∀ j (hj : j < T.stem.length), InU q (φ ∘ bkey S (T.stem[j]).1) := by
    intro j hj
    induction j with
    | zero =>
      have : φ ∘ bkey S (T.stem[0]).1 = vzero S := hu0_zero
      rw [this]; exact ⟨vzero S, vzero S, aInf_zero q, bInf_zero q, (vxor_zero _).symm⟩
    | succ j ih =>
      have hj' : j < T.stem.length := by omega
      have hU_prev := ih hj'
      have hblk := (T.stem_blocks (j + 1) hj (by omega)).1
      have hkey_eq : φ ∘ bkey S (T.stem[j + 1]).1 = φ ∘ bkey S (T.stem[j + 1]).2 := by
        funext i; exact congrArg φ (congrFun hblk i)
      rw [hkey_eq]
      rcases T.stem_edges j hj with hab | hba
      · exact inU_step_fwd hU_prev (keyStepA_map φ (keyStepA_of_matchesPair hab))
      · exact inU_step_bwd hU_prev (keyStepA_map φ (keyStepA_of_matchesPair hba))
  have he_U : InU q (φ ∘ bkey S T.e) := hstem_U (T.stem.length - 1) (by have := T.stem_len; omega)
  have hde : KeyStep q (φ ∘ bkey S T.d) (φ ∘ bkey S T.e) :=
    keyStepA_map φ (keyStepA_of_matchesPair T.center_de)
  have hef : KeyStep q (φ ∘ bkey S T.e) (φ ∘ bkey S T.f) :=
    keyStepA_map φ (keyStepA_of_matchesPair T.center_ef)
  have hfd : KeyStep q (φ ∘ bkey S T.f) (φ ∘ bkey S T.d) :=
    keyStepA_map φ (keyStepA_of_matchesPair htri)
  have hd_U : InU q (φ ∘ bkey S T.d) := inU_step_bwd he_U hde
  have hf_U : InU q (φ ∘ bkey S T.f) := inU_step_fwd he_U hef
  -- A 3-cycle `u → v → w → u` places all 3 vertices in `InCore q`!
  have hcycle_core : ∀ (a b c : KeyVec S),
      KeyStep q a b → KeyStep q b c → KeyStep q c a → InCore q a := by
    have hfwd : ∀ (k : ℕ) (a b c : KeyVec S),
        KeyStep q a b → KeyStep q b c → KeyStep q c a → HasFwd q k a := by
      intro k; induction k with
      | zero => intro a _ _ _ _ _; exact ⟨a, KeyChainA.zero a⟩
      | succ k ih =>
        intro a b c s1 s2 s3
        obtain ⟨w, hc⟩ := ih b c a s2 s3 s1
        exact ⟨w, KeyChainA.succ s1 hc⟩
    have hbwd : ∀ (k : ℕ) (a b c : KeyVec S),
        KeyStep q a b → KeyStep q b c → KeyStep q c a → HasBwd q k a := by
      intro k; induction k with
      | zero => intro a _ _ _ _ _; exact ⟨a, KeyChainA.zero a⟩
      | succ k ih =>
        intro a b c s1 s2 s3
        obtain ⟨w, hc⟩ := ih c a b s3 s1 s2
        exact ⟨w, hc.snoc s3⟩
    intro a b c hab hbc hca n
    exact ⟨hfwd n a b c hab hbc hca, hbwd n a b c hab hbc hca⟩
  have hd0 : φ ∘ bkey S T.d = vzero S :=
    inU_inter_inCore_eq_zero hAB hd_U (hcycle_core _ _ _ hde hef hfd)
  have he0 : φ ∘ bkey S T.e = vzero S :=
    inU_inter_inCore_eq_zero hAB he_U (hcycle_core _ _ _ hef hfd hde)
  have hf0 : φ ∘ bkey S T.f = vzero S :=
    inU_inter_inCore_eq_zero hAB hf_U (hcycle_core _ _ _ hfd hde hef)
  have hcontra : ∀ x : Fact α S.arity, φ ∘ bkey S x = vzero S → y ∉ key S x := by
    intro x hx0 hym
    rcases Finset.mem_image.mp hym with ⟨i, -, hi⟩
    have := congrFun hx0 i
    simp [φ, hi, vzero] at this
  have hy_g' : y ∈ gSet S T.d T.e T.f := hy_g
  rcases gSet_mem_triple S T.d T.e T.f with hg | hg | hg <;> rw [hg] at hy_g'
  · exact hcontra T.d hd0 hy_g'
  · exact hcontra T.e he0 hy_g'
  · exact hcontra T.f hf0 hy_g'

/-! ### `VariableNice` implies `¬ForcedAB q 1` and `¬ForcedBA q 1` -/

private def IsAValid {α : Type*} {S : Schema} (q : Query S) (k : Fin S.keyArity → α) : Prop :=
  ∃ k' : Fin S.keyArity → α, KeyStepA q k k'

private theorem keyStepA_uniq_of_forcedAB_one {α : Type*} {S : Schema}
    {q : Query S} (hf1 : ForcedAB q 1) {k u v : Fin S.keyArity → α}
    (hu : KeyStepA q k u) (hv : KeyStepA q k v) (hvu : IsAValid q u) (hvv : IsAValid q v) :
    u = v := by
  classical
  funext i
  let φ : α → Bool := fun x => decide (x = u i)
  have h1 : KeyStep q (φ ∘ k) (φ ∘ u) := keyStepA_map φ hu
  have h2 : KeyStep q (φ ∘ k) (φ ∘ v) := keyStepA_map φ hv
  have h0 : KeyStep q (vzero S) (vxor (φ ∘ u) (φ ∘ v)) := by
    rw [← vxor_self (φ ∘ k)]; exact keyStep_vxor h1 h2
  rcases hvu with ⟨u', hu'⟩; rcases hvv with ⟨v', hv'⟩
  have hfwd : HasFwd q 1 (vxor (φ ∘ u) (φ ∘ v)) :=
    ⟨vxor (φ ∘ u') (φ ∘ v'), KeyChainA.succ
      (keyStep_vxor (keyStepA_map φ hu') (keyStepA_map φ hv')) (KeyChainA.zero _)⟩
  have heq := congrFun (vxor_eq_zero_iff.mp (hf1 _ h0 hfwd)) i
  simp only [Function.comp_apply, φ, decide_true] at heq
  exact (of_decide_eq_true heq.symm).symm

private theorem key_subset_of_forcedAB_one {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} (hf1 : ForcedAB q 1) {u v : Fin S.keyArity → α}
    (huv : KeyStepA q u v) (hvv : IsAValid q v) :
    Finset.univ.image v ⊆ Finset.univ.image u := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
  by_contra hnot
  let φ : α → Bool := fun x => decide (x = v i)
  have hu0 : φ ∘ u = vzero S := by
    funext j; simp only [Function.comp_apply, φ, vzero, Function.const_apply,
      decide_eq_false_iff_not]
    intro h; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  have hstep : KeyStep q (vzero S) (φ ∘ v) := hu0 ▸ keyStepA_map φ huv
  rcases hvv with ⟨v', hv'⟩
  have hfwd : HasFwd q 1 (φ ∘ v) :=
    ⟨φ ∘ v', KeyChainA.succ (keyStepA_map φ hv') (KeyChainA.zero _)⟩
  have hv0 := congrFun (hf1 _ hstep hfwd) i
  simp [φ, vzero] at hv0

private theorem key_subset_deadend_of_forcedAB_one {α : Type*} [DecidableEq α] {S : Schema}
    {q : Query S} (hf1 : ForcedAB q 1) {a u v : Fin S.keyArity → α}
    (hav : KeyStepA q a v) (hvv : IsAValid q v) (hau : KeyStepA q a u) :
    Finset.univ.image v ⊆ Finset.univ.image u := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
  by_contra hnot
  let φ : α → Bool := fun x => decide (x = v i)
  have hu0 : φ ∘ u = vzero S := by
    funext j; simp only [Function.comp_apply, φ, vzero, Function.const_apply,
      decide_eq_false_iff_not]
    intro h; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  have hstep : KeyStep q (vzero S) (φ ∘ v) := by
    have h1 := keyStep_vxor (keyStepA_map φ hau) (keyStepA_map φ hav)
    rwa [vxor_self, hu0, zero_vxor] at h1
  rcases hvv with ⟨v', hv'⟩
  have hfwd : HasFwd q 1 (φ ∘ v) :=
    ⟨φ ∘ v', KeyChainA.succ (keyStepA_map φ hv') (KeyChainA.zero _)⟩
  have hv0 := congrFun (hf1 _ hstep hfwd) i
  simp [φ, vzero] at hv0

private theorem keyStepA_zigzag_glue {α : Type*} {S : Schema} {q : Query S}
    {c a u v : Fin S.keyArity → α}
    (hcu : KeyStepA q c u) (hau : KeyStepA q a u) (hav : KeyStepA q a v) :
    KeyStepA q c v := by
  classical
  rcases hcu with ⟨μc, hcA, hcB⟩
  rcases hau with ⟨μa, haA, haB⟩
  rcases hav with ⟨μv, hvA, hvB⟩
  let μ : ℕ → α := fun w => if w ∈ key S q.atomA then μc w else μv w
  refine ⟨μ, fun i => ?_, fun i => ?_⟩
  · have hi : q.atomA ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩ ∈ key S q.atomA :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp [μ, hi, hcA i]
  · dsimp only [μ]
    split_ifs with hA
    · rcases Finset.mem_image.mp hA with ⟨j, -, hj⟩
      simp only [bkey_apply] at hj
      calc
        μc (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) = u i := hcB i
        _ = μa (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := (haB i).symm
        _ = μa (q.atomA ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩) := by rw [hj]
        _ = a j := haA j
        _ = μv (q.atomA ⟨j.1, Nat.lt_of_lt_of_le j.2 S.keyArity_le⟩) := (hvA j).symm
        _ = μv (q.atomB ⟨i.1, Nat.lt_of_lt_of_le i.2 S.keyArity_le⟩) := by rw [hj]
        _ = v i := hvB i
    · exact hvB i

/-- Any query admitting a `VariableNice` tripath satisfies `¬ForcedAB q 1`. -/
theorem not_forcedAB_one_of_variableNice {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) (hvn : T.VariableNice) : ¬ForcedAB q 1 := by
  intro hf1
  have he_valid : IsAValid q (bkey S T.e) := ⟨bkey S T.f, keyStepA_of_matchesPair T.center_ef⟩
  have hchain_valid : ∀ {t : ℕ} {u : Fin S.keyArity → α},
      KeyChainA q t u (bkey S T.e) → IsAValid q u := by
    intro t u hc
    cases hc with
    | zero => exact he_valid
    | succ hs _ => exact ⟨_, hs⟩
  have hchain_sub : ∀ {t : ℕ} {u w : Fin S.keyArity → α},
      KeyChainA q t u w → IsAValid q w → Finset.univ.image w ⊆ Finset.univ.image u := by
    intro t u w hc hw
    induction hc with
    | zero => exact Finset.Subset.refl _
    | @succ n x y z hxy hrest ih =>
      have hyV : IsAValid q y := by
        cases hrest with
        | zero => exact hw
        | succ hs _ => exact ⟨_, hs⟩
      exact (ih hw).trans (key_subset_of_forcedAB_one hf1 hxy hyV)
  let Inv (u : Fin S.keyArity → α) : Prop :=
    (∃ t : ℕ, 1 ≤ t ∧ KeyChainA q t u (bkey S T.e)) ∨
    (¬IsAValid q u ∧ ∃ a v : Fin S.keyArity → α, ∃ t : ℕ,
      KeyStepA q a v ∧ KeyChainA q t v (bkey S T.e) ∧ KeyStepA q a u)
  have hL_ne_e : ∀ j (hj : j < T.leftBranch.length),
      bkey S (T.leftBranch[j]).2 ≠ bkey S T.e := by
    intro j hj heq
    have hnd := T.keys_nodup
    rw [List.nodup_append, List.nodup_append] at hnd
    exact hnd.1.2.2 _ (List.mem_map.mpr ⟨_, List.getElem_mem (by have := T.stem_len; omega), rfl⟩)
      _ (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩) heq.symm
  have hchain_succ_inv : ∀ {t : ℕ} {u w : Fin S.keyArity → α},
      1 ≤ t → KeyChainA q t u w → ∃ c₁ : Fin S.keyArity → α,
        KeyStepA q u c₁ ∧ KeyChainA q (t - 1) c₁ w := by
    intro t u w ht hc
    cases hc with
    | zero => omega
    | succ hs hrest => exact ⟨_, hs, hrest⟩
  have hinv : ∀ j (hj : j < T.leftBranch.length), Inv (bkey S (T.leftBranch[j]).2) := by
    intro j hj
    induction j with
    | zero =>
      left
      exact ⟨1, le_rfl, KeyChainA.succ (keyStepA_of_matchesPair T.center_de) (KeyChainA.zero _)⟩
    | succ j ih =>
      have hj' : j < T.leftBranch.length := by omega
      have hcur := ih hj'
      have hblk := (T.left_blocks j hj' hj).1
      have hedge : KeyStepA q (bkey S (T.leftBranch[j]).2) (bkey S (T.leftBranch[j + 1]).2) ∨
          KeyStepA q (bkey S (T.leftBranch[j + 1]).2) (bkey S (T.leftBranch[j]).2) := by
        rcases T.left_edges j hj with hab | hba
        · left; have := keyStepA_of_matchesPair hab; rwa [hblk] at this
        · right; have := keyStepA_of_matchesPair hba; rwa [hblk] at this
      rcases hcur with ⟨t, ht1, hct⟩ | ⟨hnotV, a, v, t, hav, hvt, hau⟩
      · rcases hedge with hab | hba
        · obtain ⟨c₁, hstep1, hrest⟩ := hchain_succ_inv ht1 hct
          by_cases hV : IsAValid q (bkey S (T.leftBranch[j + 1]).2)
          · have hceq : bkey S (T.leftBranch[j + 1]).2 = c₁ :=
              keyStepA_uniq_of_forcedAB_one hf1 hab hstep1 hV (hchain_valid hrest)
            by_cases ht1' : t = 1
            · rw [ht1'] at hrest
              cases hrest
              exact False.elim (hL_ne_e (j + 1) hj hceq)
            · left; exact ⟨t - 1, by omega, hceq ▸ hrest⟩
          · right; exact ⟨hV, bkey S (T.leftBranch[j]).2, c₁, t - 1, hstep1, hrest, hab⟩
        · left; exact ⟨t + 1, by omega, KeyChainA.succ hba hct⟩
      · rcases hedge with hab | hba
        · exact False.elim (hnotV ⟨_, hab⟩)
        · left
          exact ⟨t + 1, by omega, KeyChainA.succ (keyStepA_zigzag_glue hba hau hav) hvt⟩
  have hlast := hinv (T.leftBranch.length - 1) (by have := T.left_len; omega)
  have hsub_u1 : key S T.e ⊆ key S T.u₁ := by
    rcases hlast with ⟨t, -, hct⟩ | ⟨-, a, v, t, hav, hvt, hau⟩
    · exact hchain_sub hct he_valid
    · exact (hchain_sub hvt he_valid).trans
        (key_subset_deadend_of_forcedAB_one hf1 hav (hchain_valid hvt) hau)
  rcases hvn with ⟨_, _, y, hye, _, _, _, _, _, _, hy1, _, _, _, _⟩
  exact hy1 (hsub_u1 hye)

/-- Any query admitting a `VariableNice` tripath satisfies `¬ForcedBA q 1`. -/
theorem not_forcedBA_one_of_variableNice {α : Type*} [DecidableEq α] {S : Schema} {q : Query S}
    (T : Tripath (α := α) q) (hvn : T.VariableNice) : ¬ForcedBA q 1 := by
  intro hf1
  have hvn_swap : T.swap.VariableNice := by
    rcases hvn with ⟨x, hxd, y, hye, z, hzf, hx0, hx1, hx2, hy0, hy1, hy2, hz0, hz1, hz2⟩
    exact ⟨z, hzf, y, hye, x, hxd, hz0, hz2, hz1, hy0, hy2, hy1, hx0, hx2, hx1⟩
  exact not_forcedAB_one_of_variableNice T.swap hvn_swap (forcedBA_iff_forcedAB_swap.mp hf1)

/-! ### Universal detour vectors (finite `r₀`) and height/separating walks (infinite `r₀`) -/

/-- Under `∃ r, ForcedAB q r`, `¬ForcedAB q 1`, and `¬ForcedBA q 1`, there exist four Boolean key
vectors `a₀, a₁, b₀, b₁` driving the universal 7-step `BA`-start detour:
- `0 → a₀ → a₁`, `b₁ → b₀ → 0`,
- `{0, b₀, b₁}` are pairwise distinct,
- `{0, a₀, b₀, vxor a₀ b₀}` are pairwise distinct,
- `a₁ ≠ 0`. -/
theorem exists_detour_vectors_of_finite_r0 {S : Schema} {q : Query S}
    (hfin : ∃ r : ℕ, ForcedAB q r) (hnotAB1 : ¬ForcedAB q 1) (hnotBA1 : ¬ForcedBA q 1) :
    ∃ a₀ a₁ b₀ b₁ : KeyVec S,
      KeyStep q (vzero S) a₀ ∧ KeyStep q a₀ a₁ ∧
      KeyStep q b₁ b₀ ∧ KeyStep q b₀ (vzero S) ∧
      b₀ ≠ vzero S ∧ b₁ ≠ vzero S ∧ b₁ ≠ b₀ ∧
      a₀ ≠ vzero S ∧ a₀ ≠ b₀ ∧ vxor a₀ b₀ ≠ vzero S ∧
      vxor a₀ b₀ ≠ a₀ ∧ vxor a₀ b₀ ≠ b₀ ∧ a₁ ≠ vzero S := by
  rcases hfin with ⟨r₁, hAB⟩
  unfold ForcedAB at hnotAB1; push Not at hnotAB1
  rcases hnotAB1 with ⟨a₀, h0a0, ⟨a₁, hc_a⟩, ha0_ne0⟩
  cases hc_a with
  | succ ha0a1 hrest =>
    cases hrest
    unfold ForcedBA at hnotBA1; push Not at hnotBA1
    rcases hnotBA1 with ⟨b₀, hb00, ⟨b₁, hc_b⟩, hb0_ne0⟩
    cases hc_b with
    | succ hb1b0 hrest2 =>
      cases hrest2
      have ha0_A : AInf q a₀ := ⟨1, KeyChainA.succ h0a0 (KeyChainA.zero _)⟩
      have ha1_A : AInf q a₁ := ⟨2, KeyChainA.succ h0a0 (KeyChainA.succ ha0a1 (KeyChainA.zero _))⟩
      have hb0_B : BInf q b₀ := ⟨1, KeyChainA.succ hb00 (KeyChainA.zero _)⟩
      have hb1_B : BInf q b₁ := ⟨2, KeyChainA.succ hb1b0 (KeyChainA.succ hb00 (KeyChainA.zero _))⟩
      have hb1_ne0 : b₁ ≠ vzero S := by
        intro h0; rw [h0] at hb1b0
        exact hb0_ne0 (aInf_inter_bInf_eq_zero hAB
          ⟨1, KeyChainA.succ hb1b0 (KeyChainA.zero _)⟩ hb0_B)
      have ha1_ne0 : a₁ ≠ vzero S := by
        intro h0; rw [h0] at ha0a1
        exact ha0_ne0 (aInf_inter_bInf_eq_zero hAB ha0_A
          ⟨1, KeyChainA.succ ha0a1 (KeyChainA.zero _)⟩)
      have hb1_ne_b0 : b₁ ≠ b₀ := by
        intro heq; rw [heq] at hb1b0
        have hb0_bwd : ∀ n, HasBwd q n b₀ := fun n => by
          induction n with
          | zero => exact ⟨b₀, KeyChainA.zero _⟩
          | succ n ih => rcases ih with ⟨u, hc⟩; exact ⟨u, hc.snoc hb1b0⟩
        exact hb0_ne0 (bInf_inter_hasBwd_eq_zero hAB hb0_B (hb0_bwd _))
      have ha0_ne_b0 : a₀ ≠ b₀ := fun heq =>
        ha0_ne0 (aInf_inter_bInf_eq_zero hAB ha0_A (heq ▸ hb0_B))
      refine ⟨a₀, a₁, b₀, b₁, h0a0, ha0a1, hb1b0, hb00,
        hb0_ne0, hb1_ne0, hb1_ne_b0, ha0_ne0, ha0_ne_b0,
        fun h => ha0_ne_b0 (vxor_eq_zero_iff.mp h),
        fun h => hb0_ne0 (by
          have h1 := congrArg (vxor a₀) h
          rw [vxor_cancel_left, vxor_self] at h1; exact h1),
        fun h => ha0_ne0 (by
          have h1 := congrArg (fun x => vxor x b₀) h
          rw [vxor_cancel_right, vxor_self] at h1; exact h1),
        ha1_ne0⟩

/-- Helper: given a direction list `dirs : List Bool` (`true` = `AB`, `false` = `BA`), define its
signed height function `walkHeight dirs j : ℤ` (`0` at `j = 0`, `+1` on `true`, `-1` on `false`). -/
@[expose] def walkHeight (dirs : List Bool) : ℕ → ℤ
  | 0 => 0
  | j + 1 =>
    if h : j < dirs.length then
      walkHeight dirs j + (if dirs[j] then 1 else -1)
    else walkHeight dirs j

theorem walkHeight_abs_le (dirs : List Bool) : ∀ j : ℕ, |walkHeight dirs j| ≤ j := by
  intro j; induction j with
  | zero => simp [walkHeight]
  | succ j ih =>
    rw [abs_le] at ih ⊢
    simp only [walkHeight]
    split_ifs <;> omega

/-- When `¬∃ r, ForcedAB q r`, for ANY direction list `dirs : List Bool`, there exists a Boolean
key sequence `w : Fin (dirs.length + 1) → KeyVec S` following `dirs` (`AB` when `true`, `BA` when
`false`) with `w 0 ≠ vzero S` and `KeyStep q (vzero S) (w 0)` (used for the universal 2-step
`BA`-start detour in the infinite-`r₀` regime). -/
theorem exists_height_walk_of_not_forcedAB {S : Schema} {q : Query S}
    (hinf : ¬∃ r : ℕ, ForcedAB q r) (dirs : List Bool) :
    ∃ w : Fin (dirs.length + 1) → KeyVec S,
      w 0 ≠ vzero S ∧ KeyStep q (vzero S) (w 0) ∧
      ∀ i : Fin dirs.length,
        (dirs[i.1] = true → KeyStep q (w i.castSucc) (w i.succ)) ∧
        (dirs[i.1] = false → KeyStep q (w i.succ) (w i.castSucc)) := by
  have hnot : ¬ForcedAB q dirs.length := fun h => hinf ⟨dirs.length, h⟩
  unfold ForcedAB at hnot; push Not at hnot
  rcases hnot with ⟨u, h0u, ⟨endV, hc⟩, hu_ne0⟩
  rcases keyChain_to_fun hc with ⟨c, hc0, -, hc_step⟩
  let val : ℤ → KeyVec S := fun h =>
    if hh : 0 ≤ h then
      if hlt : h.toNat < dirs.length + 1 then c ⟨h.toNat, hlt⟩ else vzero S
    else vzero S
  have hval_step : ∀ h : ℤ, h < dirs.length → KeyStep q (val h) (val (h + 1)) := by
    intro h hlt
    by_cases hneg : h < -1
    · have h1 : ¬(0 ≤ h) := by omega
      have h2 : ¬(0 ≤ h + 1) := by omega
      simp [val, h1, h2, keyStep_zero]
    · by_cases hm1 : h = -1
      · subst hm1
        have h1 : ¬(0 ≤ (-1 : ℤ)) := by omega
        have h2 : (0 : ℤ) ≤ -1 + 1 := by omega
        have h0eq : (-1 + 1 : ℤ).toNat = 0 := by omega
        simp only [val, h1, h2, ↓reduceDIte, h0eq, Nat.zero_lt_succ]
        exact hc0.symm ▸ h0u
      · have h0 : 0 ≤ h := by omega
        have h0' : 0 ≤ h + 1 := by omega
        have hlt1 : h.toNat < dirs.length := by omega
        have hlt2 : (h + 1).toNat < dirs.length + 1 := by omega
        have heq : (h + 1).toNat = h.toNat + 1 := by omega
        simp only [val, h0, h0', ↓reduceDIte, show h.toNat < dirs.length + 1 by omega, hlt2]
        have hs := hc_step ⟨h.toNat, hlt1⟩
        convert hs using 2
        · ext; rfl
        · ext; exact heq
  let w : Fin (dirs.length + 1) → KeyVec S := fun j => val (walkHeight dirs j.1)
  refine ⟨w, ?_, ?_, fun i => ⟨fun ht => ?_, fun hf => ?_⟩⟩
  · simpa [w, val, walkHeight, hc0] using hu_ne0
  · simpa [w, val, walkHeight, hc0] using h0u
  · have hstep : walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 + 1 := by
      simp [walkHeight, i.2, ht]
    have hbd : walkHeight dirs i.1 < dirs.length := by
      have := abs_le.mp (walkHeight_abs_le dirs i.1); omega
    simpa [w, hstep] using hval_step (walkHeight dirs i.1) hbd
  · have hstep : walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 - 1 := by
      simp [walkHeight, i.2, hf]; omega
    have hbd : walkHeight dirs (i.1 + 1) < dirs.length := by
      have := abs_le.mp (walkHeight_abs_le dirs i.1); omega
    have hadd : walkHeight dirs (i.1 + 1) + 1 = walkHeight dirs i.1 := by omega
    simpa [w, hadd] using hval_step (walkHeight dirs (i.1 + 1)) hbd

/-- **Separating Boolean walk (infinite `r₀` in both directions)**: when `¬∃ r, ForcedAB q r` and
`¬∃ r, ForcedBA q r`, for ANY direction list `dirs : List Bool` with `1 ≤ dirs.length` and
`dirs[0] = true` (first step `AB`), and ANY target index `1 ≤ pos ≤ dirs.length`, there exists a
Boolean key walk `w : Fin (dirs.length + 1) → KeyVec S` following `dirs` with `w 0 = vzero S` and
`w ⟨pos, _⟩ ≠ vzero S`! -/
theorem exists_sep_walk_of_not_forced_ab {S : Schema} {q : Query S}
    (hinfAB : ¬∃ r : ℕ, ForcedAB q r) (hinfBA : ¬∃ r : ℕ, ForcedBA q r)
    (dirs : List Bool) (h1 : 1 ≤ dirs.length) (hdir0 : dirs[0]'(by omega) = true)
    (pos : ℕ) (hpos1 : 1 ≤ pos) (hposle : pos ≤ dirs.length) :
    ∃ w : Fin (dirs.length + 1) → KeyVec S,
      w 0 = vzero S ∧ w ⟨pos, by omega⟩ ≠ vzero S ∧
      ∀ i : Fin dirs.length,
        (dirs[i.1] = true → KeyStep q (w i.castSucc) (w i.succ)) ∧
        (dirs[i.1] = false → KeyStep q (w i.succ) (w i.castSucc)) := by
  classical
  let M := 2 * dirs.length + 2
  have hH_le : ∀ j ≤ dirs.length, -(dirs.length : ℤ) ≤ walkHeight dirs j ∧
      walkHeight dirs j ≤ dirs.length := fun j hj => by
    have := abs_le.mp (walkHeight_abs_le dirs j); omega
  by_cases hpos_ge1 : 1 ≤ walkHeight dirs pos
  · -- Case 1: `h(pos) ≥ 1`. Shift an `AB^M` chain to start at level `h(pos)`.
    have hnot : ¬ForcedAB q M := fun h => hinfAB ⟨M, h⟩
    unfold ForcedAB at hnot; push Not at hnot
    rcases hnot with ⟨a₀, h0a0, ⟨_, hc⟩, ha0_ne0⟩
    rcases keyChain_to_fun hc with ⟨c, hc0, -, hc_step⟩
    let hp := walkHeight dirs pos
    let val : ℤ → KeyVec S := fun h =>
      if hh : hp ≤ h then
        if hlt : (h - hp).toNat < M + 1 then c ⟨(h - hp).toNat, hlt⟩ else vzero S
      else vzero S
    have hval_step : ∀ h : ℤ, h - hp < M → KeyStep q (val h) (val (h + 1)) := by
      intro h hlt
      by_cases hlt1 : h + 1 < hp
      · have h1' : ¬(hp ≤ h) := by omega
        have h2' : ¬(hp ≤ h + 1) := by omega
        simp [val, h1', h2', keyStep_zero]
      · by_cases heq1 : h + 1 = hp
        · have h1' : ¬(hp ≤ h) := by omega
          simp only [val, h1', ↓reduceDIte, heq1, le_refl, sub_self, Int.toNat_zero,
            Nat.zero_lt_succ]
          exact hc0.symm ▸ h0a0
        · have h1' : hp ≤ h := by omega
          have h2' : hp ≤ h + 1 := by omega
          have hltA : (h - hp).toNat < M := by omega
          have hltB : (h + 1 - hp).toNat < M + 1 := by omega
          have hsucc : (h + 1 - hp).toNat = (h - hp).toNat + 1 := by omega
          simp only [val, h1', h2', ↓reduceDIte, show (h - hp).toNat < M + 1 by omega, hltB]
          have hs := hc_step ⟨(h - hp).toNat, hltA⟩
          convert hs using 2
          · ext; rfl
          · ext; exact hsucc
    let w : Fin (dirs.length + 1) → KeyVec S := fun j => val (walkHeight dirs j.1)
    refine ⟨w, ?_, ?_, fun i => ⟨fun ht => ?_, fun hf => ?_⟩⟩
    · have h0lt : ¬(hp ≤ 0) := by omega
      simp [w, val, walkHeight, h0lt]
    · simp only [w, val, hp, le_refl, ↓reduceDIte, sub_self, Int.toNat_zero, Nat.zero_lt_succ]
      exact hc0.symm ▸ ha0_ne0
    · have hstep : walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 + 1 := by
        simp [walkHeight, i.2, ht]
      have hbd : walkHeight dirs i.1 - hp < M := by
        have := hH_le i.1 (by omega); have := hH_le pos hposle; omega
      simpa [w, hstep] using hval_step (walkHeight dirs i.1) hbd
    · have hstep : walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 - 1 := by
        simp [walkHeight, i.2, hf]; omega
      have hbd : walkHeight dirs (i.1 + 1) - hp < M := by
        have := hH_le (i.1 + 1) (by omega); have := hH_le pos hposle; omega
      have hadd : walkHeight dirs (i.1 + 1) + 1 = walkHeight dirs i.1 := by omega
      simpa [w, hadd] using hval_step (walkHeight dirs (i.1 + 1)) hbd
  · -- Cases 2 & 3: `h(pos) ≤ 0`. Use a `BA^M` chain (`b_0 ← ... ← b_M`, `b_0 → 0`, `b_0 ≠ 0`).
    have hnot : ¬ForcedBA q M := fun h => hinfBA ⟨M, h⟩
    unfold ForcedBA at hnot; push Not at hnot
    rcases hnot with ⟨b₀, hb00, ⟨_, hc⟩, hb0_ne0⟩
    rcases keyChain_to_fun hc.swap with ⟨b, hb0, -, hb_step_sw⟩
    have hb_step : ∀ k : Fin M, KeyStep q (b k.succ) (b k.castSucc) := fun k =>
      keyStepA_swap_iff.mp (hb_step_sw k)
    by_cases hpos_lt0 : walkHeight dirs pos < 0
    · -- Case 2: `h(pos) < 0`. Shift the `BA^M` chain to start at level `h(pos)`.
      let hp := walkHeight dirs pos
      let val : ℤ → KeyVec S := fun h =>
        if hh : h ≤ hp then
          if hlt : (hp - h).toNat < M + 1 then b ⟨(hp - h).toNat, hlt⟩ else vzero S
        else vzero S
      have hval_step : ∀ h : ℤ, hp - h < M → KeyStep q (val h) (val (h + 1)) := by
        intro h hlt
        by_cases hgt : hp < h
        · have h1' : ¬(h ≤ hp) := by omega
          have h2' : ¬(h + 1 ≤ hp) := by omega
          simp [val, h1', h2', keyStep_zero]
        · by_cases heq : h = hp
          · subst heq
            have h2' : ¬(hp + 1 ≤ hp) := by omega
            simp only [val, le_refl, ↓reduceDIte, sub_self, Int.toNat_zero, Nat.zero_lt_succ, h2']
            exact hb0.symm ▸ hb00
          · have h1' : h ≤ hp := by omega
            have h2' : h + 1 ≤ hp := by omega
            have hltB : (hp - (h + 1)).toNat < M := by omega
            have hltA : (hp - h).toNat < M + 1 := by omega
            have hsucc : (hp - h).toNat = (hp - (h + 1)).toNat + 1 := by omega
            simp only [val, h1', h2', ↓reduceDIte, hltA,
              show (hp - (h + 1)).toNat < M + 1 by omega]
            have hs := hb_step ⟨(hp - (h + 1)).toNat, hltB⟩
            convert hs using 2
            · ext; exact hsucc
            · ext; rfl
      let w : Fin (dirs.length + 1) → KeyVec S := fun j => val (walkHeight dirs j.1)
      refine ⟨w, ?_, ?_, fun i => ⟨fun ht => ?_, fun hf => ?_⟩⟩
      · have h0gt : ¬((0 : ℤ) ≤ hp) := by omega
        simp [w, val, walkHeight, h0gt]
      · simp only [w, val, hp, le_refl, ↓reduceDIte, sub_self, Int.toNat_zero, Nat.zero_lt_succ]
        exact hb0.symm ▸ hb0_ne0
      · have hstep : walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 + 1 := by
          simp [walkHeight, i.2, ht]
        have hbd : hp - walkHeight dirs i.1 < M := by
          have := hH_le i.1 (by omega); have := hH_le pos hposle; omega
        simpa [w, hstep] using hval_step (walkHeight dirs i.1) hbd
      · have hstep : walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 - 1 := by
          simp [walkHeight, i.2, hf]; omega
        have hbd : hp - walkHeight dirs (i.1 + 1) < M := by
          have := hH_le (i.1 + 1) (by omega); have := hH_le pos hposle; omega
        have hadd : walkHeight dirs (i.1 + 1) + 1 = walkHeight dirs i.1 := by omega
        simpa [w, hadd] using hval_step (walkHeight dirs (i.1 + 1)) hbd
    · -- Case 3: `h(pos) = 0`. Since `h(1) = 1`, activate `b_{-h(s)}` on the maximal excursion
      -- `h ≤ 0` containing `pos` (strictly after the last `h = 1` before `pos`, strictly before the
      -- first `h = 1` after `pos`)!
      have hpos0 : walkHeight dirs pos = 0 := by omega
      have hh1 : walkHeight dirs 1 = 1 := by
        simp [walkHeight, show 0 < dirs.length by omega, hdir0]
      have hpos_ge2 : 2 ≤ pos := by
        by_contra hlt
        have hp1 : pos = 1 := by omega
        rw [hp1, hh1] at hpos0; omega
      let P_before := (Finset.range pos).filter (fun s => walkHeight dirs s = 1)
      have h1_mem : 1 ∈ P_before := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh1⟩
      let sLast := P_before.max' ⟨1, h1_mem⟩
      have hsLast_mem : sLast ∈ P_before := Finset.max'_mem P_before ⟨1, h1_mem⟩
      have hsLast_lt : sLast < pos := Finset.mem_range.mp (Finset.mem_filter.mp hsLast_mem).1
      have hsLast_h : walkHeight dirs sLast = 1 := (Finset.mem_filter.mp hsLast_mem).2
      have hsLast_max : ∀ s, sLast < s → s < pos → walkHeight dirs s ≠ 1 := fun s h1' h2' heq => by
        have hle := Finset.le_max' P_before s
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2', heq⟩)
        omega
      let inEx : ℕ → Prop := fun s =>
        sLast < s ∧ ∀ t, sLast < t → t ≤ s → walkHeight dirs t ≤ 0
      have hinEx_pos : inEx pos := by
        refine ⟨hsLast_lt, fun t ht1 ht2 => ?_⟩
        by_contra hgt
        push Not at hgt
        have hex1 : ∀ k, k ≤ pos - t → 1 ≤ walkHeight dirs (pos - k) →
            ∃ u, pos - k ≤ u ∧ u < pos ∧ walkHeight dirs u = 1 := by
          intro k; induction k with
          | zero => intro _ hge; simp [hpos0] at hge
          | succ k ih =>
            intro hk hge
            by_cases heq1 : walkHeight dirs (pos - (k + 1)) = 1
            · exact ⟨pos - (k + 1), le_rfl, by omega, heq1⟩
            · have hstep_diff :
                  walkHeight dirs (pos - k) ≥ walkHeight dirs (pos - (k + 1)) - 1 := by
                have heq' : pos - k = (pos - (k + 1)) + 1 := by omega
                rw [heq']; simp only [walkHeight]; split_ifs <;> omega
              rcases ih (by omega) (by omega) with ⟨u, hu1, hu2, hu3⟩
              exact ⟨u, by omega, hu2, hu3⟩
        rcases hex1 (pos - t) le_rfl (by rw [Nat.sub_sub_self ht2]; omega) with
          ⟨u, hu1, hu2, hu3⟩
        rw [Nat.sub_sub_self ht2] at hu1
        exact hsLast_max u (by omega) hu2 hu3
      have hinEx_0 : ¬inEx 0 := fun h => by omega
      let val : ℤ → KeyVec S := fun h =>
        if hh : h ≤ 0 then
          if hlt : (-h).toNat < M + 1 then b ⟨(-h).toNat, hlt⟩ else vzero S
        else vzero S
      have hval_step : ∀ h : ℤ, -h < M → KeyStep q (val h) (val (h + 1)) := by
        intro h hlt
        by_cases hgt : 0 < h
        · have h1' : ¬(h ≤ 0) := by omega
          have h2' : ¬(h + 1 ≤ 0) := by omega
          simp [val, h1', h2', keyStep_zero]
        · by_cases heq : h = 0
          · subst heq
            have h2' : ¬((0 : ℤ) + 1 ≤ 0) := by omega
            simp only [val, le_refl, ↓reduceDIte, neg_zero, Int.toNat_zero, Nat.zero_lt_succ, h2']
            exact hb0.symm ▸ hb00
          · have h1' : h ≤ 0 := by omega
            have h2' : h + 1 ≤ 0 := by omega
            have hltB : (-(h + 1)).toNat < M := by omega
            have hltA : (-h).toNat < M + 1 := by omega
            have hsucc : (-h).toNat = (-(h + 1)).toNat + 1 := by omega
            simp only [val, h1', h2', ↓reduceDIte, hltA,
              show (-(h + 1)).toNat < M + 1 by omega]
            have hs := hb_step ⟨(-(h + 1)).toNat, hltB⟩
            convert hs using 2
            · ext; exact hsucc
            · ext; rfl
      let w : Fin (dirs.length + 1) → KeyVec S := fun j =>
        if inEx j.1 then val (walkHeight dirs j.1) else vzero S
      refine ⟨w, ?_, ?_, fun i => ?_⟩
      · simp [w, hinEx_0]
      · simp only [w, hinEx_pos, ↓reduceIte, hpos0, val, le_refl, ↓reduceDIte, neg_zero,
          Int.toNat_zero, Nat.zero_lt_succ]
        exact hb0.symm ▸ hb0_ne0
      · have hstep_ab : dirs[i.1] = true → walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 + 1 :=
          fun ht => by simp [walkHeight, i.2, ht]
        have hstep_ba : dirs[i.1] = false → walkHeight dirs (i.1 + 1) = walkHeight dirs i.1 - 1 :=
          fun hf => by simp [walkHeight, i.2, hf]; omega
        constructor
        · intro ht
          have hhi := hstep_ab ht
          dsimp only [w]
          by_cases hA : inEx i.1 <;> by_cases hB : inEx (i.1 + 1)
          · simp only [Fin.val_castSucc, Fin.val_succ, hA, hB, ↓reduceIte, hhi]
            exact hval_step _ (by have := hH_le i.1 (by omega); omega)
          · have hi0 : walkHeight dirs i.1 = 0 := by
              have hle0 := hA.2 i.1 hA.1 le_rfl
              have hgt0 : 0 < walkHeight dirs (i.1 + 1) := by
                by_contra hle'
                apply hB; refine ⟨by omega, fun t ht1 ht2 => ?_⟩
                by_cases hti : t = i.1 + 1
                · subst hti; omega
                · exact hA.2 t ht1 (by omega)
              omega
            simp only [Fin.val_castSucc, Fin.val_succ, hA, hB, ↓reduceIte, hi0,
              val, le_refl, ↓reduceDIte, neg_zero, Int.toNat_zero, Nat.zero_lt_succ]
            exact hb0.symm ▸ hb00
          · exfalso
            have his : i.1 = sLast := by
              by_contra hne
              apply hA; exact ⟨by have := hB.1; omega, fun t ht1 ht2 => hB.2 t ht1 (by omega)⟩
            have hle0 := hB.2 (i.1 + 1) hB.1 le_rfl
            rw [his] at hle0 hhi; rw [hsLast_h] at hhi; omega
          · simp only [Fin.val_castSucc, Fin.val_succ, hA, hB, ↓reduceIte]; exact keyStep_zero q
        · intro hf
          have hhi := hstep_ba hf
          dsimp only [w]
          by_cases hA : inEx i.1 <;> by_cases hB : inEx (i.1 + 1)
          · simp only [Fin.val_castSucc, Fin.val_succ, hA, hB, ↓reduceIte]
            have hadd : walkHeight dirs (i.1 + 1) + 1 = walkHeight dirs i.1 := by omega
            simpa [hadd] using hval_step (walkHeight dirs (i.1 + 1))
              (by have := hH_le (i.1 + 1) (by omega); omega)
          · exfalso; apply hB; refine ⟨by omega, fun t ht1 ht2 => ?_⟩
            by_cases hti : t = i.1 + 1
            · subst hti; have := hA.2 i.1 hA.1 le_rfl; omega
            · exact hA.2 t ht1 (by omega)
          · have his : i.1 = sLast := by
              by_contra hne
              apply hA; exact ⟨by have := hB.1; omega, fun t ht1 ht2 => hB.2 t ht1 (by omega)⟩
            have h1_0 : walkHeight dirs (i.1 + 1) = 0 := by rw [hhi, his, hsLast_h]; omega
            simp only [Fin.val_castSucc, Fin.val_succ, hA, hB, ↓reduceIte, h1_0,
              val, le_refl, ↓reduceDIte, neg_zero, Int.toNat_zero, Nat.zero_lt_succ]
            exact hb0.symm ▸ hb00
          · simp only [Fin.val_castSucc, Fin.val_succ, hA, hB, ↓reduceIte]; exact keyStep_zero q

/-- Dual separating Boolean walk when the first step is `BA` (`dirs[0] = false`). -/
theorem exists_sep_walk_of_not_forced_ba {S : Schema} {q : Query S}
    (hinfAB : ¬∃ r : ℕ, ForcedAB q r) (hinfBA : ¬∃ r : ℕ, ForcedBA q r)
    (dirs : List Bool) (h1 : 1 ≤ dirs.length) (hdir0 : dirs[0]'(by omega) = false)
    (pos : ℕ) (hpos1 : 1 ≤ pos) (hposle : pos ≤ dirs.length) :
    ∃ w : Fin (dirs.length + 1) → KeyVec S,
      w 0 = vzero S ∧ w ⟨pos, by omega⟩ ≠ vzero S ∧
      ∀ i : Fin dirs.length,
        (dirs[i.1] = true → KeyStep q (w i.castSucc) (w i.succ)) ∧
        (dirs[i.1] = false → KeyStep q (w i.succ) (w i.castSucc)) := by
  let dirs' := dirs.map (!·)
  have hlen' : dirs'.length = dirs.length := List.length_map _
  have hinfAB' : ¬∃ r : ℕ, ForcedAB q.swap r := fun ⟨r, hr⟩ =>
    hinfBA ⟨r, forcedBA_iff_forcedAB_swap.mpr hr⟩
  have hinfBA' : ¬∃ r : ℕ, ForcedBA q.swap r := fun ⟨r, hr⟩ =>
    hinfAB ⟨r, by simpa [forcedBA_iff_forcedAB_swap, query_swap_swap] using hr⟩
  have hdir0' : dirs'[0]'(by omega) = true := by simp [dirs', hdir0]
  obtain ⟨w, hw0, hwpos, hwstep⟩ :=
    exists_sep_walk_of_not_forced_ab hinfAB' hinfBA' dirs' (by omega) hdir0' pos hpos1 (by omega)
  refine ⟨fun j => w ⟨j.1, by omega⟩, hw0, hwpos, fun i => ⟨fun ht => ?_, fun hf => ?_⟩⟩
  · have hf' : dirs'[i.1]'(by omega) = false := by simp [dirs', ht]
    exact keyStepA_swap_iff.mp ((hwstep ⟨i.1, by omega⟩).2 hf')
  · have ht' : dirs'[i.1]'(by omega) = true := by simp [dirs', hf]
    exact keyStepA_swap_iff.mp ((hwstep ⟨i.1, by omega⟩).1 ht')

end Papers.arxiv_2309_12059
